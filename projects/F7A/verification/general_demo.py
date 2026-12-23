#!/usr/bin/env python3
"""Floating-point demonstration, not a rigorous error enclosure.

Run: python3 general_demo.py
Or:  python3 general_demo.py Ax0 Ay0 Bx0 By0 Ax1 Ay1 Bx1 By1

Requires NumPy. Fails closed on poor quadrature or failed optimization.
The analytical formula, not this floating-point solver, is the general result.
"""
import sys
from functools import lru_cache
from math import acos, atan2, pi, sqrt
import numpy as np
from numpy.linalg import norm

J = np.array([[0., -1.], [1., 0.]])


@lru_cache(None)
def gauss(order):
    return np.polynomial.legendre.leggauss(order)


def quadrature(r0, r1, eta, k, order):
    """Weights ds and unit frame (n,e); gamma'=e."""
    if not eta:
        v = r1-r0
        e = v/norm(v)
        return np.array([norm(v)]), np.array([-J@e]), np.array([e]), 0.
    a, b = (acos(min(1., 1./norm(x))) for x in (r0,r1))
    d = (eta*atan2((J@r0)@r1, r0@r1)) % (2*pi) + 2*pi*k
    arc = d-a-b
    if not arc > 0:
        raise ValueError("Expected obstructed endpoints")
    x, w = gauss(order)
    t = atan2(r0[1],r0[0]) + eta*np.r_[a, a+arc*(x+1)/2, d-b]
    n = np.c_[np.cos(t), np.sin(t)]
    ds = np.r_[sqrt(max(0.,r0@r0-1)), w*arc/2, sqrt(max(0.,r1@r1-1))]
    return ds, n, eta*n@J.T, arc


def calc(p, M, fdata):
    ds,n,e,_ = fdata
    b = n@p
    if np.max(np.abs(b)) >= 1:
        raise ArithmeticError("Singular or inaccurate trial point")
    f = np.sqrt(1-b*b)
    val = M@p + ds@f
    W = M - (ds*b/f)@n
    C = (n.T * (ds/f**3))@n
    return val,W,C,ds@(1/f)


def candidate(M, V, fdata):
    ds,n,e,arc = fdata
    # Boundary test. Both tangent signs positive on an arc of turn < pi
    # imply strict positivity throughout that arc.
    for sign in (+1,-1):
        D = M + sign*V
        d = norm(D)
        if d == 0 or arc >= pi:
            continue
        p = D/d
        if min(sign*e[0]@p,sign*e[-1]@p) > 0:
            T0 = ds@(1./(sign*e@p))
            if T0 <= d + 2e-13:
                return p, "straight-A" if sign > 0 else "straight-B"
    if not arc:
        raise ArithmeticError("Visible branch lost boundary precision")
    # Interior Newton iterations. The gradient is the missing displacement.
    p = np.zeros(2)
    for _ in range(80):
        val,W,C,_ = calc(p,M,fdata)
        if norm(W) < 2e-13:
            return p, "interior"
        step = np.linalg.solve(C,W)
        for j in range(80):
            h = 2.**(-j)
            q = p + h*step
            if norm(q) >= 1.:
                continue
            val2,W2,_,_ = calc(q,M,fdata)
            if val2 >= val + 0.1*h*(step@W) or norm(W2) < 0.3*norm(W):
                p = q
                break
        else:
            raise ArithmeticError("Line search stalled")
    raise ArithmeticError("Newton solver did not converge")


def branch(M,r0,r1,eta,k=0):
    data = quadrature(r0,r1,eta,k,96)
    check = quadrature(r0,r1,eta,k,192)
    p,kind = candidate(M,r1-r0,data)
    H,W,_,Tbase = calc(p,M,check)
    gap = norm(W)-p@W
    T = Tbase+norm(W)
    ds,n,e,_ = check
    b = n@p
    f = np.sqrt(1-b*b)
    Avel = b[:,None]*n+f[:,None]*e
    Bvel = b[:,None]*n-f[:,None]*e
    errs = [abs(gap), abs(T-H-gap), abs(H-calc(p,M,data)[0]),
            norm((ds/f)@Avel+W-(M+r1-r0)), norm((ds/f)@Bvel+W-(M-r1+r0)),
            np.max(np.abs(np.sum(Avel*Avel,axis=1)-1)),
            np.max(np.abs(np.sum(Bvel*Bvel,axis=1)-1))]
    if max(errs) > 2e-9 or not np.all(np.isfinite(errs)):
        raise ArithmeticError("Unreliable double-precision solution; increase precision")
    return T, kind, p, norm(W), max(errs)


def solve(A0,B0,A1,B1,check_extra=False):
    M = (A1+B1-A0-B0)/2
    r0, r1 = (A0-B0)/2, (A1-B1)/2
    if min(norm(r0),norm(r1)) < 1:
        raise ValueError("Coincident interiors at an endpoint")
    V = r1-r0
    if norm(V) == 0:
        print(f"  common translation, T={norm(M):.13f}")
        return norm(M)
    s = np.clip(-(r0@V)/(V@V),0.,1.)
    visible = norm(r0+s*V) >= 1.
    sol = []
    for eta in ([0] if visible else [1,-1]):
        T,kind,p,res,err = branch(M,r0,r1,eta)
        print(f"  eta={eta:+d}  {kind:10s} T={T:.13f} "
              f"p=({p[0]:.12f},{p[1]:.12f}) residual={res:.5g} check={err:.3g}")
        if check_extra and eta:
            Tlap = branch(M,r0,r1,eta,1)[0]
            if Tlap < T+4-1e-9:
                raise ArithmeticError("Winding comparison failed")
        sol.append(T)
    return min(sol)


def examples():
    cases = [
        ("zero", (1,0),(1,0),(0,0),0.),
        ("common translation", (2,0),(2,0),(3,4),5.),
        ("visible tangent", (-1,1),(1,1),(1,3),sqrt(18.)),
        ("equal individual displacements", (2,0),(2,1),(3,0),sqrt(10.)),
        ("diametric exchange", (-1,0),(1,0),(0,0),pi),
        ("pass around", (-1,0),(1,0),(2,0),4.156665446057784),
        ("boundary optimum A", (1,0),(0,1),(-2,2),3*sqrt(2.)),
        ("boundary optimum B", (1,0),(0,1),(2,-2),3*sqrt(2.)),
        ("single arm", (-1,0),(1.5,.25),(.3,.7),None),
        ("unequal arms", (-2,0),(1.25,.25),(.75,-.4),None),
    ]
    for name,x,y,z,known in cases:
        print(name)
        r0,r1,M = (np.array(a,dtype=float) for a in (x,y,z))
        T = solve(r0,-r0,M+r1,M-r1,check_extra=True)
        if known is not None and abs(T-known)>2e-9:
            raise ArithmeticError(f"{name}: {T} != {known}")
    print("PASS: floating examples, endpoints, speeds, residual gaps and extra turns.")


if __name__ == "__main__":
    if len(sys.argv)==1:
        examples()
    elif len(sys.argv)==9:
        vals = np.array(sys.argv[1:],dtype=float).reshape(4,2)
        print("minimum (floating):",solve(*vals))
    else:
        raise SystemExit(__doc__)

