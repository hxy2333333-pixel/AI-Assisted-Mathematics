"""Independent certificate for the two-disc pass-around time and constructed endpoint tests."""
from fractions import Fraction as F
from math import comb
from random import Random
from time import perf_counter

def atan_bracket(x,n):
    full=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    nextsum=full+(-1)**n*x**(2*n+1)/F(2*n+1)
    return min(full,nextsum), max(full,nextsum)

def enclosure(h,n=180):
    alo,ahi=atan_bracket(F(1,5),70)
    blo,bhi=atan_bracket(F(1,239),42)
    pi_lo,pi_hi=16*alo-4*bhi,16*ahi-4*blo
    ratio=h*h
    a,term=F(1),F(1)
    k_lo,d_lo=F(1),F(0)
    for j in range(1,n+1):
        a*=F(2*j-1,2*j)
        term*=ratio
        k_lo+=a*a*term
        d_lo+=F(2*j,2*j-1)*a*a*term
    tail=ratio**(n+1)/(1-ratio)
    return (pi_lo*k_lo,pi_hi*(k_lo+tail)),(pi_lo*d_lo/2,pi_hi*(d_lo+2*tail)/2)

def exact():
    lo=F("0.83785885267348057260709407978200")
    hi=F("0.83785885267348057260709407978201")
    kl,dl=enclosure(lo,260)
    kh,dh=enclosure(hi,260)
    assert dl[1]<lo<hi<dh[0]
    assert F("4.15666544605778375129240")<kl[0]<kh[1]<F("4.15666544605778375129241")
    print("Exact pass-around: 4.15666544605778375129240 < T < 4.15666544605778375129241")
    print("Root sign and enclosure use Fraction only.")

def independent_constructed_cases():
    import numpy as np
    from scipy.integrate import quad_vec
    from scipy.optimize import minimize
    rng=Random(20261217)
    Mcases=0
    for boundary in (False,True):
      for orientation in (-1,1):
       for zero_arm in (False,True):
        for trial in range(4):
         start=rng.uniform(-3.0,3.0)
         width=rng.uniform(0.2,2.0)
         def ne(u):
            w=start+orientation*u
            return np.array([np.cos(w),np.sin(w)]), orientation*np.array([-np.sin(w),np.cos(w)])
         n0,e0=ne(0); n1,e1=ne(width)
         L0=0. if zero_arm else rng.uniform(0.05,1.3)
         L1=rng.uniform(0.05,1.3) if trial%2 else 0.
         r0=n0-L0*e0;r1=n1+L1*e1
         d=r1-r0; f=np.clip(-np.dot(r0,d)/np.dot(d,d),0,1)
         assert np.linalg.norm(r0+f*d)<1-1e-7
         if boundary:
            p=ne(width/2)[1]; extra=rng.uniform(.1,2)
         else:
            p=np.array([rng.uniform(-.53,.53),rng.uniform(-.53,.53)]);extra=0.
         def vdata(q,u):
            n,e=ne(u);c=np.dot(q,n); s=np.sqrt(max(0,1-c*c))
            return np.array([s,1/s,c*n[0]/s,c*n[1]/s])
         def sums(q):
            return L0*vdata(q,0)+quad_vec(lambda u:vdata(q,u),0,width,epsabs=3e-12)[0]+L1*vdata(q,width)
         fp,fraction,dx,dy=sums(p);M=np.array([dx,dy])+extra*p
         assert abs(fraction+extra-(fp+np.dot(p,M)))<2e-10
         assert (max(np.linalg.norm(M+d),np.linalg.norm(M-d)) >= fraction+extra-2e-10) if boundary else (max(np.linalg.norm(M+d),np.linalg.norm(M-d)) < fraction+extra)
         for i in range(11):
            n,e=ne(width*i/10)
            b=np.dot(p,n);s=np.sqrt(1-b*b)
            A=b*n+s*e;B=b*n-s*e
            assert abs(np.linalg.norm(A)-1)<1e-13
            assert abs(np.linalg.norm(B)-1)<1e-13
         # Independent maximization of the integral, using separate direct
         # objective quadrature rather than the constructed-velocity integrals.
         def neg(q):
            arc=quad_vec(lambda u:np.sqrt(max(0,1-np.dot(q,ne(u)[0])**2)),0,width,epsabs=3e-11)[0]
            return -(np.dot(q,M)+arc+L0*np.sqrt(max(0,1-np.dot(q,n0)**2))+L1*np.sqrt(max(0,1-np.dot(q,n1)**2)))
         opt=minimize(neg, np.zeros(2),method="SLSQP",constraints=({"type":"ineq","fun":lambda q:1-np.dot(q,q)},),options={"ftol":5e-12,"maxiter":90})
         assert opt.success or np.linalg.norm(opt.x)<1+1e-7
         assert abs(opt.fun+(fraction+extra))<3e-6
         Mcases+=1
    print(f"Numerical diagnostics (not proof): {Mcases} constructed cases, both orientations, interior/boundary, tangent degeneracy and velocity checks.")

if __name__=="__main__":
 t=perf_counter()
 exact()
 independent_constructed_cases()
 print(f"seconds: {perf_counter()-t:.3f}")
