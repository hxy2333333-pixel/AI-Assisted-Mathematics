#!/usr/bin/env python3
"""Rational certificate for the pass-around instance. No third-party packages."""
from fractions import Fraction as F
from math import comb


def atan_interval(x, n=32):
    """For 0<x<1 the partial sums ending at exponents 4n-1 and 4n+1 bracket."""
    assert 0 < x < 1
    lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(2*n))
    return lo, lo + x**(4*n+1) / (4*n+1)


a, b = atan_interval(F(1, 5))
c, d = atan_interval(F(1, 239))
pi_lower, pi_upper = 16*a - 4*d, 16*b - 4*c
assert F("3.14159") < pi_lower < pi_upper < F("3.14160")


def elliptic(h, N=200):
    """Return intervals for (K(h), K(h)-E(h)-h); h is the modulus."""
    # h positive; the coefficients of K have size at most 1,
    # and those of K-E size at most 2, omitting pi/2 in both cases.
    assert 0 < h < 1
    K, Q = F(1), F(0)
    x = h*h
    t = F(1)
    for j in range(1, N+1):
        t *= x * F((2*j-1)**2, (2*j)**2)
        if j in (1, 2, 10, N):
            assert t == F(comb(2*j,j), 4**j)**2 * x**j
        K += t
        Q += t*F(2*j, 2*j-1)
    tail = x**(N+1)/(1-x)
    return ((pi_lower*K/2, pi_upper*(K+tail)/2),
            (pi_lower*Q/2-h, pi_upper*(Q+2*tail)/2-h))


def fmt_outward(x, digits, up):
    f = 10**digits
    i = (x.numerator*f + int(up)*(x.denominator-1)) // x.denominator
    s = "-" if i < 0 else ""
    return s + str(abs(i)//f) + "." + str(abs(i)%f).zfill(digits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (no -O).")
    h0, h1 = F("0.8378588526734805726070940"), F("0.8378588526734805726070941")
    (Klo, _), (f0l, f0u) = elliptic(h0)
    (_, Khi), (f1l, f1u) = elliptic(h1)
    assert f0u < 0 < f1l
    # The maximizer is the unique positive root, K is strictly increasing.
    Tlo, Thi = 2*Klo, 2*Khi
    assert F("4.1566654460577837") < Tlo < Thi < F("4.1566654460577838")
    a = F("0.493")
    Llo = 2*(4+a*a)/a*atan_interval(a/2)[0]
    assert Llo > F("4.16011")
    assert Llo - Thi > F("0.0034477371")
    print("PASS: exact fractions, N=200, pi by Machin alternating bounds")
    print("root:", fmt_outward(h0, 25, False), "< h <", fmt_outward(h1, 25, True))
    print("K-E-h upper at left:", fmt_outward(f0u, 30, True))
    print("K-E-h lower at right:", fmt_outward(f1l, 30, False))
    print("time:", fmt_outward(Tlo, 23, False), "< T <", fmt_outward(Thi, 23, True))
    print("arc length at a=0.493 >", fmt_outward(Llo, 19, False))
    print("excess at a=0.493 >", fmt_outward(Llo - Thi, 19, False))

