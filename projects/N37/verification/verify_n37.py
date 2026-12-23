#!/usr/bin/env python3
"""Finite exact stress tests, not a proof of the infinite theorem. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import product
from random import Random
from functools import lru_cache
from fractions import Fraction
from time import monotonic
import platform

def db(n):
    a=[0]*(2*n+1); seq=[]
    def visit(t,p):
        if t>n:
            if n%p==0: seq.extend(a[1:p+1])
            return
        a[t]=a[t-p]; visit(t+1,p)
        for x in range(a[t-p]+1,2):
            a[t]=x;visit(t+1,t)
    visit(1,1)
    return bytes(seq)

def codes():
    ring=db(7); B=len(ring); rs=defaultdict(list)
    for i in range(B):
        R=ring[i:]+ring[:i]; rs[R[-3:]+R[:3]].append(R)
    R0,R1=next(v[:2] for v in rs.values() if len(v)>=2)
    assert R0!=R1 and R0[-3:]==R1[-3:] and R0[:3]==R1[:3]
    for R in (R0,R1):
        for d in range(1,8):
            h=Counter((R+R)[i:i+d] for i in range(B))
            assert len(h)==2**d and set(h.values())=={B//2**d}
    return R0,R1

R=codes();B=len(R[0])
@lru_cache(None)
def obs(r,b):
    return tuple(((h & (b>>1)).bit_count() & 1)^((b&1) if (h&3)==3 else 0)
                 for h in range(1<<r))
@lru_cache(None)
def mask(r,b):
    return sum(y<<h for h,y in enumerate(obs(r,b)))
@lru_cache(None)
def shape(r,b,e):
    return b''.join(R[y^e] for y in obs(r,b))
def signature(r,b,l,u,relative):
    if l==u: return 0
    width=u-l; full=(1<<width)-1; z=(mask(r,b)>>l)&full
    return z^(full if relative and z&1 else 0)
def normalized_diameter(locs, period):
    """All cyclic intervals, by prefix diameter. Evaluate only the jump endpoints."""
    d=len(locs); lo=hi=0
    for k,u in enumerate(locs):
        pre=period*k-d*u; post=period*(k+1)-d*(u+1)
        lo=min(lo,pre,post);hi=max(hi,pre,post)
    return Fraction(hi-lo,period)

def address_checks():
    rng=Random(37); ni=ns=nc=0; wi=we=Fraction(0)
    for r in range(2,9):
        m=1<<r;P=m*2
        if r<=5:
            intervals=[(i,j) for i in range(m) for j in range(i+1,m+1)]
            endpoints=list(product(range(m+1),repeat=2))
        else:
            intervals=[(i,j) for h in [1,2,3,4,7,8,9,m//2,m-1]
                       for i in {0,1,max(0,m//2-1),max(0,m-h)} if (j:=min(i+h,m))>i]
            for _ in range(160):
                i=rng.randrange(m); intervals.append((i,rng.randrange(i+1,m+1)))
            spans=[0,1,2,3,4,5,7,8,9,m//2-1,m//2,m//2+1,m-1,m]
            endpoints=list(product(spans,repeat=2))
        for l,u in intervals:
            classes=defaultdict(list)
            for b in range(P): classes[signature(r,b,l,u,True)].append(b)
            for v in classes.values():
                d=normalized_diameter(v,P);wi=max(wi,d);assert d<=48
            ni+=1;nc+=len(classes)
        for a,b0 in endpoints:
            # Both conventions, with and without full relative signs on the two sides.
            for plus,rel in product((0,1),(False,True)):
                classes=defaultdict(list)
                for b in range(P):
                    k=(signature(r,b,m-a,m,rel),signature(r,(b+plus)%P,0,b0,rel))
                    classes[k].append(b)
                for v in classes.values():
                    d=normalized_diameter(v,P);we=max(we,d);assert d<=48
                ns+=1;nc+=len(classes)
    return ni,ns,nc,wi,we

def seam_checks():
    rng=Random(12837); comparisons=choices=0
    for r in (2,3,4):
        m=1<<r;P=2*m;q=B*m
        tests={(0,1),(q-1,1),(q-1,2),(q-1,2*q+1),(1,2*q+1),
               (q-3,9),(q-B-1,2*B+2),(q//2,q),(q//2-5,q+17),(0,q)}
        for _ in range(15):
            tests.add((rng.randrange(q),rng.randrange(1,2*q+2)))
        for a,t in sorted(tests):
            d=(a+t+q-1)//q
            h=slice(a,a+t)
            for u in set([0,1,P//2-1,P-2,P-1,rng.randrange(P)]):
                # Precompute views from independent integer bit probes, rather than counting lower-level labels.
                write={}
                for split in range(1,d+1):
                    for bits in product((0,1),repeat=d):
                        write[split,bits]=b''.join(shape(r,(u+int(i>=split))%P,x)
                                                    for i,x in enumerate(bits))[h]
                # In four combinations the old and next cells may use either rotation.
                # All give the same multiplicities for all targets, including genuine seam-only targets.
                abstract=Counter(write[d,bits] for bits in product((0,1),repeat=d))
                predicted=Counter({w:n*B//(2**d) for w,n in abstract.items()})
                for end in range(1,d):
                    bits=tuple((R[0][-end:]+R[0][:d-end]))
                    predicted[write[d,bits]]-=1; predicted[write[end,bits]]+=1
                predicted=+predicted
                for g0,g1 in product((0,1),repeat=2):
                    # Actual child text; direct slicing of adjacent parent images, no circular shortcut.
                    flags=R[g0]+R[g1][:d-1]
                    actual=Counter(write[min(B-s,d),tuple(flags[s:s+d])] for s in range(B))
                    assert actual==predicted,(r,a,t,u,g0,g1)
                    comparisons+=1;choices+=len(actual)
    return comparisons,choices

def phase_checks():
    rng=Random(515); z=0
    # A directly generated next-level sign block; independently test offsets and coefficient inversion.
    for r in (2,3):
        q=B*(1<<r); Q=2*q
        parent_bits=list(shape(r+1,3,1))
        assert len(parent_bits)==Q
        basephase=bytes((h//B) for h in range(q))
        # Direct recognition of all base phases and many different parent symbols.
        for off in range(q):
            n=2*q+rng.randrange(q)
            window=(basephase*5)[off:off+n]
            j=next(i for i in range(1,B+1) if window[i]!=window[i-1])
            assert (B*window[j]-j)%q==off
            z+=1
        for b,e in product(range(2*(1<<r)),(0,1)):
            word=shape(r,b,e)
            flags=[int(word[i:i+B]==R[1]) for i in range(0,q,B)]
            const=flags[0]; t=sum((flags[1<<i]^const)<<i for i in range(r))
            ebit=flags[3]^const^(t&1)^((t>>1)&1)
            assert (2*t+ebit,const)==(b,e);z+=1
    return z


@lru_cache(None)
def letter(n,j=0):
    """Random access in the actual infinite word x_j. Positions start at zero."""
    if n==0:return 0,R[0][0]
    q=B*(1<<(j+2)); upper,phase=divmod(n,q); h,s=divmod(phase,B)
    b,sign=letter(upper,j+1)
    return h,R[sign^obs(j+2,b)[h]][s]

def whole_word_checks():
    rng=Random(412037);q=4*B; nblocks=256
    # Materialize x0 without calling letter at level zero, using the actual upper word.
    lo=b''.join(bytes(2*(a//B)+flag for a,flag in enumerate(shape(2,*letter(k,1))))
                for k in range(nblocks))
    for i in [0,1,q-1,q,q+1,len(lo)-1]+[rng.randrange(len(lo)) for _ in range(128)]:
        h,bit=letter(i);assert lo[i]==2*h+bit
    enc={(h,sign):bytes(2*(a//B)+v for a,v in enumerate(shape(2,h,sign)))
         for h,sign in product(range(8),(0,1))}
    inv={v:k for k,v in enc.items()}; upper=[letter(k,1) for k in range(nblocks)]
    starts=0;cases=0
    for length in (2*q,2*q+1,3*q+17,5*q+q//2):
        for at in [0,1,q-1,q//2,7*q+1,79*q+172,150*q+q-1]:
            w=lo[at:at+length]; firsts=[b>>1 for b in w[:B+1]]
            tr=next(i for i in range(1,B+1) if firsts[i]!=firsts[i-1])
            assert (phase:=(B*firsts[tr]-tr)%q)==at%q
            expected=[];step=lo.find(w)
            while step!=-1:
                expected.append(step);step=lo.find(w,step+1)
            reconstructed=[]
            for k in range(nblocks):
                at2=k*q+phase
                if at2+length>len(lo):break
                meets=((phase+length-1)//q)+1
                ok=True
                for b in range(meets):
                    begin=max(0,phase-b*q);end=min(q,phase+length-b*q)
                    u0=b*q+begin-phase; raw=w[u0:u0+end-begin]
                    if begin==0 and end==q:
                        if inv.get(raw)!=upper[k+b]:ok=False;break
                    elif enc[upper[k+b]][begin:end]!=raw:ok=False;break
                if ok: reconstructed.append(at2)
            assert reconstructed==expected and at in expected
            starts+=len(expected); cases+=1
    return cases,starts

def main():
    start=monotonic()
    print('Python',platform.python_version(),'integer/Fraction arithmetic; seeded finite test design')
    print('B =',B,'eight-letter initial alphabet; rotations distinct; order-1..7 cyclic histograms checked.')
    print('rotations:', ''.join(map(str,R[0])), ''.join(map(str,R[1])))
    ni,ns,nc,wi,we=address_checks()
    print(f'address tests: {ni} internal intervals; {ns} two-ended parameter combinations; {nc} nonempty target classes')
    print('maximum observed normalized full cyclic discrepancy (not a bound in general): interior',wi,'two-ended',we)
    m,n=seam_checks();print(f'{m} complete seam histograms (all four higher-sign choices), {n} occupied outcomes: all exact')
    print(phase_checks(),'phase/injective decoding checks passed')
    print('whole-word materialization:',whole_word_checks(),'target cases / exact overlapping starts')
    print(f'PASS. elapsed {monotonic()-start:.2f} seconds.')
if __name__=="__main__":
    import sys
    if len(sys.argv)==3 and sys.argv[1]=='--prefix':
        print(' '.join(str(2*letter(i)[0]+letter(i)[1]) for i in range(int(sys.argv[2]))))
    else:main()
