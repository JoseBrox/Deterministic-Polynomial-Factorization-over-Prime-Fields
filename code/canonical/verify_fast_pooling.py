"""Exact reference, not a benchmark of fast composition/projection."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
import random
from sympy import Poly, symbols, factor_list
x=symbols('x')

def compose(g,v,f):
    z=Poly(0,x,modulus=f.get_modulus())
    for c in g.all_coeffs(): z=(z*v+c).rem(f)
    return z

def powmod(v,k,f):
    z=Poly(1,x,modulus=f.get_modulus())
    while k:
        if k&1:z=(z*v).rem(f)
        v=(v*v).rem(f);k//=2
    return z

def trace(v,f):
    return int((v*f.diff()).rem(f).nth(f.degree()-1))

def value_poly(v,f,b,d):
    p=int(f.get_modulus()); z=Poly(1,x,modulus=p); s=[0]
    for _ in range(b):
        z=(z*v).rem(f);s.append(trace(z,f)*pow(d,-1,p)%p)
    c=[1]
    for i in range(1,b+1): c.append(-sum(c[i-j]*s[j] for j in range(1,i+1))*pow(i,-1,p)%p)
    return Poly.from_list(c,x,modulus=p).sqf_part().monic()

def fibre_tree(f,v,vals):
    p=f.get_modulus(); assert vals and len(vals)<=f.degree()
    if len(vals)==1:
        assert (v-vals[0]).rem(f).is_zero
        return [f]
    h=len(vals)//2;g=Poly(1,x,modulus=p)
    for a in vals[:h]:g*=Poly(x-a,x,modulus=p)
    u=f.gcd(compose(g,v,f));w=f.exquo(u)
    assert u.degree()>0 and w.degree()>0
    return fibre_tree(u,v.rem(u),vals[:h])+fibre_tree(w,v.rem(w),vals[h:])

def split_block(f,d):
    p=int(f.get_modulus());m=f.degree();b=m//d
    if b==1:return [f]
    X=Poly(x,x,modulus=p);xp=powmod(X,p,f)
    v=[Poly(1,x,modulus=p)]; z=X
    for _ in range(d):
        w=[Poly(0,x,modulus=p) for _ in range(len(v)+1)]
        for j,c in enumerate(v):w[j]=(w[j]-z*c).rem(f);w[j+1]+=c
        v=w;z=compose(z,xp,f)
    assert v[-1].is_one
    hs=[value_poly(c,f,b,d) for c in v[:-1]]
    pool=Poly(1,x,modulus=p)
    for h in hs:pool=pool.lcm(h).monic()
    assert pool.degree()<=m
    roots=[a for a in range(p) if pool.eval(a)==0]
    assert len(roots)==pool.degree()
    parts=[f]
    for c,h in zip(v[:-1],hs):
        values=[a for a in roots if h.eval(a)==0]
        fs=fibre_tree(f,c,values)
        parts=[u.gcd(w).monic() for u in parts for w in fs if u.gcd(w).degree()>0]
    assert all(g.degree()==d for g in parts)
    return parts

def ddf(f):
    from math import isqrt
    p=int(f.get_modulus());n=f.degree();s=isqrt(n)+1
    X=Poly(x,x,modulus=p);xp=powmod(X,p,f);baby=[X]
    for _ in range(s):baby.append(compose(baby[-1],xp,f))
    remaining=f;giant=X;out=[]
    for j in range(1,(n+s-1)//s+1):
        giant=compose(giant,baby[s],f)
        val=Poly(1,x,modulus=p)
        for v in baby[:s]:val=(val*(giant-v)).rem(f)
        h=remaining.gcd(val);remaining=remaining.exquo(h)
        for i in range(s-1,-1,-1):
            d=j*s-i
            if h.degree()==0:break
            u=h.gcd(giant-baby[i]);h=h.exquo(u)
            if u.degree()>0:out.append((d,u))
        assert h.is_one
    assert remaining.is_one
    return out

def main():
    rng=random.Random(241);ncase=blocks=equal_blocks=roots=0
    for p in (101,257,1009):
        for _ in range(20):
            F=Poly(1,x,modulus=p);known=[]
            for d in (1,1,2,2,3,3):
                while True:
                    g=Poly.from_list([1]+[rng.randrange(p) for _ in range(d)],x,modulus=p)
                    if g.is_irreducible and g not in known:break
                known.append(g);F*=g
            out=[]
            for d,h in ddf(F):
                blocks+=1;equal_blocks+=int(h.degree()>d);out.extend(split_block(h,d))
            assert Counter(tuple(g.monic().all_coeffs()) for g in out)==Counter(tuple(g.all_coeffs()) for g in known)
            ncase+=1;roots+=len(out)
    mixed=[]
    for k in range(2,8):
        for vv in combinations_with_replacement(range(1,8),k):
            c=1/sum(Fraction(2*v,13+2*v) for v in vv)
            if c>=2:mixed.append(vv)
    assert set(mixed)=={(1,1),(1,2),(1,3),(2,2),(1,1,1)}
    print(dict(inputs=ncase,ddf_blocks=blocks,nontrivial_equal_degree_blocks=equal_blocks,output_factors=roots,exceptional_mixed_profiles=len(mixed)))
if __name__=='__main__':main()
