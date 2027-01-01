"""Check all normalized mixed triples after the bounds in MixedPowers.md.

Every operation is in Z[Y] modulo an explicit irreducible monic polynomial.
Also test all nonzero exponents up to 100, independently of the bounds.
"""
from math import gcd
from collections import defaultdict

fields = {'golden':(1,1), 'plastic':(1,1,0), 'third':(1,0,1)}
def powers(relation,N):
    degree=len(relation)
    r={0:(1,)+(0,)*(degree-1)}
    for n in range(1,N+1):
        a=r[n-1]
        r[n]=tuple(x+y*a[-1] for x,y in zip((0,)+a[:-1],relation))
        b=r[1-n]
        r[-n]=tuple(x-y*b[0] for x,y in zip(b[1:],relation[1:]))+(b[0],)
    return r

def signed(r,sign,n):
    return tuple(-x for x in r[n]) if sign==-1 and n%2 else r[n]

found=set()
for name,relation in fields.items():
    r=powers(relation,100)
    for sign in (1,-1):
        seen=defaultdict(list)
        for i in range(-100,101):
            v=signed(r,sign,i)
            if any(v[1:]):seen[v[1:]].append(i)
        for v in seen.values():
            if len(v)>=3:
                print('extended scan',name,sign,v)
    for sign in (1,-1):
        for u in (1,-1):
            for l in range(1,13):
                for m in range(1,5):
                    for n in range(m+1,6):
                        if gcd(l,m,n)!=1:continue
                        a,b,c=[signed(r,sign,u*i) for i in (-l,m,n)]
                        if a[1:]==b[1:]==c[1:] and any(a[1:]):
                            found.add((l,m,n,name,sign,u))
                            print('triple',(-l,m,n),'base',sign,name,'power',u,'differences',b[0]-a[0],c[0]-a[0])
print(len(found),'primitive triples with specified base')

