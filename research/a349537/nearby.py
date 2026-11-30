"""Test previously unscanned near-square semiprimes against one earlier separator."""
from math import isqrt
from pathlib import Path
import json

def val(k):
    return 33*k*k*(k**3+1)

def prime(a):
    return a>=2 and all(a%d for d in range(2,isqrt(a)+1))

def scan():
    P=29072833
    N=26285
    values=[val(i) for i in range(N+2)]
    assert len({v%P for v in values[1:N+1]})==N
    ps=[p for p in range(5000,6001) if prime(p)]
    excluded=[]
    survivors=[]
    for j,p in enumerate(ps):
        for q in ps[j:]:
            m=p*q
            if m<=30_000_000: continue
            seen={}
            for k in range(1,N+2):
                residue=values[k]%m
                if residue in seen:
                    excluded.append((p,q,seen[residue],k))
                    break
                seen[residue]=k
            else:survivors.append((p,q))
    out=dict(excluded=excluded,survivors=survivors)
    Path(__file__).with_name('nearby.json').write_text(json.dumps(out,separators=(',',':')))
    print('excluded',len(excluded),'survivors',survivors,'latest collision',max(excluded,key=lambda r:r[3]),'smallest and largest tested moduli',min(p*q for p,q,_,_ in excluded),max(p*q for p,q,_,_ in excluded))
if __name__=='__main__':
    scan()
