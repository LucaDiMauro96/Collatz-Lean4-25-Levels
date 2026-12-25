#!/usr/bin/env python3
"""Independent exact-rational matrix audit for the actual truncated transfer."""
from fractions import Fraction
import hashlib,json
from pathlib import Path

OUT=Path(__file__).resolve().parent

def step(n): return n//2 if n%2==0 else (3*n+1)//2

def matrix(K):
    N=1<<K
    rows=[]
    for r in range(N):
        xs=[x for x in range(2*N) if step(x)%N==r]
        assert len(xs)==2
        odd=next(x for x in xs if x&1)
        rows.append((2*r%N,odd%N))
    return N,rows

def mul(K,A,B):
    N=len(A)
    return [[sum((A[i][t]*B[t][j] for t in range(N)),Fraction(0)) for j in range(N)] for i in range(N)]

def main():
    reports=[]
    for K in range(1,7):
        N,pre=matrix(K)
        M=[[Fraction(1,2) if j in pre[i] else Fraction(0) for j in range(N)] for i in range(N)]
        U=[[Fraction(1,N) for _ in range(N)] for _ in range(N)]
        P=[row[:] for row in M]
        history=[]
        for m in range(1,K+1):
            history.append(P==U)
            if m<K: P=mul(K,M,P)
        assert history==[False]*(K-1)+[True],(K,history)
        # Mass and positivity follow from column sums one and nonnegative entries.
        assert all(sum((M[i][j] for i in range(N)),Fraction(0))==1 for j in range(N))
        reports.append({'K':K,'states':N,'first_uniform_power':K,'history':history,
                        'matrix_sha256':hashlib.sha256(str(M).encode()).hexdigest()})
    doc={'status':'PASS','semantics':'T mu(r)=1/2*(mu(2r mod 2^K)+mu(oddPreimage(r) mod 2^K))',
         'reports':reports,'note':'The conditional identity theorem does not apply to the concrete operator; finite-time mixing is the correct statement.'}
    (OUT/'matrix_audit.json').write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')
    print(json.dumps(doc,indent=2,sort_keys=True))
if __name__=='__main__': main()
