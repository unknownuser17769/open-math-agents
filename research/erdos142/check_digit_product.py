from itertools import combinations
from pathlib import Path
import json

def free(t):
 return not any((a+c)%2==0 and (a+c)//2 in t for a,c in combinations(sorted(t),2))
def sets(n):
 return [frozenset(t) for k in range(n+1) for t in combinations(range(n),k) if free(frozenset(t))]
count=0
for M in range(1,7):
 for N in range(7):
  for A in sets(M):
   for B in sets(N):
    U={a+(2*M-1)*b for a in A for b in B}
    length=(2*M-1)*max(0,N-1)+M
    assert len(U)==len(A)*len(B)
    assert all(0<=x<length for x in U)
    assert free(U)
    count+=1
result={'checked_products':count,'M_range':[1,6],'N_range':[0,6],
 'properties':['cardinality','exact occupied interval bound','three-term AP freeness']}
Path(__file__).with_name('digit-product-enumeration.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(result)
