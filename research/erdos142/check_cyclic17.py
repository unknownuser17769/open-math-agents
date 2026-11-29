from itertools import combinations
from pathlib import Path
import json
p=17
patterns={frozenset((a,(a+d)%p,(a+2*d)%p)) for a in range(p) for d in range(1,p)}
def free(t): return not any(x <= t for x in patterns)
fives=[frozenset(t) for t in combinations(range(p),5) if free(frozenset(t))]
six_count=0
for t in combinations(range(p),6):
 six_count+=1
 assert not free(frozenset(t)),t
remaining=set(fives);orbits=[]
while remaining:
 w=min(remaining,key=lambda t:tuple(sorted(t)))
 orbit={frozenset((a*x+b)%p for x in w) for a in range(1,p) for b in range(p)}
 assert orbit <= set(fives)
 orbits.append({'representative':sorted(w),'orbit_size':len(orbit)})
 remaining-=orbit
result={'modulus':p,'progression_patterns':len(patterns),'tested_six_sets':six_count,
 'free_five_sets':len(fives),'affine_orbits_of_free_five_sets':orbits,
 'method':'Exhaustive Python arithmetic, separate from Lean kernel certification.'}
Path(__file__).with_name('cyclic17-enumeration.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps(result))
