from pathlib import Path
from itertools import combinations
P=Path(__file__).resolve().parent
S=list(map(int,(P/'witness.txt').read_text().split()))
W=set(S); assert S==sorted(W) and len(S)==73 and S[0]==0 and S[-1]==125
for n in (126,127):
  direct=[tuple(a+i*d for i in range(5)) for d in range(1,(n-1)//4+1) for a in range(n-4*d)]
  assert all(not W.issuperset(A) for A in direct)
  # Different traversal using the first and last selected points.
  for a,b in combinations(S,2):
    if (b-a)%4==0:
      d=(b-a)//4
      assert not all(a+i*d in W for i in (1,2,3))
  print(f"{n}: 73 distinct selected points; zero among {len(direct)} progressions")
  other=set(range(n))-W
  blockers={x:min(A for A in direct if x in A and set(A)-{x}<=W) for x in other}
  assert all(len(set(A)-W)==1 for A in blockers.values())
  print(f"{n}: all {len(blockers)} unsampled points blocked for this fixed witness")
