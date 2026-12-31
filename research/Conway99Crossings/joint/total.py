"""Terminal counts and the arithmetic implication for n."""
from pathlib import Path
import sys

from points import ensure

rows = [list(map(int, r.split())) for r in Path(sys.argv[1]).read_text(encoding='ascii').splitlines()]
ensure(len(rows) == 52 and all(len(r) == 5 for r in rows), 'corner census')
ensure(all(nodes >= a >= b >= c == 0 for i,nodes,a,b,c in rows), 'unresolved corner table')
totals = tuple(sum(r[k] for r in rows) for k in (2,3,4))
ensure(totals == (115028,513,0), 'corner totals')
print('Complete, individual, unresolved:', *totals)
gap = 9*99 + 71*(28*99-2*1332) - 3*(316*(1332-1323)-9)
ensure(gap == 54 and 1332 % 3 == 0 and 3*316 + 2*71 == 1090, 'sum')
print('1090(n - 1332) >= 54. Since 3 divides n, n >= 1335.')
