#!/usr/bin/env python3
"""A separate lower bound on 126 sites, not an upper-bound search."""
m=632781369084264153640320061850790878
expected=161992030485570414406102321204627758630

def check(mask,n,k):
    pts={j for j in range(1,n+1) if mask&(1<<j)}
    if len(pts)!=mask.bit_count() or len(pts)!=k:
        raise ArithmeticError("cardinality")
    examined=0
    for d in range(1,(n-1)//4+1):
        for a in range(1,n-4*d+1):
            examined+=1
            if all(a+j*d in pts for j in range(5)):
                raise ArithmeticError((a,d))
    print("length",n,"cardinality",k,"progressions",examined,"mask",mask)
    return pts

base=check(m,118,69)
moved={j+8 for j in base}
moved.remove(80)
moved.update({1,2,5})
result=sum(1<<j for j in moved)
if result!=expected or check(result,126,71)!=moved:
    raise ArithmeticError("construction")
