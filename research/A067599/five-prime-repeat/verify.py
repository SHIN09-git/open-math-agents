"""Check all surviving ordered prime tuples; run both C++ files for coverage."""
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def require(test, reason):
    if not test:
        raise ValueError(reason)


@lru_cache(None)
def prime(x):
    return x>=2 and all(x%i for i in range(2,isqrt(x)+1))


def read(name):
    items,stats=[],{}
    header=None
    for line in (ROOT/name).read_text('ascii').splitlines():
        row=line.split()
        if row[0]=='lift':
            require(len(row)==9,'fields')
            items.append(tuple(map(int,row[1:])))
        elif row[0]=='mask':
            data=dict(zip(row[::2],map(int,row[1::2])))
            key=data['mask']
            require(key not in stats and not data['hits'],'mask or hit')
            stats[key]=data
        else:
            require(row[0] in ('range','domains') and header is None,'unknown line')
            require(row[-2:] == ['domains','16493699'],'domain count')
            header=row
    require(header and set(stats)==set(range(1,8)),'missing group')
    require(len(items)==len(set(items))==491,'candidate count')
    return sorted(items),stats


def main():
    items,direct=read('square.txt')
    check,reverse=read('reverse.txt')
    require(check==items,'different candidate lists')
    require(isqrt(57500000*10**8//9)==25276251 and isqrt(575000000)==23979,'bounds')
    acc={i:[0,0] for i in range(1,8)}
    fits_r=fits_s=fits_both=0
    max_t=0
    for a,q,b,r,c,s,d,t in items:
        require(2<q<r<s<t<=25276251 and q<=23979,'order or endpoint')
        require(all(prime(x) and x!=5 for x in (q,r,s,t)),'prime')
        require(2<=a<=39 and min(b,c,d)>=1 and 2<=max(b,c,d)<=39,'exponents')
        H=(1<<a)*q**b*t*t
        J=int(f'2{a}{q}{b}{r}{c}{s}{d}{t}2')
        require(J%H==0 and J!=H*r**c*s**d,'fixed point or failed lift')
        idx=4*(b>1)+2*(c>1)+(d>1)
        acc[idx][0]+=1
        acc[idx][1]=(acc[idx][1]+J)%2**64
        fits_r+=int(J%(r**c)==0)
        fits_s+=int(J%(s**d)==0)
        fits_both+=int(J%(r**c*s**d)==0)
        max_t=max(max_t,t)
    for i in acc:
        x,y=direct[i],reverse[i]
        require(x['cells']==y['cells'],'width cells')
        for stat in (x,y):
            require(acc[i]==[stat['primes'],stat['sum']],'mask totals')
    data=''.join(' '.join(map(str,row))+'\n' for row in items).encode('ascii')
    print(json.dumps(dict(prime_lifts=len(items),max_t=max_t,
                          lists_sha256=sha256(data).hexdigest(),divisible_r_power=fits_r,
                          divisible_s_power=fits_s,divisible_both=fits_both,
                          width_cells=sum(v['cells'] for v in direct.values()),
                          quotient_lifts=sum(v['lifts'] for v in direct.values()),
                          reverse_steps=sum(v['steps'] for v in reverse.values())),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
