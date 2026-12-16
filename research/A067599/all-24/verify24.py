"""Compare canonical transcripts against saved or freshly generated jobs.

This is a coverage/consistency check, not a substitute for rerunning both
enumerators. The large-width certificate must be checked separately.
"""
from collections import defaultdict
from pathlib import Path
import argparse
from hashlib import sha256
import json
import sys
from run24 import names, key, payload, require, PLAN

HERE=Path(__file__).resolve().parent


GROUPS={"small":1, "single":4, "square":1, "higher":4}


def join(mode):
    count=GROUPS[mode]
    return b''.join((HERE/f'{mode}-{i:02d}.txt').read_bytes() for i in range(count))


def process(directory):
    chunks,stored,rows={},{},defaultdict(lambda:[0,0,0])
    for mode,(count,start,end) in PLAN.items():
        chunks[mode]=[]
        if directory is None:
            ledger=join(mode).split(b'BEGIN ')
            require(ledger[0]==b'' and len(ledger)==count+1,'rows')
            stored[mode]=ledger[1:]
    report={'digits':24,'jobs':len(names())}
    for job in names():
        mode,j=job
        mark=(key(job)+'\n').encode('ascii')
        if directory is None:
            entry=stored[mode][j]
            require(entry.startswith(mark),'partition order')
            data=entry[len(mark):]
        else:
            data=(directory/(key(job)+'.txt')).read_bytes()
        result=payload(data,job)
        chunks[mode].append(b'BEGIN '+mark+data)
        if mode=='small':
            report['one_to_three']=result
        else:
            for k,counts in result.items():
                for l,c in enumerate(counts):rows[k][l]+=c
    raw={mode+'.txt':b''.join(data) for mode,data in chunks.items()}
    report['sha256']={k:sha256(v).hexdigest() for k,v in raw.items()}
    report['wide']=[dict(final_exponent=c,prime_fields=k,prefixes=v[0],
                         intervals=v[1],tests=v[2]) for (c,k),v in sorted(rows.items())]
    report['wide_total_tests']=sum(v[2] for v in rows.values())
    report['integer_hits_in_main_search']=0
    raw={}
    for mode, entries in chunks.items():
        d,r=divmod(len(entries),GROUPS[mode])
        require(r==0 and d>0,"bad group size")
        for j in range(GROUPS[mode]):
            raw[f"{mode}-{j:02d}.txt"]=b"".join(entries[j*d:(j+1)*d])
    raw['report.json']=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode('ascii')
    return raw


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dir',type=Path)
    ap.add_argument('--collect',type=Path)
    args=ap.parse_args()
    if args.collect and not args.dir:ap.error('--collect requires all new jobs')
    files=process(args.dir)
    if args.collect:
        args.collect.mkdir(parents=True,exist_ok=False)
        for name,data in files.items():(args.collect/name).write_bytes(data)
    else:
        for name,data in files.items():
            require((HERE/name).read_bytes()==data,'difference in '+name)
    sys.stdout.buffer.write(files['report.json'])
