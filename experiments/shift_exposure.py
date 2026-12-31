"""Produce an exposure certificate for a full-width runtime count."""
from argparse import ArgumentParser
import json
import sys

from experiments.programs.exposure_proof import endpoints, record


def example(n):
    if not 2<=n<=64:
        raise ValueError("choose a width from 2 through 64")
    p=dict(widths=[n,n],ops=[["lshr",n,["%a0","%a1"],[],0]],ret=[n,"%t0"])
    q=dict(p,ops=[["ashr",n,["%a0","%a1"],[],0]])
    k=(n-1).bit_length()
    order=([[1,b] for b in range(k)]+[[0,b] for b in reversed(range(n))]+
           [[1,b] for b in range(k,n)])
    return endpoints(p,q,[0],order,max(0,k-4))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--width",type=int,default=64)
    ap.add_argument("--certificate",action="store_true")
    opts=ap.parse_args()
    msg,stats=example(opts.width)
    if opts.certificate:
        sys.stdout.buffer.write(record(msg))
    else:
        print(json.dumps(stats,sort_keys=True))
