"""Small exact demonstration with an unchanged return and two disjoint sets of flags."""
import json

from .transfer import propose


def demo():
    def half(offset):
        return dict(widths=[3],ret=[3,"%a0"],
                    ops=[["cmp_eq",3,["%a0",str(v)],[],1] for v in range(offset,offset+3)])
    a,b=half(0),half(4)
    proof=propose(a,b,[[0,2],[0,1],[0,0]],1)
    return dict(left=a,right=b,proof=proof)


if __name__=="__main__":
    print(json.dumps(demo(),separators=(",",":")))
