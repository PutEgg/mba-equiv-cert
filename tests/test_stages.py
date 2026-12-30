"""Exercise the pass log parser without processing any upstream body."""
import pytest
from experiments.programs.ir import Skip
from experiments.programs.stages import candidate, manifest, pairs, prior, read_body, select


def example():
    return (b"; *** IR Dump Before InstCombinePass on f ***\n"
            b"define i4 @f(i4 %x) {\nentry:\n %a = lshr i4 %x, %x\n ret i4 %a\n}\n"
            b"; *** IR Dump After InstCombinePass on f ***\n"
            b"define i4 @f(i4 %x) {\nentry:\n ret i4 0\n}\n")


def test_pairing():
    x=example()
    records=list(pairs(x+x))
    assert [(t,n,k)for t,n,k,_,_ in records]==[("InstCombinePass","f",1),("InstCombinePass","f",2)]
    origin,head,lines=read_body(records[0][3],"f")
    assert candidate("f",(("demo.c",1),head,lines))
    assert not candidate("f",(origin,head,lines))
    assert not candidate("f",(("demo.c",1),head,[l.replace(", %x",", 1") for l in lines]))
    for invalid in [x.split(b"; *** IR Dump After")[0],x.replace(b"on f",b"on g",1),
                    x.replace(b"Before",b"After"),x.replace(b"After InstCombine",b"After SROA"),
                    b"something\n"+x]:
        with pytest.raises(Skip):
            list(pairs(invalid))


def test_filter_and_preference():
    def entry(n,key,category="pass",unit="t.c"):
        return dict(id=str(n),pair=key,project="p",unit=unit,lhs="p",rhs="q",
                    first="v",second="w",kind=category)
    results=select([entry(0,"a"),entry(1,"a","driver"),entry(2,"b"),entry(3,"c",unit="old.c")],
                   {("p","t.c"):"t",("p","old.c"):"old"},({"old"},{"q"},{"v"},{"b"}))
    assert [r["decision"]for r in results]==["duplicate","keep","previous","file"]
    assert all(r["old_side"]==r["old_form"]==1 for r in results)


def test_pins():
    assert len(manifest())==87
    files,words,forms,keys=prior()
    assert (len(files),len(words),len(forms),len(keys))==(12885,958,798,130)
