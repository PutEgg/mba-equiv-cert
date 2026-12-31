"""Sensitivity to renamed symbols, constants and braces in literals."""
from experiments.programs.stage_history import blocks, signatures, tag, tokens


def test_three_token_signatures():
    a = signatures(tokens(b"{ return (index >> 4) + index; }"))
    b = signatures(tokens(b"{/*comment*/ return (v >> 4) //n\n + v; }"))
    c = signatures(tokens(b"{return (v >> 6u) + v;}"))
    d = signatures(tokens(b"{return (v >> 6u) + w;}"))
    assert a[0] != b[0] and a[1] == b[1]
    assert a[1] != c[1] and a[2] == c[2] and a[2] != d[2]
    assert tag(a[2]) == tag(c[2])
    assert tokens(b"+= << >>= .5e-6 0x1p+7 ...") == [b"+=", b"<<", b">>=", b".5e-6", b"0x1p+7", b"..."]


def test_body_candidates():
    src=b'void f(void) { if (b) {return 1;} /* } */ const char *z = "})"; return 2;}'
    seq=tokens(src)[5:]
    inside=tokens(b"{return 1;}")
    found=list(blocks(src,{len(seq),len(inside)}))
    assert found==[signatures(inside),signatures(seq)]
