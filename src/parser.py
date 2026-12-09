"""Iterative Pratt/shunting-yard parser for MBA expressions (no Python recursion)."""

from __future__ import annotations

import re
from typing import Dict, List, Optional, Tuple

from src.ir import ExprDAG

_TOKEN_RE = re.compile(
    r"\s*(?:"
    r"(?P<HEX>0[xX][0-9a-fA-F]+)"
    r"|(?P<DEC>[0-9]+)"
    r"|(?P<IDENT>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<OP2>\*\*|<<|>>|//)"
    r"|(?P<OP1>[+\-*&|^~()%])"
    r"|(?P<BAD>.)"
    r")"
)

# Precedence matching Python bitwise/arithmetic expression grammar (higher binds tighter):
# | (10) < ^ (20) < & (30) < <<,>> (40) < +,- (50) < *,//,% (60) < unary +,-,~ (70) < ** (80, right-assoc)
_BIN_PREC: Dict[str, Tuple[int, bool]] = {
    "|": (10, False),
    "^": (20, False),
    "&": (30, False),
    "<<": (40, False),
    ">>": (40, False),
    "+": (50, False),
    "-": (50, False),
    "*": (60, False),
    "//": (60, False),
    "%": (60, False),
    "**": (80, True),
}
_UNARY_PREC = 70

_BIN_TO_IR: Dict[str, str] = {
    "+": "ADD",
    "-": "SUB",
    "*": "MUL",
    "&": "AND",
    "|": "OR",
    "^": "XOR",
    "<<": "SHL",
    ">>": "LSHR",
    "//": "UDIV",
    "%": "UREM",
}


class ParseError(ValueError):
    """Raised when an expression cannot be parsed cleanly."""


def normalize_whitespace(expr: str) -> str:
    """Normalize whitespace for cross-dataset deduplication (DIRECTIVE_01 Revision C)."""
    return re.sub(r"\s+", "", expr)


def _eval_const_node(dag: ExprDAG, u: int) -> Optional[int]:
    """Evaluate a pure-constant node over Z (for constant exponents like x**2 or x**(1+1))."""
    nd = dag.nodes[u]
    if nd.op == "CONST":
        return nd.val
    if nd.op == "NEG":
        v = _eval_const_node(dag, nd.lhs)
        return None if v is None else -v
    if nd.op == "NOT":
        v = _eval_const_node(dag, nd.lhs)
        return None if v is None else ~v
    if nd.op in ("ADD", "SUB", "MUL"):
        a = _eval_const_node(dag, nd.lhs)
        b = _eval_const_node(dag, nd.rhs)
        if a is None or b is None:
            return None
        if nd.op == "ADD":
            return a + b
        if nd.op == "SUB":
            return a - b
        return a * b
    return None


def parse_expr(expr: str, var_names: Optional[List[str]] = None) -> ExprDAG:
    """Parse an MBA expression iteratively into an ExprDAG (safe on 300k+ char expressions)."""
    s = expr.strip()
    if not s:
        raise ParseError("Empty expression")

    dag = ExprDAG(var_names)
    # Operator stack entries: (kind, op_str, prec, right_assoc)
    # kind in {"LPAREN", "UNARY", "BIN"}
    ops: List[Tuple[str, str, int, bool]] = []
    vals: List[int] = []
    expect_operand = True

    def apply_top() -> None:
        kind, op, _, _ = ops.pop()
        if kind == "UNARY":
            if not vals:
                raise ParseError(f"Missing operand for unary {op}")
            a = vals.pop()
            if op == "+":
                vals.append(a)
            elif op == "-":
                if dag.nodes[a].op == "CONST":
                    vals.append(dag.const(-dag.nodes[a].val))
                else:
                    vals.append(dag.unary("NEG", a))
            elif op == "~":
                vals.append(dag.unary("NOT", a))
            else:
                raise ParseError(f"Unknown unary operator {op}")
        elif kind == "BIN":
            if len(vals) < 2:
                raise ParseError(f"Missing operands for binary {op}")
            r = vals.pop()
            l = vals.pop()
            if op == "**":
                exp_val = _eval_const_node(dag, r)
                if exp_val is None or exp_val < 0 or exp_val > 1024:
                    raise ParseError(f"Unsupported exponent in '**': {exp_val}")
                vals.append(dag.pow_const(l, exp_val))
            else:
                vals.append(dag.binary(_BIN_TO_IR[op], l, r))
        else:
            raise ParseError(f"Unexpected operator frame {kind}")

    pos = 0
    n = len(s)
    while pos < n:
        m = _TOKEN_RE.match(s, pos)
        if m is None:
            raise ParseError(f"Lexer failed at pos {pos}: {s[pos:pos+20]!r}")
        pos = m.end()
        kind = m.lastgroup
        tok = m.group(kind)

        if kind == "BAD":
            raise ParseError(f"Unexpected character {tok!r} at pos {m.start()}")

        if expect_operand:
            if kind == "HEX":
                vals.append(dag.const(int(tok, 16)))
                expect_operand = False
            elif kind == "DEC":
                vals.append(dag.const(int(tok, 10)))
                expect_operand = False
            elif kind == "IDENT":
                vals.append(dag.var(tok))
                expect_operand = False
            elif tok == "(":
                ops.append(("LPAREN", "(", 0, False))
                expect_operand = True
            elif tok in ("+", "-", "~"):
                # Unary operators bind looser than ** on the right, so push with _UNARY_PREC.
                ops.append(("UNARY", tok, _UNARY_PREC, True))
                expect_operand = True
            else:
                raise ParseError(f"Expected operand, got {tok!r} at pos {m.start()}")
        else:
            if tok == ")":
                while ops and ops[-1][0] != "LPAREN":
                    apply_top()
                if not ops or ops[-1][0] != "LPAREN":
                    raise ParseError(f"Unmatched ')' at pos {m.start()}")
                ops.pop()
                expect_operand = False
            elif tok in _BIN_PREC:
                prec, right_assoc = _BIN_PREC[tok]
                # Special Python rule: unary on the LEFT of ** binds looser than **,
                # i.e. -x**2 == -(x**2), which naturally holds because _UNARY_PREC (70) < 80!
                # And unary on the RIGHT of ** (x**-2) was pushed when expect_operand=True.
                while ops and ops[-1][0] != "LPAREN":
                    top_kind, _, top_prec, _ = ops[-1]
                    if top_prec > prec or (top_prec == prec and not right_assoc):
                        apply_top()
                    else:
                        break
                ops.append(("BIN", tok, prec, right_assoc))
                expect_operand = True
            else:
                raise ParseError(f"Expected operator or ')', got {tok!r} at pos {m.start()}")

    if expect_operand:
        raise ParseError("Expression ended while expecting an operand")
    while ops:
        if ops[-1][0] == "LPAREN":
            raise ParseError("Unmatched '('")
        apply_top()
    if len(vals) != 1:
        raise ParseError(f"Malformed expression: {len(vals)} residual values")

    dag.root = vals[0]
    return dag


def parse_pair(e1: str, e2: str) -> Tuple[ExprDAG, ExprDAG, List[str]]:
    """Parse a pair of expressions over a unified sorted variable table."""
    from src.ir import align_var_names

    d1 = parse_expr(e1)
    d2 = parse_expr(e2)
    return align_var_names(d1, d2)
