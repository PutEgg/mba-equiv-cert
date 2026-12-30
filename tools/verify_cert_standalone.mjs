#!/usr/bin/env node
/**
 * Standalone Unified MBA Equivalence Certificate & Proof-Tree Checker
 * (Node.js v20.12+ / v22+, ES Module, zero external dependencies).
 *
 * Implements the consolidated Revision 4 specification in docs/CERTIFICATE_FORMAT.md (Sections 1-10):
 *   - Strict UTF-8 (no BOM) & lossless BigInt JSON parsing with raw number lexical pre-scan
 *   - Standalone iterative expression lexer, Pratt/shunting-yard parser, and exact-Z evaluator
 *   - Iterative DAG cycle/orphan checker and CanonicalAstInterner structural matcher
 *   - Family 1 (Section 5): A6_CARRY_AUTOMATON_POTENTIAL
 *   - Family 2 (Section 6): RULE1_SYNTACTIC_MINTERM_POLY & RULE1_ATOM_SIMP_MINTERM_POLY
 *   - Family 3 (Section 7): RULE2_FALLING_FACTORIAL
 *   - Family 4 (Section 8): N1_LAYERED_SUBMODULE (version = 1, Howell-echelon invariant submodule)
 *   - Family 5 (Section 9): EQUATIONAL_PROOF_TREE (version = 1, canonical hash-consed TreeDag)
 *   - Public exports (Section 10.1):
 *       parseJsonLossless, evalConstGraphZ, parseStandalone, verifyCertificate, verifyCertOrTree
 *   - Single-certificate CLI (--obf --out --width --cert, all mandatory) & streaming --batch-jsonl
 */

import * as fs from "node:fs";
import * as zlib from "node:zlib";
import * as path from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";
import { once } from "node:events";
import { TextDecoder } from "node:util";

// ============================================================================
// Resource Limits & Operator Sets (CERTIFICATE_FORMAT.md §1, §2.3, §4, §8, §9)
// ============================================================================

const MAX_WIDTH = 4096;
const MAX_STREAM_VARS = 25;
const MAX_INT_DIGITS = 4096;
const MAX_CONST_BITS = 16384;
const MAX_CONST_ABS_BIG = 1n << BigInt(MAX_CONST_BITS);
const MAX_MONOMIAL_EXP = 2048;
const POLY_CAP = 200_000;
const MAX_DAG_NODE_ID = 1_000_000;

const MAX_TREE_RAW_NODES = 100_000;
const MAX_TREE_INTERNED_NODES = 200_000;
const MAX_STEP_NEW_NODES = 50_000;
const MAX_TOTAL_NEW_NODES = 150_000;
const MAX_PROOF_STEPS = 20_000;
const MAX_LEAF_EXPR_CHARS = 131_072;
const MAX_N1_VARS = 8;
const MAX_N1_LAYERS = 256;
const MAX_LAYER_BASIS = 4096;
const MAX_LAYER_GENS = 2048;
const MAX_COORD_LEN = 64;
const MAX_TRANS_TERMS = 8192;

const DELEGATED_CERT_TYPES = new Set([
  "A6_CARRY_AUTOMATON_POTENTIAL",
  "RULE1_SYNTACTIC_MINTERM_POLY",
  "RULE1_ATOM_SIMP_MINTERM_POLY",
  "RULE2_FALLING_FACTORIAL",
]);

const CERT_DAG_UNARY_OPS = new Set(["NEG", "NOT"]);
const CERT_DAG_BINARY_OPS = new Set([
  "ADD",
  "SUB",
  "MUL",
  "AND",
  "OR",
  "XOR",
  "SHL",
  "LSHR",
  "ROTL",
  "ROTR",
  "UDIV",
  "UREM",
]);

const PERMITTED_UNARY_OPS = new Set(["NEG", "NOT"]);
const PERMITTED_BINARY_OPS = new Set(["ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"]);
const PERMITTED_11_OPS = new Set([
  "VAR",
  "CONST",
  "NEG",
  "NOT",
  "ADD",
  "SUB",
  "MUL",
  "AND",
  "OR",
  "XOR",
  "SHL",
]);

const IDENT_EXACT_RE = /^[A-Za-z_][A-Za-z0-9_]*$/;

// ============================================================================
// Section 2: Strict UTF-8, JSON Types & Arbitrary-Precision Integer Helpers
// ============================================================================

function decodeUtf8StrictNoBom(buf) {
  if (buf.length >= 3 && buf[0] === 0xef && buf[1] === 0xbb && buf[2] === 0xbf) {
    throw new Error("[UTF8_INVALID] Leading UTF-8 BOM is forbidden");
  }
  const dec = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
  try {
    return dec.decode(buf);
  } catch (err) {
    throw new Error(
      `[UTF8_INVALID] Invalid UTF-8 byte sequence: ${err instanceof Error ? err.message : String(err)}`
    );
  }
}

function isExactIntSource(src) {
  const n = src.length;
  if (n === 0) return false;
  let i = 0;
  if (src.charCodeAt(0) === 45) {
    if (n === 1) return false;
    i = 1;
  }
  for (; i < n; i++) {
    const c = src.charCodeAt(i);
    if (c < 48 || c > 57) return false;
  }
  return true;
}

function jsonLosslessReviver(_key, val, ctx) {
  if (typeof val === "number") {
    const src = ctx && ctx.source;
    if (typeof src !== "string" || !isExactIntSource(src)) {
      throw new Error("[JSON_FLOAT] Floating-point JSON number token is forbidden");
    }
    const digitCount = src.charCodeAt(0) === 45 ? src.length - 1 : src.length;
    if (digitCount > MAX_INT_DIGITS) {
      throw new Error(`[INT_DIGITS] JSON integer digit count ${digitCount} exceeds ${MAX_INT_DIGITS}`);
    }
    return Number.isSafeInteger(val) ? (val === 0 ? 0 : val) : BigInt(src);
  }
  return val;
}

function scanRawJsonNumbers(text) {
  const n = text.length;
  let i = 0;
  let inString = false;
  while (i < n) {
    const ch = text.charCodeAt(i);
    if (inString) {
      if (ch === 92) {
        i += 2;
      } else if (ch === 34) {
        inString = false;
        i += 1;
      } else {
        i += 1;
      }
      continue;
    }
    if (ch === 34) {
      inString = true;
      i += 1;
      continue;
    }
    if (ch === 45 || (ch >= 48 && ch <= 57)) {
      let j = i + 1;
      while (j < n) {
        const c = text.charCodeAt(j);
        if (
          (c >= 48 && c <= 57) ||
          c === 43 ||
          c === 45 ||
          c === 46 ||
          c === 101 ||
          c === 69
        ) {
          j += 1;
        } else {
          break;
        }
      }
      let hasFloatChar = false;
      let digitCount = 0;
      for (let k = i; k < j; k++) {
        const c = text.charCodeAt(k);
        if (c === 46 || c === 101 || c === 69) {
          hasFloatChar = true;
        } else if (c >= 48 && c <= 57) {
          digitCount += 1;
        }
      }
      if (hasFloatChar) {
        throw new Error("[JSON_FLOAT] Floating-point JSON number token is forbidden");
      }
      if (digitCount > MAX_INT_DIGITS) {
        throw new Error(`[INT_DIGITS] JSON integer digit count ${digitCount} exceeds ${MAX_INT_DIGITS}`);
      }
      i = j;
      continue;
    }
    i += 1;
  }
}

export function parseJsonLossless(text) {
  if (typeof text !== "string") {
    throw new Error("JSON input must be a string");
  }
  if (text.length > 0 && text.charCodeAt(0) === 0xfeff) {
    throw new Error("[UTF8_INVALID] Leading UTF-8 BOM in JSON text");
  }
  scanRawJsonNumbers(text);
  return JSON.parse(text, jsonLosslessReviver);
}

function isPlainObject(v) {
  return v !== null && typeof v === "object" && !Array.isArray(v) && !ArrayBuffer.isView(v);
}

function isInt(v) {
  return (typeof v === "number" && Number.isSafeInteger(v)) || typeof v === "bigint";
}

function reqPlainObject(v, msg) {
  if (!isPlainObject(v)) throw new Error(msg);
  return v;
}

function reqArray(v, msg) {
  if (!Array.isArray(v)) throw new Error(msg);
  return v;
}

function reqString(v, msg) {
  if (typeof v !== "string") throw new Error(msg);
  return v;
}

function reqIdent(v, msg) {
  if (typeof v !== "string" || !IDENT_EXACT_RE.test(v)) {
    throw new Error(`[PARSE_ERROR] ${msg}`);
  }
  return v;
}

function reqIntBig(v, msg) {
  if (!isInt(v)) throw new Error(msg);
  return typeof v === "bigint" ? v : BigInt(v);
}

function reqSafeInt(v, msg) {
  if (typeof v === "number" && Number.isSafeInteger(v)) return v;
  if (typeof v === "bigint") {
    if (v >= -9007199254740991n && v <= 9007199254740991n) return Number(v);
    throw new Error(`${msg} (integer out of safe range)`);
  }
  throw new Error(msg);
}

function reqIntInRange(v, minNum, maxNum, msg) {
  if (minNum > maxNum) throw new Error(msg);
  if (typeof v === "number" && Number.isSafeInteger(v)) {
    if (v < minNum || v > maxNum) throw new Error(msg);
    return v;
  }
  if (typeof v === "bigint") {
    if (v < BigInt(minNum) || v > BigInt(maxNum)) throw new Error(msg);
    return Number(v);
  }
  throw new Error(msg);
}

function asciiCmp(a, b) {
  return a < b ? -1 : a > b ? 1 : 0;
}

function asciiSortedUnique(iter) {
  const s = new Set(iter);
  const arr = Array.from(s);
  arr.sort(asciiCmp);
  return arr;
}

function intSortedUnique(arrays) {
  const s = new Set();
  for (let i = 0; i < arrays.length; i++) {
    const a = arrays[i];
    for (let j = 0; j < a.length; j++) s.add(a[j]);
  }
  const out = Array.from(s);
  out.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  return out;
}

function numArraysEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function setsEqual(s1, s2) {
  if (s1.size !== s2.size) return false;
  for (const x of s1) {
    if (!s2.has(x)) return false;
  }
  return true;
}

function checkVarSubset(varSet, varToIdx, label) {
  for (const v of varSet) {
    if (!varToIdx.has(v)) {
      throw new Error(`${label} references undeclared variable '${v}'`);
    }
  }
}

function popcount32(x) {
  let v = x >>> 0;
  v = v - ((v >>> 1) & 0x55555555);
  v = (v & 0x33333333) + ((v >>> 2) & 0x33333333);
  return (((v + (v >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function popcountBigInt(nBig) {
  let x = nBig;
  let cnt = 0n;
  while (x > 0n) {
    cnt += BigInt(popcount32(Number(x & 0xffffffffn)));
    x >>= 32n;
  }
  return cnt;
}

function v2BigInt(cBig) {
  let t = cBig;
  let v = 0n;
  while ((t & 0xffffffffn) === 0n) {
    t >>= 32n;
    v += 32n;
  }
  const low32 = Number(t & 0xffffffffn) | 0;
  v += BigInt(31 - Math.clz32(low32 & -low32));
  return v;
}

// ============================================================================
// Section 3: Standalone Expression Grammar, Parser, & Constant Evaluator
// ============================================================================

class ParsedGraph {
  constructor() {
    this.nodes = [];
    this.intern = new Map();
    this.var_set = new Set();
    this.root = -1;
  }

  const(valBig) {
    const v = checkConstBig(typeof valBig === "bigint" ? valBig : BigInt(valBig));
    const key = `C:${v.toString()}`;
    const hit = this.intern.get(key);
    if (hit !== undefined) return hit;
    const id = this.nodes.length;
    this.nodes.push({ op: "CONST", val: v, name: null, lhs: -1, rhs: -1 });
    this.intern.set(key, id);
    return id;
  }

  var(name) {
    this.var_set.add(name);
    const key = `V:${name}`;
    const hit = this.intern.get(key);
    if (hit !== undefined) return hit;
    const id = this.nodes.length;
    this.nodes.push({ op: "VAR", val: 0n, name, lhs: -1, rhs: -1 });
    this.intern.set(key, id);
    return id;
  }

  unary(op, a) {
    const key = `U:${op}:${a}`;
    const hit = this.intern.get(key);
    if (hit !== undefined) return hit;
    const id = this.nodes.length;
    this.nodes.push({ op, val: 0n, name: null, lhs: a, rhs: -1 });
    this.intern.set(key, id);
    return id;
  }

  binary(op, l, r) {
    const key = `B:${op}:${l},${r}`;
    const hit = this.intern.get(key);
    if (hit !== undefined) return hit;
    const id = this.nodes.length;
    this.nodes.push({ op, val: 0n, name: null, lhs: l, rhs: r });
    this.intern.set(key, id);
    return id;
  }
}

function checkConstBig(vBig) {
  if (vBig >= MAX_CONST_ABS_BIG || vBig <= -MAX_CONST_ABS_BIG) {
    throw new Error(`[CONST_OVERFLOW] Constant integer exceeds ${MAX_CONST_BITS} bits`);
  }
  return vBig;
}

function validateShlShiftZ(svBig, width) {
  if (svBig === null || typeof svBig !== "bigint") {
    throw new Error("[SHIFT_RANGE] Non-constant SHL shift amount");
  }
  const maxShift = (1n << BigInt(width)) - 1n;
  if (svBig < 0n || svBig > maxShift) {
    throw new Error(`[SHIFT_RANGE] SHL shift count out of range [0, 2^${width} - 1]`);
  }
  return svBig;
}

function evalShlConstBig(va, vb, width) {
  const sb = validateShlShiftZ(vb, width);
  if (va === null) return null;
  if (va === 0n) return 0n;
  if (sb >= BigInt(MAX_CONST_BITS)) {
    throw new Error(`[CONST_OVERFLOW] Constant SHL shift exceeds ${MAX_CONST_BITS} bits`);
  }
  const absA = va < 0n ? -va : va;
  if (absA >= MAX_CONST_ABS_BIG >> sb) {
    throw new Error(`[CONST_OVERFLOW] Constant SHL result exceeds ${MAX_CONST_BITS} bits`);
  }
  return checkConstBig(va << sb);
}

function evalConstOpZ(op, va, vb) {
  switch (op) {
    case "ADD":
      return checkConstBig(va + vb);
    case "SUB":
      return checkConstBig(va - vb);
    case "MUL":
      return checkConstBig(va * vb);
    case "AND":
      return checkConstBig(va & vb);
    case "OR":
      return checkConstBig(va | vb);
    case "XOR":
      return checkConstBig(va ^ vb);
    default:
      return null;
  }
}

export function evalConstGraphZ(g, startNode, width = 64, memo = new Map()) {
  const w = reqIntInRange(
    width,
    1,
    MAX_WIDTH,
    `[WIDTH_LIMIT] width out of range [1, ${MAX_WIDTH}]`
  );
  if (memo.has(startNode)) return memo.get(startNode);
  const stack = [startNode];
  const state = new Map(); // 0/undef: enter, 1: post-children

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    if (memo.has(u)) {
      stack.pop();
      continue;
    }
    const nd = g.nodes[u];
    const op = nd.op;

    if (op === "CONST") {
      memo.set(u, checkConstBig(nd.val));
      stack.pop();
      continue;
    }
    if (op === "VAR") {
      memo.set(u, null);
      stack.pop();
      continue;
    }
    if (op === "NEG" || op === "NOT") {
      if (!state.has(u)) {
        state.set(u, 1);
        if (!memo.has(nd.lhs)) stack.push(nd.lhs);
      } else {
        stack.pop();
        const va = memo.get(nd.lhs);
        memo.set(u, va === null ? null : checkConstBig(op === "NEG" ? -va : ~va));
      }
      continue;
    }
    if (PERMITTED_BINARY_OPS.has(op)) {
      if (!state.has(u)) {
        state.set(u, 1);
        if (!memo.has(nd.rhs)) stack.push(nd.rhs);
        if (!memo.has(nd.lhs)) stack.push(nd.lhs);
      } else {
        stack.pop();
        const va = memo.get(nd.lhs);
        const vb = memo.get(nd.rhs);
        if (op === "SHL") {
          memo.set(u, evalShlConstBig(va, vb, w));
        } else {
          memo.set(u, va === null || vb === null ? null : evalConstOpZ(op, va, vb));
        }
      }
      continue;
    }
    memo.set(u, null);
    stack.pop();
  }
  return memo.get(startNode);
}

function evalPowExpZ(g, startNode) {
  const memo = new Map();
  const stack = [startNode];
  const state = new Map();

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    if (memo.has(u)) {
      stack.pop();
      continue;
    }
    const nd = g.nodes[u];
    const op = nd.op;

    if (op === "CONST") {
      memo.set(u, checkConstBig(nd.val));
      stack.pop();
      continue;
    }
    if (op === "NEG" || op === "NOT") {
      if (!state.has(u)) {
        state.set(u, 1);
        if (!memo.has(nd.lhs)) stack.push(nd.lhs);
      } else {
        stack.pop();
        const va = memo.get(nd.lhs);
        memo.set(u, va === null ? null : checkConstBig(op === "NEG" ? -va : ~va));
      }
      continue;
    }
    if (op === "ADD" || op === "SUB" || op === "MUL") {
      if (!state.has(u)) {
        state.set(u, 1);
        if (!memo.has(nd.rhs)) stack.push(nd.rhs);
        if (!memo.has(nd.lhs)) stack.push(nd.lhs);
      } else {
        stack.pop();
        const va = memo.get(nd.lhs);
        const vb = memo.get(nd.rhs);
        memo.set(u, va === null || vb === null ? null : evalConstOpZ(op, va, vb));
      }
      continue;
    }
    memo.set(u, null);
    stack.pop();
  }
  return memo.get(startNode);
}

const BIN_OP_INFO = new Map([
  ["|", { prec: 10, rightAssoc: false, name: "OR" }],
  ["^", { prec: 20, rightAssoc: false, name: "XOR" }],
  ["&", { prec: 30, rightAssoc: false, name: "AND" }],
  ["<<", { prec: 40, rightAssoc: false, name: "SHL" }],
  [">>", { prec: 40, rightAssoc: false, name: "LSHR" }],
  ["+", { prec: 50, rightAssoc: false, name: "ADD" }],
  ["-", { prec: 50, rightAssoc: false, name: "SUB" }],
  ["*", { prec: 60, rightAssoc: false, name: "MUL" }],
  ["//", { prec: 60, rightAssoc: false, name: "UDIV" }],
  ["%", { prec: 60, rightAssoc: false, name: "UREM" }],
  ["**", { prec: 80, rightAssoc: true, name: "**" }],
]);

const WS_RE = /[ \t\r\n]+/y;
const HEX_RE = /0[xX][0-9a-fA-F]+/y;
const DEC_RE = /[0-9]+/y;
const IDENT_RE = /[A-Za-z_][A-Za-z0-9_]*/y;
const OP2_RE = /\*\*|<<|>>|\/\//y;
const OP1_RE = /[+\-*&|^~()%]/y;

function trimAsciiWs(str) {
  let start = 0;
  let end = str.length;
  while (start < end) {
    const c = str.charCodeAt(start);
    if (c === 32 || c === 9 || c === 10 || c === 13) start++;
    else break;
  }
  while (end > start) {
    const c = str.charCodeAt(end - 1);
    if (c === 32 || c === 9 || c === 10 || c === 13) end--;
    else break;
  }
  return str.slice(start, end);
}

function applyParserOp(g, vals, frame, width, constMemo) {
  if (frame.kind === "U") {
    if (vals.length < 1) throw new Error("[PARSE_ERROR] Expression parse error: missing unary operand");
    const a = vals.pop();
    if (frame.op === "+") {
      vals.push(a);
    } else if (frame.op === "-") {
      const nd = g.nodes[a];
      if (nd.op === "CONST") {
        vals.push(g.const(-nd.val));
      } else {
        vals.push(g.unary("NEG", a));
      }
    } else if (frame.op === "~") {
      vals.push(g.unary("NOT", a));
    } else {
      throw new Error(`[PARSE_ERROR] Unknown unary operator: ${frame.op}`);
    }
    return;
  }

  if (frame.kind === "B") {
    if (vals.length < 2) throw new Error("[PARSE_ERROR] Expression parse error: missing binary operand");
    const r = vals.pop();
    const l = vals.pop();
    if (frame.op === "<<") {
      const sv = evalConstGraphZ(g, r, width, constMemo);
      validateShlShiftZ(sv, width);
      vals.push(g.binary("SHL", l, r));
    } else if (frame.op === "**") {
      const ev = evalPowExpZ(g, r);
      if (ev === null || ev < 0n || ev > 1024n) {
        throw new Error("[PARSE_ERROR] Unsupported exponent");
      }
      if (ev === 0n) {
        vals.push(g.const(1n));
      } else if (ev === 1n) {
        vals.push(l);
      } else {
        let acc = -1;
        let cur = l;
        let e = Number(ev);
        while (e > 0) {
          if ((e & 1) === 1) {
            acc = acc === -1 ? cur : g.binary("MUL", acc, cur);
          }
          e >>= 1;
          if (e > 0) {
            cur = g.binary("MUL", cur, cur);
          }
        }
        vals.push(acc);
      }
    } else {
      vals.push(g.binary(frame.name, l, r));
    }
    return;
  }

  throw new Error("[PARSE_ERROR] Internal parser frame error");
}

export function parseStandalone(rawExpr, width = 64) {
  if (typeof rawExpr !== "string") {
    throw new Error("[PARSE_ERROR] Expression must be a string");
  }
  if (rawExpr.length > 0 && rawExpr.charCodeAt(0) === 0xfeff) {
    throw new Error("[UTF8_INVALID] Leading UTF-8 BOM in expression");
  }
  const w = reqIntInRange(width, 1, MAX_WIDTH, `[WIDTH_LIMIT] width out of range [1, ${MAX_WIDTH}]`);
  const s = trimAsciiWs(rawExpr);
  if (s.length === 0) {
    throw new Error("[PARSE_ERROR] Empty expression");
  }

  const g = new ParsedGraph();
  const vals = [];
  const ops = [];
  const constMemo = new Map();
  let expectOperand = true;
  let pos = 0;
  const len = s.length;

  while (pos < len) {
    WS_RE.lastIndex = pos;
    if (WS_RE.test(s)) {
      pos = WS_RE.lastIndex;
      if (pos >= len) break;
    }

    let kind = 0; // 1:CONST, 2:IDENT, 3:OP
    let tok = "";
    let constVal = 0n;

    HEX_RE.lastIndex = pos;
    let m = HEX_RE.exec(s);
    if (m !== null) {
      kind = 1;
      tok = m[0];
      if (tok.length - 2 > MAX_INT_DIGITS) {
        throw new Error(`[INT_DIGITS] Hex literal length ${tok.length - 2} exceeds ${MAX_INT_DIGITS}`);
      }
      constVal = BigInt(tok);
      pos = HEX_RE.lastIndex;
    } else {
      DEC_RE.lastIndex = pos;
      m = DEC_RE.exec(s);
      if (m !== null) {
        kind = 1;
        tok = m[0];
        if (tok.length > MAX_INT_DIGITS) {
          throw new Error(`[INT_DIGITS] Decimal literal length ${tok.length} exceeds ${MAX_INT_DIGITS}`);
        }
        constVal = BigInt(tok);
        pos = DEC_RE.lastIndex;
      } else {
        IDENT_RE.lastIndex = pos;
        m = IDENT_RE.exec(s);
        if (m !== null) {
          kind = 2;
          tok = m[0];
          pos = IDENT_RE.lastIndex;
        } else {
          OP2_RE.lastIndex = pos;
          m = OP2_RE.exec(s);
          if (m !== null) {
            kind = 3;
            tok = m[0];
            pos = OP2_RE.lastIndex;
          } else {
            OP1_RE.lastIndex = pos;
            m = OP1_RE.exec(s);
            if (m !== null) {
              kind = 3;
              tok = m[0];
              pos = OP1_RE.lastIndex;
            } else {
              throw new Error(`[PARSE_ERROR] Unexpected character in expression at position ${pos}`);
            }
          }
        }
      }
    }

    if (expectOperand) {
      if (kind === 1) {
        vals.push(g.const(constVal));
        expectOperand = false;
      } else if (kind === 2) {
        vals.push(g.var(tok));
        expectOperand = false;
      } else if (tok === "(") {
        ops.push({ kind: "LP", op: "(", prec: 0, rightAssoc: false, name: null });
      } else if (tok === "+" || tok === "-" || tok === "~") {
        ops.push({ kind: "U", op: tok, prec: 70, rightAssoc: true, name: null });
      } else {
        throw new Error(`[PARSE_ERROR] Unexpected token '${tok}' when expecting operand`);
      }
    } else {
      if (kind !== 3) {
        throw new Error(`[PARSE_ERROR] Unexpected token '${tok}' when expecting binary operator or ')'`);
      }
      if (tok === ")") {
        let foundLp = false;
        while (ops.length > 0) {
          const top = ops.pop();
          if (top.kind === "LP") {
            foundLp = true;
            break;
          }
          applyParserOp(g, vals, top, w, constMemo);
        }
        if (!foundLp) {
          throw new Error("[PARSE_ERROR] Unmatched ')'");
        }
      } else {
        const info = BIN_OP_INFO.get(tok);
        if (info === undefined) {
          throw new Error(`[PARSE_ERROR] Unexpected operator '${tok}' in binary position`);
        }
        while (ops.length > 0) {
          const top = ops[ops.length - 1];
          if (top.kind === "LP") break;
          if (top.prec > info.prec || (top.prec === info.prec && !info.rightAssoc)) {
            ops.pop();
            applyParserOp(g, vals, top, w, constMemo);
          } else {
            break;
          }
        }
        ops.push({
          kind: "B",
          op: tok,
          prec: info.prec,
          rightAssoc: info.rightAssoc,
          name: info.name,
        });
        expectOperand = true;
      }
    }
  }

  if (expectOperand) {
    throw new Error("[PARSE_ERROR] Expression truncated");
  }

  while (ops.length > 0) {
    const top = ops.pop();
    if (top.kind === "LP") {
      throw new Error("[PARSE_ERROR] Unmatched '('");
    }
    applyParserOp(g, vals, top, w, constMemo);
  }

  if (vals.length !== 1) {
    throw new Error("[PARSE_ERROR] Malformed expression: operand stack imbalance");
  }
  g.root = vals[0];
  return g;
}

function reachablePostOrderGraph(g, root) {
  const n = g.nodes.length;
  const state = new Uint8Array(n); // 0: unvisited, 1: expanded, 2: done
  const stack = [root];
  const topo = [];

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const st = state[u];
    if (st === 0) {
      state[u] = 1;
      const nd = g.nodes[u];
      if (nd.rhs >= 0 && state[nd.rhs] === 0) stack.push(nd.rhs);
      if (nd.lhs >= 0 && state[nd.lhs] === 0) stack.push(nd.lhs);
    } else {
      stack.pop();
      if (st === 1) {
        state[u] = 2;
        topo.push(u);
      }
    }
  }
  return topo;
}

function checkGraphPermitted11Ops(g) {
  const topo = reachablePostOrderGraph(g, g.root);
  for (let i = 0; i < topo.length; i++) {
    const op = g.nodes[topo[i]].op;
    if (!PERMITTED_11_OPS.has(op)) {
      throw new Error(`[UNSUPPORTED_OP] Disallowed operator '${op}' in expression`);
    }
  }
  return topo;
}

// ============================================================================
// Section 4: Certificate DAG Validation & Canonical AST Matching
// ============================================================================

class CanonicalAstInterner {
  constructor() {
    this.map = new Map();
    this.constVals = []; // id -> BigInt | null
  }

  _alloc(key, constVal) {
    const hit = this.map.get(key);
    if (hit !== undefined) return hit;
    const id = this.constVals.length;
    this.constVals.push(constVal);
    this.map.set(key, id);
    return id;
  }

  internVar(name) {
    return this._alloc(`V:${name}`, null);
  }

  internConst(val) {
    const v = typeof val === "bigint" ? val : BigInt(val);
    return this._alloc(`C:${v.toString()}`, v);
  }

  internUnary(op, childId) {
    if (op === "NEG") {
      const cv = this.constVals[childId];
      if (cv !== null && cv !== undefined) {
        return this.internConst(-cv);
      }
    }
    return this._alloc(`U:${op}:${childId}`, null);
  }

  internBinary(op, lhsId, rhsId) {
    return this._alloc(`B:${op}:${lhsId},${rhsId}`, null);
  }
}

function canonicalAstKeyGraph(g, root, interner, memo = new Map()) {
  if (memo.has(root)) return memo.get(root);
  const topo = reachablePostOrderGraph(g, root);
  for (let i = 0; i < topo.length; i++) {
    const u = topo[i];
    if (memo.has(u)) continue;
    const nd = g.nodes[u];
    let cid;
    if (nd.op === "VAR") {
      cid = interner.internVar(nd.name);
    } else if (nd.op === "CONST") {
      cid = interner.internConst(nd.val);
    } else if (nd.lhs >= 0 && nd.rhs === -1) {
      cid = interner.internUnary(nd.op, memo.get(nd.lhs));
    } else {
      cid = interner.internBinary(nd.op, memo.get(nd.lhs), memo.get(nd.rhs));
    }
    memo.set(u, cid);
  }
  return memo.get(root);
}

function evalCertDagConstZ(nodeMap, startNode, width, memo) {
  if (memo.has(startNode)) return memo.get(startNode);
  const stack = [startNode];
  const state = new Map();

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    if (memo.has(u)) {
      stack.pop();
      continue;
    }
    const nd = nodeMap.get(u);
    const op = nd.op;

    if (op === "CONST") {
      memo.set(u, checkConstBig(nd.val));
      stack.pop();
      continue;
    }
    if (op === "VAR") {
      memo.set(u, null);
      stack.pop();
      continue;
    }
    if (op === "NEG" || op === "NOT") {
      if (!state.has(u)) {
        state.set(u, 1);
        if (!memo.has(nd.lhs)) stack.push(nd.lhs);
      } else {
        stack.pop();
        const va = memo.get(nd.lhs);
        memo.set(u, va === null ? null : checkConstBig(op === "NEG" ? -va : ~va));
      }
      continue;
    }
    if (PERMITTED_BINARY_OPS.has(op)) {
      if (!state.has(u)) {
        state.set(u, 1);
        if (!memo.has(nd.rhs)) stack.push(nd.rhs);
        if (!memo.has(nd.lhs)) stack.push(nd.lhs);
      } else {
        stack.pop();
        const va = memo.get(nd.lhs);
        const vb = memo.get(nd.rhs);
        if (op === "SHL") {
          memo.set(u, evalShlConstBig(va, vb, width));
        } else {
          memo.set(u, va === null || vb === null ? null : evalConstOpZ(op, va, vb));
        }
      }
      continue;
    }
    memo.set(u, null);
    stack.pop();
  }
  return memo.get(startNode);
}

function parseCertDagAndMatch(certDag, varNames, expectedGraph, width, restrict11Ops = false) {
  reqPlainObject(certDag, "cert_dag must be an object");
  const root = reqIntInRange(
    certDag.root,
    0,
    MAX_DAG_NODE_ID,
    `[NODE_ID_RANGE] cert_dag.root must be an integer in [0, ${MAX_DAG_NODE_ID}]`
  );
  const rawNodes = reqArray(certDag.nodes, "cert_dag.nodes must be an array");
  if (rawNodes.length === 0) {
    throw new Error("cert_dag.nodes must be non-empty");
  }

  const nodeMap = new Map();
  for (let i = 0; i < rawNodes.length; i++) {
    const nd = reqPlainObject(rawNodes[i], "cert_dag node must be an object");
    const id = reqIntInRange(
      nd.id,
      0,
      MAX_DAG_NODE_ID,
      `[NODE_ID_RANGE] cert_dag node.id must be an integer in [0, ${MAX_DAG_NODE_ID}]`
    );
    if (nodeMap.has(id)) {
      throw new Error(`Duplicate node id ${id} in cert_dag`);
    }
    const op = reqString(nd.op, "cert_dag node.op must be a string");
    nodeMap.set(id, { raw: nd, id, op, lhs: -1, rhs: -1, val: 0n });
  }

  if (!nodeMap.has(root)) {
    throw new Error("cert_dag.root not found in cert_dag.nodes");
  }

  const allowedBinaryOps = restrict11Ops ? PERMITTED_BINARY_OPS : CERT_DAG_BINARY_OPS;
  const visitState = new Map(); // id -> 1 (visiting) | 2 (visited)
  const stack = [root];
  const topo = [];
  const nVars = varNames.length;

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const st = visitState.get(u) ?? 0;

    if (st === 0) {
      const entry = nodeMap.get(u);
      const raw = entry.raw;
      const op = entry.op;

      if (op === "VAR") {
        entry.lhs = reqIntInRange(raw.lhs, 0, nVars - 1, "Invalid VAR lhs index in cert_dag");
        visitState.set(u, 2);
        topo.push(u);
        stack.pop();
      } else if (op === "CONST") {
        entry.val = checkConstBig(reqIntBig(raw.val, "Invalid CONST val in cert_dag"));
        visitState.set(u, 2);
        topo.push(u);
        stack.pop();
      } else if (CERT_DAG_UNARY_OPS.has(op)) {
        const lhs = reqIntInRange(
          raw.lhs,
          0,
          MAX_DAG_NODE_ID,
          `[NODE_ID_RANGE] Invalid ${op} lhs in cert_dag`
        );
        if (!nodeMap.has(lhs)) {
          throw new Error(`Missing child ${lhs} in cert_dag`);
        }
        entry.lhs = lhs;
        visitState.set(u, 1);
        const cs = visitState.get(lhs) ?? 0;
        if (cs === 1) throw new Error("Cycle detected in cert_dag");
        if (cs === 0) stack.push(lhs);
      } else if (allowedBinaryOps.has(op)) {
        const lhs = reqIntInRange(
          raw.lhs,
          0,
          MAX_DAG_NODE_ID,
          `[NODE_ID_RANGE] Invalid ${op} lhs in cert_dag`
        );
        const rhs = reqIntInRange(
          raw.rhs,
          0,
          MAX_DAG_NODE_ID,
          `[NODE_ID_RANGE] Invalid ${op} rhs in cert_dag`
        );
        if (!nodeMap.has(lhs) || !nodeMap.has(rhs)) {
          throw new Error(`Missing binary child in cert_dag for node ${u}`);
        }
        entry.lhs = lhs;
        entry.rhs = rhs;
        visitState.set(u, 1);
        const rs = visitState.get(rhs) ?? 0;
        if (rs === 1) throw new Error("Cycle detected in cert_dag");
        if (rs === 0) stack.push(rhs);
        const ls = visitState.get(lhs) ?? 0;
        if (ls === 1) throw new Error("Cycle detected in cert_dag");
        if (ls === 0) stack.push(lhs);
      } else {
        throw new Error(`[UNSUPPORTED_OP] Unsupported operator '${op}' in cert_dag`);
      }
    } else if (st === 1) {
      visitState.set(u, 2);
      topo.push(u);
      stack.pop();
    } else {
      stack.pop();
    }
  }

  if (topo.length !== nodeMap.size) {
    throw new Error("Orphan nodes detected in cert_dag");
  }

  const shlMemo = new Map();
  for (let i = 0; i < topo.length; i++) {
    const nd = nodeMap.get(topo[i]);
    if (nd.op === "SHL") {
      validateShlShiftZ(evalCertDagConstZ(nodeMap, nd.rhs, width, shlMemo), width);
    }
  }

  const interner = new CanonicalAstInterner();
  const certKeys = new Map();
  for (let i = 0; i < topo.length; i++) {
    const u = topo[i];
    const nd = nodeMap.get(u);
    let k;
    if (nd.op === "VAR") {
      k = interner.internVar(varNames[nd.lhs]);
    } else if (nd.op === "CONST") {
      k = interner.internConst(nd.val);
    } else if (CERT_DAG_UNARY_OPS.has(nd.op)) {
      k = interner.internUnary(nd.op, certKeys.get(nd.lhs));
    } else {
      k = interner.internBinary(nd.op, certKeys.get(nd.lhs), certKeys.get(nd.rhs));
    }
    certKeys.set(u, k);
  }

  const expKey = canonicalAstKeyGraph(expectedGraph, expectedGraph.root, interner);
  if (certKeys.get(root) !== expKey) {
    throw new Error("cert_dag canonical AST does not match parsed expression");
  }

  return { nodeMap, topo };
}

// ============================================================================
// Section 5: Family 1 — A6_CARRY_AUTOMATON_POTENTIAL & Shared Atom Helpers
// ============================================================================

function projTable(sub, sup) {
  const kSup = sup.length;
  if (kSup > MAX_STREAM_VARS) {
    throw new Error(`[STREAM_VARS] Stream count ${kSup} exceeds ${MAX_STREAM_VARS}`);
  }
  const S = 1 << kSup;
  const proj = new Int32Array(S);
  const kSub = sub.length;
  if (kSub === 0) return proj;

  let subPtr = 0;
  for (let b = 0; b < kSup; b++) {
    let add = 0;
    const sv = sup[b];
    if (subPtr < kSub && sub[subPtr] < sv) {
      throw new Error("Stream projection failed: sub is not a subset of sup");
    }
    if (subPtr < kSub && sub[subPtr] === sv) {
      add = 1 << subPtr;
      subPtr++;
    }
    const half = 1 << b;
    if (add !== 0) {
      for (let m = 0; m < half; m++) {
        proj[half | m] = proj[m] | add;
      }
    } else {
      for (let m = 0; m < half; m++) {
        proj[half | m] = proj[m];
      }
    }
  }
  if (subPtr !== kSub) {
    throw new Error("Stream projection failed: sub is not a subset of sup");
  }
  return proj;
}

function atomBit(at, layer, q, sigSub) {
  const words = at.outsWords[layer];
  return (words[q * at.nWords + (sigSub >>> 5)] >>> (sigSub & 31)) & 1;
}

function shlStateKey(qb, bufBig) {
  if (bufBig < 1048576n && qb >= -1 && qb < 4194300) {
    return (qb + 1) * 1048576 + Number(bufBig);
  }
  return `${qb}:${bufBig.toString()}`;
}

function computeMixedRadixInfo(radices) {
  let prod = 1;
  for (let i = 0; i < radices.length; i++) {
    const r = radices[i];
    if (r < 1 || r > 67108864) {
      return { canPack: false, prod: -1 };
    }
    const next = prod * r;
    if (next > 67108864) {
      return { canPack: false, prod: -1 };
    }
    prod = next;
  }
  return { canPack: true, prod };
}

function carryDetKey(canPack, radices, qt, carryBig) {
  if (canPack) {
    let qtIdx = 0;
    for (let k = 0; k < radices.length; k++) {
      qtIdx = qtIdx * radices[k] + qt[k];
    }
    if (carryBig < 67108864n) {
      return qtIdx * 67108864 + Number(carryBig);
    }
    return `${qtIdx}:${carryBig.toString()}`;
  }
  return `${qt.join(",")}:${carryBig.toString()}`;
}

function verifyAtomsAndDerivations(rawAtoms, rawDerivs, nVars, maxW) {
  reqArray(rawAtoms, "atoms must be an array");
  reqArray(rawDerivs, "derivations must be an array");

  const nAtoms = rawAtoms.length;
  const atoms = new Array(nAtoms);

  // Step A: Validate atoms
  for (let idx = 0; idx < nAtoms; idx++) {
    const a = reqPlainObject(rawAtoms[idx], `atoms[${idx}] must be an object`);
    const aid = reqSafeInt(a.id, `atoms[${idx}].id must be an integer`);
    if (aid !== idx) {
      throw new Error(`atoms[${idx}].id mismatch: expected ${idx}, got ${aid}`);
    }
    const aw = reqIntInRange(a.width, 1, maxW, `atoms[${idx}].width out of range [1, ${maxW}]`);

    const rawStreams = reqArray(a.streams, `atoms[${idx}].streams must be an array`);
    const k = rawStreams.length;
    if (k > MAX_STREAM_VARS) {
      throw new Error(`[STREAM_VARS] atoms[${idx}] has too many streams (${k})`);
    }
    const streams = new Array(k);
    let prevStream = -1;
    for (let j = 0; j < k; j++) {
      const sv = reqIntInRange(
        rawStreams[j],
        0,
        nVars - 1,
        `atoms[${idx}].streams[${j}] out of range`
      );
      if (sv <= prevStream) {
        throw new Error(`atoms[${idx}].streams must be strictly increasing`);
      }
      streams[j] = sv;
      prevStream = sv;
    }

    const S = 1 << k;
    const maxOm = (1n << BigInt(S)) - 1n;
    const nWords = Math.max(1, (S + 31) >>> 5);

    const rawOuts = reqArray(a.outs, `atoms[${idx}].outs must be an array`);
    if (rawOuts.length !== aw) {
      throw new Error(`atoms[${idx}].outs length mismatch`);
    }

    const outs = new Array(aw);
    const outsWords = new Array(aw);
    let isStateless = true;

    for (let i = 0; i < aw; i++) {
      const row = reqArray(rawOuts[i], `atoms[${idx}].outs[${i}] must be an array`);
      const nStates = row.length;
      if (nStates < 1) {
        throw new Error(`atoms[${idx}].outs[${i}] must be non-empty`);
      }
      if (i === 0 && nStates !== 1) {
        throw new Error(`atoms[${idx}].outs[0] must have exactly 1 initial state`);
      }
      if (nStates !== 1) isStateless = false;

      const bigRow = new Array(nStates);
      const wordRow = new Uint32Array(nStates * nWords);
      for (let q = 0; q < nStates; q++) {
        const om = reqIntBig(row[q], `atoms[${idx}].outs[${i}][${q}] must be an integer`);
        if (om < 0n || om > maxOm) {
          throw new Error(`atoms[${idx}].outs[${i}][${q}] out of range [0, 2^S - 1]`);
        }
        bigRow[q] = om;
        const base = q * nWords;
        if (nWords === 1) {
          wordRow[base] = Number(om) >>> 0;
        } else {
          let tmp = om;
          for (let wIdx = 0; wIdx < nWords && tmp > 0n; wIdx++) {
            wordRow[base + wIdx] = Number(tmp & 0xffffffffn) >>> 0;
            tmp >>= 32n;
          }
        }
      }
      outs[i] = bigRow;
      outsWords[i] = wordRow;
    }

    const rawNexts = reqArray(a.nexts, `atoms[${idx}].nexts must be an array`);
    const expNextLen = Math.max(0, aw - 1);
    if (rawNexts.length !== expNextLen) {
      throw new Error(`atoms[${idx}].nexts length mismatch`);
    }
    const nexts = new Array(expNextLen);
    for (let i = 0; i < expNextLen; i++) {
      const nStatesCur = outs[i].length;
      const nStatesNext = outs[i + 1].length;
      const layerNext = reqArray(rawNexts[i], `atoms[${idx}].nexts[${i}] must be an array`);
      if (layerNext.length !== nStatesCur) {
        throw new Error(`atoms[${idx}].nexts[${i}] length must equal outs[${i}] length`);
      }
      const typedLayer = new Array(nStatesCur);
      for (let q = 0; q < nStatesCur; q++) {
        const tr = reqArray(layerNext[q], `atoms[${idx}].nexts[${i}][${q}] must be an array`);
        if (tr.length !== S) {
          throw new Error(`atoms[${idx}].nexts[${i}][${q}] length must equal S=${S}`);
        }
        const tArr = new Int32Array(S);
        for (let sig = 0; sig < S; sig++) {
          tArr[sig] = reqIntInRange(
            tr[sig],
            0,
            nStatesNext - 1,
            `atoms[${idx}].nexts[${i}][${q}][${sig}] target out of range`
          );
        }
        typedLayer[q] = tArr;
      }
      nexts[i] = typedLayer;
    }

    const isConst = k === 0 && isStateless;
    let constVal = 0n;
    if (isConst) {
      for (let i = 0; i < aw; i++) {
        if ((outs[i][0] & 1n) === 1n) {
          constVal |= 1n << BigInt(i);
        }
      }
    }

    atoms[idx] = {
      id: idx,
      width: aw,
      streams,
      S,
      nWords,
      outs,
      outsWords,
      nexts,
      is_stateless: isStateless,
      is_const: isConst,
      const_val: constVal,
    };
  }

  // Step B: Validate derivations
  const verifiedAtomFlags = new Uint8Array(nAtoms);
  let verifiedAtomCount = 0;
  const derivs = new Array(rawDerivs.length);

  for (let did = 0; did < rawDerivs.length; did++) {
    const d = reqPlainObject(rawDerivs[did], `derivations[${did}] must be an object`);
    const declDid = reqSafeInt(d.deriv_id, `derivations[${did}].deriv_id must be an integer`);
    if (declDid !== did) {
      throw new Error(`derivations[${did}].deriv_id mismatch`);
    }
    const aid = reqIntInRange(
      d.atom_id,
      0,
      nAtoms - 1,
      `derivations[${did}].atom_id out of range`
    );
    const outA = atoms[aid];
    const kind = reqString(d.kind, `derivations[${did}].kind must be a string`);

    if (kind === "VAR") {
      const stream = reqIntInRange(
        d.stream,
        0,
        nVars - 1,
        `VAR derivation ${did} stream out of range`
      );
      const dw = reqSafeInt(d.width, `VAR derivation ${did} width must be an integer`);
      if (dw !== outA.width) throw new Error(`VAR derivation ${did} width mismatch`);
      if (outA.streams.length !== 1 || outA.streams[0] !== stream) {
        throw new Error(`VAR derivation ${did} streams mismatch`);
      }
      for (let i = 0; i < dw; i++) {
        if (outA.outs[i].length !== 1 || outA.outs[i][0] !== 2n) {
          throw new Error(`VAR derivation ${did} outs[${i}] mismatch`);
        }
        if (i < dw - 1) {
          const nx = outA.nexts[i];
          if (nx.length !== 1 || nx[0].length !== 2 || nx[0][0] !== 0 || nx[0][1] !== 0) {
            throw new Error(`VAR derivation ${did} nexts[${i}] mismatch`);
          }
        }
      }
      derivs[did] = { deriv_id: did, kind, atom_id: aid, stream, width: dw };
    } else if (kind === "CONST") {
      const val = reqIntBig(d.val, `CONST derivation ${did} val must be an integer`);
      const dw = reqSafeInt(d.width, `CONST derivation ${did} width must be an integer`);
      if (dw !== outA.width) throw new Error(`CONST derivation ${did} width mismatch`);
      const dmask = (1n << BigInt(dw)) - 1n;
      if (val < 0n || val > dmask) {
        throw new Error(`CONST derivation ${did} val out of [0, 2^width - 1]`);
      }
      if (outA.streams.length !== 0) {
        throw new Error(`CONST derivation ${did} atom streams must be empty`);
      }
      for (let i = 0; i < dw; i++) {
        const expBit = (val >> BigInt(i)) & 1n;
        if (outA.outs[i].length !== 1 || outA.outs[i][0] !== expBit) {
          throw new Error(`CONST derivation ${did} outs[${i}] mismatch`);
        }
        if (i < dw - 1) {
          const nx = outA.nexts[i];
          if (nx.length !== 1 || nx[0].length !== 1 || nx[0][0] !== 0) {
            throw new Error(`CONST derivation ${did} nexts[${i}] mismatch`);
          }
        }
      }
      derivs[did] = { deriv_id: did, kind, atom_id: aid, val, width: dw };
    } else if (kind === "NOT") {
      const src = reqIntInRange(d.src, 0, nAtoms - 1, `NOT derivation ${did} src out of range`);
      if (!verifiedAtomFlags[src]) {
        throw new Error(`NOT derivation ${did} references unverified atom ${src}`);
      }
      const dw = reqSafeInt(d.width, `NOT derivation ${did} width must be an integer`);
      const sa = atoms[src];
      if (dw !== sa.width || outA.width !== sa.width) {
        throw new Error(`NOT derivation ${did} width mismatch`);
      }
      if (!numArraysEqual(outA.streams, sa.streams)) {
        throw new Error(`NOT derivation ${did} streams mismatch`);
      }
      const allOnes = (1n << BigInt(sa.S)) - 1n;
      for (let i = 0; i < dw; i++) {
        const nSt = sa.outs[i].length;
        if (outA.outs[i].length !== nSt) {
          throw new Error(`NOT derivation ${did} outs[${i}] length mismatch`);
        }
        for (let q = 0; q < nSt; q++) {
          if (outA.outs[i][q] !== (sa.outs[i][q] ^ allOnes)) {
            throw new Error(`NOT derivation ${did} outs[${i}][${q}] mismatch`);
          }
        }
        if (i < dw - 1) {
          for (let q = 0; q < nSt; q++) {
            const nxOut = outA.nexts[i][q];
            const nxSa = sa.nexts[i][q];
            for (let s = 0; s < sa.S; s++) {
              if (nxOut[s] !== nxSa[s]) {
                throw new Error(`NOT derivation ${did} nexts[${i}][${q}][${s}] mismatch`);
              }
            }
          }
        }
      }
      derivs[did] = { deriv_id: did, kind, atom_id: aid, src, width: dw };
    } else if (kind === "BITWISE") {
      const op = reqString(d.op, `BITWISE derivation ${did} op must be a string`);
      if (op !== "AND" && op !== "OR" && op !== "XOR") {
        throw new Error(`BITWISE derivation ${did} invalid op ${op}`);
      }
      const lhs = reqIntInRange(d.lhs, 0, nAtoms - 1, `BITWISE derivation ${did} lhs invalid`);
      const rhs = reqIntInRange(d.rhs, 0, nAtoms - 1, `BITWISE derivation ${did} rhs invalid`);
      if (!verifiedAtomFlags[lhs] || !verifiedAtomFlags[rhs]) {
        throw new Error(`BITWISE derivation ${did} references unverified input atom`);
      }
      const dw = reqSafeInt(d.width, `BITWISE derivation ${did} width must be an integer`);
      const a1 = atoms[lhs];
      const a2 = atoms[rhs];
      if (dw !== outA.width || a1.width !== dw || a2.width !== dw) {
        throw new Error(`BITWISE derivation ${did} width mismatch`);
      }
      const rawSm = reqArray(d.state_map, `BITWISE derivation ${did} state_map must be an array`);
      if (rawSm.length !== dw) {
        throw new Error(`BITWISE derivation ${did} state_map length mismatch`);
      }

      const R = new Array(dw);
      const REntries = new Array(dw);
      for (let i = 0; i < dw; i++) {
        const smLayer = reqArray(rawSm[i], `BITWISE derivation ${did} state_map[${i}] invalid`);
        if (smLayer.length === 0) {
          throw new Error(`BITWISE derivation ${did} state_map[${i}] must be non-empty`);
        }
        const n1 = a1.outs[i].length;
        const n2 = a2.outs[i].length;
        const no = outA.outs[i].length;
        const useFlat = n1 <= 65536 && n2 <= 65536 && n1 * n2 <= 65536;
        const mapLayer = useFlat ? new Int32Array(n1 * n2).fill(-1) : new Map();
        const uniq = [];

        for (let eIdx = 0; eIdx < smLayer.length; eIdx++) {
          const trip = reqArray(smLayer[eIdx], `BITWISE state_map[${i}] entry must be a triple`);
          if (trip.length !== 3) throw new Error(`BITWISE state_map[${i}] entry length !== 3`);
          const q1 = reqIntInRange(trip[0], 0, n1 - 1, "BITWISE q1 out of range");
          const q2 = reqIntInRange(trip[1], 0, n2 - 1, "BITWISE q2 out of range");
          const qo = reqIntInRange(trip[2], 0, no - 1, "BITWISE qo out of range");
          if (useFlat) {
            const key = q1 * n2 + q2;
            const prev = mapLayer[key];
            if (prev === -1) {
              mapLayer[key] = qo;
              uniq.push(q1, q2, qo);
            } else if (prev !== qo) {
              throw new Error(`BITWISE state_map[${i}] conflicting mapping`);
            }
          } else {
            const key = `${q1}:${q2}`;
            const prev = mapLayer.get(key);
            if (prev === undefined) {
              mapLayer.set(key, qo);
              uniq.push(q1, q2, qo);
            } else if (prev !== qo) {
              throw new Error(`BITWISE state_map[${i}] conflicting mapping`);
            }
          }
        }
        R[i] = { useFlat, n2, map: mapLayer };
        REntries[i] = uniq;
      }

      const initQo = R[0].useFlat ? R[0].map[0] : R[0].map.get("0:0");
      if (initQo !== 0) {
        throw new Error(`BITWISE derivation ${did} R[0](0,0) must equal 0`);
      }

      const U = intSortedUnique([a1.streams, a2.streams, outA.streams]);
      if (U.length > MAX_STREAM_VARS) throw new Error("[STREAM_VARS] BITWISE union streams too large");
      const S = 1 << U.length;
      const p1 = projTable(a1.streams, U);
      const p2 = projTable(a2.streams, U);
      const po = projTable(outA.streams, U);
      const opCode = op === "AND" ? 0 : op === "OR" ? 1 : 2;

      for (let i = 0; i < dw; i++) {
        const uniq = REntries[i];
        const hasNext = i < dw - 1;
        const RNext = hasNext ? R[i + 1] : null;

        for (let uIdx = 0; uIdx < uniq.length; uIdx += 3) {
          const q1 = uniq[uIdx];
          const q2 = uniq[uIdx + 1];
          const qo = uniq[uIdx + 2];
          const nx1 = hasNext ? a1.nexts[i][q1] : null;
          const nx2 = hasNext ? a2.nexts[i][q2] : null;
          const nxo = hasNext ? outA.nexts[i][qo] : null;

          for (let sig = 0; sig < S; sig++) {
            const s1 = p1[sig];
            const s2 = p2[sig];
            const so = po[sig];
            const b1 = atomBit(a1, i, q1, s1);
            const b2 = atomBit(a2, i, q2, s2);
            const bo = atomBit(outA, i, qo, so);
            const expB = opCode === 0 ? b1 & b2 : opCode === 1 ? b1 | b2 : b1 ^ b2;
            if (bo !== expB) {
              throw new Error(`BITWISE derivation ${did} output mismatch at layer ${i}`);
            }
            if (hasNext) {
              const nq1 = nx1[s1];
              const nq2 = nx2[s2];
              const nqo = nxo[so];
              const mapped = RNext.useFlat
                ? RNext.map[nq1 * RNext.n2 + nq2]
                : (RNext.map.get(`${nq1}:${nq2}`) ?? -1);
              if (mapped !== nqo) {
                throw new Error(`BITWISE derivation ${did} transition mismatch at layer ${i}`);
              }
            }
          }
        }
      }
      derivs[did] = { deriv_id: did, kind, atom_id: aid, op, lhs, rhs, width: dw };
    } else if (kind === "TRUNC") {
      const src = reqIntInRange(d.src, 0, nAtoms - 1, `TRUNC derivation ${did} src invalid`);
      if (!verifiedAtomFlags[src]) {
        throw new Error(`TRUNC derivation ${did} references unverified atom ${src}`);
      }
      const sa = atoms[src];
      const dw = reqIntInRange(d.width, 1, sa.width, `TRUNC derivation ${did} width invalid`);
      if (dw !== outA.width) {
        throw new Error(`TRUNC derivation ${did} out_a width mismatch`);
      }
      const rawSm = reqArray(d.state_map, `TRUNC derivation ${did} state_map must be an array`);
      if (rawSm.length !== dw) {
        throw new Error(`TRUNC derivation ${did} state_map length mismatch`);
      }

      const RTr = new Array(dw);
      const RTrEntries = new Array(dw);
      for (let i = 0; i < dw; i++) {
        const smLayer = reqArray(rawSm[i], `TRUNC state_map[${i}] must be an array`);
        if (smLayer.length === 0) {
          throw new Error(`TRUNC state_map[${i}] must be non-empty`);
        }
        const ns = sa.outs[i].length;
        const no = outA.outs[i].length;
        const mapArr = new Int32Array(ns).fill(-1);
        const uniq = [];
        for (let eIdx = 0; eIdx < smLayer.length; eIdx++) {
          const pair = reqArray(smLayer[eIdx], `TRUNC state_map[${i}] entry must be a pair`);
          if (pair.length !== 2) throw new Error(`TRUNC state_map[${i}] entry length !== 2`);
          const qs = reqIntInRange(pair[0], 0, ns - 1, "TRUNC qs out of range");
          const qo = reqIntInRange(pair[1], 0, no - 1, "TRUNC qo out of range");
          const prev = mapArr[qs];
          if (prev === -1) {
            mapArr[qs] = qo;
            uniq.push(qs, qo);
          } else if (prev !== qo) {
            throw new Error(`TRUNC state_map[${i}] conflicting mapping`);
          }
        }
        RTr[i] = mapArr;
        RTrEntries[i] = uniq;
      }

      if (RTr[0][0] !== 0) {
        throw new Error(`TRUNC derivation ${did} R_tr[0][0] must equal 0`);
      }

      const U = intSortedUnique([sa.streams, outA.streams]);
      if (U.length > MAX_STREAM_VARS) throw new Error("[STREAM_VARS] TRUNC union streams too large");
      const S = 1 << U.length;
      const ps = projTable(sa.streams, U);
      const po = projTable(outA.streams, U);

      for (let i = 0; i < dw; i++) {
        const uniq = RTrEntries[i];
        const hasNext = i < dw - 1;
        const nextMap = hasNext ? RTr[i + 1] : null;
        for (let uIdx = 0; uIdx < uniq.length; uIdx += 2) {
          const qs = uniq[uIdx];
          const qo = uniq[uIdx + 1];
          const nxs = hasNext ? sa.nexts[i][qs] : null;
          const nxo = hasNext ? outA.nexts[i][qo] : null;
          for (let sig = 0; sig < S; sig++) {
            const ss = ps[sig];
            const so = po[sig];
            if (atomBit(sa, i, qs, ss) !== atomBit(outA, i, qo, so)) {
              throw new Error(`TRUNC derivation ${did} output mismatch at layer ${i}`);
            }
            if (hasNext) {
              if (nextMap[nxs[ss]] !== nxo[so]) {
                throw new Error(`TRUNC derivation ${did} transition mismatch at layer ${i}`);
              }
            }
          }
        }
      }
      derivs[did] = { deriv_id: did, kind, atom_id: aid, src, width: dw };
    } else if (kind === "SHL_CONST") {
      const src = reqIntInRange(d.src, 0, nAtoms - 1, `SHL_CONST derivation ${did} src invalid`);
      if (!verifiedAtomFlags[src]) {
        throw new Error(`SHL_CONST derivation ${did} references unverified atom ${src}`);
      }
      const sa = atoms[src];
      const dw = reqSafeInt(d.width, `SHL_CONST derivation ${did} width invalid`);
      if (dw !== outA.width) {
        throw new Error(`SHL_CONST derivation ${did} width mismatch`);
      }
      const shift = reqIntInRange(d.shift, 1, dw - 1, `SHL_CONST derivation ${did} shift invalid`);
      const effW = dw - shift;
      if (sa.width < effW) {
        throw new Error(`SHL_CONST derivation ${did} src width < dw - shift`);
      }

      const rawSm = reqArray(d.state_map, `SHL_CONST derivation ${did} state_map invalid`);
      if (rawSm.length !== dw) {
        throw new Error(`SHL_CONST derivation ${did} state_map length mismatch`);
      }

      const RSh = new Array(dw);
      const RShEntries = new Array(dw);
      for (let i = 0; i < dw; i++) {
        const smLayer = reqArray(rawSm[i], `SHL_CONST state_map[${i}] invalid`);
        if (smLayer.length === 0) {
          throw new Error(`SHL_CONST state_map[${i}] must be non-empty`);
        }
        const no = outA.outs[i].length;
        const mapLayer = new Map();
        const uniq = [];

        for (let eIdx = 0; eIdx < smLayer.length; eIdx++) {
          const trip = reqArray(smLayer[eIdx], `SHL_CONST state_map[${i}] entry must be a triple`);
          if (trip.length !== 3) throw new Error(`SHL_CONST state_map[${i}] entry length !== 3`);
          let qb;
          if (i < effW) {
            qb = reqIntInRange(trip[0], 0, sa.outs[i].length - 1, "SHL_CONST qb out of range");
          } else {
            qb = reqSafeInt(trip[0], "SHL_CONST qb must be an integer");
            if (qb !== -1) throw new Error("SHL_CONST qb must be -1 for i >= eff_w");
          }
          const buf = reqIntBig(trip[1], "SHL_CONST buf must be an integer");
          if (buf < 0n) throw new Error("SHL_CONST buf must be >= 0");
          const qo = reqIntInRange(trip[2], 0, no - 1, "SHL_CONST qo out of range");

          const key = shlStateKey(qb, buf);
          const prev = mapLayer.get(key);
          if (prev === undefined) {
            mapLayer.set(key, qo);
            uniq.push({ qb, buf, qo });
          } else if (prev !== qo) {
            throw new Error(`SHL_CONST state_map[${i}] conflicting mapping`);
          }
        }
        RSh[i] = mapLayer;
        RShEntries[i] = uniq;
      }

      if (RSh[0].get(shlStateKey(0, 0n)) !== 0) {
        throw new Error(`SHL_CONST derivation ${did} R_sh[0](0, 0) must equal 0`);
      }

      const U = intSortedUnique([sa.streams, outA.streams]);
      if (U.length > MAX_STREAM_VARS) throw new Error("[STREAM_VARS] SHL_CONST union streams too large");
      const S = 1 << U.length;
      const ps = projTable(sa.streams, U);
      const po = projTable(outA.streams, U);

      for (let i = 0; i < dw; i++) {
        const pushed = Math.min(i, effW);
        const remAfterPop = BigInt(pushed - Math.max(0, i + 1 - shift));
        const hasNext = i < dw - 1;
        const nextMap = hasNext ? RSh[i + 1] : null;
        const uniq = RShEntries[i];

        for (let uIdx = 0; uIdx < uniq.length; uIdx++) {
          const { qb, buf, qo } = uniq[uIdx];
          let expBit;
          let popped;
          if (i < shift) {
            expBit = 0;
            popped = buf;
          } else {
            expBit = Number(buf & 1n);
            popped = buf >> 1n;
          }

          const nxo = hasNext ? outA.nexts[i][qo] : null;
          const nxs = hasNext && i < effW - 1 ? sa.nexts[i][qb] : null;

          for (let sig = 0; sig < S; sig++) {
            const so = po[sig];
            if (atomBit(outA, i, qo, so) !== expBit) {
              throw new Error(`SHL_CONST derivation ${did} output mismatch at layer ${i}`);
            }
            if (hasNext) {
              let nbuf;
              let nqb;
              if (i < effW) {
                const ss = ps[sig];
                const bitIn = atomBit(sa, i, qb, ss);
                nbuf = bitIn === 1 ? popped | (1n << remAfterPop) : popped;
                nqb = i < effW - 1 ? nxs[ss] : -1;
              } else {
                nbuf = popped;
                nqb = -1;
              }
              const mapped = nextMap.get(shlStateKey(nqb, nbuf));
              if (mapped !== nxo[so]) {
                throw new Error(`SHL_CONST derivation ${did} transition mismatch at layer ${i}`);
              }
            }
          }
        }
      }
      derivs[did] = { deriv_id: did, kind, atom_id: aid, src, shift, width: dw };
    } else if (kind === "CARRY_DET") {
      const dw = reqSafeInt(d.width, `CARRY_DET derivation ${did} width invalid`);
      if (dw !== outA.width) {
        throw new Error(`CARRY_DET derivation ${did} width mismatch`);
      }
      const dmask = (1n << BigInt(dw)) - 1n;
      const K = reqIntBig(d.K, `CARRY_DET derivation ${did} K must be an integer`);
      if (K < 0n || K > dmask) {
        throw new Error(`CARRY_DET derivation ${did} K out of range`);
      }

      const rawTerms = reqArray(d.terms, `CARRY_DET derivation ${did} terms must be an array`);
      if (rawTerms.length === 0) {
        throw new Error(`CARRY_DET derivation ${did} terms must be non-empty`);
      }
      const nTerms = rawTerms.length;
      const inAtoms = new Array(nTerms);
      const inCoeffs = new Array(nTerms);
      const normTerms = new Array(nTerms);

      for (let j = 0; j < nTerms; j++) {
        const pair = reqArray(rawTerms[j], `CARRY_DET terms[${j}] must be a pair`);
        if (pair.length !== 2) throw new Error(`CARRY_DET terms[${j}] length !== 2`);
        const taid = reqIntInRange(pair[0], 0, nAtoms - 1, "CARRY_DET term atom_id out of range");
        if (!verifiedAtomFlags[taid]) {
          throw new Error(`CARRY_DET derivation ${did} references unverified atom ${taid}`);
        }
        if (atoms[taid].width !== dw) {
          throw new Error(`CARRY_DET derivation ${did} term atom width mismatch`);
        }
        const tc = reqIntBig(pair[1], "CARRY_DET term coeff must be an integer");
        if (tc < 0n || tc > dmask) {
          throw new Error(`CARRY_DET derivation ${did} term coeff out of range`);
        }
        inAtoms[j] = atoms[taid];
        inCoeffs[j] = tc;
        normTerms[j] = [taid, tc];
      }

      const expSf = [];
      const slPos = [];
      for (let j = 0; j < nTerms; j++) {
        if (inAtoms[j].is_stateless) slPos.push(j);
        else expSf.push(j);
      }

      const rawSf = reqArray(d.stateful_pos, `CARRY_DET derivation ${did} stateful_pos invalid`);
      if (rawSf.length !== expSf.length) {
        throw new Error(`CARRY_DET derivation ${did} stateful_pos length mismatch`);
      }
      for (let k = 0; k < expSf.length; k++) {
        if (reqSafeInt(rawSf[k], "CARRY_DET stateful_pos element invalid") !== expSf[k]) {
          throw new Error(`CARRY_DET derivation ${did} stateful_pos mismatch`);
        }
      }

      const nSf = expSf.length;
      const rawSm = reqArray(d.state_map, `CARRY_DET derivation ${did} state_map invalid`);
      if (rawSm.length !== dw) {
        throw new Error(`CARRY_DET derivation ${did} state_map length mismatch`);
      }

      const RCd = new Array(dw);
      const RCdMeta = new Array(dw);
      const RCdEntries = new Array(dw);

      for (let i = 0; i < dw; i++) {
        const smLayer = reqArray(rawSm[i], `CARRY_DET state_map[${i}] invalid`);
        if (smLayer.length === 0) {
          throw new Error(`CARRY_DET state_map[${i}] must be non-empty`);
        }
        const cLimit = 1n << BigInt(dw - i);
        const no = outA.outs[i].length;
        const radices = new Array(nSf);
        for (let pk = 0; pk < nSf; pk++) {
          radices[pk] = inAtoms[expSf[pk]].outs[i].length;
        }
        const { canPack } = computeMixedRadixInfo(radices);
        const mapLayer = new Map();
        const uniq = [];

        for (let eIdx = 0; eIdx < smLayer.length; eIdx++) {
          const trip = reqArray(smLayer[eIdx], `CARRY_DET state_map[${i}] entry must be a triple`);
          if (trip.length !== 3) throw new Error(`CARRY_DET state_map[${i}] entry length !== 3`);
          const qtRaw = reqArray(trip[0], "CARRY_DET qt_raw must be an array");
          if (qtRaw.length !== nSf) {
            throw new Error(`CARRY_DET qt_raw length mismatch at layer ${i}`);
          }
          const qt = new Int32Array(nSf);
          for (let pk = 0; pk < nSf; pk++) {
            qt[pk] = reqIntInRange(qtRaw[pk], 0, radices[pk] - 1, "CARRY_DET qt element invalid");
          }
          const carry = reqIntBig(trip[1], "CARRY_DET carry must be an integer");
          if (carry < 0n || carry >= cLimit) {
            throw new Error(`CARRY_DET carry out of range at layer ${i}`);
          }
          const qo = reqIntInRange(trip[2], 0, no - 1, "CARRY_DET qo out of range");

          const key = carryDetKey(canPack, radices, qt, carry);
          const prev = mapLayer.get(key);
          if (prev === undefined) {
            mapLayer.set(key, qo);
            uniq.push({ qt, carry, qo });
          } else if (prev !== qo) {
            throw new Error(`CARRY_DET state_map[${i}] conflicting mapping`);
          }
        }
        RCd[i] = mapLayer;
        RCdMeta[i] = { canPack, radices };
        RCdEntries[i] = uniq;
      }

      const zeroQt = new Int32Array(nSf);
      if (RCd[0].get(carryDetKey(RCdMeta[0].canPack, RCdMeta[0].radices, zeroQt, 0n)) !== 0) {
        throw new Error(`CARRY_DET derivation ${did} R_cd[0](0..0, 0) must equal 0`);
      }

      const streamSets = [outA.streams];
      for (let j = 0; j < nTerms; j++) streamSets.push(inAtoms[j].streams);
      const U = intSortedUnique(streamSets);
      if (U.length > MAX_STREAM_VARS) throw new Error("[STREAM_VARS] CARRY_DET union streams too large");
      const S = 1 << U.length;
      const pIn = new Array(nTerms);
      for (let j = 0; j < nTerms; j++) pIn[j] = projTable(inAtoms[j].streams, U);
      const pOut = projTable(outA.streams, U);

      const baseSum = new Array(S);
      const nqBuf = new Int32Array(nSf);
      const sfCoeffsMasked = new Array(nSf);

      for (let i = 0; i < dw; i++) {
        const modIMask = (1n << BigInt(dw - i)) - 1n;
        const hasNext = i < dw - 1;
        const nextCMask = hasNext ? (1n << BigInt(dw - i - 1)) - 1n : 0n;
        const ki = (K >> BigInt(i)) & 1n;

        baseSum.fill(ki);
        for (let sIdx = 0; sIdx < slPos.length; sIdx++) {
          const j = slPos[sIdx];
          const cMasked = inCoeffs[j] & modIMask;
          if (cMasked === 0n) continue;
          const atJ = inAtoms[j];
          const pj = pIn[j];
          for (let sig = 0; sig < S; sig++) {
            if (atomBit(atJ, i, 0, pj[sig]) === 1) {
              baseSum[sig] += cMasked;
            }
          }
        }

        for (let pk = 0; pk < nSf; pk++) {
          sfCoeffsMasked[pk] = inCoeffs[expSf[pk]] & modIMask;
        }

        const uniq = RCdEntries[i];
        const nextMap = hasNext ? RCd[i + 1] : null;
        const nextMeta = hasNext ? RCdMeta[i + 1] : null;

        for (let uIdx = 0; uIdx < uniq.length; uIdx++) {
          const { qt, carry, qo } = uniq[uIdx];
          const nxo = hasNext ? outA.nexts[i][qo] : null;

          for (let sig = 0; sig < S; sig++) {
            let tot = carry + baseSum[sig];
            for (let pk = 0; pk < nSf; pk++) {
              const j = expSf[pk];
              if (atomBit(inAtoms[j], i, qt[pk], pIn[j][sig]) === 1) {
                tot += sfCoeffsMasked[pk];
              }
            }
            const outSig = pOut[sig];
            if (Number(tot & 1n) !== atomBit(outA, i, qo, outSig)) {
              throw new Error(`CARRY_DET derivation ${did} output mismatch at layer ${i}`);
            }
            if (hasNext) {
              const cNext = (tot >> 1n) & nextCMask;
              let nKey;
              if (nextMeta.canPack) {
                let nqIdx = 0;
                const nextRad = nextMeta.radices;
                for (let pk = 0; pk < nSf; pk++) {
                  const j = expSf[pk];
                  nqIdx = nqIdx * nextRad[pk] + inAtoms[j].nexts[i][qt[pk]][pIn[j][sig]];
                }
                nKey =
                  cNext < 67108864n
                    ? nqIdx * 67108864 + Number(cNext)
                    : `${nqIdx}:${cNext.toString()}`;
              } else {
                for (let pk = 0; pk < nSf; pk++) {
                  const j = expSf[pk];
                  nqBuf[pk] = inAtoms[j].nexts[i][qt[pk]][pIn[j][sig]];
                }
                nKey = `${nqBuf.join(",")}:${cNext.toString()}`;
              }
              if (nextMap.get(nKey) !== nxo[outSig]) {
                throw new Error(`CARRY_DET derivation ${did} transition mismatch at layer ${i}`);
              }
            }
          }
        }
      }

      derivs[did] = { deriv_id: did, kind, atom_id: aid, width: dw, K, terms: normTerms };
    } else {
      throw new Error(`Unsupported derivation kind '${kind}'`);
    }

    if (verifiedAtomFlags[aid] === 0) {
      verifiedAtomFlags[aid] = 1;
      verifiedAtomCount++;
    }
  }

  if (verifiedAtomCount !== nAtoms) {
    throw new Error("Orphan atoms detected: not all atoms were verified by derivations");
  }

  return { atoms, derivs };
}

function parseWeighted(rawW, nAtoms, mask) {
  reqPlainObject(rawW, "weighted must be an object");
  const K = reqIntBig(rawW.K, "weighted.K must be an integer");
  if (K < 0n || K > mask) {
    throw new Error("weighted.K out of range [0, mask]");
  }
  const rawTerms = reqArray(rawW.terms, "weighted.terms must be an array");
  const terms = new Array(rawTerms.length);
  let prevAid = -1;
  for (let i = 0; i < rawTerms.length; i++) {
    const pair = reqArray(rawTerms[i], "weighted.terms entry must be a pair");
    if (pair.length !== 2) throw new Error("weighted.terms entry length !== 2");
    const aid = reqIntInRange(pair[0], 0, nAtoms - 1, "weighted term atom_id out of range");
    if (aid <= prevAid) {
      throw new Error("weighted.terms atom_ids must be strictly increasing");
    }
    const coeff = reqIntBig(pair[1], "weighted term coeff must be an integer");
    if (coeff < 1n || coeff > mask) {
      throw new Error("weighted term coeff must be in [1, mask]");
    }
    terms[i] = [aid, coeff];
    prevAid = aid;
  }
  return { K, terms };
}

function wAdd(w1, w2, mask, signBig) {
  const K = (w1.K + signBig * w2.K) & mask;
  const t1 = w1.terms;
  const t2 = w2.terms;
  const out = [];
  let i = 0;
  let j = 0;
  while (i < t1.length && j < t2.length) {
    const a1 = t1[i][0];
    const a2 = t2[j][0];
    if (a1 < a2) {
      out.push(t1[i]);
      i++;
    } else if (a2 < a1) {
      const c = (signBig * t2[j][1]) & mask;
      if (c !== 0n) out.push([a2, c]);
      j++;
    } else {
      const c = (t1[i][1] + signBig * t2[j][1]) & mask;
      if (c !== 0n) out.push([a1, c]);
      i++;
      j++;
    }
  }
  while (i < t1.length) {
    out.push(t1[i++]);
  }
  while (j < t2.length) {
    const c = (signBig * t2[j][1]) & mask;
    if (c !== 0n) out.push([t2[j][0], c]);
    j++;
  }
  return { K, terms: out };
}

function wScale(w1, facBig, mask) {
  const f = facBig & mask;
  if (f === 0n) return { K: 0n, terms: [] };
  const K = (w1.K * f) & mask;
  const out = [];
  const t1 = w1.terms;
  for (let i = 0; i < t1.length; i++) {
    const c = (t1[i][1] * f) & mask;
    if (c !== 0n) out.push([t1[i][0], c]);
  }
  return { K, terms: out };
}

function wTermsEqual(t1, t2) {
  if (t1.length !== t2.length) return false;
  for (let i = 0; i < t1.length; i++) {
    if (t1[i][0] !== t2[i][0] || t1[i][1] !== t2[i][1]) return false;
  }
  return true;
}

function wEq(w1, w2) {
  return w1.K === w2.K && wTermsEqual(w1.terms, w2.terms);
}

function getDerivChecked(derivs, rawDid, label) {
  const did = reqIntInRange(rawDid, 0, derivs.length - 1, `Invalid deriv_id in ${label}`);
  return derivs[did];
}

function verifyLoweringProof(low, childW, childBitAtom, w, mask, atoms, derivs) {
  reqPlainObject(low, "lowering proof must be an object");
  const aid = reqIntInRange(low.atom_id, 0, atoms.length - 1, "lowering atom_id out of range");
  if (atoms[aid].width !== w) {
    throw new Error("lowering atom width mismatch");
  }
  const kind = reqString(low.lowering, "lowering kind must be a string");

  if (kind === "CACHE") {
    if (childBitAtom === null || aid !== childBitAtom) {
      throw new Error("CACHE lowering mismatch");
    }
    return aid;
  }

  if (kind === "CONST") {
    if (childW.terms.length !== 0) {
      throw new Error("CONST lowering requires empty terms");
    }
    const d = getDerivChecked(derivs, low.deriv_id, "CONST lowering");
    if (d.kind !== "CONST" || d.atom_id !== aid || d.width !== w || d.val !== childW.K) {
      throw new Error("CONST lowering derivation mismatch");
    }
    return aid;
  }

  if (kind === "IDENTITY") {
    if (
      childW.K !== 0n ||
      childW.terms.length !== 1 ||
      childW.terms[0][0] !== aid ||
      childW.terms[0][1] !== 1n
    ) {
      throw new Error("IDENTITY lowering mismatch");
    }
    return aid;
  }

  if (kind === "NOT") {
    if (childW.K !== mask || childW.terms.length !== 1 || childW.terms[0][1] !== mask) {
      throw new Error("NOT lowering weighted form mismatch");
    }
    const srcAid = childW.terms[0][0];
    const d = getDerivChecked(derivs, low.deriv_id, "NOT lowering");
    if (d.kind !== "NOT" || d.src !== srcAid || d.atom_id !== aid) {
      throw new Error("NOT lowering derivation mismatch");
    }
    return aid;
  }

  if (kind === "CARRY_DET") {
    const d = getDerivChecked(derivs, low.deriv_id, "CARRY_DET lowering");
    if (
      d.kind !== "CARRY_DET" ||
      d.width !== w ||
      d.K !== childW.K ||
      d.atom_id !== aid ||
      !wTermsEqual(d.terms, childW.terms)
    ) {
      throw new Error("CARRY_DET lowering derivation mismatch");
    }
    return aid;
  }

  if (kind === "FACTOR2_ZERO" || kind === "FACTOR2_SHL" || kind === "FACTOR2_SHL_ADDK") {
    const shift = reqIntInRange(low.shift, 1, w - 1, `${kind} shift out of range`);
    if (kind === "FACTOR2_SHL" && childW.K !== 0n) {
      throw new Error("FACTOR2_SHL requires K === 0");
    }
    const truncDerivs = reqArray(low.trunc_derivs, `${kind} trunc_derivs must be an array`);
    if (truncDerivs.length !== childW.terms.length) {
      throw new Error(`${kind} trunc_derivs length mismatch`);
    }
    const effW = w - shift;
    const effMask = (1n << BigInt(effW)) - 1n;
    const lowMask = (1n << BigInt(shift)) - 1n;

    const truncBySrc = new Map();
    for (let i = 0; i < truncDerivs.length; i++) {
      const td = getDerivChecked(derivs, truncDerivs[i], `${kind} trunc_derivs`);
      if (td.kind !== "TRUNC" || td.width !== effW) {
        throw new Error(`${kind} invalid TRUNC derivation`);
      }
      truncBySrc.set(td.src, td.atom_id);
    }

    const expInnerMap = new Map();
    const shiftBig = BigInt(shift);
    for (let i = 0; i < childW.terms.length; i++) {
      const [srcAid, c] = childW.terms[i];
      if ((c & lowMask) !== 0n || !truncBySrc.has(srcAid)) {
        throw new Error(`${kind} term not divisible by 2^shift or missing trunc_deriv`);
      }
      const tAid = truncBySrc.get(srcAid);
      const cRed = (c >> shiftBig) & effMask;
      const nv = ((expInnerMap.get(tAid) ?? 0n) + cRed) & effMask;
      if (nv === 0n) expInnerMap.delete(tAid);
      else expInnerMap.set(tAid, nv);
    }

    const expInnerTerms = Array.from(expInnerMap.entries()).sort((a, b) => a[0] - b[0]);

    if (kind === "FACTOR2_ZERO") {
      if (expInnerTerms.length !== 0) {
        throw new Error("FACTOR2_ZERO requires empty inner terms");
      }
      const cd = getDerivChecked(derivs, low.const_deriv, "FACTOR2_ZERO const_deriv");
      if (cd.kind !== "CONST" || cd.width !== w || cd.val !== childW.K || cd.atom_id !== aid) {
        throw new Error("FACTOR2_ZERO const_deriv mismatch");
      }
      return aid;
    }

    const ind = getDerivChecked(derivs, low.inner_deriv, `${kind} inner_deriv`);
    if (
      ind.kind !== "CARRY_DET" ||
      ind.width !== effW ||
      ind.K !== 0n ||
      !wTermsEqual(ind.terms, expInnerTerms)
    ) {
      throw new Error(`${kind} inner_deriv mismatch`);
    }

    const shd = getDerivChecked(derivs, low.shl_deriv, `${kind} shl_deriv`);
    if (
      shd.kind !== "SHL_CONST" ||
      shd.src !== ind.atom_id ||
      shd.shift !== shift ||
      shd.width !== w
    ) {
      throw new Error(`${kind} shl_deriv mismatch`);
    }

    if (kind === "FACTOR2_SHL") {
      if (shd.atom_id !== aid) {
        throw new Error("FACTOR2_SHL atom_id mismatch");
      }
      return aid;
    }

    const ad = getDerivChecked(derivs, low.addk_deriv, "FACTOR2_SHL_ADDK addk_deriv");
    if (
      ad.kind !== "CARRY_DET" ||
      ad.width !== w ||
      ad.K !== childW.K ||
      !wTermsEqual(ad.terms, [[shd.atom_id, 1n]]) ||
      ad.atom_id !== aid
    ) {
      throw new Error("FACTOR2_SHL_ADDK addk_deriv mismatch");
    }
    return aid;
  }

  throw new Error(`Unsupported lowering kind '${kind}'`);
}

function verifyDagNodeProofs(nodeMap, topo, nodeProofs, w, atoms, derivs) {
  reqPlainObject(nodeProofs, "node_proofs must be an object");
  if (Object.keys(nodeProofs).length !== topo.length) {
    throw new Error("node_proofs key count must match DAG topo length");
  }

  const mask = (1n << BigInt(w)) - 1n;
  const nAtoms = atoms.length;
  const wMap = new Map();
  const bitMap = new Map();
  const constZMemo = new Map();
  const allOnesWeighted = { K: mask, terms: [] };

  for (let i = 0; i < topo.length; i++) {
    const u = topo[i];
    const keyStr = String(u);
    if (!Object.hasOwn(nodeProofs, keyStr)) {
      throw new Error(`Missing node_proofs entry for node ${u}`);
    }
    const npU = reqPlainObject(nodeProofs[keyStr], `node_proofs[${u}] must be an object`);
    const wu = parseWeighted(npU.weighted, nAtoms, mask);
    const nd = nodeMap.get(u);
    const op = nd.op;

    if (op === "VAR") {
      const ba = reqIntInRange(npU.bit_atom, 0, nAtoms - 1, `VAR node ${u} bit_atom invalid`);
      const d = getDerivChecked(derivs, npU.deriv_id, `VAR node ${u}`);
      if (d.kind !== "VAR" || d.stream !== nd.lhs || d.width !== w || d.atom_id !== ba) {
        throw new Error(`VAR node ${u} derivation mismatch`);
      }
      if (!wEq(wu, { K: 0n, terms: [[ba, 1n]] })) {
        throw new Error(`VAR node ${u} weighted mismatch`);
      }
      bitMap.set(u, ba);
    } else if (op === "CONST") {
      const c = nd.val & mask;
      const ba = reqIntInRange(npU.bit_atom, 0, nAtoms - 1, `CONST node ${u} bit_atom invalid`);
      const d = getDerivChecked(derivs, npU.deriv_id, `CONST node ${u}`);
      if (d.kind !== "CONST" || d.val !== c || d.width !== w || d.atom_id !== ba) {
        throw new Error(`CONST node ${u} derivation mismatch`);
      }
      if (!wEq(wu, { K: c, terms: [] })) {
        throw new Error(`CONST node ${u} weighted mismatch`);
      }
      bitMap.set(u, ba);
    } else if (op === "NEG") {
      const exp = wScale(wMap.get(nd.lhs), -1n, mask);
      if (!wEq(wu, exp)) {
        throw new Error(`NEG node ${u} weighted mismatch`);
      }
    } else if (op === "NOT") {
      const exp = wAdd(wScale(wMap.get(nd.lhs), -1n, mask), allOnesWeighted, mask, 1n);
      if (!wEq(wu, exp)) {
        throw new Error(`NOT node ${u} weighted mismatch`);
      }
      if (Object.hasOwn(npU, "bit_atom")) {
        if (!bitMap.has(nd.lhs)) {
          throw new Error(`NOT node ${u} specifies bit_atom but child has no bit_atom`);
        }
        const ba = reqIntInRange(npU.bit_atom, 0, nAtoms - 1, `NOT node ${u} bit_atom invalid`);
        const d = getDerivChecked(derivs, npU.deriv_id, `NOT node ${u}`);
        if (d.kind !== "NOT" || d.src !== bitMap.get(nd.lhs) || d.atom_id !== ba) {
          throw new Error(`NOT node ${u} derivation mismatch`);
        }
        bitMap.set(u, ba);
      }
    } else if (op === "ADD") {
      const exp = wAdd(wMap.get(nd.lhs), wMap.get(nd.rhs), mask, 1n);
      if (!wEq(wu, exp)) throw new Error(`ADD node ${u} weighted mismatch`);
    } else if (op === "SUB") {
      const exp = wAdd(wMap.get(nd.lhs), wMap.get(nd.rhs), mask, -1n);
      if (!wEq(wu, exp)) throw new Error(`SUB node ${u} weighted mismatch`);
    } else if (op === "MUL") {
      const wl = wMap.get(nd.lhs);
      const wr = wMap.get(nd.rhs);
      let exp;
      if (wl.terms.length === 0) {
        exp = wScale(wr, wl.K, mask);
      } else if (wr.terms.length === 0) {
        exp = wScale(wl, wr.K, mask);
      } else {
        throw new Error(`MUL node ${u} of two non-constants is unsupported`);
      }
      if (!wEq(wu, exp)) throw new Error(`MUL node ${u} weighted mismatch`);
    } else if (op === "SHL") {
      const wl = wMap.get(nd.lhs);
      const wr = wMap.get(nd.rhs);
      if (wr.terms.length !== 0) {
        throw new Error(`[SHIFT_RANGE] SHL node ${u} shift amount weighted terms must be empty`);
      }
      const svZ = validateShlShiftZ(evalCertDagConstZ(nodeMap, nd.rhs, w, constZMemo), w);
      if (!Object.hasOwn(npU, "shift_z")) {
        throw new Error(`SHL node ${u} missing shift_z`);
      }
      const declShiftZ = reqIntBig(npU.shift_z, `SHL node ${u} shift_z must be an integer`);
      if (declShiftZ !== svZ) {
        throw new Error(`SHL node ${u} shift_z mismatch`);
      }
      const exp = svZ >= BigInt(w) ? { K: 0n, terms: [] } : wScale(wl, 1n << svZ, mask);
      if (!wEq(wu, exp)) throw new Error(`SHL node ${u} weighted mismatch`);
    } else if (op === "AND" || op === "OR" || op === "XOR") {
      const lhsAid = verifyLoweringProof(
        npU.lhs_bit,
        wMap.get(nd.lhs),
        bitMap.get(nd.lhs) ?? null,
        w,
        mask,
        atoms,
        derivs
      );
      const rhsAid = verifyLoweringProof(
        npU.rhs_bit,
        wMap.get(nd.rhs),
        bitMap.get(nd.rhs) ?? null,
        w,
        mask,
        atoms,
        derivs
      );
      const ba = reqIntInRange(npU.bit_atom, 0, nAtoms - 1, `${op} node ${u} bit_atom invalid`);
      const d = getDerivChecked(derivs, npU.deriv_id, `${op} node ${u}`);
      if (
        d.kind !== "BITWISE" ||
        d.op !== op ||
        d.lhs !== lhsAid ||
        d.rhs !== rhsAid ||
        d.atom_id !== ba
      ) {
        throw new Error(`${op} node ${u} BITWISE derivation mismatch`);
      }
      const at = atoms[ba];
      const exp = at.is_const ? { K: at.const_val & mask, terms: [] } : { K: 0n, terms: [[ba, 1n]] };
      if (!wEq(wu, exp)) throw new Error(`${op} node ${u} weighted mismatch`);
      bitMap.set(u, ba);
    } else {
      throw new Error(`[UNSUPPORTED_OP] Unsupported operator '${op}' in DAG node proof`);
    }

    wMap.set(u, wu);
  }

  const root = topo[topo.length - 1];
  return { rootW: wMap.get(root), rootBitAtom: bitMap.get(root) ?? null };
}

function checkCommonHeader(cert, width, g1, g2) {
  const declW = reqIntBig(cert.width, "cert.width must be an integer");
  if (declW !== BigInt(width)) {
    throw new Error(`cert.width (${declW}) does not match width (${width})`);
  }
  const rawVars = reqArray(cert.var_names, "cert.var_names must be an array");
  const varNames = new Array(rawVars.length);
  for (let i = 0; i < rawVars.length; i++) {
    const vn = reqString(rawVars[i], `cert.var_names[${i}] must be a string`);
    if (i > 0 && !(varNames[i - 1] < vn)) {
      throw new Error("cert.var_names must be strictly sorted with no duplicates");
    }
    varNames[i] = vn;
  }
  const unionSet = new Set(g1.var_set);
  for (const v of g2.var_set) unionSet.add(v);
  const expVars = asciiSortedUnique(unionSet);
  if (varNames.length !== expVars.length) {
    throw new Error("cert.var_names does not match expression variables");
  }
  for (let i = 0; i < varNames.length; i++) {
    if (varNames[i] !== expVars[i]) {
      throw new Error("cert.var_names does not match expression variables");
    }
  }
  return varNames;
}

function verifyA6CarryAutomatonPotential(cert, width, g1, g2) {
  reqPlainObject(cert, "A6_CARRY_AUTOMATON_POTENTIAL cert must be a plain JSON object");
  if (cert.cert_type !== "A6_CARRY_AUTOMATON_POTENTIAL") {
    throw new Error(
      `Expected cert_type 'A6_CARRY_AUTOMATON_POTENTIAL', got '${String(cert.cert_type)}'`
    );
  }
  const varNames = checkCommonHeader(cert, width, g1, g2);
  const mask = (1n << BigInt(width)) - 1n;

  const { nodeMap: nm1, topo: topo1 } = parseCertDagAndMatch(cert.dag1, varNames, g1, width);
  const { nodeMap: nm2, topo: topo2 } = parseCertDagAndMatch(cert.dag2, varNames, g2, width);

  const { atoms, derivs } = verifyAtomsAndDerivations(
    cert.atoms,
    cert.derivations,
    varNames.length,
    width
  );

  const { rootW: w1 } = verifyDagNodeProofs(nm1, topo1, cert.node_proofs_1, width, atoms, derivs);
  const { rootW: w2 } = verifyDagNodeProofs(nm2, topo2, cert.node_proofs_2, width, atoms, derivs);

  const diffW = parseWeighted(cert.diff_weighted, atoms.length, mask);
  const expDiff = wAdd(w1, w2, mask, -1n);
  if (!wEq(diffW, expDiff)) {
    throw new Error("diff_weighted does not match w1 - w2 mod 2^width");
  }

  const pot = reqPlainObject(cert.potential, "cert.potential must be an object");
  if (reqIntBig(pot.K, "potential.K must be an integer") !== diffW.K) {
    throw new Error("potential.K mismatch");
  }

  const rawPotTerms = reqArray(pot.terms, "potential.terms must be an array");
  if (rawPotTerms.length !== diffW.terms.length) {
    throw new Error("potential.terms length mismatch");
  }
  const nTerms = diffW.terms.length;
  const termAtoms = new Array(nTerms);
  const termCoeffs = new Array(nTerms);
  for (let j = 0; j < nTerms; j++) {
    const pair = reqArray(rawPotTerms[j], "potential.terms entry must be a pair");
    if (pair.length !== 2) throw new Error("potential.terms entry length !== 2");
    const aid = reqSafeInt(pair[0], "potential.terms aid must be an integer");
    const coeff = reqIntBig(pair[1], "potential.terms coeff must be an integer");
    if (aid !== diffW.terms[j][0] || coeff !== diffW.terms[j][1]) {
      throw new Error("potential.terms does not match diff_weighted.terms");
    }
    termAtoms[j] = atoms[aid];
    termCoeffs[j] = coeff;
  }

  const expStreams = intSortedUnique(termAtoms.map((at) => at.streams));
  if (expStreams.length > MAX_STREAM_VARS) {
    throw new Error("[STREAM_VARS] potential.streams count exceeds maximum supported bound");
  }
  const rawPotStreams = reqArray(pot.streams, "potential.streams must be an array");
  if (rawPotStreams.length !== expStreams.length) {
    throw new Error("potential.streams length mismatch");
  }
  for (let j = 0; j < expStreams.length; j++) {
    if (reqSafeInt(rawPotStreams[j], "potential.streams item invalid") !== expStreams[j]) {
      throw new Error("potential.streams mismatch");
    }
  }

  const expSf = [];
  const slPos = [];
  for (let j = 0; j < nTerms; j++) {
    if (termAtoms[j].is_stateless) slPos.push(j);
    else expSf.push(j);
  }
  const rawPotSf = reqArray(pot.stateful_pos, "potential.stateful_pos must be an array");
  if (rawPotSf.length !== expSf.length) {
    throw new Error("potential.stateful_pos length mismatch");
  }
  for (let j = 0; j < expSf.length; j++) {
    if (reqSafeInt(rawPotSf[j], "potential.stateful_pos item invalid") !== expSf[j]) {
      throw new Error("potential.stateful_pos mismatch");
    }
  }

  const nSf = expSf.length;
  const rawLayers = reqArray(pot.layers, "potential.layers must be an array");
  const rawU = reqArray(pot.U, "potential.U must be an array");
  if (rawLayers.length !== width || rawU.length !== width) {
    throw new Error("potential.layers and potential.U must have length === width");
  }

  const layersTyped = new Array(width);
  const UBig = new Array(width);
  const layerMaps = new Array(width);

  for (let i = 0; i < width; i++) {
    const lr = reqArray(rawLayers[i], `potential.layers[${i}] must be an array`);
    const ur = reqArray(rawU[i], `potential.U[${i}] must be an array`);
    if (lr.length === 0 || lr.length !== ur.length) {
      throw new Error(`potential.layers[${i}] and U[${i}] must be non-empty of equal length`);
    }
    const modLimit = 1n << BigInt(width - i);
    const radices = new Array(nSf);
    for (let pk = 0; pk < nSf; pk++) {
      radices[pk] = termAtoms[expSf[pk]].outs[i].length;
    }
    const { canPack, prod } = computeMixedRadixInfo(radices);
    const useFlatArr = canPack && prod <= 65536;
    const lMap = useFlatArr ? new Int32Array(prod).fill(-1) : new Map();

    const qtList = new Array(lr.length);
    const uList = new Array(lr.length);

    for (let qIdx = 0; qIdx < lr.length; qIdx++) {
      const qtRaw = reqArray(lr[qIdx], `potential.layers[${i}][${qIdx}] must be an array`);
      if (qtRaw.length !== nSf) {
        throw new Error(`potential.layers[${i}][${qIdx}] tuple length mismatch`);
      }
      const qt = new Int32Array(nSf);
      let qtPacked = 0;
      for (let pk = 0; pk < nSf; pk++) {
        const qv = reqIntInRange(
          qtRaw[pk],
          0,
          radices[pk] - 1,
          `potential state index out of range at layer ${i}`
        );
        qt[pk] = qv;
        if (canPack) qtPacked = qtPacked * radices[pk] + qv;
      }

      if (useFlatArr) {
        if (lMap[qtPacked] !== -1) {
          throw new Error(`Duplicate state tuple in potential.layers[${i}]`);
        }
        lMap[qtPacked] = qIdx;
      } else {
        const key = canPack ? qtPacked : qt.join(",");
        if (lMap.has(key)) {
          throw new Error(`Duplicate state tuple in potential.layers[${i}]`);
        }
        lMap.set(key, qIdx);
      }

      const uv = reqIntBig(ur[qIdx], `potential.U[${i}][${qIdx}] must be an integer`);
      if (uv < 0n || uv >= modLimit) {
        throw new Error(`potential.U[${i}][${qIdx}] out of range [0, 2^(width-i))`);
      }
      qtList[qIdx] = qt;
      uList[qIdx] = uv;
    }

    layersTyped[i] = qtList;
    UBig[i] = uList;
    layerMaps[i] = { useFlatArr, canPack, radices, map: lMap };
  }

  const lm0 = layerMaps[0];
  const initIdx = lm0.useFlatArr
    ? lm0.map[0]
    : lm0.map.get(lm0.canPack ? 0 : new Int32Array(nSf).join(","));
  if (initIdx !== 0) {
    throw new Error("potential.layers[0] must map all-zeros state tuple to index 0");
  }

  const S = 1 << expStreams.length;
  const pTerm = new Array(nTerms);
  for (let j = 0; j < nTerms; j++) {
    pTerm[j] = projTable(termAtoms[j].streams, expStreams);
  }

  const gSl = new Array(S);
  const nqBuf = new Int32Array(nSf);

  for (let i = 0; i < width; i++) {
    const modMask = (1n << BigInt(width - i)) - 1n;
    const hasNext = i < width - 1;
    const nextLm = hasNext ? layerMaps[i + 1] : null;
    const nextU = hasNext ? UBig[i + 1] : null;

    gSl.fill(0n);
    for (let sIdx = 0; sIdx < slPos.length; sIdx++) {
      const j = slPos[sIdx];
      const atJ = termAtoms[j];
      const cj = termCoeffs[j];
      const pj = pTerm[j];
      for (let sig = 0; sig < S; sig++) {
        if (atomBit(atJ, i, 0, pj[sig]) === 1) {
          gSl[sig] += cj;
        }
      }
    }
    for (let sig = 0; sig < S; sig++) {
      gSl[sig] &= modMask;
    }

    const qtList = layersTyped[i];
    const uList = UBig[i];

    for (let qIdx = 0; qIdx < qtList.length; qIdx++) {
      const qt = qtList[qIdx];
      const uCur = uList[qIdx];

      for (let sig = 0; sig < S; sig++) {
        let gVal = gSl[sig];
        for (let pk = 0; pk < nSf; pk++) {
          const j = expSf[pk];
          if (atomBit(termAtoms[j], i, qt[pk], pTerm[j][sig]) === 1) {
            gVal += termCoeffs[j];
          }
        }
        gVal &= modMask;

        let uNext = 0n;
        if (hasNext) {
          let nqIdx;
          if (nextLm.canPack) {
            let nqPacked = 0;
            const nextRad = nextLm.radices;
            for (let pk = 0; pk < nSf; pk++) {
              const j = expSf[pk];
              nqPacked = nqPacked * nextRad[pk] + termAtoms[j].nexts[i][qt[pk]][pTerm[j][sig]];
            }
            nqIdx = nextLm.useFlatArr ? nextLm.map[nqPacked] : (nextLm.map.get(nqPacked) ?? -1);
          } else {
            for (let pk = 0; pk < nSf; pk++) {
              const j = expSf[pk];
              nqBuf[pk] = termAtoms[j].nexts[i][qt[pk]][pTerm[j][sig]];
            }
            nqIdx = nextLm.map.get(nqBuf.join(",")) ?? -1;
          }
          if (nqIdx === -1) {
            throw new Error(`potential state closure broken at layer ${i}`);
          }
          uNext = nextU[nqIdx];
        }

        const rhsVal = (gVal + (uNext << 1n)) & modMask;
        if (uCur !== rhsVal) {
          throw new Error(`potential recurrence failed at layer ${i}, state ${qIdx}`);
        }
      }
    }
  }

  if (((diffW.K + UBig[0][0]) & mask) !== 0n) {
    throw new Error("Final telescope check failed: (diff_w.K + U[0][0]) mod 2^width !== 0");
  }
}

// ============================================================================
// Section 6: Family 2 — RULE1_SYNTACTIC_MINTERM_POLY & RULE1_ATOM_SIMP_MINTERM_POLY
// ============================================================================

const EMPTY_MON = Object.freeze([]);

function emptyPoly() {
  return new Map();
}

function constPoly(vBig) {
  const m = new Map();
  if (vBig !== 0n) {
    m.set("", { mon: EMPTY_MON, coeff: vBig });
  }
  return m;
}

function singleSymPoly(symId, coeffBig) {
  const m = new Map();
  if (coeffBig !== 0n) {
    m.set(String(symId), { mon: [symId], coeff: coeffBig });
  }
  return m;
}

function mergeSortedMonomials(m1, m2) {
  const n1 = m1.length;
  const n2 = m2.length;
  if (n1 === 0) return m2;
  if (n2 === 0) return m1;
  const out = new Array(n1 + n2);
  let i = 0;
  let j = 0;
  let k = 0;
  while (i < n1 && j < n2) {
    if (m1[i] <= m2[j]) out[k++] = m1[i++];
    else out[k++] = m2[j++];
  }
  while (i < n1) out[k++] = m1[i++];
  while (j < n2) out[k++] = m2[j++];
  return out;
}

function polyAdd(p1, p2, mask, signBig) {
  const out = new Map();
  for (const [k, e1] of p1.entries()) {
    out.set(k, { mon: e1.mon, coeff: e1.coeff });
  }
  for (const [k, e2] of p2.entries()) {
    const prev = out.get(k);
    if (prev === undefined) {
      const nc = (signBig * e2.coeff) & mask;
      if (nc !== 0n) out.set(k, { mon: e2.mon, coeff: nc });
    } else {
      const nc = (prev.coeff + signBig * e2.coeff) & mask;
      if (nc === 0n) out.delete(k);
      else prev.coeff = nc;
    }
  }
  if (out.size > POLY_CAP) {
    throw new Error(`[POLY_CAP] Polynomial term cap (${POLY_CAP}) exceeded in poly_add`);
  }
  return out;
}

function polyScale(p1, facBig, mask) {
  const f = facBig & mask;
  if (f === 0n || p1.size === 0) return new Map();
  const out = new Map();
  for (const [k, e1] of p1.entries()) {
    const nc = (e1.coeff * f) & mask;
    if (nc !== 0n) out.set(k, { mon: e1.mon, coeff: nc });
  }
  return out;
}

function polyMul(p1, p2, mask) {
  if (p1.size === 0 || p2.size === 0) return new Map();
  const out = new Map();
  for (const [k1, e1] of p1.entries()) {
    const c1 = e1.coeff;
    const m1 = e1.mon;
    const m1Empty = m1.length === 0;
    for (const [k2, e2] of p2.entries()) {
      if (m1.length + e2.mon.length > MAX_MONOMIAL_EXP) {
        throw new Error(`[EXP_LIMIT] Rule 1 monomial degree exceeds ${MAX_MONOMIAL_EXP}`);
      }
      const prod = (c1 * e2.coeff) & mask;
      if (prod === 0n) continue;
      let m;
      let key;
      if (m1Empty) {
        m = e2.mon;
        key = k2;
      } else if (e2.mon.length === 0) {
        m = m1;
        key = k1;
      } else {
        m = mergeSortedMonomials(m1, e2.mon);
        key = m.join(",");
      }
      const prev = out.get(key);
      if (prev !== undefined) {
        const nc = (prev.coeff + prod) & mask;
        if (nc === 0n) out.delete(key);
        else prev.coeff = nc;
      } else {
        out.set(key, { mon: m, coeff: prod });
        if (out.size > POLY_CAP) {
          throw new Error(`[POLY_CAP] Polynomial term cap (${POLY_CAP}) exceeded in poly_mul`);
        }
      }
    }
  }
  return out;
}

function polyEq(p1, p2) {
  if (p1.size !== p2.size) return false;
  for (const [k, e1] of p1.entries()) {
    const e2 = p2.get(k);
    if (e2 === undefined || e1.coeff !== e2.coeff) return false;
  }
  return true;
}

function parsePolyList(rawList, mask) {
  reqArray(rawList, "poly must be an array");
  const out = new Map();
  for (let i = 0; i < rawList.length; i++) {
    const item = reqArray(rawList[i], `poly[${i}] must be a [monomial, coeff] pair`);
    if (item.length !== 2) throw new Error(`poly[${i}] length !== 2`);
    const rawMon = reqArray(item[0], `poly[${i}][0] monomial must be an array`);
    if (rawMon.length > MAX_MONOMIAL_EXP) {
      throw new Error(`[EXP_LIMIT] poly[${i}] monomial degree exceeds ${MAX_MONOMIAL_EXP}`);
    }
    const mon = new Array(rawMon.length);
    for (let j = 0; j < rawMon.length; j++) {
      const sym = reqSafeInt(rawMon[j], `poly[${i}] monomial symbol must be an integer`);
      if (sym < 0) throw new Error(`poly[${i}] monomial symbol must be >= 0`);
      if (j > 0 && mon[j - 1] > sym) {
        throw new Error(`poly[${i}] monomial must be sorted non-decreasing`);
      }
      mon[j] = sym;
    }
    const coeff = reqIntBig(item[1], `poly[${i}] coeff must be an integer`);
    if (coeff < 1n || coeff > mask) {
      throw new Error(`poly[${i}] coeff must be in [1, mask]`);
    }
    const key = mon.join(",");
    if (out.has(key)) {
      throw new Error("Duplicate monomial in poly list");
    }
    out.set(key, { mon, coeff });
  }
  return out;
}

function mintermFormula(sig, varNames) {
  const t = varNames.length;
  if (t === 0) return "(-1)";
  if (t === 1) {
    return (sig & 1) === 1 ? varNames[0] : `(~${varNames[0]})`;
  }
  const parts = new Array(t);
  for (let i = 0; i < t; i++) {
    parts[i] = ((sig >>> i) & 1) === 1 ? varNames[i] : `(~${varNames[i]})`;
  }
  return `(${parts.join(" & ")})`;
}

function verifyMintermBasis(rawBasis, varNames, S) {
  reqArray(rawBasis, "minterm_basis must be an array");
  const declaredSigs = new Set();
  let prevSig = 0;
  for (let i = 0; i < rawBasis.length; i++) {
    const ent = reqPlainObject(rawBasis[i], `minterm_basis[${i}] must be an object`);
    const sig = reqIntInRange(ent.sig, 1, S - 1, `minterm_basis[${i}].sig out of range`);
    if (sig <= prevSig) {
      throw new Error("minterm_basis sigs must be strictly increasing");
    }
    const symId = reqSafeInt(ent.sym_id, `minterm_basis[${i}].sym_id must be an integer`);
    if (symId !== sig - 1) {
      throw new Error(`minterm_basis[${i}].sym_id must equal sig - 1`);
    }
    const formula = reqString(ent.formula, `minterm_basis[${i}].formula must be a string`);
    if (formula !== mintermFormula(sig, varNames)) {
      throw new Error(`minterm_basis[${i}].formula mismatch`);
    }
    declaredSigs.add(sig);
    prevSig = sig;
  }
  return declaredSigs;
}

function pureBoolTts(g, varToIdx, width, t) {
  const S = 1 << t;
  const mask = (1n << BigInt(width)) - 1n;
  const tts = new Array(g.nodes.length).fill(null);
  const topo = reachablePostOrderGraph(g, g.root);

  for (let i = 0; i < topo.length; i++) {
    const u = topo[i];
    const nd = g.nodes[u];
    const op = nd.op;

    if (op === "VAR") {
      const idx = varToIdx.get(nd.name);
      if (idx === undefined) throw new Error(`Unknown variable ${nd.name}`);
      const tt = new Uint8Array(S);
      const bit = 1 << idx;
      for (let sig = 0; sig < S; sig++) {
        tt[sig] = (sig & bit) !== 0 ? 1 : 0;
      }
      tts[u] = tt;
    } else if (op === "CONST") {
      const v = nd.val & mask;
      if (v === 0n) {
        tts[u] = new Uint8Array(S);
      } else if (v === mask) {
        const tt = new Uint8Array(S);
        tt.fill(1);
        tts[u] = tt;
      } else {
        tts[u] = null;
      }
    } else if (op === "NOT") {
      const c = tts[nd.lhs];
      if (c !== null) {
        const tt = new Uint8Array(S);
        for (let sig = 0; sig < S; sig++) tt[sig] = 1 - c[sig];
        tts[u] = tt;
      }
    } else if (op === "AND" || op === "OR" || op === "XOR") {
      const cl = tts[nd.lhs];
      const cr = tts[nd.rhs];
      if (cl !== null && cr !== null) {
        const tt = new Uint8Array(S);
        if (op === "AND") {
          for (let sig = 0; sig < S; sig++) tt[sig] = cl[sig] & cr[sig];
        } else if (op === "OR") {
          for (let sig = 0; sig < S; sig++) tt[sig] = cl[sig] | cr[sig];
        } else {
          for (let sig = 0; sig < S; sig++) tt[sig] = cl[sig] ^ cr[sig];
        }
        tts[u] = tt;
      }
    }
  }
  return tts;
}

function ttToMintermPoly(tt, mask) {
  const b0 = tt[0];
  const p = new Map();
  const usedSigs = [];
  if (b0 === 1) {
    p.set("", { mon: EMPTY_MON, coeff: mask });
  }
  for (let sig = 1; sig < tt.length; sig++) {
    const diff = tt[sig] - b0;
    if (diff !== 0) {
      const c = BigInt(diff) & mask;
      if (c !== 0n) {
        const sym = sig - 1;
        p.set(String(sym), { mon: [sym], coeff: c });
        usedSigs.push(sig);
      }
    }
  }
  return { poly: p, usedSigs };
}

function outerNodesTopo(g, width, constMemo) {
  const n = g.nodes.length;
  const state = new Uint8Array(n); // 0: unvisited, 1: expanded, 2: done (in outer)
  const stack = [g.root];
  const topo = [];

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const st = state[u];
    if (st === 0) {
      state[u] = 1;
      const nd = g.nodes[u];
      const op = nd.op;
      if (op === "ADD" || op === "SUB" || op === "MUL") {
        if (state[nd.rhs] === 0) stack.push(nd.rhs);
        if (state[nd.lhs] === 0) stack.push(nd.lhs);
      } else if (op === "NEG" || op === "NOT") {
        if (state[nd.lhs] === 0) stack.push(nd.lhs);
      } else if (op === "SHL") {
        validateShlShiftZ(evalConstGraphZ(g, nd.rhs, width, constMemo), width);
        if (state[nd.lhs] === 0) stack.push(nd.lhs);
      }
    } else {
      stack.pop();
      if (st === 1) {
        state[u] = 2;
        topo.push(u);
      }
    }
  }
  return topo;
}

function expandRule1Graph(g, varToIdx, width, t, mask, usedSigsActual, onNonPureBitwise) {
  const tts = pureBoolTts(g, varToIdx, width, t);
  const constMemo = new Map();
  const outerTopo = outerNodesTopo(g, width, constMemo);
  const pmemo = new Map();
  const negOnePoly = constPoly(mask);

  for (let i = 0; i < outerTopo.length; i++) {
    const u = outerTopo[i];
    const nd = g.nodes[u];
    const op = nd.op;

    if (op === "CONST") {
      pmemo.set(u, constPoly(nd.val & mask));
    } else if (op === "VAR") {
      const { poly, usedSigs } = ttToMintermPoly(tts[u], mask);
      for (let j = 0; j < usedSigs.length; j++) usedSigsActual.add(usedSigs[j]);
      pmemo.set(u, poly);
    } else if (op === "NEG") {
      pmemo.set(u, polyScale(pmemo.get(nd.lhs), -1n, mask));
    } else if (op === "NOT") {
      pmemo.set(u, polyAdd(polyScale(pmemo.get(nd.lhs), -1n, mask), negOnePoly, mask, 1n));
    } else if (op === "ADD") {
      pmemo.set(u, polyAdd(pmemo.get(nd.lhs), pmemo.get(nd.rhs), mask, 1n));
    } else if (op === "SUB") {
      pmemo.set(u, polyAdd(pmemo.get(nd.lhs), pmemo.get(nd.rhs), mask, -1n));
    } else if (op === "MUL") {
      pmemo.set(u, polyMul(pmemo.get(nd.lhs), pmemo.get(nd.rhs), mask));
    } else if (op === "SHL") {
      const sv = validateShlShiftZ(evalConstGraphZ(g, nd.rhs, width, constMemo), width);
      pmemo.set(u, sv >= BigInt(width) ? emptyPoly() : polyScale(pmemo.get(nd.lhs), 1n << sv, mask));
    } else if (op === "AND" || op === "OR" || op === "XOR") {
      if (tts[u] !== null) {
        const { poly, usedSigs } = ttToMintermPoly(tts[u], mask);
        for (let j = 0; j < usedSigs.length; j++) usedSigsActual.add(usedSigs[j]);
        pmemo.set(u, poly);
      } else {
        pmemo.set(u, onNonPureBitwise(g, u));
      }
    } else {
      throw new Error(`[UNSUPPORTED_OP] Unsupported outer operator '${op}' in Rule 1`);
    }
  }

  return pmemo.get(g.root);
}

function atomFullTtIf1StateInv(at, width, t, allStreamsArr) {
  if (at.width !== width || !at.is_stateless) return null;
  const o0 = at.outs[0][0];
  for (let i = 1; i < at.width; i++) {
    if (at.outs[i][0] !== o0) return null;
  }
  const S = 1 << t;
  const proj = projTable(at.streams, allStreamsArr);
  const tt = new Uint8Array(S);
  for (let sig = 0; sig < S; sig++) {
    tt[sig] = atomBit(at, 0, 0, proj[sig]);
  }
  return tt;
}

function verifyRule1Syntactic(cert, width, g1, g2) {
  reqPlainObject(cert, "RULE1_SYNTACTIC_MINTERM_POLY cert must be a plain JSON object");
  if (cert.cert_type !== "RULE1_SYNTACTIC_MINTERM_POLY") {
    throw new Error(
      `Expected cert_type 'RULE1_SYNTACTIC_MINTERM_POLY', got '${String(cert.cert_type)}'`
    );
  }
  const varNames = checkCommonHeader(cert, width, g1, g2);
  const t = varNames.length;
  if (t > MAX_STREAM_VARS) {
    throw new Error("[STREAM_VARS] Too many variables for Rule 1 minterm basis");
  }
  const S = 1 << t;
  const mask = (1n << BigInt(width)) - 1n;

  const expPoly = reqArray(cert.expanded_poly, "cert.expanded_poly must be an array");
  if (expPoly.length !== 0) {
    throw new Error("cert.expanded_poly must equal []");
  }

  const varToIdx = new Map();
  for (let i = 0; i < t; i++) varToIdx.set(varNames[i], i);

  const declaredSigs = verifyMintermBasis(cert.minterm_basis, varNames, S);

  const rawOpaque = reqArray(cert.opaque_atoms, "cert.opaque_atoms must be an array");
  const interner = new CanonicalAstInterner();
  const opaqueKeyToSid = new Map();

  for (let idx = 0; idx < rawOpaque.length; idx++) {
    const ent = reqPlainObject(rawOpaque[idx], `opaque_atoms[${idx}] must be an object`);
    const symId = reqSafeInt(ent.sym_id, `opaque_atoms[${idx}].sym_id must be an integer`);
    if (symId !== S + idx) {
      throw new Error(`opaque_atoms[${idx}].sym_id must equal S + idx`);
    }
    const exprStr = reqString(ent.expr, `opaque_atoms[${idx}].expr must be a string`);
    const go = parseStandalone(exprStr, width);
    checkVarSubset(go.var_set, varToIdx, `opaque_atoms[${idx}]`);
    const ck = canonicalAstKeyGraph(go, go.root, interner);
    if (opaqueKeyToSid.has(ck)) {
      throw new Error(`Duplicate canonical AST in opaque_atoms[${idx}]`);
    }
    opaqueKeyToSid.set(ck, symId);
  }

  const rawExpansions = reqArray(cert.atom_expansions, "cert.atom_expansions must be an array");
  for (let idx = 0; idx < rawExpansions.length; idx++) {
    const ent = reqPlainObject(rawExpansions[idx], `atom_expansions[${idx}] must be an object`);
    const exprStr = reqString(ent.expr, `atom_expansions[${idx}].expr must be a string`);
    const declP = parsePolyList(ent.poly, mask);
    const ga = parseStandalone(exprStr, width);
    checkVarSubset(ga.var_set, varToIdx, `atom_expansions[${idx}]`);
    const ttsA = pureBoolTts(ga, varToIdx, width, t);
    if (ttsA[ga.root] === null) {
      throw new Error(`atom_expansions[${idx}] is not a pure-Boolean expression`);
    }
    const { poly: trueP } = ttToMintermPoly(ttsA[ga.root], mask);
    if (!polyEq(declP, trueP)) {
      throw new Error(`atom_expansions[${idx}] polynomial mismatch`);
    }
  }

  const usedSigsActual = new Set();
  const usedOpaqueSids = new Set();
  const g1InternMemo = new Map();
  const g2InternMemo = new Map();

  const p1 = expandRule1Graph(g1, varToIdx, width, t, mask, usedSigsActual, (g, u) => {
    const ck = canonicalAstKeyGraph(g, u, interner, g1InternMemo);
    const sid = opaqueKeyToSid.get(ck);
    if (sid === undefined) {
      throw new Error("Undeclared opaque bitwise subtree in obf");
    }
    usedOpaqueSids.add(sid);
    return singleSymPoly(sid, 1n);
  });

  const p2 = expandRule1Graph(g2, varToIdx, width, t, mask, usedSigsActual, (g, u) => {
    const ck = canonicalAstKeyGraph(g, u, interner, g2InternMemo);
    const sid = opaqueKeyToSid.get(ck);
    if (sid === undefined) {
      throw new Error("Undeclared opaque bitwise subtree in out");
    }
    usedOpaqueSids.add(sid);
    return singleSymPoly(sid, 1n);
  });

  const diff = polyAdd(p1, p2, mask, -1n);
  if (!setsEqual(usedSigsActual, declaredSigs)) {
    throw new Error("used_sigs_actual does not match minterm_basis declared_sigs");
  }
  if (usedOpaqueSids.size !== opaqueKeyToSid.size) {
    throw new Error("Unused entries present in opaque_atoms");
  }
  if (diff.size !== 0) {
    throw new Error("Expanded outer polynomial difference is nonzero");
  }
}

function verifyRule1AtomSimp(cert, width, g1, g2) {
  reqPlainObject(cert, "RULE1_ATOM_SIMP_MINTERM_POLY cert must be a plain JSON object");
  if (cert.cert_type !== "RULE1_ATOM_SIMP_MINTERM_POLY") {
    throw new Error(
      `Expected cert_type 'RULE1_ATOM_SIMP_MINTERM_POLY', got '${String(cert.cert_type)}'`
    );
  }
  const varNames = checkCommonHeader(cert, width, g1, g2);
  const t = varNames.length;
  if (t > MAX_STREAM_VARS) {
    throw new Error("[STREAM_VARS] Too many variables for Rule 1 minterm basis");
  }
  const S = 1 << t;
  const mask = (1n << BigInt(width)) - 1n;

  const expPoly = reqArray(cert.expanded_poly, "cert.expanded_poly must be an array");
  if (expPoly.length !== 0) {
    throw new Error("cert.expanded_poly must equal []");
  }

  const varToIdx = new Map();
  const allStreamsArr = new Array(t);
  for (let i = 0; i < t; i++) {
    varToIdx.set(varNames[i], i);
    allStreamsArr[i] = i;
  }

  const declaredSigs = verifyMintermBasis(cert.minterm_basis, varNames, S);
  const { atoms, derivs } = verifyAtomsAndDerivations(cert.atoms, cert.derivations, t, width);

  const rawSymAtoms = reqArray(cert.symbolic_atoms, "cert.symbolic_atoms must be an array");
  const atomIdToSym = new Map();
  for (let idx = 0; idx < rawSymAtoms.length; idx++) {
    const ent = reqPlainObject(rawSymAtoms[idx], `symbolic_atoms[${idx}] must be an object`);
    const symId = reqSafeInt(ent.sym_id, `symbolic_atoms[${idx}].sym_id must be an integer`);
    if (symId !== S + idx) {
      throw new Error(`symbolic_atoms[${idx}].sym_id must equal S + idx`);
    }
    const aid = reqIntInRange(
      ent.atom_id,
      0,
      atoms.length - 1,
      `symbolic_atoms[${idx}].atom_id out of range`
    );
    if (atomIdToSym.has(aid)) {
      throw new Error(`Duplicate atom_id ${aid} in symbolic_atoms`);
    }
    const at = atoms[aid];
    if (at.width !== width) {
      throw new Error(`symbolic_atoms[${idx}] atom width !== ${width}`);
    }
    if (at.is_const || atomFullTtIf1StateInv(at, width, t, allStreamsArr) !== null) {
      throw new Error(`symbolic_atoms[${idx}] must not be constant or 1-state layer-invariant`);
    }
    atomIdToSym.set(aid, symId);
  }

  const rawSimp = reqArray(cert.simplified_subtrees, "cert.simplified_subtrees must be an array");
  const interner = new CanonicalAstInterner();
  const simpKeyToPoly = new Map();

  for (let idx = 0; idx < rawSimp.length; idx++) {
    const ent = reqPlainObject(
      rawSimp[idx],
      `simplified_subtrees[${idx}] must be an object`
    );
    const exprStr = reqString(ent.expr, `simplified_subtrees[${idx}].expr must be a string`);
    const gs = parseStandalone(exprStr, width);
    checkVarSubset(gs.var_set, varToIdx, `simplified_subtrees[${idx}]`);

    const { nodeMap: nmS, topo: topoS } = parseCertDagAndMatch(ent.subdag, varNames, gs, width);
    const { rootBitAtom } = verifyDagNodeProofs(
      nmS,
      topoS,
      ent.node_proofs,
      width,
      atoms,
      derivs
    );
    if (rootBitAtom === null) {
      throw new Error(`simplified_subtrees[${idx}] root has no bit_atom`);
    }
    const declResAid = reqSafeInt(
      ent.result_atom_id,
      `simplified_subtrees[${idx}].result_atom_id must be an integer`
    );
    if (declResAid !== rootBitAtom) {
      throw new Error(`simplified_subtrees[${idx}].result_atom_id mismatch`);
    }

    const at = atoms[rootBitAtom];
    let trueP;
    let usedSub = [];
    if (at.is_const) {
      trueP = constPoly(at.const_val & mask);
    } else {
      const tt = atomFullTtIf1StateInv(at, width, t, allStreamsArr);
      if (tt !== null) {
        const res = ttToMintermPoly(tt, mask);
        trueP = res.poly;
        usedSub = res.usedSigs;
      } else {
        const sym = atomIdToSym.get(rootBitAtom);
        if (sym === undefined) {
          throw new Error(`simplified_subtrees[${idx}] result atom missing from symbolic_atoms`);
        }
        trueP = singleSymPoly(sym, 1n);
      }
    }

    const declP = parsePolyList(ent.poly, mask);
    if (!polyEq(declP, trueP)) {
      throw new Error(`simplified_subtrees[${idx}] poly mismatch`);
    }

    const ck = canonicalAstKeyGraph(gs, gs.root, interner);
    if (simpKeyToPoly.has(ck)) {
      throw new Error(`Duplicate canonical AST in simplified_subtrees[${idx}]`);
    }
    simpKeyToPoly.set(ck, { poly: trueP, usedSigs: usedSub });
  }

  const usedSigsActual = new Set();
  const usedSimpKeys = new Set();
  const g1InternMemo = new Map();
  const g2InternMemo = new Map();

  const p1 = expandRule1Graph(g1, varToIdx, width, t, mask, usedSigsActual, (g, u) => {
    const ck = canonicalAstKeyGraph(g, u, interner, g1InternMemo);
    const hit = simpKeyToPoly.get(ck);
    if (hit === undefined) {
      throw new Error("Missing simplified_subtrees entry for bitwise subtree in obf");
    }
    usedSimpKeys.add(ck);
    for (let j = 0; j < hit.usedSigs.length; j++) usedSigsActual.add(hit.usedSigs[j]);
    return hit.poly;
  });

  const p2 = expandRule1Graph(g2, varToIdx, width, t, mask, usedSigsActual, (g, u) => {
    const ck = canonicalAstKeyGraph(g, u, interner, g2InternMemo);
    const hit = simpKeyToPoly.get(ck);
    if (hit === undefined) {
      throw new Error("Missing simplified_subtrees entry for bitwise subtree in out");
    }
    usedSimpKeys.add(ck);
    for (let j = 0; j < hit.usedSigs.length; j++) usedSigsActual.add(hit.usedSigs[j]);
    return hit.poly;
  });

  const diff = polyAdd(p1, p2, mask, -1n);
  if (!setsEqual(usedSigsActual, declaredSigs)) {
    throw new Error("used_sigs_actual does not match minterm_basis declared_sigs");
  }
  if (usedSimpKeys.size !== simpKeyToPoly.size) {
    throw new Error("Unused entries present in simplified_subtrees");
  }
  if (diff.size !== 0) {
    throw new Error("Expanded outer polynomial difference is nonzero");
  }
}

// ============================================================================
// Section 7: Family 3 — RULE2_FALLING_FACTORIAL Verifier
// ============================================================================

function epConst(zk, zkKey, valBig) {
  const m = new Map();
  if (valBig !== 0n) {
    m.set(zkKey, { exps: zk, coeff: valBig });
  }
  return m;
}

function epAdd(p1, p2, mask, signBig) {
  const out = new Map();
  for (const [k, e1] of p1.entries()) {
    out.set(k, { exps: e1.exps, coeff: e1.coeff });
  }
  for (const [k, e2] of p2.entries()) {
    const prev = out.get(k);
    if (prev === undefined) {
      const nc = (signBig * e2.coeff) & mask;
      if (nc !== 0n) out.set(k, { exps: e2.exps, coeff: nc });
    } else {
      const nc = (prev.coeff + signBig * e2.coeff) & mask;
      if (nc === 0n) out.delete(k);
      else prev.coeff = nc;
    }
  }
  if (out.size > POLY_CAP) {
    throw new Error(`[POLY_CAP] Polynomial term cap (${POLY_CAP}) exceeded in ep_add`);
  }
  return out;
}

function epScale(p1, facBig, mask) {
  const f = facBig & mask;
  if (f === 0n || p1.size === 0) return new Map();
  const out = new Map();
  for (const [k, e1] of p1.entries()) {
    const nc = (e1.coeff * f) & mask;
    if (nc !== 0n) out.set(k, { exps: e1.exps, coeff: nc });
  }
  return out;
}

function epMul(p1, p2, mask, nv) {
  if (p1.size === 0 || p2.size === 0) return new Map();
  const out = new Map();
  for (const [, e1] of p1.entries()) {
    const c1 = e1.coeff;
    const x1 = e1.exps;
    for (const [, e2] of p2.entries()) {
      const x2 = e2.exps;
      const ek = new Array(nv);
      for (let i = 0; i < nv; i++) {
        const sum = x1[i] + x2[i];
        if (sum > MAX_MONOMIAL_EXP) {
          throw new Error(`[EXP_LIMIT] Monomial exponent ${sum} exceeds ${MAX_MONOMIAL_EXP}`);
        }
        ek[i] = sum;
      }
      const prod = (c1 * e2.coeff) & mask;
      if (prod === 0n) continue;
      const key = ek.join(",");
      const prev = out.get(key);
      if (prev !== undefined) {
        const nc = (prev.coeff + prod) & mask;
        if (nc === 0n) out.delete(key);
        else prev.coeff = nc;
      } else {
        out.set(key, { exps: ek, coeff: prod });
        if (out.size > POLY_CAP) {
          throw new Error(`[POLY_CAP] Polynomial term cap (${POLY_CAP}) exceeded in ep_mul`);
        }
      }
    }
  }
  return out;
}

function graphToPowerPoly(g, varToIdx, width, nv, mask, zk, zkKey) {
  const constMemo = new Map();
  const n = g.nodes.length;
  const state = new Uint8Array(n); // 0: unvisited, 1: expanded, 2: done
  const stack = [g.root];
  const topo = [];

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const st = state[u];
    if (st === 0) {
      state[u] = 1;
      const nd = g.nodes[u];
      const op = nd.op;
      if (op === "CONST" || op === "VAR") {
        // leaf
      } else if (op === "NEG" || op === "NOT") {
        if (state[nd.lhs] === 0) stack.push(nd.lhs);
      } else if (op === "ADD" || op === "SUB" || op === "MUL") {
        if (state[nd.rhs] === 0) stack.push(nd.rhs);
        if (state[nd.lhs] === 0) stack.push(nd.lhs);
      } else if (op === "SHL") {
        validateShlShiftZ(evalConstGraphZ(g, nd.rhs, width, constMemo), width);
        if (state[nd.lhs] === 0) stack.push(nd.lhs);
      } else {
        throw new Error(`[UNSUPPORTED_OP] Non-polynomial operator '${op}' in Rule 2`);
      }
    } else {
      stack.pop();
      if (st === 1) {
        state[u] = 2;
        topo.push(u);
      }
    }
  }

  const memo = new Map();
  const negOneEp = epConst(zk, zkKey, mask);

  for (let i = 0; i < topo.length; i++) {
    const u = topo[i];
    const nd = g.nodes[u];
    const op = nd.op;

    if (op === "CONST") {
      memo.set(u, epConst(zk, zkKey, nd.val & mask));
    } else if (op === "VAR") {
      const idx = varToIdx.get(nd.name);
      if (idx === undefined) throw new Error(`Unknown variable '${nd.name}'`);
      const e = zk.slice();
      e[idx] = 1;
      const m = new Map();
      m.set(e.join(","), { exps: e, coeff: 1n });
      memo.set(u, m);
    } else if (op === "NEG") {
      memo.set(u, epScale(memo.get(nd.lhs), -1n, mask));
    } else if (op === "NOT") {
      memo.set(u, epAdd(epScale(memo.get(nd.lhs), -1n, mask), negOneEp, mask, 1n));
    } else if (op === "ADD") {
      memo.set(u, epAdd(memo.get(nd.lhs), memo.get(nd.rhs), mask, 1n));
    } else if (op === "SUB") {
      memo.set(u, epAdd(memo.get(nd.lhs), memo.get(nd.rhs), mask, -1n));
    } else if (op === "MUL") {
      memo.set(u, epMul(memo.get(nd.lhs), memo.get(nd.rhs), mask, nv));
    } else if (op === "SHL") {
      const sv = validateShlShiftZ(evalConstGraphZ(g, nd.rhs, width, constMemo), width);
      memo.set(u, sv >= BigInt(width) ? new Map() : epScale(memo.get(nd.lhs), 1n << sv, mask));
    } else {
      throw new Error(`[UNSUPPORTED_OP] Non-polynomial operator '${op}' in Rule 2`);
    }
  }

  return memo.get(g.root);
}

const STIRLING_CACHE_LIMIT = 128;
const STIRLING_ROWS = [[1n]];

function getStirlingRow(n) {
  if (n < 0 || n > MAX_MONOMIAL_EXP) {
    throw new Error(`[EXP_LIMIT] Stirling degree ${n} exceeds ${MAX_MONOMIAL_EXP}`);
  }
  const cacheCap = n <= STIRLING_CACHE_LIMIT ? n : STIRLING_CACHE_LIMIT;
  while (STIRLING_ROWS.length <= cacheCap) {
    const m = STIRLING_ROWS.length;
    const prev = STIRLING_ROWS[m - 1];
    const row = new Array(m + 1);
    row[0] = 0n;
    for (let k = 1; k < m; k++) {
      row[k] = prev[k - 1] + BigInt(k) * prev[k];
    }
    row[m] = 1n;
    STIRLING_ROWS.push(row);
  }
  if (n <= STIRLING_CACHE_LIMIT) {
    return STIRLING_ROWS[n];
  }
  let prev = STIRLING_ROWS[STIRLING_CACHE_LIMIT];
  for (let m = STIRLING_CACHE_LIMIT + 1; m <= n; m++) {
    const row = new Array(m + 1);
    row[0] = 0n;
    for (let k = 1; k < m; k++) {
      row[k] = prev[k - 1] + BigInt(k) * prev[k];
    }
    row[m] = 1n;
    prev = row;
  }
  return prev;
}

function powerToFfExact(trueMon, nv, mask, zk, zkKey) {
  const trueFf = new Map();

  for (const { exps, coeff } of trueMon.values()) {
    const c = coeff & mask;
    if (c === 0n) continue;

    const active = [];
    for (let i = 0; i < nv; i++) {
      if (exps[i] > 0) active.push([i, exps[i]]);
    }

    if (active.length === 0) {
      const prev = trueFf.get(zkKey);
      if (prev !== undefined) {
        const nc = (prev.coeff + c) & mask;
        if (nc === 0n) trueFf.delete(zkKey);
        else prev.coeff = nc;
      } else {
        trueFf.set(zkKey, { exps: zk.slice(), coeff: c });
        if (trueFf.size > POLY_CAP) {
          throw new Error(`[POLY_CAP] Falling-factorial term cap (${POLY_CAP}) exceeded`);
        }
      }
      continue;
    }

    const nAct = active.length;
    const choices = new Array(nAct);
    let dead = false;
    for (let d = 0; d < nAct; d++) {
      const ei = active[d][1];
      const sRow = getStirlingRow(ei);
      const list = [];
      for (let ki = 1; ki <= ei; ki++) {
        const sk = sRow[ki] & mask;
        if (sk !== 0n) list.push([ki, sk]);
      }
      if (list.length === 0) {
        dead = true;
        break;
      }
      choices[d] = list;
    }
    if (dead) continue;

    const curExps = zk.slice();
    const idxStack = new Int32Array(nAct);
    const accStack = new Array(nAct + 1);
    accStack[0] = c;
    let depth = 0;

    while (depth >= 0) {
      if (depth === nAct) {
        const finalCoeff = accStack[depth];
        const key = curExps.join(",");
        const prev = trueFf.get(key);
        if (prev !== undefined) {
          const nc = (prev.coeff + finalCoeff) & mask;
          if (nc === 0n) trueFf.delete(key);
          else prev.coeff = nc;
        } else {
          trueFf.set(key, { exps: curExps.slice(), coeff: finalCoeff });
          if (trueFf.size > POLY_CAP) {
            throw new Error(`[POLY_CAP] Falling-factorial term cap (${POLY_CAP}) exceeded`);
          }
        }
        depth--;
        continue;
      }

      const cList = choices[depth];
      const pos = idxStack[depth];
      if (pos >= cList.length) {
        idxStack[depth] = 0;
        curExps[active[depth][0]] = 0;
        depth--;
        continue;
      }

      idxStack[depth] = pos + 1;
      const [ki, sk] = cList[pos];
      const nextAcc = (accStack[depth] * sk) & mask;
      if (nextAcc === 0n) continue;

      curExps[active[depth][0]] = ki;
      accStack[depth + 1] = nextAcc;
      depth++;
    }
  }

  return trueFf;
}

function lexLess(a, b) {
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return a[i] < b[i];
  }
  return false;
}

function verifyRule2FallingFactorial(cert, width, g1, g2) {
  reqPlainObject(cert, "RULE2_FALLING_FACTORIAL cert must be a plain JSON object");
  if (cert.cert_type !== "RULE2_FALLING_FACTORIAL") {
    throw new Error(
      `Expected cert_type 'RULE2_FALLING_FACTORIAL', got '${String(cert.cert_type)}'`
    );
  }
  const varNames = checkCommonHeader(cert, width, g1, g2);
  const nv = varNames.length;
  const mask = (1n << BigInt(width)) - 1n;
  const zk = new Array(nv).fill(0);
  const zkKey = zk.join(",");

  const varToIdx = new Map();
  for (let i = 0; i < nv; i++) varToIdx.set(varNames[i], i);

  const p1 = graphToPowerPoly(g1, varToIdx, width, nv, mask, zk, zkKey);
  const p2 = graphToPowerPoly(g2, varToIdx, width, nv, mask, zk, zkKey);
  const trueMon = epAdd(p1, p2, mask, -1n);

  const rawMonPoly = reqArray(cert.monomial_poly, "cert.monomial_poly must be an array");
  let prevExps = null;
  for (let idx = 0; idx < rawMonPoly.length; idx++) {
    const ent = reqPlainObject(rawMonPoly[idx], `monomial_poly[${idx}] must be an object`);
    const rawExps = reqArray(ent.exps, `monomial_poly[${idx}].exps must be an array`);
    if (rawExps.length !== nv) {
      throw new Error(`monomial_poly[${idx}].exps length !== ${nv}`);
    }
    const exps = new Array(nv);
    for (let i = 0; i < nv; i++) {
      const e = reqIntInRange(
        rawExps[i],
        0,
        MAX_MONOMIAL_EXP,
        `[EXP_LIMIT] monomial_poly[${idx}].exps[${i}] must be in [0, ${MAX_MONOMIAL_EXP}]`
      );
      exps[i] = e;
    }
    if (prevExps !== null && !lexLess(prevExps, exps)) {
      throw new Error("monomial_poly exps must be strictly lexicographically increasing");
    }
    const coeff = reqIntBig(ent.coeff, `monomial_poly[${idx}].coeff must be an integer`);
    if (coeff < 1n || coeff > mask) {
      throw new Error(`monomial_poly[${idx}].coeff must be in [1, mask]`);
    }
    const hit = trueMon.get(exps.join(","));
    if (hit === undefined || hit.coeff !== coeff) {
      throw new Error(`monomial_poly[${idx}] does not match true power-monomial difference`);
    }
    prevExps = exps;
  }
  if (rawMonPoly.length !== trueMon.size) {
    throw new Error("monomial_poly length does not match true power-monomial term count");
  }

  const trueFf = powerToFfExact(trueMon, nv, mask, zk, zkKey);

  const rawFfTerms = reqArray(cert.ff_terms, "cert.ff_terms must be an array");
  const widthBig = BigInt(width);
  prevExps = null;

  for (let idx = 0; idx < rawFfTerms.length; idx++) {
    const ent = reqPlainObject(rawFfTerms[idx], `ff_terms[${idx}] must be an object`);
    const rawExps = reqArray(ent.exps, `ff_terms[${idx}].exps must be an array`);
    if (rawExps.length !== nv) {
      throw new Error(`ff_terms[${idx}].exps length !== ${nv}`);
    }
    const exps = new Array(nv);
    for (let i = 0; i < nv; i++) {
      const e = reqIntInRange(
        rawExps[i],
        0,
        MAX_MONOMIAL_EXP,
        `[EXP_LIMIT] ff_terms[${idx}].exps[${i}] must be in [0, ${MAX_MONOMIAL_EXP}]`
      );
      exps[i] = e;
    }
    if (prevExps !== null && !lexLess(prevExps, exps)) {
      throw new Error("ff_terms exps must be strictly lexicographically increasing");
    }

    const coeff = reqIntBig(ent.coeff, `ff_terms[${idx}].coeff must be an integer`);
    if (coeff < 1n || coeff > mask) {
      throw new Error(`ff_terms[${idx}].coeff must be in [1, mask]`);
    }

    const declV2c = reqIntBig(ent.v2_coeff, `ff_terms[${idx}].v2_coeff must be an integer`);
    const rawV2Facts = reqArray(ent.v2_facts, `ff_terms[${idx}].v2_facts must be an array`);
    if (rawV2Facts.length !== nv) {
      throw new Error(`ff_terms[${idx}].v2_facts length !== ${nv}`);
    }
    const declV2s = reqIntBig(ent.v2_sum, `ff_terms[${idx}].v2_sum must be an integer`);

    const trueV2c = v2BigInt(coeff);
    if (declV2c !== trueV2c) {
      throw new Error(`ff_terms[${idx}].v2_coeff mismatch`);
    }

    let trueV2s = trueV2c;
    for (let i = 0; i < nv; i++) {
      const di = BigInt(exps[i]);
      const trueV2f = di - popcountBigInt(di);
      const declV2f = reqIntBig(rawV2Facts[i], `ff_terms[${idx}].v2_facts[${i}] must be an integer`);
      if (declV2f !== trueV2f) {
        throw new Error(`ff_terms[${idx}].v2_facts[${i}] mismatch`);
      }
      trueV2s += trueV2f;
    }

    if (declV2s !== trueV2s) {
      throw new Error(`ff_terms[${idx}].v2_sum mismatch`);
    }
    if (trueV2s < widthBig) {
      throw new Error(`ff_terms[${idx}] 2-adic valuation ${trueV2s} < width ${width}`);
    }

    const hit = trueFf.get(exps.join(","));
    if (hit === undefined || hit.coeff !== coeff) {
      throw new Error(`ff_terms[${idx}] does not match true falling-factorial expansion`);
    }
    prevExps = exps;
  }

  if (rawFfTerms.length !== trueFf.size) {
    throw new Error("ff_terms omitted nonzero falling-factorial terms");
  }
}

// ============================================================================
// Section 8: Family 4 — N1_LAYERED_SUBMODULE (version = 1, Option 乙)
// ============================================================================

function n1PolyMul(p1, p2, mask) {
  if (p1.size === 0 || p2.size === 0) return new Map();
  const out = new Map();
  for (const [k1, e1] of p1.entries()) {
    const c1 = e1.coeff;
    const m1 = e1.mon;
    const m1Empty = m1.length === 0;
    for (const [k2, e2] of p2.entries()) {
      if (m1.length + e2.mon.length > MAX_COORD_LEN) {
        throw new Error(
          `[N1_COORD_LEN_LIMIT] Outer polynomial monomial degree exceeds ${MAX_COORD_LEN}`
        );
      }
      const prod = (c1 * e2.coeff) & mask;
      if (prod === 0n) continue;
      let m;
      let key;
      if (m1Empty) {
        m = e2.mon;
        key = k2;
      } else if (e2.mon.length === 0) {
        m = m1;
        key = k1;
      } else {
        m = mergeSortedMonomials(m1, e2.mon);
        key = m.join(",");
      }
      const prev = out.get(key);
      if (prev !== undefined) {
        const nc = (prev.coeff + prod) & mask;
        if (nc === 0n) out.delete(key);
        else prev.coeff = nc;
      } else {
        out.set(key, { mon: m, coeff: prod });
        if (out.size > POLY_CAP) {
          throw new Error(`[POLY_CAP] Polynomial term cap (${POLY_CAP}) exceeded in _n1_poly_mul`);
        }
      }
    }
  }
  return out;
}

function expandN1Graph(
  g,
  varToIdx,
  width,
  t,
  mask,
  interner,
  simpKeyToPoly,
  usedSimpKeys,
  usedSigsActual
) {
  const tts = pureBoolTts(g, varToIdx, width, t);
  const constMemo = new Map();
  const outerTopo = outerNodesTopo(g, width, constMemo);
  const pmemo = new Map();
  const internMemo = new Map();
  const negOnePoly = constPoly(mask);

  for (let i = 0; i < outerTopo.length; i++) {
    const u = outerTopo[i];
    const nd = g.nodes[u];
    const op = nd.op;

    if (op === "CONST") {
      pmemo.set(u, constPoly(nd.val & mask));
    } else if (op === "NEG") {
      pmemo.set(u, polyScale(pmemo.get(nd.lhs), -1n, mask));
    } else if (op === "NOT") {
      pmemo.set(u, polyAdd(polyScale(pmemo.get(nd.lhs), -1n, mask), negOnePoly, mask, 1n));
    } else if (op === "ADD") {
      pmemo.set(u, polyAdd(pmemo.get(nd.lhs), pmemo.get(nd.rhs), mask, 1n));
    } else if (op === "SUB") {
      pmemo.set(u, polyAdd(pmemo.get(nd.lhs), pmemo.get(nd.rhs), mask, -1n));
    } else if (op === "MUL") {
      pmemo.set(u, n1PolyMul(pmemo.get(nd.lhs), pmemo.get(nd.rhs), mask));
    } else if (op === "SHL") {
      const sv = validateShlShiftZ(evalConstGraphZ(g, nd.rhs, width, constMemo), width);
      pmemo.set(u, sv >= BigInt(width) ? emptyPoly() : polyScale(pmemo.get(nd.lhs), 1n << sv, mask));
    } else if (op === "VAR" || op === "AND" || op === "OR" || op === "XOR") {
      const ck = canonicalAstKeyGraph(g, u, interner, internMemo);
      const hit = simpKeyToPoly.get(ck);
      if (hit !== undefined) {
        usedSimpKeys.add(ck);
        for (let j = 0; j < hit.usedSigs.length; j++) usedSigsActual.add(hit.usedSigs[j]);
        pmemo.set(u, hit.poly);
      } else {
        if (tts[u] === null) {
          throw new Error("Non-pure-Boolean bitwise subtree missing from simplified_subtrees");
        }
        const { poly: pTt, usedSigs: usTt } = ttToMintermPoly(tts[u], mask);
        for (let j = 0; j < usTt.length; j++) usedSigsActual.add(usTt[j]);
        pmemo.set(u, pTt);
      }
    } else {
      throw new Error(`[UNSUPPORTED_OP] Disallowed outer operator '${op}' in N1_LAYERED_SUBMODULE`);
    }
  }

  return pmemo.get(g.root);
}

function stateMonKey(mon) {
  const n = mon.length;
  if (n === 0) return "";
  if (n === 1) return `${mon[0][0]}:${mon[0][1]}`;
  const parts = new Array(n);
  for (let i = 0; i < n; i++) {
    parts[i] = `${mon[i][0]}:${mon[i][1]}`;
  }
  return parts.join(",");
}

function insertStateFactor(mPrev, sid, nq) {
  const n = mPrev.length;
  if (n === 0) return [[sid, nq]];
  const out = new Array(n + 1);
  let ins = 0;
  while (ins < n) {
    const p = mPrev[ins];
    if (p[0] < sid || (p[0] === sid && p[1] <= nq)) {
      out[ins] = p;
      ins++;
    } else {
      break;
    }
  }
  out[ins] = [sid, nq];
  for (let j = ins; j < n; j++) {
    out[j + 1] = mPrev[j];
  }
  return out;
}

function inHowellEchelonSpan(target, bMap, gens, mask) {
  if (target.size === 0) return true;
  const work = new Map();
  for (const [coordKey, { coeff }] of target.entries()) {
    const col = bMap.get(coordKey);
    if (col === undefined) return false;
    work.set(col, coeff);
  }

  for (let gIdx = 0; gIdx < gens.length; gIdx++) {
    if (work.size === 0) break;
    const { pivCol, pivLowMask, pivExpBig, entries } = gens[gIdx];
    const vPiv = work.get(pivCol);
    if (vPiv === undefined || vPiv === 0n) continue;
    if ((vPiv & pivLowMask) !== 0n) return false;
    const qMult = vPiv >> pivExpBig;
    for (let eIdx = 0; eIdx < entries.length; eIdx++) {
      const [col, gC] = entries[eIdx];
      const nv = ((work.get(col) ?? 0n) - qMult * gC) & mask;
      if (nv === 0n) work.delete(col);
      else work.set(col, nv);
    }
  }

  return work.size === 0;
}

function verifyN1LayeredSubmodule(obf, outExpr, width, cert) {
  // 1. Header, parsing, and var_names (CERTIFICATE_FORMAT.md §8.3 step 1)
  reqPlainObject(cert, "N1_LAYERED_SUBMODULE cert must be a plain JSON object");
  if (cert.cert_type !== "N1_LAYERED_SUBMODULE") {
    throw new Error(
      `Expected cert_type 'N1_LAYERED_SUBMODULE', got '${String(cert.cert_type)}'`
    );
  }
  const ver = reqIntBig(cert.version, "N1_LAYERED_SUBMODULE cert.version must be an integer");
  if (ver !== 1n) {
    throw new Error(`Unsupported N1_LAYERED_SUBMODULE version: ${ver}`);
  }
  const w = reqIntInRange(
    width,
    1,
    MAX_WIDTH,
    `[WIDTH_LIMIT] width must be an integer in [1, ${MAX_WIDTH}]`
  );
  const declW = reqIntBig(cert.width, "N1_LAYERED_SUBMODULE cert.width must be an integer");
  if (declW !== BigInt(w)) {
    throw new Error(`cert.width (${declW}) does not match width (${w})`);
  }
  const mask = (1n << BigInt(w)) - 1n;

  const g1 = parseStandalone(obf, w);
  const g2 = parseStandalone(outExpr, w);
  checkGraphPermitted11Ops(g1);
  checkGraphPermitted11Ops(g2);

  const unionSet = new Set(g1.var_set);
  for (const v of g2.var_set) unionSet.add(v);
  const expectedVars = asciiSortedUnique(unionSet);

  const rawVars = reqArray(cert.var_names, "cert.var_names must be an array");
  const varNames = new Array(rawVars.length);
  for (let i = 0; i < rawVars.length; i++) {
    varNames[i] = reqString(rawVars[i], `cert.var_names[${i}] must be a string`);
  }
  if (varNames.length !== expectedVars.length) {
    throw new Error("cert.var_names does not match expression variables");
  }
  for (let i = 0; i < varNames.length; i++) {
    if (varNames[i] !== expectedVars[i]) {
      throw new Error("cert.var_names does not match expression variables");
    }
  }

  const t = varNames.length;
  if (t > MAX_N1_VARS) {
    throw new Error(`[N1_VARS_LIMIT] var_names.length (${t}) exceeds ${MAX_N1_VARS}`);
  }
  const S = 1 << t;

  const varToIdx = new Map();
  const allStreamsArr = new Array(t);
  for (let i = 0; i < t; i++) {
    varToIdx.set(varNames[i], i);
    allStreamsArr[i] = i;
  }

  // 2. minterm_basis
  const declaredSigs = verifyMintermBasis(cert.minterm_basis, varNames, S);

  // 3. atoms and derivations
  const { atoms, derivs } = verifyAtomsAndDerivations(cert.atoms, cert.derivations, t, w);

  // 4. symbolic_atoms
  const rawSymAtoms = reqArray(cert.symbolic_atoms, "cert.symbolic_atoms must be an array");
  const atomIdToSym = new Map();
  const symIdToAtom = new Map();
  for (let idx = 0; idx < rawSymAtoms.length; idx++) {
    const ent = reqPlainObject(rawSymAtoms[idx], `symbolic_atoms[${idx}] must be an object`);
    const symId = reqSafeInt(ent.sym_id, `symbolic_atoms[${idx}].sym_id must be an integer`);
    if (symId !== S + idx) {
      throw new Error(`symbolic_atoms[${idx}].sym_id must equal S + idx (${S + idx})`);
    }
    const aid = reqIntInRange(
      ent.atom_id,
      0,
      atoms.length - 1,
      `symbolic_atoms[${idx}].atom_id out of range`
    );
    if (atomIdToSym.has(aid)) {
      throw new Error(`Duplicate atom_id ${aid} in symbolic_atoms`);
    }
    const at = atoms[aid];
    if (at.width !== w || at.is_const) {
      throw new Error(`symbolic_atoms[${idx}] atom must have width ${w} and not be constant`);
    }
    atomIdToSym.set(aid, symId);
    symIdToAtom.set(symId, at);
  }

  // 5. simplified_subtrees
  const rawSimp = reqArray(cert.simplified_subtrees, "cert.simplified_subtrees must be an array");
  const interner = new CanonicalAstInterner();
  const simpKeyToPoly = new Map();

  for (let idx = 0; idx < rawSimp.length; idx++) {
    const ent = reqPlainObject(
      rawSimp[idx],
      `simplified_subtrees[${idx}] must be an object`
    );
    const exprStr = reqString(ent.expr, `simplified_subtrees[${idx}].expr must be a string`);
    const gs = parseStandalone(exprStr, w);
    checkGraphPermitted11Ops(gs);
    checkVarSubset(gs.var_set, varToIdx, `simplified_subtrees[${idx}]`);

    const { nodeMap: nmS, topo: topoS } = parseCertDagAndMatch(
      ent.subdag,
      varNames,
      gs,
      w,
      true
    );
    const { rootBitAtom } = verifyDagNodeProofs(
      nmS,
      topoS,
      ent.node_proofs,
      w,
      atoms,
      derivs
    );
    if (rootBitAtom === null) {
      throw new Error(`simplified_subtrees[${idx}] root has no bit_atom`);
    }
    const declResAid = reqSafeInt(
      ent.result_atom_id,
      `simplified_subtrees[${idx}].result_atom_id must be an integer`
    );
    if (declResAid !== rootBitAtom) {
      throw new Error(`simplified_subtrees[${idx}].result_atom_id mismatch`);
    }

    const at = atoms[rootBitAtom];
    let trueP;
    let usedSub = [];
    if (at.is_const) {
      trueP = constPoly(at.const_val & mask);
    } else if (atomIdToSym.has(rootBitAtom)) {
      trueP = singleSymPoly(atomIdToSym.get(rootBitAtom), 1n);
    } else {
      const tt = atomFullTtIf1StateInv(at, w, t, allStreamsArr);
      if (tt === null) {
        throw new Error(
          `simplified_subtrees[${idx}] result atom is neither symbolic nor a 1-state layer-invariant atom of width ${w}`
        );
      }
      const res = ttToMintermPoly(tt, mask);
      trueP = res.poly;
      usedSub = res.usedSigs;
    }

    const declP = parsePolyList(ent.poly, mask);
    if (!polyEq(declP, trueP)) {
      throw new Error(`simplified_subtrees[${idx}] poly mismatch`);
    }

    const ck = canonicalAstKeyGraph(gs, gs.root, interner);
    if (simpKeyToPoly.has(ck)) {
      throw new Error(`Duplicate canonical AST in simplified_subtrees[${idx}]`);
    }
    simpKeyToPoly.set(ck, { poly: trueP, usedSigs: usedSub });
  }

  // 6. Outer polynomial difference D = P_obf - P_out (mod 2^w)
  const usedSigsActual = new Set();
  const usedSimpKeys = new Set();

  const p1 = expandN1Graph(
    g1,
    varToIdx,
    w,
    t,
    mask,
    interner,
    simpKeyToPoly,
    usedSimpKeys,
    usedSigsActual
  );
  const p2 = expandN1Graph(
    g2,
    varToIdx,
    w,
    t,
    mask,
    interner,
    simpKeyToPoly,
    usedSimpKeys,
    usedSigsActual
  );

  const diff = polyAdd(p1, p2, mask, -1n);
  if (!setsEqual(usedSigsActual, declaredSigs)) {
    throw new Error("used_sigs_actual does not match minterm_basis declared_sigs");
  }
  if (usedSimpKeys.size !== simpKeyToPoly.size) {
    throw new Error("Unused entries present in simplified_subtrees");
  }

  const validMintermSids = new Set();
  for (const sig of declaredSigs) {
    validMintermSids.add(sig - 1);
  }

  // 7. Validate cert.layers (basis and reduced power-of-two echelon gens)
  const rawLayers = reqArray(cert.layers, "cert.layers must be an array");
  const nLayers = rawLayers.length;
  if (nLayers > MAX_N1_LAYERS || nLayers > w) {
    throw new Error(
      `[N1_LAYERS_LIMIT] cert.layers.length (${nLayers}) exceeds min(${MAX_N1_LAYERS}, width=${w})`
    );
  }

  const layerBasis = new Array(nLayers);
  const layerBasisMaps = new Array(nLayers);
  const layerGens = new Array(nLayers);

  for (let i = 0; i < nLayers; i++) {
    const lobj = reqPlainObject(rawLayers[i], `cert.layers[${i}] must be an object`);
    const rawBasis = reqArray(lobj.basis, `cert.layers[${i}].basis must be an array`);
    if (rawBasis.length > MAX_LAYER_BASIS) {
      throw new Error(
        `[N1_BASIS_LIMIT] cert.layers[${i}].basis.length (${rawBasis.length}) exceeds ${MAX_LAYER_BASIS}`
      );
    }

    const nB = rawBasis.length;
    const bList = new Array(nB);
    const bMap = new Map();

    for (let cIdx = 0; cIdx < nB; cIdx++) {
      const rawCoord = reqArray(
        rawBasis[cIdx],
        `cert.layers[${i}].basis[${cIdx}] must be an array`
      );
      if (rawCoord.length > MAX_COORD_LEN) {
        throw new Error(
          `[N1_COORD_LEN_LIMIT] cert.layers[${i}].basis[${cIdx}].length exceeds ${MAX_COORD_LEN}`
        );
      }

      const coord = new Array(rawCoord.length);
      let prevSid = -1;
      let prevQ = -1;
      for (let pIdx = 0; pIdx < rawCoord.length; pIdx++) {
        const pair = reqArray(
          rawCoord[pIdx],
          `cert.layers[${i}].basis[${cIdx}][${pIdx}] must be a [sid, q] pair`
        );
        if (pair.length !== 2) {
          throw new Error(`cert.layers[${i}].basis[${cIdx}][${pIdx}] must have length 2`);
        }
        const sid = reqSafeInt(pair[0], `cert.layers[${i}].basis[${cIdx}] sid must be an integer`);
        const q = reqSafeInt(pair[1], `cert.layers[${i}].basis[${cIdx}] q must be an integer`);

        if (validMintermSids.has(sid)) {
          if (q !== 0) {
            throw new Error(`Minterm symbol ${sid} must have state q === 0 at layer ${i}`);
          }
        } else if (symIdToAtom.has(sid)) {
          const nSt = symIdToAtom.get(sid).outs[i].length;
          if (q < 0 || q >= nSt) {
            throw new Error(
              `Symbolic atom ${sid} state q=${q} out of range [0, ${nSt}) at layer ${i}`
            );
          }
        } else {
          throw new Error(`Undeclared or unused symbol ID ${sid} in layers[${i}].basis`);
        }

        if (pIdx > 0 && !(sid > prevSid || (sid === prevSid && q >= prevQ))) {
          throw new Error(`cert.layers[${i}].basis[${cIdx}] must be sorted non-decreasingly`);
        }
        prevSid = sid;
        prevQ = q;
        coord[pIdx] = [sid, q];
      }

      const cKey = stateMonKey(coord);
      if (bMap.has(cKey)) {
        throw new Error(`Duplicate coordinate in cert.layers[${i}].basis`);
      }
      bMap.set(cKey, cIdx);
      bList[cIdx] = coord;
    }

    const rawGens = reqArray(lobj.gens, `cert.layers[${i}].gens must be an array`);
    if (rawGens.length > MAX_LAYER_GENS) {
      throw new Error(
        `[N1_GENS_LIMIT] cert.layers[${i}].gens.length (${rawGens.length}) exceeds ${MAX_LAYER_GENS}`
      );
    }

    const gensTyped = new Array(rawGens.length);
    let prevPivCol = -1;

    for (let gIdx = 0; gIdx < rawGens.length; gIdx++) {
      const rawG = reqArray(rawGens[gIdx], `cert.layers[${i}].gens[${gIdx}] must be an array`);
      if (rawG.length < 1) {
        throw new Error(`cert.layers[${i}].gens[${gIdx}] must be non-empty`);
      }
      const entries = new Array(rawG.length);
      let prevCol = -1;
      for (let eIdx = 0; eIdx < rawG.length; eIdx++) {
        const ent = reqArray(
          rawG[eIdx],
          `cert.layers[${i}].gens[${gIdx}][${eIdx}] must be a [col, coeff] pair`
        );
        if (ent.length !== 2) {
          throw new Error(`cert.layers[${i}].gens[${gIdx}][${eIdx}] must have length 2`);
        }
        const col = reqIntInRange(
          ent[0],
          0,
          nB - 1,
          `cert.layers[${i}].gens[${gIdx}][${eIdx}] col out of range`
        );
        if (col <= prevCol) {
          throw new Error(
            `cert.layers[${i}].gens[${gIdx}] column indices must be strictly increasing`
          );
        }
        const coeff = reqIntBig(
          ent[1],
          `cert.layers[${i}].gens[${gIdx}][${eIdx}] coeff must be an integer`
        );
        if (coeff < 1n || coeff > mask) {
          throw new Error(`cert.layers[${i}].gens[${gIdx}][${eIdx}] coeff must be in [1, mask]`);
        }
        entries[eIdx] = [col, coeff];
        prevCol = col;
      }

      const [pivCol, pivCoeff] = entries[0];
      if (pivCol <= prevPivCol) {
        throw new Error(`cert.layers[${i}].gens pivot columns must be strictly increasing`);
      }
      if ((pivCoeff & (pivCoeff - 1n)) !== 0n) {
        throw new Error(`cert.layers[${i}].gens[${gIdx}] pivot coeff must be a power of two`);
      }
      const pivExpBig = v2BigInt(pivCoeff);
      const pivExp = Number(pivExpBig);
      const pivLowMask = (1n << pivExpBig) - 1n;
      prevPivCol = pivCol;
      gensTyped[gIdx] = { pivCol, pivExp, pivExpBig, pivLowMask, entries };
    }

    layerBasis[i] = bList;
    layerBasisMaps[i] = bMap;
    layerGens[i] = gensTyped;
  }

  // 9. Check (a) — Initial vector containment
  const vInit = new Map();
  for (const { mon, coeff } of diff.values()) {
    const stateMon = new Array(mon.length);
    for (let j = 0; j < mon.length; j++) {
      stateMon[j] = [mon[j], 0];
    }
    vInit.set(stateMonKey(stateMon), { mon: stateMon, coeff });
  }

  if (nLayers === 0) {
    if (vInit.size !== 0) {
      throw new Error("layers is empty but initial polynomial difference is nonzero");
    }
    return;
  }

  if (!inHowellEchelonSpan(vInit, layerBasisMaps[0], layerGens[0], mask)) {
    throw new Error("Initial vector v_init is not in layer 0 Howell-echelon submodule span");
  }

  // 10. Check (b) — One-step unpruned transition invariance and termination
  const projBySid = new Map();
  for (const [sid, at] of symIdToAtom.entries()) {
    projBySid.set(sid, projTable(at.streams, allStreamsArr));
  }

  for (let i = 0; i < nLayers; i++) {
    const isLastBit = i === w - 1;
    const hasNextLayer = i + 1 < nLayers;
    const gensI = layerGens[i];
    const basisI = layerBasis[i];

    for (let gIdx = 0; gIdx < gensI.length; gIdx++) {
      const { entries } = gensI[gIdx];

      for (let sig = 0; sig < S; sig++) {
        const acc = new Map();

        for (let eIdx = 0; eIdx < entries.length; eIdx++) {
          const [col, coeff] = entries[eIdx];
          const mon = basisI[col];
          let tp = new Map([["", { mon: EMPTY_MON, coeff }]]);

          for (let fIdx = 0; fIdx < mon.length; fIdx++) {
            const [sid, q] = mon[fIdx];
            let outB;
            let nq;
            if (sid < S - 1) {
              outB = sig === sid + 1 ? 1 : 0;
              nq = 0;
            } else {
              const at = symIdToAtom.get(sid);
              const subS = projBySid.get(sid)[sig];
              outB = atomBit(at, i, q, subS);
              nq = isLastBit ? 0 : at.nexts[i][q][subS];
            }

            const nxtTp = new Map();
            for (const [kPrev, { mon: mPrev, coeff: cPrev }] of tp.entries()) {
              if (outB === 1) {
                const prev1 = nxtTp.get(kPrev);
                if (prev1 === undefined) {
                  nxtTp.set(kPrev, { mon: mPrev, coeff: cPrev });
                } else {
                  const nc = (prev1.coeff + cPrev) & mask;
                  if (nc === 0n) nxtTp.delete(kPrev);
                  else prev1.coeff = nc;
                }
              }

              if (!isLastBit) {
                const c2 = (cPrev << 1n) & mask;
                if (c2 !== 0n) {
                  const m2 = insertStateFactor(mPrev, sid, nq);
                  const k2 = stateMonKey(m2);
                  const prev2 = nxtTp.get(k2);
                  if (prev2 === undefined) {
                    nxtTp.set(k2, { mon: m2, coeff: c2 });
                  } else {
                    const nc = (prev2.coeff + c2) & mask;
                    if (nc === 0n) nxtTp.delete(k2);
                    else prev2.coeff = nc;
                  }
                }
              }

              if (nxtTp.size > MAX_TRANS_TERMS) {
                throw new Error(
                  `[N1_TRANS_TERMS_LIMIT] Factor transition product exceeds ${MAX_TRANS_TERMS} terms`
                );
              }
            }

            tp = nxtTp;
            if (tp.size === 0) break;
          }

          for (const [kOut, eOut] of tp.entries()) {
            const prev = acc.get(kOut);
            if (prev === undefined) {
              acc.set(kOut, { mon: eOut.mon, coeff: eOut.coeff });
            } else {
              const nc = (prev.coeff + eOut.coeff) & mask;
              if (nc === 0n) acc.delete(kOut);
              else prev.coeff = nc;
            }
          }

          if (acc.size > MAX_TRANS_TERMS) {
            throw new Error(
              `[N1_TRANS_TERMS_LIMIT] Generator transition accumulator exceeds ${MAX_TRANS_TERMS} terms`
            );
          }
        }

        if (hasNextLayer) {
          if (!inHowellEchelonSpan(acc, layerBasisMaps[i + 1], layerGens[i + 1], mask)) {
            throw new Error(
              `Transition invariance failed at layer ${i}, generator ${gIdx}, sig ${sig}`
            );
          }
        } else {
          if (acc.size !== 0) {
            throw new Error(
              `Terminal transition nonzero at layer ${i}, generator ${gIdx}, sig ${sig}`
            );
          }
        }
      }
    }
  }
}

// ============================================================================
// Section 9: Family 5 — EQUATIONAL_PROOF_TREE (version = 1)
// ============================================================================

class TreeDag {
  constructor(width) {
    this.width = width;
    this.nodes = [];
    this.internMap = new Map();
  }

  _alloc(key, nodeObj) {
    const hit = this.internMap.get(key);
    if (hit !== undefined) return hit;
    if (this.nodes.length >= MAX_TREE_INTERNED_NODES) {
      throw new Error(
        `[TREE_INTERNED_NODES_LIMIT] Interned TreeDag nodes exceed ${MAX_TREE_INTERNED_NODES}`
      );
    }
    const cid = this.nodes.length;
    this.nodes.push(nodeObj);
    this.internMap.set(key, cid);
    return cid;
  }

  internVar(name) {
    reqIdent(name, "Invalid VAR identifier in TreeDag");
    return this._alloc(`V:${name}`, {
      op: "VAR",
      name,
      val: 0n,
      lhs: -1,
      rhs: -1,
      constZ: null,
    });
  }

  internConst(val) {
    const vBig = checkConstBig(reqIntBig(val, "CONST val must be an integer"));
    return this._alloc(`C:${vBig.toString()}`, {
      op: "CONST",
      name: null,
      val: vBig,
      lhs: -1,
      rhs: -1,
      constZ: vBig,
    });
  }

  internUnary(op, childCid) {
    const ch = this.nodes[childCid];
    // Sole canonicalization rule: NEG(CONST(v)) -> CONST(-v) only when child is literally CONST
    if (op === "NEG" && ch.op === "CONST") {
      return this.internConst(-ch.val);
    }
    const constZ =
      ch.constZ === null
        ? null
        : checkConstBig(op === "NEG" ? -ch.constZ : ~ch.constZ);
    return this._alloc(`U:${op}:${childCid}`, {
      op,
      name: null,
      val: 0n,
      lhs: childCid,
      rhs: -1,
      constZ,
    });
  }

  internBinary(op, lhsCid, rhsCid) {
    const a = this.nodes[lhsCid].constZ;
    const b = this.nodes[rhsCid].constZ;
    let constZ;
    if (op === "SHL") {
      constZ = evalShlConstBig(a, b, this.width);
    } else {
      constZ = a === null || b === null ? null : evalConstOpZ(op, a, b);
    }
    return this._alloc(`B:${op}:${lhsCid},${rhsCid}`, {
      op,
      name: null,
      val: 0n,
      lhs: lhsCid,
      rhs: rhsCid,
      constZ,
    });
  }

  internParsedGraph(g) {
    const topo = reachablePostOrderGraph(g, g.root);
    const memo = new Int32Array(g.nodes.length).fill(-1);
    for (let i = 0; i < topo.length; i++) {
      const u = topo[i];
      const nd = g.nodes[u];
      const op = nd.op;
      if (op === "VAR") {
        memo[u] = this.internVar(nd.name);
      } else if (op === "CONST") {
        memo[u] = this.internConst(nd.val);
      } else if (PERMITTED_UNARY_OPS.has(op)) {
        memo[u] = this.internUnary(op, memo[nd.lhs]);
      } else if (PERMITTED_BINARY_OPS.has(op)) {
        memo[u] = this.internBinary(op, memo[nd.lhs], memo[nd.rhs]);
      } else {
        throw new Error(`[UNSUPPORTED_OP] Disallowed operator '${op}' in parsed expression`);
      }
    }
    return memo[g.root];
  }

  applySubstMulti(roots, sigma, totalNewBefore) {
    if (sigma.size === 0) {
      return { mappedRoots: roots.slice(), totalNewAfter: totalNewBefore };
    }
    const beforeCount = this.nodes.length;
    const memo = new Map();
    const stackCid = [];
    const stackDone = [];

    for (let rIdx = 0; rIdx < roots.length; rIdx++) {
      const r = roots[rIdx];
      if (memo.has(r)) continue;
      stackCid.push(r);
      stackDone.push(0);

      while (stackCid.length > 0) {
        const cur = stackCid.pop();
        const done = stackDone.pop();
        if (memo.has(cur)) {
          const stepAddedSkip = this.nodes.length - beforeCount;
          if (stepAddedSkip > MAX_STEP_NEW_NODES) {
            throw new Error(
              `[STEP_NEW_NODES_LIMIT] Step allocated > ${MAX_STEP_NEW_NODES} new TreeDag nodes`
            );
          }
          if (totalNewBefore + stepAddedSkip > MAX_TOTAL_NEW_NODES) {
            throw new Error(
              `[TOTAL_NEW_NODES_LIMIT] Proof allocated > ${MAX_TOTAL_NEW_NODES} total new TreeDag nodes`
            );
          }
          continue;
        }

        const nd = this.nodes[cur];
        const op = nd.op;
        if (op === "VAR") {
          memo.set(cur, sigma.has(nd.name) ? sigma.get(nd.name) : cur);
        } else if (op === "CONST") {
          memo.set(cur, cur);
        } else if (nd.rhs === -1) {
          const ch = nd.lhs;
          if (done === 0) {
            stackCid.push(cur, ch);
            stackDone.push(1, 0);
          } else {
            const nch = memo.get(ch);
            memo.set(cur, nch === ch ? cur : this.internUnary(op, nch));
          }
        } else {
          const lc = nd.lhs;
          const rc = nd.rhs;
          if (done === 0) {
            stackCid.push(cur, rc, lc);
            stackDone.push(1, 0, 0);
          } else {
            const nlc = memo.get(lc);
            const nrc = memo.get(rc);
            memo.set(cur, nlc === lc && nrc === rc ? cur : this.internBinary(op, nlc, nrc));
          }
        }

        const stepAdded = this.nodes.length - beforeCount;
        if (stepAdded > MAX_STEP_NEW_NODES) {
          throw new Error(
            `[STEP_NEW_NODES_LIMIT] Step allocated > ${MAX_STEP_NEW_NODES} new TreeDag nodes`
          );
        }
        if (totalNewBefore + stepAdded > MAX_TOTAL_NEW_NODES) {
          throw new Error(
            `[TOTAL_NEW_NODES_LIMIT] Proof allocated > ${MAX_TOTAL_NEW_NODES} total new TreeDag nodes`
          );
        }
      }
    }

    const mappedRoots = new Array(roots.length);
    for (let i = 0; i < roots.length; i++) {
      mappedRoots[i] = memo.get(roots[i]);
    }
    return {
      mappedRoots,
      totalNewAfter: totalNewBefore + (this.nodes.length - beforeCount),
    };
  }
}

function verifyEquationalProofTree(obf, outExpr, width, cert) {
  // 1. Header checks (CERTIFICATE_FORMAT.md §9.3 step 1)
  reqPlainObject(cert, "EQUATIONAL_PROOF_TREE cert must be a plain JSON object");
  if (cert.cert_type !== "EQUATIONAL_PROOF_TREE") {
    throw new Error(
      `Expected cert_type 'EQUATIONAL_PROOF_TREE', got '${String(cert.cert_type)}'`
    );
  }
  const ver = reqIntBig(cert.version, "EQUATIONAL_PROOF_TREE cert.version must be an integer");
  if (ver !== 1n) {
    throw new Error(`Unsupported EQUATIONAL_PROOF_TREE version: ${ver}`);
  }
  const w = reqIntInRange(
    width,
    1,
    MAX_WIDTH,
    `[WIDTH_LIMIT] width must be an integer in [1, ${MAX_WIDTH}]`
  );
  const declW = reqIntBig(cert.width, "EQUATIONAL_PROOF_TREE cert.width must be an integer");
  if (declW !== BigInt(w)) {
    throw new Error(`cert.width (${declW}) does not match width (${w})`);
  }

  // 2. Parse and intern root expressions
  const gObf = parseStandalone(obf, w);
  const gOut = parseStandalone(outExpr, w);
  const tdag = new TreeDag(w);
  const obfCid = tdag.internParsedGraph(gObf);
  const outCid = tdag.internParsedGraph(gOut);

  // 3. Validate and intern cert.nodes
  const rawNodes = reqArray(cert.nodes, "cert.nodes must be an array");
  const nRaw = rawNodes.length;
  if (nRaw > MAX_TREE_RAW_NODES) {
    throw new Error(
      `[TREE_RAW_NODES_LIMIT] cert.nodes.length (${nRaw}) exceeds ${MAX_TREE_RAW_NODES}`
    );
  }
  const canonId = new Int32Array(nRaw);

  for (let idx = 0; idx < nRaw; idx++) {
    const nd = reqPlainObject(rawNodes[idx], `cert.nodes[${idx}] must be an object`);
    const op = nd.op;
    if (typeof op !== "string") {
      throw new Error(`[UNSUPPORTED_OP] cert.nodes[${idx}].op must be a permitted operator string`);
    }
    if (op === "VAR") {
      canonId[idx] = tdag.internVar(nd.name);
    } else if (op === "CONST") {
      canonId[idx] = tdag.internConst(nd.val);
    } else if (PERMITTED_UNARY_OPS.has(op)) {
      const lhs = reqIntInRange(
        nd.lhs,
        0,
        idx - 1,
        `cert.nodes[${idx}].lhs must be an integer in [0, ${idx})`
      );
      canonId[idx] = tdag.internUnary(op, canonId[lhs]);
    } else if (PERMITTED_BINARY_OPS.has(op)) {
      const lhs = reqIntInRange(
        nd.lhs,
        0,
        idx - 1,
        `cert.nodes[${idx}].lhs must be an integer in [0, ${idx})`
      );
      const rhs = reqIntInRange(
        nd.rhs,
        0,
        idx - 1,
        `cert.nodes[${idx}].rhs must be an integer in [0, ${idx})`
      );
      canonId[idx] = tdag.internBinary(op, canonId[lhs], canonId[rhs]);
    } else {
      throw new Error(`[UNSUPPORTED_OP] Disallowed operator '${op}' in cert.nodes[${idx}]`);
    }
  }

  // 5. Validate cert.steps
  const rawSteps = reqArray(cert.steps, "cert.steps must be an array");
  const nSteps = rawSteps.length;
  if (nSteps > MAX_PROOF_STEPS) {
    throw new Error(`[PROOF_STEPS_LIMIT] cert.steps.length (${nSteps}) exceeds ${MAX_PROOF_STEPS}`);
  }

  const stepConclusions = new Array(nSteps);
  let totalNewNodes = 0;

  for (let sIdx = 0; sIdx < nSteps; sIdx++) {
    const st = reqPlainObject(rawSteps[sIdx], `cert.steps[${sIdx}] must be an object`);
    const lhsIdx = reqIntInRange(
      st.lhs,
      0,
      nRaw - 1,
      `cert.steps[${sIdx}].lhs out of range [0, ${nRaw})`
    );
    const rhsIdx = reqIntInRange(
      st.rhs,
      0,
      nRaw - 1,
      `cert.steps[${sIdx}].rhs out of range [0, ${nRaw})`
    );
    const expL = canonId[lhsIdx];
    const expR = canonId[rhsIdx];
    const rule = reqString(st.rule, `cert.steps[${sIdx}].rule must be a string`);

    if (rule === "REFL") {
      if (expL !== expR) {
        throw new Error(`REFL step ${sIdx} conclusion mismatch (${expL} !== ${expR})`);
      }
    } else if (rule === "SYMM") {
      const prem = reqIntInRange(
        st.prem,
        0,
        sIdx - 1,
        `SYMM step ${sIdx} prem must be in [0, ${sIdx})`
      );
      const [pl, pr] = stepConclusions[prem];
      if (expL !== pr || expR !== pl) {
        throw new Error(`SYMM step ${sIdx} conclusion does not match reversed premise ${prem}`);
      }
    } else if (rule === "TRANS") {
      const prem1 = reqIntInRange(
        st.prem1,
        0,
        sIdx - 1,
        `TRANS step ${sIdx} prem1 must be in [0, ${sIdx})`
      );
      const prem2 = reqIntInRange(
        st.prem2,
        0,
        sIdx - 1,
        `TRANS step ${sIdx} prem2 must be in [0, ${sIdx})`
      );
      const [a, b1] = stepConclusions[prem1];
      const [b2, c] = stepConclusions[prem2];
      if (b1 !== b2 || expL !== a || expR !== c) {
        throw new Error(`TRANS step ${sIdx} chain mismatch`);
      }
    } else if (rule === "SUBST") {
      const prem = reqIntInRange(
        st.prem,
        0,
        sIdx - 1,
        `SUBST step ${sIdx} prem must be in [0, ${sIdx})`
      );
      const rawSubst = reqArray(st.subst, `SUBST step ${sIdx} subst must be an array`);
      const sigma = new Map();
      for (let j = 0; j < rawSubst.length; j++) {
        const pair = reqArray(rawSubst[j], `SUBST step ${sIdx} subst[${j}] must be a pair`);
        if (pair.length !== 2) {
          throw new Error(`SUBST step ${sIdx} subst[${j}] must have length 2`);
        }
        const vName = reqIdent(pair[0], `SUBST step ${sIdx} invalid variable name`);
        if (sigma.has(vName)) {
          throw new Error(`SUBST step ${sIdx} duplicate variable '${vName}' in subst`);
        }
        const targetRaw = reqIntInRange(
          pair[1],
          0,
          nRaw - 1,
          `SUBST step ${sIdx} subst[${j}] target node out of range`
        );
        sigma.set(vName, canonId[targetRaw]);
      }
      const [pl, pr] = stepConclusions[prem];
      const {
        mappedRoots: [resL, resR],
        totalNewAfter,
      } = tdag.applySubstMulti([pl, pr], sigma, totalNewNodes);
      totalNewNodes = totalNewAfter;
      if (expL !== resL || expR !== resR) {
        throw new Error(`SUBST step ${sIdx} substituted conclusion mismatch`);
      }
    } else if (rule === "CONG") {
      const prem = reqIntInRange(
        st.prem,
        0,
        sIdx - 1,
        `CONG step ${sIdx} prem must be in [0, ${sIdx})`
      );
      const ctxRaw = reqIntInRange(
        st.context,
        0,
        nRaw - 1,
        `CONG step ${sIdx} context out of range`
      );
      const hole = reqIdent(st.hole, `CONG step ${sIdx} invalid hole identifier`);
      const ctxCid = canonId[ctxRaw];
      const [pl, pr] = stepConclusions[prem];

      const subL = tdag.applySubstMulti([ctxCid], new Map([[hole, pl]]), totalNewNodes);
      totalNewNodes = subL.totalNewAfter;
      const subR = tdag.applySubstMulti([ctxCid], new Map([[hole, pr]]), totalNewNodes);
      totalNewNodes = subR.totalNewAfter;

      if (expL !== subL.mappedRoots[0] || expR !== subR.mappedRoots[0]) {
        throw new Error(`CONG step ${sIdx} congruence conclusion mismatch`);
      }
    } else if (rule === "LEAF") {
      const lhsExpr = reqString(st.lhs_expr, `LEAF step ${sIdx} lhs_expr must be a string`);
      const rhsExpr = reqString(st.rhs_expr, `LEAF step ${sIdx} rhs_expr must be a string`);
      if (lhsExpr.length > MAX_LEAF_EXPR_CHARS || rhsExpr.length > MAX_LEAF_EXPR_CHARS) {
        throw new Error(
          `[LEAF_EXPR_LEN_LIMIT] LEAF step ${sIdx} expression length exceeds ${MAX_LEAF_EXPR_CHARS}`
        );
      }
      const gl = parseStandalone(lhsExpr, w);
      const gr = parseStandalone(rhsExpr, w);
      const cidL = tdag.internParsedGraph(gl);
      const cidR = tdag.internParsedGraph(gr);
      if (cidL !== expL || cidR !== expR) {
        throw new Error(`LEAF step ${sIdx} parsed expressions do not match step lhs/rhs nodes`);
      }
      const leafCert = reqPlainObject(
        st.leaf_cert,
        `LEAF step ${sIdx} leaf_cert must be a JSON object`
      );
      const lct = reqString(
        leafCert.cert_type,
        `LEAF step ${sIdx} leaf_cert.cert_type must be a string`
      );
      let vr;
      if (DELEGATED_CERT_TYPES.has(lct)) {
        vr = verifyCertificate(lhsExpr, rhsExpr, w, leafCert);
      } else if (lct === "N1_LAYERED_SUBMODULE") {
        try {
          verifyN1LayeredSubmodule(lhsExpr, rhsExpr, w, leafCert);
          vr = { ok: true, error: null };
        } catch (err) {
          vr = { ok: false, error: err instanceof Error ? err.message : String(err) };
        }
      } else {
        throw new Error(`LEAF step ${sIdx} unsupported or forbidden nested cert_type '${lct}'`);
      }
      if (!vr.ok) {
        throw new Error(`LEAF step ${sIdx} certificate failed: ${vr.error}`);
      }
    } else {
      throw new Error(`Unknown proof step rule '${rule}' at step ${sIdx}`);
    }

    stepConclusions[sIdx] = [expL, expR];
  }

  // 6. Validate cert.root_step
  const rootStep = reqIntInRange(
    cert.root_step,
    0,
    nSteps - 1,
    `cert.root_step must be an integer in [0, ${nSteps})`
  );
  const [finalL, finalR] = stepConclusions[rootStep];
  if (finalL !== obfCid || finalR !== outCid) {
    throw new Error("root_step conclusion does not match (obf, out)");
  }
}

// ============================================================================
// Section 10: Public Library Entry Points & Standalone Verifier CLI
// ============================================================================

export function verifyCertificate(obf, out, width, cert) {
  try {
    if (typeof obf !== "string") throw new Error("obf must be a string");
    if (typeof out !== "string") throw new Error("out must be a string");
    const w = reqIntInRange(
      width,
      1,
      MAX_WIDTH,
      `[WIDTH_LIMIT] width must be an integer in [1, ${MAX_WIDTH}]`
    );
    reqPlainObject(cert, "cert must be a JSON object");

    const certType = reqString(cert.cert_type, "cert.cert_type must be a string");
    const g1 = parseStandalone(obf, w);
    const g2 = parseStandalone(out, w);

    switch (certType) {
      case "A6_CARRY_AUTOMATON_POTENTIAL":
        verifyA6CarryAutomatonPotential(cert, w, g1, g2);
        break;
      case "RULE1_SYNTACTIC_MINTERM_POLY":
        verifyRule1Syntactic(cert, w, g1, g2);
        break;
      case "RULE1_ATOM_SIMP_MINTERM_POLY":
        verifyRule1AtomSimp(cert, w, g1, g2);
        break;
      case "RULE2_FALLING_FACTORIAL":
        verifyRule2FallingFactorial(cert, w, g1, g2);
        break;
      default:
        throw new Error(`Unknown cert_type: '${certType}'`);
    }

    return { ok: true, error: null };
  } catch (err) {
    return { ok: false, error: err instanceof Error ? err.message : String(err) };
  }
}

function verifyCertObject(obf, outExpr, width, cert) {
  try {
    if (typeof obf !== "string") throw new Error("obf must be a string");
    if (typeof outExpr !== "string") throw new Error("out must be a string");
    const w = reqIntInRange(
      width,
      1,
      MAX_WIDTH,
      `[WIDTH_LIMIT] width must be an integer in [1, ${MAX_WIDTH}]`
    );
    reqPlainObject(cert, "cert must be a plain JSON object");

    const certType = reqString(cert.cert_type, "cert.cert_type must be a string");

    if (certType === "EQUATIONAL_PROOF_TREE") {
      verifyEquationalProofTree(obf, outExpr, w, cert);
      return { ok: true, error: null };
    }
    if (certType === "N1_LAYERED_SUBMODULE") {
      verifyN1LayeredSubmodule(obf, outExpr, w, cert);
      return { ok: true, error: null };
    }
    if (DELEGATED_CERT_TYPES.has(certType)) {
      return verifyCertificate(obf, outExpr, w, cert);
    }

    return { ok: false, error: `Unknown cert_type: '${certType}'` };
  } catch (err) {
    const msg = err instanceof Error && err.message ? err.message : String(err);
    return { ok: false, error: msg.length > 0 ? msg : "Verification failed" };
  }
}

export function verifyCertOrTree(obf, outExpr, width, certOrPath) {
  try {
    if (typeof obf !== "string") throw new Error("obf must be a string");
    if (typeof outExpr !== "string") throw new Error("out must be a string");
    const w = reqIntInRange(
      width,
      1,
      MAX_WIDTH,
      `[WIDTH_LIMIT] width must be an integer in [1, ${MAX_WIDTH}]`
    );

    let certObj;
    if (typeof certOrPath === "string") {
      const rawBuf = fs.readFileSync(certOrPath);
      const jsonBuf = certOrPath.endsWith(".gz") ? zlib.gunzipSync(rawBuf) : rawBuf;
      certObj = parseJsonLossless(decodeUtf8StrictNoBom(jsonBuf));
    } else if (isPlainObject(certOrPath)) {
      certObj = certOrPath;
    } else {
      throw new Error("certOrPath must be a file path string or plain JSON object");
    }

    return verifyCertObject(obf, outExpr, w, certObj);
  } catch (err) {
    const msg = err instanceof Error && err.message ? err.message : String(err);
    return { ok: false, error: msg.length > 0 ? msg : "Verification failed" };
  }
}

function formatSingleResult(res) {
  const errJson = res.error === null ? "null" : JSON.stringify(String(res.error));
  return `{"ok":${res.ok ? "true" : "false"},"error":${errJson}}\n`;
}

function formatBatchResult(id, ok, error) {
  let idJson;
  if (typeof id === "bigint") {
    idJson = id.toString();
  } else if (
    typeof id === "string" ||
    (typeof id === "number" && Number.isFinite(id)) ||
    id === null
  ) {
    idJson = JSON.stringify(id);
  } else {
    idJson = "null";
  }
  const errJson = error === null ? "null" : JSON.stringify(String(error));
  return `{"id":${idJson},"ok":${ok ? "true" : "false"},"error":${errJson}}\n`;
}

function parseCliArgs(argv) {
  let batchJsonl = null;
  let obf = null;
  let out = null;
  let certPath = null;
  let width = null;
  let hasWidth = false;

  for (let i = 0; i < argv.length; ) {
    const arg = argv[i];
    let flag;
    let val;
    const eqPos = arg.startsWith("--") ? arg.indexOf("=") : -1;
    if (eqPos !== -1) {
      flag = arg.slice(0, eqPos);
      val = arg.slice(eqPos + 1);
      i += 1;
    } else {
      flag = arg;
      if (
        (flag !== "--batch-jsonl" &&
          flag !== "--obf" &&
          flag !== "--out" &&
          flag !== "--cert" &&
          flag !== "--width") ||
        i + 1 >= argv.length
      ) {
        return null;
      }
      val = argv[i + 1];
      i += 2;
    }

    if (flag === "--batch-jsonl") {
      if (batchJsonl !== null) return null;
      batchJsonl = val;
    } else if (flag === "--obf") {
      if (obf !== null) return null;
      obf = val;
    } else if (flag === "--out") {
      if (out !== null) return null;
      out = val;
    } else if (flag === "--cert") {
      if (certPath !== null) return null;
      certPath = val;
    } else if (flag === "--width") {
      if (hasWidth || !/^[+-]?[0-9]+$/.test(val)) return null;
      const digits =
        val.charCodeAt(0) === 43 || val.charCodeAt(0) === 45 ? val.length - 1 : val.length;
      if (digits > MAX_INT_DIGITS) return null;
      const wBig = BigInt(val);
      width = wBig >= 1n && wBig <= BigInt(MAX_WIDTH) ? Number(wBig) : wBig;
      hasWidth = true;
    } else {
      return null;
    }
  }

  if (batchJsonl !== null) {
    if (obf !== null || out !== null || certPath !== null || hasWidth) return null;
    return { mode: "batch", batchJsonl };
  }

  if (obf !== null && out !== null && certPath !== null && hasWidth) {
    return { mode: "single", obf, out, width, certPath };
  }

  return null;
}

function isAsciiBlankBytes(buf) {
  if (buf.length >= 3 && buf[0] === 0xef && buf[1] === 0xbb && buf[2] === 0xbf) {
    return false;
  }
  for (let i = 0; i < buf.length; i++) {
    const b = buf[i];
    if (b !== 0x20 && b !== 0x09 && b !== 0x0a && b !== 0x0d) return false;
  }
  return true;
}

function processBatchLineBytes(lineBuf) {
  let end = lineBuf.length;
  if (end > 0 && lineBuf[end - 1] === 0x0d) end--;
  const slice = end === lineBuf.length ? lineBuf : lineBuf.subarray(0, end);
  if (isAsciiBlankBytes(slice)) return null;

  let id = null;
  let res;
  try {
    const line = trimAsciiWs(decodeUtf8StrictNoBom(slice));
    const row = reqPlainObject(
      parseJsonLossless(line),
      "Batch JSONL line must be a JSON object"
    );
    if (Object.hasOwn(row, "id")) {
      const rid = row.id;
      if (typeof rid !== "string" && !isInt(rid) && rid !== null) {
        throw new Error("Invalid batch record id");
      }
      id = rid;
    }
    if (!Object.hasOwn(row, "obf") || typeof row.obf !== "string") {
      throw new Error("Batch record missing string 'obf'");
    }
    if (!Object.hasOwn(row, "out") || typeof row.out !== "string") {
      throw new Error("Batch record missing string 'out'");
    }
    if (!Object.hasOwn(row, "width") || !isInt(row.width)) {
      throw new Error("Batch record missing strict integer 'width'");
    }
    const obf = row.obf;
    const out = row.out;
    const width = row.width;

    const hasCert = Object.hasOwn(row, "cert");
    const hasCertJson = Object.hasOwn(row, "cert_json");
    if (hasCert && hasCertJson) {
      throw new Error(
        "[BATCH_AMBIGUOUS_CERT] Batch record cannot contain both 'cert' and 'cert_json'"
      );
    }
    let cert;
    if (hasCert) {
      cert = row.cert;
    } else if (hasCertJson) {
      const cj = reqString(row.cert_json, "Batch record 'cert_json' must be a string");
      cert = parseJsonLossless(cj);
    } else {
      throw new Error("Batch record must provide 'cert' or 'cert_json'");
    }

    res = verifyCertObject(obf, out, width, cert);
  } catch (err) {
    res = { ok: false, error: err instanceof Error ? err.message : String(err) };
  }
  return formatBatchResult(id, res.ok, res.error);
}

async function emitBatchLine(lineBuf) {
  const outLine = processBatchLineBytes(lineBuf);
  if (outLine !== null) {
    if (!process.stdout.write(outLine)) {
      await once(process.stdout, "drain");
    }
  }
}

async function runBatchMode(batchPath) {
  let inputStream;
  if (batchPath === "-") {
    inputStream = process.stdin;
  } else {
    const fileStream = fs.createReadStream(batchPath);
    if (batchPath.endsWith(".gz")) {
      const gunzip = zlib.createGunzip();
      fileStream.on("error", (err) => gunzip.destroy(err));
      inputStream = fileStream.pipe(gunzip);
    } else {
      inputStream = fileStream;
    }
  }

  let carryChunks = [];
  let carryLen = 0;

  for await (const chunk of inputStream) {
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
    if (buf.length === 0) continue;

    let nlIdx = buf.indexOf(0x0a, 0);
    if (nlIdx === -1) {
      carryChunks.push(buf);
      carryLen += buf.length;
      continue;
    }

    // Complete first line in this chunk (joining any accumulated carryChunks in O(N))
    let firstLine;
    if (carryLen === 0) {
      firstLine = buf.subarray(0, nlIdx);
    } else {
      if (nlIdx > 0) {
        carryChunks.push(buf.subarray(0, nlIdx));
        carryLen += nlIdx;
      }
      firstLine = carryChunks.length === 1 ? carryChunks[0] : Buffer.concat(carryChunks, carryLen);
      carryChunks = [];
      carryLen = 0;
    }
    await emitBatchLine(firstLine);

    let start = nlIdx + 1;
    nlIdx = buf.indexOf(0x0a, start);
    while (nlIdx !== -1) {
      await emitBatchLine(buf.subarray(start, nlIdx));
      start = nlIdx + 1;
      nlIdx = buf.indexOf(0x0a, start);
    }

    if (start < buf.length) {
      const rem = Buffer.from(buf.subarray(start));
      carryChunks.push(rem);
      carryLen = rem.length;
    }
  }

  if (carryLen > 0) {
    const lastLine =
      carryChunks.length === 1 ? carryChunks[0] : Buffer.concat(carryChunks, carryLen);
    await emitBatchLine(lastLine);
  }
}

function runSingleMode(opts) {
  const res = verifyCertOrTree(opts.obf, opts.out, opts.width, opts.certPath);
  process.stdout.write(formatSingleResult(res));
  process.exitCode = res.ok ? 0 : 1;
}

async function main() {
  const parsed = parseCliArgs(process.argv.slice(2));
  if (parsed === null) {
    process.stderr.write(
      "Usage:\n" +
        '  node tools/verify_cert_standalone.mjs --obf "<expr1>" --out "<expr2>" --width <int> --cert <path>\n' +
        "  node tools/verify_cert_standalone.mjs --batch-jsonl <path_or_dash>\n"
    );
    process.exitCode = 2;
    return;
  }

  if (parsed.mode === "single") {
    runSingleMode(parsed);
    return;
  }

  try {
    await runBatchMode(parsed.batchJsonl);
    process.exitCode = 0;
  } catch (err) {
    process.stdout.write(
      formatBatchResult(
        null,
        false,
        `Batch stream error: ${err instanceof Error ? err.message : String(err)}`
      )
    );
    process.exitCode = 1;
  }
}

const isMain =
  import.meta.main ??
  (process.argv[1] !== undefined &&
    path.resolve(process.argv[1]) === fileURLToPath(import.meta.url));

if (isMain) {
  await main();
}
