#!/usr/bin/env node
// Standalone word-shift-1 checker. ECMAScript BigInt for every word.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { createInterface } from "node:readline";

function insist(condition) {
  if (!condition) throw Error("bad query or certificate");
}
function small(x, bound) {
  insist(Number.isSafeInteger(x) && 0 <= x && x < bound);
  return x;
}
function decimal(x, mask) {
  insist(typeof x === "string" && /^(?:0|[1-9][0-9]{0,19})$/.test(x));
  const v = BigInt(x);
  insist(v <= mask);
  return v;
}
const levels = [[], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*"]];
const wordOps = new Set(["+", "-", "*", "**", "~", "neg"]);

// Recursive descent. Identical syntax is interned, including repeated subtrees.
export function readPair(left, right, width, cut) {
  insist(small(width, 65) > 0 && typeof cut === "boolean");
  const pool = new Map(), names = new Set(), mask = (1n << BigInt(width))-1n;
  function read(source) {
    insist(typeof source === "string" && source.length <= 32768);
    const re = /0[xX][A-Fa-f0-9]+|[0-9]+|[A-Za-z_][0-9A-Za-z_]*|[ \n\t\r]+|\*\*|<<|>>|[()+~&^*|\-]/g;
    const all = source.match(re);
    insist(all && all.join("") === source && all.length <= 16384);
    const ts = all.filter(x => x.trim() !== "");
    let at = 0, size = 0;
    const used = new Set();
    function build(op, a, b) {
      const atom = op === "const" || op === "var";
      const depth = atom ? 0 : 1+Math.max(a.depth, b?.depth ?? 0);
      insist(++size <= 8192 && depth <= 96);
      if (["<<", ">>", "**"].includes(op))
        insist(b.op === "const" && b.a <= (op === "**" ? 16n : mask));
      const key = op+":"+(atom ? a : a.id+","+(b?.id ?? ""));
      if (!pool.has(key)) pool.set(key, {op, a, b, depth, id:pool.size});
      const node = pool.get(key);
      if (!atom) used.add(node);
      return node;
    }
    function unary(deep) {
      insist(deep <= 200 && at < ts.length);
      const tok = ts[at++];
      if (tok === "-" || tok === "~")
        return build(tok === "-" ? "neg" : "~", unary(deep+1));
      let x;
      if (tok === "(") {
        x = group(1, deep+1);
        insist(ts[at++] === ")");
      } else if (/^[0-9]/.test(tok)) {
        insist(!/^0[0-9]/.test(tok) && tok.length <= 78 && BigInt(tok) < 1n << 256n);
        x = build("const", BigInt(tok));
      } else {
        insist(/^[a-zA-Z_]/.test(tok) && tok.length <= 64);
        names.add(tok);
        x = build("var", tok);
      }
      if (ts[at] === "**") {
        at++;
        x = build("**", x, unary(deep+1));
      }
      return x;
    }
    function group(level, deep) {
      if (level === 7) return unary(deep);
      let t = group(level+1, deep);
      while (levels[level].includes(ts[at])) {
        const op = ts[at++];
        t = build(op, t, group(level+1, deep));
      }
      return t;
    }
    const root = group(1, 0);
    insist(at === ts.length);
    return [root, used];
  }
  const [a, A] = read(left), [b, B] = read(right);
  insist(names.size <= 64);
  const cuts = cut ? new Set([...A].filter(u => B.has(u))) : new Set();
  function make(op,a,b) {
    const atom = op === "const" || op === "var";
    const key = op+":"+(atom ? a : a.id+","+(b?.id ?? ""));
    if (!pool.has(key)) pool.set(key,{op,a,b,id:pool.size});
    return pool.get(key);
  }
  return {roots:[a, b], cuts, width, mask, names, make};
}

function scaled(q, t) {
  const {op,a,b}=t, {mask,make}=q;
  if (op==="const" || op==="var") return t;
  if (op==="<<") {
    const v=b.a>=BigInt(q.width) ? 0n : (1n << b.a);
    return make("*",scaled(q,a),make("const",v));
  }
  let tag=op;
  if (op==="&" || op==="^" || op==="|") {
    for (const [u,v] of [[a,b],[b,a]]) {
      if (v.op!=="const") continue;
      const disjoint = u.op==="<<" && ((v.a & mask) >> u.b.a)===0n ||
        u.op==="&" && [u.a,u.b].some(z=>z.op==="const" && !(z.a & v.a));
      if (disjoint) {
        if (op==="&") return make("const",0n);
        tag="+";
      }
    }
  }
  return make(tag,scaled(q,a),b ? scaled(q,b) : undefined);
}

function possible(q,t) {
  const {op,a,b}=t, M=q.mask;
  if (op==="const") return a & M;
  if (op==="<<" || op===">>") {
    if (b.a>=BigInt(q.width)) return 0n;
    const u=possible(q,a);
    return op==="<<" ? (u<<b.a)&M : u>>b.a;
  }
  if (!["&","|","^","+","*"].includes(op)) return M;
  const u=possible(q,a),v=possible(q,b);
  if (op==="&") return u&v;
  if (op==="|" || op==="^") return u|v;
  let envelope=0n, top=op==="+" ? u+v : u*v;
  while (envelope<top && envelope<M) envelope=2n*envelope+1n;
  return envelope;
}

function leaves({roots, cuts}, isLeaf) {
  const output = new Map();
  function walk(t) {
    if (!t || t.op === "const") return;
    if (cuts.has(t) || isLeaf(t)) {
      if (!output.has(t)) output.set(t, output.size);
    } else {
      walk(t.a);
      walk(t.b);
    }
  }
  roots.forEach(walk);
  return output;
}

// Formal polynomial variables are sorted by interned ID. Boolean monomials
// instead use a bitmap of indexed wire positions, with idempotent product.
function cover(q, basis, groups=null) {
  const {width:w, mask, cuts, roots} = q;
  let fuel = 2000000, extent = 0;
  function inc(acc, k, x) {
    const next = ((acc.get(k) ?? 0n)+x) & mask;
    if (next === 0n) acc.delete(k);
    else acc.set(k, next);
  }
  function add(a, b, f=1n) {
    const result = new Map(a);
    for (const [k, x] of b) inc(result, k, f*x);
    return result;
  }
  function product(a, b, boolean=false) {
    fuel -= a.size*b.size;
    insist(fuel >= 0);
    const z = new Map();
    for (const [u, c] of a) for (const [v, d] of b) {
      if (boolean) inc(z, u|v, c*d);
      else {
        const key = [u,v].filter(Boolean).join(",").split(",").filter(Boolean).sort();
        insist(key.length <= 64);
        inc(z, key.join(","), c*d);
      }
      insist(z.size <= 65536);
    }
    return z;
  }
  const lit = x => (x & mask) ? new Map([["", x & mask]]) : new Map();
  function formal(node, symbols) {
    const memo = new Map();
    function go(t) {
      if (!memo.has(t)) memo.set(t, evalOne(t));
      return memo.get(t);
    }
    function evalOne(t) {
      const {op,a,b} = t;
      if (op === "const") return lit(a);
      if (cuts.has(t) || !wordOps.has(op)) return symbols(t);
      const x = go(a);
      switch (op) {
        case "~": return add(lit(mask), x, -1n);
        case "neg": return add(lit(0n), x, -1n);
        case "*": return product(x, go(b));
        case "**": {
          let r = lit(1n);
          for (let i=0n; i<b.a; ++i) r = product(r, x);
          return r;
        }
        default: return add(x, go(b), op === "+" ? 1n : -1n);
      }
    }
    return go(node);
  }
  if (groups !== null) {
    insist(Array.isArray(groups) && groups.length && groups.length<=96 && !cuts.size);
    const variables=new Map(), memo=new Map();
    function symbol(key) {
      if (!variables.has(key)) variables.set(key,String(variables.size));
      return new Map([[variables.get(key),1n]]);
    }
    function field(t) {
      if (memo.has(t)) return memo.get(t);
      const v=reduceField(t);
      memo.set(t,v);
      return v;
    }
    function reduceField(t) {
      if (t.op==="&") for (const [x,c] of [[t.a,t.b],[t.b,t.a]]) {
        if (c.op!=="const") continue;
        const m=c.a & mask;
        if (!m) return lit(0n);
        if (m===mask) return formal(x,field);
        const l=(m&1n) ? m : (m^mask);
        if (l&(l+1n)) continue;
        const a=formal(x,field), smallPart=new Map();
        for (const [k,y] of a) if (y & l) smallPart.set(k,y & l);
        const isConst=smallPart.size===Number(smallPart.has(""));
        const z=isConst ? smallPart : symbol("R"+l+":"+[...smallPart].map(([k,v])=>k+"="+v).sort().join(";"));
        return m===l ? z : add(a,z,-1n);
      }
      return symbol("A"+t.id);
    }
    const order=new Set(), replace=new Map();
    function visit(t) {
      if (!t || order.has(t)) return;
      order.add(t);
      if (t.op!=="const" && t.op!=="var") { visit(t.a); visit(t.b); }
    }
    roots.forEach(visit);
    const list=[...order];
    groups.forEach((g,index)=>{
      insist(Array.isArray(g) && g.length && replace.size+g.length<=96);
      let expected=null, feasible=mask;
      for (const i of g) {
        const t=list[small(i,list.length)];
        insist(t.op!=="const" && t.op!=="var" && !replace.has(t));
        replace.set(t,null);
        const p=formal(scaled(q,t),field);
        if (expected) insist(add(expected,p,-1n).size===0);
        else expected=p;
        feasible &= possible(q,t);
      }
      const rep=q.make("&",q.make("var","@"+index),q.make("const",feasible));
      g.forEach(i=>replace.set(list[i],rep));
    });
    function rewrite(t) {
      if (replace.has(t)) return replace.get(t);
      if (t.op==="var" || t.op==="const") return t;
      return q.make(t.op,rewrite(t.a),t.b ? rewrite(t.b) : undefined);
    }
    return roots.map(rewrite);
  }
  const norm = new Map(), boundaries = new Map(), cache = new Map(), one = new Map([[0n,1n]]);
  function project(t, i) {
    if (i < 0 || i >= w) return new Map();
    const {op,a,b} = t;
    if (op === "const") return ((a >> BigInt(i)) & 1n) ? one : new Map();
    const key = t.id*w+i;
    if (cache.has(key)) return cache.get(key);
    let z;
    if (cuts.has(t) || !["&","^","|","~",">>","<<"].includes(op)) {
      if (!norm.has(t)) norm.set(t,formal(t, u => new Map([[String(u.id),1n]])));
      let p = norm.get(t);
      const c = p.get("") ?? 0n;
      if (p.size === Number(p.has(""))) return ((c >> BigInt(i)) & 1n) ? one : new Map();
      if (c & 1n) p = add(lit(mask), p, -1n);
      const str = [...p].map(([k,x]) => k+"="+x).sort().join(";");
      if (!boundaries.has(str)) boundaries.set(str, boundaries.size);
      insist(boundaries.size <= 128);
      z = new Map([[1n << BigInt(w*boundaries.get(str)+i), 1n]]);
      if (c & 1n) z = add(one,z,-1n);
    } else if (op === ">>" || op === "<<") {
      const n = b.a >= BigInt(w) ? w : Number(b.a);
      z = project(a, op === ">>" ? i+n : i-n);
    } else if (op === "~") z = add(one,project(a,i),-1n);
    else {
      const x = project(a,i), y = project(b,i);
      const joint = product(x,y,true);
      z = op === "&" ? joint : add(add(x,y),joint,op === "|" ? -1n : -2n);
    }
    extent += z.size;
    insist(extent <= 260000);
    cache.set(key, z);
    return z;
  }

  const leavesMap = leaves(q,t => !wordOps.has(t.op)), m = leavesMap.size;
  insist(m<=64 && Array.isArray(basis) && basis.length<=m);
  const pivots = new Set();
  const rows = basis.map(item => {
    insist(Array.isArray(item) && item.length===2);
    const [j, entry] = item;
    small(j, m);
    insist(!pivots.has(j) && Array.isArray(entry) && entry.length===m);
    const v = entry.map(x => decimal(x, mask));
    insist(v[j] && (v[j] & (v[j]-1n))===0n);
    for (const k of pivots) insist(v[k] === 0n);
    pivots.add(j);
    return [j, v];
  });
  const base = Array(m).fill(0n), vectors = new Map([[0n,base]]);
  for (const [t,j] of leavesMap) {
    for (let i=w-1; i>=0; --i) {
      for (const [mon,c] of project(t,i)) {
        if (!vectors.has(mon)) vectors.set(mon,Array(m).fill(0n));
        insist(vectors.size*m <= 1000000);
        const v = vectors.get(mon);
        v[j] = (v[j]+(c << BigInt(i))) & mask;
      }
    }
  }
  vectors.delete(0n);
  for (const v of vectors.values()) {
    for (const [p,g] of rows) {
      const f = v[p]/g[p];
      insist(f*g[p]===v[p]);
      if (f) for (let j=0; j<m; ++j) v[j]=(v[j]-f*g[j]) & mask;
    }
    insist(!v.some(Boolean));
  }
  const form = t => {
    const j = leavesMap.get(t), out = lit(base[j]);
    rows.forEach(([,r],k) => inc(out,String(k),r[j]));
    return out;
  };
  const result = roots.map(t => formal(t,form));
  insist(add(result[0],result[1],-1n).size===0);
}

function diagram(q, nodes, roots) {
  const labels = leaves(q, t => t.op==="var"), n=labels.size;
  const {width:w} = q;
  insist(n<=128 && Array.isArray(nodes) && nodes.length<=48000);
  const lookup = new Map(), table = [[-1,0,0],[-1,1,1]];
  for (const node of nodes) {
    insist(Array.isArray(node) && node.length===3);
    const [v,l,h]=node;
    small(v,w*n);
    for (const x of [l,h]) insist(table[small(x,table.length)][0]<v);
    const k=node.join(",");
    insist(l!==h && !lookup.has(k));
    lookup.set(k,table.length);
    table.push(node);
  }
  insist(Array.isArray(roots) && roots.length===w);
  for (const x of roots) small(x,table.length);
  function reduce(v,l,h) {
    if (l===h) return l;
    const id=lookup.get([v,l,h].join(","));
    insist(id !== undefined);
    return id;
  }
  const cache=new Map();
  function apply(op,x,y) {
    if (x>y) [x,y]=[y,x];
    if (x===y) return op==="^" ? 0 : x;
    if (!x) return op==="&" ? 0 : y;
    if (x===1 && op!=="^") return op==="&" ? y : 1;
    const k=[op,x,y].join(",");
    if (!cache.has(k)) {
      insist(cache.size<260000);
      const pivot=Math.max(table[x][0],table[y][0]);
      const side=(a,i)=>table[a][0]===pivot ? table[a][i] : a;
      const f=i=>apply(op,side(x,i),side(y,i));
      cache.set(k,reduce(pivot,f(1),f(2)));
    }
    return cache.get(k);
  }
  function sum(a,b,c=0) {
    return a.map((x,i)=>{
      const gen=apply("^",x,b[i]), result=apply("^",gen,c);
      if (i+1!==a.length) c=apply("|",apply("&",x,b[i]),apply("&",gen,c));
      return result;
    });
  }
  function mul(a,b) {
    if (a.filter(Boolean).length<b.filter(Boolean).length) [a,b]=[b,a];
    let prod=Array(a.length).fill(0);
    b.forEach((bit,j)=>{
      if (!bit) return;
      const next=prod.slice(j).map((_,i)=>apply("&",a[i],bit));
      prod=prod.slice(0,j).concat(sum(next,prod.slice(j)));
    });
    return prod;
  }
  const memo=new Map();
  function word(t,size) {
    if (!size) return [];
    const k=t.id*65+size;
    if (!memo.has(k)) memo.set(k,emit(t,size));
    return memo.get(k);
  }
  function emit(t,size) {
    const {op,a,b}=t;
    const zeros=Array(size).fill(0);
    if (labels.has(t)) return zeros.map((_,i)=>reduce(i*n+labels.get(t),0,1));
    if (op==="const") return zeros.map((_,i)=>Number((a >> BigInt(i)) & 1n));
    if (op===">>" || op==="<<") {
      if (b.a >= BigInt(w)) return zeros;
      const k=Number(b.a);
      if (op==="<<") return k>=size ? zeros : zeros.slice(0,k).concat(word(a,size-k));
      return word(a,Math.min(w,size+k)).slice(k).concat(zeros).slice(0,size);
    }
    const x=word(a,size);
    const inv=p=>p.map(bit=>apply("^",bit,1));
    if (op==="~") return inv(x);
    if (op==="neg") return sum(inv(x),zeros,1);
    if (op==="**") {
      let out=zeros;
      out[0]=1;
      for (let i=0n; i<b.a; ++i) out=mul(out,x);
      return out;
    }
    const y=word(b,size);
    if (op==="*") return mul(x,y);
    if (op==="+") return sum(x,y);
    if (op==="-") return sum(x,inv(y),1);
    return x.map((v,i)=>apply(op,v,y[i]));
  }
  for (const root of q.roots) {
    const actual=word(root,w);
    insist(actual.length===w && actual.every((v,i)=>v===roots[i]));
  }
}

export function verify(left,right,width,d) {
  try {
    insist(d.format==="word-shift-1" && d.left===left && d.right===right && d.width===width);
    const q=readPair(left,right,width,d.cut);
    const fields=["format","left","right","width","rule","cut"];
    if (d.rule==="cover" || d.rule==="scaled") {
      if (d.rule==="scaled") {
        insist(!d.cut);
        q.roots=q.roots.map(t=>scaled(q,t));
      }
      fields.push("basis");
      cover(q,d.basis);
    } else {
      if (d.rule==="factor") {
        insist(!d.cut && Array.isArray(d.groups));
        fields.push("groups");
        q.roots=cover(q,null,d.groups);
      } else insist(d.rule==="diagram");
      fields.push("nodes","roots");
      diagram(q,d.nodes,d.roots);
    }
    return Object.keys(d).sort().join(":")===fields.sort().join(":");
  } catch { return false; }
}

export function counterexample(left,right,width,point) {
  try {
    const {roots,mask,names}=readPair(left,right,width,false);
    insist(point && typeof point==="object" && !Array.isArray(point) && Object.keys(point).length===names.size);
    const env=new Map();
    for (const k of names) {
      insist(Object.hasOwn(point,k));
      env.set(k,decimal(point[k],mask));
    }
    function evalWord({op,a,b}) {
      if (op==="var") return env.get(a);
      if (op==="const") return a & mask;
      const x=evalWord(a);
      if (op==="~") return mask ^ x;
      if (op==="neg") return -x & mask;
      if (op==="**") return (x ** b.a) & mask;
      const y=evalWord(b);
      if (op===">>" || op==="<<")
        return y>=BigInt(width) ? 0n : (op===">>" ? x>>y : (x<<y)&mask);
      return {"+":x+y, "-":x-y, "*":x*y, "|":x|y, "&":x&y, "^":x^y}[op] & mask;
    }
    return evalWord(roots[0])!==evalWord(roots[1]);
  } catch { return false; }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  if (process.argv.length===3 && process.argv[2]==="--jsonl") {
    for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
      let ok=false;
      try {
        const {left,right,width,certificate,assignment}=JSON.parse(line);
        ok=(assignment===undefined) ? verify(left,right,width,certificate)
                                  : counterexample(left,right,width,assignment);
      } catch {}
      console.log(ok ? "VERIFIED" : "REJECTED");
    }
  } else {
    const args=process.argv.slice(2), get=k=>args[args.indexOf(k)+1];
    let ok=false;
    try {
      insist(args.length===8 && ["--left","--right","--width","--cert"].every(k=>args.includes(k)));
      ok=verify(get("--left"),get("--right"),Number(get("--width")),JSON.parse(readFileSync(get("--cert"),"utf8")));
    } catch {}
    console.log(ok ? "VERIFIED" : "REJECTED");
    process.exitCode=ok ? 0 : 1;
  }
}
