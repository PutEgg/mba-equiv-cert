#!/usr/bin/env node
// Independent BigInt consumer for word-window-1. No search routines.
import {readFileSync} from "node:fs";
import {createInterface} from "node:readline";
import {pathToFileURL} from "node:url";
import {readPair, verify as basic, counterexample} from "./verify_shift.mjs";
export {counterexample};

function insist(test) {
  if (!test) throw Error("bad proof");
}
function index(k, size) {
  insist(Number.isSafeInteger(k) && 0 <= k && k < size);
  return k;
}
function label(roots) {
  const order = new Map();
  function visit(t) {
    if (order.has(t)) return;
    order.set(t, order.size);
    if (t.op !== "const" && t.op !== "var") visit(t.a);
    if (t.b) visit(t.b);
  }
  roots.forEach(visit);
  return order;
}
function same(a, b) {
  if (a.size !== b.size) return false;
  for (const [m,c] of a) if (b.get(m) !== c) return false;
  return true;
}

function windowCheck({roots, mask, width}, {mode, links}) {
  const ids=label(roots), places=width*ids.size, alias=new Map(), seen=new Set();
  insist((mode==="word" || mode==="bits") && Array.isArray(links) && links.length<=8192);
  for (const row of links) {
    insist(Array.isArray(row) && row.length===2);
    const i=index(row[0],places), j=index(row[1],places);
    insist(i!==j && !alias.has(i));
    alias.set(i,j);
  }
  const symbols=new Map(), definitions=new Map(), columns=new Map(), polys=new Map();
  let remaining=2000000;
  const unit=new Map([[0n,1n]]);
  function singleton(x) {
    if (!symbols.has(x)) {
      insist(symbols.size<4096);
      symbols.set(x,1n<<BigInt(symbols.size));
    }
    return new Map([[symbols.get(x),1n]]);
  }
  function increment(row,m,c) {
    const next=((row.get(m)??0n)+c)&mask;
    if (next) row.set(m,next); else row.delete(m);
    insist(row.size<=30000);
  }
  function plus(p,q,scale=1n) {
    const result=new Map(p);
    for (const [m,c] of q) increment(result,m,c*scale);
    return result;
  }
  function times(p,q) {
    remaining-=p.size*q.size;
    insist(remaining>=0);
    const result=new Map();
    for (const [a,x] of p)
      for (const [b,y] of q) increment(result,a|b,x*y);
    return result;
  }
  function bit(t,i) {
    if (i<0 || i>=width) return new Map();
    const key=width*ids.get(t)+i;
    if (!columns.has(key)) columns.set(key,digit(t,i,key));
    return columns.get(key);
  }
  function digit(t,i,key) {
    const {op,a,b}=t, pos=1n<<BigInt(i);
    if (op==="var") return singleton(-key-1);
    if (op==="const") return (a&pos) ? unit : new Map();
    if (op==="~") return plus(unit,bit(a,i),-1n);
    if (op==="<<" || op===">>") {
      if (b.a>=BigInt(width)) return new Map();
      return bit(a,i+(op===">>" ? 1 : -1)*Number(b.a));
    }
    if (op==="&" || op==="|" || op==="^") {
      const x=bit(a,i), y=bit(b,i), z=times(x,y);
      return op==="&" ? z : plus(plus(x,y),z,op==="|" ? -1n : -2n);
    }

    const p=word(t);
    remaining-=p.size;
    insist(remaining>=0);
    let discard=i;
    for (;discard>0;discard--) {
      const low=(1n<<BigInt(discard))-1n;
      let sum=0n;
      for (const c of p.values()) {
        sum+=c&low;
        if (sum>low) break;
      }
      if (sum<=low) break;
    }
    const signature=new Map(), precision=i-discard;
    for (const [m,c] of p) {
      const z=(c&((pos<<1n)-1n))>>BigInt(discard);
      if (z) signature.set(m,z);
    }
    if (precision===0 && signature.size<=6) {
      let out=new Map();
      for (const m of signature.keys()) {
        const variable=new Map([[m,1n]]);
        out=plus(plus(out,variable),times(variable,out),-2n);
      }
      return out;
    }
    if (alias.has(key)) {
      const first=alias.get(key), proof=definitions.get(first);
      insist(proof && proof.precision===precision && same(signature,proof.signature));
      seen.add(key);
      return singleton(first);
    }
    definitions.set(key,{precision,signature});
    return singleton(key);
  }
  function word(t) {
    if (!polys.has(t)) polys.set(t,fold(t));
    return polys.get(t);
  }
  function fold(t) {
    const {op,a,b}=t;
    const zero=new Map();
    if (op==="const") return plus(zero,unit,a);
    if (op==="neg" || op==="~") return plus(op==="~" ? plus(zero,unit,-1n) : zero,word(a),-1n);
    if (op==="+") return plus(word(a),word(b));
    if (op==="-") return plus(word(a),word(b),-1n);
    if (op==="*") return times(word(a),word(b));
    if (op==="**") {
      let v=unit;
      for (let n=0n;n<b.a;n++) v=times(v,word(a));
      return v;
    }
    if (op==="<<") return plus(zero,word(a),b.a>=BigInt(width) ? 0n : 1n<<b.a);
    if (op==="^") {
      for (const [x,y] of [[a,b],[b,a]])
        if (y.op==="const" && (y.a&mask)===mask) return plus(plus(zero,unit,-1n),word(x),-1n);
    }
    let row=zero;
    for (let i=0;i<width;i++) row=plus(row,bit(t,i),1n<<BigInt(i));
    return row;
  }
  const [l,r]=roots, L=word(l), R=word(r);
  if (mode==="word") insist(same(L,R));
  else for (let i=0;i<width;i++) insist(same(bit(l,i),bit(r,i)));
  insist(seen.size===alias.size);
}

const min = (x,y)=>x<y?x:y, max = (x,y)=>x>y?x:y;
function boundCheck({roots,width,mask,make},d) {
  const table=[...label(roots).keys()];
  const x=table[index(d.a,table.length)], y=table[index(d.b,table.length)];
  const n=BigInt(index(d.n,width+1));
  insist(n>0n && ["add.nsw","add.nuw","mul.nsw","mul.nuw"].includes(d.kind));
  const sign=1n<<(n-1n), limit=2n*sign-1n;
  const literal=v=>make("const",v);
  const sx=u=>make("-",make("^",u,literal(sign)),literal(sign));
  const mul=d.kind.startsWith("mul"), signed=d.kind.endsWith("nsw");
  const raw=make(mul?"*":"+",x,y);
  const result=n<BigInt(width) ? make("&",raw,literal(limit)) : raw;
  let claim;
  if (mul) {
    insist(n*2n<=BigInt(width));
    claim=signed ? make("^",make("*",sx(x),sx(y)),sx(result)) : make(">>",raw,literal(n));
  } else {
    const overflow=signed ? make("&",make("^",x,result),make("^",y,result))
        : make("|",make("&",x,y),make("&",make("|",x,y),make("~",result)));
    claim=make("&",make(">>",overflow,literal(n-1n)),literal(1n));
  }
  insist(roots[0]===claim && roots[1]===literal(0n));

  const uppers=new Map(), ranges=new Map();
  function high(t) {
    if (uppers.has(t)) return uppers.get(t);
    const {op,a,b}=t;
    let v=mask;
    if (op==="const") v=a&mask;
    if (op==="&") v=min(high(a),high(b));
    if (op==="*" || op==="+") v=min(mask,op==="*" ? high(a)*high(b) : high(a)+high(b));
    if (op===">>" || op==="<<") {
      if (b.a>=BigInt(width)) v=0n;
      else v=op===">>" ? high(a)>>b.a : min(mask,high(a)<<b.a);
    }
    if (op==="^" || op==="|") {
      v=0n;
      for (let u=high(a)|high(b);u;u>>=1n) v=(v<<1n)|1n;
    }
    uppers.set(t,v);
    return v;
  }
  function edges(xs,ys,op) {
    const all=[];
    for (const p of xs) for (const q of ys) all.push(op==="*" ? p*q : op==="-" ? p-q : p+q);
    return [all.reduce(min),all.reduce(max)];
  }
  const fits=([l,r])=>l>=-sign && r<sign;
  function interval(t) {
    if (ranges.has(t)) return ranges.get(t);
    const {op,a,b}=t;
    let val=[-sign,sign-1n];
    if (op==="const") {
      const i=BigInt.asIntN(Number(n),a);
      val=[i,i];
    } else if (high(t)<sign) {
      val=[0n,high(t)];
    } else if (op==="&" && b===literal(limit)) {
      val=interval(a);
    } else if (op==="-" || op==="+" || op==="*") {
      let alt;
      if (op==="-" && b.op==="const") alt=[-(b.a&mask),high(a)-(b.a&mask)];
      if (!alt || !fits(alt)) alt=edges(interval(a),interval(b),op);
      if (fits(alt)) val=alt;
    }
    ranges.set(t,val);
    return val;
  }
  insist(high(x)<=limit && high(y)<=limit);
  if (signed) insist(fits(edges(interval(x),interval(y),mul?"*":"+")));
  else insist((mul ? high(x)*high(y) : high(x)+high(y))<=limit);
}

export function verify(left,right,width,d) {
  try {
    if (d.format==="word-shift-1") return basic(left,right,width,d);
    insist(d.format==="word-window-1" && d.width===width && d.left===left && d.right===right);
    const q=readPair(left,right,width,false);
    const fields=["format","left","right","width","rule"];
    if (d.rule==="window") fields.push("mode","links");
    else {
      insist(d.rule==="bound");
      fields.push("a","b","n","kind");
    }
    insist(Object.keys(d).length===fields.length && fields.every(f=>Object.hasOwn(d,f)));
    if (d.rule==="window") windowCheck(q,d);
    else boundCheck(q,d);
    return true;
  } catch { return false; }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  if (process.argv.length===3 && process.argv[2]==="--jsonl") {
    for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
      let ok=false;
      try {
        const {left,right,width,certificate,assignment}=JSON.parse(line);
        insist((assignment===undefined)!==(certificate===undefined));
        ok=assignment===undefined ? verify(left,right,width,certificate)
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
