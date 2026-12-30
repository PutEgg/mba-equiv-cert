#!/usr/bin/env node
// Second implementation of the post-B precision and finite-domain rules.
import {readFileSync} from "node:fs";
import {createInterface} from "node:readline";
import {pathToFileURL} from "node:url";
import {readPair,counterexample} from "./verify_shift.mjs";
import {verify as earlier} from "./verify_words.mjs";
export {counterexample};

function demand(ok) { if (!ok) throw Error("invalid evidence"); }
const bit=i=>1n<<BigInt(i);
const digits=x=>x ? x.toString(2).length : 0;
const trim=(x,n)=>BigInt.asUintN(n,x);

function projection({roots,width,mask,make},precision) {
  demand(Number.isInteger(precision) && precision>0 && precision<=width);
  if (precision<width) {
    const small=t=>t.op==="const" && (t.a&mask)<bit(precision);
    for (const t of roots) demand(small(t) || (t.op==="&" && (small(t.a)||small(t.b))));
  }
  const atoms=new Map(), table=new Map();
  let work=0;
  function count(n) { work+=n; demand(work<=2000000); }
  function atom(key) {
    if (!atoms.has(key)) {
      demand(atoms.size<16384);
      atoms.set(key,bit(atoms.size));
    }
    return atoms.get(key);
  }
  function describe(p) {
    const entries=[];
    for (const [k,c] of p) entries.push(k.toString(16)+"="+c.toString(16));
    return entries.sort().join(",");
  }
  function put(p,k,x,d) {
    const v=trim(x+(p.get(k)??0n),d);
    if (v) p.set(k,v); else p.delete(k);
  }
  function add(d,...args) {
    const p=new Map();
    for (const [row,rate] of args) {
      count(row.size);
      for (const [k,x] of row) put(p,k,x*rate,d);
      demand(p.size<=20000);
    }
    return p;
  }
  function mul(d,x,y) {
    const p=new Map();
    count(x.size*y.size);
    for (const [a,b] of x) for (const [u,v] of y) {
      put(p,a|u,b*v,d);
      demand(p.size<=20000);
    }
    return p;
  }
  const single=k=>new Map([[k,1n]]);
  function getDigit(p,index) {
    count(p.size);
    const half=bit(index), signature=new Map();
    let low=0n, winner=null, on=0;
    for (const [k,x] of p) {
      const c=trim(x,index+1);
      if (c) signature.set(k,c);
      if (c>=half) { on++; winner=k; }
      low+=trim(c,index);
    }
    if (low<half && on===0) return new Map();
    if (low<half && on===1) return single(winner);
    return single(atom("D"+index+":"+describe(signature)));
  }
  function lift(p,n) {
    let plain=0n;
    for (const c of p.values()) plain+=c;
    if (plain<bit(n)) return {poly:p,hi:plain};
    let lo=0n, hi=0n;
    const rep=new Map();
    for (const [k,v] of p) {
      const c=k===0n ? v : BigInt.asIntN(n,v);
      rep.set(k,c);
      if (k===0n || c<0n) lo+=c;
      if (k===0n || c>0n) hi+=c;
    }
    if (lo<0n || hi>=bit(n)) return undefined;
    return {poly:rep,hi};
  }
  function high(t) {
    const r=lift(normal(t,width),width);
    return r ? r.hi : mask;
  }
  function widen(p,n,d) {
    if (n===d) return p;
    const direct=lift(p,n);
    if (direct) return add(d,[direct.poly,1n]);
    const columns=[];
    for (let i=0;i<n;i++) columns.push([getDigit(p,i),bit(i)]);
    return add(d,...columns);
  }
  function quotient(p,amount,retained) {
    const lo=new Map(), hi=new Map();
    let budget=0n;
    for (const [k,v] of p) {
      const low=trim(v,amount), high=v>>BigInt(amount);
      if (low) { lo.set(k,low); budget+=low; }
      if (high) hi.set(k,high);
    }
    const slots=Math.min(retained,digits(budget>>BigInt(amount)));
    if (slots) {
      const data=describe(lo);
      for (let i=0;i<slots;i++) put(hi,atom("C"+amount+"/"+i+":"+data),bit(i),retained);
    }
    return hi;
  }
  function normal(t,d) {
    demand(Number.isInteger(d) && d>0 && d<=width);
    const key=65*t.id+d;
    if (!table.has(key)) table.set(key,compute(t,d));
    return table.get(key);
  }
  function compute(t,d) {
    const {op,a,b}=t, p=new Map(), top=bit(d)-1n;
    if (op==="const") {
      put(p,0n,a,d);
      return p;
    }
    if (op==="var") {
      for (let i=0;i<d;i++) p.set(atom("I"+t.id+"/"+i),bit(i));
      return p;
    }
    if (op==="neg" || op==="~") return add(d,[normal(a,d),-1n],[single(0n),op==="neg"?0n:-1n]);
    if (op==="<<") {
      if (b.a>=BigInt(d)) return p;
      const k=Number(b.a);
      return add(d,[normal(a,d-k),bit(k)]);
    }
    if (op===">>") {
      if (b.a>=BigInt(width)) return p;
      const k=Number(b.a), m=Math.min(width,k+d);
      if (a.op==="*" && high(a.a)*high(a.b)<bit(k)) return p;
      return widen(quotient(normal(a,m),k,m-k),m-k,d);
    }
    if (op==="**") {
      let z=single(0n);
      for (let j=0n;j<b.a;j++) z=mul(d,z,normal(a,d));
      return z;
    }
    if (op==="&") {
      for (const [x,c] of [[a,b],[b,a]]) if (c.op==="const") {
        const v=c.a&top;
        if (!v) return p;
        if (v===top) return normal(x,d);
        for (const l of [v,top^v]) {
          const k=digits(l);
          if (l!==bit(k)-1n) continue;
          const small=widen(normal(x,k),k,d);
          return l===v ? small : add(d,[normal(x,d),1n],[small,-1n]);
        }
      }
    }
    const x=normal(a,d), y=normal(b,d);
    if (op==="*") return mul(d,x,y);
    if (op==="+" || op==="-") return add(d,[x,1n],[y,op==="+"?1n:-1n]);
    if (op==="&") {
      const terms=[];
      for (let i=0;i<d;i++) terms.push([mul(d,getDigit(x,i),getDigit(y,i)),bit(i)]);
      return add(d,...terms);
    }
    demand(op==="^" || op==="|");
    return add(d,[x,1n],[y,1n],[normal(make("&",a,b),d),op==="^"?-2n:-1n]);
  }
  const x=normal(roots[0],precision), y=normal(roots[1],precision);
  demand(x.size===y.size);
  for (const [k,v] of x) demand(y.get(k)===v);
}

function finite({roots,names,mask,width},active) {
  demand(active && typeof active==="object" && !Array.isArray(active) && Object.keys(active).length===names.size);
  const allowed=new Map(), choices=[], index=new Map(), order=[];
  for (const x of names) {
    demand(Object.hasOwn(active,x) && typeof active[x]==="string" && /^(0|[1-9][0-9]{0,19})$/.test(active[x]));
    const amount=BigInt(active[x]);
    demand(amount<=mask);
    allowed.set(x,amount);
    for (let i=0;i<width;i++) if ((amount&bit(i))!==0n) choices.push([x,bit(i)]);
  }
  demand(choices.length<=16);
  function add(t) {
    if (index.has(t)) return index.get(t);
    const {op,a,b}=t;
    let i=a,j;
    if (op!=="var" && op!=="const") {
      i=add(a);
      if (b) j=add(b);
    }
    const label=order.length;
    order.push([op,i,j]);
    index.set(t,label);
    return label;
  }
  const [left,right]=roots.map(add);
  const states=2**choices.length;
  demand(order.length*states<=32000000);
  // Push demanded bit masks backwards over the DAG in topological order.
  const req=Array(order.length).fill(0n);
  req[left]=mask; req[right]=mask;
  for (let q=order.length-1;q>=0;q--) {
    let need=req[q];
    if (!need) continue;
    const [op,i,j]=order[q];
    if (op==="const") continue;
    if (op==="var") {
      demand((need&allowed.get(i))===need);
      continue;
    }
    if (op===">>" || op==="<<") {
      const k=order[j][1];
      if (k<BigInt(width)) req[i]|=op===">>" ? (need<<k)&mask : need>>k;
      continue;
    }
    if (op==="**" && !order[j][1]) continue;
    if (["+", "-", "*", "**", "neg"].includes(op)) need=bit(digits(need))-1n;
    function send(to,other) {
      let part=need;
      if (other!==undefined && order[other][0]==="const") {
        if (op==="&") part&=order[other][1];
        if (op==="|") part&=~order[other][1];
      }
      req[to]|=part;
    }
    send(i,j);
    if (j!==undefined && op!=="**") send(j,i);
  }
  const env=new Map(), result=new Array(order.length);
  for (let state=0;state<states;state++) {
    for (const name of names) env.set(name,0n);
    for (let r=0;r<choices.length;r++) if ((state>>r)&1) {
      const [v,m]=choices[r];
      env.set(v,env.get(v)|m);
    }
    for (let r=0;r<order.length;r++) {
      const [op,i,j]=order[r];
      let t;
      if (op==="const") t=i;
      else if (op==="var") t=env.get(i);
      else {
        const a=result[i], b=result[j];
        switch (op) {
          case "~": t=~a; break;
          case "neg": t=-a; break;
          case "^": t=a^b; break;
          case "&": t=a&b; break;
          case "|": t=a|b; break;
          case "-": t=a-b; break;
          case "+": t=a+b; break;
          case "*": t=a*b; break;
          case "<<": t=b>=BigInt(width) ? 0n : a<<b; break;
          case ">>": t=b>=BigInt(width) ? 0n : a>>b; break;
          case "**": t=a**order[j][1]; break;
          default: throw Error("operator");
        }
      }
      result[r]=t&mask;
    }
    demand(result[left]===result[right]);
  }
}

export function verify(left,right,width,d) {
  try {
    if (d.format==="word-shift-1" || d.format==="word-window-1") return earlier(left,right,width,d);
    demand(d.format==="word-precision-1" && d.width===width && d.left===left && d.right===right);
    const q=readPair(left,right,width,false), fields=["format","left","right","width","rule"];
    demand(d.rule==="projection" || d.rule==="domain");
    fields.push(d.rule==="projection"?"precision":"active");
    demand(Object.keys(d).length===fields.length && fields.every(x=>Object.hasOwn(d,x)));
    if (d.rule==="projection") projection(q,d.precision);
    else finite(q,d.active);
    return true;
  } catch { return false; }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  if (process.argv.length===3 && process.argv[2]==="--jsonl") {
    for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
      let ok=false;
      try {
        const {left,right,width,certificate,assignment}=JSON.parse(line);
        demand((assignment===undefined)!==(certificate===undefined));
        ok=assignment===undefined ? verify(left,right,width,certificate)
                                 : counterexample(left,right,width,assignment);
      } catch {}
      console.log(ok ? "VERIFIED" : "REJECTED");
    }
  } else {
    const args=process.argv.slice(2), get=k=>args[args.indexOf(k)+1];
    let ok=false;
    try {
      demand(args.length===8 && ["--left","--right","--width","--cert"].every(k=>args.includes(k)));
      ok=verify(get("--left"),get("--right"),Number(get("--width")),JSON.parse(readFileSync(get("--cert"),"utf8")));
    } catch {}
    console.log(ok ? "VERIFIED" : "REJECTED");
    process.exitCode=ok ? 0 : 1;
  }
}
