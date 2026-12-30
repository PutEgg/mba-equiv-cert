#!/usr/bin/env node
import {createInterface} from "node:readline";
import {pathToFileURL} from "node:url";
import {verify as earlier} from "./verify_precision.mjs";
import {readPair} from "./verify_shift.mjs";
import {bridge} from "./verify_bridge.mjs";

function demand(ok) { if (!ok) throw Error("invalid supplemental proof"); }

function tight(q,n,signed) {
  demand(Number.isInteger(n) && n>0 && n<=q.width && typeof signed==="boolean");
  const {roots,make}=q, literal=x=>make("const",BigInt(x));
  const core=roots[0].a.a;
  const x=core.a.a, y=signed?core.b.a:core.a.b;
  const sum=make("+",x,y), limit=1n<<BigInt(n);
  const out=n===q.width?sum:make("&",sum,literal(limit-1n));
  const overflow=signed?make("&",make("^",x,out),make("^",y,out)):
    make("|",make("&",x,y),make("&",make("|",x,y),make("~",out)));
  demand(roots[0]===make("&",make(">>",overflow,literal(n-1)),literal(1)) && roots[1]===literal(0));
  const memo=new Map(), min=(a,b)=>a<b?a:b;
  function upper(t,r) {
    if (!r) return 0n;
    const key=t.id+"."+r;
    if (memo.has(key)) return memo.get(key);
    const {op,a,b}=t, cap=(1n<<BigInt(r))-1n;
    let result=cap;
    if (op==="const") result=a&cap;
    if (op==="&") {
      const [arg,k]=a.op==="const"?[b,a]:[a,b];
      if (k.op==="const") {
        const v=k.a&cap, demandBits=v?v.toString(2).length:0;
        result=min(v,upper(arg,demandBits));
      } else result=min(upper(a,r),upper(b,r));
    }
    if (op===">>") result=b.a>=BigInt(q.width)?0n:
      upper(a,Math.min(q.width,r+Number(b.a)))>>b.a;
    if (op==="<<") result=b.a>=BigInt(r)?0n:upper(a,r-Number(b.a))<<b.a;
    if (op==="+") result=min(cap,upper(a,r)+upper(b,r));
    if (op==="*") result=min(cap,upper(a,r)*upper(b,r));
    memo.set(key,result);
    return result;
  }
  demand(upper(x,q.width)+upper(y,q.width)<(signed?limit/2n:limit));
}

function substitution(q,c) {
  const fresh="mba_local_word";
  demand(typeof c.flip==="boolean" && !q.names.has(fresh));
  const text=t=>{
    const {op,a,b}=t;
    if (op==="const" || op==="var") return a.toString();
    if (op==="neg" || op==="~") return "("+(op==="neg"?"-":"~")+text(a)+")";
    return "("+text(a)+op+text(b)+")";
  };
  const other=readPair(c.u,c.v,q.width,false);
  demand(other.roots.every(t=>t.op!=="const" && t.op!=="var"));
  const [u,v]=other.roots.map(text);
  if (u===v) demand(!c.flip && c.match===null);
  else demand(earlier(v,c.flip?"(~"+u+")":u,q.width,c.match));
  const used=new Set(), constant=q.make("var",fresh);
  function replace(t) {
    if (t.op==="const" || t.op==="var") return t;
    const key=text(t);
    if (key===u || key===v) {
      used.add(key);
      return c.flip && key===v?q.make("~",constant):constant;
    }
    return q.make(t.op,replace(t.a),t.b?replace(t.b):undefined);
  }
  const [lhs,rhs]=q.roots.map(t=>text(replace(t)));
  demand(used.has(u) && used.has(v) && earlier(lhs,rhs,q.width,c.body));
}

export function verify(left,right,width,c) {
  try {
    if (c.format!=="word-substitution-1") return earlier(left,right,width,c);
    const q=readPair(left,right,width,false);
    demand(c.width===width && c.left===left && c.right===right);
    function fields(...args) {
      demand(Object.keys(c).sort().join(",")===
        ["format","left","right","width","rule",...args].sort().join(","));
    }
    if (c.rule==="eliminate") {
      fields("parity");
      demand(typeof c.parity==="boolean" && bridge(q.roots,[0n,1n,q.mask],width,c.parity));
    } else if (c.rule==="range") {
      fields("n","signed");
      tight(q,c.n,c.signed);
    } else {
      fields("u","v","flip","match","body");
      demand(c.rule==="substitute");
      substitution(q,c);
    }
    return true;
  } catch { return false; }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    let ok=false;
    try {
      const t=JSON.parse(line);
      ok=verify(t.left,t.right,t.width,t.certificate);
    } catch {}
    console.log(ok?"VERIFIED":"REJECTED");
  }
}
