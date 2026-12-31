#!/usr/bin/env node
// Independent MSB-first vector interpreter, using binary apply instead of ITE.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';

function need(test) {
  if (!test) throw new Error('invalid typed request');
}
const shape = (x, fields) => x && typeof x === 'object' && !Array.isArray(x)
  && Object.keys(x).sort().join(',') === fields && fields.split(',').every(k => Object.hasOwn(x, k));
const isInt = (x, hi) => Number.isInteger(x) && x >= 0 && x < hi;
const zeros = n => Array(n).fill(0);
const number = (x, n) => Array.from({length:n}, (_, i) => Number(x >> BigInt(n-1-i) & 1n));
function parseNumber(x, n) {
  need(typeof x === 'string' && x.length <= 20 && /^(0|[1-9][0-9]*)$/.test(x));
  need(BigInt(x) < (1n << BigInt(n)));
  return number(BigInt(x), n);
}

class Binary {
  constructor() {
    this.vars = [Infinity, Infinity];
    this.low = [0, 1]; this.high = [0, 1];
    this.cache = new Map();
    this.unique = new Map();
  }
  branch(v, a, b) {
    if (a === b) return a;
    const key = [v, a, b].join('.');
    if (this.unique.has(key)) return this.unique.get(key);
    const k = this.vars.length;
    need(k < 450000);
    this.unique.set(key, k);
    this.vars.push(v); this.low.push(a); this.high.push(b);
    return k;
  }
  // op 1 = conjunction, 2 = disjunction, 3 = exclusive or.
  apply(op, a, b) {
    if (a > b) return this.apply(op, b, a);
    if (a === b) return op === 3 ? 0 : a;
    if (a === 0) return op === 1 ? 0 : b;
    if (a === 1 && op !== 3) return op === 1 ? b : 1;
    const key = (a*524288 + b)*4 + op;
    if (this.cache.has(key)) return this.cache.get(key);
    const first = Math.min(this.vars[a], this.vars[b]);
    const co = (x, side) => this.vars[x] === first ? side[x] : x;
    const left = this.apply(op, co(a, this.low), co(b, this.low));
    const right = this.apply(op, co(a, this.high), co(b, this.high));
    const r = this.branch(first, left, right);
    if (this.cache.size >= 850000) this.cache.clear();
    this.cache.set(key, r);
    return r;
  }
  neg(a) { return this.apply(3, 1, a); }
  and(a,b) { return this.apply(1,a,b); }
  or(a,b) { return this.apply(2,a,b); }
  xor(a,b) { return this.apply(3,a,b); }
  all(xs) { return xs.reduce((a,b) => this.and(a,b),1); }
  word(op,x,y) {
    need(x.length === y.length);
    return x.map((a,i) => this.apply(op,a,y[i]));
  }
  select(c, x, y) {
    need(x.length === y.length);
    return x.map((a,i) => this.xor(y[i], this.and(c,this.xor(a,y[i]))));
  }
  eq(x, y) {
    return this.neg(this.word(3,x,y).reduce((a,b) => this.or(a,b),0));
  }
  less(x,y,signed=false) {
    const a = x.slice(), b = y.slice();
    if (signed) {
      a[0] = this.neg(a[0]); b[0] = this.neg(b[0]);
    }
    let tied=1, lt=0;
    for (let i=0; i<a.length; i++) {
      lt = this.or(lt,this.and(tied,this.and(this.neg(a[i]),b[i])));
      tied = this.and(tied,this.neg(this.xor(a[i],b[i])));
    }
    return lt;
  }
  arithmetic(op,x,y) {
    const n = x.length;
    let r = zeros(n);
    if (op === 'mul') {
      for (let j=n-1; j>=0; j--) {
        if (x[j] === 0) continue;
        const slice = y.slice(n-1-j).map(t => this.and(t,x[j]));
        r = this.arithmetic('add',r,slice.concat(zeros(n-j-1)));
      }
      return r;
    }
    let carry = Number(op === 'sub');
    for (let i=n-1; i>=0; i--) {
      const a=x[i], b=op === 'sub' ? this.neg(y[i]) : y[i];
      r[i] = this.xor(this.xor(a,b),carry);
      carry = this.or(this.and(a,b),this.and(this.or(a,b),carry));
    }
    return r;
  }
  shift(op, x, count) {
    const n=x.length;
    let val=x;
    for (let j=0; j<count.length; j++) {
      if (count[j] === 0) continue;
      const k=Math.min(n, 2**(count.length-j-1));
      const pad=Array(k).fill(op === 'ashr' ? x[0] : 0);
      const next=op === 'shl' ? val.slice(k).concat(pad) : pad.concat(val.slice(0,n-k));
      val=this.select(count[j],next,val);
    }
    return val;
  }
  funnel(op, x, y, count) {
    const n=x.length, src=x.concat(y);
    // One predicate per residue of the prefix read so far.
    let states=zeros(n); states[0]=1;
    for (const digit of count) {
      const next=zeros(n);
      for (let i=0; i<n; i++) {
        if (!states[i]) continue;
        const k=2*i%n, j=(2*i+1)%n;
        next[k]=this.or(next[k],this.and(states[i],this.neg(digit)));
        next[j]=this.or(next[j],this.and(states[i],digit));
      }
      states=next;
    }
    let r=zeros(n);
    states.forEach((bit,k) => {
      const start=op === 'fshl' ? k : n-k;
      if (bit) r=this.select(bit,src.slice(start,start+n),r);
    });
    return r;
  }
}

// compute tests the complete count before calling shift. For a live
// execution, the discarded high digits below are necessarily zero.
class Narrow extends Binary {
  shift(op,x,count) {
    let k=count.length;
    while (k>0 && 2**(k-1)>=x.length) k--;
    return super.shift(op,x,count.slice(count.length-k));
  }
}

const extend = (x,n,s) => n <= x.length ? x.slice(x.length-n) :
  Array(n-x.length).fill(s ? x[0] : 0).concat(x);

function compute(m, program, values, history=null, maxOps=256, foldBack=false) {
  const {ops,ret} = program;
  need(Array.isArray(ops) && ops.length<=maxOps);
  const vars = new Map(values.map((x,i) => ['%a'+i,x]));
  function resolve(a,n) {
    need(typeof a === 'string');
    if (!vars.has(a)) return parseNumber(a,n);
    need(vars.get(a).length === n);
    return vars.get(a);
  }
  let valid=1, guards=1;
  ops.forEach((item,j) => {
    need(Array.isArray(item) && item.length === 5);
    const [op,w,args,flags,to] = item;
    need(typeof op === 'string' && isInt(w,65) && w && isInt(to,65));
    need(Array.isArray(args) && Array.isArray(flags) && (new Set(flags)).size === flags.length);
    const unary = ['bswap','bitreverse','trunc','zext','sext'].includes(op);
    need(args.length === (unary ? 1 : ['fshl','fshr','select'].includes(op) ? 3 : 2));
    const [x,y,z] = args.map((s,i) => resolve(s, i === 0 && op === 'select' ? 1 : w));
    const isCast=['trunc','zext','sext'].includes(op);
    const isTest=/^cmp_(eq|ne|[us][gl][et])$/.test(op);
    let v;
    if (isCast) {
      need(op === 'trunc' ? to && to<w : to>w);
      v=extend(x,to,op==='sext');
    } else if (isTest) {
      need(to === 1);
      const pred=op.slice(4);
      if (pred === 'eq' || pred === 'ne') v=[m.xor(m.eq(x,y), Number(pred === 'ne'))];
      else {
        const lt=pred[1] === 'g' ? m.less(y,x,pred[0]==='s') : m.less(x,y,pred[0]==='s');
        v=[pred[2] === 't' ? lt : m.or(lt,m.eq(x,y))];
      }
    } else {
      need(to === 0);
      switch (op) {
        case 'add': case 'sub': case 'mul': v=m.arithmetic(op,x,y); break;
        case 'xor': case 'or': case 'and': v=m.word({xor:3,or:2,and:1}[op],x,y); break;
        case 'ashr': case 'shl': case 'lshr':
          valid=m.and(valid,m.less(y,number(BigInt(w),w)));
          if(foldBack && j>0 && op==='shl' && args[0]==='%t'+(j-1)
             && ['ashr','lshr'].includes(ops[j-1][0]) && ops[j-1][2][1]===args[1]){
            // Position i survives the two shifts precisely for count <= i.
            const raw=resolve(ops[j-1][2][0],w);
            v=raw.map((b,i)=>m.and(b,m.less(y,number(BigInt(w-i),w))));
          } else v=m.shift(op,x,y);
          break;
        case 'fshl': case 'fshr': v=m.funnel(op,x,y,z); break;
        case 'select': v=m.select(x[0],y,z); break;
        case 'smin': case 'smax': case 'umin': case 'umax': {
          const t=m.less(x,y,op[0]==='s');
          v=m.select(op.endsWith('max')?m.neg(t):t,x,y); break;
        }
        case 'bitreverse': v=x.slice().reverse(); break;
        case 'bswap':
          need(w%8===0);
          v=[]; for (let i=0; i<w; i+=8) v.unshift(...x.slice(i,i+8));
          break;
        default: throw new Error('opcode');
      }
    }
    need(v.length===(to || w));
    for (const f of flags) {
      let c;
      if (f==='nneg' && op==='zext') c=m.neg(x[0]);
      else if (f==='disjoint' && op==='or') c=m.eq(m.word(1,x,y),zeros(w));
      else if (f==='exact' && ['ashr','lshr'].includes(op)) c=m.eq(x,m.shift('shl',v,y));
      else {
        need((f==='nuw' || f==='nsw') && ['add','mul','sub','shl'].includes(op));
        const s=f==='nsw', n=(op==='add' || op==='sub') ? w+1 : w*2;
        const a=extend(x,n,s);
        const b=op==='shl' ? m.shift('shl',a,y) : m.arithmetic(op,a,extend(y,n,s));
        c=m.eq(b,extend(v,n,s));
      }
      guards=m.and(guards,c);
    }
    vars.set('%t'+j,v);
    if (history!==null) history.push(v);
  });
  need(Array.isArray(ret) && ret.length===2 && isInt(ret[0],65) && ret[0]);
  return [resolve(ret[1],ret[0]),valid,guards];
}

export function verify(left,right,proof) {
  try {
    for (const p of [left,right]) {
      need(shape(p,'ops,ret,widths') && Array.isArray(p.widths));
      need(p.widths.length && p.widths.length <= 12 && p.widths.every(n => isInt(n,65) && n));
    }
    const ns=left.widths;
    need(String(ns)===String(right.widths));
    const short=shape(proof,'guarded,order,short,split') && proof.short===true;
    const guarded=(short || shape(proof,'guarded,order,split')) && proof.guarded===true;
    const universal=guarded || shape(proof,'order,split');
    const count=universal ? proof.split : 0;
    need(isInt(count,7) && count<=ns.reduce((a,b) => a+b));
    let live=false;
    for (let fixed=0; fixed<2**count; fixed++) {
      const m=short?new Narrow():new Binary();
      let xs;
      if (universal) {
        const order=proof.order;
        need(Array.isArray(order) && order.length===ns.reduce((a,b)=>a+b));
        xs=ns.map(n => Array(n).fill(null));
        order.forEach((q,i)=>{
          need(Array.isArray(q) && q.length===2 && isInt(q[0],ns.length) && isInt(q[1],ns[q[0]]));
          const pos=ns[q[0]]-1-q[1];
          need(xs[q[0]][pos] === null);
          xs[q[0]][pos]=i<count ? (fixed >> i)&1 : m.branch(i,0,1);
        });
      } else {
        need(shape(proof,'point') && Array.isArray(proof.point) && proof.point.length===ns.length);
        xs=ns.map((n,i)=>parseNumber(proof.point[i],n));
      }
      const [v,d,g]=compute(m,left,xs), [u,e,h]=compute(m,right,xs);
      need(v.length === u.length);
      // On this path compare each restricted bit by its canonical node.
      // A target domain failure is still rejected by the check below.
      const equal=guarded
        ? Number(v.every((bit,i)=>m.and(d,bit) === m.and(d,u[i])))
        : m.eq(v,u);
      if (!universal) return m.all([d,e,g,h,m.neg(equal)])===1;
      if (m.and(d,m.neg(m.all([e,g,h,equal])))!==0) return false;
      live ||= d!==0;
    }
    return live;
  } catch {
    return false;
  }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const obj=JSON.parse(line);
      const good=shape(obj,'left,proof,right') && verify(obj.left,obj.right,obj.proof);
      console.log(good?'VERIFIED':'REJECTED');
    } catch {
      console.log('REJECTED');
    }
  }
}

export { Binary, Narrow, compute, parseNumber, shape };
