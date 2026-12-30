// Algebraic check of a weighted column built from a list of parsed terms.
// Re-intern all the syntax trees into one DAG. Bit sets encode square-free
// monomials. A variable's label depends only on a DAG node and a bit index.
export function bridge(roots,coeff,w,parity) {
  const mask=(1n<<BigInt(w))-1n, pow=i=>1n<<BigInt(i);
  let fuel=3000000;
  function need(ok) { if (!ok) throw Error("invalid gate relation"); }
  function charge(x) { fuel-=x; need(fuel>=0); }
  const pool=new Map(), list=[];
  function convert(t) {
    const {op,a,b}=t;
    const leaf=op==="const" || op==="var";
    const x=leaf?a:convert(a), y=b?convert(b):null;
    const key=leaf?op+":"+a:op+":"+x.idx+","+(y?.idx??"");
    if (!pool.has(key)) {
      need(list.length<900);
      let may=mask;
      switch(op) {
        case "const": may=x&mask; break;
        case ">>": may=y.x>=BigInt(w)?0n:x.may>>y.x; break;
        case "<<": may=y.x>=BigInt(w)?0n:(x.may<<y.x)&mask; break;
        case "&": may=x.may&y.may; break;
        case "|": case "^": may=x.may|y.may; break;
        case "*": case "+": {
          let top=op==="*"?x.may*y.may:x.may+y.may;
          may=0n;
          while (top) { may=2n*may+1n; top>>=1n; }
          may &= mask;
        }
      }
      const obj={op,x,y,idx:list.length,may,bits:new Map()};
      pool.set(key,obj);
      list.push(obj);
    }
    return pool.get(key);
  }
  const vars=roots.map(convert), one=new Map([[0n,1n]]), zero=new Map();
  function addTo(z,k,c) {
    const v=((z.get(k)??0n)+c)&mask;
    if (v) z.set(k,v);
    else z.delete(k);
  }
  function sum(pieces) {
    const z=new Map();
    for (const [f,p] of pieces) {
      charge(p.size);
      for (const [k,c] of p) addTo(z,k,f*c);
      need(z.size<=30000);
    }
    return z;
  }
  function times(p,q) {
    const z=new Map();
    charge(p.size*q.size);
    for (const [i,a] of p) for (const [j,b] of q) {
      if ((a*b)&mask) addTo(z,i|j,a*b);
      need(z.size<=30000);
    }
    return z;
  }
  function bool(op,a,b) {
    const c=times(a,b);
    return op==="&"?c:sum([[1n,a],[1n,b],[op==="|"?-1n:-2n,c]]);
  }
  function get(t,i,low=false) {
    if (i<0 || i>=w || !(t.may&pow(i))) return zero;
    const key=low?w+i:i;
    if (t.bits.has(key)) return t.bits.get(key);
    const {op,x,y,idx}=t;
    let value;
    if (op==="const") value=one;
    else if (op===">>" || op==="<<")
      value=get(x,i+(op===">>"?1:-1)*Number(y.x),low);
    else if (op==="~") value=sum([[1n,one],[-1n,get(x,i,low)]]);
    else if (["&","|","^"].includes(op)) value=bool(op,get(x,i,low),get(y,i,low));
    else if (i===0 && op!=="var" && (low || (parity && (op==="*" || op==="**")))) {
      if (op==="neg") value=get(x,0,true);
      else if (op==="**") value=y.x?get(x,0,true):one;
      else value=bool(op==="*"?"&":"^",get(x,0,true),get(y,0,true));
    } else value=new Map([[pow(idx*w+i),1n]]);
    t.bits.set(key,value);
    return value;
  }
  function word(t) {
    if (!t.value) t.value=sum(Array.from({length:w},(_,i)=>[pow(i),get(t,i)]));
    return t.value;
  }
  function arithmetic({op,x,y}) {
    if (op==="neg") return sum([[-1n,word(x)]]);
    if (op==="*") return times(word(x),word(y));
    if (op==="**") {
      let r=one;
      for (let i=0;i<Number(y.x);i++) r=times(r,word(x));
      return r;
    }
    return sum([[1n,word(x)],[op==="+"?1n:-1n,word(y)]]);
  }
  const initial=[[coeff[0],one]];
  vars.forEach((t,i)=>{ if (coeff[i+1]) initial.push([coeff[i+1],word(t)]); });
  let residual=sum(initial);
  for (let i=list.length-1;i>=0;i--) {
    const t=list[i], key=pow(i*w);
    if (!["neg","+","-","*","**"].includes(t.op)) continue;
    charge(residual.size);
    const multiple=new Map();
    for (const [m,c] of residual) if (m&key) {
      multiple.set(m^key,c);
      residual.delete(m);
    }
    if (multiple.size) {
      const replacement=[[1n,arithmetic(t)]];
      for (let j=1;j<w;j++) replacement.push([-pow(j),get(t,j)]);
      residual=sum([[1n,residual],[1n,times(multiple,sum(replacement))]]);
    }
  }
  return residual.size===0;
}
