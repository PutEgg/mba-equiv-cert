// Joint detection by unrestricted extra word observations. Use dependencies
// of the actual binary labels and enumerate supports of maps to at most
// four lines. No numerical tolerance or field conversion is used.
import {compress} from './verify_diagram_set.mjs';
const bit=i=>1n<<BigInt(i);
function need(t){if(!t)throw Error('invalid monitor estimate');}

function project(rows,w) {
  const mask=bit(w)-1n, tag=rows.map(()=>0n);
  let working=rows.map((r,i)=>[i,r.slice()]),level=0;
  while(working.length) {
    let pos=-1,col,low=mask+1n;
    for(let i=working.length-1;i>=0;--i) {
      const a=working[i][1];
      for(let j=a.length-1;j>=0;j--) {
        const v=a[j]&-a[j];
        if(v && v<low){pos=i;col=j;low=v;}
      }
      if(low===1n)break;
    }
    if(pos<0)break;
    const [who,pivot]=working.splice(pos,1)[0];
    let q=pivot[col]/low,inv=1n;
    for(let s=1;s<w;s*=2)inv=(inv*(2n-q*inv))&mask;
    tag[who]|=bit(level);
    for(const [i,row] of working) {
      if(!row[col])continue;
      const factor=row[col]/low*inv&mask;
      if(factor&1n)tag[i]|=bit(level);
      pivot.forEach((v,j)=>{if(v)row[j]=(row[j]-factor*v)&mask;});
      need(row[col]===0n);
    }
    level++;
  }
  return tag;
}

function dependencies(words) {
  // One relation per nonpivot row, indexed by original generator.
  const pivots=new Map(),rels=[];
  words.forEach((x,i)=>{
    let v=bit(i);
    while(x!==0n) {
      const j=x&-x;
      if(!pivots.has(j)){pivots.set(j,[x,v]);return;}
      const [p,q]=pivots.get(j);
      x^=p;v^=q;
    }
    rels.push(v);
  });
  return rels;
}
const rank=xs=>xs.length-dependencies(xs).length;

function* frames(n,d,dim=0,assigned=[]) {
  // Up to an invertible transformation, the first independent lines
  // are the consecutive unit vectors.
  if(dim+n<d)return;
  if(!n){yield assigned;return;}
  for(let i=1;i<(1<<dim);++i)yield* frames(n-1,d,dim,[...assigned,i]);
  if(dim<d)yield* frames(n-1,d,dim+1,[...assigned,1<<dim]);
}

function possible(labels,classes,d) {
  // L(x_r)=b_r v_i for an unknown bit b_r and a proposed nonzero v_i.
  // Such a map exists iff all dependencies are preserved.
  const flat=labels.flat(),relations=dependencies(flat),n=labels.length;
  for(const frame of frames(n,d)) {
    const constraints=[];
    for(let k=0;k<d;k++) {
      let active=0n;
      classes.forEach((j,i)=>{if((frame[j]>>k)&1)active|=bit(i);});
      for(const r of relations)constraints.push(r&active);
    }
    const terms=[];
    for(let mask=0;mask<(1<<n);mask++) {
      const eq=constraints.slice();
      classes.forEach((j,i)=>{if(!((mask>>j)&1))eq.push(bit(i));});
      let ways=bit(flat.length-rank(eq));
      for(let s=0;s<mask;s++)if((s&mask)===s)ways-=terms[s];
      need(ways>=0n);
      terms.push(ways);
      const used=frame.filter((v,i)=>(mask>>i)&1).map(v=>BigInt(v));
      if(ways&&rank(used)===d)return true;
    }
  }
  return false;
}

export function charge(bag,k,w,ranks,indicator) {
  const present=bag.filter(z=>z.length>0),n=present.length;
  let lower=0;
  ranks.forEach((r,mask)=>{
    if(r===k)lower=Math.max(lower,bag.filter((g,i)=>g.length&&!((mask>>i)&1)).length);
  });
  need(lower<=indicator&&indicator<=n-1);
  if(lower===indicator)return {universal:lower,lower,top:indicator};
  const high=present.flatMap((g,j)=>g.map(r=>r.concat(
    present.map((_,i)=>i===j?bit(w-1):0n))));
  const top=compress(high,w).chosen.length-k;
  need(top<=indicator&&lower<=top);
  if(top===lower)return {universal:top,top,lower};
  const tags=project(present.flat(),w);
  need(rank(tags)===k);
  let first=0;
  const groups=present.map(g=>{
    const old=first;
    first+=g.length;
    return tags.slice(old,first);
  });
  const classes=groups.flatMap((g,i)=>g.map(()=>i));
  for(let i=lower;i<top;i++)
    if(possible(groups,classes,n-i))return {universal:i,lower,top};
  return {universal:top,lower,top};
}
