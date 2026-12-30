// Independent count. Propagate prefix multiplicities from the root to the
// terminals. A parent's index always exceeds either child's index.
import {createInterface} from 'node:readline';
import {Binary, compute} from '../../tools/verify_barrel.mjs';

function ensure(x) {
  if (!x) throw new Error('malformed count query');
}

function count(m, n, root) {
  const level = u => u <= 1 ? n : m.vars[u];
  const mass = new Map([[root, 1n << BigInt(level(root))]]);
  for (let i = root; i > 1; i--) {
    const a = mass.get(i);
    if (a === undefined) continue;
    for (const j of [m.low[i],m.high[i]]) {
      ensure(j < i && level(j) > level(i));
      const mult = 1n << BigInt(level(j) - level(i) - 1);
      mass.set(j, (mass.get(j) ?? 0n) + mult * a);
    }
    mass.delete(i);
  }
  const z = mass.get(0) ?? 0n, y = mass.get(1) ?? 0n;
  ensure(z + y === (1n << BigInt(n)));
  return y.toString();
}

function visit({left, right, order, split}, fixed) {
  const m = new Binary(), widths = left.widths;
  ensure(widths.length >= 1 && widths.length <= 12 &&
         widths.every(w => Number.isInteger(w) && w >= 1 && w <= 64));
  ensure(JSON.stringify(widths) === JSON.stringify(right.widths));
  ensure(order.length === widths.reduce((x,y) => x+y));
  const xs = widths.map(n => Array(n).fill(null));
  order.forEach(([a,b],i) => {
    ensure(Number.isInteger(a) && Number.isInteger(b) && xs[a][widths[a]-1-b] === null);
    xs[a][widths[a]-1-b] = i < split ? (fixed >> i)&1 : m.branch(i-split,0,1);
  });
  try {
    const [s,l,g] = compute(m,left,xs), [t,r,h] = compute(m,right,xs);
    ensure(s.length === t.length);
    const live = m.and(l,g), target = m.and(r,h);
    const lost = m.and(live,m.neg(target)), gain = m.and(target,m.neg(live));
    const shared = m.and(live,target);
    let different = 0;
    for (let i=0; i<s.length; i++)
      different = m.or(different,m.and(shared,m.xor(s[i],t[i])));
    const records = Object.entries({live,target,lost,gain,different});
    const counts = Object.fromEntries(records.map(([k,u]) => [k,count(m,order.length-split,u)]));
    return {status:'counted',counts,nodes:m.vars.length};
  } catch (e) {
    if (m.vars.length === 450000) return {status:'limit'};
    throw e;
  }
}

function measure(q) {
  ensure(Number.isInteger(q.split) && q.split >= 0 && q.split <= Math.min(6,q.order.length));
  const sums = {};
  let nodes = 0;
  for (let j = 0; j < 2**q.split; j++) {
    const row = visit(q,j);
    if (row.status !== 'counted') return row;
    for (const [k,v] of Object.entries(row.counts))
      sums[k] = (sums[k] ?? 0n) + BigInt(v);
    nodes = Math.max(nodes,row.nodes);
  }
  const counts = Object.fromEntries(Object.entries(sums).map(([k,v]) => [k,v.toString()]));
  return {status:'counted', counts, nodes};
}

for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
  console.log(JSON.stringify(measure(JSON.parse(line))));
}
