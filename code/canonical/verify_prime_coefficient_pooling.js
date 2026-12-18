"use strict";

// Exact small-field reference. Run with Node.js. Polynomial coefficients
// are in ascending order; [] represents zero. Big instances need fast
// polynomial arithmetic, product trees and the trace algorithm in the note.
function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}

function field(p) {
  const mod = x => ((x % p) + p) % p;
  function trim(a) {
    while (a.length && a[a.length - 1] === 0) a.pop();
    return a;
  }
  function scale(a, k) { return trim(a.map(x => mod(x * k))); }
  function add(a, b) {
    const out = Array(Math.max(a.length, b.length)).fill(0);
    for (let i = 0; i < out.length; i++) out[i] = mod((a[i] || 0) + (b[i] || 0));
    return trim(out);
  }
  function sub(a, b) { return add(a, scale(b, -1)); }
  function mul(a, b) {
    if (!a.length || !b.length) return [];
    const out = Array(a.length + b.length - 1).fill(0);
    for (let i = 0; i < a.length; i++)
      for (let j = 0; j < b.length; j++) out[i+j] = mod(out[i+j] + a[i]*b[j]);
    return trim(out);
  }
  function inverse(k) {
    for (let x = 1; x < p; x++) if (mod(x * k) === 1) return x;
    throw new Error("Nonunit scalar");
  }
  function divrem(a, b) {
    requireTrue(b.length, "Division by zero");
    const q = [], r = a.slice(), lead = inverse(b[b.length-1]);
    while (r.length >= b.length) {
      const shift = r.length - b.length, c = mod(r[r.length-1] * lead);
      q[shift] = c;
      for (let i = 0; i < b.length; i++) r[i+shift] = mod(r[i+shift] - c*b[i]);
      trim(r);
    }
    return [Array.from(q, x => x || 0), r];
  }
  const rem = (a, h) => divrem(a, h)[1];
  function quo(a, b) {
    const [q, r] = divrem(a,b);
    requireTrue(!r.length, "Inexact division");
    return q;
  }
  function gcd(a, b) {
    while (b.length) [a, b] = [b, rem(a,b)];
    return a.length ? scale(a, inverse(a[a.length-1])) : [];
  }
  function invMod(a, h) {
    let r = h, s = a, u = [], v = [1];
    while (s.length) {
      const [q,t] = divrem(r,s);
      [r,s] = [s,t]; [u,v] = [v,sub(u,mul(q,v))];
    }
    requireTrue(r.length === 1, "Nonunit trace denominator");
    return rem(scale(u,inverse(r[0])), h);
  }
  function powMod(a, e, h) {
    let b = [1];
    while (e) {
      if (e % 2) b = rem(mul(b,a),h);
      a = rem(mul(a,a),h);
      e = Math.floor(e/2);
    }
    return b;
  }
  const der = a => trim(a.slice(1).map((x,i) => mod(x*(i+1))));
  function value(a,x) {
    let v = 0;
    for (let i = a.length-1; i >= 0; i--) v = mod(v*x+a[i]);
    return v;
  }
  // An independent small-fixture implementation of the algebra trace.
  function trace(a,h) {
    let total = 0;
    for (let i = 0; i < h.length-1; i++) {
      total = mod(total + (a[i] || 0));
      a = rem([0,...a], h);
    }
    return total;
  }
  return {p,mod,add,sub,mul,scale,quo,rem,gcd,invMod,powMod,der,value,trace,inverse};
}

function squarefree(f, k, mult, out) {
  if (f.length <= 1) return;
  let c = k.gcd(f,k.der(f)), w = k.quo(f,c);
  for (let i = 1; w.length > 1; i++) {
    const y = k.gcd(w,c), part = k.quo(w,y);
    if (part.length > 1) out.push([part,i*mult]);
    w = y; c = k.quo(c,y);
  }
  if (c.length > 1) {
    const root = [];
    for (let i = 0; i < c.length; i++) {
      if (i % k.p === 0) root.push(c[i]);
      else requireTrue(c[i] === 0, "Invalid residual p-th power");
    }
    squarefree(root,k,mult*k.p,out);
  }
}

function distinctDegree(f,k,mult,out) {
  let h = f, xp = [0,1];
  for (let d = 1; 2*d <= h.length-1; d++) {
    xp = k.powMod(xp,k.p,h);
    const part = k.gcd(h,k.sub(xp,[0,1]));
    if (part.length > 1) {
      out.push({h:part,d,mult});
      h = k.quo(h,part);
      if (h.length === 1) return;
      xp = k.rem(xp,h);
    }
  }
  if (h.length > 1) out.push({h,d:h.length-1,mult});
}

function orbitCoefficients(h,d,k) {
  let coeff = [[1]], root = k.rem([0,1],h);
  for (let j = 0; j < d; j++) {
    const next = Array.from({length:coeff.length+1}, () => []);
    for (let i = 0; i < coeff.length; i++) {
      next[i] = k.sub(next[i],k.rem(k.mul(root,coeff[i]),h));
      next[i+1] = k.add(next[i+1],coeff[i]);
    }
    coeff = next;
    root = k.powMod(root,k.p,h);
  }
  return coeff;
}

function weight(h,coeff,d,k) {
  const x = [0,1];
  let derivative = [];
  for (let i = d; i >= 1; i--)
    derivative = k.add(k.rem(k.mul(derivative,x),h), k.scale(coeff[i],i));
  return k.rem(k.mul(k.powMod(x,d-1,h),k.invMod(derivative,h)),h);
}

function valuePolynomial(c,b,h,theta,k) {
  const moments = [0], descending = [1];
  let current = theta;
  for (let j = 1; j <= b; j++) {
    current = k.rem(k.mul(current,c),h);
    moments.push(k.trace(current,h));
    let t = 0;
    for (let i = 1; i <= j; i++) t = k.mod(t+descending[j-i]*moments[i]);
    descending.push(k.mod(-t*k.inverse(j)));
  }
  const H = descending.reverse();
  return k.quo(H,k.gcd(H,k.der(H)));
}

function blockRoots(g,k,counters) {
  const p = k.p, deg = g.length-1, found = [];
  if (deg === 0) return found;
  if (deg === p) {
    requireTrue(g.every((v,i) => v === k.mod((i === p ? 1 : 0)-(i === 1 ? 1 : 0))), "Bad full pool");
    counters.fullPool++;
    return Array.from({length:p}, (_,i) => i);
  }
  const K = Math.ceil(Math.sqrt(p/deg));
  let R = [1];
  for (let j = 0; j < K; j++) {
    let shifted = [];
    for (let i = deg; i >= 0; i--) shifted = k.add(k.mul(shifted,[j,1]),[g[i]]);
    R = k.mul(R,shifted);
  }
  for (let a = 0; a < p; a += K) {
    if (k.value(R,a) !== 0) continue;
    const before = found.length;
    for (let x = a; x < Math.min(p,a+K); x++) if (!k.value(g,x)) found.push(x);
    if (a+K > p && found.length === before) counters.wrappedEmpty++;
  }
  requireTrue(found.length === deg, "Block search missed roots");
  return found;
}

function pooledFactor(input,p,counters) {
  const k = field(p), lc = input[input.length-1];
  requireTrue(lc > 0, "Expected nonzero polynomial");
  const f = k.scale(input,k.inverse(lc)), strata = [], components = [], output = [];
  squarefree(f,k,1,strata);
  for (const [part,mult] of strata) distinctDegree(part,k,mult,components);
  let union = [1], degreeSum = 0;
  for (const component of components) {
    const {h,d} = component, b = (h.length-1)/d;
    const coeff = orbitCoefficients(h,d,k);
    const theta = p > b ? weight(h,coeff,d,k) : null;
    if (p <= b) counters.enumerated++;
    else if (d % p === 0) counters.traceDegreeMultipleOfP++;
    component.slots = [];
    for (const c of coeff.slice(0,d)) {
      let H = null;
      if (p > b) {
        H = valuePolynomial(c,b,h,theta,k);
        degreeSum += H.length-1;
        const common = k.gcd(union,H);
        if (common.length > 1) counters.sharedLabels++;
        union = k.mul(union,k.quo(H,common));
      }
      component.slots.push([c,H]);
    }
  }
  requireTrue(degreeSum <= f.length-1, "Total coefficient-value degree exceeds input");
  const roots = blockRoots(union,k,counters);
  for (const {h,d,mult,slots} of components) {
    let parts = [h];
    for (const [c,H] of slots) {
      const values = H ? roots.filter(a => k.value(H,a) === 0)
                       : Array.from({length:p}, (_,i) => i);
      for (const val of values) {
        const refined = [];
        for (const current of parts) {
          const g = k.gcd(current,k.sub(c,[val]));
          if (g.length > 1 && g.length < current.length) refined.push(g,k.quo(current,g));
          else refined.push(current);
        }
        parts = refined;
      }
    }
    for (const g of parts) {
      requireTrue(g.length === d+1, "Incomplete equal-degree split");
      output.push([g,mult]);
    }
  }
  output.sort(sortFactor);
  return [lc,output];
}

function sortFactor(a,b) { return a[0].length-b[0].length || String(a[0]).localeCompare(String(b[0])); }

function monic(degree, code, p) {
  const f = [];
  for (let i = 0; i < degree; i++) {
    f.push(code % p); code = Math.floor(code/p);
  }
  f.push(1);
  return f;
}

// Oracle: divide by all monic candidates in increasing degree. It uses
// neither Frobenius orbits, derivative/trace labels nor any root finder.
function trialFactor(input,p) {
  const k = field(p), lc = input[input.length-1], out = [];
  let f = k.scale(input,k.inverse(lc));
  for (let d = 1; 2*d <= f.length-1; d++) {
    for (let code = 0; code < p**d && 2*d <= f.length-1; code++) {
      const g = monic(d,code,p);
      let m = 0;
      while (f.length >= g.length && !k.rem(f,g).length) { f = k.quo(f,g); m++; }
      if (m) out.push([g,m]);
    }
  }
  if (f.length > 1) out.push([f,1]);
  return [lc,out.sort(sortFactor)];
}

const counters = {inputs:0,enumerated:0,traceDegreeMultipleOfP:0,sharedLabels:0,wrappedEmpty:0,fullPool:0};
function check(f,p) {
  const expect = trialFactor(f,p), actual = pooledFactor(f,p,counters);
  requireTrue(JSON.stringify(actual) === JSON.stringify(expect),
    "Oracle mismatch at p="+p+", f="+f+": "+JSON.stringify([actual,expect]));
  let product = [actual[0]];
  const k = field(p);
  for (const [g,m] of actual[1]) for (let j=0; j<m; j++) product = k.mul(product,g);
  requireTrue(JSON.stringify(product) === JSON.stringify(f), "Reconstruction mismatch");
  counters.inputs++;
}

for (const [p,max] of [[2,8],[3,5],[5,3],[7,2]]) {
  for (let d = 0; d <= max; d++) for (let c = 0; c < p**d; c++) check(monic(d,c,p),p);
}
for (const [p,irreducibles] of [
  [2,[[1,1,0,1],[1,0,1,1]]],
  [3,[[1,2,0,1],[2,2,0,1]]],
  [5,[[1,4,0,0,0,1],[2,4,0,0,0,1]]],
  [17,[[0,1],[1,1]]]
]) {
  const k = field(p);
  const two = k.mul(irreducibles[0],irreducibles[1]);
  check(k.scale(two,p-1),p);
}
const pth = field(3);
let repeated = [1];
for (let i = 0; i < 6; i++) repeated = pth.mul(repeated,[1,0,1]);
for (let i = 0; i < 3; i++) repeated = pth.mul(repeated,[1,1]);
check(pth.scale(repeated,2),3);
for (const [name,n] of Object.entries(counters)) requireTrue(n > 0,"Uncovered branch "+name);
console.log("Prime-field coefficient pooling controls "+JSON.stringify(counters));
