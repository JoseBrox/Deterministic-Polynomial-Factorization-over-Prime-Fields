'use strict';
const assert=require('node:assert/strict');
const q=11,n=q-1;
function fixture(p,steps){
 const m=x=>((x%p)+p)%p;
 const zero=()=>Array(n).fill(0);
 const basis=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j)));
 const one=basis[0],x=basis[1];
 function mono(i){const j=((i%q)+q)%q;return j===q-1?Array(n).fill(p-1):basis[j];}
 const add=(a,b)=>a.map((v,i)=>m(v+b[i])),sc=(b,a)=>a.map(v=>m(v*b)),sub=(a,b)=>add(a,sc(-1,b));
 const dot=(a,b)=>m(a.reduce((s,v,i)=>s+v*b[i],0));
 const nz=a=>a.some(v=>v!==0);
 function times(a,b){let c=zero();for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(a[i]&&b[j])c=add(c,sc(m(a[i]*b[j]),mono(i+j)));return c;}
 function pw(a,t){let c=one;for(;t>0;t>>=1){if(t&1)c=times(c,a);a=times(a,a);}return c;}
 function pp(a,b){let c=1;for(;b>0;b>>=1){if(b&1)c=m(c*a);a=m(a*a);}return c;}
 const sig=(a,k)=>a.reduce((s,v,i)=>add(s,sc(v,mono(i*k))),zero());
 const units=Array.from({length:n},(_,i)=>i+1), vals=Array.from({length:p-1},(_,i)=>i+1);
 const inv=a=>vals.find(x=>m(a*x)===1);
 const results=[];
 let E=one;
 for(const {H,g,r} of steps){
  const z=vals.map(a=>pp(a,(p-1)/r)).find(a=>a!==1);assert(z&&pp(z,r)===1);
  const t=units.map(c=>times(E,H.reduce((s,h)=>add(s,mono(c*h)),zero()))).find(a=>nz(sub(sig(a,g),a))); assert(t);
  const idx=sub(sig(t,g),t).findIndex(a=>a!==0);
  const b=Math.ceil(Math.sqrt(r)),gB=Array(b).fill(g).reduce((s,a)=>s*a%q,1);
  const T=basis.map(e=>sig(e,gB)), babies=[t], rows=[basis[idx]];
  for(let i=1;i<b;i++){babies.push(sig(babies.at(-1),g));rows.push(T.map(c=>dot(rows.at(-1),c)));}
  const seq=rows.flatMap(row=>babies.map(v=>dot(row,v))).slice(0,r);
  const orbit=[t];for(let i=1;i<r;i++)orbit.push(sig(orbit.at(-1),g));
  assert.deepEqual(seq,orbit.map(v=>v[idx]));
  let freq=0;
  for(let a=1;a<r&&!freq;a++)if(m(seq.reduce((s,c,j)=>s+c*pp(z,(r-a*j%r)%r),0)))freq=a;
  assert(freq>0);
  let u=orbit.reduce((s,a,j)=>add(s,sc(pp(z,(r-freq*j%r)%r),a)),zero());
  assert.deepEqual(sig(u,g),sc(pp(z,freq),u));
  const exponent=Array.from({length:r-1},(_,i)=>i+1).find(a=>a*freq%r===1);
  u=pw(u,exponent);assert.deepEqual(sig(u,g),sc(z,u));
  const c0=pw(u,r),ec=E.findIndex(a=>a!==0),c=m(c0[ec]*inv(E[ec]));
  assert.deepEqual(c0,sc(c,E));
  const root=vals.find(a=>pp(a,r)===c);assert(root);
  const v=sc(inv(root),u);
  const next=Array.from({length:r},(_,j)=>j===0?E:pw(v,j)).reduce(add,zero());
  const e=sc(inv(r),next);
  assert.deepEqual(times(e,e),e);assert.deepEqual(times(E,e),e);
  assert(H.every(h=>!nz(sub(sig(e,h),e))));assert(nz(e));
  assert(!nz(sub(Array.from({length:r},(_,j)=>j).reduce((s,_,j)=>add(s,sig(e,Array(j).fill(g).reduce((c,d)=>c*d%q,1))),zero()),E)));
  E=e;
  results.push({step:r,frequency:freq});
 }
 function trim(a){a=a.slice();while(a.at(-1)===0)a.pop();return a;}
 function gcd(a,b){a=trim(a);b=trim(b);while(b.length){while(a.length>=b.length){
  const k=a.length-b.length,c=m(a.at(-1)*inv(b.at(-1)));
  for(let i=0;i<b.length;i++)a[i+k]=m(a[i+k]-c*b[i]);a=trim(a);
 }[a,b]=[b,a];}return a.map(x=>m(x*inv(a.at(-1))));}
 const f=gcd(Array(q).fill(1),sub(E,one));
 let order=1,t=p%q;while(t!==1){t=t*p%q;order++;}
 assert.equal(f.length-1,order);
 return {p,q,steps:results,factor:f,degree:order};
}
console.log(JSON.stringify([
 fixture(331,[{H:[1,10],g:2,r:5},{H:[1],g:10,r:2}]),
 fixture(31,[{H:[1,9,4,3,5],g:2,r:2}])
],null,2));
