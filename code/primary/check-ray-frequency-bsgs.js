'use strict';
const assert=require('node:assert/strict');
const fixtures=[[19,5],[17,3],[29,5],[13,7]];
for(const [p,r] of fixtures){
 const mod=x=>((x%p)+p)%p;
 const inv=x=>{for(let a=1;a<p;a++)if(mod(a*x)===1)return a;throw Error("inverse");};
 const unit=Array(r).fill(0);unit[0]=1;
 const X=Array(r).fill(0);X[1]=1;
 const basis=Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>Number(i===j)));
 function arith(f){
   const mul=(a,b)=>{const t=Array(2*r-1).fill(0);for(let i=0;i<r;i++)for(let j=0;j<r;j++)t[i+j]=mod(t[i+j]+a[i]*b[j]);
     for(let i=2*r-2;i>=r;i--)for(let j=0;j<r;j++)t[i-r+j]=mod(t[i-r+j]-t[i]*f[j]);return t.slice(0,r);};
   return {mul,pow:(x,n)=>{let a=unit;for(;n>0;n/=2n){if(n%2n)a=mul(a,x);x=mul(x,x);}return a;}};
 }
 let f,T;
 trial:for(let b=0;b<p;b++)for(let a=1;a<p;a++){
  const h=Array(r).fill(0);h[0]=a;h[1]=1;h[2]=b;
  const {pow}=arith(h), up=pow(X,BigInt(p));
  if(up.every((c,i)=>c===X[i]))continue;
  if(pow(X,BigInt(p)**BigInt(r)).every((c,i)=>c===X[i])){f=h;T=basis.map(e=>pow(e,BigInt(p)));break trial;}
 }
 assert(f,"irreducible prime-degree fixture");
 const {pow}=arith(f);
 const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0));
 const apply=x=>Array.from({length:r},(_,i)=>dot(x,T.map(col=>col[i])));
 const tr=y=>T.map(col=>dot(y,col));
 const nonsquare=Array.from({length:p-1},(_,i)=>i+1).find(x=>!Array.from({length:p},(_,i)=>mod(i*i)).includes(x));
 const km=(a,b)=>[mod(a[0]*b[0]+nonsquare*a[1]*b[1]),mod(a[0]*b[1]+a[1]*b[0])];
 const ka=(a,b)=>[mod(a[0]+b[0]),mod(a[1]+b[1])];
 const one=[1,0],zero=[0,0];
 const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 function kp(a,n){let x=one;for(;n>0;n>>=1){if(n&1)x=km(x,a);a=km(a,a);}return x;}
 let z;
 for(let a=0;a<p&&!z;a++)for(let b=0;b<p&&!z;b++)if(a||b){
   const u=kp([a,b],(p*p-1)/r);
   if(!eq(u,one)){assert(eq(kp(u,r),one));z=u;}
 }
 assert(z);
 let seed=X;
 if(p===13&&r===7){
   const coeff=ka(z,kp(z,r-1));assert.equal(coeff[1],0);
   seed=basis.map(u=>{const t=apply(u),t2=apply(t);return t2.map((a,i)=>mod(a-coeff[0]*t[i]+u[i]));})
     .find(v=>apply(v).some((a,i)=>a!==v[i]));
   assert(seed);
 }
 const tx=apply(seed);
 const h=tx.findIndex((a,i)=>a!==seed[i]);assert(h>=0);
 const lam=basis[h],k=Math.ceil(Math.sqrt(r));
 const vectors=[seed];for(let i=1;i<k;i++)vectors.push(apply(vectors[i-1]));
 const rows=[lam];for(let b=1;b<k;b++){let y=rows[b-1];for(let j=0;j<k;j++)y=tr(y);rows.push(y);}
 const seq=rows.flatMap(y=>vectors.map(v=>dot(y,v))).slice(0,r);
 assert.deepEqual(seq,Array.from({length:r},(_,i)=>pow(seed,BigInt(p)**BigInt(i))[h]));
 function evalAt(c){return seq.reduceRight((s,a)=>ka(km(s,c),[a,0]),zero);}
 const theta=Array.from({length:r-1},(_,i)=>i+1).find(t=>!eq(evalAt(kp(z,r-t)),zero));
 assert(theta);if(p===13)assert(theta!==1&&theta!==r-1);
 const coef=kp(z,r-theta);
 const kApply=a=>Array.from({length:r},(_,i)=>a.reduce((s,x,j)=>ka(s,km(x,[T[j][i],0])),zero));
 const sc=(c,a)=>a.map(x=>km(c,x));
 const add=(a,b)=>a.map((x,i)=>ka(x,b[i]));
 const applyN=(a,n)=>{for(let i=0;i<n;i++)a=kApply(a);return a;};
 function prefix(n){if(n===1)return seed.map(x=>[x,0]);if(n%2===0){const t=prefix(n/2);return add(t,sc(kp(coef,n/2),applyN(t,n/2)));}return add(prefix(n-1),sc(kp(coef,n-1),applyN(seed.map(x=>[x,0]),n-1)));}
 const E=prefix(r);
 assert(eq(E[h],evalAt(coef)));assert(!eq(E[h],zero));
 assert.deepEqual(kApply(E),sc(kp(z,theta),E));
 let direct=seed.map(()=>zero);
 for(let j=0;j<r;j++)direct=add(direct,sc(kp(coef,j),pow(seed,BigInt(p)**BigInt(j)).map(a=>[a,0])));
 assert.deepEqual(E,direct);
 console.log(JSON.stringify({p,r,irreducible:f,coordinate:h,frequency:theta,scalarValues:seq.length}));
}
