'use strict';
// Run with Node.js. The finite controls below do not construct a Jacobian.
const counts = Object.create(null);
function check(group, condition) {
  if (!condition) throw new Error(group);
  counts[group] = (counts[group] || 0) + 1;
}
const mod = (x, p) => ((x % p) + p) % p;
function power(a, n, p) {
  let b = 1;
  for (; n; n = Math.floor(n / 2)) {
    if (n % 2) b = mod(b * a, p);
    a = mod(a * a, p);
  }
  return b;
}
const inv = (a, p) => power(a, p - 2, p);
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const mat = (n, f) => Array.from({length:n}, (_,i) =>
  Array.from({length:n}, (_,j) => f(i,j)));
const product = (A,B,p) => mat(A.length, (i,j) =>
  mod(A[i].reduce((z,x,k) => z+x*B[k][j],0),p));
function schedules() {
  for (const q of [3,5,7,11,13,17,19,23,29,31,37,41,43]) {
    const h=q-1, g=BigInt(q);
    for(let v=1; v<=7; ++v) for(let d=2; d<=v*h+q; ++d) {
      let sum=0n;
      for(let t=1;t<=v*h;++t)
        sum+=g**BigInt(Math.max(0,1+Math.floor((t-d)/h)));
      const b=Math.floor((d-1)/h),r=d-b*h;
      const exact=b<v ? BigInt(b*h)+(g-BigInt(r)+1n)*(g**BigInt(v-b)-1n) : BigInt(v*h);
      check('degree schedules',sum===exact);
    }
  }
}
function cyclotomic(q) {
  const size=q-1;
  const make=f=>Array.from({length:size},(_,i)=>f(i));
  const scalar=n=>make(i=>i?0n:BigInt(n));
  const add=(a,b)=>make(i=>a[i]+b[i]);
  const sub=(a,b)=>make(i=>a[i]-b[i]);
  function mul(a,b) {
    const c=Array(q).fill(0n);
    for(let i=0;i<size;i++) for(let j=0;j<size;j++)
      c[(i+j)%q]+=a[i]*b[j];
    return make(i=>c[i]-c[size]);
  }
  const lambda=make(i=>i===0?1n:i===1?-1n:0n);
  function divideLambda(a) {
    const total=a.reduce((s,x)=>s+x,0n);
    if(total%BigInt(q)) return null;
    const tail=total/BigInt(q);
    let sum=0n;
    return make(i=>{sum+=a[i]; return sum-BigInt(i+1)*tail;});
  }
  function residueAt(a, depth) {
    for(let i=0;i<depth;i++) {
      a=divideLambda(a);
      if(!a) return null;
    }
    return mod(Number(a.reduce((s,x)=>s+x,0n)%BigInt(q)),q);
  }
  const calc=(A,B)=>mat(2,(i,j)=>add(mul(A[i][0],B[0][j]),mul(A[i][1],B[1][j])));
  const I=mat(2,(i,j)=>scalar(Number(i===j)));
  for(const M of [[[0,1],[0,0]],[[1,1],[0,2]],[[0,-1],[1,1]]]) {
    let pi=scalar(1);
    for(let t=1;t<=4;t++) {
      pi=mul(pi,lambda);
      const G=mat(2,(i,j)=>add(I[i][j],mul(pi,scalar(M[i][j]))));
      let H=I, mq=mat(2,(i,j)=>Number(i===j));
      for(let n=0;n<q;n++){H=calc(H,G);mq=product(mq,M,q);}
      const target=t===1?q:t+q-1;
      for(let i=0;i<2;++i)for(let j=0;j<2;++j) {
        const actual=residueAt(sub(H[i][j],I[i][j]),target);
        const wanted=mod((t===1?mq[i][j]:0)-M[i][j],q);
        check('integral cyclotomic residues',actual===wanted);
      }
    }
  }
}
function affineTame() {
  for(const q of [3,5,7,11,13,17]) for(let g=1;g<q;g++) {
    let e=1;while(power(g,e,q)!==1)e++;
    for(let t=1;t<=2*(q-1);t++)for(let d=0;d<q;d++) {
      const b=power(g,t,q), action=x=>mod(b*x+d,q);
      let z=0;
      for(let j=0;j<e;j++)z=action(z);
      if(z!==0)continue;
      if(b===1)check('tame affine corrections',d===0);
      else {
        const z=mod(-inv(b-1,q)*d,q);
        check('tame affine corrections',action(z)===z);
      }
    }
  }
}
function packetChecks() {
  const n=15,q=3;
  const A=mat(n,(i,j)=>mod(j-i,n)===3?1:mod(j-i,n)===12?-1:0);
  const U=mat(n,(i,j)=>(mod(j-i,n)%3===0?2:0)-(i===j?9:0));
  check('unit packet',U.every(row=>row.reduce((s,x)=>s+x,0)===1));
  check('unit packet',U.every((r,i)=>U.reduce((s,row)=>s+row[i],0)===1));
  check('unit packet',product(U,A,q).flat().every(x=>x===0));
  const p=7,J=mat(p,()=>1),S=mat(p,(i,j)=> {
    const x=mod(i-j,p);return x===0?0:power(x,3,p)===1?1:-1;
  });
  check('dual packet',same(product(S,S,p),J));
  // Every I+bS+cJ remains invertible on V and its product with S
  // is S+bJ, which has a nonzero rectangular difference on V.
  for(let b=0;b<p;b++)for(let c=0;c<p;c++){
    const U=mat(p,(i,j)=>Number(i===j)+b*S[i][j]+c);
    const D=product(U,S,p);
    check('dual packet',D.some((r,i)=>r.some((x,j)=>mod(x-D[i][0]-D[0][j]+D[0][0],p)!==0)));
  }
  const regular=[];
  for(let a=0;a<81;a++) {
    const x=[0,1,2,3].map(i=>Math.floor(a/3**i)%3);
    regular.push(w=>{
      const P=mat(3,()=>0); P[0][0]=x[0];P[0][1]=x[1];P[1][0]=x[2];P[1][1]=x[3];
      for(let i=0;i<2;i++)P[i][2]=mod(w-P[i][0]-P[i][1],3);
      for(let j=0;j<3;j++)P[2][j]=mod(w-P[0][j]-P[1][j],3);
      return P;
    });
  }
  const tr=A=>mod(A.reduce((s,r,i)=>s+r[i],0),3);
  const transpose=A=>mat(3,(i,j)=>A[j][i]);
  function flatDiagonal(A){return A.every((r,i)=>r[i]===A[0][0]);}
  for(const pf of regular)for(const af of regular) {
    const P=pf(1),A=af(0),PA=product(P,transpose(A),3),PP=product(P,transpose(P),3);
    if(!flatDiagonal(PA)||!flatDiagonal(PP))continue;
    for(const c of [1,2])check('projected multiplier traces',
      mod(2*tr(PA)-c*(tr(PP)-2),3)!==0);
  }
}
function fromRoots(roots,p) {
  let v=[1];
  for(const x of roots) {
    const w=Array(v.length+1).fill(0);
    v.forEach((y,i)=>{w[i]=mod(w[i]-x*y,p);w[i+1]=mod(w[i+1]+y,p);});
    v=w;
  }
  return v;
}
function weightedMoments() {
  const p=1009, h=[];
  for(let j=0;j<15;j++){
    const roots=[];
    for(let t=0;t<1+j%4;t++)for(let a=0;a<1+(j+t)%3;a++)
      roots.push(10+((j*7+t*11)%23));
    h.push(roots);
  }
  for(let seed=0;seed<13;seed++)for(let i=0;i<15;i++){
    const mask=j=>Number((17*i+5*j*j+seed*(j+3))%13<6);
    const roots=h.flatMap((v,j)=>mask(j)?v:[]),deg=roots.length,sums=Array(deg+1).fill(0);
    for(let j=0;j<h.length;j++)for(const x of h[j]){
      let w=1;
      for(let k=1;k<=deg;k++){w=mod(w*x,p);sums[k]=mod(sums[k]+mask(j)*w,p);}
    }
    const coeff=[1];
    for(let n=1;n<=deg;n++){
      let v=0;
      for(let k=1;k<=n;k++)v=mod(v-coeff[n-k]*sums[k],p);
      coeff.push(mod(v*inv(n,p),p));
    }
    check('weighted log derivatives',same(coeff.reverse(),fromRoots(roots,p)));
  }
}
function gridResultants() {
  const p=211;
  const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a;};
  function rem(f,g) {
    f=f.slice();
    const inverse=inv(g[g.length-1],p);
    while(f.length>=g.length){
      const offset=f.length-g.length,c=mod(f[f.length-1]*inverse,p);
      g.forEach((v,i)=>{f[i+offset]=mod(f[i+offset]-c*v,p);});
      trim(f);
    }
    return f;
  }
  function res(f,g) {
    if(!g.length)return 0;
    const m=f.length-1,n=g.length-1;
    if(n===0)return power(g[0],m,p);
    const r=rem(f,g);if(!r.length)return 0;
    const sign=(m*n)%2?-1:1;
    return mod(sign*power(g[n],m-r.length+1,p)*res(g,r),p);
  }
  function det(A) {
    A=A.map(a=>a.slice());
    let d=1;
    for(let k=0;k<A.length;k++){
      let r=k;while(r<A.length&&!A[r][k])r++;
      if(r===A.length)return 0;
      if(r!==k){[A[r],A[k]]=[A[k],A[r]];d=-d;}
      d=mod(d*A[k][k],p);const z=inv(A[k][k],p);
      for(let i=k+1;i<A.length;i++){
        const c=mod(A[i][k]*z,p);
        for(let j=k;j<A.length;j++)A[i][j]=mod(A[i][j]-c*A[k][j],p);
      }
    }
    return d;
  }
  for(const q of [3,5,7]){
    const fibers=new Set();
    for(let x=0;x<12;x++)for(let c=0;c<=q*q;c++) {
      const fx=mod(x**3+3*x+1,p),f=Array(q+1).fill(0); f[q]=1;f[0]=mod(-fx,p);
      const h=Array.from({length:q},(_,j)=>{
        let y=0;
        for(let b=0;b<q;b++)y=mod(y*c+(x+j+b+1)*(j+2*b+1),p);
        return y;
      });
      const M=mat(q,(i,j)=>mod(h[mod(i-j,q)]*(i<j?fx:1),p));
      check('grid-free resultants',res(f,trim(h.slice()))===det(M));
      if(!fx)fibers.add('ramified');
      else fibers.add(power(fx,(p-1)/q,p)===1?'split':'nonsplit');
    }
    check('grid types',fibers.has('split')&&fibers.has('nonsplit'));
  }
}
schedules();
for(const q of [3,5,7,11])cyclotomic(q);
affineTame();
packetChecks();
weightedMoments();
gridResultants();
console.log(JSON.stringify(counts));
