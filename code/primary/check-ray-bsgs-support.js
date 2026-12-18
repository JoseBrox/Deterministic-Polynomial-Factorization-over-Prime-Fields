const A=require("node:assert/strict");const p=19,r=5,R=10,m=x=>(x%p+p)%p;
const add=(a,b)=>[m(a[0]+b[0]),m(a[1]+b[1])],mul=(a,b)=>[m(a[0]*b[0]-a[1]*b[1]),m(a[0]*b[1]+a[1]*b[0])],z=[7,3],eq=(a,b)=>String(a)===String(b);
const zp=n=>{let a=[1,0];for(let j=0;j<(n%r+r)%r;j++)a=mul(a,z);return a;};A.deepEqual(zp(5),[1,0]);
let X;for(let a=1;a<p&&!X;a++)for(let b=1;b<p&&!X;b++)for(let c=1;c<p&&!X;c++)for(let d=1;d<p&&!X;d++){
 let v=Array.from({length:10},(_,i)=>m(2*mul(i<5?[a,b]:[c,d],zp((i<5?1:2)*(i%5)))[0]));if(new Set(v).size===10)X=v;}
A.equal(Boolean(X),true);
function inv(x){for(let i=1;i<p;i++)if(m(i*x)===1)return i;throw Error("zero");}
function poly(u,v){let a=Array(u.length+v.length-1).fill(0);u.forEach((x,i)=>v.forEach((y,j)=>a[i+j]=m(a[i+j]+x*y)));return a;}
const basis=X.map((x,i)=>{let a=[1],d=1;for(let j=0;j<R;j++)if(j!==i){a=poly(a,[m(-X[j]),1]);d=m(d*(x-X[j]));}return a.map(t=>m(t*inv(d)));});
const coeff=v=>Array.from({length:R},(_,j)=>m(v.reduce((a,t,i)=>a+t*basis[i][j],0)));
const T=(v,d=1)=>v.map((_,i)=>v[5*Math.floor(i/5)+(i%5+d)%5]);
const mats=(d)=>Array.from({length:R},(_,j)=>coeff(T(X.map(x=>m(x**j)),d)));
const [i0]=coeff(T(X)).map((a,i)=>[i,m(a-coeff(X)[i])]).find(x=>x[1]!==0);
const b=3,M=mats(b), babies=Array.from({length:b},(_,j)=>coeff(T(X,j)));
let rows=[Array.from({length:R},(_,i)=>Number(i===i0))];for(let i=1;i<b;i++)rows.push(M.map(c=>m(c.reduce((s,x,k)=>s+x*rows.at(-1)[k],0))));
const a=Array.from({length:r},(_,j)=>m(babies[j%b].reduce((s,x,k)=>s+x*rows[Math.floor(j/b)][k],0)));
A.deepEqual(a,Array.from({length:r},(_,j)=>coeff(T(X,j))[i0]));
const fr=v=>Array.from({length:r-1},(_,i)=>v.reduce((sum,w,j)=>add(sum,mul([w,0],zp(-(i+1)*j))),[0,0]));
let t=fr(a).findIndex(v=>!eq(v,[0,0]))+1;A.equal(t>0,true);
let u=X.map((_,i)=>Array.from({length:r},(_,j)=>T(X,j)[i]).reduce((s,v,j)=>add(s,mul([v,0],zp(-t*j))),[0,0]));
A.deepEqual(T(u),u.map(v=>mul(zp(t),v)));A.equal(u.filter(v=>!eq(v,[0,0])).length,5);
const patched=u.map((v,i)=>eq(v,[0,0])?u[(i+5)%10]:v);A.deepEqual(T(patched),patched.map(v=>mul(zp(t),v)));A.equal(patched.every(v=>!eq(v,[0,0])),true);
console.log({X,i0,a,t,oldSupport:5,newSupport:10});