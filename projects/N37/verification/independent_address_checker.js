const B=128,par=n=>{let p=0;for(;n;n>>=1)p^=n&1;return p};
const L=(b,h)=>((b&1)&(h&1)&((h>>1)&1))^par((b>>1)&h);
let seed=32815;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
function discrepancy(w){let n=w.length,k=w.reduce((a,b)=>a+b,0),s=0,lo=0,hi=0;for(let a of w){s+=a*n-k;lo=Math.min(lo,s);hi=Math.max(hi,s)}return (hi-lo)/n}
let samples=0,maxInternal=0,maxEnd=0,maxSeam=0;
for(let r=2;r<=10;r++){
 let m=1<<r,p=2*m;
 function check(test){return Array.from({length:p},(_,b)=>+test(b))}
 function match(b,start,ys,fixed=null){if(!ys.length)return true;let e=fixed===null?ys[0]^L(b,start):fixed;for(let i=0;i<ys.length;i++)if((L(b,start+i)^e)!==ys[i])return false;return true}
 for(let z=0;z<500;z++){
   let l=1+rand(Math.min(70,m)),start=rand(m-l+1),b0=rand(p),eta=rand(2),ys=Array.from({length:l},(_,i)=>eta^L(b0,start+i));
   if(z%4===0)ys[rand(l)]^=1;
   let w=check(b=>match(b,start,ys));let ds=discrepancy(w);maxInternal=Math.max(maxInternal,ds);if(ds>48)throw Error("internal");samples++;
   let l2=rand(Math.min(m,40)+1),l3=rand(Math.min(m,40)+1),b1=rand(p),shift=rand(2),e1=rand(2),e2=rand(2);let a1=Array.from({length:l2},(_,i)=>e1^L(b1,m-l2+i)),a2=Array.from({length:l3},(_,i)=>e2^L((b1+shift)%p,i));
   for(let f1 of [null,e1])for(let f2 of [null,e2]){let w=check(b=>match(b,m-l2,a1,f1)&&match((b+shift)%p,0,a2,f2));let ds=discrepancy(w);maxSeam=Math.max(maxSeam,ds);if(ds>48)throw Error("seam");samples++}
   let w1=check(b=>match(b,0,a2,e2)),w2=check(b=>match(b,m-l2,a1,e1));maxEnd=Math.max(maxEnd,discrepancy(w1),discrepancy(w2));samples+=2;
 }
}
console.log(JSON.stringify({exactAddressTests:samples,maxInternal,maxEnd,maxSeam,seedFinal:seed},null,2));
