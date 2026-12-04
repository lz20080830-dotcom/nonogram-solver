import{existsSync,mkdirSync,readdirSync,readFileSync,writeFileSync}from"node:fs";
import{join}from"node:path";const b_=Int32Array,b$=Uint8Array,b0=Float64Array,b1=Math.floor,b2=Math.max,b3=Math.min,b4=Math.log,b5=Math.exp,b6=Math.imul,b7=Math.log1p,b8=Number.parseInt;
const D=0;
const W=1;
const B=2;
const I=-1e30;
const a1=500000000;
function bj(bM){
const al=(bM||"").trim();
if(al===""||al==="0")return new b_(0);
const ag=[];
for(const M of al.split(/\s+/)){
const av=b8(M,10);
if(av>0)ag.push(av);
}
return b_.from(ag);
}
function bT(bY){
const ao=bY.split(/\r?\n/);
let e=0;
while(e<ao.length&&ao[e].trim()==="")e++;
const be=ao[e++].trim().split(/\s+/);
const Wd=b8(be[0],10);
const ah=b8(be[1],10);
const rowClues=new Array(ah);
for(let g=0;g<ah;g++)rowClues[g]=bj(ao[e++]||"");
const colClues=new Array(Wd);
for(let l=0;l<Wd;l++)colClues[l]=bj(ao[e++]||"");
return{W:Wd,H:ah,rowClues,colClues};
}
function aJ(Wd,ah,rowClues,colClues,grid){
for(let g=0;g<ah;g++){
const clue=rowClues[g];
let m=0,A=0;
const Z=g*Wd;
for(let l=0;l<Wd;l++){
const cell=grid[Z+l];
if(cell===B)A++;
else if(cell===W){
if(A>0){
if(m>=clue.length||clue[m]!==A)return false;
m++;A=0;
}
}else return false;
}
if(A>0){
if(m>=clue.length||clue[m]!==A)return false;
m++;
}
if(m!==clue.length)return false;
}
for(let l=0;l<Wd;l++){
const clue=colClues[l];
let m=0,A=0;
for(let g=0;g<ah;g++){
const cell=grid[g*Wd+l];
if(cell===B)A++;
else if(cell===W){
if(A>0){
if(m>=clue.length||clue[m]!==A)return false;
m++;A=0;
}
}else return false;
}
if(A>0){
if(m>=clue.length||clue[m]!==A)return false;
m++;
}
if(m!==clue.length)return false;
}
return true;
}
function aY(E,n){
if(E<=I*0.5)return n;
if(n<=I*0.5)return E;
return E>n?E+b7(b5(n-E)):n+b7(b5(E-n));
}
function bR(E,n){
let V=(b6(E^0x9e3779b9,0x85ebca6b)^b6(n^0xc2b2ae35,0x27d4eb2d))|0;
V^=V>>>15;
V=b6(V,0x2c1b3c6d);
V^=V>>>12;
return V>>>0;
}
class bB{
constructor(puzzle,workBudget){
this.W=puzzle.W;
this.H=puzzle.H;
this.N=this.W*this.H;
this.rowClues=puzzle.rowClues;
this.colClues=puzzle.colClues;
this.nLines=this.H+this.W;
this.workBudget=workBudget;
this.workUsed=0;
this.budgetHit=false;
this.clue=new Array(this.nLines);
this.len=new b_(this.nLines);
this.slack=new b_(this.nLines);
this.minEnd=new Array(this.nLines);
this.totBlack=new b_(this.nLines);
this.weight=new b_(this.nLines);
this.weight.fill(1);
const ac=b2(this.W,this.H);
let aA=1;
for(let e=0;e<this.nLines;e++){
const ab=e<this.H;
const C=ab?puzzle.rowClues[e]:puzzle.colClues[e-this.H];
const w=ab?this.W:this.H;
const z=C.length;
this.clue[e]=C;
this.len[e]=w;
const af=new b_(z+1);
let aL=0,bx=0;
for(let n=0;n<z;n++){
af[n]=aL;
aL+=C[n]+1;
bx+=C[n];
}
af[z]=aL;
this.minEnd[e]=af;
this.totBlack[e]=bx;
const F=w+1-aL;
this.slack[e]=F;
if(F>=0){
const bb=(z+1)*(F+1);
if(bb>aA)aA=bb;
}
}
this.st=new b$(ac+1);
this.prefW=new b_(ac+2);
this.canW=new b$(ac+1);
this.diffB=new b_(ac+2);
this.fwd=new b$(aA);
this.bwd=new b$(aA);
this.bpFwd=new b0(aA);
this.bpBwd=new b0(aA);
this.logW=new b0(ac+2);
this.logB=new b0(ac+2);
this.prefLogB=new b0(ac+2);
this.prefForcedW=new b_(ac+2);
this.pWhite=new b0(ac+1);
this.pIn=new b0(ac);
this.pOut=new b0(ac);
this.msgR=new b0(this.N);
this.msgC=new b0(this.N);
this.cand=new b$(this.N);
this.inQ=new b$(this.nLines);
this.queue=new b_(this.nLines+4);
this.qHead=0;
this.qTail=0;
this.best=new b$(this.N);
this.best.fill(D);
this.bestDecided=-1;
this.solved=null;
this.gB=new b$(this.N);
this.gW=new b$(this.N);
this.mB=new b_(this.nLines*2);
this.mW=new b_(this.nLines*2);
this.candCell=new b_(this.N);
this.candScore=new b_(this.N);
this.rowScore=new b_(this.H);
this.colScore=new b_(this.W);
this.conflicts=0;
this.restartLimit=0;
this.restarted=false;
}
enqueue(q){
if(this.inQ[q])return;
this.inQ[q]=1;
this.queue[this.qTail]=q;
this.qTail=(this.qTail+1)%this.queue.length;
}
dequeue(){
const q=this.queue[this.qHead];
this.inQ[q]=0;
this.qHead=(this.qHead+1)%this.queue.length;
return q;
}
clearQueue(){
let e=this.qHead;
while(e!==this.qTail){
this.inQ[this.queue[e]]=0;
e=(e+1)%this.queue.length;
}
this.qHead=this.qTail=0;
}
lineCost(q,aq){
const ap=aq[q];
if(ap===0)return-1000000;
return ap*4+this.slack[q]*2+this.clue[q].length;
}
solveLine(q,grid,f){
const H=this.H,Wd=this.W,G=this.nLines;
const ab=q<H;
const w=ab?Wd:H;
const C=this.clue[q];
const z=C.length;
const F=this.slack[q];
if(F<0)return-1;
const aq=f[q];
const aO=f[G+q];
const X=this.totBlack[q];
if(aO>X||aO+aq<X)return-1;
const st=this.st;
if(ab){
const Z=q*Wd;
for(let e=0;e<w;e++)st[e]=grid[Z+e];
}else{
const l=q-H;
for(let e=0;e<w;e++)st[e]=grid[e*Wd+l];
}
if(z===0||aO===X){
this.workUsed+=w;
let R=0;
for(let e=0;e<w;e++){
if(st[e]===D){st[e]=W;R++}
else if(z===0&&st[e]===B)return-1;
}
if(z>0){
let n=0,A=0;
for(let e=0;e<w;e++){
if(st[e]===B)A++;
else if(A>0){
if(n>=z||C[n]!==A)return-1;
n++;A=0;
}
}
if(A>0){
if(n>=z||C[n]!==A)return-1;
n++;
}
if(n!==z)return-1;
}
if(R>0&&!this.commitLine(q,ab,w,st,grid,f))return-1;
return R;
}
if(aO+aq===X){
this.workUsed+=w;
let R=0;
for(let e=0;e<w;e++){
if(st[e]===D){st[e]=B;R++}
}
let n=0,A=0;
for(let e=0;e<w;e++){
if(st[e]===B)A++;
else if(A>0){
if(n>=z||C[n]!==A)return-1;
n++;A=0;
}
}
if(A>0){
if(n>=z||C[n]!==A)return-1;
n++;
}
if(n!==z)return-1;
if(R>0&&!this.commitLine(q,ab,w,st,grid,f))return-1;
return R;
}
if(F===0){
this.workUsed+=w;
let ak=0,R=0;
for(let n=0;n<z;n++){
const len=C[n];
for(let al=0;al<len;al++,ak++){
if(st[ak]===W)return-1;
if(st[ak]===D){st[ak]=B;R++}
}
if(ak<w){
if(st[ak]===B)return-1;
if(st[ak]===D){st[ak]=W;R++}
ak++;
}
}
if(R>0&&!this.commitLine(q,ab,w,st,grid,f))return-1;
return R;
}
st[w]=W;
const prefW=this.prefW;
prefW[0]=0;
for(let e=0;e<=w;e++)prefW[e+1]=prefW[e]+(st[e]===W?1:0);
const T=F+1;
const ay=(z+1)*T;
this.workUsed+=ay;
const af=this.minEnd[q];
const fwd=this.fwd;
fwd[0]=1;
for(let h=1;h<=F;h++)fwd[h]=(fwd[h-1]&&st[h-1]!==B)?1:0;
for(let m=1;m<=z;m++){
const len=C[m-1];
const ai=af[m];
const O=m*T;
const ae=O-T;
let bk=0;
for(let h=0;h<=F;h++){
const J=ai+h;
let aS=0;
if(st[J-1]!==B){
if(bk)aS=1;
else if(fwd[ae+h]){
const M=J-1-len;
if(prefW[M+len]===prefW[M])aS=1;
}
}
fwd[O+h]=aS;
bk=aS;
}
}
if(!fwd[z*T+F])return-1;
const bwd=this.bwd;
bwd.fill(0,0,ay);
bwd[z*T+F]=1;
const canW=this.canW;
const diffB=this.diffB;
canW.fill(0,0,w+1);
diffB.fill(0,0,w+1);
for(let m=z;m>=0;m--){
const O=m*T;
const ai=af[m];
const len=m>0?C[m-1]:0;
const ae=O-T;
for(let h=F;h>=0;h--){
if(!bwd[O+h])continue;
const J=ai+h;
if(J===0)continue;
const P=J-1;
if(st[P]===B)continue;
if(h>0&&fwd[O+h-1]){
bwd[O+h-1]=1;
canW[P]=1;
}
if(m>0&&fwd[ae+h]){
const M=P-len;
if(prefW[M+len]===prefW[M]){
bwd[ae+h]=1;
canW[P]=1;
diffB[M]++;
diffB[P]--;
}
}
}
}
let R=0,bp=0;
for(let e=0;e<w;e++){
bp+=diffB[e];
const bz=canW[e]!==0,a2=bp>0;
let aG;
if(bz&&a2)aG=D;
else if(bz)aG=W;
else if(a2)aG=B;
else return-1;
if(aG!==st[e]){st[e]=aG;R++}
}
if(R>0&&!this.commitLine(q,ab,w,st,grid,f))return-1;
return R;
}
commitLine(q,ab,w,st,grid,f){
const H=this.H,W=this.W,G=this.nLines;
const X=this.totBlack;
if(ab){
const g=q;
const Z=g*W;
for(let l=0;l<w;l++){
const idx=Z+l;
const at=st[l];
if(grid[idx]!==at){
grid[idx]=at;
f[g]--;
const an=H+l;
f[an]--;
if(at===B){
f[G+g]++;
f[G+an]++;
}
if(f[G+an]>X[an]||f[G+an]+f[an]<X[an])return false;
this.enqueue(an);
}
}
}else{
const l=q-H;
for(let g=0;g<w;g++){
const idx=g*W+l;
const at=st[g];
if(grid[idx]!==at){
grid[idx]=at;
f[g]--;
f[q]--;
if(at===B){
f[G+g]++;
f[G+q]++;
}
if(f[G+g]>X[g]||f[G+g]+f[g]<X[g])return false;
this.enqueue(g);
}
}
}
return true;
}
propagate(grid,f){
let a0=0;
while(this.qHead!==this.qTail){
if(this.workUsed>=this.workBudget){
this.budgetHit=true;
this.clearQueue();
return a0;
}
const q=this.dequeue();
const Y=this.solveLine(q,grid,f);
if(Y<0){
this.weight[q]++;
this.clearQueue();
return-1;
}
a0+=Y;
}
return a0;
}
setCell(cell,val,grid,f){
const W=this.W,H=this.H,G=this.nLines;
const g=(cell/W)|0;
const l=cell-g*W;
const C=H+l;
grid[cell]=val;
f[g]--;
f[C]--;
if(val===B){
f[G+g]++;
f[G+C]++;
}
const X=this.totBlack;
if(f[G+g]>X[g]||f[G+g]+f[g]<X[g]||
f[G+C]>X[C]||f[G+C]+f[C]<X[C])return-1;
this.enqueue(g);
this.enqueue(C);
const Y=this.propagate(grid,f);
return Y<0?-1:Y+1;
}
unknowns(f){
let al=0;
for(let g=0;g<this.H;g++)al+=f[g];
return al;
}
recordBest(grid,f){
const a8=this.N-this.unknowns(f);
if(a8>this.bestDecided){
this.bestDecided=a8;
this.best.set(grid);
}
}
lineMarginals(q,pIn,ag){
const w=this.len[q];
const C=this.clue[q];
const z=C.length;
const F=this.slack[q];
const st=this.st;
if(z===0){
this.workUsed+=w*2;
for(let e=0;e<w;e++){
if(st[e]===B)return false;
ag[e]=0;
}
return true;
}
const logW=this.logW,logB=this.logB;
const prefLogB=this.prefLogB,au=this.prefForcedW;
for(let e=0;e<w;e++){
const h=st[e];
if(h===W){logW[e]=0;logB[e]=I}
else if(h===B){logW[e]=I;logB[e]=0}
else{
let M=pIn[e];
if(M<1e-6)M=1e-6;
if(M>1-1e-6)M=1-1e-6;
logB[e]=b4(M);
logW[e]=b4(1-M);
}
}
logW[w]=0;
logB[w]=I;
prefLogB[0]=0;
au[0]=0;
for(let e=0;e<=w;e++){
prefLogB[e+1]=prefLogB[e]+(logB[e]<=I*0.5?0:logB[e]);
au[e+1]=au[e]+(st[e]===W?1:0);
}
const T=F+1;
const ay=(z+1)*T;
this.workUsed+=ay*6;
const af=this.minEnd[q];
const fwd=this.bpFwd,bwd=this.bpBwd;
fwd.fill(I,0,ay);
bwd.fill(I,0,ay);
fwd[0]=0;
for(let h=1;h<=F;h++){
if(fwd[h-1]>I*0.5&&logW[h-1]>I*0.5)fwd[h]=fwd[h-1]+logW[h-1];
}
for(let m=1;m<=z;m++){
const len=C[m-1];
const ai=af[m];
const O=m*T,ae=O-T;
for(let h=0;h<=F;h++){
const J=ai+h;
const P=J-1;
if(logW[P]<=I*0.5)continue;
let av=I;
if(h>0&&fwd[O+h-1]>I*0.5)av=fwd[O+h-1]+logW[P];
if(fwd[ae+h]>I*0.5){
const M=P-len;
if(au[P]===au[M]){
av=aY(av,fwd[ae+h]+(prefLogB[P]-prefLogB[M])+logW[P]);
}
}
fwd[O+h]=av;
}
}
const bg=fwd[z*T+F];
if(bg<=I*0.5)return false;
bwd[z*T+F]=0;
for(let m=z;m>=0;m--){
const O=m*T;
const ai=af[m];
const len=m>0?C[m-1]:0;
const ae=O-T;
for(let h=F;h>=0;h--){
const ax=bwd[O+h];
if(ax<=I*0.5)continue;
const J=ai+h;
if(J===0)continue;
const P=J-1;
if(logW[P]<=I*0.5)continue;
if(h>0&&fwd[O+h-1]>I*0.5){
bwd[O+h-1]=aY(bwd[O+h-1],ax+logW[P]);
}
if(m>0&&fwd[ae+h]>I*0.5){
const M=P-len;
if(au[P]===au[M]){
bwd[ae+h]=aY(bwd[ae+h],ax+(prefLogB[P]-prefLogB[M])+logW[P]);
}
}
}
}
const pWhite=this.pWhite;
pWhite.fill(0,0,w+1);
for(let m=0;m<=z;m++){
const O=m*T;
const ai=af[m];
for(let h=0;h<=F;h++){
const J=ai+h;
if(J===0||J>w)continue;
const bd=fwd[O+h],ax=bwd[O+h];
if(bd>I*0.5&&ax>I*0.5)pWhite[J-1]+=b5(bd+ax-bg);
}
}
for(let e=0;e<w;e++){
let aH=pWhite[e];
if(aH<0)aH=0;
if(aH>1)aH=1;
ag[e]=1-aH;
}
return true;
}
bpSweep(grid,f,damp,colFirst,aj){
const Wd=this.W,H=this.H;
const msgR=this.msgR,msgC=this.msgC;
const st=this.st,pIn=this.pIn,ag=this.pOut;
const ba=()=>{
for(let g=0;g<H;g++){
if(f[g]===0)continue;
if(this.workUsed>=aj||this.workUsed>=this.workBudget)return"budget";
const Z=g*Wd;
for(let l=0;l<Wd;l++){
const idx=Z+l;
const h=grid[idx];
st[l]=h;
pIn[l]=h===D?msgC[idx]:h===B?1:0;
}
if(!this.lineMarginals(g,pIn,ag))return"contradiction";
for(let l=0;l<Wd;l++){
const idx=Z+l;
if(grid[idx]!==D)continue;
let post=ag[l];
if(post<1e-6)post=1e-6;
if(post>1-1e-6)post=1-1e-6;
let inc=pIn[l];
if(inc<1e-6)inc=1e-6;
if(inc>1-1e-6)inc=1-1e-6;
const ad=post*(1-inc);
const den=ad+(1-post)*inc;
const ext=den>0?ad/den:0.5;
msgR[idx]=damp*msgR[idx]+(1-damp)*ext;
}
}
return"ok";
};
const a9=()=>{
for(let l=0;l<Wd;l++){
if(f[H+l]===0)continue;
if(this.workUsed>=aj||this.workUsed>=this.workBudget)return"budget";
for(let g=0;g<H;g++){
const idx=g*Wd+l;
const h=grid[idx];
st[g]=h;
pIn[g]=h===D?msgR[idx]:h===B?1:0;
}
if(!this.lineMarginals(H+l,pIn,ag))return"contradiction";
for(let g=0;g<H;g++){
const idx=g*Wd+l;
if(grid[idx]!==D)continue;
let post=ag[g];
if(post<1e-6)post=1e-6;
if(post>1-1e-6)post=1-1e-6;
let inc=pIn[g];
if(inc<1e-6)inc=1e-6;
if(inc>1-1e-6)inc=1-1e-6;
const ad=post*(1-inc);
const den=ad+(1-post)*inc;
const ext=den>0?ad/den:0.5;
msgC[idx]=damp*msgC[idx]+(1-damp)*ext;
}
}
return"ok";
};
const bq=colFirst?a9():ba();
if(bq!=="ok")return bq;
const br=colFirst?ba():a9();
if(br!=="ok")return br;
for(let e=0;e<this.N;e++){
if(grid[e]!==D)this.cand[e]=grid[e];
else{
const E=msgR[e],n=msgC[e];
const ad=E*n;
const den=ad+(1-E)*(1-n);
this.cand[e]=(den>0?ad/den:0.5)>=0.5?B:W;
}
}
if(aJ(Wd,H,this.rowClues,this.colClues,this.cand)){
this.solved=this.cand.slice();
return"solved";
}
return"ok";
}
belief(e){
const E=this.msgR[e],n=this.msgC[e];
const ad=E*n;
const den=ad+(1-E)*(1-n);
return den>0?ad/den:0.5;
}
tryFreeze(aC,aD,bZ,bG){
const grid=aC.slice();
const f=aD.slice();
const $=[];
for(let e=0;e<this.N;e++){
if(grid[e]!==D)continue;
const conf=Math.abs(this.belief(e)-0.5);
if(conf>=bZ)$.push({idx:e,conf,val:this.belief(e)>=0.5?B:W});
}
if($.length===0)return false;
$.sort((V,aK)=>aK.conf-V.conf||V.idx-aK.idx);
for(let e=0;e<$.length;e++){
const{idx,val}=$[e];
if(grid[idx]!==D)continue;
const aW=grid.slice();
const aZ=f.slice();
const Y=this.setCell(idx,val,grid,f);
if(this.budgetHit)return false;
if(Y<0){
grid.set(aW);
f.set(aZ);
break;
}
}
const aB=this.unknowns(f);
this.recordBest(grid,f);
if(aB===0){
if(aJ(this.W,this.H,this.rowClues,this.colClues,grid)){
this.solved=grid.slice();
return true;
}
return false;
}
if(aB<=bG){
this.conflicts=0;
this.restarted=false;
this.restartLimit=450;
if(this.dfs(grid.slice(),f.slice(),0,0)&&this.solved)return true;
}
return false;
}
tryDecimate(aC,aD,am,aj){
const grid=aC.slice();
const f=aD.slice();
this.msgR.fill(0.5);
this.msgC.fill(0.5);
for(let aI=0;aI<15;aI++){
if(this.workUsed>=aj||this.workUsed>=this.workBudget)return false;
let aB=this.unknowns(f);
if(aB===0){
if(aJ(this.W,this.H,this.rowClues,this.colClues,grid)){
this.solved=grid.slice();
return true;
}
return false;
}
const bK=aI===0?am.initIters:am.stepIters;
let st="ok";
for(let o=0;o<bK;o++){
st=this.bpSweep(grid,f,am.damp,am.colFirst,aj);
if(st!=="ok")break;
}
if(st==="solved")return true;
if(st==="contradiction"||st==="budget")return false;
if(aI===0){
if(this.tryFreeze(grid,f,0.4999,420))return true;
if(this.budgetHit||this.workUsed>=aj)return false;
}
aB=this.unknowns(f);
if(aB<=am.endgameThresh){
this.conflicts=0;
this.restarted=false;
this.restartLimit=450;
if(this.dfs(grid.slice(),f.slice(),0,0)&&this.solved)return true;
return false;
}
const $=[];
let bu=0;
for(let e=0;e<this.N;e++){
if(grid[e]!==D)continue;
const a3=this.belief(e);
const conf=Math.abs(a3-0.5);
if(conf>=0.49)bu++;
$.push({idx:e,conf,val:a3>=0.5?B:W});
}
if(aI===0&&bu*50<$.length)return false;
$.sort((V,aK)=>aK.conf-V.conf||V.idx-aK.idx);
const bX=b2(1,b3(am.maxBatch,b1($.length*am.batchFrac)));
let aV=0;
for(let e=0;e<$.length&&aV<bX;e++){
const{idx,val,conf}=$[e];
if(grid[idx]!==D)continue;
if(aV>0&&conf<am.minConf)break;
const aW=grid.slice();
const aZ=f.slice();
const Y=this.setCell(idx,val,grid,f);
if(this.budgetHit)return false;
if(Y<0){
grid.set(aW);
f.set(aZ);
const bS=val===B?W:B;
if(this.setCell(idx,bS,grid,f)<0)return false;
if(this.budgetHit)return false;
}
aV++;
this.recordBest(grid,f);
if(this.unknowns(f)===0){
if(aJ(this.W,this.H,this.rowClues,this.colClues,grid)){
this.solved=grid.slice();
return true;
}
return false;
}
}
}
return false;
}
selectCandidates(grid,f,aR,Q,S){
const H=this.H,W=this.W;
const bh=this.weight,F=this.slack;
const ar=this.candCell,aE=this.candScore;
const bo=this.rowScore,a7=this.colScore;
for(let g=0;g<H;g++){
const ap=f[g];
bo[g]=ap===0?0:((1200/(ap+2))|0)+((400/(F[g]+2))|0)+bh[g]*12;
}
for(let l=0;l<W;l++){
const ap=f[H+l];
a7[l]=ap===0?0:((1200/(ap+2))|0)+((400/(F[H+l]+2))|0)+bh[H+l]*12;
}
const bL=Q>=2&&S<=2;
let count=0;
for(let g=0;g<H;g++){
if(f[g]===0)continue;
const Z=g*W;
for(let l=0;l<W;l++){
const idx=Z+l;
if(grid[idx]!==D)continue;
let aa=bo[g]+a7[l];
if(g===0||g===H-1)aa+=40;
else{
if(grid[idx-W]!==D)aa+=grid[idx-W]===B?90:45;
if(grid[idx+W]!==D)aa+=grid[idx+W]===B?90:45;
}
if(l===0||l===W-1)aa+=40;
else{
if(grid[idx-1]!==D)aa+=grid[idx-1]===B?90:45;
if(grid[idx+1]!==D)aa+=grid[idx+1]===B?90:45;
}
if(bL)aa+=bR(Q*29+S,idx)&127;
ar[count]=idx;
aE[count]=aa;
count++;
}
}
const m=count<aR?count:aR;
for(let e=0;e<m;e++){
let best=e,aN=aE[e],aw=ar[e];
for(let J=e+1;J<count;J++){
const aa=aE[J];
if(aa>aN||(aa===aN&&ar[J]<aw)){
best=J;aN=aa;aw=ar[J];
}
}
if(best!==e){
ar[best]=ar[e];aE[best]=aE[e];
ar[e]=aw;aE[e]=aN;
}
}
return m;
}
probe(grid,f,S,Q){
const N=this.N,H=this.H,Wd=this.W,G=this.nLines;
const aR=S===0?28:S<=3?14:S<=8?8:5;
const bQ=S===0?12:3;
const gB=this.gB,gW=this.gW,mB=this.mB,mW=this.mW;
for(let bm=0;bm<bQ;bm++){
if(this.workUsed>=this.workBudget){this.budgetHit=true;return{status:"budget"}}
if(this.unknowns(f)===0)return{status:"solved"};
const m=this.selectCandidates(grid,f,aR,Q,S);
if(m===0)return{status:"solved"};
let aw=this.candCell[0];
let a4=-1,aM=B,a5=W;
let g1=null,m1=null,g2=null,m2=null;
let aQ=false;
for(let e=0;e<m;e++){
if(this.workUsed>=this.workBudget){this.budgetHit=true;return{status:"budget"}}
const cell=this.candCell[e];
if(grid[cell]!==D)continue;
gB.set(grid);mB.set(f);
const gainB=this.setCell(cell,B,gB,mB);
if(this.budgetHit)return{status:"budget"};
if(gainB<0){
if(this.setCell(cell,W,grid,f)<0)return{status:"contradiction"};
aQ=true;
if(this.unknowns(f)===0)return{status:"solved"};
continue;
}
if(this.unknowns(mB)===0){grid.set(gB);f.set(mB);return{status:"solved"}}
gW.set(grid);mW.set(f);
const az=this.setCell(cell,W,gW,mW);
if(this.budgetHit)return{status:"budget"};
if(az<0){
grid.set(gB);f.set(mB);
aQ=true;
continue;
}
if(this.unknowns(mW)===0){grid.set(gW);f.set(mW);return{status:"solved"}}
let bf=0;
for(let idx=0;idx<N;idx++){
if(grid[idx]===D){
const a_=gB[idx]===gW[idx]?gB[idx]:D;
if(a_!==D){
grid[idx]=a_;
const g=(idx/Wd)|0,l=idx-g*Wd;
f[g]--;f[H+l]--;
if(a_===B){f[G+g]++;f[G+H+l]++}
this.enqueue(g);
this.enqueue(H+l);
bf++;
}
}
}
if(bf>0){
if(this.propagate(grid,f)<0)return{status:"contradiction"};
aQ=true;
if(this.unknowns(f)===0)return{status:"solved"};
continue;
}
const bi=gainB<az?gainB:az;
const bP=gainB>az?gainB:az;
const bt=(bi+1)*(bP+2)+bi*4;
if(bt>a4){
a4=bt;
aw=cell;
const bV=gainB>=az;
const bH=S===0&&(Q&1)===1;
aM=bV!==bH?B:W;
a5=aM===B?W:B;
if(!g1){
g1=new b$(N);m1=new b_(G*2);
g2=new b$(N);m2=new b_(G*2);
}
if(aM===B){
g1.set(gB);m1.set(mB);g2.set(gW);m2.set(mW);
}else{
g1.set(gW);m1.set(mW);g2.set(gB);m2.set(mB);
}
}
}
if(!aQ){
return{status:"branch",cell:aw,first:aM,second:a5,g1,m1,g2,m2};
}
}
const m=this.selectCandidates(grid,f,1,Q,S);
if(m===0)return{status:"solved"};
const cell=this.candCell[0];
const first=(Q&1)===0?B:W;
return{status:"branch",cell,first,second:first===B?W:B};
}
dfs(grid,f,S,Q){
if(this.budgetHit||this.workUsed>=this.workBudget){this.budgetHit=true;return false}
if(this.conflicts>=this.restartLimit){this.restarted=true;return false}
if(this.unknowns(f)===0){this.solved=grid.slice();return true}
this.recordBest(grid,f);
const _=this.probe(grid,f,S,Q);
if(_.status==="solved"){this.solved=grid.slice();return true}
if(_.status==="contradiction"){this.conflicts++;return false}
if(_.status==="budget")return false;
if(_.g1){
if(this.dfs(_.g1,_.m1,S+1,Q))return true;
if(this.budgetHit||this.restarted)return false;
return this.dfs(_.g2,_.m2,S+1,Q);
}
const g1=grid.slice();
const m1=f.slice();
if(this.setCell(_.cell,_.first,g1,m1)>=0){
if(this.unknowns(m1)===0){this.solved=g1;return true}
if(this.dfs(g1,m1,S+1,Q))return true;
if(this.budgetHit||this.restarted)return false;
}else{
this.conflicts++;
if(this.conflicts>=this.restartLimit){this.restarted=true;return false}
}
if(this.setCell(_.cell,_.second,grid,f)>=0){
if(this.unknowns(f)===0){this.solved=grid.slice();return true}
return this.dfs(grid,f,S+1,Q);
}
this.conflicts++;
return false;
}
phase1(){
const grid=new b$(this.N);
grid.fill(D);
const f=new b_(this.nLines*2);
for(let g=0;g<this.H;g++)f[g]=this.W;
for(let l=0;l<this.W;l++)f[this.H+l]=this.H;
for(let e=0;e<this.nLines;e++)this.enqueue(e);
if(this.propagate(grid,f)<0){
this.phase1Grid=grid;
this.phase1Meta=f;
return-1;
}
this.recordBest(grid,f);
this.phase1Grid=grid;
this.phase1Meta=f;
return this.unknowns(f);
}
solve(){
const grid=this.phase1Grid;
const f=this.phase1Meta;
const initUnk=this.unknowns(f);
if(initUnk===0)return{solved:true,grid,workUsed:this.workUsed};
const aC=grid.slice();
const aD=f.slice();
if(initUnk>120){
const aj=b1(this.workBudget*0.65);
const bs=[
{initIters:55,stepIters:12,damp:0.50,colFirst:false,maxBatch:24,batchFrac:0.04,minConf:0.48,endgameThresh:360},
{initIters:75,stepIters:16,damp:0.65,colFirst:true,maxBatch:10,batchFrac:0.02,minConf:0.495,endgameThresh:380},
{initIters:65,stepIters:14,damp:0.40,colFirst:true,maxBatch:6,batchFrac:0.015,minConf:0.495,endgameThresh:400},
{initIters:90,stepIters:18,damp:0.72,colFirst:false,maxBatch:4,batchFrac:0.01,minConf:0.498,endgameThresh:420},
];
for(let h=0;h<bs.length;h++){
if(this.workUsed>=aj||this.workUsed>=this.workBudget)break;
this.budgetHit=false;
if(this.tryDecimate(aC,aD,bs[h],aj)&&this.solved){
return{solved:true,grid:this.solved,workUsed:this.workUsed};
}
}
this.budgetHit=false;
}
const bN=(e)=>{
let size=1,seq=0;
while(size<e+1){seq++;size=2*size+1}
while(size-1!==e){size=(size-1)>>1;seq--;e%=size}
return 1<<seq;
};
let Q=0;
while(!this.budgetHit&&this.workUsed<this.workBudget){
this.conflicts=0;
this.restarted=false;
this.restartLimit=28*bN(Q+1);
const bE=aC.slice();
const bF=aD.slice();
if(this.dfs(bE,bF,0,Q)&&this.solved){
return{solved:true,grid:this.solved,workUsed:this.workUsed};
}
if(!this.restarted&&!this.budgetHit)break;
Q++;
}
return{solved:false,grid:this.best,workUsed:this.workUsed};
}
}
function bc(Wd,ah,grid){
const ao=new Array(ah);
for(let g=0;g<ah;g++){
let bn="";
const Z=g*Wd;
for(let l=0;l<Wd;l++)bn+=grid[Z+l]===B?"#":".";
ao[g]=bn;
}
return ao.join("\n")+"\n";
}
function bO(){
const aX=process.env.MAKEFUN_INPUT_DIR||"/input";
const aT=process.env.MAKEFUN_OUTPUT_DIR||"/output";
const bJ=readdirSync(aX,{withFileTypes:true})
.filter((aP)=>aP.isDirectory()&&existsSync(join(aX,aP.name,"puzzle.txt")))
.map((aP)=>aP.name)
.sort((E,n)=>(E<n?-1:E>n?1:0));
const aF=bJ.map((id)=>{
const puzzle=bT(readFileSync(join(aX,id,"puzzle.txt"),"utf8"));
return{id,puzzle,area:puzzle.W*puzzle.H};
});
const bD=aF.slice().sort((E,n)=>E.area-n.area||(E.id<n.id?-1:1));
const a6=new Set(bD.slice(-4).map((V)=>V.id));
const bA=5000000;
let by=0;
for(const o of aF){
const h=new bB(o.puzzle,bA);
const aq=h.phase1();
o.solver=h;
o.initUnk=aq<0?h.N:aq;
o.phase1Contradiction=aq<0;
by+=h.workUsed;
}
let bl=b2(0,a1-by);
let aU=b3(bl,b1(a1*0.70));
let a$=bl-aU;
const bW=aF.filter((o)=>!a6.has(o.id));
const bC=aF.filter((o)=>a6.has(o.id));
const bw=(bI,bU)=>{
const open=bI
.filter((o)=>o.initUnk>0&&!o.phase1Contradiction)
.sort((E,n)=>E.initUnk-n.initUnk||(E.id<n.id?-1:1));
let poolRem=bU;
let wRem=0;
for(const o of open)wRem+=o.initUnk;
for(let e=0;e<open.length;e++){
const o=open[e];
const share=e===open.length-1
?poolRem
:b2(1000000,b1((poolRem*o.initUnk)/wRem));
o.share=b3(poolRem,share);
const h=o.solver;
h.workBudget=h.workUsed+o.share;
h.budgetHit=false;
const before=h.workUsed;
const Y=h.solve();
poolRem=b2(0,poolRem-(h.workUsed-before));
wRem-=o.initUnk;
const grid=Y.solved&&aJ(o.puzzle.W,o.puzzle.H,o.puzzle.rowClues,o.puzzle.colClues,Y.grid)
?Y.grid
:h.best;
mkdirSync(join(aT,o.id),{recursive:true});
writeFileSync(join(aT,o.id,"solution.txt"),bc(o.puzzle.W,o.puzzle.H,grid),"utf8");
}
return poolRem;
};
a$=bw(bW,a$);
aU=bw(bC,aU+a$);
for(const o of aF){
if(o.initUnk>0&&!o.phase1Contradiction)continue;
const grid=o.initUnk===0?o.solver.phase1Grid:o.solver.best;
mkdirSync(join(aT,o.id),{recursive:true});
writeFileSync(join(aT,o.id,"solution.txt"),bc(o.puzzle.W,o.puzzle.H,grid),"utf8");
}
}
bO();
