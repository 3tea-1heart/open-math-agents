import OMAStatements.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant
import Mathlib
section
/- 改写自 @nijv、@ppleskov、@benfavre 的 AG 构造，删去格点判别且直接对顶点应用临界性。
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Bloch.blochConstant_upper_bound.lean
Apache-2.0 -/
open _root_.Complex hiding sqrt Gamma sin cos
open Real Metric Set Filter Topology Function
namespace BlochAG
noncomputable section
private lemma gP {x:ℝ} (h:0<x):0<Gamma x:=Gamma_pos_of_pos h
private abbrev T:ℂ →+* ℂ:=starRingEnd ℂ
private abbrev Z:=ℂ
private abbrev X:=ℝ
private abbrev Y:=sqrt
private abbrev W:=normSq
lemma qa:(0:X)<=3:=by norm_num
lemma qb:(0:X)<3:=by norm_num
lemma qc:Y 3^2=3:=sq_sqrt qa
lemma qd:0<Y 3:=sqrt_pos.2 qb
lemma qe:1<Y 3:=by rw[lt_sqrt zero_le_one];norm_num
lemma qf:(17/10:X)<Y 3:=by rw[lt_sqrt (by norm_num)];norm_num
def ω:Z:=⟨-1/2,Y 3/2⟩
lemma qg:ω.re = -1/2:=rfl
lemma qh:ω.im=Y 3/2:=rfl
lemma qi:ω^2+ω+1=0:=by
 apply Complex.ext
 · simp only[ω,sq,add_re,mul_re,one_re,zero_re];nlinarith only[qc]
 · simp only[ω,sq,add_im,mul_im,one_im,add_zero,zero_im];ring
lemma qj:ω^3=1:=by linear_combination (ω-1)*qi
lemma qk:‖ω‖=1:=by
 have Ha:‖ω‖^2=1:=by
  rw[Complex.sq_norm,normSq_apply];simp only[ω];nlinarith only[qc]
 nlinarith only[Ha,norm_nonneg ω]
lemma ql:T ω=ω^2:=by
 apply Complex.ext
 · simp only[ω,conj_re,sq,mul_re];nlinarith only[qc]
 · simp only[ω,conj_im,sq,mul_im];ring
lemma qm{z:Z} (hz:z∈ball (0:Z) 1):W z<1:=by
 rw[mem_ball,dist_zero_right]at hz;rw[← Complex.sq_norm];nlinarith only[hz,norm_nonneg z]
def σ:X:=1/Y (1+Y 3)
lemma qn:0<σ:=by dsimp[σ];positivity
lemma qo:σ^2=(Y 3-1)/2:=by
 dsimp[σ]
 have Ha:(0:X)<1+Y 3:=by positivity
 rw[div_pow,one_pow,sq_sqrt Ha.le];have h3:Y 3^2=3:=qc;field_simp;nlinarith only[h3]
lemma qp:σ<1:=by
 have h1:σ^2<1:=by
  rw[qo]
  nlinarith only[qc,
   qd]
 nlinarith only[h1,qn]
def tR:X:=σ+1/σ
lemma qq:0<tR:=by dsimp[tR];positivity [qn]
lemma qr:tR^2=(5+3*Y 3)/2:=by
 dsimp[tR]
 have h1:(σ+1/σ)^2=σ^2+1/σ^2+2:=by field_simp[qn.ne'];ring
 rw[h1,qo];have h3:Y 3^2=3:=qc
 have Ha:Y 3-1≠0:=by nlinarith only[h3,qd]
 field_simp[Ha];nlinarith only[h3]
lemma qs:1<tR:=by
 have h1:1<tR^2:=by rw[qr];nlinarith only[qd]
 nlinarith only[h1,qq]
def R2:X:=tR^2-1
lemma qt:R2=3*(1+Y 3)/2:=by dsimp[R2];rw[qr];ring
lemma qu:0<R2:=by rw[qt];positivity
def qv:X:=Y R2
lemma qw:0<qv:=sqrt_pos.2 qu
lemma qx:qv^2=R2:=sq_sqrt qu.le
def qy:Fin 3->Z
 | 0 => -1
 | 1 => -ω^2
 | 2 => -ω
lemma qz(i:Fin 3):‖qy i‖=1:=by
 fin_cases i
 · simp only[qy,norm_neg,norm_one]
 · simp only[qy,norm_neg,norm_pow,qk,one_pow]
 · simp only[qy,norm_neg,qk]
lemma qA(i:Fin 3):W (qy i)=1:=by rw[← Complex.sq_norm,qz];exact one_pow 2
lemma qB:(qy 0).re = -1:=by simp only[qy,neg_re,one_re]
lemma qC:(qy 0).im=0:=by simp only[qy,neg_im,one_im,neg_zero]
lemma qD:(qy 1).re=1/2:=by
 have h3:Y 3^2=3:=qc;simp only[qy,ω,sq,neg_re,mul_re,neg_sub,one_div];nlinarith only[h3]
lemma qE:(qy 1).im=Y 3/2:=by simp only[qy,ω,sq,neg_im,mul_im,neg_add_rev];ring
lemma qF:(qy 2).re=1/2:=by simp only[qy,ω,neg_re,one_div];ring
lemma qG:(qy 2).im = -Y 3/2:=by simp only[qy,ω,neg_im];ring
def qH(i:Fin 3):Z:=(tR:Z)*qy i
lemma qI(i:Fin 3):W (qH i)=tR^2:=by simp only[qH,normSq_mul,normSq_ofReal,qA,mul_one,sq]
lemma qJ(i:Fin 3):‖qH i‖=tR:=by simp only[qH,Complex.norm_mul,norm_real,Real.norm_of_nonneg qq.le,qz,mul_one]
lemma qK(i:Fin 3):W (qH i)-R2=1:=by rw[qI];dsimp[R2];ring
def qL(i:Fin 3) (z:Z):Z:=
 (qH i*T z-1)/(T z-T (qH i))
lemma qM{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  T z-T (qH i)≠0:=by
 intro h
 have h1:z=qH i:=by
  have:=congr_arg (T) (sub_eq_zero.1 h);simpa using this
 rw[mem_ball,dist_zero_right,h1,qJ]at hz;have Ha:1<tR:=qs;linarith
lemma qN{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  qL i z∈ball (0:Z) 1:=by
 have Ha:=qM (i:=i) hz;have Hf:W z<1:=qm hz;rw[mem_ball,dist_zero_right]
 have Hd:W (T z-T (qH i)) -
   W (qH i*T z-1) =
   (tR^2-1)*(1-W z):=by
  have hc:=qI i
  have key:∀ a b:Z,W (T b-T a) -
    W (a*T b-1) =
    (W a-1)*(1-W b):=by
   intro a b
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    mul_im,conj_re,conj_im,one_re,one_im]
   ring
  rw[key (qH i) z,hc]
 have He:0<(tR^2-1)*(1-W z):=
  mul_pos qu (sub_pos.2 Hf)
 have Hc:W (qH i*T z-1) <
   W (T z-T (qH i)):=by linarith
 have Hb:W (qL i z)<1:=by
  dsimp[qL];rw[normSq_div];exact (div_lt_one (normSq_pos.2 Ha)).2 Hc
 rw[← Complex.sq_norm]at Hb;nlinarith only[Hb,norm_nonneg (qL i z)]
lemma qO{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  qL i (qL i z)=z:=by
 have Hc:=qM (i:=i) hz
 have Ha:T (qL i z)=(T (qH i)*z-1)/(z-qH i):=by dsimp[qL];simp only[map_div₀,map_sub,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply,map_one]
 have Hf:z-qH i≠0:=by intro h;apply Hc;have:=congr_arg (T) h;simpa using this
 have He:T (qL i z)-T (qH i)≠0:=
  qM (i:=i) (qN (i:=i) hz)
 rw[Ha]at He
 have Hd:qL i (qL i z)=(qH i*T (qL i z)-1) /
   (T (qL i z)-T (qH i)):=rfl
 rw[Hd,Ha,div_eq_iff He];field_simp[Hf]
 have Hb:qH i*T (qH i)=(tR^2:Z):=by
  have:=qI i;rw[← ofReal_inj]at this;simpa[mul_conj] using this
 ring
lemma qP{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  1-W (qL i z) =
   R2*(1-W z)/W (T z-T (qH i)):=by
 have Ha:=qM (i:=i) hz;dsimp[qL];rw[normSq_div,one_sub_div (normSq_pos.2 Ha).ne'];congr 1;have hc:=qI i
 have key:∀ a b:Z,W (T b-T a) -
   W (a*T b-1) =
   (W a-1)*(1-W b):=by
  intro a b
  simp only[normSq_apply,sub_re,sub_im,mul_re,
   mul_im,conj_re,conj_im,one_re,one_im]
  ring
 rw[key (qH i) z,hc,R2]
lemma qQ{i:Fin 3} {z w:Z}
  (hz:z∈ball (0:Z) 1) (hw:w∈ball (0:Z) 1):
  W (qL i z-qL i w) =
   R2^2*W (z-w) /
    (W (T z-T (qH i)) *
    W (T w-T (qH i))):=by
 have Hd:=qM (i:=i) hz;have Hc:=qM (i:=i) hw
 have Hb:qL i z-qL i w =
   ((tR^2-1:Z)*(T w-T z)) /
    ((T z-T (qH i)) *
    (T w-T (qH i))):=by
  dsimp[qL];rw[div_sub_div _ _ Hd Hc];congr 1
  have Ha:qH i*T (qH i)=(tR^2:Z):=by
   have:=qI i;rw[← ofReal_inj]at this;simpa[mul_conj] using this
  linear_combination (T w-T z)*Ha
 rw[Hb,normSq_div,normSq_mul,normSq_mul]
 have hR:W (tR^2-1:Z)=R2^2:=by
  have:(tR^2-1:Z)=(R2:Z):=by dsimp[R2];push_cast;rfl
  rw[this,normSq_ofReal,sq]
 have He:W (T w-T z)=W (z-w):=by
  rw[← map_sub,normSq_conj];simp only[normSq_apply,sub_re,sub_im];ring
 rw[hR,He]
def qR(z w:Z):X:=
 W (z-w)/((1-W z)*(1-W w))
lemma qS{i:Fin 3} {z w:Z}
  (hz:z∈ball (0:Z) 1) (hw:w∈ball (0:Z) 1):
  qR (qL i z) (qL i w)=qR z w:=by
 dsimp[qR];rw[qQ hz hw,qP hz,qP hw];have Hb:=(normSq_pos.2 (qM (i:=i) hz)).ne';have Ha:=(normSq_pos.2 (qM (i:=i) hw)).ne';have Hd:1-W z≠0:=(sub_pos.2 (qm hz)).ne';have Hc:1-W w≠0:=(sub_pos.2 (qm hw)).ne';have hR:=qu.ne';field_simp[Hb,Ha,Hd,Hc,hR]
lemma qT{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  W z<=W (qL i z)↔R2<=W (z-qH i):=by
 have h1:W z<=W (qL i z) ↔
   1-W (qL i z)<=1-W z:=by constructor <;> intro h <;> linarith
 rw[h1,qP hz]
 have Hb:0<W (T z-T (qH i)):=
  normSq_pos.2 (qM hz)
 have Hc:0<1-W z:=sub_pos.2 (qm hz);rw[div_le_iff₀ Hb]
 have Ha:W (T z-T (qH i)) =
   W (z-qH i):=by
  rw[← map_sub,normSq_conj]
 rw[Ha]
 constructor <;> intro h <;> nlinarith only[h,Hb,Hc]
def T0:Set Z:=
 { z∈ball (0:Z) 1 | ∀ i:Fin 3,R2<=W (z-qH i) }
def qU:Set Z:=
 { z∈ball (0:Z) 1 | ∀ i:Fin 3,R2<W (z-qH i) }
lemma qV:(0:Z)∈qU:=by
 refine⟨mem_ball_self one_pos,fun i => ?_⟩
 simp only[R2,zero_sub,normSq_neg,qI,sub_lt_self_iff,zero_lt_one]
lemma qW:qU⊆T0:=fun _ ⟨h1,h2⟩ => ⟨h1,fun i => (h2 i).le⟩
def qX:Fin 3->Z->Z
 | 0,w => -1-T w
 | 1,w => -ω^2-ω*T w
 | 2,w => -ω-ω^2*T w
lemma qY:T (ω^2)=ω:=by rw[map_pow,ql];linear_combination ω*(ω-1)*qi
lemma qZ:ω^4=ω:=by linear_combination ω*qj
lemma q0(i:Fin 3) (w:Z):qX i (qX i w)=w:=by
 have hc:T ω=ω^2:=ql;have Ha:T (ω^2)=ω:=qY;have Hb:ω^4=ω:=qZ
 rcases i with ⟨i,hi⟩
 interval_cases i
 · change qX 0 (qX 0 w)=w;simp only[qX,map_sub,map_neg,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply,sub_sub_cancel]
 ·
  change qX 1 (qX 1 w)=w;simp only[qX,map_sub,map_neg,Ha,map_mul,hc,RingHomCompTriple.comp_apply,RingHom.id_apply];ring_nf;rw[qj];ring
 ·
  change qX 2 (qX 2 w)=w;simp only[qX,map_sub,map_neg,hc,map_mul,Ha,RingHomCompTriple.comp_apply,RingHom.id_apply];ring_nf;rw[qj,Hb];ring
lemma q1{A B:Z} (h:(A=1∧B=0)∨A^2+A+1=0) (w:Z):
  (fun z => A*z+B)^[3] w=w:=by
 simp only[Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id_eq]
 rcases h with ⟨rfl,rfl⟩ | hA
 · ring
 ·
  have Ha:A^3=1:=by linear_combination (A-1)*hA
  linear_combination w*Ha+B*hA
lemma q2(i j:Fin 3) (w:Z):
  (qX i ∘ qX j)^[3] w=w:=by
 have hc:T ω=ω^2:=ql;have Ha:T (ω^2)=ω:=qY
 have Hc:ω^2 = -ω-1:=by linear_combination qi
 have He:ω^4=ω:=qZ
 have Hf:ω^5=ω^2:=by linear_combination ω^2*qj
 have Hg:ω^6=1:=by linear_combination (ω^3+1)*qj
 have Hd:(ω^2)^2+ω^2+1=0:=by linear_combination (ω^2-ω+1)*qi
 rcases i with ⟨i,hi⟩;rcases j with ⟨j,hj⟩
 interval_cases i <;> interval_cases j
 ·
  change (qX 0 ∘ qX 0)^[3] w=w
  have Hb:(qX 0 ∘ qX 0)=fun z => 1*z+0:=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply,sub_sub_cancel,one_mul,add_zero]
  rw[Hb];exact q1 (Or.inl ⟨rfl,rfl⟩) w
 ·
  change (qX 0 ∘ qX 1)^[3] w=w
  have Hb:(qX 0 ∘ qX 1)=fun z => ω^2*z+(ω-1):=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,Ha,map_mul,hc,RingHomCompTriple.comp_apply,RingHom.id_apply];ring
  rw[Hb];exact q1 (Or.inr Hd) w
 ·
  change (qX 0 ∘ qX 2)^[3] w=w
  have Hb:(qX 0 ∘ qX 2)=fun z => ω*z+(ω^2-1):=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,hc,map_mul,Ha,RingHomCompTriple.comp_apply,RingHom.id_apply];ring
  rw[Hb];exact q1 (Or.inr qi) w
 ·
  change (qX 1 ∘ qX 0)^[3] w=w
  have Hb:(qX 1 ∘ qX 0)=fun z => ω*z+(ω-ω^2):=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply];ring
  rw[Hb];exact q1 (Or.inr qi) w
 ·
  change (qX 1 ∘ qX 1)^[3] w=w
  have Hb:(qX 1 ∘ qX 1)=fun z => 1*z+0:=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,map_pow,hc,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply,one_mul,add_zero];ring_nf;rw[Hf,qj];ring
  rw[Hb];exact q1 (Or.inl ⟨rfl,rfl⟩) w
 ·
  change (qX 1 ∘ qX 2)^[3] w=w
  have Hb:(qX 1 ∘ qX 2)=fun z => ω^2*z+(1-ω^2):=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,hc,map_mul,map_pow,RingHomCompTriple.comp_apply,RingHom.id_apply];ring_nf;rw[Hf,qj];ring
  rw[Hb];exact q1 (Or.inr Hd) w
 ·
  change (qX 2 ∘ qX 0)^[3] w=w
  have Hb:(qX 2 ∘ qX 0)=fun z => ω^2*z+(ω^2-ω):=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply];ring
  rw[Hb];exact q1 (Or.inr Hd) w
 ·
  change (qX 2 ∘ qX 1)^[3] w=w
  have Hb:(qX 2 ∘ qX 1)=fun z => ω*z+(1-ω):=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,map_pow,hc,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply];ring_nf;rw[He,Hg];ring
  rw[Hb];exact q1 (Or.inr qi) w
 ·
  change (qX 2 ∘ qX 2)^[3] w=w
  have Hb:(qX 2 ∘ qX 2)=fun z => 1*z+0:=by ext z;simp only[Fin.isValue,comp_apply,qX,map_sub,map_neg,hc,map_mul,map_pow,RingHomCompTriple.comp_apply,RingHom.id_apply,one_mul,add_zero];ring_nf;rw[He,Hg];ring
  rw[Hb];exact q1 (Or.inl ⟨rfl,rfl⟩) w
lemma q3:qy 0+qy 1+qy 2=0:=by simp only[qy];linear_combination -qi
lemma q4:qH 0+qH 1+qH 2=0:=by simp only[qH,← mul_add,q3,mul_zero]
def q5(z:Z) (i:Fin 3):X:=
 -3*(W (z-qH i)-R2)/(R2*(1-W z))
def Φ(z:Z) (i:Fin 3):X:=
 (4-2*Y 3)*q5 z i+((Y 3-3)/2)*(q5 z 0+q5 z 1+q5 z 2)
lemma q6(i:Fin 3):q5 0 i=1-Y 3:=by
 dsimp[q5]
 have h1:W (0-qH i)-R2=1:=by simpa[zero_sub,normSq_neg] using qK i
 rw[h1,qt];have h3:Y 3^2=3:=qc
 have Ha:(0:X)<1+Y 3:=by positivity
 simp only[normSq_zero,sub_zero,mul_one];field_simp[Ha.ne'];nlinarith only[h3]
lemma q7(i:Fin 3):Φ 0 i=1:=by
 dsimp[Φ];simp only[q6];have h3:Y 3^2=3:=qc;nlinarith only[h3]
lemma q8{z:Z} (hz:z∈ball (0:Z) 1):
  q5 z 0+q5 z 1+q5 z 2 =
   -9*(1+W z)/(R2*(1-W z)):=by
 dsimp[q5];have Hd:1-W z≠0:=(sub_pos.2 (qm hz)).ne';have Ha:R2*(1-W z)≠0:=mul_ne_zero qu.ne' Hd
 have hsum:W (z-qH 0)+W (z-qH 1) +
   W (z-qH 2)=3*W z+3*tR^2:=by
  have Hb:∀ i,W (z-qH i) =
    W z+W (qH i)-2*(z*T (qH i)).re:=by
   intro i
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im]
   ring
  rw[Hb 0,Hb 1,Hb 2,qI 0,qI 1,qI 2]
  have Hc:(z*T (qH 0)).re+(z*T (qH 1)).re +
    (z*T (qH 2)).re=0:=by
   rw[← add_re,← add_re,← mul_add,← mul_add,← map_add,← map_add,
    q4,map_zero,mul_zero,zero_re]
  linarith
 rw[← add_div,← add_div];congr 1;dsimp[R2];linarith[hsum]
lemma q9{z:Z} (hz:z∈ball (0:Z) 1):
  (Φ z 0+Φ z 1+Φ z 2)/3=(1+W z)/(1-W z):=by
 have hsum:=q8 hz;have Hc:1-W z≠0:=(sub_pos.2 (qm hz)).ne'
 have Hb:(0:X)<1+Y 3:=by positivity
 have Ha:(Φ z 0+Φ z 1+Φ z 2)/3 =
   (-(1+Y 3)/2)*(q5 z 0+q5 z 1+q5 z 2)/3:=by
  dsimp[Φ];ring
 rw[Ha,hsum,qt];field_simp[Hb.ne',Hc];ring
lemma pa{z:Z} (i:Fin 3):
  q5 z i=Φ z i-(Y 3/2)*(Φ z 0+Φ z 1+Φ z 2-Φ z i):=by
 have h3:Y 3^2=3:=qc
 fin_cases i <;> · simp only[Fin.isValue,Φ];ring_nf;rw[h3];ring
lemma pb{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  q5 (qL i z) i = -q5 z i:=by
 dsimp[q5];have Hc:=qM (i:=i) hz;have h1:=qP (i:=i) hz
 have Ha:W (T z-T (qH i)) =
   W (z-qH i):=by rw[← map_sub,normSq_conj]
 rw[Ha]at h1
 have Hh:qL i z-qH i =
   (qH i*T z-1-qH i*(T z-T (qH i))) /
    (T z-T (qH i)):=by
  dsimp[qL];field_simp[Hc]
 have Hg:qH i*T z-1-qH i*(T z-T (qH i)) =
   (R2:Z):=by
  have Hb:qH i*T (qH i)=(tR^2:Z):=by
   have:=qI i;rw[← ofReal_inj]at this;simpa[mul_conj] using this
  dsimp[R2];push_cast;linear_combination Hb
 rw[Hg]at Hh
 have Hf:W (qL i z-qH i)-R2 =
   R2*(R2-W (z-qH i))/W (z-qH i):=by
  have He:W (z-qH i)≠0:=by rw[← Ha];exact (normSq_pos.2 Hc).ne'
  rw[Hh,normSq_div,normSq_ofReal,Ha,← sq];field_simp[He]
 rw[Hf,h1];have Hd:1-W z≠0:=(sub_pos.2 (qm hz)).ne'
 have He:W (z-qH i)≠0:=by rw[← Ha];exact (normSq_pos.2 Hc).ne'
 field_simp[qu.ne',Hd,He];ring
lemma pc{i j:Fin 3} (Hh:i≠j) {z:Z} (hz:z∈ball (0:Z) 1):
  q5 (qL i z) j=q5 z j+Y 3*q5 z i:=by
 dsimp[q5];have Hg:=qM (i:=i) hz;have h1:=qP (i:=i) hz
 have Hd:W (T z-T (qH i)) =
   W (z-qH i):=by rw[← map_sub,normSq_conj]
 rw[Hd]at h1
 have Hi:(qH i*T (qH j)).re = -(tR^2)/2:=by
  have h3:Y 3^2=3:=qc
  have Ht:∀ a b:Z,((tR:Z)*a*T ((tR:Z)*b)).re =
    tR^2*(a.re*b.re+a.im*b.im):=by
   intro a b
   simp only[map_mul,conj_ofReal,mul_re,mul_im,ofReal_re,
    ofReal_im,conj_re,conj_im,sub_zero,zero_mul]
   ring
  simp only[qH,Ht]
  rcases i with ⟨i,hi⟩;rcases j with ⟨j,hj⟩
  interval_cases i <;> interval_cases j <;> try contradiction
  ·
   change tR^2*((qy 0).re*(qy 1).re+(qy 0).im*(qy 1).im) = -tR^2/2;rw[qB,qC,qD,qE];ring
  ·
   change tR^2*((qy 0).re*(qy 2).re+(qy 0).im*(qy 2).im) = -tR^2/2;rw[qB,qC,qF,qG];ring
  ·
   change tR^2*((qy 1).re*(qy 0).re+(qy 1).im*(qy 0).im) = -tR^2/2;rw[qD,qE,qB,qC];ring
  ·
   change tR^2*((qy 1).re*(qy 2).re+(qy 1).im*(qy 2).im) = -tR^2/2;rw[qD,qE,qF,qG];nlinarith only[h3]
  ·
   change tR^2*((qy 2).re*(qy 0).re+(qy 2).im*(qy 0).im) = -tR^2/2;rw[qF,qG,qB,qC];ring
  ·
   change tR^2*((qy 2).re*(qy 1).re+(qy 2).im*(qy 1).im) = -tR^2/2;rw[qF,qG,qD,qE];nlinarith only[h3]
 have Hc:W (qH i-qH j)=3*tR^2:=by
  have Hm:W (qH i-qH j) =
    W (qH i)+W (qH j) -
     2*(qH i*T (qH j)).re:=by
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im]
   ring
  rw[Hm,qI i,qI j,Hi];ring
 have Hs:qL i z-qH i=(R2:Z)/(T z-T (qH i)):=by
  dsimp[qL];field_simp[Hg]
  have Hf:qH i*T (qH i)=(tR^2:Z):=by
   have:=qI i;rw[← ofReal_inj]at this;simpa[mul_conj] using this
  dsimp[R2];push_cast;linear_combination Hf
 have Hr:qL i z-qH j =
   (R2:Z)/(T z-T (qH i))+(qH i-qH j):=by
  linear_combination Hs
 have Hn:W (z-qH j) =
   W (z-qH i)+2*((qH i-qH j)*T (z-qH i)).re +
    W (qH i-qH j):=by
  have:z-qH j=(z-qH i)+(qH i-qH j):=by ring
  rw[this]
  simp only[normSq_apply,add_re,add_im,mul_re,
   conj_re,conj_im]
  ring
 have Ho:W (qL i z-qH j)*W (z-qH i) =
   R2^2+2*R2*((qH i-qH j)*T (z-qH i)).re +
    W (qH i-qH j)*W (z-qH i):=by
  have Hl:(qL i z-qH j)*(T z-T (qH i)) =
    (R2:Z)+(qH i-qH j)*(T z-T (qH i)):=by
   rw[Hr,add_mul,div_mul_cancel₀ _ Hg]
  have Hm:=congr_arg W Hl;rw[normSq_mul,Hd]at Hm;rw[Hm]
  simp only[normSq_apply,add_re,add_im,ofReal_re,
   ofReal_im,mul_re,mul_im,conj_re,conj_im,
   sub_re,sub_im]
  ring
 have Hb:3*tR^2-2*R2=Y 3*R2:=by rw[qr,qt];have h3:Y 3^2=3:=qc;nlinarith only[h3]
 have He:R2^2-3*R2*tR^2 = -(1+Y 3)*R2^2:=by rw[qr,qt];have h3:Y 3^2=3:=qc;nlinarith only[h3]
 have Hj:(W (qL i z-qH j)-R2)*W (z-qH i) =
   R2*(W (z-qH j)-R2) +
    Y 3*R2*(W (z-qH i)-R2):=by
  have Ha:2*((qH i-qH j)*T (z-qH i)).re =
    W (z-qH j)-W (z-qH i)-3*tR^2:=by
   linarith[Hn,Hc]
  calc (W (qL i z-qH j)-R2)*W (z-qH i)
      = W (qL i z-qH j)*W (z-qH i) -
          R2*W (z-qH i):=by ring
    _=R2^2+R2*(2*((qH i-qH j)*T (z-qH i)).re) +
          (3*tR^2-R2)*W (z-qH i):=by rw[Ho,Hc];ring
    _=R2^2+R2*(W (z-qH j)-W (z-qH i)-3*tR^2) +
          (3*tR^2-R2)*W (z-qH i):=by rw[Ha]
    _=R2*(W (z-qH j)-R2) +
          (3*tR^2-2*R2)*(W (z-qH i)-R2) +
          (R2^2-3*R2*tR^2+(3*tR^2-2*R2)*R2+R2^2):=by ring
    _=R2*(W (z-qH j)-R2) +
          Y 3*R2*(W (z-qH i)-R2):=by
        rw[Hb,He];ring
 rw[h1];have Hp:1-W z≠0:=(sub_pos.2 (qm hz)).ne'
 have Hq:W (z-qH i)≠0:=by rw[← Hd];exact (normSq_pos.2 Hg).ne'
 have Hk:(W (qL i z-qH j)-R2) =
   (R2*(W (z-qH j)-R2) +
    Y 3*R2*(W (z-qH i)-R2))/W (z-qH i):=
  (eq_div_iff Hq).mpr Hj
 rw[Hk];field_simp[qu.ne',Hp,Hq];ring
lemma pd(i:Fin 3) {z:Z} (hz:z∈ball (0:Z) 1):
  q5 (qL i z) 0+q5 (qL i z) 1+q5 (qL i z) 2 =
   (q5 z 0+q5 z 1+q5 z 2)+(2*Y 3-2)*q5 z i:=by
 have Hb:∀ k:Fin 3,q5 (qL k z) k = -q5 z k:=fun k => pb hz
 have hother:∀ k j:Fin 3,k≠j->q5 (qL k z) j=q5 z j+Y 3*q5 z k:=
  fun k j Ha => pc Ha hz
 rcases i with ⟨i,hi⟩
 interval_cases i
 ·
  change q5 (qL 0 z) 0+q5 (qL 0 z) 1+q5 (qL 0 z) 2 =
   q5 z 0+q5 z 1+q5 z 2+(2*Y 3-2)*q5 z 0
  rw[Hb 0,hother 0 1 (by decide),hother 0 2 (by decide)];ring
 ·
  change q5 (qL 1 z) 0+q5 (qL 1 z) 1+q5 (qL 1 z) 2 =
   q5 z 0+q5 z 1+q5 z 2+(2*Y 3-2)*q5 z 1
  rw[hother 1 0 (by decide),Hb 1,hother 1 2 (by decide)];ring
 ·
  change q5 (qL 2 z) 0+q5 (qL 2 z) 1+q5 (qL 2 z) 2 =
   q5 z 0+q5 z 1+q5 z 2+(2*Y 3-2)*q5 z 2
  rw[hother 2 0 (by decide),hother 2 1 (by decide),Hb 2];ring
lemma pe{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  Φ (qL i z) i = -Φ z i+Y 3*(Φ z 0+Φ z 1+Φ z 2-Φ z i):=by
 have h3:Y 3^2=3:=qc;have Ha:=pb (i:=i) hz;have hsum:=pd i hz
 have h2:Φ z 0+Φ z 1+Φ z 2=(-(1+Y 3)/2)*(q5 z 0+q5 z 1+q5 z 2):=by dsimp[Φ];ring
 rw[h2];dsimp[Φ];rw[Ha,hsum];ring_nf;rw[h3];ring
lemma pf{i j:Fin 3} (Ha:i≠j) {z:Z} (hz:z∈ball (0:Z) 1):
  Φ (qL i z) j=Φ z j:=by
 have h3:Y 3^2=3:=qc;have hother:=pc Ha hz;have hsum:=pd i hz;dsimp[Φ];rw[hother,hsum];ring_nf;rw[h3];ring
end
structure Z3 where
 a:ℤ
 b:ℤ
 deriving DecidableEq,Repr
namespace Z3
def zero:Z3:=⟨0,0⟩
def one:Z3:=⟨1,0⟩
def pg:Z3:=⟨0,1⟩
def ph(n:ℤ):Z3:=⟨n,0⟩
def add(x y:Z3):Z3:=⟨x.a+y.a,x.b+y.b⟩
def sub(x y:Z3):Z3:=⟨x.a-y.a,x.b-y.b⟩
def neg(x:Z3):Z3:=⟨-x.a,-x.b⟩
def mul(x y:Z3):Z3:=⟨x.a*y.a+3*x.b*y.b,x.a*y.b+x.b*y.a⟩
def smul(k:ℤ) (x:Z3):Z3:=⟨k*x.a,k*x.b⟩
def conj(x:Z3):Z3:=⟨x.a,-x.b⟩
noncomputable def t0 (x:Z3):X:=(x.a:X)+(x.b:X)*Y 3
noncomputable def pj (x:Z3):X:=(x.a:X)-(x.b:X)*Y 3
lemma pk(n:ℤ):(ph n).t0=(n:X):=by simp only[t0,ph,Int.cast_zero,zero_mul,add_zero]
lemma pl:zero.t0=0:=by simp only[t0,zero,Int.cast_zero,zero_mul,add_zero]
lemma pm:one.t0=1:=by simp only[t0,one,Int.cast_one,Int.cast_zero,zero_mul,add_zero]
lemma pn:pg.t0=Y 3:=by simp only[t0,pg,Int.cast_zero,Int.cast_one,one_mul,zero_add]
lemma po(x y:Z3):(add x y).t0=x.t0+y.t0:=by simp only[t0,add,Int.cast_add];ring
lemma pp(x y:Z3):(sub x y).t0=x.t0-y.t0:=by simp only[t0,sub,Int.cast_sub];ring
lemma pq(x:Z3):(neg x).t0 = -x.t0:=by simp only[t0,neg,Int.cast_neg,neg_mul,neg_add_rev];ring
lemma pr(x y:Z3):(mul x y).t0=x.t0*y.t0:=by
 have h3:Y 3^2=3:=qc;simp only[mul,t0,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
 rw[show (3:X)*(x.b:X)*(y.b:X)=Y 3^2*x.b*y.b by rw[h3]];ring
lemma ps(k:ℤ) (x:Z3):(smul k x).t0=(k:X)*x.t0:=by simp only[t0,smul,Int.cast_mul];ring
lemma pt(x:Z3):x.pj=x.conj.t0:=by simp only[pj,t0,conj,Int.cast_neg,neg_mul];ring
lemma pu:one.pj=1:=by simp only[pj,one,Int.cast_one,Int.cast_zero,zero_mul,sub_zero]
lemma pv:pg.pj = -Y 3:=by simp only[pj,pg,Int.cast_zero,Int.cast_one,one_mul,zero_sub]
lemma pw(x y:Z3):(add x y).pj=x.pj+y.pj:=by simp only[pj,add,Int.cast_add];ring
lemma px(x y:Z3):(sub x y).pj=x.pj-y.pj:=by simp only[pj,sub,Int.cast_sub];ring
lemma py(k:ℤ) (x:Z3):(smul k x).pj=(k:X)*x.pj:=by simp only[pj,smul,Int.cast_mul];ring
lemma pz(x y:Z3):(mul x y).pj=x.pj*y.pj:=by
 have h3:Y 3^2=3:=qc;simp only[mul,pj,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
 rw[show (3:X)*(x.b:X)*(y.b:X)=Y 3^2*x.b*y.b by rw[h3]];ring
def n0(x:Z3):Bool:=
 if 0<=x.a then
  if 0<=x.b then true else decide (3*x.b*x.b<=x.a*x.a)
 else
  if 0<=x.b then decide (x.a*x.a<=3*x.b*x.b) else false
def pB(x:Z3):Bool:=(neg x).n0
def l0(x:Z3):Bool:=!(x.n0)
lemma pD(x:Z3):x.n0=true↔0<=x.t0:=by
 have h3:Y 3^2=3:=qc;have Ha:0<Y 3:=qd;dsimp[n0,t0]
 split_ifs with ha hb Hd
 ·
  have Hb:(0:X)<=x.a:=by exact_mod_cast ha
  have Hc:(0:X)<=x.b:=by exact_mod_cast hb
  constructor <;> intro _
  · positivity
  · rfl
 ·
  simp only[decide_eq_true_eq]
  have Hb:(0:X)<=x.a:=by exact_mod_cast ha
  have Hc:(x.b:X)<0:=by exact_mod_cast (lt_of_not_ge hb)
  have Hf:3*(x.b:X)*(x.b:X)<=(x.a:X)*(x.a:X) ↔
    (-(x.b:X)*Y 3)<=(x.a:X):=by
   have h1:(-(x.b:X)*Y 3)^2=3*(x.b:X)*(x.b:X):=by nlinarith only[h3]
   have h2:(0:X) <= -(x.b:X)*Y 3:=by nlinarith only[Hc,Ha]
   constructor <;> intro h <;> nlinarith only[h,h1,h2,Hb]
  have He:3*x.b*x.b<=x.a*x.a↔3*(x.b:X)*(x.b:X)<=(x.a:X)*(x.a:X):=by exact_mod_cast Iff.rfl
  rw[He,Hf];constructor <;> intro h <;> linarith
 ·
  simp only[decide_eq_true_eq]
  have Hb:(x.a:X)<0:=by exact_mod_cast (lt_of_not_ge ha)
  have Hc:(0:X)<=x.b:=by exact_mod_cast Hd
  have Hf:(x.a:X)*(x.a:X)<=3*(x.b:X)*(x.b:X) ↔
    -(x.a:X)<=(x.b:X)*Y 3:=by
   have h1:((x.b:X)*Y 3)^2=3*(x.b:X)*(x.b:X):=by nlinarith only[h3]
   have Hg:0<=(x.b:X)*Y 3:=mul_nonneg Hc Ha.le
   constructor <;> intro h <;> nlinarith only[h,h1,Hg,Hb]
  have He:x.a*x.a<=3*x.b*x.b↔(x.a:X)*(x.a:X)<=3*(x.b:X)*(x.b:X):=by exact_mod_cast Iff.rfl
  rw[He,Hf];constructor <;> intro h <;> linarith
 ·
  have Hb:(x.a:X)<0:=by exact_mod_cast (lt_of_not_ge ha)
  have Hc:(x.b:X)<0:=by exact_mod_cast (lt_of_not_ge Hd)
  constructor
  · intro h;simp only at h
  · intro h;exfalso;nlinarith only[h,Hb,Hc,Ha]
lemma pE(x:Z3):x.pB=true↔x.t0<=0:=by rw[pB,pD,pq];constructor <;> intro h <;> linarith
lemma pF(x:Z3):x.l0=true↔x.t0<0:=by rw[l0,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,pD,not_le]
end Z3
structure V3 where
 v0:Z3
 v1:Z3
 v2:Z3
 deriving DecidableEq,Repr
namespace V3
def get(v:V3):Fin 3->Z3
 | 0 => v.v0
 | 1 => v.v1
 | 2 => v.v2
def pG:V3:=⟨Z3.one,Z3.one,Z3.one⟩
def sum(v:V3):Z3:=Z3.add v.v0 (Z3.add v.v1 v.v2)
def pH(i:Fin 3) (v:V3):V3:=
 match i with
 | 0 => ⟨Z3.add (Z3.neg v.v0) (Z3.mul Z3.pg (Z3.add v.v1 v.v2)),v.v1,v.v2⟩
 | 1 => ⟨v.v0,Z3.add (Z3.neg v.v1) (Z3.mul Z3.pg (Z3.add v.v0 v.v2)),v.v2⟩
 | 2 => ⟨v.v0,v.v1,Z3.add (Z3.neg v.v2) (Z3.mul Z3.pg (Z3.add v.v0 v.v1))⟩
def qform(v:V3):Z3:=
 let ssq:=Z3.add (Z3.mul v.v0 v.v0)
  (Z3.add (Z3.mul v.v1 v.v1) (Z3.mul v.v2 v.v2))
 let spair:=Z3.add (Z3.mul v.v0 v.v1)
  (Z3.add (Z3.mul v.v1 v.v2) (Z3.mul v.v2 v.v0))
 Z3.sub ssq (Z3.mul Z3.pg spair)
def pI(v u:V3):Z3:=
 let d:=Z3.add (Z3.mul v.v0 u.v0)
  (Z3.add (Z3.mul v.v1 u.v1) (Z3.mul v.v2 u.v2))
 let c:=Z3.add
  (Z3.mul v.v0 (Z3.add u.v1 u.v2))
  (Z3.add (Z3.mul v.v1 (Z3.add u.v0 u.v2))
   (Z3.mul v.v2 (Z3.add u.v0 u.v1)))
 Z3.sub (Z3.smul 2 d) (Z3.mul Z3.pg c)
lemma pJ:qform pG=⟨3,-3⟩:=by decide
lemma pK(i:Fin 3) (v:V3):qform (pH i v)=qform v:=by
 have Ha:∀ x y:Z3,
   Z3.mul (Z3.add (Z3.neg x) (Z3.mul Z3.pg y))
    (Z3.add (Z3.neg x) (Z3.mul Z3.pg y)) =
   Z3.add (Z3.sub (Z3.mul x x)
    (Z3.smul 2 (Z3.mul Z3.pg (Z3.mul x y))))
    (Z3.smul 3 (Z3.mul y y)):=by
  intro ⟨a1,b1⟩ ⟨a2,b2⟩;simp only[Z3.mul,Z3.add,Z3.neg,Z3.pg,zero_mul,mul_one,zero_add,one_mul,Z3.sub,Z3.smul,Z3.mk.injEq]
  constructor <;> ring
 rcases v with ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩⟩
 fin_cases i <;> ·
  simp only[qform,pH,Z3.add,Z3.sub,Z3.neg,Z3.mul,Z3.pg]
  simp only[Z3.mk.injEq];exact⟨by ring,by ring⟩
lemma pL(i:Fin 3) (v u:V3):pI (pH i v) (pH i u)=pI v u:=by
 rcases v with ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩⟩
 rcases u with ⟨⟨c0,d0⟩,⟨c1,d1⟩,⟨c2,d2⟩⟩
 fin_cases i <;> ·
  simp only[pI,pH,Z3.add,Z3.sub,Z3.neg,Z3.mul,Z3.smul,Z3.pg]
  simp only[Z3.mk.injEq];exact⟨by ring,by ring⟩
lemma pM(v:V3):(qform v).t0 =
  v.v0.t0^2+v.v1.t0^2+v.v2.t0^2 -
   Y 3*(v.v0.t0*v.v1.t0+v.v1.t0*v.v2.t0+v.v2.t0*v.v0.t0):=by
 simp only[qform,Z3.pp,Z3.po,Z3.pr,Z3.pn];ring
lemma pN(v:V3):(qform v).pj =
  v.v0.pj^2+v.v1.pj^2+v.v2.pj^2 +
   Y 3*(v.v0.pj*v.v1.pj+v.v1.pj*v.v2.pj +
    v.v2.pj*v.v0.pj):=by
 simp only[qform,Z3.px,Z3.pw,Z3.pz,Z3.pv];ring
end V3
structure M3 where
 r0:V3
 r1:V3
 r2:V3
 deriving DecidableEq,Repr
namespace M3
def id:M3:=
 ⟨⟨Z3.one,Z3.zero,Z3.zero⟩,
 ⟨Z3.zero,Z3.one,Z3.zero⟩,
 ⟨Z3.zero,Z3.zero,Z3.one⟩⟩
def row(M:M3):Fin 3->V3
 | 0 => M.r0
 | 1 => M.r1
 | 2 => M.r2
def get(M:M3) (r c:Fin 3):Z3:=(M.row r).get c
def col(M:M3) (c:Fin 3):V3:=⟨M.get 0 c,M.get 1 c,M.get 2 c⟩
def pO(M:M3) (v:V3):V3:=
 let dot (r:V3):Z3:=
  Z3.add (Z3.mul r.v0 v.v0) (Z3.add (Z3.mul r.v1 v.v1) (Z3.mul r.v2 v.v2))
 ⟨dot M.r0,dot M.r1,dot M.r2⟩
def pP(M:M3):V3:=⟨M.r0.sum,M.r1.sum,M.r2.sum⟩
lemma pQ(M:M3):M.pP=M.pO V3.pG:=by
 rcases M with ⟨⟨a0,a1,a2⟩,⟨b0,b1,b2⟩,⟨c0,c1,c2⟩⟩
 simp only[pP,V3.sum,Z3.add,pO,Z3.mul,V3.pG,Z3.one,mul_one,mul_zero,add_zero,zero_add]
def pH(i:Fin 3) (M:M3):M3:=
 let addVec (u v:V3):V3:=
  ⟨Z3.add u.v0 v.v0,Z3.add u.v1 v.v1,Z3.add u.v2 v.v2⟩
 let negSqrtVec (u v:V3):V3:=
  let f (x y:Z3):=Z3.add (Z3.neg x) (Z3.mul Z3.pg y)
  ⟨f u.v0 v.v0,f u.v1 v.v1,f u.v2 v.v2⟩
 match i with
 | 0 => ⟨negSqrtVec M.r0 (addVec M.r1 M.r2),M.r1,M.r2⟩
 | 1 => ⟨M.r0,negSqrtVec M.r1 (addVec M.r0 M.r2),M.r2⟩
 | 2 => ⟨M.r0,M.r1,negSqrtVec M.r2 (addVec M.r0 M.r1)⟩
def pR(i:Fin 3) (N:M3):M3:=
 let negVec (u:V3):V3:=⟨Z3.neg u.v0,Z3.neg u.v1,Z3.neg u.v2⟩
 let addSqrtVec (u v:V3):V3:=
  let f (x y:Z3):=Z3.add x (Z3.mul Z3.pg y)
  ⟨f u.v0 v.v0,f u.v1 v.v1,f u.v2 v.v2⟩
 match i with
 | 0 => ⟨negVec N.r0,addSqrtVec N.r1 N.r0,addSqrtVec N.r2 N.r0⟩
 | 1 => ⟨addSqrtVec N.r0 N.r1,negVec N.r1,addSqrtVec N.r2 N.r1⟩
 | 2 => ⟨addSqrtVec N.r0 N.r2,addSqrtVec N.r1 N.r2,negVec N.r2⟩
lemma pS(i c:Fin 3) (M:M3):
  (pH i M).col c=V3.pH i (M.col c):=by
 fin_cases i <;> fin_cases c <;> rfl
lemma pT(i:Fin 3) (M:M3) (v:V3):
  (pH i M).pO v=V3.pH i (M.pO v):=by
 fin_cases i <;> ·
  rcases M with ⟨⟨a0,a1,a2⟩,⟨b0,b1,b2⟩,⟨c0,c1,c2⟩⟩
  rcases v with ⟨v0,v1,v2⟩
  simp only[pH,pO,V3.pH,Z3.add,Z3.neg,Z3.mul,Z3.pg];congr 1
  all_goals first | rfl | (simp only[Z3.mk.injEq];exact⟨by ring,by ring⟩)
def pU(M:M3):Prop:=
 ∀ r c:Fin 3,(r=c->(M.get r c).a % 3≠0)∧(r≠c->(M.get r c).a % 3=0)
lemma pV:pU id:=by intro r c;fin_cases r <;> fin_cases c <;> simp only[Fin.zero_eta,Fin.isValue,get,V3.get,row,id,Z3.one,Z3.zero,Int.reduceMod,ne_eq,one_ne_zero,not_false_eq_true,not_true_eq_false,and_self,imp_self,Fin.mk_one,zero_ne_one,EuclideanDomain.zero_mod,Fin.reduceFinMk,Fin.reduceEq]
lemma pW{M:M3} (hM:pU M) (i:Fin 3):
  pU (pH i M):=by
 intro r c;have Hb:=hM r c
 have Ha:∀ x y:Z3,
   (Z3.add (Z3.neg x) (Z3.mul Z3.pg y)).a % 3=(-x.a) % 3:=by
  intro x y;dsimp[Z3.add,Z3.neg,Z3.mul,Z3.pg];omega
 fin_cases i <;> fin_cases r <;>
  first
  | exact Hb
  | (fin_cases c <;> dsimp[pH,get,row,V3.get]at Hb ⊢ <;> rw[Ha] <;>
    exact⟨fun h h0 => (Hb.1 (by exact h)).elim (by omega),fun h => by have:=Hb.2 (by exact h);omega⟩)
end M3
def pX:List (Fin 3)->M3
 | [] => M3.id
 | i :: w => M3.pH i (pX w)
def pY:List (Fin 3)->M3
 | [] => M3.id
 | i :: w => M3.pR i (pY w)
lemma pZ(w:List (Fin 3)):M3.pU (pX w):=by
 induction w with
 | nil => exact M3.pV
 | cons i w ih => exact M3.pW ih i
lemma p3(w:List (Fin 3)):
  V3.qform (pX w).pP=⟨3,-3⟩:=by
 rw[M3.pQ]
 induction w with
 | nil =>
  have:M3.id.pO V3.pG=V3.pG:=by decide
  dsimp[pX];rw[this];exact V3.pJ
 | cons i w ih =>
  change V3.qform ((M3.pH i (pX w)).pO V3.pG)=⟨3,-3⟩;rw[M3.pT,V3.pK,ih]
lemma p4(w:List (Fin 3)) (c:Fin 3):
  V3.qform ((pX w).col c)=Z3.one:=by
 induction w with
 | nil => fin_cases c <;> decide
 | cons i w ih =>
  change V3.qform ((M3.pH i (pX w)).col c)=Z3.one;rw[M3.pS,V3.pK,ih]
lemma p5(w:List (Fin 3)) (c:Fin 3):
  V3.pI ((pX w).col c) (pX w).pP=⟨2,-2⟩:=by
 rw[M3.pQ]
 induction w with
 | nil => fin_cases c <;> decide
 | cons i w ih =>
  change V3.pI ((M3.pH i (pX w)).col c) ((M3.pH i (pX w)).pO V3.pG)=⟨2,-2⟩;rw[M3.pS,M3.pT,V3.pL,ih]
private lemma p6 (x y z:ℤ) (Hb:x^2+y^2+z^2=1)
  (hx:x % 3=0):x=0:=by
 have Ha : -1<=x∧x<=1:=by constructor <;> nlinarith only[Hb,sq_nonneg y,sq_nonneg z]
 omega
lemma p7(w:List (Fin 3))
  (h1:(pX w).pP=V3.pG):pX w=M3.id:=by
 have h3:Y 3^2=3:=qc;have Hd:0<Y 3:=qd
 have Ho:∀ c:Fin 3,(pX w).col c=M3.id.col c:=by
  intro c;set v:=(pX w).col c with HJ;have hq:V3.qform v=Z3.one:=p4 w c;have hb:V3.pI v (pX w).pP=⟨2,-2⟩:=p5 w c;rw[h1]at hb
  have hsum:v.sum=Z3.one:=by
   have Hm:V3.pI v V3.pG=Z3.mul ⟨2,-2⟩ v.sum:=by
    rcases v with ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩⟩
    simp only[V3.pI,Z3.sub,Z3.smul,Z3.add,Z3.mul,V3.pG,Z3.one,mul_one,mul_zero,add_zero,zero_add,Z3.pg,Int.reduceAdd,zero_mul,one_mul,V3.sum,Int.reduceNeg,mul_neg,Int.reduceMul,neg_mul,Z3.mk.injEq]
    exact⟨by ring,by ring⟩
   rw[Hm]at hb
   have HB:(Z3.mul ⟨2,-2⟩ v.sum).t0=(⟨2,-2⟩:Z3).t0:=by rw[hb]
   rw[Z3.pr]at HB
   have Hu:(⟨2,-2⟩:Z3).t0≠0:=by dsimp[Z3.t0];intro h;push_cast at h;nlinarith only[h,h3]
   have HD:v.sum.t0=1:=
    mul_left_cancel₀ Hu (by rw[HB,mul_one])
   have Hq:(Z3.mul ⟨2,-2⟩ v.sum).pj=(⟨2,-2⟩:Z3).pj:=by rw[hb]
   rw[Z3.pz]at Hq
   have Hv:(⟨2,-2⟩:Z3).pj≠0:=by dsimp[Z3.pj];intro h;push_cast at h;nlinarith only[h,h3,Hd]
   have HE:v.sum.pj=1:=
    mul_left_cancel₀ Hv (by rw[Hq,mul_one])
   have ha:v.sum.a=1:=by
    have:(v.sum.a:X)=1:=by dsimp[Z3.t0]at HD;dsimp[Z3.pj]at HE;linarith
    exact_mod_cast this
   have Hn:v.sum.b=0:=by
    have:(v.sum.b:X)*Y 3=0:=by dsimp[Z3.t0]at HD;dsimp[Z3.pj]at HE;linarith
    rcases mul_eq_zero.mp this with Hj | HC
    · exact_mod_cast Hj
    · exfalso;linarith
   rcases hv:v.sum with ⟨sa,sb⟩
   rw[hv]at ha Hn;simp only at ha Hn;rw[ha,Hn];rfl
  have Hx:v.v0.t0^2+v.v1.t0^2+v.v2.t0^2=1:=by
   have HA:(V3.qform v).t0=1:=by rw[hq,Z3.pm]
   rw[V3.pM]at HA
   have HF:v.v0.t0+v.v1.t0+v.v2.t0=1:=by
    have:=congr_arg Z3.t0 hsum;simp only[V3.sum,Z3.po,Z3.pm]at this;linarith
   have Hr:2*(v.v0.t0^2+v.v1.t0^2+v.v2.t0^2 -
     Y 3*(v.v0.t0*v.v1.t0+v.v1.t0*v.v2.t0 +
      v.v2.t0*v.v0.t0)) =
     (2+Y 3)*(v.v0.t0^2+v.v1.t0^2+v.v2.t0^2) -
      Y 3*(v.v0.t0+v.v1.t0+v.v2.t0)^2:=by ring
   rw[HA,HF]at Hr
   have Hw:0<2+Y 3:=by positivity
   nlinarith only[Hr,Hw]
  have Hz:v.v0.pj^2+v.v1.pj^2+v.v2.pj^2=1:=by
   have Hy:(V3.qform v).pj=1:=by rw[hq,Z3.pu]
   rw[V3.pN]at Hy
   have HE:v.v0.pj+v.v1.pj+v.v2.pj=1:=by
    have:=congr_arg Z3.pj hsum;simp only[V3.sum,Z3.pw,Z3.pu]at this;linarith
   have Hr:2*(v.v0.pj^2+v.v1.pj^2+v.v2.pj^2 +
     Y 3*(v.v0.pj*v.v1.pj+v.v1.pj*v.v2.pj +
      v.v2.pj*v.v0.pj)) =
     (2-Y 3)*(v.v0.pj^2+v.v1.pj^2+v.v2.pj^2) +
      Y 3*(v.v0.pj+v.v1.pj+v.v2.pj)^2:=by ring
   rw[Hy,HE]at Hr
   have Hw:0<2-Y 3:=by nlinarith only[h3,Hd]
   nlinarith only[Hr,Hw]
  have hsum_int:v.v0.a^2+3*v.v0.b^2+(v.v1.a^2+3*v.v1.b^2) +
    (v.v2.a^2+3*v.v2.b^2)=1:=by
   have hR:((v.v0.a^2+3*v.v0.b^2+(v.v1.a^2+3*v.v1.b^2) +
     (v.v2.a^2+3*v.v2.b^2):ℤ):X)=1:=by
    push_cast
    have Hp:(v.v0.t0^2+v.v1.t0^2+v.v2.t0^2) +
      (v.v0.pj^2+v.v1.pj^2+v.v2.pj^2)=2:=by linarith
    have Hs:(v.v0.t0^2+v.v1.t0^2+v.v2.t0^2) +
      (v.v0.pj^2+v.v1.pj^2+v.v2.pj^2) =
      2*((v.v0.a:X)^2+Y 3^2*(v.v0.b:X)^2 +
       ((v.v1.a:X)^2+Y 3^2*(v.v1.b:X)^2) +
       ((v.v2.a:X)^2+Y 3^2*(v.v2.b:X)^2)):=by
     dsimp[Z3.t0,Z3.pj];ring
    rw[Hs,h3]at Hp;linarith
   exact_mod_cast hR
  have Ht:=pZ w
  have Hj:v.v0.b=0:=by
   have Hc:3*v.v0.b^2<=1:=by
    linarith[sq_nonneg v.v0.a,sq_nonneg v.v1.a,sq_nonneg v.v2.a,
     sq_nonneg v.v1.b,sq_nonneg v.v2.b,hsum_int]
   nlinarith only[Hc]
  have Hk:v.v1.b=0:=by
   have Hc:3*v.v1.b^2<=1:=by
    linarith[sq_nonneg v.v0.a,sq_nonneg v.v1.a,sq_nonneg v.v2.a,
     sq_nonneg v.v0.b,sq_nonneg v.v2.b,hsum_int]
   nlinarith only[Hc]
  have Hl:v.v2.b=0:=by
   have Hc:3*v.v2.b^2<=1:=by
    linarith[sq_nonneg v.v0.a,sq_nonneg v.v1.a,sq_nonneg v.v2.a,
     sq_nonneg v.v0.b,sq_nonneg v.v1.b,hsum_int]
   nlinarith only[Hc]
  have Hi:v.v0.a+v.v1.a+v.v2.a=1:=by
   have:=congr_arg Z3.a hsum;simp only[V3.sum,Z3.add,Z3.one]at this;linarith
  have Hh:v.v0.a^2+v.v1.a^2+v.v2.a^2=1:=by rw[Hj,Hk,Hl]at hsum_int;linarith
  fin_cases c
  ·
   have h0:=(Ht 0 0).1 rfl;have Ha:=(Ht 1 0).2 (by decide);have Hb:=(Ht 2 0).2 (by decide)
   have HH:v.v1=(pX w).get 1 0:=by rw[HJ];rfl
   have HI:v.v2=(pX w).get 2 0:=by rw[HJ];rfl
   rw[← HH]at Ha;rw[← HI]at Hb
   have Hf:v.v1.a=0:=p6 v.v1.a v.v0.a v.v2.a (by linarith[Hh]) Ha
   have Hg:v.v2.a=0:=p6 v.v2.a v.v0.a v.v1.a (by linarith[Hh]) Hb
   have He:v.v0.a=1:=by linarith
   rcases v with ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩⟩
   simp only at Hj Hk Hl He Hf Hg;simp only[M3.col,M3.get,M3.row,V3.get,M3.id,Z3.one,Z3.zero];rw[He,Hj,Hf,Hk,Hg,Hl]
  ·
   have h0:=(Ht 0 1).2 (by decide);have Ha:=(Ht 1 1).1 rfl;have Hb:=(Ht 2 1).2 (by decide)
   have HG:v.v0=(pX w).get 0 1:=by rw[HJ];rfl
   have HI:v.v2=(pX w).get 2 1:=by rw[HJ];rfl
   rw[← HG]at h0;rw[← HI]at Hb;have He:v.v0.a=0:=p6 v.v0.a v.v1.a v.v2.a Hh h0
   have Hg:v.v2.a=0:=p6 v.v2.a v.v0.a v.v1.a (by linarith[Hh]) Hb
   have Hf:v.v1.a=1:=by linarith
   rcases v with ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩⟩
   simp only at Hj Hk Hl He Hf Hg;simp only[M3.col,M3.get,M3.row,V3.get,M3.id,Z3.one,Z3.zero];rw[He,Hj,Hf,Hk,Hg,Hl]
  ·
   have h0:=(Ht 0 2).2 (by decide);have Ha:=(Ht 1 2).2 (by decide);have Hb:=(Ht 2 2).1 rfl
   have HG:v.v0=(pX w).get 0 2:=by rw[HJ];rfl
   have HH:v.v1=(pX w).get 1 2:=by rw[HJ];rfl
   rw[← HG]at h0;rw[← HH]at Ha;have He:v.v0.a=0:=p6 v.v0.a v.v1.a v.v2.a Hh h0
   have Hf:v.v1.a=0:=p6 v.v1.a v.v0.a v.v2.a (by linarith[Hh]) Ha
   have Hg:v.v2.a=1:=by linarith
   rcases v with ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩⟩
   simp only at Hj Hk Hl He Hf Hg;simp only[M3.col,M3.get,M3.row,V3.get,M3.id,Z3.one,Z3.zero];rw[He,Hj,Hf,Hk,Hg,Hl]
 have c0:=Ho 0;have c1:=Ho 1;have c2:=Ho 2
 rcases hM:pX w with ⟨⟨x00,x01,x02⟩,⟨x10,x11,x12⟩,⟨x20,x21,x22⟩⟩
 rw[hM]at c0 c1 c2;simp only[M3.col,M3.get,M3.row,V3.get,M3.id]at c0 c1 c2;obtain⟨rfl,rfl,rfl⟩:=V3.mk.inj c0;obtain⟨rfl,rfl,rfl⟩:=V3.mk.inj c1;obtain⟨rfl,rfl,rfl⟩:=V3.mk.inj c2;rfl
def p8(n lo hi:ℕ):ℕ->ℕ
 | 0 => lo
 | fuel+1 =>
  if hi<=lo+1 then lo
  else
   let mid:=(lo+hi)/2
   if mid*mid<=n then p8 n mid hi fuel else p8 n lo mid fuel
def p9(n:ℕ):ℕ:=p8 n 0 (min (n+1) (2^12)) 13
lemma ja(k fuel lo hi:ℕ) (He:lo<=k) (Hb:k<hi) (Hi:hi-lo<=2^fuel):
  p8 (k*k) lo hi fuel=k:=by
 induction fuel generalizing lo hi with
 | zero =>
  dsimp[p8]
  have:hi-lo<=1:=by simpa using Hi
  omega
 | succ f ih =>
  dsimp[p8]
  by_cases Hj:hi<=lo+1
  · rw[if_pos Hj];omega
  ·
   rw[if_neg Hj];let mid:=(lo+hi)/2
   have Hg:lo<= mid:=by omega
   have Hf:mid<hi:=by omega
   by_cases Hd:mid*mid<=k*k
   ·
    rw[if_pos Hd]
    have Hh:mid<=k:=by nlinarith only[Hd]
    refine ih mid hi Hh Hb ?_
    have Ha:2^(f+1)=2*2^f:=by ring
    omega
   ·
    rw[if_neg Hd]
    have Hc:k< mid:=by nlinarith only[Hd]
    refine ih lo mid He Hc ?_
    have Ha:2^(f+1)=2*2^f:=by ring
    omega
lemma jb(k:ℕ) (hk:k<2^12):p9 (k*k)=k:=by
 dsimp[p9]
 refine ja k 13 0 (min (k*k+1) (2^12)) (Nat.zero_le k) ?_ ?_
 · exact lt_min (by nlinarith only[]) hk
 · exact (min_le_right _ _).trans (by decide)
def jc(P Q:ℤ):List Z3:=
 if P<0 || Q % 2≠0 then []
 else
  let q:=Q/2;let disc:=P*P-3*Q*Q
  if disc<0 || disc % 5=2 || disc % 5=3 || disc % 7=3 || disc % 7=5 || disc % 7=6 then []
  else
   let d:=Int.ofNat (p9 disc.natAbs)
   if d*d≠disc then []
   else
    let forSdet (sdet:ℤ):List Z3:=
     if P+sdet<0 || (P+sdet) % 2≠0 then []
     else
      let u0:=Int.ofNat (p9 ((P+sdet)/2).natAbs)
      if u0=0 then
       if q≠0 || P % 3≠0 then []
       else
        let v0:=Int.ofNat (p9 (P/3).natAbs)
        [⟨0,v0⟩,⟨0,-v0⟩]
      else
       if q % u0≠0 then []
       else
        let v0:=q/u0
        [⟨u0,v0⟩,⟨-u0,-v0⟩]
    forSdet d ++ forSdet (-d)
lemma jd{u v P Q:ℤ}
  (h1:u^2+3*v^2=P) (h2:2*u*v=Q)
  (HJ:u.natAbs<2^12) (HO:v.natAbs<2^12)
  (Hr:(u^2-3*v^2).natAbs<2^12):
  (⟨u,v⟩:Z3)∈jc P Q:=by
 have He:0<=P:=by nlinarith only[h1,sq_nonneg u,sq_nonneg v]
 have Hm:Q % 2=0:=by rw[← h2,mul_assoc];omega
 have hq:Q/2=u*v:=by
  have:2*(u*v)=Q:=by linarith
  omega
 have Hv:P*P-3*Q*Q=(u^2-3*v^2)^2:=by rw[← h1,← h2];ring
 have Hw:0<=P*P-3*Q*Q:=by rw[Hv];exact sq_nonneg _
 have HH:∀ k:ℤ,k^2 % 5≠2∧k^2 % 5≠3∧k^2 % 7≠3∧k^2 % 7≠5∧k^2 % 7≠6:=by
  intro k
  have Ha:(List.range 5).all (fun r => r*r % 5 != 2 && r*r % 5 != 3)=true:=by decide
  have Hc:(List.range 7).all (fun r => r*r % 7 != 3 && r*r % 7 != 5 && r*r % 7 != 6)=true:=by decide
  have HA:(k % 5).toNat<5:=by omega
  have HC:(k % 7).toNat<7:=by omega
  have Hb:=(List.all_eq_true.1 Ha) _ (List.mem_range.2 HA);have Hd:=(List.all_eq_true.1 Hc) _ (List.mem_range.2 HC)
  have Hn:((k % 5).toNat:ℤ)=k % 5:=Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have Ho:((k % 7).toNat:ℤ)=k % 7:=Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have HF:k^2 % 5=((k % 5).toNat*(k % 5).toNat % 5:ℕ):=by rw[sq,Int.mul_emod,← Hn];norm_cast
  have HG:k^2 % 7=((k % 7).toNat*(k % 7).toNat % 7:ℕ):=by rw[sq,Int.mul_emod,← Ho];norm_cast
  simp only[Bool.and_eq_true,bne_iff_ne,ne_eq]at Hb Hd;omega
 have HB:=HH (u^2-3*v^2);let disc:=P*P-3*Q*Q;let d:ℤ:=Int.ofNat (p9 disc.natAbs)
 have Hu:disc.natAbs=(u^2-3*v^2).natAbs*(u^2-3*v^2).natAbs:=by
  have HD:disc=(u^2-3*v^2)*(u^2-3*v^2):=by dsimp[disc];rw[Hv,sq]
  rw[HD,Int.natAbs_mul]
 have Ht:d=((u^2-3*v^2).natAbs:ℤ):=by dsimp[d];rw[Hu,jb _ Hr]
 have Hq:d*d=disc:=by
  rw[Ht]
  have HD:((u^2-3*v^2).natAbs:ℤ)*((u^2-3*v^2).natAbs:ℤ) =
    (u^2-3*v^2)^2:=by
   rw[← Nat.cast_mul,← Int.natAbs_mul,← sq,Int.natAbs_of_nonneg (sq_nonneg _)]
  rw[HD];exact Hv.symm
 have Hs:u^2-3*v^2=d∨u^2-3*v^2 = -d:=by
  rw[Ht];exact Int.natAbs_eq_iff.1 rfl
 have Hz:∀ sdet:ℤ,u^2-3*v^2=sdet ->
   (⟨u,v⟩:Z3) ∈
    if P+sdet<0 || (P+sdet) % 2≠0 then []
    else
     let u0:=Int.ofNat (p9 ((P+sdet)/2).natAbs)
     if u0=0 then
      if Q/2≠0 || P % 3≠0 then []
      else
       let v0:=Int.ofNat (p9 (P/3).natAbs)
       [⟨0,v0⟩,⟨0,-v0⟩]
     else
      if (Q/2) % u0≠0 then []
      else
       let v0:=(Q/2)/u0
       [⟨u0,v0⟩,⟨-u0,-v0⟩]:=by
  intro sdet hs
  have Hi:P+sdet=2*u^2:=by linarith
  have Hj:¬ (P+sdet<0):=by linarith[sq_nonneg u]
  have Hk:¬ ((P+sdet) % 2≠0):=by omega
  rw[if_neg (by simp only[Hj,decide_false,Hk,Bool.or_self,Bool.false_eq_true,not_false_eq_true])]
  have Hx:((P+sdet)/2).natAbs=u.natAbs*u.natAbs:=by
   have Hy:(P+sdet)/2=u*u:=by rw[Hi,show 2*u^2=2*(u*u) by ring,Int.mul_ediv_cancel_left _ (by decide)]
   rw[Hy,Int.natAbs_mul]
  have HI:Int.ofNat (p9 ((P+sdet)/2).natAbs)=(u.natAbs:ℤ):=by rw[Hx,jb _ HJ];rfl
  dsimp only;rw[HI]
  by_cases hu:u=0
  ·
   subst hu
   have Hl:Q/2=0:=by rw[hq];simp only[zero_mul]
   have Hf:P=3*v^2:=by linarith
   have Hh:P % 3=0:=by rw[Hf];omega
   rw[if_pos (by simp only[Int.natAbs_zero,CharP.cast_eq_zero]),if_neg (by simp only[Hl,ne_eq,not_true_eq_false,decide_false,Hh,Bool.or_self,Bool.false_eq_true,not_false_eq_true])]
   have Hg:(P/3).natAbs=v.natAbs*v.natAbs:=by
    have Hy:P/3=v*v:=by rw[Hf,show 3*v^2=3*(v*v) by ring,Int.mul_ediv_cancel_left _ (by decide)]
    rw[Hy,Int.natAbs_mul]
   have HN:Int.ofNat (p9 (P/3).natAbs)=(v.natAbs:ℤ):=by rw[Hg,jb _ HO];rfl
   rw[HN]
   rcases Int.natAbs_eq v with HP | HP
   · rw[← HP];exact List.Mem.head _
   ·
    have HQ:(v.natAbs:ℤ) = -v:=by omega
    rw[HQ,neg_neg];exact List.Mem.tail _ (List.Mem.head _)
  ·
   have HK:(u.natAbs:ℤ)≠0:=by omega
   rw[if_neg HK]
   have HE:(Q/2) % (u.natAbs:ℤ)=0:=by
    rw[hq]
    rcases Int.natAbs_eq u with HM | HM
    · rw[← HM];exact Int.mul_emod_right u v
    · rw[show (u.natAbs:ℤ) = -u by omega,Int.emod_neg];exact Int.mul_emod_right u v
   rw[if_neg (by simpa using HE)]
   rcases Int.natAbs_eq u with HM | HM
   ·
    have HN:(Q/2)/(u.natAbs:ℤ)=v:=by rw[hq,← HM];exact Int.mul_ediv_cancel_left v hu
    rw[HN,← HM];exact List.Mem.head _
   ·
    have HL:(u.natAbs:ℤ) = -u:=by omega
    have HN:(Q/2)/(u.natAbs:ℤ) = -v:=by
     rw[hq,HL]
     have:u*v=(-u)*(-v):=by ring
     rw[this];exact Int.mul_ediv_cancel_left (-v) (by omega)
    rw[HN,HL,neg_neg,neg_neg];exact List.Mem.tail _ (List.Mem.head _)
 dsimp only[jc]
 rw[if_neg (by simp only[not_lt.2 He,decide_false,Hm,ne_eq,not_true_eq_false,Bool.or_self,Bool.false_eq_true,not_false_eq_true]),
  if_neg (by simp only[Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt];rw[Hv];exact⟨⟨⟨⟨⟨sq_nonneg _,HB.1⟩,HB.2.1⟩,HB.2.2.1⟩,HB.2.2.2.1⟩,HB.2.2.2.2⟩)]
 change (⟨u,v⟩:Z3)∈if d*d≠disc then [] else _;rw[if_neg (not_ne_iff.2 Hq)];rw[List.mem_append]
 rcases Hs with Hp | Hp
 · exact Or.inl (Hz d Hp)
 · exact Or.inr (Hz (-d) Hp)
def je(D w0:Z3) (diff:Z3):List V3:=
 if (D.a+diff.a) % 2≠0 || (D.b+diff.b) % 2≠0 then []
 else
  let w1:Z3:=⟨(D.a+diff.a)/2,(D.b+diff.b)/2⟩;let w2:=Z3.sub D w1;let v:V3:=⟨w0,w1,w2⟩
  if w1.a % 3≠0 && w2.a % 3≠0 &&
    (Z3.neg w0).l0 && (Z3.neg w1).l0 &&
    (Z3.neg w2).l0 &&
    V3.qform v == ⟨3,-3⟩ then [v]
  else []
def jf(S w0:Z3):Z3:=
 let D:=Z3.sub S w0;let S2:=Z3.mul S S;let rhs1:=Z3.add ⟨12,-12⟩ (Z3.mul ⟨0,2⟩ S2);let rhs2:=Z3.mul ⟨2,-1⟩ rhs1
 Z3.sub (Z3.sub rhs2 (Z3.mul D D)) (Z3.smul 2 (Z3.mul w0 w0))
def jg:List Z3:=[
 ⟨1,2⟩,⟨2,1⟩,⟨2,2⟩,⟨3,0⟩,⟨3,1⟩,⟨3,2⟩,⟨3,3⟩,⟨4,1⟩,⟨4,2⟩,⟨4,3⟩,⟨4,4⟩,
 ⟨5,2⟩,⟨5,3⟩,⟨5,4⟩,⟨6,2⟩,⟨6,3⟩,⟨6,4⟩,⟨6,5⟩,⟨7,3⟩,⟨7,4⟩,⟨7,5⟩,⟨8,3⟩,
 ⟨8,4⟩,⟨8,5⟩,⟨8,6⟩,⟨9,4⟩,⟨9,5⟩,⟨9,6⟩,⟨10,5⟩,⟨10,6⟩,⟨10,7⟩,⟨11,5⟩,
 ⟨11,6⟩,⟨11,7⟩,⟨11,8⟩,⟨12,6⟩,⟨12,7⟩,⟨13,6⟩
]
def jh:List Z3:=[
 ⟨-2,2⟩,⟨-2,3⟩,⟨-1,1⟩,⟨-1,2⟩,⟨-1,3⟩,⟨-1,4⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨1,3⟩,
 ⟨1,4⟩,⟨1,5⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩,⟨2,3⟩,⟨2,4⟩,⟨2,5⟩,⟨4,-2⟩,
 ⟨4,-1⟩,⟨4,0⟩,⟨4,1⟩,⟨4,2⟩,⟨4,3⟩,⟨4,4⟩,⟨4,5⟩,⟨4,6⟩,⟨5,-1⟩,⟨5,0⟩,
 ⟨5,1⟩,⟨5,2⟩,⟨5,3⟩,⟨5,4⟩,⟨5,5⟩,⟨5,6⟩,⟨5,7⟩,⟨7,0⟩,⟨7,1⟩,⟨7,2⟩,
 ⟨7,3⟩,⟨7,4⟩,⟨7,5⟩,⟨7,6⟩,⟨7,7⟩,⟨7,8⟩,⟨8,0⟩,⟨8,1⟩,⟨8,2⟩,⟨8,3⟩,
 ⟨8,4⟩,⟨8,5⟩,⟨8,6⟩,⟨8,7⟩,⟨8,8⟩,⟨8,9⟩,⟨10,2⟩,⟨10,3⟩,⟨10,4⟩,⟨10,5⟩,
 ⟨10,6⟩,⟨10,7⟩,⟨10,8⟩,⟨11,2⟩,⟨11,3⟩,⟨11,4⟩,⟨11,5⟩,⟨11,6⟩,⟨11,7⟩,
 ⟨11,8⟩,⟨13,3⟩,⟨13,4⟩,⟨13,5⟩,⟨13,6⟩,⟨14,4⟩,⟨14,5⟩,⟨14,6⟩,⟨16,5⟩
]
lemma ji{A B:ℕ} (hA:A<15) (hB:B<9)
  (h1:(Z3.sub ⟨(A:ℤ),(B:ℤ)⟩ (Z3.ph 3)).n0=true)
  (h2:(Z3.sub (Z3.ph 25) ⟨(A:ℤ),(B:ℤ)⟩).n0=true)
  (h3:(Z3.sub (Z3.ph 9)
   (Z3.mul (⟨(A:ℤ),(B:ℤ)⟩:Z3).conj (⟨(A:ℤ),(B:ℤ)⟩:Z3).conj)).n0=true):
  (⟨(A:ℤ),(B:ℤ)⟩:Z3)∈jg:=by
 have Hc:(List.range 15).all (fun A => (List.range 9).all fun B =>
   let S:Z3:=⟨(A:ℤ),(B:ℤ)⟩
   !((Z3.sub S (Z3.ph 3)).n0 &&
    (Z3.sub (Z3.ph 25) S).n0 &&
    (Z3.sub (Z3.ph 9) (Z3.mul S.conj S.conj)).n0) ||
   jg.any (· == S))=true:=by decide
 rw[List.all_eq_true]at Hc;have Ha:=Hc A (List.mem_range.2 hA);rw[List.all_eq_true]at Ha;have Hb:=Ha B (List.mem_range.2 hB)
 simp only[Bool.or_eq_true,h1,h2,h3,Bool.and_true,Bool.not_true,
  Bool.false_eq_true,false_or,List.any_eq_true,beq_iff_eq]at Hb
 obtain⟨_,hy,rfl⟩:=Hb;exact hy
lemma jj{i0 j0:ℕ} (hi:i0<20) (hj:j0<12)
  (hm:((i0:ℤ)-3) % 3≠0)
  (h1:(⟨(i0:ℤ)-3,(j0:ℤ)-2⟩:Z3).n0=true)
  (h2:(⟨(i0:ℤ)-3,(j0:ℤ)-2⟩:Z3).l0=false)
  (h3:(Z3.sub (Z3.ph 25) ⟨(i0:ℤ)-3,(j0:ℤ)-2⟩).n0=true)
  (h4:(Z3.sub (Z3.ph 64)
   (Z3.mul (⟨(i0:ℤ)-3,(j0:ℤ)-2⟩:Z3).conj
    (⟨(i0:ℤ)-3,(j0:ℤ)-2⟩:Z3).conj)).n0=true):
  (⟨(i0:ℤ)-3,(j0:ℤ)-2⟩:Z3)∈jh:=by
 have Hc:(List.range 20).all (fun i0 => (List.range 12).all fun j0 =>
   let a0:ℤ:=(i0:ℤ)-3;let w0:Z3:=⟨a0,(j0:ℤ)-2⟩
   !(a0 % 3≠0 && w0.n0 && !w0.l0 &&
    (Z3.sub (Z3.ph 25) w0).n0 &&
    (Z3.sub (Z3.ph 64) (Z3.mul w0.conj w0.conj)).n0) ||
   jh.any (· == w0))=true:=by decide
 rw[List.all_eq_true]at Hc;have Ha:=Hc i0 (List.mem_range.2 hi);rw[List.all_eq_true]at Ha;have Hb:=Ha j0 (List.mem_range.2 hj)
 simp only[Bool.or_eq_true,decide_eq_true hm,h1,h2,h3,h4,Bool.and_true,Bool.not_false,
  Bool.not_true,Bool.false_eq_true,false_or,List.any_eq_true,beq_iff_eq]at Hb
 obtain⟨_,hy,rfl⟩:=Hb;exact hy
def jk(S w0:Z3):List V3:=
 let D:=Z3.sub S w0;let RHS:=jf S w0
 (jc RHS.a RHS.b).flatMap (je D w0)
def jl(S:Z3):List V3:=
 jh.flatMap (jk S)
def jm:List V3:=
 jg.flatMap jl
def jn:List (List (Fin 3)):=
 [[],[0],[1],[2],[1,0],[2,0],[0,1],[2,1],[0,2],[1,2],
 [0,1,0],[2,1,0],[0,2,0],[1,2,0],[1,0,1],[2,0,1],
 [0,2,1],[1,2,1],[1,0,2],[2,0,2],[0,1,2],[2,1,2],
 [1,0,1,0],[2,0,2,0],[0,1,0,1],[2,1,2,1],[0,2,0,2],
 [1,2,1,2],[0,1,0,1,0],[0,2,0,2,0],[1,0,1,0,1],
 [1,2,1,2,1],[2,0,2,0,2],[2,1,2,1,2],[1,0,1,0,1,0],
 [2,0,2,0,2,0],[2,1,2,1,2,1]]
def jo:List V3:=[
 ⟨⟨1,0⟩,⟨1,0⟩,⟨1,0⟩⟩,⟨⟨-1,2⟩,⟨1,0⟩,⟨1,0⟩⟩,⟨⟨1,0⟩,⟨-1,2⟩,⟨1,0⟩⟩,
 ⟨⟨1,0⟩,⟨1,0⟩,⟨-1,2⟩⟩,⟨⟨-1,2⟩,⟨5,0⟩,⟨1,0⟩⟩,⟨⟨-1,2⟩,⟨1,0⟩,⟨5,0⟩⟩,
 ⟨⟨5,0⟩,⟨-1,2⟩,⟨1,0⟩⟩,⟨⟨1,0⟩,⟨-1,2⟩,⟨5,0⟩⟩,⟨⟨5,0⟩,⟨1,0⟩,⟨-1,2⟩⟩,
 ⟨⟨1,0⟩,⟨5,0⟩,⟨-1,2⟩⟩,⟨⟨1,4⟩,⟨5,0⟩,⟨1,0⟩⟩,⟨⟨-1,2⟩,⟨5,0⟩,⟨5,4⟩⟩,
 ⟨⟨1,4⟩,⟨1,0⟩,⟨5,0⟩⟩,⟨⟨-1,2⟩,⟨5,4⟩,⟨5,0⟩⟩,⟨⟨5,0⟩,⟨1,4⟩,⟨1,0⟩⟩,
 ⟨⟨5,0⟩,⟨-1,2⟩,⟨5,4⟩⟩,⟨⟨5,4⟩,⟨-1,2⟩,⟨5,0⟩⟩,⟨⟨1,0⟩,⟨1,4⟩,⟨5,0⟩⟩,
 ⟨⟨5,0⟩,⟨5,4⟩,⟨-1,2⟩⟩,⟨⟨5,0⟩,⟨1,0⟩,⟨1,4⟩⟩,⟨⟨5,4⟩,⟨5,0⟩,⟨-1,2⟩⟩,
 ⟨⟨1,0⟩,⟨5,0⟩,⟨1,4⟩⟩,⟨⟨1,4⟩,⟨7,2⟩,⟨1,0⟩⟩,⟨⟨1,4⟩,⟨1,0⟩,⟨7,2⟩⟩,
 ⟨⟨7,2⟩,⟨1,4⟩,⟨1,0⟩⟩,⟨⟨1,0⟩,⟨1,4⟩,⟨7,2⟩⟩,⟨⟨7,2⟩,⟨1,0⟩,⟨1,4⟩⟩,
 ⟨⟨1,0⟩,⟨7,2⟩,⟨1,4⟩⟩,⟨⟨5,4⟩,⟨7,2⟩,⟨1,0⟩⟩,⟨⟨5,4⟩,⟨1,0⟩,⟨7,2⟩⟩,
 ⟨⟨7,2⟩,⟨5,4⟩,⟨1,0⟩⟩,⟨⟨1,0⟩,⟨5,4⟩,⟨7,2⟩⟩,⟨⟨7,2⟩,⟨1,0⟩,⟨5,4⟩⟩,
 ⟨⟨1,0⟩,⟨7,2⟩,⟨5,4⟩⟩,⟨⟨5,4⟩,⟨5,4⟩,⟨1,0⟩⟩,⟨⟨5,4⟩,⟨1,0⟩,⟨5,4⟩⟩,
 ⟨⟨1,0⟩,⟨5,4⟩,⟨5,4⟩⟩
]
lemma jp:
  jn.map (fun w => (pX w).pP)=jo:=by
 decide
lemma jq:
  jm.all (fun v => jn.any (fun w => (pX w).pP == v))=true:=by
 have Ha:jm.all (fun v => jo.any (fun u => u == v))=true:=by decide
 rw[← jp]at Ha;simp only[List.any_map,Function.comp_def]at Ha;exact Ha
noncomputable section
def jr:List (Fin 3)->Z->Z
 | [],z => z
 | i :: w,z => qL i (jr w z)
def js:List (Fin 3)->Z->Z
 | [],z => z
 | i :: w,z => qX i (js w z)
lemma jt(w₁ w₂:List (Fin 3)) (z:Z):
  jr (w₁ ++ w₂) z=jr w₁ (jr w₂ z):=by
 induction w₁ with
 | nil => rfl
 | cons i w₁ ih => simp only[List.cons_append,jr,ih]
lemma ju(w₁ w₂:List (Fin 3)) (z:Z):
  js (w₁ ++ w₂) z=js w₁ (js w₂ z):=by
 induction w₁ with
 | nil => rfl
 | cons i w₁ ih => simp only[List.cons_append,js,ih]
lemma jv(w:List (Fin 3)) {z:Z} (hz:z∈ball (0:Z) 1):
  jr w z∈ball (0:Z) 1:=by
 induction w with
 | nil => exact hz
 | cons i w ih => exact qN ih
lemma jw(w:List (Fin 3)) {z:Z} (hz:z∈ball (0:Z) 1):
  jr w.reverse (jr w z)=z:=by
 induction w with
 | nil => rfl
 | cons i w ih =>
  simp only[List.reverse_cons,jt,jr];have Ha:jr w z∈ball (0:Z) 1:=jv w hz;rw[qO Ha,ih]
lemma jx(w:List (Fin 3)) (z:Z):
  js w.reverse (js w z)=z:=by
 induction w with
 | nil => rfl
 | cons i w ih =>
  simp only[List.reverse_cons,ju,js,q0,ih]
lemma jy(w:List (Fin 3)) {z u:Z} (hz:z∈ball (0:Z) 1) (hu:u∈ball (0:Z) 1):
  qR (jr w z) (jr w u)=qR z u:=by
 induction w with
 | nil => rfl
 | cons i w ih =>
  exact (qS (jv w hz) (jv w hu)).trans ih
lemma jz(w:List (Fin 3)) {z:Z} (hz:z∈ball (0:Z) 1) (r:Fin 3):
  Φ (jr w z) r =
   ((pX w).get r 0).t0*Φ z 0+((pX w).get r 1).t0*Φ z 1 +
    ((pX w).get r 2).t0*Φ z 2:=by
 induction w generalizing r with
 | nil =>
  fin_cases r <;> simp only[jr,Fin.zero_eta,Fin.isValue,M3.get,V3.get,M3.row,pX,M3.id,Z3.pm,one_mul,Z3.pl,zero_mul,add_zero,Fin.mk_one,zero_add,Fin.reduceFinMk]
 | cons i w ih =>
  have Ha:=jv w hz
  have hsum:∀ x:Z,Φ x 0+Φ x 1+Φ x 2-Φ x 0=Φ x 1+Φ x 2:=fun x => by ring
  have hsum1:∀ x:Z,Φ x 0+Φ x 1+Φ x 2-Φ x 1=Φ x 0+Φ x 2:=fun x => by ring
  have hsum2:∀ x:Z,Φ x 0+Φ x 1+Φ x 2-Φ x 2=Φ x 0+Φ x 1:=fun x => by ring
  change Φ (qL i (jr w z)) r=_
  rcases i with ⟨i,hi⟩;rcases r with ⟨r,hr⟩
  interval_cases i <;> interval_cases r
  ·
   change Φ (qL 0 (jr w z)) 0=_;rw[pe Ha,hsum,ih 0,ih 1,ih 2];simp only[M3.get,V3.get,M3.row,Fin.isValue,neg_add_rev,pX,M3.pH,Z3.po,Z3.pq,Z3.pr,Z3.pn];ring
  · change Φ (qL 0 (jr w z)) 1=_;rw[pf (by decide) Ha,ih 1];rfl
  · change Φ (qL 0 (jr w z)) 2=_;rw[pf (by decide) Ha,ih 2];rfl
  · change Φ (qL 1 (jr w z)) 0=_;rw[pf (by decide) Ha,ih 0];rfl
  ·
   change Φ (qL 1 (jr w z)) 1=_;rw[pe Ha,hsum1,ih 0,ih 1,ih 2];simp only[M3.get,V3.get,M3.row,Fin.isValue,neg_add_rev,pX,M3.pH,Z3.po,Z3.pq,Z3.pr,Z3.pn];ring
  · change Φ (qL 1 (jr w z)) 2=_;rw[pf (by decide) Ha,ih 2];rfl
  · change Φ (qL 2 (jr w z)) 0=_;rw[pf (by decide) Ha,ih 0];rfl
  · change Φ (qL 2 (jr w z)) 1=_;rw[pf (by decide) Ha,ih 1];rfl
  ·
   change Φ (qL 2 (jr w z)) 2=_;rw[pe Ha,hsum2,ih 0,ih 1,ih 2];simp only[M3.get,V3.get,M3.row,Fin.isValue,neg_add_rev,pX,M3.pH,Z3.po,Z3.pq,Z3.pr,Z3.pn];ring
lemma jA(w:List (Fin 3)) (r:Fin 3):
  Φ (jr w 0) r=((pX w).pP.get r).t0:=by
 rw[jz w (mem_ball_self one_pos) r,q7 0,q7 1,q7 2]
 fin_cases r <;> simp only[M3.get,V3.get,M3.row,mul_one,M3.pP,V3.sum,Z3.po] <;> ring
lemma jB(w:List (Fin 3)) {z:Z} (hz:z∈ball (0:Z) 1) (r:Fin 3):
  q5 (jr w z) r =
   ((pY w).get r 0).t0*q5 z 0+((pY w).get r 1).t0*q5 z 1 +
    ((pY w).get r 2).t0*q5 z 2:=by
 induction w generalizing r with
 | nil =>
  fin_cases r <;> simp only[jr,Fin.zero_eta,Fin.isValue,M3.get,V3.get,M3.row,pY,M3.id,Z3.pm,one_mul,Z3.pl,zero_mul,add_zero,Fin.mk_one,zero_add,Fin.reduceFinMk]
 | cons i w ih =>
  have Ha:=jv w hz;change q5 (qL i (jr w z)) r=_
  rcases i with ⟨i,hi⟩;rcases r with ⟨r,hr⟩
  interval_cases i <;> interval_cases r
  ·
   change q5 (qL 0 (jr w z)) 0=_;rw[pb Ha,ih 0];simp only[M3.get,V3.get,M3.row,Fin.isValue,neg_add_rev,pY,M3.pR,Z3.pq,neg_mul];ring
  ·
   change q5 (qL 0 (jr w z)) 1=_;rw[pc (by decide) Ha,ih 1,ih 0]
   simp only[M3.get,V3.get,M3.row,Fin.isValue,pY,M3.pR,Z3.po,Z3.pr,Z3.pn];ring
  ·
   change q5 (qL 0 (jr w z)) 2=_;rw[pc (by decide) Ha,ih 2,ih 0]
   simp only[M3.get,V3.get,M3.row,Fin.isValue,pY,M3.pR,Z3.po,Z3.pr,Z3.pn];ring
  ·
   change q5 (qL 1 (jr w z)) 0=_;rw[pc (by decide) Ha,ih 0,ih 1]
   simp only[M3.get,V3.get,M3.row,Fin.isValue,pY,M3.pR,Z3.po,Z3.pr,Z3.pn];ring
  ·
   change q5 (qL 1 (jr w z)) 1=_;rw[pb Ha,ih 1];simp only[M3.get,V3.get,M3.row,Fin.isValue,neg_add_rev,pY,M3.pR,Z3.pq,neg_mul];ring
  ·
   change q5 (qL 1 (jr w z)) 2=_;rw[pc (by decide) Ha,ih 2,ih 1]
   simp only[M3.get,V3.get,M3.row,Fin.isValue,pY,M3.pR,Z3.po,Z3.pr,Z3.pn];ring
  ·
   change q5 (qL 2 (jr w z)) 0=_;rw[pc (by decide) Ha,ih 0,ih 2]
   simp only[M3.get,V3.get,M3.row,Fin.isValue,pY,M3.pR,Z3.po,Z3.pr,Z3.pn];ring
  ·
   change q5 (qL 2 (jr w z)) 1=_;rw[pc (by decide) Ha,ih 1,ih 2]
   simp only[M3.get,V3.get,M3.row,Fin.isValue,pY,M3.pR,Z3.po,Z3.pr,Z3.pn];ring
  ·
   change q5 (qL 2 (jr w z)) 2=_;rw[pb Ha,ih 2];simp only[M3.get,V3.get,M3.row,Fin.isValue,neg_add_rev,pY,M3.pR,Z3.pq,neg_mul];ring
lemma jC{z:Z} (hz:z∈ball (0:Z) 1) (i:Fin 3):0<Φ z i:=by
 have h3:Y 3^2=3:=qc;have He:0<R2*(1-W z):=mul_pos qu (sub_pos.2 (qm hz))
 have Hj:Φ z i*(R2*(1-W z)) =
   R2*((1+W z) +
    (2*(6*Y 3-10)*tR)*(z*T (qy i)).re):=by
  have hsum:=q8 hz
  have Hh:W (z-qH i)-R2 =
    W z+1-2*tR*(z*T (qy i)).re:=by
   have hc:=qI i
   have Hl:(z*T (qH i)).re=tR*(z*T (qy i)).re:=by simp only[qH,map_mul,conj_ofReal,mul_re,ofReal_re,conj_re,ofReal_im,conj_im,mul_neg,zero_mul,neg_zero,sub_zero,mul_im,add_zero,sub_neg_eq_add];ring
   have Hi:W (z-qH i) =
     W z+W (qH i)-2*(z*T (qH i)).re:=by
    simp only[normSq_apply,sub_re,sub_im,mul_re,
     conj_re,conj_im]
    ring
   rw[Hi,hc,Hl];dsimp[R2];ring
  have Hb:R2=3*(1+Y 3)/2:=qt
  have Hg:(1+Y 3)*(6*Y 3-10)=2*(4-2*Y 3):=by linear_combination 6*h3
  dsimp[Φ];rw[hsum]
  have Hf:q5 z i*(R2*(1-W z)) =
    -3*(W (z-qH i)-R2):=by
   dsimp[q5];rw[div_mul_cancel₀ _ He.ne']
  have hsum_mul:(-9*(1+W z)/(R2*(1-W z))) *
    (R2*(1-W z)) = -9*(1+W z):=by
   rw[div_mul_cancel₀ _ He.ne']
  have hc:3*(1+Y 3)/2*(2*(6*Y 3-10)*tR) =
    6*(4-2*Y 3)*tR:=by linear_combination 3*tR*Hg
  calc ((4-2*Y 3)*q5 z i +
        (Y 3-3)/2*(-9*(1+W z)/(R2*(1-W z)))) *
        (R2*(1-W z))
      = (4-2*Y 3)*(q5 z i*(R2*(1-W z))) +
        (Y 3-3)/2*((-9*(1+W z)/(R2*(1-W z))) *
          (R2*(1-W z))):=by ring
    _=(4-2*Y 3)*(-3*(W z+1-2*tR*(z*T (qy i)).re)) +
        (Y 3-3)/2*(-9*(1+W z)):=by rw[Hf,Hh,hsum_mul]
    _=(3*(1+Y 3)/2)*(1+W z) +
        (6*(4-2*Y 3)*tR)*(z*T (qy i)).re:=by ring
    _=(3*(1+Y 3)/2)*(1+W z) +
        (3*(1+Y 3)/2*(2*(6*Y 3-10)*tR))*(z*T (qy i)).re:=by
        rw[hc]
    _=R2*((1+W z)+(2*(6*Y 3-10)*tR)*(z*T (qy i)).re):=by rw[Hb];ring
 have Hd:(2*(6*Y 3-10)*tR)^2=48*Y 3-80:=by
  rw[show (2*(6*Y 3-10)*tR)^2=4*(6*Y 3-10)^2*tR^2 by ring,
   qr]
  nlinarith only[h3]
 have Hc:(2*(6*Y 3-10)*tR)^2<4:=by
  rw[Hd]
  have:Y 3<7/4:=by rw[Real.sqrt_lt' (by norm_num)];norm_num
  linarith
 have Hm : |(z*T (qy i)).re| <= ‖z‖:=by
  calc |(z*T (qy i)).re| <= ‖z*T (qy i)‖:=abs_re_le_norm _
    _=‖z‖*‖qy i‖:=by rw[norm_mul,norm_conj]
    _=‖z‖:=by rw[qz,mul_one]
 have Hk:0<1+W z+(2*(6*Y 3-10)*tR)*(z*T (qy i)).re:=by
  have h1:‖z‖<1:=by simpa[mem_ball,dist_zero_right] using hz
  have Hh:W z=‖z‖^2:=(Complex.sq_norm z).symm
  have h2 : |(2*(6*Y 3-10)*tR)*(z*T (qy i)).re| <=
    |2*(6*Y 3-10)*tR| * ‖z‖:=by
   rw[abs_mul];exact mul_le_mul_of_nonneg_left Hm (abs_nonneg _)
  have Ha : |2*(6*Y 3-10)*tR| < 2:=by nlinarith only[sq_abs (2*(6*Y 3-10)*tR),Hc]
  have h4:(1-‖z‖)^2>0:=sq_pos_of_pos (sub_pos.2 h1);nlinarith only[abs_le.1 h2,norm_nonneg z,h1,Hh,Ha]
 nlinarith only[qu,He,Hj,Hk]
lemma jD:InjOn Φ (ball (0:Z) 1):=by
 intro z hz u hu Hr
 have Hg:∀ i:Fin 3,q5 z i=q5 u i:=fun i => by
  rw[pa,pa,Hr]
 have Hi:W z=W u:=by
  have h1:(1+W z)/(1-W z) =
    (1+W u)/(1-W u):=by
   rw[← q9 hz,← q9 hu,Hr]
  have Ho:1-W z≠0:=(sub_pos.2 (qm hz)).ne';have Hn:1-W u≠0:=(sub_pos.2 (qm hu)).ne';rw[div_eq_div_iff Ho Hn]at h1;linarith
 have Hf:∀ i:Fin 3,W (z-qH i)=W (u-qH i):=by
  intro i;have hi:=Hg i;dsimp[q5]at hi;rw[Hi]at hi
  have He:R2*(1-W u)≠0:=
   mul_ne_zero qu.ne' (sub_pos.2 (qm hu)).ne'
  have:=mul_right_cancel₀ (inv_ne_zero He) (by simpa[div_eq_mul_inv] using hi)
  linarith
 have Hm:∀ i:Fin 3,(z*T (qH i)).re=(u*T (qH i)).re:=by
  intro i
  have Hj:∀ x:Z,W (x-qH i) =
    W x+W (qH i)-2*(x*T (qH i)).re:=by
   intro x;simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im];ring
  have:=Hf i;rw[Hj z,Hj u,Hi]at this;linarith
 have Hk:=Hm 0;have Hl:=Hm 1
 have Hb:qH 0=(-tR:X):=by simp only[qH,qy,mul_neg,mul_one,ofReal_neg]
 have Hq:z.re=u.re:=by
  have h0:(z*T (qH 0)).re = -tR*z.re:=by rw[Hb];simp only[ofReal_neg,map_neg,conj_ofReal,mul_neg,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_mul,neg_inj];ring
  have Ha:(u*T (qH 0)).re = -tR*u.re:=by rw[Hb];simp only[ofReal_neg,map_neg,conj_ofReal,mul_neg,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_mul,neg_inj];ring
  rw[h0,Ha]at Hk;exact mul_left_cancel₀ (neg_ne_zero.2 qq.ne') Hk
 have Hp:z.im=u.im:=by
  have Hd:(qH 1).re=tR/2:=by simp only[qH,Fin.isValue,mul_re,ofReal_re,qD,one_div,ofReal_im,zero_mul,sub_zero];ring
  have Hc:(qH 1).im=tR*(Y 3/2):=by simp only[qH,Fin.isValue,mul_im,ofReal_re,qE,ofReal_im,zero_mul,add_zero]
  have Ho:(z*T (qH 1)).re=z.re*(tR/2)+z.im*(tR*(Y 3/2)):=by simp only[mul_re,conj_re,conj_im,Hd,Hc];ring
  have Hn:(u*T (qH 1)).re=u.re*(tR/2)+u.im*(tR*(Y 3/2)):=by simp only[mul_re,conj_re,conj_im,Hd,Hc];ring
  rw[Ho,Hn,Hq]at Hl
  have Hh:tR*(Y 3/2)≠0:=mul_ne_zero qq.ne' (by positivity)
  exact mul_right_cancel₀ Hh (by linarith)
 exact Complex.ext Hq Hp
lemma jE(v:V3) (hq:V3.qform v=⟨3,-3⟩):
  v.v0.pj^2<=64∧v.v1.pj^2<=64∧v.v2.pj^2<=64:=by
 have h3:Y 3^2=3:=qc;have Ha:0<Y 3:=qd
 have Hg:(V3.qform v).pj=3+3*Y 3:=by rw[hq];simp only[Z3.pj,Int.cast_ofNat,Int.reduceNeg,Int.cast_neg,neg_mul,sub_neg_eq_add]
 rw[V3.pN]at Hg
 have Hc:v.v0.pj^2+v.v1.pj^2+v.v2.pj^2 +
   Y 3*(v.v0.pj*v.v1.pj+v.v1.pj*v.v2.pj +
    v.v2.pj*v.v0.pj) =
   (1-Y 3/2)*(v.v0.pj^2+v.v1.pj^2+v.v2.pj^2) +
    (Y 3/2)*(v.v0.pj+v.v1.pj+v.v2.pj)^2:=by ring
 have He:0<=(Y 3/2)*(v.v0.pj+v.v1.pj+v.v2.pj)^2:=by positivity
 have Hb:(1-Y 3/2)*(v.v0.pj^2+v.v1.pj^2+v.v2.pj^2) <=
   3+3*Y 3:=by linarith[Hg,Hc,He]
 have Hf:0<2-Y 3:=by nlinarith only[h3,Ha]
 have Hd:v.v0.pj^2+v.v1.pj^2+v.v2.pj^2<=30+18*Y 3:=by nlinarith only[Hb,h3,Hf]
 have Hh:Y 3<17/9:=by rw[Real.sqrt_lt' (by norm_num)];norm_num
 refine⟨?_,?_,?_⟩ <;> nlinarith only[sq_nonneg v.v0.pj,sq_nonneg v.v1.pj,
  sq_nonneg v.v2.pj,Hd,Hh]
lemma jF(v:V3) (hq:V3.qform v=⟨3,-3⟩):
  Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)=jf v.sum v.v0:=by
 have h3:Y 3^2=3:=qc;have Ha:0<Y 3:=qd
 have Hj:(Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)).t0 =
   (jf v.sum v.v0).t0:=by
  have Hn:(V3.qform v).t0=3-3*Y 3:=by rw[hq];simp only[Z3.t0,Int.cast_ofNat,Int.reduceNeg,Int.cast_neg,neg_mul];ring
  have Hd:v.sum.t0=v.v0.t0+v.v1.t0+v.v2.t0:=by simp only[V3.sum,Z3.po];ring
  have Hf:(⟨12,-12⟩:Z3).t0=12-12*Y 3:=by dsimp[Z3.t0];push_cast;ring
  have Hg:(⟨0,2⟩:Z3).t0=2*Y 3:=by dsimp[Z3.t0];push_cast;ring
  have Hh:(⟨2,-1⟩:Z3).t0=2-Y 3:=by dsimp[Z3.t0];push_cast;ring
  have Hc:(jf v.sum v.v0).t0 =
    (2-Y 3)*(12-12*Y 3+2*Y 3*v.sum.t0^2) -
     (v.sum.t0-v.v0.t0)^2-2*v.v0.t0^2:=by
   dsimp only[jf]
   simp only[Z3.pp,Z3.po,Z3.pr,Z3.ps,
    Hf,Hg,Hh]
   ring
  rw[Hc,Hd];rw[V3.pM]at Hn
  have Hl:(2-Y 3)*(2+Y 3)=1:=by linear_combination -h3
  have Hm:4*(v.v0.t0^2+v.v1.t0^2+v.v2.t0^2 -
    Y 3*(v.v0.t0*v.v1.t0+v.v1.t0*v.v2.t0+v.v2.t0*v.v0.t0)) =
    (2+Y 3)*(2*v.v0.t0^2+(v.v1.t0+v.v2.t0)^2 +
     (v.v1.t0-v.v2.t0)^2) -
     2*Y 3*(v.v0.t0+v.v1.t0+v.v2.t0)^2:=by ring
  rw[Hn]at Hm
  have Hk:12-12*Y 3+2*Y 3*(v.v0.t0+v.v1.t0+v.v2.t0)^2 =
    (2+Y 3)*(2*v.v0.t0^2+(v.v1.t0+v.v2.t0)^2 +
     (v.v1.t0-v.v2.t0)^2):=by linarith
  rw[Hk,← mul_assoc,Hl,one_mul,Z3.pr,Z3.pp];ring
 have Hi:(Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)).pj =
   (jf v.sum v.v0).pj:=by
  have Ho:(V3.qform v).pj=3+3*Y 3:=by rw[hq];simp only[Z3.pj,Int.cast_ofNat,Int.reduceNeg,Int.cast_neg,neg_mul,sub_neg_eq_add]
  rw[V3.pN]at Ho
  have He:v.sum.pj=v.v0.pj+v.v1.pj+v.v2.pj:=by simp only[V3.sum,Z3.pw];ring
  have Hf:(⟨12,-12⟩:Z3).pj=12+12*Y 3:=by dsimp[Z3.pj];push_cast;ring
  have Hg:(⟨0,2⟩:Z3).pj = -2*Y 3:=by dsimp[Z3.pj];push_cast;ring
  have Hh:(⟨2,-1⟩:Z3).pj=2+Y 3:=by dsimp[Z3.pj];push_cast;ring
  have Hb:(jf v.sum v.v0).pj =
    (2+Y 3)*(12+12*Y 3-2*Y 3*v.sum.pj^2) -
     (v.sum.pj-v.v0.pj)^2-2*v.v0.pj^2:=by
   dsimp only[jf]
   simp only[Z3.px,Z3.pw,Z3.pz,Z3.py,
    Hf,Hg,Hh]
   ring
  rw[Hb,He,Z3.pz,Z3.px]
  have Hl:(2+Y 3)*(2-Y 3)=1:=by linear_combination -h3
  have Hm:4*(v.v0.pj^2+v.v1.pj^2+v.v2.pj^2 +
    Y 3*(v.v0.pj*v.v1.pj+v.v1.pj*v.v2.pj +
     v.v2.pj*v.v0.pj)) =
    (2-Y 3)*(2*v.v0.pj^2+(v.v1.pj+v.v2.pj)^2 +
     (v.v1.pj-v.v2.pj)^2) +
     2*Y 3*(v.v0.pj+v.v1.pj+v.v2.pj)^2:=by ring
  rw[Ho]at Hm
  have Hk:12+12*Y 3-2*Y 3*(v.v0.pj+v.v1.pj+v.v2.pj)^2 =
    (2-Y 3)*(2*v.v0.pj^2+(v.v1.pj+v.v2.pj)^2 +
     (v.v1.pj-v.v2.pj)^2):=by linarith
  rw[Hk,← mul_assoc,Hl,one_mul];ring
 have ha:(Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)).a=(jf v.sum v.v0).a:=by
  have:((Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)).a:X) =
    ((jf v.sum v.v0).a:X):=by
   dsimp[Z3.t0]at Hj;dsimp[Z3.pj]at Hi;linarith
  exact_mod_cast this
 have hb:(Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)).b=(jf v.sum v.v0).b:=by
  have:((Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2)).b:X)*Y 3 =
    ((jf v.sum v.v0).b:X)*Y 3:=by
   dsimp[Z3.t0]at Hj;dsimp[Z3.pj]at Hi;linarith
  exact_mod_cast mul_right_cancel₀ Ha.ne' this
 rcases hm:Z3.mul (Z3.sub v.v1 v.v2) (Z3.sub v.v1 v.v2) with ⟨ma,mb⟩
 rcases hr:jf v.sum v.v0 with ⟨ra,rb⟩
 rw[hm,hr]at ha hb;simp only at ha hb;rw[ha,hb]
lemma jG{x:Z3} (Hf:0<x.t0) (Hg:x.t0<=25)
  (Hh:(-8:X)<=x.pj∧x.pj<=8):
  (-20:ℤ)<=x.a∧x.a<=20∧(-15:ℤ)<=x.b∧x.b<=15:=by
 have He:17/10<Y 3:=qf
 have ha:(2:X)*x.a=x.t0+x.pj:=by simp only[Z3.t0,Z3.pj,add_add_sub_cancel];ring
 have hb:(2:X)*x.b*Y 3=x.t0-x.pj:=by simp only[Z3.t0,Z3.pj,add_sub_sub_cancel];ring
 have Hb:(-21:ℤ)<x.a:=by exact_mod_cast (by linarith[Hf,Hh.1,ha]:(-21:X)<x.a)
 have Ha:x.a<(21:ℤ):=by exact_mod_cast (by linarith[Hg,Hh.2,ha]:(x.a:X)<21)
 have Hd:(-16:ℤ)<x.b:=by exact_mod_cast (by nlinarith only[He,Hf,Hh.2,hb]:(-16:X)<x.b)
 have Hc:x.b<(16:ℤ):=by exact_mod_cast (by nlinarith only[He,Hg,Hh.1,hb]:(x.b:X)<16)
 omega
lemma jH(diff RHS:Z3) (Hk:Z3.mul diff diff=RHS)
  (Hb : -40<=diff.a∧diff.a<=40) (He : -30<=diff.b∧diff.b<=30):
  diff∈jc RHS.a RHS.b:=by
 have Ha:diff.a^2+3*diff.b^2=RHS.a:=by
  have h0:=congr_arg Z3.a Hk
  dsimp[Z3.mul]at h0;linarith[show diff.a^2=diff.a*diff.a by ring,
   show diff.b^2=diff.b*diff.b by ring]
 have Hd:2*diff.a*diff.b=RHS.b:=by
  have h0:=congr_arg Z3.b Hk;dsimp[Z3.mul]at h0;linarith
 have Hh:diff.a.natAbs<2^12:=by omega
 have Hi:diff.b.natAbs<2^12:=by omega
 have Hj:(diff.a^2-3*diff.b^2).natAbs<2^12:=by
  have Hc:diff.a^2<=40^2:=by nlinarith only[Hb]
  have Hf:diff.b^2<=30^2:=by nlinarith only[He]
  have Hg:(-4096:ℤ)<diff.a^2-3*diff.b^2∧diff.a^2-3*diff.b^2<4096:=by constructor <;> nlinarith only[Hc,Hf,sq_nonneg diff.a,sq_nonneg diff.b]
  omega
 exact jd Ha Hd Hh Hi Hj
lemma jI(w:List (Fin 3))
  (hS:(pX w).pP.sum.t0<=25):
  (pX w).pP∈jm:=by
 set v:=(pX w).pP;set S:=v.sum
 have Vk:∀ i:Fin 3,0<(v.get i).t0:=fun i => by
  rw[← jA w i];exact jC (jv w (mem_ball_self one_pos)) i
 have Vb:0<v.v0.t0:=Vk 0;have Vg:0<v.v1.t0:=Vk 1;have Vj:0<v.v2.t0:=Vk 2;have h3:Y 3^2=3:=qc;have Hg:0<Y 3:=qd
 have Ho:3<=S.t0:=by
  have hsum:=q9 (jv w (mem_ball_self one_pos));have HV:0<=W (jr w 0):=normSq_nonneg _;have HW:0<1-W (jr w 0):=sub_pos.2 (qm (jv w (mem_ball_self one_pos)))
  have HN:1<=(1+W (jr w 0))/(1-W (jr w 0)):=by rw[le_div_iff₀ HW];linarith
  have H0:S.t0=Φ (jr w 0) 0+Φ (jr w 0) 1+Φ (jr w 0) 2:=by
   simp only[S,V3.sum,Z3.po]
   change ((pX w).pP.get 0).t0 +
     (((pX w).pP.get 1).t0+((pX w).pP.get 2).t0)=_
   rw[← jA w 0,← jA w 1,← jA w 2];ring
  rw[H0];linarith[hsum,HN]
 have hq:V3.qform v=⟨3,-3⟩:=p3 w
 have HX:(V3.qform v).pj=3+3*Y 3:=by rw[hq];simp only[Z3.pj,Int.cast_ofNat,Int.reduceNeg,Int.cast_neg,neg_mul,sub_neg_eq_add]
 have Hv:S.pj^2<=9:=by
  rw[V3.pN]at HX
  have HZ:S.pj=v.v0.pj+v.v1.pj+v.v2.pj:=by simp only[Z3.pj,V3.sum,Z3.add,Int.cast_add,S];ring
  have HO:6*(3+3*Y 3) =
    2*(1+Y 3)*S.pj^2 +
     (2-Y 3)*((v.v0.pj-v.v1.pj)^2 +
      (v.v1.pj-v.v2.pj)^2+(v.v2.pj-v.v0.pj)^2):=by
   rw[HZ,← HX];ring
  have HU:0<=(2-Y 3)*((v.v0.pj-v.v1.pj)^2 +
    (v.v1.pj-v.v2.pj)^2+(v.v2.pj-v.v0.pj)^2):=
   mul_nonneg (by nlinarith only[h3,Hg]) (by positivity)
  have Hc:0<2*(1+Y 3):=by positivity
  nlinarith only[HO,HU,Hc]
 have HK:=jE v hq;have Va:v.v0.pj^2<=64:=HK.1;have Vf:v.v1.pj^2<=64∧v.v2.pj^2<=64:=⟨HK.2.1,HK.2.2⟩
 have Hu : -3<=S.pj∧S.pj<=3:=by constructor <;> nlinarith only[Hv]
 have H9 : -8<=v.v0.pj∧v.v0.pj<=8:=by constructor <;> nlinarith only[Va]
 have H6:v.v0.t0<=25:=by
  have Hm:S.t0=v.v0.t0+v.v1.t0+v.v2.t0:=by simp only[V3.sum,Z3.po,S];ring
  linarith[Vg,Vj,Hm,hS]
 have Hj:0<=S.a∧S.a<=14:=by
  have HC:(2:X)*S.a=S.t0+S.pj:=by simp only[Z3.t0,Z3.pj,add_add_sub_cancel];ring
  constructor
  ·
   have:(-1:ℤ)<S.a:=by exact_mod_cast (by linarith[Ho,Hu.1,HC]:(-1:X)<S.a)
   omega
  ·
   have:(S.a:X)<15:=by linarith[hS,Hu.2,HC]
   have:S.a<15:=by exact_mod_cast this
   omega
 have Hk:0<=S.b∧S.b<=8:=by
  have HJ:(2:X)*S.b*Y 3=S.t0-S.pj:=by simp only[Z3.t0,Z3.pj,add_sub_sub_cancel];ring
  constructor
  ·
   have Hr:0<=(S.b:X)*Y 3:=by linarith[Ho,Hu.2,HJ]
   have Hs:(0:X)<=S.b:=nonneg_of_mul_nonneg_left Hr Hg;exact_mod_cast Hs
  ·
   have:(S.b:X)*Y 3<=14:=by linarith[hS,Hu.1,HJ]
   have HY:17/10<Y 3:=qf
   have:(S.b:X)<9:=by nlinarith only[HY,this]
   have:S.b<9:=by exact_mod_cast this
   omega
 have Hw : -3<=v.v0.a∧v.v0.a<=16:=by
  have HC:(2:X)*v.v0.a=v.v0.t0+v.v0.pj:=by simp only[Z3.t0,Z3.pj,add_add_sub_cancel];ring
  constructor
  ·
   have:(-4:X)<v.v0.a:=by linarith[Vb,H9.1,HC]
   have : -4<v.v0.a:=by exact_mod_cast this
   omega
  ·
   have:(v.v0.a:X)<17:=by linarith[H6,H9.2,HC]
   have:v.v0.a<17:=by exact_mod_cast this
   omega
 have HE : -2<=v.v0.b∧v.v0.b<=9:=by
  have HJ:(2:X)*v.v0.b*Y 3=v.v0.t0-v.v0.pj:=by simp only[Z3.t0,Z3.pj,add_sub_sub_cancel];ring
  have HY:17/10<Y 3:=qf;constructor
  ·
   have : -(8:X)<2*v.v0.b*Y 3:=by linarith only[Vb,H9.2,HJ]
   have:(-3:X)<v.v0.b:=by nlinarith only[HY,this]
   have : -3<v.v0.b:=by exact_mod_cast this
   omega
  ·
   have:2*(v.v0.b:X)*Y 3<=33:=by linarith only[H6,H9.1,HJ]
   have:(v.v0.b:X)<10:=by nlinarith only[HY,this]
   have:v.v0.b<10:=by exact_mod_cast this
   omega
 have HQ:=pZ w
 have HD:∀ i:Fin 3,(v.get i).a % 3≠0:=by
  have hadd_mod:∀ x y z:ℤ,x % 3≠0->y % 3=0->z % 3=0->(x+y+z) % 3≠0:=by intro x y z hx hy hz;omega
  intro i
  have hsum_a:(v.get i).a =
    ((pX w).get i 0).a+((pX w).get i 1).a+((pX w).get i 2).a:=by
   fin_cases i <;> simp only[V3.get,M3.pP,V3.sum,Z3.add,M3.get,M3.row,v] <;> ring
  rw[hsum_a]
  rcases i with ⟨i,hi⟩
  interval_cases i
  ·
   have h0:=(HQ 0 0).1 rfl;have h1:=(HQ 0 1).2 (by decide);have h2:=(HQ 0 2).2 (by decide)
   change (((pX w).get 0 0).a+((pX w).get 0 1).a+((pX w).get 0 2).a) % 3≠0;exact hadd_mod _ _ _ h0 h1 h2
  ·
   have h0:=(HQ 1 0).2 (by decide);have h1:=(HQ 1 1).1 rfl;have h2:=(HQ 1 2).2 (by decide)
   change (((pX w).get 1 0).a+((pX w).get 1 1).a+((pX w).get 1 2).a) % 3≠0
   rw[show ((pX w).get 1 0).a+((pX w).get 1 1).a+((pX w).get 1 2).a =
     ((pX w).get 1 1).a+((pX w).get 1 0).a+((pX w).get 1 2).a by ring]
   exact hadd_mod _ _ _ h1 h0 h2
  ·
   have h0:=(HQ 2 0).2 (by decide);have h1:=(HQ 2 1).2 (by decide);have h2:=(HQ 2 2).1 rfl
   change (((pX w).get 2 0).a+((pX w).get 2 1).a+((pX w).get 2 2).a) % 3≠0
   rw[show ((pX w).get 2 0).a+((pX w).get 2 1).a+((pX w).get 2 2).a =
     ((pX w).get 2 2).a+((pX w).get 2 0).a+((pX w).get 2 1).a by ring]
   exact hadd_mod _ _ _ h2 h0 h1
 let D:=Z3.sub S v.v0;let RHS:=jf S v.v0;let diff:=Z3.sub v.v1 v.v2;have HM:Z3.mul diff diff=RHS:=jF v hq
 have Hn:S.t0=v.v0.t0+v.v1.t0+v.v2.t0:=by simp only[V3.sum,Z3.po,S];ring
 have Ve:v.v1.t0<=25:=by linarith[Vb,Vj,Hn,hS]
 have Vi:v.v2.t0<=25:=by linarith[Vb,Vg,Hn,hS]
 have Vd : -20<=v.v1.a∧v.v1.a<=20 ∧ -20<=v.v2.a∧v.v2.a<=20 ∧
   -15<=v.v1.b∧v.v1.b<=15 ∧ -15<=v.v2.b∧v.v2.b<=15:=by
  have Hb : -8<=v.v1.pj∧v.v1.pj<=8:=by constructor <;> nlinarith only[Vf.1]
  have Hf : -8<=v.v2.pj∧v.v2.pj<=8:=by constructor <;> nlinarith only[Vf.2]
  have Ha:=jG Vg Ve Hb;have He:=jG Vj Vi Hf;exact⟨Ha.1,Ha.2.1,He.1,He.2.1,Ha.2.2.1,Ha.2.2.2,He.2.2.1,He.2.2.2⟩
 have HP:diff∈jc RHS.a RHS.b:=
  jH diff RHS HM
   (by dsimp[diff,Z3.sub];omega) (by dsimp[diff,Z3.sub];omega)
 have HL:v∈je D v.v0 diff:=by
  have Hh:D.a+diff.a=2*v.v1.a:=by simp only[Z3.sub,V3.sum,Z3.add,add_sub_cancel_left,add_add_sub_cancel,D,S,diff];ring
  have Hi:D.b+diff.b=2*v.v1.b:=by simp only[Z3.sub,V3.sum,Z3.add,add_sub_cancel_left,add_add_sub_cancel,D,S,diff];ring
  have Vn:(⟨(D.a+diff.a)/2,(D.b+diff.b)/2⟩:Z3)=v.v1:=by rw[Hh,Hi];rcases Vc:v.v1 with ⟨a1,b1⟩;simp only;congr 1 <;> omega
  have Vo:Z3.sub D v.v1=v.v2:=by
   have Hd:(Z3.sub D v.v1).a=v.v2.a:=by simp only[Z3.sub,V3.sum,Z3.add,add_sub_cancel_left,D,S]
   have He:(Z3.sub D v.v1).b=v.v2.b:=by simp only[Z3.sub,V3.sum,Z3.add,add_sub_cancel_left,D,S]
   rcases hz:Z3.sub D v.v1 with ⟨da,db⟩
   rcases Vh:v.v2 with ⟨va,vb⟩
   rw[hz,Vh]at Hd He;simp only at Hd He;rw[Hd,He]
  have Hz:v.v1.a % 3≠0:=HD 1
  have HA:(D.a+diff.a)/2 % 3≠0:=by omega
  have HB:v.v2.a % 3≠0:=HD 2
  have HR:(Z3.neg v.v0).l0=true:=by rw[Z3.pF,Z3.pq];linarith[Vk 0]
  have HS:(Z3.neg v.v1).l0=true:=by rw[Z3.pF,Z3.pq];linarith[Vk 1]
  have HT:(Z3.neg v.v2).l0=true:=by rw[Z3.pF,Z3.pq];linarith[Vk 2]
  have Vl:(⟨v.v0,v.v1,v.v2⟩:V3)=v:=rfl;dsimp only[je]
  rw[if_neg (by simp only[Bool.or_eq_true,decide_eq_true_eq,ne_eq,not_or,not_not];exact⟨by omega,by omega⟩)]
  simp only[Vn,Vo,Vl]
  rw[if_pos (by simp only[ne_eq,HA,not_false_eq_true,decide_true,HB,Bool.and_self,HR,HS,HT,hq,Int.reduceNeg,BEq.rfl])]
  simp only[List.mem_cons,List.not_mem_nil,or_false]
 have Vm:v.v0∈jh:=by
  have Hy:v.v0.a % 3≠0:=HD 0
  have H8:v.v0.n0=true:=by rw[Z3.pD];exact (Vk 0).le
  have H7:v.v0.l0=false:=by rw[Bool.eq_false_iff,ne_eq,Z3.pF];linarith[Vk 0]
  have H3:(Z3.sub (Z3.ph 25) v.v0).n0=true:=by rw[Z3.pD,Z3.pp,Z3.pk];push_cast;linarith[H6]
  have H4:(Z3.sub (Z3.ph 64) (Z3.mul v.v0.conj v.v0.conj)).n0=true:=by
   rw[Z3.pD,Z3.pp,Z3.pk,Z3.pr,← Z3.pt];push_cast;linarith[Va]
  have Hx:((v.v0.a+3).toNat:ℤ)-3=v.v0.a:=by omega
  have HF:((v.v0.b+2).toNat:ℤ)-2=v.v0.b:=by omega
  have H5:(⟨((v.v0.a+3).toNat:ℤ)-3,((v.v0.b+2).toNat:ℤ)-2⟩:Z3)=v.v0:=by rw[Hx,HF]
  rw[← H5]
  exact jj (by exact_mod_cast (by omega:((v.v0.a+3).toNat:ℤ)<20))
   (by exact_mod_cast (by omega:((v.v0.b+2).toNat:ℤ)<12))
   (by rw[Hx];exact Hy) (by rw[Hx,HF];exact H8)
   (by rw[Hx,HF];exact H7) (by rw[Hx,HF];exact H3)
   (by rw[Hx,HF];exact H4)
 have Hp:S∈jg:=by
  have HG:(Z3.sub S (Z3.ph 3)).n0=true:=by rw[Z3.pD,Z3.pp,Z3.pk];push_cast;linarith[Ho]
  have HH:(Z3.sub (Z3.ph 25) S).n0=true:=by rw[Z3.pD,Z3.pp,Z3.pk];push_cast;linarith[hS]
  have HI:(Z3.sub (Z3.ph 9) (Z3.mul S.conj S.conj)).n0=true:=by
   rw[Z3.pD,Z3.pp,Z3.pk,Z3.pr,← Z3.pt];push_cast;linarith[Hv]
  have Hq:(S.a.toNat:ℤ)=S.a:=Int.toNat_of_nonneg Hj.1;have Ht:(S.b.toNat:ℤ)=S.b:=Int.toNat_of_nonneg Hk.1
  have Hl:(⟨(S.a.toNat:ℤ),(S.b.toNat:ℤ)⟩:Z3)=S:=by
   rcases S with ⟨sa,sb⟩;simp only at Hj Hk
   exact congrArg₂ Z3.mk (Int.toNat_of_nonneg Hj.1) (Int.toNat_of_nonneg Hk.1)
  rw[← Hl]
  exact ji (by exact_mod_cast (by omega:(S.a.toNat:ℤ)<15))
   (by exact_mod_cast (by omega:(S.b.toNat:ℤ)<9))
   (by rw[Hl];exact HG) (by rw[Hl];exact HH) (by rw[Hl];exact HI)
 have H1:v∈jk S v.v0:=
  List.mem_flatMap.2 ⟨diff,HP,HL⟩
 have H2:v∈jl S:=
  List.mem_flatMap.2 ⟨v.v0,Vm,H1⟩
 exact List.mem_flatMap.2 ⟨S,Hp,H2⟩
lemma Z3.eq_one_of_toReal_eq_one {x:Z3} (hx:x.t0=1):x=Z3.one:=by
 have h3:Y 3^2=3:=qc
 have Hl:(1-x.a)^2=3*x.b^2:=by
  have hR:((1-x.a:ℤ):X)^2=((3*x.b^2:ℤ):X):=by
   push_cast
   have h1:(x.b:X)*Y 3=1-(x.a:X):=by dsimp[Z3.t0]at hx;linarith
   calc (1-(x.a:X))^2=((x.b:X)*Y 3)^2:=by rw[h1]
     _=3*(x.b:X)^2:=by nlinarith only[h3]
  exact_mod_cast hR
 have Hb:x.b=0:=by
  have Hj:∀ n m:ℕ,m^2=3*n^2->n=0:=by
   intro n
   induction n using Nat.strong_induction_on with
   | _ n ih =>
    intro m hm
    by_cases hn:n=0
    · exact hn
    ·
     have Hf:3 ∣ m:=by
      have hd:(m % 3)^2 % 3=0:=by
       have:m^2 % 3=0:=by omega
       simpa[Nat.pow_mod] using this
      have Hc:m % 3<3:=Nat.mod_lt _ (Nat.zero_lt_succ 2)
      interval_cases Hg:m % 3
      · exact Nat.dvd_of_mod_eq_zero Hg
      · simp only[one_pow,Nat.one_mod,one_ne_zero]at hd
      · simp only[Nat.reducePow,Nat.reduceMod,one_ne_zero]at hd
     obtain⟨m',rfl⟩:=Hf
     have Hi:3 ∣ n:=by
      have Hd:3*m'^2=n^2:=by linarith
      have hd:(n % 3)^2 % 3=0:=by
       have:n^2 % 3=0:=by omega
       simpa[Nat.pow_mod] using this
      have Hc:n % 3<3:=Nat.mod_lt _ (Nat.zero_lt_succ 2)
      interval_cases Hg:n % 3
      · exact Nat.dvd_of_mod_eq_zero Hg
      · simp only[one_pow,Nat.one_mod,one_ne_zero]at hd
      · simp only[Nat.reducePow,Nat.reduceMod,one_ne_zero]at hd
     obtain⟨n',rfl⟩:=Hi
     have Hc:n'<3*n':=by omega
     have He:m'^2=3*n'^2:=by linarith
     have Hh:=ih n' Hc m' He;omega
  have Hk:(1-x.a).natAbs^2=3*x.b.natAbs^2:=by
   have:((1-x.a).natAbs^2:ℤ)=(3*x.b.natAbs^2:ℤ):=by simpa[Int.natAbs_sq] using Hl
   exact_mod_cast this
  have:=Hj x.b.natAbs (1-x.a).natAbs Hk;omega
 have Ha:x.a=1:=by
  rw[Hb]at Hl;nlinarith only[Hl]
 rcases x with ⟨xa,xb⟩
 simp only at Ha Hb;subst Ha Hb;rfl
lemma Z3.toReal_inj {x y:Z3} (h:x.t0=y.t0):x=y:=by
 have h1:(Z3.add (Z3.sub x y) Z3.one).t0=1:=by rw[Z3.po,Z3.pp,Z3.pm,h];ring
 have Ha:=Z3.eq_one_of_toReal_eq_one h1
 rcases x with ⟨xa,xb⟩;rcases y with ⟨ya,yb⟩
 simp only[Z3.add,Z3.sub,Z3.one,Z3.mk.injEq]at Ha
 exact congrArg₂ Z3.mk (by omega) (by omega)
lemma jJ{w₁ w₂:List (Fin 3)}
  (Hb:(pX w₁).pP=(pX w₂).pP):
  ∀ z∈ball (0:Z) 1,jr w₁ z=jr w₂ z:=by
 intro z hz;let u:=w₂.reverse ++ w₁
 have He:(pX u).pP=V3.pG:=by
  have Hc:jr u 0=0:=by
   simp only[u,jt]
   have h0:jr w₁ 0=jr w₂ 0:=by
    apply jD (jv w₁ (mem_ball_self one_pos))
     (jv w₂ (mem_ball_self one_pos))
    funext r
    rw[jA,jA,Hb]
   rw[h0,jw w₂ (mem_ball_self one_pos)]
  have Hi:∀ r:Fin 3,(pX u).pP.get r=Z3.one:=by
   intro r;apply Z3.eq_one_of_toReal_eq_one
   rw[← jA u r,Hc,q7 r]
  have h0:=Hi 0;have h1:=Hi 1;have h2:=Hi 2
  rcases hv:(pX u).pP with ⟨a0,a1,a2⟩
  rw[hv]at h0 h1 h2;simp only[V3.get]at h0 h1 h2;rw[h0,h1,h2];rfl
 have Hf:pX u=M3.id:=p7 u He
 have Hg:jr u z=z:=by
  apply jD (jv u hz) hz
  funext r
  rw[jz u hz r,Hf]
  fin_cases r <;> simp only[M3.get,V3.get,M3.row,M3.id,Z3.pm,Fin.isValue,one_mul,Z3.pl,zero_mul,add_zero,Fin.zero_eta,zero_add,Fin.mk_one,Fin.reduceFinMk]
 have Hh:jr u z=jr w₂.reverse (jr w₁ z):=by simp only[jt,u]
 rw[Hh]at Hg;have Hd:=congr_arg (jr w₂) Hg
 have Ha:jr w₂ (jr w₂.reverse (jr w₁ z))=jr w₁ z:=by
  have hr:=jw w₂.reverse (jv w₁ hz);simpa[List.reverse_reverse] using hr
 rw[Ha]at Hd;exact Hd
lemma jK(w:List (Fin 3))
  (hS:Φ (jr w 0) 0+Φ (jr w 0) 1+Φ (jr w 0) 2<=25):
  ∃ w₀∈jn,∀ z∈ball (0:Z) 1,jr w z=jr w₀ z:=by
 have Hb:(pX w).pP.sum.t0<=25:=by
  simp only[V3.sum,Z3.po]
  change ((pX w).pP.get 0).t0 +
    (((pX w).pP.get 1).t0+((pX w).pP.get 2).t0)<=25
  rw[← jA w 0,← jA w 1,← jA w 2];linarith
 have He:=jI w Hb;have Hc:=jq;rw[List.all_eq_true]at Hc;have Ha:=Hc _ He;rw[List.any_eq_true]at Ha;obtain⟨w₀,Hf,Hd⟩:=Ha;simp only[beq_iff_eq]at Hd;exact⟨w₀,Hf,jJ Hd.symm⟩
def jL(z:Z):X:=(1+W z)/(1-W z)
lemma jM{z:Z} (hz:z∈ball (0:Z) 1):1<=jL z:=by
 have h1:0<1-W z:=sub_pos.2 (qm hz);have Ha:0<=W z:=normSq_nonneg z;dsimp[jL];rw[le_div_iff₀ h1];linarith
lemma jN{z w:Z} (hz:z∈ball (0:Z) 1) (hw:w∈ball (0:Z) 1)
  (Ha:W z<=W w):jL z<=jL w:=by
 have Hc:0<1-W z:=sub_pos.2 (qm hz);have Hb:0<1-W w:=sub_pos.2 (qm hw);dsimp[jL];rw[div_le_div_iff₀ Hc Hb];nlinarith only[Ha]
lemma jO{z:Z} (hz:z∈ball (0:Z) 1):
  jL z=(Φ z 0+Φ z 1+Φ z 2)/3:=
 (q9 hz).symm
def jP:X:=(1+σ^2)/(1-σ^2)
lemma jQ:jP=1+2*Y 3/3:=by
 dsimp[jP];rw[qo];have h3:Y 3^2=3:=qc
 have Hb:3-Y 3≠0:=by nlinarith only[h3]
 have Hc:1+(Y 3-1)/2=(1+Y 3)/2:=by ring
 have Ha:1-(Y 3-1)/2=(3-Y 3)/2:=by ring
 rw[Hc,Ha,div_div_div_cancel_right₀ two_ne_zero];field_simp[Hb];linear_combination 2*h3
lemma jR:1<=jP:=by rw[jQ];have:0<Y 3:=qd;linarith
lemma jS:3*(2*jP^2-1)<=25:=by
 rw[jQ];have h3:Y 3^2=3:=qc
 have Ha:Y 3<=7/4:=by rw[Real.sqrt_le_left (by norm_num)];norm_num
 have Hb:3*(2*(1+2*Y 3/3)^2-1)=11+8*Y 3:=by ring_nf;rw[h3];ring
 rw[Hb];linarith
lemma jT{x:Z} (hx:x∈T0):‖x‖<=σ:=by
 have Hz:‖x‖<1:=by simpa[mem_ball,dist_zero_right] using hx.1
 have h3:Y 3^2=3:=qc;let u0:X:=(x*T (qy 0)).re;let u1:X:=(x*T (qy 1)).re;let u2:X:=(x*T (qy 2)).re
 have Hw:u0 = -x.re:=by simp only[mul_re,Fin.isValue,conj_re,qB,mul_neg,mul_one,conj_im,qC,neg_zero,mul_zero,sub_zero,u0]
 have Hx:u1=x.re/2+x.im*(Y 3/2):=by
  simp only[u1,mul_re,conj_re,conj_im,qD,qE];ring
 have Hy:u2=x.re/2-x.im*(Y 3/2):=by
  simp only[u2,mul_re,conj_re,conj_im,qF,qG];ring
 have hsum:u0+u1+u2=0:=by rw[Hw,Hx,Hy];ring
 have Hv:u0^2+u1^2+u2^2=3/2*W x:=by
  rw[Hw,Hx,Hy,normSq_apply];linear_combination (x.im^2/2)*h3
 let m:X:=max u0 (max u1 u2);have Hk:u0<= m:=le_max_left _ _;have Hl:u1<= m:=le_trans (le_max_left _ _) (le_max_right _ _);have Hm:u2<= m:=le_trans (le_max_right _ _) (le_max_right _ _)
 have Hs:0<=(m-u0)*(m-u1)+(m-u1)*(m-u2)+(m-u2)*(m-u0):=by nlinarith only[sub_nonneg.2 Hk,sub_nonneg.2 Hl,sub_nonneg.2 Hm]
 have Ho:‖x‖^2<=4*m^2:=by
  rw[Complex.sq_norm]
  have hsum2:(u0+u1+u2)^2=0:=by rw[hsum];exact zero_pow two_ne_zero
  have Hg:(u0+u1+u2)^2=u0^2+u1^2+u2^2+2*(u0*u1+u1*u2+u2*u0):=by ring
  have Hh:(m-u0)*(m-u1)+(m-u1)*(m-u2)+(m-u2)*(m-u0) =
    3*m^2-2*m*(u0+u1+u2)+(u0*u1+u1*u2+u2*u0):=by ring
  rw[hsum]at Hh;linarith only[hsum2,Hg,Hh,Hs,Hv]
 have Hn:0<= m:=by linarith only[Hk,Hl,Hm,hsum]
 have HA:‖x‖<=2*m:=by nlinarith only[norm_nonneg x,Hn,Ho]
 have hex:∃ i:Fin 3,(x*T (qy i)).re=m:=by
  rcases le_total u1 u2 with Hd | Hf
  ·
   rcases le_total u0 u2 with Hb | He
   ·
    refine⟨2,?_⟩
    change u2=m;simp only[max_eq_right Hd,max_eq_right Hb,m]
   ·
    refine⟨0,?_⟩
    change u0=m;simp only[max_eq_right Hd,max_eq_left He,m]
  ·
   rcases le_total u0 u1 with Ha | Hc
   ·
    refine⟨1,?_⟩
    change u1=m;simp only[max_eq_left Hf,max_eq_right Ha,m]
   ·
    refine⟨0,?_⟩
    change u0=m;simp only[max_eq_left Hf,max_eq_left Hc,m]
 obtain⟨i,hi⟩:=hex;have Hu:=hx.2 i
 have Hp:W (x-qH i) =
   W x+tR^2-2*tR*(x*T (qy i)).re:=by
  have Ht:(x*T (qH i)).re=tR*(x*T (qy i)).re:=by simp only[qH,map_mul,conj_ofReal,mul_re,ofReal_re,conj_re,ofReal_im,conj_im,mul_neg,zero_mul,neg_zero,sub_zero,mul_im,add_zero,sub_neg_eq_add];ring
  have Hq:W (x-qH i) =
    W x+W (qH i)-2*(x*T (qH i)).re:=by
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im];ring
  rw[Hq,qI,Ht];ring
 rw[Hp,hi]at Hu
 have Hr:0<=‖x‖^2-tR*‖x‖+1:=by
  have:W x=‖x‖^2:=(Complex.sq_norm x).symm;dsimp[R2]at Hu;nlinarith only[qq,HA,this,Hu]
 have Hi:(σ-‖x‖)*(1/σ-‖x‖)=‖x‖^2-tR*‖x‖+1:=by dsimp[tR];field_simp[qn.ne'];ring
 have Hj:0<1/σ-‖x‖:=by
  have:1<1/σ:=by rw[lt_div_iff₀ qn,one_mul];exact qp
  linarith
 nlinarith only[Hr,Hi,Hj]
lemma jU{x:Z} (hx:x∈T0):jL x<=jP:=by
 have Ha:W x<=σ^2:=by
  rw[← Complex.sq_norm]
  exact sq_le_sq' (by linarith[norm_nonneg x,qn]) (jT hx)
 have Hc:0<1-σ^2:=sub_pos.2 (by nlinarith only[qn,qp])
 have Hb:0<1-W x:=sub_pos.2 (qm hx.1);dsimp[jL,jP];rw[div_le_div_iff₀ Hb Hc];nlinarith only[Ha]
lemma jV{p z:Z} (hp:p∈ball (0:Z) 1) (hz:z∈ball (0:Z) 1)
  {M:X} (Hg:1<=M) (Hz:jL z<=M) (hd:1+2*qR p z<=M):
  jL p<=2*M^2-1:=by
 by_cases Hw:‖p‖<=‖z‖
 ·
  have Hn:W p<=W z:=by
   rw[← Complex.sq_norm,← Complex.sq_norm]
   exact sq_le_sq' (by linarith[norm_nonneg p,norm_nonneg z]) Hw
  have h1:jL p<=M:=(jN hp hz Hn).trans Hz;nlinarith only[Hg,h1]
 ·
  push Not at Hw;set u:=‖p‖;set v:=‖z‖;have Hu:0<=u:=norm_nonneg p;have Hx:0<=v:=norm_nonneg z
  have Hv:u<1:=by simpa[u,mem_ball,dist_zero_right] using hp
  have Hy:v<1:=by simpa[v,mem_ball,dist_zero_right] using hz
  have Hr:W p=u^2:=(Complex.sq_norm p).symm;have HA:W z=v^2:=(Complex.sq_norm z).symm
  have Ha:0<1-u^2:=by nlinarith only[Hu,Hv]
  have Hc:0<1-v^2:=by nlinarith only[Hx,Hy]
  have Hj:0<(1-u^2)*(1-v^2):=mul_pos Ha Hc;let Dmin:X:=((1+u^2)*(1+v^2)-4*u*v)/((1-u^2)*(1-v^2))
  have Hd:1<=Dmin:=by dsimp[Dmin];rw[le_div_iff₀ Hj];nlinarith only[sq_nonneg (u-v)]
  have Hf:Dmin<=1+2*qR p z:=by
   have Ht:(u-v)^2<=W (p-z):=by
    rw[← Complex.sq_norm (p-z)];have h1 : |u-v| <= ‖p-z‖:=abs_norm_sub_norm_le p z;rw[← sq_abs (u-v)]
    exact sq_le_sq' (by linarith[abs_nonneg (u-v)]) h1
   have h1:1+2*qR p z =
     ((1-u^2)*(1-v^2)+2*W (p-z))/((1-u^2)*(1-v^2)):=by
    dsimp[qR];rw[Hr,HA];field_simp[Hj.ne']
   rw[h1];dsimp[Dmin];rw[div_le_div_iff₀ Hj Hj];nlinarith only[Ht,Hj]
  have He:Dmin<=M:=Hf.trans hd
  have Hl:0<=jL p-jL z*Dmin:=by
   dsimp[jL,Dmin];rw[Hr,HA]
   have Ho:(1+u^2)/(1-u^2) -
     (1+v^2)/(1-v^2)*(((1+u^2)*(1+v^2)-4*u*v)/((1-u^2)*(1-v^2))) =
     4*v*(u-v)*(1-u*v)/((1-u^2)*(1-v^2)^2):=by
    field_simp[Ha.ne',Hc.ne'];ring
   rw[Ho]
   have Hb:0<1-u*v:=by nlinarith only[Hu,Hv,Hx,Hy]
   have Hp:0<=4*v*(u-v)*(1-u*v):=by positivity [Hx,sub_pos.2 Hw,Hb]
   exact div_nonneg Hp (mul_nonneg Ha.le (sq_nonneg (1-v^2)))
  have Hm:(jL p-jL z*Dmin)^2=(jL z^2-1)*(Dmin^2-1):=by
   dsimp[jL,Dmin];rw[Hr,HA];field_simp[Ha.ne',Hc.ne'];ring
  have Hi:1<=jL z:=jM hz
  have Hh:0<=M^2-1:=by nlinarith only[Hg]
  have Hs:(jL p-jL z*Dmin)^2<=(M^2-1)^2:=by
   rw[Hm]
   have h1:0<=jL z^2-1:=by nlinarith only[Hi]
   have h2:jL z^2-1<=M^2-1:=by nlinarith only[Hi,Hz]
   have h3:0<=Dmin^2-1:=by nlinarith only[Hd]
   have h4:Dmin^2-1<=M^2-1:=by nlinarith only[Hd,He]
   calc (jL z^2-1)*(Dmin^2-1)
       <= (M^2-1)*(Dmin^2-1):=mul_le_mul_of_nonneg_right h2 h3
     _<=(M^2-1)*(M^2-1):=mul_le_mul_of_nonneg_left h4 Hh
     _=(M^2-1)^2:=(sq _).symm
  have Hk:jL p-jL z*Dmin<=M^2-1:=
   (sq_le_sq₀ Hl Hh).1 Hs
  have Hq:jL z*Dmin<=M^2:=
   (mul_le_mul Hz He (by linarith only[Hd]) (by linarith only[Hg])).trans_eq (sq M).symm
  linarith only[Hk,Hq]
lemma jW{w:List (Fin 3)} {z x:Z}
  (hz:z∈T0) (hx:x∈T0) (He:jr w z=x):
  ∃ w₀∈jn,∀ u∈ball (0:Z) 1,jr w u=jr w₀ u:=by
 have hp:jr w 0∈ball (0:Z) 1:=jv w (mem_ball_self one_pos)
 have Hd:1+2*qR (jr w 0) x=jL z:=by
  rw[← He,jy w (mem_ball_self one_pos) hz.1];dsimp[qR,jL];simp only[zero_sub,normSq_neg,normSq_zero,sub_zero,one_mul];have Hg:1-W z≠0:=(sub_pos.2 (qm hz.1)).ne';field_simp[Hg];ring
 have Ha:jL x<=jP:=jU hx;have Hb:jL z<=jP:=jU hz;have Hc:1+2*qR (jr w 0) x<=jP:=Hd ▸ Hb
 have Hf:jL (jr w 0)<=2*jP^2-1:=
  jV hp hx.1 jR Ha Hc
 have Hh:Φ (jr w 0) 0+Φ (jr w 0) 1+Φ (jr w 0) 2<=25:=by
  have h1:(Φ (jr w 0) 0+Φ (jr w 0) 1+Φ (jr w 0) 2)/3=jL (jr w 0):=
   (jO hp).symm
  linarith[jS]
 exact jK w Hh
def jX(K:ℕ):Finset Z3:=
 ((Finset.Icc (-(K:ℤ)) (K:ℤ)) ×ˢ (Finset.Icc (-(K:ℤ)) (K:ℤ))).image
  fun p => ⟨p.1,p.2⟩
def jY(K:ℕ):Finset V3:=
 ((jX K) ×ˢ ((jX K) ×ˢ (jX K))).image
  fun t => ⟨t.1,t.2.1,t.2.2⟩
lemma jZ{x:Z3} {B:X} (K:ℕ)
  (hK:(3*max B 0+8)/2<=(K:X))
  (Hi:0<x.t0) (Hj:x.t0<=3*max B 0)
  (Hk:(-8:X)<=x.pj∧x.pj<=8):
  x∈jX K:=by
 have Hh:(1:X)<=Y 3:=qe.le
 have ha:(2:X)*x.a=x.t0+x.pj:=by simp only[Z3.t0,Z3.pj,add_add_sub_cancel];ring
 have hb:(2:X)*x.b*Y 3=x.t0-x.pj:=by simp only[Z3.t0,Z3.pj,add_sub_sub_cancel];ring
 have Hc : |(x.a:X)| <= (K:X):=by rw[abs_le];constructor <;> linarith[Hi,Hj,Hk.1,Hk.2,ha,hK]
 have He : |(x.b:X)| <= (K:X):=by
  have Hg : |(x.b:X)| * Y 3<=(K:X):=by
   have h1 : |(2:X)*x.b*Y 3| <= 3*max B 0+8:=by rw[hb,abs_le];constructor <;> linarith[Hi,Hj,Hk.1,Hk.2]
   have Ha:(0:X)<Y 3:=qd;rw[abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos Ha]at h1;linarith
  have Hb:0<=(K:X):=Nat.cast_nonneg K;nlinarith only[Hh,abs_nonneg (x.b:X),Hg,Hb]
 have Hd : -(K:ℤ)<=x.a∧x.a<=(K:ℤ):=by rw[abs_le]at Hc;exact⟨by exact_mod_cast Hc.1,by exact_mod_cast Hc.2⟩
 have Hf : -(K:ℤ)<=x.b∧x.b<=(K:ℤ):=by rw[abs_le]at He;exact⟨by exact_mod_cast He.1,by exact_mod_cast He.2⟩
 dsimp[jX];rw[Finset.mem_image]
 refine⟨(x.a,x.b),Finset.mem_product.2 ⟨Finset.mem_Icc.2 Hd,Finset.mem_Icc.2 Hf⟩,?_⟩
 cases x;rfl
lemma j1(B:X):
  ∃ F:Finset (List (Fin 3)),∀ w:List (Fin 3),
   jL (jr w 0)<=B->∃ w₀∈F,∀ z∈ball (0:Z) 1,jr w z=jr w₀ z:=by
 classical
 let K:ℕ:=Nat.ceil ((3*max B 0+8)/2)+1
 have hK:(3*max B 0+8)/2<=(K:X):=
  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
 let pick:V3->List (Fin 3):=fun v =>
  if h:∃ w:List (Fin 3),(pX w).pP=v then h.choose else []
 refine⟨(jY K).image pick,fun w hw => ?_⟩
 have hp:jr w 0∈ball (0:Z) 1:=jv w (mem_ball_self one_pos)
 have Hh:Φ (jr w 0) 0+Φ (jr w 0) 1+Φ (jr w 0) 2<=3*max B 0:=by
  have h1:(Φ (jr w 0) 0+Φ (jr w 0) 1+Φ (jr w 0) 2)/3=jL (jr w 0):=
   (jO hp).symm
  linarith[le_max_left B 0]
 have Hg:∀ r:Fin 3,((pX w).pP.get r)∈jX K:=by
  intro r
  have He:0<((pX w).pP.get r).t0:=by rw[← jA w r];exact jC hp r
  have Hc:((pX w).pP.get r).t0<=3*max B 0:=by
   have h0:0<Φ (jr w 0) 0:=jC hp 0;have h1:0<Φ (jr w 0) 1:=jC hp 1;have h2:0<Φ (jr w 0) 2:=jC hp 2;rw[← jA w r]
   fin_cases r <;> dsimp <;> linarith
  have hc:=jE (pX w).pP (p3 w)
  have Hb:(-8:X)<=((pX w).pP.get r).pj ∧
    ((pX w).pP.get r).pj<=8:=by
   have Hf:((pX w).pP.get r).pj^2<=64:=by
    fin_cases r
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
   exact abs_le.1 (by nlinarith only[sq_abs ((pX w).pP.get r).pj,Hf])
  exact jZ K hK He Hc Hb
 have Ha:(pX w).pP∈jY K:=by
  dsimp[jY];rw[Finset.mem_image]
  refine⟨((pX w).pP.v0,((pX w).pP.v1,(pX w).pP.v2)),?_,?_⟩
  · exact Finset.mem_product.2 ⟨Hg 0,Finset.mem_product.2 ⟨Hg 1,Hg 2⟩⟩
  · cases (pX w).pP;rfl
 refine⟨pick (pX w).pP,Finset.mem_image_of_mem pick Ha,?_⟩
 have hex:∃ w':List (Fin 3),(pX w').pP=(pX w).pP:=⟨w,rfl⟩
 have Hd:(pX (pick (pX w).pP)).pP=(pX w).pP:=by dsimp[pick];rw[dif_pos hex];exact hex.choose_spec
 exact jJ Hd.symm
lemma j2(z:Z) (hz:z∈ball (0:Z) 1):
  ∃ w:List (Fin 3),jr w z∈T0:=by
 let B:X:=2*(jL z)^2-1;obtain⟨F,hF⟩:=j1 B;let S:Finset (List (Fin 3)):=F.filter fun w => W (jr w z)<=W z
 have Ha:jL (jr [] 0)<=B:=by
  have Hu:1<=jL z:=jM hz
  have h0:jL (jr [] 0)=1:=by simp only[jL,jr,map_zero,add_zero,sub_zero,ne_eq,one_ne_zero,not_false_eq_true,div_self]
  rw[h0];nlinarith only[Hu]
 have Hb:S.Nonempty:=by
  obtain⟨w0,Hp,Hf⟩:=hF [] Ha
  refine⟨w0,Finset.mem_filter.2 ⟨Hp,?_⟩⟩
  rw[← Hf z hz];simp only[jr,Std.le_refl]
 obtain⟨w_min,Hr,Hl⟩:=S.exists_min_image (fun w => W (jr w z)) Hb;have Hs:w_min∈F:=(Finset.mem_filter.1 Hr).1;have Ht:W (jr w_min z)<=W z:=(Finset.mem_filter.1 Hr).2
 refine⟨w_min,jv w_min hz,fun i => ?_⟩
 by_contra Hi
 push Not at Hi;have Hk:=jv w_min hz
 have Hj:W (qL i (jr w_min z))<W (jr w_min z):=by
  by_contra Hg
  push Not at Hg;exact absurd ((qT Hk).1 Hg) Hi.not_ge
 let w':=i :: w_min
 have Ho:W (jr w' z)<W (jr w_min z):=by simpa[w',jr] using Hj
 have Hm:W (jr w' z)<=W z:=Ho.le.trans Ht;have Hn:=jv w' hz;have Hc:jL (jr w' z)<=jL z:=jN Hn hz Hm
 have He:1+2*qR (jr w' 0) (jr w' z)=jL z:=by
  rw[jy w' (mem_ball_self one_pos) hz];dsimp[qR,jL];simp only[zero_sub,normSq_neg,normSq_zero,sub_zero,one_mul];have Hu:1-W z≠0:=(sub_pos.2 (qm hz)).ne';field_simp[Hu];ring
 have Hd:jL (jr w' 0)<=B:=
  jV (jv w' (mem_ball_self one_pos)) Hn
   (jM hz) Hc (He.le)
 obtain⟨w0,Hp,Hf⟩:=hF w' Hd
 have Hq:w0∈S:=Finset.mem_filter.2 ⟨Hp,by rw[← Hf z hz];exact Hm⟩
 have Hh:=Hl w0 Hq;rw[← Hf z hz]at Hh;linarith
lemma j3{r:X} (Hf:0<=r) (Hg:r<1):
  ∃ F:Finset (List (Fin 3)),∀ (w:List (Fin 3)) (x:Z),
   x∈T0->‖jr w x‖<=r->∃ w₀∈F,∀ z∈ball (0:Z) 1,jr w z=jr w₀ z:=by
 let M:X:=max ((1+r^2)/(1-r^2)) jP;have Hc:1<=M:=jR.trans (le_max_right _ _);obtain⟨F,hF⟩:=j1 (2*M^2-1)
 refine⟨F,fun w x hx Hh => ?_⟩
 have hy:jr w x∈ball (0:Z) 1:=jv w hx.1
 have Hl:W (jr w x)<=r^2:=by
  rw[← Complex.sq_norm]
  exact sq_le_sq' (by linarith[norm_nonneg (jr w x),Hf]) Hh
 have Hk:jL (jr w x)<=M:=by
  have Hb:0<1-r^2:=by nlinarith only[Hf,Hg]
  have Hj:0<1-W (jr w x):=sub_pos.2 (qm hy)
  have Hd:jL (jr w x)<=(1+r^2)/(1-r^2):=by dsimp[jL];rw[div_le_div_iff₀ Hj Hb];nlinarith only[Hl]
  exact Hd.trans (le_max_left _ _)
 have He:1+2*qR (jr w 0) (jr w x)<=M:=by
  rw[jy w (mem_ball_self one_pos) hx.1]
  have h1:1+2*qR 0 x=jL x:=by
   dsimp[qR,jL];simp only[zero_sub,normSq_neg,normSq_zero,sub_zero,one_mul];have Hi:1-W x≠0:=(sub_pos.2 (qm hx.1)).ne';field_simp[Hi];ring
  rw[h1];exact (jU hx).trans (le_max_right _ _)
 have Ha:jL (jr w 0)<=2*M^2-1:=
  jV (jv w (mem_ball_self one_pos)) hy Hc Hk He
 exact hF w Ha
def j4:Fin 3->Z
 | 0 => 1
 | 1 => ω^2
 | 2 => ω
def j5(k:Fin 3):Z:=(σ:Z)*j4 k
lemma j6(k:Fin 3):W (j4 k)=1:=by
 fin_cases k
 · simp only[j4,map_one]
 · simp only[j4,← Complex.sq_norm,norm_pow,qk,one_pow]
 · simp only[j4,← Complex.sq_norm,qk,one_pow]
lemma j7(k:Fin 3):j5 k∈ball (0:Z) 1:=by
 rw[mem_ball,dist_zero_right,j5,norm_mul,Complex.norm_of_nonneg qn.le]
 have Ha:‖j4 k‖=1:=by
  have:W (j4 k)=‖j4 k‖^2:=(Complex.sq_norm _).symm;rw[j6]at this;nlinarith only[this,norm_nonneg (j4 k)]
 rw[Ha,mul_one];exact qp
lemma j8(i k:Fin 3) (Ha:i≠k):qX i (j4 k)=j4 k:=by
 fin_cases i <;> fin_cases k <;> try contradiction
 · simp only[qX,j4,qY];linear_combination -qi
 · simp only[qX,j4,ql];linear_combination -qi
 · simp only[qX,j4,map_one,mul_one];linear_combination -qi
 · simp only[qX,j4,ql];linear_combination -qj-qi
 · simp only[qX,j4,map_one,mul_one];linear_combination -qi
 · simp only[qX,j4,qY];linear_combination -qj-qi
lemma j9(i k:Fin 3):
  W (j5 k-qH i) =
   σ^2+tR^2-2*σ*tR*(j4 k*T (qy i)).re:=by
 have Ha:W (j5 k)=σ^2:=by simp only[j5,normSq_mul,normSq_ofReal,j6,mul_one,sq]
 have Hb:(j5 k*T (qH i)).re =
   σ*tR*(j4 k*T (qy i)).re:=by
  rw[j5,qH,map_mul,conj_ofReal]
  simp only[mul_re,mul_im,conj_re,conj_im,
   ofReal_re,ofReal_im]
  ring
 have h0:W (j5 k-qH i) =
   W (j5 k)+W (qH i)-2*(j5 k*T (qH i)).re:=by
  simp only[normSq_apply,sub_re,sub_im,mul_re,
   conj_re,conj_im];ring
 rw[h0,Ha,qI,Hb];ring
lemma ka{i k:Fin 3} (Ha:i≠k):
  (j4 k*T (qy i)).re=1/2:=by
 have h3:Y 3^2=3:=qc
 fin_cases i <;> fin_cases k <;> try contradiction
 all_goals
  simp only[j4,ω,sq,qy,map_neg,map_one,mul_neg,mul_one,neg_re,mul_re,neg_sub,one_div,map_mul,one_mul,conj_re,conj_im,neg_mul,neg_neg,mul_im,sub_neg_eq_add,neg_add_rev]
  try nlinarith only[h3]
lemma kb{i k:Fin 3} (Ha:i≠k):
  W (j5 k-qH i)=R2:=by
 rw[j9,ka Ha]
 have Hb:σ*tR=σ^2+1:=by dsimp[tR];field_simp[qn.ne']
 dsimp[R2];nlinarith only[Hb]
lemma kc{i:Fin 3} {z:Z} (hz:z∈ball (0:Z) 1):
  qL i z=z↔W (z-qH i)=R2:=by
 have Hc:=qM (i:=i) hz
 have Ha:W (T z-T (qH i)) =
   W (z-qH i):=by rw[← map_sub,normSq_conj]
 have Hi:qL i z-qH i =
   (R2:Z)/(T z-T (qH i)):=by
  have Hh:qL i z-qH i =
    (qH i*T z-1-qH i*(T z-T (qH i))) /
     (T z-T (qH i)):=by
   dsimp[qL];field_simp[Hc]
  have Hg:qH i*T z-1-qH i*(T z-T (qH i)) =
    (R2:Z):=by
   have Hb:qH i*T (qH i)=(tR^2:Z):=by
    have:=qI i;rw[← ofReal_inj]at this;simpa[mul_conj] using this
   dsimp[R2];push_cast;linear_combination Hb
  rw[Hh,Hg]
 constructor
 ·
  intro h;have He:=congr_arg (fun w => w*(T z-T (qH i))) Hi;rw[h,div_mul_cancel₀ _ Hc]at He
  have Hf:(z-qH i)*T (z-qH i)=(R2:Z):=by simpa[map_sub] using He
  rw[mul_conj]at Hf;exact_mod_cast Hf
 ·
  intro h
  have He:(z-qH i)*(T z-T (qH i))=(R2:Z):=by rw[← map_sub,mul_conj,h]
  have Hd:qL i z-qH i=z-qH i:=by rw[Hi,div_eq_iff Hc,He]
  linear_combination Hd
lemma kd{i k:Fin 3} (Ha:i≠k):qL i (j5 k)=j5 k:=
 (kc (j7 k)).2 (kb Ha)
lemma ke{i j k:Fin 3} (Hg:i≠j) (Hh:i≠k) (Hj:j≠k)
  {x:Z} (hx:x∈T0)
  (hi:W (x-qH i)=R2) (hj:W (x-qH j)=R2):
  x=j5 k:=by
 have h1:W (x-qH i)=W x+tR^2-2*tR*(x*T (qy i)).re:=by
  have Hr:(x*T (qH i)).re=tR*(x*T (qy i)).re:=by
   rw[qH,map_mul,conj_ofReal]
   simp only[mul_re,mul_im,conj_re,conj_im,
    ofReal_re,ofReal_im];ring
  have h0:W (x-qH i) =
    W x+W (qH i)-2*(x*T (qH i)).re:=by
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im];ring
  rw[h0,qI,Hr];ring
 have h2:W (x-qH j)=W x+tR^2-2*tR*(x*T (qy j)).re:=by
  have Hr:(x*T (qH j)).re=tR*(x*T (qy j)).re:=by
   rw[qH,map_mul,conj_ofReal]
   simp only[mul_re,mul_im,conj_re,conj_im,
    ofReal_re,ofReal_im];ring
  have h0:W (x-qH j) =
    W x+W (qH j)-2*(x*T (qH j)).re:=by
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im];ring
  rw[h0,qI,Hr];ring
 have Hs:(x*T (qy i)).re=(x*T (qy j)).re:=by
  have:tR*(x*T (qy i)).re=tR*(x*T (qy j)).re:=by linarith[hi,hj,h1,h2]
  exact mul_left_cancel₀ qq.ne' this
 have h3:Y 3^2=3:=qc;have Hd:(0:X)<Y 3:=qd
 have Hx:(x*T (qy 0)).re = -x.re:=by simp only[Fin.isValue,mul_re,conj_re,qB,mul_neg,mul_one,conj_im,qC,neg_zero,mul_zero,sub_zero]
 have Hy:(x*T (qy 1)).re=x.re/2+x.im*(Y 3/2):=by simp only[mul_re,conj_re,conj_im,qD,qE];ring
 have Hz:(x*T (qy 2)).re=x.re/2-x.im*(Y 3/2):=by simp only[mul_re,conj_re,conj_im,qF,qG];ring
 have He:∃ r:X,x=(r:Z)*j4 k∧0<=r:=by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  ·
   change (x*T (qy 0)).re=(x*T (qy 1)).re at Hs;rw[Hx,Hy]at Hs
   have Hi:x.im = -x.re*Y 3:=by linear_combination (-2*Y 3/3)*Hs-(x.im/3)*h3
   have HA:x.re<=0:=by
    have this:=hi;change W (x-qH 0)=R2 at this
    have Hb:W (x-qH 0) =
      W x+tR^2-2*tR*(x*T (qy 0)).re:=h1
    rw[Hb,Hx]at this;have Hm:0<=W x:=normSq_nonneg x;dsimp[R2]at this;nlinarith only[this,qq,Hm]
   refine⟨-2*x.re,?_,by linarith⟩
   apply Complex.ext
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,neg_re,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,mul_im,zero_mul,add_zero];ring
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,neg_im,mul_im,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero];linarith
  ·
   change (x*T (qy 0)).re=(x*T (qy 2)).re at Hs;rw[Hx,Hz]at Hs
   have Hi:x.im=x.re*Y 3:=by linear_combination (2*Y 3/3)*Hs-(x.im/3)*h3
   have HA:x.re<=0:=by
    have this:=hi;change W (x-qH 0)=R2 at this
    have Hb:W (x-qH 0) =
      W x+tR^2-2*tR*(x*T (qy 0)).re:=h1
    rw[Hb,Hx]at this;have Hm:0<=W x:=normSq_nonneg x;dsimp[R2]at this;nlinarith only[this,qq,Hm]
   refine⟨-2*x.re,?_,by linarith⟩
   apply Complex.ext
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,sq,neg_re,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,mul_im,zero_mul,add_zero];nlinarith only[h3,HA]
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,sq,neg_im,mul_im,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero];linarith
  ·
   change (x*T (qy 1)).re=(x*T (qy 0)).re at Hs;rw[Hy,Hx]at Hs
   have Hi:x.im = -x.re*Y 3:=by linear_combination (2*Y 3/3)*Hs-(x.im/3)*h3
   have HA:x.re<=0:=by
    have this:=hj;change W (x-qH 0)=R2 at this
    have Hc:W (x-qH 0) =
      W x+tR^2-2*tR*(x*T (qy 0)).re:=h2
    rw[Hc,Hx]at this;have Hm:0<=W x:=normSq_nonneg x;dsimp[R2]at this;nlinarith only[this,qq,Hm]
   refine⟨-2*x.re,?_,by linarith⟩
   apply Complex.ext
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,neg_re,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,mul_im,zero_mul,add_zero];ring
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,neg_im,mul_im,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero];linarith
  ·
   change (x*T (qy 1)).re=(x*T (qy 2)).re at Hs;rw[Hy,Hz]at Hs
   have Hi:x.im=0:=by nlinarith only[Hd,Hs]
   have HB:0<=x.re:=by
    have this:=hi;change W (x-qH 1)=R2 at this
    have Hb:W (x-qH 1) =
      W x+tR^2-2*tR*(x*T (qy 1)).re:=h1
    rw[Hb,Hy,Hi]at this;have Hm:0<=W x:=normSq_nonneg x;dsimp[R2]at this;nlinarith only[this,qq,Hm]
   refine⟨x.re,?_,HB⟩
   apply Complex.ext <;> simp only[j4,mul_one,ofReal_re,Hi,ofReal_im]
  ·
   change (x*T (qy 2)).re=(x*T (qy 0)).re at Hs;rw[Hz,Hx]at Hs
   have Hi:x.im=x.re*Y 3:=by linear_combination (-2*Y 3/3)*Hs-(x.im/3)*h3
   have HA:x.re<=0:=by
    have this:=hj;change W (x-qH 0)=R2 at this
    have Hc:W (x-qH 0) =
      W x+tR^2-2*tR*(x*T (qy 0)).re:=h2
    rw[Hc,Hx]at this;have Hm:0<=W x:=normSq_nonneg x;dsimp[R2]at this;nlinarith only[this,qq,Hm]
   refine⟨-2*x.re,?_,by linarith⟩
   apply Complex.ext
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,sq,neg_re,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,mul_im,zero_mul,add_zero];nlinarith only[h3,HA]
   · simp only[neg_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,j4,ω,sq,neg_im,mul_im,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero];linarith
  ·
   change (x*T (qy 2)).re=(x*T (qy 1)).re at Hs;rw[Hz,Hy]at Hs
   have Hi:x.im=0:=by nlinarith only[Hd,Hs]
   have HB:0<=x.re:=by
    have this:=hi;change W (x-qH 2)=R2 at this
    have Hb:W (x-qH 2) =
      W x+tR^2-2*tR*(x*T (qy 2)).re:=h1
    rw[Hb,Hz,Hi]at this;have Hm:0<=W x:=normSq_nonneg x;dsimp[R2]at this;nlinarith only[this,qq,Hm]
   refine⟨x.re,?_,HB⟩
   apply Complex.ext <;> simp only[j4,mul_one,ofReal_re,Hi,ofReal_im]
 obtain⟨r,rfl,Ho⟩:=He
 have Hl:W ((r:Z)*j4 k)=r^2:=by simp only[normSq_mul,normSq_ofReal,j6,mul_one,sq]
 have Ht:((r:Z)*j4 k*T (qy i)).re=r/2:=by
  have Hk:((r:Z)*j4 k*T (qy i)).re =
    r*(j4 k*T (qy i)).re:=by
   simp only[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re,mul_im,add_zero,conj_im,mul_neg,sub_neg_eq_add];ring
  rw[Hk,ka Hh];ring
 have Hn:r^2-tR*r+1=0:=by
  have h0:W ((r:Z)*j4 k-qH i)=R2:=hi
  have Ha:W ((r:Z)*j4 k-qH i) =
    W ((r:Z)*j4 k)+tR^2 -
     2*tR*((r:Z)*j4 k*T (qy i)).re:=by
   have Hr:(((r:Z)*j4 k)*T (qH i)).re =
     tR*((r:Z)*j4 k*T (qy i)).re:=by
    rw[qH,map_mul,conj_ofReal]
    simp only[mul_re,mul_im,conj_re,conj_im,
     ofReal_re,ofReal_im];ring
   have Hv:W ((r:Z)*j4 k-qH i) =
     W ((r:Z)*j4 k)+W (qH i) -
      2*(((r:Z)*j4 k)*T (qH i)).re:=by
    simp only[normSq_apply,sub_re,sub_im,mul_re,
     conj_re,conj_im];ring
   rw[Hv,qI,Hr];ring
  rw[Ha,Hl,Ht]at h0;dsimp[R2]at h0;linarith
 have Hf:(r-σ)*(r-1/σ)=0:=by
  have:(r-σ)*(r-1/σ)=r^2-tR*r+1:=by dsimp[tR];field_simp[qn.ne'];ring
  linarith
 have Hp:r<1:=by
  have Hw:=qm hx.1;rw[Hl]at Hw;nlinarith only[Hw,Ho]
 have Hq:r-1/σ≠0:=by
  have:1<1/σ:=by rw[lt_div_iff₀ qn,one_mul];exact qp
  linarith
 have Hu:r=σ:=sub_eq_zero.1 ((mul_eq_zero.1 Hf).resolve_right Hq);rw[Hu];rfl
def kf(w:List (Fin 3)):Bool:=
 let N:=pY w;let rowAllNonpos (r:V3):=r.v0.pB && r.v1.pB && r.v2.pB;let rowAllLtZero (r:V3):=r.v0.l0 && r.v1.l0 && r.v2.l0;let rowZeroAt (r:V3) (k:Fin 3):=(r.get k) == Z3.zero
 if w == [] then true
 else if w.length == 1 then true
 else
  ([0,1,2]:List (Fin 3)).any (fun r => rowAllLtZero (N.row r)) ||
  ([(0,1,2),(0,2,1),(1,2,0)]:List (Fin 3 × Fin 3 × Fin 3)).any fun (i,j,k) =>
   w.all (fun a => a == i || a == j) &&
   (([0,1,2]:List (Fin 3)).any (fun r =>
    rowAllNonpos (N.row r) && ((N.row r).get i).l0 &&
     ((N.row r).get j).l0 && rowZeroAt (N.row r) k) ||
   (rowAllNonpos (N.row i) && ((N.row i).get i).l0 &&
    rowAllNonpos (N.row j) && ((N.row j).get j).l0))
lemma kg:jn.all kf=true:=by decide
lemma kh:(jn.map (fun w => (pX w).pP)).Nodup=true:=by rw[jp];decide
lemma ki{x:Z} (hx:x∈T0) (r:Fin 3):q5 x r<=0:=by
 dsimp[q5];have h1:0<=W (x-qH r)-R2:=sub_nonneg.2 (hx.2 r);have Ha:0<R2*(1-W x):=mul_pos qu (sub_pos.2 (qm hx.1))
 exact div_nonpos_of_nonpos_of_nonneg (by linarith) Ha.le
lemma kj{x:Z} (hx:x∈T0):q5 x 0+q5 x 1+q5 x 2<0:=by
 rw[q8 hx.1];have Ha:0<R2*(1-W x):=mul_pos qu (sub_pos.2 (qm hx.1))
 have Hb : -9*(1+W x)<0:=by linarith[normSq_nonneg x]
 exact div_neg_of_neg_of_pos Hb Ha
lemma kk{w₀:List (Fin 3)} (H6:w₀∈jn)
  {x:Z} (hx:x∈T0) (H5:jr w₀ x∈T0):
  jr w₀ x=x ∧
   (w₀=[] ∨
    (∃ i:Fin 3,w₀=[i]∧W (x-qH i)=R2) ∨
    (∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧x=j5 k∧∀ a∈w₀,a=i∨a=j)):=by
 have H4:kf w₀=true:=List.all_eq_true.1 kg w₀ H6
 by_cases HO:w₀=[]
 · subst HO;exact⟨rfl,Or.inl rfl⟩
 ·
  by_cases HE:w₀.length=1
  ·
   rcases w₀ with _ | ⟨i,_ | ⟨b,t⟩⟩
   · contradiction
   ·
    have Hx:q5 (qL i x) i<=0:=ki H5 i;rw[pb hx.1]at Hx;have Va:=ki hx i
    have Hs:q5 x i=0:=by linarith
    have HR:W (x-qH i)=R2:=by
     dsimp[q5]at Hs
     have He:R2*(1-W x)≠0:=
      (mul_pos qu (sub_pos.2 (qm hx.1))).ne'
     have:=(div_eq_zero_iff.1 Hs).resolve_right He;linarith
    have Hg:qL i x=x:=(kc hx.1).2 HR;exact⟨Hg,Or.inr (Or.inl ⟨i,rfl,HR⟩)⟩
   · simp only[List.length_cons,Nat.add_eq_right,Nat.add_eq_zero_iff,List.length_eq_zero_iff,one_ne_zero,and_false]at HE
  ·
   have HF:(w₀.length == 1)=false:=beq_false_of_ne HE;have HP:(w₀ == [])=false:=beq_false_of_ne HO;unfold kf at H4;rw[HP,HF]at H4;simp only[Bool.false_eq_true,↓reduceIte,Bool.or_eq_true]at H4
   rcases H4 with HM | HX
   ·
    exfalso;rw[List.any_eq_true]at HM;obtain⟨r,_,hr⟩:=HM;simp only[Bool.and_eq_true,Z3.pF]at hr;obtain⟨⟨Ha,Hb⟩,Hc⟩:=hr;have H1:=jB w₀ hx.1 r;have Ht:q5 (jr w₀ x) r<=0:=ki H5 r;have h0:=ki hx 0;have h1:=ki hx 1;have h2:=ki hx 2;have hsum:=kj hx;have HI:((pY w₀).get r 0).t0<0:=Ha;have HJ:((pY w₀).get r 1).t0<0:=Hb;have HK:((pY w₀).get r 2).t0<0:=Hc
    have Hl:0<((pY w₀).get r 0).t0*q5 x 0+((pY w₀).get r 1).t0*q5 x 1 +
      ((pY w₀).get r 2).t0*q5 x 2:=by
     have p0:0<=((pY w₀).get r 0).t0*q5 x 0:=mul_nonneg_of_nonpos_of_nonpos HI.le h0;have p1:0<=((pY w₀).get r 1).t0*q5 x 1:=mul_nonneg_of_nonpos_of_nonpos HJ.le h1;have p2:0<=((pY w₀).get r 2).t0*q5 x 2:=mul_nonneg_of_nonpos_of_nonpos HK.le h2
     rcases lt_or_ge (q5 x 0) 0 with H7 | H7
     · linarith only[mul_pos_of_neg_of_neg HI H7,p1,p2]
     ·
      rcases lt_or_ge (q5 x 1) 0 with H8 | H8
      · linarith only[p0,mul_pos_of_neg_of_neg HJ H8,p2]
      ·
       have H9:q5 x 2<0:=by linarith only[hsum,H7,H8]
       linarith only[p0,p1,mul_pos_of_neg_of_neg HK H9]
    linarith
   ·
    rw[List.any_eq_true]at HX;obtain⟨⟨i,j,k⟩,HH,Hd⟩:=HX;simp only[Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]at Hd;obtain⟨HG,H3⟩:=Hd
    have Hq:i≠j∧i≠k∧j≠k:=by
     simp only[List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]at HH
     rcases HH with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
    have Hv:q5 x i=0∧q5 x j=0:=by
     rcases H3 with hr | Hr
     ·
      rw[List.any_eq_true]at hr;obtain⟨r,_,hr⟩:=hr;simp only[Bool.and_eq_true,Z3.pE,Z3.pF,beq_iff_eq]at hr;obtain⟨⟨⟨⟨⟨HI,HJ⟩,HK⟩,HN⟩,HQ⟩,_⟩:=hr;have H1:=jB w₀ hx.1 r;have Ht:q5 (jr w₀ x) r<=0:=ki H5 r;have h0:=ki hx 0;have h1:=ki hx 1;have h2:=ki hx 2
      have HL:∀ c:Fin 3,((pY w₀).get r c).t0<=0:=fun c => by
       fin_cases c <;> assumption
      have Hm:0<=((pY w₀).get r i).t0*q5 x i:=
       mul_nonneg_of_nonpos_of_nonpos (HL i) (ki hx i)
      have Hy:0<=((pY w₀).get r j).t0*q5 x j:=
       mul_nonneg_of_nonpos_of_nonpos (HL j) (ki hx j)
      have HC:0<=((pY w₀).get r k).t0*q5 x k:=
       mul_nonneg_of_nonpos_of_nonpos (HL k) (ki hx k)
      have hsum_eq:((pY w₀).get r 0).t0*q5 x 0+((pY w₀).get r 1).t0*q5 x 1 +
        ((pY w₀).get r 2).t0*q5 x 2 =
        ((pY w₀).get r i).t0*q5 x i+((pY w₀).get r j).t0*q5 x j +
        ((pY w₀).get r k).t0*q5 x k:=by
       fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | exact absurd Hq.1 (by decide) | exact absurd Hq.2.1 (by decide) |
         exact absurd Hq.2.2 (by decide) | (dsimp;all_goals ring)
      have Hu:((pY w₀).get r i).t0*q5 x i=0:=by linarith
      have Hw:((pY w₀).get r j).t0*q5 x j=0:=by linarith
      exact⟨(mul_eq_zero.1 Hu).resolve_left HN.ne,
         (mul_eq_zero.1 Hw).resolve_left HQ.ne⟩
     ·
      simp only[Z3.pE,Z3.pF,and_assoc]at Hr;obtain⟨Hm,Hn,Ho,Hp,Hy,Hz,HA,HB⟩:=Hr
      have Hf:∀ r:Fin 3,((pY w₀).row r).v0.t0<=0 ->
        ((pY w₀).row r).v1.t0<=0->((pY w₀).row r).v2.t0<=0 ->
        (((pY w₀).row r).get r).t0<0->q5 x r=0:=by
       intro r HY HZ H0 H2;have H1:=jB w₀ hx.1 r;have Ht:q5 (jr w₀ x) r<=0:=ki H5 r;have h0:=ki hx 0;have h1:=ki hx 1;have h2:=ki hx 2
       have HD:((pY w₀).get r r).t0*q5 x r=0:=by
        have Hi:((pY w₀).get r 0).t0<=0:=HY;have Hj:((pY w₀).get r 1).t0<=0:=HZ;have Hk:((pY w₀).get r 2).t0<=0:=H0;have HU:0<=((pY w₀).get r 0).t0*q5 x 0:=mul_nonneg_of_nonpos_of_nonpos Hi h0;have HV:0<=((pY w₀).get r 1).t0*q5 x 1:=mul_nonneg_of_nonpos_of_nonpos Hj h1;have HW:0<=((pY w₀).get r 2).t0*q5 x 2:=mul_nonneg_of_nonpos_of_nonpos Hk h2
        fin_cases r <;> dsimp at * <;> linarith
       exact (mul_eq_zero.1 HD).resolve_left H2.ne
      exact⟨Hf i Hm Hn Ho Hp,Hf j Hy Hz HA HB⟩
    have He:R2*(1-W x)≠0:=
     (mul_pos qu (sub_pos.2 (qm hx.1))).ne'
    have HS:W (x-qH i)=R2:=by
     have:=Hv.1;dsimp[q5]at this;linarith[(div_eq_zero_iff.1 this).resolve_right He]
    have HT:W (x-qH j)=R2:=by
     have:=Hv.2;dsimp[q5]at this;linarith[(div_eq_zero_iff.1 this).resolve_right He]
    have Vb:x=j5 k:=ke Hq.1 Hq.2.1 Hq.2.2 hx HS HT
    have Hh:∀ w:List (Fin 3),(∀ a∈w,a=i∨a=j)->jr w (j5 k)=j5 k:=by
     intro w hw
     induction w with
     | nil => rfl
     | cons a w ih =>
      simp only[jr];rw[ih (fun b hb => hw b (List.mem_cons_of_mem a hb))]
      rcases hw a List.mem_cons_self with rfl | rfl
      · exact kd Hq.2.1
      · exact kd Hq.2.2
    refine⟨by rw[Vb];exact Hh w₀ HG,Or.inr (Or.inr ⟨i,j,k,Hq.1,Hq.2.1,Hq.2.2,Vb,HG⟩)⟩
def kl(i j a:Fin 3) (st:Bool × Fin 6):Bool × Fin 6:=
 if a == i then (!st.1,st.2)
 else if a == j then (!st.1,if st.1 then st.2-1 else st.2+1)
 else st
def km(i j:Fin 3):List (Fin 3)->Bool × Fin 6
 | [] => (false,0)
 | a :: w => kl i j a (km i j w)
def kn(i j:Fin 3) (st:Bool × Fin 6):List (Fin 3):=
 let rot:=List.flatten (List.replicate st.2.val [i,j])
 if st.1 then i :: rot else rot
def ko:List (Bool × Fin 6):=
 ([false,true]:List Bool).flatMap fun s =>
  ([0,1,2,3,4,5]:List (Fin 6)).map fun r => (s,r)
lemma kp:
  ([(0,1),(0,2),(1,2)]:List (Fin 3 × Fin 3)).all
   (fun (i,j) => pX (List.flatten (List.replicate 6 [i,j])) == M3.id)=true:=by
 decide
lemma kq:
  ([(0,1),(0,2),(1,2)]:List (Fin 3 × Fin 3)).all
   (fun (i,j) => (ko.map (fun st => (pX (kn i j st)).pP)).Nodup)=true:=by
 decide
lemma kr{i j:Fin 3} (Hc:i<j) {z:Z} (hz:z∈ball (0:Z) 1):
  jr (List.flatten (List.replicate 6 [i,j])) z=z:=by
 have Hd:(i,j)∈([(0,1),(0,2),(1,2)]:List (Fin 3 × Fin 3)):=by fin_cases i <;> fin_cases j <;> first | exact absurd Hc (by decide) | decide
 have Hb:=List.all_eq_true.1 kp (i,j) Hd;simp only[beq_iff_eq]at Hb
 have Ha:(pX (List.flatten (List.replicate 6 [i,j]))).pP=(pX []).pP:=by rw[Hb];rfl
 exact jJ Ha z hz
lemma ks{i j:Fin 3} (Hf:i<j) (w:List (Fin 3))
  (hw:∀ a∈w,a=i∨a=j) {z:Z} (hz:z∈ball (0:Z) 1):
  jr w z=jr (kn i j (km i j w)) z:=by
 induction w with
 | nil => rfl
 | cons a w ih =>
  have Hu:∀ b∈w,b=i∨b=j:=fun b hb => hw b (List.mem_cons_of_mem a hb);have ihz:=ih Hu;change qL a (jr w z)=_;rw[ihz]
  have Hl:∀ z'∈ball (0:Z) 1,
    (fun x => qL i (qL j x))^[6] z'=z':=by
   intro z' Hv;simpa[jr,List.replicate,List.flatten] using kr Hf Hv
  have Hh:∀ k:ℕ,∀ z'∈ball (0:Z) 1,
    jr (List.flatten (List.replicate k [i,j])) z'=(fun x => qL i (qL j x))^[k] z':=by
   intro k
   induction k with
   | zero => intro z' _;rfl
   | succ k ihk =>
    intro z' Hv;rw[List.replicate_succ,List.flatten_cons,jt,ihk z' Hv];simp only[jr,Function.iterate_succ_apply']
  change _=jr (kn i j (kl i j a (km i j w))) z
  rcases He:km i j w with ⟨s,r⟩
  rcases hw a List.mem_cons_self with Hb | Hc
  ·
   rw[Hb];simp only[kl,beq_self_eq_true,↓reduceIte]
   cases s
   · simp only[kn,Bool.false_eq_true,↓reduceIte,Bool.not_false];rfl
   ·
    simp only[kn,Bool.not_true,Bool.false_eq_true,↓reduceIte];exact qO (jv _ hz)
  ·
   rw[Hc];have Hg:j≠i:=Hf.ne';simp only[kl,beq_iff_eq,Hg,↓reduceIte]
   cases s
   ·
    simp only[kn,Bool.not_false,Bool.false_eq_true,↓reduceIte];have Hq:(r+1).val=(r.val+1) % 6:=rfl
    have Hr:qL j (jr (List.flatten (List.replicate r.val [i,j])) z) =
      qL i ((fun x => qL i (qL j x))^[r.val+1] z):=by
     rw[Hh r.val z hz,Function.iterate_succ_apply']
     have Hk:(fun x => qL i (qL j x))^[r.val] z∈ball (0:Z) 1:=by rw[← Hh r.val z hz];exact jv _ hz
     rw[qO (qN Hk)]
    have Hs:jr (i :: List.flatten (List.replicate (r+1).val [i,j])) z =
      qL i ((fun x => qL i (qL j x))^[(r+1).val] z):=by
     simp only[jr];rw[Hh _ z hz]
    change qL j (jr (List.flatten (List.replicate r.val [i,j])) z) =
     jr (i :: List.flatten (List.replicate (r+1).val [i,j])) z
    rw[Hr,Hs,Hq]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 r.isLt) with Hi | Hd
    · rw[Nat.mod_eq_of_lt (by omega)]
    ·
     have Hn:r.val=5:=by omega
     rw[Hn,show (5+1) % 6=0 by rfl,Function.iterate_zero_apply,
      show 5+1=6 by rfl,Hl z hz]
   ·
    simp only[kn,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    have Hr:qL j (qL i (jr (List.flatten (List.replicate r.val [i,j])) z)) =
      qL j (qL i ((fun x => qL i (qL j x))^[r.val] z)):=by
     rw[Hh r.val z hz]
    have Hs:jr (List.flatten (List.replicate (r-1).val [i,j])) z =
      (fun x => qL i (qL j x))^[(r-1).val] z:=Hh _ z hz
    change qL j (qL i (jr (List.flatten (List.replicate r.val [i,j])) z)) =
     jr (List.flatten (List.replicate (r-1).val [i,j])) z
    rw[Hr,Hs]
    by_cases Hm:r.val=0
    ·
     have Hp:(r-1).val=5:=by
      have:r=0:=Fin.ext Hm;subst this;decide
     rw[Hm,Hp,Function.iterate_zero_apply];have h6:=Hl z hz
     rw[show (6:ℕ)=1+5 by rfl,Function.iterate_add_apply,
      Function.iterate_one]at h6
     have Ha:(fun x => qL i (qL j x))^[5] z∈ball (0:Z) 1:=by rw[← Hh 5 z hz];exact jv _ hz
     have:=congr_arg (fun w => qL j (qL i w)) h6;rw[qO (qN Ha),qO Ha]at this;exact this.symm
    ·
     have Ho:0<r.val:=Nat.pos_of_ne_zero Hm
     have Hp:(r-1).val=r.val-1:=by omega
     rw[Hp]
     have Hj:(fun x => qL i (qL j x))^[r.val-1] z∈ball (0:Z) 1:=by rw[← Hh (r.val-1) z hz];exact jv _ hz
     have Ht:(fun x => qL i (qL j x))^[r.val] z =
       qL i (qL j ((fun x => qL i (qL j x))^[r.val-1] z)):=by
      nth_rw 1 [show r.val=(r.val-1)+1 by omega]
      rw[Function.iterate_succ_apply']
     nth_rw 1 [Ht];rw[qO (qN Hj),qO Hj]
lemma kt{i j:Fin 3} (w:List (Fin 3)) (hw:∀ a∈w,a=i∨a=j) (ζ:Z):
  js w ζ =
   (if (km i j w).1 then qX i else id)
    ((fun x => qX i (qX j x))^[(km i j w).2.val] ζ):=by
 induction w with
 | nil => simp only[js,km,Fin.isValue,Bool.false_eq_true,↓reduceIte,Fin.coe_ofNat_eq_mod,Nat.zero_mod,iterate_zero,id_eq]
 | cons a w ih =>
  have Hp:∀ b∈w,b=i∨b=j:=fun b hb => hw b (List.mem_cons_of_mem a hb);have ihz:=ih Hp;change qX a (js w ζ)=_;rw[ihz]
  have Hh:∀ x:Z,(fun y => qX i (qX j y))^[3] x=x:=by intro x;simpa[Function.iterate_succ_apply'] using q2 i j x
  have Hi:∀ x:Z,(fun y => qX i (qX j y))^[6] x=x:=by intro x;rw[show (6:ℕ)=3+3 by rfl,Function.iterate_add_apply,Hh,Hh]
  change _ =
   (if (kl i j a (km i j w)).1 then qX i else id)
    ((fun x => qX i (qX j x))^[(kl i j a (km i j w)).2.val] ζ)
  rcases Hd:km i j w with ⟨s,r⟩
  rcases hw a List.mem_cons_self with Ha | Hb
  ·
   rw[Ha];simp only[kl,beq_self_eq_true,↓reduceIte]
   cases s
   · simp only[Bool.false_eq_true,↓reduceIte,id_eq,Bool.not_false]
   · simp only[↓reduceIte,q0,Bool.not_true,Bool.false_eq_true,id_eq]
  ·
   rw[Hb]
   by_cases He:j=i
   ·
    subst He;simp only[kl,beq_self_eq_true,↓reduceIte]
    cases s
    · simp only[Bool.false_eq_true,↓reduceIte,id_eq,Bool.not_false]
    · simp only[↓reduceIte,q0,Bool.not_true,Bool.false_eq_true,id_eq]
   ·
    simp only[kl,beq_iff_eq,He,↓reduceIte]
    cases s
    ·
     simp only[Bool.not_false,↓reduceIte];have Hn:(r+1).val=(r.val+1) % 6:=rfl
     change qX j ((fun x => qX i (qX j x))^[r.val] ζ) =
      qX i ((fun x => qX i (qX j x))^[(r+1).val] ζ)
     rw[Hn]
     have Hf:qX j ((fun x => qX i (qX j x))^[r.val] ζ) =
       qX i ((fun x => qX i (qX j x))^[r.val+1] ζ):=by
      rw[Function.iterate_succ_apply',q0]
     rw[Hf]
     rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 r.isLt) with Hg | Hc
     · rw[Nat.mod_eq_of_lt (by omega)]
     ·
      have Hk:r.val=5:=by omega
      rw[Hk,show (5+1) % 6=0 by rfl,Function.iterate_zero_apply,
       show 5+1=6 by rfl,Hi]
    ·
     simp only[Bool.not_true,Bool.false_eq_true,↓reduceIte,id_eq]
     change qX j (qX i ((fun x => qX i (qX j x))^[r.val] ζ)) =
      (fun x => qX i (qX j x))^[(r-1).val] ζ
     by_cases Hj:r.val=0
     ·
      have Hm:(r-1).val=5:=by
       have:r=0:=Fin.ext Hj;subst this;decide
      rw[Hj,Hm,Function.iterate_zero_apply];have h6:=Hi ζ
      rw[show (6:ℕ)=1+5 by rfl,Function.iterate_add_apply,
       Function.iterate_one]at h6
      have:=congr_arg (fun w => qX j (qX i w)) h6;rw[q0,q0]at this;exact this.symm
     ·
      have Hl:0<r.val:=Nat.pos_of_ne_zero Hj
      have Hm:(r-1).val=r.val-1:=by omega
      rw[Hm]
      have Ho:(fun x => qX i (qX j x))^[r.val] ζ =
        qX i (qX j ((fun x => qX i (qX j x))^[r.val-1] ζ)):=by
       nth_rw 1 [show r.val=(r.val-1)+1 by omega]
       rw[Function.iterate_succ_apply']
      nth_rw 1 [Ho];rw[q0,q0]
lemma ku{i j:Fin 3} (u:List (Fin 3))
  (hu:∀ a∈u,a=i∨a=j) (Hi:∀ z∈ball (0:Z) 1,jr u z=z):
  ∀ ζ:Z,js u ζ=ζ:=by
 by_cases Hj:i=j
 ·
  subst Hj;have Ht:∀ a∈u,a=i:=fun a ha => (hu a ha).elim id id
  have Hh:∀ (w:List (Fin 3)),(∀ a∈w,a=i) ->
    (w.length % 2=0->(∀ z∈ball (0:Z) 1,jr w z=z)∧∀ ζ,js w ζ=ζ) ∧
    (w.length % 2=1->(∀ z∈ball (0:Z) 1,jr w z=qL i z)∧∀ ζ,js w ζ=qX i ζ):=by
   intro w hw
   induction w with
   | nil => simp only[List.length_nil,Nat.zero_mod,mem_ball,dist_zero_right,jr,implies_true,js,and_self,zero_ne_one,IsEmpty.forall_iff]
   | cons a w ih =>
    have ha:a=i:=hw a List.mem_cons_self;subst ha;have ihw:=ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    rcases Nat.mod_two_eq_zero_or_one w.length with Hu | Hv
    ·
     have He:=ihw.1 Hu
     have Hw:(a :: w).length % 2=1:=by simp only[List.length_cons];omega
     refine⟨fun h => absurd h (by omega),fun _ => ⟨fun z hz => ?_,fun ζ => ?_⟩⟩
     · simp only[jr];rw[He.1 z hz]
     · simp only[js];rw[He.2 ζ]
    ·
     have Hf:=ihw.2 Hv
     have Hw:(a :: w).length % 2=0:=by simp only[List.length_cons];omega
     refine⟨fun _ => ⟨fun z hz => ?_,fun ζ => ?_⟩,fun h => absurd h (by omega)⟩
     · simp only[jr];rw[Hf.1 z hz,qO hz]
     · simp only[js];rw[Hf.2 ζ,q0]
  have Hp:=Hh u Ht
  rcases Nat.mod_two_eq_zero_or_one u.length with h0 | h1
  · exact (Hp.1 h0).2
  ·
   exfalso
   have h0:qL i 0=0:=by rw[← (Hp.2 h1).1 0 (mem_ball_self one_pos),Hi 0 (mem_ball_self one_pos)]
   have hR:W (0-qH i)=R2:=(kc (mem_ball_self one_pos)).1 h0;simp only[zero_sub,normSq_neg,qI]at hR;dsimp[R2]at hR;linarith
 ·
  have Hr:∃ i' j':Fin 3,i'<j'∧∀ a∈u,a=i'∨a=j':=by
   rcases lt_trichotomy i j with h | h | h
   · exact⟨i,j,h,hu⟩
   · exact absurd h Hj
   · exact⟨j,i,h,fun a ha => (hu a ha).symm⟩
  obtain⟨i',j',Hk,Hs⟩:=Hr;have Hg:=ks Hk u Hs (mem_ball_self one_pos);rw[Hi 0 (mem_ball_self one_pos)]at Hg
  have Hl:(i',j')∈([(0,1),(0,2),(1,2)]:List (Fin 3 × Fin 3)):=by fin_cases i' <;> fin_cases j' <;> first | exact absurd Hk (by decide) | decide
  have Ho:=List.all_eq_true.1 kq (i',j') Hl;simp only[decide_eq_true_eq]at Ho
  have Hd:(pX (kn i' j' (km i' j' u))).pP=(pX (kn i' j' (false,0))).pP:=by
   have h0:jr (kn i' j' (km i' j' u)) 0=jr (kn i' j' (false,0)) 0:=by simpa[kn,jr] using Hg.symm
   have Hx:∀ r:Fin 3,((pX (kn i' j' (km i' j' u))).pP.get r).t0 =
     ((pX (kn i' j' (false,0))).pP.get r).t0:=fun r => by
    rw[← jA,← jA,h0]
   have hg:∀ r:Fin 3,(pX (kn i' j' (km i' j' u))).pP.get r =
     (pX (kn i' j' (false,0))).pP.get r:=fun r => Z3.toReal_inj (Hx r)
   rcases hL:(pX (kn i' j' (km i' j' u))).pP with ⟨a0,a1,a2⟩
   rcases hR:(pX (kn i' j' (false,0))).pP with ⟨b0,b1,b2⟩
   have Ha:=hg 0;have Hb:=hg 1;have Hc:=hg 2;rw[hL,hR]at Ha Hb Hc;simp only[V3.get]at Ha Hb Hc;rw[Ha,Hb,Hc]
  have Hm:∀ st:Bool × Fin 6,st∈ko:=by intro ⟨s,r⟩;fin_cases s <;> fin_cases r <;> decide
  have Hq:km i' j' u=(false,0):=by
   have Hn:ko.Nodup:=by decide
   rw[List.nodup_map_iff_inj_on Hn]at Ho;exact Ho _ (Hm _) _ (Hm _) Hd
  intro ζ;rw[kt u Hs ζ,Hq];simp only[Bool.false_eq_true,↓reduceIte,Fin.isValue,Fin.coe_ofNat_eq_mod,Nat.zero_mod,iterate_zero,id_eq]
def kv(i:Fin 3):Z:=((tR-qv:X):Z)*qy i
lemma kw:0<tR-qv:=by
 have Ha:qv^2<tR^2:=by rw[qx];dsimp[R2];linarith
 nlinarith only[Ha,qq,qw]
lemma kx:tR-qv<1:=by
 have Hb:(tR-qv)*(tR+qv)=1:=by
  have:(tR-qv)*(tR+qv)=tR^2-qv^2:=by ring
  rw[this,qx];dsimp[R2];ring
 have Ha:1<tR+qv:=by
  have Hc:1<tR^2:=by rw[qr];nlinarith only[qd]
  nlinarith only[Hc,qq,qw]
 nlinarith only[Hb,Ha,kw]
lemma ky(i:Fin 3) {t:X} (Hk:0<=t) (Hl:t<=1):
  (t:Z)*kv i∈T0:=by
 have h3:Y 3^2=3:=qc
 have Hb:t*(tR-qv)<1:=by
  have:=mul_le_mul_of_nonneg_left kx.le Hk;nlinarith only[this,Hl,kx]
 have Ha:0<=t*(tR-qv):=mul_nonneg Hk kw.le
 refine⟨?_,fun j => ?_⟩
 ·
  rw[mem_ball,dist_zero_right,kv,← mul_assoc,← ofReal_mul,norm_mul,
   Complex.norm_of_nonneg Ha,qz,mul_one]
  exact Hb
 ·
  have Hf:W ((t:Z)*kv i)=(t*(tR-qv))^2:=by
   rw[kv,← mul_assoc,← ofReal_mul,normSq_mul,normSq_ofReal,
    qA,mul_one,← sq]
  have Hg:((t:Z)*kv i*T (qH j)).re =
    t*(tR-qv)*tR*(qy i*T (qy j)).re:=by
   rw[kv,qH,← mul_assoc,← ofReal_mul,map_mul,conj_ofReal]
   simp only[mul_re,mul_im,conj_re,conj_im,
    ofReal_re,ofReal_im];ring
  have Hj:W ((t:Z)*kv i-qH j) =
    W ((t:Z)*kv i)+tR^2-2*((t:Z)*kv i*T (qH j)).re:=by
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im]
   have hc:=qI j;simp only[normSq_apply]at hc;linarith
  rw[Hj,Hf,Hg]
  by_cases Hd:j=i
  ·
   subst Hd
   have Hc:(qy j*T (qy j)).re=1:=by
    have:=qA j;rw[← ofReal_inj]at this;rw[← mul_conj]at this;have Hh:=congr_arg Complex.re this;simpa using Hh
   rw[Hc]
   have Hi:(tR-t*(tR-qv))^2=(t*(tR-qv))^2+tR^2-2*(t*(tR-qv)*tR*1):=by ring
   rw[← Hi,← qx]
   have He:qv<=tR-t*(tR-qv):=by nlinarith only[Hl,kw]
   exact sq_le_sq' (by linarith[qw]) He
  ·
   have Hc:(qy i*T (qy j)).re = -1/2:=by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
     simp only[qy,ω,sq,map_neg,map_mul,mul_neg,neg_mul,one_mul,neg_neg,mul_re,conj_re,conj_im,map_one,mul_one,mul_im,sub_neg_eq_add]
     try nlinarith only[h3]
   rw[Hc];dsimp[R2];nlinarith only[mul_nonneg Ha qq.le,sq_nonneg (t*(tR-qv))]
lemma kz(i:Fin 3):qL i (kv i)=kv i:=by
 have hm:kv i∈T0:=by simpa using ky i zero_le_one le_rfl
 apply (kc hm.1).2
 have Ha:kv i-qH i=(-qv:Z)*qy i:=by dsimp[kv,qH];push_cast;ring
 rw[Ha,normSq_mul,normSq_neg,normSq_ofReal,qA,mul_one,← sq,qx]
lemma kA:IsCompact T0:=by
 have Hd:T0⊆closedBall (0:Z) σ:=fun x hx => by
  rw[mem_closedBall,dist_zero_right];exact jT hx
 have Hb:IsClosed T0:=by
  have Ha:closedBall (0:Z) σ⊆ball (0:Z) 1:=by
   intro x hx;rw[mem_closedBall,dist_zero_right]at hx;rw[mem_ball,dist_zero_right];exact hx.trans_lt qp
  have Hc:T0=closedBall (0:Z) σ∩⋂ i:Fin 3,{ z:Z | R2<=W (z-qH i) }:=by
   ext x;simp only[T0,mem_inter_iff,mem_iInter,mem_ofPred_eq];constructor
   · intro hx;exact⟨by rw[mem_closedBall,dist_zero_right];exact jT hx,hx.2⟩
   · intro ⟨He,Hf⟩;exact⟨Ha He,Hf⟩
  rw[Hc]
  refine isClosed_closedBall.inter (isClosed_iInter fun i => ?_)
  exact isClosed_le continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const))
 exact (isCompact_closedBall (0:Z) σ).of_isClosed_subset Hb Hd
lemma kB(i:Fin 3):ContinuousOn (qL i) (ball (0:Z) 1):=by
 intro z hz
 refine ContinuousAt.continuousWithinAt ?_
 refine ContinuousAt.div ?_ ?_ (qM (i:=i) hz)
 · exact (continuous_const.mul continuous_conj).sub continuous_const |>.continuousAt
 · exact (continuous_conj.sub continuous_const).continuousAt
lemma kC(w:List (Fin 3)):ContinuousOn (jr w) (ball (0:Z) 1):=by
 induction w with
 | nil => exact continuousOn_id
 | cons i w ih =>
  exact (kB i).comp ih (fun z hz => jv w hz)
def kD(v:List (Fin 3)) (k:ℕ) (τ:X):Z:=
 match v[k]? with
 | none => 0
 | some a =>
  if τ<=1/2 then jr (v.take k) (((2*τ:X):Z)*kv a)
  else jr (v.take (k+1)) (((2-2*τ:X):Z)*kv a)
def kE(v:List (Fin 3)) (t:X):Z:=
 if _hv:v.length=0 then 0
 else
  let m:=v.length;let k:=min (Nat.floor (t*m)) (m-1);let τ:=t*m-k
  kD v k τ
lemma kF(v:List (Fin 3)) {k:ℕ} (hk:k<v.length):
  kD v k 0=jr (v.take k) 0:=by
 dsimp[kD];rw[getElem?_pos v k hk];simp only[one_div,inv_nonneg,Nat.ofNat_nonneg,↓reduceIte,mul_zero,ofReal_zero,zero_mul]
lemma kG(v:List (Fin 3)) {k:ℕ} (hk:k<v.length):
  kD v k 1=jr (v.take (k+1)) 0:=by
 dsimp[kD];rw[getElem?_pos v k hk];norm_num
lemma kH(v:List (Fin 3)) {k:ℕ} (hk:k<v.length):
  ContinuousOn (kD v k) (Icc 0 1):=by
 unfold kD;rw[getElem?_pos v k hk]
 have Ha:ContinuousOn (fun τ:X => jr (v.take k) (((2*τ:X):Z)*kv v[k])) (Icc 0 (1/2)):=by
  refine (kC (v.take k)).comp ?_ ?_
  · exact ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
  ·
   intro τ Hi
   exact (ky v[k] (by linarith[Hi.1]) (by linarith[Hi.2])).1
 have Hb:ContinuousOn (fun τ:X => jr (v.take (k+1)) (((2-2*τ:X):Z)*kv v[k])) (Icc (1/2) 1):=by
  refine (kC (v.take (k+1))).comp ?_ ?_
  · exact ((continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul continuous_const).continuousOn
  ·
   intro τ Hi
   exact (ky v[k] (by linarith[Hi.2]) (by linarith[Hi.1])).1
 have Hd:jr (v.take k) (((2*(1/2:X):X):Z)*kv v[k]) =
   jr (v.take (k+1)) (((2-2*(1/2:X):X):Z)*kv v[k]):=by
  norm_num;rw[List.take_succ_eq_append_getElem hk,jt];simp only[jr,kz]
 have Hf:ContinuousOn (fun τ => if τ<=(1/2:X) then
    jr (v.take k) (((2*τ:X):Z)*kv v[k])
   else jr (v.take (k+1)) (((2-2*τ:X):Z)*kv v[k])) (Icc 0 1):=by
  have Hc:Icc (0:X) 1=Icc 0 (1/2)∪Icc (1/2) 1:=by
   ext x;simp only[mem_Icc,mem_union];constructor
   ·
    rintro ⟨Hg,Hh⟩
    rcases le_total x (1/2) with h1 | h1
    · exact Or.inl ⟨Hg,h1⟩
    · exact Or.inr ⟨h1,Hh⟩
   · rintro (⟨Hg,Hh⟩ | ⟨Hg,Hh⟩) <;> exact⟨by linarith,by linarith⟩
  rw[Hc]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine Ha.congr fun τ Hi => if_pos Hi.2
  ·
   refine Hb.congr fun τ Hi => ?_
   rcases eq_or_lt_of_le Hi.1 with rfl | He
   · rw[if_pos le_rfl];exact Hd
   · rw[if_neg (not_le.2 He)]
 exact Hf
lemma kI(v:List (Fin 3)) (k:ℕ) {τ:X} (Hb:0<=τ) (Hc:τ<=1):
  kD v k τ∈ball (0:Z) 1:=by
 dsimp[kD]
 cases h:v[k]? with
 | none => exact mem_ball_self one_pos
 | some a =>
  split_ifs with Ha
  · exact jv _ (ky a (by linarith) (by linarith)).1
  · exact jv _ (ky a (by linarith) (by linarith)).1
lemma kJ(v:List (Fin 3)) {t:X} (Hf:0<=t) (Hg:t<=1):
  kE v t∈ball (0:Z) 1:=by
 dsimp[kE]
 split_ifs with hv
 · exact mem_ball_self one_pos
 ·
  have hm:0<v.length:=Nat.pos_of_ne_zero hv;set k:=min (Nat.floor (t*v.length)) (v.length-1);have Hd:k<=Nat.floor (t*v.length):=min_le_left _ _
  have Hh:0<=t*v.length-k:=by
   have h1:(k:X)<=Nat.floor (t*v.length):=by exact_mod_cast Hd
   have h2:(Nat.floor (t*v.length):X)<=t*v.length:=Nat.floor_le (mul_nonneg Hf (Nat.cast_nonneg _));linarith
  have Hi:t*v.length-k<=1:=by
   rcases le_total (Nat.floor (t*v.length)) (v.length-1) with He | Ha
   ·
    have Hc:k=Nat.floor (t*v.length):=min_eq_left He;rw[Hc];have:=Nat.lt_floor_add_one (t*v.length);linarith
   ·
    have Hc:k=v.length-1:=min_eq_right Ha;rw[Hc]
    have Hj:t*v.length<=v.length:=by nlinarith only[Hg,(show (0:X)<=v.length by positivity)]
    have Hb:((v.length-1:ℕ):X)=(v.length:X)-1:=by rw[Nat.cast_sub hm];simp only[Nat.succ_eq_add_one,zero_add,Nat.cast_one]
    linarith
  exact kI v k Hh Hi
lemma kK(v:List (Fin 3)):ContinuousOn (kE v) (Icc 0 1):=by
 by_cases hv:v.length=0
 ·
  refine (continuousOn_const (c:=(0:Z))).congr fun t _ => ?_
  simp only[kE,hv,↓reduceDIte]
 ·
  have hm:0<v.length:=Nat.pos_of_ne_zero hv
  have Hs:∀ k<v.length,
    ContinuousOn (fun t:X => kD v k (t*v.length-k)) (Icc ((k:X)/v.length) (((k+1:ℕ):X)/v.length)):=by
   intro k hk
   refine (kH v hk).comp ?_ ?_
   · exact ((continuous_id.mul continuous_const).sub continuous_const).continuousOn
   ·
    intro t ht;have Hl:(0:X)<v.length:=Nat.cast_pos.2 hm
    rw[mem_Icc]at ht ⊢
    constructor
    ·
     have:(k:X)<=t*v.length:=(div_le_iff₀ Hl).1 ht.1;linarith
    ·
     have:t*v.length<=k+1:=by
      have h1:=(le_div_iff₀ Hl).1 ht.2;push_cast at h1;linarith
     linarith
  have Hm:∀ k<v.length,∀ t∈Icc ((k:X)/v.length) (((k+1:ℕ):X)/v.length),
    kE v t=kD v k (t*v.length-k):=by
   intro k hk t ht;have Hl:(0:X)<v.length:=Nat.cast_pos.2 hm;have Hg:(k:X)<=t*v.length:=(div_le_iff₀ Hl).1 ht.1
   have Hh:t*v.length<=k+1:=by
    have h1:=(le_div_iff₀ Hl).1 ht.2;push_cast at h1;linarith
   unfold kE;rw[dif_neg hv]
   rcases eq_or_lt_of_le Hh with Hx | Hk
   ·
    have Hc:Nat.floor (t*v.length)=k+1:=by
     rw[Hx];exact_mod_cast Nat.floor_natCast (k+1)
    by_cases Hi:k+1=v.length
    ·
     have Hn:min (Nat.floor (t*v.length)) (v.length-1)=k:=by rw[Hc];omega
     simp only[Hn]
    ·
     have Hn:min (Nat.floor (t*v.length)) (v.length-1)=k+1:=by rw[Hc];omega
     have Hf:k+1<v.length:=by omega
     simp only[Hn];rw[Hx];have Ht:kD v (k+1) 0=jr (v.take (k+1)) 0:=kF v Hf;have Hu:kD v k 1=jr (v.take (k+1)) 0:=kG v hk
     rw[show (k:X)+1-((k+1:ℕ):X)=0 by push_cast;ring,Ht,
      show (k:X)+1-(k:X)=1 by ring,Hu]
   ·
    have Hq:(0:X)<=t*v.length:=
     mul_nonneg (le_trans (by positivity) ht.1) (Nat.cast_nonneg _)
    have Hc:Nat.floor (t*v.length)=k:=
     (Nat.floor_eq_iff Hq).2 ⟨Hg,Hk⟩
    have Hn:min (Nat.floor (t*v.length)) (v.length-1)=k:=by rw[Hc];exact min_eq_left (by omega)
    simp only[Hn]
  have Hy:∀ n:ℕ,n<=v.length->n≠0 ->
    ContinuousOn (kE v) (Icc 0 ((n:X)/v.length)):=by
   intro n hn Ho
   induction n with
   | zero => exact absurd rfl Ho
   | succ n ih =>
    by_cases Hp:n=0
    ·
     subst Hp
     convert (Hs 0 hm).congr (fun t ht => Hm 0 hm t ht) using 2;simp only[CharP.cast_eq_zero,zero_div]
    ·
     have ih_n:=ih (by omega) Hp
     have Hb:Icc (0:X) (((n+1:ℕ):X)/v.length) =
       Icc 0 ((n:X)/v.length)∪Icc ((n:X)/v.length) (((n+1:ℕ):X)/v.length):=by
      ext t;simp only[mem_Icc,mem_union];have Hl:(0:X)<v.length:=Nat.cast_pos.2 hm
      have Ha:(0:X)<=(n:X)/v.length:=by positivity
      have Hr:(n:X)/v.length<=((n+1:ℕ):X)/v.length:=by rw[div_le_div_iff_of_pos_right Hl];exact_mod_cast Nat.le_succ n
      constructor
      ·
       rintro ⟨Hv,Hw⟩
       rcases le_total t ((n:X)/v.length) with Hj | He
       · exact Or.inl ⟨Hv,Hj⟩
       · exact Or.inr ⟨He,Hw⟩
      ·
       rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
       · exact⟨h1,h2.trans Hr⟩
       · exact⟨Ha.trans h1,h2⟩
     rw[Hb]
     refine ContinuousOn.union_of_isClosed ih_n ?_ isClosed_Icc isClosed_Icc
     exact (Hs n (by omega)).congr fun t ht => Hm n (by omega) t ht
  have Hd:=Hy v.length le_rfl hv;have Hl:((v.length:X)/v.length)=1:=div_self (Nat.cast_ne_zero.2 hv);simpa[Hl] using Hd
lemma kL(v:List (Fin 3)):kE v 0=0:=by
 dsimp[kE]
 split_ifs with hv
 · rfl
 ·
  simp only[zero_mul,Nat.floor_zero,Nat.zero_min,CharP.cast_eq_zero,sub_zero];rw[kF v (Nat.pos_of_ne_zero hv)];rfl
lemma kM(v:List (Fin 3)):kE v 1=jr v 0:=by
 dsimp[kE]
 split_ifs with hv
 ·
  have:v=[]:=List.length_eq_zero_iff.1 hv;subst this;rfl
 ·
  have hm:0<v.length:=Nat.pos_of_ne_zero hv
  have Ha:Nat.floor ((1:X)*v.length)=v.length:=by rw[one_mul];exact_mod_cast Nat.floor_natCast v.length
  have Hb:min (Nat.floor ((1:X)*v.length)) (v.length-1)=v.length-1:=by rw[Ha];exact min_eq_right (Nat.sub_le _ _)
  rw[Hb]
  have Hc:(1:X)*v.length-((v.length-1:ℕ):X)=1:=by rw[Nat.cast_sub hm];ring
  rw[Hc,kG v (Nat.sub_lt hm one_pos)];have Hd:v.length-1+1=v.length:=Nat.sub_add_cancel hm;rw[Hd,List.take_length]
def kN(E:(ℕ × ℕ)->(ℕ × ℕ)->Z->Z):ℕ->ℕ->ℕ->Z->Z
 | _,0,_,ζ => ζ
 | a,k+1,b,ζ => E (a,b) (a+1,b) (kN E (a+1) k b ζ)
def kO(E:(ℕ × ℕ)->(ℕ × ℕ)->Z->Z):ℕ->ℕ->ℕ->Z->Z
 | _,_,0,ζ => ζ
 | a,b,k+1,ζ => E (a,b) (a,b+1) (kO E a (b+1) k ζ)
open Classical in
noncomputable def kP (w₁ w₂:List (Fin 3)):List (Fin 3):=
 if h:∃ w₀∈jn,∀ z∈ball (0:Z) 1,jr (w₁ ++ w₂.reverse) z=jr w₀ z
 then h.choose else []
lemma kQ{w₁ w₂ w₀:List (Fin 3)} (Hi:w₀∈jn)
  (Hg:∀ z∈ball (0:Z) 1,jr (w₁ ++ w₂.reverse) z=jr w₀ z):
  kP w₁ w₂=w₀:=by
 have hex:∃ w'∈jn,∀ z∈ball (0:Z) 1,jr (w₁ ++ w₂.reverse) z=jr w' z:=⟨w₀,Hi,Hg⟩;dsimp[kP];rw[dif_pos hex];have Hf:=hex.choose_spec.1;have He:=hex.choose_spec.2
 have Hd:(pX hex.choose).pP=(pX w₀).pP:=by
  have h0:jr hex.choose 0=jr w₀ 0:=by rw[← He 0 (mem_ball_self one_pos),Hg 0 (mem_ball_self one_pos)]
  have Hj:∀ r:Fin 3,((pX hex.choose).pP.get r).t0=((pX w₀).pP.get r).t0:=fun r => by
   rw[← jA,← jA,h0]
  have hg:∀ r:Fin 3,(pX hex.choose).pP.get r=(pX w₀).pP.get r:=fun r =>
   Z3.toReal_inj (Hj r)
  rcases hL:(pX hex.choose).pP with ⟨a0,a1,a2⟩
  rcases hR:(pX w₀).pP with ⟨b0,b1,b2⟩
  have Ha:=hg 0;have Hb:=hg 1;have Hc:=hg 2;rw[hL,hR]at Ha Hb Hc;simp only[V3.get]at Ha Hb Hc;rw[Ha,Hb,Hc]
 have Hh:(jn.map (fun w => (pX w).pP)).Nodup:=by simpa using kh
 rw[List.nodup_map_iff_inj_on (by decide:jn.Nodup)]at Hh
 exact Hh hex.choose Hf w₀ Hi Hd
lemma kR{w₁ w₂:List (Fin 3)} {z_star:Z}
  (hz:z_star∈ball (0:Z) 1) (Hf:jr w₁ z_star∈T0) (Hg:jr w₂ z_star∈T0):
  jr w₁ z_star=jr w₂ z_star ∧
  (∀ u∈ball (0:Z) 1,jr (w₁ ++ w₂.reverse) u=jr (kP w₁ w₂) u) ∧
  ((kP w₁ w₂=[]) ∨
   (∃ i:Fin 3,kP w₁ w₂=[i]∧W (jr w₂ z_star-qH i)=R2) ∨
   (∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧jr w₂ z_star=j5 k ∧
    ∀ a∈kP w₁ w₂,a=i∨a=j)):=by
 have Hc:jr (w₁ ++ w₂.reverse) (jr w₂ z_star)=jr w₁ z_star:=by rw[jt,jw w₂ hz]
 obtain⟨w₀,Hi,Hd⟩:=jW Hg Hf Hc;have Ha:kP w₁ w₂=w₀:=kQ Hi Hd
 have Hh:jr w₀ (jr w₂ z_star)∈T0:=by rw[← Hd _ Hg.1,Hc];exact Hf
 obtain⟨He,Hb⟩:=kk Hi Hg Hh
 refine⟨?_,?_,?_⟩
 · rw[← Hc,Hd _ Hg.1,He]
 · rw[Ha];exact Hd
 · rw[Ha];exact Hb
lemma kS{α:Type*} (gridW:α->List (Fin 3))
  (u_list:List (α × α)) {z_star x_star:Z}
  (hz:z_star∈ball (0:Z) 1) (Hy:x_star∈T0)
  (Hp:∀ e∈u_list,jr (gridW e.1) z_star=x_star∧jr (gridW e.2) z_star=x_star)
  (Hi:∀ u∈ball (0:Z) 1,jr (u_list.flatMap fun e => kP (gridW e.1) (gridW e.2)) u=u):
  ∀ ζ:Z,js (u_list.flatMap fun e => kP (gridW e.1) (gridW e.2)) ζ=ζ:=by
 have Hx:∃ i j:Fin 3,∀ (w₁ w₂:List (Fin 3)),
   jr w₁ z_star=x_star->jr w₂ z_star=x_star ->
   ∀ a∈kP w₁ w₂,a=i∨a=j:=by
  have Ht:∀ k₁ k₂:Fin 3,j5 k₁=j5 k₂->k₁=k₂:=by
   intro k₁ k₂ h
   have h':j4 k₁=j4 k₂:=
    mul_left_cancel₀ (ofReal_ne_zero.2 qn.ne') h
   have h3:Y 3^2=3:=qc;have Ha:(0:X)<Y 3:=qd
   fin_cases k₁ <;> fin_cases k₂ <;> try rfl
   all_goals
    exfalso;have Hr:=congr_arg Complex.re h';have Hl:=congr_arg Complex.im h';simp only[j4,ω,sq,mul_re,mul_im,one_re,one_im]at Hr Hl;nlinarith only[Hr,Hl,h3,Ha]
  have Hs:∀ k:Fin 3,W (j5 k-qH k)≠R2:=by
   intro k h;have h3:Y 3^2=3:=qc
   have Hr:(j4 k*T (qy k)).re = -1:=by
    fin_cases k
    · simp only[j4,qy,map_neg,map_one,mul_neg,mul_one,neg_re,one_re]
    ·
     simp only[j4,ω,sq,qy,map_neg,map_mul,mul_neg,neg_re,mul_re,conj_re,conj_im,neg_mul,neg_neg,mul_im,neg_sub];nlinarith only[h3]
    ·
     simp only[j4,ω,qy,map_neg,mul_neg,neg_re,mul_re,conj_re,conj_im,sub_neg_eq_add,neg_add_rev];nlinarith only[h3]
   rw[j9,Hr]at h;dsimp[R2]at h;nlinarith only[h,qn,qq]
  by_cases h0:∃ k:Fin 3,x_star=j5 k
  ·
   obtain⟨k,rfl⟩:=h0
   have hex_pair:∃ i j:Fin 3,i≠j∧i≠k∧j≠k:=by
    fin_cases k
    · exact⟨1,2,by decide,by decide,by decide⟩
    · exact⟨0,2,by decide,by decide,by decide⟩
    · exact⟨0,1,by decide,by decide,by decide⟩
   obtain⟨i,j,Hj,Hk,Hm⟩:=hex_pair
   refine⟨i,j,fun w₁ w₂ Hv Hw a ha => ?_⟩
   obtain⟨_,_,Hf⟩:=kR hz (Hv ▸ Hy) (Hw ▸ Hy);rw[Hw]at Hf
   rcases Hf with Hg | ⟨i',Hh,Hq⟩ | ⟨i',j',k',_,_,_,Hu,Ho⟩
   · rw[Hg]at ha;simp only[List.not_mem_nil]at ha
   ·
    rw[Hh,List.mem_singleton]at ha;subst ha
    have Hb:a≠k:=fun h => by subst h;exact Hs a Hq
    omega
   ·
    have Hn:=Ht k k' Hu;subst Hn
    rcases Ho a ha with rfl | rfl <;> omega
  ·
   by_cases h1:∃ i:Fin 3,W (x_star-qH i)=R2
   ·
    obtain⟨i,hi⟩:=h1
    refine⟨i,i,fun w₁ w₂ Hv Hw a ha => ?_⟩
    obtain⟨_,_,Hf⟩:=kR hz (Hv ▸ Hy) (Hw ▸ Hy);rw[Hw]at Hf
    rcases Hf with Hg | ⟨i',Hh,Hq⟩ | ⟨_,_,k',_,_,_,Hu,_⟩
    · rw[Hg]at ha;simp only[List.not_mem_nil]at ha
    ·
     rw[Hh,List.mem_singleton]at ha;subst ha
     by_cases Hd:a=i
     · exact Or.inl Hd
     ·
      exfalso
      have hexk:∃ k:Fin 3,a≠k∧i≠k:=by fin_cases a <;> fin_cases i <;> first | contradiction | exact⟨0,by decide,by decide⟩ | exact⟨1,by decide,by decide⟩ | exact⟨2,by decide,by decide⟩
      obtain⟨k,He,Hk⟩:=hexk;exact h0 ⟨k,ke Hd He Hk Hy Hq hi⟩
    · exact absurd Hu (fun h => h0 ⟨k',h⟩)
   ·
    refine⟨0,0,fun w₁ w₂ Hv Hw a ha => ?_⟩
    obtain⟨_,_,Hf⟩:=kR hz (Hv ▸ Hy) (Hw ▸ Hy);rw[Hw]at Hf
    rcases Hf with Hg | ⟨i',_,Hq⟩ | ⟨_,_,k',_,_,_,Hu,_⟩
    · rw[Hg]at ha;simp only[List.not_mem_nil]at ha
    · exact absurd ⟨i',Hq⟩ h1
    · exact absurd Hu (fun h => h0 ⟨k',h⟩)
 obtain⟨i,j,Hj⟩:=Hx
 refine @ku i j _ (fun a ha => ?_) Hi
 rw[List.mem_flatMap]at ha;obtain⟨e,he,Hc⟩:=ha;exact Hj _ _ (Hp e he).1 (Hp e he).2 a Hc
lemma kT(x:Fin 3):[x]∈jn:=by fin_cases x <;> decide
def kU(m N K b:ℕ):ℕ:=
 if b=N then m
 else if b % (2*K)<=K then b/(2*K)
 else b/(2*K)+1
lemma kV{m N K:ℕ} (hN:0<N):kU m N K 0=0:=by simp only[kU,hN.ne,↓reduceIte,Nat.zero_mod,zero_le,Nat.zero_div]
lemma kW(m N K:ℕ):kU m N K N=m:=by simp only[kU,↓reduceIte]
lemma kX{m N K:ℕ} (Hb:2<=K) (hN:N=2*m*K)
  {b:ℕ} (hb:b<N):
  kU m N K (b+1)=kU m N K b ∨
   (kU m N K (b+1)=kU m N K b+1∧kU m N K b< m):=by
 have Ha:0<2*K:=by omega
 obtain⟨k,Hl⟩:∃ k:ℕ,k=b/(2*K):=⟨_,rfl⟩;obtain⟨rem,Ho⟩:∃ rem:ℕ,rem=b % (2*K):=⟨_,rfl⟩
 have Hj:b=2*K*k+rem:=by rw[Hl,Ho];exact (Nat.div_add_mod b (2*K)).symm
 have Hs:rem<2*K:=by rw[Ho];exact Nat.mod_lt b Ha
 have Hm:k< m:=by
  have Hc:b<2*m*K:=hN ▸ hb
  have:2*K*k<2*K*m:=by nlinarith only[Hc,Hj]
  exact Nat.lt_of_mul_lt_mul_left this
 have Hi:b≠N:=hb.ne
 by_cases Ht:rem<K
 ·
  left
  have Hg:b+1<N:=by
   rw[hN];have:2*K*(k+1)<=2*K*m:=Nat.mul_le_mul_left _ Hm;nlinarith only[this,Hj,Ht]
  have Hh:(b+1) % (2*K)=rem+1:=by
   rw[Hj,add_assoc,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
   exact Nat.mod_eq_of_lt (by omega)
  have He:(b+1)/(2*K)=k:=by rw[Hj,add_assoc,Nat.mul_add_div Ha,Nat.div_eq_of_lt (by omega),add_zero]
  dsimp[kU]
  rw[if_neg Hg.ne,if_pos (by rw[Hh];omega),He,← Hl,
   if_neg Hi,if_pos (by rw[← Ho];omega:b % (2*K)<=K)]
 ·
  by_cases Hq:rem=K
  ·
   right
   have Hn:K+1<2*K:=by omega
   have Hg:b+1<N:=by
    rw[hN];have:2*K*(k+1)<=2*K*m:=Nat.mul_le_mul_left _ Hm;nlinarith only[this,Hj,Hq,Hb]
   have Hh:(b+1) % (2*K)=K+1:=by
    rw[Hj,Hq,add_assoc,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod];exact Nat.mod_eq_of_lt Hn
   have He:(b+1)/(2*K)=k:=by rw[Hj,Hq,add_assoc,Nat.mul_add_div Ha,Nat.div_eq_of_lt Hn,add_zero]
   dsimp[kU]
   rw[if_neg Hg.ne,if_neg (by rw[Hh];omega),He,← Hl,
    if_neg Hi,if_pos (by rw[← Ho,Hq])]
   exact⟨rfl,Hm⟩
  ·
   left
   have Hr:K<rem:=by omega
   by_cases Hu:rem+1<2*K
   ·
    have Hg:b+1<N:=by
     rw[hN];have:2*K*(k+1)<=2*K*m:=Nat.mul_le_mul_left _ Hm;nlinarith only[this,Hj,Hu]
    have Hh:(b+1) % (2*K)=rem+1:=by
     rw[Hj,add_assoc,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod];exact Nat.mod_eq_of_lt Hu
    have He:(b+1)/(2*K)=k:=by rw[Hj,add_assoc,Nat.mul_add_div Ha,Nat.div_eq_of_lt Hu,add_zero]
    dsimp[kU]
    rw[if_neg Hg.ne,if_neg (by rw[Hh];omega),He,← Hl,
     if_neg Hi,if_neg (by rw[← Ho];omega)]
   ·
    have Hp:rem+1=2*K:=by omega
    have Hf:b+1=2*K*(k+1):=by linarith
    have Hv:kU m N K b=k+1:=by dsimp[kU];rw[if_neg Hi,if_neg (by rw[← Ho];omega),← Hl]
    rw[Hv];dsimp[kU]
    by_cases Hk:k+1=m
    ·
     have Hd:b+1=N:=by rw[Hf,Hk,hN];ring
     rw[if_pos Hd,Hk]
    ·
     have Hd:b+1≠N:=by
      intro h;have:2*K*(k+1)=2*K*m:=by rw[← Hf,h,hN];ring
      exact Hk (Nat.eq_of_mul_eq_mul_left Ha this)
     have Hh:(b+1) % (2*K)=0:=by rw[Hf];exact Nat.mul_mod_right _ _
     have He:(b+1)/(2*K)=k+1:=by rw[Hf];exact Nat.mul_div_right _ Ha
     rw[if_neg Hd,if_pos (by rw[Hh];omega),He]
lemma kY(v:List (Fin 3)) (Hv:v.length≠0) {N K:ℕ}
  (Hd:2<=K) (hN:N=2*v.length*K) {b:ℕ} (hb:b<N):
  jr (v.take (kU v.length N K b)).reverse (kE v ((b:X)/N))∈T0:=by
 have hm:0<v.length:=Nat.pos_of_ne_zero Hv
 have Hb:0<2*K:=by omega
 obtain⟨k,Hi⟩:∃ k:ℕ,k=b/(2*K):=⟨_,rfl⟩;obtain⟨rem,Hn⟩:∃ rem:ℕ,rem=b % (2*K):=⟨_,rfl⟩
 have Hf:b=2*K*k+rem:=by rw[Hi,Hn];exact (Nat.div_add_mod b (2*K)).symm
 have Ho:rem<2*K:=by rw[Hn];exact Nat.mod_lt b Hb
 have Hj:k<v.length:=by
  have He:b<2*v.length*K:=hN ▸ hb
  have:2*K*k<2*K*v.length:=by nlinarith only[He,Hf]
  exact Nat.lt_of_mul_lt_mul_left this
 have Hu:((b:X)/N)*v.length=(b:X)/(2*K):=by
  rw[hN];push_cast;have Hk:(v.length:X)≠0:=Nat.cast_ne_zero.2 hm.ne'
  have Hc:(K:X)≠0:=by positivity
  field_simp[Hk,Hc]
 have Hg:Nat.floor (((b:X)/N)*v.length)=k:=by
  rw[Hu,Nat.floor_eq_iff (by positivity)]
  have Ha:(0:X)<2*K:=by positivity
  constructor
  · rw[le_div_iff₀ Ha];exact_mod_cast (by nlinarith only[Hf]:k*(2*K)<=b)
  · rw[div_lt_iff₀ Ha];exact_mod_cast (by nlinarith only[Hf,Ho]:b<(k+1)*(2*K))
 have Hl:min (Nat.floor (((b:X)/N)*v.length)) (v.length-1)=k:=by rw[Hg];exact min_eq_left (by omega)
 have Hw:kE v ((b:X)/N)=kD v k (((b:X)/N)*v.length-k):=by dsimp[kE];rw[if_neg Hv,Hl]
 rw[Hw]
 have Ht:((b:X)/N)*v.length-k=(rem:X)/(2*K):=by
  rw[Hu,Hf];push_cast
  have Ha:(2:X)*K≠0:=by positivity
  field_simp[Ha];ring
 rw[Ht];dsimp[kD];rw[getElem?_pos v k Hj];dsimp
 have Ha:(0:X)<2*K:=by positivity
 have Hr:0<=(rem:X)/(2*K):=by positivity
 have Hs:(rem:X)/(2*K)<=1:=by rw[div_le_one Ha];exact_mod_cast Ho.le
 by_cases Hm:rem<=K
 ·
  have Hh:(rem:X)/(2*K)<=1/2:=by rw[div_le_div_iff₀ Ha two_pos];exact_mod_cast (by nlinarith only[Hm]:rem*2<=1*(2*K))
  have Hp:kU v.length N K b=k:=by dsimp[kU];rw[if_neg hb.ne,if_pos (by rw[← Hn];exact Hm),← Hi]
  rw[if_pos Hh,Hp];let s:Z:=((2*((rem:X)/(2*K)):X):Z)*kv v[k]
  have Hq:s∈T0:=ky v[k] (t:=2*((rem:X)/(2*K))) (by linarith) (by linarith)
  change jr (v.take k).reverse (jr (v.take k) s)∈T0;rw[jw _ Hq.1];exact Hq
 ·
  have Hh:¬ ((rem:X)/(2*K)<=1/2):=by rw[not_le,div_lt_div_iff₀ two_pos Ha];exact_mod_cast (by nlinarith only[Hm]:1*(2*K)<rem*2)
  have Hp:kU v.length N K b=k+1:=by dsimp[kU];rw[if_neg hb.ne,if_neg (by rw[← Hn];exact Hm),← Hi]
  rw[if_neg Hh,Hp];let s:Z:=((2-2*((rem:X)/(2*K)):X):Z)*kv v[k]
  have Hq:s∈T0:=ky v[k] (t:=2-2*((rem:X)/(2*K))) (by linarith) (by linarith)
  change jr (v.take (k+1)).reverse (jr (v.take (k+1)) s)∈T0;rw[jw _ Hq.1];exact Hq
lemma kZ(v:List (Fin 3)) (Vm:v.length≠0)
  (hv:∀ z∈ball (0:Z) 1,jr v z=z):
  ∃ (N K:ℕ) (rightIdx:ℕ->ℕ) (gridWord:ℕ->ℕ->List (Fin 3)),
   0<N∧2<=K∧N=2*v.length*K ∧
   rightIdx 0=0∧rightIdx N=v.length ∧
   (∀ b<N,rightIdx (b+1)=rightIdx b ∨
    (rightIdx (b+1)=rightIdx b+1∧rightIdx b<v.length)) ∧
   (∀ a≤N,gridWord a 0=[]) ∧
   (∀ b≤N,gridWord 0 b=[]) ∧
   (∀ a≤N,a≠0-> gridWord a N=v.reverse) ∧
   (∀ b<N,b≠0-> gridWord N b=(v.take (rightIdx b)).reverse) ∧
   (∀ a b,a<N->b<N ->
    ∃ z_star∈ball (0:Z) 1,
     jr (gridWord a b) z_star∈T0 ∧
     jr (gridWord (a+1) b) z_star∈T0 ∧
     jr (gridWord (a+1) (b+1)) z_star∈T0 ∧
     jr (gridWord a (b+1)) z_star∈T0):=by
 classical
 have hm:0<v.length:=Nat.pos_of_ne_zero Vm;obtain⟨m,H1⟩:∃ m:ℕ,m=v.length:=⟨_,rfl⟩;let Kdom:Set (X × X):=Icc 0 1 ×ˢ Icc 0 1;have Hk:IsCompact Kdom:=isCompact_Icc.prod isCompact_Icc;let H:X × X->Z:=fun p => (p.1:Z)*kE v p.2
 have Hc:ContinuousOn H Kdom:=by
  have h1:ContinuousOn (fun p:X × X => (p.1:Z)) Kdom:=
   (continuous_ofReal.comp continuous_fst).continuousOn
  have h2:ContinuousOn (fun p:X × X => kE v p.2) Kdom:=
   (kK v).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  exact h1.mul h2
 have Hb:∀ p∈Kdom,H p∈ball (0:Z) 1:=fun p hp => by
  have Vn:=kJ v hp.2.1 hp.2.2
  rw[mem_ball,dist_zero_right]at Vn ⊢
  dsimp[H];rw[norm_mul,Complex.norm_of_nonneg hp.1.1];exact (mul_le_of_le_one_left (norm_nonneg _) hp.1.2).trans_lt Vn
 obtain⟨p_max,H9,H8⟩:=Hk.exists_isMaxOn (⟨(0,0),by simp only[Icc_prod_Icc,mem_Icc,Std.le_refl,Prod.mk_le_mk,zero_le_one,and_self,Kdom]⟩)
  (continuous_norm.comp_continuousOn Hc)
 obtain⟨r,Vj⟩:∃ r:X,r=‖H p_max‖:=⟨_,rfl⟩
 have Vh:0<=r:=by rw[Vj];exact norm_nonneg _
 have Vi:r<1:=by
  rw[Vj];have:=Hb p_max H9;simpa[mem_ball,dist_zero_right] using this
 have Hd:∀ p∈Kdom,‖H p‖<=r:=fun p hp => by rw[Vj];exact H8 hp
 obtain⟨F,hF⟩:=j3 Vh Vi;obtain⟨F_sym,Ha⟩:∃ F_sym:Finset (List (Fin 3)),F_sym=F.image List.reverse:=⟨_,rfl⟩
 have Vl:∀ g:List (Fin 3),IsClosed { z:Z | z∈ball (0:Z) 1∧jr g z∈T0 }:=by
  intro g
  have HR:{ z:Z | z∈ball (0:Z) 1∧jr g z∈T0 }=jr g.reverse '' T0:=by
   ext z;constructor
   ·
    rintro ⟨hz,HY⟩;exact⟨jr g z,HY,jw g hz⟩
   ·
    rintro ⟨x,hx,rfl⟩
    refine⟨jv g.reverse hx.1,?_⟩
    have hc:jr g (jr g.reverse x)=x:=by simpa[List.reverse_reverse] using jw g.reverse hx.1
    rw[hc];exact hx
  rw[HR]
  exact (kA.image_of_continuousOn
   ((kC g.reverse).mono (fun _ hx => hx.1))).isClosed
 let badUnion:X × X->Set Z:=fun p =>
  ⋃ g∈(F_sym.filter fun g => ¬ (jr g (H p)∈T0)),{ z:Z | z∈ball (0:Z) 1∧jr g z∈T0 }
 have HI:∀ p:X × X,IsClosed (badUnion p):=fun p =>
  isClosed_biUnion_finset fun g _ => Vl g
 have He:∀ p:X × X,H p∉badUnion p:=by
  intro p H2;simp only[badUnion,mem_iUnion,Finset.mem_filter,exists_prop]at H2;obtain⟨g,⟨_,H3⟩,_,hg⟩:=H2;exact H3 hg
 have HZ:∀ p∈Kdom,∃ δ:X,0<δ ∧
   ∀ q∈Kdom,dist q p<δ->H q∉badUnion p:=by
  intro p hp;have H5:IsOpen ((badUnion p)ᶜ):=(HI p).isOpen_compl;obtain⟨ε,Vu,HJ⟩:=isOpen_iff.1 H5 (H p) (He p);obtain⟨δ,Vo,HM⟩:=Metric.continuousOn_iff.1 Hc p hp ε Vu;exact⟨δ,Vo,fun q hq Vg => HJ (HM q hq Vg)⟩
 choose δ_fn Vr Vs using HZ
 let U_ball:X × X->Set (X × X):=fun p =>
  if hp:p∈Kdom then ball p (δ_fn p hp/2) else ∅
 have HA:Kdom⊆⋃ p∈Kdom,U_ball p:=fun p hp =>
  mem_biUnion hp (by simp only[hp,↓reduceDIte,mem_ball,dist_self,div_pos (Vr p hp) two_pos,U_ball])
 obtain⟨S_cov_set,Hz,Hw,Hv⟩:=Hk.elim_finite_subcover_image
  (fun p _ => by by_cases hp:p∈Kdom <;> simp only[hp,↓reduceDIte,isOpen_ball,U_ball,isOpen_empty])
  HA
 obtain⟨S_cov,Hu⟩:∃ S_cov:Finset (X × X),S_cov=Hw.toFinset:=⟨_,rfl⟩;have Hy:↑S_cov⊆Kdom:=fun p hp => Hz (Hw.mem_toFinset.1 (Hu ▸ hp))
 have Ht:Kdom⊆⋃ p∈S_cov,U_ball p:=fun p hp => by
  obtain⟨q,hq,Va⟩:=mem_iUnion₂.1 (Hv hp);exact mem_iUnion₂.2 ⟨q,Hu ▸ Hw.mem_toFinset.2 hq,Va⟩
 have Hx:S_cov.Nonempty:=by
  by_contra h
  rw[Finset.not_nonempty_iff_eq_empty]at h
  have h0:(0,0)∈Kdom:=by simp only[Icc_prod_Icc,mem_Icc,Std.le_refl,Prod.mk_le_mk,zero_le_one,and_self,Kdom]
  have:=Ht h0;simp only[h,Finset.notMem_empty,iUnion_of_empty,iUnion_empty,mem_empty_iff_false]at this
 obtain⟨δ,Vp⟩:∃ δ:X,δ=S_cov.inf' Hx fun p => if hp:p∈Kdom then δ_fn p hp/2 else 1:=⟨_,rfl⟩
 have Vq:0<δ:=by
  rw[Vp,Finset.lt_inf'_iff];intro p hp;have H6:=Hy hp;simp only[H6,↓reduceDIte];exact div_pos (Vr p H6) two_pos
 obtain⟨Knat,Hl⟩:=exists_nat_gt (1/δ);obtain⟨K,Hi⟩:∃ K:ℕ,K=max 2 Knat:=⟨_,rfl⟩
 have Hg:2<=K:=by rw[Hi];exact le_max_left 2 Knat
 have Hn:(1:X)/K<δ:=by
  have Hm:(0:X)<K:=by positivity
  have HX:1/δ<(K:X):=Hl.trans_le (by rw[Hi];exact_mod_cast le_max_right 2 Knat)
  exact (div_lt_iff₀ Hm).2 ((div_lt_iff₀ Vq).1 HX |>.trans_eq (mul_comm _ _))
 obtain⟨N,Hp⟩:∃ N:ℕ,N=2*m*K:=⟨_,rfl⟩;have H0:0< m:=H1 ▸ hm
 have Hj:0<K:=by omega
 have Hq:0<N:=by rw[Hp];positivity
 have Hs:(1:X)/N<δ:=by
  have Hh:K<=N:=by
   rw[Hp];have:1<=2*m:=by rw[H1];omega
   nlinarith only[this]
  have Hm:(0:X)<K:=by positivity
  have Hr:(0:X)<N:=by positivity
  have h1:(1:X)/N<=1/K:=one_div_le_one_div_of_le Hm (by exact_mod_cast Hh)
  exact h1.trans_lt Hn
 let rightIdx:ℕ->ℕ:=kU v.length N K
 let gridWord:ℕ->ℕ->List (Fin 3):=fun a b =>
  if ha:a<=N then
   if hb:b<=N then
    if a=0 then []
    else if b=0 then []
    else if b=N then v.reverse
    else if a=N then (v.take (rightIdx b)).reverse
    else (j2 (H ((a:X)/N,(b:X)/N))
     (Hb _ ⟨⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast ha) (Nat.cast_nonneg _)⟩,
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast hb) (Nat.cast_nonneg _)⟩⟩)).choose
   else []
  else []
 have HW:∀ a b,a<=N->b<=N ->
   jr (gridWord a b) (H ((a:X)/N,(b:X)/N))∈T0:=by
  intro a b ha hb;dsimp[gridWord];rw[dif_pos ha,dif_pos hb]
  by_cases HC:a=0
  · simp only[HC,↓reduceIte,CharP.cast_eq_zero,zero_div,ofReal_zero,zero_mul,jr,qW qV,H]
  ·
   by_cases HG:b=0
   · simp only[HC,↓reduceIte,HG,CharP.cast_eq_zero,zero_div,ofReal_div,ofReal_natCast,kL,mul_zero,jr,qW qV,H]
   ·
    by_cases HH:b=N
    ·
     have Ho:(N:X)≠0:=Nat.cast_ne_zero.2 Hq.ne';simp only[HC,HH,Hq.ne',↓reduceIte,div_self Ho,H,kM];rw[hv 0 (mem_ball_self one_pos),mul_zero]
     have Vk:jr v.reverse 0=0:=by
      have:=jw v (mem_ball_self one_pos);rwa [hv 0 (mem_ball_self one_pos)]at this
     rw[Vk];exact qW qV
    ·
     by_cases HD:a=N
     ·
      have Ho:(N:X)≠0:=Nat.cast_ne_zero.2 Hq.ne';simp only[HG,HH,HD,Hq.ne',↓reduceIte,div_self Ho,ofReal_one,one_mul,H];exact kY v Vm Hg (H1 ▸ Hp) (Nat.lt_of_le_of_ne hb HH)
     ·
      simp only[HC,HG,HH,HD,↓reduceIte]
      exact (j2 (H ((a:X)/N,(b:X)/N))
       (Hb _ ⟨⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast ha) (Nat.cast_nonneg _)⟩,
        ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast hb) (Nat.cast_nonneg _)⟩⟩)).choose_spec
 have HL:∀ a b,a<N->b<N ->
   ∃ z_star∈ball (0:Z) 1,
    jr (gridWord a b) z_star∈T0 ∧
    jr (gridWord (a+1) b) z_star∈T0 ∧
    jr (gridWord (a+1) (b+1)) z_star∈T0 ∧
    jr (gridWord a (b+1)) z_star∈T0:=by
  intro a b ha hb
  have Hf:((a:X)/N,(b:X)/N)∈Kdom:=
   ⟨⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast ha.le) (Nat.cast_nonneg _)⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast hb.le) (Nat.cast_nonneg _)⟩⟩
  have HO:=Ht Hf;simp only[mem_iUnion,exists_prop]at HO;obtain⟨p₀,Vb,Vd⟩:=HO;have Vc:=Hy Vb;simp only[U_ball,Vc,↓reduceDIte,mem_ball]at Vd
  have Vt:δ<=δ_fn p₀ Vc/2:=by
   have:=Finset.inf'_le (fun p => if hp:p∈Kdom then δ_fn p hp/2 else 1) Vb;rw[← Vp]at this;simpa[Vc] using this
  have HN:∀ a' b' (HB:a'<=N) (HF:b'<=N)
    (HE:a'=a∨a'=a+1) (HK:b'=b∨b'=b+1),
    jr (gridWord a' b') (H p₀)∈T0:=by
   intro a' b' HB HF HE HK;let q:X × X:=((a':X)/N,(b':X)/N)
   have Ve:q∈Kdom:=
    ⟨⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     div_le_one_of_le₀ (by exact_mod_cast HB) (Nat.cast_nonneg _)⟩,
     ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     div_le_one_of_le₀ (by exact_mod_cast HF) (Nat.cast_nonneg _)⟩⟩
   have HP:dist q ((a:X)/N,(b:X)/N)<=1/N:=by
    rw[Prod.dist_eq,max_le_iff];have Hr:(0:X)<N:=Nat.cast_pos.2 Hq;constructor
    ·
     rcases HE with rfl | rfl
     · simp only[dist_self,one_div,inv_nonneg,Nat.cast_nonneg,q]
     ·
      rw[Real.dist_eq,show ((a+1:ℕ):X)/N-(a:X)/N=1/N by push_cast;ring,
       abs_of_pos (one_div_pos.2 Hr)]
    ·
     rcases HK with rfl | rfl
     · simp only[dist_self,one_div,inv_nonneg,Nat.cast_nonneg,q]
     ·
      rw[Real.dist_eq,show ((b+1:ℕ):X)/N-(b:X)/N=1/N by push_cast;ring,
       abs_of_pos (one_div_pos.2 Hr)]
   have HQ:dist q p₀<δ_fn p₀ Vc:=
    (dist_triangle q _ p₀).trans_lt (by linarith[HP,Hs,Vt,Vd])
   have H4:=Vs p₀ Vc q Ve HQ;have HV:=HW a' b' HB HF;obtain⟨g',HS,HT⟩:=hF (gridWord a' b').reverse (jr (gridWord a' b') (H q)) HV
    (by rw[jw _ (Hb q Ve)];exact Hd q Ve)
   have HU:jr g'.reverse (H p₀)∈T0:=by
    by_contra H3
    apply H4
    simp only[badUnion,mem_iUnion,Finset.mem_filter,exists_prop,mem_ofPred_eq]
    refine⟨g'.reverse,⟨Ha ▸ Finset.mem_image_of_mem _ HS,H3⟩,Hb q Ve,?_⟩
    have Vf:jr g'.reverse (H q)=jr (gridWord a' b') (H q):=by
     have h1:H q=jr g' (jr (gridWord a' b') (H q)):=by rw[← HT _ HV.1,jw _ (Hb q Ve)]
     calc jr g'.reverse (H q)
         = jr g'.reverse (jr g' (jr (gridWord a' b') (H q))):=by nth_rw 1 [h1]
       _=jr (gridWord a' b') (H q):=jw g' HV.1
    rw[Vf];exact HV
   have H7:jr (gridWord a' b') (H p₀)=jr g'.reverse (H p₀):=by
    have h1:H p₀=jr g' (jr (gridWord a' b') (H p₀)):=by rw[← HT _ (jv _ (Hb p₀ Vc)),jw _ (Hb p₀ Vc)]
    calc jr (gridWord a' b') (H p₀)
        = jr g'.reverse (jr g' (jr (gridWord a' b') (H p₀))):=
          (jw g' (jv _ (Hb p₀ Vc))).symm
      _=jr g'.reverse (H p₀):=by rw[← h1]
   rw[H7];exact HU
  refine⟨H p₀,Hb p₀ Vc,?_,?_,?_,?_⟩
  · exact HN a b ha.le hb.le (Or.inl rfl) (Or.inl rfl)
  · exact HN (a+1) b ha hb.le (Or.inr rfl) (Or.inl rfl)
  · exact HN (a+1) (b+1) ha hb (Or.inr rfl) (Or.inr rfl)
  · exact HN a (b+1) ha.le hb (Or.inl rfl) (Or.inr rfl)
 refine⟨N,K,rightIdx,gridWord,Hq,Hg,H1 ▸ Hp,
  kV Hq,kW v.length N K,
  fun b hb => kX Hg (H1 ▸ Hp) hb,?_,?_,?_,?_,HL⟩
 · intro a ha;dsimp[gridWord];split_ifs;all_goals rfl
 · intro b hb;dsimp[gridWord];split_ifs;all_goals rfl
 · intro a ha HC;dsimp[gridWord];rw[dif_pos ha,dif_pos le_rfl,if_neg HC,if_neg Hq.ne',if_pos rfl]
 · intro b hb HG;dsimp[gridWord];rw[dif_pos le_rfl,dif_pos hb.le,if_neg Hq.ne',if_neg HG,if_neg hb.ne,if_pos rfl]
lemma k0(v:List (Fin 3))
  (hv:∀ z∈ball (0:Z) 1,jr v z=z):
  ∀ ζ:Z,js v ζ=ζ:=by
 by_cases HP:v.length=0
 ·
  have:v=[]:=List.length_eq_zero_iff.1 HP;subst this;intro ζ;rfl
 obtain⟨N,K,rightIdx,gridWord,Hd,Hb,Hc,HJ,HH,
  HI,Hw,Hx,Hz,Hy,Hs⟩:=
  kZ v HP hv
 let E:(ℕ × ℕ)->(ℕ × ℕ)->Z->Z:=fun p q =>
  js (kP (gridWord p.1 p.2) (gridWord q.1 q.2))
 have Ha:∀ a b,a<N->b<N->∀ ζ:Z,
   E (a,b) (a+1,b) (E (a+1,b) (a+1,b+1) ζ) =
    E (a,b) (a,b+1) (E (a,b+1) (a+1,b+1) ζ):=by
  intro a b ha hb ζ;obtain⟨z_star,hz,HQ,HS,HT,HR⟩:=Hs a b ha hb;let x_star:=jr (gridWord a b) z_star;have H0:jr (gridWord a b) z_star=x_star:=rfl
  have H2:jr (gridWord (a+1) b) z_star=x_star:=
   (kR hz HS HQ).1
  have H3:jr (gridWord (a+1) (b+1)) z_star=x_star:=
   (kR hz HT HS).1.trans H2
  have H1:jr (gridWord a (b+1)) z_star=x_star:=
   (kR hz HR HQ).1
  have HA:∀ y:Z,E (a,b+1) (a,b) (E (a,b) (a,b+1) y)=y:=by
   intro y;let el:=[((a,b+1),(a,b)),((a,b),(a,b+1))]
   have Hu:∀ u∈ball (0:Z) 1,
     jr (el.flatMap fun e => kP (gridWord e.1.1 e.1.2) (gridWord e.2.1 e.2.2)) u=u:=by
    intro u hu;simp only[el,List.flatMap_cons,List.flatMap_nil,List.append_nil,jt];have h1:=(kR hz HR HQ).2.1;have h2:=(kR hz HQ HR).2.1
    rw[← h2 _ hu,jt,
     ← h1 _ (jv _ (jv _ hu)),jt,
     jw _ (jv _ hu)]
    have HG:jr (gridWord a (b+1)) (jr (gridWord a (b+1)).reverse u)=u:=by simpa[List.reverse_reverse] using jw (gridWord a (b+1)).reverse hu
    rw[HG]
   have HF:=kS (fun p:ℕ × ℕ => gridWord p.1 p.2) el hz HQ (by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact⟨H1,H0⟩
    · rcases List.mem_singleton.1 he with rfl;exact⟨H0,H1⟩) Hu y
   simpa[el,E,ju] using HF
  have HB:∀ y:Z,E (a+1,b+1) (a,b+1) (E (a,b+1) (a+1,b+1) y)=y:=by
   intro y;let el:=[((a+1,b+1),(a,b+1)),((a,b+1),(a+1,b+1))]
   have Hu:∀ u∈ball (0:Z) 1,
     jr (el.flatMap fun e => kP (gridWord e.1.1 e.1.2) (gridWord e.2.1 e.2.2)) u=u:=by
    intro u hu;simp only[el,List.flatMap_cons,List.flatMap_nil,List.append_nil,jt];have h1:=(kR hz HT HR).2.1;have h2:=(kR hz HR HT).2.1
    rw[← h2 _ hu,jt,
     ← h1 _ (jv _ (jv _ hu)),jt,
     jw _ (jv _ hu)]
    simpa[List.reverse_reverse] using jw (gridWord (a+1) (b+1)).reverse hu
   have HF:=kS (fun p:ℕ × ℕ => gridWord p.1 p.2) el hz HQ (by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact⟨H3,H1⟩
    · rcases List.mem_singleton.1 he with rfl;exact⟨H1,H3⟩) Hu y
   simpa[el,E,ju] using HF
  let sq_el:=[((a,b),(a+1,b)),((a+1,b),(a+1,b+1)),
         ((a+1,b+1),(a,b+1)),((a,b+1),(a,b))]
  have HN:∀ u∈ball (0:Z) 1,
    jr (sq_el.flatMap fun e => kP (gridWord e.1.1 e.1.2) (gridWord e.2.1 e.2.2)) u=u:=by
   intro u hu;simp only[sq_el,List.flatMap_cons,List.flatMap_nil,List.append_nil,jt];have h1:=(kR hz HQ HS).2.1;have h2:=(kR hz HS HT).2.1;have h3:=(kR hz HT HR).2.1;have h4:=(kR hz HR HQ).2.1
   rw[← h4 _ hu,jt,
    ← h3 _ (jv _ (jv _ hu)),jt,
    jw _ (jv _ hu),
    ← h2 _ (jv _ (jv _ hu)),jt,
    jw _ (jv _ hu),
    ← h1 _ (jv _ (jv _ hu)),jt,
    jw _ (jv _ hu)]
   simpa[List.reverse_reverse] using jw (gridWord a b).reverse hu
  have HM:=kS (fun p:ℕ × ℕ => gridWord p.1 p.2) sq_el hz HQ (by
   intro e he
   rcases List.mem_cons.1 he with rfl | he;exact⟨H0,H2⟩
   rcases List.mem_cons.1 he with rfl | he;exact⟨H2,H3⟩
   rcases List.mem_cons.1 he with rfl | he;exact⟨H3,H1⟩
   rcases List.mem_singleton.1 he with rfl;exact⟨H1,H0⟩) HN
   (E (a,b) (a,b+1) (E (a,b+1) (a+1,b+1) ζ))
  simp only[sq_el,List.flatMap_cons,List.flatMap_nil,List.append_nil,ju]at HM
  change E (a,b) (a+1,b) (E (a+1,b) (a+1,b+1)
   (E (a+1,b+1) (a,b+1) (E (a,b+1) (a,b)
    (E (a,b) (a,b+1) (E (a,b+1) (a+1,b+1) ζ))))) =
   E (a,b) (a,b+1) (E (a,b+1) (a+1,b+1) ζ) at HM
  rw[HA,HB]at HM;exact HM
 have HE:∀ n₁ a b,a+n₁<=N->b<N->∀ ζ:Z,
   kN E a n₁ b (kO E (a+n₁) b 1 ζ) =
    kO E a b 1 (kN E a n₁ (b+1) ζ):=by
  intro n₁
  induction n₁ with
  | zero => intro a b _ _ ζ;simp only[kN,kO,add_zero]
  | succ k ih =>
   intro a b Hl hb ζ;simp only[kN,kO]
   have Hk:a<N:=by omega
   have ih_step:=ih (a+1) b (by omega) hb ζ
   simp only[kO]at ih_step
   rw[show a+(k+1)=a+1+k by omega]
   rw[ih_step,← Ha a b Hk hb]
 have HD:∀ n₂ n₁ a b,a+n₁<=N->b+n₂<=N->∀ ζ:Z,
   kN E a n₁ b (kO E (a+n₁) b n₂ ζ) =
    kO E a b n₂ (kN E a n₁ (b+n₂) ζ):=by
  intro n₂
  induction n₂ with
  | zero => intro n₁ a b _ _ ζ;simp only[kO,add_zero]
  | succ l ih =>
   intro n₁ a b Hl Hr ζ
   have Hq:b<N:=by omega
   have h1:=ih n₁ a (b+1) Hl (by omega) ζ
   have h2:=HE n₁ a b Hl Hq (kO E (a+n₁) (b+1) l ζ)
   simp only[kO]at h2 ⊢
   rw[h2,h1,show b+1+l=b+(l+1) by omega]
 have Hf:∀ w:List (Fin 3),kP w w=[]:=fun w =>
  kQ (by decide:[]∈jn) fun z hz => by
   rw[jt];change jr w (jr w.reverse z)=z;simpa[List.reverse_reverse] using jw w.reverse hz
 have He:∀ ζ:Z,kN E 0 N 0 ζ=ζ:=by
  intro ζ
  have Hm:∀ n a,a+n<=N->kN E a n 0 ζ=ζ:=by
   intro n
   induction n with
   | zero => intro a _;rfl
   | succ k ih =>
    intro a Hl;simp only[kN,ih (a+1) (by omega)]
    have HU:gridWord a 0=[]:=Hw a (by linarith)
    have HV:gridWord (a+1) 0=[]:=Hw (a+1) (by linarith)
    simp only[E,HU,HV,Hf,js]
  exact Hm N 0 (by omega)
 have Hg:∀ ζ:Z,kO E 0 0 N ζ=ζ:=by
  intro ζ
  have Hm:∀ n b,b+n<=N->kO E 0 b n ζ=ζ:=by
   intro n
   induction n with
   | zero => intro b _;rfl
   | succ k ih =>
    intro b Hr;simp only[kO,ih (b+1) (by omega)]
    have HW:gridWord 0 b=[]:=Hx b (by linarith)
    have HX:gridWord 0 (b+1)=[]:=Hx (b+1) (by linarith)
    simp only[E,HW,HX,Hf,js]
  exact Hm N 0 (by omega)
 have Hi:∀ ζ:Z,kN E 0 N N ζ=ζ:=by
  intro ζ
  have Hm:∀ n a,a+n<=N->kN E a n N ζ=ζ:=by
   intro n
   induction n with
   | zero => intro a _ ;rfl
   | succ k ih =>
    intro a Hl;simp only[kN,ih (a+1) (by omega)]
    have HU:gridWord a N=(if a=0 then [] else v.reverse):=by
     by_cases Hj:a=0
     · simp only[Hj,Hx N le_rfl,↓reduceIte]
     · simp only[Hz a (by linarith) Hj,Hj,↓reduceIte]
    have HV:gridWord (a+1) N=v.reverse:=
     Hz (a+1) (by linarith) (Nat.succ_ne_zero a)
    have Hv:∀ z∈ball (0:Z) 1,jr (gridWord a N ++ (gridWord (a+1) N).reverse) z=z:=by
     intro z hz;rw[HU,HV]
     split_ifs
     · simp only[List.nil_append,List.reverse_reverse,hv z hz]
     ·
      simp only[jt,List.reverse_reverse];exact jw v hz
    have Ht:kP (gridWord a N) (gridWord (a+1) N)=[]:=
     kQ (by decide:[]∈jn) Hv
    simp only[E,Ht,js]
  exact Hm N 0 (by omega)
 have Hh:∀ ζ:Z,kO E N 0 N ζ=js v ζ:=by
  have Hm:∀ n b,b+n=N->∀ ζ:Z,kO E N b n ζ=js (v.drop (rightIdx b)) ζ:=by
   intro n
   induction n with
   | zero =>
    intro b hb ζ
    have Hp:b=N:=by omega
    subst Hp;rw[HH,List.drop_length];rfl
   | succ k ih =>
    intro b hb ζ
    have Hq:b<N:=by omega
    simp only[kO,ih (b+1) (by omega) ζ]
    have HW:gridWord N b=(if b=0 then [] else (v.take (rightIdx b)).reverse):=by
     by_cases Hn:b=0
     · simp only[Hn,Hw N le_rfl,↓reduceIte]
     · simp only[Hy b Hq Hn,Hn,↓reduceIte]
    have HZ:∀ u∈ball (0:Z) 1,jr (gridWord N b) u=jr (v.take (rightIdx b)).reverse u:=by
     intro u hu;rw[HW];split_ifs with Hn
     · rw[Hn,HJ];rfl
     · rfl
    have HY:∀ u∈ball (0:Z) 1,
      jr (gridWord N (b+1)).reverse u=jr (v.take (rightIdx (b+1))) u:=by
     intro u hu
     by_cases Ho:b+1=N
     · rw[Ho,Hz N le_rfl Hd.ne',HH,List.reverse_reverse,List.take_length]
     · rw[Hy (b+1) (by omega) (Nat.succ_ne_zero b),List.reverse_reverse]
    rcases HI b Hq with HL | ⟨HO,HK⟩
    ·
     have Hu:∀ u∈ball (0:Z) 1,
       jr (gridWord N b ++ (gridWord N (b+1)).reverse) u=jr [] u:=by
      intro u hu
      rw[jt,HY u hu,HZ _ (jv _ hu),HL,
       jw _ hu];rfl
     have Ht:kP (gridWord N b) (gridWord N (b+1))=[]:=
      kQ (by decide:[]∈jn) Hu
     simp only[E,Ht,js,HL]
    ·
     have Hu:∀ u∈ball (0:Z) 1,
       jr (gridWord N b ++ (gridWord N (b+1)).reverse) u=jr [v[rightIdx b]] u:=by
      intro u hu
      rw[jt,HY u hu,HZ _ (jv _ hu),HO,
       List.take_succ_eq_append_getElem HK,jt,
       jw _ (jv _ hu)]
     have Ht:kP (gridWord N b) (gridWord N (b+1))=[v[rightIdx b]]:=
      kQ (kT v[rightIdx b]) Hu
     simp only[E,Ht,js]
     rw[HO,← show js (v[rightIdx b] :: v.drop (rightIdx b+1)) ζ =
       qX v[rightIdx b] (js (v.drop (rightIdx b+1)) ζ) from rfl,
      List.cons_getElem_drop_succ]
  intro ζ;have:=Hm N 0 (zero_add N) ζ;rwa [HJ,List.drop_zero]at this
 intro ζ;have HC:=HD N N 0 0 (zero_add N).le (zero_add N).le ζ;simp only[zero_add]at HC;rw[He,Hg,Hi,Hh]at HC;exact HC
lemma k1{w₁ w₂:List (Fin 3)} {z:Z} (hz:z∈ball (0:Z) 1)
  (Hf:jr w₁ z∈T0) (Hg:jr w₂ z∈T0):
  jr w₁ z=jr w₂ z ∧
  ∃ w₀∈jn,
   (∀ u∈ball (0:Z) 1,jr (w₁ ++ w₂.reverse) u=jr w₀ u) ∧
   (∀ ζ:Z,js (w₁ ++ w₂.reverse) ζ=js w₀ ζ) ∧
   (w₀=[] ∨
    (∃ i:Fin 3,w₀=[i]∧W (jr w₂ z-qH i)=R2) ∨
    (∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧jr w₂ z=j5 k∧∀ a∈w₀,a=i∨a=j)):=by
 have Hb:jr (w₁ ++ w₂.reverse) (jr w₂ z)=jr w₁ z:=by rw[jt,jw w₂ hz]
 obtain⟨w₀,Hi,Hc⟩:=jW Hg Hf Hb
 have Hh:jr w₀ (jr w₂ z)∈T0:=by rw[← Hc _ Hg.1,Hb];exact Hf
 obtain⟨Hd,Ha⟩:=kk Hi Hg Hh
 refine⟨?_,w₀,Hi,Hc,?_,Ha⟩
 · rw[← Hb,Hc _ Hg.1,Hd]
 ·
  intro ζ
  have He:∀ u∈ball (0:Z) 1,jr ((w₁ ++ w₂.reverse) ++ w₀.reverse) u=u:=by
   intro u hu;rw[jt,Hc _ (jv _ hu)];simpa[List.reverse_reverse] using jw w₀.reverse hu
  have hc:=k0 ((w₁ ++ w₂.reverse) ++ w₀.reverse) He (js w₀ ζ);rw[ju,jx w₀ ζ]at hc;exact hc
end
end BlochAG
section
open _root_.Complex hiding sqrt Gamma sin cos
open Real Metric Set Filter Topology Function intervalIntegral MeasureTheory
namespace BlochAG
noncomputable section
lemma k2:(0:X)<1/2:=by norm_num
lemma k3:(0:X)<1/3:=by norm_num
lemma k4:(0:X)<2/3:=by norm_num
lemma k5:(0:X)<4/3:=by norm_num
lemma k6:(0:X)<1/4:=by norm_num
lemma k7:(0:X)<3/4:=by norm_num
lemma k8:(0:X)<1/6:=by norm_num
lemma k9:(0:X)<1/8:=by norm_num
lemma xc:(0:X)<3/8:=by norm_num
lemma xd:(0:X)<5/8:=by norm_num
lemma xe:(0:X)<7/8:=by norm_num
lemma xf:(0:X)<1/12:=by norm_num
lemma xg:(0:X)<5/12:=by norm_num
lemma xh:(0:X)<7/12:=by norm_num
lemma xi:(0:X)<11/12:=by norm_num
lemma xj:(0:X)<1/24:=by norm_num
lemma xk:(0:X)<13/24:=by norm_num
lemma xl:(0:X)<23/24:=by norm_num
lemma xm:(0:X)<25/24:=by norm_num
lemma xn:(0:X)<2/3-5/12:=by norm_num
lemma xo:(0:X)<2/3-1/12-5/12:=by norm_num
lemma xp:(0:X)<2/3-1/12:=by norm_num
lemma xq:(0:X)<=1/12:=by norm_num
lemma xr:(1/12:X)<1:=by norm_num
lemma xs:(0:X)<4/3-3/4:=by norm_num
lemma xt:(0:X)<4/3-5/12-3/4:=by norm_num
lemma xu:(0:X)<4/3-5/12:=by norm_num
lemma xv:(0:X)<=5/12:=by norm_num
lemma xw:(5/12:X)<1:=by norm_num
lemma xx:(0:X)<4/3-2/3:=by norm_num
lemma xy:(0:X)<4/3-1/3-2/3:=by norm_num
lemma xz:(0:X)<4/3-1/3:=by norm_num
lemma xA:(0:X)<=1/3:=by norm_num
lemma xB{x:X} (h:0<x):Gamma x≠0:=(gP h).ne'
lemma xC{x:X} (h:0<x):(Gamma x:Z)≠0:=ofReal_ne_zero.2 (xB h)
def xD(a b c:X) (s:Z) (t:X):Z:=
 (t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1) *
  (1-s*(t:Z))^((-a:Z))
def xE(a b c:X) (s:Z):Z:=
 ((Gamma c/(Gamma b*Gamma (c-b)):X):Z) *
  ∫ t in (0:X)..1,xD a b c s t
lemma xF{s:Z} (hs:¬ (1<= s.re∧s.im=0))
  {t:X} (Hf:0<=t) (Hg:t<=1):
  1-s*(t:Z)∈slitPlane:=by
 rw[mem_slitPlane_iff]
 by_cases Hb:(1-s*(t:Z)).im=0
 ·
  left
  have Hd:s.im*t=0:=by
   have h0:=Hb
   simp only[sub_im,one_im,mul_im,ofReal_re,ofReal_im,mul_zero,
    zero_sub,neg_eq_zero]at h0
   linarith
  rcases mul_eq_zero.mp Hd with Hc | Hh
  ·
   have He:s.re<1:=by
    by_contra Ha
    push Not at Ha;exact hs ⟨Ha,Hc⟩
   simp only[sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
   by_cases h0:0<= s.re <;> nlinarith only[h0,He,Hf,Hg]
  ·
   subst Hh;simp only[ofReal_zero,mul_zero,sub_zero,one_re,zero_lt_one]
 · right;exact Hb
lemma xG{s:Z} (hs:‖s‖<=1)
  {t:X} (Hb:0<=t) (Hc:t<1):
  0<(1-s*(t:Z)).re:=by
 have Ha:s.re<=1:=le_trans (re_le_norm s) hs;simp only[sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero];nlinarith only[Ha,Hb,Hc]
lemma xH{K:Set Z} (Ha:IsCompact K)
  (hK:∀ s∈K,¬ (1<= s.re∧s.im=0)):
  ∃ δ:X,0<δ∧∀ s∈K,∀ t∈Icc (0:X) 1,δ<=‖1-s*(t:Z)‖:=by
 by_cases He:K.Nonempty
 ·
  have Hb:IsCompact (K ×ˢ Icc (0:X) 1):=Ha.prod isCompact_Icc
  have Hc:ContinuousOn (fun p:Z × X => ‖1-p.1*(p.2:Z)‖) (K ×ˢ Icc 0 1):=
   ((continuous_const.sub (continuous_fst.mul (continuous_ofReal.comp continuous_snd))).norm).continuousOn
  obtain⟨⟨s₀,t₀⟩,Hg,Hd⟩:=Hb.exists_isMinOn (He.prod ⟨0,le_rfl,zero_le_one⟩) Hc
  have Hf:1-s₀*(t₀:Z)≠0:=
   slitPlane_ne_zero (xF (hK s₀ Hg.1) Hg.2.1 Hg.2.2)
  refine⟨‖1-s₀*(t₀:Z)‖,norm_pos_iff.mpr Hf,fun s hs t ht => ?_⟩
  exact Hd (show (s,t)∈K ×ˢ Icc 0 1 from ⟨hs,ht⟩)
 · exact⟨1,one_pos,fun s hs => absurd ⟨s,hs⟩ He⟩
lemma xI{b c:X} (hb:0<b) (Ha:0<c-b):
  IntervalIntegrable (fun t:X => ‖(t:Z)^((b:Z)-1) *
   (1-(t:Z))^((c:Z)-(b:Z)-1)‖) volume 0 1:=by
 have h1:=Complex.betaIntegral_convergent (u:=(b:Z)) (v:=((c-b:X):Z))
  (by simpa using hb) (by simpa using Ha)
 simpa[sub_sub] using h1.norm
lemma xJ{a b c:X} (hb:0<b) (Hc:0<c-b)
  {s:Z} (hs:¬ (1<= s.re∧s.im=0)):
  IntervalIntegrable (xD a b c s) volume 0 1:=by
 have Hd:ContinuousOn (fun t:X => (1-s*(t:Z))^((-a:Z))) (uIcc 0 1):=by
  rw[uIcc_of_le zero_le_one];intro t ht
  refine (ContinuousAt.cpow (continuous_const.sub (continuous_const.mul continuous_ofReal)).continuousAt continuousAt_const ?_).continuousWithinAt
  exact xF hs ht.1 ht.2
 have Ha:=Complex.betaIntegral_convergent (u:=(b:Z)) (v:=((c-b:X):Z))
  (by simpa using hb) (by simpa using Hc)
 have Hb:IntervalIntegrable (fun x:X =>
   (x:Z)^((b:Z)-1)*(1-(x:Z))^((c:Z)-(b:Z)-1)) volume 0 1:=by
  simpa[sub_sub] using Ha
 exact Hb.mul_continuousOn Hd
lemma xK{a b c:X} (hb:0<b) (Hb:0<c-a-b):
  IntervalIntegrable (xD a b c 1) volume 0 1:=by
 have Ha:=Complex.betaIntegral_convergent (u:=(b:Z)) (v:=((c-a-b:X):Z))
  (by simpa using hb) (by simpa using Hb)
 have Hc:(fun x:X => (x:Z)^((b:Z)-1)*(1-(x:Z))^(((c-a-b:X):Z)-1)) =ᵐ[volume.restrict (Ioc 0 1)]
   xD a b c 1:=by
  have He:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  filter_upwards[ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae He] with t ht Hg
  have Hf:0<1-t:=sub_pos.2 (lt_of_le_of_ne ht.2 Hg)
  have Hh:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
  have Hd:((1-t:X):Z)≠0:=ofReal_ne_zero.2 Hf.ne';simp only[xD,one_mul,Hh,mul_assoc];congr 1;rw[← cpow_add _ _ Hd];congr 1;push_cast;ring
 have h1:IntegrableOn (xD a b c 1) (Ioc 0 1) volume:=
  Integrable.congr Ha.1 Hc
 rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one];exact h1
lemma xL{a b c:X} (hb:0<b) (Hf:0<c-b) (hc:0<c):
  xE a b c 0=1:=by
 dsimp[xE]
 have Hg:(∫ t in (0:X)..1,xD a b c 0 t) =
   betaIntegral (b:Z) ((c:Z)-(b:Z)):=by
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only[xD,sub_sub,zero_mul,sub_zero,one_cpow,mul_one]
 rw[Hg];have He:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(b:Z)) (t:=(c:Z)-(b:Z))
  (by simpa using hb) (by simpa using Hf)
 have Hd:(b:Z)+((c:Z)-(b:Z))=(c:Z):=by ring
 rw[Hd,show (c:Z)-(b:Z)=((c-b:X):Z) by push_cast;rfl,
  Gamma_ofReal,Gamma_ofReal,Gamma_ofReal]at He
 have Ha:(Gamma b:Z)≠0:=ofReal_ne_zero.2 (gP hb).ne';have Hc:(Gamma (c-b):Z)≠0:=ofReal_ne_zero.2 (gP Hf).ne';have Hb:(Gamma c:Z)≠0:=ofReal_ne_zero.2 (gP hc).ne';push_cast;field_simp[Hb,Ha,Hc]
 rw[show ((c-b:X):Z)=(c:Z)-(b:Z) by push_cast;rfl]at He
 linear_combination -He
lemma xM{a b c:X} (hb:0<b) (Hh:0<c-b) (Hg:0<c-a-b)
  (Hf:0<c-a):
  xE a b c 1 =
   ((Gamma c*Gamma (c-a-b) /
    (Gamma (c-a)*Gamma (c-b)):X):Z):=by
 dsimp[xE]
 have Hi:(∫ t in (0:X)..1,xD a b c 1 t) =
   betaIntegral (b:Z) ((c:Z)-(a:Z)-(b:Z)):=by
  refine intervalIntegral.integral_congr_ae ?_
  have Hj:∀ᵐ t ∂volume,t≠(1:X):=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  filter_upwards[Hj] with t Hn ht
  rw[uIoc_of_le zero_le_one]at ht;have Hl:0<1-t:=sub_pos.2 (lt_of_le_of_ne ht.2 Hn)
  have Hm:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
  have Hk:((1-t:X):Z)≠0:=ofReal_ne_zero.2 Hl.ne';simp only[xD,one_mul,Hm,mul_assoc];congr 1;rw[← cpow_add _ _ Hk];congr 1;ring
 rw[Hi];have He:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(b:Z)) (t:=(c:Z)-(a:Z)-(b:Z))
  (by simpa using hb) (by simpa using Hg)
 have Hd:(b:Z)+((c:Z)-(a:Z)-(b:Z))=((c-a:X):Z):=by push_cast;ring
 rw[Hd,show (c:Z)-(a:Z)-(b:Z)=((c-a-b:X):Z) by push_cast;rfl,
  Gamma_ofReal,Gamma_ofReal,Gamma_ofReal]at He
 have Ha:(Gamma b:Z)≠0:=ofReal_ne_zero.2 (gP hb).ne';have Hc:(Gamma (c-b):Z)≠0:=ofReal_ne_zero.2 (gP Hh).ne';have Hb:(Gamma (c-a):Z)≠0:=ofReal_ne_zero.2 (gP Hf).ne';push_cast;field_simp[Ha,Hc,Hb]
 rw[show ((c-a-b:X):Z)=(c:Z)-(a:Z)-(b:Z) by push_cast;rfl]at He
 linear_combination -(Gamma c:Z)*He
def xN:Set Z:={ s:Z | ¬ (1<= s.re∧s.im=0) }
lemma xO:IsOpen xN:=by
 have Ha:xN=(fun s:Z => 1-s) ⁻¹' slitPlane:=by
  ext s
  simp only[xN,Set.mem_ofPred,mem_preimage,mem_slitPlane_iff,sub_re,one_re,
   sub_im,one_im,zero_sub,sub_pos,not_and]
  constructor <;> intro h
  ·
   by_cases He:1<= s.re
   · exact Or.inr (neg_ne_zero.mpr (h He))
   · exact Or.inl (lt_of_not_ge He)
  ·
   intro He
   rcases h with Hc | Hd
   · linarith
   · exact fun Hb => Hd (by simp only[Hb,neg_zero])
 rw[Ha];exact Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
lemma xP:ball (0:Z) 1⊆xN:=by
 intro s hs h;rw[mem_ball,dist_zero_right]at hs;have:=le_trans h.1 (re_le_norm s);linarith
lemma xQ{a b c:X} (hb:0<b) (Hb:0<c-b)
  (Ha:0<c-a-b) {s:Z} (hs:‖s‖<=1):
  IntervalIntegrable (xD a b c s) volume 0 1:=by
 by_cases Hf:s=1
 · subst Hf;exact xK hb Ha
 ·
  refine xJ hb Hb fun ⟨Hd,Hc⟩ => Hf ?_
  have He:s.re<=1:=le_trans (re_le_norm s) hs;exact Complex.ext (le_antisymm He Hd) Hc
lemma xR{a b c:X} (Hb:0<=a) (Hc:a<1) (hb:0<b) (Hj:0<c-b)
  (Hi:0<c-a-b) (hc:0<c) {s:Z} (hs:‖s‖<=1):
  0<(xE a b c s).re:=by
 have hint:IntervalIntegrable (xD a b c s) volume 0 1:=
  xQ hb Hj Hi hs
 have Ho:0<Gamma c/(Gamma b*Gamma (c-b)):=
  div_pos (gP hc) (mul_pos (gP hb) (gP Hj))
 dsimp[xE];rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
 refine mul_pos Ho ?_
 have Hp:(∫ t in (0:X)..1,xD a b c s t).re =
   ∫ t in (0:X)..1,(xD a b c s t).re:=
  (reCLM.intervalIntegral_comp_comm hint).symm
 rw[Hp,integral_of_le zero_le_one];rw[integral_Ioc_eq_integral_Ioo]
 have Hq:∀ t∈Ioo (0:X) 1,0<(xD a b c s t).re:=by
  intro t ht;have Hs:0<t:=ht.1;have Ht:0<1-t:=sub_pos.2 ht.2
  have Ha:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
  have Hv:0<(1-s*(t:Z)).re:=xG hs Hs.le ht.2
  have Hu:1-s*(t:Z)≠0:=by intro h;rw[h,zero_re]at Hv;linarith
  have He : |Complex.arg (1-s*(t:Z))| < π/2:=
   abs_arg_lt_pi_div_two_iff.2 (Or.inl Hv)
  have Hl:((1-s*(t:Z))^(-a:Z)).re =
    ‖1-s*(t:Z)‖^(-a)*cos (-a*Complex.arg (1-s*(t:Z))):=by
   rw[cpow_def_of_ne_zero Hu,exp_re]
   simp only[mul_re,mul_im,log_re,log_im,ofReal_re,
    ofReal_im,neg_re,neg_im,neg_zero,mul_zero,sub_zero]
   rw[rpow_def_of_pos (norm_pos_iff.2 Hu)];ring_nf
  have Hk:0<cos (-a*Complex.arg (1-s*(t:Z))):=by
   refine Real.cos_pos_of_mem_Ioo ?_
   have Hh : |(-a)*Complex.arg (1-s*(t:Z))| < π/2:=by
    rw[abs_mul,abs_neg,abs_of_nonneg Hb]
    rcases eq_or_lt_of_le Hb with rfl | Hd
    · simp only[zero_mul,pi_pos,div_pos_iff_of_pos_left,Nat.ofNat_pos]
    ·
     calc a * |Complex.arg (1-s*(t:Z))|
          < 1*(π/2):=mul_lt_mul' Hc.le He (abs_nonneg _) one_pos
        _=π/2:=one_mul _
   exact abs_lt.1 Hh
  have Hm:0<((1-s*(t:Z))^(-a:Z)).re:=by
   rw[Hl];exact mul_pos (rpow_pos_of_pos (norm_pos_iff.2 Hu) _) Hk
  have Hf:(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1) =
    ((t^(b-1)*(1-t)^(c-b-1):X):Z):=by
   rw[Ha,show (b:Z)-1=((b-1:X):Z) by push_cast;rfl,
    show (c:Z)-(b:Z)-1=((c-b-1:X):Z) by push_cast;rfl,
    ← ofReal_cpow Hs.le,← ofReal_cpow Ht.le,ofReal_mul]
  have Hg:0<t^(b-1)*(1-t)^(c-b-1):=
   mul_pos (rpow_pos_of_pos Hs _) (rpow_pos_of_pos Ht _)
  dsimp[xD];rw[Hf,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero];exact mul_pos Hg Hm
 have hint_re:IntegrableOn (fun t:X => (xD a b c s t).re) (Ioo 0 1) volume:=
  (reCLM.integrable_comp hint.1).mono_measure
   (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
 rw[MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_re]
 ·
  have Hr:Ioo (0:X) 1⊆Function.support (fun t:X => (xD a b c s t).re):=
   fun t ht => (Hq t ht).ne'
  have Hn:(0:ENNReal)<volume (Ioo (0:X) 1):=by simp only[volume_Ioo,sub_zero,ENNReal.ofReal_one,zero_lt_one]
  exact lt_of_lt_of_le Hn (measure_mono (subset_inter Hr Subset.rfl))
 ·
  filter_upwards[ae_restrict_mem measurableSet_Ioo] with t ht
  exact (Hq t ht).le
lemma xS{a b c:X} {s:Z} (hs:s∈xN)
  {t:X} (He:0<t) (Hf:t<1):
  HasDerivAt (fun w:Z => xD a b c w t)
   (a*xD (a+1) (b+1) (c+1) s t) s:=by
 have Hd:1-s*(t:Z)∈slitPlane:=
  xF hs He.le Hf.le
 have h1:HasDerivAt (fun w:Z => 1-w*(t:Z)) (-(t:Z)) s:=by simpa using ((hasDerivAt_id s).mul_const (t:Z)).const_sub 1
 have Ha:HasDerivAt (fun w:Z => (1-w*(t:Z))^(-a:Z))
   ((-a:Z)*(1-s*(t:Z))^((-a:Z)-1) * -(t:Z)) s:=by
  refine (h1.cpow (hasDerivAt_const s (-a:Z)) Hd).congr_deriv ?_
  simp only[neg_mul,mul_neg,neg_neg,mul_zero,add_zero]
 have Hc:HasDerivAt (fun w:Z => xD a b c w t)
   ((t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1) *
    ((-a:Z)*(1-s*(t:Z))^((-a:Z)-1) * -(t:Z))) s:=
  Ha.const_mul _
 refine Hc.congr_deriv ?_
 have Hg:(t:Z)≠0:=ofReal_ne_zero.2 He.ne'
 have Hh:(t:Z)^(((b+1:X):Z)-1)=(t:Z)^((b:Z)-1)*(t:Z):=by
  have Hb:(((b+1:X):Z)-1)=((b:Z)-1)+1:=by push_cast;ring
  rw[Hb,cpow_add _ _ Hg,cpow_one]
 dsimp[xD]
 rw[Hh,show ((c+1:X):Z)-((b+1:X):Z)-1=(c:Z)-(b:Z)-1 by push_cast;ring,
  show (-(a+1:X):Z)=(-a:Z)-1 by push_cast;ring]
 ring
lemma xT{a b c:X} (hb:0<b) (Ht:0<c-b) (hc:0<c)
  {s:Z} (hs:s∈xN):
  HasDerivAt (xE a b c) ((a*b/c:X)*xE (a+1) (b+1) (c+1) s) s:=by
 obtain⟨r,HE,HF⟩:=isOpen_iff.1 xO s hs;have Hv:IsCompact (closedBall s (r/2)):=isCompact_closedBall s (r/2)
 have Hu:closedBall s (r/2)⊆xN:=
  (closedBall_subset_ball (half_lt_self HE)).trans HF
 obtain⟨δ,HS,HR⟩:=xH Hv (fun w hw => Hu hw);let F:Z->X->Z:=fun w t => xD a b c w t;let F':Z->X->Z:=fun w t => (a:Z)*xD (a+1) (b+1) (c+1) w t;let M0:X:=max (δ^(-a-1)) ((1+(‖s‖+r/2))^(-a-1));let M:X := |a| * M0;let bound:X->X:=fun t => M*‖(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1)‖
 have Hd:∀ᶠ w in 𝓝 s,AEStronglyMeasurable (F w) (volume.restrict (uIoc 0 1)):=by
  rw[uIoc_of_le zero_le_one]
  filter_upwards[ball_mem_nhds s (half_pos HE)] with w hw
  exact (xJ (a:=a) (b:=b) (c:=c) hb Ht
   (HF (ball_subset_ball (half_le_self HE.le) hw))).1.1
 have Hc:IntervalIntegrable (F s) volume 0 1:=xJ hb Ht hs
 have Ha:IntervalIntegrable (F' s) volume 0 1:=by
  refine (xJ (a:=a+1) (b:=b+1) (c:=c+1)
   (by linarith) (by linarith) hs).const_mul (a:Z)
 have Hb:AEStronglyMeasurable (F' s) (volume.restrict (uIoc 0 1)):=by rw[uIoc_of_le zero_le_one];exact Ha.1.1
 have Hm:∀ᵐ t ∂volume,t∈uIoc (0:X) 1->∀ w∈closedBall s (r/2),‖F' w t‖<=bound t:=by
  have HA:∀ᵐ t:X ∂volume,t≠0:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  have HB:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  filter_upwards[HA,HB] with t HJ HL ht w hw
  rw[uIoc_of_le zero_le_one]at ht;have HI:0<t:=lt_of_le_of_ne ht.1.le (Ne.symm HJ);have HK:t<1:=lt_of_le_of_ne ht.2 HL;have HC:δ<=‖1-w*(t:Z)‖:=HR w hw t ⟨HI.le,HK.le⟩
  have HQ:1-w*(t:Z)≠0:=by intro h0;rw[h0,norm_zero]at HC;linarith
  have Hz:‖1-w*(t:Z)‖<=1+(‖s‖+r/2):=by
   have HP:‖w‖<=‖s‖+r/2:=by
    rw[mem_closedBall,dist_eq_norm]at hw
    calc ‖w‖=‖(w-s)+s‖:=by ring_nf
      _<=‖w-s‖+‖s‖:=norm_add_le _ _
      _<=r/2+‖s‖:=add_le_add hw le_rfl
      _=‖s‖+r/2:=add_comm _ _
   calc ‖1-w*(t:Z)‖<=‖(1:Z)‖+‖w*(t:Z)‖:=norm_sub_le _ _
     _=1+‖w‖ * |t| := by simp only[norm_one,Complex.norm_mul,norm_real,norm_eq_abs]
     _<=1+(‖s‖+r/2)*1:=by gcongr;rw[abs_of_pos HI];exact HK.le
     _=1+(‖s‖+r/2):=by ring
  have Hx:‖(1-w*(t:Z))^(-(a+1:X):Z)‖<=M0:=by
   have HG:‖(1-w*(t:Z))^(-(a+1:X):Z)‖=‖1-w*(t:Z)‖^(-a-1):=by
    rw[cpow_def_of_ne_zero HQ,Complex.norm_exp,rpow_def_of_pos (norm_pos_iff.2 HQ)]
    simp only[mul_re,log_re,log_im,neg_re,neg_im,
     ofReal_re,ofReal_im,neg_zero]
    congr 1;ring
   rw[HG]
   by_cases HH : -a-1<=0
   · exact (Real.rpow_le_rpow_of_nonpos HS HC HH).trans (le_max_left _ _)
   ·
    push Not at HH;exact (rpow_le_rpow (norm_nonneg _) Hz HH.le).trans (le_max_right _ _)
  have HO:(t:Z)^(((b+1:X):Z)-1)=(t:Z)^((b:Z)-1)*(t:Z):=by
   have HN:(t:Z)≠0:=ofReal_ne_zero.2 HI.ne'
   rw[show (((b+1:X):Z)-1)=((b:Z)-1)+1 by push_cast;ring,
    cpow_add _ _ HN,cpow_one]
  have HM:‖(t:Z)‖<=1:=by rw[Complex.norm_real,Real.norm_of_nonneg HI.le];exact HK.le
  dsimp[F',xD,bound,M]
  rw[show ((c+1:X):Z)-((b+1:X):Z)-1=(c:Z)-(b:Z)-1 by push_cast;ring,
   HO,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have HD:‖(t:Z)^((b:Z)-1)*(t:Z)*(1-(t:Z))^((c:Z)-(b:Z)-1) *
     (1-w*(t:Z))^(-(a+1:X):Z)‖ =
    ‖(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1)‖ *
     ‖(t:Z)‖*‖(1-w*(t:Z))^(-(a+1:X):Z)‖:=by
   rw[show (t:Z)^((b:Z)-1)*(t:Z)*(1-(t:Z))^((c:Z)-(b:Z)-1) *
      (1-w*(t:Z))^(-(a+1:X):Z) =
     ((t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1))*(t:Z) *
      (1-w*(t:Z))^(-(a+1:X):Z) by ring,norm_mul,norm_mul]
  calc |a| * ‖(t:Z)^((b:Z)-1)*(t:Z)*(1-(t:Z))^((c:Z)-(b:Z)-1) *
        (1-w*(t:Z))^(-(a+1:X):Z)‖
      = |a| * (‖(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1)‖ *
          ‖(t:Z)‖*‖(1-w*(t:Z))^(-(a+1:X):Z)‖):=by rw[HD]
    _ <= |a| * (‖(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1)‖*1*M0):=by gcongr
    _ = |a| * M0*‖(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1)‖:=by ring
 have Hn:IntervalIntegrable bound volume 0 1:=
  (xI hb Ht).const_mul M
 have Ho:∀ᵐ t ∂volume,t∈uIoc (0:X) 1->∀ w∈closedBall s (r/2),
   HasDerivAt (fun x => F x t) (F' w t) w:=by
  have HA:∀ᵐ t:X ∂volume,t≠0:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  have HB:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  filter_upwards[HA,HB] with t HJ HL ht w hw
  rw[uIoc_of_le zero_le_one]at ht;exact xS (Hu hw) (lt_of_le_of_ne ht.1.le (Ne.symm HJ))
   (lt_of_le_of_ne ht.2 HL)
 have Hp:=(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (closedBall_mem_nhds s (half_pos HE)) Hd Hc Hb
  Hm Hn Ho).2
 have Hw:=Hp.const_mul
  ((Gamma c/(Gamma b*Gamma (c-b)):X):Z)
 refine Hw.congr_deriv ?_
 have Hq:(∫ t in (0:X)..1,F' s t) =
   (a:Z)*∫ t in (0:X)..1,xD (a+1) (b+1) (c+1) s t:=
  intervalIntegral.integral_const_mul (a:Z) _
 dsimp[xE];rw[Hq];have He:Gamma b≠0:=(gP hb).ne';have Hh:Gamma c≠0:=(gP hc).ne';have Hj:Gamma (c-b)≠0:=(gP Ht).ne';have Hg:Gamma (b+1)=b*Gamma b:=Real.Gamma_add_one hb.ne';have Hl:Gamma (c+1)=c*Gamma c:=Real.Gamma_add_one hc.ne'
 have Hy:((c+1:X)-(b+1:X))=c-b:=by ring
 rw[Hy,Hg,Hl];push_cast;have Hf:(Gamma b:Z)≠0:=ofReal_ne_zero.2 He;have Hi:(Gamma c:Z)≠0:=ofReal_ne_zero.2 Hh;have Hk:(Gamma (c-b):Z)≠0:=ofReal_ne_zero.2 Hj;have Hr:(b:Z)≠0:=ofReal_ne_zero.2 hb.ne';have Hs:(c:Z)≠0:=ofReal_ne_zero.2 hc.ne';field_simp[Hf,Hi,Hk,Hr,Hs]
lemma xU{a b c:X} (hb:0<b) (Ha:0<c-b) (hc:0<c)
  {s:Z} (hs:s∈xN):
  HasDerivAt (deriv (xE a b c))
   (((a*b/c)*((a+1)*(b+1)/(c+1)):X) *
    xE (a+2) (b+2) (c+2) s) s:=by
 have h1:∀ᶠ w in 𝓝 s,deriv (xE a b c) w =
   ((a*b/c:X):Z)*xE (a+1) (b+1) (c+1) w:=by
  filter_upwards[xO.mem_nhds hs] with w hw
  exact (xT hb Ha hc hw).deriv
 have h2:=(xT (a:=a+1) (b:=b+1) (c:=c+1)
  (by linarith) (by linarith) (by linarith) hs).const_mul ((a*b/c:X):Z)
 refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
 push_cast;ring_nf
lemma xV{a b c:X} (hb:0<b) (HR:0<c-b) (hc:0<c)
  {s:Z} (hs:s∈xN):
  s*(1-s)*deriv (deriv (xE a b c)) s +
   ((c:Z)-((a+b+1:X):Z)*s)*deriv (xE a b c) s -
   ((a*b:X):Z)*xE a b c s=0:=by
 rw[(xT hb HR hc hs).deriv,(xU hb HR hc hs).deriv]
 have H2:Gamma c/(Gamma b*Gamma (c-b))≠0:=by
  have:=gP hc;have:=gP hb;have:=gP HR;positivity
 have Hj:Gamma (b+1)=b*Gamma b:=Real.Gamma_add_one hb.ne';have Hn:Gamma (c+1)=c*Gamma c:=Real.Gamma_add_one hc.ne'
 have Hk:Gamma (b+2)=(b+1)*b*Gamma b:=by rw[show b+2=(b+1)+1 by ring,Real.Gamma_add_one (by linarith),Hj];ring
 have Ho:Gamma (c+2)=(c+1)*c*Gamma c:=by rw[show c+2=(c+1)+1 by ring,Real.Gamma_add_one (by linarith),Hn];ring
 have Hi:(Gamma b:Z)≠0:=ofReal_ne_zero.2 (gP hb).ne';have Hl:(Gamma c:Z)≠0:=ofReal_ne_zero.2 (gP hc).ne';have Hm:(Gamma (c-b):Z)≠0:=ofReal_ne_zero.2 (gP HR).ne';have HI:(b:Z)≠0:=ofReal_ne_zero.2 hb.ne';have HP:(c:Z)≠0:=ofReal_ne_zero.2 hc.ne'
 have HH:((b+1:X):Z)≠0:=ofReal_ne_zero.2 (by linarith)
 have HM:((c+1:X):Z)≠0:=ofReal_ne_zero.2 (by linarith)
 have hint0:=xJ (a:=a) (b:=b) (c:=c) hb HR hs;have hint1:=xJ (a:=a+1) (b:=b+1) (c:=c+1)
  (by linarith) (by linarith) hs
 have hint2:=xJ (a:=a+2) (b:=b+2) (c:=c+2)
  (by linarith) (by linarith) hs
 let P:X->Z:=fun t =>
  (t:Z)^(b:Z)*(1-(t:Z))^((c:Z)-(b:Z))*(1-s*(t:Z))^(-(a+1:X):Z)
 let P':X->Z:=fun t =>
  (t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1) *
   (1-s*(t:Z))^(-(a+2:X):Z) *
   ((b:Z)*(1-(t:Z))*(1-s*(t:Z)) -
    ((c:Z)-(b:Z))*(t:Z)*(1-s*(t:Z)) +
    ((a+1:X):Z)*s*(t:Z)*(1-(t:Z)))
 have Hu:∀ t∈Ioo (0:X) 1,HasDerivAt P (P' t) t:=by
  intro t ht;have H7:(0:X)<t:=ht.1;have H8:(0:X)<1-t:=sub_pos.2 ht.2;have Vg:(t:Z)∈slitPlane:=Complex.ofReal_mem_slitPlane.2 H7
  have Hb:(1-(t:Z))∈slitPlane:=by
   rw[show (1:Z)-(t:Z)=((1-t:X):Z) by push_cast;rfl]
   exact Complex.ofReal_mem_slitPlane.2 H8
  have H5:1-s*(t:Z)∈slitPlane:=
   xF hs H7.le ht.2.le
  have d1:HasDerivAt (fun x:X => (x:Z)^(b:Z)) ((b:Z)*(t:Z)^((b:Z)-1)) t:=by
   have:=(Complex.hasStrictDerivAt_cpow_const (c:=(b:Z)) Vg).hasDerivAt.comp_ofReal;simpa using this
  have d2:HasDerivAt (fun x:X => (1-(x:Z))^((c:Z)-(b:Z)))
    (((c:Z)-(b:Z))*(1-(t:Z))^((c:Z)-(b:Z)-1)*(-1)) t:=by
   have H6:HasDerivAt (fun x:X => 1-(x:Z)) (-1) t:=
    ((hasDerivAt_id (t:Z)).const_sub 1).comp_ofReal
   exact ((Complex.hasStrictDerivAt_cpow_const (c:=(c:Z)-(b:Z)) Hb).hasDerivAt).comp t H6
  have d3:HasDerivAt (fun x:X => (1-s*(x:Z))^(-(a+1:X):Z))
    ((-(a+1:X):Z)*(1-s*(t:Z))^((-(a+1:X):Z)-1)*(-s)) t:=by
   have H6:HasDerivAt (fun x:X => 1-s*(x:Z)) (-s) t:=by simpa using (((hasDerivAt_id (t:Z)).const_mul s).const_sub 1).comp_ofReal
   exact ((Complex.hasStrictDerivAt_cpow_const (c:=(-(a+1:X):Z)) H5).hasDerivAt).comp t H6
  have d123:=((d1.mul d2).mul d3)
  refine d123.congr_deriv ?_
  have Vb:(t:Z)≠0:=ofReal_ne_zero.2 H7.ne'
  have Ha:(1:Z)-(t:Z)≠0:=ofReal_ne_zero.2 H8.ne' |>.symm |> fun _ => by
   rw[show (1:Z)-(t:Z)=((1-t:X):Z) by push_cast;rfl]
   exact ofReal_ne_zero.2 H8.ne'
  have H4:1-s*(t:Z)≠0:=slitPlane_ne_zero H5
  have Vf:(t:Z)^(b:Z)=(t:Z)^((b:Z)-1)*(t:Z):=by
   conv_lhs => rw[show (b:Z)=((b:Z)-1)+1 by ring]
   rw[cpow_add _ _ Vb,cpow_one]
  have Vi:(1-(t:Z))^((c:Z)-(b:Z)) =
    (1-(t:Z))^((c:Z)-(b:Z)-1)*(1-(t:Z)):=by
   conv_lhs => rw[show (c:Z)-(b:Z)=((c:Z)-(b:Z)-1)+1 by ring]
   rw[cpow_add _ _ Ha,cpow_one]
  have Vd:(1-s*(t:Z))^(-(a+1:X):Z) =
    (1-s*(t:Z))^(-(a+2:X):Z)*(1-s*(t:Z)):=by
   conv_lhs => rw[show (-(a+1:X):Z)=(-(a+2:X):Z)+1 by push_cast;ring]
   rw[cpow_add _ _ H4,cpow_one]
  have Ve:(1-s*(t:Z))^((-(a+1:X):Z)-1) =
    (1-s*(t:Z))^(-(a+2:X):Z):=by
   congr 1;push_cast;ring
  dsimp[P'];rw[Vf,Vi,Vd,Ve];ring
 have Hp:EqOn (fun t:X =>
   s*(1-s)*((a*(a+1):X):Z)*xD (a+2) (b+2) (c+2) s t +
   ((c:Z)-((a+b+1:X):Z)*s)*(a:Z)*xD (a+1) (b+1) (c+1) s t -
   ((a*b:X):Z)*xD a b c s t) (fun t => -(a:Z)*P' t) (Ioo 0 1):=by
  intro t ht;have H7:(0:X)<t:=ht.1;have H8:(0:X)<1-t:=sub_pos.2 ht.2;have Vh:(t:Z)≠0:=ofReal_ne_zero.2 H7.ne'
  have H4:1-s*(t:Z)≠0:=
   slitPlane_ne_zero (xF hs H7.le ht.2.le)
  have H9:(t:Z)^(((b+1:X):Z)-1)=(t:Z)^((b:Z)-1)*(t:Z):=by
   rw[show (((b+1:X):Z)-1)=((b:Z)-1)+1 by push_cast;ring,
    cpow_add _ _ Vh,cpow_one]
  have Va:(t:Z)^(((b+2:X):Z)-1)=(t:Z)^((b:Z)-1)*(t:Z)^2:=by
   rw[show (((b+2:X):Z)-1)=((b:Z)-1)+2 by push_cast;ring,
    cpow_add _ _ Vh,Complex.cpow_two]
  have HE:(1-s*(t:Z))^(-a:Z) =
    (1-s*(t:Z))^(-(a+2:X):Z)*(1-s*(t:Z))^2:=by
   conv_lhs => rw[show (-a:Z)=(-(a+2:X):Z)+2 by push_cast;ring]
   rw[cpow_add _ _ H4,Complex.cpow_two]
  have HF:(1-s*(t:Z))^(-(a+1:X):Z) =
    (1-s*(t:Z))^(-(a+2:X):Z)*(1-s*(t:Z)):=by
   conv_lhs => rw[show (-(a+1:X):Z)=(-(a+2:X):Z)+1 by push_cast;ring]
   rw[cpow_add _ _ H4,cpow_one]
  dsimp[xD,P']
  rw[show ((c+1:X):Z)-((b+1:X):Z)-1=(c:Z)-(b:Z)-1 by push_cast;ring,
   show ((c+2:X):Z)-((b+2:X):Z)-1=(c:Z)-(b:Z)-1 by push_cast;ring,
   H9,Va,HE,HF]
  push_cast;ring
 by_cases HD:a=0
 ·
  subst HD
  have h0:xE 0 b c s=1:=by
   dsimp[xE]
   have HT:(∫ t in (0:X)..1,xD 0 b c s t) =
     betaIntegral (b:Z) ((c-b:X):Z):=by
    refine intervalIntegral.integral_congr_ae ?_
    have H0:∀ᵐ t:X ∂volume,t≠0:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
    have H1:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
    filter_upwards[H0,H1] with t H7 H8 ht
    rw[uIoc_of_le zero_le_one]at ht
    have Vj:1-s*(t:Z)≠0:=
     slitPlane_ne_zero (xF hs ht.1.le ht.2)
    simp only[xD,sub_sub,ofReal_zero,neg_zero,cpow_zero,mul_one,ofReal_sub]
   rw[HT];have HK:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(b:Z)) (t:=(c:Z)-(b:Z))
    (by simpa using hb) (by simpa using HR)
   have HJ:(b:Z)+((c:Z)-(b:Z))=(c:Z):=by ring
   rw[HJ,show (c:Z)-(b:Z)=((c-b:X):Z) by push_cast;rfl,
    Gamma_ofReal,Gamma_ofReal,Gamma_ofReal]at HK
   have Hi:(Gamma b:Z)≠0:=ofReal_ne_zero.2 (gP hb).ne';have Hm:(Gamma (c-b):Z)≠0:=ofReal_ne_zero.2 (gP HR).ne';have Hl:(Gamma c:Z)≠0:=ofReal_ne_zero.2 (gP hc).ne';push_cast;field_simp[Hl,Hi,Hm]
   rw[show ((c-b:X):Z)=(c:Z)-(b:Z) by push_cast;rfl]at HK
   linear_combination -HK
  simp only[zero_mul,zero_div,zero_add,one_mul,ofReal_zero,mul_zero,ofReal_add,ofReal_one,add_zero,h0,mul_one,sub_self]
 have HG:(a:Z)≠0:=ofReal_ne_zero.2 HD
 let Q:X->Z:=fun t =>
  s*(1-s)*((a*(a+1):X):Z)*xD (a+2) (b+2) (c+2) s t +
  ((c:Z)-((a+b+1:X):Z)*s)*(a:Z)*xD (a+1) (b+1) (c+1) s t -
  ((a*b:X):Z)*xD a b c s t
 have Hv:IntervalIntegrable Q volume 0 1:=
  ((hint2.const_mul _).add (hint1.const_mul _)).sub (hint0.const_mul _)
 have Hz:(∫ t in (0:X)..1,P' t)=0:=by
  have Hq:(fun t => -(a:Z)⁻¹*Q t) =ᵐ[volume.restrict (Ioc 0 1)] P':=by
   have H1:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
   filter_upwards[ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae H1] with t ht H8
   have Vc:t∈Ioo (0:X) 1:=⟨ht.1,lt_of_le_of_ne ht.2 H8⟩;have hq:Q t = -(a:Z)*P' t:=Hp Vc;rw[hq];field_simp[HG]
  have Hr:IntervalIntegrable P' volume 0 1:=by
   rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one];exact Integrable.congr (Hv.const_mul (-(a:Z)⁻¹)).1 Hq
  let G:X->Z:=fun x => ∫ t in (1/2:X)..x,P' t
  have Hg:ContinuousOn G (Icc 0 1):=by
   have hc:=intervalIntegral.continuousOn_primitive_interval' Hr
    (by norm_num:(1/2:X)∈uIcc 0 1)
   simpa[G,uIcc_of_le zero_le_one] using hc
  have Hx:∀ ε∈Ioo (0:X) (1/2),∫ t in ε..(1-ε),P' t=P (1-ε)-P ε:=by
   intro ε Vk
   have HY:ε<=1-ε:=by linarith[Vk.2]
   have H6:uIcc ε (1-ε)⊆Ioo 0 1:=by
    rw[uIcc_of_le HY];intro t ht
    exact⟨lt_of_lt_of_le Vk.1 ht.1,lt_of_le_of_lt ht.2 (by linarith[Vk.1])⟩
   have hint_ε:IntervalIntegrable P' volume ε (1-ε):=
    Hr.mono_set (by rw[uIcc_of_le zero_le_one];exact H6.trans Ioo_subset_Icc_self)
   exact integral_eq_sub_of_hasDerivAt
    (fun t ht => Hu t (H6 ht)) hint_ε
  have HA:Tendsto (fun ε:X => ∫ t in ε..(1-ε),P' t) (𝓝[>] 0)
    (𝓝 (∫ t in (0:X)..1,P' t)):=by
   have HV:∀ᶠ ε in 𝓝[>] (0:X),∫ t in ε..(1-ε),P' t=G (1-ε)-G ε:=by
    filter_upwards[Ioo_mem_nhdsGT k2] with ε Vk
    have HW:IntervalIntegrable P' volume ε (1/2):=
     Hr.mono_set (by rw[uIcc_of_le zero_le_one,uIcc_of_le (by linarith[Vk.2]:ε<=1/2)];intro x hx;exact⟨le_trans Vk.1.le hx.1,le_trans hx.2 (by norm_num)⟩)
    have HX:IntervalIntegrable P' volume (1/2) (1-ε):=
     Hr.mono_set (by rw[uIcc_of_le zero_le_one,uIcc_of_le (by linarith[Vk.2]:1/2<=1-ε)];intro x hx;exact⟨le_trans (by norm_num) hx.1,le_trans hx.2 (by linarith[Vk.1])⟩)
    dsimp[G]
    rw[← integral_add_adjacent_intervals HW HX,
     integral_symm (1/2) ε]
    ring
   have Hf:Tendsto (fun ε:X => G (1-ε)) (𝓝[>] 0) (𝓝 (G 1)):=by
    have H8:Tendsto (fun ε:X => 1-ε) (𝓝[>] 0) (𝓝[Icc 0 1] 1):=by
     rw[tendsto_nhdsWithin_iff]
     have HZ:Tendsto (fun ε:X => 1-ε) (𝓝 0) (𝓝 1):=by
      simpa only[sub_zero] using
       ((tendsto_const_nhds.sub tendsto_id):Tendsto (fun ε:X => 1-ε) (𝓝 0) (𝓝 (1-0)))
     refine⟨HZ.mono_left nhdsWithin_le_nhds,?_⟩
     filter_upwards[Ioo_mem_nhdsGT k2] with ε Vk
     exact⟨by linarith[Vk.2],by linarith[Vk.1]⟩
    exact (Hg 1 ⟨zero_le_one,le_rfl⟩).tendsto.comp H8
   have He:Tendsto G (𝓝[>] 0) (𝓝 (G 0)):=by
    have H7:Tendsto (id:X->X) (𝓝[>] 0) (𝓝[Icc 0 1] 0):=by
     rw[tendsto_nhdsWithin_iff]
     refine⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
     filter_upwards[Ioo_mem_nhdsGT k2] with ε Vk
     exact⟨Vk.1.le,le_trans Vk.2.le (half_le_self zero_le_one)⟩
    exact (Hg 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp H7
   have HS:=Hf.sub He
   have Hh:G 1-G 0=∫ t in (0:X)..1,P' t:=by
    have HW:IntervalIntegrable P' volume 0 (1/2):=
     Hr.mono_set (by rw[uIcc_of_le zero_le_one,uIcc_of_le k2.le];exact Icc_subset_Icc_right (half_le_self zero_le_one))
    have HX:IntervalIntegrable P' volume (1/2) 1:=
     Hr.mono_set (by rw[uIcc_of_le zero_le_one,uIcc_of_le (half_le_self zero_le_one)];exact Icc_subset_Icc_left k2.le)
    dsimp[G]
    rw[← integral_add_adjacent_intervals HW HX,
     integral_symm (1/2) 0]
    ring
   rw[Hh]at HS;exact HS.congr' (HV.mono fun ε h => h.symm)
  have HC:Tendsto (fun ε:X => P (1-ε)-P ε) (𝓝[>] 0) (𝓝 0):=by
   have Hs:Tendsto P (𝓝[>] 0) (𝓝 0):=by
    have h1:Tendsto (fun ε:X => (ε:Z)^(b:Z)) (𝓝[>] 0) (𝓝 0):=by
     have hr:Tendsto (fun ε:X => ε^b) (𝓝[>] 0) (𝓝 0):=
      (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp only[Real.zero_rpow hb.ne',Std.le_refl])
     have HQ:∀ᶠ (ε:X) in 𝓝[>] 0,(ε:Z)^(b:Z)=((ε^b:X):Z):=by
      filter_upwards[self_mem_nhdsWithin] with ε Vk
      exact (ofReal_cpow Vk.le b).symm
     exact (continuous_ofReal.continuousAt.tendsto.comp hr).congr' (HQ.mono fun _ h => h.symm)
    have h2:Tendsto (fun ε:X => (1-(ε:Z))^((c:Z)-(b:Z))) (𝓝[>] 0) (𝓝 1):=by
     have HN:ContinuousAt (fun ε:X => (1-(ε:Z))^((c:Z)-(b:Z))) 0:=
      ContinuousAt.cpow (continuous_const.sub continuous_ofReal).continuousAt continuousAt_const (by simp only[ofReal_zero,sub_zero,one_mem_slitPlane])
     simpa using HN.tendsto.mono_left nhdsWithin_le_nhds
    have h3:Tendsto (fun ε:X => (1-s*(ε:Z))^(-(a+1:X):Z)) (𝓝[>] 0) (𝓝 1):=by
     have HO:ContinuousAt (fun ε:X => (1-s*(ε:Z))^(-(a+1:X):Z)) 0:=
      ContinuousAt.cpow (continuous_const.sub (continuous_const.mul continuous_ofReal)).continuousAt continuousAt_const (by simp only[ofReal_zero,mul_zero,sub_zero,one_mem_slitPlane])
     simpa using HO.tendsto.mono_left nhdsWithin_le_nhds
    simpa[P] using (h1.mul h2).mul h3
   have Ht:Tendsto (fun ε:X => P (1-ε)) (𝓝[>] 0) (𝓝 0):=by
    have h1:Tendsto (fun ε:X => ((1-ε:X):Z)^(b:Z)) (𝓝[>] 0) (𝓝 1):=by
     have HL:ContinuousAt (fun ε:X => ((1-ε:X):Z)^(b:Z)) 0:=
      ContinuousAt.cpow (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt continuousAt_const (by simp only[sub_zero,ofReal_one,one_mem_slitPlane])
     simpa using HL.tendsto.mono_left nhdsWithin_le_nhds
    have h2:Tendsto (fun ε:X => (1-((1-ε:X):Z))^((c:Z)-(b:Z))) (𝓝[>] 0) (𝓝 0):=by
     have hr:Tendsto (fun ε:X => ε^(c-b)) (𝓝[>] 0) (𝓝 0):=
      (Real.continuousAt_rpow_const 0 (c-b) (Or.inr HR.le)).tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp only[Real.zero_rpow HR.ne',Std.le_refl])
     have HQ:∀ᶠ (ε:X) in 𝓝[>] 0,
       (1-((1-ε:X):Z))^((c:Z)-(b:Z))=((ε^(c-b):X):Z):=by
      filter_upwards[self_mem_nhdsWithin] with ε Vk
      rw[show (1:Z)-((1-ε:X):Z)=(ε:Z) by push_cast;ring,
       show (c:Z)-(b:Z)=((c-b:X):Z) by push_cast;rfl]
      exact (ofReal_cpow Vk.le _).symm
     exact (continuous_ofReal.continuousAt.tendsto.comp hr).congr' (HQ.mono fun _ h => h.symm)
    have h3:Tendsto (fun ε:X => (1-s*((1-ε:X):Z))^(-(a+1:X):Z)) (𝓝[>] 0)
      (𝓝 ((1-s)^(-(a+1:X):Z))):=by
     have H3:1-s∈slitPlane:=by simpa using xF hs zero_le_one le_rfl
     have HO:ContinuousAt (fun ε:X => (1-s*((1-ε:X):Z))^(-(a+1:X):Z)) 0:=
      ContinuousAt.cpow (continuous_const.sub (continuous_const.mul (continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousAt continuousAt_const (by simpa using H3)
     simpa using HO.tendsto.mono_left nhdsWithin_le_nhds
    simpa[P] using (h1.mul h2).mul h3
   simpa using Ht.sub Hs
  have HB:Tendsto (fun ε:X => P (1-ε)-P ε) (𝓝[>] 0) (𝓝 (∫ t in (0:X)..1,P' t)):=
   HA.congr' (by filter_upwards[Ioo_mem_nhdsGT k2] with ε Vk;exact Hx ε Vk)
  exact tendsto_nhds_unique HB HC
 have Hy:(∫ t in (0:X)..1,Q t)=0:=by
  have HU:(∫ t in (0:X)..1,Q t) = -(a:Z)*∫ t in (0:X)..1,P' t:=by
   rw[← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_congr_ae ?_
   have H1:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
   filter_upwards[H1] with t H8 ht
   rw[uIoc_of_le zero_le_one]at ht;exact Hp ⟨ht.1,lt_of_le_of_ne ht.2 H8⟩
  rw[HU,Hz,mul_zero]
 have Hw:(∫ t in (0:X)..1,Q t) =
   s*(1-s)*((a*(a+1):X):Z)*(∫ t in (0:X)..1,xD (a+2) (b+2) (c+2) s t) +
   ((c:Z)-((a+b+1:X):Z)*s)*(a:Z)*(∫ t in (0:X)..1,xD (a+1) (b+1) (c+1) s t) -
   ((a*b:X):Z)*(∫ t in (0:X)..1,xD a b c s t):=by
  dsimp[Q]
  rw[intervalIntegral.integral_sub ((hint2.const_mul _).add (hint1.const_mul _)) (hint0.const_mul _),
   intervalIntegral.integral_add (hint2.const_mul _) (hint1.const_mul _),
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
   intervalIntegral.integral_const_mul]
 rw[Hw]at Hy
 have Hc:((a*b/c:X):Z)*xE (a+1) (b+1) (c+1) s =
   ((Gamma c/(Gamma b*Gamma (c-b)):X):Z) *
    ((a:Z)*∫ t in (0:X)..1,xD (a+1) (b+1) (c+1) s t):=by
  dsimp[xE]
  rw[show ((c+1:X)-(b+1:X))=c-b by ring,Hj,Hn]
  push_cast;field_simp[Hi,Hl,Hm,HI,HP]
 have Hd:(((a*b/c)*((a+1)*(b+1)/(c+1)):X):Z)*xE (a+2) (b+2) (c+2) s =
   ((Gamma c/(Gamma b*Gamma (c-b)):X):Z) *
    (((a*(a+1):X):Z)*∫ t in (0:X)..1,xD (a+2) (b+2) (c+2) s t):=by
  dsimp[xE]
  rw[show ((c+2:X)-(b+2:X))=c-b by ring,Hk,Ho]
  push_cast at HH HM ⊢
  field_simp[Hi,Hl,Hm,HI,HP,HH,HM]
 rw[Hc,Hd];dsimp[xE];linear_combination ((Gamma c/(Gamma b*Gamma (c-b)):X):Z)*Hy
lemma xW(f:X->Z):
  ∫ x in Ioo (0:X) 1,f x=∫ t in Ioo (0:X) 1,(2*t)•f (t^2):=by
 have hs:MeasurableSet (Ioo (0:X) 1):=measurableSet_Ioo
 have Hd:InjOn (fun t:X => t^2) (Ioo 0 1):=fun a ha b hb h => by
  nlinarith only[ha.1,hb.1,h]
 have Hc:(fun t:X => t^2) '' Ioo (0:X) 1=Ioo 0 1:=by
  ext x;constructor
  ·
   rintro ⟨t,ht,rfl⟩
   exact⟨sq_pos_of_pos ht.1,by nlinarith only[ht.1,ht.2]⟩
  ·
   intro hx
   refine⟨Y x,⟨sqrt_pos.2 hx.1,?_⟩,sq_sqrt hx.1.le⟩
   rw[Real.sqrt_lt' one_pos];simpa using hx.2
 have Hb:∀ t∈Ioo (0:X) 1,HasDerivWithinAt (fun x:X => x^2) (2*t) (Ioo 0 1) t:=
  fun t _ => ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt
 have Ha:=integral_image_eq_integral_abs_deriv_smul hs Hb Hd f;rw[Hc]at Ha;rw[Ha]
 refine setIntegral_congr_fun hs fun t ht => ?_
 rw[abs_of_pos (by linarith[ht.1])]
lemma xX(f:X->Z):
  ∫ t in Ioo (0:X) 1,f t =
   ∫ y in Ioo (0:X) 1,(2/(1+y)^2)•f ((1-y)/(1+y)):=by
 let φ:X->X:=fun y => (1-y)/(1+y);have hs:MeasurableSet (Ioo (0:X) 1):=measurableSet_Ioo
 have Hg:InjOn φ (Ioo 0 1):=fun a ha b hb h => by
  dsimp[φ]at h
  have Ha:1+a≠0:=by linarith[ha.1]
  have Hb:1+b≠0:=by linarith[hb.1]
  rw[div_eq_div_iff Ha Hb]at h;linarith
 have Hf:φ '' Ioo (0:X) 1=Ioo 0 1:=by
  ext x;constructor
  ·
   rintro ⟨y,hy,rfl⟩
   have Hi:0<1+y:=by linarith[hy.1]
   exact⟨div_pos (sub_pos.2 hy.2) Hi,(div_lt_one Hi).2 (by linarith[hy.1])⟩
  ·
   intro hx
   have Hh:0<1+x:=by linarith[hx.1]
   refine⟨(1-x)/(1+x),⟨div_pos (sub_pos.2 hx.2) Hh,(div_lt_one Hh).2 (by linarith[hx.1])⟩,?_⟩
   dsimp[φ];field_simp[Hh.ne'];ring
 have Hd:∀ y∈Ioo (0:X) 1,HasDerivWithinAt φ (-2/(1+y)^2) (Ioo 0 1) y:=by
  intro y hy
  have h1:HasDerivAt (fun x:X => 1-x) (-1) y:=
   (hasDerivAt_id y).const_sub (1:X)
  have h2:HasDerivAt (fun x:X => 1+x) 1 y:=
   (hasDerivAt_id y).const_add (1:X)
  have He:HasDerivAt (fun x:X => (1-x)/(1+x))
    (((-1)*(1+y)-(1-y)*1)/(1+y)^2) y:=
   h1.div h2 (by linarith[hy.1])
  have hd:HasDerivAt (fun x:X => (1-x)/(1+x)) (-2/(1+y)^2) y:=by convert He using 1;field_simp[show 1+y≠0 by linarith[hy.1]];ring
  simpa only[φ] using hd.hasDerivWithinAt
 have Hc:=integral_image_eq_integral_abs_deriv_smul hs Hd Hg f;rw[Hf]at Hc;rw[Hc]
 refine setIntegral_congr_fun hs fun y hy => ?_
 have Hi:0<(1+y)^2:=sq_pos_of_pos (by linarith[hy.1])
 rw[show |-2/(1+y)^2| = 2/(1+y)^2 by
  rw[abs_div,abs_neg,abs_of_pos two_pos,abs_of_pos Hi]]
lemma xY:
  ∫ t in (0:X)..1,xD (5/12) (3/4) (4/3) (-1) t =
   (1/2:Z)*betaIntegral (3/8:Z) (7/12:Z):=by
 have hint:IntervalIntegrable (xD (5/12) (3/4) (4/3) (-1)) volume 0 1:=
  xJ (by norm_num) (by norm_num) (by norm_num[xN])
 have Hc:=Complex.betaIntegral_convergent (u:=(3/8:Z)) (v:=(7/12:Z))
  (by norm_num) (by norm_num)
 rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 have Hb:betaIntegral (3/8:Z) (7/12:Z) =
   ∫ x in Ioo (0:X) 1,(x:Z)^((3/8:Z)-1)*(1-(x:Z))^((7/12:Z)-1):=by
  dsimp[betaIntegral];rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 rw[Hb]
 conv_rhs => rw[xW]
 rw[← MeasureTheory.integral_const_mul]
 refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
 have Hk:0<t:=ht.1;have Hl:0<1-t:=sub_pos.2 ht.2
 have Hm:0<1+t:=by linarith[Hk]
 have Hn:0<t^2:=sq_pos_of_pos Hk
 have Ha:0<1-t^2:=by nlinarith only[Hk,ht.2]
 have Hj:(1-t^2)=(1-t)*(1+t):=by ring
 have Hd:((1-(t^2:X):X):Z)=1-((t^2:X):Z):=by push_cast;rfl
 have He:((1-t:X):Z)=1-(t:Z):=by push_cast;rfl
 have Hf:((1+t:X):Z)=1-(-1:Z)*(t:Z):=by push_cast;ring
 rw[real_smul];dsimp[xD]
 rw[show (3/8:Z)-1=((-5/8:X):Z) by push_cast;ring,
  show (7/12:Z)-1=((-5/12:X):Z) by push_cast;ring,
  show ((3/4:X):Z)-1=((-1/4:X):Z) by push_cast;ring,
  show ((4/3:X):Z)-((3/4:X):Z)-1=((-5/12:X):Z) by push_cast;ring,
  show (-(5/12:X):Z)=((-5/12:X):Z) by push_cast;ring]
 rw[← Hd,← He,← Hf]
 rw[← ofReal_cpow Hn.le,← ofReal_cpow Ha.le,
  ← ofReal_cpow Hk.le,← ofReal_cpow Hl.le,← ofReal_cpow Hm.le]
 push_cast
 have Hg:(t^2)^(-5/8:X)*t=t^(-1/4:X):=by
  rw[← rpow_natCast t 2,← rpow_mul Hk.le];push_cast
  conv_lhs => rhs;rw[← rpow_one t]
  rw[← rpow_add Hk];norm_num
 have Hh:(1-t^2)^(-5/12:X)=(1-t)^(-5/12:X)*(1+t)^(-5/12:X):=by rw[Hj,mul_rpow Hl.le Hm.le]
 have Hi:(1/2:X)*((2*t)*((t^2)^(-5/8:X)*(1-t^2)^(-5/12:X))) =
   t^(-1/4:X)*(1-t)^(-5/12:X)*(1+t)^(-5/12:X):=by
  calc (1/2:X)*((2*t)*((t^2)^(-5/8:X)*(1-t^2)^(-5/12:X)))
      = ((t^2)^(-5/8:X)*t)*(1-t^2)^(-5/12:X):=by ring
    _=t^(-1/4:X)*((1-t)^(-5/12:X)*(1+t)^(-5/12:X)):=by rw[Hg,Hh]
    _=_:=by ring
 have hC:=congr_arg (fun r:X => (r:Z)) Hi.symm;simpa[ofReal_mul,ofReal_div] using hC
lemma xZ{a b:X} (_hb:0<b) (_hpos:0<(a-2*b+1)/2):
  ∫ t in (0:X)..1,xD a b (1+a-b) (-1) t =
   (((2:X)^(-2*b):X):Z) *
    betaIntegral (((a-2*b+1)/2:X):Z) (b:Z):=by
 rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 have He:betaIntegral (((a-2*b+1)/2:X):Z) (b:Z) =
   ∫ x in Ioo (0:X) 1,(x:Z)^((((a-2*b+1)/2:X):Z)-1) *
    (1-(x:Z))^((b:Z)-1):=by
  dsimp[betaIntegral];rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 rw[He]
 conv_lhs => rw[xX]
 conv_rhs => rw[xW]
 rw[← MeasureTheory.integral_const_mul]
 refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
 have Ht:0<y:=hy.1;have Hu:0<1-y:=sub_pos.2 hy.2
 have Hv:0<1+y:=by linarith[Ht]
 have Hw:(1:Z)+(y:Z)≠0:=by exact_mod_cast Hv.ne'
 have Hy:0<y^2:=sq_pos_of_pos Ht
 have Ha:0<1-y^2:=by nlinarith only[Ht,hy.2]
 have Hz:0<(1-y)/(1+y):=div_pos Hu Hv
 have HA:0<1-(1-y)/(1+y):=by
  rw[show 1-(1-y)/(1+y)=(2*y)/(1+y) by field_simp[Hv.ne'];ring]
  positivity
 have HC:0<1+(1-y)/(1+y):=by
  rw[show 1+(1-y)/(1+y)=2/(1+y) by field_simp[Hv.ne'];ring]
  positivity
 rw[real_smul,real_smul];dsimp[xD]
 have Hg:((1+a-b:X):Z)-(b:Z)-1=((a-2*b:X):Z):=by push_cast;ring
 have Hi:((b:Z)-1)=((b-1:X):Z):=by push_cast;rfl
 have Hh:(((a-2*b+1)/2:X):Z)-1=(((a-2*b-1)/2:X):Z):=by push_cast;ring
 have Hf:1-(((1-y)/(1+y):X):Z)=(((2*y)/(1+y):X):Z):=by push_cast;field_simp[Hw];ring
 have Hj:1-(-1:Z)*(((1-y)/(1+y):X):Z)=((2/(1+y):X):Z):=by push_cast;field_simp[Hw];ring
 have Hk:1-((y^2:X):Z)=((1-y^2:X):Z):=by push_cast;rfl
 rw[Hg,Hi,Hh,Hf,Hj,Hk,show (-a:Z)=((-a:X):Z) by push_cast;rfl]
 have HB:0<2*y/(1+y):=by positivity
 have HD:0<2/(1+y):=by positivity
 rw[← ofReal_cpow Hz.le,← ofReal_cpow HB.le,← ofReal_cpow HD.le,
  ← ofReal_cpow Hy.le,← ofReal_cpow Ha.le]
 have Hn:((1-y)/(1+y))^(b-1)=(1-y)^(b-1)/(1+y)^(b-1):=
  div_rpow Hu.le Hv.le _
 have Ho:((2*y)/(1+y))^(a-2*b) =
   ((2:X)^(a-2*b)*y^(a-2*b))/(1+y)^(a-2*b):=by
  rw[div_rpow (by positivity) Hv.le,mul_rpow two_pos.le Ht.le]
 have Hp:(2/(1+y))^(-a)=(2:X)^(-a)/(1+y)^(-a):=
  div_rpow two_pos.le Hv.le _
 have Hq:(y^2)^((a-2*b-1)/2)*y=y^(a-2*b):=by
  rw[← rpow_natCast y 2,← rpow_mul Ht.le];push_cast
  conv_lhs => rhs;rw[← rpow_one y]
  rw[← rpow_add Ht];congr 1;ring
 have Hr:(1-y^2)^(b-1)=(1-y)^(b-1)*(1+y)^(b-1):=by rw[show 1-y^2=(1-y)*(1+y) by ring,mul_rpow Hu.le Hv.le]
 have Hc:(2:X)*(2:X)^(a-2*b)*(2:X)^(-a)=(2:X)^(-2*b)*2:=by
  have Hb:(2:X)^(a-2*b)*(2:X)^(-a)=(2:X)^(-2*b):=by
   rw[← rpow_add two_pos];congr 1;ring
  linarith
 have Hs:(2/(1+y)^2) *
   (((1-y)/(1+y))^(b-1)*((2*y)/(1+y))^(a-2*b)*(2/(1+y))^(-a)) =
   (2:X)^(-2*b)*((2*y)*((y^2)^((a-2*b-1)/2)*(1-y^2)^(b-1))):=by
  rw[Hn,Ho,Hp,Hr];set A:=(1+y)^(b-1);set B:=(1+y)^(a-2*b);set C:=(1+y)^(-a);have hA:A≠0:=(rpow_pos_of_pos Hv _).ne';have hB:B≠0:=(rpow_pos_of_pos Hv _).ne';have hC:C≠0:=(rpow_pos_of_pos Hv _).ne';have Hx:(1+y)^2≠0:=(sq_pos_of_pos Hv).ne'
  have Hm:(1+y)^2*A*B*C=A⁻¹:=by
   dsimp[A,B,C]
   rw[← rpow_two (1+y),← rpow_add Hv,← rpow_add Hv,← rpow_add Hv,
    show (2:X)+(b-1)+(a-2*b) + -a = -(b-1) by ring,rpow_neg Hv.le]
  have Hl:((1+y)^2*A*B*C)*A=1:=by rw[Hm,inv_mul_cancel₀ hA]
  have Hd:(2/(1+y)^2)*((1-y)^(b-1)/A*(2^(a-2*b)*y^(a-2*b)/B)*(2^(-a)/C)) =
    (2*(2:X)^(a-2*b)*(2:X)^(-a))*((1-y)^(b-1)*y^(a-2*b)) *
     ((1+y)^2*A*B*C)⁻¹:=by
   field_simp[Hx,hA,hB,hC]
  rw[Hd,Hm,inv_inv,Hc,← Hq];ring
 have hC:=congr_arg (fun r:X => (r:Z)) Hs;simpa[ofReal_mul,ofReal_div] using hC
lemma x0{a b:X} (ha:0<a) (hb:0<b):
  betaIntegral (a:Z) (b:Z) =
   ((Gamma a*Gamma b/Gamma (a+b):X):Z):=by
 have Ha:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(a:Z)) (t:=(b:Z))
  (by exact_mod_cast ha) (by exact_mod_cast hb)
 have gC:(Gamma (a+b):Z)≠0:=
  ofReal_ne_zero.2 (gP (by linarith)).ne'
 rw[show (a:Z)+(b:Z)=((a+b:X):Z) by push_cast;rfl,
  Gamma_ofReal,Gamma_ofReal,Gamma_ofReal]at Ha
 rw[ofReal_div,ofReal_mul,eq_div_iff gC,mul_comm,← Ha]
lemma x1:
  xE (5/12) (3/4) (4/3) (-1) =
   (((1/2*Gamma (4/3)*Gamma (3/8) /
    (Gamma (3/4)*Gamma (23/24))):X):Z):=by
 dsimp[xE];rw[xY];have Ha:=x0 (a:=3/8) (b:=7/12) xc xh
 rw[show (3/8+7/12:X)=23/24 by ring]at Ha
 rw[show (3/8:Z)=((3/8:X):Z) by push_cast;rfl,
  show (7/12:Z)=((7/12:X):Z) by push_cast;rfl,Ha,
  show (1/2:Z)=((1/2:X):Z) by push_cast;rfl,
  ← ofReal_mul,← ofReal_mul]
 congr 1
 rw[show (4/3-3/4:X)=7/12 by ring]
 have g34:Gamma (3/4)≠0:=xB k7;have g712:Gamma (7/12)≠0:=xB xh;have g23r:Gamma (23/24)≠0:=xB xl;field_simp[g34,g712,g23r]
lemma x2:
  xE (1/12) (5/12) (2/3) (-1) =
   ((((2:X)^(-5/6:X)*Gamma (2/3)*Gamma (1/8) /
    (Gamma (1/4)*Gamma (13/24))):X):Z):=by
 dsimp[xE]
 have hk:=xZ (a:=1/12) (b:=5/12) xg (by norm_num)
 rw[show (1+(1/12:X)-5/12)=2/3 by ring,
  show ((1/12-2*(5/12)+1)/2:X)=1/8 by ring,
  show (-2*(5/12:X)) = -5/6 by ring]at hk
 rw[hk];have Ha:=x0 (a:=1/8) (b:=5/12) k9 xg
 rw[show (1/8+5/12:X)=13/24 by ring]at Ha
 rw[Ha,← ofReal_mul,← ofReal_mul];congr 1
 rw[show (2/3-5/12:X)=1/4 by ring]
 have g5:Gamma (5/12)≠0:=xB xg;have g1:Gamma (1/4)≠0:=xB k6;have g13r:Gamma (13/24)≠0:=xB xk;field_simp[g5,g1,g13r]
lemma x3:
  6*deriv (xE (1/12) (5/12) (2/3)) (-1) -
   (1/4)*xE (1/12) (5/12) (2/3) (-1) =
   (((-(1/4)*(2:X)^(-5/6:X)*Gamma (2/3)*Gamma (5/8) /
    (Gamma (1/4)*Gamma (25/24))):X):Z):=by
 have Hh:(-1:Z)∈xN:=by simp only[xN,not_and,mem_ofPred_eq,neg_re,one_re,le_neg_self_iff,neg_im,one_im,neg_zero,not_true_eq_false,imp_false,not_le,zero_lt_one]
 have hd:=(xT (a:=1/12) (b:=5/12) (c:=2/3)
  xg xn k4 Hh).deriv
 rw[hd]
 have He:Gamma (17/12)=(5/12)*Gamma (5/12):=by rw[show (17/12:X)=5/12+1 by ring,Real.Gamma_add_one (by positivity)]
 have Hd:Gamma (5/3)=(2/3)*Gamma (2/3):=by rw[show (5/3:X)=2/3+1 by ring,Real.Gamma_add_one (by positivity)]
 have hint1:=xJ (a:=13/12) (b:=17/12) (c:=5/3)
  (by norm_num) (by norm_num) Hh
 have hint0:=xJ (a:=1/12) (b:=5/12) (c:=2/3)
  (by norm_num) (by norm_num) Hh
 have Hg:
   (1/2:Z)*(∫ t in (0:X)..1,xD (13/12) (17/12) (5/3) (-1) t) -
    (1/4:Z)*(∫ t in (0:X)..1,xD (1/12) (5/12) (2/3) (-1) t) =
   -(1/4:Z)*∫ t in (0:X)..1,xD (13/12) (5/12) (5/3) (-1) t:=by
  rw[← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
   ← intervalIntegral.integral_const_mul,
   ← intervalIntegral.integral_sub (hint1.const_mul _) (hint0.const_mul _)]
  refine intervalIntegral.integral_congr_ae ?_
  have Hi:∀ᵐ t:X ∂volume,t≠0:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  have Hj:∀ᵐ t:X ∂volume,t≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
  filter_upwards[Hi,Hj] with t Hn Ho ht
  rw[uIoc_of_le zero_le_one]at ht;have Hp:0<t:=lt_of_le_of_ne ht.1.le (Ne.symm Hn);have Ha:0<1-t:=sub_pos.2 (lt_of_le_of_ne ht.2 Ho);have Hq:(t:Z)≠0:=ofReal_ne_zero.2 Hp.ne'
  have Hb:(1:Z)-(t:Z)≠0:=by
   rw[show (1:Z)-(t:Z)=((1-t:X):Z) by push_cast;rfl]
   exact ofReal_ne_zero.2 Ha.ne'
  have Hk:(1:Z)-(-1:Z)*(t:Z)≠0:=by
   rw[show (1:Z)-(-1:Z)*(t:Z)=((1+t:X):Z) by push_cast;ring]
   exact ofReal_ne_zero.2 (by linarith)
  have Hr:(t:Z)^(((17/12:X):Z)-1)=(t:Z)^(((5/12:X):Z)-1)*(t:Z):=by
   rw[show (((17/12:X):Z)-1)=(((5/12:X):Z)-1)+1 by push_cast;ring,
    cpow_add _ _ Hq,cpow_one]
  have Hc:(1-(t:Z))^(((5/3:X):Z)-((5/12:X):Z)-1) =
    (1-(t:Z))^(((2/3:X):Z)-((5/12:X):Z)-1)*(1-(t:Z)):=by
   rw[show (((5/3:X):Z)-((5/12:X):Z)-1) =
     (((2/3:X):Z)-((5/12:X):Z)-1)+1 by push_cast;ring,
    cpow_add _ _ Hb,cpow_one]
  have Hl:(1-(-1:Z)*(t:Z))^(-(1/12:X):Z) =
    (1-(-1:Z)*(t:Z))^(-(13/12:X):Z)*(1-(-1:Z)*(t:Z)):=by
   rw[show (-(1/12:X):Z)=(-(13/12:X):Z)+1 by push_cast;ring,
    cpow_add _ _ Hk,cpow_one]
  dsimp[xD]
  rw[show (((5/3:X):Z)-((17/12:X):Z)-1) =
    (((2/3:X):Z)-((5/12:X):Z)-1) by push_cast;ring,
   Hr,Hc,Hl]
  ring
 have hk:=xZ (a:=13/12) (b:=5/12) xg (by norm_num)
 rw[show (1+(13/12:X)-5/12)=5/3 by ring,
  show ((13/12-2*(5/12)+1)/2:X)=5/8 by ring,
  show (-2*(5/12:X)) = -5/6 by ring]at hk
 have Hf:=x0 (a:=5/8) (b:=5/12) xd xg
 rw[show (5/8+5/12:X)=25/24 by ring]at Hf
 dsimp[xE]
 rw[show (1/12+1:X)=13/12 by ring,show (5/12+1:X)=17/12 by ring,
  show (2/3+1:X)=5/3 by ring,
  show (5/3-17/12:X)=1/4 by ring,
  show (2/3-5/12:X)=1/4 by ring,He,Hd]
 have g5C:(Gamma (5/12):Z)≠0:=xC xg;have g1C:(Gamma (1/4):Z)≠0:=xC k6;have g2C:(Gamma (2/3):Z)≠0:=xC k4
 have Hm:
   6*(((1/12*(5/12)/(2/3):X):Z) *
    ((((2/3*Gamma (2/3))/(5/12*Gamma (5/12)*Gamma (1/4)):X):Z) *
     ∫ t in (0:X)..1,xD (13/12) (17/12) (5/3) (-1) t)) -
   1/4*(((Gamma (2/3)/(Gamma (5/12)*Gamma (1/4)):X):Z) *
    ∫ t in (0:X)..1,xD (1/12) (5/12) (2/3) (-1) t) =
   ((Gamma (2/3)/(Gamma (5/12)*Gamma (1/4)):X):Z) *
    ((1/2:Z)*(∫ t in (0:X)..1,xD (13/12) (17/12) (5/3) (-1) t) -
     (1/4:Z)*(∫ t in (0:X)..1,xD (1/12) (5/12) (2/3) (-1) t)):=by
  push_cast;field_simp[g5C,g1C,g2C];ring
 rw[Hm,Hg,hk,Hf]
 rw[show -(1/4:Z)=((-(1/4):X):Z) by push_cast;ring,
  ← ofReal_mul,← ofReal_mul,← ofReal_mul]
 congr 1;have h5:Gamma (5/12)≠0:=xB xg;have g5:Gamma (5/12)≠0:=h5;have g1:Gamma (1/4)≠0:=xB k6;have g25:Gamma (25/24)≠0:=xB xm;field_simp[g5,g1,g25]
lemma x4:
  2*sin (π/8)*sin (π/24)/sin (π/12) =
   (1+Y (1+Y 3)^2 -
    Y (1+Y 3)*Y (3*(1+Y 3)/2)):=by
 have h3:Y 3^2=3:=qc
 have Ha:0<1+Y 3:=by positivity
 have Hb:Y (1+Y 3)^2=1+Y 3:=sq_sqrt Ha.le
 have Hg:Y (3*(1+Y 3)/2)^2=3*(1+Y 3)/2:=
  sq_sqrt (by positivity)
 have Hc:2*sin (π/8)*sin (π/24) =
   cos (π/12)-cos (π/6):=by
  have Hn:=Real.cos_sub (π/8) (π/24);have hadd:=Real.cos_add (π/8) (π/24)
  rw[show π/8-π/24=π/12 by ring]at Hn
  rw[show π/8+π/24=π/6 by ring]at hadd
  linarith
 have Hj:0< sin (π/12):=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith[pi_pos])
 have Hl:2*sin (π/12)*cos (π/12)=1/2:=by
  have:=Real.sin_two_mul (π/12)
  rw[show 2*(π/12)=π/6 by ring,Real.sin_pi_div_six]at this
  linarith
 have Hk:sin (π/12)^2=(2-Y 3)/4:=by
  have:=Real.cos_two_mul (π/12)
  rw[show 2*(π/12)=π/6 by ring,cos_pi_div_six,
   Real.cos_sq' (π/12)]at this
  linarith
 have Hf:Y (1+Y 3)*Y (3*(1+Y 3)/2) *
   sin (π/12)=Y 3/2:=by
  have He:0<Y (1+Y 3)*Y (3*(1+Y 3)/2) *
    sin (π/12):=by positivity
  have Hm:(Y (1+Y 3)*Y (3*(1+Y 3)/2) *
    sin (π/12))^2=(Y 3/2)^2:=by
   rw[mul_pow,mul_pow,Hb,Hg,Hk];ring_nf
   rw[show Y 3^3=Y 3*Y 3^2 by ring,h3];ring
  exact (sq_eq_sq₀ He.le (by positivity)).1 Hm
 rw[Hc,cos_pi_div_six,Hb,div_eq_iff Hj.ne']
 have h4:(1+(1+Y 3))*sin (π/12)^2=1/4:=by rw[Hk];ring_nf;rw[h3];ring
 have Hd:cos (π/12)*sin (π/12)=1/4:=by linarith[Hl]
 have Hh:(cos (π/12)-Y 3/2)*sin (π/12) =
   (2+Y 3-Y (1+Y 3)*Y (3*(1+Y 3)/2)) *
    sin (π/12)*sin (π/12):=by
  have Hm:sin (π/12)*sin (π/12)=sin (π/12)^2:=(sq _).symm;rw[mul_assoc,Hm];linear_combination Hd-h4+sin (π/12)*Hf
 have Hi:=mul_right_cancel₀ Hj.ne' Hh;linarith[Hi]
lemma x5:
  (Gamma (2/3)*Gamma (11/12) /
    (Gamma (4/3)*Gamma (1/4)*Y (1+Y 3))) *
   (1/2*Gamma (4/3)*Gamma (3/8) /
    (Gamma (3/4)*Gamma (23/24))) /
   ((2:X)^(-5/6:X)*Gamma (2/3)*Gamma (1/8) /
    (Gamma (1/4)*Gamma (13/24))) =
  (1/Y (1+Y 3)+Y (1+Y 3)) -
   Y (3*(1+Y 3)/2):=by
 have Hi:0<π:=pi_pos;have Hr:Y π≠0:=(sqrt_pos.2 Hi).ne'
 have Ho:sin (π/12)≠0:=
  (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
 have Hq:sin (π/8)≠0:=
  (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
 have Hp:sin (π/24)≠0:=
  (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
 have Hn:Gamma (1/8)*Gamma (7/8)=π/sin (π/8):=by
  have h:=Real.Gamma_mul_Gamma_one_sub (1/8)
  rw[show (1:X)-1/8=7/8 by ring,show π*(1/8)=π/8 by ring]at h
  exact h
 have He:Gamma (3/8)*Gamma (7/8) =
   Gamma (3/4)*(2:X)^(1/4:X)*Y π:=by
  have h:=Real.Gamma_mul_Gamma_add_half (3/8)
  rw[show (3/8:X)+1/2=7/8 by ring,show 2*(3/8:X)=3/4 by ring,
   show (1:X)-3/4=1/4 by ring]at h
  exact h
 have Hm:Gamma (1/24)*Gamma (23/24)=π/sin (π/24):=by
  have h:=Real.Gamma_mul_Gamma_one_sub (1/24)
  rw[show (1:X)-1/24=23/24 by ring,show π*(1/24)=π/24 by ring]at h
  exact h
 have Hd:Gamma (1/24)*Gamma (13/24) =
   Gamma (1/12)*(2:X)^(11/12:X)*Y π:=by
  have h:=Real.Gamma_mul_Gamma_add_half (1/24)
  rw[show (1/24:X)+1/2=13/24 by ring,show 2*(1/24:X)=1/12 by ring,
   show (1:X)-1/12=11/12 by ring]at h
  exact h
 have Hl:Gamma (1/12)*Gamma (11/12)=π/sin (π/12):=by
  have h:=Real.Gamma_mul_Gamma_one_sub (1/12)
  rw[show (1:X)-1/12=11/12 by ring,show π*(1/12)=π/12 by ring]at h
  exact h
 have Hc:(2:X)^(5/6:X)*(2:X)^(1/4:X)*(2:X)^(11/12:X)=4:=by
  have h0:(0:X)<2:=two_pos
  rw[← rpow_add h0,← rpow_add h0,
   show (5/6:X)+1/4+11/12=2 by ring,rpow_two];norm_num
 have g23:Gamma (2/3)≠0:=xB k4;have g43:Gamma (4/3)≠0:=xB k5;have g14:Gamma (1/4)≠0:=xB k6;have g34:Gamma (3/4)≠0:=xB k7;have g18:Gamma (1/8)≠0:=xB k9;have g78:Gamma (7/8)≠0:=xB xe;have g124:Gamma (1/24)≠0:=xB xj;have g2324:Gamma (23/24)≠0:=xB xl
 have Hs:Y (1+Y 3)≠0:=by positivity
 have Hj:Gamma (3/8)/(Gamma (3/4)*Gamma (1/8)) =
   (2:X)^(1/4:X)*sin (π/8)/Y π:=by
  field_simp[g34,g18,Hr];apply mul_right_cancel₀ g78
  calc Gamma (3/8)*Y π*Gamma (7/8)
      = (Gamma (3/8)*Gamma (7/8))*Y π:=by ring
    _=Gamma (3/4)*(2:X)^(1/4:X)*(Y π^2):=by rw[He];ring
    _=Gamma (3/4)*(2:X)^(1/4:X)*π:=by rw[sq_sqrt Hi.le]
    _=Gamma (3/4)*(2:X)^(1/4:X) *
        (sin (π/8)*(Gamma (1/8)*Gamma (7/8))):=by
        rw[Hn,mul_div_cancel₀ _ Hq]
    _=Gamma (3/4)*Gamma (1/8)*(2:X)^(1/4:X)*sin (π/8)*Gamma (7/8):=by ring
 have Hk:Gamma (13/24)/Gamma (23/24) =
   Gamma (1/12)*(2:X)^(11/12:X)*sin (π/24)/Y π:=by
  field_simp[g2324,Hr];apply mul_right_cancel₀ g124
  calc Gamma (13/24)*Y π*Gamma (1/24)
      = (Gamma (1/24)*Gamma (13/24))*Y π:=by ring
    _=Gamma (1/12)*(2:X)^(11/12:X)*(Y π^2):=by rw[Hd];ring
    _=Gamma (1/12)*(2:X)^(11/12:X)*π:=by rw[sq_sqrt Hi.le]
    _=Gamma (1/12)*(2:X)^(11/12:X) *
        (sin (π/24)*(Gamma (1/24)*Gamma (23/24))):=by
        rw[Hm,mul_div_cancel₀ _ Hp]
    _=Gamma (23/24)*Gamma (1/12)*(2:X)^(11/12:X)*sin (π/24)*Gamma (1/24):=by ring
 have Hh:
   (Gamma (2/3)*Gamma (11/12) /
     (Gamma (4/3)*Gamma (1/4)*Y (1+Y 3))) *
    (1/2*Gamma (4/3)*Gamma (3/8) /
     (Gamma (3/4)*Gamma (23/24))) /
    ((2:X)^(-5/6:X)*Gamma (2/3)*Gamma (1/8) /
     (Gamma (1/4)*Gamma (13/24))) =
   1/Y (1+Y 3)*(1/2)*(2:X)^(5/6:X) *
    Gamma (11/12)*(Gamma (3/8)/(Gamma (3/4)*Gamma (1/8))) *
    (Gamma (13/24)/Gamma (23/24)):=by
  have Hb:(2:X)^(-5/6:X)≠0:=(rpow_pos_of_pos two_pos _).ne'
  have hp:(2:X)^(5/6:X)*(2:X)^(-5/6:X)=1:=by rw[← rpow_add two_pos,show (5/6:X)+(-5/6)=0 by ring,rpow_zero]
  field_simp[g23,g43,g14,g34,g18,g2324,Hs,Hb]
  rw[show -(5/6:X) = -5/6 by ring,mul_comm ((2:X)^(-5/6:X)),hp]
 rw[Hh,Hj,Hk]
 have Hf:
   1/Y (1+Y 3)*(1/2)*(2:X)^(5/6:X)*Gamma (11/12) *
    ((2:X)^(1/4:X)*sin (π/8)/Y π) *
    (Gamma (1/12)*(2:X)^(11/12:X)*sin (π/24)/Y π) =
   (1/Y (1+Y 3)) *
    ((2:X)^(5/6:X)*(2:X)^(1/4:X)*(2:X)^(11/12:X))/2 *
    (Gamma (1/12)*Gamma (11/12))/(Y π^2) *
    (sin (π/8)*sin (π/24)):=by ring
 rw[Hf,Hc,Hl,sq_sqrt Hi.le]
 have Hg:
   (1/Y (1+Y 3))*4/2*(π/sin (π/12))/π *
    (sin (π/8)*sin (π/24)) =
   (2*sin (π/8)*sin (π/24)/sin (π/12)) /
    Y (1+Y 3):=by
  field_simp[Hi.ne',Ho,Hs];norm_num
 rw[Hg,x4]
 have Ha:Y (1+Y 3)^2=1+Y 3:=
  sq_sqrt (by positivity)
 field_simp[Hs]
lemma x6:
  (-(1/4)*(2:X)^(-5/6:X)*Gamma (2/3)*Gamma (5/8) /
    (Gamma (1/4)*Gamma (25/24))) *
   ((2:X)^(-5/6:X)*Gamma (2/3)*Gamma (1/8) /
    (Gamma (1/4)*Gamma (13/24))) =
  -(Gamma (2/3)*Gamma (11/12) /
    (Gamma (4/3)*Gamma (1/4)*Y (1+Y 3))) *
   (2:X)^(-5/6:X)/Y (3*(1+Y 3)/2):=by
 have Hi:0<π:=pi_pos;have Hs:Y π≠0:=(sqrt_pos.2 Hi).ne'
 have Hp:0< sin (π/12):=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
 have He:Gamma (25/24)=(1/24)*Gamma (1/24):=by rw[show (25/24:X)=1/24+1 by ring,Real.Gamma_add_one (by positivity)]
 have Hf:Gamma (4/3)=(1/3)*Gamma (1/3):=by rw[show (4/3:X)=1/3+1 by ring,Real.Gamma_add_one (by positivity)]
 have Hh:Gamma (1/8)*Gamma (5/8) =
   Gamma (1/4)*(2:X)^(3/4:X)*Y π:=by
  have h:=Real.Gamma_mul_Gamma_add_half (1/8)
  rw[show (1/8:X)+1/2=5/8 by ring,show 2*(1/8:X)=1/4 by ring,
   show (1:X)-1/4=3/4 by ring]at h
  exact h
 have Hg:Gamma (1/24)*Gamma (13/24) =
   Gamma (1/12)*(2:X)^(11/12:X)*Y π:=by
  have h:=Real.Gamma_mul_Gamma_add_half (1/24)
  rw[show (1/24:X)+1/2=13/24 by ring,show 2*(1/24:X)=1/12 by ring,
   show (1:X)-1/12=11/12 by ring]at h
  exact h
 have Hn:Gamma (1/12)*Gamma (11/12)=π/sin (π/12):=by
  have h:=Real.Gamma_mul_Gamma_one_sub (1/12)
  rw[show (1:X)-1/12=11/12 by ring,show π*(1/12)=π/12 by ring]at h
  exact h
 have Ho:Gamma (1/3)*Gamma (2/3)=π/sin (π/3):=by
  have h:=Real.Gamma_mul_Gamma_one_sub (1/3)
  rw[show (1:X)-1/3=2/3 by ring,show π*(1/3)=π/3 by ring]at h
  exact h
 have Hd:(2:X)^(-5/6:X)*(2:X)^(-5/6:X)*(2:X)^(3/4:X) /
   (2:X)^(11/12:X)=(1/2)*(2:X)^(-5/6:X):=by
  have h0:(0:X)<2:=two_pos
  rw[div_eq_mul_inv,← rpow_neg h0.le,← rpow_add h0,← rpow_add h0,
   ← rpow_add h0]
  have hsum:(-5/6:X)+(-5/6)+3/4 + -(11/12) = -1+(-5/6):=by ring
  rw[hsum,rpow_add h0,rpow_neg h0.le,rpow_one];ring
 have Hm:Y (3*(1+Y 3)/2)*sin (π/12) =
   sin (π/3)/Y (1+Y 3):=by
  have h3:Y 3^2=3:=qc
  have Hq:sin (π/12)^2=(2-Y 3)/4:=by
   have:=Real.cos_two_mul (π/12)
   rw[show 2*(π/12)=π/6 by ring,cos_pi_div_six,
    Real.cos_sq' (π/12)]at this
   linarith
  have Hj:0<Y (3*(1+Y 3)/2)*sin (π/12):=by positivity
  have Hk:0< sin (π/3)/Y (1+Y 3):=by rw[sin_pi_div_three];positivity
  have Ht:(Y (3*(1+Y 3)/2)*sin (π/12))^2 =
    (sin (π/3)/Y (1+Y 3))^2:=by
   rw[mul_pow,div_pow,sq_sqrt (by positivity),Hq,Real.sq_sin_pi_div_three,
    sq_sqrt (by positivity)]
   field_simp[show (1+Y 3)≠0 by positivity]
   nlinarith only[h3]
  exact (sq_eq_sq₀ Hj.le Hk.le).1 Ht
 have g14:Gamma (1/4)≠0:=xB k6;have g13:Gamma (1/3)≠0:=xB k3;have g23:Gamma (2/3)≠0:=xB k4;have g112:Gamma (1/12)≠0:=xB xf;have Hb:(2:X)^(11/12:X)≠0:=(rpow_pos_of_pos two_pos _).ne'
 have Hu:Y (1+Y 3)≠0:=by positivity
 have Hl:Y (3*(1+Y 3)/2)≠0:=by positivity
 have Hr:sin (π/3)≠0:=by rw[sin_pi_div_three];positivity
 rw[He,Hf]
 have Ha:Gamma (2/3)=π/(sin (π/3)*Gamma (1/3)):=by
  field_simp[Hr,g13]
  calc Gamma (2/3)*sin (π/3)*Gamma (1/3)
      = sin (π/3)*(Gamma (1/3)*Gamma (2/3)):=by ring
    _=π:=by rw[Ho,mul_div_cancel₀ _ Hr]
 have Hc:(Gamma (1/12))⁻¹=sin (π/12)*Gamma (11/12)/π:=by
  field_simp[Hi.ne',g112]
  symm
  calc Gamma (1/12)*sin (π/12)*Gamma (11/12)
      = (Gamma (1/12)*Gamma (11/12))*sin (π/12):=by ring
    _=π:=by rw[Hn,div_mul_cancel₀ _ Hp.ne']
 calc (-(1/4)*(2:X)^(-5/6:X)*Gamma (2/3)*Gamma (5/8) /
         (Gamma (1/4)*(1/24*Gamma (1/24)))) *
       ((2:X)^(-5/6:X)*Gamma (2/3)*Gamma (1/8) /
         (Gamma (1/4)*Gamma (13/24)))
     = -6*((2:X)^(-5/6:X)*(2:X)^(-5/6:X))*Gamma (2/3)^2 *
         (Gamma (1/8)*Gamma (5/8)) /
         (Gamma (1/4)^2*(Gamma (1/24)*Gamma (13/24))):=by ring
   _ = -6*((2:X)^(-5/6:X)*(2:X)^(-5/6:X)*(2:X)^(3/4:X) /
         (2:X)^(11/12:X))*Gamma (2/3)^2 /
         (Gamma (1/4)*Gamma (1/12)):=by
       rw[Hh,Hg];field_simp[g14,g112,Hs,Hb]
   _ = -3*(2:X)^(-5/6:X)*Gamma (2/3)^2 /
         (Gamma (1/4)*Gamma (1/12)):=by rw[Hd];ring
   _ = -3*(2:X)^(-5/6:X) *
         (Gamma (2/3)*(π/(sin (π/3)*Gamma (1/3)))) *
         (sin (π/12)*Gamma (11/12)/π)/Gamma (1/4):=by
       have Ht:Gamma (2/3)^2 =
           Gamma (2/3)*(π/(sin (π/3)*Gamma (1/3))):=by
         rw[sq];congr 1
       rw[Ht,div_eq_mul_inv,mul_inv,Hc]
       ring
   _ = -(Gamma (2/3)*Gamma (11/12) /
         ((1/3*Gamma (1/3))*Gamma (1/4)*Y (1+Y 3))) *
         (2:X)^(-5/6:X)/Y (3*(1+Y 3)/2):=by
       field_simp[Hi.ne',Hr,Hp.ne',g13,g14,Hu,Hl]
       rw[show (sin (π/12)*Y (1+Y 3) *
           Y (3*(1+Y 3)/2)) =
           (Y (3*(1+Y 3)/2)*sin (π/12)) *
             Y (1+Y 3) by ring,Hm]
       field_simp[Hu]
def x7:Z:=⟨-1/2,Y 3/2⟩
lemma x8:x7^2+x7+1=0:=by
 apply Complex.ext
 · simp only[x7,sq,add_re,mul_re,one_re,zero_re];nlinarith only[qc]
 · simp only[x7,sq,add_im,mul_im,one_im,add_zero,zero_im];ring
lemma x9:x7^3=1:=by linear_combination (x7-1)*x8
lemma za:T x7=x7^2:=by
 apply Complex.ext
 · simp only[x7,conj_re,sq,mul_re];nlinarith only[qc]
 · simp only[x7,conj_im,sq,mul_im];ring
lemma zb:T (x7^2)=x7:=by rw[map_pow,za];linear_combination x7*(x7-1)*x8
def zc:X:=
 Gamma (2/3)*Gamma (11/12) /
  (Gamma (4/3)*Gamma (1/4)*Y (1+Y 3))
def zd:X:=
 Gamma (1/3)*Gamma (11/12) /
  (Gamma (1/4)*Y (1+Y 3))
lemma ze:0<zc:=by
 dsimp[zc];have g23:=gP k4;have g1112:=gP xi;have g43:=gP k5;have g14:=gP k6;positivity
lemma zf:0<zd:=by
 dsimp[zd];have g13:=gP k3;have g1112:=gP xi;have g14:=gP k6;positivity
def zg:X:=1/Y (1+Y 3)
def zh:X:=zg+1/zg
def zi:X:=Y (zh^2-1)
lemma zj:zh=1/Y (1+Y 3)+Y (1+Y 3):=by simp only[zh,zg,one_div,div_inv_eq_mul,one_mul]
lemma zk:zi=Y (3*(1+Y 3)/2):=by
 dsimp[zi];congr 1
 have Ha:0<1+Y 3:=by positivity
 have He:Y (1+Y 3)^2=1+Y 3:=sq_sqrt Ha.le;have h3:Y 3^2=3:=qc
 have Hc:Y (1+Y 3)≠0:=by positivity
 have Hd:Y 3-1≠0:=by nlinarith only[h3,qd]
 rw[zj]
 have Hf:(1/Y (1+Y 3))^2=(Y 3-1)/2:=by rw[div_pow,one_pow,He];field_simp;nlinarith only[h3]
 have Hb:Y (1+Y 3)^2=1+Y 3:=He
 calc (1/Y (1+Y 3)+Y (1+Y 3))^2-1
     = (1/Y (1+Y 3))^2+Y (1+Y 3)^2+1:=by field_simp[Hc];ring
   _=(Y 3-1)/2+(1+Y 3)+1:=by rw[Hf,Hb]
   _=3*(1+Y 3)/2:=by ring
lemma zl:0<zi:=by rw[zk];positivity
lemma zm:zh^2-zi^2=1:=by
 dsimp[zi]
 have Hc:0<zh^2-1:=by
  have:zi^2=3*(1+Y 3)/2:=by rw[zk,sq_sqrt (by positivity)]
  have h1:zh^2-1=(1/Y (1+Y 3)+Y (1+Y 3))^2-1:=by rw[zj]
  have h3:Y 3^2=3:=qc
  have Ha:Y (1+Y 3)^2=1+Y 3:=sq_sqrt (by positivity)
  have Hb:Y (1+Y 3)≠0:=by positivity
  have h4:(1/Y (1+Y 3)+Y (1+Y 3))^2-1 =
    3*(1+Y 3)/2:=by
   field_simp[Hb];rw[Ha];nlinarith only[h3]
  rw[h1,h4];positivity
 rw[sq_sqrt Hc.le];ring
def zn(u:Z):Z:=u*xE (5/12) (3/4) (4/3) (u^3)
def zo(u:Z):Z:=xE (1/12) (5/12) (2/3) (u^3)
def zp(u:Z):Z:=(zc:Z)*zn u/zo u
def zq(u:Z):Z:=u*xE (1/3) (2/3) (4/3) (u^3)
def zr(u:Z):Z:=(zc:Z)*zq u
def zs:Z := -x7^2
lemma zt:zs^3 = -1:=by
 dsimp[zs];calc (-x7^2)^3 = -(x7^3)^2:=by ring
   _ = -1:=by rw[x9];ring
lemma zu:T zs = -x7:=by dsimp[zs];rw[map_neg,zb]
lemma zv:zs*(-x7)=1:=by
 dsimp[zs];calc (-x7^2)*(-x7)=x7^3:=by ring
   _=1:=x9
lemma zw:zs≠0:=by intro h;have:=zv;rw[h,zero_mul]at this;norm_num at this
lemma zx:1/T zs=zs:=by
 rw[zu,div_eq_iff (by intro h;have:=zv;rw[h,mul_zero]at this;norm_num at this)]
 exact zv.symm
def zy:Set Z:={ u:Z | 0<u.im∧0<(u*(-x7^2)).im }
lemma zz{u:Z} (hu:u∈zy):u≠0:=by intro h;have:=hu.1;rw[h,zero_im]at this;exact lt_irrefl _ this
lemma zA:IsOpen zy:=by
 have h1:IsOpen { u:Z | 0<u.im }:=isOpen_lt continuous_const Complex.continuous_im
 have h2:IsOpen { u:Z | 0<(u*(-x7^2)).im }:=
  isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const))
 exact h1.inter h2
lemma zB:Convex X zy:=by
 intro x hx y hy a b ha hb Hb
 have Hd:∀ r:X,∀ z:Z,(r•z).im=r*z.im:=fun r z => by
  simp only[real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
 have He:∀ r:X,∀ z:Z,((r•z)*(-x7^2)).im=r*(z*(-x7^2)).im:=fun r z => by
  rw[real_smul,mul_assoc,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
 refine⟨?_,?_⟩
 ·
  rw[add_im,Hd,Hd]
  rcases eq_or_lt_of_le ha with rfl | Ha
  ·
   have Hc:b=1:=by linarith
   subst Hc;simpa using hy.1
  · exact add_pos_of_pos_of_nonneg (mul_pos Ha hx.1) (mul_nonneg hb hy.1.le)
 ·
  rw[add_mul,add_im,He,He]
  rcases eq_or_lt_of_le ha with rfl | Ha
  ·
   have Hc:b=1:=by linarith
   subst Hc;simpa using hy.2
  · exact add_pos_of_pos_of_nonneg (mul_pos Ha hx.2) (mul_nonneg hb hy.2.le)
lemma zC{h:Z->Z} (hh:∀ u∈zy,HasDerivAt h 0 u)
  {u v:Z} (hu:u∈zy) (hv:v∈zy):h u=h v:=by
 let γ:X->Z:=fun t => ((1-t:X):Z)*u+(t:Z)*v
 have Hc:∀ t∈Icc (0:X) 1,γ t∈zy:=by
  intro t ht
  simpa[γ,real_smul] using zB hu hv (sub_nonneg.2 ht.2) ht.1 (by ring)
 have Hb:∀ t∈uIcc (0:X) 1,HasDerivAt (fun s => h (γ s)) 0 t:=by
  intro t ht;rw[uIcc_of_le zero_le_one]at ht
  have Hd:HasDerivAt γ (v-u) t:=by
   have d1:HasDerivAt (fun s:X => ((1-s:X):Z)*u) ((-1:Z)*u) t:=by simpa using (((hasDerivAt_id t).const_sub (1:X)).ofReal_comp).mul_const u
   have d2:HasDerivAt (fun s:X => (s:Z)*v) ((1:Z)*v) t:=by simpa using ((hasDerivAt_id t).ofReal_comp).mul_const v
   exact (d1.add d2).congr_deriv (by ring)
  have Ha:HasDerivAt (h ∘ γ) ((v-u)•(0:Z)) t:=(hh (γ t) (Hc t ht)).scomp t Hd;rw[smul_zero]at Ha;exact Ha
 have hint:∫ _ in (0:X)..1,(0:Z)=h (γ 1)-h (γ 0):=
  integral_eq_sub_of_hasDerivAt Hb continuousOn_const.intervalIntegrable
 simp only[intervalIntegral.integral_zero,γ,sub_zero,sub_self,ofReal_zero,zero_mul,
  ofReal_one,one_mul,zero_add,add_zero]at hint
 exact (sub_eq_zero.1 hint.symm).symm
lemma zD{h:Z->Z} (hh:∀ u∈ball (0:Z) 1,HasDerivAt h 0 u)
  {u v:Z} (hu:u∈ball (0:Z) 1) (hv:v∈ball (0:Z) 1):h u=h v:=by
 let γ:X->Z:=fun t => ((1-t:X):Z)*u+(t:Z)*v
 have Hc:∀ t∈Icc (0:X) 1,γ t∈ball (0:Z) 1:=by
  intro t ht
  simpa[γ,real_smul] using (convex_ball (0:Z) 1) hu hv (sub_nonneg.2 ht.2) ht.1 (by ring)
 have Hb:∀ t∈uIcc (0:X) 1,HasDerivAt (fun s => h (γ s)) 0 t:=by
  intro t ht;rw[uIcc_of_le zero_le_one]at ht
  have Hd:HasDerivAt γ (v-u) t:=by
   have d1:HasDerivAt (fun s:X => ((1-s:X):Z)*u) ((-1:Z)*u) t:=by simpa using (((hasDerivAt_id t).const_sub (1:X)).ofReal_comp).mul_const u
   have d2:HasDerivAt (fun s:X => (s:Z)*v) ((1:Z)*v) t:=by simpa using ((hasDerivAt_id t).ofReal_comp).mul_const v
   exact (d1.add d2).congr_deriv (by ring)
  have Ha:HasDerivAt (h ∘ γ) ((v-u)•(0:Z)) t:=(hh (γ t) (Hc t ht)).scomp t Hd;rw[smul_zero]at Ha;exact Ha
 have hint:∫ _ in (0:X)..1,(0:Z)=h (γ 1)-h (γ 0):=
  integral_eq_sub_of_hasDerivAt Hb continuousOn_const.intervalIntegrable
 simp only[intervalIntegral.integral_zero,γ,sub_zero,sub_self,ofReal_zero,zero_mul,
  ofReal_one,one_mul,zero_add,add_zero]at hint
 exact (sub_eq_zero.1 hint.symm).symm
lemma zE:‖zs‖=1:=by
 have h3:Y 3^2=3:=qc
 have Hb:‖x7‖=1:=by
  have Ha:W x7=1:=by rw[normSq_apply];dsimp[x7];nlinarith only[h3]
  have:‖x7‖^2=1:=by rw[Complex.sq_norm,Ha]
  nlinarith only[this,norm_nonneg x7]
 dsimp[zs];rw[norm_neg,norm_pow,Hb,one_pow]
lemma zF:zs∈zy:=by
 constructor
 ·
  change (-x7^2).im>0
  have h1:(-x7^2).im=Y 3/2:=by simp only[x7,sq,neg_im,mul_im];ring
  rw[h1];positivity
 ·
  have Ha:zs*(-x7^2)=x7:=by
   dsimp[zs];calc (-x7^2)*(-x7^2)=x7^3*x7:=by ring
     _=x7:=by rw[x9,one_mul]
  rw[Ha];change x7.im>0;simp only[x7,gt_iff_lt,sqrt_pos,Nat.ofNat_pos,div_pos_iff_of_pos_left]
lemma zG:(1/2:Z)*zs∈ball (0:Z) 1∩zy:=by
 refine⟨?_,?_⟩
 · rw[mem_ball,dist_zero_right,norm_mul,zE,mul_one];norm_num
 ·
  constructor
  ·
   simp only[mul_im,show (1/2:Z).re=1/2 by norm_num,
    show (1/2:Z).im=0 by norm_num,zero_mul,add_zero]
   exact mul_pos k2 zF.1
  ·
   rw[show (1/2:Z)*zs*(-x7^2)=(1/2:Z)*(zs*(-x7^2)) by ring]
   simp only[mul_im,show (1/2:Z).re=1/2 by norm_num,
    show (1/2:Z).im=0 by norm_num,zero_mul,add_zero]
   exact mul_pos k2 zF.2
lemma zH(u:Z):1/T u=u/(W u:Z):=by
 by_cases hu:u=0
 · subst hu;simp only[map_zero,div_zero,ofReal_zero]
 ·
  have Hb:(W u:Z)≠0:=
   ofReal_ne_zero.2 (normSq_pos.2 hu).ne'
  have Ha:T u≠0:=fun h => hu (by simpa using congr_arg (T) h)
  rw[div_eq_div_iff Ha Hb,mul_conj,one_mul]
lemma zI{u:Z} (hu:u∈zy):1/T u∈zy:=by
 have Hb:u≠0:=zz hu;have Ha:0<W u:=normSq_pos.2 Hb;rw[zH,div_eq_mul_inv,mul_comm,← Complex.ofReal_inv];constructor
 ·
  rw[mul_im,ofReal_re,ofReal_im,zero_mul,add_zero];exact mul_pos (inv_pos.2 Ha) hu.1
 ·
  rw[mul_assoc,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero];exact mul_pos (inv_pos.2 Ha) hu.2
lemma zJ{u:Z} (hu:u∈zy):0<(u*(-x7)).re:=by
 have h3:Y 3^2=3:=qc;have Ha:0<Y 3:=qd
 have Hc:(u*(-x7^2)).im=(1/2)*u.im+(Y 3/2)*u.re:=by
  have He:(-x7^2).re=1/2:=by simp only[x7,sq,neg_re,mul_re];linear_combination (1/4:X)*h3
  have Hb:(-x7^2).im=Y 3/2:=by simp only[x7,sq,neg_im,mul_im];ring
  rw[mul_im,He,Hb];ring
 have Hf:(u*(-x7)).re=(1/2)*u.re+(Y 3/2)*u.im:=by
  have He:(-x7).re=1/2:=by simp only[x7,neg_re,one_div];norm_num
  have Hb:(-x7).im = -Y 3/2:=by simp only[x7,neg_im];ring
  rw[mul_re,He,Hb];ring
 have Hd:0<2*Y 3*(u*(-x7)).re:=by
  have h1:=hu.1;have h2:=hu.2;rw[Hc]at h2
  calc 2*Y 3*(u*(-x7)).re
      = Y 3*u.re+Y 3^2*u.im:=by rw[Hf];ring
    _=2*((1/2)*u.im+(Y 3/2)*u.re)+2*u.im:=by rw[h3];ring
    _>0:=by linarith
 exact pos_of_mul_pos_right Hd (by positivity)
lemma zK{u:Z} (hu:u∈zy):u^3∈xN:=by
 intro ⟨Hf,Hc⟩;have h3:Y 3^2=3:=qc;have Ha:0<Y 3:=qd
 have He:(u*(-x7^2)).im=(1/2)*u.im+(Y 3/2)*u.re:=by
  have Hg:(-x7^2).re=1/2:=by simp only[x7,sq,neg_re,mul_re];linear_combination (1/4:X)*h3
  have Hd:(-x7^2).im=Y 3/2:=by simp only[x7,sq,neg_im,mul_im];ring
  rw[mul_im,Hg,Hd];ring
 have Hj:(u^3).re=u.re^3-3*u.re*u.im^2:=by simp only[pow_three,mul_re,mul_im];ring
 have Hi:(u^3).im=u.im*(3*u.re^2-u.im^2):=by simp only[pow_three,mul_re,mul_im];ring
 rw[Hi]at Hc
 rcases mul_eq_zero.mp Hc with Hl | Hh
 · linarith[hu.1]
 ·
  have Hb:(u.im-Y 3*u.re)*(u.im+Y 3*u.re)=0:=by linear_combination -Hh-u.re^2*h3
  have hsum_pos:0<u.im+Y 3*u.re:=by
   have:=hu.2;rw[He]at this;linarith
  have Hm:u.im=Y 3*u.re:=by
   rcases mul_eq_zero.mp Hb with h0 | h0
   · linarith
   · linarith
  have Hk:0<u.re:=by
   have:=hu.1;rw[Hm]at this;exact pos_of_mul_pos_right this Ha.le
  rw[Hj,Hm]at Hf
  have:u.re^3-3*u.re*(Y 3*u.re)^2 = -8*u.re^3:=by linear_combination -3*u.re^3*h3
  linarith only[pow_pos Hk 3,Hf,this]
lemma zL{u:Z} (hu:u∈ball (0:Z) 1):u^3∈xN:=by
 refine xP ?_
 rw[mem_ball,dist_zero_right]at hu ⊢
 rw[norm_pow];exact pow_lt_one₀ (norm_nonneg u) hu (Nat.succ_ne_zero 2)
lemma zM{u:Z} (hu:u^3∈xN):
  1-u^3∈slitPlane:=by
 simpa using xF hu zero_le_one le_rfl
lemma zN{z:Z} (hz:z∈slitPlane) (r:X):
  T (z^(r:Z))=(T z)^(r:Z):=by
 have Hc:z≠0:=slitPlane_ne_zero hz
 have Hd:T z≠0:=fun h => Hc (by simpa using congr_arg (T) h)
 have Ha:z.arg≠π:=by
  intro Hb;rw[Complex.arg_eq_pi_iff]at Hb
  rcases mem_slitPlane_iff.1 hz with hr | hi
  · linarith[Hb.1]
  · exact hi Hb.2
 rw[cpow_def_of_ne_zero Hc,cpow_def_of_ne_zero Hd,
  ← Complex.exp_conj,map_mul,conj_ofReal,Complex.log_conj z Ha]
lemma zO{a b c:X} (hb:0<b) (Ha:0<c-b) (hc:0<c)
  {u:Z} (hu:u^3∈xN):
  HasDerivAt (fun x:Z => xE a b c (x^3))
   (3*u^2*((a*b/c:X)*xE (a+1) (b+1) (c+1) (u^3))) u:=by
 have h1:=xT (a:=a) hb Ha hc hu
 have h2:HasDerivAt (fun x:Z => x^3) (3*u^2) u:=by simpa using hasDerivAt_pow 3 u
 refine (h1.comp u h2).congr_deriv ?_
 ring
lemma zP{a b c:X} (hb:0<b) (Ha:0<c-b) (hc:0<c)
  {u:Z} (hu:u^3∈xN):
  HasDerivAt (deriv (fun x:Z => xE a b c (x^3)))
   (6*u*((a*b/c:X)*xE (a+1) (b+1) (c+1) (u^3)) +
    9*u^4*(((a*b/c)*((a+1)*(b+1)/(c+1)):X) *
     xE (a+2) (b+2) (c+2) (u^3))) u:=by
 have Hc:IsOpen { x:Z | x^3∈xN }:=
  xO.preimage (continuous_pow 3)
 have Hb:∀ᶠ x in 𝓝 u,deriv (fun z => xE a b c (z^3)) x =
   3*x^2*((a*b/c:X)*xE (a+1) (b+1) (c+1) (x^3)):=by
  filter_upwards[Hc.mem_nhds hu] with x hx
  exact (zO hb Ha hc hx).deriv
 have d1:HasDerivAt (fun x:Z => 3*x^2) (6*u) u:=by simpa using ((hasDerivAt_pow 2 u).const_mul (3:Z)).congr_deriv (by ring)
 have d2:=(zO (a:=a+1) (b:=b+1) (c:=c+1)
  (by linarith) (by linarith) (by linarith) hu).const_mul ((a*b/c:X):Z)
 rw[show a+1+1=a+2 by ring,show b+1+1=b+2 by ring,
  show c+1+1=c+2 by ring]at d2
 refine ((d1.mul d2).congr_of_eventuallyEq Hb).congr_deriv ?_
 push_cast;ring
lemma zQ{u:Z} (hu:u^3∈xN):
  HasDerivAt zn
   (xE (5/12) (3/4) (4/3) (u^3) +
    3*u^3*(((5/12)*(3/4)/(4/3):X) *
     xE (17/12) (7/4) (7/3) (u^3))) u:=by
 have dF:=zO (a:=5/12) (b:=3/4) (c:=4/3)
  k7 xs k5 hu
 have Ha:HasDerivAt zn
   (1*xE (5/12) (3/4) (4/3) (u^3) +
    u*(3*u^2*((5/12*(3/4)/(4/3):X) *
     xE (5/12+1) (3/4+1) (4/3+1) (u^3)))) u:=
  (hasDerivAt_id u).mul dF
 rw[show (5/12+1:X)=17/12 by ring,show (3/4+1:X)=7/4 by ring,
  show (4/3+1:X)=7/3 by ring]at Ha
 exact Ha.congr_deriv (by ring)
lemma zR{u:Z} (hu:u^3∈xN):
  HasDerivAt (deriv zn)
   (12*u^2*(((5/12)*(3/4)/(4/3):X) *
     xE (17/12) (7/4) (7/3) (u^3)) +
    9*u^5*((((5/12)*(3/4)/(4/3))*((17/12)*(7/4)/(7/3)):X) *
     xE (29/12) (11/4) (10/3) (u^3))) u:=by
 have Hb:IsOpen { x:Z | x^3∈xN }:=
  xO.preimage (continuous_pow 3)
 have Ha:∀ᶠ x in 𝓝 u,deriv zn x =
   xE (5/12) (3/4) (4/3) (x^3) +
    3*x^3*(((5/12)*(3/4)/(4/3):X) *
     xE (17/12) (7/4) (7/3) (x^3)):=by
  filter_upwards[Hb.mem_nhds hu] with x hx
  exact (zQ hx).deriv
 have d1:=zO (a:=5/12) (b:=3/4) (c:=4/3)
  k7 xs k5 hu
 have d2p:HasDerivAt (fun x:Z => 3*x^3) (9*u^2) u:=by simpa using ((hasDerivAt_pow 3 u).const_mul (3:Z)).congr_deriv (by ring)
 have d2f:=(zO (a:=17/12) (b:=7/4) (c:=7/3)
  (by norm_num) (by norm_num) (by norm_num) hu).const_mul (((5/12)*(3/4)/(4/3):X):Z)
 refine ((d1.add (d2p.mul d2f)).congr_of_eventuallyEq Ha).congr_deriv ?_
 rw[show (5/12+1:X)=17/12 by ring,show (3/4+1:X)=7/4 by ring,
  show (4/3+1:X)=7/3 by ring,show (17/12+1:X)=29/12 by ring,
  show (7/4+1:X)=11/4 by ring,show (7/3+1:X)=10/3 by ring]
 push_cast;ring
lemma zS{u:Z} (hu:u^3∈xN):
  (1-u^3)*deriv (deriv zn) u-(5/2:Z)*u^2*deriv zn u -
   (5/16:Z)*u*zn u=0:=by
 rw[(zQ hu).deriv,(zR hu).deriv];have Ha:=xV (a:=5/12) (b:=3/4) (c:=4/3)
  k7 xs k5 hu
 rw[(xT (a:=5/12) (b:=3/4) (c:=4/3)
   k7 xs k5 hu).deriv,
  (xU (a:=5/12) (b:=3/4) (c:=4/3)
   k7 xs k5 hu).deriv]at Ha
 rw[show (5/12+1:X)=17/12 by ring,show (3/4+1:X)=7/4 by ring,
  show (4/3+1:X)=7/3 by ring,show (5/12+2:X)=29/12 by ring,
  show (3/4+2:X)=11/4 by ring,show (4/3+2:X)=10/3 by ring]at Ha
 dsimp[zn]
 push_cast at Ha ⊢
 linear_combination (9*u^2)*Ha
lemma zT{u:Z} (hu:u^3∈xN):
  HasDerivAt zo
   (3*u^2*(((1/12)*(5/12)/(2/3):X) *
    xE (13/12) (17/12) (5/3) (u^3))) u:=by
 change HasDerivAt (fun x => xE (1/12) (5/12) (2/3) (x^3)) _ u
 convert zO (a:=1/12) (b:=5/12) (c:=2/3)
  xg xn k4 hu using 2;norm_num
lemma zU{u:Z} (hu:u^3∈xN):
  HasDerivAt (deriv zo)
   (6*u*(((1/12)*(5/12)/(2/3):X) *
     xE (13/12) (17/12) (5/3) (u^3)) +
    9*u^4*((((1/12)*(5/12)/(2/3))*((13/12)*(17/12)/(5/3)):X) *
     xE (25/12) (29/12) (8/3) (u^3))) u:=by
 change HasDerivAt (deriv (fun x => xE (1/12) (5/12) (2/3) (x^3))) _ u
 convert zP (a:=1/12) (b:=5/12) (c:=2/3)
  xg xn k4 hu using 2 <;> norm_num
lemma zV{u:Z} (hu:u^3∈xN):
  (1-u^3)*deriv (deriv zo) u-(5/2:Z)*u^2*deriv zo u -
   (5/16:Z)*u*zo u=0:=by
 rw[(zT hu).deriv,(zU hu).deriv];have Ha:=xV (a:=1/12) (b:=5/12) (c:=2/3)
  xg xn k4 hu
 rw[(xT (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn k4 hu).deriv,
  (xU (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn k4 hu).deriv]at Ha
 rw[show (1/12+1:X)=13/12 by ring,show (5/12+1:X)=17/12 by ring,
  show (2/3+1:X)=5/3 by ring,show (1/12+2:X)=25/12 by ring,
  show (5/12+2:X)=29/12 by ring,show (2/3+2:X)=8/3 by ring]at Ha
 dsimp[zo]
 push_cast at Ha ⊢
 linear_combination (9*u)*Ha
lemma zW{u:Z} (hu:u^3∈xN):
  HasDerivAt zq
   (xE (1/3) (2/3) (4/3) (u^3) +
    3*u^3*(((1/3)*(2/3)/(4/3):X) *
     xE (4/3) (5/3) (7/3) (u^3))) u:=by
 have dF:=zO (a:=1/3) (b:=2/3) (c:=4/3)
  k4 xx k5 hu
 have Ha:HasDerivAt zq
   (1*xE (1/3) (2/3) (4/3) (u^3) +
    u*(3*u^2*((1/3*(2/3)/(4/3):X) *
     xE (1/3+1) (2/3+1) (4/3+1) (u^3)))) u:=
  (hasDerivAt_id u).mul dF
 rw[show (1/3+1:X)=4/3 by ring,show (2/3+1:X)=5/3 by ring,
  show (4/3+1:X)=7/3 by ring]at Ha
 exact Ha.congr_deriv (by ring)
lemma zX{u:Z} (hu:u^3∈xN):
  HasDerivAt (deriv zq)
   (12*u^2*(((1/3)*(2/3)/(4/3):X) *
     xE (4/3) (5/3) (7/3) (u^3)) +
    9*u^5*((((1/3)*(2/3)/(4/3))*((4/3)*(5/3)/(7/3)):X) *
     xE (7/3) (8/3) (10/3) (u^3))) u:=by
 have Hb:IsOpen { x:Z | x^3∈xN }:=
  xO.preimage (continuous_pow 3)
 have Ha:∀ᶠ x in 𝓝 u,deriv zq x =
   xE (1/3) (2/3) (4/3) (x^3) +
    3*x^3*(((1/3)*(2/3)/(4/3):X) *
     xE (4/3) (5/3) (7/3) (x^3)):=by
  filter_upwards[Hb.mem_nhds hu] with x hx
  exact (zW hx).deriv
 have d1:=zO (a:=1/3) (b:=2/3) (c:=4/3)
  k4 xx k5 hu
 have d2p:HasDerivAt (fun x:Z => 3*x^3) (9*u^2) u:=by simpa using ((hasDerivAt_pow 3 u).const_mul (3:Z)).congr_deriv (by ring)
 have d2f:=(zO (a:=4/3) (b:=5/3) (c:=7/3)
  (by norm_num) (by norm_num) (by norm_num) hu).const_mul (((1/3)*(2/3)/(4/3):X):Z)
 refine ((d1.add (d2p.mul d2f)).congr_of_eventuallyEq Ha).congr_deriv ?_
 rw[show (1/3+1:X)=4/3 by ring,show (2/3+1:X)=5/3 by ring,
  show (4/3+1:X)=7/3 by ring,show (5/3+1:X)=8/3 by ring,
  show (7/3+1:X)=10/3 by ring]
 push_cast;ring
lemma zY{u:Z} (hu:u^3∈xN):
  (1-u^3)*deriv (deriv zq) u-2*u^2*deriv zq u=0:=by
 rw[(zW hu).deriv,(zX hu).deriv];have Ha:=xV (a:=1/3) (b:=2/3) (c:=4/3)
  k4 xx k5 hu
 rw[(xT (a:=1/3) (b:=2/3) (c:=4/3)
   k4 xx k5 hu).deriv,
  (xU (a:=1/3) (b:=2/3) (c:=4/3)
   k4 xx k5 hu).deriv]at Ha
 rw[show (1/3+1:X)=4/3 by ring,show (2/3+1:X)=5/3 by ring,
  show (4/3+1:X)=7/3 by ring,show (1/3+2:X)=7/3 by ring,
  show (2/3+2:X)=8/3 by ring,show (4/3+2:X)=10/3 by ring]at Ha
 push_cast at Ha ⊢
 linear_combination (9*u^2)*Ha
lemma zZ{f:Z->Z} {f' u:Z} (hu:u≠0)
  (hf:HasDerivAt f f' (1/T u)):
  HasDerivAt (fun x:Z => T (f (1/T x)))
   (-(T f')/u^2) u:=by
 rw[hasDerivAt_iff_isLittleO_nhds_zero]at hf ⊢
 let φ:Z->Z:=fun h => 1/T (u+h)-1/T u
 have Hn:Tendsto φ (𝓝 0) (𝓝 0):=by
  have hc:ContinuousAt (fun h:Z => 1/T (u+h)) 0:=
   (continuousAt_const.div (Complex.continuous_conj.continuousAt.comp (continuousAt_const.add continuousAt_id))
    (by simp only[add_zero,ne_eq,map_eq_zero,hu,not_false_eq_true]))
  have Hc:Tendsto (fun h:Z => 1/T (u+h)-1/T u)
    (𝓝 0) (𝓝 (1/T (u+0)-1/T u)):=
   hc.tendsto.sub tendsto_const_nhds
  simpa[φ] using Hc
 have Hd:=hf.comp_tendsto Hn;have He:(fun h:Z => T (f (1/T u+φ h)-f (1/T u)-φ h*f')) =o[𝓝 0]
   (fun h => φ h):=by
  rw[Asymptotics.isLittleO_iff]at Hd ⊢
  intro c hc
  filter_upwards[Hd hc] with h hh
  dsimp only[Function.comp_def,smul_eq_mul]at hh;simpa only[norm_conj] using hh
 have Ho:φ =O[𝓝 (0:Z)] (fun h:Z => h):=by
  rw[Asymptotics.isBigO_iff]
  refine⟨2/‖u‖^2,?_⟩
  have Ha:∀ᶠ h in 𝓝 (0:Z),‖h‖<=‖u‖/2:=by
   filter_upwards[ball_mem_nhds 0 (half_pos (norm_pos_iff.2 hu))] with h hh
   rw[mem_ball,dist_zero_right]at hh;exact hh.le
  filter_upwards[Ha] with h hh
  have Hm:u+h≠0:=by
   intro h0;have Hf:u = -h:=eq_neg_of_add_eq_zero_left h0
   have:‖u‖=‖h‖:=by rw[Hf,norm_neg]
   linarith[norm_pos_iff.2 hu]
  have Hl:T (φ h) = -h/(u*(u+h)):=by
   dsimp[φ];simp only[map_sub,map_div₀,map_one,starRingEnd_self_apply];rw[div_sub_div _ _ Hm hu];ring
  have Hi:‖φ h‖=‖-h/(u*(u+h))‖:=by rw[← Hl,norm_conj]
  rw[Hi,norm_div,norm_neg,norm_mul]
  have Hb:‖u‖/2<=‖u+h‖:=by
   have:=norm_sub_le (u+h) h;simp only[add_sub_cancel_right]at this;linarith
  have Hh:0<‖u‖*‖u+h‖:=mul_pos (norm_pos_iff.2 hu) (by linarith[norm_pos_iff.2 hu])
  rw[div_le_iff₀ Hh]
  calc ‖h‖=(2/‖u‖^2*‖h‖)*(‖u‖*(‖u‖/2)):=by
        have:‖u‖≠0:=norm_ne_zero_iff.2 hu
        field_simp[this]
    _<=(2/‖u‖^2*‖h‖)*(‖u‖*‖u+h‖):=by gcongr
 have Hg:=He.trans_isBigO Ho;have Hk:(fun h:Z => T (φ h*f')-h*(-(T f')/u^2)) =o[𝓝 0]
   (fun h:Z => h):=by
  have Hf:∀ᶠ h in 𝓝 (0:Z),
    T (φ h*f')-h*(-(T f')/u^2) =
     (T f'/(u^2*(u+h)))*(h*h):=by
   have Ha:∀ᶠ h in 𝓝 (0:Z),u+h≠0:=by
    filter_upwards[ball_mem_nhds 0 (half_pos (norm_pos_iff.2 hu))] with h hh
    intro h0;rw[mem_ball,dist_zero_right]at hh;have Hf:u = -h:=eq_neg_of_add_eq_zero_left h0
    have:‖u‖=‖h‖:=by rw[Hf,norm_neg]
    linarith[norm_pos_iff.2 hu]
   filter_upwards[Ha] with h Hm
   dsimp[φ];simp only[map_mul,map_sub,map_div₀,map_one,starRingEnd_self_apply];field_simp[hu,Hm];ring
  have ho:(fun h:Z => (T f'/(u^2*(u+h)))*(h*h)) =o[𝓝 0] (fun h:Z => h):=by
   have h1:(fun h:Z => T f'/(u^2*(u+h))) =O[𝓝 0] (fun _:Z => (1:Z)):=by
    refine Tendsto.isBigO_one (c:=T f'/(u^2*(u+0))) Z ?_
    exact (continuousAt_const.div ((continuousAt_const).mul (continuousAt_const.add continuousAt_id))
     (mul_ne_zero (pow_ne_zero 2 hu) (by simp only[Pi.add_apply,id_eq,add_zero,ne_eq,hu,not_false_eq_true]))).tendsto
   have h2:(fun h:Z => h*h) =o[𝓝 0] (fun h:Z => h):=by
    rw[Asymptotics.isLittleO_iff];intro c hc
    filter_upwards[ball_mem_nhds 0 hc] with h hh
    rw[mem_ball,dist_zero_right]at hh;rw[norm_mul];gcongr
   exact (h1.mul_isLittleO h2).congr_right (fun h => one_mul h)
  exact ho.congr' (Hf.mono fun _ h => h.symm) EventuallyEq.rfl
 refine (Hg.add Hk).congr' ?_ EventuallyEq.rfl
 filter_upwards with h
 have Hj:1/T (u+h)=1/T u+φ h:=by dsimp[φ];ring
 rw[Hj,map_sub,map_sub];ring
lemma z0{f:Z->Z}
  (Hc:∀ v∈zy,DifferentiableAt Z f v)
  (Hd:∀ v∈zy,DifferentiableAt Z (deriv f) v)
  (Hf:∀ v∈zy,(1-v^3)*deriv (deriv f) v-(5/2:Z)*v^2*deriv f v -
   (5/16:Z)*v*f v=0):
  ∀ u∈zy,
   let w:Z->Z:=fun x => (x*(-x7))^(-1/4:Z)*T (f (1/T x))
   DifferentiableAt Z w u∧DifferentiableAt Z (deriv w) u ∧
    (1-u^3)*deriv (deriv w) u-(5/2:Z)*u^2*deriv w u -
     (5/16:Z)*u*w u=0:=by
 intro u hu;let Ψ:Z->Z:=fun x => T (f (1/T x));let α:Z->Z:=fun x => (x*(-x7))^(-1/4:Z);let w:Z->Z:=fun x => α x*Ψ x
 have Hm:∀ x∈zy,HasDerivAt Ψ (-(T (deriv f (1/T x)))/x^2) x:=fun x hx =>
  zZ (zz hx) ((Hc _ (zI hx)).hasDerivAt)
 have Hn:∀ x∈zy,HasDerivAt (deriv Ψ)
   (2/x^3*T (deriv f (1/T x)) +
    1/x^4*T (deriv (deriv f) (1/T x))) x:=by
  intro x hx;have Hl:x≠0:=zz hx
  have Hb:∀ᶠ z in 𝓝 x,deriv Ψ z =
    -(T (deriv f (1/T z)))/z^2:=by
   filter_upwards[zA.mem_nhds hx] with z hz
   exact (Hm z hz).deriv
  have df':=zZ Hl ((Hd _ (zI hx)).hasDerivAt);have dneg:HasDerivAt (fun z:Z => -(T (deriv f (1/T z))))
    (-(-(T (deriv (deriv f) (1/T x)))/x^2)) x:=df'.neg
  have dpow:HasDerivAt (fun z:Z => z^2) (2*x) x:=by simpa using hasDerivAt_pow 2 x
  refine ((dneg.div dpow (pow_ne_zero 2 Hl)).congr_of_eventuallyEq Hb).congr_deriv ?_
  field_simp[Hl];ring
 have Ho:∀ x∈zy,x*(-x7)∈slitPlane:=fun x hx =>
  mem_slitPlane_iff.2 (Or.inl (zJ hx))
 have Hp:∀ x∈zy,HasDerivAt α (-(1/4:Z)*α x/x) x:=by
  intro x hx;have Hl:x≠0:=zz hx
  have Hr:(-x7)≠0:=by intro h;have:=zv;rw[h,mul_zero]at this;norm_num at this
  have dmul:HasDerivAt (fun z:Z => z*(-x7)) (-x7) x:=by simpa using (hasDerivAt_id x).mul_const (-x7)
  have dcp:=(dmul.cpow (hasDerivAt_const x (-1/4:Z)) (Ho x hx))
  refine dcp.congr_deriv ?_
  have He:x*(-x7)≠0:=mul_ne_zero Hl Hr
  have Hh:(-1/4:Z)-1=(-1/4:Z)+(-1:Z):=by ring
  simp only[mul_zero,add_zero]
  rw[show (-1/4:Z)*(x*(-x7))^((-1/4:Z)-1)*(-x7) =
    -(1/4:Z)*((x*(-x7))^((-1/4:Z)-1)*(x*(-x7)))/x by
     field_simp[Hl],
   Hh,cpow_add _ _ He,Complex.cpow_neg_one,inv_mul_cancel_right₀ He]
 have Hq:∀ x∈zy,HasDerivAt (deriv α) ((5/16:Z)*α x/x^2) x:=by
  intro x hx;have Hl:x≠0:=zz hx
  have Hb:∀ᶠ z in 𝓝 x,deriv α z = -(1/4:Z)*α z/z:=by
   filter_upwards[zA.mem_nhds hx] with z hz
   exact (Hp z hz).deriv
  have hd:=(((Hp x hx).const_mul (-(1/4:Z))).div (hasDerivAt_id x) Hl).congr_of_eventuallyEq Hb
  refine hd.congr_deriv ?_
  simp only[id_eq];field_simp[Hl];ring
 have Hj:∀ x∈zy,HasDerivAt w (deriv α x*Ψ x+α x*deriv Ψ x) x:=fun x hx =>
  ((Hp x hx).congr_deriv (Hp x hx).deriv.symm).mul
   ((Hm x hx).congr_deriv (Hm x hx).deriv.symm)
 have Hk:HasDerivAt (deriv w)
   (deriv (deriv α) u*Ψ u+2*deriv α u*deriv Ψ u+α u*deriv (deriv Ψ) u) u:=by
  have Hb:∀ᶠ x in 𝓝 u,deriv w x=deriv α x*Ψ x+α x*deriv Ψ x:=by
   filter_upwards[zA.mem_nhds hu] with x hx
   exact (Hj x hx).deriv
  have da1:=(Hq u hu).congr_deriv (Hq u hu).deriv.symm;have da0:=(Hp u hu).congr_deriv (Hp u hu).deriv.symm;have dp1:=(Hn u hu).congr_deriv (Hn u hu).deriv.symm;have dp0:=(Hm u hu).congr_deriv (Hm u hu).deriv.symm
  exact ((da1.mul dp0 |>.add (da0.mul dp1)).congr_of_eventuallyEq Hb).congr_deriv (by ring)
 refine⟨(Hj u hu).differentiableAt,Hk.differentiableAt,?_⟩
 rw[(Hj u hu).deriv,Hk.deriv,(Hp u hu).deriv,(Hq u hu).deriv,
  (Hm u hu).deriv,(Hn u hu).deriv]
 have Hi:u≠0:=zz hu;have Hg:=congr_arg (T) (Hf (1/T u) (zI hu));simp only[map_zero,map_sub,map_mul,map_pow,map_one,map_div₀,map_ofNat,starRingEnd_self_apply]at Hg
 have Ha:(1-u^3)*((5/16:Z)*α u/u^2*Ψ u +
   2*(-(1/4:Z)*α u/u)*(-(T (deriv f (1/T u)))/u^2) +
   α u*(2/u^3*T (deriv f (1/T u)) +
    1/u^4*T (deriv (deriv f) (1/T u)))) -
   (5/2:Z)*u^2*(-(1/4:Z)*α u/u*Ψ u +
    α u*(-(T (deriv f (1/T u)))/u^2)) -
   (5/16:Z)*u*w u =
   -(α u/u)*((1-(1/u)^3)*T (deriv (deriv f) (1/T u)) -
    (5/2:Z)*(1/u)^2*T (deriv f (1/T u)) -
    (5/16:Z)*(1/u)*Ψ u):=by
  dsimp[w,Ψ];field_simp[Hi];ring
 rw[Ha,Hg,mul_zero]
lemma z1:
  ∀ u∈ball (0:Z) 1∪zy,
   (1-u^3)^(5/6:Z)*(deriv zn u*zo u-zn u*deriv zo u)=1:=by
 have Hd:∀ u,u^3∈xN ->
   HasDerivAt (fun x => (1-x^3)^(5/6:Z)*(deriv zn x*zo x-zn x*deriv zo x)) 0 u:=by
  intro u hu;have Hi:1-u^3∈slitPlane:=zM hu;have Hf:1-u^3≠0:=slitPlane_ne_zero Hi;have dp:HasDerivAt (fun x:Z => (1-x^3)^(5/6:Z))
    ((5/6:Z)*(1-u^3)^((5/6:Z)-1) * -(3*u^2)) u:=by
   simpa using ((hasDerivAt_pow 3 u).const_sub 1).cpow (hasDerivAt_const u (5/6:Z)) Hi
  have dy1:=(zQ hu).congr_deriv (zQ hu).deriv.symm;have dy1':=(zR hu).congr_deriv (zR hu).deriv.symm;have dy2:=(zT hu).congr_deriv (zT hu).deriv.symm;have dy2':=(zU hu).congr_deriv (zU hu).deriv.symm;have dw:HasDerivAt (fun x => deriv zn x*zo x-zn x*deriv zo x)
    (deriv (deriv zn) u*zo u-zn u*deriv (deriv zo) u) u:=
   ((dy1'.mul dy2).sub (dy1.mul dy2')).congr_deriv (by ring)
  refine (dp.mul dw).congr_deriv ?_
  have Hg:=zS hu;have Hh:=zV hu
  have Hc:(1-u^3)^(5/6:Z)=(1-u^3)^((5/6:Z)-1)*(1-u^3):=by
   conv_lhs => rw[show (5/6:Z)=((5/6:Z)-1)+1 by ring]
   rw[cpow_add _ _ Hf,cpow_one]
  rw[Hc]
  have Ha:(1-u^3)*(deriv (deriv zn) u*zo u-zn u*deriv (deriv zo) u) =
    (5/2:Z)*u^2*(deriv zn u*zo u-zn u*deriv zo u):=by
   linear_combination zo u*Hg-zn u*Hh
  calc (5/6:Z)*(1-u^3)^((5/6:Z)-1) * -(3*u^2) *
          (deriv zn u*zo u-zn u*deriv zo u) +
        (1-u^3)^((5/6:Z)-1)*(1-u^3) *
          (deriv (deriv zn) u*zo u-zn u*deriv (deriv zo) u)
      = (1-u^3)^((5/6:Z)-1) *
          ((1-u^3)*(deriv (deriv zn) u*zo u-zn u*deriv (deriv zo) u) -
            (5/2:Z)*u^2*(deriv zn u*zo u-zn u*deriv zo u)):=by ring
    _=0:=by rw[Ha,sub_self,mul_zero]
 have Hb:∀ u∈ball (0:Z) 1,
   (1-u^3)^(5/6:Z)*(deriv zn u*zo u-zn u*deriv zo u)=1:=by
  intro u hu
  rw[zD (fun x hx => Hd x (zL hx))
   hu (mem_ball_self one_pos)]
  have h0:(0:Z)^3∈xN:=zL (mem_ball_self one_pos)
  have Hj:zn 0=0:=by simp only[zn,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
  have Hk:zo 0=1:=by
   simpa[zo] using xL (a:=1/12) (b:=5/12) (c:=2/3)
    xg xn k4
  have He:deriv zn 0=1:=by
   rw[(zQ h0).deriv];simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,xL (a:=5/12) (b:=3/4) (c:=4/3) k7 xs k5,mul_zero,ofReal_div,ofReal_mul,ofReal_ofNat,zero_mul,add_zero]
  simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,one_cpow,He,Hk,mul_one,Hj,zero_mul]
 intro u hu
 rcases hu with hu | hu
 · exact Hb u hu
 ·
  rw[zC (fun x hx => Hd x (zK hx))
   hu zG.2]
  exact Hb ((1/2:Z)*zs) zG.1
lemma z2{w:Z->Z}
  (Hh:∀ u∈zy,DifferentiableAt Z w u)
  (Hi:∀ u∈zy,DifferentiableAt Z (deriv w) u)
  (Hf:∀ u∈zy,(1-u^3)*deriv (deriv w) u-(5/2:Z)*u^2*deriv w u -
   (5/16:Z)*u*w u=0)
  {A B:Z}
  (hA:(deriv w zs*zo zs-w zs*deriv zo zs)*(2:Z)^(5/6:Z)=A)
  (hB:(deriv zn zs*w zs-zn zs*deriv w zs)*(2:Z)^(5/6:Z)=B):
  ∀ u∈zy,w u=A*zn u+B*zo u:=by
 have Hc:∀ f₁ f₂:Z->Z,
   (∀ u∈zy,DifferentiableAt Z f₁ u∧DifferentiableAt Z (deriv f₁) u ∧
    (1-u^3)*deriv (deriv f₁) u-(5/2:Z)*u^2*deriv f₁ u -
     (5/16:Z)*u*f₁ u=0) ->
   (∀ u∈zy,DifferentiableAt Z f₂ u∧DifferentiableAt Z (deriv f₂) u ∧
    (1-u^3)*deriv (deriv f₂) u-(5/2:Z)*u^2*deriv f₂ u -
     (5/16:Z)*u*f₂ u=0) ->
   ∀ u∈zy,
    (deriv f₁ u*f₂ u-f₁ u*deriv f₂ u)*(1-u^3)^(5/6:Z) =
     (deriv f₁ zs*f₂ zs-f₁ zs*deriv f₂ zs)*(1-zs^3)^(5/6:Z):=by
  intro f₁ f₂ h1 h2 u hu
  refine zC
   (h:=fun x => (deriv f₁ x*f₂ x-f₁ x*deriv f₂ x)*(1-x^3)^(5/6:Z))
   (fun x hx => ?_) hu zF
  have Hg:1-x^3∈slitPlane:=zM (zK hx);have He:1-x^3≠0:=slitPlane_ne_zero Hg;obtain⟨d1,d1',o1⟩:=h1 x hx;obtain⟨d2,d2',o2⟩:=h2 x hx;have dw:HasDerivAt (fun x => deriv f₁ x*f₂ x-f₁ x*deriv f₂ x)
    (deriv (deriv f₁) x*f₂ x-f₁ x*deriv (deriv f₂) x) x:=by
   refine ((d1'.hasDerivAt.mul d2.hasDerivAt).sub (d1.hasDerivAt.mul d2'.hasDerivAt)).congr_deriv ?_
   ring
  have dp:HasDerivAt (fun z:Z => (1-z^3)^(5/6:Z))
    ((5/6:Z)*(1-x^3)^((5/6:Z)-1) * -(3*x^2)) x:=by
   simpa using ((hasDerivAt_pow 3 x).const_sub 1).cpow (hasDerivAt_const x (5/6:Z)) Hg
  refine (dw.mul dp).congr_deriv ?_
  have Hd:(1-x^3)^(5/6:Z)=(1-x^3)^((5/6:Z)-1)*(1-x^3):=by
   conv_lhs => rw[show (5/6:Z)=((5/6:Z)-1)+1 by ring]
   rw[cpow_add _ _ He,cpow_one]
  rw[Hd]
  have Hb:(1-x^3)*(deriv (deriv f₁) x*f₂ x-f₁ x*deriv (deriv f₂) x) =
    (5/2:Z)*x^2*(deriv f₁ x*f₂ x-f₁ x*deriv f₂ x):=by
   linear_combination f₂ x*o1-f₁ x*o2
  calc (deriv (deriv f₁) x*f₂ x-f₁ x*deriv (deriv f₂) x) *
          ((1-x^3)^((5/6:Z)-1)*(1-x^3)) +
        (deriv f₁ x*f₂ x-f₁ x*deriv f₂ x) *
          ((5/6:Z)*(1-x^3)^((5/6:Z)-1) * -(3*x^2))
      = (1-x^3)^((5/6:Z)-1) *
          ((1-x^3)*(deriv (deriv f₁) x*f₂ x-f₁ x*deriv (deriv f₂) x) -
            (5/2:Z)*x^2*(deriv f₁ x*f₂ x-f₁ x*deriv f₂ x)):=by ring
    _=0:=by rw[Hb,sub_self,mul_zero]
 have Hl:∀ u∈zy,DifferentiableAt Z zn u∧DifferentiableAt Z (deriv zn) u ∧
   (1-u^3)*deriv (deriv zn) u-(5/2:Z)*u^2*deriv zn u-(5/16:Z)*u*zn u=0:=
  fun u hu => let hc:=zK hu;
   ⟨(zQ hc).differentiableAt,(zR hc).differentiableAt,zS hc⟩
 have Hm:∀ u∈zy,DifferentiableAt Z zo u∧DifferentiableAt Z (deriv zo) u ∧
   (1-u^3)*deriv (deriv zo) u-(5/2:Z)*u^2*deriv zo u-(5/16:Z)*u*zo u=0:=
  fun u hu => let hc:=zK hu;
   ⟨(zT hc).differentiableAt,(zU hc).differentiableAt,zV hc⟩
 have Hj:∀ u∈zy,DifferentiableAt Z w u∧DifferentiableAt Z (deriv w) u ∧
   (1-u^3)*deriv (deriv w) u-(5/2:Z)*u^2*deriv w u-(5/16:Z)*u*w u=0:=
  fun u hu => ⟨Hh u hu,Hi u hu,Hf u hu⟩
 intro u hu;have h1:=Hc w zo Hj Hm u hu;have h2:=Hc zn w Hl Hj u hu
 have Ha:(1-zs^3:Z)=2:=by rw[zt];ring
 rw[Ha]at h1 h2;rw[hA]at h1;rw[hB]at h2;have Hk:=z1 u (Or.inr hu)
 calc w u=((1-u^3)^(5/6:Z)*(deriv zn u*zo u-zn u*deriv zo u))*w u:=by
       rw[Hk,one_mul]
   _=((deriv w u*zo u-w u*deriv zo u)*(1-u^3)^(5/6:Z))*zn u +
         ((deriv zn u*w u-zn u*deriv w u)*(1-u^3)^(5/6:Z))*zo u:=by ring
   _=A*zn u+B*zo u:=by rw[h1,h2]
lemma z3{u:Z} (hu:u∈closedBall (0:Z) 1):zo u≠0:=by
 have Ha:‖u^3‖<=1:=by
  rw[mem_closedBall,dist_zero_right]at hu;rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) hu
 have Hb:=xR (a:=1/12) (b:=5/12) (c:=2/3)
  xq xr xg xn xo k4 Ha
 intro h0;dsimp[zo]at h0;rw[h0,zero_re]at Hb;linarith
lemma z4{u:Z} (hu:u∈zy) (Va:zo u≠0) (Vc:zo (1/T u)≠0):
  zp (1/T u) =
   ((zh:Z)*zs*T (zp u)-1) /
    (T (zp u)-(zh:Z)*T zs):=by
 let w₁:Z->Z:=fun x => (x*(-x7))^(-1/4:Z)*T (zn (1/T x));let w₂:Z->Z:=fun x => (x*(-x7))^(-1/4:Z)*T (zo (1/T x));have HV:=z0
  (fun v hv => (zQ (zK hv)).differentiableAt)
  (fun v hv => (zR (zK hv)).differentiableAt)
  (fun v hv => zS (zK hv))
 have H3:=z0
  (fun v hv => (zT (zK hv)).differentiableAt)
  (fun v hv => (zU (zK hv)).differentiableAt)
  (fun v hv => zV (zK hv))
 have HR:zs^3 = -1:=zt;let F1:=xE (5/12) (3/4) (4/3) (-1);let F2:=xE (1/12) (5/12) (2/3) (-1);let F2d:=deriv (xE (1/12) (5/12) (2/3)) (-1)
 have Hm:F1=(((1/2*Gamma (4/3)*Gamma (3/8) /
   (Gamma (3/4)*Gamma (23/24))):X):Z):=x1
 have Hs:F2=((((2:X)^(-5/6:X)*Gamma (2/3)*Gamma (1/8) /
   (Gamma (1/4)*Gamma (13/24))):X):Z):=x2
 have Hp:6*F2d-(1/4:Z)*F2 =
   (((-(1/4)*(2:X)^(-5/6:X)*Gamma (2/3)*Gamma (5/8) /
    (Gamma (1/4)*Gamma (25/24))):X):Z):=by
  simpa[F2d,F2] using x3
 have Hl:T F1=F1:=by rw[Hm,conj_ofReal]
 have Ho:T F2=F2:=by rw[Hs,conj_ofReal]
 have Hq:T F2d=F2d:=by
  have Hw:T (6*F2d-(1/4:Z)*F2)=6*F2d-(1/4:Z)*F2:=by rw[Hp,conj_ofReal]
  simp only[map_sub,map_mul,map_div₀,map_one,map_ofNat,Ho]at Hw
  have:6*(T F2d-F2d)=0:=by linear_combination Hw
  exact sub_eq_zero.1 (mul_eq_zero.1 this |>.resolve_left (by norm_num))
 have H8:zn zs=zs*F1:=by simp only[zn,HR,F1]
 have H9:zo zs=F2:=by simp only[zo,one_div,HR,F2]
 have HD:deriv zo zs=3*zs^2*F2d:=by
  rw[(zT (zK zF)).deriv]
  have hd:=(xT (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn k4 (s:=zs^3)
   (zK zF)).deriv
  rw[show (1/12+1:X)=13/12 by ring,show (5/12+1:X)=17/12 by ring,
   show (2/3+1:X)=5/3 by ring,HR]at hd
  rw[HR];exact congr_arg (fun z:Z => 3*zs^2*z) hd.symm
 have Vb:zo zs≠0:=by
  rw[H9,Hs,ofReal_ne_zero];have g23:=gP k4;have g18:=gP k9;have g14:=gP k6;have g1324:=gP xk;have Hc:=rpow_pos_of_pos two_pos (-5/6);positivity
 have Ha:(2:Z)^(5/6:Z)=(((2:X)^(5/6:X):X):Z):=by
  rw[show (2:Z)=((2:X):Z) by push_cast;rfl,
   show (5/6:Z)=((5/6:X):Z) by push_cast;rfl,
   ← ofReal_cpow two_pos.le]
 have H7:deriv zn zs*F2-zs*F1*(3*zs^2*F2d)=(((2:X)^(-5/6:X):X):Z):=by
  have hw:=z1 zs (Or.inr zF)
  rw[HR,show (1-(-1:Z))=2 by ring,Ha,H8,H9,HD]at hw
  have Hb:(((2:X)^(5/6:X):X):Z)≠0:=
   ofReal_ne_zero.2 (rpow_pos_of_pos two_pos _).ne'
  have HH:(((2:X)^(5/6:X):X):Z)*(((2:X)^(-5/6:X):X):Z)=1:=by
   rw[← ofReal_mul,← rpow_add two_pos,
    show (5/6:X)+(-5/6)=0 by ring,rpow_zero];push_cast;ring
  apply mul_left_cancel₀ Hb
  rw[hw,HH]
 have HB:deriv zn zs*F2=(((2:X)^(-5/6:X):X):Z)-3*F1*F2d:=by
  have h1:zs*F1*(3*zs^2*F2d) = -3*F1*F2d:=by
   calc zs*F1*(3*zs^2*F2d)=3*zs^3*F1*F2d:=by ring
     _ = -3*F1*F2d:=by rw[HR];ring
  rw[h1]at H7;linear_combination H7
 have HC:T (deriv zn zs)=deriv zn zs:=by
  have h2:T (deriv zn zs*F2)=deriv zn zs*F2:=by rw[HB];simp only[map_sub,map_mul,map_ofNat,conj_ofReal,Hl,Hq]
  rw[map_mul,Ho]at h2
  have Hr:F2≠0:=by rw[← H9];exact Vb
  exact mul_right_cancel₀ Hr (by linear_combination h2)
 have HF:(zc:Z)*F1=((zh-zi:X):Z)*F2:=by
  have Hr:F2≠0:=by rw[← H9];exact Vb
  have hg:=congr_arg (fun r:X => (r:Z)) x5
  dsimp[zc]at hg ⊢
  rw[ofReal_div,ofReal_mul,← Hm,← Hs]at hg
  have HP:(1/Y (1+Y 3)+Y (1+Y 3)) -
    Y (3*(1+Y 3)/2)=zh-zi:=by
   rw[zj,zk]
  rw[HP]at hg;rw[div_eq_iff Hr]at hg;exact hg
 have HG:(6*F2d-(1/4:Z)*F2)*F2 =
   -(((zc*(2:X)^(-5/6:X)/zi:X):Z)):=by
  rw[Hp,Hs,← ofReal_mul];have hg:=congr_arg (fun r:X => (r:Z)) x6;rw[hg];dsimp[zc];rw[← zk];push_cast;ring
 have Hj:F1*(6*F2d-(1/4:Z)*F2) =
   -((zh/zi-1:X):Z)*(((2:X)^(-5/6:X):X):Z):=by
  have Hr:F2≠0:=by rw[← H9];exact Vb
  have Hi:(zc:Z)≠0:=ofReal_ne_zero.2 ze.ne';have HK:(zi:Z)≠0:=ofReal_ne_zero.2 zl.ne';apply mul_left_cancel₀ (mul_ne_zero Hi Hr)
  calc (zc:Z)*F2*(F1*(6*F2d-(1/4:Z)*F2))
      = ((zc:Z)*F1)*((6*F2d-(1/4:Z)*F2)*F2):=by ring
    _=(((zh-zi:X):Z)*F2)*(-(((zc*(2:X)^(-5/6:X)/zi:X):Z))):=by rw[HF,HG]
    _=(zc:Z)*F2*(-((zh/zi-1:X):Z)*(((2:X)^(-5/6:X):X):Z)):=by push_cast;field_simp[HK]
 have H6:∀ (f:Z->Z),
   (∀ v∈zy,DifferentiableAt Z f v) ->
   let w:Z->Z:=fun x => (x*(-x7))^(-1/4:Z)*T (f (1/T x))
   w zs=T (f zs) ∧
    deriv w zs = -(T (deriv f zs))/zs^2 -
     (1/4:Z)/zs*T (f zs):=by
  intro f hf w
  have HM:zs*(-x7)∈slitPlane:=
   mem_slitPlane_iff.2 (Or.inl (zJ zF))
  have dα:HasDerivAt (fun x:Z => (x*(-x7))^(-1/4:Z))
    (-(1/4:Z)/zs) zs:=by
   have dm:HasDerivAt (fun x:Z => x*(-x7)) (-x7) zs:=by simpa using (hasDerivAt_id zs).mul_const (-x7)
   refine (dm.cpow (hasDerivAt_const zs (-1/4:Z)) HM).congr_deriv ?_
   rw[zv,one_cpow]
   have HA:(-x7)=1/zs:=by rw[eq_div_iff zw];linear_combination zv
   rw[HA];ring
  have HE:=(hf zs zF).hasDerivAt;rw[← zx]at HE;have dΨ:=zZ zw HE;have dw:=dα.mul dΨ;rw[zv,one_cpow,zx]at dw;change HasDerivAt w _ zs at dw
  refine⟨?_,?_⟩
  · dsimp[w];rw[zv,one_cpow,one_mul,zx]
  · rw[dw.deriv];ring
 obtain⟨HX,HT⟩:=H6 zn (fun v hv => (zQ (zK hv)).differentiableAt);obtain⟨H5,HZ⟩:=H6 zo (fun v hv => (zT (zK hv)).differentiableAt);dsimp only at HX HT H5 HZ
 have HQ:T zs=zs⁻¹:=by rw[zu];exact eq_inv_of_mul_eq_one_left (by rw[mul_comm];exact zv)
 have HI:(((2:X)^(-5/6:X):X):Z)*(2:Z)^(5/6:Z)=1:=by
  rw[Ha,← ofReal_mul,← rpow_add two_pos,
   show (-5/6:X)+5/6=0 by ring,rpow_zero];push_cast;ring
 have HJ:(zi:Z)≠0:=ofReal_ne_zero.2 zl.ne';have Hh:(zc:Z)≠0:=ofReal_ne_zero.2 ze.ne'
 have Hn:F2≠0:=by rw[← H9];exact Vb
 let A₁:Z := -(zh:Z)/((zi:Z)*zs^2);let B₁:Z:=1/((zc:Z)*(zi:Z)*zs);let A₂:Z := -(zc:Z)/((zi:Z)*zs);let B₂:Z:=(zh:Z)/(zi:Z)
 have HW:w₁ zs=zs⁻¹*F1:=by dsimp[w₁];rw[HX,H8,map_mul,Hl,HQ]
 have HS:deriv w₁ zs = -zs⁻¹*zs⁻¹*(deriv zn zs+(1/4:Z)*F1):=by dsimp[w₁];rw[HT,H8,map_mul,Hl,HC,HQ];ring
 have H4:w₂ zs=F2:=by dsimp[w₂];rw[H5,H9,Ho]
 have HY:deriv w₂ zs=zs⁻¹*(3*F2d-(1/4:Z)*F2):=by
  dsimp[w₂];rw[HZ,H9,HD,Ho];simp only[map_mul,map_pow,map_ofNat,Hq,HQ];field_simp[zw];rw[show zs^3 = -1 from HR];ring
 have Hd:(deriv w₁ zs*zo zs-w₁ zs*deriv zo zs)*(2:Z)^(5/6:Z)=A₁:=by
  rw[HS,H9,HW,HD]
  have Hu:(-zs⁻¹*zs⁻¹*(deriv zn zs+(1/4:Z)*F1)*F2 -
    zs⁻¹*F1*(3*zs^2*F2d)) =
    (zs^2)⁻¹*(-(((2:X)^(-5/6:X):X):Z)+F1*(6*F2d-(1/4:Z)*F2)):=by
   have Ht : -(deriv zn zs*F2)-(1/4:Z)*F1*F2-3*zs^3*F1*F2d =
     -(((2:X)^(-5/6:X):X):Z)+F1*(6*F2d-(1/4:Z)*F2):=by
    rw[HR,HB];ring
   calc (-zs⁻¹*zs⁻¹*(deriv zn zs+(1/4:Z)*F1)*F2 -
         zs⁻¹*F1*(3*zs^2*F2d))
       = (zs^2)⁻¹*(-(deriv zn zs*F2)-(1/4:Z)*F1*F2-3*zs^3*F1*F2d):=by field_simp[zw];ring
     _=(zs^2)⁻¹*(-(((2:X)^(-5/6:X):X):Z)+F1*(6*F2d-(1/4:Z)*F2)):=by rw[Ht]
  rw[Hu,Hj]
  calc (zs^2)⁻¹*(-(((2:X)^(-5/6:X):X):Z) +
          -((zh/zi-1:X):Z)*(((2:X)^(-5/6:X):X):Z))*(2:Z)^(5/6:Z)
      = (zs^2)⁻¹*(-(zh:Z)/(zi:Z)) *
          ((((2:X)^(-5/6:X):X):Z)*(2:Z)^(5/6:Z)):=by push_cast;field_simp[HJ];ring
    _=A₁:=by rw[HI,mul_one];dsimp[A₁];ring
 have Hf:(deriv zn zs*w₁ zs-zn zs*deriv w₁ zs)*(2:Z)^(5/6:Z)=B₁:=by
  rw[HW,H8,HS]
  have Hu:(deriv zn zs*(zs⁻¹*F1)-zs*F1*(-zs⁻¹*zs⁻¹*(deriv zn zs+(1/4:Z)*F1))) *
    F2=zs⁻¹*F1*(2*(deriv zn zs*F2)+(1/4:Z)*F1*F2):=by
   field_simp[zw];ring
  rw[HB]at Hu
  have Hv:2*((((2:X)^(-5/6:X):X):Z)-3*F1*F2d)+(1/4:Z)*F1*F2 =
    ((1+zh/zi:X):Z)*(((2:X)^(-5/6:X):X):Z):=by
   calc 2*((((2:X)^(-5/6:X):X):Z)-3*F1*F2d)+(1/4:Z)*F1*F2
       = 2*(((2:X)^(-5/6:X):X):Z)-F1*(6*F2d-(1/4:Z)*F2):=by ring
     _=2*(((2:X)^(-5/6:X):X):Z) -
           (-((zh/zi-1:X):Z)*(((2:X)^(-5/6:X):X):Z)):=by rw[Hj]
     _=((1+zh/zi:X):Z)*(((2:X)^(-5/6:X):X):Z):=by push_cast;ring
  rw[Hv]at Hu
  have Hz:((zh-zi:X):Z)*((1+zh/zi:X):Z)=1/(zi:Z):=by
   have hs:(zh:Z)^2-(zi:Z)^2=1:=by exact_mod_cast zm
   push_cast;rw[eq_div_iff HJ];field_simp[HJ];linear_combination hs
  have Hk:F1=((zc:Z)⁻¹*((zh-zi:X):Z))*F2:=by
   apply mul_left_cancel₀ Hh
   calc (zc:Z)*F1=((zh-zi:X):Z)*F2:=HF
     _=(zc:Z)*(((zc:Z)⁻¹*((zh-zi:X):Z))*F2):=by field_simp[Hh]
  apply mul_right_cancel₀ Hn
  calc (deriv zn zs*(zs⁻¹*F1)-zs*F1*(-zs⁻¹*zs⁻¹*(deriv zn zs+(1/4:Z)*F1))) *
          (2:Z)^(5/6:Z)*F2
      = ((deriv zn zs*(zs⁻¹*F1)-zs*F1*(-zs⁻¹*zs⁻¹*(deriv zn zs+(1/4:Z)*F1)))*F2) *
          (2:Z)^(5/6:Z):=by ring
    _=zs⁻¹*(((zc:Z)⁻¹*((zh-zi:X):Z))*F2) *
          (((1+zh/zi:X):Z)*(((2:X)^(-5/6:X):X):Z))*(2:Z)^(5/6:Z):=by
        rw[Hu,Hk]
    _=zs⁻¹*(zc:Z)⁻¹*(((zh-zi:X):Z)*((1+zh/zi:X):Z)) *
          ((((2:X)^(-5/6:X):X):Z)*(2:Z)^(5/6:Z))*F2:=by ring
    _=B₁*F2:=by rw[Hz,HI,mul_one];dsimp[B₁];field_simp[zw,Hh,HJ]
 have He:(deriv w₂ zs*zo zs-w₂ zs*deriv zo zs)*(2:Z)^(5/6:Z)=A₂:=by
  rw[HY,H9,H4,HD]
  have Hu:zs⁻¹*(3*F2d-(1/4:Z)*F2)*F2-F2*(3*zs^2*F2d) =
    zs⁻¹*((6*F2d-(1/4:Z)*F2)*F2):=by
   field_simp[zw];rw[show zs^3 = -1 from HR];ring
  rw[Hu,HG];push_cast
  calc zs⁻¹ * -((zc:Z)*(((2:X)^(-5/6:X):X):Z)/(zi:Z))*(2:Z)^(5/6:Z)
      = (-(zc:Z)/((zi:Z)*zs))*((((2:X)^(-5/6:X):X):Z)*(2:Z)^(5/6:Z)):=by field_simp[zw,HJ]
    _=A₂:=by rw[HI,mul_one]
 have Hg:(deriv zn zs*w₂ zs-zn zs*deriv w₂ zs)*(2:Z)^(5/6:Z)=B₂:=by
  rw[H4,H8,HY,HB]
  have Hu:(((2:X)^(-5/6:X):X):Z)-3*F1*F2d -
    zs*F1*(zs⁻¹*(3*F2d-(1/4:Z)*F2)) =
    (((2:X)^(-5/6:X):X):Z)-F1*(6*F2d-(1/4:Z)*F2):=by
   field_simp[zw];ring
  rw[Hu,Hj]
  calc ((((2:X)^(-5/6:X):X):Z) -
          -((zh/zi-1:X):Z)*(((2:X)^(-5/6:X):X):Z))*(2:Z)^(5/6:Z)
      = ((zh:Z)/(zi:Z))*((((2:X)^(-5/6:X):X):Z)*(2:Z)^(5/6:Z)):=by push_cast;field_simp[HJ];ring
    _=B₂:=by rw[HI,mul_one]
 have HU:=z2 (fun x hx => (HV x hx).1)
  (fun x hx => (HV x hx).2.1) (fun x hx => (HV x hx).2.2) Hd Hf u hu
 have H0:=z2 (fun x hx => (H3 x hx).1)
  (fun x hx => (H3 x hx).2.1) (fun x hx => (H3 x hx).2.2) He Hg u hu
 have Vf:(u*(-x7))^(-1/4:Z)≠0:=
  Complex.cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero
   (mem_slitPlane_iff.2 (Or.inl (zJ hu)))))
 have Vg:(-(u*x7))^(-1/4:Z)≠0:=by simpa[mul_neg] using Vf
 have Vd:T (zo (1/T u))≠0:=
  fun h => Vc (by simpa using congr_arg (T) h)
 have HN:T (zp (1/T u))=(zc:Z)*w₁ u/w₂ u:=by
  have H1:w₂ u≠0:=by dsimp[w₂];exact mul_ne_zero Vf Vd
  dsimp[zp,w₁,w₂];simp only[map_div₀,map_mul,conj_ofReal];field_simp[H1,Vf,Vg,Vd]
  rw[mul_div_cancel_right₀ _ (by simpa using Vg)]
 have HO:T (zp (1/T u)) =
   ((zh:Z)*T zs*zp u-1)/(zp u-(zh:Z)*zs):=by
  rw[HN];dsimp[w₁,w₂];rw[HU,H0]
  have H1:A₂*zn u+B₂*zo u≠0:=by rw[← H0];exact mul_ne_zero Vf Vd
  have H2 : -(zc:Z)/((zi:Z)*zs)*zn u+(zh:Z)/(zi:Z)*zo u≠0:=by simpa[A₂,B₂] using H1
  have Hy:zp u-(zh:Z)*zs≠0:=by
   intro h0
   have Ve:(zc:Z)*zn u=(zh:Z)*zs*zo u:=by dsimp[zp]at h0;rw[sub_eq_zero,div_eq_iff Va]at h0;exact h0
   apply H1
   dsimp[A₂,B₂]
   rw[show A₂*zn u+B₂*zo u = -((zc:Z)*zn u)/((zi:Z)*zs) +
     (zh:Z)/(zi:Z)*zo u by ring,Ve]
   field_simp[HJ,zw];ring
  have Hx : -(zc:Z)*zn u+(zh:Z)*zs*zo u≠0:=by intro h;apply Hy;dsimp[zp];rw[sub_eq_zero,div_eq_iff Va];linear_combination -h
  dsimp[zp,A₁,B₁,A₂,B₂];rw[HQ];field_simp[H2,Va,Hy,Hx,HJ,Hh,zw];rw[← neg_div_neg_eq];congr 1 <;> ring
 have HL:=congr_arg (T) HO;simp only[starRingEnd_self_apply,map_div₀,map_sub,map_mul,map_one,conj_ofReal]at HL;exact HL
lemma z5:
  ∀ u∈ball (0:Z) 1∪zy,
   HasDerivAt zq ((1-u^3)^(-2/3:Z)) u:=by
 have Hb:∀ u,u^3∈xN ->
   HasDerivAt (fun x:Z => (1-x^3)^(2/3:Z)*deriv zq x) 0 u:=by
  intro u hu;have Hi:1-u^3∈slitPlane:=zM hu;have Hf:1-u^3≠0:=slitPlane_ne_zero Hi;have dp:HasDerivAt (fun x:Z => (1-x^3)^(2/3:Z))
    ((2/3:Z)*(1-u^3)^((2/3:Z)-1) * -(3*u^2)) u:=by
   simpa using ((hasDerivAt_pow 3 u).const_sub 1).cpow (hasDerivAt_const u (2/3:Z)) Hi
  have dg':=(zX hu).congr_deriv (zX hu).deriv.symm
  refine (dp.mul dg').congr_deriv ?_
  have Hc:(1-u^3)^(2/3:Z)=(1-u^3)^((2/3:Z)-1)*(1-u^3):=by
   conv_lhs => rw[show (2/3:Z)=((2/3:Z)-1)+1 by ring]
   rw[cpow_add _ _ Hf,cpow_one]
  rw[Hc];have Hh:=zY hu
  calc (2/3:Z)*(1-u^3)^((2/3:Z)-1) * -(3*u^2)*deriv zq u +
        (1-u^3)^((2/3:Z)-1)*(1-u^3)*deriv (deriv zq) u
      = (1-u^3)^((2/3:Z)-1) *
          ((1-u^3)*deriv (deriv zq) u-2*u^2*deriv zq u):=by ring
    _=0:=by rw[Hh,mul_zero]
 have He:∀ u∈ball (0:Z) 1∪zy,(1-u^3)^(2/3:Z)*deriv zq u=1:=by
  have Ha:∀ u∈ball (0:Z) 1,(1-u^3)^(2/3:Z)*deriv zq u=1:=by
   intro u hu
   rw[zD (fun x hx => Hb x (zL hx))
    hu (mem_ball_self one_pos)]
   have h0:=zL (mem_ball_self one_pos);rw[(zW h0).deriv]
   simp only[zero_pow (Nat.succ_ne_zero 2),mul_zero,zero_mul,add_zero,
    sub_zero,one_cpow,one_mul]
   exact xL (a:=1/3) (b:=2/3) (c:=4/3)
    k4 xx k5
  intro u hu
  rcases hu with hu | hu
  · exact Ha u hu
  ·
   rw[zC (fun x hx => Hb x (zK hx))
    hu zG.2]
   exact Ha ((1/2:Z)*zs) zG.1
 intro u hu
 have Hj:u^3∈xN:=by
  rcases hu with hu | hu
  · exact zL hu
  · exact zK hu
 have Hf:1-u^3≠0:=slitPlane_ne_zero (zM Hj)
 have Hk:deriv zq u=(1-u^3)^(-2/3:Z):=by
  have Hd:=He u hu
  have Hc:(1-u^3)^(2/3:Z)*(1-u^3)^(-2/3:Z)=1:=by rw[← cpow_add _ _ Hf,show (2/3:Z)+(-2/3:Z)=0 by ring,cpow_zero]
  have Hg:(1-u^3)^(2/3:Z)≠0:=Complex.cpow_ne_zero_iff.2 (Or.inl Hf);apply mul_left_cancel₀ Hg
  rw[Hd,Hc]
 exact (zW Hj).congr_deriv (by rw[← Hk,(zW Hj).deriv])
lemma z6:
  zq 1=((Gamma (4/3)*Gamma (1/3)/Gamma (2/3):X):Z):=by
 dsimp[zq];rw[one_pow,one_mul]
 convert xM (a:=1/3) (b:=2/3) (c:=4/3)
  k4 xx xy (by norm_num) using 2;norm_num
lemma z7:zr 1=(zd:Z):=by
 dsimp[zr,zc,zd];rw[z6,← ofReal_mul];congr 1;have g43:Gamma (4/3)≠0:=xB k5;have g23:Gamma (2/3)≠0:=xB k4;have g14:Gamma (1/4)≠0:=xB k6
 have Ha:Y (1+Y 3)≠0:=by positivity
 field_simp[g43,g23,g14,Ha]
lemma z8:zq zs=(1/2:Z)*zq 1*zs:=by
 have Hm:ContinuousOn (fun t:X => (1+t^3)^(-2/3:X)) (Icc 0 1):=by
  intro t ht
  refine ContinuousAt.continuousWithinAt
   (ContinuousAt.rpow (continuous_const.add (continuous_pow 3)).continuousAt continuousAt_const (Or.inl ?_))
  have:0<=t:=ht.1;positivity
 have hint_pos:IntervalIntegrable (fun t:X => (1+t^3)^(-2/3:X)) volume 0 1:=
  Hm.intervalIntegrable_of_Icc zero_le_one
 have HD:zq zs=zs*((∫ t in (0:X)..1,(1+t^3)^(-2/3:X):X):Z):=by
  have hd:∀ t∈uIcc (0:X) 1,
    HasDerivAt (fun s:X => zq ((s:Z)*zs)) (zs*(((1+t^3)^(-2/3:X):X):Z)) t:=by
   intro t ht;rw[uIcc_of_le zero_le_one]at ht
   have HA:(t:Z)*zs∈ball (0:Z) 1∪zy:=by
    by_cases HL:t<1
    ·
     left;rw[mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1,zE,mul_one];exact HL
    ·
     right
     have HP:0<t:=by linarith[not_lt.1 HL]
     constructor
     ·
      rw[mul_im,ofReal_re,ofReal_im,zero_mul,add_zero];exact mul_pos HP zF.1
     ·
      rw[mul_assoc,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero];exact mul_pos HP zF.2
   have dg:=z5 ((t:Z)*zs) HA
   have dlin:HasDerivAt (fun s:X => (s:Z)*zs) zs t:=by simpa using (hasDerivAt_id t).ofReal_comp.mul_const zs
   refine (dg.comp t dlin).congr_deriv ?_
   have Ha:1-((t:Z)*zs)^3=((1+t^3:X):Z):=by rw[mul_pow,zt];push_cast;ring
   have HM:0<=1+t^3:=by have HK:=ht.1;positivity
   rw[Ha,show (-2/3:Z)=((-2/3:X):Z) by push_cast;rfl,
    ← ofReal_cpow HM,mul_comm]
  have hintC:IntervalIntegrable (fun t:X => zs*(((1+t^3)^(-2/3:X):X):Z)) volume 0 1:=
   ((continuous_ofReal.comp_continuousOn Hm).const_mul zs).intervalIntegrable_of_Icc zero_le_one
  have Ht:=integral_eq_sub_of_hasDerivAt hd hintC
  have Hu:zq ((0:Z)*zs)=0:=by simp only[zq,zero_mul,one_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  simp only[ofReal_zero,ofReal_one,one_mul,Hu,sub_zero]at Ht;rw[← Ht,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
 have Hi:∫ t in (0:X)..1,(1+t^3)^(-2/3:X) =
   1/2*(Gamma (4/3)*Gamma (1/3)/Gamma (2/3)):=by
  have HI:∫ t in (0:X)..1,(1+t^3)^(-2/3:X) =
    (1/3)*∫ x in Ioo (0:X) (1/2),x^(-2/3:X)*(1-x)^(-2/3:X):=by
   let φ:X->X:=fun t => t^3/(1+t^3);have hs:MeasurableSet (Ioo (0:X) 1):=measurableSet_Ioo
   have Hz:InjOn φ (Ioo (0:X) 1):=by
    intro x hx y hy HS
    have HR:0<1+x^3:=by positivity [hx.1]
    have HT:0<1+y^3:=by positivity [hy.1]
    have h1:x^3*(1+y^3)=y^3*(1+x^3):=by dsimp[φ]at HS;rw[div_eq_div_iff HR.ne' HT.ne']at HS;exact HS
    have h2:x^3=y^3:=by linarith
    have Hs:(x-y)*(x^2+x*y+y^2)=0:=by linear_combination h2
    rcases mul_eq_zero.mp Hs with h0 | h0
    · linarith
    · exfalso;nlinarith only[h0,hx.1,hy.1]
   have Hy:φ '' Ioo (0:X) 1=Ioo 0 (1/2):=by
    ext x;constructor
    ·
     rintro ⟨t,ht,rfl⟩;have HK:=ht.1;have HL:=ht.2
     have Hp:0<1+t^3:=by positivity
     refine⟨div_pos (pow_pos HK 3) Hp,?_⟩
     rw[div_lt_div_iff₀ Hp two_pos];have HN:t^3<1:=pow_lt_one₀ HK.le HL (Nat.succ_ne_zero 2);linarith
    ·
     intro hx;have HQ:=hx.1
     have HR:0<1-x:=by linarith[hx.2]
     let t:=(x/(1-x))^(1/3:X)
     refine⟨t,⟨rpow_pos_of_pos (div_pos HQ HR) _,?_⟩,?_⟩
     ·
      rw[Real.rpow_lt_one_iff' (div_nonneg HQ.le HR.le) k3];rw[div_lt_one HR];linarith[hx.2]
     ·
      have HN:t^3=x/(1-x):=by
       dsimp[t];rw[← rpow_natCast,← rpow_mul (div_pos HQ HR).le];norm_num
      have Hb:1+x/(1-x)=1/(1-x):=by field_simp[HR.ne'];ring
      dsimp[φ];rw[HN,Hb,div_div_div_cancel_right₀ HR.ne',div_one]
   have Hq:∀ t∈Ioo (0:X) 1,
     HasDerivWithinAt φ (3*t^2/(1+t^3)^2) (Ioo 0 1) t:=by
    intro t ht
    have d1:HasDerivAt (fun s:X => s^3) (3*t^2) t:=by simpa using hasDerivAt_pow 3 t
    have d2:HasDerivAt (fun s:X => 1+s^3) (3*t^2) t:=d1.const_add 1
    have Hp:1+t^3≠0:=(by positivity [ht.1]:0<1+t^3).ne'
    have hd:=d1.div d2 Hp
    have Hn:HasDerivAt φ (3*t^2/(1+t^3)^2) t:=
     hd.congr_deriv (by ring)
    exact Hn.hasDerivWithinAt
   have Hl:=integral_image_eq_integral_abs_deriv_smul hs Hq Hz
    (fun x:X => x^(-2/3:X)*(1-x)^(-2/3:X))
   rw[Hy]at Hl
   rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,Hl,
    ← MeasureTheory.integral_const_mul]
   refine setIntegral_congr_fun hs fun t ht => ?_
   have HK:=ht.1
   have Hp:0<1+t^3:=by positivity
   have Hg : |3*t^2/(1+t^3)^2| = 3*t^2/(1+t^3)^2:=
    abs_of_pos (by positivity)
   rw[Hg,smul_eq_mul]
   have Hc:1-φ t=1/(1+t^3):=by dsimp[φ];field_simp[Hp.ne'];ring
   rw[Hc];dsimp[φ]
   have HO:(t^3)^(-2/3:X)=t^(-2:X):=by rw[← rpow_natCast t 3,← rpow_mul HK.le];norm_num
   rw[div_rpow (pow_nonneg HK.le 3) Hp.le,
    show (1/(1+t^3))=(1+t^3)⁻¹ by rw[one_div],Real.inv_rpow Hp.le,
    show ((1+t^3)^(-2/3:X))⁻¹=(1+t^3)^(2/3:X) by
     rw[← rpow_neg Hp.le];norm_num,HO]
   have HE:t^(-2:X)*t^2=1:=by
    rw[← rpow_natCast t 2,← rpow_add HK,show (-2:X)+(2:ℕ)=0 by ring,
     rpow_zero]
   have HF:(1+t^3)^(-2/3:X)*(1+t^3)^(2:X)=(1+t^3)^(4/3:X):=by rw[← rpow_add Hp];congr 1;ring
   have Ho:(1+t^3)^(4/3:X)≠0:=(rpow_pos_of_pos Hp _).ne';have Hr:(1+t^3)^(-2/3:X)≠0:=(rpow_pos_of_pos Hp _).ne'
   calc (1+t^3)^(-2/3:X)
       = (t^(-2:X)*t^2)*((1+t^3)^(2/3:X)/(1+t^3)^(4/3:X)):=by
           rw[HE,one_mul,eq_div_iff Ho,← rpow_add Hp]
           congr 1;ring
     _=(t^(-2:X)*t^2)*((1+t^3)^(2/3:X)/((1+t^3)^(-2/3:X)*(1+t^3)^(2:X))):=by rw[HF]
     _=(1/3:X)*((3*t^2/(1+t^3)^2) *
           ((t^(-2:X)/(1+t^3)^(-2/3:X))*(1+t^3)^(2/3:X))):=by
           rw[rpow_two];field_simp[Hr,Hp.ne']
  have HJ:∫ x in Ioo (1/2:X) 1,x^(-2/3:X)*(1-x)^(-2/3:X) =
    ∫ x in Ioo (0:X) (1/2),x^(-2/3:X)*(1-x)^(-2/3:X):=by
   let ψ:X->X:=fun x => 1-x;have hs:MeasurableSet (Ioo (0:X) (1/2)):=measurableSet_Ioo
   have Hz:InjOn ψ (Ioo (0:X) (1/2)):=fun x _ y _ h => by dsimp[ψ]at h;linarith
   have Hy:ψ '' Ioo (0:X) (1/2)=Ioo (1/2) 1:=by
    ext x;constructor
    · rintro ⟨y,hy,rfl⟩;exact⟨by linarith[hy.2],by linarith[hy.1]⟩
    · intro hx;exact⟨1-x,⟨by linarith[hx.2],by linarith[hx.1]⟩,by dsimp[ψ];ring⟩
   have Hq:∀ x∈Ioo (0:X) (1/2),HasDerivWithinAt ψ (-1) (Ioo 0 (1/2)) x:=by intro x _;simpa using ((hasDerivAt_id x).const_sub (1:X)).hasDerivWithinAt
   have Hl:=integral_image_eq_integral_abs_deriv_smul hs Hq Hz
    (fun x:X => x^(-2/3:X)*(1-x)^(-2/3:X))
   rw[Hy]at Hl;rw[Hl]
   refine setIntegral_congr_fun hs fun x _ => ?_
   simp only[abs_neg,abs_one,sub_sub_cancel,mul_comm,smul_eq_mul,one_mul,ψ]
  have Hh:=Complex.betaIntegral_convergent (u:=(1/3:Z)) (v:=(1/3:Z)) (by simp only[Complex.div_ofNat_re,one_re];exact k3) (by simp only[Complex.div_ofNat_re,one_re];exact k3)
  have HG:IntervalIntegrable (fun x:X => x^(-2/3:X)*(1-x)^(-2/3:X)) volume 0 1:=by
   have Hd:(fun x:X => ((x^(-2/3:X)*(1-x)^(-2/3:X):X):Z)) =ᵐ[volume.restrict (Ioc 0 1)]
     (fun x:X => (x:Z)^((1/3:Z)-1)*(1-(x:Z))^((1/3:Z)-1)):=by
    have HC:∀ᵐ x:X ∂volume,x≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
    filter_upwards[ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae HC] with x hx _
    have HQ:=hx.1.le
    have HR:0<=1-x:=by linarith[hx.2]
    rw[show (1/3:Z)-1=((-2/3:X):Z) by push_cast;ring,
     show (1:Z)-(x:Z)=((1-x:X):Z) by push_cast;rfl,
     ← ofReal_cpow HQ,← ofReal_cpow HR,ofReal_mul]
   have hint1:=(reCLM.integrable_comp Hh.1);rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
   refine Integrable.congr hint1 ?_
   filter_upwards[Hd] with x hx
   have:=congr_arg Complex.re hx;simpa using this.symm
  have HH:∫ x in (0:X)..1,x^(-2/3:X)*(1-x)^(-2/3:X) =
    2*∫ x in Ioo (0:X) (1/2),x^(-2/3:X)*(1-x)^(-2/3:X):=by
   have Hw:IntervalIntegrable (fun x:X => x^(-2/3:X)*(1-x)^(-2/3:X)) volume 0 (1/2):=
    HG.mono_set (by rw[uIcc_of_le zero_le_one,uIcc_of_le k2.le];exact Icc_subset_Icc_right (half_le_self zero_le_one))
   have Hx:IntervalIntegrable (fun x:X => x^(-2/3:X)*(1-x)^(-2/3:X)) volume (1/2) 1:=
    HG.mono_set (by rw[uIcc_of_le zero_le_one,uIcc_of_le (half_le_self zero_le_one)];exact Icc_subset_Icc_left k2.le)
   rw[← integral_add_adjacent_intervals Hw Hx,
    integral_of_le k2.le,
    integral_of_le (half_le_self zero_le_one),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,HJ,two_mul]
  have Hj:∫ x in (0:X)..1,x^(-2/3:X)*(1-x)^(-2/3:X) =
    Gamma (1/3)*Gamma (1/3)/Gamma (2/3):=by
   have He:(∫ x in (0:X)..1,((x^(-2/3:X)*(1-x)^(-2/3:X):X):Z)) =
     betaIntegral (1/3:Z) (1/3:Z):=by
    dsimp[betaIntegral]
    refine intervalIntegral.integral_congr_ae ?_
    have HB:∀ᵐ x:X ∂volume,x≠0:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
    have HC:∀ᵐ x:X ∂volume,x≠1:=by rw[ae_iff];simp only[ne_eq,Decidable.not_not,ofPred_eq_eq_singleton,measure_singleton]
    filter_upwards[HB,HC] with x _ _ hx
    rw[uIoc_of_le zero_le_one]at hx
    rw[show (1/3:Z)-1=((-2/3:X):Z) by push_cast;ring,
     show (1:Z)-(x:Z)=((1-x:X):Z) by push_cast;rfl,
     ← ofReal_cpow hx.1.le,← ofReal_cpow (by linarith[hx.2]:0<=1-x),
     ofReal_mul]
   rw[intervalIntegral.integral_ofReal]at He;have Hk:=x0 (a:=1/3) (b:=1/3) k3 k3
   rw[show (1/3+1/3:X)=2/3 by ring]at Hk
   rw[show (1/3:Z)=((1/3:X):Z) by push_cast;rfl]at He
   exact_mod_cast (congr_arg Complex.re (He.trans Hk))
  have Hf:Gamma (4/3)=(1/3)*Gamma (1/3):=by rw[show (4/3:X)=1/3+1 by ring,Real.Gamma_add_one (by positivity)]
  have Hv:∫ x in Ioo (0:X) (1/2),x^(-2/3:X)*(1-x)^(-2/3:X) =
    1/2*(Gamma (1/3)*Gamma (1/3)/Gamma (2/3)):=by
   linarith[HH,Hj]
  rw[HI,Hv,Hf];ring
 rw[HD,Hi,z6];push_cast;ring
lemma z9{u:Z} (hu:u∈zy):
  zr (1/T u) = -(zd:Z)*x7^2-x7*T (zr u):=by
 let H:Z->Z:=fun x => zq x+x7*T (zq (1/T x))
 have Hc:H u=H zs:=by
  refine zC (fun x hx => ?_) hu zF
  have HI:x≠0:=zz hx;have dg_x:=z5 x (Or.inr hx);have dg_v:=z5 (1/T x) (Or.inr (zI hx));have dstar:=(zZ HI dg_v).const_mul x7
  refine (dg_x.add dstar).congr_deriv ?_
  have HD:1-(1/T x)^3∈slitPlane:=
   zM (zK (zI hx))
  have HE:1-x^3∈slitPlane:=
   zM (zK hx)
  have Hg:T ((1-(1/T x)^3)^(-2/3:Z)) =
    (1-1/x^3)^(-2/3:Z):=by
   rw[show (-2/3:Z)=((-2/3:X):Z) by push_cast;rfl,
    zN HD]
   simp only[map_sub,map_one,map_pow,map_div₀,starRingEnd_self_apply];rw[one_div_pow]
  have Hw:(1-1/x^3)^(-2/3:Z) =
    (1-x^3)^(-2/3:Z)*(x*(-x7))^2:=by
   let ratio:Z->Z:=fun z =>
    (1-1/z^3)^(-2/3:Z)/((1-z^3)^(-2/3:Z)*(z*(-x7))^2)
   have Hy:∀ z∈zy,ratio z^3=1:=by
    intro z hz;have HJ:z≠0:=zz hz
    have HB:1-1/z^3≠0:=by
     have:=slitPlane_ne_zero (zM (zK (zI hz)));intro h0;apply this;have Ha:=congr_arg (T) h0;simp only[map_sub,map_one,map_div₀,map_pow,map_zero]at Ha;simpa using Ha
    have HC:1-z^3≠0:=slitPlane_ne_zero (zM (zK hz))
    have Hh:((1-1/z^3)^(-2/3:Z))^3=(1-1/z^3)^(-2:Z):=by rw[← Complex.cpow_nat_mul];congr 1;ring
    have Hi:((1-z^3)^(-2/3:Z))^3=(1-z^3)^(-2:Z):=by rw[← Complex.cpow_nat_mul];congr 1;ring
    dsimp[ratio];rw[div_pow,mul_pow,Hh,Hi]
    have Hu:(-x7)^3 = -1:=by calc (-x7)^3 = -(x7^3):=by ring
      _ = -1:=by rw[x9]
    have HK:((z*(-x7))^2)^3=z^6:=by
     calc ((z*(-x7))^2)^3=z^6*((-x7)^3)^2:=by ring
       _=z^6:=by rw[Hu];ring
    have Hb:1-1/z^3 = -(1-z^3)/z^3:=by field_simp[pow_ne_zero 3 HJ];ring
    have Ht:(1-1/z^3)^(-2:Z)=z^6/(1-z^3)^2:=by
     rw[cpow_neg,Complex.cpow_two,Hb,div_pow,neg_sq];field_simp[pow_ne_zero 3 HJ,HC]
    rw[Ht,cpow_neg,Complex.cpow_two,HK];field_simp[pow_ne_zero 3 HJ,HC]
   have Hx:ratio x=ratio zs:=by
    refine zC (fun z hz => ?_) hx zF
    have HJ:z≠0:=zz hz
    have HG:1-1/z^3∈slitPlane:=by
     have hs:=zM (zK (zI hz))
     have He:1-1/z^3=T (1-(1/T z)^3):=by simp only[one_div,inv_pow,map_sub,map_one,map_inv₀,map_pow,RingHomCompTriple.comp_apply,RingHom.id_apply]
     rw[He,mem_slitPlane_iff]
     rcases mem_slitPlane_iff.1 hs with hr | hi
     · exact Or.inl (by rw[conj_re];exact hr)
     · exact Or.inr (by rw[conj_im];exact neg_ne_zero.2 hi)
    have HH:1-z^3∈slitPlane:=zM (zK hz)
    have Hl:DifferentiableAt Z (fun w:Z => (1-1/w^3)^(-2/3:Z)) z:=by
     have di:HasDerivAt (fun w:Z => 1-1/w^3) (3/z^4) z:=by
      have d1_div:HasDerivAt (fun w:Z => 1/w^3) (-(3*z^2)/(z^3)^2) z:=by
       have d0:=(hasDerivAt_pow 3 z).inv (pow_ne_zero 3 HJ)
       refine (d0.congr_of_eventuallyEq (Eventually.of_forall fun w:Z => one_div (w^3))).congr_deriv ?_
       ring
      refine d1_div.const_sub 1 |>.congr_deriv ?_
      field_simp[HJ]
     exact (di.cpow (hasDerivAt_const z (-2/3:Z)) HG).differentiableAt
    have Hm:DifferentiableAt Z (fun w:Z => (1-w^3)^(-2/3:Z)*(w*(-x7))^2) z:=by
     have dcp:=(((hasDerivAt_pow 3 z).const_sub 1).cpow (hasDerivAt_const z (-2/3:Z)) HH).differentiableAt;exact dcp.mul (((hasDerivAt_id z).mul_const (-x7)).pow 2).differentiableAt
    have Ho:(1-z^3)^(-2/3:Z)*(z*(-x7))^2≠0:=by
     have h1:(1-z^3)^(-2/3:Z)≠0:=
      Complex.cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero HH))
     have h2:(-x7)≠0:=by intro h;have:=zv;rw[h,mul_zero]at this;norm_num at this
     exact mul_ne_zero h1 (pow_ne_zero 2 (mul_ne_zero HJ h2))
    have Hv:DifferentiableAt Z ratio z:=Hl.div Hm Ho
    have Hj:∀ᶠ w in 𝓝 z,ratio w^3=1:=by
     filter_upwards[zA.mem_nhds hz] with w hw
     exact Hy w hw
    have Hk:HasDerivAt (fun w => ratio w^3) 0 z:=
     (hasDerivAt_const z (1:Z)).congr_of_eventuallyEq Hj
    have Hn:HasDerivAt (fun w => ratio w^3) (3*ratio z^2*deriv ratio z) z:=
     (hasDerivAt_pow 3 (ratio z)).comp z Hv.hasDerivAt
    have Hq:3*ratio z^2*deriv ratio z=0:=Hn.unique Hk
    have HA:ratio z≠0:=by intro h0;have:=Hy z hz;rw[h0,zero_pow (by norm_num)]at this;norm_num at this
    have Hp:deriv ratio z=0:=by
     rcases mul_eq_zero.mp Hq with h | h
     ·
      exfalso;rcases mul_eq_zero.mp h with h3 | h2
      · norm_num at h3
      · exact HA (sq_eq_zero_iff.1 h2)
     · exact h
    rw[← Hp];exact Hv.hasDerivAt
   have Hz:ratio zs=1:=by
    dsimp[ratio]
    rw[zt,zv,one_pow,mul_one,show (1:Z)/(-1:Z) = -1 by norm_num,
     show (1:Z)-(-1:Z)=2 by norm_num,
     div_self (Complex.cpow_ne_zero_iff.2 (Or.inl (by norm_num)))]
   rw[Hz]at Hx
   have Ho:(1-x^3)^(-2/3:Z)*(x*(-x7))^2≠0:=by
    have h1:(1-x^3)^(-2/3:Z)≠0:=
     Complex.cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero HE))
    have h2:(-x7)≠0:=by intro h;have:=zv;rw[h,mul_zero]at this;norm_num at this
    exact mul_ne_zero h1 (pow_ne_zero 2 (mul_ne_zero HI h2))
   exact (div_eq_one_iff_eq Ho).1 Hx
  rw[Hg,Hw]
  have Ht:x7*(-(x*(-x7))^2/x^2) = -1:=by
   calc x7*(-(x*(-x7))^2/x^2) = -(x7^3)*(x^2/x^2):=by ring
     _ = -1*1:=by rw[x9,div_self (pow_ne_zero 2 HI)]
     _ = -1:=by ring
  rw[show x7*(-((1-x^3)^(-2/3:Z)*(x*(-x7))^2)/x^2) =
    (1-x^3)^(-2/3:Z)*(x7*(-(x*(-x7))^2/x^2)) by ring,Ht]
  ring
 have Hd:H zs = -zq 1*x7^2:=by
  dsimp[H];rw[zx,z8,map_mul,map_mul,zu]
  have Hr:T (zq 1)=zq 1:=by rw[z6,conj_ofReal]
  rw[show T (1/2:Z)=1/2 by simp only[map_div₀,map_one,map_ofNat],Hr]
  dsimp[zs];ring
 rw[Hd]at Hc;have HF:=congr_arg (T) Hc;simp only[H,map_add,map_mul,map_neg,map_pow,za,starRingEnd_self_apply]at HF
 have Hr:T (zq 1)=zq 1:=by rw[z6,conj_ofReal]
 rw[Hr]at HF;have HL:x7^3=1:=x9
 rw[show ((x7^2)^2:Z)=x7*x7^3 by ring,HL,mul_one]at HF
 have Hs:zq (1/T u) = -zq 1*x7^2-x7*T (zq u):=by
  have Ht:=congr_arg (fun z => x7*z) HF;linear_combination Ht-zq (1/T u)*HL
 have Hf:(zc:Z)*zq 1=(zd:Z):=by simpa[zr] using z7
 dsimp[zr];rw[Hs,map_mul,conj_ofReal];linear_combination -(x7^2)*Hf
end
end BlochAG
namespace BlochAG
noncomputable section
lemma Qa:x7=ω:=rfl
lemma Qb:zh=tR:=rfl
lemma Qc(u:Z):zo (ω*u)=zo u:=by
 dsimp[zo];rw[mul_pow,← Qa,x9,one_mul]
lemma Qd(u:Z):zn (ω*u)=ω*zn u:=by
 dsimp[zn];rw[mul_pow,← Qa,x9,one_mul,mul_assoc]
lemma Qe(u:Z):zp (ω*u)=ω*zp u:=by
 dsimp[zp];rw[Qd,Qc];ring
lemma Qf(u:Z):zq (ω*u)=ω*zq u:=by
 dsimp[zq];rw[mul_pow,← Qa,x9,one_mul,mul_assoc]
lemma Qg(u:Z):zr (ω*u)=ω*zr u:=by
 dsimp[zr];rw[Qf];ring
lemma Qh{p q:X} (hp:0<p) (hq:0<q):
  IntegrableOn (fun t:X => t^(p-1)*(1-t)^(q-1)) (Ioo (0:X) 1):=by
 have Hb:=xI (b:=p) (c:=p+q) hp (by linarith)
 rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]at Hb
 refine (Hb.mono_set Ioo_subset_Ioc_self).congr_fun (fun t ht => ?_) measurableSet_Ioo
 have He:0<t:=ht.1;have Hf:0<1-t:=sub_pos.2 ht.2
 have Ha:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
 have Hc:(t:Z)^((p:Z)-1)=((t^(p-1):X):Z):=by rw[show (p:Z)-1=((p-1:X):Z) by push_cast;ring,← ofReal_cpow He.le]
 have Hd:(1-(t:Z))^(((p+q:X):Z)-(p:Z)-1)=(((1-t)^(q-1):X):Z):=by
  rw[Ha,show ((p+q:X):Z)-(p:Z)-1=((q-1:X):Z) by push_cast;ring,
   ← ofReal_cpow Hf.le]
 dsimp only
 rw[Hc,Hd,← ofReal_mul,Complex.norm_of_nonneg (by positivity)]
lemma Qi{w:Z} (hw:w≠0) (a:X):
  ‖w^(-a:Z)‖=‖w‖^(-a):=by
 rw[cpow_def_of_ne_zero hw,Complex.norm_exp,rpow_def_of_pos (norm_pos_iff.2 hw)];simp only[mul_neg,neg_re,mul_re,log_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
lemma Qj{a b c:X}
  (ha:0<=a) (hb:0<b) (Hd:0<c-a-b):
  ContinuousOn (xE a b c) (closedBall (0:Z) 1):=by
 have He:0<c-b:=by linarith
 unfold xE
 refine continuousOn_const.mul ?_
 have Hg:(fun s:Z => ∫ t in (0:X)..1,xD a b c s t) =
   (fun s:Z => ∫ t in Ioo (0:X) 1,xD a b c s t):=by
  funext s
  rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 rw[Hg];let bound:X->X:=fun t => t^(b-1)*(1-t)^(c-a-b-1)
 have Hc:IntegrableOn bound (Ioo (0:X) 1):=by simpa[bound,sub_sub] using Qh hb Hd
 refine MeasureTheory.continuousOn_of_dominated
  (F:=fun s t => xD a b c s t) (bound:=bound) ?_ ?_ Hc ?_
 ·
  intro s hs;have Hj:=xQ hb He Hd (mem_closedBall_zero_iff.1 hs);exact Hj.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
 ·
  intro s hs;have Hi:‖s‖<=1:=mem_closedBall_zero_iff.1 hs
  filter_upwards[ae_restrict_mem measurableSet_Ioo] with t ht
  have Hl:0<t:=ht.1;have Hm:0<1-t:=sub_pos.2 ht.2;have Hr:0<(1-s*(t:Z)).re:=xG Hi Hl.le ht.2
  have Hq:1-s*(t:Z)≠0:=by intro h;rw[h,zero_re]at Hr;linarith
  have Hp:1-t<=‖1-s*(t:Z)‖:=by
   have Ho:=norm_sub_norm_le (1:Z) (s*(t:Z))
   have Hk:‖s*(t:Z)‖<=t:=by
    rw[norm_mul,Complex.norm_of_nonneg Hl.le];exact mul_le_of_le_one_left Hl.le Hi
   simp only[norm_one]at Ho;linarith
  have Hf:‖(1-s*(t:Z))^(-a:Z)‖=‖1-s*(t:Z)‖^(-a):=
   Qi Hq a
  have Hh:‖1-s*(t:Z)‖^(-a)<=(1-t)^(-a):=by
   rw[rpow_neg (norm_nonneg _),rpow_neg Hm.le];exact inv_anti₀ (rpow_pos_of_pos Hm _) (rpow_le_rpow Hm.le Hp ha)
  have Hn:‖(t:Z)^((b:Z)-1)‖=t^(b-1):=by
   rw[show (b:Z)-1=((b-1:X):Z) by push_cast;ring,← ofReal_cpow Hl.le,
    Complex.norm_of_nonneg (by positivity)]
  have Ha:‖(1-(t:Z))^((c:Z)-(b:Z)-1)‖=(1-t)^(c-b-1):=by
   have Hb:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
   rw[Hb,show (c:Z)-(b:Z)-1=((c-b-1:X):Z) by push_cast;ring,
    ← ofReal_cpow Hm.le,Complex.norm_of_nonneg (by positivity)]
  dsimp[xD,bound];rw[norm_mul,norm_mul,Hn,Ha,Hf]
  calc t^(b-1)*(1-t)^(c-b-1)*‖1-s*(t:Z)‖^(-a)
      <= t^(b-1)*(1-t)^(c-b-1)*(1-t)^(-a):=
        mul_le_mul_of_nonneg_left Hh (mul_nonneg (rpow_nonneg Hl.le _) (rpow_nonneg Hm.le _))
    _=t^(b-1)*((1-t)^(c-b-1)*(1-t)^(-a)):=by ring
    _=t^(b-1)*(1-t)^(c-a-b-1):=by rw[← rpow_add Hm];congr 2;ring
 ·
  filter_upwards[ae_restrict_mem measurableSet_Ioo] with t ht
  have Hl:0<t:=ht.1;intro s hs;have Hi:‖s‖<=1:=mem_closedBall_zero_iff.1 hs;have Hr:0<(1-s*(t:Z)).re:=xG Hi Hl.le ht.2;have Hj:1-s*(t:Z)∈slitPlane:=mem_slitPlane_iff.2 (Or.inl Hr)
  refine ContinuousAt.continuousWithinAt ?_
  dsimp[xD]
  refine continuousAt_const.mul (ContinuousAt.cpow ?_ continuousAt_const Hj)
  exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
lemma Qk:ContinuousOn zn (closedBall (0:Z) 1):=by
 have Ha:ContinuousOn (fun u:Z => xE (5/12) (3/4) (4/3) (u^3))
   (closedBall (0:Z) 1):=
  (Qj xv k7 xt).comp
   (continuous_pow 3).continuousOn fun u hu => by
    rw[mem_closedBall,dist_zero_right]at hu ⊢
    rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) hu
 exact continuousOn_id.mul Ha
lemma Ql:ContinuousOn zo (closedBall (0:Z) 1):=
 (Qj xq xg xo).comp
  (continuous_pow 3).continuousOn fun u hu => by
   rw[mem_closedBall,dist_zero_right]at hu ⊢
   rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) hu
lemma Qm:ContinuousOn zp (closedBall (0:Z) 1):=
 (continuousOn_const.mul Qk).div Ql
  fun _ hu => z3 hu
lemma Qn:ContinuousOn zq (closedBall (0:Z) 1):=by
 have Ha:ContinuousOn (fun u:Z => xE (1/3) (2/3) (4/3) (u^3))
   (closedBall (0:Z) 1):=
  (Qj xA k4 xy).comp
   (continuous_pow 3).continuousOn fun u hu => by
    rw[mem_closedBall,dist_zero_right]at hu ⊢
    rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) hu
 exact continuousOn_id.mul Ha
lemma Qo:ContinuousOn zr (closedBall (0:Z) 1):=
 continuousOn_const.mul Qn
lemma Qp{u:Z} (hu:u∈ball (0:Z) 1∪zy) (Hh:zo u≠0):
  HasDerivAt zp ((zc:Z)*(1-u^3)^(-5/6:Z)/zo u^2) u:=by
 have He:u^3∈xN:=by
  rcases hu with h | h
  · exact zL h
  · exact zK h
 have dy1:=(zQ He).congr_deriv (zQ He).deriv.symm;have dy2:=(zT He).congr_deriv (zT He).deriv.symm;have Hc:=((dy1.const_mul (zc:Z)).div dy2 Hh)
 refine Hc.congr_deriv ?_
 have Hg:=z1 u hu;have Hf:1-u^3∈slitPlane:=zM He;have Hd:1-u^3≠0:=slitPlane_ne_zero Hf
 have Ha:(1-u^3)^(-5/6:Z)=((1-u^3)^(5/6:Z))⁻¹:=by
  rw[show (-5/6:Z) = -(5/6:Z) by ring]
  exact cpow_neg (1-u^3) (5/6:Z)
 have Hb:deriv zn u*zo u-zn u*deriv zo u=(1-u^3)^(-5/6:Z):=by
  rw[Ha];exact eq_inv_of_mul_eq_one_right Hg
 calc ((zc:Z)*deriv zn u*zo u-(zc:Z)*zn u*deriv zo u)/zo u^2
     = (zc:Z)*(deriv zn u*zo u-zn u*deriv zo u)/zo u^2:=by ring
   _=(zc:Z)*(1-u^3)^(-5/6:Z)/zo u^2:=by rw[Hb]
lemma Qq{u:Z} (hu:u∈ball (0:Z) 1∪zy) (He:zo u≠0):
  deriv zp u≠0:=by
 rw[(Qp hu He).deriv]
 have Hd:u^3∈xN:=by
  rcases hu with h | h
  · exact zL h
  · exact zK h
 have Hc:1-u^3≠0:=slitPlane_ne_zero (zM Hd);have Hb:(1-u^3)^(-5/6:Z)≠0:=Complex.cpow_ne_zero_iff.2 (Or.inl Hc);have Ha:(zc:Z)≠0:=ofReal_ne_zero.2 ze.ne';exact div_ne_zero (mul_ne_zero Ha Hb) (pow_ne_zero 2 He)
lemma Qr:zp 0=0:=by simp only[zp,zn,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,zero_div]
lemma Qs:deriv zp 0=(zc:Z):=by
 have Ha:zo 0=1:=by
  simpa[zo] using xL (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn k4
 rw[(Qp (Or.inl (mem_ball_self one_pos)) (by rw[Ha];norm_num)).deriv,Ha]
 simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,one_cpow,mul_one,one_pow,div_one]
lemma Qt:zp 1=(σ:Z):=by
 dsimp[zp,zn,zo];rw[one_pow,one_mul];have Hg:=xM (a:=5/12) (b:=3/4) (c:=4/3)
  k7 xs xt xu
 have Hh:=xM (a:=1/12) (b:=5/12) (c:=2/3)
  xg xn xo xp
 rw[Hg,Hh];dsimp[zc,σ];rw[← ofReal_mul,← ofReal_div];congr 1;have He:Gamma (4/3)≠0:=xB k5;have Hd:Gamma (2/3)≠0:=xB k4;have Hb:Gamma (1/4)≠0:=xB k6;have Ha:Gamma (11/12)≠0:=xB xi;have Hf:Gamma (7/12)≠0:=xB xh;have Hc:Gamma (1/6)≠0:=xB k8
 have Hi:Y (1+Y 3)≠0:=by positivity
 rw[show (4/3-5/12-3/4:X)=1/6 by ring,
  show (4/3-5/12:X)=11/12 by ring,
  show (4/3-3/4:X)=7/12 by ring,
  show (2/3-1/12-5/12:X)=1/6 by ring,
  show (2/3-1/12:X)=7/12 by ring,
  show (2/3-5/12:X)=1/4 by ring]
 field_simp[He,Hd,Hb,Ha,Hf,Hc,Hi]
lemma Qu:
  zp 1=j5 0∧zp (ω^2)=j5 1∧zp ω=j5 2:=by
 have h0:zp 1=j5 0:=by rw[Qt];simp only[j5,j4,mul_one]
 have h2:zp ω=j5 2:=by rw[show ω=ω*1 by ring,Qe,Qt];simp only[j5,j4];ring
 have h1:zp (ω^2)=j5 1:=by rw[show ω^2=ω*ω by ring,Qe,h2,j5,j5,j4,j4];ring
 exact⟨h0,h1,h2⟩
lemma Qv:
  (xE (1/12) (5/12) (2/3) 1).re<=3/2:=by
 have hint1:IntervalIntegrable (xD (1/12) (5/12) (2/3) 1) volume 0 1:=
  xQ xg xn xo norm_one.le
 have hint0:IntervalIntegrable (xD (1/12) (5/12) (2/3) 0) volume 0 1:=
  xQ xg xn xo (norm_zero.trans_le zero_le_one)
 have Hk:xE (1/12) (5/12) (2/3) 0=1:=
  xL xg xn k4
 have HN:0<Gamma (2/3)/(Gamma (5/12)*Gamma (1/4)):=by
  have g1:=gP k4;have g2:=gP xg;have g3:=gP k6;positivity
 have HP:∀ s:Z,‖s‖<=1-> s=0∨s=1 ->
   (xE (1/12) (5/12) (2/3) s).re =
    (Gamma (2/3)/(Gamma (5/12)*Gamma (1/4))) *
     ∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(if s=1 then (-5/6:X) else (-3/4:X)):=by
  intro s hs Ha;have hint:=xQ (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn xo hs
  dsimp[xE]
  rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
   show (2/3-5/12:X)=1/4 by ring]
  congr 1
  have HQ:(∫ t in (0:X)..1,xD (1/12) (5/12) (2/3) s t).re =
    ∫ t in (0:X)..1,(xD (1/12) (5/12) (2/3) s t).re:=
   (reCLM.intervalIntegral_comp_comm hint).symm
  rw[HQ,integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have HS:0<t:=ht.1;have HT:0<1-t:=sub_pos.2 ht.2
  have Hb:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
  have HU:(t:Z)^(((5/12:X):Z)-1)=((t^(-7/12:X):X):Z):=by
   rw[show (((5/12:X):Z)-1)=((-7/12:X):Z) by push_cast;ring,
    ← ofReal_cpow HS.le]
  have Hc:(1-(t:Z))^(((2/3:X):Z)-((5/12:X):Z)-1) =
    (((1-t)^(-3/4:X):X):Z):=by
   rw[Hb,show (((2/3:X):Z)-((5/12:X):Z)-1)=((-3/4:X):Z) by push_cast;ring,
    ← ofReal_cpow HT.le]
  dsimp[xD]
  rcases Ha with rfl | rfl
  ·
   simp only[zero_mul,sub_zero,one_cpow,mul_one,if_neg zero_ne_one];rw[HU,Hc,← ofReal_mul,ofReal_re]
  ·
   simp only[one_mul,↓reduceIte]
   have Hr:(1-(t:Z))^(-((1/12:X):Z))=(((1-t)^(-1/12:X):X):Z):=by
    rw[Hb,show -((1/12:X):Z)=((-1/12:X):Z) by push_cast;ring,
     ← ofReal_cpow HT.le]
   rw[HU,Hc,Hr,← ofReal_mul,← ofReal_mul,ofReal_re,mul_assoc,
    ← rpow_add HT,show (-3/4:X)+(-1/12:X) = -5/6 by ring]
 have Hm:=HP 1 norm_one.le (Or.inr rfl);have Hl:=HP 0 (norm_zero.trans_le zero_le_one) (Or.inl rfl);rw[if_pos rfl]at Hm;rw[if_neg zero_ne_one,Hk,one_re]at Hl
 have Ht:∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-5/6:X) <=
   (3/2:X)*∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-3/4:X):=by
  have HB:IntegrableOn (fun t:X => t^(-7/12:X)*(1-t)^(-5/6:X)) (Ioo 0 1):=by
   rw[show (-7/12:X)=5/12-1 by ring,show (-5/6:X)=1/6-1 by ring]
   exact Qh (p:=5/12) (q:=1/6) xg k8
  have HA:IntegrableOn (fun t:X => t^(-7/12:X)*(1-t)^(-3/4:X)) (Ioo 0 1):=by
   rw[show (-7/12:X)=5/12-1 by ring,show (-3/4:X)=1/4-1 by ring]
   exact Qh (p:=5/12) (q:=1/4) xg k6
  have HR:(∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-5/6:X)) -
    (3/2:X)*∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-3/4:X) =
    ∫ u in Ioo (0:X) 1,(1-u)^(-7/12:X)*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X)):=by
   have HK:(3/2:X)*∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-3/4:X) =
     ∫ t in Ioo (0:X) 1,(3/2:X)*(t^(-7/12:X)*(1-t)^(-3/4:X)):=
    (MeasureTheory.integral_const_mul _ _).symm
   rw[HK,← MeasureTheory.integral_sub HB (HA.const_mul _)];let ψ:X->X:=fun u => 1-u
   have HF:InjOn ψ (Ioo (0:X) 1):=fun x _ y _ h => by dsimp[ψ]at h;linarith
   have HE:ψ '' Ioo (0:X) 1=Ioo 0 1:=by
    ext x;constructor
    · rintro ⟨y,hy,rfl⟩;exact⟨by linarith[hy.2],by linarith[hy.1]⟩
    · intro hx;exact⟨1-x,⟨by linarith[hx.2],by linarith[hx.1]⟩,by dsimp[ψ];ring⟩
   have hd:∀ u∈Ioo (0:X) 1,HasDerivWithinAt ψ (-1) (Ioo 0 1) u:=fun u _ =>
    ((hasDerivAt_id u).const_sub 1).hasDerivWithinAt
   have Hs:=MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd HF
    (fun t:X => t^(-7/12:X)*(1-t)^(-5/6:X) -
     (3/2:X)*(t^(-7/12:X)*(1-t)^(-3/4:X)))
   rw[HE]at Hs;rw[Hs]
   refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
   simp only[ψ,abs_neg,abs_one,one_smul,sub_sub_cancel];ring
  let uc:X:=(2/3:X)^(12:ℕ)
  have HW:0<uc:=by positivity
  have HX:uc<1:=by dsimp[uc];norm_num
  have Hg:0<1-uc:=by linarith
  let C:X:=(1-uc)^(-7/12:X);have Hh:0<C:=rpow_pos_of_pos Hg _;have Hw:IntegrableOn
    (fun u:X => C*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X))) (Ioo 0 1):=by
   have Hq:IntegrableOn (fun u:X => u^(-5/6:X)) (Ioo 0 1):=by
    have:=intervalIntegrable_rpow' (a:=(0:X)) (b:=1) (r:=(-5/6:X)) (by norm_num)
    rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]at this;exact this.mono_set Ioo_subset_Ioc_self
   have Hp:IntegrableOn (fun u:X => u^(-3/4:X)) (Ioo 0 1):=by
    have:=intervalIntegrable_rpow' (a:=(0:X)) (b:=1) (r:=(-3/4:X)) (by norm_num)
    rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]at this;exact this.mono_set Ioo_subset_Ioc_self
   exact (Hq.sub (Hp.const_mul _)).const_mul _
  have HO:∀ u∈Ioo (0:X) 1,
    (1-u)^(-7/12:X)*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X)) <=
     C*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X)):=by
   intro u hu;have HV:0<u:=hu.1;have Hd:0<1-u:=sub_pos.2 hu.2
   have Hx:u^(-5/6:X)-(3/2:X)*u^(-3/4:X) =
     u^(-5/6:X)*(1-(3/2:X)*u^(1/12:X)):=by
    rw[mul_sub,mul_one,← mul_assoc,mul_comm (u^(-5/6:X)) (3/2:X),mul_assoc,
     ← rpow_add HV,show (-5/6:X)+1/12 = -3/4 by norm_num]
   have HY:0<u^(-5/6:X):=rpow_pos_of_pos HV _
   have HM:(uc)^(1/12:X)=2/3:=by dsimp[uc];rw[← rpow_natCast,← rpow_mul (by norm_num)];norm_num
   rcases le_total u uc with HG | Hy
   ·
    have HH:u^(1/12:X)<=2/3:=by rw[← HM];exact rpow_le_rpow HV.le HG xf.le
    have Hu:0<=u^(-5/6:X)-(3/2:X)*u^(-3/4:X):=by rw[Hx];exact mul_nonneg HY.le (by linarith only[HH])
    have He:1-uc<=1-u:=by linarith only[HG]
    have Hi:(1-u)^(-7/12:X)<=C:=by
     dsimp[C];rw[show (-7/12:X) = -(7/12) by ring,rpow_neg Hd.le,rpow_neg Hg.le]
     exact inv_anti₀ (rpow_pos_of_pos Hg _) (rpow_le_rpow Hg.le He xh.le)
    exact mul_le_mul_of_nonneg_right Hi Hu
   ·
    have Hz:2/3<=u^(1/12:X):=by rw[← HM];exact rpow_le_rpow HW.le Hy xf.le
    have Hv:u^(-5/6:X)-(3/2:X)*u^(-3/4:X)<=0:=by rw[Hx];exact mul_nonpos_of_nonneg_of_nonpos HY.le (by linarith only[Hz])
    have Hf:1-u<=1-uc:=by linarith only[Hy]
    have Hj:C<=(1-u)^(-7/12:X):=by
     dsimp[C];rw[show (-7/12:X) = -(7/12) by ring,rpow_neg Hd.le,rpow_neg Hg.le]
     exact inv_anti₀ (rpow_pos_of_pos Hd _) (rpow_le_rpow Hd.le Hf xh.le)
    nlinarith only[Hv,Hj]
  have HI:IntegrableOn
    (fun u:X => (1-u)^(-7/12:X)*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X))) (Ioo 0 1):=by
   have Hn:IntegrableOn (fun u:X => u^(-5/6:X)*(1-u)^(-7/12:X)) (Ioo 0 1):=by
    rw[show (-5/6:X)=1/6-1 by ring,show (-7/12:X)=5/12-1 by ring]
    exact Qh (p:=1/6) (q:=5/12) k8 xg
   have Ho:IntegrableOn (fun u:X => u^(-3/4:X)*(1-u)^(-7/12:X)) (Ioo 0 1):=by
    rw[show (-3/4:X)=1/4-1 by ring,show (-7/12:X)=5/12-1 by ring]
    exact Qh (p:=1/4) (q:=5/12) k6 xg
   refine (Hn.sub (Ho.const_mul (3/2:X))).congr_fun (fun u _ => by simp only[Pi.sub_apply];ring) measurableSet_Ioo
  have HZ:∫ u in Ioo (0:X) 1,C*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X))=0:=by
   rw[MeasureTheory.integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← integral_of_le zero_le_one]
   have HD:IntervalIntegrable (fun u:X => u^(-5/6:X)) volume 0 1:=
    intervalIntegrable_rpow' (by norm_num)
   have HC:IntervalIntegrable (fun u:X => u^(-3/4:X)) volume 0 1:=
    intervalIntegrable_rpow' (by norm_num)
   rw[intervalIntegral.integral_sub HD (HC.const_mul _),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)),integral_rpow (Or.inl (by norm_num))]
   norm_num
  have HJ:=setIntegral_mono_on HI Hw measurableSet_Ioo HO
  have HL:∫ u in Ioo (0:X) 1,(1-u)^(-7/12:X)*(u^(-5/6:X)-(3/2:X)*u^(-3/4:X))<=0:=
   HJ.trans HZ.le
  linarith only[HR,HL]
 rw[Hm]
 calc (Gamma (2/3)/(Gamma (5/12)*Gamma (1/4))) *
       ∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-5/6:X)
     <= (Gamma (2/3)/(Gamma (5/12)*Gamma (1/4))) *
       ((3/2:X)*∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-3/4:X)):=
       mul_le_mul_of_nonneg_left Ht HN.le
   _=3/2*((Gamma (2/3)/(Gamma (5/12)*Gamma (1/4))) *
       ∫ t in Ioo (0:X) 1,t^(-7/12:X)*(1-t)^(-3/4:X)):=by ring
   _=3/2:=by rw[← Hl,mul_one]
lemma Qw{a b c:X} (ha:0<=a) (hb:0<b) (He:0<c-a-b)
  {s:Z} (hs:‖s‖<=1):
  ‖xE a b c s‖<=(xE a b c 1).re:=by
 have Hf:0<c-b:=by linarith
 have Hi:0<Gamma c/(Gamma b*Gamma (c-b)):=by
  have g1:=gP (by linarith:0<c)
  have g2:=gP hb;have g3:=gP Hf;positivity
 have hint_s:=xQ hb Hf He hs;have hint_1:=xQ hb Hf He norm_one.le;dsimp[xE]
 rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
  norm_mul,Complex.norm_of_nonneg Hi.le]
 refine mul_le_mul_of_nonneg_left ?_ Hi.le
 have Hj:(∫ t in (0:X)..1,xD a b c 1 t).re =
   ∫ t in (0:X)..1,(xD a b c 1 t).re:=
  (reCLM.intervalIntegral_comp_comm hint_1).symm
 rw[Hj,integral_of_le zero_le_one,integral_of_le zero_le_one]
 calc ‖∫ t in Ioc (0:X) 1,xD a b c s t‖
     <= ∫ t in Ioc (0:X) 1,‖xD a b c s t‖:=
       MeasureTheory.norm_integral_le_integral_norm _
   _=∫ t in Ioo (0:X) 1,‖xD a b c s t‖:=
       integral_Ioc_eq_integral_Ioo
   _<=∫ t in Ioo (0:X) 1,(xD a b c 1 t).re:=by
       refine setIntegral_mono_on
         (hint_s.1.norm.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
         ((reCLM.integrable_comp hint_1.1).mono_measure
           (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
         measurableSet_Ioo fun t ht => ?_
       have Hl:0<t:=ht.1
       have Hm:0<1-t:=sub_pos.2 ht.2
       have Hq:0<(1-s*(t:Z)).re:=xG hs Hl.le ht.2
       have Hp:1-s*(t:Z)≠0:=by intro h;rw[h,zero_re]at Hq;linarith
       have Ho:1-t<=‖1-s*(t:Z)‖:=by
         have Hn:=norm_sub_norm_le (1:Z) (s*(t:Z))
         have Hk:‖s*(t:Z)‖<=t:=by rw[norm_mul,Complex.norm_of_nonneg Hl.le];exact mul_le_of_le_one_left Hl.le hs
         simp only[norm_one]at Hn;linarith
       have Hg:‖(1-s*(t:Z))^(-a:Z)‖=‖1-s*(t:Z)‖^(-a):=
         Qi Hp a
       have Hh:‖1-s*(t:Z)‖^(-a)<=(1-t)^(-a):=by
         rw[rpow_neg (norm_nonneg _),rpow_neg Hm.le]
         exact inv_anti₀ (rpow_pos_of_pos Hm _) (rpow_le_rpow Hm.le Ho ha)
       have Ha:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
       have Hc:(t:Z)^((b:Z)-1)*(1-(t:Z))^((c:Z)-(b:Z)-1) =
           ((t^(b-1)*(1-t)^(c-b-1):X):Z):=by
         rw[Ha,show (b:Z)-1=((b-1:X):Z) by push_cast;ring,
           show (c:Z)-(b:Z)-1=((c-b-1:X):Z) by push_cast;ring,
           ← ofReal_cpow Hl.le,← ofReal_cpow Hm.le,ofReal_mul]
       have Hd:0<=t^(b-1)*(1-t)^(c-b-1):=by positivity
       dsimp[xD]
       rw[norm_mul,Hc,Complex.norm_of_nonneg Hd,Hg]
       have Hb:(((t^(b-1)*(1-t)^(c-b-1):X):Z) *
             (1-1*(t:Z))^(-a:Z)).re =
           (t^(b-1)*(1-t)^(c-b-1))*(1-t)^(-a):=by
         rw[one_mul,Ha,show (-a:Z)=((-a:X):Z) by push_cast;rfl,
           ← ofReal_cpow Hm.le,← ofReal_mul,ofReal_re]
       rw[Hb]
       exact mul_le_mul_of_nonneg_left Hh Hd
   _=∫ t in Ioc (0:X) 1,(xD a b c 1 t).re:=
       integral_Ioc_eq_integral_Ioo.symm
lemma Qx{u:Z} (hu:u∈closedBall (0:Z) 1):‖zp u‖<1:=by
 have HQ:‖u‖<=1:=mem_closedBall_zero_iff.1 hu
 have HR:‖u^3‖<=1:=by rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) HQ
 have HX:‖zn u‖<=(xE (5/12) (3/4) (4/3) 1).re:=by
  have Hl:=Qw (a:=5/12) (b:=3/4) (c:=4/3)
   xv k7 xt HR
  calc ‖zn u‖=‖u‖*‖xE (5/12) (3/4) (4/3) (u^3)‖:=by dsimp[zn];rw[norm_mul]
    _<=1*(xE (5/12) (3/4) (4/3) 1).re:=
        mul_le_mul HQ Hl (norm_nonneg _) zero_le_one
    _=(xE (5/12) (3/4) (4/3) 1).re:=one_mul _
 have Hk:zc*(xE (5/12) (3/4) (4/3) 1).re =
   σ*(xE (1/12) (5/12) (2/3) 1).re:=by
  have h1:=xM (a:=5/12) (b:=3/4) (c:=4/3)
   k7 xs xt xu
  have h2:=xM (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn xo xp
  rw[h1,h2,ofReal_re,ofReal_re];dsimp[zc,σ];have Hi:Gamma (4/3)≠0:=xB k5;have Hg:Gamma (2/3)≠0:=xB k4;have Hd:Gamma (1/4)≠0:=xB k6;have Hb:Gamma (11/12)≠0:=xB xi;have Hj:Gamma (7/12)≠0:=xB xh;have He:Gamma (1/6)≠0:=xB k8
  have HM:Y (1+Y 3)≠0:=by positivity
  rw[show (4/3-5/12-3/4:X)=1/6 by ring,
   show (4/3-5/12:X)=11/12 by ring,
   show (4/3-3/4:X)=7/12 by ring,
   show (2/3-1/12-5/12:X)=1/6 by ring,
   show (2/3-1/12:X)=7/12 by ring,
   show (2/3-5/12:X)=1/4 by ring]
  field_simp[Hi,Hg,Hd,Hb,Hj,He,HM]
 have Hz:‖(zc:Z)*zn u‖<=σ*(3/2):=by
  rw[norm_mul,Complex.norm_of_nonneg ze.le]
  calc zc*‖zn u‖<=zc*(xE (5/12) (3/4) (4/3) 1).re:=
        mul_le_mul_of_nonneg_left HX ze.le
    _=σ*(xE (1/12) (5/12) (2/3) 1).re:=Hk
    _<=σ*(3/2):=mul_le_mul_of_nonneg_left Qv qn.le
 have HZ:(16/17:X)*(99/100)<=(zo u).re:=by
  have hint:=xQ (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn xo HR
  have hint0:=xQ (a:=1/12) (b:=5/12) (c:=2/3)
   xg xn xo (norm_zero.trans_le zero_le_one)
  have Hm:xE (1/12) (5/12) (2/3) 0=1:=
   xL xg xn k4
  have HD:0<Gamma (2/3)/(Gamma (5/12)*Gamma (2/3-5/12)):=by
   have g1:=gP k4;have g2:=gP xg;have g3:=gP xn;positivity
  have HF:(Gamma (2/3)/(Gamma (5/12)*Gamma (2/3-5/12))) *
    ∫ t in Ioo (0:X) 1,(xD (1/12) (5/12) (2/3) 0 t).re=1:=by
   have h0:=congr_arg Complex.re Hm;dsimp[xE]at h0
   have HH:(∫ t in (0:X)..1,xD (1/12) (5/12) (2/3) 0 t).re =
     ∫ t in (0:X)..1,(xD (1/12) (5/12) (2/3) 0 t).re:=
    (reCLM.intervalIntegral_comp_comm hint0).symm
   rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    HH,integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]at h0
   simpa using h0
  have Hh:(16/17:X)<=(2:X)^(-1/12:X):=by
   have HC:(16/17:X)^(12:ℕ)<=2⁻¹:=by norm_num
   have Hc:((16/17:X)^(12:ℕ))^(1/12:X)<=(2⁻¹:X)^(1/12:X):=
    rpow_le_rpow (by positivity) HC (by norm_num)
   rw[← rpow_natCast,← rpow_mul (by norm_num),show ((12:ℕ):X)*(1/12)=1 by norm_num,
    rpow_one,← Real.rpow_neg_one,← rpow_mul (by norm_num),
    show (-1:X)*(1/12) = -1/12 by norm_num]at Hc
   exact Hc
  have Hu:∀ θ:X,|θ| <= π/24->(99/100:X)<=cos θ:=by
   intro θ H0
   have HA:π<32/10:=by linarith[pi_lt_d2]
   have HJ : |sin (θ/2)| <= |θ/2| := abs_sin_le_abs
   have HK:sin (θ/2)^2<=(θ/2)^2:=by
    rw[← sq_abs (sin (θ/2)),← sq_abs (θ/2)]
    exact sq_le_sq' (by linarith[abs_nonneg (sin (θ/2))]) HJ
   have Hs:cos θ=1-2*sin (θ/2)^2:=by
    have:=Real.cos_two_mul (θ/2)
    rw[show 2*(θ/2)=θ by ring,Real.cos_sq']at this
    linarith
   have HP:(θ/2)^2<=(32/10/48)^2:=by
    rw[← sq_abs (θ/2)]
    have Hr : |θ/2| <= 32/10/48:=by rw[abs_div,abs_of_pos (two_pos:(0:X)<2)];linarith
    exact sq_le_sq' (by linarith[abs_nonneg (θ/2)]) Hr
   nlinarith only[HP,Hs,HK]
  have HE:∀ t∈Ioo (0:X) 1,
    ((16/17:X)*(99/100))*(xD (1/12) (5/12) (2/3) 0 t).re <=
     (xD (1/12) (5/12) (2/3) (u^3) t).re:=by
   intro t ht;have HN:0<t:=ht.1;have HO:0<1-t:=sub_pos.2 ht.2
   have Hf:(1:Z)-(t:Z)=((1-t:X):Z):=by push_cast;rfl
   have HV:0<(1-u^3*(t:Z)).re:=xG HR HN.le ht.2
   have HU:1-u^3*(t:Z)≠0:=by intro h;rw[h,zero_re]at HV;linarith
   have HT:‖1-u^3*(t:Z)‖<=2:=by
    calc ‖1-u^3*(t:Z)‖<=‖(1:Z)‖+‖u^3*(t:Z)‖:=norm_sub_le _ _
      _<=1+1*1:=by
          rw[norm_one,norm_mul,Complex.norm_of_nonneg HN.le]
          exact add_le_add le_rfl (mul_le_mul HR ht.2.le HN.le zero_le_one)
      _=2:=by ring
   have HW:(16/17:X)<=‖1-u^3*(t:Z)‖^(-1/12:X):=by
    refine Hh.trans ?_
    rw[show (-1/12:X) = -(1/12) by ring,rpow_neg two_pos.le,
     rpow_neg (norm_nonneg _)]
    exact inv_anti₀ (rpow_pos_of_pos (norm_pos_iff.2 HU) _)
     (rpow_le_rpow (norm_nonneg _) HT xf.le)
   have Ho : |Complex.arg (1-u^3*(t:Z))| < π/2:=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl HV)
   have Ht:(99/100:X)<=cos (-(1/12:X)*Complex.arg (1-u^3*(t:Z))):=by
    refine Hu _ ?_
    rw[abs_mul,abs_neg,abs_of_nonneg xf.le];linarith
   have Hw:((1-u^3*(t:Z))^(-((1/12:X):Z))).re =
     ‖1-u^3*(t:Z)‖^(-1/12:X) *
      cos (-(1/12:X)*Complex.arg (1-u^3*(t:Z))):=by
    rw[cpow_def_of_ne_zero HU,exp_re,
     show (-((1/12:X):Z))=((-1/12:X):Z) by push_cast;ring]
    simp only[mul_re,mul_im,log_re,log_im,
     ofReal_re,ofReal_im,mul_zero,sub_zero]
    rw[rpow_def_of_pos (norm_pos_iff.2 HU)];ring_nf
   have Hv:(16/17:X)*(99/100)<=((1-u^3*(t:Z))^(-((1/12:X):Z))).re:=by
    rw[Hw]
    exact mul_le_mul HW Ht (by norm_num) (rpow_nonneg (norm_nonneg _) _)
   have Hp:(t:Z)^(((5/12:X):Z)-1)*(1-(t:Z))^(((2/3:X):Z)-((5/12:X):Z)-1) =
     ((t^(-7/12:X)*(1-t)^(-3/4:X):X):Z):=by
    rw[Hf,show (((5/12:X):Z)-1)=((-7/12:X):Z) by push_cast;ring,
     show (((2/3:X):Z)-((5/12:X):Z)-1)=((-3/4:X):Z) by push_cast;ring,
     ← ofReal_cpow HN.le,← ofReal_cpow HO.le,ofReal_mul]
   have Hq:0<=t^(-7/12:X)*(1-t)^(-3/4:X):=by positivity
   have Ha:(xD (1/12) (5/12) (2/3) 0 t).re =
     t^(-7/12:X)*(1-t)^(-3/4:X):=by
    dsimp[xD];rw[zero_mul,sub_zero,one_cpow,mul_one,Hp,ofReal_re]
   have HS:(xD (1/12) (5/12) (2/3) (u^3) t).re =
     (t^(-7/12:X)*(1-t)^(-3/4:X)) *
      ((1-u^3*(t:Z))^(-((1/12:X):Z))).re:=by
    dsimp[xD];rw[Hp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   rw[Ha,HS];nlinarith only[Hq,Hv]
  have Hn:=setIntegral_mono_on
   ((reCLM.integrable_comp hint0.1).mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) |>.const_mul _)
   ((reCLM.integrable_comp hint.1).mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
   measurableSet_Ioo HE
  rw[MeasureTheory.integral_const_mul]at Hn
  have HY:(zo u).re=(Gamma (2/3)/(Gamma (5/12)*Gamma (2/3-5/12))) *
    ∫ t in Ioo (0:X) 1,(xD (1/12) (5/12) (2/3) (u^3) t).re:=by
   dsimp[zo,xE]
   have HG:(∫ t in (0:X)..1,xD (1/12) (5/12) (2/3) (u^3) t).re =
     ∫ t in (0:X)..1,(xD (1/12) (5/12) (2/3) (u^3) t).re:=
    (reCLM.intervalIntegral_comp_comm hint).symm
   rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    HG,integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  rw[HY]
  calc (16/17:X)*(99/100)=((16/17:X)*(99/100))*1:=(mul_one _).symm
    _=((16/17:X)*(99/100)) *
        ((Gamma (2/3)/(Gamma (5/12)*Gamma (2/3-5/12))) *
          ∫ t in Ioo (0:X) 1,(xD (1/12) (5/12) (2/3) 0 t).re):=by rw[HF]
    _=(Gamma (2/3)/(Gamma (5/12)*Gamma (2/3-5/12))) *
        (((16/17:X)*(99/100)) *
          ∫ t in Ioo (0:X) 1,(xD (1/12) (5/12) (2/3) 0 t).re):=by ring
    _<=(Gamma (2/3)/(Gamma (5/12)*Gamma (2/3-5/12))) *
        ∫ t in Ioo (0:X) 1,(xD (1/12) (5/12) (2/3) (u^3) t).re:=
        mul_le_mul_of_nonneg_left Hn HD.le
 have Hx:(16/17:X)*(99/100)<=‖zo u‖:=
  HZ.trans (re_le_norm (zo u))
 have Hy:σ*(3/2:X)<(16/17:X)*(99/100):=by
  have HI:17/10<Y 3:=qf
  have H1:σ^2<10/27:=by
   rw[qo];have h3:Y 3^2=3:=qc
   have h1:(Y 3-1)/2=1/(1+Y 3):=by
    have HB:(0:X)<1+Y 3:=by positivity
    field_simp[HB.ne'];linear_combination h3
   rw[h1,div_lt_div_iff₀ (by positivity) (by norm_num)]
   linarith
  have HL:(σ*(3/2:X))^2<((16/17:X)*(99/100))^2:=by nlinarith only[H1]
  nlinarith only[qn,HL]
 dsimp[zp];rw[norm_div]
 exact (div_lt_one (by positivity)).2 (lt_of_le_of_lt Hz (lt_of_lt_of_le Hy Hx))
lemma Qy{u:Z} (hu:u∈zy) (Ha:zo u≠0) (Hb:zo (1/T u)≠0):
  zp (1/T u)=qL 1 (zp u):=by
 rw[z4 hu Ha Hb];dsimp[qL,qH,qy];rw[Qb,← Qa];simp only[zs,mul_neg,neg_mul,map_neg,map_pow,sub_neg_eq_add,map_mul,conj_ofReal]
lemma Qz{u:Z} (hu:u∈zy):
  zr (1/T u)=(zd:Z)*qX 1 (zr u/(zd:Z)):=by
 rw[z9 hu];dsimp[qX];rw[← Qa];have Ha:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne';simp only[map_div₀,conj_ofReal];field_simp[Ha]
lemma QA(z:Z):
  qL 0 (ω*z)=ω*qL 1 z∧qL 2 (ω^2*z)=ω^2*qL 1 z:=by
 have Ha:qH 0=ω*qH 1:=by
  dsimp[qH,qy]
  rw[show (tR:Z) * -1 = -((tR:Z)*ω^3) by rw[qj];ring];ring
 have Hb:qH 2=ω^2*qH 1:=by
  dsimp[qH,qy]
  rw[show (tR:Z) * -ω = -((tR:Z)*ω*ω^3) by rw[qj];ring];ring
 constructor
 ·
  dsimp[qL];rw[Ha,map_mul,ql]
  have Hf:ω*qH 1*(ω^2*T z)-1 =
    ω^3*(qH 1*T z-1):=by
   linear_combination qj
  have Hc:ω^2*T z-T (ω*qH 1) =
    ω^2*(T z-T (qH 1)):=by
   rw[map_mul,ql];ring
  rw[Hf,Hc]
  by_cases hd:T z-T (qH 1)=0
  · simp only[Fin.isValue,hd,mul_zero,div_zero]
  ·
   have He:ω^2≠0:=pow_ne_zero 2 (by intro h;have:=qk;rw[h,norm_zero]at this;exact one_ne_zero this.symm)
   field_simp[hd,He]
 ·
  dsimp[qL];rw[Hb,map_mul,qY]
  have Hf:ω^2*qH 1*(ω*T z)-1 =
    ω^3*(qH 1*T z-1):=by
   linear_combination qj
  have Hc:ω*T z-T (ω^2*qH 1) =
    ω*(T z-T (qH 1)):=by
   rw[map_mul,qY];ring
  rw[Hf,Hc]
  by_cases hd:T z-T (qH 1)=0
  · simp only[Fin.isValue,hd,mul_zero,div_zero]
  ·
   have Hd:ω≠0:=by intro h;have:=qk;rw[h,norm_zero]at this;exact one_ne_zero this.symm
   field_simp[hd,Hd]
lemma QB(w:Z):
  qX 0 (ω*w)=ω*qX 1 w∧qX 2 (ω^2*w)=ω^2*qX 1 w:=by
 constructor
 · dsimp[qX];rw[map_mul,ql];linear_combination qj
 · dsimp[qX];rw[map_mul,qY];linear_combination ω*qj
lemma QC:
  ω*qH 1=qH 0∧ω*qH 0=qH 2∧ω*qH 2=qH 1:=by
 dsimp[qH,qy]
 refine⟨?_,by ring,by ring⟩
 calc ω*((tR:Z) * -ω^2) = -(tR:Z)*ω^3:=by ring
   _=(tR:Z) * -1:=by rw[qj];ring
lemma QD{z:Z}:ω*z∈T0↔z∈T0:=by
 have Hd:W ω=1:=by rw[← Complex.sq_norm,qk];exact one_pow 2
 have Ha:ω*z∈ball (0:Z) 1↔z∈ball (0:Z) 1:=by simp only[mem_ball,dist_zero_right,norm_mul,qk,one_mul]
 have hc:=QC
 have Hc:∀ i j:Fin 3,ω*qH i=qH j ->
   W (ω*z-qH j)=W (z-qH i):=fun i j Hb => by
  rw[← Hb,← mul_sub,normSq_mul,Hd,one_mul]
 constructor
 ·
  rintro ⟨hz,hT⟩
  refine⟨Ha.1 hz,fun i => ?_⟩
  fin_cases i <;> dsimp
  · rw[← Hc 0 2 hc.2.1];exact hT 2
  · rw[← Hc 1 0 hc.1];exact hT 0
  · rw[← Hc 2 1 hc.2.2];exact hT 1
 ·
  rintro ⟨hz,hT⟩
  refine⟨Ha.2 hz,fun i => ?_⟩
  fin_cases i <;> dsimp
  · rw[Hc 1 0 hc.1];exact hT 1
  · rw[Hc 2 1 hc.2.2];exact hT 2
  · rw[Hc 0 2 hc.2.1];exact hT 0
lemma QE{z:Z}:ω*z∈qU↔z∈qU:=by
 have Hd:W ω=1:=by rw[← Complex.sq_norm,qk];exact one_pow 2
 have Ha:ω*z∈ball (0:Z) 1↔z∈ball (0:Z) 1:=by simp only[mem_ball,dist_zero_right,norm_mul,qk,one_mul]
 have hc:=QC
 have Hc:∀ i j:Fin 3,ω*qH i=qH j ->
   W (ω*z-qH j)=W (z-qH i):=fun i j Hb => by
  rw[← Hb,← mul_sub,normSq_mul,Hd,one_mul]
 constructor
 ·
  rintro ⟨hz,hT⟩
  refine⟨Ha.1 hz,fun i => ?_⟩
  fin_cases i <;> dsimp
  · rw[← Hc 0 2 hc.2.1];exact hT 2
  · rw[← Hc 1 0 hc.1];exact hT 0
  · rw[← Hc 2 1 hc.2.2];exact hT 1
 ·
  rintro ⟨hz,hT⟩
  refine⟨Ha.2 hz,fun i => ?_⟩
  fin_cases i <;> dsimp
  · rw[Hc 1 0 hc.1];exact hT 1
  · rw[Hc 2 1 hc.2.2];exact hT 2
  · rw[Hc 0 2 hc.2.1];exact hT 0
lemma QF:
  T (qH 0)=qH 0 ∧
  T (qH 1)=qH 2 ∧
  T (qH 2)=qH 1:=by
 dsimp[qH,qy];simp only[mul_neg,mul_one,map_neg,conj_ofReal,map_mul,qY,ql,and_self]
def QG(θ:X):Z:=Complex.exp ((θ:Z)*I)
lemma QH(θ:X):‖QG θ‖=1:=by dsimp[QG];exact Complex.norm_exp_ofReal_mul_I θ
lemma QI(θ:X):QG θ∈closedBall (0:Z) 1:=by rw[mem_closedBall,dist_zero_right,QH]
lemma QJ(θ:X):1/T (QG θ)=QG θ:=by
 have Ha:T (QG θ)*QG θ=1:=by simp only[conj_mul',QH,ofReal_one,one_pow]
 rw[div_eq_iff (by intro h;rw[h,zero_mul]at Ha;norm_num at Ha),mul_comm]
 exact Ha.symm
lemma QK:QG 0=1:=by simp only[QG,ofReal_zero,zero_mul,Complex.exp_zero]
lemma QL:QG (2*π/3)=ω:=by
 dsimp[QG];rw[Complex.exp_mul_I]
 have Ha:cos (2*π/3) = -1/2:=by
  rw[show 2*π/3=2*(π/3) by ring,Real.cos_two_mul,cos_pi_div_three]
  ring
 have Hb:sin (2*π/3)=Y 3/2:=by
  rw[show 2*π/3=2*(π/3) by ring,Real.sin_two_mul,
   sin_pi_div_three,cos_pi_div_three]
  ring
 rw[← Complex.ofReal_cos,← Complex.ofReal_sin,Ha,Hb];apply Complex.ext
 · simp only[ofReal_div,ofReal_neg,ofReal_one,ofReal_ofNat,add_re,div_ofNat_re,neg_re,one_re,mul_re,ofReal_re,I_re,mul_zero,div_ofNat_im,ofReal_im,zero_div,I_im,mul_one,sub_self,add_zero,ω]
 · simp only[ofReal_div,ofReal_neg,ofReal_one,ofReal_ofNat,add_im,div_ofNat_im,neg_im,one_im,neg_zero,zero_div,mul_im,div_ofNat_re,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero,zero_add,ω]
lemma QM(θ₁ θ₂:X):QG (θ₁+θ₂)=QG θ₁*QG θ₂:=by dsimp[QG];rw[ofReal_add,add_mul,Complex.exp_add]
lemma QN{θ:X} (Hd:0<θ) (He:θ<2*π/3):QG θ∈zy:=by
 dsimp[zy,QG];rw[Complex.exp_mul_I]
 have Ha:(Complex.cos (θ:Z)+Complex.sin (θ:Z)*I).im=sin θ:=by
  rw[← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only[add_im,mul_im,ofReal_re,ofReal_im,
   I_re,I_im,mul_one,mul_zero,add_zero,zero_add]
 have Hb:((Complex.cos (θ:Z)+Complex.sin (θ:Z)*I)*(-x7^2)).im =
   sin (θ+π/3):=by
  have Hc : -x7^2=(⟨1/2,Y 3/2⟩:Z):=by
   have h3:Y 3^2=3:=qc;apply Complex.ext <;> simp only[x7,sq,neg_re,mul_re,neg_sub,one_div,neg_im,mul_im,neg_add_rev] <;> try nlinarith only[h3]
  rw[← Complex.ofReal_cos,← Complex.ofReal_sin,Hc,Real.sin_add,cos_pi_div_three,
   sin_pi_div_three]
  simp only[add_re,add_im,mul_re,mul_im,
   ofReal_re,ofReal_im,I_re,I_im]
  ring
 rw[Ha,Hb]
 exact⟨sin_pos_of_pos_of_lt_pi Hd (by linarith[pi_pos]),
  sin_pos_of_pos_of_lt_pi (by linarith[pi_pos]) (by linarith)⟩
lemma QO{θ:X} (He:0<=θ) (Hg:θ<=2*π/3):
  W (zp (QG θ)-qH 1)=R2:=by
 rcases eq_or_lt_of_le He with rfl | Hf
 · rw[QK,Qu.1];exact kb (by decide)
 ·
  rcases eq_or_lt_of_le Hg with rfl | Hh
  · rw[QL,Qu.2.2];exact kb (by decide)
  ·
   have Hb:QG θ∈zy:=QN Hf Hh;have Hc:zo (QG θ)≠0:=z3 (QI θ)
   have Ha:zp (QG θ)=qL 1 (zp (QG θ)):=by
    have h:=Qy Hb Hc (by rw[QJ];exact Hc)
    rwa [QJ]at h
   have Hd:zp (QG θ)∈ball (0:Z) 1:=by rw[mem_ball,dist_zero_right];exact Qx (QI θ)
   exact (kc Hd).1 Ha.symm
noncomputable def QP (z:Z):Z:=((tR:Z)-z*T (qy 1))/(qv:Z)
lemma QQ{z:Z} (hz:W (z-qH 1)=R2):
  W (QP z)=1:=by
 have hc:qH 1=(tR:Z)*qy 1:=rfl
 have Ha:qy 1*T (qy 1)=1:=by simp only[Fin.isValue,mul_conj',qz,ofReal_one,one_pow]
 have Hb:(tR:Z)-z*T (qy 1) = -(z-qH 1)*T (qy 1):=by
  calc (tR:Z)-z*T (qy 1)
      = (tR:Z)*(qy 1*T (qy 1))-z*T (qy 1):=by rw[Ha,mul_one]
    _ = -(z-qH 1)*T (qy 1):=by rw[hc];ring
 dsimp[QP]
 rw[Hb,normSq_div,normSq_mul,normSq_neg,hz,normSq_conj,
  qA,mul_one,normSq_ofReal,← sq,qx,div_self qu.ne']
lemma QR{z:Z} (hz:‖z‖<1):0<(QP z).re:=by
 dsimp[QP];rw[div_ofReal_re]
 refine div_pos ?_ qw
 have Ha:(z*T (qy 1)).re<=‖z‖:=by
  calc (z*T (qy 1)).re<=‖z*T (qy 1)‖:=re_le_norm _
    _=‖z‖*‖T (qy 1)‖:=norm_mul _ _
    _=‖z‖*1:=by rw[norm_conj,qz]
    _=‖z‖:=mul_one _
 have Hb:1<tR:=qs;simp only[sub_re,ofReal_re];linarith
lemma QS:(QP (j5 0)).re=(tR-σ/2)/qv ∧
  (QP (j5 0)).im=σ*Y 3/(2*qv):=by
 dsimp[QP,j5,j4];rw[div_ofReal_re,div_ofReal_im]
 simp only[sub_re,sub_im,mul_re,mul_im,
  ofReal_re,ofReal_im,conj_re,conj_im,
  qD,qE,mul_one,zero_mul,sub_zero,add_zero,zero_sub]
 constructor <;> ring
lemma QT:(QP (j5 2)).re=(tR-σ/2)/qv ∧
  (QP (j5 2)).im = -(σ*Y 3/(2*qv)):=by
 have h3:Y 3^2=3:=qc;dsimp[QP,j5,j4];rw[div_ofReal_re,div_ofReal_im]
 simp only[sub_re,sub_im,mul_re,mul_im,
  ofReal_re,ofReal_im,conj_re,conj_im,
  qD,qE,ω,zero_mul,sub_zero,add_zero]
 constructor
 ·
  rw[show (tR-(σ*(-1/2)*(1/2)-σ*(Y 3/2) * -(Y 3/2)))/qv =
    (tR+σ/4-σ*(Y 3^2)/4)/qv by ring,h3]
  ring
 · ring
lemma QU(z:Z):
  (z*T (qH 0-qH 1)).re =
   tR*(-(3/2)*(tR-qv*(QP z).re)-Y 3/2*qv*(QP z).im) ∧
  (z*T (qH 2-qH 1)).re =
   tR*(-(3/2)*(tR-qv*(QP z).re)+Y 3/2*qv*(QP z).im):=by
 have h3:Y 3^2=3:=qc
 have Hd:z=qy 1*((tR:Z)-(qv:Z)*QP z):=by
  dsimp[QP]
  have Ha:qy 1*T (qy 1)=1:=by simp only[Fin.isValue,mul_conj',qz,ofReal_one,one_pow]
  rw[mul_div_cancel₀ _ (ofReal_ne_zero.2 qw.ne')]
  calc z=(qy 1*T (qy 1))*z:=by rw[Ha,one_mul]
    _=qy 1*((tR:Z)-((tR:Z)-z*T (qy 1))):=by ring
 have Hb:qy 1*T (qy 0-qy 1)=⟨-3/2,-Y 3/2⟩:=by
  apply Complex.ext
  ·
   simp only[Fin.isValue,map_sub,mul_re,qD,one_div,sub_re,conj_re,qB,qE,sub_im,conj_im,qC,neg_zero,sub_neg_eq_add,zero_add];nlinarith only[h3]
  · simp only[Fin.isValue,map_sub,mul_im,qD,one_div,sub_im,conj_im,qC,neg_zero,qE,sub_neg_eq_add,zero_add,sub_re,conj_re,qB];ring
 have Hc:qy 1*T (qy 2-qy 1)=⟨-3/2,Y 3/2⟩:=by
  apply Complex.ext
  ·
   simp only[Fin.isValue,map_sub,mul_re,qD,one_div,sub_re,conj_re,qF,sub_self,mul_zero,qE,sub_im,conj_im,qG,sub_neg_eq_add,zero_sub];nlinarith only[h3]
  · simp only[Fin.isValue,map_sub,mul_im,qD,one_div,sub_im,conj_im,qG,qE,sub_neg_eq_add,sub_re,conj_re,qF,sub_self,mul_zero,add_zero];ring
 constructor
 ·
  nth_rw 1 [Hd]
  rw[qH,qH,← mul_sub,map_mul,conj_ofReal,
   show qy 1*((tR:Z)-(qv:Z)*QP z)*((tR:Z)*T (qy 0-qy 1)) =
    (tR:Z)*((tR:Z)-(qv:Z)*QP z)*(qy 1*T (qy 0-qy 1)) by ring,
   Hb]
  simp only[mul_re,mul_im,sub_re,sub_im,
   ofReal_re,ofReal_im];ring
 ·
  nth_rw 1 [Hd]
  rw[qH,qH,← mul_sub,map_mul,conj_ofReal,
   show qy 1*((tR:Z)-(qv:Z)*QP z)*((tR:Z)*T (qy 2-qy 1)) =
    (tR:Z)*((tR:Z)-(qv:Z)*QP z)*(qy 1*T (qy 2-qy 1)) by ring,
   Hc]
  simp only[mul_re,mul_im,sub_re,sub_im,
   ofReal_re,ofReal_im];ring
lemma QV(z:Z) (i:Fin 3):
  W (z-qH i)-W (z-qH 1) =
   -2*(z*T (qH i-qH 1)).re:=by
 have Ha:W (qH i)=W (qH 1):=by simp only[qI,Fin.isValue]
 simp only[normSq_apply,sub_re,sub_im,mul_re,
  conj_re,conj_im,map_sub]at Ha ⊢
 nlinarith only[Ha]
lemma QW{z:Z} (HC:W (z-qH 1)=R2)
  (Ht:0<(QP z).re) (Hn : |(QP z).im| <= σ*Y 3/(2*qv)):
  R2<=W (z-qH 0)∧R2<=W (z-qH 2):=by
 have h3:Y 3^2=3:=qc;have Hc:(0:X)<Y 3:=qd;let a:=(QP z).re;let b:=(QP z).im;let a0:=(tR-σ/2)/qv;let b0:=σ*Y 3/(2*qv)
 have Hy:a^2+b^2=1:=by
  have:=QQ HC;rwa [normSq_apply,← sq,← sq]at this
 have Hz:a0^2+b0^2=1:=by
  have:=QQ (kb (i:=1) (k:=0) (by decide))
  rw[normSq_apply,← sq,← sq,QS.1,QS.2]at this;exact this
 have He:0<a0:=by
  dsimp[a0];refine div_pos ?_ qw;have HB:1<tR:=qs;linarith only[qp,HB]
 have Hf:a0<=a:=by
  have Hi:b^2<=b0^2:=by rw[← sq_abs b];exact sq_le_sq' (by linarith only[abs_nonneg b,Hn]) Hn
  have:a0^2<=a^2:=by linarith only[Hy,Hz,Hi]
  exact le_of_not_gt fun Hq => by nlinarith only[this,mul_pos (show 0<a+a0 by linarith only[Ht,He]) (sub_pos.2 Hq)]
 have Hd:Y 3*a0-3*b0>0:=by
  have Hk:Y 3*a0-3*b0=Y 3*(tR-2*σ)/qv:=by dsimp[a0,b0];ring
  rw[Hk]
  refine div_pos (mul_pos Hc ?_) qw
  have Hx:tR-2*σ=(1-σ^2)/σ:=by dsimp[tR];field_simp[qn.ne'];ring
  rw[Hx];exact div_pos (by nlinarith only[qn,qp]) qn
 have Ho:3*a+Y 3 * |b| <= 3*a0+Y 3*b0:=by
  have Hm:(a+a0)*((3*a0+Y 3*b0)-(3*a+Y 3 * |b|)) =
    (b0 - |b|)*(Y 3*(a+a0)-3*(b0 + |b|)):=by
   have Hj : |b| ^ 2=b^2:=sq_abs b;nlinarith only[Hy,Hz,Hj,h3]
  have Hl:0<=Y 3*(a+a0)-3*(b0 + |b|):=by
   have Hw:Y 3*a0<=Y 3*a:=mul_le_mul_of_nonneg_left Hf Hc.le;linarith only[Hw,Hn,Hd]
  have Hr:0<=(b0 - |b|)*(Y 3*(a+a0)-3*(b0 + |b|)):=
   mul_nonneg (by linarith only[Hn]) Hl
  rw[← Hm]at Hr;nlinarith only[Ht,He,Hr]
 have HA:σ*tR=σ^2+1:=by dsimp[tR];field_simp[qn.ne']
 have Hs:3*qv*a0+Y 3*qv*b0=3*tR:=by
  dsimp[a0,b0];field_simp[qw.ne'];rw[h3];ring
 have Hp:Y 3*qv * |b| <= 3*(tR-qv*a):=by
  have hm:qv*(3*a+Y 3 * |b|)<=qv*(3*a0+Y 3*b0):=
   mul_le_mul_of_nonneg_left Ho qw.le
  linarith[Hs]
 obtain⟨Hu,Hv⟩:=QU z;have Hh:=le_abs_self b;have Hg:=neg_le_abs b
 have Ha:(z*T (qH 0-qH 1)).re<=0:=by
  rw[Hu];exact mul_nonpos_of_nonneg_of_nonpos qq.le
   (by linarith[Hp,mul_le_mul_of_nonneg_left Hg (mul_nonneg Hc.le qw.le)])
 have Hb:(z*T (qH 2-qH 1)).re<=0:=by
  rw[Hv];exact mul_nonpos_of_nonneg_of_nonpos qq.le
   (by linarith[Hp,mul_le_mul_of_nonneg_left Hh (mul_nonneg Hc.le qw.le)])
 exact⟨by linarith[QV z 0,HC,Ha],by linarith[QV z 2,HC,Hb]⟩
lemma QX:
  InjOn (fun θ:X => (QP (zp (QG θ))).im) (Icc 0 (2*π/3)):=by
 let s:X->X:=fun θ => (QP (zp (QG θ))).im
 have Hr:ContinuousOn s (Icc 0 (2*π/3)):=by
  have hu:Continuous (QG:X->Z):=(continuous_ofReal.mul continuous_const).cexp
  have hz:ContinuousOn (fun θ:X => zp (QG θ)) (Icc 0 (2*π/3)):=
   Qm.comp hu.continuousOn fun θ _ => QI θ
  have hw:Continuous (QP:Z->Z):=
   (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  exact Complex.continuous_im.comp_continuousOn (hw.continuousOn.comp hz fun _ _ => mem_univ _)
 have Hs:∀ θ∈Ioo 0 (2*π/3),
   ∃ s':X,HasDerivAt s s' θ∧s'≠0:=by
  intro θ HA;have Hu:QG θ∈zy:=QN HA.1 HA.2;have Hy:zo (QG θ)≠0:=z3 (QI θ)
  have Hz:HasDerivAt zp (deriv zp (QG θ)) (QG θ):=by
   have:=Qp (Or.inr Hu) Hy;exact this.congr_deriv this.deriv.symm
  have Hv:HasDerivAt QG (I*QG θ) θ:=by
   have hl:HasDerivAt (fun t:X => (t:Z)*I) (1*I) θ:=
    (Complex.ofRealCLM.hasDerivAt).mul_const I
   refine hl.cexp.congr_deriv ?_
   simp only[mul_comm,mul_one,QG]
  have Ha:HasDerivAt (fun t:X => zp (QG t)) (I*QG θ*deriv zp (QG θ)) θ:=
   (Hz.scomp θ Hv).congr_deriv (by ring)
  have Hx:HasDerivAt (fun t:X => QP (zp (QG t)))
    (-(I*QG θ*deriv zp (QG θ)*T (qy 1))/(qv:Z)) θ:=by
   have Ht:=((hasDerivAt_const θ (tR:Z)).sub (Ha.mul_const (T (qy 1)))).div_const (qv:Z)
   refine Ht.congr_deriv ?_
   simp only[Fin.isValue,zero_sub]
  let w':Z := -(I*QG θ*deriv zp (QG θ)*T (qy 1))/(qv:Z)
  have Hw:w'≠0:=by
   have h1:I≠0:=I_ne_zero;have h2:QG θ≠0:=Complex.exp_ne_zero _;have h3:deriv zp (QG θ)≠0:=Qq (Or.inr Hu) Hy
   have h4:T (qy 1)≠0:=by intro h;have:=qz 1;rw[← norm_conj,h,norm_zero]at this;exact one_ne_zero this.symm
   have h5:(qv:Z)≠0:=ofReal_ne_zero.2 qw.ne';exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)) h5
  have Hm:HasDerivAt (fun t:X => (QP (zp (QG t))).re) w'.re θ:=
   reCLM.hasFDerivAt.comp_hasDerivAt θ Hx
  have Hh:HasDerivAt s w'.im θ:=
   imCLM.hasFDerivAt.comp_hasDerivAt θ Hx
  have Hb:∀ᶠ t in 𝓝 θ,
    (QP (zp (QG t))).re^2+(QP (zp (QG t))).im^2=1:=by
   filter_upwards[isOpen_Ioo.mem_nhds HA] with t ht
   have:=QQ (QO ht.1.le ht.2.le);rwa [normSq_apply,← sq,← sq]at this
  have Hc:HasDerivAt (fun t:X => (QP (zp (QG t))).re^2+(QP (zp (QG t))).im^2) 0 θ:=
   (hasDerivAt_const θ (1:X)).congr_of_eventuallyEq Hb
  have hsum_d:HasDerivAt (fun t:X => (QP (zp (QG t))).re^2+(QP (zp (QG t))).im^2)
    (2*(QP (zp (QG θ))).re*w'.re+2*(QP (zp (QG θ))).im*w'.im) θ:=by
   have Hl:HasDerivAt (fun t:X => (QP (zp (QG t))).re^2)
     (2*(QP (zp (QG θ))).re*w'.re) θ:=
    (Hm.pow 2).congr_deriv (by norm_num)
   have Hg:HasDerivAt (fun t:X => (QP (zp (QG t))).im^2)
     (2*(QP (zp (QG θ))).im*w'.im) θ:=
    (Hh.pow 2).congr_deriv (by dsimp[s];norm_num)
   exact Hl.add Hg
  have Ho:2*(QP (zp (QG θ))).re*w'.re+2*(QP (zp (QG θ))).im*w'.im=0:=
   hsum_d.unique Hc
  have Hi:w'.im≠0:=by
   intro Hf;rw[Hf,mul_zero,add_zero]at Ho;have Hn:=QR (Qx (QI θ))
   have Hk:w'.re=0:=by
    rcases mul_eq_zero.1 Ho with h2 | Hk
    · exfalso;linarith
    · exact Hk
   exact Hw (Complex.ext Hk Hf)
  exact⟨w'.im,Hh,Hi⟩
 intro θ₁ HB θ₂ HC Hd
 rcases lt_trichotomy θ₁ θ₂ with Hj | rfl | He
 ·
  exfalso;obtain⟨ξ,HD,HE⟩:=exists_deriv_eq_zero Hj (Hr.mono (Icc_subset_Icc HB.1 HC.2)) Hd;obtain⟨s',Hp,Hq⟩:=Hs ξ ⟨lt_of_le_of_lt HB.1 HD.1,lt_of_lt_of_le HD.2 HC.2⟩;exact Hq (Hp.deriv.symm.trans HE)
 · rfl
 ·
  exfalso;obtain⟨ξ,HD,HE⟩:=exists_deriv_eq_zero He (Hr.mono (Icc_subset_Icc HC.1 HB.2)) Hd.symm;obtain⟨s',Hp,Hq⟩:=Hs ξ ⟨lt_of_le_of_lt HC.1 HD.1,lt_of_lt_of_le HD.2 HB.2⟩;exact Hq (Hp.deriv.symm.trans HE)
lemma QY{θ:X} (Hq:0<=θ) (Hr:θ<=2*π/3):
  zp (QG θ)∈T0 \ qU:=by
 let s:X->X:=fun t => (QP (zp (QG t))).im
 have Hm:ContinuousOn s (Icc 0 (2*π/3)):=by
  have hu:Continuous (QG:X->Z):=(continuous_ofReal.mul continuous_const).cexp
  have hz:ContinuousOn (fun t:X => zp (QG t)) (Icc 0 (2*π/3)):=
   Qm.comp hu.continuousOn fun t _ => QI t
  have hw:Continuous (QP:Z->Z):=
   (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  exact Complex.continuous_im.comp_continuousOn (hw.continuousOn.comp hz fun _ _ => mem_univ _)
 have Hk:s 0=σ*Y 3/(2*qv):=by dsimp[s];rw[QK,Qu.1];exact QS.2
 have Hl:s (2*π/3) = -(σ*Y 3/(2*qv)):=by dsimp[s];rw[QL,Qu.2.2];exact QT.2
 have Ho:s θ<= s 0:=by
  by_contra Hf
  rw[not_le]at Hf
  have Hh:s 0∈Icc (s (2*π/3)) (s θ):=by
   have Hd:0<σ*Y 3/(2*qv):=by positivity [qn,qw]
   rw[Hk,Hl];constructor <;> linarith[Hd]
  obtain⟨t,ht,Hp⟩:=intermediate_value_Icc' Hr (Hm.mono (Icc_subset_Icc Hq le_rfl)) Hh
  have Ha:0=t:=QX ⟨le_rfl,by positivity [pi_pos]⟩
   ⟨Hq.trans ht.1,ht.2⟩ Hp.symm
  have Hs:θ=0:=by linarith[Ha,ht.1,Hq]
  rw[Hs]at Hf;linarith
 have Hn:s (2*π/3)<= s θ:=by
  by_contra Hg
  rw[not_le]at Hg
  have Hh:s (2*π/3)∈Icc (s θ) (s 0):=by
   have Hd:0<σ*Y 3/(2*qv):=by positivity [qn,qw]
   rw[Hk,Hl];constructor <;> linarith[Hd]
  obtain⟨t,ht,Hp⟩:=intermediate_value_Icc' Hq (Hm.mono (Icc_subset_Icc le_rfl Hr)) Hh;have Hb:2*π/3=t:=QX
   ⟨by positivity [pi_pos],le_rfl⟩ ⟨ht.1,ht.2.trans Hr⟩ Hp.symm
  have Hs:θ=2*π/3:=by linarith[Hb,ht.2,Hr]
  rw[Hs]at Hg;linarith
 have Hc : |s θ| <= σ*Y 3/(2*qv):=abs_le.2 ⟨by linarith[Hl],by linarith[Hk]⟩
 have Hi:W (zp (QG θ)-qH 1)=R2:=QO Hq Hr;have Hj:=QR (Qx (QI θ));obtain⟨h0,h2⟩:=QW Hi Hj Hc
 have He:zp (QG θ)∈ball (0:Z) 1:=by rw[mem_ball,dist_zero_right];exact Qx (QI θ)
 refine⟨⟨He,fun i => ?_⟩,fun hint => ?_⟩
 ·
  fin_cases i <;> dsimp
  · exact h0
  · exact Hi.ge
  · exact h2
 · exact (hint.2 1).ne Hi.symm
lemma QZ:
  zp '' sphere (0:Z) 1⊆T0 \ qU:=by
 rintro _ ⟨u,hu,rfl⟩;rw[mem_sphere_zero_iff_norm]at hu
 have Hd:u≠0:=by intro h;rw[h,norm_zero]at hu;exact one_ne_zero hu.symm
 let θ:X:=if 0<=Complex.arg u then Complex.arg u else Complex.arg u+2*π
 have Hf:0<=θ:=by
  dsimp[θ];split_ifs with h
  · exact h
  · linarith[neg_pi_lt_arg u]
 have Hg:θ<2*π:=by
  dsimp[θ];split_ifs with h
  · linarith[arg_le_pi u,pi_pos]
  · linarith
 have He:u=QG θ:=by
  have Hb:=norm_mul_exp_arg_mul_I u;rw[hu]at Hb;simp only[ofReal_one,one_mul]at Hb;dsimp[θ,QG];split_ifs
  · exact Hb.symm
  ·
   rw[ofReal_add,add_mul,Complex.exp_add]
   have Ha:Complex.exp (((2*π:X):Z)*I)=1:=by push_cast;rw[exp_two_pi_mul_I]
   rw[Ha,mul_one];exact Hb.symm
 rw[He]
 rcases le_total θ (2*π/3) with h1 | h1
 · exact QY Hf h1
 ·
  rcases le_total θ (4*π/3) with h2 | h2
  ·
   have Hc:θ=2*π/3+(θ-2*π/3):=by ring
   rw[Hc,QM,QL,Qe]
   have hm:=QY (θ:=θ-2*π/3) (by linarith) (by linarith)
   exact⟨QD.2 hm.1,fun h => hm.2 (QE.1 h)⟩
  ·
   have Hc:θ=2*π/3+(2*π/3+(θ-4*π/3)):=by ring
   rw[Hc,QM,QM,QL,Qe,Qe]
   have hm:=QY (θ:=θ-4*π/3) (by linarith) (by linarith)
   exact⟨QD.2 (QD.2 hm.1),
    fun h => hm.2 (QE.1 (QE.1 h))⟩
lemma Q0:
  0<Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv))-(Y 3-Y 2):=by
 have h3:Y 3^2=3:=qc;have Hb:(0:X)<Y 3:=qd
 have Hk:tR-2*σ=(1-σ^2)/σ:=by dsimp[tR];field_simp[qn.ne'];ring
 have Hc:Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv)) =
   Y 3*(1-σ^2)/(σ*qv):=by
  calc Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv))
      = Y 3*(tR-2*σ)/qv:=by ring
    _=Y 3*((1-σ^2)/σ)/qv:=by rw[Hk]
    _=Y 3*(1-σ^2)/(σ*qv):=by ring
 have Hj:(Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv)))^2 =
   3*(1-σ^2)^2/(σ^2*R2):=by
  rw[Hc,div_pow,mul_pow,h3,mul_pow,qx]
 have Hl:σ^2*R2=3/2:=by rw[qo,qt];field_simp;nlinarith only[h3]
 have Ha:(1-σ^2)^2=(6-3*Y 3)/2:=by
  rw[qo]
  have hexp:(1-(Y 3-1)/2)^2=(9-6*Y 3+Y 3^2)/4:=by ring
  rw[hexp,h3];ring
 have Hi:(Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv)))^2=6-3*Y 3:=by rw[Hj,Hl,Ha];ring
 have Hh:(173/100:X)<Y 3∧Y 3<174/100:=
  ⟨by rw[lt_sqrt (by norm_num)];norm_num,by rw[Real.sqrt_lt' (by norm_num)];norm_num⟩
 have Hg:(141/100:X)<Y 2:=by rw[lt_sqrt (by norm_num)];norm_num
 have Hd:(Y 3-Y 2)^2 <
   (Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv)))^2:=by
  rw[Hi]
  have h1:Y 3-Y 2<33/100:=by linarith only[Hh.2,Hg]
  have He:0<=Y 3-Y 2:=sub_nonneg.2 (sqrt_le_sqrt (by norm_num))
  nlinarith only[Hh.2,h1,He]
 have Hf:0<Y 3*((tR-σ/2)/qv)-3*(σ*Y 3/(2*qv)):=by
  rw[Hc]
  exact div_pos (mul_pos Hb (by nlinarith only[qn,qp])) (mul_pos qn qw)
 nlinarith only[Hd,Hf]
lemma Q1{x:Z} (hx:x∈T0) (H5:W (x-qH 1)=R2):
  ∃ θ∈Icc 0 (2*π/3),zp (QG θ)=x:=by
 have h3:Y 3^2=3:=qc;have He:(0:X)<Y 3:=qd;obtain⟨a,Hh⟩:∃ a:X,a=(QP x).re:=⟨_,rfl⟩;obtain⟨b,Hr⟩:∃ b:X,b=(QP x).im:=⟨_,rfl⟩;obtain⟨a0,Hf⟩:∃ a0:X,a0=(tR-σ/2)/qv:=⟨_,rfl⟩;obtain⟨b0,Hp⟩:∃ b0:X,b0=σ*Y 3/(2*qv):=⟨_,rfl⟩
 have HZ:a^2+b^2=1:=by
  have:=QQ H5;rwa [normSq_apply,← sq,← sq,← Hh,← Hr]at this
 have H0:a0^2+b0^2=1:=by
  have:=QQ (kb (i:=1) (k:=0) (by decide))
  rw[normSq_apply,← sq,← sq,QS.1,QS.2,← Hf,← Hp]at this;exact this
 have H6:‖x‖<1:=by rw[← mem_ball_zero_iff];exact hx.1
 have Hk:0<a:=by rw[Hh];exact QR H6
 have Hi:(tR-σ)/qv<=a:=by
  rw[Hh];dsimp[QP];rw[div_ofReal_re]
  refine div_le_div_of_nonneg_right ?_ qw.le
  have HR:(x*T (qy 1)).re<=σ:=by
   calc (x*T (qy 1)).re<=‖x*T (qy 1)‖:=re_le_norm _
     _=‖x‖*‖T (qy 1)‖:=norm_mul _ _
     _=‖x‖*1:=by rw[norm_conj,qz]
     _<=σ:=by rw[mul_one];exact jT hx
  simp only[sub_re,ofReal_re];linarith
 have HE:((tR-σ)/qv)^2=2/3:=by
  have H3:tR-σ=1/σ:=by dsimp[tR];ring
  rw[H3,div_pow,div_pow,one_pow,qo,qx,qt]
  have Ha:(0:X)<1+Y 3:=by positivity
  have Hd:(0:X)<Y 3-1:=by nlinarith only[h3,qd]
  field_simp[Ha.ne',Hd.ne'];nlinarith only[h3]
 have HD:0<(tR-σ)/qv:=by
  have H3:tR-σ=1/σ:=by dsimp[tR];ring
  rw[H3];exact div_pos (one_div_pos.2 qn) qw
 have Hm:2/3<=a^2:=by rw[← HE];exact sq_le_sq' (by linarith) Hi
 have Hv:b^2<=1/3:=by linarith
 have Ho : |b| <= 1/Y 3:=by
  have HV:(1/Y 3)^2=1/3:=by rw[div_pow,one_pow,h3]
  have H1 : |b| ^ 2<=(1/Y 3)^2:=by rw[sq_abs,HV];exact Hv
  exact (abs_le_of_sq_le_sq' H1 (by positivity)).2
 have HL:3*qv*a0+Y 3*qv*b0=3*tR:=by
  rw[Hf,Hp]
  rw[show 3*qv*((tR-σ/2)/qv)+Y 3*qv*(σ*Y 3/(2*qv)) =
    3*tR-3/2*σ+σ*Y 3^2/2 by field_simp[qw.ne'],h3];ring
 have HN:(x*T (qH 0-qH 1)).re<=0:=by linarith[QV x 0,hx.2 0,H5]
 have HP:(x*T (qH 2-qH 1)).re<=0:=by linarith[QV x 2,hx.2 2,H5]
 obtain⟨HM,HO⟩:=QU x
 have Hb:3*a+Y 3 * |b| <= 3*a0+Y 3*b0:=by
  rw[← Hh,← Hr]at HM HO
  have h1:Y 3*qv*(-b)<=3*(tR-qv*a):=by
   rw[HM]at HN;have:=nonpos_of_mul_nonpos_right HN qq;linarith
  have h2:Y 3*qv*b<=3*(tR-qv*a):=by
   rw[HO]at HP;have:=nonpos_of_mul_nonpos_right HP qq;linarith
  have hm:Y 3*qv * |b| <= 3*(tR-qv*a):=by
   rcases le_total 0 b with hb | hb
   · rwa [abs_of_nonneg hb]
   · rwa [abs_of_nonpos hb]
  have HH:qv*(3*a+Y 3 * |b|)<=qv*(3*a0+Y 3*b0):=by linarith[HL]
  exact le_of_mul_le_mul_left HH qw
 have Hg:0<a0:=by
  rw[Hf];refine div_pos ?_ qw;have H2:1<tR:=qs;linarith[qp]
 have Hs : |b| <= b0:=by
  by_contra Hz
  rw[not_le]at Hz
  have Hq:0<=b0:=by
   have:0<=σ*Y 3/(2*qv):=by positivity [qn,qw]
   exact Hp ▸ this
  have Hu:b0^2<b^2:=by rw[← sq_abs b];exact sq_lt_sq' (by linarith) Hz
  have Hn:a^2<a0^2:=by linarith[HZ,H0,Hu]
  have Hj:a<a0:=by
   by_contra HB
   rw[not_lt]at HB
   have:a0^2<=a^2:=sq_le_sq' (by linarith[Hg]) HB
   linarith
  have HA:(a+a0)*((3*a+Y 3 * |b|)-(3*a0+Y 3*b0)) =
    (|b| - b0)*(Y 3*(a+a0)-3*(|b| + b0)):=by
   have Hx:a^2-a0^2 = -((|b| - b0)*(|b| + b0)):=by
    have h1:a^2 + |b| ^ 2=a0^2+b0^2:=by rw[sq_abs b,HZ,H0]
    linear_combination h1
   linear_combination 3*Hx
  have HJ:0<Y 3*a0-3*b0-(Y 3-Y 2):=by rw[Hf,Hp];exact Q0
  have HC:Y 3*a-3 * |b| >= -(Y 3-Y 2):=by
   have Hl:Y (2/3)<=a:=by rw[← Real.sqrt_sq Hk.le];exact sqrt_le_sqrt Hm
   have HU:Y 2<=Y 3*a:=by
    have HF:Y 3*Y (2/3)=Y 2:=by rw[← sqrt_mul (by norm_num)];norm_num
    calc Y 2=Y 3*Y (2/3):=HF.symm
      _<=Y 3*a:=mul_le_mul_of_nonneg_left Hl He.le
   have Hc:3 * |b| <= Y 3:=by
    calc 3 * |b| <= 3*(1/Y 3):=by linarith only[Ho]
      _=Y 3:=by field_simp[He.ne'];exact h3.symm
   linarith only[HU,Hc]
  have Hy:0<Y 3*(a+a0)-3*(|b| + b0):=by
   have:Y 3*(a+a0)-3*(|b| + b0) =
     (Y 3*a0-3*b0)+(Y 3*a-3 * |b|):=by ring
   linarith only[this,HJ,HC]
  have HK:0<(a+a0)*((3*a+Y 3 * |b|)-(3*a0+Y 3*b0)):=by rw[HA];exact mul_pos (sub_pos.2 Hz) Hy
  nlinarith only[Hk,Hg,Hb,HK]
 let s:X->X:=fun t => (QP (zp (QG t))).im
 have HY:ContinuousOn s (Icc 0 (2*π/3)):=by
  have hu:Continuous (QG:X->Z):=(continuous_ofReal.mul continuous_const).cexp
  have hz:ContinuousOn (fun t:X => zp (QG t)) (Icc 0 (2*π/3)):=
   Qm.comp hu.continuousOn fun t _ => QI t
  have hw:Continuous (QP:Z->Z):=
   (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  exact Complex.continuous_im.comp_continuousOn (hw.continuousOn.comp hz fun _ _ => mem_univ _)
 have HW:s 0=b0:=by dsimp[s];rw[Hp,QK,Qu.1];exact QS.2
 have HX:s (2*π/3) = -b0:=by dsimp[s];rw[Hp,QL,Qu.2.2];exact QT.2
 have Ht:b∈Icc (s (2*π/3)) (s 0):=by rw[HW,HX];exact abs_le.1 Hs
 obtain⟨θ,H7,H8⟩:=intermediate_value_Icc' (by positivity [pi_pos]) HY Ht
 refine⟨θ,H7,?_⟩
 have H4:QP (zp (QG θ))=QP x:=by
  have HI:W (QP (zp (QG θ)))=1:=
   QQ (QO H7.1 H7.2)
  have HT:0<(QP (zp (QG θ))).re:=
   QR (Qx (QI θ))
  have HS:(QP (zp (QG θ))).re^2=a^2:=by
   have h1:(QP (zp (QG θ))).re^2+(QP (zp (QG θ))).im^2=1:=by rwa [normSq_apply,← sq,← sq]at HI
   change s θ=b at H8;dsimp[s]at H8;rw[H8]at h1;linarith only[HZ,h1]
  have HQ:(QP (zp (QG θ))).re=a:=by rw[← Real.sqrt_sq HT.le,← Real.sqrt_sq Hk.le,HS]
  exact Complex.ext (HQ.trans Hh) (H8.trans Hr)
 dsimp[QP]at H4;have h1:=congr_arg (fun z => (tR:Z)-(qv:Z)*z) H4
 have HF:(tR:Z)-(qv:Z)*(((tR:Z)-zp (QG θ)*T (qy 1))/(qv:Z)) =
   zp (QG θ)*T (qy 1):=by field_simp[qw.ne'];ring
 have HG:(tR:Z)-(qv:Z)*(((tR:Z)-x*T (qy 1))/(qv:Z)) =
   x*T (qy 1):=by field_simp[qw.ne'];ring
 rw[HF,HG]at h1
 have Hw:T (qy 1)≠0:=by intro h;have:=qz 1;rw[← norm_conj,h,norm_zero]at this;exact one_ne_zero this.symm
 exact mul_right_cancel₀ Hw h1
lemma Q2{x:Z} (hx:x∈qU) {t:X} (Hf:0<=t) (Hg:t<=1):
  (t:Z)*x∈qU:=by
 rcases eq_or_lt_of_le Hg with rfl | Hh
 · simpa using hx
 refine⟨?_,fun i => ?_⟩
 ·
  rw[mem_ball,dist_zero_right,norm_mul,Complex.norm_of_nonneg Hf]
  have Hi:‖x‖<1:=by rw[← mem_ball_zero_iff];exact hx.1
  exact (mul_le_of_le_one_left (norm_nonneg _) Hh.le).trans_lt Hi
 ·
  have Hb:W x<1:=qm hx.1;have Hj:R2<W (x-qH i):=hx.2 i
  have Hd:W (x-qH i) =
    W x+tR^2-2*(x*T (qH i)).re:=by
   rw[← qI i]
   simp only[normSq_apply,sub_re,sub_im,mul_re,
    conj_re,conj_im];ring
  have Hc:2*(x*T (qH i)).re<W x+1:=by dsimp[R2]at Hj;linarith
  have He:W ((t:Z)*x-qH i) =
    t^2*W x+tR^2-2*t*(x*T (qH i)).re:=by
   have hc:=qI i
   simp only[normSq_apply,sub_re,sub_im,mul_re,mul_im,
    ofReal_re,ofReal_im,conj_re,conj_im,zero_mul,sub_zero,add_zero]at hc ⊢
   nlinarith only[hc]
  have Ha:0<(1-t)*(1-t*W x):=by
   have h1:0<1-t:=sub_pos.2 Hh
   have h2:0<1-t*W x:=by nlinarith only[normSq_nonneg x,Hb,Hf,Hh]
   exact mul_pos h1 h2
  dsimp[R2];rw[He];nlinarith only[Hc,Ha,Hf]
lemma Q3:IsPreconnected qU:=by
 refine (IsPathConnected.isConnected ⟨0,qV,fun x hx => ?_⟩).isPreconnected
 refine⟨⟨⟨fun t => (t:Z)*x,(continuous_ofReal.comp continuous_subtype_val).mul continuous_const⟩,
  by simp only[Icc.coe_zero,ofReal_zero,zero_mul],by simp only[Icc.coe_one,ofReal_one,one_mul]⟩,fun t => Q2 hx t.2.1 t.2.2⟩
lemma Q4:IsPreconnected T0ᶜ:=by
 have Ha:(2:Z)∈T0ᶜ:=fun h => by
  have:=jT h;simp only[Complex.norm_ofNat]at this;linarith[qp]
 refine (IsPathConnected.isConnected ⟨2,Ha,fun x hx => ?_⟩).isPreconnected
 have Hb:∀ y:Z,1<=‖y‖->JoinedIn T0ᶜ y (2:Z):=by
  intro y hy;let θ:X:=Complex.arg y;let y2:Z:=(2:Z)*QG θ;have Ho:y=((‖y‖:X):Z)*QG θ:=(norm_mul_exp_arg_mul_I y).symm
  let p1:Path y y2:=
   ⟨⟨fun t => ((((1-(t:X))*‖y‖+(t:X)*2:X)):Z)*QG θ,(continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const))).mul continuous_const⟩,
    by dsimp;simp only[sub_zero,one_mul,zero_mul,add_zero];exact Ho.symm,by dsimp;simp only[sub_self,zero_mul,one_mul,zero_add,ofReal_ofNat,y2]⟩
  have Hj:∀ t:unitInterval,p1 t∈T0ᶜ:=fun t ht => by
   have Hf:1<=‖p1 t‖:=by
    dsimp[p1]
    rw[norm_mul,QH,mul_one,Complex.norm_of_nonneg (by nlinarith only[t.2.1,t.2.2,hy])]
    nlinarith only[t.2.1,t.2.2,hy]
   have:=jT ht;linarith[qp]
  have Hl:∀ z:Z,‖z‖=2->z∈T0ᶜ:=fun z hz hT => by
   have:=jT hT;linarith[qp]
  let p2:Path y2 (2:Z):=
   ⟨⟨fun t => (2:Z)*QG ((1-(t:X))*θ),continuous_const.mul (Complex.continuous_exp.comp ((continuous_ofReal.comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul continuous_const))⟩,
    by dsimp;simp only[sub_zero,one_mul,y2],by dsimp;simp only[QG,sub_self,zero_mul,ofReal_zero,Complex.exp_zero,mul_one]⟩
  have Hk:∀ t:unitInterval,p2 t∈T0ᶜ:=fun t =>
   Hl _ (by dsimp[p2];rw[norm_mul,QH,mul_one];exact Complex.norm_ofNat 2)
  exact JoinedIn.trans ⟨p1,Hj⟩ ⟨p2,Hk⟩
 by_cases Hf:1<=‖x‖
 · exact (Hb x Hf).symm
 ·
  rw[not_le]at Hf
  have Hc:x∈ball (0:Z) 1:=by rwa [mem_ball_zero_iff]
  have Hg:¬ ∀ i:Fin 3,R2<=W (x-qH i):=fun hi => hx ⟨Hc,hi⟩;push Not at Hg;obtain⟨i,hi⟩:=Hg
  let p0:Path (qH i) x:=
   ⟨⟨fun t => (1-(t:X):Z)*qH i+(t:X)*x,((continuous_const.sub (continuous_ofReal.comp continuous_subtype_val)).mul continuous_const).add ((continuous_ofReal.comp continuous_subtype_val).mul continuous_const)⟩,
    by dsimp;simp only[sub_zero,one_mul,zero_mul,add_zero],by dsimp;simp only[sub_self,zero_mul,one_mul,zero_add]⟩
  have Hi:∀ t:unitInterval,p0 t∈T0ᶜ:=fun t hT => by
   have Hm:p0 t-qH i=(t:Z)*(x-qH i):=by dsimp[p0];ring
   have Hh:W (p0 t-qH i)=(t:X)^2*W (x-qH i):=by rw[Hm,normSq_mul,normSq_ofReal,sq]
   have Hn:(t:X)^2<=1:=by nlinarith only[t.2.1,t.2.2]
   have He:W (p0 t-qH i)<R2:=by
    rw[Hh];exact (mul_le_of_le_one_left (normSq_nonneg _) Hn).trans_lt hi
   exact absurd (hT.2 i) (not_le.2 He)
  have Hd:1<=‖qH i‖:=by
   rw[qJ];exact qs.le
  exact JoinedIn.trans (Hb (qH i) Hd).symm ⟨p0,Hi⟩
lemma Q5:IsOpen qU:=by
 have Ha:qU=ball (0:Z) 1∩⋂ i:Fin 3,{ z:Z | R2<W (z-qH i) }:=by ext z;simp only[qU,mem_ball,dist_zero_right,mem_ofPred_eq,mem_inter_iff,mem_iInter]
 rw[Ha]
 refine isOpen_ball.inter (isOpen_iInter_of_finite fun i => ?_)
 exact isOpen_lt continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const))
lemma Q6:DifferentiableOn Z zo (ball (0:Z) 1∪zy):=by
 intro u hu
 have Ha:u^3∈xN:=by
  rcases hu with h | h
  · exact zL h
  · exact zK h
 exact (zT Ha).differentiableAt.differentiableWithinAt
lemma Q7{u:Z} (hu:u∈ball (0:Z) 1∪zy) (Hf:zo u≠0):
  AnalyticAt Z zp u:=by
 have Ha:IsOpen (ball (0:Z) 1∪zy):=isOpen_ball.union zA
 have Hg:ContinuousAt zo u:=
  (Q6 u hu).continuousWithinAt.continuousAt (Ha.mem_nhds hu)
 have Hd:∀ᶠ v in 𝓝 u,zo v≠0:=Hg.eventually_ne Hf
 have Hc:∀ᶠ v in 𝓝 u,DifferentiableAt Z zp v:=by
  filter_upwards[Ha.mem_nhds hu,Hd] with v hv He
  exact (Qp hv He).differentiableAt
 obtain⟨r,hr,Hb⟩:=Metric.eventually_nhds_iff.1 Hc;exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).2
  (fun v hv => (Hb hv).differentiableWithinAt) u (mem_ball_self hr)
lemma Q8:AnalyticOnNhd Z zp (ball (0:Z) 1):=
 fun _ hu => Q7 (Or.inl hu) (z3 (ball_subset_closedBall hu))
lemma Q9{V:Set Z} (Ha:IsOpen V) (hV:V⊆ball (0:Z) 1):
  IsOpen (zp '' V):=by
 rw[isOpen_iff_mem_nhds];rintro _ ⟨u,Hd,rfl⟩;have ha:AnalyticAt Z zp u:=Q8 u (hV Hd)
 have Hc:deriv zp u≠0:=
  Qq (Or.inl (hV Hd)) (z3 (ball_subset_closedBall (hV Hd)))
 have Hb:Filter.map zp (𝓝 u)=𝓝 (zp u):=ha.hasStrictDerivAt.map_nhds_eq Hc;rw[← Hb,Filter.mem_map];exact mem_of_superset (Ha.mem_nhds Hd) (subset_preimage_image zp V)
lemma Ka:zp '' ball (0:Z) 1=qU:=by
 let U:=zp '' ball (0:Z) 1;have Hj:IsOpen U:=Q9 isOpen_ball Subset.rfl
 have He:IsClosed (zp '' closedBall (0:Z) 1):=
  ((isCompact_closedBall (0:Z) 1).image_of_continuousOn Qm).isClosed
 let V:=(zp '' closedBall (0:Z) 1)ᶜ;have Hk:IsOpen V:=He.isOpen_compl
 have Hg:U∩V=∅:=by
  ext x;simp only[mem_inter_iff,mem_compl_iff,mem_empty_iff_false,iff_false,not_and,not_not,U,V];rintro ⟨u,hu,rfl⟩;exact⟨u,ball_subset_closedBall hu,rfl⟩
 have Hl:zp '' closedBall (0:Z) 1=U∪zp '' sphere (0:Z) 1:=by rw[← ball_union_sphere,image_union]
 have Hm:T0ᶜ⊆U∪V:=by
  intro x hx
  by_cases Hr:x∈zp '' closedBall (0:Z) 1
  ·
   rw[Hl]at Hr
   rcases Hr with Hz | Hx
   · exact Or.inl Hz
   · exact absurd (QZ Hx).1 hx
  · exact Or.inr Hr
 have Hf:T0ᶜ⊆U∨T0ᶜ⊆V:=
  isPreconnected_iff_subset_of_disjoint.1 Q4 U V Hj Hk Hm
   (by rw[Hg,inter_empty])
 have Hh:U⊆T0:=by
  rcases Hf with h1 | h2
  ·
   exfalso
   have Hd:(2:Z)∈T0ᶜ:=fun h => by
    have:=jT h;simp only[Complex.norm_ofNat]at this;linarith[qp]
   rcases h1 Hd with ⟨u,hu,Hw⟩
   have Hp:‖zp u‖<1:=Qx (ball_subset_closedBall hu);rw[Hw]at Hp;norm_num at Hp
  ·
   intro x Hz
   by_contra Hy
   have HA:=h2 Hy;exact eq_empty_iff_forall_notMem.1 Hg x ⟨Hz,HA⟩
 have Hi:U⊆qU:=by
  intro x Hz
  refine⟨(Hh Hz).1,fun i => ?_⟩
  rcases lt_or_eq_of_le ((Hh Hz).2 i) with Hp | Hn
  · exact Hp
  ·
   exfalso;obtain⟨ε,HF,HG⟩:=isOpen_iff.1 Hj x Hz
   have Ht:x-qH i≠0:=by intro h0;rw[h0,normSq_zero]at Hn;linarith[qu]
   have Hs:0<‖x-qH i‖:=norm_pos_iff.2 Ht;let t:X:=min (ε/2/‖x-qH i‖) (1/2);have Hu:0<t:=lt_min (div_pos (half_pos HF) Hs) k2;have Hv:t<1:=(min_le_right _ _).trans_lt (half_lt_self zero_lt_one);let y:Z:=x-(t:Z)*(x-qH i)
   have HC:y∈ball x ε:=by
    rw[mem_ball,dist_eq_norm,show y-x = -((t:Z)*(x-qH i)) by dsimp[y];ring,
     norm_neg,norm_mul,Complex.norm_of_nonneg Hu.le]
    have Ho:t*‖x-qH i‖<=ε/2:=by
     calc t*‖x-qH i‖<=(ε/2/‖x-qH i‖)*‖x-qH i‖:=
           mul_le_mul_of_nonneg_right (min_le_left _ _) Hs.le
       _=ε/2:=div_mul_cancel₀ _ Hs.ne'
    linarith
   have HB:y∈T0:=Hh (HG HC)
   have HE:y-qH i=((1-t:X):Z)*(x-qH i):=by dsimp[y];push_cast;ring
   have HD:W (y-qH i)=(1-t)^2*R2:=by rw[HE,normSq_mul,normSq_ofReal,← sq,← Hn]
   have Hc:(1-t)^2<1:=by nlinarith only[Hu,Hv]
   have Hq:W (y-qH i)<R2:=by rw[HD];nlinarith only[Hc,qu]
   exact (HB.2 i).not_gt Hq
 have hint_sub_U:qU⊆U:=by
  have hint_cov:qU⊆U∪V:=by
   intro x hx
   by_cases Hr:x∈zp '' closedBall (0:Z) 1
   ·
    rw[Hl]at Hr
    rcases Hr with Hz | Hx
    · exact Or.inl Hz
    · exact absurd hx (QZ Hx).2
   · exact Or.inr Hr
  rcases isPreconnected_iff_subset_of_disjoint.1 Q3 U V Hj Hk hint_cov
    (by rw[Hg,inter_empty]) with h1 | h2
  · exact h1
  ·
   exfalso;have Ha:(0:Z)∈U:=⟨0,mem_ball_self one_pos,Qr⟩;have Hb:(0:Z)∈V:=h2 qV;exact eq_empty_iff_forall_notMem.1 Hg 0 ⟨Ha,Hb⟩
 exact Subset.antisymm Hi hint_sub_U
lemma Kb{u:Z} (hu:u∈closedBall (0:Z) 1):zp u=0↔u=0:=by
 constructor
 ·
  intro hz;have He:zo u≠0:=z3 hu;have Ha:(zc:Z)≠0:=ofReal_ne_zero.2 ze.ne'
  have Hd:zn u=0:=by
   dsimp[zp]at hz
   rcases mul_eq_zero.1 ((div_eq_zero_iff.1 hz).resolve_right He) with h | h
   · exact absurd h Ha
   · exact h
  dsimp[zn]at Hd
  rcases mul_eq_zero.1 Hd with rfl | hF
  · rfl
  ·
   exfalso
   have Hc:‖u^3‖<=1:=by rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) (mem_closedBall_zero_iff.1 hu)
   have Hb:=xR (a:=5/12) (b:=3/4) (c:=4/3)
    xv xw k7 xs xt k5 Hc
   rw[hF,zero_re]at Hb;linarith
 · rintro rfl;exact Qr
lemma Kc:InjOn zp (ball (0:Z) 1):=by
 let U_uniq:Set Z:=
  ⋃ (V:Set Z) (_:IsOpen V) (_:V⊆ball (0:Z) 1) (_:InjOn zp V),
   (zp '' V)∩(zp '' (closedBall (0:Z) 1 \ V))ᶜ
 let U_multi:Set Z:=
  ⋃ (V₁:Set Z) (_:IsOpen V₁) (_:V₁⊆ball (0:Z) 1)
   (V₂:Set Z) (_:IsOpen V₂) (_:V₂⊆ball (0:Z) 1) (_:Disjoint V₁ V₂),
   (zp '' V₁)∩(zp '' V₂)
 have Hd:IsOpen U_uniq:=by
  refine isOpen_iUnion fun V => isOpen_iUnion fun Hk => isOpen_iUnion fun Hl =>
   isOpen_iUnion fun _ => ?_
  refine (Q9 Hk Hl).inter ?_
  have Hb:IsCompact (closedBall (0:Z) 1 \ V):=
   (isCompact_closedBall (0:Z) 1).diff Hk
  exact (Hb.image_of_continuousOn
   (Qm.mono sdiff_subset)).isClosed.isOpen_compl
 have Hc:IsOpen U_multi:=by
  refine isOpen_iUnion fun V₁ => isOpen_iUnion fun Hf => isOpen_iUnion fun Hg =>
   isOpen_iUnion fun V₂ => isOpen_iUnion fun Hh => isOpen_iUnion fun Hi =>
   isOpen_iUnion fun _ => ?_
  exact (Q9 Hf Hg).inter (Q9 Hh Hi)
 have Ho:U_uniq∩U_multi=∅:=by
  ext x;simp only[mem_inter_iff,mem_empty_iff_false,iff_false,not_and];intro HQ HR;simp only[U_uniq,mem_iUnion,exists_prop]at HQ;simp only[U_multi,mem_iUnion,exists_prop]at HR;obtain⟨V,_,Hl,Hj,⟨u,Hx,rfl⟩,HT⟩:=HQ;obtain⟨V₁,_,Hg,V₂,_,Hi,He,⟨u₁,HC,Hv⟩,⟨u₂,HF,Hw⟩⟩:=HR
  have HB:u₁∈V:=by
   by_contra h
   exact HT ⟨u₁,⟨ball_subset_closedBall (Hg HC),h⟩,Hv⟩
  have HE:u₂∈V:=by
   by_contra h
   exact HT ⟨u₂,⟨ball_subset_closedBall (Hi HF),h⟩,Hw⟩
  have Hu:u₁=u₂:=Hj HB HE (Hv.trans Hw.symm);exact disjoint_left.1 He HC (Hu ▸ HF)
 have Hn:qU⊆U_uniq∪U_multi:=by
  intro x hx
  have HS:x∈zp '' ball (0:Z) 1:=by rwa [Ka]
  obtain⟨u,hu,rfl⟩:=HS
  by_cases Hz:∀ v∈ball (0:Z) 1,zp v=zp u->v=u
  ·
   refine Or.inl ?_
   have ha:AnalyticAt Z zp u:=Q8 u hu
   have Hs:deriv zp u≠0:=
    Qq (Or.inl hu) (z3 (ball_subset_closedBall hu))
   have Hr:=ha.hasStrictDerivAt.eventually_left_inverse Hs;obtain⟨r,hr,Hm⟩:=Metric.eventually_nhds_iff.1 (Hr.and (isOpen_ball.mem_nhds hu))
   refine mem_iUnion.2 ⟨ball u r,mem_iUnion.2 ⟨isOpen_ball,mem_iUnion.2
    ⟨fun v hv => (Hm hv).2,mem_iUnion.2 ⟨?_,?_⟩⟩⟩⟩
   ·
    intro v₁ HO v₂ HP Hq;have h1:=(Hm HO).1;have h2:=(Hm HP).1;rw[← h1,← h2,Hq]
   ·
    refine⟨⟨u,mem_ball_self hr,rfl⟩,?_⟩
    rintro ⟨v,⟨HJ,HK⟩,HM⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 HJ) with HI | HL
    · exact HK ((Hz v (mem_ball_zero_iff.2 HI) HM) ▸ mem_ball_self hr)
    ·
     have Ht:zp v∈zp '' sphere (0:Z) 1:=⟨v,mem_sphere_zero_iff_norm.2 HL,rfl⟩;exact (QZ Ht).2 (HM ▸ hx)
  ·
   push Not at Hz;obtain⟨v,hv,HM,HN⟩:=Hz;obtain⟨V₁,V₂,Hf,Hh,Hy,HH,Hp⟩:=t2_separation HN.symm
   refine Or.inr (mem_iUnion.2 ⟨V₁∩ball 0 1,mem_iUnion.2 ⟨Hf.inter isOpen_ball,
    mem_iUnion.2 ⟨inter_subset_right,mem_iUnion.2 ⟨V₂∩ball 0 1,
    mem_iUnion.2 ⟨Hh.inter isOpen_ball,mem_iUnion.2 ⟨inter_subset_right,
    mem_iUnion.2 ⟨Hp.mono inter_subset_left inter_subset_left,?_⟩⟩⟩⟩⟩⟩⟩)
   exact⟨⟨u,⟨Hy,hu⟩,rfl⟩,⟨v,⟨HH,hv⟩,HM⟩⟩
 have Ha:(0:Z)∈U_uniq:=by
  rcases Hn qV with h | h
  · exact h
  ·
   exfalso;simp only[U_multi,mem_iUnion,exists_prop]at h;obtain⟨V₁,_,Hg,V₂,_,Hi,He,⟨u₁,HC,Hv⟩,⟨u₂,HF,Hw⟩⟩:=h;have h1:u₁=0:=(Kb (ball_subset_closedBall (Hg HC))).1 Hv;have h2:u₂=0:=(Kb (ball_subset_closedBall (Hi HF))).1 Hw;exact disjoint_left.1 He HC (h1 ▸ h2 ▸ HF)
 have hint_uniq:qU⊆U_uniq:=by
  rcases isPreconnected_iff_subset_of_disjoint.1 Q3 U_uniq U_multi
    Hd Hc Hn (by rw[Ho,inter_empty]) with h1 | h2
  · exact h1
  · exact absurd (h2 qV) (fun h => eq_empty_iff_forall_notMem.1 Ho 0 ⟨Ha,h⟩)
 intro u₁ HA u₂ HD Hq
 have hx:zp u₁∈qU:=by rw[← Ka];exact⟨u₁,HA,rfl⟩
 have HU:=hint_uniq hx;simp only[U_uniq,mem_iUnion,exists_prop]at HU;obtain⟨V,_,_,Hj,⟨v₁,HO,HG⟩,HT⟩:=HU
 have HB:u₁∈V:=by
  by_contra h;exact HT ⟨u₁,⟨ball_subset_closedBall HA,h⟩,rfl⟩
 have HE:u₂∈V:=by
  by_contra h;exact HT ⟨u₂,⟨ball_subset_closedBall HD,h⟩,Hq.symm⟩
 exact Hj HB HE Hq
lemma Kd{θ:X} (Hf:0<θ) (Hg:θ<2*π/3):
  W (zp (QG θ)-qH 1)=R2 ∧
  R2<W (zp (QG θ)-qH 0) ∧
  R2<W (zp (QG θ)-qH 2):=by
 have Hc:=QY Hf.le Hg.le
 have h1:W (zp (QG θ)-qH 1)=R2:=
  QO Hf.le Hg.le
 have Hd:zp (QG θ)≠j5 0:=by
  intro h
  have h0:=QX ⟨le_rfl,by positivity [pi_pos]⟩ ⟨Hf.le,Hg.le⟩
   (by dsimp only;rw[QK,Qu.1,h])
  linarith
 have He:zp (QG θ)≠j5 2:=by
  intro h
  have h2:=QX ⟨by positivity [pi_pos],le_rfl⟩ ⟨Hf.le,Hg.le⟩
   (by dsimp only;rw[QL,Qu.2.2,h])
  linarith
 refine⟨h1,?_,?_⟩
 ·
  rcases lt_or_eq_of_le (Hc.1.2 0) with Hb | Ha
  · exact Hb
  · exact absurd (ke (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) Hc.1 Ha.symm h1) He
 ·
  rcases lt_or_eq_of_le (Hc.1.2 2) with Hb | Ha
  · exact Hb
  · exact absurd (ke (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide) Hc.1 h1 Ha.symm) Hd
lemma Ke:InjOn zp (sphere (0:Z) 1):=by
 let S₁:Set Z:=QG '' Ioo 0 (2*π/3);let S₂:Set Z:=(fun u => ω*u) '' S₁;let S₀:Set Z:=(fun u => ω^2*u) '' S₁
 have HJ:∀ u∈sphere (0:Z) 1,
   u=1∨u=ω∨u=ω^2∨u∈S₁∨u∈S₂∨u∈S₀:=by
  intro u hu;rw[mem_sphere_zero_iff_norm]at hu;let θ:X:=if 0<=Complex.arg u then Complex.arg u else Complex.arg u+2*π
  have HH:0<=θ:=by
   dsimp[θ];split_ifs with h
   · exact h
   · linarith[neg_pi_lt_arg u]
  have HI:θ<2*π:=by
   dsimp[θ];split_ifs with h
   · linarith[arg_le_pi u,pi_pos]
   · linarith
  have HA:u=QG θ:=by
   have Hj:=norm_mul_exp_arg_mul_I u;rw[hu]at Hj;simp only[ofReal_one,one_mul]at Hj;dsimp[θ,QG];split_ifs
   · exact Hj.symm
   ·
    rw[ofReal_add,add_mul,Complex.exp_add]
    have Hc:Complex.exp (((2*π:X):Z)*I)=1:=by push_cast;rw[exp_two_pi_mul_I]
    rw[Hc,mul_one];exact Hj.symm
  rw[HA]
  rcases eq_or_lt_of_le HH with Hb | Ha
  · rw[← Hb];exact Or.inl QK
  ·
   rcases lt_trichotomy θ (2*π/3) with h1 | h1 | h1
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨θ,⟨Ha,h1⟩,rfl⟩)))
   · rw[h1];exact Or.inr (Or.inl QL)
   ·
    rcases lt_trichotomy θ (4*π/3) with h2 | h2 | h2
    ·
     refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨QG (θ-2*π/3),
      ⟨θ-2*π/3,⟨by linarith,by linarith⟩,rfl⟩,?_⟩))))
     dsimp only;rw[← QL,← QM];ring_nf
    ·
     refine Or.inr (Or.inr (Or.inl ?_))
     rw[h2,show 4*π/3=2*π/3+2*π/3 by ring,
      QM,QL];ring
    ·
     refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨QG (θ-4*π/3),
      ⟨θ-4*π/3,⟨by linarith,by linarith⟩,rfl⟩,?_⟩))))
     dsimp only;rw[sq,mul_assoc,← QL,← QM,← QM];ring_nf
 have HN:W ω=1:=by rw[← Complex.sq_norm,qk];exact one_pow 2
 have Hh:∀ u∈S₁,
   W (zp u-qH 1)=R2 ∧
   R2<W (zp u-qH 0) ∧
   R2<W (zp u-qH 2):=by
  rintro _ ⟨θ,HG,rfl⟩;exact Kd HG.1 HG.2
 have Hi:∀ u∈S₂,
   W (zp u-qH 0)=R2 ∧
   R2<W (zp u-qH 1) ∧
   R2<W (zp u-qH 2):=by
  rintro _ ⟨u,hu,rfl⟩;dsimp only;have hm:=Hh u hu;rw[Qe];have hc:=QC
  have h0:W (ω*zp u-qH 0)=W (zp u-qH 1):=by rw[← hc.1,← mul_sub,normSq_mul,HN,one_mul]
  have h1:W (ω*zp u-qH 1)=W (zp u-qH 2):=by rw[← hc.2.2,← mul_sub,normSq_mul,HN,one_mul]
  have h2:W (ω*zp u-qH 2)=W (zp u-qH 0):=by rw[← hc.2.1,← mul_sub,normSq_mul,HN,one_mul]
  rw[h0,h1,h2];exact⟨hm.1,hm.2.2,hm.2.1⟩
 have Hg:∀ u∈S₀,
   W (zp u-qH 2)=R2 ∧
   R2<W (zp u-qH 0) ∧
   R2<W (zp u-qH 1):=by
  rintro _ ⟨u,hu,rfl⟩;dsimp only;have hm:=Hi (ω*u) ⟨u,hu,rfl⟩
  rw[show ω^2*u=ω*(ω*u) by ring,Qe]
  have hc:=QC
  have h0:W (ω*zp (ω*u)-qH 0)=W (zp (ω*u)-qH 1):=by rw[← hc.1,← mul_sub,normSq_mul,HN,one_mul]
  have h1:W (ω*zp (ω*u)-qH 1)=W (zp (ω*u)-qH 2):=by rw[← hc.2.2,← mul_sub,normSq_mul,HN,one_mul]
  have h2:W (ω*zp (ω*u)-qH 2)=W (zp (ω*u)-qH 0):=by rw[← hc.2.1,← mul_sub,normSq_mul,HN,one_mul]
  rw[h0,h1,h2];exact⟨hm.1,hm.2.1,hm.2.2⟩
 have He:InjOn zp S₁:=by
  rintro _ ⟨θ₁,HK,rfl⟩ _ ⟨θ₂,HL,rfl⟩ Hu
  have HG:=QX ⟨HK.1.le,HK.2.le⟩ ⟨HL.1.le,HL.2.le⟩ (by dsimp only;rw[Hu])
  rw[HG]
 have HM:ω≠0:=by intro h;have:=qk;rw[h,norm_zero]at this;exact one_ne_zero this.symm
 have Hf:InjOn zp S₂:=by
  rintro _ ⟨u₁,HB,rfl⟩ _ ⟨u₂,HC,rfl⟩ Hu
  dsimp only at Hu ⊢
  rw[Qe,Qe]at Hu;rw[He HB HC (mul_left_cancel₀ HM Hu)]
 have Hd:InjOn zp S₀:=by
  rintro _ ⟨u₁,HB,rfl⟩ _ ⟨u₂,HC,rfl⟩ Hu
  dsimp only at Hu ⊢
  rw[show ω^2*u₁=ω*(ω*u₁) by ring,show ω^2*u₂=ω*(ω*u₂) by ring,
   Qe,Qe,Qe,Qe]at Hu
  rw[He HB HC (mul_left_cancel₀ HM (mul_left_cancel₀ HM Hu))]
 let sideCode:Z->ℕ:=fun z =>
  (if W (z-qH 0)=R2 then 1 else 0) +
  (if W (z-qH 1)=R2 then 2 else 0) +
  (if W (z-qH 2)=R2 then 4 else 0)
 have Ht:∀ k:Fin 3,R2<W (j5 k-qH k):=by
  intro k;have h3:Y 3^2=3:=qc
  have Hv:(j4 k*T (qy k)).re = -1:=by
   fin_cases k
   · simp only[j4,qy,map_neg,map_one,mul_neg,mul_one,neg_re,one_re]
   · simp only[j4,ω,sq,qy,map_neg,map_mul,mul_neg,neg_re,mul_re,conj_re,conj_im,neg_mul,neg_neg,mul_im,neg_sub];nlinarith only[h3]
   · simp only[j4,ω,qy,map_neg,mul_neg,neg_re,mul_re,conj_re,conj_im,sub_neg_eq_add,neg_add_rev];nlinarith only[h3]
  rw[j9,Hv];dsimp[R2];nlinarith only[qn,qq]
 have Ho:sideCode (j5 0)=6:=by simp only[Fin.isValue,(Ht 0).ne',↓reduceIte,kb (i:=1) (k:=0) (by decide),zero_add,kb (i:=2) (k:=0) (by decide),Nat.reduceAdd,sideCode]
 have Hp:sideCode (j5 1)=5:=by simp only[Fin.isValue,kb (i:=0) (k:=1) (by decide),↓reduceIte,(Ht 1).ne',add_zero,kb (i:=2) (k:=1) (by decide),Nat.reduceAdd,sideCode]
 have Hq:sideCode (j5 2)=3:=by simp only[Fin.isValue,kb (i:=0) (k:=2) (by decide),↓reduceIte,kb (i:=1) (k:=2) (by decide),Nat.reduceAdd,(Ht 2).ne',add_zero,sideCode]
 have Hm:∀ u∈S₁,sideCode (zp u)=2:=fun u hu => by
  obtain⟨h1,h0,h2⟩:=Hh u hu;simp only[Fin.isValue,h0.ne',↓reduceIte,h1,zero_add,h2.ne',add_zero,sideCode]
 have Hn:∀ u∈S₂,sideCode (zp u)=1:=fun u hu => by
  obtain⟨h0,h1,h2⟩:=Hi u hu;simp only[Fin.isValue,h0,↓reduceIte,h1.ne',add_zero,h2.ne',sideCode]
 have Hl:∀ u∈S₀,sideCode (zp u)=4:=fun u hu => by
  obtain⟨h2,h0,h1⟩:=Hg u hu;simp only[Fin.isValue,h0.ne',↓reduceIte,h1.ne',add_zero,h2,zero_add,sideCode]
 have Hw:∀ u∈sphere (0:Z) 1,
   (u=1∧sideCode (zp u)=6) ∨
   (u=ω∧sideCode (zp u)=3) ∨
   (u=ω^2∧sideCode (zp u)=5) ∨
   (u∈S₁∧sideCode (zp u)=2) ∨
   (u∈S₂∧sideCode (zp u)=1) ∨
   (u∈S₀∧sideCode (zp u)=4):=fun u hu => by
  rcases HJ u hu with rfl | rfl | rfl | h1 | h2 | h0
  · exact Or.inl ⟨rfl,by rw[Qu.1,Ho]⟩
  · exact Or.inr (Or.inl ⟨rfl,by rw[Qu.2.2,Hq]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,by rw[Qu.2.1,Hp]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,Hm u h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2,Hn u h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0,Hl u h0⟩))))
 intro u hu v hv Hu;have Hk:sideCode (zp u)=sideCode (zp v):=congrArg sideCode Hu
 rcases Hw u hu with ⟨rfl,Hr⟩ | ⟨rfl,Hr⟩ | ⟨rfl,Hr⟩ | ⟨Hy,Hr⟩ | ⟨Hz,Hr⟩ | ⟨Hx,Hr⟩ <;>
 rcases Hw v hv with ⟨rfl,Hs⟩ | ⟨rfl,Hs⟩ | ⟨rfl,Hs⟩ | ⟨HE,Hs⟩ | ⟨HF,Hs⟩ | ⟨HD,Hs⟩
 all_goals first | rfl | exact He Hy HE Hu | exact Hf Hz HF Hu |
  exact Hd Hx HD Hu | (exfalso;linarith[Hk,Hr,Hs])
lemma Kf:BijOn zp (closedBall (0:Z) 1) T0:=by
 have Hc:MapsTo zp (closedBall (0:Z) 1) T0:=by
  intro u hu
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hu) with Hf | Hg
  ·
   have:zp u∈zp '' ball (0:Z) 1:=⟨u,mem_ball_zero_iff.2 Hf,rfl⟩;rw[Ka]at this;exact qW this
  · exact (QZ ⟨u,mem_sphere_zero_iff_norm.2 Hg,rfl⟩).1
 have Hb:InjOn zp (closedBall (0:Z) 1):=by
  intro u₁ Hh u₂ Hi Ha
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 Hh) with h1 | h1 <;>
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 Hi) with h2 | h2
  · exact Kc (mem_ball_zero_iff.2 h1) (mem_ball_zero_iff.2 h2) Ha
  ·
   exfalso
   have Hj:zp u₁∈qU:=by rw[← Ka];exact⟨u₁,mem_ball_zero_iff.2 h1,rfl⟩
   have Hl:zp u₂∈T0 \ qU:=QZ ⟨u₂,mem_sphere_zero_iff_norm.2 h2,rfl⟩;exact Hl.2 (Ha ▸ Hj)
  ·
   exfalso;have Hj:zp u₁∈T0 \ qU:=QZ ⟨u₁,mem_sphere_zero_iff_norm.2 h1,rfl⟩
   have Hl:zp u₂∈qU:=by rw[← Ka];exact⟨u₂,mem_ball_zero_iff.2 h2,rfl⟩
   exact Hj.2 (Ha.symm ▸ Hl)
  · exact Ke (mem_sphere_zero_iff_norm.2 h1) (mem_sphere_zero_iff_norm.2 h2) Ha
 have He:SurjOn zp (closedBall (0:Z) 1) T0:=by
  intro x hx
  by_cases Hm:x∈qU
  ·
   rw[← Ka]at Hm;obtain⟨u,hu,rfl⟩:=Hm;exact⟨u,ball_subset_closedBall hu,rfl⟩
  ·
   have Hd:¬ ∀ i:Fin 3,R2<W (x-qH i):=fun h => Hm ⟨hx.1,h⟩;push Not at Hd;obtain⟨i,hi⟩:=Hd;have Hn:W (x-qH i)=R2:=le_antisymm hi (hx.2 i)
   fin_cases i
   ·
    have Hj:ω^2*x∈T0:=by rw[sq,mul_assoc];exact QD.2 (QD.2 hx)
    have Hk:W (ω^2*x-qH 1)=R2:=by
     have hc:ω^2*qH 0=qH 1:=by rw[sq,mul_assoc,QC.2.1,QC.2.2]
     rw[← hc,← mul_sub,normSq_mul,← Complex.sq_norm,norm_pow,
      qk,one_pow,one_pow,one_mul]
     exact Hn
    obtain⟨θ,Ho,Hp⟩:=Q1 Hj Hk
    refine⟨ω*QG θ,?_,?_⟩
    · rw[mem_closedBall,dist_zero_right,norm_mul,qk,one_mul,QH]
    ·
     rw[Qe,Hp]
     calc ω*(ω^2*x)=ω^3*x:=by ring
       _=x:=by rw[qj,one_mul]
   ·
    obtain⟨θ,Ho,Hp⟩:=Q1 hx Hn;exact⟨QG θ,QI θ,Hp⟩
   ·
    have Hj:ω*x∈T0:=QD.2 hx
    have Hk:W (ω*x-qH 1)=R2:=by
     rw[← QC.2.2,← mul_sub,normSq_mul,← Complex.sq_norm,qk,one_pow,one_mul];exact Hn
    obtain⟨θ,Ho,Hp⟩:=Q1 Hj Hk
    refine⟨ω^2*QG θ,?_,?_⟩
    · rw[mem_closedBall,dist_zero_right,norm_mul,norm_pow,qk,one_pow,one_mul,QH]
    ·
     rw[show ω^2*QG θ=ω*(ω*QG θ) by ring,Qe,Qe,Hp]
     calc ω*(ω*(ω*x))=ω^3*x:=by ring
       _=x:=by rw[qj,one_mul]
 exact⟨Hc,Hb,He⟩
noncomputable def Kg:Z->Z:=Function.invFunOn zp (closedBall (0:Z) 1)
lemma Kh{x:Z} (hx:x∈T0):Kg x∈closedBall (0:Z) 1:=by
 have Ha:x∈zp '' closedBall (0:Z) 1:=Kf.surjOn hx;exact (Function.invFunOn_pos Ha).1
lemma Ki{x:Z} (hx:x∈T0):zp (Kg x)=x:=by
 have Ha:x∈zp '' closedBall (0:Z) 1:=Kf.surjOn hx;exact (Function.invFunOn_pos Ha).2
lemma Kj{u:Z} (hu:u∈closedBall (0:Z) 1):Kg (zp u)=u:=
 Kf.injOn (Kh (Kf.mapsTo hu)) hu
  (Ki (Kf.mapsTo hu))
lemma Kk{x:Z} (hx:x∈qU):Kg x∈ball (0:Z) 1:=by
 rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 (Kh (qW hx))) with h | h
 · exact mem_ball_zero_iff.2 h
 ·
  exfalso
  have hs:x∈zp '' sphere (0:Z) 1:=
   ⟨Kg x,mem_sphere_zero_iff_norm.2 h,Ki (qW hx)⟩
  exact (QZ hs).2 hx
lemma Kl:ContinuousOn Kg T0:=by
 rw[continuousOn_iff_isClosed];intro t ht;let K:=t∩closedBall (0:Z) 1;have Ha:IsCompact K:=(isCompact_closedBall (0:Z) 1).inter_left ht
 have Hb:IsClosed (zp '' K):=
  (Ha.image_of_continuousOn (Qm.mono inter_subset_right)).isClosed
 refine⟨zp '' K,Hb,?_⟩
 ext x;simp only[mem_inter_iff,mem_preimage];constructor
 ·
  rintro ⟨Hf,He⟩;exact⟨⟨Kg x,⟨Hf,Kh He⟩,Ki He⟩,He⟩
 ·
  rintro ⟨⟨u,⟨Hd,Hc⟩,rfl⟩,He⟩
  exact⟨by rwa [Kj Hc],He⟩
lemma Km:DifferentiableOn Z Kg qU:=by
 intro x hx;have hu:Kg x∈ball (0:Z) 1:=Kk hx;have ha:AnalyticAt Z zp (Kg x):=Q8 (Kg x) hu
 have He:deriv zp (Kg x)≠0:=
  Qq (Or.inl hu) (z3 (ball_subset_closedBall hu))
 have Hb:=ha.hasStrictDerivAt.eventually_left_inverse He
 have Hc:∀ᶠ y in 𝓝 x,Kg y=ha.hasStrictDerivAt.localInverse zp (deriv zp (Kg x)) (Kg x) He y:=by
  have Ha:ContinuousAt Kg x:=
   Kl.continuousAt (mem_of_superset (Q5.mem_nhds hx) qW)
  have Hf:∀ᶠ y in 𝓝 x,Kg y∈{ u | ha.hasStrictDerivAt.localInverse zp (deriv zp (Kg x)) (Kg x) He (zp u)=u }:=
   Ha.eventually Hb
  filter_upwards[Q5.mem_nhds hx,Hf] with y hy Hg
  calc Kg y=ha.hasStrictDerivAt.localInverse zp (deriv zp (Kg x)) (Kg x) He (zp (Kg y)):=Hg.symm
    _=ha.hasStrictDerivAt.localInverse zp (deriv zp (Kg x)) (Kg x) He y:=by rw[Ki (qW hy)]
 have Hd:=(ha.hasStrictDerivAt.to_localInverse He).hasDerivAt;rw[Ki (qW hx)]at Hd;exact (Hd.congr_of_eventuallyEq Hc).differentiableAt.differentiableWithinAt
noncomputable def Kn:Z->Z:=zr ∘ Kg
lemma Ko:ContinuousOn Kn T0:=
 Qo.comp Kl fun _ hx => Kh hx
lemma Kp:DifferentiableOn Z Kn qU:=by
 intro x hx;have hu:Kg x∈ball (0:Z) 1:=Kk hx
 have dg:DifferentiableAt Z zr (Kg x):=by
  have dg0:=(z5 (Kg x) (Or.inl hu)).const_mul (zc:Z);exact dg0.differentiableAt
 exact (dg.comp x ((Km x hx).differentiableAt
  (Q5.mem_nhds hx))).differentiableWithinAt
lemma Kq:deriv Kn 0=1:=by
 have Hl:Kg 0=0:=by
  calc Kg 0=Kg (zp 0):=by rw[Qr]
    _=0:=Kj (mem_closedBall_self zero_le_one)
 have Hg:HasDerivAt Kg (zc:Z)⁻¹ 0:=by
  have Hc:HasDerivAt zp (zc:Z) 0:=by
   have ha:=Q8 0 (mem_ball_self one_pos);rw[← Qs];exact ha.hasStrictDerivAt.hasDerivAt
  have He:=(Km 0 qV).differentiableAt
   (Q5.mem_nhds qV) |>.hasDerivAt
  have Hf:HasDerivAt Kg (deriv Kg 0) (zp 0):=by rwa [Qr]
  have Hb:HasDerivAt (Kg ∘ zp) (deriv Kg 0*(zc:Z)) 0:=
   Hf.comp 0 Hc
  have Hh:∀ᶠ u in 𝓝 (0:Z),(Kg ∘ zp) u=u:=by
   filter_upwards[isOpen_ball.mem_nhds (mem_ball_self one_pos)] with u hu
   exact Kj (ball_subset_closedBall hu)
  have Hi:=(hasDerivAt_id (0:Z)).congr_of_eventuallyEq Hh;have Hk:=Hi.unique Hb;have Ha:(zc:Z)≠0:=ofReal_ne_zero.2 ze.ne';have Hj:deriv Kg 0=(zc:Z)⁻¹:=eq_inv_of_mul_eq_one_left Hk.symm;rwa [← Hj]
 have dg0:HasDerivAt zr (zc:Z) 0:=by
  change HasDerivAt (fun y => (zc:Z)*zq y) (zc:Z) 0;have Hd:=(z5 0 (Or.inl (mem_ball_self one_pos))).const_mul (zc:Z);simpa[one_cpow] using Hd
 rw[← Hl]at dg0
 have df0:HasDerivAt Kn ((zc:Z)*(zc:Z)⁻¹) 0:=by dsimp[Kn];exact dg0.comp 0 Hg
 have Ha:(zc:Z)≠0:=ofReal_ne_zero.2 ze.ne';rw[df0.deriv,mul_inv_cancel₀ Ha]
lemma Kr{x:Z} (hx:x∈T0):Kn (ω*x)=ω*Kn x:=by
 have hu:Kg x∈closedBall (0:Z) 1:=Kh hx
 have Hc:ω*Kg x∈closedBall (0:Z) 1:=by
  rw[mem_closedBall,dist_zero_right,norm_mul,qk,one_mul];exact mem_closedBall_zero_iff.1 hu
 have Hb:Kg (ω*x)=ω*Kg x:=by
  have Ha:zp (ω*Kg x)=ω*x:=by rw[Qe,Ki hx]
  rw[← Ha,Kj Hc]
 dsimp[Kn];rw[Hb,Qg]
lemma Ks{x:Z} (hx:x∈T0) (Hy:W (x-qH 1)=R2)
  (Hx:R2<W (x-qH 0)) (Hz:R2<W (x-qH 2)):
  ∃ G:Z->Z,AnalyticAt Z G x ∧
   (∀ᶠ y in 𝓝 x,y∈T0->Kn y=G y) ∧
   (∀ᶠ y in 𝓝 x,y∈ball (0:Z) 1->qL 1 y∈T0 ->
    (zd:Z)*qX 1 (Kn (qL 1 y)/(zd:Z))=G y):=by
 obtain⟨θ,HP,HS⟩:=Q1 hx Hy
 have HQ:0<θ:=by
  rcases eq_or_lt_of_le HP.1 with rfl | h
  ·
   exfalso;rw[QK,Qu.1]at HS
   have Hs:=kb (i:=2) (k:=0) (by decide)
   rw[HS]at Hs;linarith[Hz]
  · exact h
 have HR:θ<2*π/3:=by
  rcases eq_or_lt_of_le HP.2 with rfl | h
  ·
   exfalso;rw[QL,Qu.2.2]at HS
   have Hs:=kb (i:=0) (k:=2) (by decide)
   rw[HS]at Hs;linarith[Hx]
  · exact h
 let u:=QG θ;have Hv:zp u=x:=HS;have Hu:u∈closedBall (0:Z) 1:=QI θ
 have Hw:Kg x=u:=by rw[← Hv,Kj Hu]
 have Ht:u∈zy:=QN HQ HR;have HG:zo u≠0:=z3 Hu;have ha:AnalyticAt Z zp u:=Q7 (Or.inr Ht) HG;have Hn:deriv zp u≠0:=Qq (Or.inr Ht) HG;let ψ:=ha.hasStrictDerivAt.localInverse zp (deriv zp u) u Hn
 have HV:AnalyticAt Z ψ x:=by rw[← Hv];exact ha.analyticAt_localInverse Hn
 have HW:ψ x=u:=by rw[← Hv];exact HasStrictFDerivAt.localInverse_apply_image ..
 have Hg:AnalyticAt Z zr u:=by
  have He:∀ᶠ v in 𝓝 u,DifferentiableAt Z zr v:=by
   filter_upwards[zA.mem_nhds Ht] with v hv
   exact ((z5 v (Or.inr hv)).const_mul (zc:Z)).differentiableAt
  obtain⟨r,hr,Hb⟩:=Metric.eventually_nhds_iff.1 He;exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).2
   (fun v hv => (Hb hv).differentiableWithinAt) u (mem_ball_self hr)
 let G:Z->Z:=zr ∘ ψ
 have Ha:AnalyticAt Z G x:=AnalyticAt.comp (by rwa [HW]) HV
 refine⟨G,Ha,?_,?_⟩
 ·
  have Hj:=ha.hasStrictDerivAt.eventually_left_inverse Hn;have Hd:ContinuousWithinAt Kg T0 x:=Kl x hx
  have Ho:∀ᶠ y in 𝓝[T0] x,ψ (zp (Kg y))=Kg y:=
   Hd.eventually (by rw[Hw];exact Hj)
  rw[eventually_nhdsWithin_iff]at Ho
  filter_upwards[Ho] with y hy HH
  have HX:ψ y=Kg y:=by nth_rw 1 [← Ki HH];exact hy HH
  dsimp[Kn,G];rw[HX]
 ·
  have Hj:=ha.hasStrictDerivAt.eventually_left_inverse Hn;have Hr:=ha.hasStrictDerivAt.eventually_right_inverse Hn;rw[Hv]at Hr;have HU:ContinuousAt ψ x:=HV.continuousAt
  have HT:∀ᶠ y in 𝓝 x,ψ y∈zy:=HU.eventually (by rw[HW];exact zA.mem_nhds Ht)
  have Hh:ContinuousAt (fun v:Z => 1/T v) u:=
   continuousAt_const.div continuous_conj.continuousAt (by
    intro h0;have:=QH θ;rw[← norm_conj,h0,norm_zero]at this;exact one_ne_zero this.symm)
  have Hi:1/T u=u:=QJ θ
  have HE:∀ᶠ v in 𝓝 u,zo v≠0:=by
   have:ContinuousAt zo u:=(Q6 u (Or.inr Ht)).continuousWithinAt.continuousAt
    ((isOpen_ball.union zA).mem_nhds (Or.inr Ht))
   exact this.eventually_ne HG
  have HF:∀ᶠ y in 𝓝 x,zo (ψ y)≠0:=HU.eventually (by rwa [HW])
  have HD:∀ᶠ y in 𝓝 x,zo (1/T (ψ y))≠0:=by
   have hc:ContinuousAt (fun y => 1/T (ψ y)) x:=
    (by rw[HW];exact Hh:ContinuousAt (fun v:Z => 1/T v) (ψ x)).comp HU
   exact hc.eventually (by dsimp only;rw[HW,Hi];exact HE)
  have Hk:∀ᶠ y in 𝓝 x,ψ (zp (1/T (ψ y)))=1/T (ψ y):=by
   have hc:ContinuousAt (fun y => 1/T (ψ y)) x:=
    (by rw[HW];exact Hh:ContinuousAt (fun v:Z => 1/T v) (ψ x)).comp HU
   exact hc.eventually (by dsimp only;rw[HW,Hi];exact Hj)
  have Hq:ContinuousWithinAt (fun y => Kg (qL 1 y)) (qL 1 ⁻¹' T0) x:=by
   have Hp:ContinuousAt (qL 1) x:=
    (kB 1).continuousAt (isOpen_ball.mem_nhds hx.1)
   have HA:qL 1 x=x:=(kc hx.1).2 Hy
   refine ContinuousWithinAt.comp (f:=qL 1) (g:=Kg) (s:=qL 1 ⁻¹' T0) (t:=T0)
    (by rw[HA];exact Kl x hx) Hp.continuousWithinAt (fun _ hy => hy)
  have Hl:∀ᶠ y in 𝓝[qL 1 ⁻¹' T0] x,ψ (zp (Kg (qL 1 y)))=Kg (qL 1 y):=by
   have HA:qL 1 x=x:=(kc hx.1).2 Hy
   have Hm:Tendsto (fun y => Kg (qL 1 y)) (𝓝[qL 1 ⁻¹' T0] x) (𝓝 u):=by
    change Tendsto (fun y => Kg (qL 1 y)) (𝓝[qL 1 ⁻¹' T0] x) (𝓝 (Kg (qL 1 x))) at Hq;rw[HA,Hw]at Hq;exact Hq
   exact Hm.eventually Hj
  rw[eventually_nhdsWithin_iff]at Hl
  filter_upwards[Hr,HT,HF,HD,Hk,Hl] with
   y HM HI HB HC HJ HK _hy_ball HL
  have HO:zp (1/T (ψ y))=qL 1 y:=by rw[Qy HI HB HC,HM]
  have HN:Kg (qL 1 y)=1/T (ψ y):=by
   calc Kg (qL 1 y)=ψ (zp (Kg (qL 1 y))):=(HK HL).symm
     _=ψ (qL 1 y):=by rw[Ki HL]
     _=ψ (zp (1/T (ψ y))):=by rw[HO]
     _=1/T (ψ y):=HJ
  have Hf:Kn (qL 1 y)=(zd:Z)*qX 1 (G y/(zd:Z)):=by
   dsimp[Kn,G];rw[HN,Qz HI]
  have Hc:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
  rw[Hf,show (zd:Z)*qX 1 (G y/(zd:Z))/(zd:Z)=qX 1 (G y/(zd:Z)) by
   field_simp[Hc],q0]
  field_simp[Hc]
lemma Kt(i:Fin 3) {x:Z} (hx:x∈T0) (Hs:W (x-qH i)=R2)
  (Hr:∀ j≠i,R2<W (x-qH j)):
  ∃ G:Z->Z,AnalyticAt Z G x ∧
   (∀ᶠ y in 𝓝 x,y∈T0->Kn y=G y) ∧
   (∀ᶠ y in 𝓝 x,y∈ball (0:Z) 1->qL i y∈T0 ->
    (zd:Z)*qX i (Kn (qL i y)/(zd:Z))=G y):=by
 have HB:W ω=1:=by rw[← Complex.sq_norm,qk];exact one_pow 2
 have HA:ω≠0:=by intro h;have:=qk;rw[h,norm_zero]at this;exact one_ne_zero this.symm
 have Hi:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
 fin_cases i <;> dsimp
 ·
  have Hq:ω^2*x∈T0:=by rw[sq,mul_assoc];exact QD.2 (QD.2 hx)
  have Hf:ω^2*qH 0=qH 1:=by rw[sq,mul_assoc,QC.2.1,QC.2.2]
  have Hg:ω^2*qH 1=qH 2:=by rw[sq,mul_assoc,QC.1,QC.2.1]
  have Hh:ω^2*qH 2=qH 0:=by rw[sq,mul_assoc,QC.2.2,QC.1]
  have Ho:W (ω^2*x-qH 1)=R2:=by rw[← Hf,← mul_sub,normSq_mul,← Complex.sq_norm,norm_pow,qk,one_pow,one_pow,one_mul];exact Hs
  have Hn:R2<W (ω^2*x-qH 0):=by
   rw[← Hh,← mul_sub,normSq_mul,← Complex.sq_norm,norm_pow,qk,one_pow,one_pow,one_mul]
   exact Hr 2 (by decide)
  have Hp:R2<W (ω^2*x-qH 2):=by
   rw[← Hg,← mul_sub,normSq_mul,← Complex.sq_norm,norm_pow,qk,one_pow,one_pow,one_mul]
   exact Hr 1 (by decide)
  obtain⟨G1,He,Hc,Hd⟩:=Ks Hq Ho Hn Hp
  refine⟨fun y => ω*G1 (ω^2*y),?_,?_,?_⟩
  · exact analyticAt_const.mul (He.comp ((analyticAt_const.mul analyticAt_id)))
  ·
   have hc:ContinuousAt (fun y:Z => ω^2*y) x:=continuousAt_const.mul continuousAt_id
   filter_upwards[hc.eventually Hc] with y hy Hv
   have Ht:ω^2*y∈T0:=by rw[sq,mul_assoc];exact QD.2 (QD.2 Hv)
   have Hj:Kn (ω^2*y)=ω^2*Kn y:=by rw[sq,mul_assoc,Kr (QD.2 Hv),Kr Hv];ring
   rw[← hy Ht,Hj]
   calc Kn y=ω^3*Kn y:=by rw[qj,one_mul]
     _=ω*(ω^2*Kn y):=by ring
  ·
   have hc:ContinuousAt (fun y:Z => ω^2*y) x:=continuousAt_const.mul continuousAt_id
   filter_upwards[hc.eventually Hd] with y hy Hw Hy
   have Hu:ω^2*y∈ball (0:Z) 1:=by rw[mem_ball_zero_iff,norm_mul,norm_pow,qk,one_pow,one_mul];exact mem_ball_zero_iff.1 Hw
   have Hm:qL 1 (ω^2*y)=ω^2*qL 0 y:=by
    have Hk:qL 0 (ω*(ω^2*y))=ω*qL 1 (ω^2*y):=(QA _).1
    have Ha:ω*(ω^2*y)=y:=by calc ω*(ω^2*y)=ω^3*y:=by ring
      _=y:=by rw[qj,one_mul]
    rw[Ha]at Hk
    calc qL 1 (ω^2*y)=ω^2*(ω*qL 1 (ω^2*y)):=by
          calc qL 1 (ω^2*y)=ω^3*qL 1 (ω^2*y):=by rw[qj,one_mul]
            _=_:=by ring
      _=ω^2*qL 0 y:=by rw[Hk]
   have Hx:qL 1 (ω^2*y)∈T0:=by rw[Hm,sq,mul_assoc];exact QD.2 (QD.2 Hy)
   have Hb:=hy Hu Hx
   have Hj:Kn (qL 1 (ω^2*y))=ω^2*Kn (qL 0 y):=by rw[Hm,sq,mul_assoc,Kr (QD.2 Hy),Kr Hy];ring
   have Hz:qX 0 (Kn (qL 0 y)/(zd:Z)) =
     ω*qX 1 (ω^2*(Kn (qL 0 y)/(zd:Z))):=by
    have h1:=(QB (ω^2*(Kn (qL 0 y)/(zd:Z)))).1
    have h3:ω*(ω^2*(Kn (qL 0 y)/(zd:Z)))=Kn (qL 0 y)/(zd:Z):=by
     calc _=ω^3*(Kn (qL 0 y)/(zd:Z)):=by ring
       _=_:=by rw[qj,one_mul]
    rwa [h3]at h1
   change (zd:Z)*qX 0 (Kn (qL 0 y)/(zd:Z))=ω*G1 (ω^2*y)
   rw[Hz,show ω^2*(Kn (qL 0 y)/(zd:Z))=Kn (qL 1 (ω^2*y))/(zd:Z) by
    rw[Hj];ring]
   rw[show (zd:Z)*(ω*qX 1 (Kn (qL 1 (ω^2*y))/(zd:Z))) =
     ω*((zd:Z)*qX 1 (Kn (qL 1 (ω^2*y))/(zd:Z))) by ring,Hb]
 · exact Ks hx Hs (Hr 0 (by decide)) (Hr 2 (by decide))
 ·
  have Hq:ω*x∈T0:=QD.2 hx
  have Ho:W (ω*x-qH 1)=R2:=by rw[← QC.2.2,← mul_sub,normSq_mul,HB,one_mul];exact Hs
  have Hn:R2<W (ω*x-qH 0):=by rw[← QC.1,← mul_sub,normSq_mul,HB,one_mul];exact Hr 1 (by decide)
  have Hp:R2<W (ω*x-qH 2):=by rw[← QC.2.1,← mul_sub,normSq_mul,HB,one_mul];exact Hr 0 (by decide)
  obtain⟨G1,He,Hc,Hd⟩:=Ks Hq Ho Hn Hp
  refine⟨fun y => ω^2*G1 (ω*y),?_,?_,?_⟩
  · exact analyticAt_const.mul (He.comp ((analyticAt_const.mul analyticAt_id)))
  ·
   have hc:ContinuousAt (fun y:Z => ω*y) x:=continuousAt_const.mul continuousAt_id
   filter_upwards[hc.eventually Hc] with y hy Hv
   have Ht:ω*y∈T0:=QD.2 Hv;rw[← hy Ht,Kr Hv]
   calc Kn y=ω^3*Kn y:=by rw[qj,one_mul]
     _=ω^2*(ω*Kn y):=by ring
  ·
   have hc:ContinuousAt (fun y:Z => ω*y) x:=continuousAt_const.mul continuousAt_id
   filter_upwards[hc.eventually Hd] with y hy Hw Hy
   have Hu:ω*y∈ball (0:Z) 1:=by rw[mem_ball_zero_iff,norm_mul,qk,one_mul];exact mem_ball_zero_iff.1 Hw
   have Hm:qL 1 (ω*y)=ω*qL 2 y:=by
    have Hl:qL 2 (ω^2*(ω*y))=ω^2*qL 1 (ω*y):=(QA _).2
    have Ha:ω^2*(ω*y)=y:=by calc _=ω^3*y:=by ring
      _=y:=by rw[qj,one_mul]
    rw[Ha]at Hl
    calc qL 1 (ω*y)=ω*(ω^2*qL 1 (ω*y)):=by
          calc qL 1 (ω*y)=ω^3*qL 1 (ω*y):=by rw[qj,one_mul]
            _=_:=by ring
      _=ω*qL 2 y:=by rw[Hl]
   have Hx:qL 1 (ω*y)∈T0:=by rw[Hm];exact QD.2 Hy
   have Hb:=hy Hu Hx
   have Hj:Kn (qL 1 (ω*y))=ω*Kn (qL 2 y):=by rw[Hm,Kr Hy]
   have Hz:qX 2 (Kn (qL 2 y)/(zd:Z)) =
     ω^2*qX 1 (ω*(Kn (qL 2 y)/(zd:Z))):=by
    have h2:=(QB (ω*(Kn (qL 2 y)/(zd:Z)))).2
    have h3:ω^2*(ω*(Kn (qL 2 y)/(zd:Z)))=Kn (qL 2 y)/(zd:Z):=by
     calc _=ω^3*(Kn (qL 2 y)/(zd:Z)):=by ring
       _=_:=by rw[qj,one_mul]
    rwa [h3]at h2
   change (zd:Z)*qX 2 (Kn (qL 2 y)/(zd:Z))=ω^2*G1 (ω*y)
   rw[Hz,show ω*(Kn (qL 2 y)/(zd:Z))=Kn (qL 1 (ω*y))/(zd:Z) by
    rw[Hj];ring]
   rw[show (zd:Z)*(ω^2*qX 1 (Kn (qL 1 (ω*y))/(zd:Z))) =
     ω^2*((zd:Z)*qX 1 (Kn (qL 1 (ω*y))/(zd:Z))) by ring,Hb]
lemma Ku{u:Z} (hu:u∈closedBall (0:Z) 1):‖zr u‖<=zd:=by
 have Hf:‖u‖<=1:=mem_closedBall_zero_iff.1 hu
 have Hg:‖u^3‖<=1:=by rw[norm_pow];exact pow_le_one₀ (norm_nonneg u) Hf
 have Hc:zq 1=(xE (1/3) (2/3) (4/3) 1).re:=by
  have hE:=xM (a:=1/3) (b:=2/3) (c:=4/3)
   k4 xx xy xz
  dsimp[zq];rw[one_pow,one_mul,hE,ofReal_re]
 have Hb:zd=zc*(xE (1/3) (2/3) (4/3) 1).re:=by
  have h1:(zr 1).re=(zd:Z).re:=congr_arg Complex.re z7;dsimp[zr]at h1;simp only[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]at h1
  have Hd:(zq 1).re=(xE (1/3) (2/3) (4/3) 1).re:=by
   have:=congr_arg Complex.re Hc;simpa using this
  rw[Hd]at h1;exact h1.symm
 have Ha:‖xE (1/3) (2/3) (4/3) (u^3)‖ <=
   (xE (1/3) (2/3) (4/3) 1).re:=
  Qw xA k4 xy Hg
 have He:‖zr u‖<=zd:=by
  dsimp[zr,zq];rw[norm_mul,norm_mul,Complex.norm_of_nonneg ze.le,Hb]
  refine mul_le_mul_of_nonneg_left ?_ ze.le
  calc ‖u‖*‖xE (1/3) (2/3) (4/3) (u^3)‖
      <= 1*(xE (1/3) (2/3) (4/3) 1).re:=
        mul_le_mul Hf Ha (norm_nonneg _) zero_le_one
    _=_:=one_mul _
 exact He
end
end BlochAG
namespace BlochAG
noncomputable section
lemma KB(k:Fin 3):Kn (j5 k)/(zd:Z)=j4 k:=by
 have Ha:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne';dsimp[Kn]
 fin_cases k <;> dsimp
 · rw[← Qu.1,Kj (by simp only[mem_closedBall,dist_zero_right,norm_one,Std.le_refl]),z7,div_self Ha];rfl
 ·
  rw[← Qu.2.1,Kj (by rw[mem_closedBall,dist_zero_right,norm_pow,qk,one_pow]),
   show ω^2=ω*(ω*1) by ring,Qg,Qg,z7]
  simp only[j4];field_simp[Ha]
 ·
  rw[← Qu.2.2,Kj (by rw[mem_closedBall,dist_zero_right,qk]),
   show ω=ω*1 by ring,Qg,z7]
  simp only[j4];field_simp[Ha]
lemma KC(i:Fin 3) {x:Z} (hx:x∈T0) (Hl:W (x-qH i)=R2):
  qX i (Kn x/(zd:Z))=Kn x/(zd:Z):=by
 have Hd:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
 have Hi:∀ y∈T0,W (y-qH 1)=R2 ->
   qX 1 (Kn y/(zd:Z))=Kn y/(zd:Z):=by
  intro y hy Hm;obtain⟨θ,Ho,Hp⟩:=Q1 hy Hm
  rcases eq_or_lt_of_le Ho.1 with rfl | Ha
  ·
   rw[QK,Qu.1]at Hp;rw[← Hp,KB 0]
   exact j8 1 0 (by decide)
  ·
   rcases eq_or_lt_of_le Ho.2 with rfl | Hb
   ·
    rw[QL,Qu.2.2]at Hp;rw[← Hp,KB 2]
    exact j8 1 2 (by decide)
   ·
    have Hj:QG θ∈zy:=QN Ha Hb
    have Hn:Kg y=QG θ:=by rw[← Hp,Kj (QI θ)]
    have Hg:Kn y=zr (QG θ):=by dsimp[Kn];rw[Hn]
    have hg:=Qz Hj;rw[QJ]at hg;have Hf:=congr_arg (fun z:Z => z/(zd:Z)) hg;rw[mul_div_cancel_left₀ _ Hd]at Hf;rw[Hg];exact Hf.symm
 have Hr:W ω=1:=by rw[← Complex.sq_norm,qk];exact one_pow 2
 fin_cases i <;> dsimp
 ·
  have Hk:ω^2*x∈T0:=by rw[sq,mul_assoc];exact QD.2 (QD.2 hx)
  have Hc:ω^2*qH 0=qH 1:=by rw[sq,mul_assoc,QC.2.1,QC.2.2]
  have Hh:W (ω^2*x-qH 1)=R2:=by rw[← Hc,← mul_sub,normSq_mul,← Complex.sq_norm,norm_pow,qk,one_pow,one_pow,one_mul];exact Hl
  have h1:=Hi (ω^2*x) Hk Hh
  have He:Kn (ω^2*x)=ω^2*Kn x:=by rw[sq,mul_assoc,Kr (QD.2 hx),Kr hx];ring
  rw[He,mul_div_assoc]at h1;have Hq:=(QB (ω^2*(Kn x/(zd:Z)))).1
  have h3:ω*(ω^2*(Kn x/(zd:Z)))=Kn x/(zd:Z):=by
   calc _=ω^3*(Kn x/(zd:Z)):=by ring
     _=_:=by rw[qj,one_mul]
  rw[h3]at Hq;rw[Hq,h1];exact h3
 · exact Hi x hx Hl
 ·
  have Hk:ω*x∈T0:=QD.2 hx
  have Hh:W (ω*x-qH 1)=R2:=by rw[← QC.2.2,← mul_sub,normSq_mul,Hr,one_mul];exact Hl
  have h1:=Hi (ω*x) Hk Hh;have He:Kn (ω*x)=ω*Kn x:=Kr hx;rw[He,mul_div_assoc]at h1;have Hq:=(QB (ω*(Kn x/(zd:Z)))).2
  have h3:ω^2*(ω*(Kn x/(zd:Z)))=Kn x/(zd:Z):=by
   calc _=ω^3*(Kn x/(zd:Z)):=by ring
     _=_:=by rw[qj,one_mul]
  rw[h3]at Hq;rw[Hq,h1];exact h3
noncomputable def KD (z:Z):List (Fin 3):=
 @dite _ (z∈ball (0:Z) 1) (Classical.propDecidable _)
  (fun hz => Classical.choose (j2 z hz)) (fun _ => [])
lemma KE{z:Z} (hz:z∈ball (0:Z) 1):jr (KD z) z∈T0:=by
 dsimp[KD];rw[dif_pos hz];exact Classical.choose_spec (j2 z hz)
noncomputable def KF (z:Z):Z:=
 (zd:Z)*js (KD z).reverse (Kn (jr (KD z) z)/(zd:Z))
lemma KG{i j k:Fin 3} (Ha:i≠k) (Hb:j≠k):
  ∀ w₀:List (Fin 3),(∀ a∈w₀,a=i∨a=j)->js w₀ (j4 k)=j4 k:=by
 intro w₀ Hc
 induction w₀ with
 | nil => rfl
 | cons a w ih =>
  simp only[js];rw[ih (fun b hb => Hc b (List.mem_cons_of_mem a hb))]
  rcases Hc a List.mem_cons_self with ha | ha <;> rw[ha]
  · exact j8 i k Ha
  · exact j8 j k Hb
lemma KH{w:List (Fin 3)} {z:Z} (hz:z∈ball (0:Z) 1) (hw:jr w z∈T0):
  KF z=(zd:Z)*js w.reverse (Kn (jr w z)/(zd:Z)):=by
 dsimp[KF];congr 1;have Hk:=KE hz;obtain⟨Hl,w₀,_,_,Ha,Hb⟩:=k1 hz Hk hw;let x:=jr w z
 have Hd:js w₀ (Kn x/(zd:Z))=Kn x/(zd:Z):=by
  rcases Hb with rfl | ⟨i,rfl,Hi⟩ | ⟨i,j,k,_,Hf,Hg,Hm,Hh⟩
  · rfl
  · exact KC i hw Hi
  ·
   change jr w z=j5 k at Hm
   have He:Kn x/(zd:Z)=j4 k:=by dsimp[x];rw[Hm];exact KB k
   rw[He];exact KG Hf Hg w₀ Hh
 have Hj:=Ha (Kn x/(zd:Z));rw[Hd,ju]at Hj;have Hc:=congr_arg (js (KD z).reverse) Hj;rw[jx]at Hc;rw[Hl];exact Hc.symm
lemma KI(w:List (Fin 3)):Continuous (js w):=by
 induction w with
 | nil => exact continuous_id
 | cons a w ih =>
  have Ha:Continuous (qX a):=by
   fin_cases a <;> dsimp[qX]
   · exact continuous_const.sub continuous_conj
   · exact continuous_const.sub (continuous_const.mul continuous_conj)
   · exact continuous_const.sub (continuous_const.mul continuous_conj)
  exact Ha.comp ih
lemma KJ:ContinuousOn KF (ball (0:Z) 1):=by
 rw[continuousOn_iff_continuous_domRestrict];rw[continuous_iff_continuousAt];intro ⟨z,hz⟩
 have He:∃ r:X,0<=r∧r<1∧closedBall (0:Z) r∈𝓝 z:=by
  let r:X:=(‖z‖+1)/2
  have Hk:0<=r:=by dsimp[r];positivity
  have Ht:‖z‖<1:=by rwa [mem_ball_zero_iff]at hz
  have Hl:r<1:=by dsimp[r];linarith
  have Hu:‖z‖<r:=by dsimp[r];linarith
  have Hi:closedBall (0:Z) r∈𝓝 z:=by
   refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 Hu)) ball_subset_closedBall
  exact⟨r,Hk,Hl,Hi⟩
 obtain⟨r,Hk,Hl,Hi⟩:=He;obtain⟨F,hF⟩:=j3 Hk Hl;let P:List (Fin 3)->Set Z:=fun w => closedBall (0:Z) r∩jr w '' T0
 have Hb:∀ w:List (Fin 3),IsClosed (P w):=fun w => by
  refine isClosed_closedBall.inter ?_
  exact (kA.image_of_continuousOn
   ((kC w).mono fun _ hx => hx.1)).isClosed
 have Hc:∀ w:List (Fin 3),ContinuousOn KF (P w):=fun w => by
  have Hh:EqOn KF (fun u => (zd:Z)*js w (Kn (jr w.reverse u)/(zd:Z))) (P w):=by
   intro u hu
   have Ho:u∈ball (0:Z) 1:=by rw[mem_ball_zero_iff];exact (mem_closedBall_zero_iff.1 hu.1).trans_lt Hl
   obtain⟨x,Hs,rfl⟩:=hu.2;have Hp:jr w.reverse (jr w x)=x:=jw w Hs.1
   rw[KH Ho (by rw[Hp];exact Hs),List.reverse_reverse]
  refine ContinuousOn.congr ?_ Hh
  have Hm:P w⊆ball (0:Z) 1:=fun u hu => by
   rw[mem_ball_zero_iff];exact (mem_closedBall_zero_iff.1 hu.1).trans_lt Hl
  refine continuousOn_const.mul ((KI w).continuousOn.comp ?_ fun _ _ => mem_univ _)
  refine (Ko.comp ((kC w.reverse).mono Hm) ?_).div_const _
  rintro u hu;obtain⟨x,Hs,rfl⟩:=hu.2;rw[jw w Hs.1];exact Hs
 have Hd:ContinuousOn KF (⋃ w∈F,P w):=by
  clear hF
  induction F using Finset.induction_on with
  | empty => simp only[Finset.notMem_empty,iUnion_of_empty,iUnion_empty,continuousOn_empty]
  | @insert w F' _ ih =>
   rw[Finset.set_biUnion_insert];exact (Hc w).union_of_isClosed ih (Hb w)
    (isClosed_biUnion_finset fun w' _ => Hb w')
 have Hg:closedBall (0:Z) r⊆⋃ w∈F,P w:=by
  intro u hu
  have Ho:u∈ball (0:Z) 1:=by rw[mem_ball_zero_iff];exact (mem_closedBall_zero_iff.1 hu).trans_lt Hl
  have Hn:=KE Ho
  have Hj:‖jr (KD u).reverse (jr (KD u) u)‖<=r:=by
   rw[jw (KD u) Ho];exact mem_closedBall_zero_iff.1 hu
  obtain⟨w₀,Hq,Hr⟩:=hF (KD u).reverse (jr (KD u) u) Hn Hj
  refine mem_iUnion₂.2 ⟨w₀,Hq,hu,jr (KD u) u,Hn,?_⟩
  rw[← Hr _ Hn.1,jw (KD u) Ho]
 have Hf:ContinuousOn KF (closedBall (0:Z) r):=Hd.mono Hg;have Ha:ContinuousAt KF z:=Hf.continuousAt Hi;exact Ha.comp continuousAt_subtype_val
def KK(i:Fin 3) (w:Z):Z:=
 (qH i*w-1)/(w-T (qH i))
lemma KL(i:Fin 3) (z:Z):qL i z=KK i (T z):=rfl
lemma KM{i:Fin 3} {w:Z} (hw:w∈ball (0:Z) 1):
  w-T (qH i)≠0:=by
 intro h;have h1:w=T (qH i):=sub_eq_zero.1 h;rw[mem_ball_zero_iff,h1,norm_conj,qJ]at hw;have Ha:1<tR:=qs;linarith
lemma KN{i:Fin 3} {w:Z} (hw:w-T (qH i)≠0):
  HasDerivAt (KK i) (-(R2:Z)/(w-T (qH i))^2) w:=by
 have Hd:HasDerivAt (fun x:Z => qH i*x-1) (qH i) w:=by simpa using ((hasDerivAt_id w).const_mul (qH i)).sub_const 1
 have Hc:HasDerivAt (fun x:Z => x-T (qH i)) 1 w:=
  (hasDerivAt_id w).sub_const _
 refine (Hd.div Hc hw).congr_deriv ?_
 have Hb:qH i*T (qH i)=(tR^2:Z):=by rw[mul_conj,Complex.normSq_eq_norm_sq,qJ];push_cast;ring
 have Ha:(R2:Z)=(tR^2:Z)-1:=by dsimp[R2];push_cast;ring
 rw[Ha]
 calc (qH i*(w-T (qH i))-(qH i*w-1)*1)/(w-T (qH i))^2
     = (1-qH i*T (qH i))/(w-T (qH i))^2:=by ring
   _ = -((tR^2:Z)-1)/(w-T (qH i))^2:=by rw[Hb];ring
lemma KO(w:List (Fin 3)):
  (w.length % 2=0->DifferentiableOn Z (jr w) (ball (0:Z) 1)) ∧
  (w.length % 2=1->DifferentiableOn Z (T ∘ jr w) (ball (0:Z) 1)):=by
 induction w with
 | nil => exact⟨fun _ => differentiableOn_id,fun h => by simp only[List.length_nil,Nat.zero_mod,zero_ne_one]at h⟩
 | cons a w ih =>
  rcases Nat.mod_two_eq_zero_or_one w.length with Hf | Hg
  ·
   have ih0:=ih.1 Hf;constructor
   · intro h;simp only[List.length_cons]at h;omega
   ·
    intro _ z hz;have Hh:DifferentiableAt Z (jr w) z:=(ih0 z hz).differentiableAt (isOpen_ball.mem_nhds hz);have Hd:jr w z∈ball (0:Z) 1:=jv w hz
    have Hb:T (jr w z)-T (qH a)≠0:=by
     refine KM ?_;simpa[mem_ball_zero_iff] using Hd
    have He:DifferentiableAt Z (KK a) (T (jr w z)):=
     (KN Hb).differentiableAt
    have Ha:DifferentiableAt Z (T ∘ KK a ∘ T) (jr w z):=by
     have h:=He.conj_conj;rwa [starRingEnd_self_apply]at h
    have Hc:(T ∘ jr (a :: w))=(T ∘ KK a ∘ T) ∘ jr w:=rfl;rw[Hc];exact (Ha.comp z Hh).differentiableWithinAt
  ·
   have ih1:=ih.2 Hg;constructor
   ·
    intro _ z hz
    have Hh:DifferentiableAt Z (T ∘ jr w) z:=
     (ih1 z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have Hd:jr w z∈ball (0:Z) 1:=jv w hz
    have Hb:T (jr w z)-T (qH a)≠0:=by
     refine KM ?_;simpa[mem_ball_zero_iff] using Hd
    have He:DifferentiableAt Z (KK a) (T (jr w z)):=
     (KN Hb).differentiableAt
    have Hc:jr (a :: w)=KK a ∘ (T ∘ jr w):=rfl;rw[Hc];exact (He.comp z Hh).differentiableWithinAt
   · intro h;simp only[List.length_cons]at h;omega
def KP:Fin 3->Z
 | 0 => -1
 | 1 => -ω
 | 2 => -ω^2
def KQ:Fin 3->Z
 | 0 => -1
 | 1 => -ω^2
 | 2 => -ω
lemma KR(a:Fin 3) (ζ:Z):qX a ζ=KP a*T ζ+KQ a:=by fin_cases a <;> simp only[qX,KP,neg_mul,one_mul,KQ] <;> ring
lemma KS(a:Fin 3):KP a^3 = -1:=by
 fin_cases a
 · dsimp[KP];ring
 ·
  dsimp[KP];calc (-ω)^3 = -(ω^3):=by ring
     _ = -1:=by rw[qj]
 ·
  dsimp[KP];calc (-ω^2)^3 = -(ω^3)^2:=by ring
     _ = -1:=by rw[qj];ring
lemma KT(w:List (Fin 3)):
  (w.length % 2=0->∃ A B:Z,A^3=1∧∀ ζ:Z,js w ζ=A*ζ+B) ∧
  (w.length % 2=1->∃ A B:Z,A^3 = -1∧∀ ζ:Z,js w ζ=A*T ζ+B):=by
 induction w with
 | nil => exact⟨fun _ => ⟨1,0,one_pow 3,fun ζ => by simp only[js,one_mul,add_zero]⟩,fun h => by simp only[List.length_nil,Nat.zero_mod,zero_ne_one]at h⟩
 | cons a w ih =>
  rcases Nat.mod_two_eq_zero_or_one w.length with Hb | Hc
  ·
   obtain⟨A,B,hA,Ha⟩:=ih.1 Hb;constructor
   · intro h;simp only[List.length_cons]at h;omega
   ·
    intro _
    refine⟨KP a*T A,KP a*T B+KQ a,?_,fun ζ => ?_⟩
    · rw[mul_pow,← map_pow,hA,map_one,mul_one,KS]
    · simp only[js,KR,Ha,map_add,map_mul];ring
  ·
   obtain⟨A,B,hA,Ha⟩:=ih.2 Hc;constructor
   ·
    intro _
    refine⟨KP a*T A,KP a*T B+KQ a,?_,fun ζ => ?_⟩
    · rw[mul_pow,← map_pow,hA,map_neg,map_one,KS];ring
    · simp only[js,KR,Ha,map_add,map_mul,starRingEnd_self_apply];ring
   · intro h;simp only[List.length_cons]at h;omega
lemma KU{z:Z} (hz:z∈ball (0:Z) 1)
  (HC:∀ k:Fin 3,jr (KD z) z≠j5 k):
  DifferentiableAt Z KF z:=by
 let w:=KD z;let x:=jr w z;have HT:x∈T0:=KE hz
 have Hf:∃ G:Z->Z,AnalyticAt Z G x ∧
   (∀ᶠ y in 𝓝 x,y∈T0->Kn y=G y) ∧
   (∀ᶠ z' in 𝓝 z,KF z'=(zd:Z)*js w.reverse (G (jr w z')/(zd:Z))):=by
  by_cases HU:x∈qU
  ·
   refine⟨Kn,?_,Eventually.of_forall fun _ _ => rfl,?_⟩
   · exact (Complex.analyticOnNhd_iff_differentiableOn Q5).2 Kp x HU
   ·
    have Hl:ContinuousAt (jr w) z:=(kC w).continuousAt (isOpen_ball.mem_nhds hz);have HB:∀ᶠ z' in 𝓝 z,jr w z'∈qU:=Hl.eventually (Q5.mem_nhds HU)
    filter_upwards[isOpen_ball.mem_nhds hz,HB] with z' H8 HS
    exact KH H8 (qW HS)
  ·
   have HD:¬ ∀ i:Fin 3,R2<W (x-qH i):=fun h => HU ⟨HT.1,h⟩;push Not at HD;obtain⟨i,hi⟩:=HD;have HW:W (x-qH i)=R2:=le_antisymm hi (HT.2 i)
   have HV:∀ j≠i,R2<W (x-qH j):=by
    intro j Hw
    rcases lt_or_eq_of_le (HT.2 j) with Hz | Ho
    · exact Hz
    ·
     exfalso
     rcases (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl Hw | decide:
      ∃ k:Fin 3,i≠k∧j≠k) with ⟨k,Hv,Hx⟩
     exact HC k (ke Hw.symm Hv Hx HT HW Ho.symm)
   obtain⟨G,Hg,Hb,Hh⟩:=Kt i HT HW HV
   refine⟨G,Hg,Hb,?_⟩
   have Hl:ContinuousAt (jr w) z:=(kC w).continuousAt (isOpen_ball.mem_nhds hz)
   have hothers:∀ᶠ y in 𝓝 x,∀ j≠i,R2<W (y-qH j):=by
    have HE:IsOpen { y:Z | ∀ j≠i,R2<W (y-qH j) }:=by
     have:{ y:Z | ∀ j≠i,R2<W (y-qH j) } =
       ⋂ j∈({0,1,2}:Finset (Fin 3)).filter (·≠i),{ y:Z | R2<W (y-qH j) }:=by
      ext y;simp only[mem_ofPred_eq,mem_iInter,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton];constructor
      · intro h j hj;exact h j hj.2
      · intro h j hj;exact h j ⟨by fin_cases j <;> simp only[Fin.zero_eta,Fin.isValue,zero_ne_one,Fin.reduceEq,or_self,or_false,Fin.mk_one,one_ne_zero,or_true,Fin.reduceFinMk],hj⟩
     rw[this]
     exact isOpen_biInter_finset fun j _ =>
      isOpen_lt continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const))
    exact HE.mem_nhds HV
   have Hi:∀ᶠ y in 𝓝 x,y∈ball (0:Z) 1:=isOpen_ball.mem_nhds HT.1;have HF:ContinuousAt (qL i) x:=(kB i).continuousAt (isOpen_ball.mem_nhds HT.1);have HX:qL i x=x:=(kc HT.1).2 HW
   have HG:∀ᶠ y in 𝓝 x,∀ j≠i,R2<W (qL i y-qH j):=by
    have HE:IsOpen { y:Z | ∀ j≠i,R2<W (y-qH j) }:=by
     have:{ y:Z | ∀ j≠i,R2<W (y-qH j) } =
       ⋂ j∈({0,1,2}:Finset (Fin 3)).filter (·≠i),{ y:Z | R2<W (y-qH j) }:=by
      ext y;simp only[mem_ofPred_eq,mem_iInter,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton];constructor
      · intro h j hj;exact h j hj.2
      · intro h j hj;exact h j ⟨by fin_cases j <;> simp only[Fin.zero_eta,Fin.isValue,zero_ne_one,Fin.reduceEq,or_self,or_false,Fin.mk_one,one_ne_zero,or_true,Fin.reduceFinMk],hj⟩
     rw[this]
     exact isOpen_biInter_finset fun j _ =>
      isOpen_lt continuous_const (continuous_normSq.comp (continuous_id.sub continuous_const))
    exact HF.eventually (by rw[HX];exact HE.mem_nhds HV)
   have HA:∀ᶠ y in 𝓝 x,
     (y∈T0∧Kn y=G y) ∨
     (y∈ball (0:Z) 1∧qL i y∈T0∧(zd:Z)*qX i (Kn (qL i y)/(zd:Z))=G y):=by
    filter_upwards[Hi,hothers,HG,Hb,Hh] with y H1 H4 H7 HZ H5
    by_cases H2:R2<=W (y-qH i)
    ·
     have H0:y∈T0:=⟨H1,fun j => by by_cases hj:j=i;subst hj;exact H2;exact (H4 j hj).le⟩
     exact Or.inl ⟨H0,HZ H0⟩
    ·
     rw[not_le]at H2;have HJ:qL i y∈ball (0:Z) 1:=qN H1
     have HM:qL i y-qH i=(R2:Z)/(T y-T (qH i)):=by
      dsimp[qL]
      have Hj:qH i*T (qH i)=(tR^2:Z):=by rw[mul_conj,Complex.normSq_eq_norm_sq,qJ];push_cast;ring
      have Hm:=qM (i:=i) H1;field_simp[Hm]
      rw[show qH i*T y-1-qH i*(T y-T (qH i)) =
        qH i*T (qH i)-1 by ring,Hj]
      dsimp[R2];push_cast;ring
     have HL:W (qL i y-qH i)=R2^2/W (y-qH i):=by rw[HM,normSq_div,normSq_ofReal,← sq,← map_sub,normSq_conj]
     have Hn:0<W (y-qH i):=by
      by_contra h0
      have Hy:W (y-qH i)<=0:=not_lt.1 h0;have Hp:y=qH i:=sub_eq_zero.1 (normSq_eq_zero.1 (le_antisymm Hy (normSq_nonneg _)));have H3:‖y‖<1:=mem_ball_zero_iff.1 H1;rw[Hp,qJ]at H3;nlinarith only[qs,H3]
     have HK:R2<=W (qL i y-qH i):=by rw[HL,le_div_iff₀ Hn];nlinarith only[H2,qu]
     have HI:qL i y∈T0:=⟨HJ,fun j => by by_cases hj:j=i;subst hj;exact HK;exact (H7 j hj).le⟩
     exact Or.inr ⟨H1,HI,H5 H1 HI⟩
   filter_upwards[isOpen_ball.mem_nhds hz,Hl.eventually HA] with z' H8 hy
   rcases hy with ⟨H0,HY⟩ | ⟨_,HH,H6⟩
   · rw[KH H8 H0,HY]
   ·
    have HO:jr (i :: w) z'∈T0:=HH;rw[KH H8 HO];have Hk:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
    have Ht:js (i :: w).reverse (Kn (jr (i :: w) z')/(zd:Z)) =
      js w.reverse (qX i (Kn (qL i (jr w z'))/(zd:Z))):=by
     rw[List.reverse_cons,ju];rfl
    rw[Ht]
    have He:qX i (Kn (qL i (jr w z'))/(zd:Z))=G (jr w z')/(zd:Z):=by rw[← H6];field_simp[Hk]
    rw[He]
 obtain⟨G,Hg,_,Hu⟩:=Hf;have HR:w.reverse.length=w.length:=List.length_reverse (as:=w)
 have Ha:DifferentiableAt Z (fun z' => (zd:Z)*js w.reverse (G (jr w z')/(zd:Z))) z:=by
  rcases Nat.mod_two_eq_zero_or_one w.length with HN | HO
  ·
   have HP:w.reverse.length % 2=0:=by rw[HR];exact HN
   obtain⟨A,B,_,hA⟩:=(KT w.reverse).1 HP;have Hd:DifferentiableAt Z G (jr w z):=Hg.differentiableAt
   have Hs:DifferentiableAt Z (jr w) z:=
    ((KO w).1 HN z hz).differentiableAt (isOpen_ball.mem_nhds hz)
   have Hq:(fun z' => (zd:Z)*js w.reverse (G (jr w z')/(zd:Z))) =
     (fun z' => (zd:Z)*(A*(G (jr w z')/(zd:Z))+B)):=by
    funext z';rw[hA]
   rw[Hq];exact (((((Hd.comp z Hs).div_const _).const_mul A).add_const B).const_mul _)
  ·
   have HQ:w.reverse.length % 2=1:=by rw[HR];exact HO
   obtain⟨A,B,_,hA⟩:=(KT w.reverse).2 HQ;have Hk:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
   have Hc:DifferentiableAt Z (T ∘ G ∘ T) (T x):=
    Hg.differentiableAt.conj_conj
   have Hr:DifferentiableAt Z (T ∘ jr w) z:=
    ((KO w).2 HO z hz).differentiableAt (isOpen_ball.mem_nhds hz)
   have Hq:(fun z' => (zd:Z)*js w.reverse (G (jr w z')/(zd:Z))) =
     (fun z' => (zd:Z)*(A*((T ∘ G ∘ T) ((T ∘ jr w) z')/(zd:Z))+B)):=by
    funext z'
    rw[hA,map_div₀,conj_ofReal];dsimp only[Function.comp_apply];rw[starRingEnd_self_apply]
   rw[Hq];exact ((((((Hc.comp z Hr).div_const _).const_mul A).add_const B).const_mul _))
 exact Ha.congr_of_eventuallyEq Hu
lemma KV:DifferentiableOn Z KF (ball (0:Z) 1):=by
 intro z hz
 by_cases Hf:∀ k:Fin 3,jr (KD z) z≠j5 k
 · exact (KU hz Hf).differentiableWithinAt
 ·
  push Not at Hf;obtain⟨k,hk⟩:=Hf;let w:=KD z
  have Hd:ContinuousAt KF z:=
   KJ.continuousAt (isOpen_ball.mem_nhds hz)
  have Hg:∀ᶠ z' in 𝓝[≠] z,DifferentiableAt Z KF z':=by
   have Hq:‖z‖<1:=mem_ball_zero_iff.1 hz;let r:X:=(‖z‖+1)/2
   have Hh:0<=r:=by dsimp[r];positivity
   have Hi:r<1:=by dsimp[r];linarith
   have Hc:closedBall (0:Z) r∈𝓝 z:=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by dsimp[r];linarith))) ball_subset_closedBall
   obtain⟨F,hF⟩:=j3 Hh Hi;let badPts:Finset Z:=F.biUnion fun w' => Finset.univ.image fun j:Fin 3 => jr w' (j5 j);let S_fin:Set Z:=↑badPts \ {z};have Ha:IsClosed S_fin:=(badPts.finite_toSet.subset sdiff_subset).isClosed;have Hr:z∉S_fin:=fun h => h.2 rfl
   have Hb:∀ᶠ z' in 𝓝[≠] z,z'∈ball (0:Z) 1∧z'∈closedBall (0:Z) r∧z'∉badPts:=by
    have h1:∀ᶠ z' in 𝓝[≠] z,z'∈ball (0:Z) 1:=nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz);have h2:∀ᶠ z' in 𝓝[≠] z,z'∈closedBall (0:Z) r:=nhdsWithin_le_nhds Hc
    have h3:∀ᶠ z' in 𝓝[≠] z,z'∉badPts:=by
     have ho:S_finᶜ∈𝓝 z:=Ha.isOpen_compl.mem_nhds Hr
     filter_upwards[nhdsWithin_le_nhds ho,self_mem_nhdsWithin] with z' Hp Ht Hs
     exact Hp ⟨Hs,Ht⟩
    exact h1.and (h2.and h3)
   filter_upwards[Hb] with z' ⟨Hm,Hn,Ho⟩
   refine KU Hm (fun j hj => ?_)
   apply Ho
   have Hj:=KE Hm
   have He:‖jr (KD z').reverse (jr (KD z') z')‖<=r:=by
    rw[jw (KD z') Hm];exact mem_closedBall_zero_iff.1 Hn
   obtain⟨w₀,Hk,Hl⟩:=hF (KD z').reverse (jr (KD z') z') Hj He
   refine Finset.mem_biUnion.2 ⟨w₀,Hk,?_⟩
   refine Finset.mem_image.2 ⟨j,Finset.mem_univ j,?_⟩
   rw[← hj,← Hl _ Hj.1,jw (KD z') Hm]
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt Hg Hd).differentiableAt.differentiableWithinAt
lemma KW:deriv KF 0=1:=by
 have Ha:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
 have Hb:∀ᶠ z in 𝓝 (0:Z),KF z=Kn z:=by
  filter_upwards[isOpen_ball.mem_nhds (mem_ball_self one_pos),
   (Q5.mem_nhds qV)] with z Hc Hd
  have h1:=KH (w:=[]) Hc (qW Hd);simpa[jr,js,mul_div_cancel₀ _ Ha] using h1
 have h0:=(Kp 0 qV).differentiableAt
  (Q5.mem_nhds qV) |>.hasDerivAt
 rw[Kq]at h0;exact (h0.congr_of_eventuallyEq Hb).deriv
lemma KX{i j k:Fin 3} (HH:i<j) (HI:i≠k) (HK:j≠k):
  (deriv (fun u => qL i (qL j u)) (j5 k))^3 = -1:=by
 have Hu:∀ (a b c:Fin 3),a≠c->b≠c ->
   HasDerivAt (fun u => qL a (qL b u))
    ((R2:Z)^2/(T (j5 c-qH a)*(j5 c-qH b))^2) (j5 c):=by
  intro a b c Hg Hi;let g:Z->Z:=T ∘ KK b ∘ T;have H2:j5 c∈ball (0:Z) 1:=j7 c
  have Hz:T (j5 c)-T (qH b)≠0:=
   KM (by simpa[mem_ball_zero_iff] using H2)
  have Hx:=(KN Hz).conj_conj
  have HF:HasDerivAt g (-(R2:Z)/(j5 c-qH b)^2) (j5 c):=by
   have HZ:T (T (j5 c))=j5 c:=starRingEnd_self_apply _
   have HX:T (-(R2:Z)/(T (j5 c)-T (qH b))^2) =
     -(R2:Z)/(j5 c-qH b)^2:=by
    simp only[map_div₀,map_neg,conj_ofReal,map_pow,map_sub,starRingEnd_self_apply]
   rw[HZ,HX]at Hx;exact Hx
  have HE:g (j5 c)=T (j5 c):=by dsimp[g];rw[← KL,kd Hi]
  have Hy:g (j5 c)-T (qH a)≠0:=by rw[HE];exact KM (by simpa[mem_ball_zero_iff] using H2)
  have Hv:=KN (i:=a) Hy;have Hw:HasDerivAt (KK a) (-(R2:Z)/(T (j5 c)-T (qH a))^2)
    (g (j5 c)):=by
   convert Hv using 2
   rw[HE]
  refine ((Hw.comp (j5 c) HF).congr_deriv ?_)
  rw[← map_sub,div_mul_div_comm,neg_mul_neg,← mul_pow];ring
 have He:∀ (a b c:Fin 3),a≠c->b≠c ->
   deriv (fun u => qL a (qL b u)) (j5 c) *
    deriv (fun u => qL b (qL a u)) (j5 c)=1:=by
  intro a b c Hg Hi;have Ho:=Hu a b c Hg Hi;have Hr:=Hu b a c Hi Hg
  have HS:qL b (qL a (j5 c))=j5 c:=by rw[kd Hg,kd Hi]
  have Hp:HasDerivAt (fun u => qL a (qL b u))
    (deriv (fun u => qL a (qL b u)) (j5 c)) (qL b (qL a (j5 c))):=by
   rw[HS];exact Ho.congr_deriv Ho.deriv.symm
  have Hs:HasDerivAt (fun u => qL b (qL a u))
    (deriv (fun u => qL b (qL a u)) (j5 c)) (j5 c):=
   Hr.congr_deriv Hr.deriv.symm
  have Hm:HasDerivAt ((fun u => qL a (qL b u)) ∘ (fun u => qL b (qL a u)))
    (deriv (fun u => qL a (qL b u)) (j5 c) *
     deriv (fun u => qL b (qL a u)) (j5 c)) (j5 c):=
   Hp.comp (j5 c) Hs
  have HG:∀ᶠ u in 𝓝 (j5 c),((fun u => qL a (qL b u)) ∘ (fun u => qL b (qL a u))) u=id u:=by
   filter_upwards[isOpen_ball.mem_nhds (j7 c)] with u hu
   dsimp[Function.comp_apply,id];rw[qO (qN hu),qO hu]
  exact Hm.unique ((hasDerivAt_id (j5 c)).congr_of_eventuallyEq HG)
 have Hb:(deriv (fun u => qL 1 (qL 2 u)) (j5 0))^3 = -1:=by
  rw[(Hu 1 2 0 (by decide) (by decide)).deriv]
  have Hj:T (j5 0-qH 1)=j5 0-qH 2:=by simp only[map_sub,j5,j4,mul_one,conj_ofReal,QF]
  have HP:W (j5 0-qH 1)=R2:=kb (by decide)
  have HM:(j5 0-qH 1)*T (j5 0-qH 1)=(R2:Z):=by rw[mul_conj,HP]
  have HY:(R2:Z)^2/(T (j5 0-qH 1)*(j5 0-qH 2))^2 =
    ((j5 0-qH 1)/(j5 0-qH 2))^2:=by
   rw[Hj,← HM,Hj]
   have HN:j5 0-qH 2≠0:=by
    intro h0;have:=kb (i:=2) (k:=0) (by decide)
    rw[h0,normSq_zero]at this;linarith[qu]
   field_simp[HN]
  rw[HY];let ζ:Z:=⟨Y 3/2,1/2⟩
  have H8:ζ^3=I:=by
   have h3:Y 3^2=3:=qc;apply Complex.ext
   ·
    simp only[one_div,pow_succ,pow_zero,one_mul,mul_re,mul_im,I_re,ζ];ring_nf
    rw[show Y 3^3=Y 3*Y 3^2 by ring,h3];ring
   ·
    simp only[one_div,pow_succ,pow_zero,one_mul,mul_im,mul_re,I_im,ζ];ring_nf;rw[h3];norm_num
  have H9:ζ^6 = -1:=by rw[show (6:ℕ)=3*2 by rfl,pow_mul,H8];simp only[I_sq]
  have h3:Y 3^2=3:=qc
  have H6:((j5 0-qH 1)/(-(qv:Z)*qy 1))^2=ζ:=by
   have H1:j5 0-qH 1=(-(qv:Z)*qy 1)*⟨(tR-σ/2)/qv,σ*Y 3/(2*qv)⟩:=by
    have H5:QP (j5 0)=⟨(tR-σ/2)/qv,σ*Y 3/(2*qv)⟩:=
     Complex.ext QS.1 QS.2
    have H7:j5 0=qH 1-(qv:Z)*qy 1*QP (j5 0):=by
     dsimp[QP,qH]
     have Ho:qy 1*T (qy 1)=1:=by simp only[Fin.isValue,mul_conj',qz,ofReal_one,one_pow]
     rw[mul_assoc (qv:Z),mul_comm (qy 1) _,← mul_assoc,
      mul_div_cancel₀ _ (ofReal_ne_zero.2 qw.ne')]
     linear_combination -j5 0*Ho
    rw[H7,H5];ring
   have HB : -(qv:Z)*qy 1≠0:=by
    refine mul_ne_zero (neg_ne_zero.2 (ofReal_ne_zero.2 qw.ne')) ?_
    intro h;have:=qz 1;rw[h,norm_zero]at this;exact one_ne_zero this.symm
   rw[H1,mul_div_cancel_left₀ _ HB]
   have H0:σ*tR=σ^2+1:=by dsimp[tR];field_simp[qn.ne']
   apply Complex.ext
   ·
    simp only[sq,mul_re,ζ]
    rw[show ((tR-σ/2)/qv*((tR-σ/2)/qv) -
      σ*Y 3/(2*qv)*(σ*Y 3/(2*qv))) =
      (tR^2-σ*tR-σ^2/2)/R2 by
     rw[← qx];field_simp[qw.ne'];nlinarith only[h3]]
    rw[qr,H0,qo,qt]
    have Hc:(0:X)<1+Y 3:=by positivity
    field_simp[Hc.ne'];nlinarith only[h3]
   ·
    simp only[sq,mul_im,ζ]
    rw[show ((tR-σ/2)/qv*(σ*Y 3/(2*qv)) +
      σ*Y 3/(2*qv)*((tR-σ/2)/qv)) =
      (σ*tR-σ^2/2)*Y 3/R2 by
     rw[← qx];field_simp[qw.ne'];ring]
    rw[H0,qo,qt]
    have Hc:(0:X)<1+Y 3:=by positivity
    field_simp[Hc.ne'];nlinarith only[h3]
  have HU:(j5 0-qH 1)/(j5 0-qH 2)=ω*ζ:=by
   have HB:j5 0-qH 2≠0:=by
    intro h0;have:=kb (i:=2) (k:=0) (by decide)
    rw[h0,normSq_zero]at this;linarith[qu]
   have HA : -(qv:Z)*qy 1≠0:=by
    refine mul_ne_zero (neg_ne_zero.2 (ofReal_ne_zero.2 qw.ne')) ?_
    intro h;have:=qz 1;rw[h,norm_zero]at this;exact one_ne_zero this.symm
   have Hn:(j5 0-qH 2)/(-(qv:Z)*qy 2) =
     T ((j5 0-qH 1)/(-(qv:Z)*qy 1)):=by
    rw[map_div₀,map_mul,map_neg,conj_ofReal,Hj]
    have hd:T (qy 1)=qy 2:=by simp only[qy,map_neg,qY]
    rw[hd]
   have HV:((j5 0-qH 1)/(-(qv:Z)*qy 1)) /
     ((j5 0-qH 2)/(-(qv:Z)*qy 2)) =
     ((j5 0-qH 1)/(-(qv:Z)*qy 1))^2:=by
    have HQ:W ((j5 0-qH 1)/(-(qv:Z)*qy 1))=1:=by
     rw[normSq_div,normSq_mul,normSq_neg,normSq_ofReal,
      qA,mul_one,← sq,qx,kb (by decide),div_self qu.ne']
    have HL:((j5 0-qH 1)/(-(qv:Z)*qy 1)) *
      T ((j5 0-qH 1)/(-(qv:Z)*qy 1))=1:=by
     rw[mul_conj,HQ,ofReal_one]
    have HO:T ((j5 0-qH 1)/(-(qv:Z)*qy 1))≠0:=by intro h;rw[h,mul_zero]at HL;norm_num at HL
    rw[Hn,div_eq_iff HO]
    calc (j5 0-qH 1)/(-(qv:Z)*qy 1)
        = ((j5 0-qH 1)/(-(qv:Z)*qy 1))*1:=(mul_one _).symm
      _=((j5 0-qH 1)/(-(qv:Z)*qy 1)) *
          (((j5 0-qH 1)/(-(qv:Z)*qy 1)) *
            T ((j5 0-qH 1)/(-(qv:Z)*qy 1))):=by rw[HL]
      _=((j5 0-qH 1)/(-(qv:Z)*qy 1))^2 *
          T ((j5 0-qH 1)/(-(qv:Z)*qy 1)):=by ring
   rw[H6]at HV
   have HC:qy 1/qy 2=ω:=by dsimp[qy];field_simp[show ω≠0 from fun h => by have:=qk;rw[h,norm_zero]at this;exact one_ne_zero this.symm]
   have Hq:qy 1≠0:=fun h => by have:=qz 1;rw[h,norm_zero]at this;exact one_ne_zero this.symm
   have Ht:qy 2≠0:=fun h => by have:=qz 2;rw[h,norm_zero]at this;exact one_ne_zero this.symm
   have HT:(qv:Z)≠0:=ofReal_ne_zero.2 qw.ne'
   have HD:(j5 0-qH 1)/(j5 0-qH 2) =
     (qy 1/qy 2)*(((j5 0-qH 1)/(-(qv:Z)*qy 1)) /
      ((j5 0-qH 2)/(-(qv:Z)*qy 2))):=by
    field_simp[HB,Hq,Ht,HT]
   rw[HD,HC,HV]
  rw[HU,← pow_mul,show 2*3=6 by rfl,mul_pow,
   show ω^6=(ω^3)^2 by ring,qj,one_pow,one_mul,H9]
 have HW:∀ (a' b' c' a b c:Fin 3),
   a'≠c'->b'≠c'->a≠c->b≠c ->
   ω*qH a=qH a'->ω*qH b=qH b'->ω*j5 c=j5 c' ->
   deriv (fun u => qL a' (qL b' u)) (j5 c') =
    deriv (fun u => qL a (qL b u)) (j5 c):=by
  intro a' b' c' a b c Hf Hh ha hb Hk Hl H2;rw[(Hu a' b' c' Hf Hh).deriv,(Hu a b c ha hb).deriv];congr 1;rw[← H2,← Hk,← Hl,← mul_sub,← mul_sub,map_mul]
  have Va:T ω*ω=1:=by simp only[conj_mul',qk,ofReal_one,one_pow]
  rw[show (T ω*T (j5 c-qH a))*(ω*(j5 c-qH b)) =
    (T ω*ω)*(T (j5 c-qH a)*(j5 c-qH b)) by ring,
   Va,one_mul]
 have H3:ω*j5 0=j5 2:=by simp only[j5,j4,mul_one];ring
 have H4:ω*j5 2=j5 1:=by simp only[j5,j4];ring
 have Ha:deriv (fun u => qL 0 (qL 1 u)) (j5 2) =
   deriv (fun u => qL 1 (qL 2 u)) (j5 0):=
  HW 0 1 2 1 2 0 (by decide) (by decide) (by decide) (by decide)
   QC.1 QC.2.2 H3
 have Hd:deriv (fun u => qL 2 (qL 0 u)) (j5 1) =
   deriv (fun u => qL 0 (qL 1 u)) (j5 2):=
  HW 2 0 1 0 1 2 (by decide) (by decide) (by decide) (by decide)
   QC.2.1 QC.1 H4
 fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp at * <;> try contradiction
 · rw[Ha];exact Hb
 ·
  have HJ:=He 0 2 1 (by decide) (by decide)
  rw[Hd,Ha]at HJ;have HR:=congr_arg (fun z:Z => z^3) HJ;rw[mul_pow,Hb,one_pow]at HR;linear_combination -HR
 · exact Hb
lemma KY{w:List (Fin 3)} {z:Z} {i j k:Fin 3}
  (hz:z∈ball (0:Z) 1) (HE:i<j) (HF:i≠k) (HG:j≠k)
  (hx:jr w z=j5 k):
  (deriv (jr (w.reverse ++ [i,j] ++ w)) z)^3 = -1:=by
 let rot:Z->Z:=fun u => qL i (qL j u)
 have Hf:∀ u:Z,jr (w.reverse ++ [i,j] ++ w) u=jr w.reverse (rot (jr w u)):=by
  intro u;rw[List.append_assoc,jt,jt];rfl
 have Hl:DifferentiableAt Z rot (j5 k):=by
  have HA:rot=KK i ∘ (T ∘ KK j ∘ T):=rfl;rw[HA];have HI:j5 k∈ball (0:Z) 1:=j7 k
  have Hx:T (j5 k)-T (qH j)≠0:=
   KM (by simpa[mem_ball_zero_iff] using HI)
  have Hz:=(KN Hx).differentiableAt.conj_conj;rw[starRingEnd_self_apply]at Hz
  have HC:(T ∘ KK j ∘ T) (j5 k)=T (j5 k):=by
   change T (qL j (j5 k))=T (j5 k);rw[kd HG]
  have Hw:(T ∘ KK j ∘ T) (j5 k)-T (qH i)≠0:=by rw[HC];exact KM (by simpa[mem_ball_zero_iff] using HI)
  have Hy:=(KN Hw).differentiableAt;exact Hy.comp (j5 k) Hz
 have Hk:rot (j5 k)=j5 k:=by dsimp[rot];rw[kd HG,kd HF]
 have Hn:(deriv rot (j5 k))^3 = -1:=KX HE HF HG
 rcases Nat.mod_two_eq_zero_or_one w.length with HJ | HK
 ·
  have HL:w.reverse.length % 2=0:=by rw[List.length_reverse];exact HJ
  have Hv:DifferentiableAt Z (jr w) z:=
   ((KO w).1 HJ z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have Hs:DifferentiableAt Z (jr w.reverse) (j5 k):=
   ((KO w.reverse).1 HL (j5 k) (j7 k)).differentiableAt
    (isOpen_ball.mem_nhds (j7 k))
  have Hi:deriv (jr w.reverse) (j5 k)*deriv (jr w) z=1:=by
   have Ht:HasDerivAt (jr w.reverse) (deriv (jr w.reverse) (j5 k)) (jr w z):=by rw[hx];exact Hs.hasDerivAt
   have Hm:=Ht.comp z Hv.hasDerivAt
   have HD:∀ᶠ u in 𝓝 z,(jr w.reverse ∘ jr w) u=u:=by
    filter_upwards[isOpen_ball.mem_nhds hz] with u hu
    exact jw w hu
   exact Hm.unique ((hasDerivAt_id z).congr_of_eventuallyEq HD)
  have Hh:HasDerivAt (jr (w.reverse ++ [i,j] ++ w))
    (deriv (jr w.reverse) (j5 k)*deriv rot (j5 k)*deriv (jr w) z) z:=by
   have HH:HasDerivAt rot (deriv rot (j5 k)) (jr w z):=by rw[hx];exact Hl.hasDerivAt
   have h1:HasDerivAt (fun u => rot (jr w u)) (deriv rot (j5 k)*deriv (jr w) z) z:=
    HH.comp z Hv.hasDerivAt
   have Hu:HasDerivAt (jr w.reverse) (deriv (jr w.reverse) (j5 k)) (rot (jr w z)):=by rw[hx,Hk];exact Hs.hasDerivAt
   have h2:=Hu.comp z h1
   refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => Hf u) |>.congr_deriv (by ring)
  have He:deriv (jr (w.reverse ++ [i,j] ++ w)) z=deriv rot (j5 k):=by
   rw[Hh.deriv]
   calc deriv (jr w.reverse) (j5 k)*deriv rot (j5 k)*deriv (jr w) z
       = (deriv (jr w.reverse) (j5 k)*deriv (jr w) z)*deriv rot (j5 k):=by ring
     _=1*deriv rot (j5 k):=by rw[Hi]
     _=deriv rot (j5 k):=one_mul _
  rw[He];exact Hn
 ·
  have HM:w.reverse.length % 2=1:=by rw[List.length_reverse];exact HK
  let L:Z->Z:=T ∘ jr w;let R:Z->Z:=jr w.reverse ∘ T;let M:Z->Z:=T ∘ rot ∘ T
  have Ho:DifferentiableAt Z L z:=
   ((KO w).2 HK z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have Hj:DifferentiableAt Z (T ∘ jr w.reverse) (j5 k):=
   ((KO w.reverse).2 HM (j5 k) (j7 k)).differentiableAt
    (isOpen_ball.mem_nhds (j7 k))
  have Hp:DifferentiableAt Z R (T (j5 k)):=by
   have hc:=Hj.conj_conj
   have HB:(T ∘ (T ∘ jr w.reverse) ∘ T)=R:=by funext u;simp only[comp_apply,RingHomCompTriple.comp_apply,RingHom.id_apply,R]
   rwa [HB]at hc
  have Hc:HasDerivAt M (T (deriv rot (j5 k))) (T (j5 k)):=
   Hl.hasDerivAt.conj_conj
  have Ha:L z=T (j5 k):=by dsimp[L];rw[hx]
  have Hb:M (T (j5 k))=T (j5 k):=by dsimp[M];rw[starRingEnd_self_apply,Hk]
  have Hi:deriv R (T (j5 k))*deriv L z=1:=by
   have Hq:HasDerivAt R (deriv R (T (j5 k))) (L z):=by rw[Ha];exact Hp.hasDerivAt
   have Hm:=Hq.comp z Ho.hasDerivAt
   have HD:∀ᶠ u in 𝓝 z,(R ∘ L) u=u:=by
    filter_upwards[isOpen_ball.mem_nhds hz] with u hu
    dsimp[R,L];rw[starRingEnd_self_apply,jw w hu]
   exact Hm.unique ((hasDerivAt_id z).congr_of_eventuallyEq HD)
  have Hg:∀ u:Z,jr (w.reverse ++ [i,j] ++ w) u=R (M (L u)):=fun u => by
   rw[Hf u];dsimp[R,M,L];simp only[RingHomCompTriple.comp_apply,RingHom.id_apply]
  have Hh:HasDerivAt (jr (w.reverse ++ [i,j] ++ w))
    (deriv R (T (j5 k))*T (deriv rot (j5 k))*deriv L z) z:=by
   have Hd:HasDerivAt M (T (deriv rot (j5 k))) (L z):=by rw[Ha];exact Hc
   have h1:HasDerivAt (fun u => M (L u))
     (T (deriv rot (j5 k))*deriv L z) z:=
    Hd.comp z Ho.hasDerivAt
   have Hr:HasDerivAt R (deriv R (T (j5 k))) (M (L z)):=by rw[Ha,Hb];exact Hp.hasDerivAt
   have h2:=Hr.comp z h1
   refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => Hg u) |>.congr_deriv (by ring)
  have He:deriv (jr (w.reverse ++ [i,j] ++ w)) z=T (deriv rot (j5 k)):=by
   rw[Hh.deriv]
   calc deriv R (T (j5 k))*T (deriv rot (j5 k))*deriv L z
       = (deriv R (T (j5 k))*deriv L z)*T (deriv rot (j5 k)):=by ring
     _=1*T (deriv rot (j5 k)):=by rw[Hi]
     _=T (deriv rot (j5 k)):=one_mul _
  rw[He,← map_pow,Hn];simp only[map_neg,map_one]
lemma KZ{z:Z} (hz:z∈ball (0:Z) 1)
  {w:List (Fin 3)} {k:Fin 3} (hk:jr w z=j5 k):
  deriv KF z=0:=by
 have Hn:(zd:Z)≠0:=ofReal_ne_zero.2 zf.ne'
 let x:=jr w z
 change x=j5 k at hk
 obtain⟨i,j,Hs,Ht,Hu⟩:∃ i j:Fin 3,i<j∧i≠k∧j≠k:=by
  fin_cases k
  · exact⟨1,2,by decide,by decide,by decide⟩
  · exact⟨0,2,by decide,by decide,by decide⟩
  · exact⟨0,1,by decide,by decide,by decide⟩
 let wrot:=w.reverse ++ [i,j] ++ w;let h:Z->Z:=jr wrot
 have Hx:wrot.length % 2=0:=by dsimp[wrot];simp only[List.append_assoc,List.cons_append,List.nil_append,List.length_append,List.length_reverse,List.length_cons];omega
 have Hf:DifferentiableAt Z h z:=
  ((KO wrot).1 Hx z hz).differentiableAt (isOpen_ball.mem_nhds hz)
 have Hc:h z=z:=by
  dsimp[h,wrot];rw[List.append_assoc,jt,jt];change jr w.reverse (qL i (qL j x))=z;rw[hk,kd Hu,kd Ht,← hk];exact jw w hz
 have He:(deriv h z)^3 = -1:=KY hz Hs Ht Hu hk;obtain⟨A,B,Ha,Hb⟩:=(KT wrot).1 Hx
 have Hi:∀ u∈ball (0:Z) 1,KF (h u)=A*KF u+(zd:Z)*B:=by
  intro u hu;let wu:=KD u;have hy:jr wu u∈T0:=KE hu
  have Hy:wrot.reverse=w.reverse ++ [j,i] ++ w:=by
   dsimp[wrot];simp only[List.append_assoc,List.cons_append,List.nil_append,List.reverse_append,List.reverse_cons,List.reverse_reverse]
  have Hk:jr (wu ++ wrot.reverse) (h u)=jr wu u:=by
   rw[jt];dsimp[h];rw[jw wrot hu]
  have Hv:jr (wu ++ wrot.reverse) (h u)∈T0:=by rw[Hk];exact hy
  have Hr:h u∈ball (0:Z) 1:=jv wrot hu
  rw[KH Hr Hv,Hk,List.reverse_append,List.reverse_reverse,
   ju,Hb]
  have Hq:KF u/(zd:Z)=js wu.reverse (Kn (jr wu u)/(zd:Z)):=by dsimp[KF,wu];rw[mul_div_cancel_left₀ _ Hn]
  rw[← Hq];field_simp[Hn]
 have Hp:DifferentiableAt Z KF z:=
  (KV z hz).differentiableAt (isOpen_ball.mem_nhds hz)
 have Hl:HasDerivAt (fun u => KF (h u)) (deriv KF z*deriv h z) z:=by
  have Ho:HasDerivAt KF (deriv KF z) (h z):=by rw[Hc];exact Hp.hasDerivAt
  exact Ho.comp z Hf.hasDerivAt
 have Hm:HasDerivAt (fun u => A*KF u+(zd:Z)*B) (A*deriv KF z) z:=
  (Hp.hasDerivAt.const_mul A).add_const _
 have Hh:deriv KF z*deriv h z=A*deriv KF z:=
  Hl.unique (Hm.congr_of_eventuallyEq (by
   filter_upwards[isOpen_ball.mem_nhds hz] with u hu;exact Hi u hu))
 have Hj:(deriv h z-A)*deriv KF z=0:=by linear_combination Hh
 rcases mul_eq_zero.1 Hj with Hw | h0
 ·
  exfalso;have Hg:deriv h z=A:=sub_eq_zero.1 Hw;have Hd:=congr_arg (fun c:Z => c^3) Hg;rw[He,Ha]at Hd;norm_num at Hd
 · exact h0
end
end BlochAG
end
end
section
-- 参见 Zhang, arXiv:2610.16808, Corollary 1.2。下文从题目中的定义推导几何判据。
open Metric Set Filter
open scoped Topology ENNReal
open OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant
namespace BlochBridge
-- 从单叶圆盘构造全纯逆分支。先用开映射定理得到逆映射连续，
-- 再由导数零点孤立和可去奇点定理得到全纯性。
theorem inverse_branch {f:ℂ -> ℂ} (hf:DifferentiableOn ℂ f (ball 0 1))
    (hn:deriv f 0=1) {S:Set ℂ} (ho:IsOpen S) (hs:S ⊆ ball 0 1)
    {w:ℂ} {r:ℝ} (he:f '' S=ball w r) (hi:InjOn f S) :
    ∃ g:ℂ -> ℂ,DifferentiableOn ℂ g (ball w r) ∧
      MapsTo g (ball w r) (ball 0 1) ∧ ∀ y ∈ ball w r,f (g y)=y:=by
  let g:=Function.invFunOn f S
  have sur:SurjOn f S (ball w r):=he.ge
  have gm:MapsTo g (ball w r) S:=sur.mapsTo_invFunOn
  have gr:∀ y ∈ ball w r,f (g y)=y:=fun _ hy => sur.rightInvOn_invFunOn hy
  have ha:=hf.analyticOnNhd isOpen_ball
  have gc:∀ y ∈ ball w r,ContinuousAt g y:=by
    intro y hy
    have hgy:=gm hy
    have hop:𝓝 y <= map f (𝓝 (g y)):=by
      rcases (ha _ (hs hgy)).eventually_constant_or_nhds_le_map_nhds with h|h
      · have hh:∀ᶠ z in 𝓝[≠] g y,z=g y:=by
          filter_upwards [h.filter_mono nhdsWithin_le_nhds,
            mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hgy)] with z hz hzs
          exact hi hzs hgy hz
        obtain⟨z,hz,hne⟩:=(hh.and self_mem_nhdsWithin).exists
        exact (hne hz).elim
      · rwa [gr y hy] at h
    intro V hV
    apply hop
    change ∀ᶠ z in 𝓝 (g y),g (f z) ∈ V
    filter_upwards [ho.mem_nhds hgy,hV] with z hz hzV
    rwa [show g (f z)=z from hi.leftInvOn_invFunOn hz]
  refine⟨g,?_,fun y hy => hs (gm hy),gr⟩
  intro y hy
  have hgy:=hs (gm hy)
  have hne:∀ᶠ z in 𝓝[≠] g y,deriv f z ≠ 0:=by
    apply (ha.deriv _ hgy).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    have hzero:=ha.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected hgy hz
    have h:deriv f 0=0:=hzero (mem_ball_self one_pos)
    exact one_ne_zero (hn.symm.trans h)
  have hb:=isOpen_ball.mem_nhds hy
  have ht:Tendsto g (𝓝[≠] y) (𝓝[≠] g y):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨(gc y hy).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hb] with z hzy hz
    exact fun e => hzy ((gr z hz).symm.trans ((congrArg f e).trans (gr y hy)))
  suffices hd:∀ᶠ z in 𝓝[≠] y,DifferentiableAt ℂ g z from
    (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd
      (gc y hy)).differentiableAt.differentiableWithinAt
  filter_upwards [ht.eventually hne,mem_nhdsWithin_of_mem_nhds hb] with z hz hz'
  exact (HasDerivAt.of_local_left_inverse (gc z hz')
    (ha _ (hs (gm hz'))).differentiableAt.hasDerivAt hz
    ((isOpen_ball.eventually_mem hz').mono gr)).differentiableAt
/- 在单位圆盘中，若 F ∘ g 的振幅趋零，则 g 的中心导数乘以定义域
半径也一致趋零。内部点用 F 的孤立纤维，在边界对 g 的幂用 Schwarz。 -/
theorem collapse {F:ℂ -> ℂ} (hf:DifferentiableOn ℂ F (ball 0 1))
    (hn:deriv F 0=1) {ε:ℝ} (hε:0 < ε) :
    ∃ δ:ℝ,0 < δ ∧ ∀ (g:ℂ -> ℂ) (c:ℂ) (r:ℝ),0 < r →
      DifferentiableOn ℂ g (ball c r) -> MapsTo g (ball c r) (ball 0 1) →
      (∀ y ∈ ball c r,dist (F (g y)) (F (g c)) < δ) →
      ‖deriv g c‖ * r < ε:=by
  let P (s:Set ℂ):=∃ δ:ℝ,0 < δ ∧ ∀ (g:ℂ -> ℂ) (c:ℂ) (r:ℝ),0 < r →
    DifferentiableOn ℂ g (ball c r) -> MapsTo g (ball c r) (ball 0 1) →
    (∀ y ∈ ball c r,dist (F (g y)) (F (g c)) < δ) →
    g c ∈ s -> ‖deriv g c‖ * r < ε
  suffices h:P (closedBall 0 1) by
    obtain⟨δ,hδ,k⟩:=h
    exact⟨δ,hδ,fun g c r hr hg hm hd =>
      k g c r hr hg hm hd (ball_subset_closedBall (hm (mem_ball_self hr)))⟩
  refine (isCompact_closedBall (0:ℂ) 1).induction_on (p:=P)
    ⟨1,one_pos,fun _ _ _ _ _ _ _ hv => False.elim hv⟩ ?_ ?_ ?_
  · rintro s t hst ⟨δ,hδ,k⟩
    exact⟨δ,hδ,fun g c r hr hg hm hd hv => k g c r hr hg hm hd (hst hv)⟩
  · rintro s t ⟨a,ha,ka⟩ ⟨b,hb,kb⟩
    refine⟨min a b,lt_min ha hb,?_⟩
    rintro g c r hr hg hm hd (hv | hv)
    · exact ka g c r hr hg hm (fun y hy => (lt_min_iff.mp (hd y hy)).1) hv
    · exact kb g c r hr hg hm (fun y hy => (lt_min_iff.mp (hd y hy)).2) hv
  intro x hx
  rw[mem_closedBall,dist_zero_right] at hx
  rcases hx.eq_or_lt with h | h
  · obtain⟨n,hn'⟩:=exists_nat_gt (2 / ε)
    have hi:2 < (n:ℝ) * ε:=(div_lt_iff₀ hε).mp hn'
    let s:={z:ℂ | 2 < (n:ℝ) * ‖z‖ ^ (n-1) * ε}
    have ho:IsOpen s:=isOpen_lt continuous_const (by fun_prop)
    have hx':x ∈ s:=by simpa [s,h] using hi
    refine⟨s,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx'),1,one_pos,?_⟩
    intro g c r hr hg hm _ hv
    change 2 < (n:ℝ) * ‖g c‖ ^ (n-1) * ε at hv
    have hpow:MapsTo (g ^ n) (ball c r) (closedBall ((g ^ n) c) 2):=by
      intro y hy
      rw[mem_closedBall,dist_eq_norm]
      have hb (z:ℂ) (hz:z ∈ ball c r):‖(g ^ n) z‖ <= 1:=by
        rw[Pi.pow_apply,norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hm hz)).le
      exact (norm_sub_le _ _).trans (by linarith[hb y hy,hb c (mem_ball_self hr)])
    have he:=Complex.norm_deriv_le_div_of_mapsTo_ball (hg.pow n) hpow hr
    rw[deriv_pow (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))),
      norm_mul,norm_mul,Complex.norm_natCast,norm_pow,le_div_iff₀ hr,mul_assoc _ ‖deriv g c‖ r] at he
    by_contra! hk
    exact (he.trans_lt hv).not_ge (mul_le_mul_of_nonneg_left hk (by positivity))
  have hx':x ∈ ball (0:ℂ) 1:=mem_ball_zero_iff.mpr h
  have ha:=hf.analyticOnNhd isOpen_ball
  have hnz:∀ᶠ z in 𝓝[≠] x,F z ≠ F x:=by
    refine ((ha x hx').eventually_eq_or_eventually_ne
      (analyticAt_const (v:=F x))).resolve_left ?_
    intro hc
    have he:EqOn F (fun _ => F x) (ball 0 1):=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0:ℂ) 1).isPreconnected hx' hc
    have her:F =ᶠ[𝓝 0] fun _ => F x:=
      (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun z hz => he hz
    have:=her.deriv_eq
    rw[hn,deriv_const] at this
    exact one_ne_zero this
  have hb:∀ᶠ z in 𝓝 x,z ∈ ball (0:ℂ) 1 ∧ (z ≠ x -> F z ≠ F x):=
    (isOpen_ball.eventually_mem hx').and (eventually_nhdsWithin_iff.mp hnz)
  obtain⟨a,ha',haa⟩:=Metric.eventually_nhds_iff.mp hb
  let b:=min a ε / 3
  have bp:0 < b:=by unfold b; positivity
  have ba:b < a:=by dsimp[b]; linarith[min_le_left a ε]
  have be:b + b < ε:=by dsimp[b]; linarith[min_le_right a ε]
  have hsub:sphere x b ⊆ ball (0:ℂ) 1:=
    fun y hy => (haa (lt_of_eq_of_lt (mem_sphere.mp hy) ba)).1
  have hnemp:(sphere x b).Nonempty:=by
    refine⟨x + (b:ℂ),?_⟩
    simp[mem_sphere,dist_eq_norm,abs_of_pos bp]
  obtain⟨u,hu,hmin⟩:=(isCompact_sphere x b).exists_isMinOn hnemp
    (show ContinuousOn (fun z => dist (F z) (F x)) (sphere x b) from
      fun z hz => (hf.continuousOn _ (hsub hz)).mono hsub |>.dist continuousWithinAt_const)
  have hu':u ≠ x:=dist_pos.mp (by rw[mem_sphere.mp hu]; exact bp)
  let d:=dist (F u) (F x) / 2
  have dp:0 < d:=half_pos (dist_pos.mpr
    ((haa (lt_of_eq_of_lt (mem_sphere.mp hu) ba)).2 hu'))
  let s:=ball x b ∩ F ⁻¹' ball (F x) d
  have hs:s ∈ 𝓝 x:=inter_mem (ball_mem_nhds x bp)
    ((ha x hx').continuousAt (ball_mem_nhds _ dp))
  refine⟨s,mem_nhdsWithin_of_mem_nhds hs,d,dp,?_⟩
  intro g c r hr hg hm hd hv
  have hgc:=(convex_ball c r).isPreconnected.image g hg.continuousOn
  have hgc':g '' ball c r ⊆ ball x b:=by
    refine hgc.subset_of_closure_inter_subset isOpen_ball
      ⟨g c,mem_image_of_mem _ (mem_ball_self hr),hv.1⟩ ?_
    rintro _ ⟨hy,y,hyy,rfl⟩
    have hw:=mem_closedBall.mp (closure_ball_subset_closedBall hy)
    rcases hw.eq_or_lt with hw' | hw'
    · have hk:dist (F u) (F x) <= dist (F (g y)) (F x):=hmin (mem_sphere.mpr hw')
      have hq:dist (F (g c)) (F x) < d:=hv.2
      have hp:=dist_triangle (F (g y)) (F (g c)) (F x)
      have hy':=hd y hyy
      dsimp[d] at hq hy'
      linarith
    exact hw'
  have hmap:MapsTo g (ball c r) (closedBall (g c) (b+b)):=by
    intro y hy
    exact mem_closedBall.mpr ((dist_triangle _ x _).trans
      (add_le_add (mem_ball.mp (hgc' (mem_image_of_mem _ hy))).le
        (by rw[dist_comm]; exact (mem_ball.mp hv.1).le)))
  exact ((le_div_iff₀ hr).mp (Complex.norm_deriv_le_div_of_mapsTo_ball hg hmap hr)).trans_lt be
end BlochBridge
namespace BlochBridge
noncomputable def A:ℝ:=Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
    (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3))
noncomputable def deform (F P:ℂ -> ℂ) (t:ℝ) (z:ℂ):=
  F z + (t:ℂ) * P z
/-- 从每个点出发，在变形后的像中沿一条短路到达原函数的临界点。
    这里的临界点不需要在扰动后仍然是临界点。 -/
def ShortPaths (F P:ℂ -> ℂ) (t R:ℝ):Prop:=
  ∀ z ∈ ball (0:ℂ) 1,∃ K:Set ℂ,IsPreconnected K ∧ z ∈ K ∧
    K ⊆ ball 0 1 ∧ (∀ x ∈ K,dist (deform F P t x) (deform F P t z) <= R) ∧
    ∃ v ∈ K,deriv F v=0
theorem branch_of_eq (he:B=ENNReal.ofReal A) {G:ℂ -> ℂ}
    (hG:DifferentiableOn ℂ G (ball 0 1)) {a:ℝ} (ha:0 < a) (h0:deriv G 0=a)
    {R:ℝ} (hR:R < a*A) :
    ∃ (c:ℂ) (r:ℝ) (g:ℂ -> ℂ),R < r ∧ DifferentiableOn ℂ g (ball c r) ∧
      MapsTo g (ball c r) (ball 0 1) ∧ ∀ y ∈ ball c r,G (g y)=y:=by
  have hlt:ENNReal.ofReal (R / a) < B:=by
    rw[he,ENNReal.ofReal_lt_ofReal_iff (show 0 < A by
      unfold A
      exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
        (Real.Gamma_pos_of_pos (by norm_num))) (mul_pos (Real.Gamma_pos_of_pos
        (by norm_num)) (by positivity))),div_lt_iff₀ ha,mul_comm]
    exact hR
  let H:=fun x => G x / (a:ℂ)
  have hd:DifferentiableOn ℂ H (ball 0 1):=hG.div_const _
  have hn:deriv H 0=1:=by
    dsimp[H]
    rw[deriv_div_const,h0,div_self (Complex.ofReal_ne_zero.mpr ha.ne')]
  have hsup:ENNReal.ofReal (R/a) < schlichtRadius H:=
    hlt.trans_le (iInf₂_le H (show Normalized H from ⟨hd,hn⟩))
  simp only[schlichtRadius,lt_iSup_iff] at hsup
  obtain⟨b,⟨S,w,ho,hs,hi,hw⟩,hsup⟩:=hsup
  have hr:R/a < b:=lt_of_not_ge (fun hh => hsup.not_ge (ENNReal.ofReal_le_ofReal hh))
  obtain⟨g,hg,hm,hi'⟩:=inverse_branch hd hn ho hs hw hi
  let φ:=fun z:ℂ => z / (a:ℂ)
  have hφ:MapsTo φ (ball (w*a) (b*a)) (ball w b):=by
    intro y hy
    rw[mem_ball,dist_eq_norm] at hy ⊢
    have hna:=Complex.ofReal_ne_zero.mpr ha.ne'
    rw[show φ y - w=(y - w*a) / (a:ℂ) by dsimp[φ]; field_simp,norm_div,
      Complex.norm_of_nonneg ha.le,div_lt_iff₀ ha]
    exact hy
  refine⟨w*a,b*a,g ∘ φ,(div_lt_iff₀ ha).mp hr,hg.comp (differentiableOn_id.div_const _) hφ,
    hm.comp hφ,?_⟩
  intro y hy
  have hv:G (g (φ y)) / (a:ℂ)=y / (a:ℂ):=hi' _ (hφ hy)
  have hna:=Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp at hv
  exact hv
lemma path_lift {G g:ℂ -> ℂ} {c:ℂ} {r:ℝ} {K:Set ℂ}
    (hG:DifferentiableOn ℂ G (ball 0 1)) (hk:IsPreconnected K)
    (hg:DifferentiableOn ℂ g (ball c r)) (hm:MapsTo g (ball c r) (ball 0 1))
    (hi:∀ y ∈ ball c r,G (g y)=y)
    (hs:K ⊆ ball 0 1) (ha:MapsTo G K (ball c r)) (hz:g c ∈ K) (hr:0 < r) :
    ∀ x ∈ K,g (G x)=x:=by
  let V:={x | g (G x)=x}
  have hop:∀ x ∈ K ∩ V,V ∈ 𝓝 x:=by
    rintro x ⟨hx,hv⟩
    have ha':=ha hx
    have hc:=(hg.differentiableAt (isOpen_ball.mem_nhds ha'))
    have hv':g (G x)=x:=hv
    have hdx:=(hG.analyticOnNhd isOpen_ball _ (hs hx)).hasStrictDerivAt
    have hd:=(hG.differentiableAt (isOpen_ball.mem_nhds (hm ha'))).hasDerivAt.comp (G x)
      hc.hasDerivAt
    have hd1:=hd.unique ((hasDerivAt_id _).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem ha').mono hi))
    rw[hv'] at hd1
    have hp:deriv G x ≠ 0:=by
      intro h
      rw[h,zero_mul] at hd1
      exact zero_ne_one hd1
    have hl:=hdx.eventually_left_inverse hp
    have ht:=(hc.continuousAt.comp hdx.hasDerivAt.continuousAt).tendsto
    rw[Function.comp_apply,hv'] at ht
    filter_upwards [hl,ht.eventually hl,hdx.hasDerivAt.continuousAt (isOpen_ball.mem_nhds ha')]
      with y hy hy' hy''
    change g (G y)=y
    rw[Function.comp_apply,hi _ hy''] at hy'
    exact hy'.symm.trans hy
  have hcl:IsClosed (((↑):K -> ℂ) ⁻¹' V):=by
    exact isClosed_eq ((hg.continuousOn.comp (hG.continuousOn.mono hs) ha).comp_continuous
      continuous_subtype_val (fun x => x.property)) continuous_subtype_val
  have hop':IsOpen (((↑):K -> ℂ) ⁻¹' V):=by
    rw[isOpen_iff_mem_nhds]
    intro x hx
    exact continuous_subtype_val.continuousAt (hop _ ⟨x.property,hx⟩)
  letI:=isPreconnected_iff_preconnectedSpace.mp hk
  have hall:=IsClopen.eq_univ ⟨hcl,hop'⟩
    ⟨⟨g c,hz⟩,show g (G (g c))=g c by rw[hi c (mem_ball_self hr)]⟩
  intro x hx
  change (⟨x,hx⟩:K) ∈ ((↑):K -> ℂ) ⁻¹' V
  rw[hall]; trivial
end BlochBridge
namespace BlochBridge
theorem of_short_paths {F P:ℂ -> ℂ} (hf:DifferentiableOn ℂ F (ball 0 1))
    (hn:deriv F 0=1) (hp:Differentiable ℂ P) (hp0:deriv P 0=1)
    {b:ℝ} (hb:b < A)
    (hshort:∀ᶠ t:ℝ in 𝓝[>] 0,ShortPaths F P t (A+b*t)) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=by
  intro hmain
  have he:B=ENNReal.ofReal A:=by
    rw[hmain.1]; unfold A; rw[add_comm (Real.sqrt 3),mul_comm (Real.Gamma (1/4))]
  have hA:0 < A:=by
    unfold A
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (mul_pos (Real.Gamma_pos_of_pos
      (by norm_num)) (by positivity))
  let e:=(A-b)/2
  have ep:0 < e:=half_pos (sub_pos.mpr hb)
  obtain⟨M,hM⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain⟨L,hL⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hp.deriv.continuous.continuousOn
  have hL1:=hL 0 (mem_closedBall_self zero_le_one)
  rw[hp0,norm_one] at hL1
  have lp:0 < L:=by linarith
  obtain⟨δ,hδ,hcol⟩:=collapse hf hn (div_pos ep lp)
  have hsmall:∀ᶠ t:ℝ in 𝓝[>] 0,t * (e+M+M) < δ ∧ 0 < A+b*t:=by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ((show Continuous (fun t:ℝ => t * (e+M+M)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))).and
      ((show Continuous (fun t:ℝ => A+b*t) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hA)))
  obtain⟨t,hs,⟨hsize,hpos⟩,ht⟩:=
    (hshort.and (hsmall.and (self_mem_nhdsWithin:∀ᶠ t:ℝ in 𝓝[>] 0,t ∈ Ioi 0))).exists
  change 0 < t at ht
  let G:=deform F P t
  have hG:DifferentiableOn ℂ G (ball 0 1):=hf.add (hp.differentiableOn.const_mul _)
  have hder (x:ℂ) (hx:x ∈ ball (0:ℂ) 1) :
      deriv G x=deriv F x + (t:ℂ)*deriv P x:=
    ((hf.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.add
      ((hp x).hasDerivAt.const_mul _)).deriv
  have hd0:deriv G 0=((1+t:ℝ):ℂ):=by
    rw[hder 0 (mem_ball_self one_pos),hn,hp0,mul_one,Complex.ofReal_add,Complex.ofReal_one]
  have hgap:A+b*t+e*t < (1+t)*A:=by dsimp[e]; nlinarith
  obtain⟨c,r,g,hr,hg,hm,hi⟩:=branch_of_eq he hG (by positivity:0 < 1+t) hd0 hgap
  have hetr:=mul_pos ep ht
  have hr0:0 < r:=by linarith
  have hc:=mem_ball_self (x:=c) hr0
  obtain⟨K,hk,hz,hsub,hcov,v,hv,hv0⟩:=hs _ (hm hc)
  have hkc (x:ℂ) (hx:x ∈ K):dist (G x) c <= A+b*t:=by
    have hh:dist (G x) (G (g c)) <= A+b*t:=hcov x hx
    rwa [hi c hc] at hh
  have hkv:g (G v)=v:=path_lift hG hk hg hm hi hsub
    (fun x hx => mem_ball.mpr ((hkc x hx).trans_lt (by linarith))) hz hr0 v hv
  have hsmallball:ball (G v) (e*t) ⊆ ball c r:=by
    intro y hy
    rw[mem_ball] at hy ⊢
    exact lt_of_le_of_lt (dist_triangle _ (G v) _) (by linarith[hkc v hv])
  have hw:=hsmallball (mem_ball_self hetr)
  have hcomp:=(hG.differentiableAt (isOpen_ball.mem_nhds (hm hw))).hasDerivAt.comp
      (G v) (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have h1:=hcomp.unique ((hasDerivAt_id _).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hw).mono hi))
  rw[hkv,hder v (hsub hv),hv0,zero_add] at h1
  have hle:=congrArg norm h1
  rw[norm_mul,norm_mul,Complex.norm_of_nonneg ht.le,norm_one] at hle
  have hlow:e/L <= ‖deriv g (G v)‖ * (e*t):=by
    rw[div_le_iff₀ lp]
    calc
      e=‖deriv g (G v)‖ * (e*t) * ‖deriv P v‖:=by linear_combination -e * hle
      _ <= _:=by gcongr; exact hL v (ball_subset_closedBall (hsub hv))
  apply hlow.not_gt
  apply hcol g (G v) _ hetr (hg.mono hsmallball) (fun _ hx => hm (hsmallball hx))
  intro y hy
  rw[hkv]
  have hbd (x:ℂ) (hx:x ∈ ball (0:ℂ) 1):dist (G x) (F x) <= t*M:=by
    simp only[G,deform,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hM _ (ball_subset_closedBall hx)) ht.le
  have hstep:=dist_triangle (F (g y)) (G (g y)) (F v)
  rw[dist_comm _ (G (g y)),hi y (hsmallball hy)] at hstep
  have hk':=hbd (g y) (hm (hsmallball hy))
  rw[hi y (hsmallball hy)] at hk'
  rw[mem_ball] at hy
  linarith[hbd v (hsub hv),dist_triangle y (G v) (F v)]
end BlochBridge
namespace BlochBridge
lemma projected_vertex {V:Set ℂ} {F P:ℂ -> ℂ} {z o s:ℂ} {k M t:ℝ}
    (ht:0 <= t) (hull:F z ∈ convexHull ℝ (F '' V))
    (hd:∀ v ∈ V,‖F v-o‖=A ∧ inner ℝ (F v-o) (P v-s) <= A*k ∧
      ‖P v-s‖ <= M ∧ ‖P v-P z‖ <= M) :
    ∃ v ∈ V,dist (deform F P t v) (deform F P t z) ^ 2 ≤
      A^2 + 2*t*(A*k) + 2*(t*M)^2:=by
  let q:=F z - o + t • (P z - s)
  have hv:∃ v ∈ V,inner ℝ q (F z) <= inner ℝ q (F v):=by
    by_contra! h
    let l:ℂ →ₗ[ℝ] ℝ:=innerₗ ℂ q
    have hh:F '' V ⊆ {x | l x < l (F z)}:=by
      rintro _ ⟨v,hv,rfl⟩
      exact h v hv
    exact lt_irrefl (l (F z)) (convexHull_min hh (convex_halfSpace_lt l.isLinear (l (F z))) hull)
  obtain⟨v,hv',hproj⟩:=hv
  obtain⟨ha,hb,hc,hd'⟩:=hd v hv'
  let u:=F v - o + t • (P v - s)
  let d:=t • (P v - P z)
  have hid:dist (deform F P t v) (deform F P t z)=‖q-u‖:=by
    rw[dist_eq_norm,norm_sub_rev]
    congr 1
    dsimp only[deform,q,u]
    simp only[Complex.real_smul]
    ring
  have hdu:u=q - (F z - F v) + d:=by
    dsimp only[u,q,d]; simp only[smul_sub]; abel
  have hu:‖u‖ ^ 2 <= A^2 + 2*t*(A*k) + (t*M)^2:=by
    dsimp only[u]
    rw[norm_add_sq_real,real_inner_smul_right,ha,norm_smul,Real.norm_of_nonneg ht]
    have h:=mul_le_mul_of_nonneg_left hb ht
    have h':=pow_le_pow_left₀ (mul_nonneg ht (norm_nonneg (P v-s)))
      (mul_le_mul_of_nonneg_left hc ht) 2
    linarith
  have hd2:‖d‖ ^ 2 <= (t*M)^2:=by
    rw[show d=t • (P v-P z) from rfl,norm_smul,Real.norm_of_nonneg ht]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd' ht) _
  have hsq:=norm_add_sq_real q d
  have hqu:inner ℝ q u=‖q‖^2 - (inner ℝ q (F z) - inner ℝ q (F v)) + inner ℝ q d:=by
    rw[hdu,inner_add_right,inner_sub_right,real_inner_self_eq_norm_sq,inner_sub_right]
  refine⟨v,hv',?_⟩
  rw[hid,norm_sub_sq_real,hqu]
  linarith[sq_nonneg ‖q+d‖]
/-- 覆盖数据在未变形的函数上给出。s 是各面外心的一阶位移。 -/
def Motion (F P:ℂ -> ℂ) (k M:ℝ):Prop:=
  ∀ ε:ℝ,0 < ε -> ∃ ρ:ℝ,0 < ρ ∧ ∀ z ∈ ball (0:ℂ) 1,∃ (V:Set ℂ) (o s:ℂ),
    F z ∈ convexHull ℝ (F '' V) ∧
    (∀ v ∈ V,‖F v-o‖=A ∧ inner ℝ (F v-o) (P v-s) <= A*k ∧
      ‖P v-s‖ <= M ∧ ‖P v-P z‖ <= M) ∧
    ∀ v ∈ V,deriv F v=0 ∧ ∃ K,IsPreconnected K ∧ z ∈ K ∧ v ∈ K ∧ K ⊆ ball 0 1 ∧
      ∀ x ∈ K,∃ a:ℝ,0 <= a ∧ a <= 1 ∧ F x - F z=a • (F v - F z) ∧
        ‖P x-P z‖ <= M ∧ (1-ρ < a -> ‖P x-P v‖ < ε)
theorem of_motion {F P:ℂ -> ℂ} (hf:DifferentiableOn ℂ F (ball 0 1))
    (hn:deriv F 0=1) (hp:Differentiable ℂ P) (hp0:deriv P 0=1)
    {k M:ℝ} (hk:k < A) (hkp:0 < k) (hm:0 < M) (hc:Motion F P k M) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=by
  let e:=(A-k)/4
  have ep:0 < e:=by dsimp[e]; linarith
  have ap:=hkp.trans hk
  obtain⟨ρ,hρ,hcov⟩:=hc (e/2) (half_pos ep)
  apply of_short_paths hf hn hp hp0 (show k+2*e < A by dsimp[e]; linarith)
  have h₁:∀ᶠ t:ℝ in 𝓝[>] 0,t * M^2 < A*e:=by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (show Continuous (fun t:ℝ => t*M^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using mul_pos ap ep))
  have h₂:∀ᶠ t:ℝ in 𝓝[>] 0,t*M < A/2:=by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (show Continuous (fun t:ℝ => t*M) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos ap))
  have h₃:∀ᶠ t:ℝ in 𝓝[>] 0,t*(2*M) < ρ*A:=by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (show Continuous (fun t:ℝ => t*(2*M)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using mul_pos hρ ap))
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with t ht h1 h2 h3
  change 0 < t at ht
  intro z hz
  obtain⟨V,o,s,hh,hd,hl⟩:=hcov z hz
  obtain⟨v,hv,hb⟩:=projected_vertex ht.le hh hd
  obtain⟨hcrit,K,hK,hzK,hvK,hs,hseg⟩:=hl v hv
  let B:=A+(k+e)*t
  have hbound:‖deform F P t v - deform F P t z‖ <= B:=by
    rw[dist_eq_norm] at hb
    apply le_of_sq_le_sq _ (by dsimp[B]; positivity)
    dsimp[B]
    nlinarith[mul_lt_mul_of_pos_left h1 ht,sq_nonneg ((k+e)*t)]
  refine⟨K,hK,hzK,hs,?_,v,hvK,hcrit⟩
  intro x hx
  obtain⟨a,ha,ha',hline,hxz,hxv⟩:=hseg x hx
  have hEq:deform F P t x - deform F P t z =
      a • (deform F P t v - deform F P t z) +
      t • ((P x-P z)-a • (P v-P z)):=by
    simp only[deform,Complex.real_smul]
    rw[Complex.real_smul] at hline
    linear_combination hline
  have herr:t * ‖(P x-P z)-a • (P v-P z)‖ <= (1-a)*A + e*t:=by
    have hvm:=(hd v hv).2.2.2
    have hap:0 <= 1-a:=sub_nonneg.mpr ha'
    by_cases h:1-ρ < a
    · rw[show (P x-P z)-a • (P v-P z) =
        (P x-P v)+(1-a) • (P v-P z) by rw[sub_smul,one_smul]; abel]
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans
      rw[norm_smul,Real.norm_of_nonneg hap]
      have hu:=mul_le_mul_of_nonneg_left hvm hap
      have h4:=mul_le_mul_of_nonneg_left h2.le hap
      nlinarith[mul_le_mul_of_nonneg_left hu ht.le,mul_lt_mul_of_pos_left (hxv h) ht,
        mul_nonneg hap ap.le,mul_pos ep ht]
    · apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans
      rw[norm_smul,Real.norm_of_nonneg ha]
      have hv':=(mul_le_mul_of_nonneg_left hvm ha).trans (mul_le_of_le_one_left hm.le ha')
      nlinarith[mul_le_mul_of_nonneg_left (add_le_add hxz hv') ht.le,
        mul_le_mul_of_nonneg_right (le_of_not_gt h) ap.le,mul_pos ep ht]
  rw[dist_eq_norm,hEq]
  apply (norm_add_le _ _).trans
  rw[norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg ht.le]
  apply (add_le_add (mul_le_mul_of_nonneg_left hbound ha) herr).trans
  dsimp[B]
  nlinarith[mul_le_mul_of_nonneg_right ha' (show 0 <= (k+e)*t by positivity)]
end BlochBridge
namespace BlochBridge
open Real
private def num:ℕ -> ℕ
  | 0 => 1
  | n+1 => num n * (12*n+3) * (12*n+12)
private def den:ℕ -> ℕ
  | 0 => 1
  | n+1 => den n * (12*n+4) * (12*n+11)
set_option maxHeartbeats 800000 in
private theorem prod_gamma (n:ℕ) :
    (num n:ℝ) * (Gamma (n+1/3) * Gamma (n+11/12)) * Gamma (1/4) =
    (den n:ℝ) * (Gamma (n+1/4) * Gamma (n+1)) * (Gamma (1/3) * Gamma (11/12)):=by
  induction n with
  | zero => simp[num,den,Gamma_one]; ring
  | succ n ih =>
    rw[num,den]
    push_cast
    have he (x:ℝ) (hx:0 < x):Gamma (n+1+x)=(n+x) * Gamma (n+x):=by
      rw[add_right_comm,Gamma_add_one (show (n:ℝ)+x ≠ 0 by positivity)]
    rw[he (1/3) (by norm_num),he (11/12) (by norm_num),he (1/4) (by norm_num),he 1 (by norm_num)]
    linear_combination ((12*(n:ℝ)+3)*(12*n+12)*(n+1/3)*(n+11/12))*ih
private theorem shift_bound (n:ℕ) :
    (12*(n:ℝ)+3) * (Gamma (n+1/4)*Gamma (n+1)) ≤
    (12*(n:ℝ)+4) * (Gamma (n+1/3)*Gamma (n+11/12)):=by
  let x:=(n:ℝ) + 11/12
  let y:=(n:ℝ) + 1/3 + 1
  have hx:x ∈ Ioi (0:ℝ):=by unfold x; exact mem_Ioi.mpr (by positivity)
  have hy:y ∈ Ioi (0:ℝ):=by unfold y; exact mem_Ioi.mpr (by positivity)
  have h:=convexOn_log_Gamma.2 hx hy (show (0:ℝ) <= 1/5 by norm_num)
    (show (0:ℝ) <= 4/5 by norm_num) (by norm_num)
  have k:=convexOn_log_Gamma.2 hx hy (show (0:ℝ) <= 4/5 by norm_num)
    (show (0:ℝ) <= 1/5 by norm_num) (by norm_num)
  simp only[smul_eq_mul,Function.comp_apply] at h k
  rw[show 1/5*x + 4/5*y=(n:ℝ)+1/4+1 by dsimp[x,y]; ring] at h
  rw[show 4/5*x + 1/5*y=(n:ℝ)+1 by dsimp[x,y]; ring] at k
  have he:Gamma (n+1/4+1) * Gamma (n+1) <= Gamma y * Gamma x:=by
    have hp:=Gamma_pos_of_pos (show 0 < (n:ℝ)+1/4+1 by positivity)
    have hq:=Gamma_pos_of_pos (show 0 < (n:ℝ)+1 by positivity)
    apply (log_le_log_iff (mul_pos hp hq)
      (mul_pos (Gamma_pos_of_pos hy) (Gamma_pos_of_pos hx))).mp
    rw[log_mul hp.ne' hq.ne',
      log_mul (Gamma_pos_of_pos hy).ne' (Gamma_pos_of_pos hx).ne']
    linarith
  dsimp[y,x] at he
  rw[Gamma_add_one (show (n:ℝ)+1/4 ≠ 0 by positivity),
    Gamma_add_one (show (n:ℝ)+1/3 ≠ 0 by positivity)] at he
  linear_combination 12 * he
set_option maxRecDepth 20000 in
private theorem prod_num :
    (den 512 * (12*512+4) * 471835)^2 * 2732051 <
    (num 512 * (12*512+3) * 1000000)^2 * 1000000:=by decide +kernel
set_option maxHeartbeats 800000 in
theorem ag_gt :
    (471835:ℝ)/1000000 < Gamma (1/3) * Gamma (11/12) /
      (Real.sqrt (Real.sqrt 3 + 1) * Gamma (1/4)):=by
  have hp:∀ n,0 < num n ∧ 0 < den n:=by
    intro n
    induction n with
    | zero => simp[num,den]
    | succ n ih => rw[num,den]; obtain⟨h,k⟩:=ih; constructor <;> positivity
  obtain⟨n,hn⟩:∃ n:ℕ,512=n:=⟨512,rfl⟩
  have hd:0 < (den n:ℝ):=by exact_mod_cast (hp n).2
  have hu:0 < (num n:ℝ):=by exact_mod_cast (hp n).1
  have hA:0 < Gamma ((n:ℝ)+1/4) * Gamma (n+1):=
    mul_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity))
  have hB:0 < Gamma (1/4):=Gamma_pos_of_pos (by norm_num)
  have hc:((den n:ℝ)*(12*n+4)*471835)^2 * 2732051 <
      ((num n:ℝ)*(12*n+3)*1000000)^2 * 1000000:=by
    have h:=prod_num
    rw[hn] at h
    exact_mod_cast h
  have hs:Real.sqrt 3 + 1 < 2732051/1000000:=by
    have h:=Real.sq_sqrt (show (0:ℝ) <= 3 by norm_num)
    nlinarith
  have h1:(den n:ℝ)*(12*n+4)*471835*Real.sqrt (Real.sqrt 3 + 1) <
      (num n:ℝ)*(12*n+3)*1000000:=by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw[mul_pow,Real.sq_sqrt (show 0 <= Real.sqrt 3 + 1 by positivity)]
    linarith only[hc,mul_lt_mul_of_pos_left hs
      (show 0 < ((den n:ℝ)*(12*n+4)*471835)^2 by positivity)]
  rw[lt_div_iff₀ (by positivity),div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
  apply lt_of_mul_lt_mul_left _ (show 0 <= (den n:ℝ)*(12*n+4)*
    (Gamma (n+1/4)*Gamma (n+1)) by positivity)
  have h2:=mul_lt_mul_of_pos_right h1 (mul_pos hA hB)
  have h3:=mul_le_mul_of_nonneg_left (shift_bound n)
    (show 0 <= (num n:ℝ)*Gamma (1/4)*1000000 by positivity)
  linear_combination h2 + h3 + (12*(n:ℝ)+4)*1000000*prod_gamma n
theorem A_gt:471835 / 1000000 < A:=by
  simpa only[A,add_comm (sqrt 3) 1,mul_comm (sqrt (1+sqrt 3))] using ag_gt
end BlochBridge

namespace BlochBridge
/-- 每张原三角面只需核对一个标量。 -/
def FaceTest (F P:ℂ -> ℂ) (k:ℝ):Prop:=
  ∀ ε:ℝ,0 < ε -> ∃ ρ:ℝ,0 < ρ ∧ ∀ z ∈ ball (0:ℂ) 1,
  ∃ (o:ℂ) (v d:Fin 3 -> ℂ),
    F z ∈ convexHull ℝ (F '' range v) ∧
    (∀ i,F (v i)-o=A • d i) ∧
    (∀ i,‖d i‖=1) ∧
    (∀ i j,inner ℝ (d i) (d j)=if i=j then 1 else -1/2) ∧
    (∑ i,inner ℝ (d i) (P (v i))) <= 3*k ∧
    ∀ i,deriv F (v i)=0 ∧ ∃ K,IsPreconnected K ∧ z ∈ K ∧ v i ∈ K ∧ K ⊆ ball 0 1 ∧
      ∀ x ∈ K,∃ a:ℝ,0 <= a ∧ a <= 1 ∧ F x-F z=a • (F (v i)-F z) ∧
        (1-ρ < a -> ‖P x-P (v i)‖ < ε)
theorem of_faces {F P:ℂ -> ℂ} (hf:DifferentiableOn ℂ F (ball 0 1))
    (hn:deriv F 0=1) (hp:Differentiable ℂ P) (hp0:deriv P 0=1)
    (hc:FaceTest F P (471835/1000000)) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=by
  obtain⟨R,hR⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  have hR0:=(norm_nonneg _).trans (hR _ (mem_closedBall_self zero_le_one))
  have hA:0 < A:=lt_trans (by norm_num) A_gt
  apply of_motion hf hn hp hp0 A_gt (by norm_num) (show 0 < 3*R+1 by linarith)
  intro ε hε
  obtain⟨ρ,hρ,hfaces⟩:=hc ε hε
  refine⟨ρ,hρ,?_⟩
  intro z hz
  obtain⟨o,v,d,hh,hv,hnorm,hpair,hscore,hpath⟩:=hfaces z hz
  let p:=fun i => inner ℝ (d i) (P (v i))
  let s:=(2/3:ℝ) • (∑ i,p i • d i)
  have hvm (i:Fin 3):‖P (v i)‖ <= R:=by
    obtain⟨K,_,_,hi,hsub,_⟩:=(hpath i).2
    exact hR _ (ball_subset_closedBall (hsub hi))
  have hs:‖s‖ <= 2*R:=by
    have h:‖∑ i,p i • d i‖ <= ∑ _i:Fin 3,R:=by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw[norm_smul,hnorm,mul_one]
      apply (norm_inner_le_norm (𝕜:=ℝ) (d i) (P (v i))).trans
      rw[hnorm,one_mul]
      exact hvm i
    dsimp only[s]
    rw[norm_smul,Real.norm_of_nonneg (by norm_num:(0:ℝ) <= 2/3)]
    simp only[Fin.sum_univ_three] at h ⊢
    linarith
  have hzne:=hR _ (ball_subset_closedBall hz)
  refine⟨range v,o,s,hh,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw[hv,norm_smul,Real.norm_of_nonneg hA.le,hnorm,mul_one,
      real_inner_smul_left,inner_sub_right]
    refine⟨rfl,mul_le_mul_of_nonneg_left ?_ hA.le,?_,?_⟩
    · change p i - inner ℝ (d i) s <= _
      change ∑ j,p j <= _ at hscore
      rw[Fin.sum_univ_three] at hscore
      unfold s
      rw[real_inner_smul_right,Fin.sum_univ_three,
        inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_smul_right,hpair,hpair,hpair]
      fin_cases i <;> norm_num[show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (⟨2,by decide⟩:Fin 3)=2 by rfl] <;> linarith
    · exact (norm_sub_le _ _).trans (by linarith[hvm i])
    · exact (norm_sub_le _ _).trans (by linarith[hvm i])
  · rintro _ ⟨i,rfl⟩
    obtain⟨hi,K,hK,hzK,hvK,hsub,hseg⟩:=hpath i
    refine⟨hi,K,hK,hzK,hvK,hsub,?_⟩
    intro x hx
    obtain⟨a,ha,hb,he,hd⟩:=hseg x hx
    exact⟨a,ha,hb,he,(norm_sub_le _ _).trans
      (by linarith[hR _ (ball_subset_closedBall (hsub hx))]),hd⟩
end BlochBridge

namespace BlochBridge
noncomputable section
/-- 按每 15 位一组存储 Horner 系数，从低位开始。每组减去 2·10^14 再除以 10^14，得到 P(z)/z 关于 z³ 的系数。 -/
def coeffs:ℕ:=200000000000000200000000000000190989913000000198629163000000201658517000000200000000000000199560192000000200000000000000199295723000000200000000000000200000000000000196589028000000187636513000000200000000000000208100302000000201948625000000196573669000000200000000000000200000000000000200000000000000200000000000000200000000000000198430583000000197337458000000198345006000000202909405000000209077344000000206987250000000200000000000000196063440000000200000000000000183989325000000200440964000000200000000000000199285738000000204025100000000203325537000000197208135000000200000000000000209461472000000184260104000000199522887000000204379280000000200000000000000205144628000000200303937000000200000000000000200000000000000198082352000000200000000000000200000000000000207119625000000200000000000000209581162000000194960510000000200000000000000202156619000000205421776000000200637812000000200000000000000200000000000000202759035000000205782388000000200000000000000207742817000000199637359000000194555409000000196789523000000198562090000000186085210000000200000000000000204972738000000195562176000000195246330000000194442870000000203282349000000204118214000000194196386000000199806071000000202196241000000200000000000000194331561000000198918448000000208221296000000203731812000000200062684000000189245017000000212427814000000201954534000000200999771000000197279524000000200000000000000203604112000000200552551000000203150157000000203115446000000198084228000000211615629000000201728546000000200000000000000203398215000000200000000000000177982266000000192289096000000200510443000000201950501000000200000000000000190896336000000198561765000000196724376000000201918557000000184549580000000195111355000000197749150000000203891426000000212651199000000182521640000000200000000000000206057222000000204283821000000209656539000000203557077000000193534191000000191314150000000200000000000000197476236000000187268590000000214683597000000204640602000000190918145000000202599463000000204254086000000199676895000000200000000000000199604231000000205541161000000202739186000000208105065000000202330820000000221485055000000198933895000000201609159000000195670099000000206196637000000211207104000000196654781000000198288821000000193885664000000197957527000000197786541000000206280890000000204865427000000182062393000000203024170000000215234514000000217329405000000203082648000000184586173000000174987954000000207308797000000203556064000000198559933000000203767059000000199354616000000189849329000000203054895000000199773911000000198036080000000209648443000000190339947000000187498894000000181162334000000222283311000000204425336000000178654067000000196351689000000179244462000000204048054000000216471683000000197726789000000200000000000000209322149000000204814296000000196144600000000194096378000000206490877000000193960554000000209212832000000212801499000000176404275000000211421413000000202595058000000207659840000000208103860000000182415168000000192853055000000199483514000000199027933000000213406066000000198324699000000182828665000000203945914000000226601448000000194173551000000193139004000000227083383000000212426583000000176390906000000192942223000000222674025000000186828206000000199650279000000206629648000000200000000000000168244067000000217578962000000211239055000000220067129000000205840740000000206036476000000200000000000000176728421000000207947555000000219608732000000183782100000000200000000000000202363185000000198431228000000203062825000000197426346000000193987117000000232206677000000208972722000000198960032000000209124545000000197476058000000176598635000000238524876000000204844781000000200000000000000180119301000000200781972000000208814325000000208968421000000185719087000000193908343000000254991610000000188802707000000200366271000000175160581000000221518759000000203163116000000182484392000000210719703000000209026449000000191033990000000188890950000000172298523000000231479705000000198041905000000198464534000000196549773000000196715587000000188703360000000204794850000000213510886000000221642452000000234476013000000195856559000000226337279000000223587013000000215276342000000205574002000000135754140000000213953517000000215959125000000241992403000000237252790000000175089559000000153886480000000151885105000000272930667000000202636017000000101349384000000165580386000000206693754000000175137460000000219296712000000294297028000000132393268000000109843403000000268851519000000260639043000000133186873000000223960231000000171686760000000202490540000000121674978000000118099955000000300000000000000
def horner:ℕ -> ℕ -> ℂ -> ℂ
  | 0,_,_ => 0
  | n+1,c,z => (((c % 1000000000000000:ℕ):ℂ)-200000000000000)/100000000000000 +
      z^3 * horner n (c/1000000000000000) z
def P (z:ℂ):=z * horner 300 coeffs z
lemma hol (n c:ℕ):Differentiable ℂ (horner n c):=by
  induction n generalizing c with
  | zero =>
    change Differentiable ℂ (fun _:ℂ => (0:ℂ))
    exact differentiable_const _
  | succ n ih =>
    exact (differentiable_const _).add ((differentiable_id.pow 3).mul (ih (c/1000000000000000)))
lemma holP:Differentiable ℂ P:=differentiable_id.mul (hol 300 coeffs)
lemma normP:deriv P 0=1:=by
  have hd:=(hasDerivAt_id (0:ℂ)).mul ((hol 300 coeffs 0).hasDerivAt)
  change deriv (id * horner 300 coeffs) 0=1
  rw[hd.deriv]
  have hc:coeffs % 1000000000000000=300000000000000:=by decide +kernel
  change 1 * ((((coeffs % 1000000000000000:ℕ):ℂ)-200000000000000)/100000000000000 +
      (0:ℂ)^3 * horner 299 (coeffs/1000000000000000) 0) + 0 * _=1
  rw[hc,zero_pow (by decide:3 ≠ 0),zero_mul,zero_mul,add_zero,add_zero]
  norm_num
theorem of_polynomial {F:ℂ -> ℂ} (hf:DifferentiableOn ℂ F (ball 0 1))
    (hn:deriv F 0=1) (hc:FaceTest F P (471835/1000000)) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=
  of_faces hf hn holP normP hc
end
end BlochBridge

namespace BlochBridge
lemma cinv {f:ℂ -> ℂ} {s:Set ℂ} (hs:IsCompact s) (hf:ContinuousOn f s)
    (hi:InjOn f s):ContinuousOn (Function.invFunOn f s) (f '' s):=by
  rw[continuousOn_iff_isClosed]
  intro t ht
  refine⟨f '' (t ∩ s),((hs.inter_left ht).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed,?_⟩
  ext y
  simp only[mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hy,h⟩
    obtain⟨hu,he⟩:=Function.invFunOn_pos h
    exact⟨⟨_,⟨hy,hu⟩,he⟩,h⟩
  · rintro ⟨⟨u,⟨hu,h⟩,rfl⟩,hy⟩
    exact⟨by rwa [hi.leftInvOn_invFunOn h],hy⟩
/-- 在同一紧集的各副本中，原函数的像全等。 -/
def Tiles (F:ℂ -> ℂ) (T:Set ℂ) (v:Fin 3 -> ℂ):Prop:=
  ∀ z ∈ ball (0:ℂ) 1,∃ (g:ℂ -> ℂ) (o:ℂ) (d:Fin 3 -> ℂ) (u:ℂ),
    u ∈ T ∧ g u=z ∧ MapsTo g T (ball 0 1) ∧ ContinuousOn g T ∧
    (∀ x ∈ T,∀ y ∈ T,dist (g x) (g y) <= 2 * dist x y) ∧
    (∀ x ∈ T,∀ y ∈ T,dist (F (g x)) (F (g y))=dist (F x) (F y)) ∧
    (F ∘ g) '' T=convexHull ℝ (F '' range (g ∘ v)) ∧
    (∀ i,F (g (v i))-o=A • d i) ∧
    (∀ i,‖d i‖=1) ∧
    (∀ i j,inner ℝ (d i) (d j)=if i=j then 1 else -1/2) ∧
    (∑ i,inner ℝ (d i) (P (g (v i)))) <= 3*(471835/1000000) ∧
    ∀ i,deriv F (g (v i))=0
theorem of_tiles {F:ℂ -> ℂ} (hf:DifferentiableOn ℂ F (ball 0 1))
    (hn:deriv F 0=1) {T:Set ℂ} (hc:IsCompact T) (ht:T ⊆ ball 0 1)
    (hi:InjOn F T) {v:Fin 3 -> ℂ} (hv:∀ i,v i ∈ T) (hh:Tiles F T v) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=by
  apply of_polynomial hf hn
  intro ε he
  have c:=hf.continuousOn.mono ht
  have cp:=(isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous
    holP.continuous.continuousOn
  obtain⟨b,hb,bh⟩:=Metric.uniformContinuousOn_iff.mp cp ε he
  have cf:=(hc.image_of_continuousOn c).uniformContinuousOn_of_continuous (cinv hc c hi)
  obtain⟨r,hr,rh⟩:=Metric.uniformContinuousOn_iff.mp cf (b/2) (half_pos hb)
  obtain⟨R,hR⟩:=hc.exists_bound_of_continuousOn c
  have hR0:=(norm_nonneg _).trans (hR _ (hv 0))
  have hR':0 < R+R+1:=by linarith
  refine⟨r/(R+R+1),div_pos hr hR',?_⟩
  intro z hz
  obtain⟨g,o,d,u,hu,rfl,hg,cg,gl,ge,gh,gd,gn,gp,gs,gc⟩:=hh z hz
  let H:=F ∘ g
  let J:=Function.invFunOn H T
  have ch:ContinuousOn H T:=hf.continuousOn.comp cg hg
  have ih:InjOn H T:=by
    intro x hx y hy hxy
    apply hi hx hy
    rw[← dist_eq_zero,← ge x hx y hy]
    exact dist_eq_zero.mpr hxy
  have cj:ContinuousOn J (H '' T):=cinv hc ch ih
  have jh:LeftInvOn J H T:=ih.leftInvOn_invFunOn
  refine⟨o,g ∘ v,d,gh ▸ (show F (g u) ∈ (F ∘ g) '' T from ⟨_,hu,rfl⟩),gd,gn,gp,gs,?_⟩
  intro i
  let L (t:ℝ):=H u + t • (H (v i) - H u)
  have lm:MapsTo L (Icc 0 1) (H '' T):=by
    have cv:Convex ℝ (H '' T):=by rw[show H=F ∘ g from rfl,gh]; exact convex_convexHull _ _
    exact fun t h => cv.add_smul_sub_mem (mem_image_of_mem _ hu) (mem_image_of_mem _ (hv i)) h
  have jm:MapsTo (J ∘ L) (Icc 0 1) T:=fun _ h => (Function.invFunOn_pos (lm h)).1
  have cp':ContinuousOn (g ∘ J ∘ L) (Icc 0 1):=
    cg.comp (cj.comp (by unfold L; fun_prop) lm) jm
  refine⟨gc i,(g ∘ J ∘ L) '' Icc 0 1,isPreconnected_Icc.image _ cp',?_,?_,?_,?_⟩
  · refine⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    simp only[Function.comp_apply,L,zero_smul,add_zero,jh hu]
  · refine⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
    simp only[Function.comp_apply,L,one_smul,add_sub_cancel,jh (hv i)]
  · exact image_subset_iff.mpr (hg.comp jm)
  rintro _ ⟨a,ha,rfl⟩
  have ha':J (L a) ∈ T:=jm ha
  have hl:H (J (L a))=L a:=(Function.invFunOn_pos (lm ha)).2
  refine⟨a,ha.1,ha.2,?_,?_⟩
  · change H (J (L a)) - H u=a • (H (v i) - H u)
    rw[hl]; unfold L; abel
  intro h
  have hs:dist (F (J (L a))) (F (v i)) < r:=by
    rw[← ge _ ha' _ (hv i)]
    change dist (H (J (L a))) (H (v i)) < r
    rw[hl,dist_eq_norm,show L a - H (v i)=(1-a) • (H u - H (v i)) by
      unfold L; rw[sub_smul,one_smul,smul_sub,smul_sub]; abel,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
    have hm:‖H u - H (v i)‖ <= R+R+1:=by
      rw[← dist_eq_norm]
      change dist (F (g u)) (F (g (v i))) <= _
      rw[ge _ hu _ (hv i),dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith[hR u hu,hR _ (hv i)])
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha.2))
    exact (lt_div_iff₀ hR').mp (by linarith)
  have hd:=rh _ (mem_image_of_mem F ha') _ (mem_image_of_mem F (hv i)) hs
  rw[hi.leftInvOn_invFunOn ha',hi.leftInvOn_invFunOn (hv i)] at hd
  rw[← dist_eq_norm]
  exact bh _ (ball_subset_closedBall (hg ha')) _ (ball_subset_closedBall (hg (hv i)))
    ((gl _ ha' _ (hv i)).trans_lt (by linarith))
end BlochBridge

namespace BlochBridge
lemma triangle {S:Set ℂ} (hc:IsCompact S) (h0:(0:ℂ) ∈ interior S)
    (v:Fin 3 -> ℂ) (hv:∀ i,‖v i‖=1) (hs:v 0 + v 1 + v 2=0)
    (hp:∀ i j,inner ℝ (v i) (v j)=if i=j then 1 else -1/2)
    (hb:∀ x ∈ S,x ∉ interior S -> ‖x‖ <= 1 ∧ ∃ i,inner ℝ (v i) x = -1/2)
    (hf:∀ x,∑ i,((1+2*inner ℝ (v i) x)/3) • v i=x) :
    S=convexHull ℝ (range v):=by
  have hsum (x:ℂ):inner ℝ (v 0) x + inner ℝ (v 1) x + inner ℝ (v 2) x=0:=by
    rw[← inner_add_left,← inner_add_left,hs,inner_zero_left]
  apply Subset.antisymm
  · have hmin (i:Fin 3) (y:ℂ) (hy:y ∈ S):-1/2 <= inner ℝ (v i) y:=by
      obtain⟨x,hx,hm⟩:=hc.exists_isMinOn ⟨y,hy⟩
        (show ContinuousOn (fun x => inner ℝ (v i) x) S by fun_prop)
      have hn:x ∉ interior S:=by
        intro he
        obtain⟨r,hr,hh⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
        have h:x-(r/2) • v i ∈ ball x r:=by
          rw[mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
            Real.norm_of_nonneg (by positivity),hv]
          linarith
        have hl:inner ℝ (v i) x <= inner ℝ (v i) (x-(r/2) • v i):=hm (hh h)
        rw[inner_sub_right,real_inner_smul_right,hp,if_pos rfl] at hl
        linarith
      obtain⟨hn',j,hj⟩:=hb x hx hn
      have hu (k:Fin 3):inner ℝ (v k) x <= 1:=
        (real_inner_le_norm _ _).trans (by rw[hv,one_mul]; exact hn')
      refine le_trans ?_ (show inner ℝ (v i) x <= inner ℝ (v i) y from hm hy)
      have ht:=hsum x
      fin_cases i <;> fin_cases j <;> dsimp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] at hj ⊢ <;> linarith[hu 0,hu 1,hu 2]
    intro x hx
    refine mem_convexHull_of_exists_fintype (fun i => (1+2*inner ℝ (v i) x)/3)
      v (fun i => by linarith[hmin i x hx]) ?_ (fun i => mem_range_self i) (hf x)
    rw[Fin.sum_univ_three]
    linarith[hsum x]
  · intro x hx
    have hx' (i:Fin 3):-1/2 <= inner ℝ (v i) x:=by
      let l:ℂ →ₗ[ℝ] ℝ:=innerₗ ℂ (v i)
      have hh:range v ⊆ {y | -1/2 <= l y}:=by
        rintro _ ⟨j,rfl⟩
        change -1/2 <= inner ℝ (v i) (v j)
        rw[hp]; split <;> norm_num
      exact convexHull_min hh (convex_halfSpace_ge l.isLinear (-1/2)) hx
    let f:=fun a:ℝ => a • x
    have hm:f '' Ico 0 1 ⊆ interior S:=by
      apply (isPreconnected_Ico.image f (by unfold f; fun_prop)).subset_of_closure_inter_subset
        isOpen_interior
      · exact⟨_,⟨0,left_mem_Ico.mpr zero_lt_one,rfl⟩,by simpa [f] using h0⟩
      rintro _ ⟨hs',a,ha,rfl⟩
      have ht:f a ∈ S:=closure_minimal interior_subset hc.isClosed hs'
      by_contra hn
      obtain⟨i,hi⟩:=(hb _ ht hn).2
      unfold f at hi
      rw[real_inner_smul_right] at hi
      linarith[mul_le_mul_of_nonneg_left (hx' i) ha.1,ha.2]
    have h:closure (Ico (0:ℝ) 1) ⊆ f ⁻¹' S:=
      closure_minimal (fun a ha => (show f a ∈ S from interior_subset (hm ⟨a,ha,rfl⟩)))
        (hc.isClosed.preimage (by unfold f; fun_prop))
    rw[closure_Ico (by norm_num:(0:ℝ) ≠ 1)] at h
    have ht:f 1 ∈ S:=h (right_mem_Icc.mpr zero_le_one)
    simpa [f] using ht
end BlochBridge

namespace BlochBridge
open Complex
/-- 沿弦使用 Rolle 定理。弦的开段在开圆盘里，因此不需要端点处可微。 -/
lemma chord {f:ℂ -> ℂ} (hc:ContinuousOn f (closedBall 0 1))
    {c:ℝ} (hp:0 < c)
    (hd:∀ z ∈ ball (0:ℂ) 1,HasDerivAt f ((c:ℂ)*(1-z^3)^(-2/3:ℂ)) z) :
    InjOn f (closedBall 0 1):=by
  intro x hx y hy he
  by_contra hn
  let L (z:ℂ):=x+z*(y-x)
  let R (t:ℝ):=(f (L t) / (y-x)).re
  have cr:ContinuousOn R (Icc 0 1):=by
    apply Complex.continuous_re.comp_continuousOn
    apply ContinuousOn.div_const
    apply hc.comp (show ContinuousOn (fun t:ℝ => L t) (Icc 0 1) by unfold L; fun_prop)
    intro t ht
    exact (convex_closedBall (0:ℂ) 1).add_smul_sub_mem hx hy ht
  have re:R 0=R 1:=by simp[R,L,he]
  have dh (t:ℝ) (ht:t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt R ((c:ℂ)*(1-L t^3)^(-2/3:ℂ)).re t:=by
    have hl:L t ∈ ball (0:ℂ) 1:=by
      have hu:=combo_mem_ball_of_ne hx hy hn (sub_pos.mpr ht.2) ht.1
        (show 1-t+t=1 by ring)
      rwa [show (1-t) • x+t • y=L t by
        simp only[L,Complex.real_smul,ofReal_sub,ofReal_one];ring] at hu
    have dl:HasDerivAt L (y-x) (t:ℂ):=by
      simpa only[L,one_mul] using!
        ((hasDerivAt_id (t:ℂ)).mul_const (y-x)).const_add x
    have dr:=((hd _ hl).comp _ dl).div_const (y-x)
    rw[mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hn))] at dr
    exact dr.real_of_complex
  obtain⟨t,ht,hh⟩:=exists_hasDerivAt_eq_zero zero_lt_one cr re dh
  have hl:L t ∈ ball (0:ℂ) 1:=by
    have hu:=combo_mem_ball_of_ne hx hy hn (sub_pos.mpr ht.2) ht.1
      (show 1-t+t=1 by ring)
    rwa [show (1-t) • x+t • y=L t by
      simp only[L,Complex.real_smul,ofReal_sub,ofReal_one];ring] at hu
  let w:ℂ:=1-L t^3
  have hw:0 < w.re:=by
    rw[show w=1-L t^3 from rfl,sub_re,one_re,sub_pos]
    exact (re_le_norm _).trans_lt (by rw[norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hl) (by decide))
  have ha:=abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have hw':w ≠ 0:=by intro h; rw[h,zero_re] at hw; exact lt_irrefl _ hw
  change ((c:ℂ)*w^(-2/3:ℂ)).re=0 at hh
  rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,cpow_def_of_ne_zero hw',exp_re] at hh
  refine (mul_pos hp (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_))).ne' hh
  rw[show (-2/3:ℂ)=((-2/3:ℝ):ℂ) by push_cast; rfl]
  simp only[mul_im,ofReal_re,ofReal_im,log_im,mul_zero,zero_add,mem_Ioo]
  constructor <;> linarith[Real.pi_pos]
end BlochBridge

namespace BlochBridge
noncomputable section
def mag (c:ℕ):=
  if 200000000000000 <= c % 1000000000000000 then c % 1000000000000000 - 200000000000000
  else 200000000000000 - c % 1000000000000000
def mass:ℕ -> ℕ -> ℕ
 | 0,_ => 0
 | n+1,c => mag c + mass n (c/1000000000000000)
def cost:ℕ -> ℕ -> ℕ
 | 0,_ => 0
 | n+1,c => 3 * mass n (c/1000000000000000) + cost n (c/1000000000000000)
lemma mag_eq (c:ℕ):‖(((c % 1000000000000000:ℕ):ℂ)-200000000000000)/100000000000000‖ =
    (mag c:ℝ)/100000000000000:=by
  have h (x:ℕ):‖((x:ℂ)-(↑(200000000000000:ℕ):ℂ))/(↑(100000000000000:ℕ):ℂ)‖ =
      ((if 200000000000000 <= x then x - 200000000000000 else 200000000000000 - x:ℕ):ℝ)/100000000000000:=by
    rw[norm_div,Complex.norm_natCast]
    split
    · rename_i hx
      rw[← Nat.cast_sub hx,Complex.norm_natCast]
      rfl
    · rename_i hx
      rw[norm_sub_rev,← Nat.cast_sub (le_of_not_ge hx),Complex.norm_natCast]
      rfl
  simpa only[mag,Nat.cast_ofNat] using h (c % 1000000000000000)
lemma pcube (x y:ℂ) (hx:‖x‖ <= 1) (hy:‖y‖ <= 1) :
    ‖x^3-y^3‖ <= 3*‖x-y‖:=by
  rw[show x^3-y^3=(x*x+x*y+y*y)*(x-y) by ring,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h (x y:ℂ) (hx:‖x‖ <= 1) (hy:‖y‖ <= 1):‖x*y‖ <= 1:=by
    rw[norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  linarith[norm_add_le (x*x+x*y) (y*y),norm_add_le (x*x) (x*y),h x x hx hx,h x y hx hy,h y y hy hy]
lemma prodDiff (x y u v:ℂ):‖x*u-y*v‖ <= ‖x-y‖*‖u‖+‖y‖*‖u-v‖:=by
  rw[show x*u-y*v=(x-y)*u+y*(u-v) by ring,←norm_mul,←norm_mul]
  exact norm_add_le _ _
lemma hbound (n c:ℕ) (x y:ℂ) (hx:‖x‖ <= 1) (hy:‖y‖ <= 1) :
    ‖horner n c x‖ <= (mass n c:ℝ)/100000000000000 ∧
    ‖horner n c x-horner n c y‖ <= (cost n c:ℝ)/100000000000000*‖x-y‖:=by
  induction n generalizing c with
  | zero => simp[horner,mass,cost]
  | succ n ih =>
    obtain⟨hu,hv⟩:=ih (c/1000000000000000)
    rw[horner,horner,mass,cost]
    push_cast
    have h3 (z:ℂ) (hz:‖z‖ <= 1):‖z^3‖ <= 1:=by
      rw[norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    constructor
    · apply (norm_add_le _ _).trans
      rw[mag_eq,norm_mul,add_div]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (h3 _ hx)).trans hu)
    rw[add_sub_add_left_eq_sub]
    apply (prodDiff _ _ _ _).trans
    have hu':=mul_le_mul (pcube x y hx hy) hu (norm_nonneg _) (by positivity)
    have hv':=(mul_le_of_le_one_left (norm_nonneg _) (h3 _ hy)).trans hv
    linarith
end
end BlochBridge
namespace BlochBridge
noncomputable section
open Complex
-- 在单位圆上展开导数模平方。tr 是系数乘积的上三角和，dt 沿对角线汇总同次幂，再取绝对值。
def sh (c:ℕ):=c/1000000000000000
def ac (c m:ℕ):ℤ:=(m:ℤ)*((↑(c%1000000000000000):ℤ)-200000000000000)
def dv:ℕ -> ℕ -> ℕ -> ℂ -> ℂ
 | 0,_,_,_ => 0
 | n+1,c,m,z => (ac c m:ℂ) + z*dv n (sh c) (m+3) z
def tr:ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℂ -> ℂ
 | 0,_,_,_,_,_ => 0
 | n+1,c,m,d,k,z => (ac c m:ℂ)*dv (n+1) d k z + tr n (sh c) (m+3) (sh d) (k+3) z
def dt:ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℤ
 | 0,_,_,_,_ => 0
 | n+1,c,m,d,k => ac c m*ac d k+dt n (sh c) (m+3) (sh d) (k+3)
def bd:ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ
 | 0,_,_,_,_ => 0
 | n+1,c,m,d,k => (dt (n+1) c m d k).natAbs + bd n c m (sh d) (k+3)
lemma trEq (n c m d k:ℕ) (z:ℂ) :
    tr (n+1) c m d k z=(dt (n+1) c m d k:ℂ)+z*tr n c m (sh d) (k+3) z:=by
  induction n generalizing c m d k with
  | zero => simp[tr,dv,dt]
  | succ n ih =>
    rw[tr,dt,dv,ih]
    conv_rhs => rw[tr]
    push_cast; ring
lemma trBound (n c m d k:ℕ) (z:ℂ) (hz:‖z‖=1) :
    ‖tr n c m d k z‖ <= bd n c m d k:=by
  induction n generalizing d k with
  | zero => simp[tr,bd]
  | succ n ih =>
    rw[trEq,bd,Nat.cast_add]
    apply (norm_add_le _ _).trans
    rw[norm_mul,hz,one_mul,Complex.norm_intCast]
    exact add_le_add (by simp) (ih _ _)
lemma dvBound (n c m:ℕ) (z:ℂ) (hz:‖z‖=1) :
    ‖dv n c m z‖^2 <= 2*(tr n c m c m z).re:=by
  induction n generalizing c m with
  | zero => simp[dv,tr]
  | succ n ih =>
    rw[tr,dv,norm_add_sq_real,norm_mul,hz,one_mul,Complex.norm_intCast,
       add_re,mul_re,intCast_re,intCast_im,zero_mul,sub_zero,add_re,intCast_re,sq_abs]
    have hi (a:ℤ) (v:ℂ):inner ℝ (a:ℂ) v=(a:ℝ)*v.re:=by
      simp[mul_comm]
    rw[hi]
    linarith[ih (sh c) (m+3),sq_nonneg (ac c m:ℝ)]
lemma dvCorrect (n c m:ℕ) (z:ℂ) :
    HasDerivAt (fun x => x^(m+1)*horner n c x)
      (z^m*dv n c (m+1) (z^3)/100000000000000) z:=by
  induction n generalizing c m with
  | zero => simp[dv,horner]; exact hasDerivAt_const _ _
  | succ n ih =>
    let a:ℂ:=((↑(c%1000000000000000):ℂ)-200000000000000)/100000000000000
    have h:=((hasDerivAt_pow (m+1) z).mul_const a).add (ih (sh c) (m+3))
    have he:(fun x:ℂ => x^(m+1)*horner (n+1) c x) =
        fun x => x^(m+1)*a + x^(m+3+1)*horner n (sh c) x:=by
      funext x
      rw[horner,show m+3+1=m+1+3 by omega,pow_add x (m+1)]
      unfold a sh; ring
    rw[he]
    apply h.congr_deriv
    rw[dv,Nat.add_sub_cancel,show m+3+1=m+1+3 by omega,pow_add z m]
    unfold a ac
    simp only[Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_one]
    ring
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem certDv:2*bd 300 coeffs 1 coeffs 1 <= (2650*100000000000000)^2:=by decide +kernel
lemma plips (x y:ℂ) (hx:‖x‖ <= 1) (hy:‖y‖ <= 1) :
    ‖P x-P y‖ <= 2650*‖x-y‖:=by
  refine (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => holP u) ?_ (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=closedBall (0:ℂ) 1) isBounded_closedBall
    (holP.deriv.diffContOnCl) _ (subset_closure hz)
  rw[frontier_closedBall _ (by norm_num:(1:ℝ) ≠ 0)]
  intro u hu
  have hu':‖u^3‖=1:=by rw[norm_pow,mem_sphere_zero_iff_norm.mp hu,one_pow]
  have hl (n c:ℕ) (hh:2*bd n c 1 c 1 <= (2650*100000000000000)^2) :
      ‖dv n c 1 (u^3)‖ <= 2650*100000000000000:=by
    apply le_of_sq_le_sq _ (by positivity)
    have hc:2*(bd n c 1 c 1:ℝ) <= (2650*100000000000000)^2:=by exact_mod_cast hh
    exact (dvBound n c 1 _ hu').trans ((mul_le_mul_of_nonneg_left
      ((re_le_norm _).trans (trBound _ _ _ _ _ _ hu')) (by norm_num:(0:ℝ) <= 2)).trans hc)
  have hd:HasDerivAt P (dv 300 coeffs 1 (u^3)/100000000000000) u:=by
    simpa only[zero_add,pow_one,pow_zero,one_mul,P] using! dvCorrect 300 coeffs 0 u
  rw[hd.deriv,norm_div,show ‖(100000000000000:ℂ)‖=100000000000000 by norm_num,
    div_le_iff₀ (by norm_num)]
  exact hl _ _ certDv
end
end BlochBridge
namespace BlochBridge
lemma outer {c:ℂ} {v d:Fin 3 -> ℂ}
    (hc:‖c‖ <= 1) (hh:1-‖c‖^2 <= 17/100000)
    (hv:∀ i,‖v i‖ <= 1)
    (hn:∀ i,‖d i‖=1) (hd:d 0+d 1+d 2=0)
    {s:ℝ} (hs:0 <= s) (ht:s <= 37/100)
    (h:∀ i,(1-s)*‖v i-c‖^2=s*(1-‖v i‖^2)*(1-‖c‖^2)) :
    (∑ i,inner ℝ (d i) (P (v i))) <= 3*(471835/1000000):=by
  let b:=1-s*‖c‖^2
  have hc':‖c‖^2 <= 1:=pow_le_one₀ (norm_nonneg _) hc
  have hb:63/100 <= b:=by dsimp[b]; nlinarith
  have bp:0 < b:=by linarith
  have ht':s <= b^2:=by nlinarith
  let m:=(1-s)/b
  have hm:0 <= m:=div_nonneg (by linarith) bp.le
  have hm':m <= 1:=by
    rw[show m=(1-s)/b from rfl,div_le_iff₀ bp]
    dsimp[b]
    nlinarith
  have hw:‖m • c‖ <= 1:=by
    rw[norm_smul,Real.norm_of_nonneg hm]
    exact mul_le_one₀ hm' (norm_nonneg _) hc
  have hi (i:Fin 3):inner ℝ (d i) (P (v i) - P (m • c)) <= 471835/1000000:=by
    have he:b^2 * ‖v i - m • c‖^2=s*(1-‖c‖^2)^2:=by
      have hh:=h i
      rw[norm_sub_sq_real] at hh
      rw[norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hm]
      dsimp only[m]
      field_simp
      dsimp only[b]
      linear_combination (1-s*‖c‖^2)*hh
    have hle:‖v i - m • c‖ <= 1-‖c‖^2:=by
      apply le_of_sq_le_sq _ (sub_nonneg.mpr hc')
      apply le_of_mul_le_mul_left _ (pow_pos bp 2)
      rw[he]
      exact mul_le_mul_of_nonneg_right ht' (sq_nonneg _)
    apply (real_inner_le_norm _ _).trans
    rw[hn,one_mul]
    exact (plips _ _ (hv i) hw).trans (by linarith)
  have ho:inner ℝ (d 0) (P (m • c)) + inner ℝ (d 1) (P (m • c)) +
      inner ℝ (d 2) (P (m • c))=0:=by
    rw[← inner_add_left,← inner_add_left,hd,inner_zero_left]
  simp only[inner_sub_right] at hi
  rw[Fin.sum_univ_three]
  linarith[hi 0,hi 1,hi 2]
end BlochBridge

end
open Metric Set Filter
open scoped Topology
namespace BlochAG
open Complex hiding sqrt Gamma
noncomputable section
lemma jnorm (i:Fin 3):‖j4 i‖=1:=by
  have h:=j6 i
  rw[← Complex.sq_norm] at h
  nlinarith[norm_nonneg (j4 i)]
lemma jmem (i:Fin 3):j5 i ∈ T0:=by
  have h:zp (j4 i)=j5 i:=by fin_cases i; exact Qu.1; exact Qu.2.1; exact Qu.2.2
  rw[← h]
  exact Kf.1 (mem_closedBall_zero_iff.mpr (jnorm i).le)
lemma ip (x y:ℂ):inner ℝ x y=x.re*y.re + x.im*y.im:=by
  rw[real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  simp only[← sq,Complex.sq_norm,normSq_apply,sub_re,sub_im]
  ring
lemma jform:j4 1=⟨-1/2,-Real.sqrt 3/2⟩:=by
  change ω^2=_
  rw[← ql]
  apply Complex.ext <;> simp[ω,Y] <;> ring
lemma jip (i k:Fin 3):inner ℝ (j4 i) (j4 k)=if i=k then 1 else -1/2:=by
  rw[ip]
  fin_cases i <;> fin_cases k <;> simp only[j4,← ql] <;>
    norm_num[ω,show (⟨2,by decide⟩:Fin 3)=2 by rfl,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide] <;> nlinarith[qc]
lemma jside (i:Fin 3) (x:ℂ) (he:qX i x=x):inner ℝ (j4 i) x = -1/2:=by
  have hr:=congrArg Complex.re he
  have hi:=congrArg Complex.im he
  rw[ip]
  fin_cases i <;> simp only[qX,← ql,j4,sub_re,sub_im,one_re,one_im,neg_re,neg_im,
    mul_re,mul_im,conj_re,conj_im] at hr hi ⊢ <;> (try simp only[ω] at hr hi ⊢) <;> linarith
lemma jspan (z:ℂ):∑ i,((1+2*inner ℝ (j4 i) z)/3) • j4 i=z:=by
  rw[Fin.sum_univ_three,jform]
  simp only[ip,show j4 0=1 from rfl,show j4 2=ω from rfl,ω]
  apply Complex.ext <;> simp only[smul_re,smul_im,add_re,add_im,one_re,one_im,smul_eq_mul]
  · ring
  · linear_combination z.im/3 * qc
def Yh (x:ℂ):=Kn x / (zd:ℂ)
lemma injbase:InjOn Kn T0:=by
  have inj:=BlochBridge.chord Qo ze (fun z hz => (z5 z (Or.inl hz)).const_mul (zc:ℂ))
  intro x hx y hy h
  have hh:=inj (Kh hx) (Kh hy) h
  exact (Ki hx).symm.trans ((congrArg zp hh).trans (Ki hy))
lemma yopen {x:ℂ} (hx:x ∈ qU):Yh x ∈ interior (Yh '' T0):=by
  have hc:DifferentiableOn ℂ Yh qU:=Kp.div_const _
  have h:=(hc.analyticOnNhd Q5 x hx).eventually_constant_or_nhds_le_map_nhds
  apply mem_interior_iff_mem_nhds.mpr
  apply (h.resolve_left ?_) (image_mem_map (mem_of_superset (Q5.mem_nhds hx) qW))
  intro hl
  have he:=(hc.analyticOnNhd Q5).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v:=Yh x)) Q3 hx hl
  have h0:Yh =ᶠ[𝓝 (0:ℂ)] fun _ => Yh x:=
    eventually_of_mem (Q5.mem_nhds qV) fun _ hz => he hz
  have hd:=h0.deriv_eq
  rw[deriv_const,show deriv Yh 0=deriv Kn 0 / (zd:ℂ) from deriv_div_const _,Kq] at hd
  exact (div_ne_zero one_ne_zero (ofReal_ne_zero.mpr zf.ne')) hd
lemma yimage:Yh '' T0=convexHull ℝ (range j4):=by
  have h0:Kg 0=0:=by simpa only[Qr] using Kj (mem_closedBall_self zero_le_one)
  have h00:Yh 0=0:=by simp[Yh,Kn,h0,zr,zq]
  have hc:ContinuousOn Yh T0:=Ko.div_const _
  refine BlochBridge.triangle (kA.image_of_continuousOn hc)
    (by exact h00 ▸ yopen qV) j4 jnorm (by change 1+ω^2+ω=0; linear_combination qi) jip ?_ jspan
  rintro _ ⟨x,hx,rfl⟩ hn
  have he:∃ i,W (x-qH i)=R2:=by
    by_contra! h
    exact hn (yopen ⟨hx.1,fun i => lt_of_le_of_ne (hx.2 i) (Ne.symm (h i))⟩)
  obtain⟨i,hi⟩:=he
  refine⟨?_,i,jside _ _ (KC i hx hi)⟩
  unfold Yh
  rw[norm_div,Complex.norm_of_nonneg zf.le,div_le_iff₀ zf,one_mul]
  exact Ku (Kh hx)
lemma base_ag (w:List (Fin 3)) {x:ℂ} (hx:x ∈ T0) :
    KF (jr w x)=(zd:ℂ) * js w (Yh x):=by
  have h:jr w.reverse (jr w x) ∈ T0:=by rw[jw w hx.1]; exact hx
  rw[KH (jv w hx.1) h,jw w hx.1,List.reverse_reverse]
  rfl
lemma inj_ag:InjOn KF T0:=by
  have he (x:ℂ) (hx:x ∈ T0):KF x=Kn x:=by
    change KF (jr [] x)=_
    rw[base_ag [] hx,js,Yh,mul_div_cancel₀ _ (ofReal_ne_zero.mpr zf.ne')]
  intro x hx y hy hh
  apply injbase hx hy
  rwa [← he x hx,← he y hy]
lemma short_ag (w:List (Fin 3)) (x:ℂ) (hx:x ∈ T0) (y:ℂ) (hy:y ∈ T0) :
    dist (jr w x) (jr w y) <= 2*dist x y:=by
  have bd (z:ℂ) (hz:z ∈ T0):1/2 <= 1-W z:=by
    rw[← Complex.sq_norm]
    have h:=pow_le_pow_left₀ (norm_nonneg _) (jT hz) 2
    nlinarith[qo,qc]
  have he:=jy w hx.1 hy.1
  have a:=qm (jv w hx.1)
  have b:=qm (jv w hy.1)
  have x0:=bd x hx
  have y0:=bd y hy
  have h1:(1-W (jr w x))*(1-W (jr w y)) ≠ 0:=mul_ne_zero (by linarith) (by linarith)
  have h2:(1-W x)*(1-W y) ≠ 0:=mul_ne_zero (by linarith) (by linarith)
  rw[qR,qR,div_eq_div_iff h1 h2] at he
  have e:=mul_le_mul_of_nonneg_left
    (mul_le_mul (bd x hx) (bd y hy) (by norm_num) (by linarith[bd x hx])) (normSq_nonneg (jr w x-jr w y))
  have f:=mul_le_mul_of_nonneg_left (mul_le_one₀
    (sub_le_self 1 (normSq_nonneg (jr w x))) (by linarith:0 <= 1-W (jr w y))
    (sub_le_self 1 (normSq_nonneg (jr w y)))) (normSq_nonneg (x-y))
  rw[dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw[mul_pow,Complex.sq_norm,Complex.sq_norm]
  linarith only[he,e,f]
end
end BlochAG
namespace BlochAG
open Complex hiding sqrt Gamma
noncomputable section
def dir (w:List (Fin 3)) (i:Fin 3):=js w (j4 i) - js w 0
def score (w:List (Fin 3)):=∑ i,inner ℝ (dir w i) (BlochBridge.P (jr w (j5 i)))
lemma js_dist (w:List (Fin 3)) (x y:ℂ):‖js w x - js w y‖=‖x-y‖:=by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h:‖KP a‖=1:=by
      fin_cases a <;> simp[KP,norm_pow,qk]
    rw[js,js,KR,KR,add_sub_add_right_eq_sub,← mul_sub,← map_sub,norm_mul,h,one_mul,norm_conj,ih]
lemma dirnorm (w:List (Fin 3)) (i:Fin 3):‖dir w i‖=1:=by
  rw[dir,js_dist,sub_zero,jnorm]
lemma dirip (w:List (Fin 3)) (i k:Fin 3) :
    inner ℝ (dir w i) (dir w k)=if i=k then 1 else -1/2:=by
  have e:=norm_sub_sq_real (dir w i) (dir w k)
  have t:dir w i - dir w k=js w (j4 i) - js w (j4 k):=sub_sub_sub_cancel_right _ _ _
  rw[dirnorm,dirnorm,t,js_dist,norm_sub_sq_real,jnorm,jnorm,jip] at e
  linarith
lemma aimage (w:List (Fin 3)) :
    (KF ∘ jr w) '' T0=convexHull ℝ (KF '' range (jr w ∘ j5)):=by
  let φ (z:ℂ):=(zd:ℂ)*js w z
  have hp:∃ f:ℂ →ᵃ[ℝ] ℂ,∀ z,f z=φ z:=by
    let l:ℂ →ₗ[ℝ] ℂ:=
      { toFun:=fun z => φ z - φ 0
        map_add':=by
          intro x y
          rcases Nat.mod_two_eq_zero_or_one w.length with h|h
          · obtain⟨a,b,_,ha⟩:=(KT w).1 h
            simp only[φ,ha]; ring
          · obtain⟨a,b,_,ha⟩:=(KT w).2 h
            simp only[φ,ha,map_zero,map_add]; ring
        map_smul':=by
          intro c x
          change φ (c • x)-φ 0=c • (φ x-φ 0)
          rcases Nat.mod_two_eq_zero_or_one w.length with h|h
          · obtain⟨a,b,_,ha⟩:=(KT w).1 h
            simp only[φ,ha,Complex.real_smul]; ring
          · obtain⟨a,b,_,ha⟩:=(KT w).2 h
            simp only[φ,ha,map_zero,Complex.real_smul,map_mul,conj_ofReal]; ring }
    refine⟨(AffineEquiv.constVAdd ℝ ℂ (φ 0)).toAffineMap.comp l.toAffineMap,fun z => ?_⟩
    change φ 0 + (φ z - φ 0)=φ z
    abel
  obtain⟨f,hf⟩:=hp
  have h:EqOn (KF ∘ jr w) (f ∘ Yh) T0:=fun x hx =>
    (base_ag w hx).trans (hf (Yh x)).symm
  have hv:KF ∘ (jr w ∘ j5)=f ∘ j4:=by
    funext i
    change (KF ∘ jr w) (j5 i)=_
    rw[h (jmem i),Function.comp_apply,Yh,KB]
    rfl
  rw[h.image_eq,Set.image_comp,yimage,f.image_convexHull,← Set.range_comp,
    ← Set.range_comp,hv]
lemma of_score (h:∀ w,score w <= 3*(471835/1000000)) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=by
  apply BlochBridge.of_tiles KV KW kA (fun _ hx => hx.1) inj_ag jmem
  intro z hz
  obtain⟨v,hv⟩:=j2 _ hz
  let w:=v.reverse
  refine⟨jr w,(zd:ℂ)*js w 0,dir w,jr v z,hv,jw v hz,
    fun x hx => jv w hx.1,(kC w).mono (fun _ hx => hx.1),short_ag w,?_,
    aimage w,?_,dirnorm w,dirip w,h w,?_⟩
  · intro x hx y hy
    rw[dist_eq_norm,base_ag w hx,base_ag w hy,← mul_sub,norm_mul,js_dist,
      dist_eq_norm,show KF x=(zd:ℂ)*Yh x from base_ag [] hx,
      show KF y=(zd:ℂ)*Yh y from base_ag [] hy,← mul_sub,norm_mul]
  · intro i
    rw[base_ag w (jmem i),Yh,KB,← mul_sub,Complex.real_smul]
    rfl
  · intro i
    exact KZ (jv w (j7 i)) (jw w (j7 i))
end
end BlochAG
namespace BlochAG
open Complex hiding sqrt Gamma
noncomputable section
-- 用反射序列表示三角面。每张面可经中心模长严格递增的序列到达，故只需枚举这类路径。
def level (w:List (Fin 3)):=W (jr w 0)
inductive Rising:List (Fin 3) -> Prop
 | start:Rising []
 | step {w:List (Fin 3)} (i:Fin 3):Rising w -> level w < level (w++[i]) -> Rising (w++[i])
lemma level_rev (w:List (Fin 3)):level w.reverse=level w:=by
  have h0:(0:ℂ) ∈ ball 0 1:=mem_ball_self one_pos
  have h:=jy w.reverse (jv w h0) h0
  rw[jw w h0,qR,qR,zero_sub,normSq_neg,sub_zero,map_zero,sub_zero,one_mul,mul_one,
    div_eq_div_iff (sub_pos.mpr (qm (jv w.reverse h0))).ne'
      (sub_pos.mpr (qm (jv w h0))).ne'] at h
  unfold level
  linarith
def Reached (w:List (Fin 3)):=
  ∃ u,Rising u ∧ ∀ x ∈ ball (0:ℂ) 1,jr u x=jr w x
lemma reached (w:List (Fin 3)):Reached w:=by
  classical
  have h0:(0:ℂ) ∈ ball 0 1:=mem_ball_self one_pos
  obtain⟨F,hF⟩:=j1 (jL (jr w 0))
  let S:=F.filter (fun v => level v <= level w ∧ ¬Reached v)
  have aux (u:List (Fin 3)) (hu:level u <= level w) (hn:¬Reached u) :
      ∃ v ∈ S,level v=level u:=by
    obtain⟨v,hv,he⟩:=hF u (jN (jv u h0) (jv w h0) hu)
    have hl:level v=level u:=by rw[level,level,he 0 h0]
    refine⟨v,Finset.mem_filter.mpr ⟨hv,hl.le.trans hu,?_⟩,hl⟩
    rintro ⟨a,ha,he'⟩
    exact hn ⟨a,ha,fun x hx => (he' x hx).trans (he x hx).symm⟩
  by_contra hn
  obtain⟨u,hu,_⟩:=aux w le_rfl hn
  obtain⟨v,hv,hmin⟩:=S.exists_min_image level ⟨u,hu⟩
  obtain⟨_,hv',hv''⟩:=Finset.mem_filter.mp hv
  apply hv''
  by_cases hc:jr v.reverse 0 ∈ T0
  · obtain⟨_,t,_,he,_,hh⟩:=k1 (w₂:=[]) h0 hc (qW qV)
    have ht:t = []:=by
      rcases hh with h|⟨i,_,h⟩|⟨i,j,k,hij,hik,_,h,_⟩
      · exact h
      · exact ((qV.2 i).ne h.symm).elim
      · have h':(0:ℂ)=j5 k:=h
        have e:=kb hik
        rw[← h'] at e
        exact ((qV.2 i).ne e.symm).elim
    refine⟨[],Rising.start,fun x hx => ?_⟩
    have e:=he (jr v x) (jv v hx)
    simpa only[List.reverse_nil,List.append_nil,jw v hx,ht,jr] using e
  obtain⟨i,hi⟩:∃ i,¬R2 <= W (jr v.reverse 0-qH i):=by
    by_contra! hh
    exact hc ⟨jv _ h0,hh⟩
  have hs:level (v++[i]) < level v:=by
    rw[← level_rev,← level_rev v,List.reverse_append]
    exact lt_of_not_ge fun hh => hi ((qT (jv v.reverse h0)).mp hh)
  have hr:Reached (v++[i]):=by
    by_contra h
    obtain⟨y,hy,he⟩:=aux _ (hs.le.trans hv') h
    exact hs.not_ge ((hmin y hy).trans he.le)
  obtain⟨a,ha,he⟩:=hr
  have hnew (x:ℂ) (hx:x ∈ ball (0:ℂ) 1):jr (a++[i]) x=jr v x:=by
    rw[jt,jr,jr,he _ (qN hx),jt,jr,jr,qO hx]
  refine⟨a++[i],Rising.step i ha ?_,hnew⟩
  unfold level
  rw[hnew 0 h0,he 0 h0]
  exact hs
lemma same_score (u v:List (Fin 3)) (h:∀ x ∈ ball (0:ℂ) 1,jr u x=jr v x) :
    score u=score v:=by
  have hjs (z:ℂ):js u z=js v z:=by
    have h0:=k0 (u.reverse ++ v) (fun x hx => by rw[jt,← h x hx,jw u hx]) z
    rw[ju] at h0
    have hk:=jx u.reverse (js v z)
    rwa [List.reverse_reverse,h0] at hk
  unfold score dir
  exact Finset.sum_congr rfl fun i _ => by rw[hjs,hjs,h _ (j7 i)]
theorem of_rising_scores (h:∀ w,Rising w -> score w <= 3*(471835/1000000)) :
    ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main):=by
  apply of_score
  intro w
  obtain⟨u,hu,he⟩:=reached w
  rw[← same_score u w he]
  exact h u hu
end
end BlochAG
namespace BlochAG
open Complex hiding sqrt Gamma
noncomputable section
lemma tail_score (w:List (Fin 3)) (hh:1-level w <= 17/100000) :
    score w <= 3*(471835/1000000):=by
  have h0:(0:ℂ) ∈ ball 0 1:=mem_ball_self one_pos
  have hc:=jv w h0
  have hw (i:Fin 3):=jv w (j7 i)
  have hd:dir w 0 + dir w 1 + dir w 2=0:=by
    apply norm_eq_zero.mp
    have h:‖dir w 0+dir w 1+dir w 2‖^2=0:=by
      rw[norm_add_sq_real,norm_add_sq_real,inner_add_left,dirip,dirip,dirip]
      norm_num[dirnorm,dirip,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
    exact sq_eq_zero_iff.mp h
  change ∑ i,inner ℝ (dir w i) (BlochBridge.P (jr w (j5 i))) <= _
  apply BlochBridge.outer (c:=jr w 0) (v:=fun i => jr w (j5 i)) (d:=dir w)
    (mem_ball_zero_iff.mp hc).le (by rw[Complex.sq_norm]; exact hh)
    (fun i => (mem_ball_zero_iff.mp (hw i)).le) (dirnorm w) hd (s:=σ^2) (sq_nonneg _)
    (by nlinarith[qo,qc])
  intro i
  have h:=jy w (j7 i) h0
  have e:W (j5 i)=σ^2:=by rw[j5,normSq_mul,j6,mul_one,normSq_ofReal,sq]
  rw[qR,qR,sub_zero,map_zero,e,sub_zero,mul_one,
    div_eq_div_iff (mul_pos (sub_pos.mpr (qm (hw i))) (sub_pos.mpr (qm hc))).ne'
      (by nlinarith[qo,qc]:1-σ^2 ≠ 0)] at h
  simp only[Complex.sq_norm]
  linear_combination h

end
end BlochAG
namespace Pert
-- 整数对 (x,y) 代表 x + i√3 y。坐标以 Z 为单位，多项式值以 W 为单位。
abbrev C:=ℤ × ℤ
def W:Nat:=10^14
def B:Nat:=64*W
def cf:=BlochBridge.coeffs
def Z:ℤ:=10^44
def R:ℤ:=44289098286895826186324399314279442800114230
def S:ℤ:=60500033370605560911749832672129669488812045
def val (x y:Nat):Nat -> Nat -> Nat × Nat
 | 0,_ => (B,B)
 | n+1,c =>
    let z:=val x y n (c / 1000000000000000)
    let a:=z.1
    let b:=z.2
    ((a*x + 3*(b*W + B*y) + (c%1000000000000000)*W - (a*W+B*x+3*b*y+(B+2*W)*W))/W,
     (a*y + b*x + 3*B*W - ((a+b)*W+B*(x+y)))/W)
def mul (p q:C):C:=(p.1*q.1-3*p.2*q.2,p.1*q.2+p.2*q.1)
def quo (p:C) (d:ℤ):C:=(p.1/d,p.2/d)
def scl (p:C) (d:ℤ):C:=(p.1*d,p.2*d)
def conj (p:C):C:=(p.1,-p.2)
def nrm (p:C):ℤ:=p.1*p.1+3*p.2*p.2
def rot (p:C) (k:Bool):C:=quo (mul p (-1,if k then -1 else 1)) 2
def rat (p:C) (a:ℤ):=quo (scl p a) Z
def point (d e:C) (odd:Bool):C:=
  let h:=rat d S + e
  let L:=quo (scl (mul (conj (rat e S + d)) (conj h)) W) (nrm h)
  let p:=quo (mul (mul L L) L) ((W:ℤ)*W)
  let q:=if odd then -p else p
  let u:=val (q.1+W).toNat (q.2+W).toNat 300 cf
  quo (mul L ((u.1:ℤ)-B,(u.2:ℤ)-B)) W
structure St where
 d:C
 e:C
 u:C
 v:C
 odd:Bool
def St.w (a:St):=point a.d a.e a.odd
def St.stop (a:St):Bool:=
  (nrm a.e-nrm a.d)*100000 < 17*nrm a.e-10^78
def St.ok (a:St):Bool:=
  1000000*(2*a.w.1-a.u.1-a.v.1+3*(a.u.2-a.v.2)) < 6*471831*(W:ℤ)
def St.next (a:St) (k:Bool):St:=
  let t:=-rot a.d k
  ⟨rat a.e R+t,a.e+rat t R,-rot (if k then a.u else a.w) (!k),
    -rot (if k then a.w else a.v) (!k),!a.odd⟩
def skipEdge (a b:St):Bool:=
  nrm b.e*1000000 < 803847*nrm a.e-10^78
-- 一旦进入外层，就改用统一导数界。其余节点先检查投影和，再递归检查两个可能向外的方向。
def check:Nat -> St -> Bool
 | 0,a => a.stop
 | n+1,a => a.stop || (a.ok && (skipEdge a (a.next false) || check n (a.next false)) &&
                  (skipEdge a (a.next true) || check n (a.next true)))
def start:=point (0,0) (Z,0) false
def edge:St:=⟨(R,0),(Z,0),-rot start true,-rot start false,true⟩
def head:=edge.next false
open BlochBridge Complex
noncomputable section
abbrev T:=starRingEnd ℂ
def D (p:C):ℂ:=⟨p.1,(p.2:ℝ)*Real.sqrt 3⟩
lemma rt3:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
lemma rtlo:1 <= Real.sqrt 3:=by nlinarith[rt3,Real.sqrt_nonneg 3]
lemma rthi:Real.sqrt 3 <= 2:=by nlinarith[rt3]
lemma da (p q:C):D (p+q)=D p+D q:=by
  apply Complex.ext <;> simp[D,add_mul]
lemma dn (p:C):D (-p) = -D p:=by apply Complex.ext <;> simp[D]
lemma dc (p:C):D (conj p)=T (D p):=by apply Complex.ext <;> simp[conj,T,D]
lemma dm (p q:C):D (mul p q)=D p*D q:=by
  apply Complex.ext <;> simp[D,mul]
  · linear_combination -(p.2:ℝ)*q.2*rt3
  · ring
lemma ds (p:C) (d:ℤ):D (scl p d)=D p*d:=by
  apply Complex.ext <;> simp[D,scl] <;> ring
lemma dw (p:C):(nrm p:ℝ)=‖D p‖^2:=by
  simp only[nrm,Complex.sq_norm,normSq_apply,D]
  push_cast
  linear_combination -(p.2:ℝ)^2*rt3
lemma dq (p:C) {d:ℤ} (hd:0 < d):‖D (quo p d) - D p/d‖ <= 3:=by
  have h (i:ℤ):|((i/d:ℤ):ℝ) - (i:ℝ)/d| <= 1:=by
    have he:(↑(i%d):ℝ)+d*↑(i/d)=i:=by exact_mod_cast Int.emod_add_mul_ediv i d
    have hl:(0:ℝ) <= ↑(i%d):=by exact_mod_cast Int.emod_nonneg i hd.ne'
    have hu:(↑(i%d):ℝ) < d:=by exact_mod_cast Int.emod_lt_of_pos i hd
    rw[abs_le]; constructor <;> field_simp <;> linarith
  apply (norm_le_abs_re_add_abs_im _).trans
  rw[← ofReal_intCast,sub_re,sub_im,div_ofReal_re,div_ofReal_im]
  change |((p.1/d:ℤ):ℝ) - (p.1:ℝ)/d| + |((p.2/d:ℤ):ℝ)*Real.sqrt 3 - p.2*Real.sqrt 3/d| <= 3
  rw[mul_div_right_comm,← sub_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith[h p.1,mul_le_mul (h p.2) rthi (Real.sqrt_nonneg _) zero_le_one]
def pair (x y m:ℕ):C:=((x:ℤ)-m,(y:ℤ)-m)
def raw (a b c d:ℕ):C:=((a:ℤ)-b,(c:ℤ)-d)
lemma cast_pair (x y m:ℕ):D (pair x y m) =
    ⟨(x:ℝ)-m,((y:ℝ)-m)*Real.sqrt 3⟩:=by simp[D,pair]
lemma step (a b c d:ℕ) (hs:‖D (raw a b c d)/(W:ℂ)-D ((B:ℤ),B)‖ <= 50*W) :
    ‖D (pair ((a-b)/W) ((c-d)/W) B) -
       (D (raw a b c d)/(W:ℂ)-D ((B:ℤ),B))‖ <= 3:=by
  have hl:=(abs_le.mp ((abs_re_le_norm _).trans hs)).1
  have ht:=(abs_le.mp ((abs_im_le_norm _).trans hs)).1
  rw[← ofReal_natCast,sub_re,div_ofReal_re] at hl
  rw[← ofReal_natCast,sub_im,div_ofReal_im] at ht
  simp only[D,raw,Int.cast_sub,Int.cast_natCast] at hl ht
  have wp:(0:ℝ) < W:=by norm_num[W]
  have hab:b <= a:=by
    have hh:0 <= ((a:ℝ)-b)/W:=by unfold B at hl; push_cast at hl; linarith
    exact_mod_cast sub_nonneg.mp ((le_div_iff₀ wp).mp hh |>.trans' (by simp))
  have hcd:d <= c:=by
    have hh:0 <= ((c:ℝ)-d)*Real.sqrt 3/W:=by
      unfold B at ht; push_cast at ht; linarith[mul_le_mul_of_nonneg_left rtlo wp.le]
    have hm:0 <= ((c:ℝ)-d)*Real.sqrt 3:=by linarith[(le_div_iff₀ wp).mp hh]
    exact_mod_cast sub_nonneg.mp (nonneg_of_mul_nonneg_left hm (by linarith[rtlo]))
  have he:pair ((a-b)/W) ((c-d)/W) B=quo (raw a b c d) W + -((B:ℤ),(B:ℤ)):=by
    ext <;> simp[pair,quo,raw,Int.natCast_ediv,Nat.cast_sub hab,Nat.cast_sub hcd,sub_eq_add_neg]
  rw[he,da,dn,← sub_eq_add_neg,sub_sub_sub_cancel_right]
  simpa using dq (raw a b c d) (d:=W) (by norm_num[W])
def V (n c x y:ℕ):=D (pair (val x y n c).1 (val x y n c).2 B)
set_option maxHeartbeats 800000 in
lemma vstep (n c x y:ℕ) (hs :
    ‖D (pair x y W)/(W:ℂ) * V n (c/1000000000000000) x y +
    ((↑(c%1000000000000000):ℂ)-200000000000000)‖ <= 50*W) :
    ‖V (n+1) c x y - (D (pair x y W)/(W:ℂ) * V n (c/1000000000000000) x y +
    ((↑(c%1000000000000000):ℂ)-200000000000000))‖ <= 3:=by
  let a:=(val x y n (c/1000000000000000)).1
  let b:=(val x y n (c/1000000000000000)).2
  let p:=a*x + 3*(b*W + B*y) + (c%1000000000000000)*W
  let q:=a*W+B*x+3*b*y+(B+2*W)*W
  let u:=a*y + b*x + 3*B*W
  let v:=(a+b)*W+B*(x+y)
  have he:D (pair x y W)/(W:ℂ) * V n (c/1000000000000000) x y +
    ((↑(c%1000000000000000):ℂ)-200000000000000) =
    D (raw p q u v)/(W:ℂ)-D ((B:ℤ),B):=by
    change D (pair x y W)/(W:ℂ) * D (pair a b B) + _=_
    rw[← ofReal_natCast]
    apply Complex.ext
    · simp only[add_re,sub_re,mul_re,div_ofReal_re,div_ofReal_im,D,pair,raw,p,q,u,v,B,W]
      push_cast
      norm_num
      rw[show (↑c % (1000000000000000:ℤ))=((c%1000000000000000:ℕ):ℤ) from (Int.natCast_emod c 1000000000000000).symm,Int.cast_natCast]
      linear_combination -((y:ℝ)-100000000000000)*((b:ℝ)-6400000000000000)/100000000000000*rt3
    · simp only[add_im,sub_im,mul_im,div_ofReal_re,div_ofReal_im,D,pair,raw,p,q,u,v,B,W]
      push_cast
      norm_num
      ring
  rw[he] at hs ⊢
  exact step p q u v hs
lemma prodErr {a b x y:ℂ} {M N E F:ℝ} (ha:‖a-x‖ <= E) (hb:‖b-y‖ <= F)
    (hh:‖x‖ <= M) (hk:‖b‖ <= N):‖a*b-x*y‖ <= E*N+M*F:=
  (prodDiff a x b y).trans (add_le_add (mul_le_mul ha hk (norm_nonneg _)
    ((norm_nonneg _).trans ha)) (mul_le_mul hh hb (norm_nonneg _) ((norm_nonneg _).trans hh)))
lemma plusErr {x y z:ℂ} {a b:ℝ} (h:‖x-y‖ <= a) (k:‖y-z‖ <= b) :
    ‖x-z‖ <= a+b:=(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h k)
lemma sizeErr {x y:ℂ} {a b:ℝ} (h:‖x-y‖ <= a) (k:‖y‖ <= b) :
    ‖x‖ <= a+b:=(norm_le_norm_sub_add _ _).trans (add_le_add h k)
lemma vsound {x y:ℕ} {z:ℂ} (hz:‖z‖ <= 1)
    (he:‖D (pair x y W)/(W:ℂ)-z^3‖ <= 200/100000000000000)
    (n c:ℕ) (hn:n <= 300) (hm:mass n c <= 4000000000000000) :
    ‖V n c x y - (W:ℂ)*horner n c z‖ <= 9000*n:=by
  have bound (j d:ℕ) (h:mass j d <= 4000000000000000) :
      ‖(W:ℂ)*horner j d z‖ <= 4000000000000000:=by
    rw[norm_mul,Complex.norm_natCast]
    have h':(mass j d:ℝ) <= 4000000000000000:=by exact_mod_cast h
    norm_num[W]
    linarith[(hbound j d z z hz hz).1]
  induction n generalizing c with
  | zero => simp[V,val,pair,D,horner]; rfl
  | succ n ih =>
    have h0:=bound _ _ hm
    rw[mass] at hm
    have h1:mass n (c/1000000000000000) <= 4000000000000000:=by omega
    have h2:=ih _ (by omega) h1
    have h3:(n:ℝ) <= 300:=by exact_mod_cast Nat.le_of_succ_le hn
    have h4:=prodErr he h2 (show ‖z^3‖ <= 1 by rw[norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
      (show ‖V n (c/1000000000000000) x y‖ <= 4100000000000000 by
        linarith[sizeErr h2 (bound _ _ h1)])
    have hi:(W:ℂ)*horner (n+1) c z =
        z^3*((W:ℂ)*horner n (c/1000000000000000) z) + ((↑(c%1000000000000000):ℂ)-200000000000000):=by
      rw[horner]; norm_num[W]; ring
    rw[hi] at h0 ⊢
    let m:=(↑(c%1000000000000000):ℂ)-200000000000000
    rw[← add_sub_add_right_eq_sub _ _ m] at h4
    have h5:=vstep n c x y (by apply (sizeErr h4 h0).trans; norm_num[W]; linarith)
    push_cast
    linarith[plusErr h5 h4]
def cl (p:C):=pair (p.1+W).toNat (p.2+W).toNat W
lemma clamp {z:ℂ} {p:C} (hz:‖z‖ <= W) (he:‖D p-z‖ <= 80) :
    ‖D (cl p)-z‖ <= 200:=by
  have hc (a:ℤ) (b m:ℝ) (hm:0 < m) (hb:-(W:ℝ)*m <= b)
      (hh:|(a:ℝ)*m-b| <= 80):|(((↑(a+W).toNat:ℤ)-W:ℤ):ℝ)*m-b| <= 80:=by
    rcases le_total 0 (a+(W:ℤ)) with h | h
    · rw[Int.toNat_of_nonneg h,add_sub_cancel_right]; exact hh
    rw[Int.toNat_eq_zero.mpr h]; push_cast
    have hn:(a:ℝ)+W <= 0:=by exact_mod_cast h
    rw[abs_le]; constructor <;> linarith[(abs_le.mp hh).1,mul_nonpos_of_nonpos_of_nonneg hn hm.le]
  apply (norm_le_abs_re_add_abs_im _).trans
  have h1:=(abs_re_le_norm _).trans he
  have h2:=(abs_im_le_norm _).trans he
  have hu:=hc p.1 z.re 1 one_pos (by simpa using (abs_le.mp ((abs_re_le_norm _).trans hz)).1)
    (by simpa [D] using h1)
  have hv:=hc p.2 z.im (Real.sqrt 3) (by positivity)
    (by linarith[(abs_le.mp ((abs_im_le_norm _).trans hz)).1,
      mul_le_mul_of_nonneg_left rtlo (Nat.cast_nonneg (α:=ℝ) W)]) (by simpa [D] using h2)
  rw[mul_one] at hu
  exact (add_le_add hu hv).trans (by norm_num)
lemma deScale {p x:ℂ} {a:ℝ} (h:‖p-(W:ℂ)*x‖ <= a) :
    ‖p/(W:ℂ)-x‖ <= a/100000000000000:=by
  rw[div_sub' (by norm_num[W]:(W:ℂ) ≠ 0),norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right h (by positivity)
lemma cube (l:C) {x:ℂ} (hx:‖x‖ <= 1) (he:‖D l - (W:ℂ)*x‖ <= 5) :
    ‖D (quo (mul (mul l l) l) ((W:ℤ)*W)) - (W:ℂ)*x^3‖ <= 80:=by
  have h:=dq (mul (mul l l) l) (d:=(W:ℤ)*W) (by norm_num[W])
  rw[dm,dm] at h
  push_cast at h
  have h':‖D l / (W:ℂ)‖ <= 2:=by linarith[sizeErr (deScale he) hx]
  have h2:=prodErr (deScale he) (deScale he) hx h'
  have h3:=prodErr h2 he (show ‖x*x‖ <= 1 by rw[norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hx)
    (show ‖D l‖ <= 200000000000000 by
      have ht:=sizeErr he (le_refl _)
      rw[norm_mul,Complex.norm_natCast] at ht; norm_num[W] at ht; linarith)
  rw[show D l / (W:ℂ)*(D l/W)*D l=D l*D l*D l/((W:ℂ)*W) by ring,
      show x*x*((W:ℂ)*x)=(W:ℂ)*x^3 by ring] at h3
  exact (plusErr h h3).trans (by norm_num)
set_option maxRecDepth 30000 in
lemma mass40:mass 300 cf <= 4000000000000000:=by decide +kernel
def evalAt (l:C) (o:Bool):C:=
  let p:=quo (mul (mul l l) l) ((W:ℤ)*W)
  let q:=if o then -p else p
  let u:=val (q.1+W).toNat (q.2+W).toNat 300 cf
  quo (mul l (pair u.1 u.2 B)) W
lemma evalSound {l:C} {x h:ℂ} {o:Bool} (hx:‖x‖ <= 1)
    (hh:‖h‖=1) (ho:h^3=if o then -1 else 1) (he:‖D l - (W:ℂ)*x‖ <= 5) :
    ‖D (evalAt l o) - (W:ℂ)*(T h*P (h*x))‖ <= 3000000:=by
  let p:=quo (mul (mul l l) l) ((W:ℤ)*W)
  let q:=if o then -p else p
  have h1:‖D q - (W:ℂ)*(h*x)^3‖ <= 80:=by
    rw[mul_pow,ho]
    have hp:‖D p - (W:ℂ)*x^3‖ <= 80:=cube _ hx he
    unfold q; split
    · rw[dn,neg_one_mul,mul_neg,neg_sub_neg,norm_sub_rev]; exact hp
    · rw[one_mul]; exact hp
  have hz:‖h*x‖ <= 1:=by rw[norm_mul,hh,one_mul]; exact hx
  have h2:=clamp (z:=(W:ℂ)*(h*x)^3) (by rw[norm_mul,Complex.norm_natCast,norm_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)) h1
  have h3:=vsound hz (deScale h2) 300 cf (by decide) mass40
  let u:=val (q.1+W).toNat (q.2+W).toNat 300 cf
  have h4:=dq (mul l (pair u.1 u.2 B)) (d:=W) (by norm_num[W])
  rw[dm] at h4
  push_cast at h4
  rw[mul_div_right_comm] at h4
  have hu:‖D (pair u.1 u.2 B)‖ <= 4100000000000000:=by
    have ht:=sizeErr h3 (le_refl _)
    rw[norm_mul,Complex.norm_natCast] at ht
    have hmass:(mass 300 cf:ℝ) <= 4000000000000000:=by exact_mod_cast mass40
    change ‖V 300 cf (q.1+W).toNat (q.2+W).toNat‖ <= _
    norm_num[W] at ht ⊢
    linarith[(hbound 300 cf _ _ hz hz).1]
  have h5:=prodErr (deScale he) h3 hx hu
  have hid:T h*h=1:=by rw[mul_comm,mul_conj,← Complex.sq_norm,hh]; norm_num
  rw[show x*((W:ℂ)*horner 300 cf (h*x))=(W:ℂ)*(T h*P (h*x)) by
    unfold P cf; rw[← mul_assoc (T h),← mul_assoc (T h),hid,one_mul]; ring] at h5
  exact (plusErr h4 h5).trans (by norm_num)
lemma addErr {a b x y:ℂ} {E F:ℝ} (ha:‖a-x‖ <= E) (hb:‖b-y‖ <= F) :
    ‖a+b-(x+y)‖ <= E+F:=by
  rw[add_sub_add_comm]; exact (norm_add_le _ _).trans (add_le_add ha hb)
lemma conjErr {a x:ℂ} {E:ℝ} (ha:‖a-x‖ <= E):‖T a-T x‖ <= E:=by
  rw[← map_sub,norm_conj]; exact ha
lemma ratErr {p:C} {a:ℤ} {x:ℂ} {u E:ℝ} (ha:|(a:ℝ)/Z-u| <= 1/10^44)
    (hu:|u| <= 9/10) (hp:‖D p-x‖ <= E) (hx:‖x‖ <= 10^52) :
    ‖D (rat p a)-(u:ℂ)*x‖ <= 100000003+E:=by
  have h1:=dq (scl p a) (d:=Z) (by norm_num[Z])
  rw[ds,mul_div_assoc,mul_comm] at h1
  have h2:‖(a:ℂ)/Z-u‖ <= 1/10^44:=by
    rw[← ofReal_intCast,← ofReal_intCast,← ofReal_div,← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact ha
  have h3:‖(a:ℂ)/Z‖ <= 1+1/10^44:=by
    rw[add_comm]; exact sizeErr h2 (by rw[norm_real,Real.norm_eq_abs]; linarith)
  have h5:=prodErr h2 (show ‖x-x‖ <= 0 by simp)
    (show ‖(u:ℂ)‖ <= 1 by rw[norm_real,Real.norm_eq_abs]; linarith) hx
  have h6:‖(a:ℂ)/Z‖ <= 1:=by
    have h7:=sizeErr h2 (show ‖(u:ℂ)‖ <= 9/10 by simpa [Real.norm_eq_abs] using hu)
    exact h7.trans (by norm_num)
  have h4':=prodErr (show ‖(a:ℂ)/Z-(a:ℂ)/Z‖ <= 0 by simp) hp h6 (le_refl _)
  exact (plusErr h1 (plusErr h4' h5)).trans (by ring_nf; exact le_rfl)
lemma approxDiv {p q:C} {d n:ℂ} (hd:‖D q-d‖ <= 10^19)
    (hn:‖D p-n‖ <= 10^19) (hlo:10^34 <= ‖d‖) (hx:‖n/d‖ <= 1) :
    ‖D (quo (scl (mul p (conj q)) W) (nrm q))-(W:ℂ)*(n/d)‖ <= 5:=by
  have hq:10^33 <= ‖D q‖:=by
    rw[norm_sub_rev] at hd
    linarith[sizeErr hd (le_refl _)]
  have hp:(0:ℝ) < (nrm q:ℝ):=by rw[dw]; exact pow_pos (by linarith) _
  have h1:=dq (scl (mul p (conj q)) W) (show 0 < nrm q by exact_mod_cast hp)
  have h2:D q ≠ 0:=norm_pos_iff.mp (by linarith)
  have h3:(nrm q:ℂ)=D q*T (D q):=by
    rw[mul_conj,← Complex.sq_norm,← dw,ofReal_intCast]
  have h4:T (D q) ≠ 0:=(map_ne_zero T).mpr h2
  rw[ds,dm,dc,h3] at h1
  push_cast at h1
  rw[show D p*T (D q)*(W:ℂ)/(D q*T (D q))=(W:ℂ)*(D p/D q) by field_simp] at h1
  apply (plusErr h1 (le_refl _)).trans
  rw[← mul_sub,norm_mul,Complex.norm_natCast,div_sub' h2,norm_div]
  have h5:d * (n/d)=n:=mul_div_cancel₀ _ (norm_pos_iff.mp (by linarith))
  have h6:=prodErr hd (show ‖n/d-n/d‖ <= 0 by simp) (le_refl _) hx
  rw[h5,norm_sub_rev] at h6
  have h7:=plusErr hn h6
  norm_num[W]
  rw[← mul_div_assoc] at h7
  field_simp
  linarith
def mob (d e z:ℂ):=(T d+T e*z)/(e+d*z)
lemma pointValid {p q:C} {d e h:ℂ} {s:ℝ} {o:Bool}
    (hs:|(S:ℝ)/Z-s| <= 1/10^44) (hs0:|s| <= 7/10)
    (hd:‖D p-d‖ <= 10^18) (he:‖D q-e‖ <= 10^18)
    (hde:‖d‖ <= ‖e‖) (hlo:10^36 <= ‖e‖) (hhi:‖e‖ <= 10^52)
    (hh:‖h‖=1) (ho:h^3=if o then -1 else 1) (hx:‖mob d e s‖ <= 1) :
    ‖D (point p q o) - (W:ℂ)*(T h*P (h*mob d e s))‖ <= 3000000:=by
  apply evalSound hx hh ho
  have a:=addErr (ratErr hs (by linarith:|s| <= 9/10) hd (hde.trans hhi)) he
  have b:=conjErr (addErr (ratErr hs (by linarith:|s| <= 9/10) he hhi) hd)
  rw[add_comm ((s:ℂ)*d),mul_comm (s:ℂ),← da] at a
  rw[map_add T ((s:ℂ)*e),map_mul,conj_ofReal,add_comm ((s:ℂ)*_),mul_comm (s:ℂ),← da,← dc] at b
  unfold mob
  refine approxDiv (a.trans (by norm_num)) (b.trans (by norm_num)) ?_ hx
  have hc:‖d*(s:ℂ)‖ <= ‖e‖*(7/10):=by
    rw[norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul hde hs0 (abs_nonneg _) (norm_nonneg _)
  have ht:=norm_sub_norm_le e (-(d*(s:ℂ)))
  rw[norm_neg,sub_neg_eq_add] at ht
  linarith

def rt (k:Bool):ℂ:=⟨-1/2,(if k then -1 else 1)*Real.sqrt 3/2⟩
lemma rtN (k:Bool):‖rt k‖=1:=by
  have h:‖rt k‖^2=1:=by
    rw[Complex.sq_norm,normSq_apply]
    cases k <;> norm_num[rt] <;> nlinarith[rt3]
  nlinarith[norm_nonneg (rt k)]
lemma rErr (p:C) (k:Bool) {x:ℂ} {M:ℝ} (h:‖D p-x‖ <= M) :
    ‖D (-rot p k) - -(rt k*x)‖ <= 3+M:=by
  have a:=dq (mul p (-1,if k then -1 else 1)) (by decide:(0:ℤ)<2)
  have b:D (-1,if k then -1 else 1)=2*rt k:=by
    apply Complex.ext <;> cases k <;> norm_num[D,rt] <;> ring
  rw[dm,b] at a
  norm_num only[Int.cast_ofNat] at a
  rw[show D p*(2*rt k)/2=rt k*D p by ring] at a
  rw[dn,neg_sub_neg,norm_sub_rev]
  apply plusErr a
  rw[← mul_sub,norm_mul,rtN,one_mul]; exact h
def dx (r:ℝ) (d e:ℂ) (k:Bool):=r*e + -(rt k*d)
def ex (r:ℝ) (d e:ℂ) (k:Bool):=e + r*(-(rt k*d))
def err (j:ℕ):ℝ:=10^9*2^j-10^8-1000
structure Fits (a:St) (j:ℕ) (d e:ℂ):Prop where
  jl:j <= 24
  de:‖d‖ < ‖e‖
  lo:(Z:ℝ) <= ‖e‖*2^j
  hi:‖e‖ <= (Z:ℝ)*2^j
  fd:‖D a.d-d‖ <= err j
  fe:‖D a.e-e‖ <= err j
variable {a:St} {j:ℕ} {d e:ℂ}
lemma Fits.pow (f:Fits a j d e):(2:ℝ)^j <= 2^24:=
  pow_le_pow_right₀ (by norm_num) f.jl
lemma Fits.ej (f:Fits a j d e):err j <= 10^18:=by unfold err; linarith[f.pow]
lemma Fits.upper (f:Fits a j d e):‖e‖ <= 10^52:=by
  apply f.hi.trans; norm_num[Z]; linarith[f.pow]
lemma Fits.lower (f:Fits a j d e):10^36 <= ‖e‖:=by
  have h:=f.lo
  norm_num[Z] at h
  linarith[mul_le_mul_of_nonneg_left f.pow (norm_nonneg e)]
lemma delta (r:ℝ) (d e:ℂ) (k:Bool) :
    ‖ex r d e k‖^2 - ‖dx r d e k‖^2=(1-r^2)*(‖e‖^2-‖d‖^2):=by
  unfold dx ex
  rw[← real_smul,← real_smul,norm_add_sq_real,norm_add_sq_real,
    real_inner_smul_right,real_inner_smul_left,norm_smul,norm_smul,
    norm_neg,norm_mul,rtN,Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs]
  ring
lemma Fits.next (f:Fits a j d e) {r:ℝ} (hr:|r| <= 1/2)
    (hr':|(R:ℝ)/Z-r| <= 1/10^44) (hj:j < 24) (k:Bool) :
    Fits (a.next k) (j+1) (dx r d e k) (ex r d e k):=by
  have p:‖rt k*d‖=‖d‖:=by rw[norm_mul,rtN,one_mul]
  have t:‖(r:ℂ)* -(rt k*d)‖ <= ‖e‖/2:=by
    rw[norm_mul,norm_real,Real.norm_eq_abs,norm_neg,p]
    linarith[mul_le_mul hr f.de.le (norm_nonneg _) (by norm_num:(0:ℝ) <= 1/2)]
  have t':=norm_sub_norm_le e (-((r:ℂ)* -(rt k*d)))
  rw[norm_neg,sub_neg_eq_add] at t'
  have lo:‖e‖ <= ‖ex r d e k‖*2:=by unfold ex; linarith
  have hi:‖ex r d e k‖ <= ‖e‖*2:=
    (norm_add_le _ _).trans (by linarith[norm_nonneg e])
  have rot:=rErr _ k f.fd
  have rr:|r| <= 9/10:=by linarith
  refine⟨hj,?_,?_,?_,?_,?_⟩
  · have h:0 < 1-r^2:=by nlinarith[abs_le.mp hr]
    have h':=mul_pos h (sub_pos.mpr (pow_lt_pow_left₀ f.de (norm_nonneg _) (by decide:2 ≠ 0)))
    rw[← delta _ _ _ k] at h'
    nlinarith[norm_nonneg (ex r d e k),norm_nonneg (dx r d e k)]
  · rw[pow_succ,← mul_assoc,mul_right_comm]; exact f.lo.trans (by gcongr)
  · rw[pow_succ,← mul_assoc]; exact hi.trans (by gcongr; exact f.hi)
  · change ‖D (rat a.e R + -Pert.rot a.d k) - _‖ <= _
    rw[da]
    apply (addErr (ratErr hr' rr f.fe f.upper) rot).trans
    unfold err; rw[pow_succ (2:ℝ) j]; linarith[one_le_pow₀ (by norm_num:(1:ℝ) <= 2) (n:=j)]
  · change ‖D (a.e + rat (-Pert.rot a.d k) R) - _‖ <= _
    rw[da]
    apply (addErr f.fe (ratErr hr' rr rot (by rw[norm_neg,p]; exact f.de.le.trans f.upper))).trans
    unfold err; rw[pow_succ (2:ℝ) j]; linarith[one_le_pow₀ (by norm_num:(1:ℝ) <= 2) (n:=j)]
lemma nError {p:C} {x:ℂ} (hp:‖D p-x‖ <= 10^18) (hx:‖x‖ <= 10^52) :
    |(nrm p:ℝ)-‖x‖^2| <= 10^71:=by
  rw[dw,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  apply (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hp)
    (add_le_add (sizeErr hp hx) hx) (by positivity) (by positivity)).trans
  norm_num
lemma Fits.small (f:Fits a j d e) (hs:a.stop=true) :
    ‖e‖^2-‖d‖^2 <= 17/100000 * ‖e‖^2:=by
  have h:((nrm a.e:ℝ)-nrm a.d)*100000 < 17*nrm a.e-10^78:=by
    unfold St.stop at hs
    exact_mod_cast of_decide_eq_true hs
  have he:=abs_le.mp (nError (f.fe.trans f.ej) f.upper)
  have hd:=abs_le.mp (nError (f.fd.trans f.ej) (f.de.le.trans f.upper))
  linarith
lemma Fits.skip {b:St} {u v:ℂ} (f:Fits a j d e) (g:Fits b (j+1) u v)
    (hs:skipEdge a b=true):‖v‖^2 < 803847/1000000 * ‖e‖^2:=by
  have h:(nrm b.e:ℝ)*1000000 < 803847*nrm a.e-10^78:=by
    unfold skipEdge at hs
    exact_mod_cast of_decide_eq_true hs
  have he:=abs_le.mp (nError (f.fe.trans f.ej) f.upper)
  have hv:=abs_le.mp (nError (g.fe.trans g.ej) g.upper)
  linarith
end
end Pert
namespace Pert
open BlochAG BlochBridge Complex
noncomputable section
def r:=1/tR
lemma rp:0 < r:=one_div_pos.mpr qq
lemma rsq:r^2=3*Real.sqrt 3-5:=by
  rw[r,div_pow,one_pow,qr,div_eq_iff (by positivity)]
  unfold Y
  linear_combination -9/2*rt3
lemma rad:|r| <= 1/2 ∧ 803847/1000000 < 1-r^2 ∧ |σ| <= 7/10:=by
  rw[abs_of_pos rp,abs_of_pos qn]
  have h:Real.sqrt 3 < 17320509/10000000:=by nlinarith[rt3]
  have hs:σ^2=(Real.sqrt 3-1)/2:=qo
  exact⟨by nlinarith[rsq],by linarith[rsq],by nlinarith⟩
lemma num:|(R:ℝ)/Z-r| <= 1/10^44 ∧ |(S:ℝ)/Z-σ| <= 1/10^44:=by
  have h:173205080756887729352744634150587236694280525381038/10^50 < Real.sqrt 3:=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have l:Real.sqrt 3 < 173205080756887729352744634150587236694280525381039/10^50:=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs:σ^2=(Real.sqrt 3-1)/2:=qo
  rw[abs_le,abs_le]
  refine⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals norm_num[R,S,Z]
  all_goals nlinarith[rsq,rp,qn]
lemma unit {x:ℂ} (hx:‖x‖=1):x*T x=1:=by
  rw[mul_conj,← Complex.sq_norm,hx,one_pow,ofReal_one]
lemma trt (k:Bool):T (rt k)=rt (!k):=by
  cases k <;> apply Complex.ext <;> norm_num[rt,T] <;> ring
lemma rt0:rt false=ω:=by apply Complex.ext <;> norm_num[rt,ω,Y]
lemma rt1:rt true=ω^2:=by rw[← ql,← rt0,trt];rfl
lemma rcube (k:Bool):rt k^3=1:=by
  cases k
  · rw[rt0,qj]
  · rw[rt1,← pow_mul,show 2*3=3*2 by rfl,pow_mul,qj,one_pow]
lemma jcube (i:Fin 3):j4 i^3=1:=by
  fin_cases i
  · exact one_pow 3
  · change (ω^2)^3=1
    rw[← rt1,rcube]
  · exact qj
lemma rne (k:Bool):rt k ≠ 1:=by
  intro h
  have:=congrArg Complex.re h
  norm_num[rt] at this
lemma rdiff:rt false ≠ rt true:=by
  intro h
  have:=congrArg Complex.im h
  norm_num[rt] at this
  linarith[rtlo]
lemma roots {x:ℂ} (h:x^3=1):x=1 ∨ x=rt false ∨ x=rt true:=by
  have a:(x-1)*(x-rt false)*(x-rt true)=0:=by
    rw[rt0,rt1]
    linear_combination h + (x-1)*qj - x*(x-1)*qi
  simpa only[mul_eq_zero,sub_eq_zero,or_assoc] using a
def K (b:Bool):ℂ →+* ℂ:=if b then T else RingHom.id ℂ
lemma kn (b:Bool) (z:ℂ):‖K b z‖=‖z‖:=by cases b <;> simp[K,T]
lemma kr (b:Bool) (z:ℝ):K b z=z:=by cases b <;> simp[K,T]
lemma kt (b:Bool) (z:ℂ):K b (T z)=K (!b) z:=by cases b <;> simp[K,T]
lemma tk (b:Bool) (z:ℂ):T (K b z)=K (!b) z:=by cases b <;> simp[K,T]
lemma kp (b:Bool) (z:ℂ):K b (P z)=P (K b z):=by
  have he (n c:ℕ):K b (horner n c z)=horner n c (K b z):=by
    induction n generalizing c with
    | zero => simp[horner]
    | succ n ih => simp only[horner,map_add,map_div₀,map_sub,map_natCast,map_ofNat,map_mul,map_pow,ih]
  rw[P,map_mul,he,P]
def v (z:ℂ):=((r:ℂ)+z)/(1+r*z)
lemma vn {z:ℂ} (hz:‖z‖ < 1):1+(r:ℂ)*z ≠ 0:=by
  have ha:=mul_lt_mul_of_pos_left hz rp
  intro h
  have hh:=congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw[norm_mul,norm_real,Real.norm_eq_abs,norm_neg,norm_one,abs_of_pos rp] at hh
  linarith[(abs_le.mp rad.1).2]
lemma vq (i:Fin 3) (z:ℂ):qL i z = -j4 i*v (j4 i*T z):=by
  have hn:=unit (jnorm i)
  have he:qH i = -(tR:ℂ)*j4 i:=by
    rw[qH,show qy i = -j4 i by fin_cases i <;> rfl]; ring
  have h:(r:ℂ)*(tR:ℂ)=1:=by exact_mod_cast one_div_mul_cancel qq.ne'
  have hx:(r:ℂ)*j4 i ≠ 0:=mul_ne_zero (ofReal_ne_zero.mpr rp.ne')
    (norm_ne_zero_iff.mp (by rw[jnorm]; exact one_ne_zero))
  rw[qL,he,map_mul,map_neg,conj_ofReal,v,mul_div_assoc',← mul_div_mul_right _ _ hx]
  congr 1
  · linear_combination -(j4 i)^2*T z*h
  · linear_combination hn + j4 i*T (j4 i)*h
lemma xq (i:Fin 3) (z:ℂ):qX i z-qX i 0 = -j4 i*(j4 i*T z):=by
  fin_cases i <;> simp only[qX,j4,map_zero,mul_zero,sub_zero]
  · ring
  · linear_combination T z*qZ
  · ring
def ang (u:ℂ) (c:Bool) (z:ℂ):=u*K c z
lemma av (u:ℂ) (c:Bool) (i:Fin 3) (z:ℂ) :
    ang u c (qL i z) = -ang u c (j4 i)*v (ang (K c (j4 i)) (!c) z):=by
  simp only[vq,ang,map_mul,map_neg,v,map_div₀,map_add,map_one,kr,kt]; ring
lemma ax (u:ℂ) (c:Bool) (i:Fin 3) (z:ℂ) :
    ang u c (qX i z)-ang u c (qX i 0) =
    -ang u c (j4 i)*ang (K c (j4 i)) (!c) z:=by
  unfold ang
  rw[← mul_sub,← map_sub,xq,map_mul,map_neg,map_mul,kt]; ring
lemma mo (d e z:ℂ) (k:Bool) (hz:‖z‖ < 1) :
    mob d e (-rt k*v z) = -rt k * mob (dx r d e k) (ex r d e k) z:=by
  rw[mob,← mul_div_mul_right _ _ (vn hz),mob,mul_div_assoc']
  simp only[dx,ex,map_add,map_neg,map_mul,conj_ofReal,v]
  congr 1
  · field_simp[vn hz]
    linear_combination -(T d + (r:ℂ)*z*T d)*unit (rtN k)
  · field_simp[vn hz]
    <;> ring
abbrev Word:=List (Fin 3)
def sample (w:Word) (b:Bool) (h:ℂ) (i:Fin 3):=
  (W:ℂ)*(T h*P (K b (jr w (j5 i))))
def data (a:St) (k:Bool):=if k then a.v else a.u
-- 把反射序列的圆盘变换与欧氏变换同时归一化。每步重算一个顶点，另两个顶点由共边面传递。
structure Frame (w:Word) (a:St) (j:ℕ) (d e h u:ℂ) (b c:Bool):Prop where
  fits:Fits a j d e
  hn:‖h‖=1
  hc:h^3=if a.odd then -1 else 1
  un:‖u‖=1
  uc:u^3=1
  geo:∀ z ∈ ball (0:ℂ) 1,K b (jr w z)=h*mob d e (ang u c z)
  eu:∀ z,K b (js w z-js w 0)=h*ang u c z
  old:∀ (i:Fin 3) (k:Bool),ang u c (j4 i)=rt k →
    ‖D (data a k) - sample w b h i‖ <= 3000000+3*(j:ℝ)
  back:∀ i,ang u c (j4 i)=1 -> level (w++[i]) < level w
variable {w:Word} {a:St} {j:ℕ} {d e h u:ℂ} {b c:Bool} {i:Fin 3}
lemma ai (hu:‖u‖=1) (c:Bool):Function.Injective (fun i => ang u c (j4 i)):=by
  intro i l he
  have h:=(K c).injective (mul_left_cancel₀ (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero:‖u‖ ≠ 0)) he)
  by_contra hi
  have ht:=jip i l
  rw[h,jip,if_pos rfl,if_neg hi] at ht
  norm_num at ht
lemma an (hu:‖u‖=1) (c:Bool) (z:ℂ):‖ang u c z‖=‖z‖:=by
  rw[ang,norm_mul,kn,hu,one_mul]
lemma Frame.cu (f:Frame w a j d e h u b c) (i:Fin 3) :
    ang u c (j4 i)^3=1:=by rw[ang,mul_pow,← map_pow,jcube,map_one,f.uc,one_mul]
lemma Frame.lvl (f:Frame w a j d e h u b c) :
    (1-level w)*‖e‖^2=‖e‖^2-‖d‖^2:=by
  have hz:=f.geo 0 (mem_ball_self one_pos)
  have he:‖e‖ ≠ 0:=(lt_of_le_of_lt (norm_nonneg _) f.fits.de).ne'
  rw[level,← Complex.sq_norm,← kn b (jr w 0),hz,ang,map_zero,mul_zero,mob,
    mul_zero,add_zero,mul_zero,add_zero,norm_mul,f.hn,one_mul,norm_div,norm_conj]
  field_simp
lemma Frame.cur (f:Frame w a j d e h u b c) (hi:ang u c (j4 i)=1) :
    ‖D a.w-sample w b h i‖ <= 3000000+3*(j:ℝ):=by
  have hx:=f.geo _ (j7 i)
  rw[show ang u c (j5 i)=σ*ang u c (j4 i) by rw[j5,ang,ang,map_mul,kr];ring,hi,mul_one] at hx
  have hv:=(mem_ball_zero_iff.mp (jv w (j7 i))).le
  rw[← kn b (jr w (j5 i)),hx,norm_mul,f.hn,one_mul] at hv
  rw[sample,hx,St.w]
  have F:=f.fits
  exact (pointValid num.2 rad.2.2 (F.fd.trans F.ej) (F.fe.trans F.ej) F.de.le
    F.lower F.upper f.hn f.hc hv).trans (by simp)
lemma backstep (w:Word) (c:Bool) (hi:level w < level (w++[i])) (l:Fin 3)
    (hl:ang (K c (j4 i)) (!c) (j4 l)=1) :
    level (w++[i]++[l]) < level (w++[i]):=by
  have hp:‖K c (j4 i)‖=1:=by rw[kn,jnorm]
  have hx:ang (K c (j4 i)) (!c) (j4 i)=1:=by rw[ang,← tk,unit hp]
  have:i=l:=ai hp (!c) (hx.trans hl.symm)
  subst l
  change normSq (jr (w++[i]++[i]) 0) < _
  rw[jt,jr,jr,jt,jr,jr,qO (mem_ball_self one_pos)]
  exact hi
lemma rr (k l:Bool):rt k * T (rt l)=if k=l then 1 else rt l:=by
  by_cases h:k=l
  · subst l; rw[if_pos rfl,unit (rtN k)]
  rw[if_neg h,trt]
  cases k <;> cases l <;> try contradiction
  · change rt false*rt false=rt true
    rw[rt0,rt1,sq]
  · change rt true*rt true=rt false
    rw[rt1,rt0,← pow_add,qZ]
lemma Frame.next (f:Frame w a j d e h u b c) (hj:j < 24) (k:Bool)
    (hi:level w < level (w++[i])) (hk:ang u c (j4 i)=rt k) :
    Frame (w++[i]) (a.next k) (j+1) (dx r d e k) (ex r d e k)
      (-rt k*h) (K c (j4 i)) b (!c):=by
  have hv:‖K c (j4 i)‖=1:=by rw[kn,jnorm]
  refine⟨f.fits.next rad.1 num.1 hj k,by rw[norm_mul,norm_neg,rtN,f.hn,one_mul],
    ?_,hv,by rw[← map_pow,jcube,map_one],?_,?_,?_,backstep w c hi⟩
  · rw[mul_pow,neg_pow,rcube,f.hc]
    cases ha:a.odd <;> norm_num[St.next,ha]
  · intro z hz
    rw[jt,jr,jr,f.geo _ (qN hz),av,hk,mo _ _ _ _ (by rw[an hv]; exact mem_ball_zero_iff.mp hz)]
    ring
  · intro z
    rw[ju,ju,js,js,js,js,← sub_sub_sub_cancel_right (js w (qX i z)) (js w (qX i 0)) (js w 0),
      map_sub,f.eu,f.eu,← mul_sub,ax,hk]
    ring
  · intro l m hl
    have hil:i≠l:=by
      rintro rfl
      rw[ang,← tk,unit hv] at hl
      exact rne m hl.symm
    have ht:ang u c (j4 l)=if k=m then 1 else rt m:=by
      rw[← rr,← hk,← hl,ang,ang,ang,← tk,map_mul]
      rw[show T (T (K c (j4 l)))=K c (j4 l) by simp[T]]
      linear_combination -u*K c (j4 l)*unit hv
    have hp:‖D (if k=m then a.w else data a m)-sample w b h l‖ <= 3000000+3*(j:ℝ):=by
      by_cases hh:k=m <;> simp only[if_pos,if_neg,hh] at ht ⊢
      · exact f.cur ht
      · exact f.old l m ht
    have hs:data (a.next k) m = -rot (if k=m then a.w else data a m) (!k):=by
      cases k <;> cases m <;> rfl
    have he:sample (w++[i]) b (-rt k*h) l = -(rt (!k)*sample w b h l):=by
      rw[sample,jt,jr,jr,kd hil,map_mul,map_neg,trt,sample]; ring
    rw[he,hs]
    exact (rErr _ (!k) hp).trans (by push_cast; linarith)
lemma Frame.rises (f:Frame w a j d e h u b c) (hj:j < 24) (k:Bool)
    (hi:level w < level (w++[i])) (hk:ang u c (j4 i)=rt k) :
    skipEdge a (a.next k) ≠ true:=by
  intro hs
  have g:=f.next hj k hi hk
  have H:=f.fits.skip g.fits hs
  have hp:0 < 1-level w:=sub_pos.mpr (qm (jv w (mem_ball_self one_pos)))
  have ha:=mul_lt_mul_of_pos_left H hp
  have hc:=mul_lt_mul_of_pos_left rad.2.1 (show 0 < ‖e‖^2-‖d‖^2 by
    nlinarith[f.fits.de,norm_nonneg d])
  have hb:=mul_le_mul_of_nonneg_right (sub_le_sub_left hi.le (1:ℝ)) (sq_nonneg ‖ex r d e k‖)
  rw[mul_left_comm (1-level w) (803847/1000000),f.lvl] at ha
  rw[g.lvl,delta] at hb
  linarith
lemma mz (z:ℂ):mob 0 (Z:ℂ) z=z:=by
  rw[mob,map_zero,map_intCast,zero_add,zero_mul,add_zero]
  norm_num[Z]
  <;> ring
lemma init (x:ℂ) (hx:‖x‖=1) (ht:x^3=1) :
    ‖D start-(W:ℂ)*(T x*P (x*σ))‖ <= 3000000:=by
  have hc:x^3=if false then -1 else 1:=ht
  have hz:D (Z,0)=(Z:ℂ):=by apply Complex.ext <;> simp[D]
  have hv:‖mob 0 (Z:ℂ) σ‖ <= 1:=by rw[mz,Complex.norm_of_nonneg qn.le]; exact qp.le
  have ha:=pointValid (p:=(0,0)) (q:=(Z,0)) num.2 rad.2.2
    (by norm_num[show D (0,0)=0 by apply Complex.ext <;> simp[D]])
    (by rw[hz]; norm_num) (by simp) (by norm_num[Z]) (by norm_num[Z]) hx hc hv
  rw[mz] at ha
  exact ha
lemma me (z:ℂ):mob (r*Z) (Z:ℂ) z=v z:=by
  have hz:(Z:ℂ) ≠ 0:=by norm_num[Z]
  rw[mob,map_mul,conj_ofReal,map_intCast,v,← mul_div_mul_right ((r:ℂ)+z) _ hz]
  congr 1 <;> ring
lemma fe:Fits edge 1 (r*Z) (Z:ℂ):=by
  have hz:‖(Z:ℂ)‖=10^44:=by norm_num[Z]
  refine⟨by decide,?_,?_,?_,?_,?_⟩
  · rw[norm_mul,norm_real,Real.norm_eq_abs,hz]
    linarith[rad.1]
  · rw[hz]; norm_num[Z]
  · rw[hz]; norm_num[Z]
  · change ‖D (R,0) - _‖ <= _
    rw[show D (R,0)=(R:ℂ) by apply Complex.ext <;> simp[D]]
    have ht:‖(R:ℂ)/Z-r‖ <= 1/10^44:=by
      have hh:=num.1
      rw[← Real.norm_eq_abs,← Complex.norm_real] at hh
      push_cast at hh
      exact hh
    have ha:=mul_le_mul_of_nonneg_right ht (norm_nonneg (Z:ℂ))
    rw[← norm_mul,sub_mul,div_mul_cancel₀ _ (by norm_num[Z]:(Z:ℂ) ≠ 0),hz] at ha
    norm_num[err] at ha ⊢
    linarith
  · change ‖D (Z,0) - _‖ <= _
    rw[show D (Z,0)=(Z:ℂ) by apply Complex.ext <;> simp[D]]
    norm_num[err]
lemma edgeFrame (i:Fin 3) (b:Bool) (hi:level [] < level [i]) :
    Frame [i] edge 1 (r*Z) (Z:ℂ) (-K b (j4 i)) (K b (j4 i)) b (!b):=by
  have hu:‖K b (j4 i)‖=1:=by rw[kn,jnorm]
  have hc:K b (j4 i)^3=1:=by rw[← map_pow,jcube,map_one]
  refine⟨fe,by rw[norm_neg,hu],by change _ = -1; rw[neg_pow,hc]; norm_num,hu,hc,?_,?_,?_,
    backstep [] b (i:=i) hi⟩
  · intro z _
    simp only[jr,me,vq,map_mul,map_neg,v,map_div₀,map_add,kr,map_one,kt,ang]
  · intro z
    simp only[js,xq,map_mul,map_neg,kt,ang]
  · intro l m hm
    have hil:i≠l:=by
      rintro rfl
      rw[ang,← tk,unit hu] at hm
      exact rne m hm.symm
    have hp:=init (K b (j4 l)) (by rw[kn,jnorm]) (by rw[← map_pow,jcube,map_one])
    have he:sample [i] b (-K b (j4 i)) l =
        -(rt (!m)*((W:ℂ)*(T (K b (j4 l))*P (K b (j4 l)*σ)))):=by
      rw[sample,jr,jr,kd hil,j5,map_mul,kr,mul_comm (σ:ℂ),map_neg,← trt,← hm,ang,
        ← tk,map_mul,show T (T (K b (j4 l)))=K b (j4 l) by simp[T]]
      linear_combination (W:ℂ)*T (K b (j4 i))*P (K b (j4 l)*σ)*
        unit (show ‖K b (j4 l)‖=1 by rw[kn,jnorm])
    rw[he,show data edge m = -rot start (!m) by cases m <;> rfl]
    exact (rErr _ _ hp).trans (by norm_num)
def vec (a:St) (i:Fin 3):C:=![a.w,a.v,a.u] i
lemma pr (b:Bool) (h x y n:ℂ) (hx:K b x=h*n) :
    (W:ℝ)*inner ℝ x (P y)=inner ℝ n ((W:ℂ)*(T h*P (K b y))):=by
  have hk:inner ℝ x (P y)=inner ℝ (K b x) (K b (P y)):=by
    cases b <;> simp[K,ip,T]
  rw[hk,kp,hx,ip,ip]
  simp only[mul_re,mul_im,conj_im,conj_re,natCast_re,natCast_im]
  ring
lemma dot {x y n:ℂ} {p:C} (hn:‖n‖=1) (hx:K b x=h*n)
    (he:‖D p-(W:ℂ)*(T h*P (K b y))‖ <= 4000000) :
    (W:ℝ)*inner ℝ x (P y) <= inner ℝ n (D p)+4000000:=by
  rw[pr b h x y n hx]
  rw[norm_sub_rev] at he
  have hh:=real_inner_le_norm n ((W:ℂ)*(T h*P (K b y))-D p)
  rw[inner_sub_right,hn,one_mul] at hh
  linarith
lemma Frame.bound (f:Frame w a j d e h u b c) (ho:a.ok=true) :
    score w <= 3*(471835/1000000):=by
  have ha (i:Fin 3):∃ k,ang u c (j4 i)=j4 k:=by
    rcases roots (f.cu i) with p|p|p
    · exact⟨0,p⟩
    · exact⟨2,p.trans rt0⟩
    · exact⟨1,p.trans rt1⟩
  choose m hm using ha
  have hmi:Function.Injective m:=fun x y hxy =>
    ai f.un c ((hm x).trans (by rw[hxy];exact (hm y).symm))
  let g:=Equiv.ofBijective m (Finite.injective_iff_bijective.mp hmi)
  have he (i:Fin 3) (k:Fin 3) (hs:ang u c (j4 i)=j4 k) :
      (W:ℝ)*inner ℝ (dir w i) (P (jr w (j5 i))) <= inner ℝ (j4 k) (D (vec a k))+4000000:=by
    apply dot (b:=b) (h:=h) (jnorm k) (by rw[dir,f.eu,hs])
    have ht:3000000+3*(j:ℝ) <= 4000000:=by
      have hh:(j:ℝ) <= 24:=by exact_mod_cast f.fits.jl
      linarith
    fin_cases k
    · exact (f.cur hs).trans ht
    · exact (f.old i true (hs.trans rt1.symm)).trans ht
    · exact (f.old i false (hs.trans rt0.symm)).trans ht
  have hh:(W:ℝ)*score w <= ∑ k,(inner ℝ (j4 k) (D (vec a k))+4000000):=by
    rw[score,Finset.mul_sum,← Equiv.sum_comp g (fun k => inner ℝ (j4 k) (D (vec a k))+4000000)]
    exact Finset.sum_le_sum fun i _ => he i _ (hm i)
  have hc:(1000000:ℝ)*(2*(a.w.1:ℝ)-a.u.1-a.v.1+3*((a.u.2:ℝ)-a.v.2)) < 6*471831*(W:ℝ):=by
    unfold St.ok at ho
    exact_mod_cast of_decide_eq_true ho
  rw[Fin.sum_univ_three,ip,ip,ip,jform,show j4 2=ω by rfl,show j4 0=1 by rfl] at hh
  rw[show vec a 2=a.u by rfl,show vec a 1=a.v by rfl,show vec a 0=a.w by rfl] at hh
  norm_num[D,ω,Y,W] at hh hc
  linarith[congrArg (fun x:ℝ => (a.v.2:ℝ)*x) rt3,congrArg (fun x:ℝ => (a.u.2:ℝ)*x) rt3]
lemma centerBound (hp:1000000*start.1 < 471831*(W:ℤ)) :
    score [] <= 3*(471835/1000000):=by
  have ht:(1000000:ℝ)*(start.1:ℝ)<471831*(W:ℝ):=by exact_mod_cast hp
  have h (i:Fin 3):inner ℝ (dir [] i) (P (jr [] (j5 i))) <= 471835/1000000:=by
    have hs:=init (j4 i) (jnorm i) (jcube i)
    rw[dir,js,js,sub_zero,jr,j5,mul_comm]
    have hh:=dot (b:=false) (x:=j4 i) (h:=j4 i) (y:=j4 i*σ) norm_one
      (by rw[mul_one];rfl) (p:=start) (hs.trans (by norm_num))
    rw[ip 1] at hh
    simp only[one_re,one_im,zero_mul,one_mul,add_zero,D] at hh
    norm_num only[W,Nat.cast_pow,Nat.cast_ofNat] at hh ht
    linarith
  rw[score,Fin.sum_univ_three]
  linarith[h 0,h 1,h 2]
def Seen (w:Word):Prop:=
  ∃ a j d e h u b c m,Frame w a j d e h u b c ∧ j+m=22 ∧ check m a=true
lemma Frame.keep (f:Frame w a j d e h u b c) (ht:17/100000 < 1-level w) :
    a.stop ≠ true:=by
  intro hs
  have hh:=mul_lt_mul_of_pos_right ht (show 0 < ‖e‖^2 by nlinarith[f.fits.de,norm_nonneg d])
  rw[f.lvl] at hh
  exact hh.not_ge (f.fits.small hs)
lemma Frame.side (f:Frame w a j d e h u b c) (hi:level w < level (w++[i])) :
    ∃ k,ang u c (j4 i)=rt k:=by
  rcases roots (f.cu i) with h|h|h
  · exact (hi.not_ge (f.back i h).le).elim
  · exact⟨false,h⟩
  · exact⟨true,h⟩
lemma descend (hs:Seen w) (ht:17/100000 < 1-level w)
    (hi:level w < level (w++[i])):Seen (w++[i]):=by
  obtain⟨a,j,d,e,h,u,b,c,m,f,hm,hc⟩:=hs
  have hn:=f.keep ht
  cases m with
  | zero => exact (hn hc).elim
  | succ m =>
    obtain⟨k,hk⟩:=f.side hi
    have hj:j < 24:=by omega
    refine⟨_,_,_,_,_,_,_,_,m,f.next hj k hi hk,by omega,?_⟩
    have hn':=f.rises hj k hi hk
    simp only[check,Bool.or_eq_true,Bool.and_eq_true,hn,Bool.false_eq_true,false_or] at hc
    cases k
    · exact hc.1.2.resolve_left hn'
    · exact hc.2.resolve_left hn'
lemma second (ho:check 20 head=true) (l:Fin 3) (hl:level [] < level [l])
    (hi:level [l] < level ([l]++[i])):Seen ([l]++[i]):=by
  have hx:∃ b,ang (K b (j4 l)) (!b) (j4 i)=rt false:=by
    obtain⟨k,hk⟩:=(edgeFrame l false hl).side hi
    cases k
    · exact⟨false,hk⟩
    · refine⟨true,?_⟩
      have hm:=congrArg T hk
      rw[ang,map_mul,tk,tk,trt] at hm
      exact hm
  obtain⟨b,hb⟩:=hx
  exact⟨_,_,_,_,_,_,_,_,20,(edgeFrame l b hl).next (by decide) false hi hb,rfl,ho⟩
lemma cover (ho:check 20 head=true) (hw:Rising w) (ht:17/100000 < 1-level w) :
    w=[] ∨ (∃ l,w=[l] ∧ level [] < level [l]) ∨ Seen w:=by
  induction hw with
  | start => exact Or.inl rfl
  | @step w i _ hi ih =>
    have hp:17/100000 < 1-level w:=by linarith
    rcases ih hp with rfl|⟨l,rfl,hl⟩|hs
    · exact Or.inr (Or.inl ⟨i,rfl,hi⟩)
    · exact Or.inr (Or.inr (second ho l hl hi))
    · exact Or.inr (Or.inr (descend hs hp hi))
lemma done (hc:1000000*start.1 < 471831*(W:ℤ) ∧ edge.ok=true)
    (ho:check 20 head=true) (hw:Rising w) (ht:17/100000 < 1-level w) :
    score w <= 3*(471835/1000000):=by
  rcases cover ho hw ht with rfl|⟨i,rfl,hi⟩|hs
  · exact centerBound hc.1
  · exact (edgeFrame i false hi).bound hc.2
  obtain⟨a,j,d,e,h,u,b,c,m,f,hm,hv⟩:=hs
  have hn:=f.keep ht
  cases m with
  | zero => exact (hn hv).elim
  | succ m =>
    simp only[check,Bool.or_eq_true,Bool.and_eq_true,hn,Bool.false_eq_true,false_or] at hv
    exact f.bound hv.1.1
end
end Pert
namespace Pert
-- 用路径前六次选择对检查分组。joinTest 把各组的内核计算合并为整棵树的结论。
def pathTest : Nat -> Nat -> St -> Bool
 | 0, _, a => check 14 a
 | k+1, p, a =>
   let b := a.next (decide (p%2=1))
   a.stop || (a.ok && (skipEdge a b || pathTest k (p/2) b))

theorem joinTest (k : Nat) (a : St)
    (h : ∀ i, i < 2^k -> pathTest k i a=true) : check (14+k) a=true := by
  induction k generalizing a with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    rw[← Nat.add_assoc,check]
    by_cases hs : a.stop=true
    · simp[hs]
    have hb := h 0 (by positivity)
    simp[pathTest,hs] at hb
    simp only[Bool.or_eq_true, Bool.and_eq_true]
    refine Or.inr ⟨⟨hb.1, ?_⟩, ?_⟩
    · by_cases sk : skipEdge a (a.next false)=true
      · exact Or.inl sk
      refine Or.inr (ih _ fun i hi => ?_)
      obtain hx := h (2*i) (by rw[pow_succ]; omega)
      rw[pathTest] at hx
      simpa [show (2*i)%2=0 by omega, show 2*i/2=i by omega, hs, sk, hb.1] using hx
    · by_cases sk : skipEdge a (a.next true)=true
      · exact Or.inl sk
      refine Or.inr (ih _ fun i hi => ?_)
      obtain hx := h (2*i+1) (by rw[pow_succ]; omega)
      rw[pathTest] at hx
      simpa [show (2*i+1)%2=1 by omega, show (2*i+1)/2=i by omega, hs, sk, hb.1] using hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem center_ok : 1000000 * start.1 < 471831 * (W : ℤ) ∧ edge.ok=true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck0:pathTest 6 0 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck1:pathTest 6 1 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck2:pathTest 6 2 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck3:pathTest 6 3 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck4:pathTest 6 4 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck5:pathTest 6 5 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck6:pathTest 6 6 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck7:pathTest 6 7 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck8:pathTest 6 8 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck9:pathTest 6 9 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck10:pathTest 6 10 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck11:pathTest 6 11 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck12:pathTest 6 12 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck13:pathTest 6 13 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck14:pathTest 6 14 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck15:pathTest 6 15 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck16:pathTest 6 16 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck17:pathTest 6 17 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck18:pathTest 6 18 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck19:pathTest 6 19 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck20:pathTest 6 20 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck21:pathTest 6 21 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck22:pathTest 6 22 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck23:pathTest 6 23 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck24:pathTest 6 24 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck25:pathTest 6 25 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck26:pathTest 6 26 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck27:pathTest 6 27 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck28:pathTest 6 28 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck29:pathTest 6 29 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck30:pathTest 6 30 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck31:pathTest 6 31 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck32:pathTest 6 32 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck33:pathTest 6 33 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck34:pathTest 6 34 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck35:pathTest 6 35 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck36:pathTest 6 36 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck37:pathTest 6 37 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck38:pathTest 6 38 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck39:pathTest 6 39 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck40:pathTest 6 40 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck41:pathTest 6 41 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck42:pathTest 6 42 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck43:pathTest 6 43 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck44:pathTest 6 44 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck45:pathTest 6 45 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck46:pathTest 6 46 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck47:pathTest 6 47 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck48:pathTest 6 48 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck49:pathTest 6 49 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck50:pathTest 6 50 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck51:pathTest 6 51 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck52:pathTest 6 52 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck53:pathTest 6 53 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck54:pathTest 6 54 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck55:pathTest 6 55 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck56:pathTest 6 56 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck57:pathTest 6 57 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck58:pathTest 6 58 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck59:pathTest 6 59 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck60:pathTest 6 60 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck61:pathTest 6 61 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck62:pathTest 6 62 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
lemma ck63:pathTest 6 63 head=true:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem checked : check 20 head=true := by
  apply joinTest 6 head
  intro i hi
  interval_cases i
  · exact ck0
  · exact ck1
  · exact ck2
  · exact ck3
  · exact ck4
  · exact ck5
  · exact ck6
  · exact ck7
  · exact ck8
  · exact ck9
  · exact ck10
  · exact ck11
  · exact ck12
  · exact ck13
  · exact ck14
  · exact ck15
  · exact ck16
  · exact ck17
  · exact ck18
  · exact ck19
  · exact ck20
  · exact ck21
  · exact ck22
  · exact ck23
  · exact ck24
  · exact ck25
  · exact ck26
  · exact ck27
  · exact ck28
  · exact ck29
  · exact ck30
  · exact ck31
  · exact ck32
  · exact ck33
  · exact ck34
  · exact ck35
  · exact ck36
  · exact ck37
  · exact ck38
  · exact ck39
  · exact ck40
  · exact ck41
  · exact ck42
  · exact ck43
  · exact ck44
  · exact ck45
  · exact ck46
  · exact ck47
  · exact ck48
  · exact ck49
  · exact ck50
  · exact ck51
  · exact ck52
  · exact ck53
  · exact ck54
  · exact ck55
  · exact ck56
  · exact ck57
  · exact ck58
  · exact ck59
  · exact ck60
  · exact ck61
  · exact ck62
  · exact ck63

end Pert
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant.main) := by
  apply BlochAG.of_rising_scores
  intro w hw
  rcases le_or_gt (1-BlochAG.level w) (17/100000) with e|e
  · exact BlochAG.tail_score w e
  · exact Pert.done Pert.center_ok Pert.checked hw e
