import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
/-! # Exact four-negative Petersen core structure for Erdős #128

In a finite triangle-free graph containing Petersen and having only four
negative adjacency eigenvalues, the Petersen principal block saturates the
negative inertia. Its positive-semidefinite Schur complement restricts every
additional vertex to 36 contact profiles and enforces a single common
anchor for nonordinary profiles. All edges (and all nonedges) are then fixed
by the three matched literal pairs, eight independent words, and one optional
hub, with a sixteenth isolated type; the weights are unrestricted.

H1 retains only Petersen-free four-negative graphs. H2 is the sparse-half
inequality for arbitrary finite graphs labelled by that one fixed paired
host, with no spectral restriction. This is not a solution of all of #128.
For the paired-host sparse-half theorem and related spectral work see
J. Núñez Gallego-Albertos, companion 03, *The inertia structure of sparse
halves*. This is an independent structural reduction and a Lean port; no
mathematical or formal priority is asserted. -/
-- Reduction Erdos128.erdos_128.R2.H3.R5.H2.R3
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3
open Matrix Finset SimpleGraph
def H1 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
 G.CliqueFree 3 → {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=4 →
 (¬∃f:Fin 10→V,∀i j,G.Adj (f i) (f j) ↔ ((#[896,608,336,176,524,266,134,73,37,19]:Array ℕ)[i.val]?.getD 0).testBit j.val=true) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ (Fintype.card V)^2
def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
 let R (i j:Fin 16):Bool:=
 if i.val=0 ∨ j.val=0 then false
 else if i.val=1 then decide (8 ≤ j.val)
 else if j.val=1 then decide (8 ≤ i.val)
 else if i.val<8 then
  if j.val<8 then decide ((i.val-2)/2=(j.val-2)/2 ∧ (i.val-2)%2≠(j.val-2)%2)
  else decide (((j.val-8).testBit ((i.val-2)/2))=decide ((i.val-2)%2=1))
 else if j.val<8 then decide (((i.val-8).testBit ((j.val-2)/2))=decide ((j.val-2)%2=1))
 else false
 (∃f:V→Fin 16,∀i j,G.Adj i j → R (f i) (f j)=true) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ (Fintype.card V)^2
namespace ErdosPointPetersenStock27
open Finset Matrix SimpleGraph OMA.R_Erdos128_erdos_128_R2_H3_R5
variable {V:Type*}[Fintype V][DecidableEq V]
omit [DecidableEq V] in
theorem symmForm (A:Matrix V V ℝ)(h:A.IsHermitian)(x y:V→ℝ):
 x ⬝ᵥ A *ᵥ y=y ⬝ᵥ A *ᵥ x:=by
 simpa only[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq] using dotProduct_transpose_mulVec A x y
theorem saturated {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))
 (neg:∀x:Fin k→ℝ,x≠0→A.toQuadraticForm' (L x)<0)(y:V→ℝ)(orth:∀x,(L x) ⬝ᵥ A *ᵥ y=0):0≤ y ⬝ᵥ A *ᵥ y:=by
 let extra:(Fin (k+1)→ℝ)→ₗ[ℝ](V→ℝ):=
   { toFun u:=u 0 • y+L (fun i=>u i.succ)
     map_add' u v:=by
       change (u 0+v 0) • y+L ((fun i=>u i.succ)+(fun i=>v i.succ))=_
       rw[add_smul,map_add];abel
     map_smul' r u:=by
       change (r*u 0) • y+L (r • (fun i=>u i.succ))=r • (u 0 • y+L (fun i=>u i.succ))
       rw[mul_smul,map_smul,smul_add] }
 by_contra! ny
 suffices lower:k+1≤{i|h.eigenvalues i<0}.ncard by omega
 apply countWitness A h extra
 intro u nz
 let v:Fin k→ℝ:=fun i=>u i.succ
 change A.toQuadraticForm' (u 0 • y+L v)<0
 rw[qeval,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,orth,symmForm A h y (L v),orth]
 simp only[smul_eq_mul,mul_zero,zero_add,add_zero]
 by_cases zv:v=0
 · have nu:u 0≠0:=by
    intro e;apply nz;funext i;refine Fin.cases (by simpa using e) (fun j=>?_) i
    exact congrFun zv j
   rw[zv,map_zero,zero_dotProduct,add_zero]
   nlinarith only[mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nu) ny]
 · have ng:=neg v zv;rw[qeval]at ng
   nlinarith only[ng,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) ny.le]
variable {m:Type*}[Fintype m][DecidableEq m]
theorem schurPSD {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(T:Matrix V m ℝ)
 (K:Matrix m m ℝ)(inv:(Tᵀ*A*T)*K=1)(W:Matrix m (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(x:V→ℝ):
 0≤ x ⬝ᵥ (A-A*T*K*Tᵀ*A) *ᵥ x:=by
 let P:Matrix V V ℝ:=1-T*K*Tᵀ*A
 have ort:Tᵀ*A*P=0:=by
  unfold P;rw[Matrix.mul_sub,Matrix.mul_one]
  have v:(Tᵀ*A)*(T*K*Tᵀ*A)=((Tᵀ*A*T)*K)*(Tᵀ*A):=by simp only[Matrix.mul_assoc]
  rw[v,inv,Matrix.one_mul,sub_self]
 have full:A*P=A-A*T*K*Tᵀ*A:=by unfold P;rw[Matrix.mul_sub,Matrix.mul_one];simp only[Matrix.mul_assoc]
 have pt:Pᵀ*A*P=A*P:=by
  change (1-T*K*Tᵀ*A)ᵀ*A*P=A*P
  rw[Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have z:(T*K*Tᵀ*A)ᵀ*A*P=0:=by
    simp only[Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
     _=(Aᵀ*T*Kᵀ)*(Tᵀ*A*P):=by simp only[Matrix.mul_assoc]
     _=0:=by rw[ort,Matrix.mul_zero]
  rw[z,sub_zero]
 have nw:∀u:Fin k→ℝ,u≠0→A.toQuadraticForm' ((T*W).mulVecLin u)<0:=by
  intro u un;rw[Matrix.mulVecLin_apply,formCongr]
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using neg u un
 have ow:∀u,(T*W).mulVecLin u ⬝ᵥ A *ᵥ (P *ᵥ x)=0:=by
  intro u
  rw[Matrix.mulVecLin_apply,dotProduct_comm,←dotProduct_transpose_mulVec (T*W) u,
     mulVec_mulVec,mulVec_mulVec,Matrix.transpose_mul]
  have z:Wᵀ*Tᵀ*A*P=0:=by rw[show Wᵀ*Tᵀ*A*P=Wᵀ*(Tᵀ*A*P) by simp only[Matrix.mul_assoc],ort,Matrix.mul_zero]
  rw[z,Matrix.zero_mulVec,dotProduct_zero]
 have ok:=saturated A h cap _ nw _ ow
 rw[←qeval,formCongr,pt,full]at ok
 exact ok
theorem minor2{b:Type*}[Fintype b](R:Matrix b b ℝ)(ps:R.PosSemidef)(u v:b):
 (R u v)^2≤ R u u*R v v:=by
 let f:Fin 2→b:=![u,v]
 have h:=((ps.submatrix f).det_nonneg)
 rw[Matrix.det_fin_two]at h
 have sy:R v u=R u v:=by
  have sm:Rᵀ=R:=by rw[←conjTranspose_eq_transpose_of_trivial,ps.isHermitian.eq]
  exact congrFun (congrFun sm u) v
 change 0≤ R u u*R v v-R u v*R v u at h
 rw[sy]at h;linarith only[h,show R u v ^ 2=R u v*R u v by ring]
end ErdosPointPetersenStock27
namespace ErdosPointPetersenStock27
open Finset Matrix SimpleGraph
theorem bitPattern {n:ℕ}(f:Fin n→Bool):∃q:Fin (2^n),∀i:Fin n,q.val.testBit i.val=f i:=by
 induction n with
 | zero=>exact ⟨0,fun j=>j.elim0⟩
 | succ n ih=>
   obtain ⟨q,hq⟩:=ih (fun i=>f i.succ)
   exact ⟨⟨Nat.bit (f 0) q.val,Nat.bit_lt_two_pow_succ_iff.mpr q.isLt⟩,fun i=>
     Fin.cases (Nat.testBit_bit_zero _ _) (fun j=>by rw[Fin.val_succ,Nat.testBit_bit_succ];exact hq j) i⟩

/-- Two-column saturation for an arbitrary graph and any genuine ten-site
integer principal block with a scaled inverse and four negative directions. -/
theorem pointPair {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4)
 (e:Fin 10→V)(q:V→Fin 1024)(contact:∀u i,(q u).val.testBit i.val=decide (G.Adj (e i) u))
 (B D:Matrix (Fin 10) (Fin 10) ℤ)(W:Matrix (Fin 10) (Fin 4) ℤ)(d:Fin 4→ℤ)
 (base:∀i j,(G.adjMatrix ℝ) (e i) (e j)=(B i j:ℝ))
 (sy:Dᵀ=D)(iv:B*D=(6:ℤ) • (1:Matrix (Fin 10) (Fin 10) ℤ))
 (pd:∀i,0<d i)(gm:Wᵀ*B*W=diagonal (fun i=> -d i)):
 let b (u:V)(i:Fin 10):ℤ:=if (q u).val.testBit i.val then 1 else 0
 let J (u v:V):ℤ:=∑j,(∑i,b u i*D i j)*b v j
 ∀u v,0 ≤ -J u u ∧ ((if G.Adj u v then (6:ℤ) else 0)-J u v)^2 ≤ (-J u u)*(-J v v):=by
 intro b J
 let A:=G.adjMatrix ℝ
 let T:Matrix V (Fin 10) ℝ:=fun v i=>if v=e i then 1 else 0
 let castM {m n:Type}(K:Matrix m n ℤ):Matrix m n ℝ:=fun i j=>(K i j:ℝ)
 have cm {m n k:Type}[Fintype n](U:Matrix m n ℤ)(V:Matrix n k ℤ):
     castM (U*V)=castM U*castM V:=by
   ext i j
   change (↑(∑x, U i x * V x j):ℝ)=∑x, (U i x:ℝ)*(V x j:ℝ)
   simp only[Int.cast_sum,Int.cast_mul]
 have principal:Tᵀ*A*T=castM B:=by
   ext i j
   change (∑k:V,(∑l:V,(if l=e i then (1:ℝ) else 0)*A l k)*(if k=e j then 1 else 0))=(B i j:ℝ)
   rw[←base i j]
   change (∑k:V,(∑l:V,(if l=e i then (1:ℝ) else 0)*A l k)*(if k=e j then 1 else 0))=A (e i) (e j)
   simp [mul_ite,ite_mul]
 let K:Matrix (Fin 10) (Fin 10) ℝ:=(6:ℝ)⁻¹ • castM D
 have dt:(castM D)ᵀ=castM D:=congrArg (fun M:Matrix (Fin 10) (Fin 10) ℤ=>castM M) sy
 have kt:Kᵀ=K:=by unfold K;rw[Matrix.transpose_smul,dt]
 have realInv:(Tᵀ*A*T)*K=1:=by
   have e:=congrArg (fun M:Matrix (Fin 10) (Fin 10) ℤ=>castM M) iv
   have sc:castM ((6:ℤ) • (1:Matrix (Fin 10) (Fin 10) ℤ))=(6:ℝ) • (1:Matrix (Fin 10) (Fin 10) ℝ):=by
     ext i j
     change (↑((6:ℤ)*((1:Matrix (Fin 10) (Fin 10) ℤ) i j)):ℝ)=(6:ℝ)*((1:Matrix (Fin 10) (Fin 10) ℝ) i j)
     simp only[Int.cast_mul,Matrix.one_apply];split_ifs <;>norm_num
   rw[cm,sc]at e
   rw[principal];unfold K;rw[Matrix.mul_smul,e,smul_smul];norm_num
 have realGram:(castM W)ᵀ*castM B*castM W=diagonal (fun i=> -(d i:ℝ)):=by
   have e:=congrArg (fun M:Matrix (Fin 4) (Fin 4) ℤ=>castM M) gm
   rw[cm,cm]at e
   refine e.trans ?_
   ext i j;by_cases eq:i=j <;>simp[castM,diagonal,eq]
 have neg (x:Fin 4→ℝ)(nz:x≠0):x ⬝ᵥ ((castM W)ᵀ*(Tᵀ*A*T)*castM W) *ᵥ x<0:=by
   rw[principal,realGram]
   obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h;exact nz (funext h)
   have pos (j):0<(d j:ℝ):=by exact_mod_cast pd j
   have g:0<∑j,(d j:ℝ)*x j^2:=sum_pos' (fun j _=>mul_nonneg (pos j).le (sq_nonneg _))
     ⟨i,mem_univ _,mul_pos (pos i) (sq_pos_of_ne_zero hi)⟩
   have id:x ⬝ᵥ (diagonal (fun i=> -(d i:ℝ))) *ᵥ x= -(∑j,(d j:ℝ)*x j^2):=by
     unfold dotProduct;rw[←sum_neg_distrib];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
   rw[id];exact neg_neg_of_pos g
 let R:=A-A*T*K*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,(G.isHermitian_adjMatrix ℝ).eq]
 have ps:R.PosSemidef:=by
   apply posSemidef_iff_dotProduct_mulVec.mpr;constructor
   · change (A-A*T*K*Tᵀ*A)ᴴ=A-A*T*K*Tᵀ*A
     rw[conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,atp]
     simp only[Matrix.transpose_mul,Matrix.transpose_transpose,kt,atp,Matrix.mul_assoc]
   · intro x
     simpa only[star_trivial,R]using schurPSD A (G.isHermitian_adjMatrix ℝ) T K realInv (castM W) neg cap x
 let X:=A*T
 have xt:Xᵀ=Tᵀ*A:=by change (A*T)ᵀ=Tᵀ*A;rw[Matrix.transpose_mul,atp]
 have xv (u:V)(i:Fin 10):X u i=(b u i:ℝ):=by
   change (∑j:V,(G.adjMatrix ℝ) u j*(if j=e i then 1 else 0))=_
   by_cases hu:G.Adj u (e i)
   · simp [mul_ite,hu,hu.symm,b,contact,adjMatrix_apply]
   · simp [mul_ite,hu,show ¬ G.Adj (e i) u from fun h=>hu h.symm,b,contact,adjMatrix_apply]
 have scaled (u v:V):(6:ℝ)*R u v=(((if G.Adj u v then (6:ℤ) else 0)-J u v:ℤ):ℝ):=by
   have eq:A*T*K*Tᵀ*A=(6:ℝ)⁻¹ • (X*castM D*Xᵀ):=by
     rw[xt];unfold K;rw[Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul];simp only[X,Matrix.mul_assoc]
   change (6:ℝ)*((A-A*T*K*Tᵀ*A) u v)=_
   rw[eq]
   have vy:(X*castM D*Xᵀ) u v=(J u v:ℝ):=by
     change (∑j:Fin 10,(∑i:Fin 10,X u i*(D i j:ℝ))*X v j)=(J u v:ℝ)
     simp only[xv,J,Int.cast_sum,Int.cast_mul]
   change (6:ℝ)*(A u v-(6:ℝ)⁻¹*((X*castM D*Xᵀ) u v))=_
   rw[vy];by_cases uv:G.Adj u v <;>simp [A,adjMatrix_apply,uv] <;>ring
 have dd (u:V):(6:ℝ)*R u u=(-J u u:ℤ):=by simpa only[G.loopless.irrefl u,if_false,zero_sub]using scaled u u
 intro u v
 constructor
 · have hz:=mul_nonneg (show (0:ℝ)≤6 by norm_num) (show 0≤ R u u from ps.diag_nonneg)
   rw[dd]at hz;exact_mod_cast hz
 · have hh:=minor2 R ps u v
   have sc:((6:ℝ)*R u v)^2≤ (6*R u u)*(6*R v v):=by nlinarith only[hh]
   rw[scaled,dd,dd]at sc;exact_mod_cast sc
end ErdosPointPetersenStock27

namespace ErdosPointPetersenStock27
open Finset Matrix
theorem matrixCertificate:
 let P (i j:Fin 10):Bool:=((#[896,608,336,176,524,266,134,73,37,19]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let D:Matrix (Fin 10) (Fin 10) ℤ:=fun i j=>(((#[#[2,-1,-1,-1,-1,-1,-1,2,2,2],#[-1,2,-1,-1,-1,2,2,-1,-1,2],#[-1,-1,2,-1,2,-1,2,-1,2,-1],#[-1,-1,-1,2,2,2,-1,2,-1,-1],#[-1,-1,2,2,2,-1,-1,-1,-1,2],#[-1,2,-1,2,-1,2,-1,-1,2,-1],#[-1,2,2,-1,-1,-1,2,2,-1,-1],#[2,-1,-1,2,-1,-1,2,2,-1,-1],#[2,-1,2,-1,-1,2,-1,-1,2,-1],#[2,2,-1,-1,2,-1,-1,-1,-1,2]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0)
 let A:Matrix (Fin 10) (Fin 10) ℤ:=fun i j=>if P i j then 1 else 0
 ∃(W:Matrix (Fin 10) (Fin 4) ℤ)(d:Fin 4→ℤ),
 (D:Matrix (Fin 10) (Fin 10) ℤ)ᵀ=D ∧ A*D=(6:ℤ) • (1:Matrix (Fin 10) (Fin 10) ℤ) ∧
 (∀i,0<d i) ∧ Wᵀ*A*W=diagonal (fun i=> -d i):=by
 intro P D A
 let W:Matrix (Fin 10) (Fin 4) ℤ:=fun i j=>(((#[#[0,2,2,2],#[1,-1,2,2],#[1,1,-2,2],#[1,1,1,-3],#[-1,-1,2,2],#[-1,1,-2,2],#[-1,1,1,-3],#[0,-2,-2,2],#[0,-2,1,-3],#[0,0,-3,-3]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0)
 let d:Fin 4→ℤ:=fun i=>(#[12,36,72,120]:Array ℤ)[i.val]?.getD 0
 refine ⟨W,d,?_,?_,?_,?_⟩
 · ext i j;fin_cases i <;>fin_cases j <;> rfl
 · ext i j;fin_cases i <;>fin_cases j <;> decide +kernel
 · intro i;fin_cases i <;> decide +kernel
 · ext i j;fin_cases i <;>fin_cases j <;> decide +kernel
end ErdosPointPetersenStock27
namespace ErdosPointPetersenStock27
open Finset Matrix
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem smallTables:
 let P (i j:Fin 10):Bool:=((#[896,608,336,176,524,266,134,73,37,19]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let D (i j:Fin 10):ℤ:=(((#[#[2,-1,-1,-1,-1,-1,-1,2,2,2],#[-1,2,-1,-1,-1,2,2,-1,-1,2],#[-1,-1,2,-1,2,-1,2,-1,2,-1],#[-1,-1,-1,2,2,2,-1,2,-1,-1],#[-1,-1,2,2,2,-1,-1,-1,-1,2],#[-1,2,-1,2,-1,2,-1,-1,2,-1],#[-1,2,2,-1,-1,-1,2,2,-1,-1],#[2,-1,-1,2,-1,-1,2,2,-1,-1],#[2,-1,2,-1,-1,2,-1,-1,2,-1],#[2,2,-1,-1,2,-1,-1,-1,-1,2]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0)
 let bz (q:ℕ)(i:Fin 10):ℤ:=if q.testBit i.val then 1 else 0
 let B (q r:ℕ):ℤ:=∑j:Fin 10,(∑i:Fin 10,bz q i*D i j)*bz r j
 let edge (i j:Fin 16):Bool:=
  if i.val=0 ∨ j.val=0 then false
  else if i.val=1 then decide (8 ≤ j.val)
  else if j.val=1 then decide (8 ≤ i.val)
  else if i.val<8 then
   if j.val<8 then decide ((i.val-2)/2=(j.val-2)/2 ∧ (i.val-2)%2≠(j.val-2)%2)
   else decide (((j.val-8).testBit ((i.val-2)/2))=decide ((i.val-2)%2=1))
  else if j.val<8 then decide (((i.val-8).testBit ((j.val-2)/2))=decide ((j.val-2)%2=1))
  else false
 ∃(mask:Fin 36→ℕ)(key:Fin 36→ℕ)(label:Fin 5→Fin 36→Fin 16),
 (∀q:Fin 1024,(∀i j:Fin 10,q.val.testBit i.val=true→q.val.testBit j.val=true→P i j=false)→
    0 ≤ -B q.val q.val→∃s,mask s=q.val) ∧
 (∀s,key s≤5) ∧
 (∀(s t:Fin 36)(e:Bool),(e=true→∀i:Fin 10,¬((mask s).testBit i.val=true ∧ (mask t).testBit i.val=true))→
    ((if e then (6:ℤ) else 0)-B (mask s) (mask t))^2≤ (-B (mask s) (mask s))*(-B (mask t) (mask t)) →
    (key s≠5→key t≠5→key s=key t) ∧
    ∀c:Fin 5,(key s=5 ∨ key s=c.val)→(key t=5 ∨ key t=c.val)→edge (label c s) (label c t)=e):=by
 intro P D bz B edge
 let slot (x k width:ℕ):ℕ:=(x >>> (k*width)) % (2^width)
 let ir:Fin 76→ℕ:=fun i=>(#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,32,33,36,37,48,49,64,65,72,73,80,81,96,97,112,113,128,130,132,134,144,146,160,164,176,256,258,264,266,272,274,320,328,336,384,386,400,402,512,516,520,524,544,548,576,584,608,640,644,672,676,768,776,832,840,896]:Array ℕ)[i.val]?.getD 0
 let ar36:Fin 36→ℕ:=fun i=>(#[0,7,11,13,14,15,19,37,49,73,81,97,112,113,134,146,164,176,266,274,328,336,386,400,402,524,548,584,608,644,672,676,776,832,840,896]:Array ℕ)[i.val]?.getD 0
 let iid (q:Fin 1024):Fin 76:=Fin.ofNat 76 (slot 861378579943711332706764383673388246830123998217013885878587778076835088054968902293397078126411204666056222257867093794829194576961730448244163544948705986080183561243362653576829134469370678094947835148238970465560452140892193857668933528632318925430422632508590782483540686456751715351527560295952670279942140565995527428973011181360698637292903740069952919789943465125268757246697733615990369795163504589710423403703117392621471036260235759533034209526441000129702345266175513930914034072375556846827991323869128446157707624639959621288547525299634431916032537514508338135349670834332136281146503943844196734913840396506266769794752312251196937772570545162900196611730243732317048836857759058233142425774971529465331802339496417086725816394989018520079991945613233306417069919644552383161730390672286806770436943204981662488775271856024749608364573721379834139909718078278996887115288966880895080869998182999574365505710928729087891478199548884747568570599585443655331853876383851595216846519789139802621857229085796598763755136521847438040733232525691733966752407749141239780692165581837644891381522832378251916131755969616165141801668037405357511504700919864825212801604947353298966504125484294993420869973731177845474690504351491168774084981766606982884381279204781055296848702062883629832234810763970521764504253793145594288579421313187081281978925392698282818792647100890777066846781588603531388494087976174950246473930960292030952630180602943874941035226153528930826161632260123881028785376091889563681600047239616937224159795323535567298123271605817235359436289879401951516966618261832678854727493178816139776201544138750613450790030980722781290148738043830469613796473339403566592330075724412017181359093482865294473229189174216491354769849920474432291866264180052863955628710900206312486912041045124456450553005829491845035999554554972166303837354633711665236433493902445543552 q.val 7)
 let conflict (q:Fin 1024):ℕ:=slot 2006570804053049623327210597486142828167618420201539805232727380545187350854205840112695533242951083435476603944997088736729075222786758558023458309488049358436315232948758127068692344710472496571702820251875770241698034437488165802942990496082859930778040623929225103149475199261284074209720182735620919704186858033728428539922895340960283845975758794566154504768500325540154856562014171471939616042173078160880108568815146017847809353132444969489756861058039260396118573754532473632989277077754291263073638739000718420794717189928092605212717772513775285071476893134343531971564515873957836249719028491066004777416446032363165021807390915839098548034026392796836542045862303437957966697927348166121390146164661207002822179423667993768436137703394980519887120213713942385218743823315580987983649548106173607384239847609201481364048378466370126237166929521459017766246478708193884947079182994702883699147608998329403538963760165743801531662550936837450991252950257662462498604070685711288550351583132877179989541921375100301008589407098904903848619897067794274193522990769840668468066370146684626181557136365257532199967124562868654957174029587344773704143577036721104497741816514405006315771480906589698932488956607601726046568905971015829308774796631439190037695370711485842445551312585343196449417367775880227672066320083453421516120206478515494437110319753703952925111252703772212032773339170843545567711102838181523156384666297702588473399017714984405665342207327134930982725645082749027593591374553000742126890351629132539417708340692253206182999748095550654626571022992929321905432306352398991954119245729133506332442602776016270959662080347796399902780549599831055534138123872019497693562234490490420389779058515189749503196541581108683808835876181127538591755149956249255669203915704524084369652145251591644114029380651110852025391906768912449564094114179449408784472251855882523058261840245803225996188722725392497940002467764975578410563688072440921328045540996411158758101404233265072660744833945152767065904055728755206528341460409234740835105528929998823835248572369193770947366865653403833921363344672716759783441616896911338294210455656202240 q.val 7
 let badi (q:Fin 1024):Fin 10:=Fin.ofNat 10 ((conflict q)/10)
 let badj (q:Fin 1024):Fin 10:=Fin.ofNat 10 ((conflict q)%10)
 let sid (s:Fin 76):Fin 36:=Fin.ofNat 36 (slot 103325732191036554790881155478146864574226053603111589004967871364077337327166898110866211938067570896991128587257247145676237342825775104 s.val 6)
 let coeff (i:Fin 36)(j:Fin 10):ℤ:=(((#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,-3,0,0,3,0,3,3],#[0,0,-3,0,0,3,0,3,0,3],#[0,-3,0,0,3,0,0,3,3,0],#[-3,0,0,0,3,3,3,0,0,0],#[-1,-1,-1,-1,2,2,2,2,2,2],#[0,0,0,0,0,0,0,0,0,6],#[0,0,0,0,0,0,0,0,6,0],#[0,0,0,3,0,0,-3,0,3,3],#[0,0,0,0,0,0,0,6,0,0],#[0,0,3,0,0,-3,0,3,0,3],#[0,3,0,0,-3,0,0,3,3,0],#[-3,3,3,3,0,0,0,0,0,0],#[-1,2,2,2,-1,-1,-1,2,2,2],#[0,0,0,0,0,0,6,0,0,0],#[0,0,0,3,0,0,3,0,-3,3],#[0,0,0,3,0,0,3,0,3,-3],#[0,0,0,6,0,0,0,0,0,0],#[0,0,0,0,0,6,0,0,0,0],#[0,0,3,0,0,3,0,-3,0,3],#[0,0,3,0,0,3,0,3,0,-3],#[0,0,6,0,0,0,0,0,0,0],#[3,0,0,0,-3,3,3,0,0,0],#[3,-3,3,3,0,0,0,0,0,0],#[2,-1,2,2,-1,2,2,-1,-1,2],#[0,0,0,0,6,0,0,0,0,0],#[0,3,0,0,3,0,0,-3,3,0],#[0,3,0,0,3,0,0,3,-3,0],#[0,6,0,0,0,0,0,0,0,0],#[3,0,0,0,3,-3,3,0,0,0],#[3,3,-3,3,0,0,0,0,0,0],#[2,2,-1,2,2,-1,2,-1,2,-1],#[3,0,0,0,3,3,-3,0,0,0],#[3,3,3,-3,0,0,0,0,0,0],#[2,2,2,-1,2,2,-1,2,-1,-1],#[6,0,0,0,0,0,0,0,0,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0)
 let tab (i:Fin 36)(j:Fin 36):ℤ:=(((#[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-3,-3,-3,-3,0,0,0,0,3,3,3,3,0,0,0,0,0,3,3,6,3,3,3,0,3,3,6,3,3,3,3,9,6,6],#[0,-3,0,-3,-3,-3,0,0,3,0,0,3,3,3,0,3,3,6,0,0,0,0,3,3,3,0,3,3,6,3,9,6,3,3,3,6],#[0,-3,-3,0,-3,-3,0,0,3,0,3,0,3,3,0,3,3,6,0,3,3,6,3,9,6,0,0,0,0,3,3,3,3,3,3,6],#[0,-3,-3,-3,0,-3,0,0,3,0,3,3,9,6,0,3,3,6,0,3,3,6,0,3,3,0,3,3,6,0,3,3,0,3,3,0],#[0,-3,-3,-3,-3,-4,0,0,3,0,3,3,6,5,0,3,3,6,0,3,3,6,3,6,5,0,3,3,6,3,6,5,3,6,5,6],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,6,6,6,6,6,6,6,6],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,6,6,6,6,0,0,0,0,0,0,0,6,6,6,6],#[0,0,3,3,3,3,0,0,0,0,-3,-3,-3,-3,0,0,0,0,6,3,3,0,3,3,3,6,3,3,0,3,3,3,9,3,6,6],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,6,0,0,0,0,6,6,6,0,0,0,0,6,6,6,0,0,0,6],#[0,3,0,3,3,3,0,0,-3,0,0,-3,-3,-3,6,3,3,0,0,0,0,0,3,3,3,6,3,3,0,9,3,6,3,3,3,6],#[0,3,3,0,3,3,0,0,-3,0,-3,0,-3,-3,6,3,3,0,6,3,3,0,9,3,6,0,0,0,0,3,3,3,3,3,3,6],#[0,3,3,3,9,6,0,0,-3,0,-3,-3,0,-3,6,3,3,0,6,3,3,0,3,0,3,6,3,3,0,3,0,3,3,0,3,0],#[0,3,3,3,6,5,0,0,-3,0,-3,-3,-3,-4,6,3,3,0,6,3,3,0,6,3,5,6,3,3,0,6,3,5,6,3,5,6],#[0,0,0,0,0,0,0,0,0,6,6,6,6,6,0,0,0,0,0,0,6,6,0,0,0,0,0,6,6,0,0,0,0,6,6,0],#[0,0,3,3,3,3,0,0,0,6,3,3,3,3,0,0,0,0,0,-3,3,0,-3,-3,-3,6,3,9,6,3,3,3,3,3,6,0],#[0,0,3,3,3,3,0,0,0,6,3,3,3,3,0,0,0,0,6,3,9,6,3,3,3,0,-3,3,0,-3,-3,-3,3,3,6,0],#[0,0,6,6,6,6,0,0,0,6,0,0,0,0,0,0,0,0,6,0,6,0,0,0,0,6,0,6,0,0,0,0,6,0,6,0],#[0,0,0,0,0,0,0,6,6,0,0,6,6,6,0,0,6,6,0,0,0,0,0,0,0,0,6,0,6,0,6,6,0,0,0,0],#[0,3,0,3,3,3,0,6,3,0,0,3,3,3,0,-3,3,0,0,0,0,0,-3,-3,-3,6,9,3,6,3,3,6,3,3,3,0],#[0,3,0,3,3,3,0,6,3,0,0,3,3,3,6,3,9,6,0,0,0,0,3,3,3,0,3,-3,0,3,3,6,-3,-3,-3,0],#[0,6,0,6,6,6,0,6,0,0,0,0,0,0,6,0,6,0,0,0,0,0,0,0,0,6,6,0,0,6,0,6,0,0,0,0],#[0,3,3,3,0,3,0,6,3,6,3,9,3,6,0,-3,3,0,0,-3,3,0,0,-3,-3,0,3,3,6,0,3,3,0,3,3,0],#[0,3,3,9,3,6,0,6,3,6,3,3,0,3,0,-3,3,0,0,-3,3,0,-3,0,-3,6,3,3,0,3,0,3,3,0,3,0],#[0,3,3,6,3,5,0,6,3,6,3,6,3,5,0,-3,3,0,0,-3,3,0,-3,-3,-4,6,6,6,6,3,3,5,3,3,5,0],#[0,0,0,0,0,0,6,0,6,0,6,0,6,6,0,6,0,6,0,6,0,6,0,6,6,0,0,0,0,0,0,0,0,0,0,0],#[0,3,3,0,3,3,6,0,3,0,3,0,3,3,0,3,-3,0,6,9,3,6,3,3,6,0,0,0,0,-3,-3,-3,3,3,3,0],#[0,3,3,0,3,3,6,0,3,0,3,0,3,3,6,9,3,6,0,3,-3,0,3,3,6,0,0,0,0,3,3,3,-3,-3,-3,0],#[0,6,6,0,6,6,6,0,0,0,0,0,0,0,6,6,0,0,6,6,0,0,6,0,6,0,0,0,0,0,0,0,0,0,0,0],#[0,3,3,3,0,3,6,0,3,6,9,3,3,6,0,3,-3,0,0,3,3,6,0,3,3,0,-3,3,0,0,-3,-3,0,3,3,0],#[0,3,9,3,3,6,6,0,3,6,3,3,0,3,0,3,-3,0,6,3,3,0,3,0,3,0,-3,3,0,-3,0,-3,3,0,3,0],#[0,3,6,3,3,5,6,0,3,6,6,3,3,5,0,3,-3,0,6,6,6,6,3,3,5,0,-3,3,0,-3,-3,-4,3,3,5,0],#[0,3,3,3,0,3,6,6,9,0,3,3,3,6,0,3,3,6,0,3,-3,0,0,3,3,0,3,-3,0,0,3,3,0,-3,-3,0],#[0,9,3,3,3,6,6,6,3,0,3,3,0,3,6,3,3,0,0,3,-3,0,3,0,3,0,3,-3,0,3,0,3,-3,0,-3,0],#[0,6,3,3,3,5,6,6,6,0,3,3,3,5,6,6,6,6,0,3,-3,0,3,3,5,0,3,-3,0,3,3,5,-3,-3,-4,0],#[0,6,6,6,0,6,6,6,6,6,6,6,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0)
 let key (s:Fin 36):ℕ:=slot 223215701458825446083582921807077 s.val 3
 let label (c:Fin 5)(s:Fin 36):Fin 16:=Fin.ofNat 16 (slot ((#[20966855646897766114772305471612613720801280,20910692820052343076214074432929500236349440,2787593231545644346775193519797966567669760,2787614438242321744153744862716235446487040,2874705456526149243764633088195465589031040]:Array ℕ)[c.val]?.getD 0) s.val 4)
 let shared (s t:Fin 36):Fin 10:=Fin.ofNat 10 ((ar36 s &&& ar36 t).log2)
 let legal (s t:Fin 36)(e:Bool):Bool:=(((if e then #[0,51810140160,36775788544,34378743808,270671872,44302471168,68685922304,64457801728,51573424128,38147440640,36540792832,34376794112,33832992,39229603856,26175618560,17481859584,17182228992,21643919932,3556981120,2449473664,2147631232,2785099962,268444288,33555104,503319176,27964736,19136576,16924736,21807222,2105920,262752,3933764,139456,16608,246210,12270] else #[68719476735,34063299,37504709,503597769,39229604561,33833697,33554431,4261675007,270779331,30572036095,272500421,505547465,44302471873,270672577,42543858175,34362343875,34661974467,47075556803,65162495615,34363819589,34665662021,65934376773,39231832145,44302749761,34379022401,68691511999,34863205001,34865416841,68697669513,39498170513,44336042113,36809359489,39500136977,44336288257,51843957249,68719464465]):Array ℕ)[s.val]?.getD 0).testBit t.val
 let First (q:Fin 1024):Prop:=ir (iid q)=q.val ∨ q.val.testBit (badi q).val=true ∧ q.val.testBit (badj q).val=true ∧ P (badi q) (badj q)=true
 let Second (s:Fin 76):Prop:=ar36 (sid s)=ir s ∨ -B (ir s) (ir s)<0
 have block00:∀j:Fin 64,First ⟨0+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block01:∀j:Fin 64,First ⟨64+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block02:∀j:Fin 64,First ⟨128+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block03:∀j:Fin 64,First ⟨192+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block04:∀j:Fin 64,First ⟨256+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block05:∀j:Fin 64,First ⟨320+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block06:∀j:Fin 64,First ⟨384+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block07:∀j:Fin 64,First ⟨448+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block08:∀j:Fin 64,First ⟨512+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block09:∀j:Fin 64,First ⟨576+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block10:∀j:Fin 64,First ⟨640+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block11:∀j:Fin 64,First ⟨704+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block12:∀j:Fin 64,First ⟨768+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block13:∀j:Fin 64,First ⟨832+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block14:∀j:Fin 64,First ⟨896+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have block15:∀j:Fin 64,First ⟨960+j.val,by omega⟩:=by dsimp only [First,ir,iid,slot,badi,badj,conflict,P]; decide +kernel
 have first (q:Fin 1024):First q:=by
  let k:Fin 16:=⟨q.val/64,by omega⟩
  let s:Fin 64:=⟨q.val%64,by omega⟩
  have eq:q.val=64*k.val+s.val:=by dsimp only[k,s];omega
  by_cases e:k.val=0
  · have hh:q=⟨0+s.val,by omega⟩:=Fin.ext (by change q.val=0+s.val;omega)
    rw[hh];exact block00 s
  by_cases e:k.val=1
  · have hh:q=⟨64+s.val,by omega⟩:=Fin.ext (by change q.val=64+s.val;omega)
    rw[hh];exact block01 s
  by_cases e:k.val=2
  · have hh:q=⟨128+s.val,by omega⟩:=Fin.ext (by change q.val=128+s.val;omega)
    rw[hh];exact block02 s
  by_cases e:k.val=3
  · have hh:q=⟨192+s.val,by omega⟩:=Fin.ext (by change q.val=192+s.val;omega)
    rw[hh];exact block03 s
  by_cases e:k.val=4
  · have hh:q=⟨256+s.val,by omega⟩:=Fin.ext (by change q.val=256+s.val;omega)
    rw[hh];exact block04 s
  by_cases e:k.val=5
  · have hh:q=⟨320+s.val,by omega⟩:=Fin.ext (by change q.val=320+s.val;omega)
    rw[hh];exact block05 s
  by_cases e:k.val=6
  · have hh:q=⟨384+s.val,by omega⟩:=Fin.ext (by change q.val=384+s.val;omega)
    rw[hh];exact block06 s
  by_cases e:k.val=7
  · have hh:q=⟨448+s.val,by omega⟩:=Fin.ext (by change q.val=448+s.val;omega)
    rw[hh];exact block07 s
  by_cases e:k.val=8
  · have hh:q=⟨512+s.val,by omega⟩:=Fin.ext (by change q.val=512+s.val;omega)
    rw[hh];exact block08 s
  by_cases e:k.val=9
  · have hh:q=⟨576+s.val,by omega⟩:=Fin.ext (by change q.val=576+s.val;omega)
    rw[hh];exact block09 s
  by_cases e:k.val=10
  · have hh:q=⟨640+s.val,by omega⟩:=Fin.ext (by change q.val=640+s.val;omega)
    rw[hh];exact block10 s
  by_cases e:k.val=11
  · have hh:q=⟨704+s.val,by omega⟩:=Fin.ext (by change q.val=704+s.val;omega)
    rw[hh];exact block11 s
  by_cases e:k.val=12
  · have hh:q=⟨768+s.val,by omega⟩:=Fin.ext (by change q.val=768+s.val;omega)
    rw[hh];exact block12 s
  by_cases e:k.val=13
  · have hh:q=⟨832+s.val,by omega⟩:=Fin.ext (by change q.val=832+s.val;omega)
    rw[hh];exact block13 s
  by_cases e:k.val=14
  · have hh:q=⟨896+s.val,by omega⟩:=Fin.ext (by change q.val=896+s.val;omega)
    rw[hh];exact block14 s
  by_cases e:k.val=15
  · have hh:q=⟨960+s.val,by omega⟩:=Fin.ext (by change q.val=960+s.val;omega)
    rw[hh];exact block15 s
  omega
 have second:∀s:Fin 76,Second s:=by dsimp only [Second,ar36,sid,ir,B,bz,D,slot]; decide +kernel
 have coeffOk:∀(s:Fin 36)(j:Fin 10),(∑i,bz (ar36 s) i*D i j)=coeff s j:=by dsimp only [bz,ar36,D,coeff]; decide +kernel
 have tab00:∀r:Fin 36,(∑j,coeff 0 j*bz (ar36 r) j)=tab 0 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab01:∀r:Fin 36,(∑j,coeff 1 j*bz (ar36 r) j)=tab 1 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab02:∀r:Fin 36,(∑j,coeff 2 j*bz (ar36 r) j)=tab 2 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab03:∀r:Fin 36,(∑j,coeff 3 j*bz (ar36 r) j)=tab 3 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab04:∀r:Fin 36,(∑j,coeff 4 j*bz (ar36 r) j)=tab 4 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab05:∀r:Fin 36,(∑j,coeff 5 j*bz (ar36 r) j)=tab 5 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab06:∀r:Fin 36,(∑j,coeff 6 j*bz (ar36 r) j)=tab 6 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab07:∀r:Fin 36,(∑j,coeff 7 j*bz (ar36 r) j)=tab 7 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab08:∀r:Fin 36,(∑j,coeff 8 j*bz (ar36 r) j)=tab 8 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab09:∀r:Fin 36,(∑j,coeff 9 j*bz (ar36 r) j)=tab 9 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab10:∀r:Fin 36,(∑j,coeff 10 j*bz (ar36 r) j)=tab 10 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab11:∀r:Fin 36,(∑j,coeff 11 j*bz (ar36 r) j)=tab 11 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab12:∀r:Fin 36,(∑j,coeff 12 j*bz (ar36 r) j)=tab 12 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab13:∀r:Fin 36,(∑j,coeff 13 j*bz (ar36 r) j)=tab 13 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab14:∀r:Fin 36,(∑j,coeff 14 j*bz (ar36 r) j)=tab 14 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab15:∀r:Fin 36,(∑j,coeff 15 j*bz (ar36 r) j)=tab 15 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab16:∀r:Fin 36,(∑j,coeff 16 j*bz (ar36 r) j)=tab 16 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab17:∀r:Fin 36,(∑j,coeff 17 j*bz (ar36 r) j)=tab 17 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab18:∀r:Fin 36,(∑j,coeff 18 j*bz (ar36 r) j)=tab 18 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab19:∀r:Fin 36,(∑j,coeff 19 j*bz (ar36 r) j)=tab 19 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab20:∀r:Fin 36,(∑j,coeff 20 j*bz (ar36 r) j)=tab 20 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab21:∀r:Fin 36,(∑j,coeff 21 j*bz (ar36 r) j)=tab 21 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab22:∀r:Fin 36,(∑j,coeff 22 j*bz (ar36 r) j)=tab 22 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab23:∀r:Fin 36,(∑j,coeff 23 j*bz (ar36 r) j)=tab 23 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab24:∀r:Fin 36,(∑j,coeff 24 j*bz (ar36 r) j)=tab 24 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab25:∀r:Fin 36,(∑j,coeff 25 j*bz (ar36 r) j)=tab 25 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab26:∀r:Fin 36,(∑j,coeff 26 j*bz (ar36 r) j)=tab 26 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab27:∀r:Fin 36,(∑j,coeff 27 j*bz (ar36 r) j)=tab 27 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab28:∀r:Fin 36,(∑j,coeff 28 j*bz (ar36 r) j)=tab 28 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab29:∀r:Fin 36,(∑j,coeff 29 j*bz (ar36 r) j)=tab 29 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab30:∀r:Fin 36,(∑j,coeff 30 j*bz (ar36 r) j)=tab 30 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab31:∀r:Fin 36,(∑j,coeff 31 j*bz (ar36 r) j)=tab 31 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab32:∀r:Fin 36,(∑j,coeff 32 j*bz (ar36 r) j)=tab 32 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab33:∀r:Fin 36,(∑j,coeff 33 j*bz (ar36 r) j)=tab 33 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab34:∀r:Fin 36,(∑j,coeff 34 j*bz (ar36 r) j)=tab 34 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tab35:∀r:Fin 36,(∑j,coeff 35 j*bz (ar36 r) j)=tab 35 r:=by dsimp only [coeff,ar36,bz,tab]; decide +kernel
 have tabOk (s r:Fin 36):(∑j,coeff s j*bz (ar36 r) j)=tab s r:=by
  fin_cases s
  · exact tab00 r
  · exact tab01 r
  · exact tab02 r
  · exact tab03 r
  · exact tab04 r
  · exact tab05 r
  · exact tab06 r
  · exact tab07 r
  · exact tab08 r
  · exact tab09 r
  · exact tab10 r
  · exact tab11 r
  · exact tab12 r
  · exact tab13 r
  · exact tab14 r
  · exact tab15 r
  · exact tab16 r
  · exact tab17 r
  · exact tab18 r
  · exact tab19 r
  · exact tab20 r
  · exact tab21 r
  · exact tab22 r
  · exact tab23 r
  · exact tab24 r
  · exact tab25 r
  · exact tab26 r
  · exact tab27 r
  · exact tab28 r
  · exact tab29 r
  · exact tab30 r
  · exact tab31 r
  · exact tab32 r
  · exact tab33 r
  · exact tab34 r
  · exact tab35 r
 have eval (s t:Fin 36):B (ar36 s) (ar36 t)=tab s t:=by
  unfold B;simp_rw[coeffOk];exact tabOk s t
 let test (s t:Fin 36)(e:Bool):Prop:=
  (e=true→¬((ar36 s).testBit (shared s t).val=true ∧ (ar36 t).testBit (shared s t).val=true)) ∧
  ((if e then (6:ℤ) else 0)-tab s t)^2≤ (-tab s s)*(-tab t t)
 have fromTest:∀(s t:Fin 36)(e:Bool),test s t e→legal s t e=true:=by dsimp only [test,legal,ar36,shared,tab]; decide +kernel
 have keys:∀(s t:Fin 36)(e:Bool),legal s t e=true→key s≠5→key t≠5→key s=key t:=by dsimp only [legal,key,slot]; decide +kernel
 have bounded:∀s:Fin 36,key s≤5:=by dsimp only [key,slot]; decide +kernel
 have labels0:∀(s t:Fin 36)(e:Bool),legal s t e=true→(key s=5 ∨ key s=0)→(key t=5 ∨ key t=0)→edge (label 0 s) (label 0 t)=e:=by dsimp only [legal,key,slot,label,edge]; decide +kernel
 have labels1:∀(s t:Fin 36)(e:Bool),legal s t e=true→(key s=5 ∨ key s=1)→(key t=5 ∨ key t=1)→edge (label 1 s) (label 1 t)=e:=by dsimp only [legal,key,slot,label,edge]; decide +kernel
 have labels2:∀(s t:Fin 36)(e:Bool),legal s t e=true→(key s=5 ∨ key s=2)→(key t=5 ∨ key t=2)→edge (label 2 s) (label 2 t)=e:=by dsimp only [legal,key,slot,label,edge]; decide +kernel
 have labels3:∀(s t:Fin 36)(e:Bool),legal s t e=true→(key s=5 ∨ key s=3)→(key t=5 ∨ key t=3)→edge (label 3 s) (label 3 t)=e:=by dsimp only [legal,key,slot,label,edge]; decide +kernel
 have labels4:∀(s t:Fin 36)(e:Bool),legal s t e=true→(key s=5 ∨ key s=4)→(key t=5 ∨ key t=4)→edge (label 4 s) (label 4 t)=e:=by dsimp only [legal,key,slot,label,edge]; decide +kernel
 have labels (c:Fin 5)(s t:Fin 36)(e:Bool)(h:legal s t e=true)(a:key s=5 ∨ key s=c.val)(b:key t=5 ∨ key t=c.val):
  edge (label c s) (label c t)=e:=by
  fin_cases c
  · exact labels0 s t e h a b
  · exact labels1 s t e h a b
  · exact labels2 s t e h a b
  · exact labels3 s t e h a b
  · exact labels4 s t e h a b
 refine ⟨ar36,key,label,?_,bounded,?_⟩
 · intro q independent nonnegative
   rcases first q with eq | ⟨v,w,edgeYes⟩
   · rcases second (iid q) with active | neg
     · exact ⟨sid (iid q),active.trans eq⟩
     · rw[eq]at neg;exact False.elim ((not_lt_of_ge nonnegative) neg)
   · have no:=independent (badi q) (badj q) v w
     rw[edgeYes]at no;contradiction
 · intro s t e independent minor
   have ok:legal s t e=true:=by
    apply fromTest
    constructor
    · exact fun ee=>independent ee (shared s t)
    · simpa only[eval]using minor
   exact ⟨keys s t e ok,fun c=>labels c s t e ok⟩
end ErdosPointPetersenStock27
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H2:=by
 intro noP paired V _ _ G _ tri four
 let P (i j:Fin 10):Bool:=((#[896,608,336,176,524,266,134,73,37,19]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let D (i j:Fin 10):ℤ:=(((#[#[2,-1,-1,-1,-1,-1,-1,2,2,2],#[-1,2,-1,-1,-1,2,2,-1,-1,2],#[-1,-1,2,-1,2,-1,2,-1,2,-1],#[-1,-1,-1,2,2,2,-1,2,-1,-1],#[-1,-1,2,2,2,-1,-1,-1,-1,2],#[-1,2,-1,2,-1,2,-1,-1,2,-1],#[-1,2,2,-1,-1,-1,2,2,-1,-1],#[2,-1,-1,2,-1,-1,2,2,-1,-1],#[2,-1,2,-1,-1,2,-1,-1,2,-1],#[2,2,-1,-1,2,-1,-1,-1,-1,2]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0)
 let bz (q:ℕ)(i:Fin 10):ℤ:=if q.testBit i.val then 1 else 0
 let B (q r:ℕ):ℤ:=∑j:Fin 10,(∑i:Fin 10,bz q i*D i j)*bz r j
 let edge (i j:Fin 16):Bool:=
  if i.val=0 ∨ j.val=0 then false
  else if i.val=1 then decide (8 ≤ j.val)
  else if j.val=1 then decide (8 ≤ i.val)
  else if i.val<8 then
   if j.val<8 then decide ((i.val-2)/2=(j.val-2)/2 ∧ (i.val-2)%2≠(j.val-2)%2)
   else decide (((j.val-8).testBit ((i.val-2)/2))=decide ((i.val-2)%2=1))
  else if j.val<8 then decide (((i.val-8).testBit ((j.val-2)/2))=decide ((j.val-2)%2=1))
  else false
 let A:Matrix (Fin 10) (Fin 10) ℤ:=fun i j=>if P i j then 1 else 0
 by_cases ht:∃f:Fin 10→V,∀i j,G.Adj (f i) (f j) ↔ P i j=true
 · obtain ⟨f,pf⟩:=ht
   classical
   obtain ⟨W,d,sy,iv,pos,gm⟩:=ErdosPointPetersenStock27.matrixCertificate
   let q (v:V):Fin 1024:=(ErdosPointPetersenStock27.bitPattern (fun i:Fin 10=>decide (G.Adj (f i) v))).choose
   have qc (v:V)(i:Fin 10):(q v).val.testBit i.val=decide (G.Adj (f i) v):=
     (ErdosPointPetersenStock27.bitPattern (fun i:Fin 10=>decide (G.Adj (f i) v))).choose_spec i
   have ab (i j:Fin 10):(G.adjMatrix ℝ) (f i) (f j)=(A i j:ℝ):=by
     rw[adjMatrix_apply];simp only[A,pf i j];cases P i j <;>norm_num
   have hh:=ErdosPointPetersenStock27.pointPair G four.le f q qc A D W d ab sy iv pos gm
   change ∀u v,0 ≤ -B (q u).val (q u).val ∧
     ((if G.Adj u v then (6:ℤ) else 0)-B (q u).val (q v).val)^2 ≤
     (-B (q u).val (q u).val)*(-B (q v).val (q v).val) at hh
   obtain ⟨mask,key,label,first,range,check⟩:=ErdosPointPetersenStock27.smallTables
   have typed (u:V):∃s,mask s=(q u).val:=by
     refine first (q u) ?_ (hh u u).1
     intro i j ix jx
     cases pe:P i j with
     | false=>exact pe
     | true=>
       have ei:G.Adj (f i) u:=of_decide_eq_true ((qc u i).symm.trans ix)
       have ej:G.Adj (f j) u:=of_decide_eq_true ((qc u j).symm.trans jx)
       exact False.elim (tri {f i,f j,u} (is3Clique_triple_iff.mpr ⟨(pf i j).mpr pe,ei,ej⟩))
   let s (v:V):Fin 36:=(typed v).choose
   have eq (v:V):mask (s v)=(q v).val:=(typed v).choose_spec
   have compat (u v:V):
     (key (s u)≠5→key (s v)≠5→key (s u)=key (s v)) ∧
     ∀c:Fin 5,(key (s u)=5 ∨ key (s u)=c.val)→(key (s v)=5 ∨ key (s v)=c.val)→
        edge (label c (s u)) (label c (s v))=decide (G.Adj u v):=by
     apply check (s u) (s v) (decide (G.Adj u v))
     · intro ed i both
       rw[eq u, qc u i,eq v,qc v i]at both
       exact tri {f i,u,v} (is3Clique_triple_iff.mpr ⟨of_decide_eq_true both.1,of_decide_eq_true both.2,of_decide_eq_true ed⟩)
     · rw[eq u,eq v]
       change ((if decide (G.Adj u v) = true then (6:ℤ) else 0)-B (q u).val (q v).val)^2 ≤
         (-B (q u).val (q u).val)*(-B (q v).val (q v).val)
       simpa only[decide_eq_true_eq] using (hh u v).2
   have centre:∃(c:Fin 5),∀v,key (s v)=5 ∨ key (s v)=c.val:=by
     by_cases ne:∃v,key (s v)≠5
     · obtain ⟨w,hw⟩:=ne
       refine ⟨⟨key (s w),by have b:=range (s w);omega⟩,?_⟩
       intro v
       by_cases ht:key (s v)=5
       · exact Or.inl ht
       · exact Or.inr ((compat v w).1 ht hw)
     · exact ⟨0,fun v=>Or.inl (by by_contra x;exact ne ⟨v,x⟩)⟩
   obtain ⟨c,hc⟩:=centre
   apply paired V G
   refine ⟨fun v=>label c (s v),?_⟩
   intro u v uv
   exact ((compat u v).2 c (hc u) (hc v)).trans (decide_eq_true uv)
 · exact noP V G tri four ht
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3
