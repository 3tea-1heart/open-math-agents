import OMAStatements.S_mo_467292
open scoped Matrix
namespace Part1Test
abbrev Mat:=Matrix (Fin 6) (Fin 6) ℂ
local instance:LieRing Mat:=LieRing.ofAssociativeRing
noncomputable local instance:LieAlgebra ℝ Mat:=LieAlgebra.ofAssociativeAlgebra
open OMA.S_mo_467292 (suSix IsOrthogonalDecomposition)
lemma _cQ (M:Mat):(star M).trace=star M.trace:=by
 simp [Matrix.trace,Matrix.diag,Matrix.star_apply]
lemma _eJ (M:Mat) :
 let S:=(1/2:ℂ)•(M - star M)
 S - (S.trace/6)•(1:Mat)∈suSix:=by
 intro S
 have hSstar:star S=-S:=by
  ext i j
  simp [S,Matrix.star_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
 have hStr:star S.trace=-S.trace:=by
  rw [←_cQ,hSstar,Matrix.trace_neg]
 constructor
 · ext i j
   simp only [Matrix.star_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,star_sub,star_mul',star_div₀]
   have h1:star (S j i)=-S i j:=by
    have:=congrFun (congrFun hSstar i) j
    simpa [Matrix.star_apply] using this
   rw [h1,hStr]
   have h6:star (6:ℂ)=6:=by norm_num
   rw [h6]
   by_cases hij:i=j <;> simp [hij,eq_comm] <;> ring
 · simp [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
lemma _eK (M:Mat) :
 let T:=(-(1/2:ℂ)*Complex.I)•(M+star M)
 T - (T.trace/6)•(1:Mat)∈suSix:=by
 intro T
 have hTstar:star T=-T:=by
  ext i j
  simp [T,Matrix.star_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 have hTtr:star T.trace=-T.trace:=by
  rw [←_cQ,hTstar,Matrix.trace_neg]
 constructor
 · ext i j
   simp only [Matrix.star_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,star_sub,star_mul',star_div₀]
   have h1:star (T j i)=-T i j:=by
    have:=congrFun (congrFun hTstar i) j
    simpa [Matrix.star_apply] using this
   rw [h1,hTtr]
   have h6:star (6:ℂ)=6:=by norm_num
   rw [h6]
   by_cases hij:i=j <;> simp [hij,eq_comm] <;> ring
 · simp [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
noncomputable def _aq:Mat ≃ₗ[ℝ] suSix × suSix × ℂ where
 toFun M:=
  let S:=(1/2:ℂ)•(M - star M)
  let T:=(-(1/2:ℂ)*Complex.I)•(M+star M)
  (⟨S - (S.trace/6)•1,_eJ M⟩,
   ⟨T - (T.trace/6)•1,_eK M⟩,
   M.trace/6)
 invFun p:=p.1.val+Complex.I•p.2.1.val+p.2.2•(1:Mat)
 map_add' M N:=by
  apply Prod.ext
  · apply Subtype.ext
    change ((1/2:ℂ)•((M+N) - star (M+N)) - _) =
     ((1/2:ℂ)•(M - star M) - _)+((1/2:ℂ)•(N - star N) - _)
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
     smul_eq_mul,star_add,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul]
    ring
  · apply Prod.ext
    · apply Subtype.ext
      change ((-(1/2:ℂ)*Complex.I)•((M+N)+star (M+N)) - _) =
       ((-(1/2:ℂ)*Complex.I)•(M+star M) - _) +
       ((-(1/2:ℂ)*Complex.I)•(N+star N) - _)
      ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
       smul_eq_mul,star_add,Matrix.trace_add,Matrix.trace_smul]
      ring
    · simp [Matrix.trace_add,add_div]
 map_smul' r M:=by
  apply Prod.ext
  · apply Subtype.ext
    change ((1/2:ℂ)•(r•M - star (r•M)) - _) =
     r•((1/2:ℂ)•(M - star M) - _)
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
     star_smul,star_trivial,Matrix.trace_smul,Matrix.trace_sub,Complex.real_smul]
    ring
  · apply Prod.ext
    · apply Subtype.ext
      change ((-(1/2:ℂ)*Complex.I)•(r•M+star (r•M)) - _) =
       r•((-(1/2:ℂ)*Complex.I)•(M+star M) - _)
      ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
       smul_eq_mul,star_smul,star_trivial,Matrix.trace_smul,Matrix.trace_add,
       Complex.real_smul]
      ring
    · simp [Matrix.trace_smul,Complex.real_smul,mul_div_assoc]
 left_inv M:=by
  dsimp only
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
   smul_eq_mul]
  have htr:((1/2:ℂ)•(M - star M)).trace +
   Complex.I*((-(1/2:ℂ)*Complex.I)•(M+star M)).trace=M.trace:=by
   rw [Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_add]
   simp only [smul_eq_mul]
   ring_nf;rw [Complex.I_sq];ring
  have hmain:(1/2:ℂ)*(M i j - (star M) i j) +
   Complex.I*(-(1/2:ℂ)*Complex.I*(M i j+(star M) i j))=M i j:=by
   ring_nf;rw [Complex.I_sq];ring
  by_cases hij:i=j
  · subst hij
    simp only [if_true,mul_one]
    linear_combination hmain - (1/6:ℂ)*htr
  · simp only [if_neg hij,mul_zero,sub_zero,add_zero]
    exact hmain
 right_inv p:=by
  rcases p with ⟨⟨A,hAs,hAt⟩,⟨B,hBs,hBt⟩,c⟩
  have htr:(A+Complex.I•B+c•(1:Mat)).trace=6*c:=by
   rw [Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.trace_one,Fintype.card_fin,hAt,hBt]
   simp [smul_eq_mul,mul_comm]
  have hstar:star (A+Complex.I•B+c•(1:Mat)) =
   -A+Complex.I•B+star c•(1:Mat):=by
   rw [star_add,star_add,star_smul,star_smul,star_one,hAs,hBs]
   simp [smul_neg]
  apply Prod.ext
  · apply Subtype.ext
    dsimp only
    have hS:(1/2:ℂ)•(A+Complex.I•B+c•(1:Mat) -
     star (A+Complex.I•B+c•(1:Mat))) =
     A+((c - star c)/2)•(1:Mat):=by
     rw [hstar]
     ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul];ring
    rw [hS,Matrix.trace_add,hAt,zero_add,Matrix.trace_smul,Matrix.trace_one,
     Fintype.card_fin]
    ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
     Matrix.one_apply,smul_eq_mul];ring
  · apply Prod.ext
    · apply Subtype.ext
      dsimp only
      have hT:(-(1/2:ℂ)*Complex.I)•(A+Complex.I•B+c•(1:Mat) +
       star (A+Complex.I•B+c•(1:Mat))) =
       B+((-(1/2:ℂ)*Complex.I)*(c+star c))•(1:Mat):=by
       rw [hstar]
       ext i j;simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,
        Matrix.one_apply,smul_eq_mul]
       ring_nf;rw [Complex.I_sq];ring
      rw [hT,Matrix.trace_add,hBt,zero_add,Matrix.trace_smul,Matrix.trace_one,
       Fintype.card_fin]
      ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
       Matrix.one_apply,smul_eq_mul];ring
    · dsimp only
      rw [htr];ring
noncomputable def _aG:Module.Basis ((Fin 6 × Fin 6) × Fin 2) ℝ Mat:=
 Module.Basis.ofEquivFun
  { toFun:=fun M p=>if p.2=0 then (M p.1.1 p.1.2).re else (M p.1.1 p.1.2).im
    map_add':=fun M N=>by ext ⟨⟨i,j⟩,k⟩;fin_cases k <;> simp
    map_smul':=fun r M=>by ext ⟨⟨i,j⟩,k⟩;fin_cases k <;> simp [Complex.real_smul]
    invFun:=fun f=>Matrix.of fun i j=>⟨f ((i,j),0),f ((i,j),1)⟩
    left_inv:=fun M=>by ext i j;simp
    right_inv:=fun f=>by ext ⟨⟨i,j⟩,k⟩;fin_cases k <;> simp }
lemma _eW (i j:Fin 6) :
 _aG ((i,j),0)=Matrix.single i j (1:ℂ) ∧
 _aG ((i,j),1)=Matrix.single i j Complex.I:=by
 constructor <;>
 · apply _aG.repr.injective
   ext ⟨⟨a,b⟩,k⟩
   simp only [_aG,Module.Basis.ofEquivFun_repr_apply,LinearEquiv.coe_mk,
    LinearMap.coe_mk,AddHom.coe_mk,Module.Basis.repr_self,
    Finsupp.single_apply,Matrix.single]
   fin_cases k <;> by_cases ha:i=a <;> by_cases hb:j=b <;>
    simp [ha,hb,Ne.symm]
lemma _en (f:Mat →ₗ[ℂ] Mat) :
 LinearMap.trace ℝ Mat (f.restrictScalars ℝ) =
  2*∑i:Fin 6,∑j:Fin 6,(f (Matrix.single i j 1) i j).re:=by
 rw [LinearMap.trace_eq_matrix_trace ℝ _aG]
 simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,Fintype.sum_prod_type,
  Fin.sum_univ_two]
 have h01:=fun i j=>_eW i j
 have hsum:∀ i j:Fin 6,
  _aG.repr ((f.restrictScalars ℝ) (_aG ((i,j),0))) ((i,j),0) +
  _aG.repr ((f.restrictScalars ℝ) (_aG ((i,j),1))) ((i,j),1) =
  2*(f (Matrix.single i j 1) i j).re:=by
  intro i j
  rw [(h01 i j).1,(h01 i j).2]
  have hI:Matrix.single i j Complex.I=Complex.I•Matrix.single i j (1:ℂ):=by
   ext a b;by_cases ha:a=i <;> by_cases hb:b=j <;> simp [Matrix.single,ha,hb]
  rw [hI]
  change (f (Matrix.single i j 1) i j).re+(f (Complex.I•Matrix.single i j 1) i j).im=_
  rw [map_smul]
  simp [Matrix.smul_apply,smul_eq_mul,Complex.mul_im]
  ring
 simp_rw [hsum,←Finset.mul_sum]
lemma _cn (X Y:suSix) :
 killingForm ℝ suSix X Y=12*(X.val*Y.val).trace.re:=by
 rw [killingForm_apply_apply]
 let adC:Mat → (Mat →ₗ[ℂ] Mat):=fun A=>
  { toFun:=fun M=>A*M - M*A
    map_add':=fun M N=>by noncomm_ring
    map_smul':=fun c M=>by
     simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,smul_sub] }
 let F:Mat →ₗ[ℂ] Mat:=(adC X.val).comp (adC Y.val)
 have htrMat:LinearMap.trace ℝ Mat (F.restrictScalars ℝ) =
  24*(X.val*Y.val).trace.re:=by
  rw [_en F]
  have hcalc:∀ i j:Fin 6,
   F (Matrix.single i j 1) i j =
    (X.val*Y.val) i i - X.val i i*Y.val j j - Y.val i i*X.val j j +
     (Y.val*X.val) j j:=by
   intro i j
   change ((X.val*(Y.val*Matrix.single i j 1 - Matrix.single i j 1*Y.val) -
    (Y.val*Matrix.single i j 1 - Matrix.single i j 1*Y.val)*X.val):Mat) i j=_
   simp only [Matrix.sub_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_apply,
    Matrix.single,Matrix.of_apply,ite_and]
   simp [Finset.sum_ite_eq,mul_ite,ite_mul]
   ring
  have hsumC:∑i:Fin 6,∑j:Fin 6,F (Matrix.single i j 1) i j =
   12*(X.val*Y.val).trace:=by
   simp_rw [hcalc]
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   have h1:∑i:Fin 6,(6:ℂ)*(X.val*Y.val) i i=6*(X.val*Y.val).trace:=by
    rw [←Finset.mul_sum];rfl
   have h2:∑i:Fin 6,∑j:Fin 6,X.val i i*Y.val j j=X.val.trace*Y.val.trace:=by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul];rfl
   have h3:∑i:Fin 6,∑j:Fin 6,Y.val i i*X.val j j=Y.val.trace*X.val.trace:=by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul];rfl
   have h4:∑j:Fin 6,(Y.val*X.val) j j=(X.val*Y.val).trace:=by
    exact Matrix.trace_mul_comm Y.val X.val
   push_cast
   rw [h1,h2,h3,X.2.2,Y.2.2,h4]
   ring
  have hre:(∑i:Fin 6,∑j:Fin 6,F (Matrix.single i j 1) i j).re =
   ∑i:Fin 6,∑j:Fin 6,(F (Matrix.single i j 1) i j).re:=by
   simp [Complex.re_sum]
  rw [←hre,hsumC]
  simp
  ring
 let g:suSix →ₗ[ℝ] suSix:=(LieAlgebra.ad ℝ suSix X).comp (LieAlgebra.ad ℝ suSix Y)
 have had:∀ Z:suSix,∀ M N:Mat,∀ d:ℂ,
  adC Z.val (M+Complex.I•N+d•1) =
   (Z.val*M - M*Z.val)+Complex.I•(Z.val*N - N*Z.val)+(0:ℂ)•1:=by
  intro Z M N d
  change Z.val*(M+Complex.I•N+d•1) - (M+Complex.I•N+d•1)*Z.val=_
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
   Matrix.mul_one,Matrix.one_mul,zero_smul,add_zero,smul_sub]
  abel
 have hconj:_aq.conj (F.restrictScalars ℝ) =
  g.prodMap (g.prodMap (0:ℂ →ₗ[ℝ] ℂ)):=by
  apply LinearMap.ext
  rintro ⟨A,B,c⟩
  change _aq (F (A.val+Complex.I•B.val+c•1))=(g A,g B,0)
  have hF:F (A.val+Complex.I•B.val+c•1) =
   (g A).val+Complex.I•(g B).val+(0:ℂ)•(1:Mat):=by
   change adC X.val (adC Y.val (A.val+Complex.I•B.val+c•1))=_
   rw [had Y A.val B.val c,had X _ _ 0]
   rfl
  rw [hF]
  exact _aq.right_inv (g A,g B,0)
 have htr2:LinearMap.trace ℝ Mat (F.restrictScalars ℝ)=2*LinearMap.trace ℝ suSix g:=by
  have:Module.Finite ℝ Mat:=Module.Finite.of_basis _aG
  have:Module.Finite ℝ suSix:=FiniteDimensional.finiteDimensional_submodule suSix.toSubmodule
  have hpm1:LinearMap.trace ℝ (suSix × (suSix × ℂ)) (g.prodMap (g.prodMap (0:ℂ →ₗ[ℝ] ℂ))) =
   LinearMap.trace ℝ suSix g+LinearMap.trace ℝ (suSix × ℂ) (g.prodMap (0:ℂ →ₗ[ℝ] ℂ)):=by
   have h:=LinearMap.congr_fun (LinearMap.trace_prodMap ℝ suSix (suSix × ℂ)) (g,g.prodMap (0:ℂ →ₗ[ℝ] ℂ))
   simpa using h
  have hpm2:LinearMap.trace ℝ (suSix × ℂ) (g.prodMap (0:ℂ →ₗ[ℝ] ℂ)) =
   LinearMap.trace ℝ suSix g:=by
   have h:=LinearMap.congr_fun (LinearMap.trace_prodMap ℝ suSix ℂ) (g,(0:ℂ →ₗ[ℝ] ℂ))
   simpa using h
  rw [←LinearMap.trace_conj' (F.restrictScalars ℝ) _aq,hconj,hpm1,hpm2]
  ring
 linarith
lemma _dU {Z:suSix} (h:(Z.val*Z.val).trace=0):Z=0:=by
 apply Subtype.ext
 have hstar:star Z.val=-Z.val:=Z.2.1
 have hsum:∑i:Fin 6,∑j:Fin 6,‖Z.val i j‖^2=0:=by
  have htr:(Z.valᴴ*Z.val).trace=0:=by
   change (star Z.val*Z.val).trace=0
   rw [hstar,Matrix.neg_mul,Matrix.trace_neg,h,neg_zero]
  have hre:((Z.valᴴ*Z.val).trace).re=∑i:Fin 6,∑j:Fin 6,‖Z.val j i‖^2:=by
   simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
   refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
   rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [htr,Complex.zero_re] at hre
  rw [Finset.sum_comm]
  exact hre.symm
 ext i j
 have hle:∀ a∈(Finset.univ:Finset (Fin 6)),0 ≤ ∑b:Fin 6,‖Z.val a b‖^2:=
  fun a _=>Finset.sum_nonneg fun b _=>sq_nonneg _
 have hi:∑b:Fin 6,‖Z.val i b‖^2=0:=
  (Finset.sum_eq_zero_iff_of_nonneg hle).1 hsum i (Finset.mem_univ i)
 have hij:‖Z.val i j‖^2=0:=
  (Finset.sum_eq_zero_iff_of_nonneg fun b _=>sq_nonneg _).1 hi j (Finset.mem_univ j)
 exact norm_eq_zero.1 (sq_eq_zero_iff.1 hij)
lemma _dD (C:LieSubalgebra ℝ suSix)
 (hC:LieRing.IsNilpotent C):∀ x y:C,⁅x,y⁆=0:=by
 by_contra hne
 push Not at hne
 rcases hne with ⟨x₀,y₀,hxy₀⟩
 have h1:LieModule.lowerCentralSeries ℤ C C 1 ≠ ⊥:=by
  intro hbot
  have hmem:⁅x₀,y₀⁆∈LieModule.lowerCentralSeries ℤ C C 1:=by
   rw [LieModule.lowerCentralSeries_succ]
   exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₀) (LieSubmodule.mem_top y₀)
  rw [hbot,LieSubmodule.mem_bot] at hmem
  exact hxy₀ hmem
 rcases hC.nilpotent (R:=ℤ) with ⟨N,hN⟩
 have hlcs_anti:∀ {m n:ℕ},m ≤ n →
  LieModule.lowerCentralSeries ℤ C C n ≤ LieModule.lowerCentralSeries ℤ C C m:=by
  intro m n hmn
  induction hmn with
  | refl=>exact le_rfl
  | @step k _ ih=>
   exact le_trans (by rw [LieModule.lowerCentralSeries_succ];exact LieSubmodule.lie_le_right _ _) ih
 have hex:∃ k ≥ 1,LieModule.lowerCentralSeries ℤ C C k ≠ ⊥ ∧
  LieModule.lowerCentralSeries ℤ C C (k+1)=⊥:=by
  have hN1:1 < N:=by
   by_contra hle
   push Not at hle
   have:LieModule.lowerCentralSeries ℤ C C 1 ≤ LieModule.lowerCentralSeries ℤ C C N:=
    hlcs_anti hle
   rw [hN,le_bot_iff] at this
   exact h1 this
  suffices ∀ m,1 ≤ m → LieModule.lowerCentralSeries ℤ C C m=⊥ →
   ∃ k ≥ 1,LieModule.lowerCentralSeries ℤ C C k ≠ ⊥ ∧
    LieModule.lowerCentralSeries ℤ C C (k+1)=⊥ from this N (le_of_lt hN1) hN
  intro m
  induction m with
  | zero=>intro h0;omega
  | succ m ih=>
   intro _ hm
   by_cases hprev:LieModule.lowerCentralSeries ℤ C C m=⊥
   · by_cases hm1:m=0
     · subst hm1
       exact False.elim (h1 (le_bot_iff.1 (by rw [←hprev];exact le_top)))
     · exact ih (by omega) hprev
   · exact ⟨m,by
      by_contra hm0
      have:m=0:=by omega
      subst this
      exact h1 hm,hprev,hm⟩
 rcases hex with ⟨k,hk1,hne_k,heq_k1⟩
 have hne_bot:∃ z:C,z∈LieModule.lowerCentralSeries ℤ C C k ∧ z ≠ 0:=by
  by_contra hall
  push Not at hall
  apply hne_k
  rw [eq_bot_iff]
  intro z hz
  rw [LieSubmodule.mem_bot]
  exact hall z hz
 rcases hne_bot with ⟨z,hz_mem,hz_ne⟩
 have hz_cent:∀ x:C,⁅x,z⁆=0:=by
  intro x
  have:⁅x,z⁆∈LieModule.lowerCentralSeries ℤ C C (k+1):=by
   rw [LieModule.lowerCentralSeries_succ]
   exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz_mem
  rwa [heq_k1,LieSubmodule.mem_bot] at this
 have hcomm_z:∀ x:C,z.val.val*x.val.val=x.val.val*z.val.val:=by
  intro x
  have h0:(⁅x,z⁆:C).val.val=0:=congrArg (fun u:C=>u.val.val) (hz_cent x)
  change x.val.val*z.val.val - z.val.val*x.val.val=0 at h0
  exact (sub_eq_zero.1 h0).symm
 let I:LieIdeal ℤ C:=
  { carrier:={w:C | (z.val.val*w.val.val).trace=0}
    add_mem':=fun {a b} ha hb=>by
     change (z.val.val*(a.val.val+b.val.val)).trace=0
     rw [Matrix.mul_add,Matrix.trace_add,ha,hb,add_zero]
    zero_mem':=by change (z.val.val*0).trace=0;simp
    smul_mem':=fun r {a} ha=>by
     change (z.val.val*(r•a.val.val)).trace=0
     rw [Matrix.mul_smul,Matrix.trace_smul,ha,smul_zero]
    lie_mem:=fun {x w} _=>by
     change (z.val.val*(x.val.val*w.val.val - w.val.val*x.val.val)).trace=0
     rw [Matrix.mul_sub,Matrix.trace_sub,←Matrix.mul_assoc,hcomm_z x,
      Matrix.mul_assoc,Matrix.trace_mul_comm x.val.val (z.val.val*w.val.val),
      Matrix.mul_assoc,sub_self] }
 have hleI:LieModule.lowerCentralSeries ℤ C C 1 ≤ I:=by
  rw [LieModule.lowerCentralSeries_succ,LieModule.lowerCentralSeries_zero,
   LieSubmodule.lie_le_iff]
  intro a _ b _
  change (z.val.val*(a.val.val*b.val.val - b.val.val*a.val.val)).trace=0
  rw [Matrix.mul_sub,Matrix.trace_sub,←Matrix.mul_assoc,hcomm_z a,
   Matrix.mul_assoc,Matrix.trace_mul_comm a.val.val (z.val.val*b.val.val),
   Matrix.mul_assoc,sub_self]
 have hz1:z∈LieModule.lowerCentralSeries ℤ C C 1:=
  hlcs_anti hk1 hz_mem
 have hsq:(z.val.val*z.val.val).trace=0:=hleI hz1
 have hz0:z.val=0:=_dU hsq
 exact hz_ne (Subtype.ext hz0)
lemma _dp
 {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
 (S:Set (V →ₗ[ℂ] V))
 (hsym:∀ T∈S,T.IsSymmetric)
 (hcomm:∀ T₁∈S,∀ T₂∈S,T₁.comp T₂=T₂.comp T₁) :
 ∃ b:OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
  ∀ T∈S,∀ k,∃ μ:ℝ,T (b k)=(μ:ℂ)•b k:=by
 induction hn:Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
 | h n ih=>
  by_cases hscalar:∀ T∈S,∃ μ:ℝ,∀ v:V,T v=(μ:ℂ)•v
  · refine ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr hn),fun T hT k=>?_⟩
    rcases hscalar T hT with ⟨μ,hμ⟩
    exact ⟨μ,hμ _⟩
  · push Not at hscalar
    rcases hscalar with ⟨T₀,hT₀S,hT₀_not_scalar⟩
    have hn_pos:0 < n:=by
     by_contra h0
     have hn0:Module.finrank ℂ V=0:=by omega
     have:Subsingleton V:=Module.finrank_zero_iff.1 hn0
     rcases hT₀_not_scalar 0 with ⟨v,hv⟩
     exact hv (Subsingleton.elim _ _)
    have hsym₀:=hsym T₀ hT₀S
    let eb:=hsym₀.eigenvectorBasis hn
    let μ₀:ℝ:=hsym₀.eigenvalues hn ⟨0,hn_pos⟩
    let W₁:Submodule ℂ V:=Module.End.eigenspace T₀ (μ₀:ℂ)
    let W₂:Submodule ℂ V:=W₁ᗮ
    have hW₁_ne:W₁ ≠ ⊥:=by
     intro hbot
     have hmem:eb ⟨0,hn_pos⟩∈W₁:=by
      rw [Module.End.mem_eigenspace_iff]
      exact hsym₀.apply_eigenvectorBasis hn ⟨0,hn_pos⟩
     rw [hbot,Submodule.mem_bot] at hmem
     exact eb.orthonormal.ne_zero ⟨0,hn_pos⟩ hmem
    have hW₂_ne:W₂ ≠ ⊥:=by
     intro hbot
     have hW₁_top:W₁=⊤:=by
      rw [←Submodule.orthogonal_orthogonal W₁]
      change W₂ᗮ=⊤
      rw [hbot,Submodule.bot_orthogonal_eq_top]
     rcases hT₀_not_scalar μ₀ with ⟨v,hv⟩
     have hv1:v∈W₁:=by rw [hW₁_top];trivial
     exact hv (Module.End.mem_eigenspace_iff.1 hv1)
    have hsum_dim:Module.finrank ℂ W₁+Module.finrank ℂ W₂=n:=by
     rw [←hn]
     exact Submodule.finrank_add_finrank_orthogonal W₁
    have hW₁_pos:0 < Module.finrank ℂ W₁:=Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hW₁_ne)
    have hW₂_pos:0 < Module.finrank ℂ W₂:=Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hW₂_ne)
    have hW₁_lt:Module.finrank ℂ W₁ < n:=by omega
    have hW₂_lt:Module.finrank ℂ W₂ < n:=by omega
    have hpres₁:∀ T∈S,∀ v∈W₁,T v∈W₁:=by
     intro T hT v hv
     rw [Module.End.mem_eigenspace_iff] at hv ⊢
     have hc:T₀ (T v)=T (T₀ v):=congrArg (fun f:V →ₗ[ℂ] V=>f v) (hcomm T₀ hT₀S T hT)
     rw [hc,hv,map_smul]
    have hpres₂:∀ T∈S,∀ v∈W₂,T v∈W₂:=by
     intro T hT v hv
     rw [Submodule.mem_orthogonal] at hv ⊢
     intro u hu
     rw [←hsym T hT u v]
     exact hv (T u) (hpres₁ T hT u hu)
    let res₁:∀ T∈S,W₁ →ₗ[ℂ] W₁:=fun T hT=>T.restrict (hpres₁ T hT)
    let res₂:∀ T∈S,W₂ →ₗ[ℂ] W₂:=fun T hT=>T.restrict (hpres₂ T hT)
    let S₁:Set (W₁ →ₗ[ℂ] W₁):={f | ∃ T,∃ hT:T∈S,f=res₁ T hT}
    let S₂:Set (W₂ →ₗ[ℂ] W₂):={f | ∃ T,∃ hT:T∈S,f=res₂ T hT}
    have hsym₁:∀ f∈S₁,f.IsSymmetric:=by
     rintro f ⟨T,hT,rfl⟩ u v
     exact hsym T hT u.1 v.1
    have hcomm₁:∀ f₁∈S₁,∀ f₂∈S₁,f₁.comp f₂=f₂.comp f₁:=by
     rintro f₁ ⟨T₁,hT₁,rfl⟩ f₂ ⟨T₂,hT₂,rfl⟩
     ext v
     exact congrArg (fun g:V →ₗ[ℂ] V=>g v.1) (hcomm T₁ hT₁ T₂ hT₂)
    have hsym₂:∀ f∈S₂,f.IsSymmetric:=by
     rintro f ⟨T,hT,rfl⟩ u v
     exact hsym T hT u.1 v.1
    have hcomm₂:∀ f₁∈S₂,∀ f₂∈S₂,f₁.comp f₂=f₂.comp f₁:=by
     rintro f₁ ⟨T₁,hT₁,rfl⟩ f₂ ⟨T₂,hT₂,rfl⟩
     ext v
     exact congrArg (fun g:V →ₗ[ℂ] V=>g v.1) (hcomm T₁ hT₁ T₂ hT₂)
    rcases ih (Module.finrank ℂ W₁) hW₁_lt S₁ hsym₁ hcomm₁ rfl with ⟨b₁,hb₁⟩
    rcases ih (Module.finrank ℂ W₂) hW₂_lt S₂ hsym₂ hcomm₂ rfl with ⟨b₂,hb₂⟩
    let e_sum:Fin (Module.finrank ℂ W₁) ⊕ Fin (Module.finrank ℂ W₂) ≃ Fin n:=
     finSumFinEquiv.trans (finCongr hsum_dim)
    let f_vec:Fin n → V:=fun k=>
     match e_sum.symm k with
     | Sum.inl i=>(b₁ i:V)
     | Sum.inr j=>(b₂ j:V)
    have horth:Orthonormal ℂ f_vec:=by
     rw [orthonormal_iff_ite]
     intro k₁ k₂
     dsimp [f_vec]
     rcases h1:e_sum.symm k₁ with i₁ | j₁ <;> rcases h2:e_sum.symm k₂ with i₂ | j₂
     · have heq:(k₁=k₂) ↔ (i₁=i₂):=by
        constructor
        · intro h;subst h;rw [h1] at h2;exact Sum.inl.inj h2
        · intro h;subst h;apply e_sum.symm.injective;rw [h1,h2]
       rw [if_congr heq rfl rfl]
       exact orthonormal_iff_ite.1 b₁.orthonormal i₁ i₂
     · have hne:k₁ ≠ k₂:=by intro h;subst h;rw [h1] at h2;cases h2
       rw [if_neg hne]
       exact (Submodule.mem_orthogonal W₁ (b₂ j₂).1).1 (b₂ j₂).2 (b₁ i₁).1 (b₁ i₁).2
     · have hne:k₁ ≠ k₂:=by intro h;subst h;rw [h1] at h2;cases h2
       rw [if_neg hne]
       rw [←inner_conj_symm]
       have:=(Submodule.mem_orthogonal W₁ (b₂ j₁).1).1 (b₂ j₁).2 (b₁ i₂).1 (b₁ i₂).2
       rw [this,map_zero]
     · have heq:(k₁=k₂) ↔ (j₁=j₂):=by
        constructor
        · intro h;subst h;rw [h1] at h2;exact Sum.inr.inj h2
        · intro h;subst h;apply e_sum.symm.injective;rw [h1,h2]
       rw [if_congr heq rfl rfl]
       exact orthonormal_iff_ite.1 b₂.orthonormal j₁ j₂
    have hspan_top:⊤ ≤ Submodule.span ℂ (Set.range f_vec):=by
     rw [top_le_iff,←Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
     intro v hv
     have hv1:v∈W₁ᗮ:=by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_eq:(⟨u,hu⟩:W₁)=∑i,inner ℂ (b₁ i) ⟨u,hu⟩•b₁ i:=(b₁.sum_repr' ⟨u,hu⟩).symm
      have hu_val:u=∑i,inner ℂ (b₁ i) ⟨u,hu⟩•(b₁ i:V):=by
       have:=congrArg Subtype.val hu_eq
       simpa using this
      rw [hu_val,sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [inner_smul_left]
      have hbi:inner ℂ (f_vec (e_sum (Sum.inl i))) v=0:=
       hv _ (Submodule.subset_span ⟨e_sum (Sum.inl i),rfl⟩)
      simp [f_vec] at hbi
      rw [hbi,mul_zero]
     have hv2:v∈W₂ᗮ:=by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_eq:(⟨u,hu⟩:W₂)=∑j,inner ℂ (b₂ j) ⟨u,hu⟩•b₂ j:=(b₂.sum_repr' ⟨u,hu⟩).symm
      have hu_val:u=∑j,inner ℂ (b₂ j) ⟨u,hu⟩•(b₂ j:V):=by
       have:=congrArg Subtype.val hu_eq
       simpa using this
      rw [hu_val,sum_inner]
      apply Finset.sum_eq_zero
      intro j _
      rw [inner_smul_left]
      have hbj:inner ℂ (f_vec (e_sum (Sum.inr j))) v=0:=
       hv _ (Submodule.subset_span ⟨e_sum (Sum.inr j),rfl⟩)
      simp [f_vec] at hbj
      rw [hbj,mul_zero]
     have hvW1:v∈W₁:=by rwa [Submodule.orthogonal_orthogonal] at hv2
     exact inner_self_eq_zero.1 (hv1 v hvW1)
    let b:OrthonormalBasis (Fin n) ℂ V:=OrthonormalBasis.mk horth hspan_top
    refine ⟨b,fun T hT k=>?_⟩
    simp only [b,OrthonormalBasis.coe_mk]
    dsimp [f_vec]
    rcases e_sum.symm k with i | j
    · rcases hb₁ (res₁ T hT) ⟨T,hT,rfl⟩ i with ⟨μ,hμ⟩
      exact ⟨μ,congrArg Subtype.val hμ⟩
    · rcases hb₂ (res₂ T hT) ⟨T,hT,rfl⟩ j with ⟨μ,hμ⟩
      exact ⟨μ,congrArg Subtype.val hμ⟩
def _d (U:Mat) (k:Fin 6):Mat:=
 Matrix.of fun i j=>U i k*star (U j k)
lemma _dN (C:LieSubalgebra ℝ suSix)
 (hC:C.IsCartanSubalgebra) :
 ∃ U:Mat,Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
  (∀ A∈C,∃ d:Fin 6 → ℝ,Uᴴ*A.val*U=Matrix.diagonal (fun k=>(d k:ℂ)*Complex.I)) ∧
  (∀ k:Fin 6,(Complex.I•(_d U k - (1/6:ℂ)•1):Mat) ∈
   (fun x:suSix=>x.val) '' (C:Set suSix)):=by
 have hcommC:∀ x y:C,⁅x,y⁆=0:=_dD C hC.nilpotent
 let toOp:suSix → (EuclideanSpace ℂ (Fin 6) →ₗ[ℂ] EuclideanSpace ℂ (Fin 6)):=
  fun A=>Matrix.toEuclideanLin (Complex.I•A.val)
 let S:Set (EuclideanSpace ℂ (Fin 6) →ₗ[ℂ] EuclideanSpace ℂ (Fin 6)):=
  {T | ∃ A∈C,T=toOp A}
 have hsymS:∀ T∈S,T.IsSymmetric:=by
  rintro T ⟨A,_,rfl⟩
  dsimp [toOp]
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I]
  change (-Complex.I)•star A.val=Complex.I•A.val
  rw [A.2.1,smul_neg,neg_smul,neg_neg]
 have hcommS:∀ T₁∈S,∀ T₂∈S,T₁.comp T₂=T₂.comp T₁:=by
  rintro T₁ ⟨A,hA,rfl⟩ T₂ ⟨B,hB,rfl⟩
  have hab:A.val*B.val=B.val*A.val:=by
   have h0:=congrArg (fun u:C=>u.val.val) (hcommC ⟨A,hA⟩ ⟨B,hB⟩)
   change A.val*B.val - B.val*A.val=0 at h0
   exact sub_eq_zero.1 h0
  ext v i
  simp only [toOp,LinearMap.comp_apply,Matrix.toLpLin_apply,Matrix.mulVec_mulVec]
  have hmul:(Complex.I•A.val)*(Complex.I•B.val)=(Complex.I•B.val)*(Complex.I•A.val):=by
   simp [hab]
  exact congrFun (congrArg (fun M:Mat=>M *ᵥ v.ofLp) hmul) i
 rcases _dp S hsymS hcommS with ⟨b0,hb0⟩
 have hfr:Module.finrank ℂ (EuclideanSpace ℂ (Fin 6))=6:=by simp
 let b:OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)):=b0.reindex (finCongr hfr)
 let U:Mat:=Matrix.of fun i k=>b k i
 have hU_left:Uᴴ*U=1:=by
  ext j k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,U,Matrix.of_apply,Matrix.one_apply]
  have hinner:inner ℂ (b j) (b k)=∑i:Fin 6,star (b j i)*b k i:=by
   simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  rw [←hinner]
  exact orthonormal_iff_ite.1 b.orthonormal j k
 have hU_right:U*Uᴴ=1:=mul_eq_one_comm.1 hU_left
 have hdiag_all:∀ A∈C,∃ d:Fin 6 → ℝ,
  Uᴴ*A.val*U=Matrix.diagonal (fun k=>(d k:ℂ)*Complex.I):=by
  intro A hA
  have hdiag:∀ k:Fin 6,∃ μ:ℝ,A.val.mulVec (fun i=>b k i) =
   (((-μ:ℝ):ℂ)*Complex.I)•(fun i=>b k i):=by
   intro k
   rcases hb0 (toOp A) ⟨A,hA,rfl⟩ ((finCongr hfr).symm k) with ⟨μ,hμ⟩
   refine ⟨μ,?_⟩
   ext i
   have hi:=congrArg (fun v:EuclideanSpace ℂ (Fin 6)=>v.ofLp i) hμ
   simp only [toOp,Matrix.toLpLin_apply,PiLp.smul_apply,smul_eq_mul] at hi
   have hbk:b0 ((finCongr hfr).symm k)=b k:=by simp [b]
   rw [hbk] at hi
   rw [Matrix.smul_mulVec] at hi
   simp only [Pi.smul_apply,smul_eq_mul] at hi ⊢
   have hmul:=congrArg (fun z:ℂ=>(-Complex.I)*z) hi
   ring_nf at hmul ⊢
   rw [Complex.I_sq] at hmul
   ring_nf at hmul
   push_cast
   linear_combination hmul
  choose d hd using hdiag
  refine ⟨fun k=>-d k,?_⟩
  rw [Matrix.mul_assoc]
  ext j k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have hmulv:∀ a:Fin 6,(A.val*U) a k=((-d k:ℝ):ℂ)*Complex.I*U a k:=by
   intro a
   have:=congrFun (hd k) a
   simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,U] using this
  calc ∑x:Fin 6,star (U x j)*(A.val*U) x k
      = ∑x:Fin 6,star (U x j)*(((-d k:ℝ):ℂ)*Complex.I*U x k):=by
          simp_rw [hmulv]
    _ = ((-d k:ℝ):ℂ)*Complex.I*∑x:Fin 6,star (U x j)*U x k:=by
          rw [Finset.mul_sum];refine Finset.sum_congr rfl fun x _=>by ring
    _ = ((-d k:ℝ):ℂ)*Complex.I*(Uᴴ*U) j k:=rfl
    _ = if j=k then ((-d j:ℝ):ℂ)*Complex.I else 0:=by
          rw [hU_left,Matrix.one_apply];split_ifs with hjk
          · subst hjk;simp
          · simp
 refine ⟨U,hU_left,hU_right,hdiag_all,?_⟩
 intro k
 let Qk:Mat:=Complex.I•(_d U k - (1/6:ℂ)•1)
 have hP_herm:star (_d U k)=_d U k:=by
  ext i j;simp [_d,Matrix.star_apply,mul_comm]
 have hP_tr:(_d U k).trace=1:=by
  have hkk:=congrFun (congrFun hU_left k) k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at hkk
  simpa [Matrix.trace,Matrix.diag,_d,mul_comm] using hkk
 have hQk_mem:Qk∈suSix:=by
  constructor
  · dsimp [Qk]
    rw [star_smul,star_sub,star_smul,star_one,hP_herm]
    have hc1:star Complex.I=-Complex.I:=by simp
    have hc2:star (1/6:ℂ)=(1/6:ℂ):=by norm_num
    rw [hc1,hc2,neg_smul]
  · dsimp [Qk]
    rw [Matrix.trace_smul,Matrix.trace_sub,hP_tr,Matrix.trace_smul,
     Matrix.trace_one,Fintype.card_fin]
    simp [smul_eq_mul]
 refine ⟨⟨Qk,hQk_mem⟩,?_,rfl⟩
 change ⟨Qk,hQk_mem⟩∈C
 rw [←hC.self_normalizing,LieSubalgebra.mem_normalizer_iff]
 intro A hA
 have hcomm_QA:Qk*A.val=A.val*Qk:=by
  have hU_P:Uᴴ*_d U k*U=Matrix.single k k (1:ℂ):=by
   ext a c
   simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,_d,Matrix.of_apply,
    Matrix.single]
   have h1:∑x:Fin 6,(∑y:Fin 6,star (U y a)*(U y k*star (U x k)))*U x c =
    (∑y:Fin 6,star (U y a)*U y k)*(∑x:Fin 6,star (U x k)*U x c):=by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _=>?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _=>by ring
   rw [h1]
   have ha:∑y:Fin 6,star (U y a)*U y k=(Uᴴ*U) a k:=rfl
   have hc:∑x:Fin 6,star (U x k)*U x c=(Uᴴ*U) k c:=rfl
   rw [ha,hc,hU_left,Matrix.one_apply,Matrix.one_apply]
   by_cases h1:a=k <;> by_cases h2:c=k
   · subst h1;subst h2;simp
   · subst h1;simp [Ne.symm h2]
   · subst h2;simp [h1,Ne.symm h1]
   · simp [h1,Ne.symm h1,Ne.symm h2]
  have hU_Q:Uᴴ*Qk*U=Matrix.diagonal (fun j=>Complex.I*((if j=k then 1 else 0) - 1/6)):=by
   dsimp [Qk]
   rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,hU_P,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU_left]
   ext a c
   simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.single,Matrix.of_apply,
    Matrix.one_apply,Matrix.diagonal_apply,smul_eq_mul]
   by_cases hac:a=c
   · subst hac;by_cases hak:a=k
     · subst hak;simp
     · simp [hak,Ne.symm hak]
   · simp [hac];rintro rfl rfl;exact hac rfl
  rcases hdiag_all A hA with ⟨dA,hUA⟩
  have hcommU:(Uᴴ*Qk*U)*(Uᴴ*A.val*U)=(Uᴴ*A.val*U)*(Uᴴ*Qk*U):=by
   rw [hU_Q,hUA,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
   congr 1;ext j;ring
  calc Qk*A.val=U*((Uᴴ*Qk*U)*(Uᴴ*A.val*U))*Uᴴ:=by
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc U Uᴴ,hU_right,Matrix.one_mul,Matrix.mul_one]
        rw [←Matrix.mul_assoc U Uᴴ,hU_right,Matrix.one_mul]
    _ = U*((Uᴴ*A.val*U)*(Uᴴ*Qk*U))*Uᴴ:=by rw [hcommU]
    _ = A.val*Qk:=by
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc U Uᴴ,hU_right,Matrix.one_mul,Matrix.mul_one]
        rw [←Matrix.mul_assoc U Uᴴ,hU_right,Matrix.one_mul]
 have hbr:(⁅(⟨Qk,hQk_mem⟩:suSix),A⁆:suSix)=0:=by
  apply Subtype.ext
  change Qk*A.val - A.val*Qk=0
  exact sub_eq_zero.2 hcomm_QA
 rw [hbr]
 exact C.zero_mem
theorem orthogonal_decomp_to_mub
 (H:Fin 7 → LieSubalgebra ℝ suSix) (hH:IsOrthogonalDecomposition H) :
 ∃ U:Fin 7 → Mat,
  (∀ r,(U r)ᴴ*U r=1 ∧ U r*(U r)ᴴ=1) ∧
  (∀ r s,r ≠ s → ∀ j k:Fin 6,‖((U r)ᴴ*U s) j k‖^2=1/6) ∧
  (∀ A B:Mat,A.trace=0 → B.trace=0 →
   (A*B).trace=∑r:Fin 7,∑k:Fin 6,
    (A*_d (U r) k).trace*(B*_d (U r) k).trace):=by
 choose U hUl hUr hUdiag hUQ using fun r=>_dN (H r) (hH.1 r)
 have hP_tr:∀ r k,(_d (U r) k).trace=1:=by
  intro r k
  have hkk:=congrFun (congrFun (hUl r) k) k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at hkk
  simpa [Matrix.trace,Matrix.diag,_d,mul_comm] using hkk
 have hPP_tr:∀ r s j k,
  (_d (U r) j*_d (U s) k).trace =
   (‖((U r)ᴴ*U s) j k‖^2:ℝ):=by
  intro r s j k
  have h1:(_d (U r) j*_d (U s) k).trace =
   (((U r)ᴴ*U s) j k)*star (((U r)ᴴ*U s) j k):=by
   simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,_d,Matrix.of_apply,
    Matrix.conjTranspose_apply,star_sum,star_mul,star_star]
   rw [Finset.sum_mul]
   simp_rw [Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
   ring
  rw [h1,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
 have hmub:∀ r s,r ≠ s → ∀ j k:Fin 6,‖((U r)ᴴ*U s) j k‖^2=1/6:=by
  intro r s hrs j k
  rcases hUQ r j with ⟨Qr,hQrH,hQr_eq⟩
  rcases hUQ s k with ⟨Qs,hQsH,hQs_eq⟩
  have hkill:=hH.2.1 r s hrs Qr hQrH Qs hQsH
  dsimp only at hQr_eq hQs_eq
  rw [_cn,hQr_eq,hQs_eq] at hkill
  have hprod:((Complex.I•(_d (U r) j - (1/6:ℂ)•1)) *
   (Complex.I•(_d (U s) k - (1/6:ℂ)•1))).trace =
   -((_d (U r) j*_d (U s) k).trace - 1/6):=by
   rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,
    Matrix.trace_neg,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul,smul_smul]
   simp only [Matrix.trace_sub,Matrix.trace_smul,hP_tr,Matrix.trace_one,
    Fintype.card_fin,smul_eq_mul]
   ring
  rw [hprod,hPP_tr] at hkill
  rw [Complex.neg_re,Complex.sub_re,Complex.ofReal_re] at hkill
  norm_num at hkill
  linarith
 have h2design_su:∀ X Y:suSix,
  (X.val*Y.val).trace=∑r:Fin 7,∑k:Fin 6,
   (X.val*_d (U r) k).trace*(Y.val*_d (U r) k).trace:=by
  have hdiag_expand:∀ r (Z:suSix),Z∈H r →
   Z.val=∑k:Fin 6,(Z.val*_d (U r) k).trace•_d (U r) k:=by
   intro r Z hZ
   rcases hUdiag r Z hZ with ⟨d,hd⟩
   have htr_k:∀ k:Fin 6,(Z.val*_d (U r) k).trace=(d k:ℂ)*Complex.I:=by
    intro k
    have h1:(Z.val*_d (U r) k).trace=((U r)ᴴ*Z.val*U r) k k:=by
     simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,_d,Matrix.of_apply,
      Matrix.conjTranspose_apply]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun a _=>?_
     rw [Finset.sum_mul]
     refine Finset.sum_congr rfl fun b _=>by ring
    rw [h1,hd,Matrix.diagonal_apply_eq]
   simp_rw [htr_k]
   calc Z.val=U r*((U r)ᴴ*Z.val*U r)*(U r)ᴴ:=by
         simp only [Matrix.mul_assoc]
         rw [←Matrix.mul_assoc (U r) (U r)ᴴ,hUr r,Matrix.one_mul,Matrix.mul_one]
     _ = U r*Matrix.diagonal (fun k=>(d k:ℂ)*Complex.I)*(U r)ᴴ:=by rw [hd]
     _ = ∑k:Fin 6,((d k:ℂ)*Complex.I)•_d (U r) k:=by
         ext i j
         simp only [Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,
           Matrix.sum_apply,Matrix.smul_apply,_d,Matrix.of_apply,smul_eq_mul]
         simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
         refine Finset.sum_congr rfl fun k _=>by ring
  have horth_proj:∀ r s,r ≠ s → ∀ Z:suSix,Z∈H s → ∀ k:Fin 6,
   (Z.val*_d (U r) k).trace=0:=by
   intro r s hrs Z hZ k
   rcases hUQ r k with ⟨Qr,hQrH,hQr_eq⟩
   have hkill:=hH.2.1 r s hrs Qr hQrH Z hZ
   rw [_cn] at hkill
   have htr1:(Qr.val*Z.val).trace=Complex.I*(Z.val*_d (U r) k).trace:=by
    dsimp only at hQr_eq
    rw [hQr_eq,Matrix.smul_mul,Matrix.trace_smul,Matrix.sub_mul,Matrix.trace_sub,
     Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Z.2.2,smul_zero,sub_zero,
     Matrix.trace_mul_comm]
    rfl
   rw [htr1] at hkill
   have hstar_tr:star (Z.val*_d (U r) k).trace=-(Z.val*_d (U r) k).trace:=by
    have hP_herm:star (_d (U r) k)=_d (U r) k:=by
     ext i j;simp [_d,Matrix.star_apply,mul_comm]
    rw [←_cQ,star_mul,hP_herm,Z.2.1,Matrix.mul_neg,Matrix.trace_neg,
     Matrix.trace_mul_comm]
   have hre0:(Z.val*_d (U r) k).trace.re=0:=by
    have:=congrArg Complex.re hstar_tr
    simp at this
    linarith
   have him0:(Z.val*_d (U r) k).trace.im=0:=by
    simp [Complex.mul_re] at hkill
    linarith
   exact Complex.ext hre0 him0
  have horth_su:∀ r s,r ≠ s → ∀ Z:suSix,Z∈H r → ∀ W:suSix,W∈H s →
   (Z.val*W.val).trace=0:=by
   intro r s hrs Z hZ W hW
   have hkill:=hH.2.1 r s hrs Z hZ W hW
   rw [_cn] at hkill
   have hre0:(Z.val*W.val).trace.re=0:=by linarith
   have hstar_tr:star (Z.val*W.val).trace=(Z.val*W.val).trace:=by
    rw [←_cQ,star_mul,Z.2.1,W.2.1,neg_mul_neg,Matrix.trace_mul_comm]
   have him0:(Z.val*W.val).trace.im=0:=by
    have:=congrArg Complex.im hstar_tr
    simp at this
    linarith
   exact Complex.ext hre0 him0
  have hPP_same:∀ r k l,(_d (U r) k*_d (U r) l).trace =
   if k=l then 1 else 0:=by
   intro r k l
   rw [hPP_tr,hUl r,Matrix.one_apply]
   split_ifs <;> simp
  intro X Y
  obtain ⟨dx,hdx⟩:=hH.2.2.2 X
  obtain ⟨dy,hdy⟩:=hH.2.2.2 Y
  have hXsum:X=∑r:Fin 7,(dx r:suSix):=by
   rw [←hdx,DirectSum.coeAddMonoidHom,DirectSum.toAddMonoid,DFinsupp.liftAddHom_apply,
    DFinsupp.sumAddHom_apply,DFinsupp.sum]
   exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr=>by
    simp [DFinsupp.notMem_support_iff.1 hr]
  have hYsum:Y=∑r:Fin 7,(dy r:suSix):=by
   rw [←hdy,DirectSum.coeAddMonoidHom,DirectSum.toAddMonoid,DFinsupp.liftAddHom_apply,
    DFinsupp.sumAddHom_apply,DFinsupp.sum]
   exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr=>by
    simp [DFinsupp.notMem_support_iff.1 hr]
  have hXval:X.val=∑r:Fin 7,(dx r:suSix).val:=by
   rw [hXsum];simp
  have hYval:Y.val=∑r:Fin 7,(dy r:suSix).val:=by
   rw [hYsum];simp
  have hXproj:∀ r k,(X.val*_d (U r) k).trace=((dx r:suSix).val*_d (U r) k).trace:=by
   intro r k
   rw [hXval,Finset.sum_mul,Matrix.trace_sum,Finset.sum_eq_single r]
   · intro s _ hsr
     exact horth_proj r s hsr.symm (dx s) (dx s).2 k
   · intro hr;exact False.elim (hr (Finset.mem_univ r))
  have hYproj:∀ r k,(Y.val*_d (U r) k).trace=((dy r:suSix).val*_d (U r) k).trace:=by
   intro r k
   rw [hYval,Finset.sum_mul,Matrix.trace_sum,Finset.sum_eq_single r]
   · intro s _ hsr
     exact horth_proj r s hsr.symm (dy s) (dy s).2 k
   · intro hr;exact False.elim (hr (Finset.mem_univ r))
  calc (X.val*Y.val).trace
      = ∑r:Fin 7,∑s:Fin 7,((dx r:suSix).val*(dy s:suSix).val).trace:=by
          rw [hXval,hYval,Finset.sum_mul,Matrix.trace_sum]
          refine Finset.sum_congr rfl fun r _=>?_
          rw [Finset.mul_sum,Matrix.trace_sum]
    _ = ∑r:Fin 7,((dx r:suSix).val*(dy r:suSix).val).trace:=by
          refine Finset.sum_congr rfl fun r _=>?_
          rw [Finset.sum_eq_single r]
          · intro s _ hsr;exact horth_su r s hsr.symm (dx r) (dx r).2 (dy s) (dy s).2
          · intro hr;exact False.elim (hr (Finset.mem_univ r))
    _ = ∑r:Fin 7,∑k:Fin 6,
          ((dx r:suSix).val*_d (U r) k).trace *
          ((dy r:suSix).val*_d (U r) k).trace:=by
          refine Finset.sum_congr rfl fun r _=>?_
          have hdx_r:=hdiag_expand r (dx r) (dx r).2
          have hdy_r:=hdiag_expand r (dy r) (dy r).2
          calc ((dx r:suSix).val*(dy r:suSix).val).trace
              = ((∑k:Fin 6,((dx r:suSix).val*_d (U r) k).trace•_d (U r) k) *
                 (∑l:Fin 6,((dy r:suSix).val*_d (U r) l).trace•_d (U r) l)).trace:=by
                  rw [←hdx_r,←hdy_r]
            _ = ∑k:Fin 6,∑l:Fin 6,
                  (((dx r:suSix).val*_d (U r) k).trace•_d (U r) k *
                   ((dy r:suSix).val*_d (U r) l).trace•_d (U r) l).trace:=by
                  rw [Finset.sum_mul,Matrix.trace_sum]
                  refine Finset.sum_congr rfl fun k _=>?_
                  rw [Finset.mul_sum,Matrix.trace_sum]
            _ = ∑k:Fin 6,
                  ((dx r:suSix).val*_d (U r) k).trace *
                  ((dy r:suSix).val*_d (U r) k).trace:=by
                  refine Finset.sum_congr rfl fun k _=>?_
                  rw [Finset.sum_eq_single k]
                  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
                      hPP_same,if_pos rfl]
                    simp [smul_eq_mul]
                  · intro l _ hlk
                    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
                      hPP_same,if_neg hlk.symm]
                    simp
                  · intro hk;exact False.elim (hk (Finset.mem_univ k))
    _ = ∑r:Fin 7,∑k:Fin 6,
          (X.val*_d (U r) k).trace*(Y.val*_d (U r) k).trace:=by
          simp_rw [hXproj,hYproj]
 refine ⟨U,fun r=>⟨hUl r,hUr r⟩,hmub,?_⟩
 intro A B hAtr hBtr
 have hAeq:A=(_aq A).1.val+Complex.I•(_aq A).2.1.val:=by
  have h:=_aq.left_inv A
  change (_aq A).1.val+Complex.I•(_aq A).2.1.val+(A.trace/6)•(1:Mat)=A at h
  rw [hAtr,zero_div,zero_smul,add_zero] at h
  exact h.symm
 have hBeq:B=(_aq B).1.val+Complex.I•(_aq B).2.1.val:=by
  have h:=_aq.left_inv B
  change (_aq B).1.val+Complex.I•(_aq B).2.1.val+(B.trace/6)•(1:Mat)=B at h
  rw [hBtr,zero_div,zero_smul,add_zero] at h
  exact h.symm
 set A₁:=(_aq A).1
 set A₂:=(_aq A).2.1
 set B₁:=(_aq B).1
 set B₂:=(_aq B).2.1
 rw [hAeq,hBeq]
 simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
  Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 rw [h2design_su A₁ B₁,h2design_su A₁ B₂,h2design_su A₂ B₁,h2design_su A₂ B₂]
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun k _=>by ring
end Part1Test
open scoped Matrix BigOperators
namespace Part2Theory
open Finset (sum_congr mul_sum sum_comm mem_univ sum_mul sum_filter sum_add_distrib sum_insert sum_nonneg sum_eq_zero range)
open List (map_cons map_nil sum_cons sum_nil mem_cons mem_map length_cons getD_eq_getElem)
open List.Perm (swap)
abbrev P6:=Equiv.Perm (Fin 6)
abbrev P7:=Equiv.Perm (Fin 7)
abbrev Mat:=Matrix (Fin 6) (Fin 6) ℂ
def _d (U:Mat) (k:Fin 6):Mat:=
 Matrix.of fun i j=>U i k*star (U j k)
structure MUBFamily where
 U:Fin 7 → Mat
 hunit:∀ r,(U r)ᴴ*U r=1 ∧ U r*(U r)ᴴ=1
 hmub:∀ r s,r ≠ s → ∀ j k:Fin 6,‖((U r)ᴴ*U s) j k‖^2=(1:ℝ)/6
 h2design:∀ A B:Mat,A.trace=0 → B.trace=0 →
  (A*B).trace=∑r:Fin 7,∑k:Fin 6,
   (A*_d (U r) k).trace*(B*_d (U r) k).trace
def _l (a:Fin 6):Fin 6 → ℤ:=fun i=>if i=a then 1 else 0
noncomputable def _o (F:MUBFamily) (r s:Fin 7) (j k:Fin 6):ℂ:=
 (Real.sqrt 6:ℂ)*((F.U r)ᴴ*F.U s) j k
lemma _aI (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) (j k:Fin 6) :
 ‖_o F r s j k‖=1:=by
 have hsq:‖_o F r s j k‖^2=1:=by
  rw [_o,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg 6),
   Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 6),F.hmub r s hrs j k]
  norm_num
 have hnn:0 ≤ ‖_o F r s j k‖:=norm_nonneg _
 nlinarith
lemma _bx (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) (j k:Fin 6) :
 _o F r s j k ≠ 0:=by
 intro h
 have:=_aI F hrs j k
 rw [h,norm_zero] at this
 norm_num at this
lemma _bH {z:ℂ} (hz:‖z‖=1):z*star z=1:=by
 have h:=Complex.mul_conj z
 rw [Complex.normSq_eq_norm_sq,hz] at h
 simpa using h
lemma _bn {z:ℂ} (hz:‖z‖=1):z⁻¹=star z:=
 inv_eq_of_mul_eq_one_right (_bH hz)
lemma _aQ {z:ℂ} (hz:‖z‖=1) (n:ℤ) :
 z^(-n)=star (z^n):=by
 rw [zpow_neg,←inv_zpow,_bn hz,star_zpow₀]
lemma _cE {z:ℂ} (hz:‖z‖=1) (n:ℤ):‖z^n‖=1:=by
 rw [norm_zpow,hz,one_zpow]
lemma _fc (F:MUBFamily) (r s:Fin 7) (j k:Fin 6) :
 _o F s r k j=star (_o F r s j k):=by
 simp only [_o,Complex.star_def,map_mul,Complex.conj_ofReal]
 congr 1
 have h:((F.U r)ᴴ*F.U s)ᴴ=(F.U s)ᴴ*F.U r:=by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
 have hkj:=congrFun (congrFun h k) j
 simpa [Matrix.conjTranspose_apply] using hkj.symm
lemma _eU (F:MUBFamily) (r s:Fin 7) (k₁ k₂:Fin 6) :
 ∑j:Fin 6,_o F r s j k₁*star (_o F r s j k₂)=if k₁=k₂ then 6 else 0:=by
 set M:Mat:=(F.U r)ᴴ*F.U s
 have hU:Mᴴ*M=1:=by
  dsimp only [M]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
   ←Matrix.mul_assoc (F.U r),(F.hunit r).2,Matrix.one_mul,(F.hunit s).1]
 have h21:∑j:Fin 6,star (M j k₂)*M j k₁=if k₂=k₁ then 1 else 0:=by
  have h:=congrFun (congrFun hU k₂) k₁
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h
 have h6:(Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ)=6:=by
  norm_cast;exact Real.mul_self_sqrt (by norm_num)
 calc ∑j:Fin 6,_o F r s j k₁*star (_o F r s j k₂)
     = ∑j:Fin 6,((Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ))*(star (M j k₂)*M j k₁):=by
         refine sum_congr rfl fun j _=>?_
         simp only [_o,M,Complex.star_def,map_mul,Complex.conj_ofReal]
         ring
   _ = 6*∑j:Fin 6,star (M j k₂)*M j k₁:=by rw [h6,←mul_sum]
   _ = 6*(if k₂=k₁ then 1 else 0):=by rw [h21]
   _ = if k₁=k₂ then 6 else 0:=by by_cases h:k₁=k₂ <;> simp [h,eq_comm]
lemma _fV (F:MUBFamily) (r s:Fin 7) (j₁ j₂:Fin 6) :
 ∑k:Fin 6,_o F r s j₁ k*star (_o F r s j₂ k)=if j₁=j₂ then 6 else 0:=by
 set M:Mat:=(F.U r)ᴴ*F.U s
 have hU:M*Mᴴ=1:=by
  dsimp only [M]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
   ←Matrix.mul_assoc (F.U s),(F.hunit s).2,Matrix.one_mul,(F.hunit r).1]
 have h12:∑k:Fin 6,M j₁ k*star (M j₂ k)=if j₁=j₂ then 1 else 0:=by
  have h:=congrFun (congrFun hU j₁) j₂
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h
 have h6:(Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ)=6:=by
  norm_cast;exact Real.mul_self_sqrt (by norm_num)
 calc ∑k:Fin 6,_o F r s j₁ k*star (_o F r s j₂ k)
     = ∑k:Fin 6,((Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ))*(M j₁ k*star (M j₂ k)):=by
         refine sum_congr rfl fun k _=>?_
         simp only [_o,M,Complex.star_def,map_mul,Complex.conj_ofReal]
         ring
   _ = 6*∑k:Fin 6,M j₁ k*star (M j₂ k):=by rw [h6,←mul_sum]
   _ = 6*(if j₁=j₂ then 1 else 0):=by rw [h12]
   _ = if j₁=j₂ then 6 else 0:=by by_cases h:j₁=j₂ <;> simp [h]
noncomputable def _c (F:MUBFamily) (r s:Fin 7) (v:Fin 6 → ℤ):ℂ:=
 (1/6:ℂ)*∑k:Fin 6,∏ j:Fin 6,(_o F r s j k)^(v j)
lemma _gx (F:MUBFamily) (r s:Fin 7):_c F r s 0=1:=by
 simp [_c]
lemma _gE (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) (v:Fin 6 → ℤ) :
 _c F r s (-v)=star (_c F r s v):=by
 simp only [_c,Pi.neg_apply,Complex.star_def,map_mul,map_sum,map_prod]
 have h6:(starRingEnd ℂ) (1/6:ℂ)=1/6:=by rw [map_div₀,map_one,map_ofNat]
 rw [h6]
 congr 1
 refine sum_congr rfl fun k _=>Finset.prod_congr rfl fun j _=>?_
 simpa [Complex.star_def] using _aQ (_aI F hrs j k) (v j)
lemma _bN (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) (v:Fin 6 → ℤ) (σ:P6) :
 _c F r s ((-v)∘σ)=star (_c F r s (v∘σ)):=
 _gE F hrs (v∘σ)
lemma _fi (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) (v:Fin 6 → ℤ) :
 ‖_c F r s v‖ ≤ 1:=by
 rw [_c,norm_mul]
 have h16:‖(1/6:ℂ)‖=1/6:=by norm_num
 rw [h16]
 have hsum:‖∑k:Fin 6,∏ j:Fin 6,_o F r s j k^v j‖ ≤ 6:=by
  calc ‖∑k:Fin 6,∏ j:Fin 6,_o F r s j k^v j‖
      ≤ ∑k:Fin 6,‖∏ j:Fin 6,_o F r s j k^v j‖:=norm_sum_le _ _
    _ = ∑_k:Fin 6,(1:ℝ):=by
        refine sum_congr rfl fun k _=>?_
        rw [norm_prod]
        exact Finset.prod_eq_one fun j _=>_cE (_aI F hrs j k) (v j)
    _ = 6:=by simp
 linarith
lemma _aZ (F:MUBFamily) (r s:Fin 7) (k a:Fin 6) :
 ∏ j:Fin 6,_o F r s j k^(_l a j)=_o F r s a k:=by
 rw [Finset.prod_eq_single a]
 · simp [_l]
 · intro j _ hja;simp [_l,hja]
 · intro ha;exact False.elim (ha (mem_univ a))
lemma _aw (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) (k a:Fin 6) :
 ∏ j:Fin 6,_o F r s j k^(-(_l a j))=star (_o F r s a k):=by
 rw [Finset.prod_eq_single a]
 · simp [_l,_bn (_aI F hrs a k)]
 · intro j _ hja;simp [_l,hja]
 · intro ha;exact False.elim (ha (mem_univ a))
lemma _bj (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s)
 (k:Fin 6) (u v:Fin 6 → ℤ) :
 ∏ j:Fin 6,_o F r s j k^(u j+v j) =
  (∏ j:Fin 6,_o F r s j k^u j)*(∏ j:Fin 6,_o F r s j k^v j):=by
 rw [←Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun j _=>zpow_add₀ (_bx F hrs j k) (u j) (v j)
lemma _bi (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s)
 (k:Fin 6) (u v:Fin 6 → ℤ) :
 ∏ j:Fin 6,_o F r s j k^(u j - v j) =
  (∏ j:Fin 6,_o F r s j k^u j)*(∏ j:Fin 6,_o F r s j k^(-v j)):=by
 simpa [sub_eq_add_neg] using _bj F hrs k u (-v)
lemma _fT (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s) {a b:Fin 6} (hab:a ≠ b) :
 _c F r s (_l a - _l b)=0:=by
 simp only [_c,Pi.sub_apply]
 have hprod:∀ k:Fin 6,
  ∏ j:Fin 6,_o F r s j k^(_l a j - _l b j) =
   _o F r s a k*star (_o F r s b k):=fun k=>by
  rw [_bi F hrs k (_l a) (_l b),_aZ,_aw F hrs]
 simp_rw [hprod]
 rw [_fV F r s a b,if_neg hab,mul_zero]
def _bf (v:Fin 6 → ℤ):ℤ:=∑i:Fin 6,max (v i) 0
lemma _ei (v:Fin 6 → ℤ) (hbal:∑i:Fin 6,v i=0) :
 ∑i:Fin 6,max (-v i) 0=_bf v:=by
 have hsub:∀ i:Fin 6,max (v i) 0 - max (-v i) 0=v i:=fun i=>by
  by_cases h:0 ≤ v i <;> simp [h] <;> linarith
 have h:∑i:Fin 6,(max (v i) 0 - max (-v i) 0)=∑i:Fin 6,v i:=
  sum_congr rfl fun i _=>hsub i
 rw [Finset.sum_sub_distrib,hbal] at h
 dsimp only [_bf]
 linarith
lemma _ck {p:Fin 6 → ℤ} (hnn:∀ i,0 ≤ p i) (hsum:∑i,p i=1) :
 ∃ a:Fin 6,∀ i,p i=_l a i:=by
 have hex:∃ a:Fin 6,1 ≤ p a:=by
  by_contra h
  push Not at h
  have h0:∑i:Fin 6,p i ≤ 0:=Finset.sum_nonpos fun i _=>by linarith [h i]
  linarith
 rcases hex with ⟨a,ha⟩
 have hrest:∑i∈Finset.univ.erase a,p i=0:=by
  have hs:=Finset.add_sum_erase Finset.univ p (mem_univ a)
  have hnn_r:0 ≤ ∑i∈Finset.univ.erase a,p i:=sum_nonneg fun i _=>hnn i
  linarith
 have hpa:p a=1:=by
  have hs:=Finset.add_sum_erase Finset.univ p (mem_univ a)
  linarith
 refine ⟨a,fun i=>?_⟩
 by_cases hi:i=a
 · subst hi;simp [_l,hpa]
 · simp only [_l,if_neg hi]
   have hle:=Finset.single_le_sum (f:=p) (fun j _=>hnn j) (Finset.mem_erase.mpr ⟨hi,mem_univ i⟩)
   linarith [hnn i]
lemma _dF {p:Fin 6 → ℤ} (hnn:∀ i,0 ≤ p i) (hsum:∑i,p i=2) :
 ∃ a b:Fin 6,∀ i,p i=_l a i+_l b i:=by
 have hex:∃ a:Fin 6,1 ≤ p a:=by
  by_contra h
  push Not at h
  have h0:∑i:Fin 6,p i ≤ 0:=Finset.sum_nonpos fun i _=>by linarith [h i]
  linarith
 rcases hex with ⟨a,ha⟩
 let p':Fin 6 → ℤ:=fun i=>p i - _l a i
 have hnn':∀ i,0 ≤ p' i:=fun i=>by
  by_cases hi:i=a
  · subst hi;simp [p',_l];linarith
  · simp [p',_l,hi];exact hnn i
 have hsum':∑i:Fin 6,p' i=1:=by
  have he:∑i:Fin 6,_l a i=1:=by simp [_l]
  simp [p',Finset.sum_sub_distrib,hsum,he]
 rcases _ck hnn' hsum' with ⟨b,hb⟩
 refine ⟨a,b,fun i=>?_⟩
 have:=hb i
 simp only [p'] at this
 linarith
lemma _dT {v:Fin 6 → ℤ} (hbal:∑i,v i=0) (hord:_bf v=1) :
 ∃ a b:Fin 6,a ≠ b ∧ v=_l a - _l b:=by
 rcases _ck (fun i=>le_max_right (v i) 0) hord with ⟨a,ha⟩
 have hneg:∑i,max (-v i) 0=1:=by rw [_ei v hbal,hord]
 rcases _ck (fun i=>le_max_right (-v i) 0) hneg with ⟨b,hb⟩
 have hv:v=_l a - _l b:=by
  ext i
  have h1:=ha i;have h2:=hb i
  have hsub:max (v i) 0 - max (-v i) 0=v i:=by
   by_cases h:0 ≤ v i <;> simp [h] <;> linarith
  simp only [Pi.sub_apply];linarith
 have hab:a ≠ b:=by
  intro h;subst h
  have h1:=ha a;have h2:=hb a
  simp only [_l,↓reduceIte] at h1 h2
  omega
 exact ⟨a,b,hab,hv⟩
lemma _fD {v:Fin 6 → ℤ} (hbal:∑i,v i=0) (hord:_bf v=2) :
 ∃ a b c d:Fin 6,a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
  v=(_l a - _l c)+(_l b - _l d):=by
 rcases _dF (fun i=>le_max_right (v i) 0) hord with ⟨a,b,hab⟩
 have hneg:∑i,max (-v i) 0=2:=by rw [_ei v hbal,hord]
 rcases _dF (fun i=>le_max_right (-v i) 0) hneg with ⟨c,d,hcd⟩
 have he_nn:∀ (x y:Fin 6),(0:ℤ) ≤ _l x y:=fun x y=>by
  by_cases h:y=x <;> simp [_l,h]
 have hdisj:∀ x,x=a ∨ x=b → x ≠ c ∧ x ≠ d:=by
  intro x hx
  have hp:1 ≤ max (v x) 0:=by
   rw [hab x]
   rcases hx with rfl | rfl
   · have hnn:=he_nn b x;simp [_l] at hnn ⊢;linarith
   · have hnn:=he_nn a x;simp [_l] at hnn ⊢;linarith
  have hq0:max (-v x) 0=0:=by omega
  rw [hcd x] at hq0
  constructor
  · intro hxc;subst hxc;have hnn:=he_nn d x;simp [_l] at hnn hq0;linarith
  · intro hxd;subst hxd;have hnn:=he_nn c x;simp [_l] at hnn hq0;linarith
 have h1:=hdisj a (Or.inl rfl)
 have h2:=hdisj b (Or.inr rfl)
 refine ⟨a,b,c,d,h1.1,h1.2,h2.1,h2.2,?_⟩
 ext i
 have hsub:max (v i) 0 - max (-v i) 0=v i:=by
  by_cases h:0 ≤ v i <;> simp [h] <;> omega
 have hp:=hab i;have hq:=hcd i
 simp only [Pi.add_apply,Pi.sub_apply]
 linarith
lemma _aJ (F:MUBFamily) (r s:Fin 7) (c a k:Fin 6) :
 ((F.U r*Matrix.single c a (1:ℂ)*(F.U r)ᴴ)*_d (F.U s) k).trace =
  ((F.U r)ᴴ*F.U s) a k*star (((F.U r)ᴴ*F.U s) c k):=by
 have hP:_d (F.U s) k=F.U s*Matrix.single k k (1:ℂ)*(F.U s)ᴴ:=by
  ext i j
  simp [_d,Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,
   ite_and,mul_ite,ite_mul,Finset.sum_ite_eq]
 rw [hP]
 have hcyc:((F.U r*Matrix.single c a (1:ℂ)*(F.U r)ᴴ) *
  (F.U s*Matrix.single k k (1:ℂ)*(F.U s)ᴴ)).trace =
  ((Matrix.single c a (1:ℂ)*((F.U r)ᴴ*F.U s)) *
   (Matrix.single k k (1:ℂ)*((F.U s)ᴴ*F.U r))).trace:=by
  have h1:=Matrix.trace_mul_comm (F.U r)
   (Matrix.single c a (1:ℂ)*(F.U r)ᴴ*(F.U s*Matrix.single k k (1:ℂ)*(F.U s)ᴴ))
  simp only [Matrix.mul_assoc] at h1 ⊢
  exact h1
 rw [hcyc]
 set M:Mat:=(F.U r)ᴴ*F.U s
 set N:Mat:=(F.U s)ᴴ*F.U r
 have hMN:N k c=star (M c k):=by
  have h:Mᴴ=N:=by
   dsimp only [M,N];rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hkc:=congrFun (congrFun h k) c
  simpa [Matrix.conjTranspose_apply] using hkc.symm
 have htr:((Matrix.single c a (1:ℂ)*M)*(Matrix.single k k (1:ℂ)*N)).trace =
  M a k*N k c:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.single,Matrix.of_apply,
   ite_and,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',one_mul,zero_mul,
   mul_zero,if_true]
  simp [Finset.sum_ite_eq]
 rw [htr,hMN]
lemma _fA (F:MUBFamily) (r:Fin 7) {v:Fin 6 → ℤ}
 (hbal:∑i,v i=0) (hord:_bf v=2) :
 ∑s∈Finset.univ.erase r,_c F r s v=0:=by
 rcases _fD hbal hord with ⟨a,b,c,d,hac,had,hbc,hbd,rfl⟩
 let A:Mat:=F.U r*Matrix.single c a 1*(F.U r)ᴴ
 let B:Mat:=F.U r*Matrix.single d b 1*(F.U r)ᴴ
 have hAtr:A.trace=0:=by
  dsimp only [A]
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,(F.hunit r).1,Matrix.one_mul]
  simp only [Matrix.trace,Matrix.diag,Matrix.single,Matrix.of_apply]
  refine sum_eq_zero fun i _=>?_
  by_cases h:c=i
  · subst h;simp [hac]
  · simp [h]
 have hBtr:B.trace=0:=by
  dsimp only [B]
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,(F.hunit r).1,Matrix.one_mul]
  simp only [Matrix.trace,Matrix.diag,Matrix.single,Matrix.of_apply]
  refine sum_eq_zero fun i _=>?_
  by_cases h:d=i
  · subst h;simp [hbd]
  · simp [h]
 have hAB:(A*B).trace=0:=by
  have hmul:A*B=F.U r*(Matrix.single c a 1*Matrix.single d b 1)*(F.U r)ᴴ:=by
   dsimp only [A,B]
   simp only [Matrix.mul_assoc]
   rw [←Matrix.mul_assoc (F.U r)ᴴ (F.U r),(F.hunit r).1,Matrix.one_mul]
  rw [hmul,Matrix.trace_mul_comm,←Matrix.mul_assoc,(F.hunit r).1,Matrix.one_mul]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.single,ite_and,
   Ne.symm had,Ne.symm hbc]
 have h2:=F.h2design A B hAtr hBtr
 rw [hAB] at h2
 have hr0:∑k:Fin 6,(A*_d (F.U r) k).trace*(B*_d (F.U r) k).trace=0:=by
  refine sum_eq_zero fun k _=>?_
  rw [_aJ F r r c a k,(F.hunit r).1]
  by_cases hka:a=k
  · subst hka;simp [Matrix.one_apply,Ne.symm hac]
  · simp [Matrix.one_apply,hka]
 have hs_eq:∀ s∈Finset.univ.erase r,
  ∑k:Fin 6,(A*_d (F.U s) k).trace*(B*_d (F.U s) k).trace =
   (1/6:ℂ)*_c F r s ((_l a - _l c)+(_l b - _l d)):=by
  intro s hs
  have hrs:r ≠ s:=(Finset.mem_erase.mp hs).1.symm
  have h6:(Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ)=6:=by
   norm_cast;exact Real.mul_self_sqrt (by norm_num)
  have hprod_k:∀ k:Fin 6,
   (A*_d (F.U s) k).trace*(B*_d (F.U s) k).trace =
    (1/36:ℂ)*∏ j:Fin 6,_o F r s j k ^
     (((_l a - _l c)+(_l b - _l d)) j):=by
   intro k
   rw [_aJ F r s c a k,_aJ F r s d b k]
   simp only [Pi.add_apply,Pi.sub_apply]
   rw [_bj F hrs k,_bi F hrs k,_bi F hrs k,
    _aZ,_aw F hrs,_aZ,_aw F hrs]
   simp only [_o,Complex.star_def,map_mul,Complex.conj_ofReal]
   have hpow4:(Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ)*((Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ))=36:=by
    rw [h6];norm_num
   set M:Mat:=(F.U r)ᴴ*F.U s
   calc M a k*(starRingEnd ℂ) (M c k)*(M b k*(starRingEnd ℂ) (M d k))
       = (1/36:ℂ)*(((Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ)*((Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ))) *
         (M a k*(starRingEnd ℂ) (M c k)*(M b k*(starRingEnd ℂ) (M d k)))):=by
         rw [hpow4];ring
     _ = _:=by ring
  simp_rw [hprod_k,←mul_sum,_c]
  ring
 rw [←Finset.add_sum_erase _ _ (mem_univ r),hr0,zero_add] at h2
 rw [sum_congr rfl hs_eq,←mul_sum] at h2
 have h16:(1/6:ℂ) ≠ 0:=by norm_num
 exact (mul_eq_zero.mp h2.symm).resolve_left h16
lemma _fB (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s)
 (a b:Fin 6 → ℤ) (i:Fin 6) :
 ∑j:Fin 6,_c F r s (a+_l i - _l j) *
  _c F r s (b+_l j - _l i)=_c F r s (a+b):=by
 have hterm:∀ j k₁ k₂:Fin 6,
  (∏ m:Fin 6,_o F r s m k₁^((a+_l i - _l j) m)) *
  (∏ m:Fin 6,_o F r s m k₂^((b+_l j - _l i) m)) =
  (∏ m:Fin 6,_o F r s m k₁^a m)*(∏ m:Fin 6,_o F r s m k₂^b m) *
  (_o F r s i k₁*star (_o F r s i k₂)) *
  (_o F r s j k₂*star (_o F r s j k₁)):=by
  intro j k₁ k₂
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [_bi F hrs k₁,_bj F hrs k₁,
   _bi F hrs k₂,_bj F hrs k₂,
   _aZ,_aw F hrs,
   _aZ,_aw F hrs]
  ring
 let P (u:Fin 6 → ℤ) (k:Fin 6):ℂ:=∏ m:Fin 6,_o F r s m k^u m
 have hexp:∀ j:Fin 6,
  _c F r s (a+_l i - _l j)*_c F r s (b+_l j - _l i) =
  (1/36:ℂ)*∑k₁:Fin 6,∑k₂:Fin 6,
   P a k₁*P b k₂*(_o F r s i k₁*star (_o F r s i k₂)) *
   (_o F r s j k₂*star (_o F r s j k₁)):=by
  intro j
  simp only [_c,P]
  rw [mul_mul_mul_comm (1/6:ℂ) _ (1/6:ℂ) _,
   show (1/6:ℂ)*(1/6:ℂ)=1/36 by norm_num]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun k₁ _=>?_
  rw [mul_sum]
  refine sum_congr rfl fun k₂ _=>hterm j k₁ k₂
 simp_rw [hexp,←mul_sum]
 have hswap :
  (∑j:Fin 6,∑k₁:Fin 6,∑k₂:Fin 6,
   P a k₁*P b k₂*(_o F r s i k₁*star (_o F r s i k₂)) *
   (_o F r s j k₂*star (_o F r s j k₁))) =
  ∑k₁:Fin 6,∑k₂:Fin 6,
   P a k₁*P b k₂*(_o F r s i k₁*star (_o F r s i k₂)) *
   (∑j:Fin 6,_o F r s j k₂*star (_o F r s j k₁)):=by
  rw [sum_comm]
  refine sum_congr rfl fun k₁ _=>?_
  rw [sum_comm]
  refine sum_congr rfl fun k₂ _=>(mul_sum _ _ _).symm
 rw [hswap]
 have hcol:∀ k₁:Fin 6,
  (∑k₂:Fin 6,P a k₁*P b k₂*(_o F r s i k₁*star (_o F r s i k₂)) *
   (∑j:Fin 6,_o F r s j k₂*star (_o F r s j k₁))) =
  6*P (a+b) k₁:=by
  intro k₁
  simp_rw [_eU F r s _ k₁,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ k₁,if_pos (mem_univ k₁)]
  have h1:_o F r s i k₁*star (_o F r s i k₁)=1:=
   _bH (_aI F hrs i k₁)
  rw [h1,mul_one]
  have hPab:P a k₁*P b k₁=P (a+b) k₁:=by
   dsimp only [P];exact (_bj F hrs k₁ a b).symm
  rw [hPab];ring
 simp_rw [hcol,←mul_sum,_c,P]
 ring
lemma _fn (F:MUBFamily) {r s t:Fin 7} (hrs:r ≠ s) (hrt:r ≠ t) (hst:s ≠ t)
 (a b:Fin 6 → ℤ) :
 ∑i:Fin 6,∑j:Fin 6,
  (if i=j then (0:ℂ)
   else _c F r s (a+_l i - _l j) *
    _c F r t (b+_l j - _l i))=0:=by
 have hinner:∀ k₁ k₂:Fin 6,
  (∑i:Fin 6,_o F r s i k₁*star (_o F r t i k₂)) *
  (∑j:Fin 6,_o F r t j k₂*star (_o F r s j k₁))=6:=by
  intro k₁ k₂
  set Ms:Mat:=(F.U r)ᴴ*F.U s
  set Mt:Mat:=(F.U r)ᴴ*F.U t
  have h1:∑i:Fin 6,_o F r s i k₁*star (_o F r t i k₂) =
   6*((F.U t)ᴴ*F.U s) k₂ k₁:=by
   have h6:(Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ)=6:=by
    norm_cast;exact Real.mul_self_sqrt (by norm_num)
   have hts:((F.U t)ᴴ*F.U s) k₂ k₁=∑i:Fin 6,star (Mt i k₂)*Ms i k₁:=by
    have hM:Mtᴴ*Ms=(F.U t)ᴴ*F.U s:=by
     dsimp only [Mt,Ms]
     rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ←Matrix.mul_assoc (F.U r),(F.hunit r).2,Matrix.one_mul]
    have h:=congrFun (congrFun hM k₂) k₁
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply] using h.symm
   rw [hts,mul_sum]
   refine sum_congr rfl fun i _=>?_
   simp only [_o,Ms,Mt,Complex.star_def,map_mul,Complex.conj_ofReal]
   calc (Real.sqrt 6:ℂ)*Ms i k₁*((Real.sqrt 6:ℂ)*(starRingEnd ℂ) (Mt i k₂))
       = ((Real.sqrt 6:ℂ)*(Real.sqrt 6:ℂ))*((starRingEnd ℂ) (Mt i k₂)*Ms i k₁):=by ring
     _ = 6*((starRingEnd ℂ) (Mt i k₂)*Ms i k₁):=by rw [h6]
  have h2:∑j:Fin 6,_o F r t j k₂*star (_o F r s j k₁) =
   star (∑i:Fin 6,_o F r s i k₁*star (_o F r t i k₂)):=by
   rw [star_sum]
   refine sum_congr rfl fun j _=>by
    simp only [Complex.star_def,map_mul,starRingEnd_self_apply,mul_comm]
  rw [h2,h1]
  have hmul:((F.U t)ᴴ*F.U s) k₂ k₁*star (((F.U t)ᴴ*F.U s) k₂ k₁)=(1/6:ℂ):=by
   rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,F.hmub t s hst.symm k₂ k₁]
   norm_num
  rw [Complex.star_def,map_mul,map_ofNat]
  calc 6*((F.U t)ᴴ*F.U s) k₂ k₁*(6*(starRingEnd ℂ) (((F.U t)ᴴ*F.U s) k₂ k₁))
      = 36*(((F.U t)ᴴ*F.U s) k₂ k₁*star (((F.U t)ᴴ*F.U s) k₂ k₁)):=by
          simp only [Complex.star_def];ring
    _ = 36*(1/6:ℂ):=by rw [hmul]
    _ = 6:=by norm_num
 let Ps (k:Fin 6):ℂ:=∏ m:Fin 6,_o F r s m k^a m
 let Pt (k:Fin 6):ℂ:=∏ m:Fin 6,_o F r t m k^b m
 have hexp:∀ i j:Fin 6,
  _c F r s (a+_l i - _l j)*_c F r t (b+_l j - _l i) =
  (1/36:ℂ)*∑k₁:Fin 6,∑k₂:Fin 6,
   Ps k₁*Pt k₂*(_o F r s i k₁*star (_o F r t i k₂)) *
   (_o F r t j k₂*star (_o F r s j k₁)):=by
  intro i j
  simp only [_c,Ps,Pt]
  rw [mul_mul_mul_comm (1/6:ℂ) _ (1/6:ℂ) _,
   show (1/6:ℂ)*(1/6:ℂ)=1/36 by norm_num]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun k₁ _=>?_
  rw [mul_sum]
  refine sum_congr rfl fun k₂ _=>?_
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [_bi F hrs k₁,_bj F hrs k₁,
   _bi F hrt k₂,_bj F hrt k₂,
   _aZ,_aw F hrs,
   _aZ,_aw F hrt]
  ring
 have hfull:∑i:Fin 6,∑j:Fin 6,
  _c F r s (a+_l i - _l j)*_c F r t (b+_l j - _l i) =
  6*_c F r s a*_c F r t b:=by
  simp_rw [hexp,←mul_sum]
  have hswap :
   (∑i:Fin 6,∑j:Fin 6,∑k₁:Fin 6,∑k₂:Fin 6,
    Ps k₁*Pt k₂*(_o F r s i k₁*star (_o F r t i k₂)) *
    (_o F r t j k₂*star (_o F r s j k₁))) =
   ∑k₁:Fin 6,∑k₂:Fin 6,
    Ps k₁*Pt k₂ *
    ((∑i:Fin 6,_o F r s i k₁*star (_o F r t i k₂)) *
     (∑j:Fin 6,_o F r t j k₂*star (_o F r s j k₁))):=by
   trans (∑i:Fin 6,∑k₁:Fin 6,∑j:Fin 6,∑k₂:Fin 6,
    Ps k₁*Pt k₂*(_o F r s i k₁*star (_o F r t i k₂)) *
    (_o F r t j k₂*star (_o F r s j k₁)))
   · refine sum_congr rfl fun i _=>sum_comm
   · rw [sum_comm]
     refine sum_congr rfl fun k₁ _=>?_
     trans (∑i:Fin 6,∑k₂:Fin 6,∑j:Fin 6,
      Ps k₁*Pt k₂*(_o F r s i k₁*star (_o F r t i k₂)) *
      (_o F r t j k₂*star (_o F r s j k₁)))
     · refine sum_congr rfl fun i _=>sum_comm
     · rw [sum_comm]
       refine sum_congr rfl fun k₂ _=>?_
       simp_rw [sum_mul,mul_sum]
       refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  rw [hswap]
  simp_rw [hinner]
  simp only [_c,Ps,Pt]
  rw [show 6*((1/6:ℂ)*∑k₁:Fin 6,Ps k₁)*((1/6:ℂ)*∑k₂:Fin 6,Pt k₂) =
   (1/36:ℂ)*(6*((∑k₁:Fin 6,Ps k₁)*(∑k₂:Fin 6,Pt k₂))) by ring]
  congr 1
  simp_rw [sum_mul,mul_sum]
  refine sum_congr rfl fun k₁ _=>sum_congr rfl fun k₂ _=>by ring
 have hdiag:∑i:Fin 6,∑j:Fin 6,
  (if i=j then _c F r s (a+_l i - _l j) *
   _c F r t (b+_l j - _l i)
   else (0:ℂ))=6*_c F r s a*_c F r t b:=by
  simp only [Finset.sum_ite_eq,mem_univ,↓reduceIte,add_sub_cancel_right,
   Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
 have hsplit:∑i:Fin 6,∑j:Fin 6,
  (if i=j then (0:ℂ)
   else _c F r s (a+_l i - _l j)*_c F r t (b+_l j - _l i)) +
  ∑i:Fin 6,∑j:Fin 6,
  (if i=j then _c F r s (a+_l i - _l j)*_c F r t (b+_l j - _l i)
   else (0:ℂ)) =
  ∑i:Fin 6,∑j:Fin 6,
   _c F r s (a+_l i - _l j)*_c F r t (b+_l j - _l i):=by
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
  by_cases h:i=j <;> simp [h]
 rw [hdiag,hfull] at hsplit
 exact add_right_cancel (hsplit.trans (zero_add _).symm)
lemma _bc:Fintype.card (P6)=720:=by
 rw [Fintype.card_perm,Fintype.card_fin];decide
lemma _cy:Fintype.card (P7)=5040:=by
 rw [Fintype.card_perm,Fintype.card_fin];decide
noncomputable def _x (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ):ℝ:=
 ((1:ℝ)/(5040*720*720)) *
  (∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)).re
lemma _fh (F:MUBFamily):_x F 0=1:=by
 simp only [_x,Pi.zero_apply,zpow_zero,Finset.prod_const_one,
  Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
  _bc,_cy]
 norm_num
lemma _fb (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ):|_x F A| ≤ 1:=by
 rw [_x,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1/(5040*720*720))]
 have hre:|(∑π:P7,∑σ:P6,∑τ:P6,
  ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)).re| ≤
  5040*720*720:=by
  calc |(∑π:P7,∑σ:P6,∑τ:P6,
          ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)).re|
      ≤ ‖∑π:P7,∑σ:P6,∑τ:P6,
          ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)‖:=
          Complex.abs_re_le_norm _
    _ ≤ ∑π:P7,∑σ:P6,∑τ:P6,
          ‖∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)‖:=by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _=>?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _=>norm_sum_le _ _)
    _ = ∑_π:P7,∑_σ:P6,∑_τ:P6,(1:ℝ):=by
          refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>
            sum_congr rfl fun τ _=>?_
          have h01:π 0 ≠ π 1:=π.injective.ne (by decide)
          rw [norm_prod]
          refine Finset.prod_eq_one fun i _=>?_
          rw [norm_prod]
          exact Finset.prod_eq_one fun j _=>
            _cE (_aI F h01 (σ i) (τ j)) (A i j)
    _ = 5040*720*720:=by
          simp [_bc,_cy];norm_num
 linarith
lemma _cG (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ) (ρ:P6) :
 _x F (fun i j=>A (ρ i) j)=_x F A:=by
 simp only [_x]
 congr 2
 refine sum_congr rfl fun π _=>?_
 refine Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun σ=>?_
 refine sum_congr rfl fun τ _=>?_
 refine Fintype.prod_equiv ρ _ _ fun i=>?_
 simp [Equiv.Perm.mul_apply]
lemma pairMom_col_perm (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ) (ρ:P6) :
 _x F (fun i j=>A i (ρ j))=_x F A:=by
 simp only [_x]
 congr 2
 refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>?_
 refine Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun τ=>?_
 refine Finset.prod_congr rfl fun i _=>?_
 refine Fintype.prod_equiv ρ _ _ fun j=>?_
 simp [Equiv.Perm.mul_apply]
lemma _gp (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ) :
 _x F (fun i j=>-A i j)=_x F A:=by
 simp only [_x]
 congr 1
 have hstar :
  (∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(-A i j)) =
  star (∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)):=by
  simp only [star_sum,star_prod]
  refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>
   sum_congr rfl fun τ _=>Finset.prod_congr rfl fun i _=>
    Finset.prod_congr rfl fun j _=>?_
  exact _aQ (_aI F (π.injective.ne (by decide)) (σ i) (τ j)) (A i j)
 rw [hstar,Complex.star_def,Complex.conj_re]
lemma _O (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ) :
 _x F (fun i j=>A j i)=_x F A:=by
 simp only [_x]
 congr 1
 have hstar :
  (∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A j i)) =
  star (∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,(_o F (π 0) (π 1) (σ i) (τ j))^(A i j)):=by
  simp only [star_sum,star_prod]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0:Fin 7) 1)) _ _ fun π=>?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _=>sum_congr rfl fun σ _=>?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _=>Finset.prod_congr rfl fun i _=>?_
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
   Equiv.swap_apply_right]
  rw [_fc,star_zpow₀]
 rw [hstar,Complex.star_def,Complex.conj_re]
lemma _dE (F:MUBFamily) {r s:Fin 7} (hrs:r ≠ s)
 (τ:P6) {v:Fin 6 → ℤ}
 (hbal:∑j,v j=0) (hord:_bf v=1) :
 ∑m:Fin 6,∏ j:Fin 6,_o F r s m (τ j)^(v j)=0:=by
 rcases _dT hbal hord with ⟨c1,c2,hc12,rfl⟩
 have hterm:∀ m:Fin 6,
  ∏ j:Fin 6,_o F r s m (τ j)^(_l c1 j - _l c2 j) =
   _o F r s m (τ c1)*star (_o F r s m (τ c2)):=by
  intro m
  have hmul:∀ j:Fin 6,
   _o F r s m (τ j)^(_l c1 j - _l c2 j) =
   _o F r s m (τ j)^(_l c1 j)*_o F r s m (τ j)^(-(_l c2 j)):=fun j=>by
   rw [sub_eq_add_neg];exact zpow_add₀ (_bx F hrs m (τ j)) _ _
  simp_rw [hmul,Finset.prod_mul_distrib]
  have hp1:∏ j:Fin 6,_o F r s m (τ j)^(_l c1 j)=_o F r s m (τ c1):=by
   rw [Finset.prod_eq_single c1]
   · simp [_l]
   · intro j _ hj;simp [_l,hj]
   · intro h;exact False.elim (h (mem_univ c1))
  have hp2:∏ j:Fin 6,_o F r s m (τ j)^(-(_l c2 j))=star (_o F r s m (τ c2)):=by
   rw [Finset.prod_eq_single c2]
   · simp [_l,_bn (_aI F hrs m (τ c2))]
   · intro j _ hj;simp [_l,hj]
   · intro h;exact False.elim (h (mem_univ c2))
  rw [hp1,hp2]
 simp_rw [Pi.sub_apply,hterm]
 rw [_eU F r s (τ c1) (τ c2),if_neg (τ.injective.ne hc12)]
lemma _fu (F:MUBFamily) (A:Fin 6 → Fin 6 → ℤ)
 (S:Finset (Fin 6)) (i0:Fin 6) (hi0:i0∈S)
 (hzero:∀ i ∉ S,∀ j,A i j=0)
 (hbal:∑j,A i0 j=0) (hord:_bf (A i0)=1) :
 ((7 - S.card:ℕ):ℝ)*_x F A +
  ∑k∈S.erase i0,_x F (fun i j=>
   if i=i0 then 0 else if i=k then A k j+A i0 j else A i j)=0:=by
 let T (π:P7) (σ τ:P6) (m:Fin 6):ℂ:=
  (∏ j:Fin 6,_o F (π 0) (π 1) m (τ j)^(A i0 j)) *
  (∏ i∈S.erase i0,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(A i j))
 have hsum_k_zero :
  ∑k:Fin 6,∑π:P7,∑σ:P6,∑τ:P6,
   T π σ τ (σ k)=0:=by
  have h0:∑π:P7,∑σ:P6,∑τ:P6,
   ∑k:Fin 6,T π σ τ (σ k)=0:=by
   refine sum_eq_zero fun π _=>sum_eq_zero fun σ _=>sum_eq_zero fun τ _=>?_
   rw [Fintype.sum_equiv σ (fun k=>T π σ τ (σ k)) (fun m=>T π σ τ m) (fun _=>rfl)]
   dsimp only [T]
   rw [←sum_mul,_dE F (π.injective.ne (by decide)) τ hbal hord,zero_mul]
  rw [←h0]
  trans (∑π:P7,∑k:Fin 6,∑σ:P6,∑τ:P6,T π σ τ (σ k))
  · exact sum_comm
  · refine sum_congr rfl fun π _=>?_
    trans (∑σ:P6,∑k:Fin 6,∑τ:P6,T π σ τ (σ k))
    · exact sum_comm
    · refine sum_congr rfl fun σ _=>sum_comm
 have hT_orig:∀ π σ τ,
  T π σ τ (σ i0)=∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(A i j):=by
  intro π σ τ
  dsimp only [T]
  rw [Finset.mul_prod_erase S (fun i=>∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(A i j)) hi0]
  refine Finset.prod_subset (Finset.subset_univ S) fun i _ hiS=>?_
  exact Finset.prod_eq_one fun j _=>by rw [hzero i hiS j,zpow_zero]
 have hT_out:∀ k,k ∉ S.erase i0 →
  (∑π:P7,∑σ:P6,∑τ:P6,T π σ τ (σ k)) =
  (∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(A i j)):=by
  intro k hk
  refine sum_congr rfl fun π _=>?_
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i0 k)) _ _ fun σ=>?_
  refine sum_congr rfl fun τ _=>?_
  rw [←hT_orig]
  dsimp only [T]
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  congr 1
  refine Finset.prod_congr rfl fun i hi=>?_
  have hi_ne0:i ≠ i0:=(Finset.mem_erase.mp hi).1
  have hi_nek:i ≠ k:=fun h=>hk (h ▸ hi)
  rw [Equiv.swap_apply_of_ne_of_ne hi_ne0 hi_nek]
 have hT_in:∀ k∈S.erase i0,∀ π σ τ,
  T π σ τ (σ k)=∏ i:Fin 6,∏ j:Fin 6,
   _o F (π 0) (π 1) (σ i) (τ j) ^
    (if i=i0 then 0 else if i=k then A k j+A i0 j else A i j):=by
  intro k hk π σ τ
  have h01:π 0 ≠ π 1:=π.injective.ne (by decide)
  have hki0:k ≠ i0:=(Finset.mem_erase.mp hk).1
  dsimp only [T]
  rw [←Finset.mul_prod_erase (S.erase i0) _ hk,←mul_assoc]
  have hmerge :
   (∏ j:Fin 6,_o F (π 0) (π 1) (σ k) (τ j)^(A i0 j)) *
   (∏ j:Fin 6,_o F (π 0) (π 1) (σ k) (τ j)^(A k j)) =
   ∏ j:Fin 6,_o F (π 0) (π 1) (σ k) (τ j)^(A k j+A i0 j):=by
   rw [←Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun j _=>?_
   rw [add_comm,zpow_add₀ (_bx F h01 (σ k) (τ j))]
  rw [hmerge]
  trans (∏ i∈S.erase i0,∏ j:Fin 6,
   _o F (π 0) (π 1) (σ i) (τ j) ^
    (if i=i0 then 0 else if i=k then A k j+A i0 j else A i j))
  · rw [←Finset.mul_prod_erase (S.erase i0) _ hk]
    congr 1
    · simp [hki0]
    · refine Finset.prod_congr rfl fun i hi=>?_
      have hik:i ≠ k:=(Finset.mem_erase.mp hi).1
      have hii0:i ≠ i0:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
      simp [hii0,hik]
  · refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi=>?_
    by_cases hi0':i=i0
    · simp [hi0']
    · have hiS:i ∉ S:=fun hS=>hi (Finset.mem_erase.mpr ⟨hi0',hS⟩)
      have hik:i ≠ k:=fun h=>hi (h ▸ hk)
      exact Finset.prod_eq_one fun j _=>by simp [hi0',hik,hzero i hiS j]
 have hsplit:=Finset.sum_add_sum_compl (S.erase i0)
  (fun k=>∑π:P7,∑σ:P6,∑τ:P6,T π σ τ (σ k))
 rw [hsum_k_zero] at hsplit
 have hcompl_card:(S.erase i0)ᶜ.card=7 - S.card:=by
  have hle:S.card ≤ 6:=(Finset.card_le_univ S).trans (by simp)
  have hpos:1 ≤ S.card:=Finset.card_pos.mpr ⟨i0,hi0⟩
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_erase_of_mem hi0]
  omega
 have hcompl_sum :
  ∑k∈(S.erase i0)ᶜ,∑π:P7,∑σ:P6,∑τ:P6,
   T π σ τ (σ k) =
  ((7 - S.card:ℕ):ℂ) *
   ∑π:P7,∑σ:P6,∑τ:P6,
    ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(A i j):=by
  rw [sum_congr rfl (fun k hk=>hT_out k (Finset.mem_compl.mp hk)),
   Finset.sum_const,hcompl_card,nsmul_eq_mul]
 rw [hcompl_sum] at hsplit
 have hin_sum :
  ∑k∈S.erase i0,∑π:P7,∑σ:P6,∑τ:P6,
   T π σ τ (σ k) =
  ∑k∈S.erase i0,∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j) ^
    (if i=i0 then 0 else if i=k then A k j+A i0 j else A i j):=
  sum_congr rfl fun k hk=>sum_congr rfl fun π _=>
   sum_congr rfl fun σ _=>sum_congr rfl fun τ _=>hT_in k hk π σ τ
 rw [hin_sum] at hsplit
 have hre:=congrArg Complex.re hsplit
 simp only [Complex.add_re,Complex.zero_re,Complex.re_sum,Complex.mul_re,
  Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hre
 have hfac:=congrArg (fun x:ℝ=>((1:ℝ)/(5040*720*720))*x) hre
 rw [mul_zero,mul_add,mul_sum] at hfac
 simp only [_x,Complex.re_sum]
 linarith [hfac]
lemma _fQ (F:MUBFamily) (r0:Fin 6 → ℤ) (A:Fin 6 → Fin 6 → ℤ)
 (hbal:∑j,r0 j=0) (hord:_bf r0=1) :
 ∑k:Fin 6,_x F (fun i j=>if i=k then A k j+r0 j else A i j)=0:=by
 let T (π:P7) (σ τ:P6) (m:Fin 6):ℂ:=
  (∏ j:Fin 6,_o F (π 0) (π 1) m (τ j)^(r0 j)) *
  (∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(A i j))
 have hsum_k :
  ∑k:Fin 6,∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j) ^
    (if i=k then A k j+r0 j else A i j)=0:=by
  have h0:∑π:P7,∑σ:P6,∑τ:P6,
   ∑k:Fin 6,T π σ τ (σ k)=0:=by
   refine sum_eq_zero fun π _=>sum_eq_zero fun σ _=>sum_eq_zero fun τ _=>?_
   rw [Fintype.sum_equiv σ (fun k=>T π σ τ (σ k)) (fun m=>T π σ τ m) (fun _=>rfl)]
   dsimp only [T]
   rw [←sum_mul,_dE F (π.injective.ne (by decide)) τ hbal hord,zero_mul]
  have hT_eq:∀ k π σ τ,
   T π σ τ (σ k)=∏ i:Fin 6,∏ j:Fin 6,
    _o F (π 0) (π 1) (σ i) (τ j)^(if i=k then A k j+r0 j else A i j):=by
   intro k π σ τ
   have h01:π 0 ≠ π 1:=π.injective.ne (by decide)
   dsimp only [T]
   conv_lhs=>arg 2;rw [←Finset.mul_prod_erase Finset.univ _ (mem_univ k)]
   rw [←mul_assoc]
   have hmerge :
    (∏ j:Fin 6,_o F (π 0) (π 1) (σ k) (τ j)^(r0 j)) *
    (∏ j:Fin 6,_o F (π 0) (π 1) (σ k) (τ j)^(A k j)) =
    ∏ j:Fin 6,_o F (π 0) (π 1) (σ k) (τ j)^(A k j+r0 j):=by
    rw [←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _=>?_
    rw [add_comm,zpow_add₀ (_bx F h01 (σ k) (τ j))]
   rw [hmerge]
   symm
   rw [←Finset.mul_prod_erase Finset.univ _ (mem_univ k)]
   congr 1
   · simp
   · refine Finset.prod_congr rfl fun i hi=>by simp [(Finset.mem_erase.mp hi).1]
  simp_rw [←hT_eq]
  rw [←h0]
  trans (∑π:P7,∑k:Fin 6,∑σ:P6,∑τ:P6,T π σ τ (σ k))
  · exact sum_comm
  · refine sum_congr rfl fun π _=>?_
    trans (∑σ:P6,∑k:Fin 6,∑τ:P6,T π σ τ (σ k))
    · exact sum_comm
    · refine sum_congr rfl fun σ _=>sum_comm
 have hre:=congrArg Complex.re hsum_k
 simp only [Complex.re_sum,Complex.zero_re] at hre
 simp only [_x,←mul_sum]
 have hre2:∑k:Fin 6,(∑π:P7,∑σ:P6,∑τ:P6,
  ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j) ^
   (if i=k then A k j+r0 j else A i j)).re=0:=by
  simpa [Complex.re_sum] using hre
 rw [hre2,mul_zero]
noncomputable def _j (F:MUBFamily) (L:List (Fin 6 × (Fin 6 → ℤ))):ℝ:=
 ((1:ℝ)/(5040*720)) *
  (∑π:P7,∑σ:P6,
   (L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod).re
lemma _dX (F:MUBFamily):_j F []=1:=by
 simp only [_j,map_nil,List.prod_nil,Finset.sum_const,Finset.card_univ,
  nsmul_eq_mul,mul_one,_bc,_cy]
 norm_num
lemma _fs (F:MUBFamily) (L:List (Fin 6 × (Fin 6 → ℤ))):|_j F L| ≤ 1:=by
 rw [_j,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1/(5040*720))]
 have hre:|(∑π:P7,∑σ:P6,
  (L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod).re| ≤ 5040*720:=by
  calc |(∑π:P7,∑σ:P6,
          (L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod).re|
      ≤ ‖∑π:P7,∑σ:P6,
          (L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod‖:=
          Complex.abs_re_le_norm _
    _ ≤ ∑π:P7,∑σ:P6,
          ‖(L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod‖:=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _=>norm_sum_le _ _)
    _ ≤ ∑_π:P7,∑_σ:P6,(1:ℝ):=by
          refine Finset.sum_le_sum fun π _=>Finset.sum_le_sum fun σ _=>?_
          induction L with
          | nil=>simp
          | cons p rest ih=>
            simp only [map_cons,List.prod_cons,norm_mul]
            have hne:π 0 ≠ π p.1.succ:=π.injective.ne (Fin.succ_ne_zero p.1).symm
            have h1:=_fi F hne (p.2∘σ)
            calc ‖_c F (π 0) (π p.1.succ) (p.2∘σ)‖*‖(rest.map _).prod‖
                ≤ 1*1:=mul_le_mul h1 ih (norm_nonneg _) zero_le_one
              _ = 1:=one_mul 1
    _ = 5040*720:=by simp [_bc,_cy]
 linarith
lemma _g (F:MUBFamily) {L₁ L₂:List (Fin 6 × (Fin 6 → ℤ))} (h:L₁.Perm L₂) :
 _j F L₁=_j F L₂:=by
 simp only [_j]
 congr 2
 refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>(h.map _).prod_eq
lemma _v (F:MUBFamily) (s:Fin 6) (L:List (Fin 6 × (Fin 6 → ℤ))) :
 _j F ((s,0) :: L)=_j F L:=by
 simp only [_j,map_cons,List.prod_cons]
 have h0:∀ σ:P6,(0:Fin 6 → ℤ)∘σ=0:=fun _=>rfl
 simp_rw [h0,_gx,one_mul]
lemma _fm (F:MUBFamily) (L:List (Fin 6 × (Fin 6 → ℤ))) (ρ:P6) :
 _j F (L.map fun p=>(p.1,p.2∘ρ))=_j F L:=by
 simp only [_j]
 congr 2
 refine sum_congr rfl fun π _=>?_
 refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ=>?_
 simp only [List.map_map]
 rfl
lemma _gw (F:MUBFamily) (L:List (Fin 6 × (Fin 6 → ℤ))) :
 _j F (L.map fun p=>(p.1,-p.2))=_j F L:=by
 simp only [_j]
 congr 1
 have hstar :
  (∑π:P7,∑σ:P6,
   ((L.map fun p=>(p.1,-p.2)).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod) =
  star (∑π:P7,∑σ:P6,
   (L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod):=by
  simp only [star_sum]
  refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>?_
  induction L with
  | nil=>simp
  | cons p rest ih=>
   simp only [map_cons,List.prod_cons,Complex.star_def,map_mul] at ih ⊢
   rw [←ih]
   congr 1
   have hne:π 0 ≠ π p.1.succ:=π.injective.ne (Fin.succ_ne_zero p.1).symm
   simpa [Complex.star_def] using _bN F hne p.2 σ
 rw [hstar,Complex.star_def,Complex.conj_re]
def _gu (φ:P6):P7 where
 toFun:=Fin.cases 0 (fun i=>(φ i).succ)
 invFun:=Fin.cases 0 (fun i=>(φ.symm i).succ)
 left_inv:=fun i=>Fin.cases (by simp) (fun j=>by simp) i
 right_inv:=fun i=>Fin.cases (by simp) (fun j=>by simp) i
lemma _ag (F:MUBFamily) (L:List (Fin 6 × (Fin 6 → ℤ))) (φ:P6) :
 _j F (L.map fun p=>(φ p.1,p.2))=_j F L:=by
 simp only [_j]
 congr 2
 refine Fintype.sum_equiv (Equiv.mulRight (_gu φ)) _ _ fun π=>?_
 refine sum_congr rfl fun σ _=>?_
 simp only [List.map_map]
 rfl
lemma _aY (F:MUBFamily) (s:Fin 6) (v:Fin 6 → ℤ)
 (L:List (Fin 6 × (Fin 6 → ℤ)))
 (hbal:∑j,v j=0) (hord:_bf v=1) :
 _j F ((s,v) :: L)=0:=by
 rcases _dT hbal hord with ⟨a,b,hab,rfl⟩
 simp only [_j,map_cons,List.prod_cons]
 have h0:∀ π:P7,∀ σ:P6,
  _c F (π 0) (π s.succ) ((_l a - _l b)∘σ)=0:=by
  intro π σ
  have hcomp:(_l a - _l b)∘σ=_l (σ.symm a) - _l (σ.symm b):=by
   ext j;simp [_l,Equiv.apply_eq_iff_eq_symm_apply]
  rw [hcomp]
  exact _fT F (π.injective.ne (Fin.succ_ne_zero s).symm) (σ.symm.injective.ne hab)
 simp [h0]
lemma _W (F:MUBFamily) (s0:Fin 6) (v0:Fin 6 → ℤ)
 (L:List (Fin 6 × (Fin 6 → ℤ))) (T:Finset (Fin 6))
 (hs0:s0 ∉ T) (hL:∀ p∈L,p.1∈T)
 (hbal:∑j,v0 j=0) (hord:_bf v0=2) :
 ((6 - T.card:ℕ):ℝ)*_j F ((s0,v0) :: L) +
  ∑u∈T,_j F ((u,v0) :: L)=0:=by
 have hsum_u:∀ π:P7,∀ σ:P6,
  ∑u:Fin 6,_c F (π 0) (π u.succ) (v0∘σ)=0:=by
  intro π σ
  have hbal':∑j:Fin 6,(v0∘σ) j=0:=by
   simpa using (Fintype.sum_equiv σ (fun j=>v0 (σ j)) v0 (fun _=>rfl)).trans hbal
  have hord':_bf (v0∘σ)=2:=by
   dsimp only [_bf]
   exact (Fintype.sum_equiv σ (fun j=>max (v0 (σ j)) 0) (fun j=>max (v0 j) 0) (fun _=>rfl)).trans hord
  have h2d:=_fA F (π 0) hbal' hord'
  rw [←h2d]
  refine Finset.sum_bij (fun u _=>π u.succ) ?_ ?_ ?_ ?_
  · intro u _;exact Finset.mem_erase.mpr ⟨π.injective.ne (Fin.succ_ne_zero u),mem_univ _⟩
  · intro u₁ _ u₂ _ h;exact Fin.succ_injective _ (π.injective h)
  · intro b hb
    have hbne:b ≠ π 0:=(Finset.mem_erase.mp hb).1
    have h0:π.symm b ≠ 0:=fun h=>hbne (by rw [←h,Equiv.apply_symm_apply])
    refine ⟨(π.symm b).pred h0,mem_univ _,?_⟩
    simp
  · intro u _;rfl
 have htot :
  ∑u:Fin 6,∑π:P7,∑σ:P6,
   (((u,v0) :: L).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod=0:=by
  have h0:∑π:P7,∑σ:P6,
   (∑u:Fin 6,_c F (π 0) (π u.succ) (v0∘σ)) *
   (L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod=0:=by
   refine sum_eq_zero fun π _=>sum_eq_zero fun σ _=>?_
   rw [hsum_u π σ,zero_mul]
  rw [←h0]
  simp only [map_cons,List.prod_cons,sum_mul]
  trans (∑π:P7,∑u:Fin 6,∑σ:P6,
   _c F (π 0) (π u.succ) (v0∘σ)*(L.map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod)
  · exact sum_comm
  · refine sum_congr rfl fun π _=>sum_comm
 have hout:∀ u,u ∉ T →
  (∑π:P7,∑σ:P6,
   (((u,v0) :: L).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod) =
  (∑π:P7,∑σ:P6,
   (((s0,v0) :: L).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod):=by
  intro u hu
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap s0.succ u.succ)) _ _ fun π=>?_
  refine sum_congr rfl fun σ _=>?_
  simp only [map_cons,List.prod_cons,Equiv.coe_mulRight,Equiv.Perm.mul_apply]
  have h0:(Equiv.swap s0.succ u.succ) 0=0:=
   Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero s0).symm (Fin.succ_ne_zero u).symm
  rw [h0,Equiv.swap_apply_left]
  congr 2
  refine List.map_congr_left fun p hp=>?_
  have hpT:p.1∈T:=hL p hp
  have hp1:p.1.succ ≠ s0.succ:=fun h=>hs0 (Fin.succ_injective _ h ▸ hpT)
  have hp2:p.1.succ ≠ u.succ:=fun h=>hu (Fin.succ_injective _ h ▸ hpT)
  rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2]
 have hsplit:=Finset.sum_add_sum_compl T
  (fun u=>∑π:P7,∑σ:P6,
   (((u,v0) :: L).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod)
 rw [htot] at hsplit
 have hcompl_card:Tᶜ.card=6 - T.card:=by
  rw [Finset.card_compl,Fintype.card_fin]
 have hcompl_sum :
  ∑u∈Tᶜ,∑π:P7,∑σ:P6,
   (((u,v0) :: L).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod =
  ((6 - T.card:ℕ):ℂ) *
   ∑π:P7,∑σ:P6,
    (((s0,v0) :: L).map fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod:=by
  rw [sum_congr rfl (fun u hu=>hout u (Finset.mem_compl.mp hu)),
   Finset.sum_const,hcompl_card,nsmul_eq_mul]
 rw [hcompl_sum] at hsplit
 have hre:=congrArg Complex.re hsplit
 simp only [Complex.add_re,Complex.zero_re,Complex.re_sum,Complex.mul_re,
  Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hre
 have hfac:=congrArg (fun x:ℝ=>((1:ℝ)/(5040*720))*x) hre
 rw [mul_zero,mul_add,mul_sum] at hfac
 simp only [_j,Complex.re_sum]
 linarith [hfac]
lemma _ej (F:MUBFamily) (sf:Fin 6) (i:Fin 6) (a b c:Fin 6 → ℤ) :
 ∑j:Fin 6,_j F [(0,a+_l i - _l j),(0,b+_l j - _l i),(sf,c)] -
  _j F [(0,a+b),(sf,c)]=0:=by
 have hsum:∀ π:P7,∀ σ:P6,
  ∑j:Fin 6,
   _c F (π 0) (π (0:Fin 6).succ) ((a+_l i - _l j)∘σ) *
   _c F (π 0) (π (0:Fin 6).succ) ((b+_l j - _l i)∘σ) *
   _c F (π 0) (π sf.succ) (c∘σ) =
  _c F (π 0) (π (0:Fin 6).succ) ((a+b)∘σ) *
   _c F (π 0) (π sf.succ) (c∘σ):=by
  intro π σ
  rw [←sum_mul]
  congr 1
  have hcomp:∀ (u:Fin 6 → ℤ) (x y:Fin 6),
   (u+_l x - _l y)∘σ=u∘σ+_l (σ.symm x) - _l (σ.symm y):=by
   intro u x y;ext m;simp [_l,Equiv.apply_eq_iff_eq_symm_apply]
  simp_rw [hcomp]
  have heq:=Fintype.sum_equiv σ.symm
   (fun j=>_c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l (σ.symm i) - _l (σ.symm j)) *
    _c F (π 0) (π (0:Fin 6).succ) (b∘σ+_l (σ.symm j) - _l (σ.symm i)))
   (fun j'=>_c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l (σ.symm i) - _l j') *
    _c F (π 0) (π (0:Fin 6).succ) (b∘σ+_l j' - _l (σ.symm i)))
   (fun _=>rfl)
  rw [heq]
  exact _fB F (π.injective.ne (Fin.succ_ne_zero 0).symm) (a∘σ) (b∘σ) (σ.symm i)
 have htot :
  ∑j:Fin 6,∑π:P7,∑σ:P6,
   ([(0,a+_l i - _l j),(0,b+_l j - _l i),(sf,c)].map
    fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod =
  ∑π:P7,∑σ:P6,
   ([(0,a+b),(sf,c)].map
    fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod:=by
  simp only [map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,←mul_assoc]
  trans (∑π:P7,∑j:Fin 6,∑σ:P6,
   _c F (π 0) (π (0:Fin 6).succ) ((a+_l i - _l j)∘σ) *
   _c F (π 0) (π (0:Fin 6).succ) ((b+_l j - _l i)∘σ) *
   _c F (π 0) (π sf.succ) (c∘σ))
  · exact sum_comm
  · refine sum_congr rfl fun π _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun σ _=>hsum π σ
 have hre:=congrArg Complex.re htot
 simp only [Complex.re_sum] at hre
 simp only [_j,←mul_sum]
 have hre2 :
  ∑j:Fin 6,(∑π:P7,∑σ:P6,
   ([(0,a+_l i - _l j),(0,b+_l j - _l i),(sf,c)].map
    fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod).re =
  (∑π:P7,∑σ:P6,
   ([(0,a+b),(sf,c)].map
    fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod).re:=by
  simpa [Complex.re_sum] using hre
 rw [hre2,sub_self]
lemma _fx (F:MUBFamily) (sid:Fin 6) (a b c:Fin 6 → ℤ) :
 ∑i:Fin 6,∑j:Fin 6,
  (if i=j then (0:ℝ)
   else _j F [(0,a+_l i - _l j),(1,b+_l j - _l i),(sid,c)])=0:=by
 have hsum:∀ π:P7,∀ σ:P6,
  ∑i:Fin 6,∑j:Fin 6,
   (if i=j then (0:ℂ)
    else _c F (π 0) (π (0:Fin 6).succ) ((a+_l i - _l j)∘σ) *
     _c F (π 0) (π (1:Fin 6).succ) ((b+_l j - _l i)∘σ) *
     _c F (π 0) (π sid.succ) (c∘σ))=0:=by
  intro π σ
  have hcomp:∀ (u:Fin 6 → ℤ) (x y:Fin 6),
   (u+_l x - _l y)∘σ=u∘σ+_l (σ.symm x) - _l (σ.symm y):=by
   intro u x y;ext m;simp [_l,Equiv.apply_eq_iff_eq_symm_apply]
  have hfactor:∀ i j:Fin 6,
   (if i=j then (0:ℂ)
    else _c F (π 0) (π (0:Fin 6).succ) ((a+_l i - _l j)∘σ) *
     _c F (π 0) (π (1:Fin 6).succ) ((b+_l j - _l i)∘σ) *
     _c F (π 0) (π sid.succ) (c∘σ)) =
   (if σ.symm i=σ.symm j then (0:ℂ)
    else _c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l (σ.symm i) - _l (σ.symm j)) *
     _c F (π 0) (π (1:Fin 6).succ) (b∘σ+_l (σ.symm j) - _l (σ.symm i))) *
   _c F (π 0) (π sid.succ) (c∘σ):=by
   intro i j
   by_cases hij:i=j
   · subst hij;simp
   · have hij':σ.symm i ≠ σ.symm j:=σ.symm.injective.ne hij
     simp [hij,hij',hcomp]
  simp_rw [hfactor,←sum_mul]
  have hre1:∑i:Fin 6,∑j:Fin 6,
   (if σ.symm i=σ.symm j then (0:ℂ)
    else _c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l (σ.symm i) - _l (σ.symm j)) *
     _c F (π 0) (π (1:Fin 6).succ) (b∘σ+_l (σ.symm j) - _l (σ.symm i)))=0:=by
   have heq1:=Fintype.sum_equiv σ.symm
    (fun i=>∑j:Fin 6,
     if σ.symm i=σ.symm j then (0:ℂ)
     else _c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l (σ.symm i) - _l (σ.symm j)) *
      _c F (π 0) (π (1:Fin 6).succ) (b∘σ+_l (σ.symm j) - _l (σ.symm i)))
    (fun i'=>∑j:Fin 6,
     if i'=σ.symm j then (0:ℂ)
     else _c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l i' - _l (σ.symm j)) *
      _c F (π 0) (π (1:Fin 6).succ) (b∘σ+_l (σ.symm j) - _l i'))
    (fun _=>rfl)
   rw [heq1]
   have hre2:∀ i':Fin 6,∑j:Fin 6,
    (if i'=σ.symm j then (0:ℂ)
     else _c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l i' - _l (σ.symm j)) *
      _c F (π 0) (π (1:Fin 6).succ) (b∘σ+_l (σ.symm j) - _l i')) =
    ∑j':Fin 6,
     if i'=j' then (0:ℂ)
     else _c F (π 0) (π (0:Fin 6).succ) (a∘σ+_l i' - _l j') *
      _c F (π 0) (π (1:Fin 6).succ) (b∘σ+_l j' - _l i'):=
    fun i'=>Fintype.sum_equiv σ.symm _ _ (fun _=>rfl)
   simp_rw [hre2]
   exact _fn F
    (π.injective.ne (Fin.succ_ne_zero 0).symm)
    (π.injective.ne (Fin.succ_ne_zero 1).symm)
    (π.injective.ne (by decide)) (a∘σ) (b∘σ)
  rw [hre1,zero_mul]
 let gterm (i j:Fin 6) (π:P7) (σ:P6):ℂ:=
  if i=j then 0
  else ([(0,a+_l i - _l j),(1,b+_l j - _l i),(sid,c)].map
   fun p=>_c F (π 0) (π p.1.succ) (p.2∘σ)).prod
 have htot:∑i:Fin 6,∑j:Fin 6,∑π:P7,∑σ:P6,
  gterm i j π σ=0:=by
  have h0:∑π:P7,∑σ:P6,
   ∑i:Fin 6,∑j:Fin 6,gterm i j π σ=0:=by
   refine sum_eq_zero fun π _=>sum_eq_zero fun σ _=>?_
   simpa [gterm,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_assoc] using hsum π σ
  rw [←h0]
  trans (∑i:Fin 6,∑π:P7,∑j:Fin 6,∑σ:P6,gterm i j π σ)
  · refine sum_congr rfl fun i _=>sum_comm
  · rw [sum_comm]
    refine sum_congr rfl fun π _=>?_
    trans (∑i:Fin 6,∑σ:P6,∑j:Fin 6,gterm i j π σ)
    · refine sum_congr rfl fun i _=>sum_comm
    · exact sum_comm
 have hre:=congrArg Complex.re htot
 simp only [Complex.re_sum,Complex.zero_re] at hre
 have hmul:∀ i j:Fin 6,
  (if i=j then (0:ℝ)
   else _j F [(0,a+_l i - _l j),(1,b+_l j - _l i),(sid,c)]) =
  ((1:ℝ)/(5040*720)) *
   (∑π:P7,∑σ:P6,(gterm i j π σ).re):=by
  intro i j
  by_cases hij:i=j
  · simp [hij,gterm]
  · simp [hij,gterm,_j,Complex.re_sum]
 simp_rw [hmul,←mul_sum,hre,mul_zero]
lemma _cj (f:Fin 6 → ℂ) :
 ∑τ:P6,f (τ 0)=120*∑k:Fin 6,f k:=by
 have hfib:∀ k:Fin 6,
  (Finset.univ.filter fun τ:P6=>τ 0=k).card=120:=by
  have hconst:∀ k:Fin 6,
   (Finset.univ.filter fun τ:P6=>τ 0=k).card =
   (Finset.univ.filter fun τ:P6=>τ 0=0).card:=by
   intro k
   refine Finset.card_bij (fun τ _=>Equiv.swap (0:Fin 6) k*τ) ?_ ?_ ?_
   · intro τ hτ
     simp only [Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply] at hτ ⊢
     rw [hτ,Equiv.swap_apply_right]
   · intro τ₁ _ τ₂ _ h;exact mul_left_cancel h
   · intro τ hτ
     refine ⟨Equiv.swap (0:Fin 6) k*τ,?_,by simp [←mul_assoc]⟩
     simp only [Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply] at hτ ⊢
     rw [hτ,Equiv.swap_apply_left]
  have hsum:∑k:Fin 6,(Finset.univ.filter fun τ:P6=>τ 0=k).card=720:=by
   rw [←Finset.card_eq_sum_card_fiberwise (f:=fun τ:P6=>τ 0)
    (fun _ _=>mem_univ _),Finset.card_univ,_bc]
  simp_rw [hconst] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  intro k;rw [hconst k];omega
 rw [←Finset.sum_fiberwise_of_maps_to (g:=fun τ:P6=>τ 0)
  (fun _ _=>mem_univ _),mul_sum]
 refine sum_congr rfl fun k _=>?_
 have hcongr:∑τ∈Finset.univ.filter (fun τ:P6=>τ 0=k),f (τ 0) =
  ∑_τ∈Finset.univ.filter (fun τ:P6=>τ 0=k),f k:=
  sum_congr rfl fun τ hτ=>by rw [(Finset.mem_filter.mp hτ).2]
 rw [hcongr,Finset.sum_const,hfib k,nsmul_eq_mul]
 norm_num
lemma _bE (f:Fin 6 → Fin 6 → ℂ) :
 ∑τ:P6,f (τ 0) (τ 1) =
  24*∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,f k₁ k₂:=by
 let S2:Finset (Fin 6 × Fin 6):=Finset.univ.filter fun p=>p.1 ≠ p.2
 have hS2_card:S2.card=30:=by
  have h:S2.card=∑k₁:Fin 6,(Finset.univ.erase k₁).card:=by
   rw [Finset.card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
   refine sum_congr rfl fun k₁ _=>?_
   rw [←sum_filter,Finset.card_eq_sum_ones]
   refine sum_congr (by ext k₂;simp [ne_comm]) (fun _ _=>rfl)
  rw [h];simp
 have hfib:∀ k₁ k₂:Fin 6,k₁ ≠ k₂ →
  (Finset.univ.filter fun τ:P6=>τ 0=k₁ ∧ τ 1=k₂).card=24:=by
  have hconst:∀ k₁ k₂:Fin 6,k₁ ≠ k₂ →
   (Finset.univ.filter fun τ:P6=>τ 0=k₁ ∧ τ 1=k₂).card =
   (Finset.univ.filter fun τ:P6=>τ 0=0 ∧ τ 1=1).card:=by
   intro k₁ k₂ h12
   let ρ₁:=Equiv.swap (0:Fin 6) k₁
   let ρ₂:=Equiv.swap (1:Fin 6) (ρ₁ k₂)
   let ρ:=ρ₂*ρ₁
   have hρ1:ρ k₁=0:=by
    dsimp only [ρ,ρ₂,ρ₁,Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right]
    have hne0:ρ₁ k₂ ≠ 0:=fun h=>h12 (ρ₁.injective (by simpa [ρ₁] using h)).symm
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm
   have hρ2:ρ k₂=1:=by
    dsimp only [ρ,ρ₂,Equiv.Perm.mul_apply];exact Equiv.swap_apply_right _ _
   refine Finset.card_bij (fun τ _=>ρ*τ) ?_ ?_ ?_
   · intro τ hτ
     simp only [Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply] at hτ ⊢
     rw [hτ.1,hτ.2,hρ1,hρ2];exact ⟨rfl,rfl⟩
   · intro τ₁ _ τ₂ _ h;exact mul_left_cancel h
   · intro τ hτ
     refine ⟨ρ⁻¹*τ,?_,by simp [←mul_assoc]⟩
     simp only [Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply] at hτ ⊢
     rw [hτ.1,hτ.2]
     exact ⟨ρ.injective (by simp [hρ1]),ρ.injective (by simp [hρ2])⟩
  have hsum:∑p∈S2,
   (Finset.univ.filter fun τ:P6=>(τ 0,τ 1)=p).card=720:=by
   rw [←Finset.card_eq_sum_card_fiberwise (f:=fun τ:P6=>(τ 0,τ 1))]
   · rw [Finset.card_univ,_bc]
   · intro τ _;exact Finset.mem_filter.mpr ⟨mem_univ _,τ.injective.ne (by decide)⟩
  have hcongr:∀ p∈S2,
   (Finset.univ.filter fun τ:P6=>(τ 0,τ 1)=p).card =
   (Finset.univ.filter fun τ:P6=>τ 0=0 ∧ τ 1=1).card:=by
   intro p hp
   convert hconst p.1 p.2 (Finset.mem_filter.mp hp).2 using 2
   ext τ;simp [Prod.ext_iff]
  rw [sum_congr rfl hcongr,Finset.sum_const,hS2_card,smul_eq_mul] at hsum
  intro k₁ k₂ h12;rw [hconst k₁ k₂ h12];omega
 rw [←Finset.sum_fiberwise_of_maps_to (t:=S2) (g:=fun τ:P6=>(τ 0,τ 1))
  (fun τ _=>Finset.mem_filter.mpr ⟨mem_univ _,τ.injective.ne (by decide)⟩)]
 have h1:∑p∈S2,∑τ∈Finset.univ.filter (fun τ:P6=>(τ 0,τ 1)=p),
  f (τ 0) (τ 1)=24*∑p∈S2,f p.1 p.2:=by
  rw [mul_sum]
  refine sum_congr rfl fun p hp=>?_
  have hne:p.1 ≠ p.2:=(Finset.mem_filter.mp hp).2
  have hcongr:∑τ∈Finset.univ.filter (fun τ:P6=>(τ 0,τ 1)=p),f (τ 0) (τ 1) =
   ∑_τ∈Finset.univ.filter (fun τ:P6=>τ 0=p.1 ∧ τ 1=p.2),f p.1 p.2:=by
   refine sum_congr (by ext τ;simp [Prod.ext_iff]) fun τ hτ=>?_
   rcases (Finset.mem_filter.mp hτ).2 with ⟨h1,h2⟩
   rw [h1,h2]
  rw [hcongr,Finset.sum_const,hfib p.1 p.2 hne,nsmul_eq_mul];norm_num
 rw [h1]
 congr 1
 rw [sum_filter,Fintype.sum_prod_type]
 refine sum_congr rfl fun k₁ _=>?_
 rw [←sum_filter]
 refine sum_congr (by ext k₂;simp [ne_comm]) (fun _ _=>rfl)
lemma _eI (f:Fin 6 → Fin 6 → Fin 6 → ℂ) :
 ∑τ:P6,f (τ 0) (τ 1) (τ 2) =
  6*∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,
   ∑k₃∈(Finset.univ.erase k₁).erase k₂,f k₁ k₂ k₃:=by
 let S3:Finset (Fin 6 × Fin 6 × Fin 6):=
  Finset.univ.filter fun p=>p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
 have hS3_sum:∀ g:Fin 6 → Fin 6 → Fin 6 → ℂ,
  ∑p∈S3,g p.1 p.2.1 p.2.2 =
  ∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,
   ∑k₃∈(Finset.univ.erase k₁).erase k₂,g k₁ k₂ k₃:=by
  intro g
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun k₁ _=>?_
  rw [Fintype.sum_prod_type,←Finset.add_sum_erase _ _ (mem_univ k₁)]
  have hdiag:∑k₃:Fin 6,(if k₁ ≠ k₁ ∧ k₁ ≠ k₃ ∧ k₁ ≠ k₃ then g k₁ k₁ k₃ else 0)=0:=by simp
  rw [hdiag,zero_add]
  refine sum_congr rfl fun k₂ hk₂=>?_
  have hk21:k₁ ≠ k₂:=(Finset.mem_erase.mp hk₂).1.symm
  rw [←sum_filter]
  refine sum_congr ?_ (fun _ _=>rfl)
  ext k₃;simp [hk21,ne_comm,and_comm]
 have hS3_card:S3.card=120:=by
  have hC:(S3.card:ℂ)=120:=by
   have h1:=hS3_sum (fun _ _ _=>(1:ℂ))
   simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h1
   rw [h1]
   have hinner:∀ k₁:Fin 6,∀ k₂∈Finset.univ.erase k₁,
    (((Finset.univ.erase k₁).erase k₂).card:ℂ)=4:=by
    intro k₁ k₂ hk₂
    rw [Finset.card_erase_of_mem hk₂,Finset.card_erase_of_mem (mem_univ k₁),
     Finset.card_univ,Fintype.card_fin]
    norm_num
   trans (∑k₁:Fin 6,∑_k₂∈Finset.univ.erase k₁,(4:ℂ))
   · refine sum_congr rfl fun k₁ _=>sum_congr rfl fun k₂ hk₂=>hinner k₁ k₂ hk₂
   · simp;norm_num
  exact_mod_cast hC
 have hfib:∀ k₁ k₂ k₃:Fin 6,k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
  (Finset.univ.filter fun τ:P6=>τ 0=k₁ ∧ τ 1=k₂ ∧ τ 2=k₃).card=6:=by
  have hconst:∀ k₁ k₂ k₃:Fin 6,k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
   (Finset.univ.filter fun τ:P6=>τ 0=k₁ ∧ τ 1=k₂ ∧ τ 2=k₃).card =
   (Finset.univ.filter fun τ:P6=>τ 0=0 ∧ τ 1=1 ∧ τ 2=2).card:=by
   intro k₁ k₂ k₃ h12 h13 h23
   let ρ₁:=Equiv.swap (0:Fin 6) k₁
   let ρ₂:=Equiv.swap (1:Fin 6) (ρ₁ k₂)
   let ρ₁₂:=ρ₂*ρ₁
   have h12_1:ρ₁₂ k₁=0:=by
    dsimp only [ρ₁₂,ρ₂,ρ₁,Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right]
    have hne:ρ₁ k₂ ≠ 0:=fun h=>h12 (ρ₁.injective (by simpa [ρ₁] using h)).symm
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm
   have h12_2:ρ₁₂ k₂=1:=by
    dsimp only [ρ₁₂,ρ₂,Equiv.Perm.mul_apply];exact Equiv.swap_apply_right _ _
   let ρ₃:=Equiv.swap (2:Fin 6) (ρ₁₂ k₃)
   let ρ:=ρ₃*ρ₁₂
   have hne0:ρ₁₂ k₃ ≠ 0:=fun h=>h13 (ρ₁₂.injective (by rw [h12_1,h])).symm
   have hne1:ρ₁₂ k₃ ≠ 1:=fun h=>h23 (ρ₁₂.injective (by rw [h12_2,h])).symm
   have hρ1:ρ k₁=0:=by
    dsimp only [ρ,ρ₃,Equiv.Perm.mul_apply];rw [h12_1]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm
   have hρ2:ρ k₂=1:=by
    dsimp only [ρ,ρ₃,Equiv.Perm.mul_apply];rw [h12_2]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hne1.symm
   have hρ3:ρ k₃=2:=by
    dsimp only [ρ,ρ₃,Equiv.Perm.mul_apply];exact Equiv.swap_apply_right _ _
   refine Finset.card_bij (fun τ _=>ρ*τ) ?_ ?_ ?_
   · intro τ hτ
     simp only [Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply] at hτ ⊢
     rw [hτ.1,hτ.2.1,hτ.2.2,hρ1,hρ2,hρ3];exact ⟨rfl,rfl,rfl⟩
   · intro τ₁ _ τ₂ _ h;exact mul_left_cancel h
   · intro τ hτ
     refine ⟨ρ⁻¹*τ,?_,by simp [←mul_assoc]⟩
     simp only [Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply] at hτ ⊢
     rw [hτ.1,hτ.2.1,hτ.2.2]
     exact ⟨ρ.injective (by simp [hρ1]),ρ.injective (by simp [hρ2]),ρ.injective (by simp [hρ3])⟩
  have hsum:∑p∈S3,
   (Finset.univ.filter fun τ:P6=>(τ 0,τ 1,τ 2)=p).card=720:=by
   rw [←Finset.card_eq_sum_card_fiberwise (f:=fun τ:P6=>(τ 0,τ 1,τ 2))]
   · rw [Finset.card_univ,_bc]
   · intro τ _
     exact Finset.mem_filter.mpr ⟨mem_univ _,
      τ.injective.ne (by decide),τ.injective.ne (by decide),τ.injective.ne (by decide)⟩
  have hcongr:∀ p∈S3,
   (Finset.univ.filter fun τ:P6=>(τ 0,τ 1,τ 2)=p).card =
   (Finset.univ.filter fun τ:P6=>τ 0=0 ∧ τ 1=1 ∧ τ 2=2).card:=by
   intro p hp
   rcases (Finset.mem_filter.mp hp).2 with ⟨h12,h13,h23⟩
   convert hconst p.1 p.2.1 p.2.2 h12 h13 h23 using 2
   ext τ;simp [Prod.ext_iff]
  rw [sum_congr rfl hcongr,Finset.sum_const,hS3_card,smul_eq_mul] at hsum
  intro k₁ k₂ k₃ h12 h13 h23;rw [hconst k₁ k₂ k₃ h12 h13 h23];omega
 rw [←Finset.sum_fiberwise_of_maps_to (t:=S3) (g:=fun τ:P6=>(τ 0,τ 1,τ 2))
  (fun τ _=>Finset.mem_filter.mpr ⟨mem_univ _,
   τ.injective.ne (by decide),τ.injective.ne (by decide),τ.injective.ne (by decide)⟩)]
 have h1:∑p∈S3,∑τ∈Finset.univ.filter (fun τ:P6=>(τ 0,τ 1,τ 2)=p),
  f (τ 0) (τ 1) (τ 2)=6*∑p∈S3,f p.1 p.2.1 p.2.2:=by
  rw [mul_sum]
  refine sum_congr rfl fun p hp=>?_
  rcases (Finset.mem_filter.mp hp).2 with ⟨h12,h13,h23⟩
  have hcongr:∑τ∈Finset.univ.filter (fun τ:P6=>(τ 0,τ 1,τ 2)=p),
   f (τ 0) (τ 1) (τ 2) =
   ∑_τ∈Finset.univ.filter (fun τ:P6=>τ 0=p.1 ∧ τ 1=p.2.1 ∧ τ 2=p.2.2),
    f p.1 p.2.1 p.2.2:=by
   refine sum_congr (by ext τ;simp [Prod.ext_iff]) fun τ hτ=>?_
   rcases (Finset.mem_filter.mp hτ).2 with ⟨h1,h2,h3⟩
   rw [h1,h2,h3]
  rw [hcongr,Finset.sum_const,hfib p.1 p.2.1 p.2.2 h12 h13 h23,nsmul_eq_mul];norm_num
 rw [h1,hS3_sum f]
def _cC (a:Fin 6 → ℤ):Fin 6 → Fin 6 → ℤ:=
 fun i j=>if i=0 then a j else 0
def _bF (a b:Fin 6 → ℤ):Fin 6 → Fin 6 → ℤ:=
 fun i j=>if i=0 then a j else if i=1 then b j else 0
def _eS (a b c:Fin 6 → ℤ):Fin 6 → Fin 6 → ℤ:=
 fun i j=>if i=0 then a j else if i=1 then b j else if i=2 then c j else 0
lemma _eV (F:MUBFamily) (π:P7) (σ τ:P6)
 (u:Fin 6 → ℤ) :
 (∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_cC u j i)) =
  ∏ i:Fin 6,_o F (π 0) (π 1) (σ i) (τ 0)^(u i):=by
 refine Finset.prod_congr rfl fun i _=>?_
 rw [Finset.prod_eq_single 0]
 · simp [_cC]
 · intro j _ hj;simp [_cC,hj]
 · intro h;exact False.elim (h (mem_univ 0))
lemma _fL (F:MUBFamily) (π:P7) (σ τ:P6)
 (u v:Fin 6 → ℤ) :
 (∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF u v j i)) =
  (∏ i:Fin 6,_o F (π 0) (π 1) (σ i) (τ 0)^(u i)) *
  (∏ i:Fin 6,_o F (π 0) (π 1) (σ i) (τ 1)^(v i)):=by
 rw [←Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _=>?_
 rw [←Finset.mul_prod_erase Finset.univ _ (mem_univ (0:Fin 6)),
  ←Finset.mul_prod_erase (Finset.univ.erase 0) _ (Finset.mem_erase.mpr ⟨by decide,mem_univ 1⟩)]
 have hrest:∏ j∈(Finset.univ.erase (0:Fin 6)).erase 1,
  _o F (π 0) (π 1) (σ i) (τ j)^(_bF u v j i)=1:=by
  refine Finset.prod_eq_one fun j hj=>?_
  have h1:j ≠ 1:=(Finset.mem_erase.mp hj).1
  have h0:j ≠ 0:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
  simp [_bF,h0,h1]
 rw [hrest,mul_one];simp [_bF]
lemma _gv (F:MUBFamily) (π:P7) (σ τ:P6)
 (u v w:Fin 6 → ℤ) :
 (∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_eS u v w j i)) =
  (∏ i:Fin 6,_o F (π 0) (π 1) (σ i) (τ 0)^(u i)) *
  (∏ i:Fin 6,_o F (π 0) (π 1) (σ i) (τ 1)^(v i)) *
  (∏ i:Fin 6,_o F (π 0) (π 1) (σ i) (τ 2)^(w i)):=by
 rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _=>?_
 rw [←Finset.mul_prod_erase Finset.univ _ (mem_univ (0:Fin 6)),
  ←Finset.mul_prod_erase (Finset.univ.erase 0) _ (Finset.mem_erase.mpr ⟨by decide,mem_univ 1⟩),
  ←Finset.mul_prod_erase ((Finset.univ.erase 0).erase 1) _
   (Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,mem_univ 2⟩⟩)]
 have hrest:∏ j∈((Finset.univ.erase (0:Fin 6)).erase 1).erase 2,
  _o F (π 0) (π 1) (σ i) (τ j)^(_eS u v w j i)=1:=by
  refine Finset.prod_eq_one fun j hj=>?_
  have h2:j ≠ 2:=(Finset.mem_erase.mp hj).1
  have h1:j ≠ 1:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
  have h0:j ≠ 0:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1
  simp [_eS,h0,h1,h2]
 rw [hrest,mul_one];simp [_eS];ring
lemma _ar (r:ℝ) (z:ℂ):((r:ℂ)*z).re=r*z.re:=by
 simp [Complex.mul_re]
lemma _fl (F:MUBFamily) (a:Fin 6 → ℤ) :
 _j F [(0,a)]=_x F (_cC a):=by
 rw [←_O F (_cC a)]
 simp only [_j,_x,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
  show ((0:Fin 6).succ:Fin 7)=1 from rfl]
 have h1 :
  (∑π:P7,∑σ:P6,_c F (π 0) (π 1) (a∘σ)) =
  (((1:ℝ)/720:ℝ):ℂ)*∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_cC a j i):=by
  rw [mul_sum]
  refine sum_congr rfl fun π _=>?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (P6)) _ _ fun σ=>?_
  simp only [_c,Equiv.inv_apply]
  have hprod_k:∀ k:Fin 6,
   (∏ j:Fin 6,_o F (π 0) (π 1) j k^((a∘σ) j)) =
   ∏ i:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) k^(a i):=
   fun k=>Fintype.prod_equiv σ _ _ fun j=>by simp
  simp_rw [hprod_k,_eV]
  rw [_cj (fun k=>∏ i:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) k^(a i))]
  push_cast;ring
 have hre:=congrArg Complex.re h1
 rw [_ar] at hre
 rw [hre];ring
lemma _fk (F:MUBFamily) (a b:Fin 6 → ℤ) :
 6*_j F [(0,a),(0,b)]=_x F (_cC (a+b))+5*_x F (_bF a b):=by
 rw [←_O F (_cC (a+b)),←_O F (_bF a b)]
 have hinner:∀ π:P7,∀ σ:P6,
  (6:ℂ)*(_c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ)) =
  (((1:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_cC (a+b) j i)) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_bF a b j i)):=by
  intro π σ
  have h01:π 0 ≠ π 1:=π.injective.ne (by decide)
  let P (u:Fin 6 → ℤ) (k:Fin 6):ℂ:=∏ i:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) k^(u i)
  have hg:∀ u:Fin 6 → ℤ,_c F (π 0) (π 1) (u∘σ)=(1/6:ℂ)*∑k:Fin 6,P u k:=by
   intro u;simp only [_c,P]
   congr 1;refine sum_congr rfl fun k _=>Fintype.prod_equiv σ _ _ fun j=>by simp
  rw [hg a,hg b]
  have hPab:∀ k:Fin 6,P a k*P b k=P (a+b) k:=by
   intro k;dsimp only [P];rw [←Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _=>(zpow_add₀ (_bx F h01 (σ⁻¹ i) k) (a i) (b i)).symm
  simp_rw [_eV,_fL]
  change (6:ℂ)*((1/6:ℂ)*(∑k₁:Fin 6,P a k₁)*((1/6:ℂ)*∑k₂:Fin 6,P b k₂)) =
   (((1:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P (a+b) (τ 0)) +
   (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P a (τ 0)*P b (τ 1))
  rw [_cj (P (a+b)),_bE (fun k₁ k₂=>P a k₁*P b k₂)]
  have hsplit:(∑k₁:Fin 6,P a k₁)*(∑k₂:Fin 6,P b k₂) =
   (∑k:Fin 6,P (a+b) k)+∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P a k₁*P b k₂:=by
   rw [sum_mul]
   trans (∑k₁:Fin 6,(P (a+b) k₁+∑k₂∈Finset.univ.erase k₁,P a k₁*P b k₂))
   · refine sum_congr rfl fun k₁ _=>?_
     rw [mul_sum,←Finset.add_sum_erase _ _ (mem_univ k₁),hPab]
   · exact sum_add_distrib
  calc (6:ℂ)*((1/6:ℂ)*(∑k₁:Fin 6,P a k₁)*((1/6:ℂ)*∑k₂:Fin 6,P b k₂))
      = (1/6:ℂ)*((∑k₁:Fin 6,P a k₁)*(∑k₂:Fin 6,P b k₂)):=by ring
    _ = (1/6:ℂ)*((∑k:Fin 6,P (a+b) k) +
          ∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P a k₁*P b k₂):=by rw [hsplit]
    _ = _:=by push_cast;ring
 have hinv:∀ f:P6 → ℂ,
  ∑σ:P6,f σ⁻¹=∑σ:P6,f σ:=
  fun f=>Fintype.sum_equiv (Equiv.inv (P6)) _ _ fun _=>rfl
 have htot :
  ((6:ℝ):ℂ)*(∑π:P7,∑σ:P6,
   _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ)) =
  (((1:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_cC (a+b) j i)) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF a b j i)):=by
  let S1 (π:P7) (σ:P6):ℂ:=
   ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_cC (a+b) j i)
  let S2 (π:P7) (σ:P6):ℂ:=
   ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF a b j i)
  calc ((6:ℝ):ℂ)*(∑π:P7,∑σ:P6,
          _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ))
      = ∑π:P7,∑σ:P6,
          ((((1:ℝ)/720:ℝ):ℂ)*S1 π σ⁻¹+(((5:ℝ)/720:ℝ):ℂ)*S2 π σ⁻¹):=by
        rw [show ((6:ℝ):ℂ)=6 by norm_num,mul_sum]
        refine sum_congr rfl fun π _=>?_
        rw [mul_sum]
        refine sum_congr rfl fun σ _=>hinner π σ
    _ = (((1:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S1 π σ⁻¹) +
        (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S2 π σ⁻¹):=by
        simp only [sum_add_distrib,mul_sum]
    _ = (((1:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S1 π σ) +
        (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S2 π σ):=by
        have h1:(∑π:P7,∑σ:P6,S1 π σ⁻¹) =
            ∑π:P7,∑σ:P6,S1 π σ:=
          sum_congr rfl fun π _=>hinv (S1 π)
        have h2:(∑π:P7,∑σ:P6,S2 π σ⁻¹) =
            ∑π:P7,∑σ:P6,S2 π σ:=
          sum_congr rfl fun π _=>hinv (S2 π)
        rw [h1,h2]
 have hre:=congrArg Complex.re htot
 rw [Complex.add_re,_ar,_ar,_ar] at hre
 simp only [_j,_x,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
  show ((0:Fin 6).succ:Fin 7)=1 from rfl]
 set X:=(∑π:P7,∑σ:P6,
  _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ)).re
 set Y:=(∑π:P7,∑σ:P6,∑τ:P6,
  ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_cC (a+b) j i)).re
 set Z:=(∑π:P7,∑σ:P6,∑τ:P6,
  ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF a b j i)).re
 change 6*(((1:ℝ)/(5040*720))*X) =
  ((1:ℝ)/(5040*720*720))*Y+5*(((1:ℝ)/(5040*720*720))*Z)
 change (6:ℝ)*X=((1:ℝ)/720)*Y+((5:ℝ)/720)*Z at hre
 linarith
lemma _fj (F:MUBFamily) (a b c:Fin 6 → ℤ) :
 36*_j F [(0,a),(0,b),(0,c)] =
  _x F (_cC (a+b+c)) +
  5*_x F (_bF (a+b) c) +
  5*_x F (_bF (a+c) b) +
  5*_x F (_bF (b+c) a) +
  20*_x F (_eS a b c):=by
 rw [←_O F (_cC (a+b+c)),
  ←_O F (_bF (a+b) c),
  ←_O F (_bF (a+c) b),
  ←_O F (_bF (b+c) a),
  ←_O F (_eS a b c)]
 have hinner:∀ π:P7,∀ σ:P6,
  (36:ℂ)*(_c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ)*_c F (π 0) (π 1) (c∘σ)) =
  (((1:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_cC (a+b+c) j i)) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_bF (a+b) c j i)) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_bF (a+c) b j i)) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_bF (b+c) a j i)) +
  (((20:ℝ)/720:ℝ):ℂ)*(∑τ:P6,
   ∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) (τ j)^(_eS a b c j i)):=by
  intro π σ
  have h01:π 0 ≠ π 1:=π.injective.ne (by decide)
  let P (u:Fin 6 → ℤ) (k:Fin 6):ℂ:=∏ i:Fin 6,_o F (π 0) (π 1) (σ⁻¹ i) k^(u i)
  have hg:∀ u:Fin 6 → ℤ,_c F (π 0) (π 1) (u∘σ)=(1/6:ℂ)*∑k:Fin 6,P u k:=by
   intro u;simp only [_c,P]
   congr 1;refine sum_congr rfl fun k _=>Fintype.prod_equiv σ _ _ fun j=>by simp
  rw [hg a,hg b,hg c]
  have hPadd:∀ u v k,P u k*P v k=P (u+v) k:=by
   intro u v k;dsimp only [P];rw [←Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _=>(zpow_add₀ (_bx F h01 (σ⁻¹ i) k) (u i) (v i)).symm
  simp_rw [_eV,_fL,_gv]
  change (36:ℂ)*(((1/6:ℂ)*∑k₁:Fin 6,P a k₁)*((1/6:ℂ)*∑k₂:Fin 6,P b k₂) *
   ((1/6:ℂ)*∑k₃:Fin 6,P c k₃)) =
   (((1:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P (a+b+c) (τ 0)) +
   (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P (a+b) (τ 0)*P c (τ 1)) +
   (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P (a+c) (τ 0)*P b (τ 1)) +
   (((5:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P (b+c) (τ 0)*P a (τ 1)) +
   (((20:ℝ)/720:ℝ):ℂ)*(∑τ:P6,P a (τ 0)*P b (τ 1)*P c (τ 2))
  rw [_cj (P (a+b+c)),
   _bE (fun k₁ k₂=>P (a+b) k₁*P c k₂),
   _bE (fun k₁ k₂=>P (a+c) k₁*P b k₂),
   _bE (fun k₁ k₂=>P (b+c) k₁*P a k₂),
   _eI (fun k₁ k₂ k₃=>P a k₁*P b k₂*P c k₃)]
  have hsplit :
   (∑k₁:Fin 6,P a k₁)*(∑k₂:Fin 6,P b k₂)*(∑k₃:Fin 6,P c k₃) =
   (∑k:Fin 6,P (a+b+c) k) +
   (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P (a+b) k₁*P c k₂) +
   (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P (a+c) k₁*P b k₂) +
   (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P (b+c) k₁*P a k₂) +
   (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,
    ∑k₃∈(Finset.univ.erase k₁).erase k₂,P a k₁*P b k₂*P c k₃):=by
   have hswap:∀ f:Fin 6 → Fin 6 → ℂ,
    (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,f k₁ k₂) =
    (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,f k₂ k₁):=by
    intro f
    trans (∑k₁:Fin 6,∑k₂:Fin 6,if k₂ ≠ k₁ then f k₁ k₂ else 0)
    · refine sum_congr rfl fun k₁ _=>?_
      rw [←sum_filter];refine sum_congr (by ext k₂;simp) (fun _ _=>rfl)
    · rw [sum_comm]
      refine sum_congr rfl fun k₂ _=>?_
      rw [←sum_filter];refine sum_congr (by ext k₁;simp [ne_comm]) (fun _ _=>rfl)
   calc (∑k₁:Fin 6,P a k₁)*(∑k₂:Fin 6,P b k₂)*(∑k₃:Fin 6,P c k₃)
       = ∑k₁:Fin 6,∑k₂:Fin 6,∑k₃:Fin 6,P a k₁*P b k₂*P c k₃:=by
           rw [sum_mul,sum_mul]
           refine sum_congr rfl fun k₁ _=>?_
           conv_lhs=>arg 1;rw [mul_sum]
           rw [sum_mul]
           refine sum_congr rfl fun k₂ _=>mul_sum _ _ _
     _ = ∑k₁:Fin 6,
           ((P (a+b+c) k₁+∑k₃∈Finset.univ.erase k₁,P (a+b) k₁*P c k₃) +
            ∑k₂∈Finset.univ.erase k₁,
              (P (a+c) k₁*P b k₂+P (b+c) k₂*P a k₁ +
               ∑k₃∈(Finset.univ.erase k₁).erase k₂,P a k₁*P b k₂*P c k₃)):=by
           refine sum_congr rfl fun k₁ _=>?_
           rw [←Finset.add_sum_erase _ _ (mem_univ k₁)]
           congr 1
           · rw [←Finset.add_sum_erase _ _ (mem_univ k₁)]
             simp_rw [hPadd]
           · refine sum_congr rfl fun k₂ hk₂=>?_
             have hk21:k₂ ≠ k₁:=(Finset.mem_erase.mp hk₂).1
             rw [←Finset.add_sum_erase _ _ (mem_univ k₁),
                 ←Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk21,mem_univ k₂⟩)]
             have h1:P a k₁*P b k₂*P c k₁=P (a+c) k₁*P b k₂:=by
               rw [←hPadd];ring
             have h2:P a k₁*P b k₂*P c k₂=P (b+c) k₂*P a k₁:=by
               rw [←hPadd];ring
             rw [h1,h2];ring
     _ = (∑k₁:Fin 6,P (a+b+c) k₁) +
         (∑k₁:Fin 6,∑k₃∈Finset.univ.erase k₁,P (a+b) k₁*P c k₃) +
         (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P (a+c) k₁*P b k₂) +
         (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,P (b+c) k₂*P a k₁) +
         (∑k₁:Fin 6,∑k₂∈Finset.univ.erase k₁,
           ∑k₃∈(Finset.univ.erase k₁).erase k₂,P a k₁*P b k₂*P c k₃):=by
           simp only [sum_add_distrib]
           ring
     _ = _:=by rw [hswap (fun k₁ k₂=>P (b+c) k₂*P a k₁)]
  calc (36:ℂ)*(((1/6:ℂ)*∑k₁:Fin 6,P a k₁)*((1/6:ℂ)*∑k₂:Fin 6,P b k₂) *
          ((1/6:ℂ)*∑k₃:Fin 6,P c k₃))
      = (1/6:ℂ)*((∑k₁:Fin 6,P a k₁)*(∑k₂:Fin 6,P b k₂)*(∑k₃:Fin 6,P c k₃)):=by ring
    _ = (1/6:ℂ)*_:=by rw [hsplit]
    _ = _:=by push_cast;ring
 have hinv:∀ f:P6 → ℂ,
  ∑σ:P6,f σ⁻¹=∑σ:P6,f σ:=
  fun f=>Fintype.sum_equiv (Equiv.inv (P6)) _ _ fun _=>rfl
 let S1 (π:P7) (σ:P6):ℂ:=
  ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_cC (a+b+c) j i)
 let S2 (π:P7) (σ:P6):ℂ:=
  ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF (a+b) c j i)
 let S3 (π:P7) (σ:P6):ℂ:=
  ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF (a+c) b j i)
 let S4 (π:P7) (σ:P6):ℂ:=
  ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_bF (b+c) a j i)
 let S5 (π:P7) (σ:P6):ℂ:=
  ∑τ:P6,∏ i:Fin 6,∏ j:Fin 6,_o F (π 0) (π 1) (σ i) (τ j)^(_eS a b c j i)
 have htot :
  ((36:ℝ):ℂ)*(∑π:P7,∑σ:P6,
   _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ)*_c F (π 0) (π 1) (c∘σ)) =
  (((1:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S1 π σ) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S2 π σ) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S3 π σ) +
  (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S4 π σ) +
  (((20:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S5 π σ):=by
  calc ((36:ℝ):ℂ)*(∑π:P7,∑σ:P6,
          _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) (b∘σ)*_c F (π 0) (π 1) (c∘σ))
      = ∑π:P7,∑σ:P6,
          ((((1:ℝ)/720:ℝ):ℂ)*S1 π σ⁻¹+(((5:ℝ)/720:ℝ):ℂ)*S2 π σ⁻¹ +
           (((5:ℝ)/720:ℝ):ℂ)*S3 π σ⁻¹+(((5:ℝ)/720:ℝ):ℂ)*S4 π σ⁻¹ +
           (((20:ℝ)/720:ℝ):ℂ)*S5 π σ⁻¹):=by
        rw [mul_sum]
        refine sum_congr rfl fun π _=>?_
        rw [mul_sum]
        refine sum_congr rfl fun σ _=>by simpa [S1,S2,S3,S4,S5] using hinner π σ
    _ = (((1:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S1 π σ⁻¹) +
        (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S2 π σ⁻¹) +
        (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S3 π σ⁻¹) +
        (((5:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S4 π σ⁻¹) +
        (((20:ℝ)/720:ℝ):ℂ)*(∑π:P7,∑σ:P6,S5 π σ⁻¹):=by
        simp only [sum_add_distrib,mul_sum]
    _ = _:=by
        have hS:∀ (G:P7 → P6 → ℂ),
            (∑π:P7,∑σ:P6,G π σ⁻¹) =
            (∑π:P7,∑σ:P6,G π σ):=
          fun G=>sum_congr rfl fun π _=>hinv (G π)
        rw [hS S1,hS S2,hS S3,hS S4,hS S5]
 have hre:=congrArg Complex.re htot
 simp only [Complex.add_re,_ar] at hre
 simp only [_j,_x,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
  ←mul_assoc,show ((0:Fin 6).succ:Fin 7)=1 from rfl]
 have hfac:=congrArg (fun x:ℝ=>((1:ℝ)/(5040*720))*x) hre
 linarith
noncomputable def _em (F:MUBFamily) (π:P7) (σ:P6)
 (k:Fin 6) (v:Fin 6 → ℤ):ℂ:=
 ∏ j:Fin 6,_o F (π 0) (π 1) j k^(-(v (σ j)))
noncomputable def FT (F:MUBFamily) (t:Fin 2) (v:Fin 6 → ℤ)
 (π:P7) (σ:P6) (k:Fin 6):ℂ:=
 if t=0 then
  _c F (π 0) (π 1) (v∘σ)*_em F π σ k v
 else
  ((1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),_c F (π 0) (π s.succ) (v∘σ)) *
   _em F π σ k v
noncomputable def _an (F:MUBFamily) (t₁ t₂:Fin 2) (a b:Fin 6 → ℤ):ℝ:=
 5*((1:ℝ)/(5040*720*6)) *
  (∑π:P7,∑σ:P6,∑k:Fin 6,
   FT F t₁ a π σ k*star (FT F t₂ b π σ k)).re
lemma _ed (F:MUBFamily) (t₁ t₂:Fin 2) (a b:Fin 6 → ℤ) (g:P6) :
 _an F t₁ t₂ (a∘g) (b∘g)=_an F t₁ t₂ a b:=by
 simp only [_an]
 refine congrArg (fun z:ℂ=>5*((1:ℝ)/(5040*720*6))*z.re) ?_
 refine sum_congr rfl fun π _=>?_
 refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ=>?_
 refine sum_congr rfl fun k _=>?_
 have hFT:∀ (t:Fin 2) (v:Fin 6 → ℤ),
  FT F t (v∘g) π σ k=FT F t v π (Equiv.mulLeft g σ) k:=by
  intro t v
  have hcomp:(v∘g)∘⇑σ=v∘⇑(Equiv.mulLeft g σ):=by
   ext j;simp [Equiv.coe_mulLeft,Equiv.Perm.mul_apply]
  have hz:_em F π σ k (v∘g)=_em F π (Equiv.mulLeft g σ) k v:=by
   simp only [_em,Function.comp_apply,Equiv.coe_mulLeft,Equiv.Perm.mul_apply]
  dsimp only [FT]
  rw [hcomp,hz]
 rw [hFT t₁ a,hFT t₂ b]
lemma _gk (F:MUBFamily) (t₁ t₂:Fin 2) (a b:Fin 6 → ℤ) :
 _an F t₂ t₁ b a=_an F t₁ t₂ a b:=by
 simp only [_an]
 congr 1
 have hstar :
  (∑π:P7,∑σ:P6,∑k:Fin 6,
   FT F t₂ b π σ k*star (FT F t₁ a π σ k)) =
  star (∑π:P7,∑σ:P6,∑k:Fin 6,
   FT F t₁ a π σ k*star (FT F t₂ b π σ k)):=by
  simp only [star_sum,Complex.star_def,map_mul,starRingEnd_self_apply]
  refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>
   sum_congr rfl fun k _=>mul_comm _ _
 rw [hstar,Complex.star_def,Complex.conj_re]
lemma _fp (F:MUBFamily) (t₁ t₂:Fin 2) (a b:Fin 6 → ℤ) :
 _an F t₁ t₂ a b =
  if t₁=0 ∧ t₂=0 then 5*_j F [(0,a),(0,-b),(0,-(a+(-b)))]
  else if t₁=0 ∧ t₂=1 then 5*_j F [(0,a),(1,-b),(0,-(a+(-b)))]
  else if t₁=1 ∧ t₂=0 then 5*_j F [(1,a),(0,-b),(0,-(a+(-b)))]
  else _j F [(1,a),(1,-b),(0,-(a+(-b)))] +
   4*_j F [(1,a),(2,-b),(0,-(a+(-b)))]:=by
 have hz_avg:∀ π σ,
  (1/6:ℂ)*∑k:Fin 6,_em F π σ k a*star (_em F π σ k b) =
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
  intro π σ
  have h01:π 0 ≠ π 1:=π.injective.ne (by decide)
  simp only [_em,_c,star_prod]
  congr 1
  refine sum_congr rfl fun k _=>?_
  rw [←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _=>?_
  rw [←_aQ (_aI F h01 j k),neg_neg,
   ←zpow_add₀ (_bx F h01 j k)]
  congr 1;simp;ring
 have h15_symm_aux:∀ (s₁ s₂:Fin 6),s₁ ≠ 0 →
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π s₁.succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) =
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π (1:Fin 6).succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
  intro s₁ _ hs
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap s₁.succ (1:Fin 6).succ)) _ _ fun π=>?_
  refine sum_congr rfl fun σ _=>?_
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply]
  have h0:(Equiv.swap s₁.succ (1:Fin 6).succ) 0=0:=
   Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero s₁).symm (Fin.succ_ne_zero 1).symm
  have h1:(Equiv.swap s₁.succ (1:Fin 6).succ) 1=1:=
   Equiv.swap_apply_of_ne_of_ne (show (0:Fin 6).succ ≠ s₁.succ from (Fin.succ_injective _).ne hs.symm) (by decide)
  rw [h0,h1,Equiv.swap_apply_right]
 have h15_symm_left:∀ (s:Fin 6),s ≠ 0 →
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π 1) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) =
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π 1) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
  intro s hs
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap s.succ (1:Fin 6).succ)) _ _ fun π=>?_
  refine sum_congr rfl fun σ _=>?_
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply]
  have h0:(Equiv.swap s.succ (1:Fin 6).succ) 0=0:=
   Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero s).symm (Fin.succ_ne_zero 1).symm
  have h1:(Equiv.swap s.succ (1:Fin 6).succ) 1=1:=
   Equiv.swap_apply_of_ne_of_ne (show (0:Fin 6).succ ≠ s.succ from (Fin.succ_injective _).ne hs.symm) (by decide)
  rw [h0,h1,Equiv.swap_apply_right]
 have h15_diag:∀ (s:Fin 6),s ≠ 0 →
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π s.succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) =
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (1:Fin 6).succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
  intro s hs
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap s.succ (1:Fin 6).succ)) _ _ fun π=>?_
  refine sum_congr rfl fun σ _=>?_
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply]
  have h0:(Equiv.swap s.succ (1:Fin 6).succ) 0=0:=
   Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero s).symm (Fin.succ_ne_zero 1).symm
  have h1:(Equiv.swap s.succ (1:Fin 6).succ) 1=1:=
   Equiv.swap_apply_of_ne_of_ne (show (0:Fin 6).succ ≠ s.succ from (Fin.succ_injective _).ne hs.symm) (by decide)
  rw [h0,h1,Equiv.swap_apply_right]
 have h15_off:∀ (s t:Fin 6),s ≠ 0 → t ≠ 0 → s ≠ t →
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) =
  (∑π:P7,∑σ:P6,
   _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (2:Fin 6).succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
  intro s t hs ht hst
  let ρ₁:=Equiv.swap s.succ (1:Fin 6).succ
  let ρ₂:=Equiv.swap (ρ₁ t.succ) (2:Fin 6).succ
  let ρ:=ρ₂*ρ₁
  have hρ₁0:ρ₁ 0=0:=
   Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero s).symm (Fin.succ_ne_zero 1).symm
  have hρ₁1:ρ₁ 1=1:=
   Equiv.swap_apply_of_ne_of_ne (show (0:Fin 6).succ ≠ s.succ from (Fin.succ_injective _).ne hs.symm) (by decide)
  have hρ₁t0:ρ₁ t.succ ≠ 0:=fun h=>(Fin.succ_ne_zero t) (ρ₁.injective (by rw [h,hρ₁0]))
  have hρ₁t1:ρ₁ t.succ ≠ 1:=by
   intro h
   have h1':ρ₁ (0:Fin 6).succ=(1:Fin 7):=hρ₁1
   have:t.succ=(0:Fin 6).succ:=ρ₁.injective (by rw [h,h1'])
   exact ht (Fin.succ_injective _ this)
  have hρ₁t2:ρ₁ t.succ ≠ (1:Fin 6).succ:=by
   intro h
   have:t.succ=s.succ:=ρ₁.injective (by rw [h];exact (Equiv.swap_apply_left s.succ (1:Fin 6).succ).symm)
   exact hst (Fin.succ_injective _ this).symm
  have hρ0:ρ 0=0:=by
   dsimp only [ρ,ρ₂,Equiv.Perm.mul_apply];rw [hρ₁0]
   exact Equiv.swap_apply_of_ne_of_ne hρ₁t0.symm (Fin.succ_ne_zero 2).symm
  have hρ1:ρ 1=1:=by
   dsimp only [ρ,ρ₂,Equiv.Perm.mul_apply];rw [hρ₁1]
   exact Equiv.swap_apply_of_ne_of_ne hρ₁t1.symm (by decide)
  have hρs:ρ s.succ=(1:Fin 6).succ:=by
   dsimp only [ρ,ρ₂,ρ₁,Equiv.Perm.mul_apply]
   rw [Equiv.swap_apply_left]
   exact Equiv.swap_apply_of_ne_of_ne (by simpa [ρ₁] using hρ₁t2.symm) (by decide)
  have hρt:ρ t.succ=(2:Fin 6).succ:=by
   dsimp only [ρ,ρ₂,Equiv.Perm.mul_apply];exact Equiv.swap_apply_left _ _
  refine Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun π=>?_
  refine sum_congr rfl fun σ _=>?_
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply]
  have hi0:ρ⁻¹ 0=0:=ρ.injective (by simp [hρ0])
  have hi1:ρ⁻¹ 1=1:=ρ.injective (by simp [hρ1])
  have his:ρ⁻¹ (1:Fin 6).succ=s.succ:=ρ.injective (by simp [hρs])
  have hit:ρ⁻¹ (2:Fin 6).succ=t.succ:=ρ.injective (by simp [hρt])
  rw [hi0,hi1,his,hit]
 fin_cases t₁ <;> fin_cases t₂
 ·
  change _an F 0 0 a b=5*_j F [(0,a),(0,-b),(0,-(a+(-b)))]
  simp only [_an,_j,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
   ←mul_assoc,show ((0:Fin 6).succ:Fin 7)=1 from rfl]
  have hsum :
   (((1:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
    FT F 0 a π σ k*star (FT F 0 b π σ k) =
   ∑π:P7,∑σ:P6,
    _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π 1) ((-b)∘σ) *
    _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
   rw [mul_sum]
   refine sum_congr rfl fun π _=>?_
   rw [mul_sum]
   refine sum_congr rfl fun σ _=>?_
   simp only [FT,↓reduceIte,Complex.star_def,map_mul]
   have hneg:(starRingEnd ℂ) (_c F (π 0) (π 1) (b∘σ))=_c F (π 0) (π 1) ((-b)∘σ):=
    (_bN F (π.injective.ne (by decide)) b σ).symm
   rw [←hz_avg π σ]
   simp only [Complex.star_def,mul_sum]
   refine sum_congr rfl fun k _=>by rw [hneg];push_cast;ring
  have hre:=congrArg Complex.re hsum
  rw [_ar] at hre
  rw [←hre];ring
 ·
  change _an F 0 1 a b=5*_j F [(0,a),(1,-b),(0,-(a+(-b)))]
  simp only [_an,_j,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
   ←mul_assoc,show ((0:Fin 6).succ:Fin 7)=1 from rfl]
  have hsum :
   (((1:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
    FT F 0 a π σ k*star (FT F 1 b π σ k) =
   ∑π:P7,∑σ:P6,
    _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π (1:Fin 6).succ) ((-b)∘σ) *
    _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
   have h1 :
    (((1:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
     FT F 0 a π σ k*star (FT F 1 b π σ k) =
    (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),
     ∑π:P7,∑σ:P6,
      _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π s.succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
    trans (∑π:P7,∑σ:P6,
     (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),
      _c F (π 0) (π 1) (a∘σ)*_c F (π 0) (π s.succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ))
    · rw [mul_sum]
      refine sum_congr rfl fun π _=>?_
      rw [mul_sum]
      refine sum_congr rfl fun σ _=>?_
      simp only [FT,↓reduceIte,one_ne_zero,Complex.star_def,map_mul,map_sum]
      have h5s:(starRingEnd ℂ) (1/5:ℂ)=1/5:=by rw [map_div₀,map_one,map_ofNat]
      rw [h5s]
      have hneg:∀ s∈Finset.univ.erase (0:Fin 6),
       (starRingEnd ℂ) (_c F (π 0) (π s.succ) (b∘σ))=_c F (π 0) (π s.succ) ((-b)∘σ):=
       fun s _=>(_bN F (π.injective.ne (Fin.succ_ne_zero s).symm) b σ).symm
      rw [←hz_avg π σ]
      simp only [Complex.star_def,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s hs=>sum_congr rfl fun k _=>by
       rw [hneg s hs];push_cast;ring
    · rw [mul_sum]
      trans (∑π:P7,∑s∈Finset.univ.erase (0:Fin 6),
       ∑σ:P6,(1/5:ℂ)*(_c F (π 0) (π 1) (a∘σ) *
        _c F (π 0) (π s.succ) ((-b)∘σ)*_c F (π 0) (π 1) ((-(a+(-b)))∘σ)))
      · refine sum_congr rfl fun π _=>?_
        simp_rw [mul_sum];exact sum_comm
      · rw [sum_comm]
        refine sum_congr rfl fun s _=>by simp_rw [←mul_sum]
   rw [h1]
   have hcard:(Finset.univ.erase (0:Fin 6)).card=5:=by decide
   rw [sum_congr rfl (fun s hs=>h15_symm_aux s s (Finset.mem_erase.mp hs).1),
    Finset.sum_const,hcard,nsmul_eq_mul]
   ring
  have hre:=congrArg Complex.re hsum
  rw [_ar] at hre
  rw [←hre];ring
 ·
  change _an F 1 0 a b=5*_j F [(1,a),(0,-b),(0,-(a+(-b)))]
  simp only [_an,_j,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
   ←mul_assoc,show ((0:Fin 6).succ:Fin 7)=1 from rfl]
  have hsum :
   (((1:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
    FT F 1 a π σ k*star (FT F 0 b π σ k) =
   ∑π:P7,∑σ:P6,
    _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π 1) ((-b)∘σ) *
    _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
   have h1 :
    (((1:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
     FT F 1 a π σ k*star (FT F 0 b π σ k) =
    (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),
     ∑π:P7,∑σ:P6,
      _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π 1) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
    trans (∑π:P7,∑σ:P6,
     (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),
      _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π 1) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ))
    · rw [mul_sum]
      refine sum_congr rfl fun π _=>?_
      rw [mul_sum]
      refine sum_congr rfl fun σ _=>?_
      simp only [FT,↓reduceIte,one_ne_zero,Complex.star_def,map_mul]
      have hneg:(starRingEnd ℂ) (_c F (π 0) (π 1) (b∘σ))=_c F (π 0) (π 1) ((-b)∘σ):=
       (_bN F (π.injective.ne (by decide)) b σ).symm
      rw [←hz_avg π σ]
      simp only [Complex.star_def,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _=>sum_congr rfl fun k _=>by
       rw [hneg];push_cast;ring
    · rw [mul_sum]
      trans (∑π:P7,∑s∈Finset.univ.erase (0:Fin 6),
       ∑σ:P6,(1/5:ℂ)*(_c F (π 0) (π s.succ) (a∘σ) *
        _c F (π 0) (π 1) ((-b)∘σ)*_c F (π 0) (π 1) ((-(a+(-b)))∘σ)))
      · refine sum_congr rfl fun π _=>?_
        simp_rw [mul_sum];exact sum_comm
      · rw [sum_comm]
        refine sum_congr rfl fun s _=>by simp_rw [←mul_sum]
   rw [h1]
   have hcard:(Finset.univ.erase (0:Fin 6)).card=5:=by decide
   rw [sum_congr rfl (fun s hs=>h15_symm_left s (Finset.mem_erase.mp hs).1),
    Finset.sum_const,hcard,nsmul_eq_mul]
   ring
  have hre:=congrArg Complex.re hsum
  rw [_ar] at hre
  rw [←hre];ring
 ·
  change _an F 1 1 a b =
   _j F [(1,a),(1,-b),(0,-(a+(-b)))] +
   4*_j F [(1,a),(2,-b),(0,-(a+(-b)))]
  simp only [_an,_j,map_cons,map_nil,List.prod_cons,List.prod_nil,mul_one,
   ←mul_assoc,show ((0:Fin 6).succ:Fin 7)=1 from rfl]
  have hsum :
   (((5:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
    FT F 1 a π σ k*star (FT F 1 b π σ k) =
   (∑π:P7,∑σ:P6,
    _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (1:Fin 6).succ) ((-b)∘σ) *
    _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) +
   ((4:ℝ):ℂ)*(∑π:P7,∑σ:P6,
    _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (2:Fin 6).succ) ((-b)∘σ) *
    _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
   have h1 :
    (((5:ℝ)/6:ℝ):ℂ)*∑π:P7,∑σ:P6,∑k:Fin 6,
     FT F 1 a π σ k*star (FT F 1 b π σ k) =
    (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),
     ∑π:P7,∑σ:P6,
      _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ):=by
    trans (∑π:P7,∑σ:P6,
     (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),
      _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ))
    · rw [mul_sum]
      refine sum_congr rfl fun π _=>?_
      rw [mul_sum]
      refine sum_congr rfl fun σ _=>?_
      simp only [FT,one_ne_zero,↓reduceIte,Complex.star_def,map_mul,map_sum]
      have h5s:(starRingEnd ℂ) (1/5:ℂ)=1/5:=by rw [map_div₀,map_one,map_ofNat]
      rw [h5s]
      have hneg:∀ t∈Finset.univ.erase (0:Fin 6),
       (starRingEnd ℂ) (_c F (π 0) (π t.succ) (b∘σ))=_c F (π 0) (π t.succ) ((-b)∘σ):=
       fun t _=>(_bN F (π.injective.ne (Fin.succ_ne_zero t).symm) b σ).symm
      rw [←hz_avg π σ]
      have hinner5 :
       (((5:ℝ)/6:ℝ):ℂ)*∑k:Fin 6,
        ((1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),_c F (π 0) (π s.succ) (a∘σ)) *
        _em F π σ k a *
        (((1/5:ℂ)*∑t∈Finset.univ.erase (0:Fin 6),(starRingEnd ℂ) (_c F (π 0) (π t.succ) (b∘σ))) *
         (starRingEnd ℂ) (_em F π σ k b)) =
       (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),
        _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
        ((1/6:ℂ)*∑k:Fin 6,_em F π σ k a*star (_em F π σ k b)):=by
       let A:ℂ:=∑s∈Finset.univ.erase (0:Fin 6),_c F (π 0) (π s.succ) (a∘σ)
       let B:ℂ:=∑t∈Finset.univ.erase (0:Fin 6),_c F (π 0) (π t.succ) ((-b)∘σ)
       let Z:ℂ:=∑k:Fin 6,_em F π σ k a*(starRingEnd ℂ) (_em F π σ k b)
       have hB:∑t∈Finset.univ.erase (0:Fin 6),(starRingEnd ℂ) (_c F (π 0) (π t.succ) (b∘σ))=B:=
        sum_congr rfl fun t ht=>hneg t ht
       rw [hB]
       have hL:∑k:Fin 6,((1/5:ℂ)*A)*_em F π σ k a *
        (((1/5:ℂ)*B)*(starRingEnd ℂ) (_em F π σ k b)) =
        (1/25:ℂ)*A*B*Z:=by
        symm;rw [mul_sum]
        refine sum_congr rfl fun k _=>by ring
       have hR:∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),
        _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
        ((1/6:ℂ)*∑k:Fin 6,_em F π σ k a*star (_em F π σ k b)) =
        A*B*((1/6:ℂ)*Z):=by
        symm
        rw [show A*B*((1/6:ℂ)*Z)=(∑s∈Finset.univ.erase (0:Fin 6),_c F (π 0) (π s.succ) (a∘σ)) *
         (∑t∈Finset.univ.erase (0:Fin 6),_c F (π 0) (π t.succ) ((-b)∘σ))*((1/6:ℂ)*Z) from rfl]
        rw [sum_mul,sum_mul]
        refine sum_congr rfl fun s _=>?_
        conv_lhs=>arg 1;rw [mul_sum]
        rw [sum_mul]
        refine sum_congr rfl fun t _=>by simp [Z,Complex.star_def]
       rw [hL,hR];push_cast;ring
      exact hinner5
    · let G (s t:Fin 6) (π:P7) (σ:P6):ℂ:=
       _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
        _c F (π 0) (π 1) ((-(a+(-b)))∘σ)
      have hpull:(∑π:P7,∑σ:P6,
       (1/5:ℂ)*∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),G s t π σ) =
       (1/5:ℂ)*∑π:P7,∑σ:P6,
        ∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),G s t π σ:=by
       rw [mul_sum];refine sum_congr rfl fun π _=>(mul_sum _ _ _).symm
      have hswapG :
       (∑π:P7,∑σ:P6,
        ∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),G s t π σ) =
       ∑s∈Finset.univ.erase (0:Fin 6),∑t∈Finset.univ.erase (0:Fin 6),
        ∑π:P7,∑σ:P6,G s t π σ:=by
       trans (∑π:P7,∑s∈Finset.univ.erase (0:Fin 6),
        ∑σ:P6,∑t∈Finset.univ.erase (0:Fin 6),G s t π σ)
       · refine sum_congr rfl fun π _=>sum_comm
       · rw [sum_comm]
         refine sum_congr rfl fun s _=>?_
         trans (∑π:P7,∑t∈Finset.univ.erase (0:Fin 6),
          ∑σ:P6,G s t π σ)
         · refine sum_congr rfl fun π _=>sum_comm
         · exact sum_comm
      exact hpull.trans (congrArg ((1/5:ℂ)*·) hswapG)
   rw [h1]
   have hsplit:∀ s∈Finset.univ.erase (0:Fin 6),
    (∑t∈Finset.univ.erase (0:Fin 6),
     ∑π:P7,∑σ:P6,
      _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) =
    (∑π:P7,∑σ:P6,
     _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (1:Fin 6).succ) ((-b)∘σ) *
     _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) +
    ((4:ℝ):ℂ)*(∑π:P7,∑σ:P6,
     _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (2:Fin 6).succ) ((-b)∘σ) *
     _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
    intro s hs
    rw [←Finset.add_sum_erase _ _ hs]
    refine congrArg₂ (·+·) (h15_diag s (Finset.mem_erase.mp hs).1) ?_
    have hcongr:∀ t∈(Finset.univ.erase (0:Fin 6)).erase s,
     (∑π:P7,∑σ:P6,
      _c F (π 0) (π s.succ) (a∘σ)*_c F (π 0) (π t.succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ)) =
     (∑π:P7,∑σ:P6,
      _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (2:Fin 6).succ) ((-b)∘σ) *
      _c F (π 0) (π 1) ((-(a+(-b)))∘σ)):=by
     intro t ht
     exact h15_off s t (Finset.mem_erase.mp hs).1
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1
      (Finset.mem_erase.mp ht).1.symm
    have hcard4:((Finset.univ.erase (0:Fin 6)).erase s).card=4:=by
     rw [Finset.card_erase_of_mem hs,Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    rw [sum_congr rfl hcongr,Finset.sum_const,hcard4,nsmul_eq_mul];norm_num
   have hcard5:(Finset.univ.erase (0:Fin 6)).card=5:=by
    rw [Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,Fintype.card_fin]
   rw [sum_congr rfl hsplit,Finset.sum_const,hcard5,nsmul_eq_mul]
   ring
  have hre:=congrArg Complex.re hsum
  rw [Complex.add_re,_ar,_ar] at hre
  set X:=(∑π:P7,∑σ:P6,∑k:Fin 6,
   FT F 1 a π σ k*star (FT F 1 b π σ k)).re
  set Y:=(∑π:P7,∑σ:P6,
   _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (1:Fin 6).succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)).re
  set Z:=(∑π:P7,∑σ:P6,
   _c F (π 0) (π (1:Fin 6).succ) (a∘σ)*_c F (π 0) (π (2:Fin 6).succ) ((-b)∘σ) *
   _c F (π 0) (π 1) ((-(a+(-b)))∘σ)).re
  change 5*((1:ℝ)/(5040*720*6))*X =
   ((1:ℝ)/(5040*720))*Y+4*((1:ℝ)/(5040*720))*Z
  change ((5:ℝ)/6)*X=Y+4*Z at hre
  linarith
lemma _ff (F:MUBFamily)
 (y:List (P6 × ℝ))
 (ws:List (Fin 2 × (Fin 6 → ℤ)))
 (coeff:List ℝ) :
 0 ≤ ∑i∈range ws.length,∑j∈range ws.length,
  (coeff.getD i 0)*(coeff.getD j 0) *
  ∑p₁∈range y.length,∑p₂∈range y.length,
   let g₁:=(y.getD p₁ (1,0)).1;let y₁:=(y.getD p₁ (1,0)).2
   let g₂:=(y.getD p₂ (1,0)).1;let y₂:=(y.getD p₂ (1,0)).2
   let wi:=ws.getD i (0,0);let wj:=ws.getD j (0,0)
   (y₁*y₂)*_an F wi.1 wj.1 wi.2 (wj.2∘⇑(g₂*g₁⁻¹)):=by
 let P (π:P7) (σ:P6) (k:Fin 6):ℂ:=
  ∑i∈range ws.length,
   ((coeff.getD i 0:ℝ):ℂ) *
   ∑p∈range y.length,
    (((y.getD p (1,0)).2:ℝ):ℂ) *
    FT F (ws.getD i (0,0)).1 ((ws.getD i (0,0)).2∘(y.getD p (1,0)).1) π σ k
 have hnn:0 ≤ 5*((1:ℝ)/(5040*720*6)) *
  (∑π:P7,∑σ:P6,∑k:Fin 6,
   P π σ k*star (P π σ k)).re:=by
  apply mul_nonneg (by norm_num)
  simp only [Complex.re_sum]
  refine sum_nonneg fun π _=>sum_nonneg fun σ _=>sum_nonneg fun k _=>?_
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _
 have heq:5*((1:ℝ)/(5040*720*6)) *
  (∑π:P7,∑σ:P6,∑k:Fin 6,
   P π σ k*star (P π σ k)).re =
  ∑i∈range ws.length,∑j∈range ws.length,
   (coeff.getD i 0)*(coeff.getD j 0) *
   ∑p₁∈range y.length,∑p₂∈range y.length,
    let g₁:=(y.getD p₁ (1,0)).1;let y₁:=(y.getD p₁ (1,0)).2
    let g₂:=(y.getD p₂ (1,0)).1;let y₂:=(y.getD p₂ (1,0)).2
    let wi:=ws.getD i (0,0);let wj:=ws.getD j (0,0)
    (y₁*y₂)*_an F wi.1 wj.1 wi.2 (wj.2∘⇑(g₂*g₁⁻¹)):=by
  let term (i j p₁ p₂:ℕ) (π:P7) (σ:P6) (k:Fin 6):ℝ:=
   5*((1:ℝ)/(5040*720*6)) *
    (coeff.getD i 0*coeff.getD j 0*((y.getD p₁ (1,0)).2*(y.getD p₂ (1,0)).2) *
     (FT F (ws.getD i (0,0)).1 ((ws.getD i (0,0)).2∘(y.getD p₁ (1,0)).1) π σ k *
      star (FT F (ws.getD j (0,0)).1 ((ws.getD j (0,0)).2∘(y.getD p₂ (1,0)).1) π σ k)).re)
  have hexp :
   5*((1:ℝ)/(5040*720*6)) *
    (∑π:P7,∑σ:P6,∑k:Fin 6,
     P π σ k*star (P π σ k)).re =
   ∑π:P7,∑σ:P6,∑k:Fin 6,
    ∑i∈range ws.length,∑j∈range ws.length,
     ∑p₁∈range y.length,∑p₂∈range y.length,term i j p₁ p₂ π σ k:=by
   simp only [Complex.re_sum,mul_sum]
   refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>sum_congr rfl fun k _=>?_
   have hP:P π σ k*star (P π σ k) =
    ∑i∈range ws.length,∑j∈range ws.length,
     ∑p₁∈range y.length,∑p₂∈range y.length,
      (((coeff.getD i 0*coeff.getD j 0 *
       ((y.getD p₁ (1,0)).2*(y.getD p₂ (1,0)).2):ℝ)):ℂ) *
      (FT F (ws.getD i (0,0)).1 ((ws.getD i (0,0)).2∘(y.getD p₁ (1,0)).1) π σ k *
       star (FT F (ws.getD j (0,0)).1 ((ws.getD j (0,0)).2∘(y.getD p₂ (1,0)).1) π σ k)):=by
    dsimp only [P]
    simp only [Complex.star_def,map_sum,map_mul,Complex.conj_ofReal]
    rw [sum_mul]
    refine sum_congr rfl fun i _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun j _=>?_
    rw [mul_sum,mul_sum,sum_mul]
    refine sum_congr rfl fun p₁ _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun p₂ _=>by push_cast;ring
   rw [hP]
   simp only [Complex.re_sum,_ar,mul_sum]
   rfl
  rw [hexp]
  have hswap:∀ (f:ℕ → ℕ → ℕ → ℕ → P7 → P6 → Fin 6 → ℝ),
   (∑π:P7,∑σ:P6,∑k:Fin 6,
    ∑i∈range ws.length,∑j∈range ws.length,
    ∑p₁∈range y.length,∑p₂∈range y.length,f i j p₁ p₂ π σ k) =
   (∑i∈range ws.length,∑j∈range ws.length,
    ∑p₁∈range y.length,∑p₂∈range y.length,
    ∑π:P7,∑σ:P6,∑k:Fin 6,f i j p₁ p₂ π σ k):=by
   intro f
   have hA:∀ (g:P7 → P6 → Fin 6 → ℕ → ℝ) (s:Finset ℕ),
    (∑π:P7,∑σ:P6,∑k:Fin 6,∑a∈s,g π σ k a) =
    ∑a∈s,∑π:P7,∑σ:P6,∑k:Fin 6,g π σ k a:=by
    intro g s
    trans (∑π:P7,∑σ:P6,∑a∈s,∑k:Fin 6,g π σ k a)
    · refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>sum_comm
    · trans (∑π:P7,∑a∈s,∑σ:P6,∑k:Fin 6,g π σ k a)
      · refine sum_congr rfl fun π _=>sum_comm
      · exact sum_comm
   rw [hA (fun π σ k i=>∑j∈range ws.length,∑p₁∈range y.length,
    ∑p₂∈range y.length,f i j p₁ p₂ π σ k)]
   refine sum_congr rfl fun i _=>?_
   rw [hA (fun π σ k j=>∑p₁∈range y.length,
    ∑p₂∈range y.length,f i j p₁ p₂ π σ k)]
   refine sum_congr rfl fun j _=>?_
   rw [hA (fun π σ k p₁=>∑p₂∈range y.length,f i j p₁ p₂ π σ k)]
   refine sum_congr rfl fun p₁ _=>?_
   exact hA (fun π σ k p₂=>f i j p₁ p₂ π σ k) _
  rw [hswap term]
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
  rw [mul_sum]
  refine sum_congr rfl fun p₁ _=>?_
  rw [mul_sum]
  refine sum_congr rfl fun p₂ _=>?_
  have hperm:=_ed F (ws.getD i (0,0)).1 (ws.getD j (0,0)).1
   (ws.getD i (0,0)).2 ((ws.getD j (0,0)).2∘⇑((y.getD p₂ (1,0)).1*(y.getD p₁ (1,0)).1⁻¹))
   (y.getD p₁ (1,0)).1
  have hcomp_eq:((ws.getD j (0,0)).2∘⇑((y.getD p₂ (1,0)).1*(y.getD p₁ (1,0)).1⁻¹)) ∘
   ⇑(y.getD p₁ (1,0)).1=(ws.getD j (0,0)).2∘⇑(y.getD p₂ (1,0)).1:=by
   ext m;simp
  rw [hcomp_eq] at hperm
  dsimp only
  rw [←hperm,_an]
  simp only [Complex.re_sum,mul_sum,term]
  refine sum_congr rfl fun π _=>sum_congr rfl fun σ _=>sum_congr rfl fun k _=>by ring
 linarith
end Part2Theory
namespace Part3Cert
open Part2Theory
open Finset (sum_congr mul_sum sum_comm mem_univ sum_mul sum_filter sum_add_distrib sum_insert sum_nonneg sum_eq_zero range)
open List (map_cons map_nil sum_cons sum_nil mem_cons mem_map length_cons getD_eq_getElem)
open List.Perm (swap)
open Bool (and_eq_true)
open Nat (beq_eq ble_eq)
structure ZN where
 p:Nat
 n:Nat
def ZN.zero:ZN:=⟨0,0⟩
def ZN.neg (z:ZN):ZN:=⟨z.n,z.p⟩
def ZN.isZero (z:ZN):Bool:=Nat.beq z.p z.n
def ZN.norm (p n:Nat):ZN:=
 match Nat.ble p n with
 | true=>⟨0,Nat.sub n p⟩
 | false=>⟨Nat.sub p n,0⟩
def ZN.add (a b:ZN):ZN:=ZN.norm (Nat.add a.p b.p) (Nat.add a.n b.n)
def ZN.scaleNat (k:Nat) (z:ZN):ZN:=⟨Nat.mul k z.p,Nat.mul k z.n⟩
def ZN.mul (a b:ZN):ZN:=
 ZN.norm (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
def ZN.divExact (z:ZN) (d:Nat):Bool × ZN:=
 (match Nat.beq (Nat.mod z.p d) 0 with
  | true=>Nat.beq (Nat.mod z.n d) 0
  | false=>false,
  ⟨Nat.div z.p d,Nat.div z.n d⟩)
def ZN.abs (z:ZN):Nat:=
 match Nat.ble z.p z.n with
 | true=>Nat.sub z.n z.p
 | false=>Nat.sub z.p z.n
inductive KV where
 | nil:KV
 | cons (k p n:Nat) (tl:KV):KV
def _gH:KV → Nat
 | .nil=>0
 | .cons _ _ _ tl=>Nat.add (_gH tl) 1
def _ba (k:Nat) (z:ZN):KV:=
 match Nat.beq z.p z.n with
 | true=>.nil
 | false=>.cons k z.p z.n .nil
def _G (k:Nat) (z:ZN):KV:=.cons k z.p z.n .nil
def _cI (k1 p1 n1:Nat) (xs:KV) (recXs:KV → KV):KV → KV
 | .nil=>.cons k1 p1 n1 xs
 | yy@(.cons k2 p2 n2 ys)=>
  match Nat.ble k1 k2 with
  | true=>
   match Nat.beq k1 k2 with
   | true=>
    let p:=Nat.add p1 p2
    let n:=Nat.add n1 n2
    match Nat.beq p n with
    | true=>recXs ys
    | false=>
     match Nat.ble p n with
     | true=>.cons k1 0 (Nat.sub n p) (recXs ys)
     | false=>.cons k1 (Nat.sub p n) 0 (recXs ys)
   | false=>.cons k1 p1 n1 (recXs yy)
  | false=>.cons k2 p2 n2 (_cI k1 p1 n1 xs recXs ys)
def _s:KV → KV → KV
 | .nil,ys=>ys
 | .cons k1 p1 n1 xs,ys=>_cI k1 p1 n1 xs (_s xs) ys
def _aC (acc:KV):List KV → List KV
 | []=>[acc]
 | .nil :: stk=>acc :: stk
 | x :: stk=>.nil :: _aC (_s x acc) stk
def _aH (acc:KV):List KV → KV
 | []=>acc
 | .nil :: stk=>_aH acc stk
 | x :: stk=>_aH (_s x acc) stk
def _aT (k:Nat):KV → KV
 | .nil=>.nil
 | .cons key p n tl=>.cons key (Nat.mul k p) (Nat.mul k n) (_aT k tl)
def _fW:KV → KV → KV
 | .nil,acc=>acc
 | .cons k p n tl,acc=>_fW tl (.cons k p n acc)
inductive KV2 where
 | nil:KV2
 | cons (k p0 n0 p1 n1:Nat) (tl:KV2):KV2
def _dx (k1 p01 n01 p11 n11:Nat) (xs:KV2) (recXs:KV2 → KV2):KV2 → KV2
 | .nil=>.cons k1 p01 n01 p11 n11 xs
 | yy@(.cons k2 p02 n02 p12 n12 ys)=>
  match Nat.ble k1 k2 with
  | true=>
   match Nat.beq k1 k2 with
   | true=>
    let sp0:=Nat.add p01 p02;let sn0:=Nat.add n01 n02
    let sp1:=Nat.add p11 p12;let sn1:=Nat.add n11 n12
    let r0:=ZN.norm sp0 sn0
    let r1:=ZN.norm sp1 sn1
    match Nat.beq r0.p r0.n with
    | true=>
     match Nat.beq r1.p r1.n with
     | true=>recXs ys
     | false=>.cons k1 0 0 r1.p r1.n (recXs ys)
    | false=>.cons k1 r0.p r0.n r1.p r1.n (recXs ys)
   | false=>.cons k1 p01 n01 p11 n11 (recXs yy)
  | false=>.cons k2 p02 n02 p12 n12 (_dx k1 p01 n01 p11 n11 xs recXs ys)
def _cm:KV2 → KV2 → KV2
 | .nil,ys=>ys
 | .cons k1 p01 n01 p11 n11 xs,ys=>_dx k1 p01 n01 p11 n11 xs (_cm xs) ys
def _ea (acc:KV2):List KV2 → List KV2
 | []=>[acc]
 | .nil :: stk=>acc :: stk
 | x :: stk=>.nil :: _ea (_cm x acc) stk
def _da (acc:KV2):List KV2 → KV2
 | []=>acc
 | .nil :: stk=>_da acc stk
 | x :: stk=>_da (_cm x acc) stk
structure N6 where
 a0:Nat
 a1:Nat
 a2:Nat
 a3:Nat
 a4:Nat
 a5:Nat
def N6.zero:N6:=⟨8,8,8,8,8,8⟩
def N6.isZero:N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.beq a0 8&&Nat.beq a1 8&&Nat.beq a2 8&&Nat.beq a3 8&&Nat.beq a4 8&&Nat.beq a5 8
def N6.neg:N6 → N6
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  ⟨Nat.sub 16 a0,Nat.sub 16 a1,Nat.sub 16 a2,Nat.sub 16 a3,Nat.sub 16 a4,Nat.sub 16 a5⟩
def N6.add:N6 → N6 → N6
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩=>
  ⟨Nat.sub (Nat.add a0 b0) 8,Nat.sub (Nat.add a1 b1) 8,Nat.sub (Nat.add a2 b2) 8,
   Nat.sub (Nat.add a3 b3) 8,Nat.sub (Nat.add a4 b4) 8,Nat.sub (Nat.add a5 b5) 8⟩
def N6.inBounds:N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.ble 1 a0&&Nat.ble a0 15&&Nat.ble 1 a1&&Nat.ble a1 15 &&
  Nat.ble 1 a2&&Nat.ble a2 15&&Nat.ble 1 a3&&Nat.ble a3 15 &&
  Nat.ble 1 a4&&Nat.ble a4 15&&Nat.ble 1 a5&&Nat.ble a5 15
def N6.addSafe:N6 → N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩=>
  Nat.ble 9 (Nat.add a0 b0)&&Nat.ble (Nat.add a0 b0) 23 &&
  Nat.ble 9 (Nat.add a1 b1)&&Nat.ble (Nat.add a1 b1) 23 &&
  Nat.ble 9 (Nat.add a2 b2)&&Nat.ble (Nat.add a2 b2) 23 &&
  Nat.ble 9 (Nat.add a3 b3)&&Nat.ble (Nat.add a3 b3) 23 &&
  Nat.ble 9 (Nat.add a4 b4)&&Nat.ble (Nat.add a4 b4) 23 &&
  Nat.ble 9 (Nat.add a5 b5)&&Nat.ble (Nat.add a5 b5) 23
def N6.isBal:N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.beq (Nat.add (Nat.add (Nat.add a0 a1) (Nat.add a2 a3)) (Nat.add a4 a5)) 48
def N6.sum3Zero:N6 → N6 → N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩,⟨c0,c1,c2,c3,c4,c5⟩=>
  Nat.beq (Nat.add (Nat.add a0 b0) c0) 24&&Nat.beq (Nat.add (Nat.add a1 b1) c1) 24 &&
  Nat.beq (Nat.add (Nat.add a2 b2) c2) 24&&Nat.beq (Nat.add (Nat.add a3 b3) c3) 24 &&
  Nat.beq (Nat.add (Nat.add a4 b4) c4) 24&&Nat.beq (Nat.add (Nat.add a5 b5) c5) 24
def N6.ord:N6 → Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.add (Nat.add (Nat.add (Nat.sub a0 8) (Nat.sub a1 8)) (Nat.add (Nat.sub a2 8) (Nat.sub a3 8)))
   (Nat.add (Nat.sub a4 8) (Nat.sub a5 8))
def N6.pack:N6 → Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.add a0 (Nat.mul 16 (Nat.add a1 (Nat.mul 16 (Nat.add a2 (Nat.mul 16 (Nat.add a3 (Nat.mul 16 (Nat.add a4 (Nat.mul 16 a5)))))))))
def N6.unpack (n:Nat):N6:=
 ⟨Nat.mod n 16,
  Nat.mod (Nat.div n 16) 16,
  Nat.mod (Nat.div n 256) 16,
  Nat.mod (Nat.div n 4096) 16,
  Nat.mod (Nat.div n 65536) 16,
  Nat.div n 1048576⟩
def N6.get:N6 → Nat → Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩,i=>
  match Nat.ble i 2 with
  | true=>match Nat.beq i 0 with | true=>a0 | false=>match Nat.beq i 1 with | true=>a1 | false=>a2
  | false=>match Nat.beq i 3 with | true=>a3 | false=>match Nat.beq i 4 with | true=>a4 | false=>a5
def N6.perm (v g:N6):N6:=
 ⟨v.get g.a0,v.get g.a1,v.get g.a2,v.get g.a3,v.get g.a4,v.get g.a5⟩
def N6.isPerm6:N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.ble a0 5&&Nat.ble a1 5&&Nat.ble a2 5&&Nat.ble a3 5&&Nat.ble a4 5&&Nat.ble a5 5 &&
  (let has (k:Nat):Bool:=
   Nat.beq a0 k||Nat.beq a1 k||Nat.beq a2 k||Nat.beq a3 k||Nat.beq a4 k||Nat.beq a5 k
   has 0&&has 1&&has 2&&has 3&&has 4&&has 5)
def _eF {α:Type} (x s2 cp cn:Nat) (k:Nat → Nat → Nat → α):α:=
 match Nat.beq x 8 with
 | true=>k s2 cp cn
 | false=>
  match Nat.ble 8 x with
  | true=>
   let d:=Nat.sub x 8
   let d2:=Nat.mul d d
   k (Nat.add s2 d2) (Nat.add cp (Nat.mul d2 d)) cn
  | false=>
   let d:=Nat.sub 8 x
   let d2:=Nat.mul d d
   k (Nat.add s2 d2) cp (Nat.add cn (Nat.mul d2 d))
def _aX (ord:Nat):N6 → Nat × Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  _eF a0 0 0 0 fun s2 cp cn=>
  _eF a1 s2 cp cn fun s2 cp cn=>
  _eF a2 s2 cp cn fun s2 cp cn=>
  _eF a3 s2 cp cn fun s2 cp cn=>
  _eF a4 s2 cp cn fun s2 cp cn=>
  _eF a5 s2 cp cn fun s2 cp cn=>
   let base:=Nat.mul (Nat.add (Nat.mul ord 128) s2) 1024
   match Nat.beq cp cn with
   | true=>(base,0)
   | false=>
    match Nat.ble cn cp with
    | true=>(Nat.add base (Nat.sub cp cn),1)
    | false=>(Nat.add base (Nat.sub cn cp),2)
def _eH {α:Type} (x o s2 s4 cp cn:Nat) (k:Nat → Nat → Nat → Nat → Nat → α):α:=
 match Nat.beq x 8 with
 | true=>k o s2 s4 cp cn
 | false=>
  match Nat.ble 8 x with
  | true=>
   let d:=Nat.sub x 8
   let d2:=Nat.mul d d
   k (Nat.add o d) (Nat.add s2 d2) (Nat.add s4 (Nat.mul d2 d2)) (Nat.add cp (Nat.mul d2 d)) cn
  | false=>
   let d:=Nat.sub 8 x
   let d2:=Nat.mul d d
   k o (Nat.add s2 d2) (Nat.add s4 (Nat.mul d2 d2)) cp (Nat.add cn (Nat.mul d2 d))
def _fP:N6 → Nat × Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  _eH a0 0 0 0 0 0 fun o s2 s4 cp cn=>
  _eH a1 o s2 s4 cp cn fun o s2 s4 cp cn=>
  _eH a2 o s2 s4 cp cn fun o s2 s4 cp cn=>
  _eH a3 o s2 s4 cp cn fun o s2 s4 cp cn=>
  _eH a4 o s2 s4 cp cn fun o s2 s4 cp cn=>
  _eH a5 o s2 s4 cp cn fun o s2 s4 cp cn=>
   let base:=Nat.mul (Nat.add (Nat.mul o 65536) (Nat.add (Nat.mul s2 256) s4)) 1024
   match Nat.beq cp cn with
   | true=>(base,0)
   | false=>
    match Nat.ble cn cp with
    | true=>(Nat.add base (Nat.sub cp cn),1)
    | false=>(Nat.add base (Nat.sub cn cp),2)
def _az:List α → Nat
 | []=>0
 | _ :: xs=>Nat.add (_az xs) 1
def _cA {α:Type} (p:α → Bool):List α → Bool
 | []=>true
 | x :: xs=>match p x with | true=>_cA p xs | false=>false
def _be {α β:Type} (f:α → β):List α → List β
 | []=>[]
 | x :: xs=>f x :: _be f xs
def _J (a b:Nat):Nat:=match Nat.ble a b with | true=>a | false=>b
def _gb (a:Nat):List Nat → List Nat
 | []=>[a]
 | y :: ys=>match Nat.ble a y with | true=>a :: y :: ys | false=>y :: _gb a ys
def cs2 {α:Type} (a b:Nat) (k:Nat → Nat → α):α:=
 match Nat.ble a b with | true=>k a b | false=>k b a
def _cU {α:Type} (r0 r1 r2 r3 r4 r5:Nat)
 (k:Nat → Nat → Nat → Nat → Nat → Nat → α):α:=
 cs2 r0 r1 fun a0 a1=>
 cs2 r2 r3 fun a2 a3=>
 cs2 r4 r5 fun a4 a5=>
 cs2 a0 a2 fun b0 b2=>
 cs2 a1 a3 fun b1 b3=>
 cs2 b0 a4 fun c0 c4=>
 cs2 b3 a5 fun c3 c5=>
 cs2 b2 c4 fun d2 d4=>
 cs2 b1 c3 fun d1 d3=>
 cs2 d1 d2 fun e1 e2=>
 cs2 d3 d4 fun e3 e4=>
 cs2 e2 e3 fun f2 f3=>
 k c0 e1 f2 f3 e4 c5
def _cW (base s0 s1 s2 s3 s4 s5:Nat):Nat:=
 Nat.add s0 (Nat.mul base (Nat.add s1 (Nat.mul base (Nat.add s2 (Nat.mul base (Nat.add s3 (Nat.mul base (Nat.add s4 (Nat.mul base s5)))))))))
def _bG {α:Type} (base negC x mulZ acc:Nat) (k:Nat → Nat → α):α:=
 match Nat.beq x 0 with
 | true=>k (Nat.mul mulZ base) acc
 | false=>k mulZ (Nat.add (Nat.sub negC x) (Nat.mul base acc))
def _aL (base negC s0 s1 s2 s3 s4 s5:Nat):Nat:=
 _bG base negC s0 1 0 fun m a=>
 _bG base negC s1 m a fun m a=>
 _bG base negC s2 m a fun m a=>
 _bG base negC s3 m a fun m a=>
 _bG base negC s4 m a fun m a=>
 _bG base negC s5 m a fun m a=>
 Nat.mul m a
def _aU (x y z:Nat):Nat:=
 let c:=Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
 match Nat.beq c 2184 with | true=>0 | false=>c
def _eu (s0 s1 s2:Nat):Nat:=
 match Nat.beq s0 s1 with
 | true=>match Nat.beq s1 s2 with | true=>5 | false=>1
 | false=>match Nat.beq s2 s0 with | true=>2 | false=>match Nat.beq s2 s1 with | true=>3 | false=>4
def _ev (s0 s1:Nat):Nat:=match Nat.beq s0 s1 with | true=>5 | false=>0
def _dV (lbl cs:Nat):N6 → N6 → N6 → Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩,⟨c0,c1,c2,c3,c4,c5⟩=>
  _cU (_aU a0 b0 c0) (_aU a1 b1 c1) (_aU a2 b2 c2)
   (_aU a3 b3 c3) (_aU a4 b4 c4) (_aU a5 b5 c5)
   fun s0 s1 s2 s3 s4 s5=>
    let body:=
     match Nat.beq cs 1 with
     | true=>_cW 4096 s0 s1 s2 s3 s4 s5
     | false=>
      match Nat.beq cs 2 with
      | true=>_aL 4096 4368 s0 s1 s2 s3 s4 s5
      | false=>_J (_cW 4096 s0 s1 s2 s3 s4 s5) (_aL 4096 4368 s0 s1 s2 s3 s4 s5)
    Nat.add (Nat.mul (Nat.add (Nat.mul body 8) lbl) 2) 1
def _ac (s0 s1 s2 cs0 cs1 cs2:Nat) (a b c:N6):Nat:=
 let cs:=match Nat.beq cs0 0 with
  | true=>(match Nat.beq cs1 0 with | true=>cs2 | false=>cs1)
  | false=>cs0
 _dV (_eu s0 s1 s2) cs a b c
def _cz (s0 s1 cs0 cs1:Nat) (a b:N6):Nat:=
 let cs:=match Nat.beq cs0 0 with | true=>cs1 | false=>cs0
 _dV (_ev s0 s1) cs a b N6.zero
def _cP (s0 s1 s2 g0 g1 g2 cs0 cs1 cs2:Nat) (a b c:N6):Nat:=
 match Nat.ble g0 g1 with
 | true=>
  match Nat.ble g1 g2 with
  | true=>
   match Nat.beq g0 g2 with
   | true=>
    _J (_J (_ac s0 s1 s2 cs0 cs1 cs2 a b c) (_ac s0 s2 s1 cs0 cs2 cs1 a c b))
     (_J (_J (_ac s1 s0 s2 cs1 cs0 cs2 b a c) (_ac s1 s2 s0 cs1 cs2 cs0 b c a))
      (_J (_ac s2 s0 s1 cs2 cs0 cs1 c a b) (_ac s2 s1 s0 cs2 cs1 cs0 c b a)))
   | false=>
    match Nat.beq g0 g1 with
    | true=>_J (_ac s0 s1 s2 cs0 cs1 cs2 a b c) (_ac s1 s0 s2 cs1 cs0 cs2 b a c)
    | false=>
     match Nat.beq g1 g2 with
     | true=>_J (_ac s0 s1 s2 cs0 cs1 cs2 a b c) (_ac s0 s2 s1 cs0 cs2 cs1 a c b)
     | false=>_ac s0 s1 s2 cs0 cs1 cs2 a b c
  | false=>
   match Nat.ble g0 g2 with
   | true=>
    match Nat.beq g0 g2 with
    | true=>_J (_ac s0 s2 s1 cs0 cs2 cs1 a c b) (_ac s2 s0 s1 cs2 cs0 cs1 c a b)
    | false=>_ac s0 s2 s1 cs0 cs2 cs1 a c b
   | false=>
    match Nat.beq g0 g1 with
    | true=>_J (_ac s2 s0 s1 cs2 cs0 cs1 c a b) (_ac s2 s1 s0 cs2 cs1 cs0 c b a)
    | false=>_ac s2 s0 s1 cs2 cs0 cs1 c a b
 | false=>
  match Nat.ble g0 g2 with
  | true=>
   match Nat.beq g0 g2 with
   | true=>_J (_ac s1 s0 s2 cs1 cs0 cs2 b a c) (_ac s1 s2 s0 cs1 cs2 cs0 b c a)
   | false=>_ac s1 s0 s2 cs1 cs0 cs2 b a c
  | false=>
   match Nat.ble g1 g2 with
   | true=>
    match Nat.beq g1 g2 with
    | true=>_J (_ac s1 s2 s0 cs1 cs2 cs0 b c a) (_ac s2 s1 s0 cs2 cs1 cs0 c b a)
    | false=>_ac s1 s2 s0 cs1 cs2 cs0 b c a
   | false=>_ac s2 s1 s0 cs2 cs1 cs0 c b a
def _at (s0 s1 s2:Nat) (a b c:N6) (oc gcBase csc:Nat) (mult:ZN):KV:=
 match mult.isZero with
 | true=>.nil
 | false=>
  let oa:=a.ord
  match Nat.beq oa 1 with
  | true=>.nil
  | false=>
   let ob:=b.ord
   match Nat.beq ob 1 with
   | true=>.nil
   | false=>
    match Nat.beq oc 1 with
    | true=>.nil
    | false=>
     match Nat.beq oa 0 with
     | true=>
      match Nat.beq ob 0||Nat.beq oc 0 with
      | true=>_G 0 mult
      | false=>
       let (gb,csb):=_aX ob b
       match Nat.beq gb gcBase with
       | true=>_G (_J (_cz s1 s2 csb csc b c) (_cz s2 s1 csc csb c b)) mult
       | false=>match Nat.ble gb gcBase with
        | true=>_G (_cz s1 s2 csb csc b c) mult
        | false=>_G (_cz s2 s1 csc csb c b) mult
     | false=>
      match Nat.beq ob 0 with
      | true=>
       match Nat.beq oc 0 with
       | true=>_G 0 mult
       | false=>
        let (ga,csa):=_aX oa a
        match Nat.beq ga gcBase with
        | true=>_G (_J (_cz s0 s2 csa csc a c) (_cz s2 s0 csc csa c a)) mult
        | false=>match Nat.ble ga gcBase with
         | true=>_G (_cz s0 s2 csa csc a c) mult
         | false=>_G (_cz s2 s0 csc csa c a) mult
      | false=>
       match Nat.beq oc 0 with
       | true=>
        let (ga,csa):=_aX oa a;let (gb,csb):=_aX ob b
        match Nat.beq ga gb with
        | true=>_G (_J (_cz s0 s1 csa csb a b) (_cz s1 s0 csb csa b a)) mult
        | false=>match Nat.ble ga gb with
         | true=>_G (_cz s0 s1 csa csb a b) mult
         | false=>_G (_cz s1 s0 csb csa b a) mult
       | false=>
        let (ga,csa):=_aX oa a;let (gb,csb):=_aX ob b
        let f0:=Nat.add (match Nat.beq s0 s1 with | true=>1 | false=>0) (match Nat.beq s0 s2 with | true=>1 | false=>0)
        let f1:=Nat.add (match Nat.beq s1 s0 with | true=>1 | false=>0) (match Nat.beq s1 s2 with | true=>1 | false=>0)
        let f2:=Nat.add (match Nat.beq s2 s0 with | true=>1 | false=>0) (match Nat.beq s2 s1 with | true=>1 | false=>0)
        _G (_cP s0 s1 s2
         (Nat.add (Nat.mul f0 2097152) ga)
         (Nat.add (Nat.mul f1 2097152) gb)
         (Nat.add (Nat.mul f2 2097152) gcBase)
         csa csb csc a b c) mult
def _au (s0 s1 s2:Nat) (a b c:N6) (mult:ZN):KV:=
 let oc:=c.ord
 match Nat.beq oc 1 with
 | true=>.nil
 | false=>
  match Nat.beq oc 0 with
  | true=>_at s0 s1 s2 a b c 0 0 0 mult
  | false=>
   let (gc,csc):=_aX oc c
   _at s0 s1 s2 a b c oc gc csc mult
def _bU (k:Nat):Nat × N6 × N6 × N6:=
 let t:=Nat.div (Nat.sub k 1) 2
 let lbl:=Nat.mod t 8
 let b0:=Nat.div t 8
 let r0:=Nat.mod b0 4096
 let r1:=Nat.mod (Nat.div b0 4096) 4096
 let r2:=Nat.mod (Nat.div b0 16777216) 4096
 let r3:=Nat.mod (Nat.div b0 68719476736) 4096
 let r4:=Nat.mod (Nat.div b0 281474976710656) 4096
 let r5:=Nat.div b0 1152921504606846976
 let x (r:Nat):=match Nat.beq r 0 with | true=>8 | false=>Nat.mod r 16
 let y (r:Nat):=match Nat.beq r 0 with | true=>8 | false=>Nat.mod (Nat.div r 16) 16
 let z (r:Nat):=match Nat.beq r 0 with | true=>8 | false=>Nat.div r 256
 (lbl,⟨x r0,x r1,x r2,x r3,x r4,x r5⟩,
  ⟨y r0,y r1,y r2,y r3,y r4,y r5⟩,
  ⟨z r0,z r1,z r2,z r3,z r4,z r5⟩)
def _af (x y z w:Nat):Nat:=
 let c:=Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 (Nat.add z (Nat.mul 16 w)))))
 match Nat.beq c 34952 with | true=>0 | false=>c
def _et (cs:Nat):N6 → N6 → N6 → N6 → Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩,⟨c0,c1,c2,c3,c4,c5⟩,⟨d0,d1,d2,d3,d4,d5⟩=>
  _cU (_af a0 b0 c0 d0) (_af a1 b1 c1 d1) (_af a2 b2 c2 d2)
   (_af a3 b3 c3 d3) (_af a4 b4 c4 d4) (_af a5 b5 c5 d5)
   fun s0 s1 s2 s3 s4 s5=>
    let body:=
     match Nat.beq cs 1 with
     | true=>_cW 65536 s0 s1 s2 s3 s4 s5
     | false=>
      match Nat.beq cs 2 with
      | true=>_aL 65536 69904 s0 s1 s2 s3 s4 s5
      | false=>_J (_cW 65536 s0 s1 s2 s3 s4 s5) (_aL 65536 69904 s0 s1 s2 s3 s4 s5)
    Nat.mul body 2
def _a (cs0 cs1 cs2 cs3:Nat) (c0 c1 c2 c3:N6):Nat:=
 let cs:=match Nat.beq cs0 0 with
  | true=>match Nat.beq cs1 0 with
   | true=>match Nat.beq cs2 0 with | true=>cs3 | false=>cs2
   | false=>cs1
  | false=>cs0
 _et cs c0 c1 c2 c3
def _gc (p:Nat × Nat × N6):List (Nat × Nat × N6) → List (Nat × Nat × N6)
 | []=>[p]
 | q :: qs=>match Nat.ble p.1 q.1 with | true=>p :: q :: qs | false=>q :: _gc p qs
def _aK:List N6 → List (Nat × Nat × N6)
 | []=>[]
 | c :: cs=>let (s,cs0):=_fP c;_gc (s,cs0,c) (_aK cs)
def _fI:List (Nat × Nat × N6) → List (Nat × Nat × N6) → Nat
 | [],[]=>0
 | (s1,_,_) :: xs,(s2,_,_) :: ys=>
  match Nat.beq s1 s2 with
  | true=>_fI xs ys
  | false=>match Nat.ble s1 s2 with | true=>1 | false=>2
 | [],_=>1
 | _,[]=>2
def _dZ (s0 s1 s2 cs0 cs1 cs2:Nat) (c0 c1 c2:N6):Nat:=
 match Nat.beq s0 s2 with
 | true=>
  _J (_J (_a cs0 cs1 cs2 0 c0 c1 c2 N6.zero) (_a cs0 cs2 cs1 0 c0 c2 c1 N6.zero))
   (_J (_J (_a cs1 cs0 cs2 0 c1 c0 c2 N6.zero) (_a cs1 cs2 cs0 0 c1 c2 c0 N6.zero))
    (_J (_a cs2 cs0 cs1 0 c2 c0 c1 N6.zero) (_a cs2 cs1 cs0 0 c2 c1 c0 N6.zero)))
 | false=>
  match Nat.beq s0 s1 with
  | true=>_J (_a cs0 cs1 cs2 0 c0 c1 c2 N6.zero) (_a cs1 cs0 cs2 0 c1 c0 c2 N6.zero)
  | false=>
   match Nat.beq s1 s2 with
   | true=>_J (_a cs0 cs1 cs2 0 c0 c1 c2 N6.zero) (_a cs0 cs2 cs1 0 c0 c2 c1 N6.zero)
   | false=>_a cs0 cs1 cs2 0 c0 c1 c2 N6.zero
def _dY (s0 s1 s2 s3 cs0 cs1 cs2 cs3:Nat) (c0 c1 c2 c3:N6):Nat:=
 let p3 (q0 q1 q2 q3:Nat) (d0 d1 d2 d3:N6):=
  _J (_J (_a q0 q1 q2 q3 d0 d1 d2 d3) (_a q0 q2 q1 q3 d0 d2 d1 d3))
   (_J (_J (_a q1 q0 q2 q3 d1 d0 d2 d3) (_a q1 q2 q0 q3 d1 d2 d0 d3))
    (_J (_a q2 q0 q1 q3 d2 d0 d1 d3) (_a q2 q1 q0 q3 d2 d1 d0 d3)))
 let p3tail (q0 q1 q2 q3:Nat) (d0 d1 d2 d3:N6):=
  _J (_J (_a q0 q1 q2 q3 d0 d1 d2 d3) (_a q0 q1 q3 q2 d0 d1 d3 d2))
   (_J (_J (_a q0 q2 q1 q3 d0 d2 d1 d3) (_a q0 q2 q3 q1 d0 d2 d3 d1))
    (_J (_a q0 q3 q1 q2 d0 d3 d1 d2) (_a q0 q3 q2 q1 d0 d3 d2 d1)))
 match Nat.beq s0 s3 with
 | true=>
  _J (_J (p3tail cs0 cs1 cs2 cs3 c0 c1 c2 c3) (p3tail cs1 cs0 cs2 cs3 c1 c0 c2 c3))
   (_J (p3tail cs2 cs0 cs1 cs3 c2 c0 c1 c3) (p3tail cs3 cs0 cs1 cs2 c3 c0 c1 c2))
 | false=>
  match Nat.beq s0 s2 with
  | true=>p3 cs0 cs1 cs2 cs3 c0 c1 c2 c3
  | false=>
   match Nat.beq s1 s3 with
   | true=>p3tail cs0 cs1 cs2 cs3 c0 c1 c2 c3
   | false=>
    match Nat.beq s0 s1 with
    | true=>
     match Nat.beq s2 s3 with
     | true=>
      _J (_J (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3) (_a cs1 cs0 cs2 cs3 c1 c0 c2 c3))
       (_J (_a cs0 cs1 cs3 cs2 c0 c1 c3 c2) (_a cs1 cs0 cs3 cs2 c1 c0 c3 c2))
     | false=>_J (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3) (_a cs1 cs0 cs2 cs3 c1 c0 c2 c3)
    | false=>
     match Nat.beq s1 s2 with
     | true=>_J (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3) (_a cs0 cs2 cs1 cs3 c0 c2 c1 c3)
     | false=>
      match Nat.beq s2 s3 with
      | true=>_J (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3) (_a cs0 cs1 cs3 cs2 c0 c1 c3 c2)
      | false=>_a cs0 cs1 cs2 cs3 c0 c1 c2 c3
def _av:List (Nat × Nat × N6) → Nat
 | []=>0
 | [(_,cs0,c0)]=>_a cs0 0 0 0 c0 N6.zero N6.zero N6.zero
 | [(s0,cs0,c0),(s1,cs1,c1)]=>
  match Nat.beq s0 s1 with
  | true=>_J (_a cs0 cs1 0 0 c0 c1 N6.zero N6.zero) (_a cs1 cs0 0 0 c1 c0 N6.zero N6.zero)
  | false=>_a cs0 cs1 0 0 c0 c1 N6.zero N6.zero
 | [(s0,cs0,c0),(s1,cs1,c1),(s2,cs2,c2)]=>_dZ s0 s1 s2 cs0 cs1 cs2 c0 c1 c2
 | (s0,cs0,c0) :: (s1,cs1,c1) :: (s2,cs2,c2) :: (s3,cs3,c3) :: _=>_dY s0 s1 s2 s3 cs0 cs1 cs2 cs3 c0 c1 c2 c3
def _q:List N6 → List N6
 | []=>[]
 | r :: rs=>match r.isZero with | true=>_q rs | false=>r :: _q rs
def _y (rs:List N6) (i:Nat):N6:=
 match rs,i with
 | r :: _,0=>r
 | _ :: rest,k+1=>_y rest k
 | [],_=>N6.zero
def _m (rs:List N6) (j:Nat):N6:=
 ⟨(_y rs 0).get j,(_y rs 1).get j,(_y rs 2).get j,
  (_y rs 3).get j,(_y rs 4).get j,(_y rs 5).get j⟩
def _cp:List N6 → List N6
 | [⟨a0,a1,a2,a3,a4,a5⟩]=>
  _q [⟨a0,8,8,8,8,8⟩,⟨a1,8,8,8,8,8⟩,⟨a2,8,8,8,8,8⟩,⟨a3,8,8,8,8,8⟩,⟨a4,8,8,8,8,8⟩,⟨a5,8,8,8,8,8⟩]
 | [⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩]=>
  _q [⟨a0,b0,8,8,8,8⟩,⟨a1,b1,8,8,8,8⟩,⟨a2,b2,8,8,8,8⟩,⟨a3,b3,8,8,8,8⟩,⟨a4,b4,8,8,8,8⟩,⟨a5,b5,8,8,8,8⟩]
 | [⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩,⟨c0,c1,c2,c3,c4,c5⟩]=>
  _q [⟨a0,b0,c0,8,8,8⟩,⟨a1,b1,c1,8,8,8⟩,⟨a2,b2,c2,8,8,8⟩,⟨a3,b3,c3,8,8,8⟩,⟨a4,b4,c4,8,8,8⟩,⟨a5,b5,c5,8,8,8⟩]
 | [⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩,⟨c0,c1,c2,c3,c4,c5⟩,⟨d0,d1,d2,d3,d4,d5⟩]=>
  _q [⟨a0,b0,c0,d0,8,8⟩,⟨a1,b1,c1,d1,8,8⟩,⟨a2,b2,c2,d2,8,8⟩,⟨a3,b3,c3,d3,8,8⟩,⟨a4,b4,c4,d4,8,8⟩,⟨a5,b5,c5,d5,8,8⟩]
 | [⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩,⟨c0,c1,c2,c3,c4,c5⟩,⟨d0,d1,d2,d3,d4,d5⟩,⟨e0,e1,e2,e3,e4,e5⟩]=>
  _q [⟨a0,b0,c0,d0,e0,8⟩,⟨a1,b1,c1,d1,e1,8⟩,⟨a2,b2,c2,d2,e2,8⟩,⟨a3,b3,c3,d3,e3,8⟩,⟨a4,b4,c4,d4,e4,8⟩,⟨a5,b5,c5,d5,e5,8⟩]
 | ⟨a0,a1,a2,a3,a4,a5⟩ :: ⟨b0,b1,b2,b3,b4,b5⟩ :: ⟨c0,c1,c2,c3,c4,c5⟩ :: ⟨d0,d1,d2,d3,d4,d5⟩ :: ⟨e0,e1,e2,e3,e4,e5⟩ :: ⟨f0,f1,f2,f3,f4,f5⟩ :: _=>
  _q [⟨a0,b0,c0,d0,e0,f0⟩,⟨a1,b1,c1,d1,e1,f1⟩,⟨a2,b2,c2,d2,e2,f2⟩,⟨a3,b3,c3,d3,e3,f3⟩,⟨a4,b4,c4,d4,e4,f4⟩,⟨a5,b5,c5,d5,e5,f5⟩]
 | []=>[]
def _ec:List N6 → List N6
 | [⟨a0,a1,a2,a3,_,_⟩]=>
  _q [⟨a0,8,8,8,8,8⟩,⟨a1,8,8,8,8,8⟩,⟨a2,8,8,8,8,8⟩,⟨a3,8,8,8,8,8⟩]
 | [⟨a0,a1,a2,a3,_,_⟩,⟨b0,b1,b2,b3,_,_⟩]=>
  _q [⟨a0,b0,8,8,8,8⟩,⟨a1,b1,8,8,8,8⟩,⟨a2,b2,8,8,8,8⟩,⟨a3,b3,8,8,8,8⟩]
 | [⟨a0,a1,a2,a3,_,_⟩,⟨b0,b1,b2,b3,_,_⟩,⟨c0,c1,c2,c3,_,_⟩]=>
  _q [⟨a0,b0,c0,8,8,8⟩,⟨a1,b1,c1,8,8,8⟩,⟨a2,b2,c2,8,8,8⟩,⟨a3,b3,c3,8,8,8⟩]
 | [⟨a0,a1,a2,a3,_,_⟩,⟨b0,b1,b2,b3,_,_⟩,⟨c0,c1,c2,c3,_,_⟩,⟨d0,d1,d2,d3,_,_⟩]=>
  _q [⟨a0,b0,c0,d0,8,8⟩,⟨a1,b1,c1,d1,8,8⟩,⟨a2,b2,c2,d2,8,8⟩,⟨a3,b3,c3,d3,8,8⟩]
 | [⟨a0,a1,a2,a3,_,_⟩,⟨b0,b1,b2,b3,_,_⟩,⟨c0,c1,c2,c3,_,_⟩,⟨d0,d1,d2,d3,_,_⟩,⟨e0,e1,e2,e3,_,_⟩]=>
  _q [⟨a0,b0,c0,d0,e0,8⟩,⟨a1,b1,c1,d1,e1,8⟩,⟨a2,b2,c2,d2,e2,8⟩,⟨a3,b3,c3,d3,e3,8⟩]
 | ⟨a0,a1,a2,a3,_,_⟩ :: ⟨b0,b1,b2,b3,_,_⟩ :: ⟨c0,c1,c2,c3,_,_⟩ :: ⟨d0,d1,d2,d3,_,_⟩ :: ⟨e0,e1,e2,e3,_,_⟩ :: ⟨f0,f1,f2,f3,_,_⟩ :: _=>
  _q [⟨a0,b0,c0,d0,e0,f0⟩,⟨a1,b1,c1,d1,e1,f1⟩,⟨a2,b2,c2,d2,e2,f2⟩,⟨a3,b3,c3,d3,e3,f3⟩]
 | []=>[]
def _u (rows:List N6):Bool × Nat:=
 let ok0:=Nat.ble (_az rows) 6&&_cA N6.inBounds rows
 let nzR:=_q rows
 match nzR with
 | []=>(ok0,0)
 | _=>
  let nr:=_az nzR
  let nzC:=_cp nzR
  match nzC with
  | []=>(ok0,0)
  | _=>
   let nc:=_az nzC
   let ok:=ok0&&Nat.ble (_J nr nc) 4
   match Nat.ble nc nr with
   | true=>
    match Nat.ble nr nc with
    | true=>
     let sC:=_aK nzC
     let sR:=_aK nzR
     let cmp:=_fI sC sR
     (ok,match Nat.beq cmp 1 with
      | true=>_av sC
      | false=>match Nat.beq cmp 2 with
       | true=>_av sR
       | false=>_J (_av sC) (_av sR))
    | false=>(ok,_av (_aK nzC))
   | false=>(ok,_av (_aK nzR))
def _i (k:Nat):List N6:=
 let b0:=Nat.div k 2
 let r0:=Nat.mod b0 65536
 let r1:=Nat.mod (Nat.div b0 65536) 65536
 let r2:=Nat.mod (Nat.div b0 4294967296) 65536
 let r3:=Nat.mod (Nat.div b0 281474976710656) 65536
 let r4:=Nat.mod (Nat.div b0 18446744073709551616) 65536
 let r5:=Nat.div b0 1208925819614629174706176
 let dec (r:Nat) (rest:List N6):List N6:=
  match Nat.beq r 0 with
  | true=>rest
  | false=>⟨Nat.mod r 16,Nat.mod (Nat.div r 16) 16,Nat.mod (Nat.div r 256) 16,Nat.div r 4096,8,8⟩ :: rest
 dec r0 (dec r1 (dec r2 (dec r3 (dec r4 (dec r5 [])))))
def ZN.toReal (z:ZN):ℝ:=(z.p:ℝ) - (z.n:ℝ)
lemma ZN.toReal_zero:ZN.zero.toReal=0:=by simp [ZN.toReal,ZN.zero]
lemma ZN.toReal_neg (z:ZN):z.neg.toReal=-z.toReal:=by simp [ZN.toReal,ZN.neg]
lemma ZN.toReal_scaleNat (k:Nat) (z:ZN):(ZN.scaleNat k z).toReal=(k:ℝ)*z.toReal:=by
 simp [ZN.toReal,ZN.scaleNat];ring
lemma ZN.toReal_norm (p n:Nat):(ZN.norm p n).toReal=(p:ℝ) - (n:ℝ):=by
 dsimp only [ZN.norm]
 by_cases h:p ≤ n
 · have hb:Nat.ble p n=true:=ble_eq.mpr h
   rw [hb];simp [ZN.toReal,Nat.cast_sub h]
 · have hlt:n ≤ p:=Nat.le_of_not_le h
   have hb:Nat.ble p n=false:=by
    cases hc:Nat.ble p n with
    | false=>rfl
    | true=>exact False.elim (h (ble_eq.mp hc))
   rw [hb];simp [ZN.toReal,Nat.cast_sub hlt]
lemma ZN.toReal_add (a b:ZN):(ZN.add a b).toReal=a.toReal+b.toReal:=by
 rw [ZN.add,ZN.toReal_norm];simp [ZN.toReal];ring
lemma ZN.toReal_mul (a b:ZN):(ZN.mul a b).toReal=a.toReal*b.toReal:=by
 rw [ZN.mul,ZN.toReal_norm];simp [ZN.toReal];ring
lemma ZN.toReal_isZero {z:ZN} (h:z.isZero=true):z.toReal=0:=by
 have heq:z.p=z.n:=beq_eq.mp h
 simp [ZN.toReal,heq]
lemma _C (a b:Nat):Nat.add a b=a+b:=rfl
lemma _bd (a b:Nat):Nat.sub a b=a - b:=rfl
lemma _bl (a b:Nat):Nat.mul a b=a*b:=rfl
lemma _dq (a b:Nat):Nat.div a b=a/b:=rfl
lemma _aF (a b:Nat):Nat.mod a b=a % b:=rfl
lemma _V (a0 a1 a2 a3 a4 a5:Nat):(N6.mk a0 a1 a2 a3 a4 a5).get 0=a0:=rfl
lemma _U (a0 a1 a2 a3 a4 a5:Nat):(N6.mk a0 a1 a2 a3 a4 a5).get 1=a1:=rfl
lemma _T (a0 a1 a2 a3 a4 a5:Nat):(N6.mk a0 a1 a2 a3 a4 a5).get 2=a2:=rfl
lemma _S (a0 a1 a2 a3 a4 a5:Nat):(N6.mk a0 a1 a2 a3 a4 a5).get 3=a3:=rfl
lemma _R (a0 a1 a2 a3 a4 a5:Nat):(N6.mk a0 a1 a2 a3 a4 a5).get 4=a4:=rfl
lemma _Z (a0 a1 a2 a3 a4 a5:Nat):(N6.mk a0 a1 a2 a3 a4 a5).get 5=a5:=rfl
lemma ZN.abs_toReal (z:ZN):|z.toReal|=(z.abs:ℝ):=by
 dsimp only [ZN.abs,ZN.toReal]
 simp only [_bd]
 by_cases h:z.p ≤ z.n
 · have hb:Nat.ble z.p z.n=true:=ble_eq.mpr h
   rw [hb];dsimp only
   rw [abs_of_nonpos (by linarith [Nat.cast_le (α:=ℝ).mpr h]),Nat.cast_sub h];ring
 · have hlt:z.n ≤ z.p:=Nat.le_of_not_le h
   have hb:Nat.ble z.p z.n=false:=by
    cases hc:Nat.ble z.p z.n with
    | false=>rfl
    | true=>exact False.elim (h (ble_eq.mp hc))
   rw [hb];dsimp only
   rw [abs_of_nonneg (by linarith [Nat.cast_le (α:=ℝ).mpr hlt]),Nat.cast_sub hlt]
lemma ZN.divExact_sound {z:ZN} {d:Nat} (h:(z.divExact d).1=true) :
 (d:ℝ)*(z.divExact d).2.toReal=z.toReal:=by
 dsimp only [ZN.divExact] at h ⊢
 simp only [_dq,_aF] at h ⊢
 cases hp0:Nat.beq (z.p % d) 0
 · rw [hp0] at h;cases h
 · rw [hp0] at h;dsimp only at h
   have hp:z.p % d=0:=beq_eq.mp hp0
   have hn:z.n % d=0:=beq_eq.mp h
   have hdp:d*(z.p/d)=z.p:=by have:=Nat.div_add_mod z.p d;omega
   have hdn:d*(z.n/d)=z.n:=by have:=Nat.div_add_mod z.n d;omega
   dsimp only [ZN.toReal]
   have hdpR:(d:ℝ)*((z.p/d:Nat):ℝ)=(z.p:ℝ):=by exact_mod_cast hdp
   have hdnR:(d:ℝ)*((z.n/d:Nat):ℝ)=(z.n:ℝ):=by exact_mod_cast hdn
   linarith
def N6.toVec (v:N6):Fin 6 → ℤ:=fun i=>(v.get i.val:ℤ) - 8
lemma N6.toVec_zero:N6.zero.toVec=0:=by
 ext i;fin_cases i <;> rfl
lemma N6.isZero_sound {v:N6} (h:v.isZero=true):v.toVec=0:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [N6.isZero,and_eq_true,beq_eq] at h
 rcases h with ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
 subst h0 h1 h2 h3 h4 h5
 exact N6.toVec_zero
lemma N6.inBounds_iff (v:N6) :
 v.inBounds=true ↔
  1 ≤ v.a0 ∧ v.a0 ≤ 15 ∧ 1 ≤ v.a1 ∧ v.a1 ≤ 15 ∧
  1 ≤ v.a2 ∧ v.a2 ≤ 15 ∧ 1 ≤ v.a3 ∧ v.a3 ≤ 15 ∧
  1 ≤ v.a4 ∧ v.a4 ≤ 15 ∧ 1 ≤ v.a5 ∧ v.a5 ≤ 15:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 simp [N6.inBounds,ble_eq,and_assoc]
lemma N6.toVec_neg {v:N6} (hb:v.inBounds=true):v.neg.toVec=-v.toVec:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rw [N6.inBounds_iff] at hb;dsimp only at hb
 ext ⟨iv,hiv⟩
 interval_cases iv <;>
  simp only [N6.toVec,N6.neg,Pi.neg_apply,_V,_U,_T,_S,_R,_Z,_bd] <;>
  omega
lemma N6.inBounds_neg {v:N6} (hb:v.inBounds=true):v.neg.inBounds=true:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rw [N6.inBounds_iff] at hb ⊢
 dsimp only [N6.neg] at *;simp only [_bd];omega
lemma N6.addSafe_iff (a b:N6) :
 a.addSafe b=true ↔
  9 ≤ a.a0+b.a0 ∧ a.a0+b.a0 ≤ 23 ∧ 9 ≤ a.a1+b.a1 ∧ a.a1+b.a1 ≤ 23 ∧
  9 ≤ a.a2+b.a2 ∧ a.a2+b.a2 ≤ 23 ∧ 9 ≤ a.a3+b.a3 ∧ a.a3+b.a3 ≤ 23 ∧
  9 ≤ a.a4+b.a4 ∧ a.a4+b.a4 ≤ 23 ∧ 9 ≤ a.a5+b.a5 ∧ a.a5+b.a5 ≤ 23:=by
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩;rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 simp [N6.addSafe,ble_eq,_C,and_assoc]
lemma N6.toVec_add {a b:N6} (hs:a.addSafe b=true):(a.add b).toVec=a.toVec+b.toVec:=by
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩;rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 rw [N6.addSafe_iff] at hs;dsimp only at hs
 ext ⟨iv,hiv⟩
 interval_cases iv <;>
  simp only [N6.toVec,N6.add,Pi.add_apply,_V,_U,_T,_S,_R,_Z,_C,_bd] <;>
  omega
lemma N6.inBounds_add {a b:N6} (hs:a.addSafe b=true):(a.add b).inBounds=true:=by
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩;rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 rw [N6.addSafe_iff] at hs
 rw [N6.inBounds_iff];dsimp only [N6.add] at *;simp only [_C,_bd];omega
lemma N6.isBal_sound {v:N6} (hb:v.isBal=true):∑i:Fin 6,v.toVec i=0:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [N6.isBal,beq_eq,_C] at hb
 simp only [Fin.sum_univ_six,N6.toVec,Fin.val_zero,Fin.val_one,Fin.val_two,
  show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
  show (5:Fin 6).val=5 from rfl,
  _V,_U,_T,_S,_R,_Z]
 omega
lemma N6.ord_sound (v:N6):(v.ord:ℤ)=_bf v.toVec:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [_bf,Fin.sum_univ_six,N6.ord,N6.toVec,Fin.val_zero,Fin.val_one,Fin.val_two,
  show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
  show (5:Fin 6).val=5 from rfl,
  _V,_U,_T,_S,_R,_Z,_C,_bd]
 have h:∀ x:Nat,((x - 8:Nat):ℤ)=max ((x:ℤ) - 8) 0:=fun x=>by omega
 simp only [Nat.cast_add,h];ring
lemma _bk (xs:List α):_az xs=xs.length:=by
 induction xs with
 | nil=>rfl
 | cons _ _ ih=>simp [_az,ih]
lemma _dK {α:Type} (p:α → Bool) (xs:List α) :
 _cA p xs=true ↔ ∀ x∈xs,p x=true:=by
 induction xs with
 | nil=>simp [_cA]
 | cons x xs ih=>
  dsimp only [_cA]
  cases hx:p x
  · simp only [Bool.false_eq_true,false_iff,not_forall]
    exact ⟨x,List.mem_cons_self ..,by simp [hx]⟩
  · simp only [ih,mem_cons,forall_eq_or_imp,hx,true_and]
lemma _eX {α β:Type} (f:α → β) (xs:List α):_be f xs=xs.map f:=by
 induction xs with
 | nil=>rfl
 | cons _ _ ih=>simp [_be,ih]
lemma _ca {α:Type} {l₁ l₂:List α} (h:l₁.Perm l₂) :
 ∃ e:Fin l₁.length ≃ Fin l₂.length,∀ i:Fin l₁.length,l₁[i]=l₂[e i]:=by
 induction h with
 | nil=>exact ⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
 | cons x h ih=>
  rcases ih with ⟨e,he⟩
  refine ⟨{
   toFun:=Fin.cases 0 (fun i=>(e i).succ)
   invFun:=Fin.cases 0 (fun i=>(e.symm i).succ)
   left_inv:=fun i=>Fin.cases (by simp) (fun j=>by simp) i
   right_inv:=fun i=>Fin.cases (by simp) (fun j=>by simp) i
  },fun i=>?_⟩
  cases i using Fin.cases with
  | zero=>rfl
  | succ j=>simpa using he j
 | swap x y l=>
  refine ⟨Equiv.swap ⟨0,by simp⟩ ⟨1,by simp⟩,fun i=>?_⟩
  cases i using Fin.cases with
  | zero=>simp
  | succ j=>
   cases j using Fin.cases with
   | zero=>simp
   | succ k=>
    have h0:k.succ.succ ≠ ⟨0,by simp⟩:=by intro h;simp [Fin.ext_iff] at h
    have h1:k.succ.succ ≠ ⟨1,by simp⟩:=by intro h;simp [Fin.ext_iff] at h
    have hsw:(Equiv.swap (⟨0,by simp⟩:Fin (y :: x :: l).length) ⟨1,by simp⟩) k.succ.succ=k.succ.succ:=
     Equiv.swap_apply_of_ne_of_ne h0 h1
    have hval:((Equiv.swap (⟨0,by simp⟩:Fin (y :: x :: l).length) ⟨1,by simp⟩) k.succ.succ).val=k.succ.succ.val:=
     congrArg Fin.val hsw
    simp only [Fin.getElem_fin,hval];rfl
 | trans _ _ ih1 ih2=>
  rcases ih1 with ⟨e1,he1⟩
  rcases ih2 with ⟨e2,he2⟩
  exact ⟨e1.trans e2,fun i=>(he1 i).trans (he2 (e1 i))⟩
lemma _gs (a:Nat) (xs:List Nat):(_gb a xs).Perm (a :: xs):=by
 induction xs with
 | nil=>exact List.Perm.refl _
 | cons y ys ih=>
  dsimp only [_gb]
  cases Nat.ble a y
  · exact (List.Perm.cons y ih).trans (swap a y ys)
  · exact List.Perm.refl _
lemma _gF {α:Type} (a b:Nat) (k:Nat → Nat → α) (P:α → Prop)
 (h1:P (k a b)) (h2:P (k b a)):P (cs2 a b k):=by
 dsimp only [cs2];cases Nat.ble a b
 · exact h2
 · exact h1
lemma _L {α:Type} (a b:Nat) (k:Nat → Nat → α) (P:α → Prop)
 (h:∀ x y,[x,y].Perm [a,b] → P (k x y)):P (cs2 a b k):=
 _gF a b k P (h a b (List.Perm.refl _)) (h b a (swap a b []))
lemma _bZ {f:Fin 6 → Nat} {s0 s1 s2 s3 s4 s5:Nat}
 (hp:[s0,s1,s2,s3,s4,s5].Perm [f 0,f 1,f 2,f 3,f 4,f 5]) :
 ∃ ρ:P6,
  s0=f (ρ 0) ∧ s1=f (ρ 1) ∧ s2=f (ρ 2) ∧ s3=f (ρ 3) ∧ s4=f (ρ 4) ∧ s5=f (ρ 5):=by
 rcases _ca hp with ⟨e,he⟩
 have hget:∀ i:Fin 6,[f 0,f 1,f 2,f 3,f 4,f 5][i.val]=f i:=fun i=>by
  fin_cases i <;> rfl
 refine ⟨e,?_,?_,?_,?_,?_,?_⟩
 · exact (he 0).trans (hget (e 0))
 · exact (he 1).trans (hget (e 1))
 · exact (he 2).trans (hget (e 2))
 · exact (he 3).trans (hget (e 3))
 · exact (he 4).trans (hget (e 4))
 · exact (he 5).trans (hget (e 5))
lemma _bL {α:Type} (f:Fin 6 → Nat)
 (k:Nat → Nat → Nat → Nat → Nat → Nat → α) (P:α → Prop)
 (hk:∀ ρ:P6,P (k (f (ρ 0)) (f (ρ 1)) (f (ρ 2)) (f (ρ 3)) (f (ρ 4)) (f (ρ 5)))) :
 P (_cU (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) k):=by
 dsimp only [_cU]
 apply _L;intro a0 a1 h01
 apply _L;intro a2 a3 h23
 apply _L;intro a4 a5 h45
 apply _L;intro b0 b2 hb02
 apply _L;intro b1 b3 hb13
 apply _L;intro c0 c4 hc04
 apply _L;intro c3 c5 hc35
 apply _L;intro d2 d4 hd24
 apply _L;intro d1 d3 hd13
 apply _L;intro e1 e2 he12
 apply _L;intro e3 e4 he34
 apply _L;intro f2 f3 hf23
 have hp:[c0,e1,f2,f3,e4,c5].Perm [f 0,f 1,f 2,f 3,f 4,f 5]:=by
  have p1:[c0,e1,f2,f3,e4,c5].Perm [c0,e1,e2,e3,e4,c5]:=
   List.Perm.cons c0 (List.Perm.cons e1 (by simpa using hf23.append_right [e4,c5]))
  have p2:[c0,e1,e2,e3,e4,c5].Perm [c0,d1,d2,d3,d4,c5]:=
   List.Perm.cons c0 ((he12.append (he34.append_right [c5])))
  have p3:[c0,d1,d2,d3,d4,c5].Perm [c0,b1,b2,c3,c4,c5]:=by
   have h13:[d1,d3].Perm [b1,c3]:=hd13
   have h24:[d2,d4].Perm [b2,c4]:=hd24
   have hcomb:([d1,d3] ++ [d2,d4]).Perm ([b1,c3] ++ [b2,c4]):=h13.append h24
   have hsw1:[d1,d2,d3,d4].Perm [d1,d3,d2,d4]:=List.Perm.cons d1 (swap d3 d2 [d4])
   have hsw2:[b1,c3,b2,c4].Perm [b1,b2,c3,c4]:=List.Perm.cons b1 (swap b2 c3 [c4])
   exact List.Perm.cons c0 ((hsw1.trans (hcomb.trans hsw2)).append_right [c5])
  have p4:[c0,b1,b2,c3,c4,c5].Perm [b0,b1,b2,b3,a4,a5]:=by
   have h04:[c0,c4].Perm [b0,a4]:=hc04
   have h35:[c3,c5].Perm [b3,a5]:=hc35
   have hcomb:([c0,c4] ++ [c3,c5] ++ [b1,b2]).Perm ([b0,a4] ++ [b3,a5] ++ [b1,b2]):=
    (h04.append h35).append_right [b1,b2]
   have hL:[c0,b1,b2,c3,c4,c5].Perm [c0,c4,c3,c5,b1,b2]:=by
    refine List.Perm.cons c0 ?_
    have h1:([b1,b2] ++ [c3,c4,c5]).Perm ([c3,c4,c5] ++ [b1,b2]):=List.perm_append_comm
    have h2:[c3,c4,c5].Perm [c4,c3,c5]:=swap c4 c3 [c5]
    exact h1.trans (h2.append_right [b1,b2])
   have hR:[b0,a4,b3,a5,b1,b2].Perm [b0,b1,b2,b3,a4,a5]:=by
    refine List.Perm.cons b0 ?_
    have h1:([a4,b3,a5] ++ [b1,b2]).Perm ([b1,b2] ++ [a4,b3,a5]):=List.perm_append_comm
    have h2:[a4,b3,a5].Perm [b3,a4,a5]:=swap b3 a4 [a5]
    exact h1.trans (List.Perm.append_left [b1,b2] h2)
   exact hL.trans (hcomb.trans hR)
  have p5:[b0,b1,b2,b3,a4,a5].Perm [a0,a1,a2,a3,a4,a5]:=by
   have hcomb:([b0,b2] ++ [b1,b3]).Perm ([a0,a2] ++ [a1,a3]):=hb02.append hb13
   have hL:[b0,b1,b2,b3].Perm [b0,b2,b1,b3]:=List.Perm.cons b0 (swap b2 b1 [b3])
   have hR:[a0,a2,a1,a3].Perm [a0,a1,a2,a3]:=List.Perm.cons a0 (swap a1 a2 [a3])
   exact (hL.trans (hcomb.trans hR)).append_right [a4,a5]
  have p6:[a0,a1,a2,a3,a4,a5].Perm [f 0,f 1,f 2,f 3,f 4,f 5]:=
   (h01.append h23).append h45
  exact p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6))))
 rcases _bZ hp with ⟨ρ,h0,h1,h2,h3,h4,h5⟩
 rw [h0,h1,h2,h3,h4,h5]
 exact hk ρ
def _r (negC x:Nat):Nat:=if x=0 then 0 else negC - x
def _bm (base:Nat):List Nat → Nat
 | []=>0
 | x :: xs=>x+base*_bm base xs
lemma _cH (base z:Nat) (xs:List Nat) :
 _bm base (List.replicate z 0 ++ xs)=base^z*_bm base xs:=by
 induction z with
 | zero=>simp [_bm]
 | succ k ih=>
  simp only [List.replicate_succ,List.cons_append,_bm,ih,zero_add,pow_succ']
  ring
lemma _ga (base t0 t1 t2 t3 t4 t5:Nat) :
 _bm base [t0,t1,t2,t3,t4,t5]=_cW base t0 t1 t2 t3 t4 t5:=by
 simp [_bm,_cW,_C,_bl]
lemma _cf {α:Type} (base negC x:Nat) (z:Nat) (nz:List Nat)
 (k:Nat → Nat → α) (P:α → Prop)
 (hk:∀ z' nz',(List.replicate z' 0 ++ nz').Perm (_r negC x :: (List.replicate z 0 ++ nz)) →
  P (k (base^z') (_bm base nz'))) :
 P (_bG base negC x (base^z) (_bm base nz) k):=by
 dsimp only [_bG]
 cases hx:Nat.beq x 0
 · have hne:x ≠ 0:=fun h=>by rw [beq_eq.mpr h] at hx;cases hx
   have hnc:_r negC x=negC - x:=by simp [_r,hne]
   have hperm:(List.replicate z 0 ++ ((negC - x) :: nz)).Perm (_r negC x :: (List.replicate z 0 ++ nz)):=by
    rw [hnc];exact List.perm_middle
   simpa [_bm,_C,_bl,_bd] using hk z ((negC - x) :: nz) hperm
 · have heq:x=0:=beq_eq.mp hx
   have hnc:_r negC x=0:=by simp [_r,heq]
   have hmul:Nat.mul (base^z) base=base^(z+1):=by simp [_bl,pow_succ]
   rw [hmul]
   exact hk (z+1) nz (by rw [hnc,List.replicate_succ,List.cons_append])
lemma _bo (base negC:Nat) (f:Fin 6 → Nat) :
 ∃ ρ:P6,
  _aL base negC (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) =
   _cW base (_r negC (f (ρ 0))) (_r negC (f (ρ 1))) (_r negC (f (ρ 2)))
    (_r negC (f (ρ 3))) (_r negC (f (ρ 4))) (_r negC (f (ρ 5))):=by
 have h:∃ L:List Nat,L.Perm [_r negC (f 0),_r negC (f 1),_r negC (f 2),
  _r negC (f 3),_r negC (f 4),_r negC (f 5)] ∧
  _aL base negC (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)=_bm base L:=by
  let P:Nat → Prop:=fun r=>∃ L:List Nat,L.Perm [_r negC (f 0),_r negC (f 1),
   _r negC (f 2),_r negC (f 3),_r negC (f 4),_r negC (f 5)] ∧ r=_bm base L
  change P (_bG base negC (f 0) (base^0) (_bm base []) (fun m a=>
   _bG base negC (f 1) m a fun m a=>
   _bG base negC (f 2) m a fun m a=>
   _bG base negC (f 3) m a fun m a=>
   _bG base negC (f 4) m a fun m a=>
   _bG base negC (f 5) m a fun m a=>
   Nat.mul m a))
  refine _cf base negC (f 0) 0 [] _ P fun z0 nz0 hp0=>?_
  refine _cf base negC (f 1) z0 nz0 _ P fun z1 nz1 hp1=>?_
  refine _cf base negC (f 2) z1 nz1 _ P fun z2 nz2 hp2=>?_
  refine _cf base negC (f 3) z2 nz2 _ P fun z3 nz3 hp3=>?_
  refine _cf base negC (f 4) z3 nz3 _ P fun z4 nz4 hp4=>?_
  refine _cf base negC (f 5) z4 nz4 _ P fun z5 nz5 hp5=>?_
  refine ⟨List.replicate z5 0 ++ nz5,?_,?_⟩
  · have hp:(List.replicate z5 0 ++ nz5).Perm
     [_r negC (f 5),_r negC (f 4),_r negC (f 3),
      _r negC (f 2),_r negC (f 1),_r negC (f 0)]:=
     hp5.trans (List.Perm.cons _ (hp4.trans (List.Perm.cons _ (hp3.trans
      (List.Perm.cons _ (hp2.trans (List.Perm.cons _ (hp1.trans (List.Perm.cons _ hp0)))))))))
    have hrev:[_r negC (f 5),_r negC (f 4),_r negC (f 3),
     _r negC (f 2),_r negC (f 1),_r negC (f 0)].Perm
     [_r negC (f 0),_r negC (f 1),_r negC (f 2),
      _r negC (f 3),_r negC (f 4),_r negC (f 5)]:=by
     simpa using List.reverse_perm [_r negC (f 0),_r negC (f 1),_r negC (f 2),
      _r negC (f 3),_r negC (f 4),_r negC (f 5)]
    exact hp.trans hrev
  · rw [_cH];rfl
 rcases h with ⟨L,hperm,heq⟩
 have hlen:L.length=6:=hperm.length_eq
 rcases L with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | _⟩⟩⟩⟩⟩⟩ <;>
  (try simp at hlen)
 rcases _bZ (f:=fun i=>_r negC (f i)) hperm with ⟨ρ,r0,r1,r2,r3,r4,r5⟩
 refine ⟨ρ,?_⟩
 rw [heq,_ga,r0,r1,r2,r3,r4,r5]
def _fO:Nat → Fin 6 | _=>0
def _fN:Nat → Fin 6 | 1=>0 | 5=>0 | _=>1
def _fM:Nat → Fin 6 | 0=>0 | 1=>1 | 2=>0 | 3=>1 | 4=>2 | _=>0
noncomputable def _E (F:MUBFamily) (lbl:Nat) (a b c:N6):ℝ:=
 _j F [(_fO lbl,a.toVec),(_fN lbl,b.toVec),(_fM lbl,c.toVec)]
noncomputable def _b (F:MUBFamily) (rows:List N6):ℝ:=
 _x F (fun i j=>(_y rows i.val).toVec j)
noncomputable def _n (F:MUBFamily) (k:Nat):ℝ:=
 if k=0 then 1
 else if k % 2=1 then
  let (lbl,a,b,c):=_bU k
  _E F lbl a b c
 else
  _b F (_i k)
lemma _aV (F:MUBFamily):_n F 0=1:=by simp [_n]
lemma _dC (F:MUBFamily) (k:Nat):|_n F k| ≤ 1:=by
 dsimp only [_n]
 split_ifs
 · norm_num
 · exact _fs F _
 · exact _fb F _
noncomputable def _e (φ:Nat → ℝ):KV → ℝ
 | .nil=>0
 | .cons k p n xs=>(ZN.mk p n).toReal*φ k+_e φ xs
noncomputable def _f (F:MUBFamily) (xs:KV):ℝ:=_e (_n F) xs
lemma _fU (φ:Nat → ℝ):_e φ .nil=0:=rfl
lemma _z (φ:Nat → ℝ) (k p n:Nat) (xs:KV) :
 _e φ (.cons k p n xs)=(ZN.mk p n).toReal*φ k+_e φ xs:=rfl
lemma _dz (F:MUBFamily):_f F .nil=0:=rfl
lemma _bR (F:MUBFamily) (k p n:Nat) (xs:KV) :
 _f F (.cons k p n xs)=(ZN.mk p n).toReal*_n F k+_f F xs:=rfl
lemma _eZ (φ:Nat → ℝ) (k:Nat) (z:ZN) :
 _e φ (_G k z)=z.toReal*φ k:=by
 rcases z with ⟨p,n⟩;simp [_G,_e]
lemma _bW (φ:Nat → ℝ) (k:Nat) (z:ZN) :
 _e φ (_ba k z)=z.toReal*φ k:=by
 rcases z with ⟨p,n⟩
 dsimp only [_ba]
 cases h:Nat.beq p n
 · simp [_e]
 · have hp:p=n:=beq_eq.mp h
   simp [_e,ZN.toReal,hp]
lemma _w (F:MUBFamily) (k:Nat) (z:ZN) :
 _f F (_G k z)=z.toReal*_n F k:=_eZ (_n F) k z
lemma _cR (F:MUBFamily) (k:Nat) (z:ZN) :
 _f F (_ba k z)=z.toReal*_n F k:=_bW (_n F) k z
lemma _dn (φ:Nat → ℝ) (k1 p1 n1:Nat) (xs:KV) (recXs:KV → KV)
 (hrec:∀ ys,_e φ (recXs ys)=_e φ xs+_e φ ys) :
 ∀ ys,_e φ (_cI k1 p1 n1 xs recXs ys) =
  (ZN.mk p1 n1).toReal*φ k1+_e φ xs+_e φ ys
 | .nil=>by simp [_cI,_e]
 | .cons k2 p2 n2 ys=>by
  dsimp only [_cI]
  cases hle:Nat.ble k1 k2
  · dsimp only
    rw [_z,_dn φ k1 p1 n1 xs recXs hrec ys,_z];ring
  · dsimp only
    cases heq:Nat.beq k1 k2
    · dsimp only
      rw [_z,hrec (.cons k2 p2 n2 ys)];ring
    · dsimp only
      have hk:k1=k2:=beq_eq.mp heq
      subst hk
      cases hz:Nat.beq (Nat.add p1 p2) (Nat.add n1 n2)
      · dsimp only
        have hpn:(ZN.norm (p1+p2) (n1+n2)).toReal=((p1+p2:Nat):ℝ) - ((n1+n2:Nat):ℝ):=
         ZN.toReal_norm (p1+p2) (n1+n2)
        cases hle2:Nat.ble (Nat.add p1 p2) (Nat.add n1 n2)
        · dsimp only
          have hlt:n1+n2 ≤ p1+p2:=by
           by_contra hlt';have:=ble_eq.mpr (Nat.le_of_not_le hlt');rw [_C,_C] at hle2;rw [this] at hle2;cases hle2
          rw [_z,hrec ys,_z]
          simp only [ZN.toReal,_C,_bd,Nat.cast_zero,Nat.cast_sub hlt,Nat.cast_add];ring
        · dsimp only
          have hlt:p1+p2 ≤ n1+n2:=ble_eq.mp hle2
          rw [_z,hrec ys,_z]
          simp only [ZN.toReal,_C,_bd,Nat.cast_zero,Nat.cast_sub hlt,Nat.cast_add];ring
      · dsimp only
        have heq2:p1+p2=n1+n2:=beq_eq.mp hz
        rw [hrec ys,_z]
        have hR:(p1:ℝ)+(p2:ℝ)=(n1:ℝ)+(n2:ℝ):=by exact_mod_cast heq2
        simp only [ZN.toReal]
        linear_combination -hR*φ k1
lemma _bK (φ:Nat → ℝ) :
 ∀ xs ys,_e φ (_s xs ys)=_e φ xs+_e φ ys
 | .nil,ys=>by simp [_s,_e]
 | .cons k1 p1 n1 xs,ys=>by
  dsimp only [_s]
  rw [_dn φ k1 p1 n1 xs (_s xs) (_bK φ xs) ys,_z]
lemma _N (F:MUBFamily) (xs ys:KV) :
 _f F (_s xs ys)=_f F xs+_f F ys:=
 _bK (_n F) xs ys
lemma _M (φ:Nat → ℝ) :
 ∀ (acc:KV) (stk:List KV),
  ((_aC acc stk).map (_e φ)).sum=_e φ acc+(stk.map (_e φ)).sum
 | acc,[]=>by simp [_aC]
 | acc,.nil :: stk=>by simp [_aC,_e]
 | acc,.cons k p n tl :: stk=>by
  simp only [_aC,map_cons,sum_cons,_fU,zero_add]
  rw [_M φ (_s (.cons k p n tl) acc) stk,_bK];ring
lemma _Q (φ:Nat → ℝ) :
 ∀ (acc:KV) (stk:List KV),
  _e φ (_aH acc stk)=_e φ acc+(stk.map (_e φ)).sum
 | acc,[]=>by simp [_aH]
 | acc,.nil :: stk=>by simp [_aH,_Q φ acc stk,_e]
 | acc,.cons k p n tl :: stk=>by
  simp only [_aH,map_cons,sum_cons]
  rw [_Q φ (_s (.cons k p n tl) acc) stk,_bK];ring
lemma _bQ (F:MUBFamily) (acc:KV) (stk:List KV) :
 _f F (_aH acc stk)=_f F acc+(stk.map (_f F)).sum:=
 _Q (_n F) acc stk
lemma _de (φ:Nat → ℝ) (k:Nat) :
 ∀ xs,_e φ (_aT k xs)=(k:ℝ)*_e φ xs
 | .nil=>by simp [_aT,_e]
 | .cons key p n tl=>by
  simp only [_aT,_z,_de φ k tl,ZN.toReal,_bl,Nat.cast_mul];ring
lemma _cu (F:MUBFamily) (k:Nat) (xs:KV) :
 _f F (_aT k xs)=(k:ℝ)*_f F xs:=
 _de (_n F) k xs
lemma _el (φ:Nat → ℝ) :
 ∀ xs acc,_e φ (_fW xs acc)=_e φ xs+_e φ acc
 | .nil,acc=>by simp [_fW,_e]
 | .cons k p n tl,acc=>by
  simp only [_fW,_el φ tl (.cons k p n acc),_z];ring
lemma _gl (F:MUBFamily) (xs acc:KV) :
 _f F (_fW xs acc)=_f F xs+_f F acc:=
 _el (_n F) xs acc
noncomputable def _A (φ0 φ1:Nat → ℝ):KV2 → ℝ
 | .nil=>0
 | .cons k p0 n0 p1 n1 tl=>(ZN.mk p0 n0).toReal*φ0 k+(ZN.mk p1 n1).toReal*φ1 k+_A φ0 φ1 tl
lemma _dA (φ0 φ1:Nat → ℝ) (k1 p01 n01 p11 n11:Nat) (xs:KV2) (recXs:KV2 → KV2)
 (hrec:∀ ys,_A φ0 φ1 (recXs ys)=_A φ0 φ1 xs+_A φ0 φ1 ys) :
 ∀ ys,_A φ0 φ1 (_dx k1 p01 n01 p11 n11 xs recXs ys) =
  (ZN.mk p01 n01).toReal*φ0 k1+(ZN.mk p11 n11).toReal*φ1 k1+_A φ0 φ1 xs+_A φ0 φ1 ys
 | .nil=>by simp [_dx,_A]
 | .cons k2 p02 n02 p12 n12 ys=>by
  dsimp only [_dx]
  cases Nat.ble k1 k2
  · dsimp only
    rw [_A,_dA φ0 φ1 k1 p01 n01 p11 n11 xs recXs hrec ys,_A];ring
  · dsimp only
    cases heq:Nat.beq k1 k2
    · dsimp only
      rw [_A,hrec (.cons k2 p02 n02 p12 n12 ys)];ring
    · dsimp only
      have hk:k1=k2:=beq_eq.mp heq
      subst hk
      have hr0:(ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).toReal =
       (ZN.mk p01 n01).toReal+(ZN.mk p02 n02).toReal:=by
       rw [ZN.toReal_norm];simp only [ZN.toReal,_C,Nat.cast_add];ring
      have hr1:(ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).toReal =
       (ZN.mk p11 n11).toReal+(ZN.mk p12 n12).toReal:=by
       rw [ZN.toReal_norm];simp only [ZN.toReal,_C,Nat.cast_add];ring
      cases hz0:Nat.beq (ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).p (ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).n
      · dsimp only
        rw [_A,hrec ys,_A]
        have h0':(ZN.mk (ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).p (ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).n).toReal =
         (ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).toReal:=rfl
        have h1':(ZN.mk (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).p (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).n).toReal =
         (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).toReal:=rfl
        rw [h0',h1',hr0,hr1];ring
      · dsimp only
        have hz0':(ZN.norm (Nat.add p01 p02) (Nat.add n01 n02)).toReal=0:=ZN.toReal_isZero hz0
        cases hz1:Nat.beq (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).p (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).n
        · dsimp only
          rw [_A,hrec ys,_A]
          have h1':(ZN.mk (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).p (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).n).toReal =
           (ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).toReal:=rfl
          have h00:(ZN.mk 0 0).toReal=0:=by simp [ZN.toReal]
          rw [h1',hr1,h00,zero_mul,zero_add]
          linear_combination -(hr0.symm.trans hz0')*φ0 k1
        · dsimp only
          have hz1':(ZN.norm (Nat.add p11 p12) (Nat.add n11 n12)).toReal=0:=ZN.toReal_isZero hz1
          rw [hrec ys,_A]
          linear_combination -(hr0.symm.trans hz0')*φ0 k1 - (hr1.symm.trans hz1')*φ1 k1
lemma _cN (φ0 φ1:Nat → ℝ) :
 ∀ xs ys,_A φ0 φ1 (_cm xs ys)=_A φ0 φ1 xs+_A φ0 φ1 ys
 | .nil,ys=>by simp [_cm,_A]
 | .cons k1 p01 n01 p11 n11 xs,ys=>by
  dsimp only [_cm]
  rw [_dA φ0 φ1 k1 p01 n01 p11 n11 xs (_cm xs) (_cN φ0 φ1 xs) ys,_A]
lemma _dj (φ0 φ1:Nat → ℝ) :
 ∀ (acc:KV2) (stk:List KV2),
  ((_ea acc stk).map (_A φ0 φ1)).sum=_A φ0 φ1 acc+(stk.map (_A φ0 φ1)).sum
 | acc,[]=>by simp [_ea]
 | acc,.nil :: stk=>by simp [_ea,_A]
 | acc,.cons k p0 n0 p1 n1 tl :: stk=>by
  dsimp only [_ea]
  simp only [map_cons,sum_cons]
  have h0:_A φ0 φ1 .nil=0:=rfl
  rw [h0,zero_add,_dj φ0 φ1 (_cm (.cons k p0 n0 p1 n1 tl) acc) stk,_cN];ring
lemma _cO (φ0 φ1:Nat → ℝ) :
 ∀ (acc:KV2) (stk:List KV2),
  _A φ0 φ1 (_da acc stk)=_A φ0 φ1 acc+(stk.map (_A φ0 φ1)).sum
 | acc,[]=>by simp [_da]
 | acc,.nil :: stk=>by simp [_da,_cO φ0 φ1 acc stk,_A]
 | acc,.cons k p0 n0 p1 n1 tl :: stk=>by
  simp only [_da,map_cons,sum_cons]
  rw [_cO φ0 φ1 (_cm (.cons k p0 n0 p1 n1 tl) acc) stk,_cN];ring
def _ad (P:Nat → Prop):KV → Prop
 | .nil=>True
 | .cons k _ _ tl=>P k ∧ _ad P tl
lemma _dl (P:Nat → Prop) (k1 p1 n1:Nat) (xs:KV) (recXs:KV → KV)
 (hk1:P k1) (hxs:_ad P xs) (hrec:∀ ys,_ad P ys → _ad P (recXs ys)) :
 ∀ ys,_ad P ys → _ad P (_cI k1 p1 n1 xs recXs ys)
 | .nil,_=>⟨hk1,hxs⟩
 | .cons k2 p2 n2 ys,⟨hk2,hys⟩=>by
  dsimp only [_cI]
  cases Nat.ble k1 k2
  · exact ⟨hk2,_dl P k1 p1 n1 xs recXs hk1 hxs hrec ys hys⟩
  · cases Nat.beq k1 k2
    · exact ⟨hk1,hrec (.cons k2 p2 n2 ys) ⟨hk2,hys⟩⟩
    · cases Nat.beq (Nat.add p1 p2) (Nat.add n1 n2)
      · cases Nat.ble (Nat.add p1 p2) (Nat.add n1 n2)
        · exact ⟨hk1,hrec ys hys⟩
        · exact ⟨hk1,hrec ys hys⟩
      · exact hrec ys hys
lemma _cl (P:Nat → Prop) :
 ∀ xs ys,_ad P xs → _ad P ys → _ad P (_s xs ys)
 | .nil,_,_,hy=>hy
 | .cons k1 p1 n1 xs,ys,⟨hk1,hxs⟩,hy=>by
  dsimp only [_s]
  cases ys with
  | nil=>exact ⟨hk1,hxs⟩
  | cons k2 p2 n2 ys'=>
   exact _dl P k1 p1 n1 xs (_s xs) hk1 hxs (fun z hz=>_cl P xs z hxs hz) (.cons k2 p2 n2 ys') hy
lemma _cJ (P:Nat → Prop) :
 ∀ (acc:KV) (stk:List KV),_ad P acc → (∀ x∈stk,_ad P x) →
  ∀ x∈_aC acc stk,_ad P x
 | acc,[],ha,_,x,hx=>by simp [_aC] at hx;subst hx;exact ha
 | acc,.nil :: stk,ha,hs,x,hx=>by
  simp only [_aC,mem_cons] at hx
  rcases hx with rfl | hx
  · exact ha
  · exact hs x (List.mem_cons_of_mem _ hx)
 | acc,.cons k p n tl :: stk,ha,hs,x,hx=>by
  simp only [_aC,mem_cons] at hx
  rcases hx with rfl | hx
  · trivial
  · exact _cJ P (_s (.cons k p n tl) acc) stk
     (_cl P _ _ (hs _ (List.mem_cons_self ..)) ha)
     (fun y hy=>hs y (List.mem_cons_of_mem _ hy)) x hx
lemma _bI (P:Nat → Prop) :
 ∀ (acc:KV) (stk:List KV),_ad P acc → (∀ x∈stk,_ad P x) →
  _ad P (_aH acc stk)
 | acc,[],ha,_=>ha
 | acc,.nil :: stk,ha,hs=>_bI P acc stk ha (fun y hy=>hs y (List.mem_cons_of_mem _ hy))
 | acc,.cons k p n tl :: stk,ha,hs=>
  _bI P (_s (.cons k p n tl) acc) stk
   (_cl P _ _ (hs _ (List.mem_cons_self ..)) ha)
   (fun y hy=>hs y (List.mem_cons_of_mem _ hy))
def N6.inBounds214:N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.ble 2 a0&&Nat.ble a0 14&&Nat.ble 2 a1&&Nat.ble a1 14 &&
  Nat.ble 2 a2&&Nat.ble a2 14&&Nat.ble 2 a3&&Nat.ble a3 14 &&
  Nat.ble 2 a4&&Nat.ble a4 14&&Nat.ble 2 a5&&Nat.ble a5 14
lemma N6.sum3Zero_sound {a b c:N6} (h:N6.sum3Zero a b c=true) :
 a.toVec+b.toVec+c.toVec=0:=by
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 rcases c with ⟨c0,c1,c2,c3,c4,c5⟩
 simp only [N6.sum3Zero,and_eq_true,beq_eq,_C] at h
 rcases h with ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
 ext i;fin_cases i <;>
  simp [N6.toVec,_V,_U,_T,_S,_R,_Z] <;> omega
lemma N6.inBounds_zero:N6.zero.inBounds=true:=rfl
lemma N6.isBal_zero:N6.zero.isBal=true:=rfl
lemma N6.inBounds_of_inBounds214 {v:N6} (h:v.inBounds214=true):v.inBounds=true:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [N6.inBounds214,and_eq_true,ble_eq] at h
 rw [N6.inBounds_iff];dsimp only;omega
lemma N6.isBal_neg {v:N6} (hb:v.inBounds=true) (hbal:v.isBal=true) :
 v.neg.isBal=true:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rw [N6.inBounds_iff] at hb;dsimp only at hb
 simp only [N6.isBal,N6.neg,beq_eq,_C,_bd] at hbal ⊢
 omega
lemma N6.isBal_add {a b:N6} (hs:a.addSafe b=true)
 (ha:a.isBal=true) (hb:b.isBal=true):(a.add b).isBal=true:=by
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩;rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 rw [N6.addSafe_iff] at hs;dsimp only at hs
 simp only [N6.isBal,N6.add,beq_eq,_C,_bd] at ha hb ⊢
 omega
lemma N6.toVec_eq_zero_of_isBal_ord_zero {v:N6} (hbal:v.isBal=true) (hord:v.ord=0) :
 v.toVec=0:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [N6.isBal,beq_eq,_C] at hbal
 simp only [N6.ord,_C,_bd] at hord
 ext i;fin_cases i <;>
  simp [N6.toVec,_V,_U,_T,_S,_R,_Z] <;> omega
lemma _dR {g:Nat → ℝ} {a b:Nat} {r:ℝ}
 (ha:g a=r) (hb:g b=r):g (_J a b)=r:=by
 dsimp only [_J];cases Nat.ble a b <;> assumption
lemma map_cond {g:Nat → ℝ} (c:Bool) {a b:Nat} {r:ℝ}
 (ha:g a=r) (hb:g b=r):g (cond c a b)=r:=by
 cases c <;> assumption
lemma _Y (F:MUBFamily) {a b:Nat} {r:ℝ}
 (ha:_n F a=r) (hb:_n F b=r):_n F (_J a b)=r:=
 _dR ha hb
lemma _go {x y z:Nat} (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15)
 (hz:1 ≤ z ∧ z ≤ 15):_aU x y z < 4096:=by
 dsimp only [_aU];simp only [_C,_bl];cases Nat.beq _ 2184 <;> dsimp only <;> omega
lemma _fw {x y z:Nat} (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15)
 (hz:1 ≤ z ∧ z ≤ 15) :
 _r 4368 (_aU x y z)=_aU (16 - x) (16 - y) (16 - z):=by
 dsimp only [_aU,_r];simp only [_C,_bl]
 cases h:Nat.beq (x+16*(y+16*z)) 2184
 · have hne:x+16*(y+16*z) ≠ 2184:=fun he=>by rw [beq_eq.mpr he] at h;cases h
   have hne0:x+16*(y+16*z) ≠ 0:=by omega
   have hne2:(16 - x)+16*((16 - y)+16*(16 - z)) ≠ 2184:=by omega
   have hb2:Nat.beq ((16 - x)+16*((16 - y)+16*(16 - z))) 2184=false:=by
    cases hc:Nat.beq ((16 - x)+16*((16 - y)+16*(16 - z))) 2184 with
    | false=>rfl
    | true=>exact False.elim (hne2 (beq_eq.mp hc))
   rw [if_neg hne0,hb2];dsimp only;omega
 · have heq:x+16*(y+16*z)=2184:=beq_eq.mp h
   have heq2:(16 - x)+16*((16 - y)+16*(16 - z))=2184:=by omega
   rw [if_pos rfl,beq_eq.mpr heq2]
lemma _fZ {x y z:Nat} (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15)
 (hz:1 ≤ z ∧ z ≤ 15) :
 let r:=_aU x y z
 (match Nat.beq r 0 with | true=>8 | false=>Nat.mod r 16)=x ∧
 (match Nat.beq r 0 with | true=>8 | false=>Nat.mod (Nat.div r 16) 16)=y ∧
 (match Nat.beq r 0 with | true=>8 | false=>Nat.div r 256)=z:=by
 dsimp only [_aU]
 simp only [_C,_bl,_dq,_aF]
 cases h:Nat.beq (x+16*(y+16*z)) 2184
 · dsimp only
   have hne:x+16*(y+16*z) ≠ 0:=by omega
   have hb0:Nat.beq (x+16*(y+16*z)) 0=false:=by
    cases hc:Nat.beq (x+16*(y+16*z)) 0 with
    | false=>rfl
    | true=>exact False.elim (hne (beq_eq.mp hc))
   rw [hb0];dsimp only
   have h1:(x+16*(y+16*z)) % 16=x:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
   have h2:(x+16*(y+16*z))/16=y+16*z:=by
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
   have h3:(y+16*z) % 16=y:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
   have h4:(x+16*(y+16*z))/256=z:=by
    rw [show (256:Nat)=16*16 from rfl,←Nat.div_div_eq_div_mul,h2,
     Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
   exact ⟨h1,by rw [h2,h3],h4⟩
 · dsimp only
   have heq:x+16*(y+16*z)=2184:=beq_eq.mp h
   refine ⟨?_,?_,?_⟩ <;> omega
lemma _dW {base r0 r1 r2 r3 r4 r5:Nat}
 (hb:0 < base) (h0:r0 < base) (h1:r1 < base) (h2:r2 < base)
 (h3:r3 < base) (h4:r4 < base) (h5:r5 < base) :
 let b0:=_cW base r0 r1 r2 r3 r4 r5
 b0 % base=r0 ∧
 (b0/base) % base=r1 ∧
 (b0/(base*base)) % base=r2 ∧
 (b0/(base*base*base)) % base=r3 ∧
 (b0/(base*base*base*base)) % base=r4 ∧
 b0/(base*base*base*base*base)=r5:=by
 dsimp only [_cW]
 simp only [_C,_bl]
 have step:∀ a b:Nat,a < base → (a+base*b) % base=a ∧ (a+base*b)/base=b:=by
  intro a b ha
  refine ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ha,Nat.zero_add]⟩
 have s0:=step r0 (r1+base*(r2+base*(r3+base*(r4+base*r5)))) h0
 have s1:=step r1 (r2+base*(r3+base*(r4+base*r5))) h1
 have s2:=step r2 (r3+base*(r4+base*r5)) h2
 have s3:=step r3 (r4+base*r5) h3
 have s4:=step r4 r5 h4
 refine ⟨s0.1,?_,?_,?_,?_,?_⟩
 · rw [s0.2];exact s1.1
 · rw [←Nat.div_div_eq_div_mul,s0.2,s1.2];exact s2.1
 · rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,s0.2,s1.2,s2.2];exact s3.1
 · rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,s0.2,s1.2,s2.2,s3.2];exact s4.1
 · rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,s0.2,s1.2,s2.2,s3.2,s4.2]
lemma _dH (F:MUBFamily) {lbl:Nat} (hlbl:lbl < 8)
 {a b c:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) (hc:c.inBounds=true)
 (ρ:P6) :
 let rc (i:Fin 6):Nat:=_aU (a.get i.val) (b.get i.val) (c.get i.val)
 let body:=_cW 4096 (rc (ρ 0)) (rc (ρ 1)) (rc (ρ 2)) (rc (ρ 3)) (rc (ρ 4)) (rc (ρ 5))
 _n F (Nat.add (Nat.mul (Nat.add (Nat.mul body 8) lbl) 2) 1)=_E F lbl a b c:=by
 intro rc body
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 rcases c with ⟨c0,c1,c2,c3,c4,c5⟩
 rw [N6.inBounds_iff] at ha hb hc;dsimp only at ha hb hc
 let a:N6:=⟨a0,a1,a2,a3,a4,a5⟩;let b:N6:=⟨b0,b1,b2,b3,b4,b5⟩;let c:N6:=⟨c0,c1,c2,c3,c4,c5⟩
 have ha_get:∀ i:Fin 6,1 ≤ a.get i.val ∧ a.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [a,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hb_get:∀ i:Fin 6,1 ≤ b.get i.val ∧ b.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [b,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hc_get:∀ i:Fin 6,1 ≤ c.get i.val ∧ c.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [c,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hrc_lt:∀ i:Fin 6,rc i < 4096:=fun i=>_go (ha_get i) (hb_get i) (hc_get i)
 have hrc_dec:∀ i:Fin 6,
  (match Nat.beq (rc i) 0 with | true=>8 | false=>rc i % 16)=a.get i.val ∧
  (match Nat.beq (rc i) 0 with | true=>8 | false=>rc i/16 % 16)=b.get i.val ∧
  (match Nat.beq (rc i) 0 with | true=>8 | false=>rc i/256)=c.get i.val:=fun i=>
  _fZ (ha_get i) (hb_get i) (hc_get i)
 simp only [_C,_bl]
 have hne0:(body*8+lbl)*2+1 ≠ 0:=by omega
 have hmod2:((body*8+lbl)*2+1) % 2=1:=by omega
 dsimp only [_n]
 rw [if_neg hne0,if_pos hmod2]
 have ht:((body*8+lbl)*2+1 - 1)/2=body*8+lbl:=by omega
 have hlbl':(body*8+lbl) % 8=lbl:=by omega
 have hb0':(body*8+lbl)/8=body:=by omega
 have hu:=_dW (base:=4096) (by norm_num)
  (hrc_lt (ρ 0)) (hrc_lt (ρ 1)) (hrc_lt (ρ 2)) (hrc_lt (ρ 3)) (hrc_lt (ρ 4)) (hrc_lt (ρ 5))
 dsimp only [_bU]
 simp only [_bd,_dq,_aF,ht,hlbl',hb0']
 have hr0:body % 4096=rc (ρ 0):=hu.1
 have hr1:body/4096 % 4096=rc (ρ 1):=hu.2.1
 have hr2:body/16777216 % 4096=rc (ρ 2):=hu.2.2.1
 have hr3:body/68719476736 % 4096=rc (ρ 3):=hu.2.2.2.1
 have hr4:body/281474976710656 % 4096=rc (ρ 4):=hu.2.2.2.2.1
 have hr5:body/1152921504606846976=rc (ρ 5):=hu.2.2.2.2.2
 rw [hr0,hr1,hr2,hr3,hr4,hr5,
  (hrc_dec (ρ 0)).1,(hrc_dec (ρ 0)).2.1,(hrc_dec (ρ 0)).2.2,
  (hrc_dec (ρ 1)).1,(hrc_dec (ρ 1)).2.1,(hrc_dec (ρ 1)).2.2,
  (hrc_dec (ρ 2)).1,(hrc_dec (ρ 2)).2.1,(hrc_dec (ρ 2)).2.2,
  (hrc_dec (ρ 3)).1,(hrc_dec (ρ 3)).2.1,(hrc_dec (ρ 3)).2.2,
  (hrc_dec (ρ 4)).1,(hrc_dec (ρ 4)).2.1,(hrc_dec (ρ 4)).2.2,
  (hrc_dec (ρ 5)).1,(hrc_dec (ρ 5)).2.1,(hrc_dec (ρ 5)).2.2]
 have hcompA:(N6.mk (a.get (ρ 0).val) (a.get (ρ 1).val) (a.get (ρ 2).val)
  (a.get (ρ 3).val) (a.get (ρ 4).val) (a.get (ρ 5).val)).toVec=a.toVec∘ρ:=by
  ext i;fin_cases i <;> rfl
 have hcompB:(N6.mk (b.get (ρ 0).val) (b.get (ρ 1).val) (b.get (ρ 2).val)
  (b.get (ρ 3).val) (b.get (ρ 4).val) (b.get (ρ 5).val)).toVec=b.toVec∘ρ:=by
  ext i;fin_cases i <;> rfl
 have hcompC:(N6.mk (c.get (ρ 0).val) (c.get (ρ 1).val) (c.get (ρ 2).val)
  (c.get (ρ 3).val) (c.get (ρ 4).val) (c.get (ρ 5).val)).toVec=c.toVec∘ρ:=by
  ext i;fin_cases i <;> rfl
 dsimp only [_E]
 rw [hcompA,hcompB,hcompC]
 simpa using _fm F [(_fO lbl,a.toVec),(_fN lbl,b.toVec),(_fM lbl,c.toVec)] ρ
lemma _dy (F:MUBFamily) {lbl:Nat} (hlbl:lbl < 8) (cs:Nat)
 {a b c:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) (hc:c.inBounds=true) :
 _n F (_dV lbl cs a b c)=_E F lbl a b c:=by
 let rc (i:Fin 6):Nat:=_aU (a.get i.val) (b.get i.val) (c.get i.val)
 have hneg_rc:∀ i:Fin 6,_r 4368 (rc i) =
  _aU (a.neg.get i.val) (b.neg.get i.val) (c.neg.get i.val):=by
  intro i
  rcases a with ⟨a0,a1,a2,a3,a4,a5⟩;rcases b with ⟨b0,b1,b2,b3,b4,b5⟩;rcases c with ⟨c0,c1,c2,c3,c4,c5⟩
  rw [N6.inBounds_iff] at ha hb hc;dsimp only at ha hb hc
  fin_cases i <;> simp only [rc,N6.neg,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z,_bd] <;>
   exact _fw (by omega) (by omega) (by omega)
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩;rcases b with ⟨b0,b1,b2,b3,b4,b5⟩;rcases c with ⟨c0,c1,c2,c3,c4,c5⟩
 let a:N6:=⟨a0,a1,a2,a3,a4,a5⟩;let b:N6:=⟨b0,b1,b2,b3,b4,b5⟩;let c:N6:=⟨c0,c1,c2,c3,c4,c5⟩
 dsimp only [_dV]
 change _n F (_cU (rc 0) (rc 1) (rc 2) (rc 3) (rc 4) (rc 5) _)=_E F lbl a b c
 refine _bL rc _ (fun r=>_n F r=_E F lbl a b c) fun ρ=>?_
 have hpos:_n F (Nat.add (Nat.mul (Nat.add (Nat.mul (_cW 4096 (rc (ρ 0)) (rc (ρ 1)) (rc (ρ 2)) (rc (ρ 3)) (rc (ρ 4)) (rc (ρ 5))) 8) lbl) 2) 1) =
  _E F lbl a b c:=_dH F hlbl ha hb hc ρ
 have hneg:_n F (Nat.add (Nat.mul (Nat.add (Nat.mul (_aL 4096 4368 (rc (ρ 0)) (rc (ρ 1)) (rc (ρ 2)) (rc (ρ 3)) (rc (ρ 4)) (rc (ρ 5))) 8) lbl) 2) 1) =
  _E F lbl a b c:=by
  rcases _bo 4096 4368 (fun i=>rc (ρ i)) with ⟨τ,hτ⟩
  rw [hτ]
  simp only [hneg_rc]
  have h1:=_dH F hlbl (N6.inBounds_neg ha) (N6.inBounds_neg hb) (N6.inBounds_neg hc) (τ.trans ρ)
  simp only [Equiv.trans_apply] at h1
  rw [h1]
  dsimp only [_E]
  rw [N6.toVec_neg ha,N6.toVec_neg hb,N6.toVec_neg hc]
  exact _gw F [(_fO lbl,a.toVec),(_fN lbl,b.toVec),(_fM lbl,c.toVec)]
 cases Nat.beq cs 1
 · cases Nat.beq cs 2
   · exact _dR (g:=fun b=>_n F (Nat.add (Nat.mul (Nat.add (Nat.mul b 8) lbl) 2) 1)) hpos hneg
   · exact hneg
 · exact hpos
lemma _dc (x:Fin 6):∃ φ:P6,φ 0=x:=
 ⟨Equiv.swap 0 x,Equiv.swap_apply_left 0 x⟩
lemma _aM {x y:Fin 6} (hxy:x ≠ y) :
 ∃ φ:P6,φ 0=x ∧ φ 1=y:=by
 let σ:=Equiv.swap (0:Fin 6) x
 let τ:=Equiv.swap (1:Fin 6) (σ.symm y)
 have h1:σ.symm y ≠ 0:=fun h=>hxy (by rw [←Equiv.apply_symm_apply σ y,h];simp [σ])
 refine ⟨σ*τ,?_,?_⟩
 · simp only [Equiv.Perm.mul_apply,τ]
   rw [Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm]
   exact Equiv.swap_apply_left 0 x
 · simp only [Equiv.Perm.mul_apply,τ,Equiv.swap_apply_left,Equiv.apply_symm_apply]
lemma _ee {x y z:Fin 6} (hxy:x ≠ y) (hxz:x ≠ z) (hyz:y ≠ z) :
 ∃ φ:P6,φ 0=x ∧ φ 1=y ∧ φ 2=z:=by
 rcases _aM hxy with ⟨σ,hσ0,hσ1⟩
 let τ:=Equiv.swap (2:Fin 6) (σ.symm z)
 have h0:σ.symm z ≠ 0:=fun h=>hxz (by rw [←hσ0,←h,Equiv.apply_symm_apply])
 have h1:σ.symm z ≠ 1:=fun h=>hyz (by rw [←hσ1,←h,Equiv.apply_symm_apply])
 refine ⟨σ*τ,?_,?_,?_⟩
 · simp only [Equiv.Perm.mul_apply,τ]
   rw [Equiv.swap_apply_of_ne_of_ne (by decide) h0.symm];exact hσ0
 · simp only [Equiv.Perm.mul_apply,τ]
   rw [Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm];exact hσ1
 · simp only [Equiv.Perm.mul_apply,τ,Equiv.swap_apply_left,Equiv.apply_symm_apply]
lemma _eL (F:MUBFamily) (s0 s1 s2:Fin 6) (a b c:N6) :
 _E F (_eu s0.val s1.val s2.val) a b c =
  _j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]:=by
 dsimp only [_eu,_E]
 by_cases h01:s0=s1
 · subst h01
   have hb01:Nat.beq s0.val s0.val=true:=beq_eq.mpr rfl
   rw [hb01];dsimp only
   by_cases h12:s0=s2
   · subst h12;rw [hb01];dsimp only [_fO,_fN,_fM]
     rcases _dc s0 with ⟨φ,hφ⟩
     have:=_ag F [(0,a.toVec),(0,b.toVec),(0,c.toVec)] φ
     simpa [hφ] using this.symm
   · have hb12:Nat.beq s0.val s2.val=false:=by
      cases hc:Nat.beq s0.val s2.val with
      | false=>rfl
      | true=>exact False.elim (h12 (Fin.ext (beq_eq.mp hc)))
     rw [hb12];dsimp only [_fO,_fN,_fM]
     rcases _aM h12 with ⟨φ,hφ0,hφ1⟩
     have:=_ag F [(0,a.toVec),(0,b.toVec),(1,c.toVec)] φ
     simpa [hφ0,hφ1] using this.symm
 · have hb01:Nat.beq s0.val s1.val=false:=by
    cases hc:Nat.beq s0.val s1.val with
    | false=>rfl
    | true=>exact False.elim (h01 (Fin.ext (beq_eq.mp hc)))
   rw [hb01];dsimp only
   by_cases h20:s2=s0
   · subst h20
     have hb20:Nat.beq s2.val s2.val=true:=beq_eq.mpr rfl
     rw [hb20];dsimp only [_fO,_fN,_fM]
     rcases _aM h01 with ⟨φ,hφ0,hφ1⟩
     have:=_ag F [(0,a.toVec),(1,b.toVec),(0,c.toVec)] φ
     simpa [hφ0,hφ1] using this.symm
   · have hb20:Nat.beq s2.val s0.val=false:=by
      cases hc:Nat.beq s2.val s0.val with
      | false=>rfl
      | true=>exact False.elim (h20 (Fin.ext (beq_eq.mp hc)))
     rw [hb20];dsimp only
     by_cases h21:s2=s1
     · subst h21
       have hb21:Nat.beq s2.val s2.val=true:=beq_eq.mpr rfl
       rw [hb21];dsimp only [_fO,_fN,_fM]
       rcases _aM h01 with ⟨φ,hφ0,hφ1⟩
       have:=_ag F [(0,a.toVec),(1,b.toVec),(1,c.toVec)] φ
       simpa [hφ0,hφ1] using this.symm
     · have hb21:Nat.beq s2.val s1.val=false:=by
        cases hc:Nat.beq s2.val s1.val with
        | false=>rfl
        | true=>exact False.elim (h21 (Fin.ext (beq_eq.mp hc)))
       rw [hb21];dsimp only [_fO,_fN,_fM]
       rcases _ee h01 (Ne.symm h20) (Ne.symm h21) with ⟨φ,hφ0,hφ1,hφ2⟩
       have:=_ag F [(0,a.toVec),(1,b.toVec),(2,c.toVec)] φ
       simpa [hφ0,hφ1,hφ2] using this.symm
lemma _gq (s0 s1 s2:Nat):_eu s0 s1 s2 < 8:=by
 dsimp only [_eu]
 cases Nat.beq s0 s1 <;> cases Nat.beq s1 s2 <;> cases Nat.beq s2 s0 <;> cases Nat.beq s2 s1 <;> decide
lemma _gr (s0 s1:Nat):_ev s0 s1 < 8:=by
 dsimp only [_ev];cases Nat.beq s0 s1 <;> decide
lemma _bq (F:MUBFamily) (s0 s1 s2:Fin 6) (cs0 cs1 cs2:Nat)
 {a b c:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) (hc:c.inBounds=true) :
 _n F (_ac s0.val s1.val s2.val cs0 cs1 cs2 a b c) =
  _j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]:=by
 dsimp only [_ac]
 exact (_dy F (_gq s0.val s1.val s2.val) _ ha hb hc).trans
  (_eL F s0 s1 s2 a b c)
lemma _ab (F:MUBFamily) (s0 s1:Fin 6) (cs0 cs1:Nat)
 {a b:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) :
 _n F (_cz s0.val s1.val cs0 cs1 a b)=_j F [(s0,a.toVec),(s1,b.toVec)]:=by
 have heval:_E F (_ev s0.val s1.val) a b N6.zero =
  _j F [(s0,a.toVec),(s1,b.toVec)]:=by
  dsimp only [_E,_ev]
  have hdrop:∀ u v w:Fin 6,
   _j F [(u,a.toVec),(v,b.toVec),(w,N6.zero.toVec)] =
    _j F [(u,a.toVec),(v,b.toVec)]:=by
   intro u v w
   rw [N6.toVec_zero]
   have hp:([(u,a.toVec),(v,b.toVec),(w,(0:Fin 6 → ℤ))]).Perm
    [(w,(0:Fin 6 → ℤ)),(u,a.toVec),(v,b.toVec)]:=by
    exact (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
   rw [_g F hp,_v]
  by_cases h01:s0=s1
  · subst h01
    have hb01:Nat.beq s0.val s0.val=true:=beq_eq.mpr rfl
    rw [hb01];simp only [_fO,_fN,_fM,hdrop]
    rcases _dc s0 with ⟨φ,hφ⟩
    have:=_ag F [(0,a.toVec),(0,b.toVec)] φ
    simpa [hφ] using this.symm
  · have hb01:Nat.beq s0.val s1.val=false:=by
     cases hc:Nat.beq s0.val s1.val with
     | false=>rfl
     | true=>exact False.elim (h01 (Fin.ext (beq_eq.mp hc)))
    rw [hb01];simp only [_fO,_fN,_fM,hdrop]
    rcases _aM h01 with ⟨φ,hφ0,hφ1⟩
    have:=_ag F [(0,a.toVec),(1,b.toVec)] φ
    simpa [hφ0,hφ1] using this.symm
 dsimp only [_cz]
 exact (_dy F (_gr s0.val s1.val) _ ha hb N6.inBounds_zero).trans heval
lemma _dM (F:MUBFamily) (s0 s1 s2:Fin 6) (g0 g1 g2 cs0 cs1 cs2:Nat)
 {a b c:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) (hc:c.inBounds=true) :
 _n F (_cP s0.val s1.val s2.val g0 g1 g2 cs0 cs1 cs2 a b c) =
  _j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]:=by
 let x:=(s0,a.toVec);let y:=(s1,b.toVec);let z:=(s2,c.toVec)
 have h012:_n F (_ac s0.val s1.val s2.val cs0 cs1 cs2 a b c)=_j F [x,y,z]:=
  _bq F s0 s1 s2 cs0 cs1 cs2 ha hb hc
 have h021:_n F (_ac s0.val s2.val s1.val cs0 cs2 cs1 a c b)=_j F [x,y,z]:=
  (_bq F s0 s2 s1 cs0 cs2 cs1 ha hc hb).trans (_g F (List.Perm.cons x (swap y z [])))
 have h102:_n F (_ac s1.val s0.val s2.val cs1 cs0 cs2 b a c)=_j F [x,y,z]:=
  (_bq F s1 s0 s2 cs1 cs0 cs2 hb ha hc).trans (_g F (swap x y [z]))
 have h120:_n F (_ac s1.val s2.val s0.val cs1 cs2 cs0 b c a)=_j F [x,y,z]:=
  (_bq F s1 s2 s0 cs1 cs2 cs0 hb hc ha).trans (_g F
   ((List.Perm.cons y (swap x z [])).trans (swap x y [z])))
 have h201:_n F (_ac s2.val s0.val s1.val cs2 cs0 cs1 c a b)=_j F [x,y,z]:=
  (_bq F s2 s0 s1 cs2 cs0 cs1 hc ha hb).trans (_g F
   ((swap x z [y]).trans (List.Perm.cons x (swap y z []))))
 have h210:_n F (_ac s2.val s1.val s0.val cs2 cs1 cs0 c b a)=_j F [x,y,z]:=
  (_bq F s2 s1 s0 cs2 cs1 cs0 hc hb ha).trans (_g F
   (((swap y z [x]).trans (List.Perm.cons y (swap x z []))).trans
    (swap x y [z])))
 dsimp only [_cP]
 generalize _n F=g at h012 h021 h102 h120 h201 h210 ⊢
 generalize _ac s0.val s1.val s2.val cs0 cs1 cs2 a b c=k012 at h012 ⊢
 generalize _ac s0.val s2.val s1.val cs0 cs2 cs1 a c b=k021 at h021 ⊢
 generalize _ac s1.val s0.val s2.val cs1 cs0 cs2 b a c=k102 at h102 ⊢
 generalize _ac s1.val s2.val s0.val cs1 cs2 cs0 b c a=k120 at h120 ⊢
 generalize _ac s2.val s0.val s1.val cs2 cs0 cs1 c a b=k201 at h201 ⊢
 generalize _ac s2.val s1.val s0.val cs2 cs1 cs0 c b a=k210 at h210 ⊢
 repeat (first | exact h012 | exact h021 | exact h102 | exact h120 | exact h201 | exact h210
               | apply _dR | split)
lemma _al (F:MUBFamily) (s0 s1 s2:Fin 6)
 {a b c:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) (hc:c.inBounds=true)
 (hba:a.isBal=true) (hbb:b.isBal=true) (hbc:c.isBal=true)
 (hsum:N6.sum3Zero a b c=true) (oc gcBase csc:Nat) (hoc:oc=c.ord) (mult:ZN) :
 _f F (_at s0.val s1.val s2.val a b c oc gcBase csc mult) =
  mult.toReal*_j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]:=by
 subst hoc
 have hzero3:∀ (u v w:N6),u.toVec=0 → v.toVec=0 →
  u.toVec+v.toVec+w.toVec=0 → w.toVec=0:=by
  intro u v w hu hv h;rw [hu,hv,zero_add,zero_add] at h;exact h
 have hsumV:=N6.sum3Zero_sound hsum
 have hord_a:(a.ord:ℤ)=_bf a.toVec:=N6.ord_sound a
 have hord_b:(b.ord:ℤ)=_bf b.toVec:=N6.ord_sound b
 have hord_c:(c.ord:ℤ)=_bf c.toVec:=N6.ord_sound c
 have hbal_a:=N6.isBal_sound hba
 have hbal_b:=N6.isBal_sound hbb
 have hbal_c:=N6.isBal_sound hbc
 dsimp only [_at]
 cases hmz:mult.isZero
 · dsimp only
   cases hoa1:Nat.beq a.ord 1
   · dsimp only
     cases hob1:Nat.beq b.ord 1
     · dsimp only
       cases hoc1:Nat.beq c.ord 1
       · dsimp only
         cases hoa0:Nat.beq a.ord 0
         · dsimp only
           cases hob0:Nat.beq b.ord 0
           · dsimp only
             cases hoc0:Nat.beq c.ord 0
             · dsimp only
               rw [_w,_dM F s0 s1 s2 _ _ _ _ _ _ ha hb hc]
             · dsimp only
               have hc0:c.toVec=0:=N6.toVec_eq_zero_of_isBal_ord_zero hbc (beq_eq.mp hoc0)
               have hred:_j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)] =
                _j F [(s0,a.toVec),(s1,b.toVec)]:=by
                rw [hc0]
                have hp:([(s0,a.toVec),(s1,b.toVec),(s2,(0:Fin 6 → ℤ))]).Perm
                 [(s2,(0:Fin 6 → ℤ)),(s0,a.toVec),(s1,b.toVec)]:=
                 (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
                rw [_g F hp,_v]
               rw [hred]
               cases Nat.beq _ _ <;> cases Nat.ble _ _ <;> dsimp only <;> rw [_w]
               all_goals first
                | rw [_ab F s0 s1 _ _ ha hb]
                | rw [(_ab F s1 s0 _ _ hb ha).trans (_g F (swap _ _ _))]
                | rw [_Y F (_ab F s0 s1 _ _ ha hb)
                 ((_ab F s1 s0 _ _ hb ha).trans (_g F (swap _ _ _)))]
           · dsimp only
             have hb0:b.toVec=0:=N6.toVec_eq_zero_of_isBal_ord_zero hbb (beq_eq.mp hob0)
             cases hoc0:Nat.beq c.ord 0
             · dsimp only
               have hred:_j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)] =
                _j F [(s0,a.toVec),(s2,c.toVec)]:=by
                rw [hb0]
                have hp:([(s0,a.toVec),(s1,(0:Fin 6 → ℤ)),(s2,c.toVec)]).Perm
                 [(s1,(0:Fin 6 → ℤ)),(s0,a.toVec),(s2,c.toVec)]:=swap _ _ _
                rw [_g F hp,_v]
               rw [hred]
               cases Nat.beq _ _ <;> cases Nat.ble _ _ <;> dsimp only <;> rw [_w]
               all_goals first
                | rw [_ab F s0 s2 _ _ ha hc]
                | rw [(_ab F s2 s0 _ _ hc ha).trans (_g F (swap _ _ _))]
                | rw [_Y F (_ab F s0 s2 _ _ ha hc)
                 ((_ab F s2 s0 _ _ hc ha).trans (_g F (swap _ _ _)))]
             · dsimp only
               rw [_w,_aV]
               have hc0:c.toVec=0:=N6.toVec_eq_zero_of_isBal_ord_zero hbc (beq_eq.mp hoc0)
               have ha0:a.toVec=0:=by rw [hb0,hc0,add_zero,add_zero] at hsumV;exact hsumV
               rw [ha0,hb0,hc0,_v,_v,_v,_dX]
         · dsimp only
           have ha0:a.toVec=0:=N6.toVec_eq_zero_of_isBal_ord_zero hba (beq_eq.mp hoa0)
           cases hob0:Nat.beq b.ord 0
           · cases hoc0:Nat.beq c.ord 0
             · simp only [Bool.false_or]
               have hred:_j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)] =
                _j F [(s1,b.toVec),(s2,c.toVec)]:=by
                rw [ha0,_v]
               rw [hred]
               cases Nat.beq _ _ <;> cases Nat.ble _ _ <;> dsimp only <;> rw [_w]
               all_goals first
                | rw [_ab F s1 s2 _ _ hb hc]
                | rw [(_ab F s2 s1 _ _ hc hb).trans (_g F (swap _ _ _))]
                | rw [_Y F (_ab F s1 s2 _ _ hb hc)
                 ((_ab F s2 s1 _ _ hc hb).trans (_g F (swap _ _ _)))]
             · simp only [Bool.or_true];rw [_w,_aV]
               have hc0:c.toVec=0:=N6.toVec_eq_zero_of_isBal_ord_zero hbc (beq_eq.mp hoc0)
               have hb0:b.toVec=0:=by rw [ha0,hc0,zero_add,add_zero] at hsumV;exact hsumV
               rw [ha0,hb0,hc0,_v,_v,_v,_dX]
           · simp only [Bool.true_or];rw [_w,_aV]
             have hb0:b.toVec=0:=N6.toVec_eq_zero_of_isBal_ord_zero hbb (beq_eq.mp hob0)
             have hc0:c.toVec=0:=hzero3 a b c ha0 hb0 hsumV
             rw [ha0,hb0,hc0,_v,_v,_v,_dX]
       · dsimp only [_dz]
         have h1:_bf c.toVec=1:=by rw [←hord_c,beq_eq.mp hoc1];rfl
         have hp:([(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]).Perm
          [(s2,c.toVec),(s0,a.toVec),(s1,b.toVec)]:=
          (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
         rw [_g F hp,_aY F s2 c.toVec _ hbal_c h1,mul_zero]
     · dsimp only [_dz]
       have h1:_bf b.toVec=1:=by rw [←hord_b,beq_eq.mp hob1];rfl
       have hp:([(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]).Perm
        [(s1,b.toVec),(s0,a.toVec),(s2,c.toVec)]:=swap _ _ _
       rw [_g F hp,_aY F s1 b.toVec _ hbal_b h1,mul_zero]
   · dsimp only [_dz]
     have h1:_bf a.toVec=1:=by rw [←hord_a,beq_eq.mp hoa1];rfl
     rw [_aY F s0 a.toVec _ hbal_a h1,mul_zero]
 · dsimp only [_dz];rw [ZN.toReal_isZero hmz,zero_mul]
lemma _H (F:MUBFamily) (s0 s1 s2:Fin 6)
 {a b c:N6} (ha:a.inBounds=true) (hb:b.inBounds=true) (hc:c.inBounds=true)
 (hba:a.isBal=true) (hbb:b.isBal=true) (hbc:c.isBal=true)
 (hsum:N6.sum3Zero a b c=true) (mult:ZN) :
 _f F (_au s0.val s1.val s2.val a b c mult) =
  mult.toReal*_j F [(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]:=by
 dsimp only [_au]
 cases hoc1:Nat.beq c.ord 1
 · cases hoc0:Nat.beq c.ord 0
   · exact _al F s0 s1 s2 ha hb hc hba hbb hbc hsum c.ord _ _ rfl mult
   · exact _al F s0 s1 s2 ha hb hc hba hbb hbc hsum 0 0 0 (beq_eq.mp hoc0).symm mult
 · dsimp only [_dz]
   have h1:_bf c.toVec=1:=by rw [←N6.ord_sound,beq_eq.mp hoc1];rfl
   have hp:([(s0,a.toVec),(s1,b.toVec),(s2,c.toVec)]).Perm
    [(s2,c.toVec),(s0,a.toVec),(s1,b.toVec)]:=
    (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
   rw [_g F hp,_aY F s2 c.toVec _ (N6.isBal_sound hbc) h1,mul_zero]
lemma _aA (rs:List N6) (i:Nat) :
 _y rs i=rs.getD i N6.zero:=by
 induction rs generalizing i with
 | nil=>simp [_y]
 | cons r rest ih=>
  cases i with
  | zero=>rfl
  | succ k=>exact ih k
def _fR (rs:List N6):List (Fin 6 → ℤ):=
 List.ofFn (fun i:Fin 6=>(_y rs i.val).toVec)
lemma _cc (F:MUBFamily) {rs₁ rs₂:List N6}
 (hp:(_fR rs₁).Perm (_fR rs₂)):_b F rs₁=_b F rs₂:=by
 rcases _ca hp with ⟨e,he⟩
 let e0:Fin 6 ≃ Fin (_fR rs₁).length:=finCongr (by simp [_fR])
 let e1:Fin (_fR rs₂).length ≃ Fin 6:=finCongr (by simp [_fR])
 let ρ:P6:=(e0.trans e).trans e1
 have hrow:∀ i:Fin 6,(_y rs₁ i.val).toVec=(_y rs₂ (ρ i).val).toVec:=by
  intro i
  have h:=he (e0 i)
  simp only [_fR,Fin.getElem_fin,List.getElem_ofFn] at h
  exact h
 dsimp only [_b]
 have hfun:(fun (i j:Fin 6)=>(_y rs₁ i.val).toVec j) =
  (fun (i j:Fin 6)=>(_y rs₂ (ρ i).val).toVec j):=by
  ext i j;exact congrFun (hrow i) j
 rw [hfun]
 exact _cG F (fun i j=>(_y rs₂ i.val).toVec j) ρ
lemma _bt {rs:List N6} (hlen:rs.length ≤ 6) :
 _fR rs=rs.map N6.toVec ++ List.replicate (6 - rs.length) 0:=by
 apply List.ext_getElem (by simp [_fR];omega)
 intro i hi _
 simp only [_fR,List.getElem_ofFn,_aA]
 by_cases hlt:i < rs.length
 · rw [getD_eq_getElem _ _ hlt,List.getElem_append_left (by simp;exact hlt),List.getElem_map]
 · have hge:rs.length ≤ i:=Nat.le_of_not_lt hlt
   rw [List.getD_eq_default _ _ hge,N6.toVec_zero,List.getElem_append_right (by simp;exact hge)]
   simp
lemma _ak (F:MUBFamily) {rs₁ rs₂:List N6}
 (hp:rs₁.Perm rs₂) (hlen:rs₁.length ≤ 6) :
 _b F rs₁=_b F rs₂:=by
 apply _cc
 have hlen2:rs₂.length ≤ 6:=hp.length_eq ▸ hlen
 rw [_bt hlen,_bt hlen2,hp.length_eq]
 exact (hp.map N6.toVec).append_right _
lemma _bb (rs:List N6):(_q rs).length ≤ rs.length:=by
 induction rs with
 | nil=>simp [_q]
 | cons r rest ih=>
  dsimp only [_q];cases r.isZero <;> simp <;> omega
lemma _fo {r:N6} {rs:List N6} (h:r∈_q rs):r∈rs:=by
 induction rs with
 | nil=>simp [_q] at h
 | cons x rest ih=>
  dsimp only [_q] at h
  cases hx:x.isZero
  · rw [hx] at h;simp only [cond_false,mem_cons] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (ih hr)
  · rw [hx] at h;simp only [cond_true] at h
    exact List.mem_cons_of_mem x (ih h)
lemma _dG (rs:List N6) :
 ((_q rs).map N6.toVec ++ List.replicate (rs.length - (_q rs).length) 0).Perm
  (rs.map N6.toVec):=by
 induction rs with
 | nil=>simp [_q]
 | cons r rest ih=>
  dsimp only [_q]
  have hle:=_bb rest
  cases hz:r.isZero
  · simp only [cond_false,map_cons,length_cons,List.cons_append]
    have hsub:rest.length+1 - ((_q rest).length+1)=rest.length - (_q rest).length:=by omega
    rw [hsub]
    exact List.Perm.cons r.toVec ih
  · simp only [cond_true,map_cons,length_cons]
    have hsub:rest.length+1 - (_q rest).length=(rest.length - (_q rest).length)+1:=by omega
    rw [hsub,List.replicate_succ,N6.isZero_sound hz]
    exact (List.perm_middle).trans (List.Perm.cons 0 ih)
lemma _aj (F:MUBFamily) {rs:List N6} (hlen:rs.length ≤ 6) :
 _b F (_q rs)=_b F rs:=by
 apply _cc
 have hle:=_bb rs
 rw [_bt (hle.trans hlen),_bt hlen]
 have hsplit:6 - (_q rs).length=(rs.length - (_q rs).length)+(6 - rs.length):=by omega
 rw [hsplit,List.replicate_add,←List.append_assoc]
 exact (_dG rs).append_right _
lemma _gn {x y z w:Nat}
 (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15) (hz:1 ≤ z ∧ z ≤ 15) (hw:1 ≤ w ∧ w ≤ 15) :
 _af x y z w < 65536:=by
 dsimp only [_af];simp only [_C,_bl]
 cases Nat.beq _ 34952 <;> dsimp only <;> omega
lemma _fv {x y z w:Nat}
 (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15) (hz:1 ≤ z ∧ z ≤ 15) (hw:1 ≤ w ∧ w ≤ 15) :
 _r 69904 (_af x y z w)=_af (16 - x) (16 - y) (16 - z) (16 - w):=by
 dsimp only [_af,_r];simp only [_C,_bl]
 cases h:Nat.beq (x+16*(y+16*(z+16*w))) 34952
 · have hne:x+16*(y+16*(z+16*w)) ≠ 34952:=fun he=>by rw [beq_eq.mpr he] at h;cases h
   have hne0:x+16*(y+16*(z+16*w)) ≠ 0:=by omega
   have hne2:(16 - x)+16*((16 - y)+16*((16 - z)+16*(16 - w))) ≠ 34952:=by omega
   have hb2:Nat.beq ((16 - x)+16*((16 - y)+16*((16 - z)+16*(16 - w)))) 34952=false:=by
    cases hc:Nat.beq ((16 - x)+16*((16 - y)+16*((16 - z)+16*(16 - w)))) 34952 with
    | false=>rfl
    | true=>exact False.elim (hne2 (beq_eq.mp hc))
   rw [if_neg hne0,hb2];dsimp only;omega
 · have heq:x+16*(y+16*(z+16*w))=34952:=beq_eq.mp h
   have heq2:(16 - x)+16*((16 - y)+16*((16 - z)+16*(16 - w)))=34952:=by omega
   rw [if_pos rfl,beq_eq.mpr heq2]
lemma _cV {x y z w:Nat}
 (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15) (hz:1 ≤ z ∧ z ≤ 15) (hw:1 ≤ w ∧ w ≤ 15) :
 _af x y z w=0 ↔ x=8 ∧ y=8 ∧ z=8 ∧ w=8:=by
 dsimp only [_af];simp only [_C,_bl]
 cases h:Nat.beq (x+16*(y+16*(z+16*w))) 34952
 · dsimp only
   have hne:x+16*(y+16*(z+16*w)) ≠ 34952:=fun heq=>by
    have:Nat.beq (x+16*(y+16*(z+16*w))) 34952=true:=beq_eq.mpr heq
    rw [h] at this;cases this
   constructor
   · intro h';omega
   · rintro ⟨rfl,rfl,rfl,rfl⟩;omega
 · dsimp only
   have heq:=beq_eq.mp h
   constructor
   · intro _;refine ⟨by omega,by omega,by omega,by omega⟩
   · intro _;trivial
lemma _fF {x y z w:Nat}
 (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15) (hz:1 ≤ z ∧ z ≤ 15) (hw:1 ≤ w ∧ w ≤ 15)
 (hne:_af x y z w ≠ 0) :
 let r:=_af x y z w
 r % 16=x ∧ r/16 % 16=y ∧ r/256 % 16=z ∧ r/4096=w:=by
 dsimp only [_af] at hne ⊢
 simp only [_C,_bl] at hne ⊢
 cases h:Nat.beq (x+16*(y+16*(z+16*w))) 34952
 · dsimp only;refine ⟨?_,?_,?_,?_⟩ <;> omega
 · rw [h] at hne;exact False.elim (hne rfl)
lemma _eg {x y z w:Nat}
 (hx:1 ≤ x ∧ x ≤ 15) (hy:1 ≤ y ∧ y ≤ 15) (hz:1 ≤ z ∧ z ≤ 15) (hw:1 ≤ w ∧ w ≤ 15) (rest:List N6) :
 let r:=_af x y z w
 (match Nat.beq r 0 with
  | true=>rest
  | false=>N6.mk (Nat.mod r 16) (Nat.mod (Nat.div r 16) 16) (Nat.mod (Nat.div r 256) 16) (Nat.div r 4096) 8 8 :: rest) =
 _q [N6.mk x y z w 8 8] ++ rest:=by
 dsimp only [_q,N6.isZero]
 have hz_iff:=_cV hx hy hz hw
 by_cases h0:_af x y z w=0
 · have hb:Nat.beq (_af x y z w) 0=true:=beq_eq.mpr h0
   rcases hz_iff.mp h0 with ⟨rfl,rfl,rfl,rfl⟩
   rw [hb];rfl
 · have hb:Nat.beq (_af x y z w) 0=false:=by
    cases hc:Nat.beq (_af x y z w) 0 with
    | false=>rfl
    | true=>exact False.elim (h0 (beq_eq.mp hc))
   have hdec:=_fF hx hy hz hw h0
   have hnz:(Nat.beq x 8&&Nat.beq y 8&&Nat.beq z 8&&Nat.beq w 8&&Nat.beq 8 8&&Nat.beq 8 8)=false:=by
    cases hc:(Nat.beq x 8&&Nat.beq y 8&&Nat.beq z 8&&Nat.beq w 8&&Nat.beq 8 8&&Nat.beq 8 8) with
    | false=>rfl
    | true=>
     simp only [and_eq_true,beq_eq] at hc
     exact False.elim (h0 (hz_iff.mpr ⟨hc.1.1.1.1.1,hc.1.1.1.1.2,hc.1.1.1.2,hc.1.1.2⟩))
   rw [hb,hnz];simp only [_dq,_aF,hdec.1,hdec.2.1,hdec.2.2.1,hdec.2.2.2,List.singleton_append]
lemma _ek (xs ys:List N6):_q (xs ++ ys)=_q xs ++ _q ys:=by
 induction xs with
 | nil=>rfl
 | cons x rest ih=>
  simp only [List.cons_append,_q]
  cases x.isZero <;> simp [ih]
lemma _do (F:MUBFamily) {c0 c1 c2 c3:N6}
 (h0:c0.inBounds=true) (h1:c1.inBounds=true)
 (h2:c2.inBounds=true) (h3:c3.inBounds=true) (ρ:P6) :
 let rc (i:Fin 6):Nat:=_af (c0.get i.val) (c1.get i.val) (c2.get i.val) (c3.get i.val)
 let body:=_cW 65536 (rc (ρ 0)) (rc (ρ 1)) (rc (ρ 2)) (rc (ρ 3)) (rc (ρ 4)) (rc (ρ 5))
 _n F (Nat.mul body 2)=_b F [c0,c1,c2,c3]:=by
 intro rc body
 rcases c0 with ⟨a0,a1,a2,a3,a4,a5⟩;rcases c1 with ⟨b0,b1,b2,b3,b4,b5⟩
 rcases c2 with ⟨d0,d1,d2,d3,d4,d5⟩;rcases c3 with ⟨e0,e1,e2,e3,e4,e5⟩
 rw [N6.inBounds_iff] at h0 h1 h2 h3;dsimp only at h0 h1 h2 h3
 let c0:N6:=⟨a0,a1,a2,a3,a4,a5⟩;let c1:N6:=⟨b0,b1,b2,b3,b4,b5⟩
 let c2:N6:=⟨d0,d1,d2,d3,d4,d5⟩;let c3:N6:=⟨e0,e1,e2,e3,e4,e5⟩
 have hg0:∀ i:Fin 6,1 ≤ c0.get i.val ∧ c0.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [c0,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hg1:∀ i:Fin 6,1 ≤ c1.get i.val ∧ c1.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [c1,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hg2:∀ i:Fin 6,1 ≤ c2.get i.val ∧ c2.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [c2,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hg3:∀ i:Fin 6,1 ≤ c3.get i.val ∧ c3.get i.val ≤ 15:=fun i=>by
  fin_cases i <;> simp only [c3,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 have hrc_lt:∀ i:Fin 6,rc i < 65536:=fun i=>_gn (hg0 i) (hg1 i) (hg2 i) (hg3 i)
 have hu:=_dW (base:=65536) (by norm_num)
  (hrc_lt (ρ 0)) (hrc_lt (ρ 1)) (hrc_lt (ρ 2)) (hrc_lt (ρ 3)) (hrc_lt (ρ 4)) (hrc_lt (ρ 5))
 have hr0:body % 65536=rc (ρ 0):=hu.1
 have hr1:body/65536 % 65536=rc (ρ 1):=hu.2.1
 have hr2:body/4294967296 % 65536=rc (ρ 2):=hu.2.2.1
 have hr3:body/281474976710656 % 65536=rc (ρ 3):=hu.2.2.2.1
 have hr4:body/18446744073709551616 % 65536=rc (ρ 4):=hu.2.2.2.2.1
 have hr5:body/1208925819614629174706176=rc (ρ 5):=hu.2.2.2.2.2
 simp only [_bl]
 by_cases hbz:body*2=0
 · rw [hbz,_aV]
   have hb0:body=0:=by omega
   have hrc0:∀ i:Fin 6,rc i=0:=by
    intro i
    have hi:rc (ρ (ρ.symm i))=0:=by
     generalize ρ.symm i=k
     fin_cases k
     · change rc (ρ 0)=0;rw [←hr0,hb0]
     · change rc (ρ 1)=0;rw [←hr1,hb0]
     · change rc (ρ 2)=0;rw [←hr2,hb0]
     · change rc (ρ 3)=0;rw [←hr3,hb0]
     · change rc (ρ 4)=0;rw [←hr4,hb0]
     · change rc (ρ 5)=0;rw [←hr5,hb0]
    simpa using hi
   have hmat0:(fun (i j:Fin 6)=>(_y [c0,c1,c2,c3] i.val).toVec j)=0:=by
    ext i j
    have h8:=(_cV (hg0 j) (hg1 j) (hg2 j) (hg3 j)).mp (hrc0 j)
    fin_cases i <;> simp [_y,N6.toVec,N6.zero,h8.1,h8.2.1,h8.2.2.1,h8.2.2.2]
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
   dsimp only [_b];rw [hmat0,_fh]
 · have hmod2:(body*2) % 2 ≠ 1:=by omega
   dsimp only [_n]
   rw [if_neg hbz,if_neg hmod2]
   have hdiv2:body*2/2=body:=by omega
   let mkRow (i:Fin 6):N6:=⟨c0.get i.val,c1.get i.val,c2.get i.val,c3.get i.val,8,8⟩
   have hunp:_i (body*2) =
    _q [mkRow (ρ 0),mkRow (ρ 1),mkRow (ρ 2),mkRow (ρ 3),mkRow (ρ 4),mkRow (ρ 5)]:=by
    dsimp only [_i]
    simp only [_dq,_aF,hdiv2,hr0,hr1,hr2,hr3,hr4,hr5]
    have hd:∀ (k:Fin 6) (rest:List N6),
     (match Nat.beq (rc (ρ k)) 0 with
      | true=>rest
      | false=>N6.mk (rc (ρ k) % 16) (rc (ρ k)/16 % 16) (rc (ρ k)/256 % 16) (rc (ρ k)/4096) 8 8 :: rest) =
     _q [mkRow (ρ k)] ++ rest:=fun k rest=>by
     simpa only [_dq,_aF] using _eg (hg0 (ρ k)) (hg1 (ρ k)) (hg2 (ρ k)) (hg3 (ρ k)) rest
    rw [hd 5 [],hd 4,hd 3,hd 2,hd 1,hd 0]
    simp only [←_ek,List.cons_append,List.nil_append,List.append_nil]
   rw [hunp,_aj F (by simp)]
   rw [show _b F [c0,c1,c2,c3] =
    _x F (fun i j=>(_y [c0,c1,c2,c3] j.val).toVec i) from
    (_O F _).symm]
   dsimp only [_b]
   have hmat:(fun (i j:Fin 6)=>
    (_y [mkRow (ρ 0),mkRow (ρ 1),mkRow (ρ 2),mkRow (ρ 3),mkRow (ρ 4),mkRow (ρ 5)] i.val).toVec j) =
    (fun (i j:Fin 6)=>(_y [c0,c1,c2,c3] j.val).toVec (ρ i)):=by
    ext i j
    fin_cases i <;> fin_cases j <;>
     simp [_y,mkRow,N6.toVec,_V,_U,_T,_S,_R,_Z] <;>
     exact (congrFun N6.toVec_zero _).symm
   rw [hmat]
   exact _cG F (fun i j=>(_y [c0,c1,c2,c3] j.val).toVec i) ρ
lemma _eM (F:MUBFamily) (cs:Nat) {c0 c1 c2 c3:N6}
 (h0:c0.inBounds=true) (h1:c1.inBounds=true)
 (h2:c2.inBounds=true) (h3:c3.inBounds=true) :
 _n F (_et cs c0 c1 c2 c3)=_b F [c0,c1,c2,c3]:=by
 let rc (i:Fin 6):Nat:=_af (c0.get i.val) (c1.get i.val) (c2.get i.val) (c3.get i.val)
 have hneg_rc:∀ i:Fin 6,_r 69904 (rc i) =
  _af (c0.neg.get i.val) (c1.neg.get i.val) (c2.neg.get i.val) (c3.neg.get i.val):=by
  intro i
  rcases c0 with ⟨a0,a1,a2,a3,a4,a5⟩;rcases c1 with ⟨b0,b1,b2,b3,b4,b5⟩
  rcases c2 with ⟨d0,d1,d2,d3,d4,d5⟩;rcases c3 with ⟨e0,e1,e2,e3,e4,e5⟩
  rw [N6.inBounds_iff] at h0 h1 h2 h3;dsimp only at h0 h1 h2 h3
  fin_cases i <;> simp only [rc,N6.neg,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z,_bd] <;>
   exact _fv (by omega) (by omega) (by omega) (by omega)
 have hneg_eval:_b F [c0.neg,c1.neg,c2.neg,c3.neg]=_b F [c0,c1,c2,c3]:=by
  dsimp only [_b]
  have hneg:(fun (i j:Fin 6)=>(_y [c0.neg,c1.neg,c2.neg,c3.neg] i.val).toVec j) =
   (fun (i j:Fin 6)=>-((_y [c0,c1,c2,c3] i.val).toVec j)):=by
   ext i j
   fin_cases i <;> simp [_y,N6.toVec_neg h0,N6.toVec_neg h1,N6.toVec_neg h2,N6.toVec_neg h3,N6.toVec_zero]
  rw [hneg,_gp]
 rcases c0 with ⟨a0,a1,a2,a3,a4,a5⟩;rcases c1 with ⟨b0,b1,b2,b3,b4,b5⟩
 rcases c2 with ⟨d0,d1,d2,d3,d4,d5⟩;rcases c3 with ⟨e0,e1,e2,e3,e4,e5⟩
 let c0:N6:=⟨a0,a1,a2,a3,a4,a5⟩;let c1:N6:=⟨b0,b1,b2,b3,b4,b5⟩
 let c2:N6:=⟨d0,d1,d2,d3,d4,d5⟩;let c3:N6:=⟨e0,e1,e2,e3,e4,e5⟩
 dsimp only [_et]
 change _n F (_cU (rc 0) (rc 1) (rc 2) (rc 3) (rc 4) (rc 5) _)=_b F [c0,c1,c2,c3]
 refine _bL rc _ (fun r=>_n F r=_b F [c0,c1,c2,c3]) fun ρ=>?_
 have hpos:_n F (Nat.mul (_cW 65536 (rc (ρ 0)) (rc (ρ 1)) (rc (ρ 2)) (rc (ρ 3)) (rc (ρ 4)) (rc (ρ 5))) 2) =
  _b F [c0,c1,c2,c3]:=_do F h0 h1 h2 h3 ρ
 have hneg:_n F (Nat.mul (_aL 65536 69904 (rc (ρ 0)) (rc (ρ 1)) (rc (ρ 2)) (rc (ρ 3)) (rc (ρ 4)) (rc (ρ 5))) 2) =
  _b F [c0,c1,c2,c3]:=by
  rcases _bo 65536 69904 (fun i=>rc (ρ i)) with ⟨τ,hτ⟩
  rw [hτ]
  simp only [hneg_rc]
  have h1':=_do F (N6.inBounds_neg h0) (N6.inBounds_neg h1)
   (N6.inBounds_neg h2) (N6.inBounds_neg h3) (τ.trans ρ)
  simp only [Equiv.trans_apply] at h1'
  rw [h1',hneg_eval]
 cases Nat.beq cs 1
 · cases Nat.beq cs 2
   · exact _dR (g:=fun b=>_n F (Nat.mul b 2)) hpos hneg
   · exact hneg
 · exact hpos
lemma _D (F:MUBFamily) (cs0 cs1 cs2 cs3:Nat) {c0 c1 c2 c3:N6}
 (h0:c0.inBounds=true) (h1:c1.inBounds=true)
 (h2:c2.inBounds=true) (h3:c3.inBounds=true) :
 _n F (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3)=_b F [c0,c1,c2,c3]:=
 _eM F _ h0 h1 h2 h3
lemma _eo (F:MUBFamily) (c0 c1 c2:N6) :
 _b F [c0,c1,c2,N6.zero]=_b F [c0,c1,c2]:=by
 dsimp only [_b]
 have h:(fun (i j:Fin 6)=>(_y [c0,c1,c2,N6.zero] i.val).toVec j) =
  (fun (i j:Fin 6)=>(_y [c0,c1,c2] i.val).toVec j):=by
  ext i j;fin_cases i <;> rfl
 rw [h]
lemma _cF (F:MUBFamily) (c0 c1:N6) :
 _b F [c0,c1,N6.zero,N6.zero]=_b F [c0,c1]:=by
 dsimp only [_b]
 have h:(fun (i j:Fin 6)=>(_y [c0,c1,N6.zero,N6.zero] i.val).toVec j) =
  (fun (i j:Fin 6)=>(_y [c0,c1] i.val).toVec j):=by
  ext i j;fin_cases i <;> rfl
 rw [h]
lemma _ep (F:MUBFamily) (c0:N6) :
 _b F [c0,N6.zero,N6.zero,N6.zero]=_b F [c0]:=by
 dsimp only [_b]
 have h:(fun (i j:Fin 6)=>(_y [c0,N6.zero,N6.zero,N6.zero] i.val).toVec j) =
  (fun (i j:Fin 6)=>(_y [c0] i.val).toVec j):=by
  ext i j;fin_cases i <;> rfl
 rw [h]
lemma _eA (F:MUBFamily) (s0 s1 s2 cs0 cs1 cs2:Nat) {c0 c1 c2:N6}
 (h0:c0.inBounds=true) (h1:c1.inBounds=true) (h2:c2.inBounds=true) :
 _n F (_dZ s0 s1 s2 cs0 cs1 cs2 c0 c1 c2)=_b F [c0,c1,c2]:=by
 have hperm:∀ q0 q1 q2 d0 d1 d2,[d0,d1,d2].Perm [c0,c1,c2] →
  d0.inBounds=true → d1.inBounds=true → d2.inBounds=true →
  _n F (_a q0 q1 q2 0 d0 d1 d2 N6.zero)=_b F [c0,c1,c2]:=fun q0 q1 q2 d0 d1 d2 hp hd0 hd1 hd2=>
  (_D F q0 q1 q2 0 hd0 hd1 hd2 N6.inBounds_zero).trans
   ((_eo F d0 d1 d2).trans (_ak F hp (by simp)))
 have p012:=hperm cs0 cs1 cs2 c0 c1 c2 (List.Perm.refl _) h0 h1 h2
 have p021:=hperm cs0 cs2 cs1 c0 c2 c1 (List.Perm.cons c0 (swap c1 c2 [])) h0 h2 h1
 have p102:=hperm cs1 cs0 cs2 c1 c0 c2 (swap c0 c1 [c2]) h1 h0 h2
 have p120:=hperm cs1 cs2 cs0 c1 c2 c0 ((List.Perm.cons c1 (swap c0 c2 [])).trans (swap c0 c1 [c2])) h1 h2 h0
 have p201:=hperm cs2 cs0 cs1 c2 c0 c1 ((swap c0 c2 [c1]).trans (List.Perm.cons c0 (swap c1 c2 []))) h2 h0 h1
 have p210:=hperm cs2 cs1 cs0 c2 c1 c0 (((swap c1 c2 [c0]).trans (List.Perm.cons c1 (swap c0 c2 []))).trans (swap c0 c1 [c2])) h2 h1 h0
 dsimp only [_dZ]
 generalize _n F=g at p012 p021 p102 p120 p201 p210 ⊢
 generalize _a cs0 cs1 cs2 0 c0 c1 c2 N6.zero=k012 at p012 ⊢
 generalize _a cs0 cs2 cs1 0 c0 c2 c1 N6.zero=k021 at p021 ⊢
 generalize _a cs1 cs0 cs2 0 c1 c0 c2 N6.zero=k102 at p102 ⊢
 generalize _a cs1 cs2 cs0 0 c1 c2 c0 N6.zero=k120 at p120 ⊢
 generalize _a cs2 cs0 cs1 0 c2 c0 c1 N6.zero=k201 at p201 ⊢
 generalize _a cs2 cs1 cs0 0 c2 c1 c0 N6.zero=k210 at p210 ⊢
 repeat (first | exact p012 | exact p021 | exact p102 | exact p120 | exact p201 | exact p210
               | apply _dR | split)
lemma _ez (F:MUBFamily) (s0 s1 s2 s3 cs0 cs1 cs2 cs3:Nat) {c0 c1 c2 c3:N6}
 (h0:c0.inBounds=true) (h1:c1.inBounds=true)
 (h2:c2.inBounds=true) (h3:c3.inBounds=true) :
 _n F (_dY s0 s1 s2 s3 cs0 cs1 cs2 cs3 c0 c1 c2 c3)=_b F [c0,c1,c2,c3]:=by
 have hp3:∀ q0 q1 q2 q3 d0 d1 d2 d3,[d0,d1,d2,d3].Perm [c0,c1,c2,c3] →
  d0.inBounds=true → d1.inBounds=true → d2.inBounds=true → d3.inBounds=true →
  _n F (_J (_J (_a q0 q1 q2 q3 d0 d1 d2 d3) (_a q0 q2 q1 q3 d0 d2 d1 d3))
   (_J (_J (_a q1 q0 q2 q3 d1 d0 d2 d3) (_a q1 q2 q0 q3 d1 d2 d0 d3))
    (_J (_a q2 q0 q1 q3 d2 d0 d1 d3) (_a q2 q1 q0 q3 d2 d1 d0 d3))))=_b F [c0,c1,c2,c3]:=by
  intro q0 q1 q2 q3 d0 d1 d2 d3 hp hd0 hd1 hd2 hd3
  have hq:∀ r0 r1 r2 r3 e0 e1 e2 e3,[e0,e1,e2,e3].Perm [d0,d1,d2,d3] →
   e0.inBounds=true → e1.inBounds=true → e2.inBounds=true → e3.inBounds=true →
   _n F (_a r0 r1 r2 r3 e0 e1 e2 e3)=_b F [c0,c1,c2,c3]:=fun r0 r1 r2 r3 e0 e1 e2 e3 hpe he0 he1 he2 he3=>
   (_D F r0 r1 r2 r3 he0 he1 he2 he3).trans (_ak F (hpe.trans hp) (by simp))
  refine _Y F (_Y F ?_ ?_) (_Y F (_Y F ?_ ?_) (_Y F ?_ ?_))
  · exact hq q0 q1 q2 q3 d0 d1 d2 d3 (List.Perm.refl _) hd0 hd1 hd2 hd3
  · exact hq q0 q2 q1 q3 d0 d2 d1 d3 (List.Perm.cons d0 (swap d1 d2 [d3])) hd0 hd2 hd1 hd3
  · exact hq q1 q0 q2 q3 d1 d0 d2 d3 (swap d0 d1 [d2,d3]) hd1 hd0 hd2 hd3
  · exact hq q1 q2 q0 q3 d1 d2 d0 d3 ((List.Perm.cons d1 (swap d0 d2 [d3])).trans (swap d0 d1 [d2,d3])) hd1 hd2 hd0 hd3
  · exact hq q2 q0 q1 q3 d2 d0 d1 d3 ((swap d0 d2 [d1,d3]).trans (List.Perm.cons d0 (swap d1 d2 [d3]))) hd2 hd0 hd1 hd3
  · exact hq q2 q1 q0 q3 d2 d1 d0 d3 (((swap d1 d2 [d0,d3]).trans (List.Perm.cons d1 (swap d0 d2 [d3]))).trans (swap d0 d1 [d2,d3])) hd2 hd1 hd0 hd3
 have hp3tail:∀ q0 q1 q2 q3 d0 d1 d2 d3,[d0,d1,d2,d3].Perm [c0,c1,c2,c3] →
  d0.inBounds=true → d1.inBounds=true → d2.inBounds=true → d3.inBounds=true →
  _n F (_J (_J (_a q0 q1 q2 q3 d0 d1 d2 d3) (_a q0 q1 q3 q2 d0 d1 d3 d2))
   (_J (_J (_a q0 q2 q1 q3 d0 d2 d1 d3) (_a q0 q2 q3 q1 d0 d2 d3 d1))
    (_J (_a q0 q3 q1 q2 d0 d3 d1 d2) (_a q0 q3 q2 q1 d0 d3 d2 d1))))=_b F [c0,c1,c2,c3]:=by
  intro q0 q1 q2 q3 d0 d1 d2 d3 hp hd0 hd1 hd2 hd3
  have hq:∀ r1 r2 r3 e1 e2 e3,[e1,e2,e3].Perm [d1,d2,d3] →
   e1.inBounds=true → e2.inBounds=true → e3.inBounds=true →
   _n F (_a q0 r1 r2 r3 d0 e1 e2 e3)=_b F [c0,c1,c2,c3]:=fun r1 r2 r3 e1 e2 e3 hpe he1 he2 he3=>
   (_D F q0 r1 r2 r3 hd0 he1 he2 he3).trans (_ak F ((List.Perm.cons d0 hpe).trans hp) (by simp))
  refine _Y F (_Y F ?_ ?_) (_Y F (_Y F ?_ ?_) (_Y F ?_ ?_))
  · exact hq q1 q2 q3 d1 d2 d3 (List.Perm.refl _) hd1 hd2 hd3
  · exact hq q1 q3 q2 d1 d3 d2 (List.Perm.cons d1 (swap d2 d3 [])) hd1 hd3 hd2
  · exact hq q2 q1 q3 d2 d1 d3 (swap d1 d2 [d3]) hd2 hd1 hd3
  · exact hq q2 q3 q1 d2 d3 d1 ((List.Perm.cons d2 (swap d1 d3 [])).trans (swap d1 d2 [d3])) hd2 hd3 hd1
  · exact hq q3 q1 q2 d3 d1 d2 ((swap d1 d3 [d2]).trans (List.Perm.cons d1 (swap d2 d3 []))) hd3 hd1 hd2
  · exact hq q3 q2 q1 d3 d2 d1 (((swap d2 d3 [d1]).trans (List.Perm.cons d2 (swap d1 d3 []))).trans (swap d1 d2 [d3])) hd3 hd2 hd1
 have t0:=hp3tail cs0 cs1 cs2 cs3 c0 c1 c2 c3 (List.Perm.refl _) h0 h1 h2 h3
 have t1:=hp3tail cs1 cs0 cs2 cs3 c1 c0 c2 c3 (swap c0 c1 [c2,c3]) h1 h0 h2 h3
 have t2:=hp3tail cs2 cs0 cs1 cs3 c2 c0 c1 c3 ((swap c0 c2 [c1,c3]).trans (List.Perm.cons c0 (swap c1 c2 [c3]))) h2 h0 h1 h3
 have t3:=hp3tail cs3 cs0 cs1 cs2 c3 c0 c1 c2
  (((swap c0 c3 [c1,c2]).trans (List.Perm.cons c0 (swap c1 c3 [c2]))).trans
   (List.Perm.cons c0 (List.Perm.cons c1 (swap c2 c3 [])))) h3 h0 h1 h2
 have s_0:=hp3 cs0 cs1 cs2 cs3 c0 c1 c2 c3 (List.Perm.refl _) h0 h1 h2 h3
 have k0123:=_D F cs0 cs1 cs2 cs3 h0 h1 h2 h3
 have k1023:=(_D F cs1 cs0 cs2 cs3 h1 h0 h2 h3).trans (_ak F (swap c0 c1 [c2,c3]) (by simp))
 have k0132:=(_D F cs0 cs1 cs3 cs2 h0 h1 h3 h2).trans (_ak F (List.Perm.cons c0 (List.Perm.cons c1 (swap c2 c3 []))) (by simp))
 have k1032:=(_D F cs1 cs0 cs3 cs2 h1 h0 h3 h2).trans (_ak F
  ((swap c0 c1 [c3,c2]).trans (List.Perm.cons c0 (List.Perm.cons c1 (swap c2 c3 [])))) (by simp))
 have k0213:=(_D F cs0 cs2 cs1 cs3 h0 h2 h1 h3).trans (_ak F (List.Perm.cons c0 (swap c1 c2 [c3])) (by simp))
 dsimp only [_dY]
 generalize _n F=g at t0 t1 t2 t3 s_0 k0123 k1023 k0132 k1032 k0213 ⊢
 generalize _J (_J (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3) (_a cs0 cs1 cs3 cs2 c0 c1 c3 c2))
  (_J (_J (_a cs0 cs2 cs1 cs3 c0 c2 c1 c3) (_a cs0 cs2 cs3 cs1 c0 c2 c3 c1))
   (_J (_a cs0 cs3 cs1 cs2 c0 c3 c1 c2) (_a cs0 cs3 cs2 cs1 c0 c3 c2 c1)))=v_t0 at t0 ⊢
 generalize _J (_J (_a cs1 cs0 cs2 cs3 c1 c0 c2 c3) (_a cs1 cs0 cs3 cs2 c1 c0 c3 c2))
  (_J (_J (_a cs1 cs2 cs0 cs3 c1 c2 c0 c3) (_a cs1 cs2 cs3 cs0 c1 c2 c3 c0))
   (_J (_a cs1 cs3 cs0 cs2 c1 c3 c0 c2) (_a cs1 cs3 cs2 cs0 c1 c3 c2 c0)))=v_t1 at t1 ⊢
 generalize _J (_J (_a cs2 cs0 cs1 cs3 c2 c0 c1 c3) (_a cs2 cs0 cs3 cs1 c2 c0 c3 c1))
  (_J (_J (_a cs2 cs1 cs0 cs3 c2 c1 c0 c3) (_a cs2 cs1 cs3 cs0 c2 c1 c3 c0))
   (_J (_a cs2 cs3 cs0 cs1 c2 c3 c0 c1) (_a cs2 cs3 cs1 cs0 c2 c3 c1 c0)))=v_t2 at t2 ⊢
 generalize _J (_J (_a cs3 cs0 cs1 cs2 c3 c0 c1 c2) (_a cs3 cs0 cs2 cs1 c3 c0 c2 c1))
  (_J (_J (_a cs3 cs1 cs0 cs2 c3 c1 c0 c2) (_a cs3 cs1 cs2 cs0 c3 c1 c2 c0))
   (_J (_a cs3 cs2 cs0 cs1 c3 c2 c0 c1) (_a cs3 cs2 cs1 cs0 c3 c2 c1 c0)))=v_t3 at t3 ⊢
 generalize _J (_J (_a cs0 cs1 cs2 cs3 c0 c1 c2 c3) (_a cs0 cs2 cs1 cs3 c0 c2 c1 c3))
  (_J (_J (_a cs1 cs0 cs2 cs3 c1 c0 c2 c3) (_a cs1 cs2 cs0 cs3 c1 c2 c0 c3))
   (_J (_a cs2 cs0 cs1 cs3 c2 c0 c1 c3) (_a cs2 cs1 cs0 cs3 c2 c1 c0 c3)))=v_s0 at s_0 ⊢
 generalize _a cs0 cs1 cs2 cs3 c0 c1 c2 c3=v0123 at k0123 ⊢
 generalize _a cs1 cs0 cs2 cs3 c1 c0 c2 c3=v1023 at k1023 ⊢
 generalize _a cs0 cs1 cs3 cs2 c0 c1 c3 c2=v0132 at k0132 ⊢
 generalize _a cs1 cs0 cs3 cs2 c1 c0 c3 c2=v1032 at k1032 ⊢
 generalize _a cs0 cs2 cs1 cs3 c0 c2 c1 c3=v0213 at k0213 ⊢
 repeat (first | exact t0 | exact t1 | exact t2 | exact t3 | exact s_0
               | exact k0123 | exact k1023 | exact k0132 | exact k1032 | exact k0213
               | apply _dR | split)
lemma _gt (p:Nat × Nat × N6) (xs:List (Nat × Nat × N6)) :
 (_gc p xs).Perm (p :: xs):=by
 induction xs with
 | nil=>exact List.Perm.refl _
 | cons q qs ih=>
  dsimp only [_gc]
  cases Nat.ble p.1 q.1
  · exact (List.Perm.cons q ih).trans (swap p q qs)
  · exact List.Perm.refl _
lemma _fg (cs:List N6) :
 ((_aK cs).map (fun p=>p.2.2)).Perm cs:=by
 induction cs with
 | nil=>exact List.Perm.refl _
 | cons c rest ih=>
  dsimp only [_aK]
  rcases _fP c with ⟨s,cs0⟩
  have h1:=(_gt (s,cs0,c) (_aK rest)).map (fun p:Nat × Nat × N6=>p.2.2)
  simp only [map_cons] at h1
  exact h1.trans (List.Perm.cons c ih)
lemma _di (F:MUBFamily):_b F []=1:=by
 dsimp only [_b]
 have h0:(fun (i j:Fin 6)=>(_y [] i.val).toVec j)=0:=by
  ext i j;simp [_y,N6.toVec_zero]
 rw [h0,_fh]
lemma _ds (F:MUBFamily) (xs:List (Nat × Nat × N6))
 (hlen:xs.length ≤ 4) (hb:∀ p∈xs,p.2.2.inBounds=true) :
 _n F (_av xs)=_b F (xs.map (fun p=>p.2.2)):=by
 rcases xs with _ | ⟨⟨s0,cs0,c0⟩,_ | ⟨⟨s1,cs1,c1⟩,_ | ⟨⟨s2,cs2,c2⟩,_ | ⟨⟨s3,cs3,c3⟩,_ | ⟨p4,rest⟩⟩⟩⟩⟩
 · exact (_aV F).trans (_di F).symm
 · exact (_D F cs0 0 0 0 (hb (s0,cs0,c0) (by simp)) N6.inBounds_zero N6.inBounds_zero N6.inBounds_zero).trans
    (_ep F c0)
 · dsimp only [_av,List.map]
   have hc0:=hb (s0,cs0,c0) (by simp);have hc1:=hb (s1,cs1,c1) (by simp)
   have ha:=(_D F cs0 cs1 0 0 hc0 hc1 N6.inBounds_zero N6.inBounds_zero).trans (_cF F c0 c1)
   have hb2:=((_D F cs1 cs0 0 0 hc1 hc0 N6.inBounds_zero N6.inBounds_zero).trans (_cF F c1 c0)).trans
    (_ak F (swap c0 c1 []) (by simp))
   cases Nat.beq s0 s1
   · exact ha
   · exact _Y F ha hb2
 · exact _eA F s0 s1 s2 cs0 cs1 cs2
    (hb (s0,cs0,c0) (by simp)) (hb (s1,cs1,c1) (by simp)) (hb (s2,cs2,c2) (by simp))
 · exact _ez F s0 s1 s2 s3 cs0 cs1 cs2 cs3
    (hb (s0,cs0,c0) (by simp)) (hb (s1,cs1,c1) (by simp)) (hb (s2,cs2,c2) (by simp)) (hb (s3,cs3,c3) (by simp))
 · simp at hlen;omega
lemma _aP (F:MUBFamily) {cs:List N6}
 (hlen:cs.length ≤ 4) (hb:∀ c∈cs,c.inBounds=true) :
 _n F (_av (_aK cs))=_b F cs:=by
 have hp:=_fg cs
 have hlen_map:((_aK cs).map (fun p=>p.2.2)).length=cs.length:=hp.length_eq
 have hlen':(_aK cs).length ≤ 4:=by rw [List.length_map] at hlen_map;omega
 have hb':∀ p∈_aK cs,p.2.2.inBounds=true:=fun p hmem=>
  hb p.2.2 (hp.subset (List.mem_map_of_mem hmem))
 exact (_ds F (_aK cs) hlen' hb').trans (_ak F hp (by omega))
lemma _aB {rs:List N6} (hb:∀ r∈rs,r.inBounds=true) (j:Fin 6) :
 (_m rs j.val).inBounds=true:=by
 have hrow:∀ k:Nat,1 ≤ (_y rs k).get j.val ∧ (_y rs k).get j.val ≤ 15:=by
  intro k
  rw [_aA]
  have hrb:(rs.getD k N6.zero).inBounds=true:=by
   by_cases hlt:k < rs.length
   · rw [getD_eq_getElem _ _ hlt];exact hb _ (List.getElem_mem hlt)
   · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)];exact N6.inBounds_zero
  rcases hrow_mk:rs.getD k N6.zero with ⟨x0,x1,x2,x3,x4,x5⟩
  rw [hrow_mk,N6.inBounds_iff] at hrb;dsimp only at hrb
  fin_cases j <;> simp only [Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
   show (5:Fin 6).val=5 from rfl,_V,_U,_T,_S,_R,_Z] <;> omega
 rw [N6.inBounds_iff];dsimp only [_m]
 exact ⟨(hrow 0).1,(hrow 0).2,(hrow 1).1,(hrow 1).2,(hrow 2).1,(hrow 2).2,
  (hrow 3).1,(hrow 3).2,(hrow 4).1,(hrow 4).2,(hrow 5).1,(hrow 5).2⟩
lemma _bp (F:MUBFamily) (rs:List N6) :
 _b F [_m rs 0,_m rs 1,_m rs 2,
  _m rs 3,_m rs 4,_m rs 5] =
  _b F rs:=by
 rw [show _b F rs=_x F (fun i j=>(_y rs j.val).toVec i) from
  (_O F _).symm]
 dsimp only [_b]
 have h:(fun (i j:Fin 6)=>
  (_y [_m rs 0,_m rs 1,_m rs 2,
   _m rs 3,_m rs 4,_m rs 5] i.val).toVec j) =
  (fun (i j:Fin 6)=>(_y rs j.val).toVec i):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
   simp [_y,_m,N6.toVec,_V,_U,_T,_S,_R,_Z]
 rw [h]
lemma _co (rs:List N6) (hlen:rs.length ≤ 6) :
 _cp rs=_q [_m rs 0,_m rs 1,_m rs 2,
  _m rs 3,_m rs 4,_m rs 5]:=by
 rcases rs with _ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,
  _ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,_ | _⟩⟩⟩⟩⟩⟩
 all_goals first | rfl | (simp at hlen;omega)
lemma _fH (rs:List N6) (hlen:rs.length ≤ 6) :
 _ec rs=_q [_m rs 0,_m rs 1,_m rs 2,_m rs 3]:=by
 rcases rs with _ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,
  _ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,_ | ⟨⟨_,_,_,_,_,_⟩,_ | _⟩⟩⟩⟩⟩⟩
 all_goals first | rfl | (simp at hlen;omega)
lemma _p (F:MUBFamily) {rows:List N6}
 (hok:(_u rows).1=true) :
 _n F (_u rows).2=_b F rows:=by
 dsimp only [_u] at hok ⊢
 cases hnzR:_q rows with
 | nil=>
  rw [hnzR] at hok;dsimp only at hok ⊢
  simp only [and_eq_true,ble_eq,_bk] at hok
  rw [_aV,←_aj F hok.1,hnzR,_di]
 | cons r0 rs0=>
  rw [hnzR] at hok;dsimp only at hok ⊢
  cases hnzC:_cp (r0 :: rs0) with
  | nil=>
   rw [hnzC] at hok;dsimp only at hok ⊢
   simp only [and_eq_true,ble_eq,_bk] at hok
   have hR_len:(r0 :: rs0).length ≤ 6:=by rw [←hnzR];exact (_bb rows).trans hok.1
   have hC_eq:_b F (_cp (r0 :: rs0))=_b F rows:=by
    rw [_co (r0 :: rs0) hR_len,_aj F (by simp),_bp,
     ←hnzR,_aj F hok.1]
   rw [_aV,←hC_eq,hnzC,_di]
  | cons c0 cs0=>
   rw [hnzC] at hok;dsimp only at hok ⊢
   have hok':Nat.ble (_az rows) 6=true ∧ _cA N6.inBounds rows=true ∧
    Nat.ble (_J (_az (r0 :: rs0)) (_az (c0 :: cs0))) 4=true:=by
    cases h1:Nat.ble (_az (c0 :: cs0)) (_az (r0 :: rs0)) <;>
    cases h2:Nat.ble (_az (r0 :: rs0)) (_az (c0 :: cs0)) <;>
    simp only [h1,h2,and_eq_true] at hok
    all_goals exact ⟨hok.1.1,hok.1.2,hok.2⟩
   rcases hok' with ⟨hlen,hb,hmin⟩
   simp only [ble_eq,_bk,_dK] at hlen hb hmin
   have hR_len:(r0 :: rs0).length ≤ 6:=by rw [←hnzR];exact (_bb rows).trans hlen
   have hR_eq:_b F (r0 :: rs0)=_b F rows:=by
    rw [←hnzR];exact _aj F hlen
   have hR_b:∀ r∈r0 :: rs0,r.inBounds=true:=fun r hr=>by
    rw [←hnzR] at hr;exact hb r (_fo hr)
   have hC_eq:_b F (c0 :: cs0)=_b F rows:=by
    rw [←hnzC,_co (r0 :: rs0) hR_len,_aj F (by simp),
     _bp,hR_eq]
   have hC_b:∀ c∈c0 :: cs0,c.inBounds=true:=fun c hc=>by
    rw [←hnzC,_co (r0 :: rs0) hR_len] at hc
    have hmem:=_fo hc
    simp only [mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact _aB hR_b 0
    · exact _aB hR_b 1
    · exact _aB hR_b 2
    · exact _aB hR_b 3
    · exact _aB hR_b 4
    · exact _aB hR_b 5
   have hmin':min (r0 :: rs0).length (c0 :: cs0).length ≤ 4:=by
    dsimp only [_J] at hmin
    cases hc:Nat.ble (r0 :: rs0).length (c0 :: cs0).length
    · rw [hc] at hmin;exact le_trans (min_le_right _ _) hmin
    · rw [hc] at hmin;exact le_trans (min_le_left _ _) hmin
   cases h1:Nat.ble (_az (c0 :: cs0)) (_az (r0 :: rs0))
   · dsimp only
     have hlt:(r0 :: rs0).length ≤ (c0 :: cs0).length:=by
      by_contra h;have:=ble_eq.mpr (Nat.le_of_not_le h);simp only [_bk] at h1;rw [this] at h1;cases h1
     exact (_aP F (by omega) hR_b).trans hR_eq
   · dsimp only
     have hcr:(c0 :: cs0).length ≤ (r0 :: rs0).length:=by simpa [_bk,ble_eq] using h1
     cases h2:Nat.ble (_az (r0 :: rs0)) (_az (c0 :: cs0))
     · dsimp only
       exact (_aP F (by omega) hC_b).trans hC_eq
     · dsimp only
       have hrc:(r0 :: rs0).length ≤ (c0 :: cs0).length:=by simpa [_bk,ble_eq] using h2
       have hC_ev:=(_aP F (by omega) hC_b).trans hC_eq
       have hR_ev:=(_aP F (by omega) hR_b).trans hR_eq
       cases Nat.beq (_fI (_aK (c0 :: cs0)) (_aK (r0 :: rs0))) 1
       · cases Nat.beq (_fI (_aK (c0 :: cs0)) (_aK (r0 :: rs0))) 2
         · exact _Y F hC_ev hR_ev
         · exact hR_ev
       · exact hC_ev
def _P (v:N6) (idx:Nat):N6:=
 match Nat.ble idx 2 with
 | true=>match Nat.beq idx 0 with
  | true=>⟨Nat.add v.a0 1,v.a1,v.a2,v.a3,v.a4,v.a5⟩
  | false=>match Nat.beq idx 1 with
   | true=>⟨v.a0,Nat.add v.a1 1,v.a2,v.a3,v.a4,v.a5⟩
   | false=>⟨v.a0,v.a1,Nat.add v.a2 1,v.a3,v.a4,v.a5⟩
 | false=>match Nat.beq idx 3 with
  | true=>⟨v.a0,v.a1,v.a2,Nat.add v.a3 1,v.a4,v.a5⟩
  | false=>match Nat.beq idx 4 with
   | true=>⟨v.a0,v.a1,v.a2,v.a3,Nat.add v.a4 1,v.a5⟩
   | false=>⟨v.a0,v.a1,v.a2,v.a3,v.a4,Nat.add v.a5 1⟩
def _X (v:N6) (idx:Nat):N6:=
 match Nat.ble idx 2 with
 | true=>match Nat.beq idx 0 with
  | true=>⟨Nat.sub v.a0 1,v.a1,v.a2,v.a3,v.a4,v.a5⟩
  | false=>match Nat.beq idx 1 with
   | true=>⟨v.a0,Nat.sub v.a1 1,v.a2,v.a3,v.a4,v.a5⟩
   | false=>⟨v.a0,v.a1,Nat.sub v.a2 1,v.a3,v.a4,v.a5⟩
 | false=>match Nat.beq idx 3 with
  | true=>⟨v.a0,v.a1,v.a2,Nat.sub v.a3 1,v.a4,v.a5⟩
  | false=>match Nat.beq idx 4 with
   | true=>⟨v.a0,v.a1,v.a2,v.a3,Nat.sub v.a4 1,v.a5⟩
   | false=>⟨v.a0,v.a1,v.a2,v.a3,v.a4,Nat.sub v.a5 1⟩
def _cq (code:Nat) (mult:ZN):Bool × KV:=
 let sf:=Nat.mod code 2;let r1:=Nat.div code 2
 let inv0:=Nat.mod r1 2;let r2:=Nat.div r1 2
 let i:=Nat.mod r2 8;let r3:=Nat.div r2 8
 let a:=N6.unpack (Nat.mod r3 16777216)
 let b:=N6.unpack (Nat.div r3 16777216)
 let c:=(a.add b).neg
 let ai:=match Nat.beq inv0 1 with | true=>_X a i | false=>_P a i
 let bi:=match Nat.beq inv0 1 with | true=>_P b i | false=>_X b i
 let a2_0:=match Nat.beq inv0 1 with | true=>_P ai 0 | false=>_X ai 0
 let b2_0:=match Nat.beq inv0 1 with | true=>_X bi 0 | false=>_P bi 0
 let a2_1:=match Nat.beq inv0 1 with | true=>_P ai 1 | false=>_X ai 1
 let b2_1:=match Nat.beq inv0 1 with | true=>_X bi 1 | false=>_P bi 1
 let a2_2:=match Nat.beq inv0 1 with | true=>_P ai 2 | false=>_X ai 2
 let b2_2:=match Nat.beq inv0 1 with | true=>_X bi 2 | false=>_P bi 2
 let a2_3:=match Nat.beq inv0 1 with | true=>_P ai 3 | false=>_X ai 3
 let b2_3:=match Nat.beq inv0 1 with | true=>_X bi 3 | false=>_P bi 3
 let a2_4:=match Nat.beq inv0 1 with | true=>_P ai 4 | false=>_X ai 4
 let b2_4:=match Nat.beq inv0 1 with | true=>_X bi 4 | false=>_P bi 4
 let a2_5:=match Nat.beq inv0 1 with | true=>_P ai 5 | false=>_X ai 5
 let b2_5:=match Nat.beq inv0 1 with | true=>_X bi 5 | false=>_P bi 5
 let ok:=Nat.ble sf 5&&Nat.ble inv0 1&&Nat.ble i 5 &&
  a.inBounds&&b.inBounds&&c.inBounds&&a.isBal&&b.isBal&&c.isBal&&N6.sum3Zero a b c &&
  a2_0.inBounds&&b2_0.inBounds&&a2_1.inBounds&&b2_1.inBounds&&a2_2.inBounds&&b2_2.inBounds &&
  a2_3.inBounds&&b2_3.inBounds&&a2_4.inBounds&&b2_4.inBounds&&a2_5.inBounds&&b2_5.inBounds
 let oc:=c.ord
 match Nat.beq oc 1 with
 | true=>(ok,.nil)
 | false=>
  let (gc,csc):=match Nat.beq oc 0 with | true=>(0,0) | false=>_aX oc c
  let rhs:=_au 0 sf 0 c.neg c N6.zero mult.neg
  let em (aa bb:N6):=_at 0 0 sf aa bb c oc gc csc mult
  (ok,_s (_s (_s rhs (em a2_0 b2_0)) (_s (em a2_1 b2_1) (em a2_2 b2_2)))
   (_s (_s (em a2_3 b2_3) (em a2_4 b2_4)) (em a2_5 b2_5)))
lemma _gi (v:N6):_P v 0=⟨v.a0+1,v.a1,v.a2,v.a3,v.a4,v.a5⟩:=rfl
lemma _gh (v:N6):_P v 1=⟨v.a0,v.a1+1,v.a2,v.a3,v.a4,v.a5⟩:=rfl
lemma _gg (v:N6):_P v 2=⟨v.a0,v.a1,v.a2+1,v.a3,v.a4,v.a5⟩:=rfl
lemma _gf (v:N6):_P v 3=⟨v.a0,v.a1,v.a2,v.a3+1,v.a4,v.a5⟩:=rfl
lemma _ge (v:N6):_P v 4=⟨v.a0,v.a1,v.a2,v.a3,v.a4+1,v.a5⟩:=rfl
lemma _gd (v:N6):_P v 5=⟨v.a0,v.a1,v.a2,v.a3,v.a4,v.a5+1⟩:=rfl
lemma _gD (v:N6):_X v 0=⟨v.a0 - 1,v.a1,v.a2,v.a3,v.a4,v.a5⟩:=rfl
lemma _gC (v:N6):_X v 1=⟨v.a0,v.a1 - 1,v.a2,v.a3,v.a4,v.a5⟩:=rfl
lemma _gB (v:N6):_X v 2=⟨v.a0,v.a1,v.a2 - 1,v.a3,v.a4,v.a5⟩:=rfl
lemma _gA (v:N6):_X v 3=⟨v.a0,v.a1,v.a2,v.a3 - 1,v.a4,v.a5⟩:=rfl
lemma _gz (v:N6):_X v 4=⟨v.a0,v.a1,v.a2,v.a3,v.a4 - 1,v.a5⟩:=rfl
lemma _gy (v:N6):_X v 5=⟨v.a0,v.a1,v.a2,v.a3,v.a4,v.a5 - 1⟩:=rfl
lemma _ch (v:N6) (i:Fin 6) :
 (_P v i.val).toVec=v.toVec+_l i:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases i with ⟨iv,hiv⟩
 ext ⟨kv,hkv⟩
 interval_cases iv <;> interval_cases kv <;>
  simp only [_gi,_gh,_gg,_gf,_ge,_gd,
   N6.toVec,Pi.add_apply,_l,_V,_U,_T,_S,_R,_Z] <;>
  (try simp) <;> omega
lemma _ci {v:N6} (i:Fin 6) (hpos:1 ≤ v.get i.val) :
 (_X v i.val).toVec=v.toVec - _l i:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases i with ⟨iv,hiv⟩
 ext ⟨kv,hkv⟩
 interval_cases iv <;> interval_cases kv <;>
  simp only [_gD,_gC,_gB,_gA,_gz,_gy,
   N6.toVec,Pi.sub_apply,_l,_V,_U,_T,_S,_R,_Z] at hpos ⊢ <;>
  (try simp) <;> omega
lemma N6.get_ge_one_of_inBounds {v:N6} (hb:v.inBounds=true) (i:Fin 6) :
 1 ≤ v.get i.val:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rw [N6.inBounds_iff] at hb;dsimp only at hb
 rcases i with ⟨iv,hiv⟩
 interval_cases iv <;>
  simp only [_V,_U,_T,_S,_R,_Z] <;> omega
lemma N6.isBal_of_toVec_sum {v:N6} (hb:v.inBounds=true)
 (hsum:∑i:Fin 6,v.toVec i=0):v.isBal=true:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rw [N6.inBounds_iff] at hb;dsimp only at hb
 simp only [Fin.sum_univ_six,N6.toVec,Fin.val_zero,Fin.val_one,Fin.val_two,
  show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
  show (5:Fin 6).val=5 from rfl,
  _V,_U,_T,_S,_R,_Z] at hsum
 simp only [N6.isBal,beq_eq,_C];omega
lemma N6.sum3Zero_of_toVec {a b c:N6}
 (hsum:a.toVec+b.toVec+c.toVec=0):N6.sum3Zero a b c=true:=by
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 rcases c with ⟨c0,c1,c2,c3,c4,c5⟩
 have hk:∀ k:Fin 6,(N6.mk a0 a1 a2 a3 a4 a5).toVec k +
  (N6.mk b0 b1 b2 b3 b4 b5).toVec k+(N6.mk c0 c1 c2 c3 c4 c5).toVec k=0:=fun k=>by
  have:=congrFun hsum k;simpa using this
 have h0:=hk 0;have h1:=hk 1;have h2:=hk 2
 have h3:=hk 3;have h4:=hk 4;have h5:=hk 5
 simp only [N6.toVec,Fin.val_zero,Fin.val_one,Fin.val_two,
  show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
  show (5:Fin 6).val=5 from rfl,
  _V,_U,_T,_S,_R,_Z] at h0 h1 h2 h3 h4 h5
 simp only [N6.sum3Zero,and_eq_true,beq_eq,_C]
 refine ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
lemma _dP (i:Fin 6):∑k:Fin 6,_l i k=1:=by
 fin_cases i <;> decide
lemma _cL {v:N6} (hb:v.inBounds=true) (i j:Fin 6) :
 1 ≤ (_P v i.val).get j.val:=by
 have h1:=N6.get_ge_one_of_inBounds hb j
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases i with ⟨iv,hiv⟩;rcases j with ⟨jv,hjv⟩
 interval_cases iv <;> interval_cases jv <;>
  simp only [_gi,_gh,_gg,_gf,_ge,_gd,
   _V,_U,_T,_S,_R,_Z] at h1 ⊢ <;> omega
lemma _eO (F:MUBFamily) (code:Nat) (mult:ZN)
 (hok:(_cq code mult).1=true) :
 _f F (_cq code mult).2=0:=by
 dsimp only [_cq] at hok ⊢
 set sf:=Nat.mod code 2;set r1:=Nat.div code 2
 set inv0:=Nat.mod r1 2;set r2:=Nat.div r1 2
 set i:=Nat.mod r2 8;set r3:=Nat.div r2 8
 set a:=N6.unpack (Nat.mod r3 16777216)
 set b:=N6.unpack (Nat.div r3 16777216)
 set c:=(a.add b).neg
 cases hoc1:Nat.beq c.ord 1
 · rw [hoc1] at hok;dsimp only at hok ⊢
   simp only [and_eq_true,ble_eq] at hok
   rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsf,hinv⟩,hi⟩,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,
    ha2_0⟩,hb2_0⟩,ha2_1⟩,hb2_1⟩,ha2_2⟩,hb2_2⟩,ha2_3⟩,hb2_3⟩,ha2_4⟩,hb2_4⟩,ha2_5⟩,hb2_5⟩
   let sff:Fin 6:=⟨sf,by omega⟩
   let ii:Fin 6:=⟨i,by omega⟩
   have hsumV:=N6.sum3Zero_sound hsum
   have hbal_a:=N6.isBal_sound hba
   have hbal_b:=N6.isBal_sound hbb
   have hbal_c:=N6.isBal_sound hbc
   have h_ab:a.toVec+b.toVec=-c.toVec:=by
    ext k;have:=congrFun hsumV k;simp only [Pi.add_apply,Pi.zero_apply,Pi.neg_apply] at this ⊢;omega
   have hrhs:_f F (_au 0 sf 0 c.neg c N6.zero mult.neg) =
    -mult.toReal*_j F [(0,a.toVec+b.toVec),(sff,c.toVec)]:=by
    have hsum_rhs:N6.sum3Zero c.neg c N6.zero=true:=N6.sum3Zero_of_toVec (by
     rw [N6.toVec_neg hc,N6.toVec_zero];ext k;simp)
    have he:=_H F 0 sff 0 (N6.inBounds_neg hc) hc N6.inBounds_zero
     (N6.isBal_neg hc hbc) hbc N6.isBal_zero hsum_rhs mult.neg
    simp only [Fin.val_zero,sff] at he
    rw [he,ZN.toReal_neg,N6.toVec_neg hc,N6.toVec_zero,←h_ab]
    have hp:([(0,a.toVec+b.toVec),(sff,c.toVec),((0:Fin 6),(0:Fin 6 → ℤ))]).Perm
     [(0,(0:Fin 6 → ℤ)),(0,a.toVec+b.toVec),(sff,c.toVec)]:=
     (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
    rw [_g F hp,_v]
   set gcPair:=match Nat.beq c.ord 0 with | true=>(0,0) | false=>_aX c.ord c
   simp only [_N]
   rw [hrhs]
   have hinv_cases:inv0=0 ∨ inv0=1:=by omega
   rcases hinv_cases with hinv0 | hinv1
   · simp only [hinv0,show Nat.beq 0 1=false from rfl] at ha2_0 hb2_0 ha2_1 hb2_1 ha2_2 hb2_2 ha2_3 hb2_3 ha2_4 hb2_4 ha2_5 hb2_5 ⊢
     have hterm:∀ j:Fin 6,
      (_X (_P a ii.val) j.val).inBounds=true →
      (_P (_X b ii.val) j.val).inBounds=true →
      _f F (_at 0 0 sf (_X (_P a ii.val) j.val) (_P (_X b ii.val) j.val) c c.ord gcPair.1 gcPair.2 mult) =
      mult.toReal*_j F [(0,a.toVec+_l ii - _l j),(0,b.toVec+_l j - _l ii),(sff,c.toVec)]:=by
      intro j ha2 hb2
      have hva:(_X (_P a ii.val) j.val).toVec=a.toVec+_l ii - _l j:=by
       rw [_ci j (_cL ha ii j),_ch]
      have hvb:(_P (_X b ii.val) j.val).toVec=b.toVec+_l j - _l ii:=by
       rw [_ch,_ci ii (N6.get_ge_one_of_inBounds hb ii)];ext k;simp;ring
      have hba2:(_X (_P a ii.val) j.val).isBal=true:=N6.isBal_of_toVec_sum ha2 (by
       rw [hva];simp [sum_add_distrib,Finset.sum_sub_distrib,hbal_a,_dP])
      have hbb2:(_P (_X b ii.val) j.val).isBal=true:=N6.isBal_of_toVec_sum hb2 (by
       rw [hvb];simp [sum_add_distrib,Finset.sum_sub_distrib,hbal_b,_dP])
      have hsum2:N6.sum3Zero (_X (_P a ii.val) j.val) (_P (_X b ii.val) j.val) c=true:=
       N6.sum3Zero_of_toVec (by
        rw [hva,hvb];ext k;have:=congrFun hsumV k;simp at this ⊢;linarith)
      have he:=_al F 0 0 sff ha2 hb2 hc hba2 hbb2 hbc hsum2 c.ord gcPair.1 gcPair.2 rfl mult
      simp only [Fin.val_zero,sff] at he
      rw [he,hva,hvb]
     have h0:=hterm 0 ha2_0 hb2_0;have h1:=hterm 1 ha2_1 hb2_1;have h2:=hterm 2 ha2_2 hb2_2
     have h3:=hterm 3 ha2_3 hb2_3;have h4:=hterm 4 ha2_4 hb2_4;have h5:=hterm 5 ha2_5 hb2_5
     simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,
      show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,ii] at h0 h1 h2 h3 h4 h5
     rw [h0,h1,h2,h3,h4,h5]
     have hrel:=_ej F sff ii a.toVec b.toVec c.toVec
     simp only [Fin.sum_univ_six] at hrel
     linear_combination mult.toReal*hrel
   · simp only [hinv1,show Nat.beq 1 1=true from rfl] at ha2_0 hb2_0 ha2_1 hb2_1 ha2_2 hb2_2 ha2_3 hb2_3 ha2_4 hb2_4 ha2_5 hb2_5 ⊢
     have hterm:∀ j:Fin 6,
      (_P (_X a ii.val) j.val).inBounds=true →
      (_X (_P b ii.val) j.val).inBounds=true →
      _f F (_at 0 0 sf (_P (_X a ii.val) j.val) (_X (_P b ii.val) j.val) c c.ord gcPair.1 gcPair.2 mult) =
      mult.toReal*_j F [(0,b.toVec+_l ii - _l j),(0,a.toVec+_l j - _l ii),(sff,c.toVec)]:=by
      intro j ha2 hb2
      have hva:(_P (_X a ii.val) j.val).toVec=a.toVec+_l j - _l ii:=by
       rw [_ch,_ci ii (N6.get_ge_one_of_inBounds ha ii)];ext k;simp;ring
      have hvb:(_X (_P b ii.val) j.val).toVec=b.toVec+_l ii - _l j:=by
       rw [_ci j (_cL hb ii j),_ch]
      have hba2:(_P (_X a ii.val) j.val).isBal=true:=N6.isBal_of_toVec_sum ha2 (by
       rw [hva];simp [sum_add_distrib,Finset.sum_sub_distrib,hbal_a,_dP])
      have hbb2:(_X (_P b ii.val) j.val).isBal=true:=N6.isBal_of_toVec_sum hb2 (by
       rw [hvb];simp [sum_add_distrib,Finset.sum_sub_distrib,hbal_b,_dP])
      have hsum2:N6.sum3Zero (_P (_X a ii.val) j.val) (_X (_P b ii.val) j.val) c=true:=
       N6.sum3Zero_of_toVec (by
        rw [hva,hvb];ext k;have:=congrFun hsumV k;simp at this ⊢;linarith)
      have he:=_al F 0 0 sff ha2 hb2 hc hba2 hbb2 hbc hsum2 c.ord gcPair.1 gcPair.2 rfl mult
      simp only [Fin.val_zero,sff] at he
      rw [he,hva,hvb,_g F (swap _ _ _)]
     have h0:=hterm 0 ha2_0 hb2_0;have h1:=hterm 1 ha2_1 hb2_1;have h2:=hterm 2 ha2_2 hb2_2
     have h3:=hterm 3 ha2_3 hb2_3;have h4:=hterm 4 ha2_4 hb2_4;have h5:=hterm 5 ha2_5 hb2_5
     simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,
      show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,ii] at h0 h1 h2 h3 h4 h5
     rw [h0,h1,h2,h3,h4,h5]
     have hrel:=_ej F sff ii b.toVec a.toVec c.toVec
     rw [add_comm b.toVec a.toVec] at hrel
     simp only [Fin.sum_univ_six] at hrel
     linear_combination mult.toReal*hrel
 · simp [_f,_e]
def _cv (code:Nat) (mult:ZN):Bool × KV:=
 let sid:=Nat.mod code 4;let r1:=Nat.div code 4
 let a:=N6.unpack (Nat.mod r1 16777216)
 let b:=N6.unpack (Nat.div r1 16777216)
 let c:=(a.add b).neg
 match a,b with
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩=>
  let s2:=match Nat.beq sid 0 with | true=>0 | false=>match Nat.beq sid 1 with | true=>1 | false=>2
  let ok:=Nat.ble sid 2&&a.inBounds&&b.inBounds&&c.inBounds&&a.isBal&&b.isBal&&c.isBal&&N6.sum3Zero a b c &&
   Nat.ble 2 a0&&Nat.ble a0 14&&Nat.ble 2 a1&&Nat.ble a1 14&&Nat.ble 2 a2&&Nat.ble a2 14 &&
   Nat.ble 2 a3&&Nat.ble a3 14&&Nat.ble 2 a4&&Nat.ble a4 14&&Nat.ble 2 a5&&Nat.ble a5 14 &&
   Nat.ble 2 b0&&Nat.ble b0 14&&Nat.ble 2 b1&&Nat.ble b1 14&&Nat.ble 2 b2&&Nat.ble b2 14 &&
   Nat.ble 2 b3&&Nat.ble b3 14&&Nat.ble 2 b4&&Nat.ble b4 14&&Nat.ble 2 b5&&Nat.ble b5 14
  let oc:=c.ord
  match Nat.beq oc 1 with
  | true=>(ok,.nil)
  | false=>
   let (gc,csc):=match Nat.beq oc 0 with | true=>(0,0) | false=>_aX oc c
   let em (aa bb:N6):=_at 0 1 s2 aa bb c oc gc csc mult
   let m5 (x0 x1 x2 x3 x4:KV):=_s (_s (_s x0 x1) (_s x2 x3)) x4
   let g0:=m5
    (em ⟨Nat.add a0 1,Nat.sub a1 1,a2,a3,a4,a5⟩ ⟨Nat.sub b0 1,Nat.add b1 1,b2,b3,b4,b5⟩)
    (em ⟨Nat.add a0 1,a1,Nat.sub a2 1,a3,a4,a5⟩ ⟨Nat.sub b0 1,b1,Nat.add b2 1,b3,b4,b5⟩)
    (em ⟨Nat.add a0 1,a1,a2,Nat.sub a3 1,a4,a5⟩ ⟨Nat.sub b0 1,b1,b2,Nat.add b3 1,b4,b5⟩)
    (em ⟨Nat.add a0 1,a1,a2,a3,Nat.sub a4 1,a5⟩ ⟨Nat.sub b0 1,b1,b2,b3,Nat.add b4 1,b5⟩)
    (em ⟨Nat.add a0 1,a1,a2,a3,a4,Nat.sub a5 1⟩ ⟨Nat.sub b0 1,b1,b2,b3,b4,Nat.add b5 1⟩)
   let g1:=m5
    (em ⟨Nat.sub a0 1,Nat.add a1 1,a2,a3,a4,a5⟩ ⟨Nat.add b0 1,Nat.sub b1 1,b2,b3,b4,b5⟩)
    (em ⟨a0,Nat.add a1 1,Nat.sub a2 1,a3,a4,a5⟩ ⟨b0,Nat.sub b1 1,Nat.add b2 1,b3,b4,b5⟩)
    (em ⟨a0,Nat.add a1 1,a2,Nat.sub a3 1,a4,a5⟩ ⟨b0,Nat.sub b1 1,b2,Nat.add b3 1,b4,b5⟩)
    (em ⟨a0,Nat.add a1 1,a2,a3,Nat.sub a4 1,a5⟩ ⟨b0,Nat.sub b1 1,b2,b3,Nat.add b4 1,b5⟩)
    (em ⟨a0,Nat.add a1 1,a2,a3,a4,Nat.sub a5 1⟩ ⟨b0,Nat.sub b1 1,b2,b3,b4,Nat.add b5 1⟩)
   let g2:=m5
    (em ⟨Nat.sub a0 1,a1,Nat.add a2 1,a3,a4,a5⟩ ⟨Nat.add b0 1,b1,Nat.sub b2 1,b3,b4,b5⟩)
    (em ⟨a0,Nat.sub a1 1,Nat.add a2 1,a3,a4,a5⟩ ⟨b0,Nat.add b1 1,Nat.sub b2 1,b3,b4,b5⟩)
    (em ⟨a0,a1,Nat.add a2 1,Nat.sub a3 1,a4,a5⟩ ⟨b0,b1,Nat.sub b2 1,Nat.add b3 1,b4,b5⟩)
    (em ⟨a0,a1,Nat.add a2 1,a3,Nat.sub a4 1,a5⟩ ⟨b0,b1,Nat.sub b2 1,b3,Nat.add b4 1,b5⟩)
    (em ⟨a0,a1,Nat.add a2 1,a3,a4,Nat.sub a5 1⟩ ⟨b0,b1,Nat.sub b2 1,b3,b4,Nat.add b5 1⟩)
   let g3:=m5
    (em ⟨Nat.sub a0 1,a1,a2,Nat.add a3 1,a4,a5⟩ ⟨Nat.add b0 1,b1,b2,Nat.sub b3 1,b4,b5⟩)
    (em ⟨a0,Nat.sub a1 1,a2,Nat.add a3 1,a4,a5⟩ ⟨b0,Nat.add b1 1,b2,Nat.sub b3 1,b4,b5⟩)
    (em ⟨a0,a1,Nat.sub a2 1,Nat.add a3 1,a4,a5⟩ ⟨b0,b1,Nat.add b2 1,Nat.sub b3 1,b4,b5⟩)
    (em ⟨a0,a1,a2,Nat.add a3 1,Nat.sub a4 1,a5⟩ ⟨b0,b1,b2,Nat.sub b3 1,Nat.add b4 1,b5⟩)
    (em ⟨a0,a1,a2,Nat.add a3 1,a4,Nat.sub a5 1⟩ ⟨b0,b1,b2,Nat.sub b3 1,b4,Nat.add b5 1⟩)
   let g4:=m5
    (em ⟨Nat.sub a0 1,a1,a2,a3,Nat.add a4 1,a5⟩ ⟨Nat.add b0 1,b1,b2,b3,Nat.sub b4 1,b5⟩)
    (em ⟨a0,Nat.sub a1 1,a2,a3,Nat.add a4 1,a5⟩ ⟨b0,Nat.add b1 1,b2,b3,Nat.sub b4 1,b5⟩)
    (em ⟨a0,a1,Nat.sub a2 1,a3,Nat.add a4 1,a5⟩ ⟨b0,b1,Nat.add b2 1,b3,Nat.sub b4 1,b5⟩)
    (em ⟨a0,a1,a2,Nat.sub a3 1,Nat.add a4 1,a5⟩ ⟨b0,b1,b2,Nat.add b3 1,Nat.sub b4 1,b5⟩)
    (em ⟨a0,a1,a2,a3,Nat.add a4 1,Nat.sub a5 1⟩ ⟨b0,b1,b2,b3,Nat.sub b4 1,Nat.add b5 1⟩)
   let g5:=m5
    (em ⟨Nat.sub a0 1,a1,a2,a3,a4,Nat.add a5 1⟩ ⟨Nat.add b0 1,b1,b2,b3,b4,Nat.sub b5 1⟩)
    (em ⟨a0,Nat.sub a1 1,a2,a3,a4,Nat.add a5 1⟩ ⟨b0,Nat.add b1 1,b2,b3,b4,Nat.sub b5 1⟩)
    (em ⟨a0,a1,Nat.sub a2 1,a3,a4,Nat.add a5 1⟩ ⟨b0,b1,Nat.add b2 1,b3,b4,Nat.sub b5 1⟩)
    (em ⟨a0,a1,a2,Nat.sub a3 1,a4,Nat.add a5 1⟩ ⟨b0,b1,b2,Nat.add b3 1,b4,Nat.sub b5 1⟩)
    (em ⟨a0,a1,a2,a3,Nat.sub a4 1,Nat.add a5 1⟩ ⟨b0,b1,b2,b3,Nat.add b4 1,Nat.sub b5 1⟩)
   (ok,_s (_s (_s g0 g1) (_s g2 g3)) (_s g4 g5))
lemma _cB {a0 a1 a2 a3 a4 a5:Nat}
 (h0l:2 ≤ a0) (h0u:a0 ≤ 14) (h1l:2 ≤ a1) (h1u:a1 ≤ 14)
 (h2l:2 ≤ a2) (h2u:a2 ≤ 14) (h3l:2 ≤ a3) (h3u:a3 ≤ 14)
 (h4l:2 ≤ a4) (h4u:a4 ≤ 14) (h5l:2 ≤ a5) (h5u:a5 ≤ 14) (i j:Fin 6) :
 (_X (_P ⟨a0,a1,a2,a3,a4,a5⟩ i.val) j.val).inBounds=true ∧
 (_P (_X ⟨a0,a1,a2,a3,a4,a5⟩ i.val) j.val).inBounds=true:=by
 rcases i with ⟨iv,hiv⟩;rcases j with ⟨jv,hjv⟩
 constructor <;> (interval_cases iv <;> interval_cases jv <;>
  simp only [_gi,_gh,_gg,_gf,_ge,_gd,
   _gD,_gC,_gB,_gA,_gz,_gy,
   N6.inBounds,and_eq_true,ble_eq] <;>
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩)
lemma _eQ (F:MUBFamily) (code:Nat) (mult:ZN)
 (hok:(_cv code mult).1=true) :
 _f F (_cv code mult).2=0:=by
 dsimp only [_cv] at hok ⊢
 set sid:=Nat.mod code 4;set r1:=Nat.div code 4
 set a:=N6.unpack (Nat.mod r1 16777216)
 set b:=N6.unpack (Nat.div r1 16777216)
 set c:=(a.add b).neg
 rcases a with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
 let aa:N6:=⟨a0,a1,a2,a3,a4,a5⟩;let bb:N6:=⟨b0,b1,b2,b3,b4,b5⟩
 dsimp only at hok ⊢
 cases hoc1:Nat.beq c.ord 1
 · rw [hoc1] at hok;dsimp only at hok ⊢
   simp only [and_eq_true,ble_eq] at hok
   rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsid,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,
    ha0l⟩,ha0u⟩,ha1l⟩,ha1u⟩,ha2l⟩,ha2u⟩,ha3l⟩,ha3u⟩,ha4l⟩,ha4u⟩,ha5l⟩,ha5u⟩,
    hb0l⟩,hb0u⟩,hb1l⟩,hb1u⟩,hb2l⟩,hb2u⟩,hb3l⟩,hb3u⟩,hb4l⟩,hb4u⟩,hb5l⟩,hb5u⟩
   let s2:=match Nat.beq sid 0 with | true=>0 | false=>match Nat.beq sid 1 with | true=>1 | false=>2
   have hs2_lt:s2 < 6:=by
    dsimp only [s2];cases Nat.beq sid 0 <;> (try cases Nat.beq sid 1) <;> dsimp only <;> omega
   let sidf:Fin 6:=⟨s2,hs2_lt⟩
   have hsumV:=N6.sum3Zero_sound hsum
   have hbal_a:=N6.isBal_sound hba
   have hbal_b:=N6.isBal_sound hbb
   set gcPair:=match Nat.beq c.ord 0 with | true=>(0,0) | false=>_aX c.ord c
   have hterm:∀ i j:Fin 6,
    _f F (_at 0 1 s2 (_X (_P aa i.val) j.val) (_P (_X bb i.val) j.val) c c.ord gcPair.1 gcPair.2 mult) =
    mult.toReal*_j F [(0,aa.toVec+_l i - _l j),(1,bb.toVec+_l j - _l i),(sidf,c.toVec)]:=by
    intro i j
    have ha2:=(_cB ha0l ha0u ha1l ha1u ha2l ha2u ha3l ha3u ha4l ha4u ha5l ha5u i j).1
    have hb2:=(_cB hb0l hb0u hb1l hb1u hb2l hb2u hb3l hb3u hb4l hb4u hb5l hb5u i j).2
    have hva:(_X (_P aa i.val) j.val).toVec=aa.toVec+_l i - _l j:=by
     rw [_ci j (_cL ha i j),_ch]
    have hvb:(_P (_X bb i.val) j.val).toVec=bb.toVec+_l j - _l i:=by
     rw [_ch,_ci i (N6.get_ge_one_of_inBounds hb i)];ext k;simp;ring
    have hba2:(_X (_P aa i.val) j.val).isBal=true:=N6.isBal_of_toVec_sum ha2 (by
     rw [hva];simp [aa,sum_add_distrib,Finset.sum_sub_distrib,hbal_a,_dP])
    have hbb2:(_P (_X bb i.val) j.val).isBal=true:=N6.isBal_of_toVec_sum hb2 (by
     rw [hvb];simp [bb,sum_add_distrib,Finset.sum_sub_distrib,hbal_b,_dP])
    have hsum2:N6.sum3Zero (_X (_P aa i.val) j.val) (_P (_X bb i.val) j.val) c=true:=
     N6.sum3Zero_of_toVec (by
      rw [hva,hvb];ext k;have:=congrFun hsumV k;simp at this ⊢;linarith)
    have he:=_al F 0 1 sidf ha2 hb2 hc hba2 hbb2 hbc hsum2 c.ord gcPair.1 gcPair.2 rfl mult
    simp only [Fin.val_zero,Fin.val_one,sidf] at he
    rw [he,hva,hvb]
   have hcr:∀ (i j:Fin 6) (u v:N6),u=_X (_P aa i.val) j.val → v=_P (_X bb i.val) j.val →
    _f F (_at 0 1 s2 u v c c.ord gcPair.1 gcPair.2 mult) =
    mult.toReal*_j F [(0,aa.toVec+_l i - _l j),(1,bb.toVec+_l j - _l i),(sidf,c.toVec)]:=by
    intro i j u v hu hv;subst hu hv;exact hterm i j
   simp only [_N]
   rw [hcr 0 1 ⟨Nat.add a0 1,Nat.sub a1 1,a2,a3,a4,a5⟩ ⟨Nat.sub b0 1,Nat.add b1 1,b2,b3,b4,b5⟩ rfl rfl,
    hcr 0 2 ⟨Nat.add a0 1,a1,Nat.sub a2 1,a3,a4,a5⟩ ⟨Nat.sub b0 1,b1,Nat.add b2 1,b3,b4,b5⟩ rfl rfl,
    hcr 0 3 ⟨Nat.add a0 1,a1,a2,Nat.sub a3 1,a4,a5⟩ ⟨Nat.sub b0 1,b1,b2,Nat.add b3 1,b4,b5⟩ rfl rfl,
    hcr 0 4 ⟨Nat.add a0 1,a1,a2,a3,Nat.sub a4 1,a5⟩ ⟨Nat.sub b0 1,b1,b2,b3,Nat.add b4 1,b5⟩ rfl rfl,
    hcr 0 5 ⟨Nat.add a0 1,a1,a2,a3,a4,Nat.sub a5 1⟩ ⟨Nat.sub b0 1,b1,b2,b3,b4,Nat.add b5 1⟩ rfl rfl,
    hcr 1 0 ⟨Nat.sub a0 1,Nat.add a1 1,a2,a3,a4,a5⟩ ⟨Nat.add b0 1,Nat.sub b1 1,b2,b3,b4,b5⟩ rfl rfl,
    hcr 1 2 ⟨a0,Nat.add a1 1,Nat.sub a2 1,a3,a4,a5⟩ ⟨b0,Nat.sub b1 1,Nat.add b2 1,b3,b4,b5⟩ rfl rfl,
    hcr 1 3 ⟨a0,Nat.add a1 1,a2,Nat.sub a3 1,a4,a5⟩ ⟨b0,Nat.sub b1 1,b2,Nat.add b3 1,b4,b5⟩ rfl rfl,
    hcr 1 4 ⟨a0,Nat.add a1 1,a2,a3,Nat.sub a4 1,a5⟩ ⟨b0,Nat.sub b1 1,b2,b3,Nat.add b4 1,b5⟩ rfl rfl,
    hcr 1 5 ⟨a0,Nat.add a1 1,a2,a3,a4,Nat.sub a5 1⟩ ⟨b0,Nat.sub b1 1,b2,b3,b4,Nat.add b5 1⟩ rfl rfl,
    hcr 2 0 ⟨Nat.sub a0 1,a1,Nat.add a2 1,a3,a4,a5⟩ ⟨Nat.add b0 1,b1,Nat.sub b2 1,b3,b4,b5⟩ rfl rfl,
    hcr 2 1 ⟨a0,Nat.sub a1 1,Nat.add a2 1,a3,a4,a5⟩ ⟨b0,Nat.add b1 1,Nat.sub b2 1,b3,b4,b5⟩ rfl rfl,
    hcr 2 3 ⟨a0,a1,Nat.add a2 1,Nat.sub a3 1,a4,a5⟩ ⟨b0,b1,Nat.sub b2 1,Nat.add b3 1,b4,b5⟩ rfl rfl,
    hcr 2 4 ⟨a0,a1,Nat.add a2 1,a3,Nat.sub a4 1,a5⟩ ⟨b0,b1,Nat.sub b2 1,b3,Nat.add b4 1,b5⟩ rfl rfl,
    hcr 2 5 ⟨a0,a1,Nat.add a2 1,a3,a4,Nat.sub a5 1⟩ ⟨b0,b1,Nat.sub b2 1,b3,b4,Nat.add b5 1⟩ rfl rfl,
    hcr 3 0 ⟨Nat.sub a0 1,a1,a2,Nat.add a3 1,a4,a5⟩ ⟨Nat.add b0 1,b1,b2,Nat.sub b3 1,b4,b5⟩ rfl rfl,
    hcr 3 1 ⟨a0,Nat.sub a1 1,a2,Nat.add a3 1,a4,a5⟩ ⟨b0,Nat.add b1 1,b2,Nat.sub b3 1,b4,b5⟩ rfl rfl,
    hcr 3 2 ⟨a0,a1,Nat.sub a2 1,Nat.add a3 1,a4,a5⟩ ⟨b0,b1,Nat.add b2 1,Nat.sub b3 1,b4,b5⟩ rfl rfl,
    hcr 3 4 ⟨a0,a1,a2,Nat.add a3 1,Nat.sub a4 1,a5⟩ ⟨b0,b1,b2,Nat.sub b3 1,Nat.add b4 1,b5⟩ rfl rfl,
    hcr 3 5 ⟨a0,a1,a2,Nat.add a3 1,a4,Nat.sub a5 1⟩ ⟨b0,b1,b2,Nat.sub b3 1,b4,Nat.add b5 1⟩ rfl rfl,
    hcr 4 0 ⟨Nat.sub a0 1,a1,a2,a3,Nat.add a4 1,a5⟩ ⟨Nat.add b0 1,b1,b2,b3,Nat.sub b4 1,b5⟩ rfl rfl,
    hcr 4 1 ⟨a0,Nat.sub a1 1,a2,a3,Nat.add a4 1,a5⟩ ⟨b0,Nat.add b1 1,b2,b3,Nat.sub b4 1,b5⟩ rfl rfl,
    hcr 4 2 ⟨a0,a1,Nat.sub a2 1,a3,Nat.add a4 1,a5⟩ ⟨b0,b1,Nat.add b2 1,b3,Nat.sub b4 1,b5⟩ rfl rfl,
    hcr 4 3 ⟨a0,a1,a2,Nat.sub a3 1,Nat.add a4 1,a5⟩ ⟨b0,b1,b2,Nat.add b3 1,Nat.sub b4 1,b5⟩ rfl rfl,
    hcr 4 5 ⟨a0,a1,a2,a3,Nat.add a4 1,Nat.sub a5 1⟩ ⟨b0,b1,b2,b3,Nat.sub b4 1,Nat.add b5 1⟩ rfl rfl,
    hcr 5 0 ⟨Nat.sub a0 1,a1,a2,a3,a4,Nat.add a5 1⟩ ⟨Nat.add b0 1,b1,b2,b3,b4,Nat.sub b5 1⟩ rfl rfl,
    hcr 5 1 ⟨a0,Nat.sub a1 1,a2,a3,a4,Nat.add a5 1⟩ ⟨b0,Nat.add b1 1,b2,b3,b4,Nat.sub b5 1⟩ rfl rfl,
    hcr 5 2 ⟨a0,a1,Nat.sub a2 1,a3,a4,Nat.add a5 1⟩ ⟨b0,b1,Nat.add b2 1,b3,b4,Nat.sub b5 1⟩ rfl rfl,
    hcr 5 3 ⟨a0,a1,a2,Nat.sub a3 1,a4,Nat.add a5 1⟩ ⟨b0,b1,b2,Nat.add b3 1,b4,Nat.sub b5 1⟩ rfl rfl,
    hcr 5 4 ⟨a0,a1,a2,a3,Nat.sub a4 1,Nat.add a5 1⟩ ⟨b0,b1,b2,b3,Nat.add b4 1,Nat.sub b5 1⟩ rfl rfl]
   have hrel:=_fx F sidf aa.toVec bb.toVec c.toVec
   simp only [Fin.sum_univ_six,Fin.reduceEq,ite_true,ite_false,zero_add,add_zero] at hrel
   linear_combination mult.toReal*hrel
 · simp [_f,_e]
def _aO (x:Nat):N6:=
 ⟨Nat.mod x 16,Nat.mod (Nat.div x 16) 16,Nat.mod (Nat.div x 256) 16,Nat.div x 4096,8,8⟩
def _cr (code:Nat) (mult:ZN):Bool × KV:=
 let r0:=_aO (Nat.mod code 65536)
 let r1:=_aO (Nat.mod (Nat.div code 65536) 65536)
 let r2:=_aO (Nat.mod (Nat.div code 4294967296) 65536)
 let r3:=_aO (Nat.mod (Nat.div code 281474976710656) 65536)
 let r4:=_aO (Nat.mod (Nat.div code 18446744073709551616) 65536)
 let r5:=_aO (Nat.mod (Nat.div code 1208925819614629174706176) 65536)
 let r6:=_aO (Nat.div code 79228162514264337593543950336)
 let (ok1,k1):=_u [r1.add r0,r2,r3,r4,r5,r6]
 let (ok2,k2):=_u [r1,r2.add r0,r3,r4,r5,r6]
 let (ok3,k3):=_u [r1,r2,r3.add r0,r4,r5,r6]
 let (ok4,k4):=_u [r1,r2,r3,r4.add r0,r5,r6]
 let (ok5,k5):=_u [r1,r2,r3,r4,r5.add r0,r6]
 let (ok6,k6):=_u [r1,r2,r3,r4,r5,r6.add r0]
 let ok:=r0.isBal&&Nat.beq r0.ord 1 &&
  r1.addSafe r0&&r2.addSafe r0&&r3.addSafe r0&&r4.addSafe r0&&r5.addSafe r0&&r6.addSafe r0 &&
  ok1&&ok2&&ok3&&ok4&&ok5&&ok6
 (ok,_s (_s (_s (_ba k1 mult) (_ba k2 mult)) (_s (_ba k3 mult) (_ba k4 mult)))
  (_s (_ba k5 mult) (_ba k6 mult)))
lemma _eP (F:MUBFamily) (code:Nat) (mult:ZN)
 (hok:(_cr code mult).1=true) :
 _f F (_cr code mult).2=0:=by
 dsimp only [_cr] at hok ⊢
 set r0:=_aO (Nat.mod code 65536)
 set r1:=_aO (Nat.mod (Nat.div code 65536) 65536)
 set r2:=_aO (Nat.mod (Nat.div code 4294967296) 65536)
 set r3:=_aO (Nat.mod (Nat.div code 281474976710656) 65536)
 set r4:=_aO (Nat.mod (Nat.div code 18446744073709551616) 65536)
 set r5:=_aO (Nat.mod (Nat.div code 1208925819614629174706176) 65536)
 set r6:=_aO (Nat.div code 79228162514264337593543950336)
 simp only [and_eq_true,beq_eq] at hok
 rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbal0,hord0⟩,hs1⟩,hs2⟩,hs3⟩,hs4⟩,hs5⟩,hs6⟩,
  hc1⟩,hc2⟩,hc3⟩,hc4⟩,hc5⟩,hc6⟩
 let A:Fin 6 → Fin 6 → ℤ:=fun i j=>(_y [r1,r2,r3,r4,r5,r6] i.val).toVec j
 have hrel:=_fQ F r0.toVec A (N6.isBal_sound hbal0) (by rw [←N6.ord_sound,hord0];rfl)
 simp only [Fin.sum_univ_six] at hrel
 have hm0:_b F [r1.add r0,r2,r3,r4,r5,r6] =
  _x F (fun i j=>if i=0 then A 0 j+r0.toVec j else A i j):=by
  dsimp only [_b];congr 1;ext i j
  fin_cases i <;> simp [A,_y,N6.toVec_add hs1]
 have hm1:_b F [r1,r2.add r0,r3,r4,r5,r6] =
  _x F (fun i j=>if i=1 then A 1 j+r0.toVec j else A i j):=by
  dsimp only [_b];congr 1;ext i j
  fin_cases i <;> simp [A,_y,N6.toVec_add hs2]
 have hm2:_b F [r1,r2,r3.add r0,r4,r5,r6] =
  _x F (fun i j=>if i=2 then A 2 j+r0.toVec j else A i j):=by
  dsimp only [_b];congr 1;ext i j
  fin_cases i <;> simp [A,_y,N6.toVec_add hs3]
 have hm3:_b F [r1,r2,r3,r4.add r0,r5,r6] =
  _x F (fun i j=>if i=3 then A 3 j+r0.toVec j else A i j):=by
  dsimp only [_b];congr 1;ext i j
  fin_cases i <;> simp [A,_y,N6.toVec_add hs4]
 have hm4:_b F [r1,r2,r3,r4,r5.add r0,r6] =
  _x F (fun i j=>if i=4 then A 4 j+r0.toVec j else A i j):=by
  dsimp only [_b];congr 1;ext i j
  fin_cases i <;> simp [A,_y,N6.toVec_add hs5]
 have hm5:_b F [r1,r2,r3,r4,r5,r6.add r0] =
  _x F (fun i j=>if i=5 then A 5 j+r0.toVec j else A i j):=by
  dsimp only [_b];congr 1;ext i j
  fin_cases i <;> simp [A,_y,N6.toVec_add hs6]
 simp only [_N,_cR]
 rw [_p F hc1,_p F hc2,_p F hc3,
  _p F hc4,_p F hc5,_p F hc6,
  hm0,hm1,hm2,hm3,hm4,hm5]
 linear_combination mult.toReal*hrel
def _as (k:Nat) (v:ZN):Bool × KV:=
 match Nat.beq k 0 with
 | true=>(true,_G 0 v)
 | false=>
  let (lbl,a,b,c):=_bU k
  let base:=Nat.beq (Nat.mod k 2) 1&&a.inBounds&&b.inBounds&&c.inBounds &&
   a.isBal&&b.isBal&&c.isBal&&N6.sum3Zero a b c
  match Nat.beq lbl 0 with
  | true=>
   match Nat.beq a.ord 2||Nat.beq b.ord 2 with
   | true=>let (dok,q):=v.divExact 5;(base&&c.isZero&&dok,_au 0 0 0 a b N6.zero q.neg)
   | false=>(true,_G k v)
  | false=>
   match Nat.beq lbl 1 with
   | true=>match Nat.beq c.ord 2 with
    | true=>let (dok,q):=v.divExact 5;(base&&dok,_au 0 0 0 a b c q.neg)
    | false=>(true,_G k v)
   | false=>
    match Nat.beq lbl 2 with
    | true=>match Nat.beq b.ord 2 with
     | true=>let (dok,q):=v.divExact 5;(base&&dok,_au 0 0 0 a b c q.neg)
     | false=>(true,_G k v)
    | false=>
     match Nat.beq lbl 3 with
     | true=>match Nat.beq a.ord 2 with
      | true=>let (dok,q):=v.divExact 5;(base&&dok,_au 0 0 0 a b c q.neg)
      | false=>(true,_G k v)
     | false=>
      match Nat.beq lbl 4 with
      | true=>
       match Nat.beq a.ord 2 with
       | true=>let (dok,q):=v.divExact 4;(base&&dok,_s (_au 1 1 2 a b c q.neg) (_au 2 1 2 a b c q.neg))
       | false=>match Nat.beq b.ord 2 with
        | true=>let (dok,q):=v.divExact 4;(base&&dok,_s (_au 0 0 2 a b c q.neg) (_au 0 2 2 a b c q.neg))
        | false=>match Nat.beq c.ord 2 with
         | true=>let (dok,q):=v.divExact 4;(base&&dok,_s (_au 0 1 0 a b c q.neg) (_au 0 1 1 a b c q.neg))
         | false=>(true,_G k v)
      | false=>(true,_G k v)
set_option maxHeartbeats 800000 in
lemma _ct (F:MUBFamily) (k:Nat) (v:ZN)
 (hok:(_as k v).1=true) :
 _f F (_as k v).2=v.toReal*_n F k:=by
 dsimp only [_as] at hok ⊢
 cases hk0:Nat.beq k 0
 · rw [hk0] at hok;dsimp only at hok ⊢
   have hkne0:k ≠ 0:=fun h=>by rw [beq_eq.mpr h] at hk0;cases hk0
   rcases hunp:_bU k with ⟨lbl,a,b,c⟩
   rw [hunp] at hok;dsimp only at hok ⊢
   have hkey:k % 2=1 → _n F k=_E F lbl a b c:=fun hmod=>by
    dsimp only [_n];rw [if_neg hkne0,if_pos hmod,hunp]
   rcases (Bool.eq_false_or_eq_true (Nat.beq lbl 0)).symm with hl0 | hl0
   · rw [hl0] at hok ⊢;dsimp only at hok ⊢
     rcases (Bool.eq_false_or_eq_true (Nat.beq lbl 1)).symm with hl1 | hl1
     · rw [hl1] at hok ⊢;dsimp only at hok ⊢
       rcases (Bool.eq_false_or_eq_true (Nat.beq lbl 2)).symm with hl2 | hl2
       · rw [hl2] at hok ⊢;dsimp only at hok ⊢
         rcases (Bool.eq_false_or_eq_true (Nat.beq lbl 3)).symm with hl3 | hl3
         · rw [hl3] at hok ⊢;dsimp only at hok ⊢
           rcases (Bool.eq_false_or_eq_true (Nat.beq lbl 4)).symm with hl4 | hl4
           · rw [hl4] at hok ⊢;exact _w F k v
           · rw [hl4] at hok ⊢;dsimp only at hok ⊢
             have hlbl:lbl=4:=beq_eq.mp hl4
             rcases (Bool.eq_false_or_eq_true (Nat.beq a.ord 2)).symm with hoa | hoa
             · rw [hoa] at hok ⊢;dsimp only at hok ⊢
               rcases (Bool.eq_false_or_eq_true (Nat.beq b.ord 2)).symm with hob | hob
               · rw [hob] at hok ⊢;dsimp only at hok ⊢
                 rcases (Bool.eq_false_or_eq_true (Nat.beq c.ord 2)).symm with hoc | hoc
                 · rw [hoc] at hok ⊢;exact _w F k v
                 · rw [hoc] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
                   rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hdiv⟩
                   have hq:=ZN.divExact_sound hdiv
                   rw [_N,
                    show _f F (_au 0 1 0 a b c (v.divExact 4).2.neg)=_ from
                     _H F 0 1 0 ha hb hc hba hbb hbc hsum _,
                    show _f F (_au 0 1 1 a b c (v.divExact 4).2.neg)=_ from
                     _H F 0 1 1 ha hb hc hba hbb hbc hsum _,ZN.toReal_neg]
                   rw [hkey hmod,hlbl,
                    show _E F 4 a b c=_j F [(0,a.toVec),(1,b.toVec),(2,c.toVec)] from rfl]
                   have hred:=_W F 2 c.toVec [(0,a.toVec),(1,b.toVec)] {0,1}
                    (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> simp)
                    (N6.isBal_sound hbc) (by rw [←N6.ord_sound,beq_eq.mp hoc];rfl)
                   have hcard:(6 - ({0,1}:Finset (Fin 6)).card:ℕ)=4:=by decide
                   rw [hcard,Finset.sum_pair (by decide:(0:Fin 6) ≠ 1)] at hred
                   have hp0:([((0:Fin 6),a.toVec),(1,b.toVec),(2,c.toVec)]).Perm [(2,c.toVec),(0,a.toVec),(1,b.toVec)]:=
                    (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
                   have hp1:([((0:Fin 6),a.toVec),(1,b.toVec),(0,c.toVec)]).Perm [(0,c.toVec),(0,a.toVec),(1,b.toVec)]:=
                    (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
                   have hp2:([((0:Fin 6),a.toVec),(1,b.toVec),(1,c.toVec)]).Perm [(1,c.toVec),(0,a.toVec),(1,b.toVec)]:=
                    (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
                   rw [_g F hp0,_g F hp1,_g F hp2]
                   push_cast at hred hq
                   linear_combination -(v.divExact 4).2.toReal*hred+hq*_j F [(2,c.toVec),(0,a.toVec),(1,b.toVec)]
               · rw [hob] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
                 rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hdiv⟩
                 have hq:=ZN.divExact_sound hdiv
                 rw [_N,
                  show _f F (_au 0 0 2 a b c (v.divExact 4).2.neg)=_ from
                   _H F 0 0 2 ha hb hc hba hbb hbc hsum _,
                  show _f F (_au 0 2 2 a b c (v.divExact 4).2.neg)=_ from
                   _H F 0 2 2 ha hb hc hba hbb hbc hsum _,ZN.toReal_neg]
                 rw [hkey hmod,hlbl,
                  show _E F 4 a b c=_j F [(0,a.toVec),(1,b.toVec),(2,c.toVec)] from rfl]
                 have hred:=_W F 1 b.toVec [(0,a.toVec),(2,c.toVec)] {0,2}
                  (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> simp)
                  (N6.isBal_sound hbb) (by rw [←N6.ord_sound,beq_eq.mp hob];rfl)
                 have hcard:(6 - ({0,2}:Finset (Fin 6)).card:ℕ)=4:=by decide
                 rw [hcard,Finset.sum_pair (by decide:(0:Fin 6) ≠ 2)] at hred
                 rw [_g F (swap ((1:Fin 6),b.toVec) (0,a.toVec) [(2,c.toVec)]),
                  _g F (swap ((0:Fin 6),b.toVec) (0,a.toVec) [(2,c.toVec)]),
                  _g F (swap ((2:Fin 6),b.toVec) (0,a.toVec) [(2,c.toVec)])]
                 push_cast at hred hq
                 linear_combination -(v.divExact 4).2.toReal*hred+hq*_j F [(1,b.toVec),(0,a.toVec),(2,c.toVec)]
             · rw [hoa] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
               rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hdiv⟩
               have hq:=ZN.divExact_sound hdiv
               rw [_N,
                show _f F (_au 1 1 2 a b c (v.divExact 4).2.neg)=_ from
                 _H F 1 1 2 ha hb hc hba hbb hbc hsum _,
                show _f F (_au 2 1 2 a b c (v.divExact 4).2.neg)=_ from
                 _H F 2 1 2 ha hb hc hba hbb hbc hsum _,ZN.toReal_neg]
               rw [hkey hmod,hlbl,
                show _E F 4 a b c=_j F [(0,a.toVec),(1,b.toVec),(2,c.toVec)] from rfl]
               have hred:=_W F 0 a.toVec [(1,b.toVec),(2,c.toVec)] {1,2}
                (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> simp)
                (N6.isBal_sound hba) (by rw [←N6.ord_sound,beq_eq.mp hoa];rfl)
               have hcard:(6 - ({1,2}:Finset (Fin 6)).card:ℕ)=4:=by decide
               rw [hcard,Finset.sum_pair (by decide:(1:Fin 6) ≠ 2)] at hred
               push_cast at hred hq
               linear_combination -(v.divExact 4).2.toReal*hred+hq*_j F [(0,a.toVec),(1,b.toVec),(2,c.toVec)]
         · rw [hl3] at hok ⊢;dsimp only at hok ⊢
           have hlbl:lbl=3:=beq_eq.mp hl3
           rcases (Bool.eq_false_or_eq_true (Nat.beq a.ord 2)).symm with hoa | hoa
           · rw [hoa] at hok ⊢;exact _w F k v
           · rw [hoa] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
             rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hdiv⟩
             have hq:=ZN.divExact_sound hdiv
             rw [show _f F (_au 0 0 0 a b c (v.divExact 5).2.neg)=_ from
              _H F 0 0 0 ha hb hc hba hbb hbc hsum _,ZN.toReal_neg]
             rw [hkey hmod,hlbl,
              show _E F 3 a b c=_j F [(0,a.toVec),(1,b.toVec),(1,c.toVec)] from rfl]
             have hred:=_W F 0 a.toVec [(1,b.toVec),(1,c.toVec)] {1}
              (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> simp)
              (N6.isBal_sound hba) (by rw [←N6.ord_sound,beq_eq.mp hoa];rfl)
             have hcard:(6 - ({1}:Finset (Fin 6)).card:ℕ)=5:=by decide
             rw [hcard,Finset.sum_singleton] at hred
             have hsw:_j F [(1,a.toVec),(1,b.toVec),(1,c.toVec)] =
              _j F [(0,a.toVec),(0,b.toVec),(0,c.toVec)]:=by
              have hlp:=_ag F [(1,a.toVec),(1,b.toVec),(1,c.toVec)] (Equiv.swap 0 1)
              simp only [map_cons,map_nil,Equiv.swap_apply_right] at hlp
              exact hlp.symm
             rw [hsw] at hred
             push_cast at hred hq
             linear_combination -(v.divExact 5).2.toReal*hred+hq*_j F [(0,a.toVec),(1,b.toVec),(1,c.toVec)]
       · rw [hl2] at hok ⊢;dsimp only at hok ⊢
         have hlbl:lbl=2:=beq_eq.mp hl2
         rcases (Bool.eq_false_or_eq_true (Nat.beq b.ord 2)).symm with hob | hob
         · rw [hob] at hok ⊢;exact _w F k v
         · rw [hob] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
           rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hdiv⟩
           have hq:=ZN.divExact_sound hdiv
           rw [show _f F (_au 0 0 0 a b c (v.divExact 5).2.neg)=_ from
            _H F 0 0 0 ha hb hc hba hbb hbc hsum _,ZN.toReal_neg]
           rw [hkey hmod,hlbl,
            show _E F 2 a b c=_j F [(0,a.toVec),(1,b.toVec),(0,c.toVec)] from rfl]
           have hred:=_W F 1 b.toVec [(0,a.toVec),(0,c.toVec)] {0}
            (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> simp)
            (N6.isBal_sound hbb) (by rw [←N6.ord_sound,beq_eq.mp hob];rfl)
           have hcard:(6 - ({0}:Finset (Fin 6)).card:ℕ)=5:=by decide
           rw [hcard,Finset.sum_singleton] at hred
           rw [_g F (swap ((1:Fin 6),b.toVec) (0,a.toVec) [(0,c.toVec)]),
            _g F (swap ((0:Fin 6),b.toVec) (0,a.toVec) [(0,c.toVec)])]
           push_cast at hred hq
           linear_combination -(v.divExact 5).2.toReal*hred+hq*_j F [(1,b.toVec),(0,a.toVec),(0,c.toVec)]
     · rw [hl1] at hok ⊢;dsimp only at hok ⊢
       have hlbl:lbl=1:=beq_eq.mp hl1
       rcases (Bool.eq_false_or_eq_true (Nat.beq c.ord 2)).symm with hoc | hoc
       · rw [hoc] at hok ⊢;exact _w F k v
       · rw [hoc] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
         rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hdiv⟩
         have hq:=ZN.divExact_sound hdiv
         rw [show _f F (_au 0 0 0 a b c (v.divExact 5).2.neg)=_ from
          _H F 0 0 0 ha hb hc hba hbb hbc hsum _,ZN.toReal_neg]
         rw [hkey hmod,hlbl,
          show _E F 1 a b c=_j F [(0,a.toVec),(0,b.toVec),(1,c.toVec)] from rfl]
         have hred:=_W F 1 c.toVec [(0,a.toVec),(0,b.toVec)] {0}
          (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> simp)
          (N6.isBal_sound hbc) (by rw [←N6.ord_sound,beq_eq.mp hoc];rfl)
         have hcard:(6 - ({0}:Finset (Fin 6)).card:ℕ)=5:=by decide
         rw [hcard,Finset.sum_singleton] at hred
         have hp1:([((0:Fin 6),a.toVec),(0,b.toVec),(1,c.toVec)]).Perm [(1,c.toVec),(0,a.toVec),(0,b.toVec)]:=
          (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
         have hp2:([((0:Fin 6),a.toVec),(0,b.toVec),(0,c.toVec)]).Perm [(0,c.toVec),(0,a.toVec),(0,b.toVec)]:=
          (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
         rw [_g F hp1,_g F hp2]
         push_cast at hred hq
         linear_combination -(v.divExact 5).2.toReal*hred+hq*_j F [(1,c.toVec),(0,a.toVec),(0,b.toVec)]
   · rw [hl0] at hok ⊢;dsimp only at hok ⊢
     have hlbl:lbl=0:=beq_eq.mp hl0
     rcases (Bool.eq_false_or_eq_true (Nat.beq a.ord 2||Nat.beq b.ord 2)).symm with hor | hor
     · rw [hor] at hok ⊢;exact _w F k v
     · rw [hor] at hok ⊢;simp only [and_eq_true,beq_eq,_aF] at hok ⊢
       rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmod,ha⟩,hb⟩,hc⟩,hba⟩,hbb⟩,hbc⟩,hsum⟩,hc0⟩,hdiv⟩
       have hq:=ZN.divExact_sound hdiv
       have hcv0:=N6.isZero_sound hc0
       have hsum_z:N6.sum3Zero a b N6.zero=true:=N6.sum3Zero_of_toVec (by
        have:=N6.sum3Zero_sound hsum;rw [hcv0,add_zero] at this;rw [N6.toVec_zero,add_zero];exact this)
       rw [show _f F (_au 0 0 0 a b N6.zero (v.divExact 5).2.neg)=_ from
        _H F 0 0 0 ha hb N6.inBounds_zero hba hbb N6.isBal_zero hsum_z _,ZN.toReal_neg]
       rw [hkey hmod,hlbl,
        show _E F 0 a b c=_j F [(0,a.toVec),(1,b.toVec),(0,c.toVec)] from rfl]
       have hdrop1:_j F [(0,a.toVec),(1,b.toVec),(0,c.toVec)]=_j F [(0,a.toVec),(1,b.toVec)]:=by
        rw [hcv0]
        have hp:([((0:Fin 6),a.toVec),(1,b.toVec),((0:Fin 6),(0:Fin 6 → ℤ))]).Perm
         [(0,(0:Fin 6 → ℤ)),(0,a.toVec),(1,b.toVec)]:=
         (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
        rw [_g F hp,_v]
       have hdrop2:_j F [(0,a.toVec),(0,b.toVec),(0,N6.zero.toVec)]=_j F [(0,a.toVec),(0,b.toVec)]:=by
        rw [N6.toVec_zero]
        have hp:([((0:Fin 6),a.toVec),(0,b.toVec),((0:Fin 6),(0:Fin 6 → ℤ))]).Perm
         [(0,(0:Fin 6 → ℤ)),(0,a.toVec),(0,b.toVec)]:=
         (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
        rw [_g F hp,_v]
       rw [hdrop1,hdrop2]
       rw [Bool.or_eq_true,beq_eq,beq_eq] at hor
       rcases hor with hoa | hob
       · have hred:=_W F 0 a.toVec [(1,b.toVec)] {1}
          (by decide) (by intro p hp;simp at hp;rw [hp];simp)
          (N6.isBal_sound hba) (by rw [←N6.ord_sound,hoa];rfl)
         have hcard:(6 - ({1}:Finset (Fin 6)).card:ℕ)=5:=by decide
         rw [hcard,Finset.sum_singleton] at hred
         have hsw:_j F [(1,a.toVec),(1,b.toVec)]=_j F [(0,a.toVec),(0,b.toVec)]:=by
          have hlp:=_ag F [(1,a.toVec),(1,b.toVec)] (Equiv.swap 0 1)
          simp only [map_cons,map_nil,Equiv.swap_apply_right] at hlp
          exact hlp.symm
         rw [hsw] at hred
         push_cast at hred hq
         linear_combination -(v.divExact 5).2.toReal*hred+hq*_j F [(0,a.toVec),(1,b.toVec)]
       · have hred:=_W F 1 b.toVec [(0,a.toVec)] {0}
          (by decide) (by intro p hp;simp at hp;rw [hp];simp)
          (N6.isBal_sound hbb) (by rw [←N6.ord_sound,hob];rfl)
         have hcard:(6 - ({0}:Finset (Fin 6)).card:ℕ)=5:=by decide
         rw [hcard,Finset.sum_singleton] at hred
         rw [_g F (swap ((1:Fin 6),b.toVec) (0,a.toVec) []),
          _g F (swap ((0:Fin 6),b.toVec) (0,a.toVec) [])]
         push_cast at hred hq
         linear_combination -(v.divExact 5).2.toReal*hred+hq*_j F [(1,b.toVec),(0,a.toVec)]
 · rw [beq_eq.mp hk0];exact _w F 0 v
def _bD (k:Nat) (v:ZN):Bool × KV:=
 match Nat.beq k 0 with
 | true=>(true,_G 0 v)
 | false=>
  let (lbl,a,b,c):=_bU k
  match Nat.beq lbl 5 with
  | false=>(true,_G k v)
  | true=>
   let oddOk:=Nat.beq (Nat.mod k 2) 1
   match _q [a,b,c] with
   | []=>(oddOk,_G 0 v)
   | [v0]=>let (ok0,k0):=_u [v0];(oddOk&&ok0,_G k0 v)
   | [v0,v1]=>
    let (dok,q):=v.divExact 6
    let s01:=v0.add v1
    let (ok0,k0):=_u [s01]
    let (ok1,k1):=_u [v0,v1]
    (oddOk&&dok&&v0.addSafe v1&&ok0&&ok1,_s (_ba k0 q) (_ba k1 (ZN.scaleNat 5 q)))
   | [v0,v1,v2]=>
    let (dok,q):=v.divExact 36
    let q5:=ZN.scaleNat 5 q
    let s01:=v0.add v1
    let s012:=s01.add v2
    let s02:=v0.add v2
    let s12:=v1.add v2
    let (ok0,k0):=_u [s012]
    let (ok1,k1):=_u [s01,v2]
    let (ok2,k2):=_u [s02,v1]
    let (ok3,k3):=_u [s12,v0]
    let (ok4,k4):=_u [v0,v1,v2]
    let ok:=oddOk&&dok&&v0.addSafe v1&&s01.addSafe v2&&v0.addSafe v2&&v1.addSafe v2 &&
     ok0&&ok1&&ok2&&ok3&&ok4
    (ok,_s (_s (_s (_ba k0 q) (_ba k1 q5)) (_s (_ba k2 q5) (_ba k3 q5))) (_ba k4 (ZN.scaleNat 20 q)))
   | _=>(oddOk,_G k v)
lemma _dh (F:MUBFamily) (L:List (Fin 6 × (Fin 6 → ℤ))) (n:Nat) :
 _j F (L ++ List.replicate n ((0:Fin 6),(0:Fin 6 → ℤ)))=_j F L:=by
 induction n with
 | zero=>simp
 | succ k ih=>
  rw [List.replicate_succ]
  have hp:(L ++ ((0:Fin 6),(0:Fin 6 → ℤ)) :: List.replicate k ((0:Fin 6),(0:Fin 6 → ℤ))).Perm
   (((0:Fin 6),(0:Fin 6 → ℤ)) :: (L ++ List.replicate k ((0:Fin 6),(0:Fin 6 → ℤ)))):=
   List.perm_middle
  rw [_g F hp,_v,ih]
lemma _ew (F:MUBFamily) (rs:List N6) :
 _j F (rs.map fun u=>((0:Fin 6),u.toVec)) =
  _j F ((_q rs).map fun u=>((0:Fin 6),u.toVec)):=by
 have hp:=(_dG rs).map (fun v:Fin 6 → ℤ=>((0:Fin 6),v))
 simp only [List.map_append,List.map_map,List.map_replicate] at hp
 exact (_g F hp).symm.trans (_dh F _ _)
lemma _bO (F:MUBFamily) (a:N6) :
 _b F [a]=_x F (_cC a.toVec):=by
 dsimp only [_b];congr 1;ext i j
 fin_cases i <;> simp [_y,_cC,N6.toVec_zero]
lemma _bg (F:MUBFamily) (a b:N6) :
 _b F [a,b]=_x F (_bF a.toVec b.toVec):=by
 dsimp only [_b];congr 1;ext i j
 fin_cases i <;> simp [_y,_bF,N6.toVec_zero]
lemma _ey (F:MUBFamily) (a b c:N6) :
 _b F [a,b,c]=_x F (_eS a.toVec b.toVec c.toVec):=by
 dsimp only [_b];congr 1;ext i j
 fin_cases i <;> simp [_y,_eS,N6.toVec_zero]
lemma _eB (F:MUBFamily) (k:Nat) (v:ZN)
 (hok:(_bD k v).1=true) :
 _f F (_bD k v).2=v.toReal*_n F k:=by
 dsimp only [_bD] at hok ⊢
 cases hk0:Nat.beq k 0
 · rw [hk0] at hok;dsimp only at hok ⊢
   have hkne0:k ≠ 0:=fun h=>by rw [beq_eq.mpr h] at hk0;cases hk0
   rcases hunp:_bU k with ⟨lbl,a,b,c⟩
   rw [hunp] at hok;dsimp only at hok ⊢
   rcases (Bool.eq_false_or_eq_true (Nat.beq lbl 5)).symm with hl5 | hl5
   · rw [hl5] at hok ⊢;exact _w F k v
   · rw [hl5] at hok ⊢;dsimp only at hok ⊢
     have hlbl:lbl=5:=beq_eq.mp hl5
     have hkey:k % 2=1 → _n F k=_j F ((_q [a,b,c]).map fun u=>((0:Fin 6),u.toVec)):=fun hmod=>by
      dsimp only [_n];rw [if_neg hkne0,if_pos hmod,hunp,hlbl]
      dsimp only [_E,_fO,_fN,_fM]
      exact _ew F [a,b,c]
     cases hvs:_q [a,b,c] with
     | nil=>
      rw [hvs] at hok
      have hmod:k % 2=1:=by simpa [beq_eq,_aF] using hok
      rw [hkey hmod,hvs];simp [_w,_aV,_dX]
     | cons v0 t0=>
      cases t0 with
      | nil=>
       rw [hvs] at hok;simp only [and_eq_true,beq_eq,_aF] at hok
       rw [hkey hok.1,hvs,_w,_p F hok.2,_bO]
       simp only [map_cons,map_nil,_fl]
      | cons v1 t1=>
       cases t1 with
       | nil=>
        rw [hvs] at hok;simp only [and_eq_true,beq_eq,_aF] at hok
        rcases hok with ⟨⟨⟨⟨hmod,hdiv⟩,hs01⟩,hc1⟩,hc2⟩
        have hq:=ZN.divExact_sound hdiv
        rw [hkey hmod,hvs]
        simp only [map_cons,map_nil,_N,_cR,ZN.toReal_scaleNat]
        rw [_p F hc1,_p F hc2,
         _bO,_bg,N6.toVec_add hs01]
        have hrep:=_fk F v0.toVec v1.toVec
        have hq6:(6:ℝ)*(v.divExact 6).2.toReal=v.toReal:=by simpa using hq
        linear_combination -(v.divExact 6).2.toReal*hrep+hq6*_j F [(0,v0.toVec),(0,v1.toVec)]
       | cons v2 t2=>
        cases t2 with
        | nil=>
         rw [hvs] at hok;simp only [and_eq_true,beq_eq,_aF] at hok
         rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmod,hdiv⟩,hs01⟩,hs012⟩,hs02⟩,hs12⟩,hc1⟩,hc2⟩,hc3⟩,hc4⟩,hc5⟩
         have hq:=ZN.divExact_sound hdiv
         rw [hkey hmod,hvs]
         simp only [map_cons,map_nil,_N,_cR,ZN.toReal_scaleNat]
         rw [_p F hc1,_p F hc2,_p F hc3,
          _p F hc4,_p F hc5,
          _bO,_bg,_bg,
          _bg,_ey,
          N6.toVec_add hs012,N6.toVec_add hs01,N6.toVec_add hs02,N6.toVec_add hs12]
         have hrep:=_fj F v0.toVec v1.toVec v2.toVec
         have hq36:(36:ℝ)*(v.divExact 36).2.toReal=v.toReal:=by simpa using hq
         linear_combination -(v.divExact 36).2.toReal*hrep +
          hq36*_j F [(0,v0.toVec),(0,v1.toVec),(0,v2.toVec)]
        | cons _ _=>
         have hle:=_bb [a,b,c]
         rw [hvs] at hle;simp at hle;omega
 · rw [beq_eq.mp hk0];exact _w F 0 v
def _aN (r:N6):Nat → List N6 → List N6
 | _,[]=>[]
 | 0,x :: xs=>x.add r :: xs
 | n+1,x :: xs=>x :: _aN r n xs
def _by:Nat → List N6 → List N6
 | _,[]=>[]
 | 0,_ :: xs=>xs
 | n+1,x :: xs=>x :: _by n xs
def _db:Nat → List N6 → Option (Nat × N6)
 | _,[]=>none
 | idx,x :: xs=>match Nat.beq x.ord 1 with | true=>some (idx,x) | false=>_db (Nat.add idx 1) xs
def _am (r:N6) (rest:List N6) (q:ZN):Nat → List N6 → Bool × KV
 | _,[]=>(true,.nil)
 | j,x :: xs=>
  let (okc,kc):=_u (_aN r j rest)
  let (okr,ys):=_am r rest q (Nat.add j 1) xs
  (x.addSafe r&&okc&&okr,_s (_ba kc q) ys)
def _bz (rs:List N6) (idx:Nat) (r:N6) (v:ZN):Bool × KV:=
 let nr:=_az rs
 let rest:=_by idx rs
 let (dok,q):=v.divExact (Nat.sub 7 nr)
 let (okg,ys):=_am r rest q.neg 0 rest
 (Nat.ble 1 nr&&Nat.ble nr 6&&r.isBal&&dok&&okg,ys)
def _aR (k:Nat) (v:ZN):Bool × Bool × KV:=
 match Nat.beq k 0||Nat.beq (Nat.mod k 2) 1 with
 | true=>(true,true,_G k v)
 | false=>
  let rows:=_i k
  match _db 0 rows with
  | some (idx,r)=>let (ok,res):=_bz rows idx r v;(ok,false,res)
  | none=>
   let cols:=_ec rows
   match _db 0 cols with
   | some (idx,c)=>let (ok,res):=_bz cols idx c v;(ok,false,res)
   | none=>(true,true,_G k v)
def _ax (okAcc:Bool) (fixedAcc:KV) (chgStk:List KV):KV → Bool × KV × KV
 | .nil=>(okAcc,_fW fixedAcc .nil,_aH .nil chgStk)
 | .cons k p n rest=>
  match _aR k ⟨p,n⟩ with
  | (ok,true,_)=>_ax (okAcc&&ok) (.cons k p n fixedAcc) chgStk rest
  | (ok,false,ys)=>_ax (okAcc&&ok) fixedAcc (_aC ys chgStk) rest
def _ai (xs:KV):Bool × KV × KV:=
 _ax true .nil [] xs
lemma _dL:∀ (base:Nat) (rs:List N6) (idx:Nat) (r:N6),
 _db base rs=some (idx,r) →
 base ≤ idx ∧ (∃ (hlt:idx - base < rs.length),rs[idx - base]'hlt=r) ∧ r.ord=1
 | _,[],_,_,h=>by simp [_db] at h
 | base,x :: xs,idx,r,h=>by
  dsimp only [_db] at h
  cases hx:Nat.beq x.ord 1
  · rw [hx] at h;simp only [_C] at h
    rcases _dL (base+1) xs idx r h with ⟨h1,⟨h2,hget⟩,hord⟩
    have hlt':idx - base < (x :: xs).length:=by simp only [length_cons];omega
    refine ⟨by omega,⟨hlt',?_⟩,hord⟩
    have hsub:idx - base=(idx - (base+1))+1:=by omega
    simp only [hsub,List.getElem_cons_succ]
    exact hget
  · rw [hx] at h;simp only [Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    refine ⟨le_refl _,⟨by simp,by simp⟩,beq_eq.mp hx⟩
lemma _dg {rs:List N6} {idx:Nat} (hi:idx < rs.length) :
 (_by idx rs).length=rs.length - 1:=by
 induction rs generalizing idx with
 | nil=>simp at hi
 | cons x xs ih=>
  cases idx with
  | zero=>simp [_by]
  | succ k=>
   simp only [_by,length_cons]
   have:=ih (by simp at hi;omega)
   simp at hi;omega
lemma _dQ {rs:List N6} {idx j:Nat} (hi:idx < rs.length)
 (hj:j < (_by idx rs).length) :
 (_by idx rs)[j]'hj=if j < idx then rs[j]'(by rw [_dg hi] at hj;omega)
  else rs[j+1]'(by rw [_dg hi] at hj;omega):=by
 induction rs generalizing idx j with
 | nil=>simp at hi
 | cons x xs ih=>
  cases idx with
  | zero=>simp [_by]
  | succ k=>
   cases j with
   | zero=>simp [_by]
   | succ m=>
    simp only [_by,List.getElem_cons_succ]
    rw [ih (by simp at hi;omega) (by simp [_by] at hj;exact hj)]
    split_ifs <;> first | rfl | omega
lemma _dk (r:N6) (j:Nat) (xs:List N6) :
 (_aN r j xs).length=xs.length:=by
 induction xs generalizing j with
 | nil=>simp [_aN]
 | cons x rest ih=>
  cases j with
  | zero=>simp [_aN]
  | succ k=>simp [_aN,ih]
lemma _fE (r:N6) (j i:Nat) (xs:List N6) (hi:i < xs.length) :
 (_aN r j xs)[i]'(by rw [_dk];exact hi) =
  if i=j then (xs[i]'hi).add r else xs[i]'hi:=by
 induction xs generalizing j i with
 | nil=>simp at hi
 | cons x rest ih=>
  cases j with
  | zero=>
   cases i with
   | zero=>simp [_aN]
   | succ m=>simp [_aN]
  | succ k=>
   cases i with
   | zero=>simp [_aN]
   | succ m=>
    simp only [_aN,List.getElem_cons_succ]
    rw [ih k m (by simp at hi;omega)]
    split_ifs <;> first | rfl | omega
lemma _cD (F:MUBFamily) (rs:List N6) (idx:Nat) (r:N6) (v:ZN)
 (hi:idx < rs.length) (hget:rs[idx]'hi=r) (hord:r.ord=1)
 (hok:(_bz rs idx r v).1=true) :
 _f F (_bz rs idx r v).2=v.toReal*_b F rs:=by
 dsimp only [_bz] at hok ⊢
 simp only [and_eq_true,ble_eq,_bk,_bd] at hok
 rcases hok with ⟨⟨⟨⟨hnr1,hnr6⟩,hbal⟩,hdiv⟩,hgoOk⟩
 have hq:=ZN.divExact_sound hdiv
 set q:=(v.divExact (7 - rs.length)).2
 set rest:=_by idx rs
 have hrest_len:rest.length=rs.length - 1:=_dg hi
 have hgo_spec:∀ (start:Nat) (sub:List N6),
  sub=rest.drop start →
  (_am r rest q.neg start sub).1=true →
  (∀ m,start ≤ m → (hm:m < rest.length) →
   (rest[m]'hm).addSafe r=true ∧ (_u (_aN r m rest)).1=true) ∧
  _f F (_am r rest q.neg start sub).2 =
   ∑m∈(range rest.length).filter (fun m=>start ≤ m),
    (-q.toReal)*_b F (_aN r m rest):=by
  intro start sub hsub hok_go
  induction sub generalizing start with
  | nil=>
   have hge:rest.length ≤ start:=by
    have:=congrArg List.length hsub;simp at this;omega
   refine ⟨fun m hm1 hm2=>by omega,?_⟩
   simp only [_am,_f,_e]
   symm;refine sum_eq_zero fun m hm=>?_
   simp only [Finset.mem_filter,Finset.mem_range] at hm;omega
  | cons x xs ih=>
   have hlt:start < rest.length:=by
    have:=congrArg List.length hsub;simp at this;omega
   have hx:rest[start]'hlt=x:=by
    have:=congrArg (fun l=>l[0]?) hsub
    simp [List.getElem?_drop,hlt] at this;exact this.symm
   have hxs:xs=rest.drop (start+1):=by
    have:=congrArg List.tail hsub
    simpa [List.tail_drop] using this
   dsimp only [_am] at hok_go ⊢
   simp only [and_eq_true,_C] at hok_go
   rcases hok_go with ⟨⟨hsafe,hcok⟩,hrest_ok⟩
   rcases ih (start+1) hxs hrest_ok with ⟨ih_all,ih_sum⟩
   refine ⟨?_,?_⟩
   · intro m hm1 hm2
     by_cases hms:m=start
     · subst hms;rw [hx];exact ⟨hsafe,hcok⟩
     · exact ih_all m (by omega) hm2
   · simp only [_N,_cR,ZN.toReal_neg,_C]
     rw [_p F hcok,ih_sum]
     have hfilt:(range rest.length).filter (fun m=>start ≤ m) =
      insert start ((range rest.length).filter (fun m=>start+1 ≤ m)):=by
      ext m;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert];omega
     rw [hfilt,sum_insert (by simp)]
 rcases hgo_spec 0 rest (by simp) hgoOk with ⟨hall,hsum⟩
 have hsum_all:_f F (_am r rest q.neg 0 rest).2 =
  (-q.toReal)*∑m∈range rest.length,_b F (_aN r m rest):=by
  rw [hsum]
  have hf:(range rest.length).filter (fun m=>0 ≤ m)=range rest.length:=by
   ext m;simp
  rw [hf,mul_sum]
 simp only [_bk,_bd]
 change _f F (_am r rest q.neg 0 rest).2=v.toReal*_b F rs
 rw [hsum_all]
 let A:Fin 6 → Fin 6 → ℤ:=fun i j=>(_y rs i.val).toVec j
 let S:Finset (Fin 6):=Finset.univ.filter (fun i:Fin 6=>i.val < rs.length)
 let i0:Fin 6:=⟨idx,by omega⟩
 have hi0S:i0∈S:=by simp [S,i0,hi]
 have hScard:S.card=rs.length:=by
  have:S=(range rs.length).attach.map
   ⟨fun x=>⟨x.1,by have:=Finset.mem_range.mp x.2;omega⟩,
    fun a b h=>Subtype.ext (congrArg Fin.val h)⟩:=by
   ext x;simp only [S,Finset.mem_filter,mem_univ,true_and,Finset.mem_map,
    Finset.mem_attach,true_and]
   constructor
   · intro hx;exact ⟨⟨x.val,Finset.mem_range.mpr hx⟩,Fin.ext rfl⟩
   · rintro ⟨⟨v,hv⟩,rfl⟩;exact Finset.mem_range.mp hv
  rw [this,Finset.card_map,Finset.card_attach,Finset.card_range]
 have hzero:∀ i ∉ S,∀ j,A i j=0:=by
  intro i hiS j
  simp only [S,Finset.mem_filter,mem_univ,true_and,not_lt] at hiS
  dsimp only [A];rw [_aA,List.getD_eq_default _ _ hiS,N6.toVec_zero];rfl
 have hAi0:A i0=r.toVec:=by
  ext j;dsimp only [A,i0];rw [_aA,getD_eq_getElem _ _ hi,hget]
 have hrel:=_fu F A S i0 hi0S hzero
  (by rw [hAi0];exact N6.isBal_sound hbal)
  (by rw [hAi0,←N6.ord_sound,hord];rfl)
 rw [hScard] at hrel
 have hbij:∑m∈range rest.length,_b F (_aN r m rest) =
  ∑k∈S.erase i0,_x F (fun i j=>
   if i=i0 then 0 else if i=k then A k j+A i0 j else A i j):=by
  refine Finset.sum_bij (fun m hm=>
   (⟨if m < idx then m else m+1,by have:=Finset.mem_range.mp hm;split_ifs <;> omega⟩:Fin 6)) ?_ ?_ ?_ ?_
  · intro m hm
    have hm':=Finset.mem_range.mp hm
    have hi0v:i0.val=idx:=rfl
    simp only [Finset.mem_erase,S,Finset.mem_filter,mem_univ,true_and,ne_eq,Fin.ext_iff,Fin.val_mk,hi0v]
    split_ifs <;> constructor <;> omega
  · intro m1 hm1 m2 hm2 heq
    have h1:=Finset.mem_range.mp hm1;have h2:=Finset.mem_range.mp hm2
    have hv:=congrArg Fin.val heq;dsimp only at hv
    split_ifs at hv <;> omega
  · intro k hk
    have hi0v:i0.val=idx:=rfl
    simp only [Finset.mem_erase,S,Finset.mem_filter,mem_univ,true_and,ne_eq,Fin.ext_iff,hi0v] at hk
    rcases hk with ⟨hkne,hklt⟩
    refine ⟨if k.val < idx then k.val else k.val - 1,
     Finset.mem_range.mpr (by split_ifs <;> omega),?_⟩
    ext;dsimp only;split_ifs <;> omega
  · intro m hm
    have hm':=Finset.mem_range.mp hm
    have hsafe:=(hall m (Nat.zero_le m) hm').1
    let kv:Fin 6:=⟨if m < idx then m else m+1,by split_ifs <;> omega⟩
    let f:Fin 6 → Fin 6 → ℤ:=fun i j=>if i=i0 then 0 else if i=kv then A kv j+A i0 j else A i j
    let shift (i:Fin 6):Fin 6:=
     if h1:i.val < idx then i
     else if h2:i.val < rest.length then ⟨i.val+1,by omega⟩
     else if h3:i.val=rest.length then i0
     else i
    have hshift_val:∀ i:Fin 6,(shift i).val =
     if i.val < idx then i.val
     else if i.val < rest.length then i.val+1
     else if i.val=rest.length then idx
     else i.val:=fun i=>by
     dsimp only [shift,i0];split_ifs <;> rfl
    have hshift_inj:Function.Injective shift:=by
     intro a b hab
     have hv:=congrArg Fin.val hab
     rw [hshift_val a,hshift_val b] at hv
     ext;split_ifs at hv <;> omega
    let σ:P6:=Equiv.ofBijective shift ((Finite.injective_iff_bijective).mp hshift_inj)
    have hrow_eq:∀ i:Fin 6,(_y (_aN r m rest) i.val).toVec=f (σ i):=by
     intro i
     have hσv:(σ i).val=if i.val < idx then i.val
      else if i.val < rest.length then i.val+1
      else if i.val=rest.length then idx
      else i.val:=hshift_val i
     dsimp only [f]
     by_cases hlt_rest:i.val < rest.length
     · rw [_aA,getD_eq_getElem _ _ (by rw [_dk];exact hlt_rest),
        _fE r m i.val rest hlt_rest]
       by_cases him:i.val=m
       · subst him
         rw [if_pos rfl,N6.toVec_add hsafe]
         have hrest_m:(rest[i.val]'hlt_rest).toVec=A kv:=by
          rw [_dQ hi hlt_rest]
          ext j;dsimp only [A,kv];rw [_aA]
          split_ifs with h1 <;> rw [getD_eq_getElem _ _ (by omega)]
         rw [hrest_m,←hAi0]
         have hσi:σ i=kv:=by
          ext;rw [hσv];dsimp only [kv];split_ifs <;> omega
         have hkv_ne:kv ≠ i0:=by
          intro h;have:=congrArg Fin.val h;dsimp only [kv,i0] at this;split_ifs at this <;> omega
         rw [hσi];ext j;simp only [if_neg hkv_ne,if_pos rfl];rfl
       · rw [if_neg him,_dQ hi hlt_rest]
         have hne_i0:σ i ≠ i0:=by
          intro h;have:=congrArg Fin.val h;rw [hσv] at this;dsimp only [i0] at this;split_ifs at this <;> omega
         have hne_kv:σ i ≠ kv:=by
          intro h;have:=congrArg Fin.val h;rw [hσv] at this;dsimp only [kv] at this;split_ifs at this <;> omega
         ext j;simp only [if_neg hne_i0,if_neg hne_kv]
         dsimp only [A];rw [_aA,hσv]
         split_ifs <;> first | rw [getD_eq_getElem _ _ (by omega)] | omega
     · rw [_aA,List.getD_eq_default _ _ (by rw [_dk];omega),N6.toVec_zero]
       by_cases heq_rest:i.val=rest.length
       · have hσi:σ i=i0:=by
          ext;rw [hσv];dsimp only [i0];split_ifs <;> omega
         rw [hσi];ext j;simp only [if_pos rfl];rfl
       · have hgt:rs.length ≤ i.val:=by omega
         have hσi:σ i=i:=by
          ext;rw [hσv];split_ifs <;> omega
         have hi_ne0:i ≠ i0:=by intro h;have:=congrArg Fin.val h;dsimp only [i0] at this;omega
         have hi_nekv:i ≠ kv:=by intro h;have:=congrArg Fin.val h;dsimp only [kv] at this;split_ifs at this <;> omega
         rw [hσi];ext j;simp only [if_neg hi_ne0,if_neg hi_nekv]
         exact (hzero i (by simp [S];omega) j).symm
    dsimp only [_b]
    have hfun:(fun (i j:Fin 6)=>(_y (_aN r m rest) i.val).toVec j) =
     (fun (i j:Fin 6)=>f (σ i) j):=by
     ext i j;exact congrFun (hrow_eq i) j
    rw [hfun]
    exact _cG F f σ
 rw [hbij]
 have hq':((7 - rs.length:ℕ):ℝ)*q.toReal=v.toReal:=hq
 dsimp only [_b] at *
 linear_combination -q.toReal*hrel+hq'*_x F A
lemma _cT (k:Nat) (r:N6) (hr:r∈_i k) :
 r.a4=8 ∧ r.a5=8:=by
 have hdec:∀ (x:Nat) (rest:List N6),
  (∀ u∈rest,u.a4=8 ∧ u.a5=8) →
  ∀ u∈(match Nat.beq x 0 with
   | true=>rest
   | false=>N6.mk (Nat.mod x 16) (Nat.mod (Nat.div x 16) 16) (Nat.mod (Nat.div x 256) 16) (Nat.div x 4096) 8 8 :: rest),
   u.a4=8 ∧ u.a5=8:=by
  intro x rest hrest u hu
  cases hxb:Nat.beq x 0
  · rw [hxb] at hu;simp only [mem_cons] at hu
    rcases hu with rfl | hu';exact ⟨rfl,rfl⟩;exact hrest u hu'
  · rw [hxb] at hu;exact hrest u hu
 dsimp only [_i] at hr
 exact hdec _ _ (hdec _ _ (hdec _ _ (hdec _ _ (hdec _ _ (hdec _ _ (fun _ h=>by cases h)))))) r hr
lemma _dO (k:Nat):(_i k).length ≤ 6:=by
 let d (x:Nat) (rest:List N6):List N6:=match Nat.beq x 0 with
  | true=>rest
  | false=>N6.mk (Nat.mod x 16) (Nat.mod (Nat.div x 16) 16) (Nat.mod (Nat.div x 256) 16) (Nat.div x 4096) 8 8 :: rest
 have hdec:∀ (x:Nat) (rest:List N6),(d x rest).length ≤ rest.length+1:=fun x rest=>by
  dsimp only [d];cases Nat.beq x 0 <;> simp
 let b0:=Nat.div k 2
 let r0:=Nat.mod b0 65536
 let r1:=Nat.mod (Nat.div b0 65536) 65536
 let r2:=Nat.mod (Nat.div b0 4294967296) 65536
 let r3:=Nat.mod (Nat.div b0 281474976710656) 65536
 let r4:=Nat.mod (Nat.div b0 18446744073709551616) 65536
 let r5:=Nat.div b0 1208925819614629174706176
 change (d r0 (d r1 (d r2 (d r3 (d r4 (d r5 [])))))).length ≤ 6
 have h5:=hdec r5 []
 have h4:=hdec r4 (d r5 [])
 have h3:=hdec r3 (d r4 (d r5 []))
 have h2:=hdec r2 (d r3 (d r4 (d r5 [])))
 have h1:=hdec r1 (d r2 (d r3 (d r4 (d r5 []))))
 have h0:=hdec r0 (d r1 (d r2 (d r3 (d r4 (d r5 [])))))
 simp only [List.length_nil] at h5
 omega
lemma _bY {rs:List N6} (j:Nat)
 (h8:∀ r∈rs,r.get j=8):(_m rs j).isZero=true:=by
 have hrow:∀ k:Nat,(_y rs k).get j=8:=by
  intro k;rw [_aA]
  by_cases hlt:k < rs.length
  · rw [getD_eq_getElem _ _ hlt];exact h8 _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    dsimp only [N6.zero,N6.get];cases Nat.ble j 2 <;> cases Nat.beq j 0 <;>
     cases Nat.beq j 1 <;> cases Nat.beq j 3 <;> cases Nat.beq j 4 <;> rfl
 simp only [_m,N6.isZero,hrow,beq_eq];rfl
lemma _ef (F:MUBFamily) (k:Nat) (v:ZN)
 (hok:(_aR k v).1=true) :
 ((_aR k v).2.1=true → True) ∧
 ((_aR k v).2.1=false → _f F (_aR k v).2.2=v.toReal*_n F k):=by
 refine ⟨fun _=>trivial,fun hchg=>?_⟩
 dsimp only [_aR] at hok hchg ⊢
 cases hskip:(Nat.beq k 0||Nat.beq (Nat.mod k 2) 1)
 · rw [hskip] at hok hchg;dsimp only at hok hchg ⊢
   have hskip0:=hskip
   rw [Bool.or_eq_false_iff] at hskip
   have hkne0:k ≠ 0:=fun h=>by rw [beq_eq.mpr h] at hskip;cases hskip.1
   have hmod2:k % 2 ≠ 1:=fun h=>by
    have:Nat.beq (Nat.mod k 2) 1=true:=beq_eq.mpr h
    rw [this] at hskip;cases hskip.2
   have hkey:_n F k=_b F (_i k):=by
    dsimp only [_n];rw [if_neg hkne0,if_neg hmod2]
   rw [hkey]
   cases hfr:_db 0 (_i k) with
   | some p=>
    rcases p with ⟨idx,r⟩
    rw [hfr] at hok hchg;dsimp only at hok ⊢
    rcases _dL 0 (_i k) idx r hfr with ⟨_,⟨hlt,hget⟩,hord⟩
    simp only [Nat.sub_zero] at hlt hget
    exact _cD F (_i k) idx r v hlt hget hord hok
   | none=>
    rw [hfr] at hok hchg;dsimp only at hok hchg ⊢
    let cols:=_ec (_i k)
    cases hfc:_db 0 cols with
    | none=>rw [hfc] at hchg;cases hchg
    | some p=>
     rcases p with ⟨idx,c⟩
     rw [hfc] at hok hchg;dsimp only at hok ⊢
     rcases _dL 0 cols idx c hfc with ⟨_,⟨hlt,hget⟩,hord⟩
     simp only [Nat.sub_zero] at hlt hget
     have hcols_eq:_b F cols=_b F (_i k):=by
      have hcols4:cols=_q [_m (_i k) 0,_m (_i k) 1,
       _m (_i k) 2,_m (_i k) 3]:=
       _fH (_i k) (_dO k)
      have hz4:(_m (_i k) 4).isZero=true:=
       _bY 4 (fun r hr=>(_cT k r hr).1)
      have hz5:(_m (_i k) 5).isZero=true:=
       _bY 5 (fun r hr=>(_cT k r hr).2)
      have hf6:_q [_m (_i k) 0,_m (_i k) 1,
       _m (_i k) 2,_m (_i k) 3,
       _m (_i k) 4,_m (_i k) 5]=cols:=by
       have heq:[_m (_i k) 0,_m (_i k) 1,
        _m (_i k) 2,_m (_i k) 3,
        _m (_i k) 4,_m (_i k) 5] =
        [_m (_i k) 0,_m (_i k) 1,
         _m (_i k) 2,_m (_i k) 3] ++
        [_m (_i k) 4,_m (_i k) 5]:=rfl
       rw [heq,_ek]
       have htail:_q [_m (_i k) 4,_m (_i k) 5]=[]:=by
        simp [_q,hz4,hz5]
       rw [htail,List.append_nil,hcols4]
      rw [←hf6,_aj F (by simp),_bp]
     rw [←hcols_eq]
     exact _cD F cols idx c v hlt hget hord hok
 · rw [hskip] at hchg;cases hchg
lemma _br (F:MUBFamily) :
 ∀ (xs:KV) (okAcc:Bool) (fixedAcc:KV) (chgStk:List KV),
  (_ax okAcc fixedAcc chgStk xs).1=true →
  okAcc=true ∧
  _f F (_ax okAcc fixedAcc chgStk xs).2.1 +
  _f F (_ax okAcc fixedAcc chgStk xs).2.2 =
   _f F fixedAcc+(chgStk.map (_f F)).sum+_f F xs
 | .nil,okAcc,fixedAcc,chgStk,hok=>by
  dsimp only [_ax] at hok ⊢
  refine ⟨hok,?_⟩
  rw [_gl,_bQ];simp [_f,_e]
 | .cons k p n rest,okAcc,fixedAcc,chgStk,hok=>by
  dsimp only [_ax] at hok ⊢
  rcases h1:_aR k ⟨p,n⟩ with ⟨ok1,isFix,ys⟩
  rw [h1] at hok
  cases isFix
  · rcases _br F rest (okAcc&&ok1) fixedAcc (_aC ys chgStk) hok with ⟨hok',heq⟩
    rw [and_eq_true] at hok'
    refine ⟨hok'.1,?_⟩
    rw [heq,show ((_aC ys chgStk).map (_f F)).sum=_f F ys+(chgStk.map (_f F)).sum from
     _M (_n F) _ _,_bR]
    have hy:_f F ys=(ZN.mk p n).toReal*_n F k:=by
     have:=(_ef F k ⟨p,n⟩ (by rw [h1];exact hok'.2)).2 (by rw [h1])
     simpa [h1] using this
    rw [hy];ring
  · rcases _br F rest (okAcc&&ok1) (.cons k p n fixedAcc) chgStk hok with ⟨hok',heq⟩
    rw [and_eq_true] at hok'
    refine ⟨hok'.1,?_⟩
    rw [heq,_bR,_bR];ring
lemma _ae (F:MUBFamily) (xs:KV)
 (hok:(_ai xs).1=true) :
 _f F (_ai xs).2.1+_f F (_ai xs).2.2=_f F xs:=by
 have:=(_br F xs true .nil [] hok).2
 simpa [_ai,_f,_e] using this
def _bs:KV → KV × KV
 | .nil=>(.nil,.nil)
 | .cons k p n rest=>
  let (m,pr):=_bs rest
  match Nat.beq k 0||Nat.beq (Nat.mod k 2) 0 with
  | true=>(m,.cons k p n pr)
  | false=>(.cons k p n m,pr)
lemma _eN (F:MUBFamily) (xs:KV) :
 _f F (_bs xs).1+_f F (_bs xs).2=_f F xs:=by
 induction xs with
 | nil=>simp [_bs,_f,_e]
 | cons k p n rest ih=>
  dsimp only [_bs]
  cases Nat.beq k 0||Nat.beq (Nat.mod k 2) 0 <;>
   simp only [_bR] <;> linarith
def _bT:KV → ZN → Nat → Bool
 | .nil,c0,l1=>Nat.ble (Nat.add c0.p l1) (Nat.sub c0.n 1)&&Nat.ble 1 c0.n
 | .cons k p n rest,c0,l1=>
  match Nat.beq k 0 with
  | true=>_bT rest (ZN.add c0 ⟨p,n⟩) l1
  | false=>
   let ab:=match Nat.ble p n with | true=>Nat.sub n p | false=>Nat.sub p n
   _bT rest c0 (Nat.add l1 ab)
def _gG (xs:KV):Bool:=_bT xs ZN.zero 0
lemma _ao (F:MUBFamily) :
 ∀ (xs:KV) (c0:ZN) (l1:Nat),
  _bT xs c0 l1=true →
  c0.toReal+_f F xs+(l1:ℝ) < 0
 | .nil,c0,l1,h=>by
  dsimp only [_bT] at h
  simp only [and_eq_true,ble_eq,_C,_bd] at h
  have hlt:c0.p+l1 < c0.n:=by omega
  have hltR:((c0.p+l1:Nat):ℝ) < (c0.n:ℝ):=Nat.cast_lt.mpr hlt
  simp only [Nat.cast_add,_f,_e,ZN.toReal] at hltR ⊢
  linarith
 | .cons k p n rest,c0,l1,h=>by
  dsimp only [_bT] at h
  cases hk0:Nat.beq k 0
  · rw [hk0] at h;dsimp only at h
    set ab:=match Nat.ble p n with | true=>Nat.sub n p | false=>Nat.sub p n
    have hab:ab=(ZN.mk p n).abs:=rfl
    have ih:=_ao F rest c0 (Nat.add l1 ab) h
    have hbound:(ZN.mk p n).toReal*_n F k ≤ (ab:ℝ):=by
     rw [hab]
     calc (ZN.mk p n).toReal*_n F k ≤ |(ZN.mk p n).toReal*_n F k|:=le_abs_self _
       _ = |(ZN.mk p n).toReal| * |_n F k|:=abs_mul _ _
       _ ≤ |(ZN.mk p n).toReal| * 1:=mul_le_mul_of_nonneg_left (_dC F k) (abs_nonneg _)
       _ = ((ZN.mk p n).abs:ℝ):=by rw [mul_one,ZN.abs_toReal]
    simp only [_bR,_C,Nat.cast_add] at ih ⊢
    linarith
  · rw [hk0] at h;dsimp only at h
    have ih:=_ao F rest (ZN.add c0 ⟨p,n⟩) l1 h
    rw [ZN.toReal_add] at ih
    simp only [_bR,beq_eq.mp hk0,_aV,mul_one]
    linarith
lemma evalKV_lt_zero_of_checkNeg (F:MUBFamily) (xs:KV)
 (h:_gG xs=true):_f F xs < 0:=by
 have:=_ao F xs ZN.zero 0 h
 simpa [ZN.toReal_zero] using this
def _ex (g:N6):N6:=
 let find (k:Nat):Nat:=
  match Nat.beq g.a0 k with
  | true=>0
  | false=>
   match Nat.beq g.a1 k with
   | true=>1
   | false=>
    match Nat.beq g.a2 k with
    | true=>2
    | false=>
     match Nat.beq g.a3 k with
     | true=>3
     | false=>
      match Nat.beq g.a4 k with
      | true=>4
      | false=>5
 ⟨find 0,find 1,find 2,find 3,find 4,find 5⟩
def _dv (g1 g2:N6):N6:=g2.perm g1
def _bu:KV → List (N6 × ZN)
 | .nil=>[]
 | .cons k p n tl=>(N6.unpack k,⟨p,n⟩) :: _bu tl
def _aS (B:List (N6 × ZN)) (stk:List KV):List (N6 × ZN) → KV
 | []=>_aH .nil stk
 | (g1,c1) :: rest=>
  let rec inner (s:List KV):List (N6 × ZN) → KV
   | []=>_aH .nil s
   | (g2,c2) :: bs=>inner (_aC (_ba (_dv g1 g2).pack (ZN.mul c1 c2)) s) bs
  _aS B (_aC (inner [] B) stk) rest
def _cY (A B:List (N6 × ZN)):List (N6 × ZN):=
 _bu (_aS B [] A)
def _bC (A:List (N6 × ZN)):List (N6 × ZN):=
 _be (fun (g,c)=>(_ex g,c)) A
def _bh (k:Nat) (A:List (N6 × ZN)):List (N6 × ZN):=
 _be (fun (g,c)=>(g,ZN.scaleNat k c)) A
def _bV (stk:List KV):List (N6 × ZN) → KV
 | []=>_aH .nil stk
 | (g,c) :: rest=>_bV (_aC (_ba g.pack c) stk) rest
def _fS:KV → KV → Bool
 | .nil,.nil=>true
 | .cons k1 p1 n1 xs,.cons k2 p2 n2 ys=>
  Nat.beq k1 k2&&Nat.beq p1 p2&&Nat.beq n1 n2&&_fS xs ys
 | _,_=>false
def _gm (A B:List (N6 × ZN)):Bool:=
 _fS (_bV [] A) (_bV [] B)
def _es:List Nat → List Nat
 | []=>[]
 | x :: xs=>_gb x (_es xs)
def _cg:List Nat → Bool
 | []=>true
 | [_]=>true
 | x :: y :: rest=>Nat.ble (Nat.add x 1) y&&_cg (y :: rest)
def _eY (R:List (N6 × ZN)):Bool:=
 Nat.beq (_az R) 120 &&
 _cA (fun (g,z)=>g.isPerm6&&Nat.beq g.a0 0&&Nat.beq z.p 1&&Nat.beq z.n 0) R &&
 _cg (_es (_be (fun (g,_)=>g.pack) R))
def _gj:N6:=⟨0,1,2,3,4,5⟩
def _fz:N6 → Bool
 | ⟨a0,a1,a2,a3,a4,a5⟩=>
  Nat.beq a0 0&&Nat.beq a1 1&&Nat.beq a2 2&&Nat.beq a3 3&&Nat.beq a4 4&&Nat.beq a5 5
def _cS (rLen:Nat) (R C:List (N6 × ZN)):List (N6 × ZN):=
 let crc:=match C with
  | [(_,_)]=>R
  | _=>_cY (_cY (_bC C) R) C
 _bh rLen crc
def _bX (w:N6) (stk:List KV):List (N6 × ZN) → KV
 | []=>_aH .nil stk
 | (g,c) :: rest=>_bX w (_aC (_ba (w.perm g).pack c) stk) rest
def _dB:List ZN → List ZN → ZN → ZN
 | [],_,acc=>acc
 | _,[],acc=>acc
 | x :: xs,y :: ys,acc=>_dB xs ys (ZN.add acc (ZN.mul x y))
def _du (z:ZN):KV → KV2
 | .nil=>.nil
 | .cons k p n xs=>
  let v0:=ZN.mul z ⟨p,n⟩
  match v0.isZero with | true=>_du z xs | false=>.cons k v0.p v0.n 0 0 (_du z xs)
def _dt (z:ZN):KV → KV2
 | .nil=>.nil
 | .cons k p n xs=>
  let v1:=ZN.mul z ⟨p,n⟩
  match v1.isZero with | true=>_dt z xs | false=>.cons k 0 0 v1.p v1.n (_dt z xs)
def _aa:N6 → N6 → Nat
 | ⟨a0,a1,a2,a3,a4,a5⟩,⟨b0,b1,b2,b3,b4,b5⟩=>
  _cU (Nat.add a0 (Nat.mul 16 b0)) (Nat.add a1 (Nat.mul 16 b1))
   (Nat.add a2 (Nat.mul 16 b2)) (Nat.add a3 (Nat.mul 16 b3))
   (Nat.add a4 (Nat.mul 16 b4)) (Nat.add a5 (Nat.mul 16 b5))
   (_cW 256)
def _ce (ci:List ZN) (stk:List KV2):Bool → List (Nat × List ZN) → List KV → KV2
 | _,[],_=>_da .nil stk
 | isDiag,(tj,cj) :: csj,yyj :: yysj=>
  let zij:=_dB ci cj ZN.zero
  let zij2:=match isDiag with | true=>zij | false=>ZN.scaleNat 2 zij
  let stk':=match zij2.isZero with
   | true=>stk
   | false=>match Nat.beq tj 0 with
    | true=>_ea (_du zij2 yyj) stk
    | false=>_ea (_dt zij2 yyj) stk
  _ce ci stk' false csj yysj
 | _,_,_=>_da .nil stk
def _cw (ti:Nat) (wi:N6) (stk:List KV):KV2 → KV
 | .nil=>_aH .nil stk
 | .cons wjPack p0 n0 p1 n1 rest=>
  let body:=_aa wi (N6.unpack wjPack)
  let k0:=Nat.add (Nat.mul body 4) (Nat.mul ti 2)
  let item:KV:=match Nat.beq p0 n0 with
   | true=>match Nat.beq p1 n1 with | true=>.nil | false=>.cons (Nat.add k0 1) p1 n1 .nil
   | false=>match Nat.beq p1 n1 with | true=>.cons k0 p0 n0 .nil | false=>.cons k0 p0 n0 (.cons (Nat.add k0 1) p1 n1 .nil)
  _cw ti wi (_aC item stk) rest
def _cd (stk:List KV):List (Nat × N6) → List (Nat × List ZN) → List KV → KV
 | [],_,_=>_aH .nil stk
 | (ti,wi) :: wsi,(tci,ci) :: csi,yyi :: yysi=>
  let combJ:=_ce ci [] true ((tci,ci) :: csi) (yyi :: yysi)
  let s6d:=_cw ti wi [] combJ
  _cd (_aC s6d stk) wsi csi yysi
 | _,_,_=>_aH .nil stk
def _fe:List (Nat × N6) → List (List ZN) → List (Nat × List ZN)
 | (t,_) :: ws,col :: cols=>(t,col) :: _fe ws cols
 | _,_=>[]
def _eh (rLen:Nat) (R C:List (N6 × ZN))
 (ws:List (Nat × N6)) (cols:List (List ZN)):KV:=
 let wg:=_cS rLen R C
 let yys:=_be (fun (_,w)=>_bX w [] wg) ws
 let tcols:=_fe ws cols
 _cd [] ws tcols yys
def _fK (rLen:Nat) (R C:List (N6 × ZN))
 (ws:List (Nat × N6)) (cols:List (List ZN)):Bool:=
 let nVecs:=match cols with | []=>0 | c :: _=>_az c
 let rOk:=_cA (fun (g,_)=>g.isPerm6) R &&
  (match Nat.beq rLen 120 with
   | true=>_eY R
   | false=>_gm (_cY (_bC R) R) (_bh rLen R))
 let cOk:=match C with
  | [(g0,z0)]=>_fz g0&&Nat.beq z0.p 1&&Nat.beq z0.n 0
  | _=>_cA (fun (g,_)=>g.isPerm6) C
 let wsOk:=_cA (fun (t,w)=>Nat.ble t 1&&w.inBounds) ws
 let colsOk:=Nat.beq (_az ws) (_az cols) &&
  _cA (fun col=>Nat.beq (_az col) nVecs) cols
 rOk&&cOk&&wsOk&&colsOk
def _bS (k:Nat) (c:ZN):Bool × KV:=
 let tt:=Nat.mod k 4
 let ti:=Nat.div tt 2
 let tj:=Nat.mod tt 2
 let b0:=Nat.div k 4
 let p0:=Nat.mod b0 256
 let p1:=Nat.mod (Nat.div b0 256) 256
 let p2:=Nat.mod (Nat.div b0 65536) 256
 let p3:=Nat.mod (Nat.div b0 16777216) 256
 let p4:=Nat.mod (Nat.div b0 4294967296) 256
 let p5:=Nat.div b0 1099511627776
 let wi:N6:=⟨Nat.mod p0 16,Nat.mod p1 16,Nat.mod p2 16,Nat.mod p3 16,Nat.mod p4 16,Nat.mod p5 16⟩
 let wj:N6:=⟨Nat.div p0 16,Nat.div p1 16,Nat.div p2 16,Nat.div p3 16,Nat.div p4 16,Nat.div p5 16⟩
 let b:=wj.neg
 let ok:=wi.inBounds&&wj.inBounds&&wi.isBal&&wj.isBal&&wi.addSafe b
 let ch:=(wi.add b).neg
 let out:=match Nat.beq ti 0||Nat.beq tj 0 with
  | true=>_au ti tj 0 wi b ch (ZN.scaleNat 5 c)
  | false=>
   let oc:=ch.ord
   match Nat.beq oc 1 with
   | true=>.nil
   | false=>
    let (gc,csc):=match Nat.beq oc 0 with | true=>(0,0) | false=>_aX oc ch
    _s (_at 1 1 0 wi b ch oc gc csc c) (_at 1 2 0 wi b ch oc gc csc (ZN.scaleNat 4 c))
 (ok,out)
lemma _fr (φ0 φ1:Nat → ℝ) (z:ZN) (xs:KV) :
 _A φ0 φ1 (_du z xs)=z.toReal*_e φ0 xs:=by
 induction xs with
 | nil=>simp [_du,_A,_e]
 | cons k p n rest ih=>
  dsimp only [_du]
  cases hz:(ZN.mul z ⟨p,n⟩).isZero
  · simp only [_A,_z,ih]
    have hm:(ZN.mk (ZN.mul z ⟨p,n⟩).p (ZN.mul z ⟨p,n⟩).n).toReal=z.toReal*(ZN.mk p n).toReal:=
     ZN.toReal_mul z ⟨p,n⟩
    have h0:(ZN.mk 0 0).toReal=0:=by simp [ZN.toReal]
    rw [hm,h0];ring
  · simp only [_z,ih]
    have h0:z.toReal*(ZN.mk p n).toReal=0:=by rw [←ZN.toReal_mul];exact ZN.toReal_isZero hz
    linear_combination -h0*φ0 k
lemma _fq (φ0 φ1:Nat → ℝ) (z:ZN) (xs:KV) :
 _A φ0 φ1 (_dt z xs)=z.toReal*_e φ1 xs:=by
 induction xs with
 | nil=>simp [_dt,_A,_e]
 | cons k p n rest ih=>
  dsimp only [_dt]
  cases hz:(ZN.mul z ⟨p,n⟩).isZero
  · simp only [_A,_z,ih]
    have hm:(ZN.mk (ZN.mul z ⟨p,n⟩).p (ZN.mul z ⟨p,n⟩).n).toReal=z.toReal*(ZN.mk p n).toReal:=
     ZN.toReal_mul z ⟨p,n⟩
    have h0:(ZN.mk 0 0).toReal=0:=by simp [ZN.toReal]
    rw [hm,h0];ring
  · simp only [_z,ih]
    have h0:z.toReal*(ZN.mk p n).toReal=0:=by rw [←ZN.toReal_mul];exact ZN.toReal_isZero hz
    linear_combination -h0*φ1 k
lemma _dw:∀ {xs ys:KV},_fS xs ys=true → xs=ys
 | .nil,.nil,_=>rfl
 | .cons k1 p1 n1 xs,.cons k2 p2 n2 ys,h=>by
  dsimp only [_fS] at h
  simp only [and_eq_true,beq_eq] at h
  rcases h with ⟨⟨⟨hk,hp⟩,hn⟩,hrest⟩
  subst hk hp hn
  rw [_dw hrest]
 | .nil,.cons ..,h=>by simp [_fS] at h
 | .cons ..,.nil,h=>by simp [_fS] at h
lemma N6.unpack_pack {v:N6}
 (h0:v.a0 < 16) (h1:v.a1 < 16) (h2:v.a2 < 16)
 (h3:v.a3 < 16) (h4:v.a4 < 16) (h5:v.a5 < 16) :
 N6.unpack v.pack=v:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 dsimp only at h0 h1 h2 h3 h4 h5
 dsimp only [N6.pack,N6.unpack]
 simp only [_C,_bl,_dq,_aF]
 congr 1 <;> omega
lemma N6.isPerm6_lt {g:N6} (h:g.isPerm6=true) (i:Fin 6):g.get i.val < 6:=by
 rcases g with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [N6.isPerm6,and_eq_true,ble_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,_⟩
 rcases i with ⟨iv,hiv⟩
 interval_cases iv <;> simp only [_V,_U,_T,_S,_R,_Z] <;> omega
lemma N6.isPerm6_surj {g:N6} (h:g.isPerm6=true) :
 Function.Surjective (fun i:Fin 6=>(⟨g.get i.val,N6.isPerm6_lt h i⟩:Fin 6)):=by
 rcases g with ⟨a0,a1,a2,a3,a4,a5⟩
 simp only [N6.isPerm6,and_eq_true,Bool.or_eq_true,beq_eq,ble_eq] at h
 rcases h with ⟨_,⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩⟩
 intro ⟨kv,hkv⟩
 interval_cases kv
 · rcases h0 with (((((he | he) | he) | he) | he) | he)
   · exact ⟨0,Fin.ext he⟩
   · exact ⟨1,Fin.ext he⟩
   · exact ⟨2,Fin.ext he⟩
   · exact ⟨3,Fin.ext he⟩
   · exact ⟨4,Fin.ext he⟩
   · exact ⟨5,Fin.ext he⟩
 · rcases h1 with (((((he | he) | he) | he) | he) | he)
   · exact ⟨0,Fin.ext he⟩
   · exact ⟨1,Fin.ext he⟩
   · exact ⟨2,Fin.ext he⟩
   · exact ⟨3,Fin.ext he⟩
   · exact ⟨4,Fin.ext he⟩
   · exact ⟨5,Fin.ext he⟩
 · rcases h2 with (((((he | he) | he) | he) | he) | he)
   · exact ⟨0,Fin.ext he⟩
   · exact ⟨1,Fin.ext he⟩
   · exact ⟨2,Fin.ext he⟩
   · exact ⟨3,Fin.ext he⟩
   · exact ⟨4,Fin.ext he⟩
   · exact ⟨5,Fin.ext he⟩
 · rcases h3 with (((((he | he) | he) | he) | he) | he)
   · exact ⟨0,Fin.ext he⟩
   · exact ⟨1,Fin.ext he⟩
   · exact ⟨2,Fin.ext he⟩
   · exact ⟨3,Fin.ext he⟩
   · exact ⟨4,Fin.ext he⟩
   · exact ⟨5,Fin.ext he⟩
 · rcases h4 with (((((he | he) | he) | he) | he) | he)
   · exact ⟨0,Fin.ext he⟩
   · exact ⟨1,Fin.ext he⟩
   · exact ⟨2,Fin.ext he⟩
   · exact ⟨3,Fin.ext he⟩
   · exact ⟨4,Fin.ext he⟩
   · exact ⟨5,Fin.ext he⟩
 · rcases h5 with (((((he | he) | he) | he) | he) | he)
   · exact ⟨0,Fin.ext he⟩
   · exact ⟨1,Fin.ext he⟩
   · exact ⟨2,Fin.ext he⟩
   · exact ⟨3,Fin.ext he⟩
   · exact ⟨4,Fin.ext he⟩
   · exact ⟨5,Fin.ext he⟩
noncomputable def N6.toPerm (g:N6) (h:g.isPerm6=true):P6:=
 Equiv.ofBijective (fun i:Fin 6=>⟨g.get i.val,N6.isPerm6_lt h i⟩)
  (Finite.surjective_iff_bijective.mp (N6.isPerm6_surj h))
lemma N6.toPerm_val {g:N6} (h:g.isPerm6=true) (i:Fin 6) :
 (N6.toPerm g h i).val=g.get i.val:=rfl
lemma N6.perm_toVec {v g:N6} (hg:g.isPerm6=true) :
 (v.perm g).toVec=v.toVec∘(N6.toPerm g hg):=by
 rcases g with ⟨a0,a1,a2,a3,a4,a5⟩
 ext ⟨iv,hiv⟩
 interval_cases iv <;>
  simp only [N6.perm,N6.toVec,Function.comp_apply,N6.toPerm_val,
   _V,_U,_T,_S,_R,_Z] <;> rfl
lemma N6.perm_inBounds {v g:N6} (hv:v.inBounds=true) (hg:g.isPerm6=true) :
 (v.perm g).inBounds=true:=by
 have hvg:∀ i:Fin 6,1 ≤ v.get (g.get i.val) ∧ v.get (g.get i.val) ≤ 15:=fun i=>by
  have hlt:=N6.isPerm6_lt hg i
  rcases v with ⟨x0,x1,x2,x3,x4,x5⟩
  rw [N6.inBounds_iff] at hv;dsimp only at hv
  generalize g.get i.val=k at hlt ⊢
  interval_cases k <;> simp only [_V,_U,_T,_S,_R,_Z] <;> omega
 rw [N6.inBounds_iff];dsimp only [N6.perm]
 exact ⟨(hvg 0).1,(hvg 0).2,(hvg 1).1,(hvg 1).2,(hvg 2).1,(hvg 2).2,
  (hvg 3).1,(hvg 3).2,(hvg 4).1,(hvg 4).2,(hvg 5).1,(hvg 5).2⟩
lemma N6.isPerm6_of_equiv {g:N6} (σ:P6)
 (h:∀ i:Fin 6,g.get i.val=(σ i).val):g.isPerm6=true:=by
 rcases g with ⟨a0,a1,a2,a3,a4,a5⟩
 have h0:a0=(σ 0).val:=h 0;have h1:a1=(σ 1).val:=h 1;have h2:a2=(σ 2).val:=h 2
 have h3:a3=(σ 3).val:=h 3;have h4:a4=(σ 4).val:=h 4;have h5:a5=(σ 5).val:=h 5
 have hhas:∀ k:Fin 6,
  (Nat.beq a0 k.val||Nat.beq a1 k.val||Nat.beq a2 k.val||Nat.beq a3 k.val||Nat.beq a4 k.val||Nat.beq a5 k.val)=true:=by
  intro k
  have hs:=congrArg Fin.val (Equiv.apply_symm_apply σ k)
  rcases hinv:σ.symm k with ⟨jv,hjv⟩
  rw [hinv] at hs
  simp only [Bool.or_eq_true,beq_eq]
  interval_cases jv
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0.trans hs)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1.trans hs)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (h2.trans hs))))
  · exact Or.inl (Or.inl (Or.inr (h3.trans hs)))
  · exact Or.inl (Or.inr (h4.trans hs))
  · exact Or.inr (h5.trans hs)
 simp only [N6.isPerm6,and_eq_true,ble_eq]
 refine ⟨⟨⟨⟨⟨⟨by have:=(σ 0).isLt;omega,by have:=(σ 1).isLt;omega⟩,
  by have:=(σ 2).isLt;omega⟩,by have:=(σ 3).isLt;omega⟩,
  by have:=(σ 4).isLt;omega⟩,by have:=(σ 5).isLt;omega⟩,
  ⟨⟨⟨⟨⟨hhas 0,hhas 1⟩,hhas 2⟩,hhas 3⟩,hhas 4⟩,hhas 5⟩⟩
lemma _eT {g:N6} (hg:g.isPerm6=true) :
 ∀ k:Fin 6,(_ex g).get k.val=((N6.toPerm g hg)⁻¹ k).val:=by
 intro k
 let σ:=N6.toPerm g hg
 have hsymm:g.get (σ⁻¹ k).val=k.val:=by
  rw [←N6.toPerm_val hg (σ⁻¹ k),Equiv.Perm.inv_def];exact congrArg Fin.val (Equiv.apply_symm_apply σ k)
 have hfind:∀ kv:Nat,kv=k.val →
  (match Nat.beq g.a0 kv with
   | true=>0
   | false=>match Nat.beq g.a1 kv with
    | true=>1
    | false=>match Nat.beq g.a2 kv with
     | true=>2
     | false=>match Nat.beq g.a3 kv with
      | true=>3
      | false=>match Nat.beq g.a4 kv with | true=>4 | false=>5)=(σ⁻¹ k).val:=by
  intro kv hkv;subst hkv
  have hinj:=σ.injective
  have hne:∀ (j:Fin 6),g.get j.val=k.val → j=σ⁻¹ k:=fun j hj=>by
   apply hinj;rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply];exact Fin.ext (by rw [N6.toPerm_val];exact hj)
  rcases g with ⟨a0,a1,a2,a3,a4,a5⟩
  dsimp only
  cases h0:Nat.beq a0 k.val
  · cases h1:Nat.beq a1 k.val
    · cases h2:Nat.beq a2 k.val
      · cases h3:Nat.beq a3 k.val
        · cases h4:Nat.beq a4 k.val
          · dsimp only
            have hlt:=(σ⁻¹ k).isLt
            rcases hinv:σ⁻¹ k with ⟨jv,hjv⟩
            rw [hinv] at hsymm
            interval_cases jv
            · simp [_V] at hsymm;rw [beq_eq.mpr hsymm] at h0;cases h0
            · simp [_U] at hsymm;rw [beq_eq.mpr hsymm] at h1;cases h1
            · simp [_T] at hsymm;rw [beq_eq.mpr hsymm] at h2;cases h2
            · simp [_S] at hsymm;rw [beq_eq.mpr hsymm] at h3;cases h3
            · simp [_R] at hsymm;rw [beq_eq.mpr hsymm] at h4;cases h4
            · rfl
          · exact congrArg Fin.val (hne 4 (beq_eq.mp h4))
        · exact congrArg Fin.val (hne 3 (beq_eq.mp h3))
      · exact congrArg Fin.val (hne 2 (beq_eq.mp h2))
    · exact congrArg Fin.val (hne 1 (beq_eq.mp h1))
  · exact congrArg Fin.val (hne 0 (beq_eq.mp h0))
 rcases k with ⟨kv,hkv⟩
 interval_cases kv <;> exact hfind _ rfl
lemma _cK {g:N6} (hg:g.isPerm6=true):(_ex g).isPerm6=true:=
 N6.isPerm6_of_equiv (N6.toPerm g hg)⁻¹ (_eT hg)
lemma _fG {g:N6} (hg:g.isPerm6=true) :
 N6.toPerm (_ex g) (_cK hg)=(N6.toPerm g hg)⁻¹:=by
 ext k;rw [N6.toPerm_val];exact _eT hg k
lemma _eC {g1 g2:N6} (h1:g1.isPerm6=true) (h2:g2.isPerm6=true) :
 ∀ i:Fin 6,(_dv g1 g2).get i.val=((N6.toPerm g2 h2*N6.toPerm g1 h1) i).val:=by
 intro i
 simp only [Equiv.Perm.mul_apply,N6.toPerm_val]
 rcases g1 with ⟨a0,a1,a2,a3,a4,a5⟩
 rcases i with ⟨iv,hiv⟩
 interval_cases iv <;>
  simp only [_dv,N6.perm,_V,_U,_T,_S,_R,_Z]
lemma _cx {g1 g2:N6} (h1:g1.isPerm6=true) (h2:g2.isPerm6=true) :
 (_dv g1 g2).isPerm6=true:=
 N6.isPerm6_of_equiv (N6.toPerm g2 h2*N6.toPerm g1 h1) (_eC h1 h2)
lemma _fC {g1 g2:N6} (h1:g1.isPerm6=true) (h2:g2.isPerm6=true) :
 N6.toPerm (_dv g1 g2) (_cx h1 h2)=N6.toPerm g2 h2*N6.toPerm g1 h1:=by
 ext i;rw [N6.toPerm_val];exact _eC h1 h2 i
lemma N6.unpack_pack_of_isPerm6 {g:N6} (hg:g.isPerm6=true) :
 N6.unpack g.pack=g:=by
 have h0:g.a0 < 6:=N6.isPerm6_lt hg 0;have h1:g.a1 < 6:=N6.isPerm6_lt hg 1
 have h2:g.a2 < 6:=N6.isPerm6_lt hg 2;have h3:g.a3 < 6:=N6.isPerm6_lt hg 3
 have h4:g.a4 < 6:=N6.isPerm6_lt hg 4;have h5:g.a5 < 6:=N6.isPerm6_lt hg 5
 exact N6.unpack_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma N6.unpack_pack_of_inBounds {v:N6} (hv:v.inBounds=true) :
 N6.unpack v.pack=v:=by
 rcases v with ⟨a0,a1,a2,a3,a4,a5⟩
 rw [N6.inBounds_iff] at hv;dsimp only at hv
 exact N6.unpack_pack (v:=⟨a0,a1,a2,a3,a4,a5⟩)
  (Nat.lt_succ_of_le hv.2.1) (Nat.lt_succ_of_le hv.2.2.2.1)
  (Nat.lt_succ_of_le hv.2.2.2.2.2.1) (Nat.lt_succ_of_le hv.2.2.2.2.2.2.2.1)
  (Nat.lt_succ_of_le hv.2.2.2.2.2.2.2.2.2.1) (Nat.lt_succ_of_le hv.2.2.2.2.2.2.2.2.2.2.2)
noncomputable def _aW (f:P6 → ℝ) (k:Nat):ℝ:=
 if h:(N6.unpack k).isPerm6=true then f (N6.toPerm (N6.unpack k) h) else 0
noncomputable def _h (f:P6 → ℝ):List (N6 × ZN) → ℝ
 | []=>0
 | (g,c) :: rest=>
  (if h:g.isPerm6=true then c.toReal*f (N6.toPerm g h) else 0)+_h f rest
lemma _dS (f:P6 → ℝ) {g:N6} (hg:g.isPerm6=true) :
 _aW f g.pack=f (N6.toPerm g hg):=by
 have hunp:N6.unpack g.pack=g:=N6.unpack_pack_of_isPerm6 hg
 dsimp only [_aW]
 rw [dif_pos (hunp.symm ▸ hg)]
 congr 1;ext i;rw [N6.toPerm_val,N6.toPerm_val,hunp]
lemma _bv (f:P6 → ℝ) :
 ∀ (A:List (N6 × ZN)) (stk:List KV),
  (∀ p∈A,p.1.isPerm6=true) →
  _e (_aW f) (_bV stk A) =
   (stk.map (_e (_aW f))).sum+_h f A
 | [],stk,_=>by simp [_bV,_Q,_e,_h]
 | (g,c) :: rest,stk,hA=>by
  have hg:=hA (g,c) (List.mem_cons_self ..)
  dsimp only [_bV]
  rw [_bv f rest (_aC (_ba g.pack c) stk)
   (fun q hq=>hA q (List.mem_cons_of_mem _ hq)),
   _M,_bW,_dS f hg]
  simp only [_h,dif_pos hg];ring
lemma _bJ (f:P6 → ℝ) (k:Nat) (A:List (N6 × ZN)) :
 _h f (_bh k A)=(k:ℝ)*_h f A:=by
 induction A with
 | nil=>simp [_bh,_be,_h]
 | cons p rest ih=>
  rcases p with ⟨g,c⟩
  change _h f ((g,ZN.scaleNat k c) :: _bh k rest)=_
  dsimp only [_h]
  rw [ih];split_ifs <;> simp [ZN.toReal_scaleNat] <;> ring
lemma _cM (f:P6 → ℝ) (A:List (N6 × ZN))
 (hA:∀ p∈A,p.1.isPerm6=true) :
 _h f (_bC A)=_h (fun g=>f g⁻¹) A:=by
 induction A with
 | nil=>rfl
 | cons p rest ih=>
  rcases p with ⟨g,c⟩
  have hg:=hA (g,c) (List.mem_cons_self ..)
  change _h f ((_ex g,c) :: _bC rest)=_
  dsimp only [_h]
  rw [dif_pos (_cK hg),dif_pos hg,_fG hg,
   ih (fun q hq=>hA q (List.mem_cons_of_mem (g,c) hq))]
lemma _ap {A:List (N6 × ZN)} (hA:∀ p∈A,p.1.isPerm6=true) :
 ∀ p∈_bC A,p.1.isPerm6=true:=by
 induction A with
 | nil=>intro p hp;simp [_bC,_be] at hp
 | cons x rest ih=>
  intro p hp;simp only [_bC,_be,mem_cons] at hp
  rcases hp with rfl | hmem
  · exact _cK (hA x (List.mem_cons_self ..))
  · exact ih (fun q hq=>hA q (List.mem_cons_of_mem x hq)) p hmem
lemma _bw {A:List (N6 × ZN)} (k:Nat) (hA:∀ p∈A,p.1.isPerm6=true) :
 ∀ p∈_bh k A,p.1.isPerm6=true:=by
 induction A with
 | nil=>intro p hp;simp [_bh,_be] at hp
 | cons x rest ih=>
  intro p hp;simp only [_bh,_be,mem_cons] at hp
  rcases hp with rfl | hmem
  · exact hA x (List.mem_cons_self ..)
  · exact ih (fun q hq=>hA q (List.mem_cons_of_mem x hq)) p hmem
lemma _fy (P:Nat → Prop) (k:Nat) (v:ZN) (hk:P k) :
 _ad P (_ba k v):=by
 dsimp only [_ba];cases Nat.beq v.p v.n
 · exact ⟨hk,trivial⟩
 · trivial
lemma _eE {xs:KV}
 (h:_ad (fun k=>(N6.unpack k).isPerm6=true) xs) :
 ∀ p∈_bu xs,p.1.isPerm6=true:=by
 induction xs with
 | nil=>intro p hp;simp [_bu] at hp
 | cons k p n tl ih=>
  intro q hq;simp only [_bu,mem_cons] at hq
  rcases hq with rfl | hmem
  · exact h.1
  · exact ih h.2 q hmem
lemma _bM (g1:N6) (c1:ZN) (hg1:g1.isPerm6=true) :
 ∀ (bs:List (N6 × ZN)) (s:List KV),
  (∀ p∈bs,p.1.isPerm6=true) →
  (∀ x∈s,_ad (fun k=>(N6.unpack k).isPerm6=true) x) →
  _ad (fun k=>(N6.unpack k).isPerm6=true) (_aS.inner g1 c1 s bs)
 | [],s,_,hs=>_bI _ .nil s trivial hs
 | (g2,c2) :: bs,s,hB,hs=>by
  have hg2:=hB (g2,c2) (List.mem_cons_self ..)
  have hcomp:=_cx hg1 hg2
  have hunp:(N6.unpack (_dv g1 g2).pack).isPerm6=true:=by
   rw [N6.unpack_pack_of_isPerm6 hcomp];exact hcomp
  dsimp only [_aS.inner]
  exact _bM g1 c1 hg1 bs _
   (fun q hq=>hB q (List.mem_cons_of_mem _ hq))
   (_cJ _ _ s (_fy _ _ _ hunp) hs)
lemma _cZ (B:List (N6 × ZN)) (hB:∀ p∈B,p.1.isPerm6=true) :
 ∀ (A:List (N6 × ZN)) (stk:List KV),
  (∀ p∈A,p.1.isPerm6=true) →
  (∀ x∈stk,_ad (fun k=>(N6.unpack k).isPerm6=true) x) →
  _ad (fun k=>(N6.unpack k).isPerm6=true) (_aS B stk A)
 | [],stk,_,hstk=>_bI _ .nil stk trivial hstk
 | (g1,c1) :: rest,stk,hA,hstk=>by
  have hg1:=hA (g1,c1) (List.mem_cons_self ..)
  dsimp only [_aS]
  exact _cZ B hB rest _
   (fun q hq=>hA q (List.mem_cons_of_mem _ hq))
   (_cJ _ _ stk
    (_bM g1 c1 hg1 B [] hB (fun _ h=>by cases h)) hstk)
lemma _aE {A B:List (N6 × ZN)}
 (hA:∀ p∈A,p.1.isPerm6=true) (hB:∀ p∈B,p.1.isPerm6=true) :
 ∀ p∈_cY A B,p.1.isPerm6=true:=
 _eE (_cZ B hB A [] hA (fun _ h=>by cases h))
lemma _dm (f:P6 → ℝ) :
 ∀ xs:KV,_h f (_bu xs)=_e (_aW f) xs
 | .nil=>rfl
 | .cons k p n tl=>by
  simp only [_bu,_h,_z,_aW,_dm f tl]
  split_ifs <;> simp
lemma _bP (f:P6 → ℝ) (g1:N6) (c1:ZN)
 (hg1:g1.isPerm6=true) :
 ∀ (bs:List (N6 × ZN)) (s:List KV),
  (∀ p∈bs,p.1.isPerm6=true) →
  _e (_aW f) (_aS.inner g1 c1 s bs) =
   (s.map (_e (_aW f))).sum +
   c1.toReal*_h (fun g2=>f (g2*N6.toPerm g1 hg1)) bs
 | [],s,_=>by simp [_aS.inner,_Q,_e,_h]
 | (g2,c2) :: bs,s,hB=>by
  have hg2:=hB (g2,c2) (List.mem_cons_self ..)
  dsimp only [_aS.inner]
  rw [_bP f g1 c1 hg1 bs _ (fun q hq=>hB q (List.mem_cons_of_mem _ hq)),
   _M,_bW,ZN.toReal_mul,
   _dS f (_cx hg1 hg2),_fC hg1 hg2]
  simp only [_h,dif_pos hg2];ring
lemma _dd (f:P6 → ℝ) (B:List (N6 × ZN))
 (hB:∀ p∈B,p.1.isPerm6=true) :
 ∀ (A:List (N6 × ZN)) (stk:List KV),
  (∀ p∈A,p.1.isPerm6=true) →
  _e (_aW f) (_aS B stk A) =
   (stk.map (_e (_aW f))).sum +
   _h (fun g1=>_h (fun g2=>f (g2*g1)) B) A
 | [],stk,_=>by simp [_aS,_Q,_e,_h]
 | (g1,c1) :: rest,stk,hA=>by
  have hg1:=hA (g1,c1) (List.mem_cons_self ..)
  dsimp only [_aS]
  rw [_dd f B hB rest _ (fun q hq=>hA q (List.mem_cons_of_mem _ hq)),
   _M,_bP f g1 c1 hg1 B [] hB]
  simp only [map_nil,sum_nil,zero_add,_h,dif_pos hg1];ring
lemma _bA (f:P6 → ℝ) (A B:List (N6 × ZN))
 (hA:∀ p∈A,p.1.isPerm6=true) (hB:∀ p∈B,p.1.isPerm6=true) :
 _h f (_cY A B) =
  _h (fun g1=>_h (fun g2=>f (g2*g1)) B) A:=by
 dsimp only [_cY]
 rw [_dm,_dd f B hB A [] hA]
 simp only [map_nil,sum_nil,zero_add]
lemma _ft (xs:List Nat):(_es xs).Perm xs:=by
 induction xs with
 | nil=>exact List.Perm.refl _
 | cons x rest ih=>exact (_gs x _).trans (List.Perm.cons x ih)
lemma _cX:∀ {xs:List Nat},_cg xs=true → xs.Nodup
 | [],_=>List.nodup_nil
 | [_],_=>List.nodup_singleton _
 | a :: b :: rest,h=>by
  dsimp only [_cg] at h
  rw [and_eq_true,ble_eq,_C] at h
  have hnd:=_cX h.2
  have hle_all:∀ x∈b :: rest,b ≤ x:=by
   have aux:∀ (y:Nat) (ys:List Nat),_cg (y :: ys)=true → ∀ z∈y :: ys,y ≤ z:=by
    intro y ys
    induction ys generalizing y with
    | nil=>intro _ z hz;simp at hz;omega
    | cons w ws ihw=>
     intro hinc z hz
     dsimp only [_cg] at hinc
     rw [and_eq_true,ble_eq,_C] at hinc
     simp only [mem_cons] at hz
     rcases hz with rfl | hz'
     · exact le_refl _
     · have:=ihw w hinc.2 z (mem_cons.mpr hz');omega
   exact aux b rest h.2
  rw [List.nodup_cons]
  refine ⟨fun ha=>?_,hnd⟩
  have:=hle_all a ha;omega
lemma _eD :
 (Finset.univ.filter (fun σ:P6=>σ 0=0)).card=120:=by
 let H:=Finset.univ.filter (fun σ:P6=>σ 0=0)
 let emb:Equiv.Perm (Fin 5) ↪ P6:=
  ⟨fun τ=>{
   toFun:=Fin.cases 0 (fun i=>(τ i).succ)
   invFun:=Fin.cases 0 (fun i=>(τ.symm i).succ)
   left_inv:=fun i=>Fin.cases (by simp) (fun j=>by simp) i
   right_inv:=fun i=>Fin.cases (by simp) (fun j=>by simp) i
   },fun τ₁ τ₂ h=>by
    ext i
    have:=congrArg (fun σ:P6=>σ i.succ) h
    exact congrArg Fin.val (Fin.succ_injective _ this)⟩
 have hEq:H=Finset.univ.map emb:=by
  ext σ;simp only [H,Finset.mem_filter,mem_univ,true_and,Finset.mem_map]
  constructor
  · intro h0
    have hne:∀ i:Fin 5,σ i.succ ≠ 0:=fun i hi=>
     Fin.succ_ne_zero i (σ.injective (hi.trans h0.symm))
    have hne':∀ i:Fin 5,σ.symm i.succ ≠ 0:=fun i hi=>
     Fin.succ_ne_zero i (σ.symm.injective (hi.trans (Equiv.symm_apply_eq σ |>.mpr h0.symm).symm))
    let τ:Equiv.Perm (Fin 5):={
     toFun:=fun i=>(σ i.succ).pred (hne i)
     invFun:=fun i=>(σ.symm i.succ).pred (hne' i)
     left_inv:=fun i=>by simp [Fin.succ_pred,Equiv.symm_apply_apply]
     right_inv:=fun i=>by simp [Fin.succ_pred,Equiv.apply_symm_apply]
    }
    refine ⟨τ,?_⟩
    ext i;cases i using Fin.cases with
    | zero=>exact congrArg Fin.val h0.symm
    | succ j=>
     change ((σ j.succ).pred (hne j)).succ.val=(σ j.succ).val
     rw [Fin.succ_pred]
  · rintro ⟨τ,rfl⟩;rfl
 change H.card=120
 rw [hEq,Finset.card_map,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
 decide
lemma _eb {R:List (N6 × ZN)} (h5:_eY R=true)
 (f:P6 → ℝ) :
 _h (fun g1=>_h (fun g2=>f (g2*g1⁻¹)) R) R=(120:ℝ)*_h f R:=by
 dsimp only [_eY] at h5
 simp only [and_eq_true,beq_eq,_bk,_dK] at h5
 rcases h5 with ⟨⟨hlen,hall⟩,hinc⟩
 have hnd_pack:(R.map fun p=>p.1.pack).Nodup:=by
  have hp:=_ft (_be (fun (g,_)=>g.pack) R)
  have hnd:=hp.nodup_iff.mp (_cX hinc)
  rwa [_eX] at hnd
 let toP:(N6 × ZN) → P6:=fun p=>
  if h:p.1.isPerm6=true then N6.toPerm p.1 h else 1
 have hP_inj:∀ p∈R,∀ q∈R,toP p=toP q → p.1.pack=q.1.pack:=by
  intro p hp q hq heq
  have hp1:=(hall p hp).1.1.1;have hq1:=(hall q hq).1.1.1
  dsimp only [toP] at heq;rw [dif_pos hp1,dif_pos hq1] at heq
  have hg:p.1=q.1:=by
   rcases p with ⟨⟨a0,a1,a2,a3,a4,a5⟩,_⟩;rcases q with ⟨⟨b0,b1,b2,b3,b4,b5⟩,_⟩
   have hi:∀ i:Fin 6,(N6.mk a0 a1 a2 a3 a4 a5).get i.val=(N6.mk b0 b1 b2 b3 b4 b5).get i.val:=fun i=>by
    rw [←N6.toPerm_val hp1 i,←N6.toPerm_val hq1 i,heq]
   dsimp only;congr 1
   · simpa [_V] using hi 0
   · simpa [_U] using hi 1
   · simpa [_T] using hi 2
   · simpa [_S] using hi 3
   · simpa [_R] using hi 4
   · simpa [_Z] using hi 5
  rw [hg]
 have hnd_P:(R.map toP).Nodup:=by
  have hnd_R:R.Nodup:=List.Nodup.of_map _ hnd_pack
  rw [List.nodup_map_iff_inj_on hnd_R]
  intro p hp q hq heq
  have hpack:=hP_inj p hp q hq heq
  exact (List.nodup_map_iff_inj_on hnd_R).mp hnd_pack p hp q hq hpack
 let H:=Finset.univ.filter (fun σ:P6=>σ 0=0)
 have hsub:(R.map toP).toFinset ⊆ H:=by
  intro σ hσ
  rw [List.mem_toFinset,mem_map] at hσ
  rcases hσ with ⟨p,hp,rfl⟩
  have hinfo:=hall p hp
  simp only [H,Finset.mem_filter,mem_univ,true_and,toP,dif_pos hinfo.1.1.1]
  ext;rw [N6.toPerm_val];exact hinfo.1.1.2
 have hcard_eq:(R.map toP).toFinset.card=H.card:=by
  rw [List.toFinset_card_of_nodup hnd_P,List.length_map,hlen,_eD]
 have hEq:(R.map toP).toFinset=H:=Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
 have heval_sum:∀ h:P6 → ℝ,_h h R=∑σ∈H,h σ:=by
  intro h
  rw [←hEq,List.sum_toFinset _ hnd_P,List.map_map]
  have haux:∀ L:List (N6 × ZN),
   (∀ p∈L,((p.1.isPerm6=true ∧ p.1.a0=0) ∧ p.2.p=1) ∧ p.2.n=0) →
   _h h L=(L.map (h∘toP)).sum:=by
   intro L hL
   induction L with
   | nil=>rfl
   | cons p rest ih=>
    rcases p with ⟨g,c⟩
    have hinfo:=hL (g,c) (List.mem_cons_self ..)
    dsimp only at hinfo
    have hc1:c.toReal=1:=by simp [ZN.toReal,hinfo.1.2,hinfo.2]
    simp only [_h,dif_pos hinfo.1.1.1,hc1,one_mul,map_cons,sum_cons,
     Function.comp_apply,toP]
    rw [ih (fun q hq=>hL q (List.mem_cons_of_mem (g,c) hq))]
  exact haux R hall
 rw [heval_sum,heval_sum]
 have hinner:∀ g1∈H,_h (fun g2=>f (g2*g1⁻¹)) R=∑σ∈H,f σ:=by
  intro g1 hg1
  rw [heval_sum]
  have hg10:g1 0=0:=(Finset.mem_filter.mp hg1).2
  refine Finset.sum_bij (fun g2 _=>g2*g1⁻¹) ?_ ?_ ?_ ?_
  · intro g2 hg2
    have hg20:g2 0=0:=(Finset.mem_filter.mp hg2).2
    simp only [H,Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply]
    rw [show g1⁻¹ 0=0 from g1.injective (by simp [hg10]),hg20]
  · intro a _ b _ hab;exact mul_right_cancel hab
  · intro σ hσ
    have hσ0:σ 0=0:=(Finset.mem_filter.mp hσ).2
    refine ⟨σ*g1,?_,by simp⟩
    simp only [H,Finset.mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply,hg10,hσ0]
  · intro _ _;rfl
 rw [sum_congr rfl hinner,Finset.sum_const,show H.card=120 from _eD,nsmul_eq_mul]
 norm_cast
noncomputable def _t (F:MUBFamily) (k:Nat):ℝ:=
 let tt:=Nat.mod k 4
 let ti:Fin 2:=Fin.ofNat 2 (Nat.div tt 2)
 let tj:Fin 2:=Fin.ofNat 2 (Nat.mod tt 2)
 let b0:=Nat.div k 4
 let p0:=Nat.mod b0 256
 let p1:=Nat.mod (Nat.div b0 256) 256
 let p2:=Nat.mod (Nat.div b0 65536) 256
 let p3:=Nat.mod (Nat.div b0 16777216) 256
 let p4:=Nat.mod (Nat.div b0 4294967296) 256
 let p5:=Nat.div b0 1099511627776
 let wi:N6:=⟨Nat.mod p0 16,Nat.mod p1 16,Nat.mod p2 16,Nat.mod p3 16,Nat.mod p4 16,Nat.mod p5 16⟩
 let wj:N6:=⟨Nat.div p0 16,Nat.div p1 16,Nat.div p2 16,Nat.div p3 16,Nat.div p4 16,Nat.div p5 16⟩
 _an F ti tj wi.toVec wj.toVec
lemma _dr (F:MUBFamily) (ti tj:Fin 2) {wi wj:N6}
 (hi:wi.inBounds=true) (hj:wj.inBounds=true) :
 _t F (Nat.add (Nat.mul (_aa wi wj) 4) (Nat.add (Nat.mul ti.val 2) tj.val)) =
  _an F ti tj wi.toVec wj.toVec:=by
 rcases wi with ⟨a0,a1,a2,a3,a4,a5⟩;rcases wj with ⟨b0,b1,b2,b3,b4,b5⟩
 rw [N6.inBounds_iff] at hi hj;dsimp only at hi hj
 let wi:N6:=⟨a0,a1,a2,a3,a4,a5⟩;let wj:N6:=⟨b0,b1,b2,b3,b4,b5⟩
 have hgi:∀ m:Fin 6,wi.get m.val < 16:=fun m=>by
  rcases m with ⟨mv,hmv⟩;interval_cases mv <;> simp [wi,_V,_U,_T,_S,_R,_Z] <;> omega
 have hgj:∀ m:Fin 6,wj.get m.val < 16:=fun m=>by
  rcases m with ⟨mv,hmv⟩;interval_cases mv <;> simp [wj,_V,_U,_T,_S,_R,_Z] <;> omega
 let pr (m:Fin 6):Nat:=wi.get m.val+16*wj.get m.val
 have hpr_lt:∀ m:Fin 6,pr m < 256:=fun m=>by have:=hgi m;have:=hgj m;dsimp [pr];omega
 have hbody:_aa wi wj=_cU (pr 0) (pr 1) (pr 2) (pr 3) (pr 4) (pr 5) (_cW 256):=rfl
 rw [hbody]
 refine _bL pr (_cW 256)
  (fun b=>_t F (Nat.add (Nat.mul b 4) (Nat.add (Nat.mul ti.val 2) tj.val)) =
   _an F ti tj wi.toVec wj.toVec) fun ρ=>?_
 let body:=_cW 256 (pr (ρ 0)) (pr (ρ 1)) (pr (ρ 2)) (pr (ρ 3)) (pr (ρ 4)) (pr (ρ 5))
 have hu:=_dW (base:=256) (by norm_num)
  (hpr_lt (ρ 0)) (hpr_lt (ρ 1)) (hpr_lt (ρ 2)) (hpr_lt (ρ 3)) (hpr_lt (ρ 4)) (hpr_lt (ρ 5))
 have hr0:body % 256=pr (ρ 0):=hu.1
 have hr1:(body/256) % 256=pr (ρ 1):=hu.2.1
 have hr2:(body/65536) % 256=pr (ρ 2):=hu.2.2.1
 have hr3:(body/16777216) % 256=pr (ρ 3):=hu.2.2.2.1
 have hr4:(body/4294967296) % 256=pr (ρ 4):=hu.2.2.2.2.1
 have hr5:body/1099511627776=pr (ρ 5):=hu.2.2.2.2.2
 have hti_lt:=ti.isLt;have htj_lt:=tj.isLt
 have htt:(body*4+(ti.val*2+tj.val)) % 4=ti.val*2+tj.val:=by omega
 have hb0:(body*4+(ti.val*2+tj.val))/4=body:=by omega
 have hti':Fin.ofNat 2 ((ti.val*2+tj.val)/2)=ti:=by ext;simp;omega
 have htj':Fin.ofNat 2 ((ti.val*2+tj.val) % 2)=tj:=by ext;simp;omega
 have hdec1:∀ m:Fin 6,pr m % 16=wi.get m.val:=fun m=>by have:=hgi m;dsimp [pr];omega
 have hdec2:∀ m:Fin 6,pr m/16=wj.get m.val:=fun m=>by have:=hgi m;dsimp [pr];omega
 change _t F (Nat.add (Nat.mul body 4) (Nat.add (Nat.mul ti.val 2) tj.val))=_
 dsimp only [_t]
 simp only [_C,_bl,_dq,_aF,htt,hb0,hti',htj',hr0,hr1,hr2,hr3,hr4,hr5,hdec1,hdec2]
 have hwi:(N6.mk (wi.get (ρ 0).val) (wi.get (ρ 1).val) (wi.get (ρ 2).val)
  (wi.get (ρ 3).val) (wi.get (ρ 4).val) (wi.get (ρ 5).val)).toVec=wi.toVec∘ρ:=by
  ext m;fin_cases m <;> rfl
 have hwj:(N6.mk (wj.get (ρ 0).val) (wj.get (ρ 1).val) (wj.get (ρ 2).val)
  (wj.get (ρ 3).val) (wj.get (ρ 4).val) (wj.get (ρ 5).val)).toVec=wj.toVec∘ρ:=by
  ext m;fin_cases m <;> rfl
 rw [hwi,hwj]
 exact _ed F ti tj wi.toVec wj.toVec ρ
lemma _dJ:∀ (xs ys:List ZN) (acc:ZN),
 xs.length=ys.length →
 (_dB xs ys acc).toReal=acc.toReal +
  ∑v∈range xs.length,(xs.getD v ZN.zero).toReal*(ys.getD v ZN.zero).toReal
 | [],[],acc,_=>by simp [_dB]
 | x :: xs,y :: ys,acc,hlen=>by
  simp only [length_cons,Nat.add_right_cancel_iff] at hlen
  dsimp only [_dB]
  rw [_dJ xs ys (ZN.add acc (ZN.mul x y)) hlen,ZN.toReal_add,ZN.toReal_mul,
   length_cons,Finset.sum_range_succ']
  simp only [List.getD_cons_zero,List.getD_cons_succ];ring
 | [],_ :: _,_,h=>by simp at h
 | _ :: _,[],_,h=>by simp at h
lemma _cb (F:MUBFamily) (ti tj:Fin 2) (wi wj:N6)
 (hwi:wi.inBounds=true) (hwj:wj.inBounds=true) :
 ∀ (wg:List (N6 × ZN)) (stk:List KV),
  (∀ p∈wg,p.1.isPerm6=true) →
  _e (fun wjPack=>
   _t F (Nat.add (Nat.mul (_aa wi (N6.unpack wjPack)) 4) (Nat.add (Nat.mul ti.val 2) tj.val)))
   (_bX wj stk wg) =
  (stk.map (_e (fun wjPack=>
   _t F (Nat.add (Nat.mul (_aa wi (N6.unpack wjPack)) 4) (Nat.add (Nat.mul ti.val 2) tj.val))))).sum +
  _h (fun g=>_an F ti tj wi.toVec (wj.toVec∘g)) wg
 | [],stk,_=>by simp [_bX,_Q,_e,_h]
 | (g,c) :: rest,stk,hwg=>by
  have hg:=hwg (g,c) (List.mem_cons_self ..)
  have hpw_b:=N6.perm_inBounds hwj hg
  have hunp:N6.unpack (wj.perm g).pack=wj.perm g:=N6.unpack_pack_of_inBounds hpw_b
  dsimp only [_bX]
  rw [_cb F ti tj wi wj hwi hwj rest _ (fun q hq=>hwg q (List.mem_cons_of_mem _ hq)),
   _M,_bW,hunp,_dr F ti tj hwi hpw_b,
   N6.perm_toVec hg]
  simp only [_h,dif_pos hg];ring
lemma _cs (F:MUBFamily) (ti:Nat) (wi:N6) :
 ∀ (combJ:KV2) (stk:List KV),
  _e (_t F) (_cw ti wi stk combJ) =
  (stk.map (_e (_t F))).sum +
  _A
   (fun wjPack=>_t F (Nat.add (Nat.mul (_aa wi (N6.unpack wjPack)) 4) (Nat.mul ti 2)))
   (fun wjPack=>_t F (Nat.add (Nat.add (Nat.mul (_aa wi (N6.unpack wjPack)) 4) (Nat.mul ti 2)) 1))
   combJ
 | .nil,stk=>by simp [_cw,_Q,_e,_A]
 | .cons wjPack p0 n0 p1 n1 rest,stk=>by
  dsimp only [_cw]
  rw [_cs F ti wi rest _,_M,_A]
  set k0:=Nat.add (Nat.mul (_aa wi (N6.unpack wjPack)) 4) (Nat.mul ti 2)
  have hitem:_e (_t F) (match Nat.beq p0 n0 with
   | true=>match Nat.beq p1 n1 with | true=>.nil | false=>.cons (Nat.add k0 1) p1 n1 .nil
   | false=>match Nat.beq p1 n1 with | true=>.cons k0 p0 n0 .nil | false=>.cons k0 p0 n0 (.cons (Nat.add k0 1) p1 n1 .nil)) =
   (ZN.mk p0 n0).toReal*_t F k0+(ZN.mk p1 n1).toReal*_t F (Nat.add k0 1):=by
   cases h0:Nat.beq p0 n0
   · cases h1:Nat.beq p1 n1
     · simp [_e]
     · have heq1:(ZN.mk p1 n1).toReal=0:=ZN.toReal_isZero h1
       simp [_e,heq1]
   · have heq0:(ZN.mk p0 n0).toReal=0:=ZN.toReal_isZero h0
     cases h1:Nat.beq p1 n1
     · simp [_e,heq0]
     · have heq1:(ZN.mk p1 n1).toReal=0:=ZN.toReal_isZero h1
       simp [_e,heq0,heq1]
  rw [hitem];ring
lemma _fd (ws:List (Nat × N6)) (cols:List (List ZN)) (h:ws.length=cols.length) :
 (_fe ws cols).length=ws.length:=by
 induction ws generalizing cols with
 | nil=>cases cols <;> simp [_fe] at h ⊢
 | cons w ws ih=>
  cases cols with
  | nil=>simp at h
  | cons c cs=>simp only [_fe,length_cons] at h ⊢;exact congrArg Nat.succ (ih cs (by omega))
lemma _eR (ws:List (Nat × N6)) (cols:List (List ZN)) (h:ws.length=cols.length)
 (i:Nat) (hi:i < ws.length) :
 (_fe ws cols)[i]'(by rw [_fd ws cols h];exact hi)=((ws[i]'hi).1,cols[i]'(by omega)):=by
 induction ws generalizing cols i with
 | nil=>simp at hi
 | cons w ws ih=>
  cases cols with
  | nil=>simp at h
  | cons c cs=>
   cases i with
   | zero=>simp [_fe]
   | succ k=>simp only [_fe,List.getElem_cons_succ];exact ih cs (by simp at h;omega) k (by simp at hi;omega)
lemma _df (F:MUBFamily) (rLen:Nat) (R C:List (N6 × ZN))
 (ws:List (Nat × N6)) (cols:List (List ZN))
 (hok:_fK rLen R C ws cols=true) :
 0 ≤ _e (_t F) (_eh rLen R C ws cols):=by
 dsimp only [_fK] at hok
 simp only [and_eq_true,beq_eq,ble_eq,_bk,_dK] at hok
 rcases hok with ⟨⟨⟨⟨hR_perm,hR_sub⟩,hC_ok⟩,hws_ok⟩,⟨hws_len,hcols_len⟩⟩
 let nVecs:=match cols with | []=>0 | c :: _=>c.length
 have hR_id:∀ f:P6 → ℝ,
  _h (fun g1=>_h (fun g2=>f (g2*g1⁻¹)) R) R=(rLen:ℝ)*_h f R:=by
  intro f
  cases h120:Nat.beq rLen 120
  · rw [h120] at hR_sub;dsimp only at hR_sub
    have heq:=_dw hR_sub
    have h1:=_bv f (_cY (_bC R) R) [] (_aE (_ap hR_perm) hR_perm)
    have h2:=_bv f (_bh rLen R) [] (_bw rLen hR_perm)
    simp only [map_nil,sum_nil,zero_add] at h1 h2
    rw [heq] at h1
    have h3:_h f (_cY (_bC R) R)=_h f (_bh rLen R):=h1.symm.trans h2
    rw [_bA f (_bC R) R (_ap hR_perm) hR_perm,
     _cM _ R hR_perm,_bJ] at h3
    exact h3
  · rw [h120] at hR_sub;dsimp only at hR_sub
    have hr120:rLen=120:=beq_eq.mp h120
    subst hr120
    exact _eb hR_sub f
 have hC_perm:∀ p∈C,p.1.isPerm6=true:=by
  cases C with
  | nil=>intro p hp;simp at hp
  | cons p0 t0=>
   cases t0 with
   | nil=>
    rcases p0 with ⟨g0,z0⟩
    simp only [and_eq_true,beq_eq] at hC_ok
    intro p hp;simp only [List.mem_singleton] at hp;subst hp
    rcases g0 with ⟨a0,a1,a2,a3,a4,a5⟩
    simp only [_fz,and_eq_true,beq_eq] at hC_ok
    rcases hC_ok.1.1 with ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    rfl
   | cons _ _=>simpa only [_dK] using hC_ok
 let wg:=_cS rLen R C
 have hwg_perm:∀ p∈wg,p.1.isPerm6=true:=by
  dsimp only [wg,_cS]
  cases C with
  | nil=>exact _bw rLen (_aE (_aE (_ap hC_perm) hR_perm) hC_perm)
  | cons _ t0=>
   cases t0 with
   | nil=>exact _bw rLen hR_perm
   | cons _ _=>exact _bw rLen (_aE (_aE (_ap hC_perm) hR_perm) hC_perm)
 let yList:List (P6 × ℝ):=
  R.flatMap fun (r,cr)=>C.map fun (c,cc)=>
   ((if hc:c.isPerm6=true then N6.toPerm c hc else 1) *
    (if hr:r.isPerm6=true then N6.toPerm r hr else 1),cr.toReal*cc.toReal)
 have hwg_eq_y:∀ f:P6 → ℝ,
  _h f wg=∑p₁∈range yList.length,∑p₂∈range yList.length,
   (yList.getD p₁ (1,0)).2*(yList.getD p₂ (1,0)).2 *
   f ((yList.getD p₂ (1,0)).1*(yList.getD p₁ (1,0)).1⁻¹):=by
  intro f
  have hsum_list:∀ (L:List (P6 × ℝ)) (h:P6 × ℝ → ℝ),
   (∑p∈range L.length,h (L.getD p (1,0)))=(L.map h).sum:=by
   intro L h;induction L with
   | nil=>simp
   | cons x xs ih=>
    rw [length_cons,Finset.sum_range_succ',map_cons,sum_cons]
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih];ring
  have hlin:∀ (A:List (N6 × ZN)) (k:ℝ) (g:P6 → ℝ),
   _h (fun a=>k*g a) A=k*_h g A:=by
   intro A k g;induction A with
   | nil=>simp [_h]
   | cons p rest ih=>
    rcases p with ⟨a,ca⟩;simp only [_h];rw [ih];split_ifs <;> ring
  have hsum_y:∀ h:P6 → ℝ,
   (∑p∈range yList.length,(yList.getD p (1,0)).2*h (yList.getD p (1,0)).1) =
   _h (fun r=>_h (fun c=>h (c*r)) C) R:=by
   intro h
   rw [hsum_list yList (fun p=>p.2*h p.1)]
   dsimp only [yList]
   have hC_step:∀ (r:N6) (cr:ZN) (hr:r.isPerm6=true) (L:List (N6 × ZN)),
    (∀ q∈L,q.1.isPerm6=true) →
    ((L.map fun (c,cc)=>
     ((if hc:c.isPerm6=true then N6.toPerm c hc else 1)*N6.toPerm r hr,
      cr.toReal*cc.toReal)).map fun p=>p.2*h p.1).sum =
    cr.toReal*_h (fun c=>h (c*N6.toPerm r hr)) L:=by
    intro r cr hr L hL
    induction L with
    | nil=>simp [_h]
    | cons pc restC ihC=>
     rcases pc with ⟨c,cc⟩
     have hc:=hL (c,cc) (List.mem_cons_self ..)
     simp only [map_cons,sum_cons,dif_pos hc,_h]
     rw [ihC (fun q hq=>hL q (List.mem_cons_of_mem _ hq))];ring
   have hR_step:∀ (LR:List (N6 × ZN)),(∀ q∈LR,q.1.isPerm6=true) →
    ((LR.flatMap fun (r,cr)=>C.map fun (c,cc)=>
     ((if hc:c.isPerm6=true then N6.toPerm c hc else 1) *
      (if hr:r.isPerm6=true then N6.toPerm r hr else 1),cr.toReal*cc.toReal)).map
     fun p=>p.2*h p.1).sum =
    _h (fun r=>_h (fun c=>h (c*r)) C) LR:=by
    intro LR hLR
    induction LR with
    | nil=>simp [_h]
    | cons pr restR ihR=>
     rcases pr with ⟨r,cr⟩
     have hr:=hLR (r,cr) (List.mem_cons_self ..)
     rw [List.flatMap_cons,List.map_append,List.sum_append]
     simp only [_h,dif_pos hr]
     rw [ihR (fun q hq=>hLR q (List.mem_cons_of_mem _ hq))]
     congr 1
     exact hC_step r cr hr C hC_perm
   exact hR_step R hR_perm
  have hRHS:(∑p₁∈range yList.length,∑p₂∈range yList.length,
   (yList.getD p₁ (1,0)).2*(yList.getD p₂ (1,0)).2 *
   f ((yList.getD p₂ (1,0)).1*(yList.getD p₁ (1,0)).1⁻¹)) =
   _h (fun c1=>_h (fun r=>_h (fun c2=>(rLen:ℝ)*f (c2*r*c1⁻¹)) C) R) C:=by
   have step1:∀ p₁∈range yList.length,
    (∑p₂∈range yList.length,
     (yList.getD p₁ (1,0)).2*(yList.getD p₂ (1,0)).2 *
     f ((yList.getD p₂ (1,0)).1*(yList.getD p₁ (1,0)).1⁻¹)) =
    (yList.getD p₁ (1,0)).2*_h (fun r2=>_h (fun c2=>f (c2*r2*(yList.getD p₁ (1,0)).1⁻¹)) C) R:=by
    intro p₁ _
    rw [←hsum_y (fun g2=>f (g2*(yList.getD p₁ (1,0)).1⁻¹)),mul_sum]
    refine sum_congr rfl fun p₂ _=>by ring
   rw [sum_congr rfl step1,
    hsum_y (fun g1=>_h (fun r2=>_h (fun c2=>f (c2*r2*g1⁻¹)) C) R)]
   have hcomm:∀ (A B:List (N6 × ZN)) (g:P6 → P6 → ℝ),
    _h (fun a=>_h (fun b=>g a b) B) A =
    _h (fun b=>_h (fun a=>g a b) A) B:=by
    intro A B g
    induction A with
    | nil=>
     simp only [_h]
     induction B with
     | nil=>rfl
     | cons q restB ihB=>
      rcases q with ⟨b,cb⟩;dsimp only [_h];rw [←ihB];split_ifs <;> ring
    | cons p restA ihA=>
     rcases p with ⟨a,ca⟩
     simp only [_h]
     rw [ihA]
     split_ifs with ha
     · clear ihA
       induction B with
       | nil=>simp [_h]
       | cons q restB ihB=>
        rcases q with ⟨b,cb⟩;simp only [_h]
        split_ifs <;> linarith
     · simp
   calc _h (fun r1=>_h (fun c1=>_h (fun r2=>_h (fun c2=>
           f (c2*r2*(c1*r1)⁻¹)) C) R) C) R
       = _h (fun c1=>_h (fun r1=>_h (fun r2=>_h (fun c2=>
           f (c2*(r2*r1⁻¹)*c1⁻¹)) C) R) R) C:=by
         rw [hcomm R C]
         refine congrArg (fun g=>_h g C) (funext fun c1=>
           congrArg (fun g=>_h g R) (funext fun r1=>
             congrArg (fun g=>_h g R) (funext fun r2=>
               congrArg (fun g=>_h g C) (funext fun c2=>?_))))
         rw [mul_inv_rev];simp only [mul_assoc]
     _ = _h (fun c1=>_h (fun c2=>_h (fun r1=>_h (fun r2=>
           f (c2*(r2*r1⁻¹)*c1⁻¹)) R) R) C) C:=by
         congr 1;ext c1
         rw [hcomm R R]
         have h1:=hcomm R C (fun r2 c2=>_h (fun r1=>f (c2*(r2*r1⁻¹)*c1⁻¹)) R)
         calc _h (fun r2=>_h (fun r1=>_h (fun c2=>f (c2*(r2*r1⁻¹)*c1⁻¹)) C) R) R
             = _h (fun r2=>_h (fun c2=>_h (fun r1=>f (c2*(r2*r1⁻¹)*c1⁻¹)) R) C) R:=by
               congr 1;ext r2;exact hcomm R C _
           _ = _h (fun c2=>_h (fun r2=>_h (fun r1=>f (c2*(r2*r1⁻¹)*c1⁻¹)) R) R) C:=h1
           _ = _h (fun c2=>_h (fun r1=>_h (fun r2=>f (c2*(r2*r1⁻¹)*c1⁻¹)) R) R) C:=by
               congr 1;ext c2;exact hcomm R R _
     _ = _h (fun c1=>_h (fun c2=>(rLen:ℝ)*_h (fun r=>f (c2*r*c1⁻¹)) R) C) C:=by
         congr 1;ext c1;congr 1;ext c2
         exact hR_id (fun g=>f (c2*g*c1⁻¹))
     _ = _h (fun c1=>_h (fun r=>_h (fun c2=>(rLen:ℝ)*f (c2*r*c1⁻¹)) C) R) C:=by
         congr 1;ext c1
         have hpush:∀ c2,(rLen:ℝ)*_h (fun r=>f (c2*r*c1⁻¹)) R =
             _h (fun r=>(rLen:ℝ)*f (c2*r*c1⁻¹)) R:=fun c2=>(hlin R (rLen:ℝ) _).symm
         simp_rw [hpush]
         exact hcomm C R (fun c2 r=>(rLen:ℝ)*f (c2*r*c1⁻¹))
  rw [hRHS]
  dsimp only [wg,_cS]
  cases hC_cases:C with
  | nil=>
   have hnil:∀ p∈([]:List (N6 × ZN)),p.1.isPerm6=true:=fun p hp=>by simp at hp
   rw [_bJ,_bA _ _ _ (_aE (_ap hnil) hR_perm) hnil,
    _bA _ _ _ (_ap hnil) hR_perm,_cM _ _ hnil]
   simp [_h]
  | cons p0 t0=>
   cases t0 with
   | nil=>
    rcases p0 with ⟨g0,z0⟩
    rw [hC_cases] at hC_ok
    simp only [and_eq_true,beq_eq] at hC_ok
    have hg0_id:g0=_gj:=by
     rcases g0 with ⟨a0,a1,a2,a3,a4,a5⟩
     simp only [_fz,and_eq_true,beq_eq] at hC_ok
     rcases hC_ok.1.1 with ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩;rfl
    have hz0:z0.toReal=1:=by simp [ZN.toReal,hC_ok.1.2,hC_ok.2]
    have hg0_perm:_gj.isPerm6=true:=rfl
    have hg0_one:N6.toPerm _gj hg0_perm=1:=by
     ext i;rcases i with ⟨iv,hiv⟩;interval_cases iv <;> rfl
    subst hg0_id
    rw [_bJ]
    simp only [_h,dif_pos hg0_perm,hg0_one,hz0,one_mul,add_zero,inv_one,mul_one,one_mul]
    exact (hlin R (rLen:ℝ) f).symm
   | cons p1 t1=>
    have hC_p:∀ p∈p0 :: p1 :: t1,p.1.isPerm6=true:=hC_cases ▸ hC_perm
    rw [_bJ,
     _bA _ _ _ (_aE (_ap hC_p) hR_perm) hC_p,
     _bA _ _ _ (_ap hC_p) hR_perm,
     _cM _ _ hC_p]
    have h1:∀ c1,_h (fun r=>_h (fun c2=>(rLen:ℝ)*f (c2*r*c1⁻¹)) (p0 :: p1 :: t1)) R =
     (rLen:ℝ)*_h (fun r=>_h (fun c2=>f (c2*r*c1⁻¹)) (p0 :: p1 :: t1)) R:=fun c1=>by
     rw [←hlin];congr 1;ext r;exact hlin (p0 :: p1 :: t1) (rLen:ℝ) _
    simp_rw [h1,hlin,mul_assoc]
 let wsF:List (Fin 2 × (Fin 6 → ℤ)):=ws.map fun (t,w)=>(Fin.ofNat 2 t,w.toVec)
 let G (i j:Nat):ℝ:=
  _h (fun g=>_an F (wsF.getD i (0,0)).1 (wsF.getD j (0,0)).1
   (wsF.getD i (0,0)).2 ((wsF.getD j (0,0)).2∘g)) wg
 have hG_symm:∀ i j:Nat,G j i=G i j:=by
  intro i j
  dsimp only [G]
  rw [hwg_eq_y,hwg_eq_y,sum_comm]
  refine sum_congr rfl fun p₁ _=>sum_congr rfl fun p₂ _=>?_
  set g₁:=(yList.getD p₁ (1,0)).1
  set g₂:=(yList.getD p₂ (1,0)).1
  have hperm:=_ed F (wsF.getD j (0,0)).1 (wsF.getD i (0,0)).1
   (wsF.getD j (0,0)).2 ((wsF.getD i (0,0)).2∘⇑(g₁*g₂⁻¹)) (g₂*g₁⁻¹)
  have hcomp:((wsF.getD i (0,0)).2∘⇑(g₁*g₂⁻¹))∘⇑(g₂*g₁⁻¹)=(wsF.getD i (0,0)).2:=by
   ext k;simp [Function.comp_apply,Equiv.Perm.mul_apply]
  rw [hcomp] at hperm
  rw [←hperm,_gk];ring
 let yys:=_be (fun (_,w)=>_bX w [] wg) ws
 let tcols:=_fe ws cols
 have hyys_len:yys.length=ws.length:=by simp [yys,_eX]
 have htcols_len:tcols.length=ws.length:=_fd ws cols hws_len
 have hinner_eval:∀ (i start:Nat) (isDiag:Bool) (stk:List KV2),
  i < ws.length → start ≤ ws.length → (isDiag=true → start=i) →
  let φ0:=fun wjPack=>_t F (Nat.add (Nat.mul (_aa (ws.getD i (0,N6.zero)).2 (N6.unpack wjPack)) 4) (Nat.mul (ws.getD i (0,N6.zero)).1 2))
  let φ1:=fun wjPack=>_t F (Nat.add (Nat.add (Nat.mul (_aa (ws.getD i (0,N6.zero)).2 (N6.unpack wjPack)) 4) (Nat.mul (ws.getD i (0,N6.zero)).1 2)) 1)
  _A φ0 φ1 (_ce (cols.getD i []) stk isDiag (tcols.drop start) (yys.drop start)) =
  (stk.map (_A φ0 φ1)).sum +
  ∑j∈(range ws.length).filter (fun j=>start ≤ j),
   (if isDiag=true ∧ j=start then (1:ℝ) else 2) *
   (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j:=by
  intro i start isDiag stk hi hst hdiag
  have hi_ok:=hws_ok (ws[i]'hi) (List.getElem_mem hi)
  have hwi_get:ws.getD i (0,N6.zero)=ws[i]'hi:=getD_eq_getElem _ _ hi
  have hti_lt:(ws[i]'hi).1 ≤ 1:=hi_ok.1
  have hwi_b:(ws[i]'hi).2.inBounds=true:=hi_ok.2
  have hti_fin:(Fin.ofNat 2 (ws[i]'hi).1).val=(ws[i]'hi).1:=by simp;omega
  have hwsF_i:wsF.getD i (0,0)=(Fin.ofNat 2 (ws[i]'hi).1,(ws[i]'hi).2.toVec):=by
   rw [getD_eq_getElem _ _ (by simp [wsF];exact hi)];simp [wsF]
  generalize hrem:ws.length - start=rem
  induction rem generalizing start isDiag stk with
  | zero=>
   have hge:ws.length ≤ start:=by omega
   rw [List.drop_eq_nil_of_le (by rw [htcols_len];omega),List.drop_eq_nil_of_le (by rw [hyys_len];omega)]
   simp only [_ce,_cO,_A,zero_add]
   have hsum0:(∑j∈(range ws.length).filter (fun j=>start ≤ j),
    (if isDiag=true ∧ j=start then (1:ℝ) else 2) *
    (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j)=0:=by
    refine sum_eq_zero fun j hj=>?_
    simp only [Finset.mem_filter,Finset.mem_range] at hj;omega
   rw [hsum0,add_zero]
  | succ k ih=>
   have hlt:start < ws.length:=by omega
   have htdrop:tcols.drop start=tcols[start]'(by rw [htcols_len];exact hlt) :: tcols.drop (start+1):=
    List.drop_eq_getElem_cons (by rw [htcols_len];exact hlt)
   have hydrop:yys.drop start=yys[start]'(by rw [hyys_len];exact hlt) :: yys.drop (start+1):=
    List.drop_eq_getElem_cons (by rw [hyys_len];exact hlt)
   have htc_el:tcols[start]'(by rw [htcols_len];exact hlt)=((ws[start]'hlt).1,cols[start]'(by omega)):=
    _eR ws cols hws_len start hlt
   rw [htdrop,hydrop,htc_el]
   dsimp only [_ce]
   rw [ih (start+1) false _ (by omega) (by intro h;cases h) (by omega)]
   have hfilt:(range ws.length).filter (fun j=>start ≤ j) =
    insert start ((range ws.length).filter (fun j=>start+1 ≤ j)):=by
    ext j;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert];omega
   rw [hfilt,sum_insert (by simp)]
   have htail:∑j∈(range ws.length).filter (fun j=>start+1 ≤ j),
    (if false=true ∧ j=start+1 then (1:ℝ) else 2) *
    (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j =
    ∑j∈(range ws.length).filter (fun j=>start+1 ≤ j),
     (if isDiag=true ∧ j=start then (1:ℝ) else 2) *
     (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j:=by
    refine sum_congr rfl fun j hj=>?_
    simp only [Finset.mem_filter,Finset.mem_range] at hj
    have hne:j ≠ start:=by omega
    simp [hne]
   rw [htail]
   have hj_ok:=hws_ok (ws[start]'hlt) (List.getElem_mem hlt)
   have htj_le:(ws[start]'hlt).1 ≤ 1:=hj_ok.1
   have htj_fin:(Fin.ofNat 2 (ws[start]'hlt).1).val=(ws[start]'hlt).1:=by simp;omega
   have hwsF_j:wsF.getD start (0,0)=(Fin.ofNat 2 (ws[start]'hlt).1,(ws[start]'hlt).2.toVec):=by
    rw [getD_eq_getElem _ _ (by simp [wsF];exact hlt)];simp [wsF]
   have hyys_j:yys[start]'(by rw [hyys_len];exact hlt)=_bX (ws[start]'hlt).2 [] wg:=by
    simp [yys,_eX]
   have hcol_j:cols.getD start []=cols[start]'(by omega):=getD_eq_getElem _ _ (by omega)
   have hGj:G i start=_h (fun g=>_an F (Fin.ofNat 2 (ws[i]'hi).1)
    (Fin.ofNat 2 (ws[start]'hlt).1) (ws[i]'hi).2.toVec ((ws[start]'hlt).2.toVec∘g)) wg:=by
    dsimp only [G];rw [hwsF_i,hwsF_j]
   rw [hyys_j,←hcol_j]
   set zij:=_dB (cols.getD i []) (cols.getD start []) ZN.zero
   set zij2:=match isDiag with | true=>zij | false=>ZN.scaleNat 2 zij
   have hzij2_real:zij2.toReal=(if isDiag=true then (1:ℝ) else 2)*zij.toReal:=by
    cases isDiag <;> simp [zij2,ZN.toReal_scaleNat]
   cases hz:zij2.isZero
   · dsimp only
     cases htj0:Nat.beq (ws[start]'hlt).1 0
     · dsimp only
       have htj1:(ws[start]'hlt).1=1:=by
        have:(ws[start]'hlt).1 ≠ 0:=fun h=>by rw [beq_eq.mpr h] at htj0;cases htj0
        omega
       have happ:=_cb F (Fin.ofNat 2 (ws[i]'hi).1) (Fin.ofNat 2 (ws[start]'hlt).1)
        (ws[i]'hi).2 (ws[start]'hlt).2 hwi_b hj_ok.2 wg [] hwg_perm
       have htj1f:(Fin.ofNat 2 (ws[start]'hlt).1).val=1:=htj_fin.trans htj1
       simp only [hti_fin,htj1f,map_nil,sum_nil,zero_add] at happ
       have happ':_e (fun wjPack=>_t F (Nat.add (Nat.add (Nat.mul (_aa (ws[i]'hi).2 (N6.unpack wjPack)) 4) (Nat.mul (ws[i]'hi).1 2)) 1))
        (_bX (ws[start]'hlt).2 [] wg)=G i start:=by
        rw [hGj,←happ];congr 1
       rw [_dj,_fq,hwi_get,happ',hzij2_real]
       simp only [and_true];ring
     · dsimp only
       have htj0':(ws[start]'hlt).1=0:=beq_eq.mp htj0
       have happ:=_cb F (Fin.ofNat 2 (ws[i]'hi).1) (Fin.ofNat 2 (ws[start]'hlt).1)
        (ws[i]'hi).2 (ws[start]'hlt).2 hwi_b hj_ok.2 wg [] hwg_perm
       have htj0f:(Fin.ofNat 2 (ws[start]'hlt).1).val=0:=htj_fin.trans htj0'
       simp only [hti_fin,htj0f,map_nil,sum_nil,zero_add] at happ
       have happ':_e (fun wjPack=>_t F (Nat.add (Nat.mul (_aa (ws[i]'hi).2 (N6.unpack wjPack)) 4) (Nat.mul (ws[i]'hi).1 2)))
        (_bX (ws[start]'hlt).2 [] wg)=G i start:=by
        rw [hGj,←happ];congr 1
       rw [_dj,_fr,hwi_get,happ',hzij2_real]
       simp only [and_true];ring
   · dsimp only
     have h0:=ZN.toReal_isZero hz
     rw [hzij2_real] at h0
     simp only [and_true];rw [h0,zero_mul,zero_add]
 have houter_eval:∀ (start:Nat) (stk:List KV),start ≤ ws.length →
  _e (_t F) (_cd stk (ws.drop start) (tcols.drop start) (yys.drop start)) =
  (stk.map (_e (_t F))).sum +
  ∑i∈(range ws.length).filter (fun i=>start ≤ i),
   ∑j∈(range ws.length).filter (fun j=>i ≤ j),
    (if j=i then (1:ℝ) else 2) *
    (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j:=by
  intro start stk hst
  generalize hrem:ws.length - start=rem
  induction rem generalizing start stk with
  | zero=>
   have hge:ws.length ≤ start:=by omega
   rw [List.drop_eq_nil_of_le hge]
   simp only [_cd,_Q,_e,zero_add]
   have hsum0:(∑i∈(range ws.length).filter (fun i=>start ≤ i),
    ∑j∈(range ws.length).filter (fun j=>i ≤ j),
     (if j=i then (1:ℝ) else 2) *
     (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j)=0:=by
    refine sum_eq_zero fun i hi=>?_
    simp only [Finset.mem_filter,Finset.mem_range] at hi;omega
   rw [hsum0,add_zero]
  | succ k ih=>
   have hlt:start < ws.length:=by omega
   have hdw:ws.drop start=ws[start]'hlt :: ws.drop (start+1):=List.drop_eq_getElem_cons hlt
   have hdt:tcols.drop start=tcols[start]'(by rw [htcols_len];exact hlt) :: tcols.drop (start+1):=
    List.drop_eq_getElem_cons (by rw [htcols_len];exact hlt)
   have hdy:yys.drop start=yys[start]'(by rw [hyys_len];exact hlt) :: yys.drop (start+1):=
    List.drop_eq_getElem_cons (by rw [hyys_len];exact hlt)
   have htc_el:tcols[start]'(by rw [htcols_len];exact hlt)=((ws[start]'hlt).1,cols[start]'(by omega)):=
    _eR ws cols hws_len start hlt
   rw [hdw,hdt,hdy,htc_el]
   dsimp only [_cd]
   rw [ih (start+1) _ (by omega) (by omega),_M,_cs]
   have hfilt:(range ws.length).filter (fun i=>start ≤ i) =
    insert start ((range ws.length).filter (fun i=>start+1 ≤ i)):=by
    ext i;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert];omega
   rw [hfilt,sum_insert (by simp)]
   have hcol_s:cols[start]'(by omega)=cols.getD start []:=(getD_eq_getElem _ _ (by omega)).symm
   have hws_s:ws[start]'hlt=ws.getD start (0,N6.zero):=(getD_eq_getElem _ _ hlt).symm
   have hre:((ws[start]'hlt).1,cols[start]'(by omega)) :: tcols.drop (start+1)=tcols.drop start:=by
    rw [hdt,htc_el]
   have hrey:yys[start]'(by rw [hyys_len];exact hlt) :: yys.drop (start+1)=yys.drop start:=hdy.symm
   rw [hre,hrey,hcol_s,hws_s,hinner_eval start start true [] hlt (le_of_lt hlt) (fun _=>rfl)]
   simp only [map_nil,sum_nil,zero_add,true_and]
   ring
 have hblock_eq:_e (_t F) (_eh rLen R C ws cols) =
  ∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>i ≤ j),
   (if j=i then (1:ℝ) else 2) *
   (_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j:=by
  have h0:=houter_eval 0 [] (Nat.zero_le _)
  simp only [List.drop_zero,map_nil,sum_nil,zero_add] at h0
  have hf:(range ws.length).filter (fun i=>0 ≤ i)=range ws.length:=by ext i;simp
  rw [hf] at h0
  exact h0
 rw [hblock_eq]
 let M (i j:Nat):ℝ:=(_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j
 have hM_symm:∀ i j:Nat,i < ws.length → j < ws.length → M j i=M i j:=by
  intro i j hi hj
  have hci:(cols.getD i []).length=nVecs:=by
   rw [getD_eq_getElem _ _ (by omega)];exact hcols_len _ (List.getElem_mem (by omega))
  have hcj:(cols.getD j []).length=nVecs:=by
   rw [getD_eq_getElem _ _ (by omega)];exact hcols_len _ (List.getElem_mem (by omega))
  dsimp only [M]
  rw [_dJ _ _ _ (hci.trans hcj.symm),_dJ _ _ _ (hcj.trans hci.symm),
   hci,hcj,hG_symm i j,ZN.toReal_zero,zero_add,zero_add]
  congr 1;refine sum_congr rfl fun v _=>mul_comm _ _
 have htri:(∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>i ≤ j),
  (if j=i then (1:ℝ) else 2)*M i j) =
  ∑i∈range ws.length,∑j∈range ws.length,M i j:=by
  have hsplit:∀ i∈range ws.length,
   (∑j∈range ws.length,M i j) =
   (∑j∈(range ws.length).filter (fun j=>i ≤ j),M i j) +
   (∑j∈(range ws.length).filter (fun j=>j < i),M i j):=by
   intro i _
   rw [←Finset.sum_filter_add_sum_filter_not (range ws.length) (fun j=>i ≤ j)]
   congr 1;refine sum_congr ?_ (fun _ _=>rfl)
   ext j;simp only [Finset.mem_filter,Finset.mem_range,not_le]
  rw [sum_congr rfl hsplit,sum_add_distrib]
  have hlower:(∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>j < i),M i j) =
   ∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>i < j),M i j:=by
   calc (∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>j < i),M i j)
       = ∑i∈range ws.length,∑j∈range ws.length,if j < i then M i j else 0:=by
         refine sum_congr rfl fun i _=>sum_filter _ _
     _ = ∑j∈range ws.length,∑i∈range ws.length,if j < i then M i j else 0:=sum_comm
     _ = ∑j∈range ws.length,∑i∈range ws.length,if j < i then M j i else 0:=by
         refine sum_congr rfl fun j hj=>sum_congr rfl fun i hi=>?_
         split_ifs
         · exact hM_symm j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)
         · rfl
     _ = ∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>i < j),M i j:=by
         refine sum_congr rfl fun i _=>(sum_filter _ _).symm
  rw [hlower,←sum_add_distrib]
  refine sum_congr rfl fun i _=>?_
  rw [sum_filter (p:=fun j=>i < j),
   sum_filter (p:=fun j=>i ≤ j),
   sum_filter (p:=fun j=>i ≤ j),
   ←sum_add_distrib]
  refine sum_congr rfl fun j _=>?_
  by_cases h1:i ≤ j
  · by_cases h2:j=i
    · subst h2;simp
    · have hlt:i < j:=by omega
      simp [h1,h2,hlt];ring
  · have hlt:¬ i < j:=by omega
    simp [h1,hlt]
 have hgoal_eq:(∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>i ≤ j),
  (if j=i then (1:ℝ) else 2)*(_dB (cols.getD i []) (cols.getD j []) ZN.zero).toReal*G i j) =
  ∑i∈range ws.length,∑j∈(range ws.length).filter (fun j=>i ≤ j),
   (if j=i then (1:ℝ) else 2)*M i j:=by
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by dsimp only [M];ring
 rw [hgoal_eq,htri]
 have hexp_v:(∑i∈range ws.length,∑j∈range ws.length,M i j) =
  ∑v∈range nVecs,
   ∑i∈range wsF.length,∑j∈range wsF.length,
    ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD i 0) *
    ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD j 0) *
    ∑p₁∈range yList.length,∑p₂∈range yList.length,
     let g₁:=(yList.getD p₁ (1,0)).1;let y₁:=(yList.getD p₁ (1,0)).2
     let g₂:=(yList.getD p₂ (1,0)).1;let y₂:=(yList.getD p₂ (1,0)).2
     let wi:=wsF.getD i (0,0);let wj:=wsF.getD j (0,0)
     (y₁*y₂)*_an F wi.1 wj.1 wi.2 (wj.2∘⇑(g₂*g₁⁻¹)):=by
  have hterm:∀ i∈range ws.length,∀ j∈range ws.length,
   M i j=∑v∈range nVecs,
    ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD i 0) *
    ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD j 0)*G i j:=by
   intro i hi j hj
   have hi':=Finset.mem_range.mp hi;have hj':=Finset.mem_range.mp hj
   have hci:(cols.getD i []).length=nVecs:=by
    rw [getD_eq_getElem _ _ (by omega)];exact hcols_len _ (List.getElem_mem (by omega))
   have hcj:(cols.getD j []).length=nVecs:=by
    rw [getD_eq_getElem _ _ (by omega)];exact hcols_len _ (List.getElem_mem (by omega))
   dsimp only [M]
   rw [_dJ _ _ _ (hci.trans hcj.symm),hci,ZN.toReal_zero,zero_add,sum_mul]
   refine sum_congr rfl fun v _=>?_
   have hmi:(cols.map fun col=>(col.getD v ZN.zero).toReal).getD i 0 =
    ((cols.getD i []).getD v ZN.zero).toReal:=by
    rw [getD_eq_getElem (cols.map fun col=>(col.getD v ZN.zero).toReal) 0 (by rw [List.length_map];omega),
     List.getElem_map,getD_eq_getElem cols [] (by omega)]
   have hmj:(cols.map fun col=>(col.getD v ZN.zero).toReal).getD j 0 =
    ((cols.getD j []).getD v ZN.zero).toReal:=by
    rw [getD_eq_getElem (cols.map fun col=>(col.getD v ZN.zero).toReal) 0 (by rw [List.length_map];omega),
     List.getElem_map,getD_eq_getElem cols [] (by omega)]
   rw [hmi,hmj]
  rw [sum_congr rfl (fun i hi=>sum_congr rfl (fun j hj=>hterm i hi j hj))]
  have hswap1:(∑i∈range ws.length,∑j∈range ws.length,∑v∈range nVecs,
   ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD i 0) *
   ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD j 0)*G i j) =
   ∑v∈range nVecs,∑i∈range ws.length,∑j∈range ws.length,
    ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD i 0) *
    ((cols.map fun col=>(col.getD v ZN.zero).toReal).getD j 0)*G i j:=by
   calc _ = ∑i∈range ws.length,∑v∈range nVecs,∑j∈range ws.length,_:=
           sum_congr rfl fun i _=>sum_comm
     _ = _:=sum_comm
  rw [hswap1]
  have hwsF_len:wsF.length=ws.length:=by simp [wsF]
  rw [hwsF_len]
  refine sum_congr rfl fun v _=>sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
  congr 1;exact hwg_eq_y _
 rw [hexp_v]
 exact sum_nonneg fun v _=>_ff F yList wsF _
lemma _eq (F:MUBFamily) (k:Nat) (c:ZN)
 (hok:(_bS k c).1=true) :
 _f F (_bS k c).2=c.toReal*_t F k:=by
 dsimp only [_bS] at hok ⊢
 simp only [and_eq_true] at hok
 rcases hok with ⟨⟨⟨⟨hwi,hwj⟩,hbi⟩,hbj⟩,hsafe⟩
 set tt:=Nat.mod k 4
 set ti:=Nat.div tt 2
 set tj:=Nat.mod tt 2
 set b0:=Nat.div k 4
 set p0:=Nat.mod b0 256
 set p1:=Nat.mod (Nat.div b0 256) 256
 set p2:=Nat.mod (Nat.div b0 65536) 256
 set p3:=Nat.mod (Nat.div b0 16777216) 256
 set p4:=Nat.mod (Nat.div b0 4294967296) 256
 set p5:=Nat.div b0 1099511627776
 set wi:N6:=⟨Nat.mod p0 16,Nat.mod p1 16,Nat.mod p2 16,Nat.mod p3 16,Nat.mod p4 16,Nat.mod p5 16⟩
 set wj:N6:=⟨Nat.div p0 16,Nat.div p1 16,Nat.div p2 16,Nat.div p3 16,Nat.div p4 16,Nat.div p5 16⟩
 have hti_lt:ti < 2:=by dsimp [ti,tt];simp only [_dq,_aF];omega
 have htj_lt:tj < 2:=by dsimp [tj,tt];simp only [_aF];omega
 have hb_b:wj.neg.inBounds=true:=N6.inBounds_neg hwj
 have hb_bal:wj.neg.isBal=true:=N6.isBal_neg hwj hbj
 have hch_b:(wi.add wj.neg).neg.inBounds=true:=N6.inBounds_neg (N6.inBounds_add hsafe)
 have hch_bal:(wi.add wj.neg).neg.isBal=true:=
  N6.isBal_neg (N6.inBounds_add hsafe) (N6.isBal_add hsafe hbi hb_bal)
 have hb_vec:wj.neg.toVec=-wj.toVec:=N6.toVec_neg hwj
 have hch_vec:(wi.add wj.neg).neg.toVec=-(wi.toVec+(-wj.toVec)):=by
  rw [N6.toVec_neg (N6.inBounds_add hsafe),N6.toVec_add hsafe,hb_vec]
 have hsum:N6.sum3Zero wi wj.neg (wi.add wj.neg).neg=true:=N6.sum3Zero_of_toVec (by
  rw [hb_vec,hch_vec];ext m;simp)
 have heq_m:=_fp F (Fin.ofNat 2 ti) (Fin.ofNat 2 tj) wi.toVec wj.toVec
 have hti_cases:ti=0 ∨ ti=1:=by omega
 have htj_cases:tj=0 ∨ tj=1:=by omega
 have h0f:Fin.ofNat 2 0=(0:Fin 2):=rfl
 have h1f:Fin.ofNat 2 1=(1:Fin 2):=rfl
 change _f F _ = c.toReal*_an F (Fin.ofNat 2 ti) (Fin.ofNat 2 tj) wi.toVec wj.toVec
 rcases hti_cases with hti0 | hti1 <;> rcases htj_cases with htj0 | htj1
 · rw [hti0,htj0] at heq_m ⊢
   simp only [show Nat.beq 0 0=true from rfl,Bool.true_or]
   have he:=_H F 0 0 0 hwi hb_b hch_b hbi hb_bal hch_bal hsum (ZN.scaleNat 5 c)
   simp only [Fin.val_zero] at he
   rw [he,hb_vec,hch_vec,heq_m,h0f]
   simp [ZN.toReal_scaleNat];ring
 · rw [hti0,htj1] at heq_m ⊢
   simp only [show Nat.beq 0 0=true from rfl,Bool.true_or]
   have he:=_H F 0 1 0 hwi hb_b hch_b hbi hb_bal hch_bal hsum (ZN.scaleNat 5 c)
   simp only [Fin.val_zero,Fin.val_one] at he
   rw [he,hb_vec,hch_vec,heq_m,h0f,h1f]
   simp [ZN.toReal_scaleNat];ring
 · rw [hti1,htj0] at heq_m ⊢
   simp only [show Nat.beq 1 0=false from rfl,show Nat.beq 0 0=true from rfl,Bool.false_or]
   have he:=_H F 1 0 0 hwi hb_b hch_b hbi hb_bal hch_bal hsum (ZN.scaleNat 5 c)
   simp only [Fin.val_zero,Fin.val_one] at he
   rw [he,hb_vec,hch_vec,heq_m,h0f,h1f]
   simp [ZN.toReal_scaleNat];ring
 · rw [hti1,htj1] at heq_m ⊢
   simp only [show Nat.beq 1 0=false from rfl,Bool.false_or]
   set ch:=(wi.add wj.neg).neg
   cases hoc1:Nat.beq ch.ord 1
   · dsimp only
     set gcPair:=match Nat.beq ch.ord 0 with | true=>(0,0) | false=>_aX ch.ord ch
     rw [_N]
     have he1:=_al F 1 1 0 hwi hb_b hch_b hbi hb_bal hch_bal hsum ch.ord gcPair.1 gcPair.2 rfl c
     have he2:=_al F 1 2 0 hwi hb_b hch_b hbi hb_bal hch_bal hsum ch.ord gcPair.1 gcPair.2 rfl (ZN.scaleNat 4 c)
     simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at he1 he2
     rw [he1,he2,hb_vec,hch_vec,heq_m,h1f]
     simp [ZN.toReal_scaleNat];ring
   · dsimp only
     have hord1:_bf ch.toVec=1:=by rw [←N6.ord_sound,beq_eq.mp hoc1];rfl
     have h0_1:_j F [(1,wi.toVec),(1,-wj.toVec),(0,ch.toVec)]=0:=by
      have hp:([((1:Fin 6),wi.toVec),(1,-wj.toVec),(0,ch.toVec)]).Perm [(0,ch.toVec),(1,wi.toVec),(1,-wj.toVec)]:=
       (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
      rw [_g F hp];exact _aY F 0 _ _ (N6.isBal_sound hch_bal) hord1
     have h0_2:_j F [(1,wi.toVec),(2,-wj.toVec),(0,ch.toVec)]=0:=by
      have hp:([((1:Fin 6),wi.toVec),(2,-wj.toVec),(0,ch.toVec)]).Perm [(0,ch.toVec),(1,wi.toVec),(2,-wj.toVec)]:=
       (List.Perm.cons _ (swap _ _ _)).trans (swap _ _ _)
      rw [_g F hp];exact _aY F 0 _ _ (N6.isBal_sound hch_bal) hord1
     rw [hch_vec] at h0_1 h0_2
     rw [heq_m,h1f]
     simp only [Fin.isValue,show (1:Fin 2) ≠ 0 from by decide,false_and,and_false,ite_false,
      h0_1,h0_2,mul_zero,add_zero,_f,_e]
def _fX (u:Nat):ZN:=
 match Nat.beq (Nat.mod u 2) 0 with | true=>⟨Nat.div u 2,0⟩ | false=>⟨0,Nat.div u 2⟩
def _er (xs:List (Nat × Nat)):List (N6 × ZN):=
 _be (fun (k,u)=>(N6.unpack k,_fX u)) xs
def _fY (xs:List (Nat × Nat)):List (Nat × N6):=
 _be (fun (t,w)=>(t,N6.unpack w)) xs
def _fJ (xs:List (List Nat)):List (List ZN):=
 _be (fun col=>_be _fX col) xs
def _aD {α:Type} (f:α → Bool × KV) (okAcc:Bool) (stk:List KV):List α → Bool × KV
 | []=>(okAcc,_aH .nil stk)
 | x :: xs=>
  match f x with
  | (ok,ys)=>_aD f (okAcc&&ok) (_aC ys stk) xs
def _F (f:Nat → ZN → Bool × KV) (okAcc:Bool) (stk:List KV):KV → Bool × KV
 | .nil=>(okAcc,_aH .nil stk)
 | .cons k p n xs=>
  match f k ⟨p,n⟩ with
  | (ok,ys)=>_F f (okAcc&&ok) (_aC ys stk) xs
lemma _bB {α:Type} (φ:Nat → ℝ) (f:α → Bool × KV) :
 ∀ (xs:List α) (okAcc:Bool) (stk:List KV),
  (_aD f okAcc stk xs).1=true →
  okAcc=true ∧ (∀ x∈xs,(f x).1=true) ∧
  _e φ (_aD f okAcc stk xs).2 =
   (stk.map (_e φ)).sum+(xs.map (fun x=>_e φ (f x).2)).sum
 | [],okAcc,stk,hok=>by
  dsimp only [_aD] at hok ⊢
  exact ⟨hok,(fun _ h=>by cases h),by simp [_Q,_e]⟩
 | x :: xs,okAcc,stk,hok=>by
  dsimp only [_aD] at hok ⊢
  rcases _bB φ f xs (okAcc&&(f x).1) (_aC (f x).2 stk) hok with ⟨hok',hall,heq⟩
  rw [and_eq_true] at hok'
  refine ⟨hok'.1,fun y hy=>?_,?_⟩
  · simp only [mem_cons] at hy
    rcases hy with rfl | hy';exact hok'.2;exact hall y hy'
  · rw [heq,_M];simp only [map_cons,sum_cons];ring
lemma _ay (F:MUBFamily) (f:Nat → ZN → Bool × KV)
 (φ:Nat → ℝ)
 (hf:∀ k v,(f k v).1=true → _f F (f k v).2=v.toReal*φ k) :
 ∀ (xs:KV) (okAcc:Bool) (stk:List KV),
  (_F f okAcc stk xs).1=true →
  okAcc=true ∧
  _f F (_F f okAcc stk xs).2 =
   (stk.map (_f F)).sum+_e φ xs
 | .nil,okAcc,stk,hok=>by
  dsimp only [_F] at hok ⊢
  exact ⟨hok,by rw [_bQ];simp [_f,_e]⟩
 | .cons k p n xs,okAcc,stk,hok=>by
  dsimp only [_F] at hok ⊢
  rcases _ay F f φ hf xs (okAcc&&(f k ⟨p,n⟩).1) (_aC (f k ⟨p,n⟩).2 stk) hok with ⟨hok',heq⟩
  rw [and_eq_true] at hok'
  refine ⟨hok'.1,?_⟩
  rw [heq,show ((_aC (f k ⟨p,n⟩).2 stk).map (_f F)).sum=_f F (f k ⟨p,n⟩).2+(stk.map (_f F)).sum from
   _M (_n F) _ _,hf k ⟨p,n⟩ hok'.2,_z];ring
def _eG:KV → Nat → Nat
 | .nil,acc=>acc
 | .cons _ p n rest,acc=>
  let ab:=match Nat.ble p n with | true=>Nat.sub n p | false=>Nat.sub p n
  _eG rest (Nat.add acc ab)
lemma _dI (F:MUBFamily) :
 ∀ (xs:KV) (acc:Nat),_f F xs+(acc:ℝ) ≤ (_eG xs acc:ℝ)
 | .nil,acc=>by simp [_eG,_f,_e]
 | .cons k p n rest,acc=>by
  dsimp only [_eG]
  set ab:=match Nat.ble p n with | true=>Nat.sub n p | false=>Nat.sub p n
  have hab:ab=(ZN.mk p n).abs:=rfl
  have ih:=_dI F rest (Nat.add acc ab)
  have hbound:(ZN.mk p n).toReal*_n F k ≤ (ab:ℝ):=by
   rw [hab]
   calc (ZN.mk p n).toReal*_n F k ≤ |(ZN.mk p n).toReal*_n F k|:=le_abs_self _
     _ = |(ZN.mk p n).toReal| * |_n F k|:=abs_mul _ _
     _ ≤ |(ZN.mk p n).toReal| * 1:=mul_le_mul_of_nonneg_left (_dC F k) (abs_nonneg _)
     _ = ((ZN.mk p n).abs:ℝ):=by rw [mul_one,ZN.abs_toReal]
  simp only [_bR,_C,Nat.cast_add] at ih ⊢
  linarith
def _fa:Nat → Nat → Nat → List Nat → List Nat
 | 0,_,_,acc=>acc
 | fuel+1,w,cur,acc=>
  let d:=Nat.mod w 16
  let w':=Nat.div w 16
  match Nat.beq d 15 with
  | true=>_fa fuel w' 0 (cur :: acc)
  | false=>_fa fuel w' (Nat.add (Nat.mul cur 15) d) acc
def _I:List (Nat × Nat) → List Nat
 | []=>[]
 | (f,w) :: rs=>_fa f w 0 (_I rs)
def _B (sc prevK:Nat):List Nat → KV
 | dk :: u :: rest=>
  let k:=Nat.add prevK dk
  let z:=_fX u
  .cons k (Nat.mul sc z.p) (Nat.mul sc z.n) (_B sc k rest)
 | _=>.nil
def _K (f:Nat → ZN → Bool × KV) (prevK:Nat) (okAcc:Bool) (stk:List KV):List Nat → Bool × KV
 | dk :: u :: rest=>
  let k:=Nat.add prevK dk
  match f k (_fX u) with
  | (ok,ys)=>_K f k (okAcc&&ok) (_aC ys stk) rest
 | _=>(okAcc,_aH .nil stk)
lemma _ah (F:MUBFamily) (f:Nat → ZN → Bool × KV)
 (hf:∀ k v,(f k v).1=true → _f F (f k v).2=0) :
 ∀ (xs:List Nat) (prevK:Nat) (okAcc:Bool) (stk:List KV),
  (_K f prevK okAcc stk xs).1=true →
  okAcc=true ∧ _f F (_K f prevK okAcc stk xs).2=(stk.map (_f F)).sum
 | [],_,okAcc,stk,hok=>by
  dsimp only [_K] at hok ⊢
  exact ⟨hok,by rw [_bQ];simp [_f,_e]⟩
 | [_],_,okAcc,stk,hok=>by
  dsimp only [_K] at hok ⊢
  exact ⟨hok,by rw [_bQ];simp [_f,_e]⟩
 | dk :: u :: rest,prevK,okAcc,stk,hok=>by
  dsimp only [_K] at hok ⊢
  set k:=Nat.add prevK dk
  rcases _ah F f hf rest k (okAcc&&(f k (_fX u)).1) (_aC (f k (_fX u)).2 stk) hok with ⟨hok',heq⟩
  rw [and_eq_true] at hok'
  refine ⟨hok'.1,?_⟩
  rw [heq,show ((_aC (f k (_fX u)).2 stk).map (_f F)).sum=_f F (f k (_fX u)).2+(stk.map (_f F)).sum from
   _M (_n F) _ _,hf k (_fX u) hok'.2,zero_add]
def checkStageQ
 (qBlocks:List (Nat × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat) × List (List Nat)))
 (qMixB15:List (Nat × Nat)):Bool:=
 match _aD (fun (rLen,R,C,ws,cols)=>
  let Rp:=_er R;let Cp:=_er C;let wsp:=_fY ws;let colsp:=_fJ cols
  (_fK rLen Rp Cp wsp colsp,_eh rLen Rp Cp wsp colsp)) true [] qBlocks with
 | (okQBlk,qRaw)=>
  match _F _bS true [] qRaw with
  | (okQPair,qMixRaw)=>
   okQBlk&&okQPair&&_fS qMixRaw (_B 4 0 (_I qMixB15))
def checkStageSC (sB15 cB15 scB15:List (Nat × Nat)):Bool:=
 match _K _cq 0 true [] (_I sB15) with
 | (okS,sRaw)=>
  match _K _cv 0 true [] (_I cB15) with
  | (okC,cRaw)=>
   okS&&okC&&_fS (_s sRaw cRaw) (_B 1 0 (_I scB15))
def checkStageMid (qMB15 scB15 pB15 p0B15:List (Nat × Nat)) (l1Mix:Nat):Bool:=
 match _K _cr 0 true [] (_I pB15) with
 | (okP,pRaw)=>
  let rawMix:=_s (_aT 17280 (_B 4 0 (_I qMB15))) (_aT 34560000000 (_B 1 0 (_I scB15)))
  match _F _as true [] rawMix with
  | (okS1,mix1)=>
   match _F _as true [] mix1 with
   | (okS2,mix2)=>
    match _F _bD true [] mix2 with
    | (okR,repM)=>
     match _bs (_s repM (_aT 34560000000 pRaw)) with
     | (mixOnly,p0)=>
      okP&&okS1&&okS2&&okR&&Nat.beq (_eG mixOnly 0) l1Mix&&_fS p0 (_B 384 0 (_I p0B15))
def checkStageSw (p0B15:List (Nat × Nat)) (l1Mix:Nat):Bool:=
 match _ai (_B 384 0 (_I p0B15)) with
 | (okP0,fx0,p1)=>
  match _ai p1 with
  | (okP1,fx1,p2)=>
   match _ai p2 with
   | (okP2,fx2,p3)=>
    match _ai p3 with
    | (okP3,fx3,p4)=>
     match _ai p4 with
     | (okP4,fx4,p5)=>
      match _ai p5 with
      | (okP5,fx5,p6)=>
       match _ai p6 with
       | (okP6,fx6,p7)=>
        okP0&&okP1&&okP2&&okP3&&okP4&&okP5&&okP6 &&
         _bT (_aH .nil [fx0,fx1,fx2,fx3,fx4,fx5,fx6,p7]) ZN.zero l1Mix
theorem no_mub_family (F:MUBFamily)
 (qBlocks:List (Nat × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat) × List (List Nat)))
 (sB15 cB15 pB15 qMB15 scB15 p0B15:List (Nat × Nat)) (l1Mix:Nat)
 (hQ:checkStageQ qBlocks qMB15=true)
 (hSC:checkStageSC sB15 cB15 scB15=true)
 (hMid:checkStageMid qMB15 scB15 pB15 p0B15 l1Mix=true)
 (hSw:checkStageSw p0B15 l1Mix=true):False:=by
 have hqMix_nn:0 ≤ _f F (_B 4 0 (_I qMB15)):=by
  unfold checkStageQ at hQ
  split at hQ;rename_i okQBlk qRaw hqBlk_eq
  split at hQ;rename_i okQPair qMixRaw hqPair_eq
  simp only [and_eq_true] at hQ
  rcases hQ with ⟨⟨okQBlkT,okQPairT⟩,hqEq⟩
  have hqRaw_nn:0 ≤ _e (_t F) qRaw:=by
   have hspec:=_bB (_t F) _ qBlocks true [] (by rw [hqBlk_eq];exact okQBlkT)
   rw [hqBlk_eq] at hspec
   simp only [map_nil,sum_nil,zero_add] at hspec
   rw [hspec.2.2]
   refine List.sum_nonneg fun x hx=>?_
   rw [mem_map] at hx
   rcases hx with ⟨⟨rLen,R,C,ws,cols⟩,hmem,rfl⟩
   exact _df F rLen _ _ _ _ (hspec.2.1 (rLen,R,C,ws,cols) hmem)
  have hspec:=_ay F _bS (_t F) (_eq F) qRaw true []
   (by rw [hqPair_eq];exact okQPairT)
  rw [hqPair_eq] at hspec
  simp only [map_nil,sum_nil,zero_add] at hspec
  rw [←_dw hqEq,hspec.2]
  exact hqRaw_nn
 have hsc0:_f F (_B 1 0 (_I scB15))=0:=by
  unfold checkStageSC at hSC
  split at hSC;rename_i okS sRaw hS_eq
  split at hSC;rename_i okC cRaw hC_eq
  simp only [and_eq_true] at hSC
  rcases hSC with ⟨⟨okST,okCT⟩,hscEq⟩
  have hs0:_f F sRaw=0:=by
   have hspec:=_ah F _cq (_eO F) (_I sB15) 0 true []
    (by rw [hS_eq];exact okST)
   rw [hS_eq] at hspec;simpa using hspec.2
  have hc0:_f F cRaw=0:=by
   have hspec:=_ah F _cv (_eQ F) (_I cB15) 0 true []
    (by rw [hC_eq];exact okCT)
   rw [hC_eq] at hspec;simpa using hspec.2
  rw [←_dw hscEq,_N,hs0,hc0,add_zero]
 have hmid_ineq:0 ≤ (l1Mix:ℝ)+_f F (_B 384 0 (_I p0B15)):=by
  unfold checkStageMid at hMid
  split at hMid;rename_i okP pRaw hP_eq
  set rawMix:=_s (_aT 17280 (_B 4 0 (_I qMB15))) (_aT 34560000000 (_B 1 0 (_I scB15)))
  have hMid':(match _F _as true [] rawMix with
   | (okS1,mix1)=>match _F _as true [] mix1 with
   | (okS2,mix2)=>match _F _bD true [] mix2 with
   | (okR,repM)=>match _bs (_s repM (_aT 34560000000 pRaw)) with
   | (mixOnly,p0)=>
    okP&&okS1&&okS2&&okR&&Nat.beq (_eG mixOnly 0) l1Mix&&_fS p0 (_B 384 0 (_I p0B15)))=true:=hMid
  split at hMid';rename_i okS1 mix1 hS1_eq
  split at hMid';rename_i okS2 mix2 hS2_eq
  split at hMid';rename_i okR repM hR_eq
  split at hMid';rename_i mixOnly p0 hsp_eq
  simp only [and_eq_true] at hMid'
  rcases hMid' with ⟨⟨⟨⟨⟨okPT,okS1T⟩,okS2T⟩,okRT⟩,hl1Eq⟩,hp0Eq⟩
  have hp0:_f F pRaw=0:=by
   have hspec:=_ah F _cr (_eP F) (_I pB15) 0 true []
    (by rw [hP_eq];exact okPT)
   rw [hP_eq] at hspec;simpa using hspec.2
  have hraw:0 ≤ _f F rawMix:=by
   dsimp only [rawMix]
   rw [_N,_cu,_cu,hsc0,mul_zero,add_zero]
   exact mul_nonneg (by positivity) hqMix_nn
  have hm1:_f F mix1=_f F rawMix:=by
   have hspec:=_ay F _as (_n F) (_ct F) rawMix true []
    (by rw [hS1_eq];exact okS1T)
   rw [hS1_eq] at hspec;simpa [_f] using hspec.2
  have hm2:_f F mix2=_f F mix1:=by
   have hspec:=_ay F _as (_n F) (_ct F) mix1 true []
    (by rw [hS2_eq];exact okS2T)
   rw [hS2_eq] at hspec;simpa [_f] using hspec.2
  have hrep:_f F repM=_f F mix2:=by
   have hspec:=_ay F _bD (_n F) (_eB F) mix2 true []
    (by rw [hR_eq];exact okRT)
   rw [hR_eq] at hspec;simpa [_f] using hspec.2
  have hsp:_f F mixOnly+_f F p0=_f F repM:=by
   have h:=_eN F (_s repM (_aT 34560000000 pRaw))
   rw [hsp_eq,_N,_cu,hp0,mul_zero,add_zero] at h
   exact h
  have hl1:_f F mixOnly ≤ (l1Mix:ℝ):=by
   have h:=_dI F mixOnly 0
   rw [beq_eq.mp hl1Eq] at h
   simpa using h
  rw [←_dw hp0Eq]
  linarith
 unfold checkStageSw at hSw
 split at hSw;rename_i okP0 fx0 p1 hP0_eq
 split at hSw;rename_i okP1 fx1 p2 hP1_eq
 split at hSw;rename_i okP2 fx2 p3 hP2_eq
 split at hSw;rename_i okP3 fx3 p4 hP3_eq
 split at hSw;rename_i okP4 fx4 p5 hP4_eq
 split at hSw;rename_i okP5 fx5 p6 hP5_eq
 split at hSw;rename_i okP6 fx6 p7 hP6_eq
 simp only [and_eq_true] at hSw
 rcases hSw with ⟨⟨⟨⟨⟨⟨⟨okP0T,okP1T⟩,okP2T⟩,okP3T⟩,okP4T⟩,okP5T⟩,okP6T⟩,hneg⟩
 have hp0_eq:_f F fx0+_f F p1=_f F (_B 384 0 (_I p0B15)):=by
  have h:=_ae F (_B 384 0 (_I p0B15)) (by rw [hP0_eq];exact okP0T);rwa [hP0_eq] at h
 have hp1_eq:_f F fx1+_f F p2=_f F p1:=by
  have h:=_ae F p1 (by rw [hP1_eq];exact okP1T);rwa [hP1_eq] at h
 have hp2_eq:_f F fx2+_f F p3=_f F p2:=by
  have h:=_ae F p2 (by rw [hP2_eq];exact okP2T);rwa [hP2_eq] at h
 have hp3_eq:_f F fx3+_f F p4=_f F p3:=by
  have h:=_ae F p3 (by rw [hP3_eq];exact okP3T);rwa [hP3_eq] at h
 have hp4_eq:_f F fx4+_f F p5=_f F p4:=by
  have h:=_ae F p4 (by rw [hP4_eq];exact okP4T);rwa [hP4_eq] at h
 have hp5_eq:_f F fx5+_f F p6=_f F p5:=by
  have h:=_ae F p5 (by rw [hP5_eq];exact okP5T);rwa [hP5_eq] at h
 have hp6_eq:_f F fx6+_f F p7=_f F p6:=by
  have h:=_ae F p6 (by rw [hP6_eq];exact okP6T);rwa [hP6_eq] at h
 have hlt:=_ao F (_aH .nil [fx0,fx1,fx2,fx3,fx4,fx5,fx6,p7]) ZN.zero l1Mix hneg
 rw [ZN.toReal_zero,zero_add,_bQ] at hlt
 simp only [_f,_e,map_cons,map_nil,sum_cons,sum_nil,zero_add,add_zero] at hlt
 change _f F fx0+(_f F fx1+(_f F fx2+(_f F fx3+(_f F fx4+(_f F fx5+(_f F fx6+_f F p7))))))+(l1Mix:ℝ) < 0 at hlt
 linarith
end Part3Cert
namespace Part3Cert
def qBlocksData:List (Nat×List (Nat×Nat)×List (Nat×Nat)×List (Nat×Nat)×List (List Nat)):=[(2,[(5517840,2),(4534800,2)],[(5517840,2),(5456400,3),(5514000,3),(5391120,2),(5448720,2),(5387280,3),(5517600,3),(5456160,2),(5509920,2),(5325600,3),(5444640,3),(5321760,2),(5513520,2),(5390640,3),(5509680,3),(5325360,2),(5379120,2),(5317680,3),(5448000,3),(5386560,2),(5444160,2),(5321280,3),(5378880,3),(5317440,2)],[(0,9004938),(1,10053513),(1,9070473),(0,10053513),(1,9004938)],[[349,13319],[7064,1195],[8437,26187],[516,3965],[6255,34380]]),(6,[(5517840,2),(4534800,2),(5456400,2),(3490320,2),(4411920,2),(3428880,2)],[(5517840,2),(5514000,3),(5517600,3),(5509920,2),(5513520,2),(5509680,3)],[(1,9869193),(0,8939403),(1,11036553),(0,8955273),(1,8939403),(0,6858633),(1,7841673),(0,11036553),(0,8951178),(1,9934473),(1,8955273),(1,8951178),(1,9987978),(0,8955783),(1,9999753),(1,6858633),(1,8951418),(0,6854538),(1,6854538),(0,8951433),(1,10053513)],[[1224,5914,660,755,5191,10051,26379,8371],[752,1055,400,821,3533,1481,1811,6834],[184,1934,1258,14379,20560,14439,31954,18137],[944,2025,349,5422,2056,4820,6269,319],[2992,530,4195,7598,8678,3988,27098,2243],[482,5130,171,6991,7083,20490,1528,13647],[561,1952,8729,1112,5582,3697,16001,9033],[892,2807,2327,5724,2909,7272,942,2988],[335,1786,2885,3210,4522,5342,8409,6241],[42,98,252,4408,22797,31711,19904,34905],[2810,2198,6189,2132,1871,23,1919,3223],[2139,1388,2587,1435,3091,910,6167,955],[898,950,3535,7123,15673,3389,8264,60080],[64,364,1292,3076,1405,12069,455,608],[971,763,9581,9824,5370,903,4668,7409],[1076,1344,5796,4664,6640,4413,27833,16869],[642,3257,1641,2603,4927,1557,7951,28571],[1344,1549,8512,370,6011,19000,5532,16827],[972,4523,6953,17787,3703,1996,18983,23719],[209,1173,846,5218,2360,4645,6051,3803],[1363,1992,2777,1946,11109,24618,20158,30007]]),(4,[(5517840,2),(4534800,2),(5514000,2),(4530960,2)],[(5517840,2),(3428880,3),(5387280,3),(3298320,2),(5517600,3),(3428640,2),(5321760,2),(3232800,3),(5386560,2),(3297600,3),(5321280,3),(3232320,2)],[(1,10913673),(0,10913673),(1,9865098),(0,10061193),(1,10061193),(1,10053513),(0,9865098),(1,6981513),(1,10057353),(0,7964553),(0,10061703)],[[14497,5722,28357],[11738,9782,3209],[9548,11829,43610],[2715,10429,2857],[6120,4374,20227],[12103,12999,12878],[6288,13258,16863],[6741,3891,10570],[8872,28253,38733],[86,10416,6760],[766,11520,3088]]),(24,[(5517840,2),(4534800,2),(5456400,2),(3490320,2),(4411920,2),(3428880,2),(5514000,2),(4530960,2),(5391120,2),(2442000,2),(4346640,2),(2380560,2),(5448720,2),(3482640,2),(5387280,2),(2438160,2),(3298320,2),(2315280,2),(4400400,2),(3417360,2),(4338960,2),(2372880,2),(3294480,2),(2311440,2)],[(5517840,2),(5517600,3)],[(1,9800073),(0,8947083),(0,11044233),(1,6850443),(1,11044233),(1,10913673),(1,8947083),(1,11044473),(0,10913673),(1,6785673),(0,6850443),(1,8948058),(1,8948313),(0,11044743),(0,8948313),(1,9995658),(1,8947323),(1,10053513),(0,9800073),(1,7833483),(0,8948358),(1,6785418),(1,9865098),(1,10061193),(0,8947338),(1,7829898),(0,9865608)],[[547,1844,904,1755,2368,775,7627,7296,1479,18831],[67,762,834,1222,1236,1426,9,1231,1043,1215],[236,1327,1673,675,527,844,701,1342,444,1753],[1007,650,657,1380,3870,3330,5190,5076,3274,1136],[1198,1185,2720,3626,736,2929,108,5644,6858,2205],[804,1011,480,703,938,7070,645,2040,1309,8373],[358,1369,157,3059,542,1961,1394,1374,1128,830],[669,556,1647,3394,1711,1070,1565,3955,6279,613],[537,1759,2063,757,1424,1277,951,531,7466,394],[568,704,2869,4653,1637,1174,4275,991,7538,3816],[230,745,7,1232,72,11,335,526,2260,4798],[192,534,763,2034,6223,3696,3084,4036,5508,6713],[1750,654,2461,2634,764,2707,401,1918,3984,7819],[546,591,306,488,1190,1576,1005,1604,1945,3128],[623,950,565,1304,281,498,75,2208,155,1001],[465,473,1422,609,4095,283,4239,1545,10330,4681],[61,795,2193,3716,376,2737,4879,1548,9123,1320],[1104,1648,1197,2885,2820,375,5104,1975,1619,7995],[315,706,970,2063,4073,993,1594,3492,6707,205],[597,1269,1271,1393,528,558,222,11428,6515,5516],[172,1081,234,605,54,560,201,2690,1077,1091],[835,951,721,939,1691,5153,5922,1098,706,16405],[629,977,1283,3154,696,3058,192,2397,5094,12429],[4,1898,801,1290,1195,1063,682,7934,9012,13542],[352,559,570,529,1410,1824,765,648,4332,1694],[1132,649,209,627,3587,1470,528,2376,11057,2301],[648,1062,64,2474,377,693,268,1317,3597,80]]),(12,[(5517840,2),(4534800,2),(5456400,2),(3490320,2),(4411920,2),(3428880,2),(5517600,2),(4534560,2),(5456160,2),(3490080,2),(4411680,2),(3428640,2)],[(5517840,2),(5387280,3),(5509680,3),(5379120,2)],[(1,5871753),(0,9066633),(1,9066633),(1,8812683),(0,9001098),(0,5871753),(1,6977673),(1,7829643),(1,9001098),(0,7829643),(1,6912138),(0,9070728),(1,9016713),(1,10909833),(1,9070713),(1,9005178),(1,6920073),(0,10975368),(0,8025993),(0,9017478),(0,9926793),(1,7960458)],[[101,1299,4092,7276,5815,7143,15789,4817],[329,1958,866,616,1094,404,1117,8583],[2890,1025,2821,3278,2176,2994,7035,11709],[772,4512,4527,444,2446,2503,6228,7120],[252,1454,1439,713,2907,5044,3859,10077],[757,2517,100,280,3300,1495,2442,7660],[1512,266,1102,1795,10551,8497,18932,22949],[1200,177,2138,4897,11414,1805,10989,3424],[1851,611,7231,1984,2170,270,5993,12583],[204,322,35,78,2927,1559,4801,891],[175,2565,558,1951,3622,18891,955,20893],[1054,285,2405,3900,5726,2835,613,5293],[12,2335,5463,1089,7385,5417,15302,21534],[468,2821,3243,97,3736,883,227,7075],[1011,2524,961,895,3666,14637,1774,32121],[175,1551,889,4421,4511,16310,7551,41495],[476,633,1655,6303,2961,7103,16157,22234],[1012,88,1115,444,96,407,1362,6273],[28,1235,1505,2408,996,2396,2758,1157],[214,245,33,936,2502,917,1724,3570],[272,635,2428,109,1190,335,14494,476],[241,1213,1818,42,8424,6828,26390,4935]]),(120,[(5517840,2),(4534800,2),(5456400,2),(3490320,2),(4411920,2),(3428880,2),(5514000,2),(4530960,2),(5391120,2),(2442000,2),(4346640,2),(2380560,2),(5448720,2),(3482640,2),(5387280,2),(2438160,2),(3298320,2),(2315280,2),(4400400,2),(3417360,2),(4338960,2),(2372880,2),(3294480,2),(2311440,2),(5517600,2),(4534560,2),(5456160,2),(3490080,2),(4411680,2),(3428640,2),(5509920,2),(4526880,2),(5325600,2),(1393440,2),(4281120,2),(1332000,2),(5444640,2),(3478560,2),(5321760,2),(1389600,2),(3232800,2),(1266720,2),(4396320,2),(3413280,2),(4273440,2),(1324320,2),(3228960,2),(1262880,2),(5513520,2),(4530480,2),(5390640,2),(2441520,2),(4346160,2),(2380080,2),(5509680,2),(4526640,2),(5325360,2),(1393200,2),(4280880,2),(1331760,2),(5379120,2),(2430000,2),(5317680,2),(1385520,2),(2184240,2),(1201200,2),(4330800,2),(2364720,2),(4269360,2),(1320240,2),(2180400,2),(1197360,2),(5448000,2),(3481920,2),(5386560,2),(2437440,2),(3297600,2),(2314560,2),(5444160,2),(3478080,2),(5321280,2),(1389120,2),(3232320,2),(1266240,2),(5378880,2),(2429760,2),(5317440,2),(1385280,2),(2184000,2),(1200960,2),(3282240,2),(2299200,2),(3220800,2),(1254720,2),(2176320,2),(1193280,2),(4399440,2),(3416400,2),(4338000,2),(2371920,2),(3293520,2),(2310480,2),(4395600,2),(3412560,2),(4272720,2),(1323600,2),(3228240,2),(1262160,2),(4330320,2),(2364240,2),(4268880,2),(1319760,2),(2179920,2),(1196880,2),(3282000,2),(2298960,2),(3220560,2),(1254480,2),(2176080,2),(1193040,2)],[(5517840,2)],[(1,10848393),(0,5802123),(1,10909833),(1,5802123),(0,10848393),(1,10049673),(1,9799818),(1,6785163),(0,11044998),(1,7829643),(0,10913928),(0,10909833)],[[420,895,1367,724,40,1907],[448,146,299,441,152,852],[523,239,1377,990,300,1678],[77,351,454,208,620,723],[13,972,449,1478,822,26],[311,183,238,684,21,4149],[131,344,947,2421,91,1819],[67,2,475,969,3602,444],[73,329,117,495,2057,326],[182,300,180,552,1410,3809],[193,30,28,553,951,2793],[115,747,848,311,2070,678]])]
def sB:List (Nat×Nat):=[(171,0xf55087ea11d1091fe44f022f7379f022f8ee6f0242f1294f82862f8308f7ac982fa0d2f022f1337f022f5d28f8262f41a6f71f337df8042f6baf71172e2f0693f022f8dbcf01cbdcd13fad1bf022f8b05f0242f9493),(168,0xfcd362f00bf31fa097f004a82fb967f022fa4d7f8d12fc111f4f767f31f0176f82e2d5f0184f73a6482fcc63f022fed842f802fcd72f71f4aa01fcd92d5fc7acf028c82fdc63fb6951dd13fea23f08b92e2f4ee7),(182,0xf71f3ee7f1b72988123f7b34f065e8b2f8b861f718c82fbd05f8fac98fefc9ad2f8215d5fad93f82592e2f5e68f022f3167f028c82f369a1f07c037d13fb7b6fef3d452f80e4d5f25a41f75a4482f9b87f1eb4d5f18a3f022fba6a),(198,0xfe0ebac1453f0d95f802fec95f71f0d95f808c82fa565f8be6b5e5983fa4a41fafc1697f590c2e2fb172f00ccce123f41611fcc94d08b3eb3f7da1f2b6e982f4a131f962029a46f32c4fe76037b7bb3f17636f4f1894fcfe1d01f6f0a7a4f82a82f935),(184,0xf71f835f55530e2f127f4f23b1fb1a56b2f93431f0d1763e13fd659f4fc2681fe9c5e91453f54bbf8fa7141fef76a4f9a90671e6eb3fe68bf0a0c2e2f0a3f02a56b2f2307f0d1763e13fdb61feb04731aeb3f48341fcfdd8bf4f34d2),(205,0xf6f20e12f8051618503c3fce8f71fbb71fb0d19724b2c33f1a6fce32d68f49021f752dd13fa351f066f0b07fcce835813fa971f0c73998f703f31fb3d1fcded13f4033fb1ecce123fd2aef81765b8123fd92bf02a56b2fc1a1f04e3b2fd95fcba559b5983f086),(208,0xf022f204bf7e3e3b2f5a061f889cd2f3d007f701230d46f0eae1f3441ae8123f0598f022f211ef88ac2d5f621d4f022f9b51fb6d0a0e13f72d4f31f9c09f17db2e2fab51f4040a8c3683f9a802fa9ec5d0683f8294afc02f9dbb2fabbc74041543f3b12f022f7b11),(195,0xf00856b2f8961f022fae12f022f9963f17950e2f5463f02662f5be4fe82a396f113e1f08bee9413fdb54f02a56b2fae86f022f7315f5a4dc4cfeb86faf7a09f1e3763e13f6e212f02a56b2f64ce1f71f54ce1fe6b4ba2123f204bf2deb3b2fe3311),(188,0xf0586696f89583f6fe5d51f91a56b2f78eb1f7154211683fb565fa0a657c7713f17ef022fd893f022f0a6af0242fc017f57b92e2f6c8a1f0242f8a1fa434346f945af0c196b713f2be8f022fda59f0242f35aa1f53792e2fc111f71fada2),(149,0xf880c2e2fd9c16f6f6cd03f2f7cd03f6fc9c16f8f82d21f891dc5fe810df2fec03f4fec03f2fdc03f2f9c462f4f8d24f6fdc03fe80c2e2f30d01f6f351e1f00ccce123f9c032f512fa3a6),(160,0xf71f93a6f0371e79ed2f49a5f022fec73fedb4d5fdc23f022fe5ea2f9d245e713f289f712c3b2f261ef80882fb0a3f2f2256fef6026f4f6631fa02f0b5b1f2f5dd9f2f06551f2fde79f1eeb3b2f1c2d1),(145,0xf8042f06a48fcf9eda3f312f0c5911f0d162f753f11fd7e51fe02f57b2f4fea24fcf10263f6fcab83f802f252c1f7e1a82fd79ef8d12f5c86f2f49a7faf4a111faf675d5f802f5c5b),(139,0xf2fd2052f2f920ef2f28e64f2f74b6f4f8dc9fafd76cf802f98943f6fa2ba5f11f73be1f8042facd32f6f52c62f9e072e2fe45df71fed3cf802f62e45f022f10a11f71f0c94),(174,0xf8d12f93622f71f670702f022f4ede65fad92d5fec502f4f16531f673db9d13fb6683faf421d6f06992e2fa73cf0242f62ad92f8b50d5f9d7095f2f581df2fb10841f2fbd3b3f0242f47a81f912fe203f26992e2f7d152),(165,0xf2f46a13f2f40992fb18c82f5ac21f2f94a81f2fa4231fb1a56b2f1d0af2f8bdaf2fa6b61fb6d0a0e13f3b381f2f885a1fcf0a82f53a82f7b671f4f3a001fb18c82f3a69f9927266ed2fbd05f0ac1153fe9e5),(165,0xf022f35451f64792e2f0001f2fe2d21fd18c82fc7ab1f2fdd83f74531dd13f594043f6feca02f9362f25926f022fc902f82592e2f3ed9f2fbe99fd12f384b2f7c34ae123f54aaf2f2a5b2f2fe1d45faf1b994),(196,0xf2fb5e41f6f0ebeafe2a82fba69f2fbe514f028c82fad7c3f6f95b92f9c304c123f4b25f728a0c3a943f74902f4fb7405f68db2e2fc5b02f74069aa13f08c49f812a339f9c9e1f2f70ea3f5ba1995123fd1b03f4e29346f1c2a2f07d0a0e13f41613),(181,0xf912fe3715f2f2c2df0a0c2e2f50461f80ccce123f26251f5a65ace123f068d1f6f09b54f2f38c71faf9d731f3edd9ae3753fc4afefd4afa04ecce123f102b5f4fa951f2fb2eb6f4f9951f4d04c63dc843feed9f02a56b2f36082),(194,0xf2f96befe21dce123f6d423f71f7d423f38a979b5983f98a5f022f5ab9f64330e2f19631f1924075123f3d312f43d6c66f9e8c5f006c82f3366f02a56b2f0832f022fa3b2fafa50af51a56b2f0197f0b6107b13f6b951fb12f8bef02a56b2f6841),(152,0xfefe5e4f5c1763e13f0eef4f7515f5ca216c3683fa8e8f71fb8e8f802f211ef71f311ef87e3ae123fa041cf6f7c11df2fa2aedf2f444a02f2fbba09f2f7c11df2f28e49f2fc66c31f2f8c11d),(143,0xfa04ecce123f346802f4f1894f2fc6aa31f2f5b54cf2f7c11df2fa3785f4f2e2d6f2fb5462fc0a56b2fe712f2f53de4f2f43de4f2f863d01f2f43de4f2f90e82f2f6254f8f43de4),(146,0xf2f209a6f8d9ae45503c3fe1731f6fcd802faf12c1f2f7267f4f0e3c4f80a56b2f868c7f2f28e1f2fe245f2f0842f2f21e3f8f4c841f2fec92f2f18e1f2fd6efb2ce6746e2c33fba02),(161,0xf022fad62f0636b2f554f0bcb3b2fdd65f022fbd73f022fc6a6f0242fe923f00172e2f9462f022fe04f022f670dfc4a4fb102f71f0d95fb05d90e13f1c06f022faeb6f0242f51c6f1e362f2292fef37b1),(172,0xfc656b2f8ba2f4f0263f2fc82f4f725f6fd82f29893b2f18a8f022f37d11f1e12f7c71f8fc3401f722cdbbfa981fb1a56b2fae801f71f9e801f890464b13fa2c03f04330e2f9e801f82652ee023f94a3f7536b2f204b),(175,0xf31f16a81f2f204bf13330e2faee9f6f02a64fb02edbbf776f01cdd2513fd97ef4f79051f8fb8e8f2f835f8ce79aa453f0b4bf5b234a1e053f086fa2ac82f69adf3562fd5051fed362f5e2b2f31fb9704f0d34ae123f835),(184,0xf04a82fb05aafaab8dc8f6d423fc2130e2f7e121f38208dd353f369f71fa0cf803d78e5983fde5df2fea37fafb713f2fea37fd536b2f28a41f022fa222f96661c123f0b37f4f0b37f2636b2f18a41f022f4544f27937e186843f5e91),(163,0xf022f6ce1f022fa613f606c82f16811f022f16811fa4186b2f91197f02662f7223fef30af0ac0a59fd1141f08bee9413f3e03f022f3a32f606c82f91891f022f33992fe8ded2fa686f2fd82f2fc82f2fd82),(192,0xf984e982f2b61fb67e75b23f64ce1f73a56b2f5e212f11652ee023fd47d1f04a82fed06f0deb3b2f62811f73a82f1524f2f311ef6f270b1f004a82f43531f9e12f65201f31f57a02fc02f77a32f31f53835f9006139f447df9be209713fe8c61),(194,0xf02662fe159fc28c82f49ec6fee88709f08c33f40ccce123f8de7f002ecce123fd1c53f022f7d39f0d9cce123fe1c53f022f8d39f20461aa5413f4d01f022fdad01f1fa4625fe12f4dedf0242f0a37f0b5ace123f7b11f022f6a1a2f0242f39742),(179,0xf022f148f7e362f4bd9fd43813b23f9b2d2fa06c82f31062f709cd93ed2f829efd47970e13f973e9fcf9dce1f51662f34832fd536b2f9022f2f3be1f11f1063fc708782f5b8efcfe89a4f312f872e1f0d162f5412f022f40e24),(143,0xf2f969f2f75d11fb12f251c2f7e1a82f261ef8d12fb83df022f02466f2f73c8f2f44e52f8f0eb3afafc2322f8262f9c573f6fb0048f6f510c1f31372e2f3ccbbf4fbee9f4f52577),(153,0xf77c4f7a2773f2a69dbbf2095fef35bf2f27b4f2f89efc36935813f10011f2f05151f2f5a451fb5992e2fd3621f2fa01f2f31311fb18c82f8897f2f86711f2f6a55f2faca2f784e982fb214a1),(150,0xf2f31301f2fb038f2f21611f2f3d7f9756b2f7ae3f2feecaf2f4042f2fa1d6f8f6275f54ee91b13f835bfb1e00e2f7322f6f7d39fd3a82fa231f028c82f1ab4f2faca2f75e3273ed2f1524),(185,0xfc28c82f08e71f06992e2fcc63f95dc423f1b2b1f06992e2fcd4ef028c82f2d68f2f42236f9ad51dd13f82b51fa607b13fdbb71f56731dd13fed181f2f5be01f2242f1667fb1e00e2f84661f2f68191f8fb444f2f18b3f93a82fbb463),(191,0xfd18c82f9843f2f82552f4fbca2f2f29822fb8a7788cc43f1e0c2f72503e713f057041fd0bc909f6d423fa06c82f46cef2f87d95fd1a56b2f2d7f0d1763e13fa60d1f2f364c3f5bd3b93ed2f252af41de909fc5991f04ac82f15b61f6fdd3a1),(197,0xf91a56b2fec51f6fd2e4f5ca9c0e13fd5c4f80ccce123f01d01f225a62223f60c12f38493b9ed2f211ef4d900e2fc5861f2f322b2f912f3a834f6f041b2f11f3b539f862492223f6507f45cb28ae053f7e7d3fb33cac1453f044a2f4fa1d01f2f2591),(152,0xf4fa951f2f72eb1f2f9951f02560b20ab03f41b6f8f01df712f6be41f8f02b1f78ab3b2f7ebf022fbb07f022f6c74f0242f1244f00462fb392f8f01df022f02b1f70ad389fe5a85f022f64a8),(157,0xf00856b2f1b0bf022fbdc4f1792bd113f104bfef8847f0bcb3b2f0a811f022f976f0242f5846f022f5648f20462f2524fd12f7d67f1316b2fa5893f4f5dc4f2f8ae91f4f8ae91f2f9ae91f2fb6c53),(187,0xf5551b29fa6d051fefdeb3fb536b2f6036f112fb565f02a56b2fb565f71fa565f8b1763e13fb565f02a56b2fb565f71f5bcaf708bba4353fb69cdf1dc9759fa565f02a56b2fa565f73a3c98bc43f11df022f11df00856b2f11df022f11d),(172,0xfdc1a82f16811f022f16811f52c9c59f837ef022f721b6f00856b2fbb99f022f87a32f553b8d113f104bf13a56b2f2524f4d1a82f91891f022f8a6af0242f33143fa2a82f22012f4f5749f2f557cfaf66682f4f49e12),(164,0xfc6b7d29fdc03f2f50576f2fdc03fafec03f2f1299f2fec03f2fdb849f3536b2f721d4f52ed29713fba173f4f19bb8f11fd79a2fd597d29f5c1b2f4f1a112f35c82f7cc5f48a0ba0ed2f835f02a56b2f5d49),(166,0xf8f12b1fe357689f401c1f02a56b2f1c1b2f95198d113f3e683f71f01df8d3e3b2fb47a8f022f79e521f00462f0c21f71f01df8436b2f12b321f2f536b4fcf99d81f6f9ba2f2f9ed83f802f60c413f6f161c21),(156,0xf8fb98a43f8fdc4701f1d11a59f92ba6f6f844a7f312f6a43f2f83dcf8f05a2f2fe6b21f00856b2f7e18f312fc4a2fcfb04e2f0cc5bc413f052bf190ad29f7d9136f4f4286e1faf28a94f2f86984),(152,0xf6fdc4e92f1316b2fe8553f2fcbb71f2f0aa3f912f3904f2fed68f2f5c312f4f7588f112f6d423f60856b2f4904f4f4c312f4f4e8e2f1b05ba2123f0b1a1faf258df8f258df080cd29f409c5),(168,0xf37e82fb601f98e3ae123fad9214f6fca614f2f4e56a1f7b602ac7713f8997faf9d66fcfb614f312f6bc21fcfb614f802f35a41f7d11639fda23f312fab551f022f5cb73f5b3b6b713f21532faf7cccf512fd40a),(166,0xfafb7291f0242f607e2f53792e2fa71b2f71fd0661f80b7053f3b8a4f4f1d302f6f529cf4f4ae42fb5bb2e2f7be51f022fd16a4f51ecce123fa289f71fda23f865c893ed2f8997f71f0b02f312fd148fcfc614),(173,0xfa2a82f0c733f4ee9339fe9de1f022f1b29f99e86b713f83732f71faabd7f802f95b37f0242f02d5f04792e2f8cc111f4fd322f31fe47301f802fb0191f71f909d2f3796346fe0922f022fae713f712fc3851f4f431a3),(171,0xf4f83514f23d59aa13f9c1e32f330a053f20cd02f2fea7f2fd2001f2fbdd2f4f64911f06bb2e2f84292fb12fd61b4f4f1d034f512f226ef71fe116f00ccce123f32d4fa8e5d91ca2feb733f31f81741f20c00e2f8bb),(182,0xfe8c1153f9084f022fc12ef04792e2f730d1f028c82f1b901f02a56b2f8b39f91606d113f8963f71f086f80a56b2f8b551f71f086f808c82f88b1f71f3d421f84c82f9d627f00c00e2f62e45f71f0605fe8c1153fcb14fb12f3bc6),(177,0xf4f51ebf04792e2f56da1f028c82f45b92f02a56b2f084d4fafdc531f5610a1b13f76922f022f2d531f42592e2f1a281fb12f24ca7fb12fd71df6d3c82fec771fd12fa7d63fb12f7d04f2fb46cf20856b2f19bb5fb12fbb03),(172,0xfefdae3f11a56b2fe81f2f44a3fd00735813fb0b8fd3330e2f24da7f2fe6312f4f008a2faf58211f93a82f0a8bf512f20421f606c82f3001f2f48112f76293b9ed2fdc041f6b5ace123f42987f2f9a5d1f7362f461d2),(190,0xf022fc26ef04792e2f94904f8f88722f718c82fe6e8f00604c123f849021f028c82f79adf194c5608713f5587f5561353f358df4fb5024f4f15062f190c2e2f68d41f71f44e9f8dbcce123f4a592f71f699e1f8c7d688123f75ca3f11f0116),(164,0xfe6a3353f015321f2f5b972fcf5b972f6f6b972fa6db2e2f14bbf71f0ae5f802f22ecf71fae5cfe3b0a0e13f4ed23f912f3d5ce3f2f620e1f8fea629fc6bb2e2f32e26f802f650ce1f71f568e8f802f39415),(151,0xf71f9733f8ddbac1453fb0ce7f71f0ec96f848b5d8cc843f2a1e1f2fa2efaf457cf6f557cf2f911af2f4dd23fc867759f077961fafc641f2f352a1f2fe9794fc02f98dbefef3d162f2f5ede),(140,0xf2fb801fc13ec255983f3c452f2f7007f2f557cfef457cf2f59e12f2f9cc92f802fd74e9f6f0c6e9fef5d9ef2fd77c1f88ad959f6422af4f78403f6f1dd33f6fc9864f2fdeab),(160,0xf4f7b63af802f0a3e11f2f2b631f2f50341f2f2b631f2f07d62f8fe1e1f2f3bcb2f2f1b631f2f5091af8436b2f7507fad304c123f91a23f022fdab62fc945ace123f0a89cfe6e82fce77f9e5c82f69ad),(168,0xf09861c123f234581f6f2b153fafc47121f6f68ad84f802f9d174f2fad9cfcf96ad3f2f4a2e1f6f28be82f8656b2f9795f00856b2f5183f71fe6e8f802fe6aa2f71f671a1fe51d07d9eb3f11537f990c2e2f8963),(175,0xf2901a0e13f5993f14870454b2c33f6a71f022f4e51f022f2571f0416b2fcd52f022f2502f02130e2f5a07f05531dd13f2284f0c89b13f98d5fc2a82fa9241f31fd821f2f52a91fa2ebe8bfc46df2fc4af2f0cbcf2f3686),(188,0xf2f6682f8fd4af6f87dbf84c82fb565f04330e2fae801f0b89c0e13fb565f0452db2223f54ce1f0da9c0e13fa565f04330e2f5e212fc0871cb5983f1a231f6da3bb259583f3d42f022fd98f022f92b3f0242f97bf00462f2923f312f12b1),(174,0xfcf9084f0636b2fe333f2595782f3c132f022f3c132f0242f673dfdc51b2f72cf022f4692f022fcca3f0462f1a431f0242f6134fbb7cdaef31201f022f251ef42a0b4e03fb4e7f022f96a7f20856b2f33143f022f66345),(169,0xfd1c3b2f5466f022fe7c6f1e12f459fdb43bbbf96be9f4f96be9f2f2c9bef2f96be9f2f86be9f2f3d60bf2f86be9f35c82f063b2fb1ecce123f6e212f59da2d2123f307d41fd3e3b2fa5eb3fc4c82fe936f4f8598),(197,0xf2fc96c4f4fa951f8fc3442fb37b8bbfbd111f479713513f5d111f5deddbbf0d71f4c120ebbc43f7322fd0431cbfa5bdf022f80722f2e79b2513f5c1af8f79adf54bd7ed23f99ea6fba936aced2f04de2f906a76213f30b4f71fea1f80a56b2fa98a1),(146,0xf31fb0186f2f8a463f2f239a2fb12f664b91feccbdbbf20841fdacb3b2f330a2f2fa8d7fef2d1f2f5addf2f4baf2f555afe436b2f2a7fafc45df112fded8fefe23fe5d0a0e13f4ec6b),(178,0xf2f194df2f86c01f2f068bf2f88521f22882fe1141f022f88642fb3330e2f3355f4fa1d6f6fa3a3fed1ecce123f7d423f67d0a0e13f45922f48778dc1453fb0e7f2feb122fdebcce123f315e2fb1710dced2fd3c44f6f41da1),(178,0xf3c304c123f8834f022f571a1fe913334b9843f984cf36d0a0e13f31e3f2f668d5f2fd58af2f21e3f2f7682f4f28e8f2f21e3fe80c2e2f6e212f12e85d4353fb67c4fece25ebf54ce1f05cc91b13fe90b3f4fb2e2f31f434e1),(192,0xf17db2e2f01d61f73330e2f5e212f25eb7ea353f9951fd26791a7713f825f58693b2f4b1af022f86ef022fc429fa262f630e1fac50aebf9a901f08730e2f09a33fa45621213f606ef022f40ed1fc042fe491f31f8d4dfa2a82fd6134f4f49201),(172,0xfdeb00e2fe45df31f399fa89c409fdc5d1f2fc2e52f2f475d8f2fc2e52fafb2e52f6fdd443f359600223f76833f512f6e212f26ec4d0ed2fc111f31fb605fa943a0e13fb396f089cd2fba331f71fc82f1aa93b2f938e),(144,0xfb142f24d52f4fb2071fef20a61fa2a82f3bb2afdd56baefe07b2f2f9797f2f9429f2f6cdb2f8f7369f6f52eaf2f3eeb1f1536b2f03254f6f35391f312f50301f2fc0cd1faf349c1),(152,0xf2f2d43fe5d0a0e13f1ba062f2f02791f2f5a2d22f2fd9013f2fcd8a4f6f9c781f35c82fd9911f2fda5b1f2fe3431f2fdb631fd1130e2fd4eaf2fd0cd1f2fb1d6f4f98141f7ca9c0e13f2807),(169,0xf2f182f95ca4d0ed2f3ee7f08db2e2fd5008f31fb7c42f1d68709f8d9ef2f0ce71fd12feeb02f2f69ee1f71130e2f7d423f07d0a0e13f2509d3f6f67112f2f249171f6f928a6f93a82f4aa9cf2f7b23fd12f504d4),(205,0xfd1ecce123f9e05f2fda691f00ccce123fb55b1f7664cd9ed2f5ec41f4fa951f2fd57c4f6ab000b32d2fb111fd437cebfb29c1f022f81b41f2a8500513fad05fd217cebfc77df534fb565f00ccce123fb565fc6a62d0ed2fb111f55c82fe3c71f41a0aebf2251),(188,0xf022f607df974300513f061331fa559cebf28c01f022fec8d1f712fd5421f8f59a9f00ccce123fb06d3f512f3c132f6b010dced2f4b58f02ecce123f86ce6f04330e2f473ef2fe0d01f8f7115f9a89c0e13f25511fb12f0db88fb12f7883),(164,0xf0bcb3b2f79911f2f83b75f2f94b74fef6994f2f633d2fe436b2f82ebf2fc30d2f912fa914f2fabacf2f9c0bfb6d0a0e13f80231f84a82f1d03fb3330e2f3446f2f54d4fd412adb123f4ac39f95c82f45341),(198,0xf04330e2fbe253f09eedb7e053f19a81f022f2ccbf00ccce123fba9631f022f950ef00ebac1453f21152f05428001ab03f01df02a56b2f01df072159b5983f7c8edf2f0e578f2f1e578f2f0e578f2f3dbe11f2f850abf2f3dbe11f34bb9a6583fc86a6),(160,0xf0e3dd1cfd7ac5f2fc2382fcf7e46af17db2e2f54ce1f022fae801f00ccce123f5e212f06d087a0383f026e1f2f9eddfef882ef2f9eddf2fb4661f2f9eddf8c7412cf6ea46f2f99bbf2fdd452fcfa9bb),(152,0xf2f7896f2fa9bbf2fd4121f8e38bc413f86473f71f5e982f802f3ca911f4f09481fbb5412cf9a8921f6fad0a1f4f9e68df512f47025f2f73de5f4f13c33f4f880d1f57db2e2f7507f71f6507),(209,0xf865b8d113f81de8fae7412cfbecb4f5077ba2123f6310cf6e9612cf7d9bf990c2e2f14932f71f79adfe5d0a0e13fed722fb12f3ada21f5b0c2e2fa795f83e45e38713fb614f00ebac1453fd956f022fd956f0c3b6b713fc201f6874346fede6f4f9e26f512f6b9b8),(175,0xf2f415a2f4f86c15f4f721a3f57db2e2faa95f022f0bbdf00ccce123fe9722f0d210dced2fd956f0c196b713f50b51f022f395df0896346f97836f6f66763f912f6806af2fbd251f4f6630af97db2e2f13b25f022fb76d1),(223,0xf65b0a0e13f7a5e1f022f3035df91930dced2f8bbf02ecce123fa6e7f6f6d18f1b9a0d723fa77dfab4dbd8e26ab3fc082fdd56baefc4ea1fefdccbf8f02422f84d6a8e5983fda0ef66b9402453f1906fb8861c123f4b331fd5c82f9795f198dba77c583fea362fea77dcc683fbd1591),(175,0xf2f2894f4f1cd8f2f1cab1f2f2894facdd8aebc43f1e72f022f7864fc943a0e13f93a6fd3a82f77d16f2f8447fd25a7def0b685f6f7cd03f11f5268f33a82f1129f9c63a0e13fd9871f62592e2fb7d01f02ecce123f9e62),(181,0xf71512ecdd2f3ee7f4deecdef24201f022f2cc3fba14ae123f38cd3f62882f29e01fd12f7b951f2f22a4f22ecce123fb282f5632adb123fa6c7bf2f3d226f2f358c5f2f45233f2f46102f2f3d226fcf92034f86302ade053f2ccb),(35,0xf02ecce123f2cc61f69b85233c2c3fb15d3)]
def cB:List (Nat×Nat):=[(241,0xf97cba93d03d62f1a6f00979c0b0697f919f009195d5fe561f00cdcb69597fda31f241b7ee07f8e216fe37c36f62e9fe68d1a3ed87f8ad3f0010496a3296f93ef009195d5fa952f009195d5fc3bf006a7520327f045f0b20ceabf161ef04036bfcdc5f07e5ac4d5f06811f049195d5f16a48f04036bfe77a6),(190,0xf009d29c5f16a48f00649a7b96fd7dc1f009195d5f6626f0402bd6c17f3d59f152257117f01df0087c452a6f1941fe01bc8681a6fc102f2fd082fe31a25f1e66f1f7b02fd0a25fe6d41f0367c4f7c0bf2fc16bf04f4d1d1fd3fa179f2f6911),(141,0xfeabc4fe0d21f1f16b8f04f40eb5f084f6438fee1c75fe084f1fde502fe74fb6562f1f57404f04f1713fd9aeaf45d2f1faeb5f1f966efeb4fa66df004f2e63f1f9659fe3fb985),(155,0xf1f4a36fe3f753f1f3b13fddd425f62e12f11375f044f0c4f34e4f08d775f8ca4fe31a25fc471f1f33ef05132db5fd2413f1fa3201f01bc75f8deac1f0b00bf7734fee3fed32f1f9726fe3f29a1),(163,0xf1f9726fe76c75fa8d1f08f1be2f1fd7661fd3cc4fbc041f2f46c7fee0a25fc489f14fd23e1f02ea89c5f64513f0cd775fdb85fe7c4f06df1f19bcfe3cc4f91cf1f1eb5f06ad335d5fd8172fe0bc75f3232),(176,0xf1fb9541fe3f13e9f1fe94e2f0bbb85d5fe5701fee74f04b52f084f8501f1f2701f04cc4f3adbf0d83080d36f354b4f0be8195d5f3c441f0c5ecbd5fd4d36f04f31e8f05bc75f78301fd45629e5327f892f1fb6a3f1fa996),(156,0xfe31a25fba941f1f05c51f0144e5d5f2d0094fdbc0bbf34361f1fb663f0c925fd3cf1f1db7fd3fb866f1f4391f1f7503fd267c4fc9382f01a25f695a1f1f5c42f1f5aecfea7660d5f51b1f1f3014),(217,0xfd9ae697c17fea195f246b02eb327f368a1f065ed5c6d716f14d6fda45e28617f6c1cf1fde322f1f5c31fdabc076d996f7a21f040baec5fe442f0b85d5f316f080baec5f3d93f0785d5f6caf07e5ac4d5f8e2df08036bfde49f009195d5f9518f278743346f7e216f04f7e216),(179,0xfd0bc75f43b11f03d67bd5fa3c8f0c4fdecaf1fc921f0cac75f6b8efe2d310d5f00c62f1f63a92fe349195d5f3b8f209195d5f2b675f02498c1736f3edd1fdb925f49d22f2fab51fd267c4f6093f2fe0eafe3f86451f1fba881),(156,0xfd3f5a1c1f2fc3d3f0bbc4f3b131f08fc611fd3c4f733b8f209775f2ed53f04fca881f04f3764f0c8f05921fd5e4d5f4a16f0084f749e2f12dac5fe537fe3f5b83f1f6b53fe31a25fa9e8f1f3293),(174,0xfe31a25fa5301f2f7a17fdb2a97b5feca02f2fc1a2f04cc4f70252f044f01711fd384fe6e903f2c925f3c9724f07e425f4bd71fd285d5f038d12f1925f6d31f1fb8cdf0c6c75f329b3fdabc4f16542f1fec02fe3f749c4),(148,0xf1fb3b1fe3fbbd7f2f9427fd267c4f66002f2f2d6e1fdb925f93352f1fcec4fe3f32131f2f311dfe93b89c5f12d6f1f9c991fe39775fe108f1fa40df08c4fac561fdebc4f6eb9f1f7ae4),(160,0xfe3fbb441f1f6c94f1f5978f0aed335d5f66352f04f11d2f04f7e69f046c75f80c6f04f08055f04cc4f1368f0e06bec5fc45cf044f9673fd39775f12dc2f2fca562fe7c4f3cc6f1fa7592fd3cc4f6d72),(199,0xf2fcbe6f0978c20d36fce776fe070e11f14d6f1a78274d5f650601f055e1bd5f213c72fd7036bf17bb11f0cc4fc6064f1fe082f1f282af009195d5fd9a4f024829346fa3241fe24b3e4d996fd62c01f1f445c8fe19d321fb3221fe3cc4f928b1f2f8e0c),(179,0xf001a25f7ecaf04f0d121f091accb5f5c191f0d5b821f0006f04f467e1f041a25f38cfed1d29346fa0af1fa5ad2fe384f46843f12373c1736fd77f08791bd5f28e702f04f38b9f0cd9bbfe8921fe34f8694f1f71e31fe3f7b5b),(174,0xf1fa34cf04f05312f0656c8c5f369801f087c36fb7e41f086c75fae281fe34f9054f1fa8241fe3fd712f1fa8241f0ec310d5f98a1fe95021815f62761f1fdedf0bbb85d5f8e216fe7c4fe2b72f1f235b41fe39775fbc63),(137,0xf1fee502feb4d36fa46bf1f1ed52fe3f4409f1fd70d2fe3f71ef1f6a751f046c75f3a27fe3f2e721f1f2ae21fdebc4fdd36f1fbce1f1fe982fd3f3ce02f1fdddbf1fc9272),(166,0xfe31a25f4d15f1f62661fec9a89c5f582d2f113875f98e07f04f17dd2fee74f868af084f7d27f04f641df0bbc4f7985f04f2d34f04fee53f1367c4f44081feb925fe702f04f3e7f041a25f4df039dd9c5f1c69),(179,0xf04cc4f33c3f16ad335d5fec8cfdb68c7a7c17f8c462f2fbb401fd3052a7c17f4c1b2f1fbc06f1f49d01fe79195d5f9bd1fe7982ec61a86f11df00c1b06327fc35f1f434f1f372fd31a25fa23c1f1f7c8af1f361a2f04f20841),(136,0xfd006171fbcb5f1f7761f0084f52e1f1fc9891f044f6eb71f04fb372fe3fd36f1fc208fd3cc4f6758f1f4102fe267c4f193f1fa22f1f1865feb925f543f1f63efd3f1423),(169,0xf1f1c2f1f11d1fddc310d5fb495f2f995e4f04c4f85d3fe7cc4f3666fe31a25fd0cb1f1fb114f1fe87afedc310d5f5195f1f72dbfdb925f4032f1f0ec2f120528c67a6fa5441fd71002e5f1ccbf0a44671736f9bb),(164,0xf08a2aaf5c3cf0b8195d5f0803f2fde502fd3f0803f07d704346f209bf1f3e42f1f4daf0b3525f8e393f084f3764fde74fed278f2fb853af04f80929f0c925fc33c1fd721171f918c7f0cc4fcb581f1f9c57),(170,0xfe63525fd205f2f66a22f0c925fa1b82fd3fbb96f2f8bea1fd2a810d5fb9672f1f4b761f04f492f14f1ebcf04d775f76901f036810d5fe172f084f34081f0d8681675f9248df04f4c251fe89287e5f25231f1fabce),(161,0xfe3f3377f1f44c62fe6bb85d5f982cf1f308b1fe384fe4e01f084fb2b7f1f660bf013a613136f42381f0d7e0de5f49141fe34f8d01f1f4934f08fc597f074195d5fa56afe34f3333f1f79ab2f04fa1a53),(188,0xfe7229e5d5f7922f1f61212f0ec310d5fb1ae8f04f2903febc4f0c9df04d775fee77f04fb51f1ac310d5f75835fe384f13e9ef013875fe12f04b36c721a6f5a94f1f199ef0991b71f88ce1f04f97c8fe1511c32a6f4d12f109195d5f46bd),(166,0xf04fb8d8fe826b71f1d4f1f10012f04fb6142f026accb5fb4812fec26b71f37c8f1f55173fe5a48242a6fe441f1f4e6bfe0e9bbf96d3f1fd30df04fada51f0a90e2346fe471fe3f1a6bf1f7711fe03abbfcc0d),(179,0xf1f46edfe3fd2d1f1f25282fee8195d5fd9631f04fc1374f0cac75f161ef04fa1891f0ec310d5f13c71f05bc75f06811f0a7b835d5f6551f084f3093f04f2e72f086c75fa1891f199d0091ab17f5e842fd4bc75f390bf1fd292),(173,0xf1f7976fdcd0d8681a6fda84f2fd43c1fda446a38a6fe084f2fde502f08d195d5f0d582f0be8195d5fb5534fdc5287e5f7e74af1f8331fe7d775f5abb1f2fb949fee74fce0d1f1f1664fe34fc7c6f1f670c1f04f9c132),(99,0xfd3fb2861f1f0381f1fb581fd9c310d5fccee9f1c6c75f6261f1f55e11fd74f6145f1f5ea4f1f8659fd5c00e8617f9226c3)]
def pB:List (Nat×Nat):=[(506,0xfe8045b76d5a38ae5c739d1c4dbe12f7f00607369bec88744a98a51c8f89d42f001e01974c4e8c44dd53f24c94f0052d2e304e3ca023b303ce8c455f74ad91f009191b9ea51c7ee3895d0ce305f6f0099db8abb168303a4e14e74a4f3f00c635346da23c30ee2f84ad91f005d6395dd17db53c15a7cbea95f8a602f0074e59c474462b439c407961594f2f001293b3a0c57cb18d545159fbd2793f00c6168c50a3ea0c0b6052dd8a4f7f001b31c65d740c123ede958ce45fb4ad91f00ae559b053526b1544b83d269fd784e6f006ceb0405c9b4c354b7d9c13493f23a4f001adcd5e2362a2cacbd9d08405f5c0d5f0097282acb872b095502938f80eb9),(493,0xf0063e1788250d00de2ca2d58a4fba1d3f0006d412a796799494b5e5b5d54f4cc42f00d213e66447e3038334d5d8a4feb0131f006832053ba7de9ee5c047fa3113f003e83088e5534168540893f38d97f00ec0141b8a384365ba1a397a4fb1ad1f00a2dc96924e3b297eb05b7f1a20a4f0048ac5be0b7954c17482d3fe4928f002237222e62b20c2dd8654f95bc8f00b118a21d8215a4659f150b5f002e9a24ae236e48ac5047fb3391f00ba9336250922d76810893fb3683f003cd4b1ca9bd783d47952a4d54f1092f005eeb78eea260c2a7a1b718a4f0997f009854873c7a64a8249893f30963f000d8eb2487d6163e870c14fb1ad1),(468,0xf005554182a338cb2b339ee7f85d91f005714db638726b7461a5b18a4fbcbdaf008ab0d09cb4049395f9a712f000c98b6c846b65d1c2f1ea6f00915b498a043b2f62d21f000dbeb31ed1822f6aec9f0078a66d97932461c2f302c4f0027b2389c4bc815bde793f72d21f005d10624add54547e0a4b01fb902f001b6b0dd809e39d0c5f379731f00669adc34d524368e8275d7a4fa20d2f00c656a04e62b23c1e7c4b29a4f932121f00d090edb202ad14058b1aea214f30021f00e8c11209ac1d0cb0d3ee01fd3c11f00a7c7e2c18543687c5a2d58a4f5628d2f00987b1ea0edcc725923659269f9c7171),(502,0xf00b73d2d6e67a4b2b90a378fe91acf00e20d2e222b039b08969a08b63f6ad3f004b45eb9000d3a289052dd8a4f0124f00c14dec51169edb070665e8a4fe8c841f006d06ae33d0612774dde875c31f104ea2f00c0375d68cd7c291b0db1e8a4f236f006c5a46a81bda97e2e9db137b3f0b767f001c009c0b7131c7933b3ec61efbf0085038063a15c40e9b9a024f2f00c46664e2aa5072fe40bd2f008b2828519ad7bbe9182d3fd4ad91f000672e5186a1c4c21b493a8a4f26b97f0077e5e5c1d0011481522dbfdc6af00ebd41c6ea43784e350eb54d54fcb1303f00866e7a1435cd24117311c4a4f5c621f0011b7d671b1d0050a89a024f2c9232),(483,0xf007a25625e0507a921b493a8a4f0171f00c0208941e9cbe75840893fd95c4f00a1a46b616b3ae48639ee7f1c403f0097073275a5888a60a1bd94d54f4a842f00a48b5ca60c7e89318493a8a4f76818f003ed0028ed90442648d4b29a4f44473f00436897a09319393388702e8a4fd92531f000c91a3b96bb7a37e1cee98a4f8b9d1f0024eecb36111aa68c69bae7bed3fe9d42f00c8d4ed0839b78c0c1b7264f5f00e99e1d9497166662252d8269fbf0044a89c9deb72568419703a90af2f00dbb9e36b5228bbd6647c34a4fb9d42f0081c9e19e2c0ba163112e9ba545f30c7f00719b9ce25c88a9cbe9b7383e55f99d42)]
def qMB:List (Nat×Nat):=[(339,0xf88dd665234d7d5c2c6c1f0ceb8cd8cf9d506e6529e1f04106b39ef5e538163c2c3f3741bad995fafceedca7602fe074b5e23f66adac1da9faf98eddcd772f34c7e5a7e7021561c2f036b554301fe94ee62565a1507fc3d0e24666faf35b64acda2fec8920ae03d3f231c90a289faf393c182295f25434682abda5041c2f136524741faf036ea1893f602c5ab932b19b7c762f04106b39efbe56958b209d1fa2781c203f2f7ad363b0c),(290,0xf2f05263307f0039a51f12c2de5cf2ac951481f45cd11931f2fd54a746e4f2f000adb0a2f542b0e2f1c7eca9031f2f131d6d82c4f2f1705c5c7fbe50071fa694b0dc4f6a9310481f67d0185d3f00c582c8b4d290b1c2f003d721381fd4e7d7033ed9a42f1889289af2a9435023f0201704091f94e1581f1a715b5902f0039a51f16190323d3fc8e1838835d1f13c31b17a),(271,0xf91da07d683f1a1be910ef94e7c1585cb91f9b60b22744f2f6338c4e09df2f126c8e79fbe5667881f6e2781c93faa6981e637d1f1a568a7af94ba071f062b5a301fbeeb81ee61f418926ea01f2fd428a9cd24f2f0a8a1973fbe29ea123fd6ed1eb052f2f4cca7b2359f2f05263307fbe83d3f9519a7dda1f00cb131f7d1974ca71f2fa876034d06),(302,0xf2f1ed13e7c2fbe5c82f185ea73591f6a9310481f0eea6855cf94e4bc2f95b45079af003641f0dc32d0a9f003641f0c364a0241f0003641fd4c04738f006c82f756c54b01f6a6cbd381f7b157ce77f948b064f6b94b4232f4032bc2651f194196223f0039a51f13b47a67fbe2641f038327894faac25a376977842f0d2e0c4a3f54bb90dd509d1fd6276513f6ac0097057d1f0c8c12823),(282,0xf003328e1a1f128aedb7a3f942b0e2f1a611e824f00c66e981fd29858907f6a3340e637d1f161991864f94e1581f096635e85faac082be61f08b5c34c1f94bd6b2f162b5a301fbe5c82f189478a251f00cb131f9a8287464f2f6c4a203a21f2f03e6c2683fbe5cc7023f1485ac09cf006c82f09d639b52f00cb131fe7b2697e01f2faa40ad6776f2f0a3cc55e5),(262,0xfbe2641f12d057ee92f003026881f74b27a341f0093d3f02290263f0009c4881f4e0b01403f00ca459c31f135a40e181f2fd29b24debf2f0ccc0059f00cb131f168a44bc9fbe5c82f16475ec86f2f090ebadc6f2f156256181fbe29a51f661e25a54f2f9c290e03bf8a90aa281f1a93b106f942b0e2f1e53e4123fbe2641f0e9524c22),(281,0xf2f4c9da65cf2f164c567b3f0095c11f194196223f003641f0697ae635fbe5c82f06d35e214f40cb131f08ab05729fbe5c82f135eaba14f4003641f198566985f2a9801a255d1f0691a6637f94b80dba4f0404d1051f6a9931be61f16db15d47f94bd6b2f005b408031f003641f102c8bc81f0009c4881f18d85d267f6a34853881f000e9ea92f2f193e55653),(248,0xf74e4bc2f107840272f2f1967733041fdee2641f100e9ea92f2f093e55653fde2641f007840272f2f346c45c95f4a01a2481f007c22bd7f942b0e2f1c3a67b2bf00cb131f1c281dc4ef2f003d0de7f2f1ccc0059fbe5c82f1eca6d531f003ca1781f104cab89af0095c11f1919107b4f2fc1a234cd01f2f098514504),(282,0xfbe2641f196635e85f0039a51f03b0e6143f2fc486edb6fde2641f141ad6de7f0039a51f009600d5df2f0c1491535f2f1ccc0059fbe2641f19c21e26fc88c1e3595e090b1c2f0286d0399f91a7ddd4d1f162e23c29f94bb231d08ab1f060a1c245f6a9310481f91372e6b21f0065348bd6d1fa0c876e97f2f72350bc902f2f1a8a1973fbe8063aa4f77ebb447a),(317,0xf003328e1a1f0e9e315a6f003026881f320cd3e9f942b0e2f1e69a1604f003641f9da447da6f0039a51f94b494e23f00c2dace61f162627131f6a3936c5c916a42fc698d266ef948b064fc60192dd4f003031a209d1f0ac7468e5f0060071f4abd0b741f6a6cbd381f47a92b3cdf948b064f33ec018e9f6a396a5d17d1f09174b963f94e1581f06dc95b06f00ce157881f002ddcee11f0093d3fc29995192),(307,0xf00968d123f114e55c1f00cb131f19542bd51f0093d3f09542bd51f6a367c381f19d073ae4f9452503f60823e0a5f0039a51f3ced19965f003641f3804c03d3f0062d3be61f062627131f00cb131f00918c279f006c82f1367190301f0003641f1d4a75da6f0060071f162627131f6ac5c995c916a42fdc768e313f0006973737d1f4b04cc983f00634e7ab1fd74e2d176f9452503fd7279a65),(321,0xf0039a51f03ade0811f6a6981e637d1f155c679d1f00634e7ab1f19542bd51f942b0e2f169bcc602f006c82f069bcc602f0003641f09542bd51f6a9ee976e3860b81c2fd31dc7998f00634e7ab1fd8900c748f9452503fa9eda6568f0039a51f99e6033c4f6a9620026508a42f04ea83124f945be9c0c8d1f410196561f6a0ddbd13f9b4d21d27f9452503f9e578793f0039a51f19398ed8f003641f3640abc22),(328,0xfc8b04a6ccee7a42f0cec073c2f0039b039d8d1f67a136443f911b2d60a3f107c535e2f00634e7ab1f9cabee392f6d4009de50860b81c2f1744cd88f91db6477b4e9a42fcd71d3933f003ce5977507ceb5d02f7a2a36ec5f2f0eb2307ca3f2f168bd5be4f548b064f346488ae3f6accc07209d1f18c2ecaef009e4c77cb8d1f009b118a4f2f06a633871fde2328e1a1f0a1d4440af2f3ed9a43dbf742b0e2f134abeca42),(289,0xf2f1739c16972f4a0719b1a1f1d45a0653f2f173018c001f742b0e2f16ee3380ef2f7797c5acafde29a51f093e6488af2fdbb3e61541f2f000adb0a2fbe2328e1a1f1a164a423f2f1a8b756a01fde29a51f0a164a423f2f0a8b756a01f4a69e3738369842fcdb0682e4f6dd969b683d1f06c88c6d5f409ec53927a5504eb2f11e24a692f613e3b184223642f093a06b0b),(261,0xfee929a3606ca3622f077c201902f2f0de4b04628f2f59274ae4a1fbe2328e1a1f94adb7a66f2f63b921cba1f2f1036e2931f542b0e2fd38c75236f2f4035179c91f2f027a09361fbe50071f1081b14df6a6981e637d1f6d14da0321f2f68718d2c84f2fa2ca7083fbe534e7ab1f467b89aecf942b0e2f16edda2431f2f1e311c7932),(293,0xf2f1647b16281f88bd5a8683d1fc95343831f40cb08cae395842f14d6761d91f9177b75bb1f10e036c92fbeebe3ca56ab1f4d2d349a02f2f18b7027c28f2f1230e4e731f6da790155eb3f0219a53e8f517ab9b453f4c2ebed87f2fd3bb2ea502f2faa840c3e81f00604c123f1e4eb2436fbe2026881f27557b3aa1f9481570071f410ed1ad7f2fd40ba7a912f2f085b567701),(260,0xfbe5c82f4900869511f2fc14192ddd1f2f1d7c061dcf2a343dd13f12160a08a1f94e4bc2f1b72ae7dbf2fb16eb656af2f004b13111fbe2641f606d839d32f003641f73767e5b21f0003641f3a739dcbef2fc034182853f2f14904e841fbe5c82f312937a1fc827127683d1f1509881421f91aad05d63f86d9a85371f2fa1bea89504),(299,0xf2f527442cc42fbe2026881fa231da28df003026881fe02dd0d491f942e019881f79633a4331f2fa5284096bf2f00d2e9c33f2a343dd13f765dbe1c6f942b0e2fca17ac42f003641f652c7bea1f0039a51f9159bc063fc82d3cdc63d1f75a32ba54f914e466255f9e0aec8c1f403bba1409b91f191e8ce301f003328e1a1f151398b83f942b0e2f03388dc12f2a0417581f158da462),(275,0xf2f125bb6dd3f742b0e2f0581a208ef2fd78bd5c3df8ac6e23881f1013d5486f9455b44f007a45eb1fbe2641f195577566f6a9310481f15cb4888f409258ab65d1f005c3aa9dfbe2026881f0d61510961f2f00e9ea0092f2f16660d1ef0092b44651f06e30522f54b741b81f1d46e0405f2fcecbbb3541f203641f1370dac41f6a61a9581f03a51bd61),(260,0xf94bd6b2f01bc749af2a61a9581f06308d9661f94e4bc2f1ea38a7141f2f63c333ee61f2f156256181fbe2641f0c394a4e31f003641f07d37384a1f009b89ce61f0399c80c3f2fc7c584099f2f009aa207f00cb131f10d332b82fbe5c82f0b4a374c5f2f5e153d9cc2f2f056256181f2a0a77c13f018d818c3f942b0e2f0a4472b82),(265,0xf003641f0abc8209af00cb131f6d223d3baf2fad57ee5241fde2641f0617a6a8ef003641f0e39b3d65f0003641f5bdd5d604f2f1eae647e7f206ba84881f09d3a7be01fbe83d3f0a693a62f2fa60733c091f2f00419c022f0003641f027a09361fbe2641f0585091af0039a51f113331d02f6a30a3181f109b7829b1f94e7224f1e5c0a56),(255,0xf2fc170e8778f2f03a380851fbe2641f1c3a67b2bf003641f0e967cd03f003641f097045a0a1f00cb131f131e71e62f2f908c9b4b4fde2641f107c22bd7f003641f149d96bb5f0003641f0029660e5f2f0a5035315f2f109aa207f88e5118cc823642f342bdd5e9f2fc19e9a8c92f2fae1e9e7a3fbe8c429caba5f0d3516089),(316,0xf003c5c3c77702f1aa54275a1f911b2d60a3f69ee9b207f00634e7ab1f416b1dc36f942b0e2f7232c9e6f003641f6232c9e6f0039a51f00a21dcb3fc82d3cdc63d1f113ba42a3f91da07d683fc10dc1ad4f003026881fd66c1083af003328e1a1fcce37ed3af00c8cac8a4ab1f1b1613e6af942b0e2f18723eac11f2fa807a50ce1f2f15d5871441f88bd5a8683d1f00995b592f911b2d60a3f0831ad603),(342,0xf94b17d8881f16db8cab9f2f6c8198c13f2f1847cad0cf2a61a9581f061b6e1d4f9452503f09d45e18f6a04e0b353f191a6e4af948b064f151312ab9fc886bc11abe6642fb25e3996bf00662d6661622f647156e36f911b2d60a3f66acb8124fce722ee643cd342f37b4e4931f40682c5431adc57bb2f0a0941514f9d5cb8c462c9e522f0ad0e771f0093c9c15381894f0b5314947f9177b75bb1f114503b0af2ddab80701c3f10e44955b),(303,0xf91a7ddd4d1f192b3c2dc6f003328e1a1f0e866761fce196307c431642f03a4a3c053f9db68cdb8a542f0bea5ec8d1f003c5c3c77702f1e3770c07f00620595616c1102f483670bc61f2f13e9e1e5c5f2f602a5a32bf511864241b702fd53eae34a1f2f98ca9a805ef2f0bc6503bcfbe2328e1a1fab346c67b1f2f475c9d49a6f2f020443511f542b0e2f7d7067449f0060071f00ca7ee1),(294,0xf6a6981e637d1fc32244e441f00634e7ab1fd667e2d02f942b0e2f7d3925b67fc8bd5a8683d1fc2ba8eebf40cb08cae395842f1720717341f51a7ddd4d1f105631502f2f105ad4518fdebbcc3246ab1fd0d562b242f2f7378a9ea19f2f0d92e6006f54ba071f347db1e221f2fc1e827bb84f4a6753b9a2c3f9e0cdc2b1f2f6d33a6be6f2f051398b83f003026881f1e2cee8dd),(259,0xf94ea2d981f07b62839ef2a641e681f77eb9364b1f94e1581f7658b1db12f2fa105772786f4ac082be61f49d7a6972f2fd691cb70af2f03c9cb0001f54bd6b2fad6391d25f2fa9cd667b51f2f003ca27ef003641f18032a421fbe2641fb89094ddc1f2f64149c5572f2f0ac4ac213f2a343dd13f1e4292a5f94e4bc2f06b6ae6b42),(318,0xf003641f0006632a92f003641f1c09844751f0003641f0a75c97ed1fc884a47683d1f173ae04da1f91aad05d63f12d3770e03f003026881f13a6753dc5f003026881f4d1bba281f94e1581f1d7dc0beaf6a01a84881fc2046a361f942b0e2f7424876a64f6a343dd13f72d8436aaf942b0e2fa935b1e02f003641f4e5b427301f0039a51f988112474fc82d3cdc63d1f16c81d6e6f914e466255f6580795ea),(316,0xf403bba1409b91f014ab91e2f945a060071f17302b3611f6ac712e13f03b47a67fbe2026881f138327894fb42b0e2f0dc7d100cf2006667881f1c3e77425fbe5c82f06d6b2b5fc85d8d0041ca642f1ecc91a341f91a7ddd4d1f0689243e4f6dd62ba9d8b91f7644c2ef2faa224bb3f2f10c6dc74ef0039b039d8d1f1e7d23e43f917ab9b453f0b4e9de5fbe504c123f0ac1e592bf00c2dace61fc9d4ae44),(256,0xf2f3994bd421f2f002ee48e8f54bd6b2f01ead2a63f2fc3bd9babdf2f156256181fbe2641f84e683b641f2fe2cc3eeb25f2f056256181f2a6ab1c931c3fa380982071f00604c123f01ee694c44f94e1581f07ceee8568f6a3dbc681f009b153cf94e1581f09de121d7f6a906b2651fde3c846a6f2f7ad58c27a5f2f151374246),(280,0xf54e4bc2f9b53998e3f2f8654ce14af2f056256181fbe2641f0e709c0dbf6a0417581f1056ebd832f94bd6b2f4a7d531072f006c82fa090bd9d3f003641f16d7367731f00cb131f01ebe8077f2f04b2e52de1fde2686023fc973edaa1f0093d3f6eb9730c2f00cb131f48d288ee2f0093d3f034c9b841f6a6b8a3bd6d1f5057774a3f009063aa4f4b5e1876b),(298,0xf94e1581f3b04cc983f6ac082be61f7c3ac8b2f94e4bc2f9a9b99abf003641fc8470c8ea1f0009c4881f0c6a008931f006c82fb4e85317bf0003641f1d06e7169f6a0a77c13fc6a158b7f942b0e2f75ebc903f003641f336b3a7b4f003641f90bce88d7f0003641f9e4892134f003641f395e58d63fc8b6c45453d1fa8602e5a2f914e466255fc58e900d3f003026881faed68da01),(261,0xf948b064f90a698ed1f6a35cc0100d71f1dbd84663f2f3ad58ab7e1f2f19aa10a31f00c2dace61f068a44bc9fbe504c123f06475ec86f2f8490ae48e3f2f056256181f542b0e2f19a87bc5d1f2fc2cb2028e4f2f156256181f2a0719b1a1f561e25a54f2f4b3a618ad1f742b0e2f6cda55b601f2f9112bb6052f0039a51f3b688756a),(297,0xfe881a21de1d1f05ac03574f91da07d683f0323282d5fbe2026881f1918696322f2f3c749b9ac3f2f0c89bce77f0092b44651f061a9acd1f003026881f161404a69f54872a2f1380332612f2fa3120e3a44f203641f062b5a301f006667881f13c8dae86f2a3a58581f10926cc36fb4e4bc2f169e784712fde2641f18853b8102faa96cb9e61f1295d00791f742b0e2f16729e985),(276,0xf2f0c365b72f00cb131f124a86743fde5c82f0a513a3d81f4a0a77c13f0cb00c3d7f942b0e2f13354a5651f003641f1caed1356f00cb131f16532b827f003641f1a57e2d162f003641f13c4a5ea2f2003641f141c8647f8a63860881f01028a05af94e7224f0e1177d12f006c82f03b47a67fbe2641f0613a03d8f2f3c146a7a41f20cb131f013cb5026),(288,0xfbe86481f06d6b2b5f6acee95be3d1f01b7d45111f0092b44651f0919107b4f2f3a2393ab41f2f198514504fbe2026881f0422871c71f94ed82b81f1110d7dd42f006667881f12a611da05f006c82f13b9ba6941f6a608a9e61f13b0e6143f2fd4907760a1f94e4bc2fa9c839dc1fdee2641f13b0e6143f2f00aa476201f003641f99c839dc1f4a01a2481f16e4651ac),(262,0xf942b0e2f0715c082a1f00cb131f0674b75c6f2f091a63b161fde5c82f1e48c2b85f6acc53a1a1f109600d5df2f1c1491535f2f0ccc0059f54e7224f009600d5df2f0c1491535f2f0ccc0059fde5c82f155169ea11f0039a51f055169ea11f4a90aa281f0c2d64a83f94e7224f1acba7479f003641f1eb1d42b4f003641f01258581b1),(320,0xf003641f001e273baf00cb131f1674b75c6f2fda1a3e035fde2641f045b701314f003641f09dc6b25f2003641f06729e985fa8e5118cc823642f1178450731f00638163c2c3f13abed0c01f91a7ddd4d1f0bc4b2505f6d71d14407d1fb8d278daf91a7ddd4d1f3a8d9ec49f00c233917cb91fa731dd883f00c87317a8d1f916033413f00604c123f13b5e8cd55f94e1581f008e1aa41f6a3dbc681f88aeb891d),(315,0xf94e1581f19de121d7f000c81ee61f68a484775f6a04593121c3f216bde4def009063aa4fd2cdc7927f00c2dace61fcdac56a57f942b0e2f6044a65b8f6a64547a4f134c9b841f942b0e2f151452b24f006c82f051452b24f0003641f034c9b841fc8ec165453d1fa2a9ad072f91da07d683fe05a9c711f003026881fd3228144f003026881f97e83de6bf94e1581fc7279a65f6a01a84881f39ca3c9e2),(319,0xf942b0e2f9736cd4acf6a0417581f024cac741f942b0e2f52cabeb65f003641f730020424f0039a51fcde45031f6ac8750dd2ab1f1c4c4e262f00c2dace61f10918c279f94ed82b81f108e1aa41f6a61a9581f0367190301f942b0e2f1e6238d6f6ac6e23881f0d4a75da6f942b0e2f089e5b8df6a37305ab1f062627131f948b064f062627131fc8233bacc823642f8a69b9ac5f009c429caba5f062a2b517),(343,0xf911eb973429d1fc52d93399f6d4753e22eb3fc7e11d736f91da07d683fc1bea7358f003026881f7e39a8374f003026881feb546db2af0003026881f46cb46147f003026881f08bcc399f9452503fe9edb2332f0039a51f322ac3a4f3a5808e197db342f926a0dee2f9d84d8c96d296f382300b36f40c790db89e14bc1f08b47d678f003c5c3c77702f097282347f91aad05d63f0c012b49bf003026881f1caa11169f94ba071f1a0223c56),(273,0xf8882a13255d1f186461e14f2f094545c881f2f157748353f51da07d683f11d7020c21f2f1b6c58e5bf2f1062a3b57f6d17842b0a8d1f06e60aa31f91da07d683f0d781e539f94b17d8881f025b5e661f2a91c0e13f09cbda34b1f942b0e2f12063ede22f2f78e507b38fde2328e1a1f00ad62a3f2f1bc7c69111f2f0a8a1973fbe29a51f10ad62a3),(266,0xf2f69d32e8db1f2f15263307f88518b74d1d1f05cb4888f91da07d683f0b049dc83f2f370767a941f2fb902b8e101fbe534e7ab1f15cb4888f942b0e2f05b8e24a8f2f3d6db549f2f0aeca0b081fc8873660488d1f148c0a772f91add2b605f15c738148f00604c123f1dd21e3e31fbe2026881f19e43cb171f2fc4be1a026f2f1c7d10782),(261,0xf94b7980071f120ee7735fbe2641f121b23d55f2f460ea58271f8a0417581f0790c15d3f942b0e2f04ed5c7df2a0417581f1585091af942b0e2f02a557dacf2f593d1e2c61f2f056256181fbe29a51f1bc13ba86f2f0e4ceb114f2f156256181fbe2641f17738a2c41f6a9612a1a1f01972872f942e634f5d223d3baf2fd6500a9c31),(302,0xf003641f912acb3a71fde2641f1abc8096cf0003641f6bdd5d604f2f976e6cea8fa8e3ac6230d1f16a230b11f914e466255f077d535c2f942e019881f0196c65d8f2f60e94a4b53f2f05dc2a4271f3aeeda1bd8aee32f1a0941514f9db929ee29e24f13c8dae86f0039b039d8d1f013a06b61fbe29b039d8d1f0a62459002f2f09482131b1f2f164c567b3f009e0a9ebab91f0a202e301),(326,0xf0039b039d8d1f007b44334f514a933b33f098c22a14f2f96672b9585f20990d4b19d1f096ba2eb41f94ea2d981f13c8dae86f8882a13255d1f1547c3ae3fb1aad05d63fca499d6472f945295323f069e784712fe8ba444801ab1f09d8ca7401f71da07d683f13e99b7b4f2f1c365b72f00c2dace61f102ee48e8fde504c123fde214694ef942b0e2fce214694efa82842598cb3f1961408b3f91da07d683f1e866761),(311,0xf003026881f0396a4ea6f00c2dace61f06532b827f003026881f0b0e102802f94bd6b2f06532b827f6a61a9581f0009bc802f942b0e2f19862c1624f8ac6e23881f1564ce797f942b0e2f0564ce797fe8843407a68d1f176b146b4f91add2b605f161a9acd1f00604c123f13b47a67fbe2026881f1613a03d8f2f461b3d05cf20c2dace61f113cb5026f742b0e2f03e99b7b4f20cb131f013cb5026),(308,0xfde8329023f31ad7cb61f0039a51f41ad7cb61f4acc53a1a1f16d6b2b5fb42e634f197166c18fde5c82f16d6b2b5f2003641f097166c18fa8e3ac6230d1f135a55723f91add2b605f0acba7479f003026881f1bd86ce6cf003026881f11258581b1f003026881f1189500311f00c2dace61f0674b75c6f2f413cb77da1fde2026881f194b2318a2f942b0e2f08c6bcb891f00cb131f1674b75c6),(334,0xf2f0ca9e3264f4a37e3481f19dc6b25f942b0e2f02cba2c751f0039a51f0e48c2b85f003641f09dc6b25f8a66ea1881f16729e985f94e7224f06729e985f4a6b1322494484ebb2f1b741cca43f0006a3c64cdc3102f00bded3b9f948b064f349732d12f6accc07209d1f1aa8470a5f6da672928777842f0094254b21f36cd04decc702f73593bcb4f0060071f6b5e96c21f6a3340e637d1f16b363975f00634e7ab1fd2953c847),(313,0xf9452503f4d8743077f0039a51f0a1a0ee03fc82d3cdc63d1fa2434c3d2f00cb08cae395842f05900d1e6f91a7ddd4d1f041ab8846f6dd62ba9d8b91f32176ba33f2fc84da0decf2f197565695f5115c7117cd1f13524676a1f0093a7ebd2c3f037646ed3f94e1581f0828d35a21f00ce157881fc0b7be0d8f006c82f1996be4d53f003641f9b83c8027f0003a9123f57058e9aaf0093d3f1b2b11de1),(311,0xf00cb131f3d6121062f0093d3f0ac38c041f6a0cedd637d1f5e8e5920af94e1581f055c679d1f000c81ee61fcd5519704f006667881f09e53d3df6a0ddbd13fde6515a5f942b0e2f0705bee7cf003641f9e2c54776f003641f187124d72f0003641f9a3e126d4f003641f9b62845e3fc8b6c45453d1f10d2d8ce2f914e466255fc045e26e1f003026881fd5d4319c1f00c1d35100d71f15118631a1),(273,0xf2fa40b551bf2f16e79e4eef545e2722a1f104c99dd8f6a0aae8057d1f14db7dcb7f4092b44651f0c34212501f54b741b81f16408709b1f2f7d5cc49014f2f1ce04e305f006667881f09cc65921f2a61a9581f10964b752f94e4bc2f0088a8314f003641f00b118346f00c2dace61f121a418b3f2fa20bdbe15f2f1a4200a64fbe29a51f1acc0c9d2),(311,0xf006cc7023f0cdcddc21f00cb131f1c86b6e76f006c82f1cb6145a01f0003641f07abc0862f406ba84881f1ce773023fbe83d3f0c01312b4f4003641f19cc65921fbe50071f1cdcddc21fc8eed516e823642f004ba1cb5f9175571bada5f0c6e2d274f00955159ee8d1fb372182d24f945295323f00ce0092bf6ac082be61f7a994bc5e2f2f7decd37e2f2f100e1197cf54b9e67153c3f75b1c0306),(289,0xf6a6265ba24ab1f14a87c49e2f2f4caecb738f2f1ade8cd1bfbe860bd287d1f19a47d1c51f0092b44651f19ee1116ef003026881f17bd5452df94ed82b81f12d981c1d1f00c30a881f0940cc5bbf6a608a9e61f07582de87f2faa682e73c1f2f003e2d336f54e7224f06378a9bef2f66571639df4a37e3481f0606c00121f942b0e2f0cb244cc52f00cb131f0793d3d1b),(252,0xf2f9cbd3639ef2f00e4b2b24f2a3ae5a1a1f09ad067e9f2f3cb653112f2f05e835108f54e7224f00cb9ad9d1f2f6d438a4c11f4a37e3481f03c63a136f94e7224f0a3dce7cbf003641f0540003321f006c82f0960218c71f00cb131f129bea022f2f4b647382d1fde2641f081282861f0039a51f13734b358f2f0886289d),(317,0xf2f0548c6cb2fbee780476977842fd404118d1f6a013133c2c3f31ee72081f948276b81f49c3bd9a4f00c283881fce4ee2401f0093d3f691b13b22f6ac2b323c034a42f619155cc4f0069d6b209d1fcb5dc35a8f6d7b4bc2c5e14bc1f009359c13f2f03822a632f2f10b184233f003336426508a42f0604a35761fbe29b039d8d1f07ea2a4661f2f6323d20041f2f1a3a1c84f009e0a9ebab91f104a6cd32),(273,0xf517464652cd1f0de987b04f2fc9b9b6b203f2f18ab8c492f0069d6b209d1f103749d2ef2dade56485d1f10b04b56df91aad05d63f00914b289f2fa0e47a54ef2fa237e0464fbe2026881f105d3e18b1f003026881f0a180004df94e1581f1cb54be1cf2f0b12653723f2f184038a29f2a965b2094ab1f0a58159bc1f2f6b30078e01f2f0bc5a6ae4),(284,0xf545e2722a1f1cb0c0e1f2f353e135dd6f2f199995ce01f882842598cb3f1a8e7e8d4f911b2d60a3f035015978f94b17d8881f1c686b37bf6a61a9581f0c08529b3f9452503f09d45e18f00cba06881f022c996a4f2f3a86560211f2f1167431a6fc8843407a68d1f1c4b030e4f91add2b605f0925aeb27fbe8063aa4f15d078823f2f1ac43e1a71f2f05bbd3171),(293,0xf54edd90071f05c969951f2fa3d3c8a8af2f106373a32f003026881f102c92982f2a0417581f0094a582f942b0e2f052cc0d24f6a0719b1a1f198846a81f948b064f102abee96fc8e6128230d1f162eb3c332f91add2b605f165744a75f009063aa4f003a228ab2f00c2dace61f1d4488ea9f2f4b67d353e1f2f05e557c13f545b25b81f0c118411a2f00cb131f06636da231),(294,0xf2f0a6a2be3cf4a37e3481f107d650d2f9452503f05bae4a33f0039a51f06a5716d2f6a66ea1881f031093d43f2f4ec655b71f2f0ab42aa12f54e7224f0cd3a994d1f2f6ceb789841f2f109b837af882d5a6c3476442f0cae1e7b9f009e0a9ebab91f07544765f0039b039d8d1f00eeecaaef91a48aed3cd1f02d06a595f0039b039d8d1f00c7ad59af003026881f03941874a),(286,0xf945295323f10c7587cbfc8ba444801ab1f17bc1cec32f2f14cec39aef2f103e2d336f51add2b605f02e07caedf2f36e0eca0b2f2f003e2d336f54ed82b81f151acbb941fc88b3aa8b3d1f05e33a1e6f91da07d683f125b838401f00c2dace61f0832e88582f2f66cd9bc0b4f2f12d4ec8001f548b4b423f01b4eb7bbfc8e12d2342702f131717e9b1f2f7aa8c93d9),(278,0xf2f15e835108f51add2b605f045316eabf2fc65de39dbf2f004864a19f2d7acc62d3d1f16a6d26a3f91add2b605f131b93e1b1f003026881f1a18723c5f00604c123f1e6e141d61f00c2dace61f0ce6e8581f2fddb8aee3a3f74e4bc2f1088a8314f6a3a58581f109ccecac1f942b0e2f1a391e874f00cb131f1dc971dd62f2fccb6342d92f2f0ce04e305),(311,0xfbe5303781f02caa9252f0003641f0088a8314f6ac38d1881f0dda08e37f2f1693ddad41f2f1548c6cb2f54e7224f1e13709a31f2fc3ea768b61f2f0a4200a64fbe5c82f0acc0c9d2f0039a51f1acc0c9d2f6a35659b8024c5edb2f416a57a71f009c1d056ed9a42f724c0eab3f6da9433d63d1fa26488744f91dac25e3634a42f0c4a2032bf0093a7ebd2c3fa4233dc42f00634e7ab1f1ac38c041),(354,0xf942b0e2f19130a852f006c82f09130a852f0003641f0ac38c041fc8ec165453d1f7c7882bc2f911b2d60a3f7a502c5a6f00634e7ab1f91dbe71c2f94b1b7eb5234a42f00c60aa6f6a013133c2c3f7ddb649b5f948276b81f9408d8d96f006667881f3275babe3f6a3c9ad5c916a42fa66587704f6d1c79918ad4a522f003a01327f00630b2cd703356eb2f51e8c8ae2f00662d6661622f365729a24f914b4409b3fd041989b5f003328e1a1f10de24171),(268,0xfce128c99bc5de4d1c2f099c47821f9d827a83c0a4b473d02f0cb297e47f2f032b60d4e1f2f097d699c5f51da07d683fdc37924c5f2f460e7a1481f2f0b4a9a541fbe534e7ab1f0477a32bef2f9b6721aa31f2f0e2b2abe2f542b0e2fd60d265981f2f64706cd55f2f109aa207f88e191d8e8d9a42f11a48c69af2f308e1605df2f1eb2e54ea),(291,0xf21c71d91d0b0442f134036ecf2f1c7bc491f2f00c6e16a1f9de054885bac3622f053ae2778f91da07d683f006c66941f2d4da84255d1f008b91902f2f0c80cde9f71da07d683f1086b0b19f2f09301d233f8d17842b0a8d1f0d8cbb3caf911e20d835f113904dcaf942b0e2f12c2de5cf2a0417581f02749e0c11f2f9632d77cd2f2f0339a56cb1f542b0e2f0e75e07562),(245,0xf2f6446481e21f4a0719b1a1f1600062031f2fa075e4e102f2f0cd9055b3f542b0e2f05ecb5db41f2f630473cbcfde29a51f0530645041f2f68dc1cc341fde2641f1003a33abf2f9093049c8f2f17e12c202f882a3a74d1d1f1a9ea5a77f2fa6be8ec721f2f10b21ac4f514e466255f007d447661f2f6d3ad6557),(269,0xf2f006b525daf006238574d8d1f1053215a2f00604c123f103904934fbe2026881f101c894c4f2f00c44bc03f2f004a72991f54edd90071f109b118a4f2f16a633871f8a0417581f134a5c907f942b0e2f0088727cf0039a51f064999094f2ac951481f15327c27ef2fdb55ba3731f742b0e2f0200134d5f2f3ae461c4fde29a51f1a9198e041),(230,0xf2fc88a50b31fde2641f094920ecaf2f62ab74da7f2f1c347c5201f2a9612a1a1f117d501bcf2fd6b8c2a151f2f0b252e06f542e634f1ea26d2d8f2f995608955fde2641f1527783341f2f9ba05591fde2641f0a9423a84f2f9981e0627f2f12a9710e9fbee2641f17836c3b11f2f0c1354b35),(272,0xfde2641f056ca476cf2fdb3e2411cf2f1b5d118a5f8886c73a85d8642f1d13c5da61f2f3bec4de23f2f16a1cc07cfbe2c5c3c77702f1b0d3b2992f914e466255f03547a6342f6ddc06c922702f1d6ac07211f2f74b18b8baf2f166b9314f514e466255f0a8789626f2f383d920701f2f0c1d612bcfbe2328e1a1f001571185f948b064f1b8e31917),(270,0xf1920c6d9b791ee62f10c8a5ce9fbe8c429caba5f109965c03f2f0907bb121f2f10da30af51a4d2b048ab1f00a8e8a53f2f10642d1a2f2f0084751c5f2d77797b3eb3f1bc0c3897f2f7a1d1408bf2f166b9314f514e466255f0c826d3b61f6ddc06c922702f1e7eb5436f2f107b755ebf2f05894dbe2f514e466255f0402b13601f2f3316cb9c7),(297,0xf2f048ad0988fbe2328e1a1f0992baaa21f948b064f156e2a6baf3a2a138a92e330d8b2f03c514942f2f0c3851739f2f103355e71f009993d631191e6f0121622611f9d8cbba2a1722f1992369851fbe29b039d8d1fca92e0ea21f2f3d8ab3bda4f2f0a9d04464f216b9855c993842f7e9272da21f2fab73175aa1f2f1a0cada43f5de26d5ba17d5102f191d57be2f2f16678e0eb),(263,0xf2f155b7aed5fbe538163c2c3f0c1b1e3b41f2f037e6b0045f2f177c0d03cf5177b75bb1fcc6d6e52f2f36c8cc89f2f04abc4c252f2da108cc17d1f619309a95f2f040ede7851f2f15040b0b7f6162726aa72b194f16e36a135f5d8068b540114f7b0045501f2fa03016614f2f10b63346df511b6058a4c3f7098770ebf2fa164002b23),(277,0xf2f094196223f2d71d14407d1f3cc7edb231f91a7ddd4d1f68dcb0d311f2f795da01d261f2f10b9d2bc4f6d11ebd3c2ab1f0be3db1b8f517ab9b453fd773c9367f2f410e39e9e1f2f1bb2436e9fbe504c123f49426956a2f2fdedcab60e2f74ba071f389431d96f2fc283d479b1f2f0ce04e305f88bb626b3eb3f1c1dd79b62f91aad05d63f30adc72351),(293,0xf003026881f165b8d9a31f003026881f356536282f94e1581f67292824cf6a01a84881f10ad62a3f2f4057618842f2f17edc2c11f542b0e2f0d4417c54f6a343dd13f1683519cf942b0e2f1659584b4f003641fc45e41361f0039a51f0683519cf3abb89556aa0442f16cb2bd23f9db929ee29e24fae68b763d2f2f01ed892ac2f2fb8046d342fbe29b039d8d1f1e6d3ec293),(285,0xf0039b039d8d1f02284e9a41f91a7ddd4d1f5cacb5b2ef2f27bebdccaf2fa3752d3661f2d4aac1dab8d1fb1b842bb2f2fed82c82371f2f60e4e9581f51da07d683f41d5e405c4f2f257230c044f2fa3e292c39f2d77797b3eb3f008d1b9af91da07d683f1ec612bc2f003026881f365ed0ca5f94e1581f07e170003f6a31cec1a1f0687ba0cf942b0e2f4d5ae8a43),(315,0xf3a23e6c491cd342f16607656f9d2daa530cb64f08bcceb8f003c5c3c77702f03203772f40359758d8dbe002f05b95471cf91d74d8aea702f1ea0dea61f003026881f01bc749af94ba071f134d18bb3f8882a13255d1f12e638bd1f2f02166e252f2f057748353f51da07d683f0151e7cbdf2fc96ca33d71f2f0062a3b57f00039b039d8d1f0ab4a148ef0003026881f1745203adf94bd6b2f0be3db1b8),(276,0xf6a61a9581f007a45eb1fbe2026881f1dbeee6952f942b0e2f095006c442f2fdb8049dd04fde2328e1a1f10ad62a3f0039a51f00ad62a3f2f78dadb6a32f2f0a8a1973f2a3c836b65d1f1b0e40a801f2f4ca4702ea2f2f5916b1337fbe2328e1a1f0b0e40a801f2f9ab5256811f2fb48a58193f745b25b81f969311ed6fe82445ea1615642f1038be9ed),(303,0xfbe29b039d8d1f02616928ef2f091add8732f2f06660d1ef009e0a9ebab91f04a82a093f517464652cd1f108a5733cf2f9d65588ba1f203026881f0370dac41f6dade56485d1f1e937a212f917ab9b453f002a79cecf2dade56485d1f09b8732341f91aad05d63f14bda8d1c4f2f24cd258673f2f056256181fbe2026881f1975de7571f003026881f12939a3901f94e1581f02e7b3a843),(268,0xf2f4981e9eed4f2f156256181f6a66359674ab1f09e4d3973fbe2026881f1ca4c3d08f2f48e07e7c52f2f1036650ef00c2dace61f00d332b82fbe504c123f09c3014a34f2f08979ec682f2f156256181f542b0e2f114638ee62f2fe3c57d4d03f2f056256181f882842598cb3f1598b95b8f91da07d683f1898ebeb9f003026881f1d88372a5),(280,0xf00c2dace61fb1544159a3f2f034ba0c8e2fde2026881f1034a9187f94bd6b2fa7eaa74963f2f615e3528d1f4a61a9581f0478766321f94e4bc2f0c88b915ef003641f02bd9ee371f003641f06d6876d5f6a90a13881fa6ce746953f2f739cc7649f742b0e2fb868498a92f2f06d8d7083f0039a51fd4046b6a5f2f09b6729b1fc85a7dd6a68d1f1a9c203b3),(272,0xf91add2b605f194595556f00604c123f102a79cecfbe2026881f09cd5ec21f2fa8a2c27181f2f0c7d10782f94b7980071f06aca464fbe2641f0c8e8b2d11f2f3a9b3ad9cf8a0417581f027a09361f942b0e2f03388dc12f0003641f0b41431e4f003641f107a45eb1f2ac951481f0585091af942b0e2f086873b133f2fdd00801911f2f156256181),(266,0xfbe29a51f1e2056c373f2f89da2bcc8f2f056256181fbe2641f0c09844751f6a9612a1a1f11b6dd4a2f942e634fa2d56b6c23f2f63129599b1f003641f6d8e308efde2641f09017d9df0003641fb6d31d3b93f2fc8d60d1e01fa8e3ac6230d1f000997ec5f91add2b605f0e0057a4af2fd49b7eb06f2f13a380851fbe2026881f0c5e4a78c),(273,0xf003026881f0b92b9013f003026881f0613534e11f00c2dace61f03134d8b1f2fa9143bd101f74e4bc2f1c0d23956f2f441154297fde5667881f0c16840c9f00cb131f0c8c41591f2f0c34de394f4a37e3481f1707c50a1f942b0e2f1c94e469f003641f0060e7575f00cb131f0c0d23956f2f003c1acb1fde2641f1b6db88d4f003641f1aad2eb97),(266,0xf6a66ea1881f1029660e5f2f1a5035315f2f009aa207f54e7224f0029660e5f2f0a5035315f2f009aa207fbe5c82f15d3b19b3f2f166c0a479fde29a51f05d3b19b3f2f066c0a479f1a5856e837aee32f1b0293252f9d2daa530cb64f06c332961f00c8cac8a4ab1f5ba678c29f2f2cb719c581f2fb23e83747f51a48aed3cd1fb5b3025b3),(304,0xf2f515eee2bef2f556d27e8ef2dade56485d1f069270ba7f911b2d60a3f09d45e18f00c275797d8d1faabbada6bf2f1900ad6071f2f5c0486173f2d7a168ecc522f1044d409f914e466255f167ecd2a6f942e019881f022e39752f2fd7503d0de1f2f1007923d2f3abed73d9907c942f0e2a3aa36f9dbcb503c7816f1e261e3a6f00638163c2c3f099d9e93d1fbe29b039d8d1f1a7c9169a),(289,0xf2f6acb0ee58f2f10419c022f71a4d2b048ab1f0cad27ad7f8d4da84255d1f127a09361f91da07d683f1cc63d7502f2d4da84255d1f1585091af91da07d683f052b9a4d4f2f409826121fde2328e1a1f1538e36d6f2fac07c4ed21fde2026881f0585091af942b0e2f001c48102f2fcc900b0141fa8b1079922702f012bc5ebf91dd094025f0260a1461f2fab71838bb1),(293,0xf003026881f10d48d5cbfde2026881f1b3c10454f0003026881f0a20c635f2f7ba6300211f742b0e2f1c80787b1f2f6db382eea1f1aeeda1bd8aee32f19cc9264f9dbcb503c7816f0238b3d13f2f9cbe8e66cf2f1a71c6721fbe29b039d8d1f06302380cf00638163c2c3f1085d8de9f00c8cac8a4ab1f1014aca0bf2f7a92340321f2f15e557c13f51aad05d63fb6a528da2),(265,0xf2f835b85164f2fb7152b88b1fbe59d6b209d1f10d5c91c11f00c2dace61f0d52b1b96f2f01dea60992f2f05e557c13f2d7acc62d3d1f16050dccf911b2d60a3f00734c87bf00c2dace61f6ba678c29f2f07edd0e532f2fa23e83747f54ed82b81f1d4836408f2fa6c2692cf2f05d5871441f2a61a9581f148acda74f9452503f19d45e18),(289,0xfc851e460488d1f16394ce901f2fa4144ae5bf2f1abca53e1f51add2b605f1728aca3f2f6d951e0231f2f0ac764124fbe504c123fa2a340ab2f2f6566564641f2f1787a278df545e2722a1f15118eca1f2f0d150ee153f2f0ecd862881fe98e9545dcde4e49b2f12a12015bf9db68cdb8a542f1de1cb39df0039b039d8d1f78c254a612f6132d72bd0b1842fa19539a11),(313,0xf9db68cdb8a542f06c540c76f6191029059d14bc1f063a27783f2f09daade3ef2f107974a38f5d8068b540114f3ede9d68af2fcbae99c3c2f2f15ad05838fbe29b039d8d1f8a16e2abe1f9177b75bb1f452b162461f6da108cc17d1f9448eb3b4f0095d3a4a842a42fa106250e23f2f4134ad77ecf2f160a1c0e9fbe8c429caba5f0aec45be4f91a7ddd4d1fa04b803ea1f6d71d14407d1f060aea958),(348,0xf00c81ae61e4a594f9d612d2eef0039b039d8d1f0c886d2953f00638163c2c3f1d32e557df91a7ddd4d1f1b16a3c5b1f003026881f3d60adee3f6d41baaad6d1fd1ae82e16f91a7ddd4d1f65590e9c51f003026881f06d95d99ef0032ced52cb91f652778d106f00604c123f36ad2964bf94ba071fae8aa8d301fc882a13255d1f0892cc93bf917ab9b453fd5ee225521f00604c123f18abe85bd4f94e1581f07c50a3d4f6a3dbc681f639c89966),(333,0xf94e1581f78bb378211f000c81ee61f3ba6a68c4f6a04593121c3fceadd48e2f009063aa4f1d004d6b3f9428991f4e2cec7c4f6a9931be61f09294895f942b0e2fa52d61aa2f009063aa4f1a969ccd3f006c82f0a969ccd3fc82041a29ab1842f3c7d97607f009c429caba5fad9ee4854f91a7ddd4d1f1ce9d2d21f003026881f97e2ec943f6dd0c55aa2ab1f0c544658f91da07d683f968775de3f0069d6b209d1fd57b1b5e8),(326,0xf6d4753e22eb3f00342b4af91da07d683fad0454744f003026881f03aeb1ae1f003026881fcc78897a5f94e1581f0ce9d2d21f003641fd76aa8e1f6ac9574881f1098070af942b0e2f78e032a92f003026881fdc3761285f003641fcd9682723f0039a51f19294895f3a5808e197db342f06448cc2f9de3e92913d44f6e2b93913f0039b039d8d1f923e37712f0039b039d8d1f7a901127f00039b039d8d1f06b1e244),(331,0xf0039b039d8d1f00cbc9aef00c790db89e14bc1f0d06ecc3f2fc31990b1d1f2f0d3824b67fbe2c5c3c77702faca5481bbf91da07d683f6a6b813781f003c5c3c77702f052288ad11f6d17251aaad8642f04db7dcb7f409e0a9ebab91f1cb12cb89f517464652cd1f0735284ea1f2f09897898d3f2f0ce04e305f0069d6b209d1f13aada352f2dade56485d1f0d1340784f91aad05d63f1088a8314f003026881f02e1e47411),(310,0xf94227e981f0088a8314f6a965b2094ab1f027ea6629f2f60dbb693df2f05edda8c5fbe2328e1a1f0acc0c9d2f942b0e2f1acc0c9d2f6a04593121c3f124e8777bf003026881f19cacca52f00c2dace61f00cc6c2b7f003026881f171822a7bf94bd6b2f1044e446f6a61a9581f0cb6145a01f942b0e2f16ce56deaf6ac6e23881f14752a431f942b0e2f0135ede84faa3327bdab8d1f137970592),(324,0xfbe8063aa4f1c01312b4f94edd90071f1c686316f2f41bbc4d7f8a0417581f09cc65921f942b0e2f09cc65921f2a37305ab1f0cdcddc21f942e634f1336a5331f006c82f0cdcddc21f0003641f1336a5331fc880bbec0d58442f03058a1e01f009e0a9ebab91f029ac890ef0039b039d8d1f186197e0bf91a48aed3cd1f08e54a2eb2f0039b039d8d1f10c7ad59af003026881f1839d57a9f945295323f0a0590a0c),(298,0xfc8ba444801ab1f0064ede3b1f2f92e55ac0a1f71aad05d63f11cc8124cf0003026881f1a874ea56f2fdc9964dbd1f74ed82b81f0ac3ce05d1fc88b3aa8b3d1f1688e38951f91da07d683f1034c237bf00c2dace61f1311b78573f2f7a27ad9063f2f0c8b16b3cf548b4b423f0892cc93bfc8e12d2342702f0958017a11f2f31d7471e91f71add2b605f1ddbc2cc9f2fd9424a51e1),(289,0xf2f1a4e2e811f54be6444d1f156bea082fc8ba582de1d1f11e8592e3f91add2b605f039de2e96f003026881f09a155187f00604c123f00c49d88cf00c2dace61f03d600e86f2f01cd4e4811f74e4bc2f0088a8314f6a3a58581f079a7c8902f942b0e2f0547e46231f00cb131f01256a6d12f2f69bd9752f2f1ce04e305fbe5303781f1b98940c1f0003641f1088a8314),(286,0xf003641f0e655404f6a9c3c1881f00738d71bf2f6148b47bd1f2f0548c6cb2f54e7224f0e006c6e51f2f16e64da52f2f150928c91fbe5c82f1acc0c9d2f0039a51f0acc0c9d2f7a28531be707c942f10ed0ad73f9dbcb503c7816f1071575801f00638163c2c3f103ece838fbe29b039d8d1f1da414a08f91a4d2b048ab1f07a066bef2f793162e221f2f13e8e4256),(344,0xf0039b039d8d1f10be2290af2d4da84255d1f1094a582f91da07d683f6747a3d92f003328e1a1fbca5481bbf003026881f0094a582f942b0e2f050debe5efc8b1079922702f16079477f914e466255f0cb12e237f942e019881f005cce908f3aeeda1bd8aee32f04c802761f9dbcb503c7816f053eb0797f0039b039d8d1f1498c3769f0039b039d8d1f0597692cf0039b039d8d1f11c5c68631f00c8cac8a4ab1f1d320d306f2f03e63dd3b),(314,0xfde29b039d8d1f158147ca7f91da07d683f1b32e5cebf00c2dace61f129c4d24f2f0828d3257fde56d45967d1f1a30d3591f003328e1a1f1597692cf945b25b81f0597692cfc8873660488d1f1ada4a30af2f9eb6c922df2f1548c6cb2f51add2b605f029062dd5f2fa39e289411f2f10e4b2b24f8ea476a28dc530d8b2f00853b214f30a3972d5631e9b2fa285636bcf00c9ede79dc4694f0289e08c1),(341,0xf00c233917cb91f043b297d9f00985c7d88d1f436298e27f00c089346fd039b8854f9428991f9d272d8f000c81ee61f03c43b421f6a9cd1a701c3f4e8c2a494f00c089346f496d64605f9428991f6a20516f6a691a2651f00311e6bf942b0e2f62247bcb1f006667881f6255b5251f006667881f0348c4a41f6ac5be476977842f78deb5214f000ce3ca56ab1f9e9c73084f0069d6b209d1f4be87eae5f0062942028661622f107add861),(377,0xf009063aa4f005948c84f6ddee52c6991ee62f0049dc84f009c429caba5f006d9de85f91488aac2b702f10333aa41f6d736238329000cbb2f6bd3165a5f00903dbda4e2694f30293c904fa1368ea08946e994762f00cdc6c1f003669a68b583072f14cbcb3a9f9de3e92913d44f041945294f213e3b184223642f10ec57341f2f19a1da6a1f7de3e92913d44f00b4c7312f2f00297e8c2f810e383a037a3a42f1e7331918f9de3e92913d44f0bb0166d4f003c5c3c77702f0334ce831),(272,0xf91da07d683f02c2de5cf2d4da84255d1f18a9a54013f2f194567ccc1f2f14c4c8cc91f51da07d683f16ec5d4b63f2fa9753d9bc2f4d415555e3702f14ae7752df2f1d224a542f2f0e2b2abe2f51da07d683f196827de9f2fc803a0c92fde2328e1a1f1bd704a98f2f4582031332fde2026881f04cbdebe01f942b0e2f05513b8931f2fa6a482034),(309,0xf1a205ab10330242f0a9ea5a77f2fcd04c47e4f2f00d80562f5d5a189084476f1a9ea5a77f4065d0c669997a42f008449782f00638163c2c3f0ebadc565fbe29b039d8d1f10447a355f2f003269cd3f2f104a72991f00039b039d8d1f0431c1054f91da07d683f105cc9554f003328e1a1f12c2de5cf942b0e2f1334ce831f88ed7120a3d1f05327c27ef2fc2ac00ee91f71da07d683f0de6e5ae),(255,0xf2f0814d5135fde2328e1a1f0a998ee2cf2f021660782fde2026881f012332b7df2f7dac39d24f2f0c347c5201f542b0e2f0d72da87cf2fc67c839cdfa8b1079922702f016c2cdb01f2fc086e39211f2f1b252e06f51dd094025f0693a30e7f2f6672e163bfde2026881f05cbed9251f2f65d1ee07afde2026881f0192b4be6),(249,0xf2f4884d4657f2f0345946e7fbee2026881f0ab2c25e11f2f107eb15d5f742b0e2f0e5275a21f2f61c9236c01f4a0417581f059c7dde7f2f3a16707ecf2f17e12c202f542b0e2f1bd704a98f2fc22143c701fde29a51f19d3e9e7bf2fc921a16b8fde2641f15b9d55caf3a5ebc62c8aee32f0d0881c24f2f6a9b27eeb),(338,0xf2f066b9314f5d5a189084476f1d9ae8cb7f003c5c3c77702f1e95484b5f914e466255f0e95484b5f7405775d7e0a9dd3b2f039ac94e3f9a789441286a1b35f09a559eb5fbe2336426508a42f173216256f2f7667d6c64f2f15c8048bf009bb5ce4a4e1102f1084b62bf5d89cdcdbb27e42f1b7616876f2f47ad5ab791f206ce67b4ed9a42f1016c8441f2192cc7b15e6642f0945510c2f9db929ee29e24f1a706802bf2fe49bd39d2),(276,0xf2fb23636a2afbe29b039d8d1f03b4db0d81f0039b039d8d1f00d6155a2f91a7ddd4d1f0a706802bf2fce5175d33f2fa23636a2af2ddc4ce2e465c522f1a0cd45231f2f799de43721f2f0c0e0457fbe2c5c3c77702f0069a9112f2f099aae75d1f2fadc1b7781f51da07d683f108b065d1f2fde7c720b03f2f51239bb8f8e490d369b9ae84f16760a05c),(317,0xf9d2daa530cb64f0154d9a3df00c8cac8a4ab1fb0179676cf91a48aed3cd1f652bc3936f6dade56485d1f0b0e66218f911b2d60a3f09d45e18f6dd66d82e98d1fb77a67ad8f2f55b555cdbf2f0d875e5b7f51da07d683f55b1391bef2f2c5d87a0a2f2f1c25a4562fcea866c86e69e942f0c9abb9e2f9dbcb503c7816f1c2706645f00638163c2c3f10a698c76fbe29b039d8d1f1c9b63102f2fab82448d1),(275,0xf2f05c8048bf51a4d2b048ab1f08d1a3467f2f3614480c71f2f038571714f6d4da84255d1f1016c8441f91da07d683f104945325fbe29b039d8d1f5ce2c9183f2f30d5e7ec03f2fa23636a2afbe2328e1a1fa7494c039f2fb282a82ba2f2fb23636a2af545b25b81f154c172bcf2f62e5e54912fa8b1079922702f103a9d5af91dd094025f521e77d01),(288,0xf2f0288606b42f2f0459c27bafbe504c123f165568954f0003026881fa7581b619f2f7315648181f2f1d8c2c3a6f542b0e2f101dc5a14f2f12068181af2f172964804fe9eeda1bd8aee32f108ed0e83f9dbcb503c7816f04790128df0039b039d8d1f10ea38155f00638163c2c3f065833801f00c8cac8a4ab1f0de925b891f2f90a0596b71f71aad05d63f6d7e649ae),(297,0xf6d7dceca65d1f0c0b9bc1ef91da07d683f1c5803a943f00c2dace61f164bddeb31f2f43c6154721f4d7acc62d3d1f0303be089f911b2d60a3f1ae81c2d2f00c2dace61f5dc5b258bf94ed82b81f0b53514241f6a61a9581f188a2b245f9452503f19d45e18fc851e460488d1f03562e1661f2fc96e96ca11f2f005276cf51add2b605f1c38b59c6f2fded50ddd81f2f109c11564),(349,0xfbe504c123fb2dd0c9e5f945e2722a1f1a06aeb12f3a8e9545dcde4e49b2f10b72259f9d5114287cab1167f007add861f009c429caba5f1091267e3f1647848ba961293d0c2f10d28454f9a489163d8b2e167f106a54212fbe8993d631191e6f1060b2771f2f0922356bf2f10625a1f5db3e64bc33c1622f10e80a015f2f00c19e3b2f2f00ea4aecf2162726aa72b194f0bc0c3897f9d5a189084476f1bc0c3897f61ca41160711ce62f0ec976ae6),(200,0xf2f06854e3a4f2f05d24505f5d5a189084476f1e5e91da4f003c5c3c77702f1ed4a2c01f914e466255f0ed4a2c01f3405775d7e0a9dd3b2f105387adf9a489163d8b2e167f108e17e31f009993d631191e6f10daa5118f9d54251a88208072f0052e62e1)]
def scB:List (Nat×Nat):=[(251,0xfd7dd665234d7d5c2c6c1f45115bf9d506e6529e1fc400d11f00638163c2c3fa9888f9174b5e23f628bef00604c123f6f94b792f4f003641f2f9e68b485b7021561c2f9634e4f9a4ee62565a1507fb86b9f9d8920ae03d3f7b67ef00638163c2c3faf9174b5e23f11f003026881f8f00604c123f4f94edd3faf003641f6),(253,0xf3ae915800e40a42f2f9d27724cbe89f4f91a4db7b4f4f003026881f4faf94625fe3edd3f3f9e9db58c192c9a11c2f49e1f9a723d67caa9059f4f9db3e0d8ebb5f3f91186dde13c3f5f003026881f7f6dd991c82234a42f2f0039b039d8d1f3f613eab444eb8a0b1c2f4f9deca113d5a7f4f0270bd64e4c4110aa32f99828),(228,0xf94ba071f749e2f0066958b209d1f1d4f2f312021fde29a51f01df2fc65c42f4ac951481f01df2f6ad7a3f742b0e2f1d4f2f656d1fde50071f6a57f6a9310481f49d5f00c582c8b4d290b1c2f134281f0039cd799cd9a42f0b3ccf94bd097881f678ebf6a9435023fa456cf94e1581f63595),(231,0xf0039a51f4282fc8e1838835d1fd74a2f91da07d683fa21a1f94e7c1585cb91fcbd76f2fbed951fde5667881f3385f8a6981e637d1fa72385f74ba071fad281f2fbdb1c5f000c81ee61f173112f0039ea123f49aa7fde5c82f4529f003641fba592f00cb131f29a81f2f331723fde5c82f702bb),(227,0xf6a9310481f03d421f94e4bc2fd2211f003641f3a0a2f003641f2e0e1f0003641fb5cf006c82f6d81f6a6cbd381f696bf948b064f8553f20050bac31f8e216f0039a51f9e216f003641f2f00cba9581fcc758f0039a51f424d4fde2641f8a07f2003641f4d2a8f4aced5276977842f36606),(243,0xf2fd911d4fde241b9733c3fae45f94e1581f55091f0039a51fd9d6f003641f92a6f6a964960c8d1fc0d67f942b0e2feeb71f0062da5553d71f4a4f6ac0097057d1f9a8677f94ba071f3be634f6a6711d1a1f6be64f942b0e2f68e21f0060071faa59f6a9310481f2817f94b2574f66aaf6a92db3bd6d1f4b72a),(208,0xf945295323f9d824f6a3dbc681f36899f94e1581f13627f6ac082be61f1b40a2f2fb87e92f74bd6b2fa7742f2fb76d71fde5c82fc156f00cb131f12dc2f2fb61302fde5cc7023fb4b621f006c82f2326ef00cb131fab391f2f541d9fde2641fdab1af006c82fc70d),(194,0xf6a6cbd381fbb04f942b0e2fbc551f003641fa6301f0003641fa3e1f003641f669bf006c82f135f0009c4881f7b84f6a9e366c31f61aa9f2f5bab4f742b0e2f6e152f2fb2331f00cb131f6baedfde5c82f420af2fb36afde29a51fcb96f2fb1021),(188,0xf4a90aa281f0974f2f2c461f742b0e2f385af2f589c1fde2641f9b43f2fea31f0095c11fec772fde2641fd819f2f29ab1fde2641f014b2f003641f8b23f00cb131fd819f2f71273fde5c82f74441f2003641fb8cdf4a9801a255d1fc51be),(227,0xf94b80dba4f139c8f6a077b681f9aba3f94e1581f5447f003641f45bd4f6a691a2651f2be3df94bd6b2fd2666f003641fa2e54f003641fe5862f00c283881f781c3f0093d3f652ef00cb131f2d8a8f003686023feb431f0093d3f83822f00cb131f6a512f0093d3f8d63f6a367c381fc555),(190,0xf942b0e2fdad5f003641f9736f003641f51311f0003641f0da8f003641fc715f6a9e366c31f6504f2f8815f74e4bc2fd5b3f2f52dd1fdee2641f7504f2fb815fde2641f16b3f2f9c88f4a01a2481f80c74f942b0e2f79841f00cb131f35b61),(179,0xf2f61cfde5c82f164cf003641fde201f20cb131f2fde5c82f0097f00cba9581fa1823f0095c11f5937f2f0b291fde2641f44c9f0093d3fde87f0095c11f38e4f2fd4afde2641fb0651f0039a51f71551f2fbed7fde2641f0514),(245,0xfc826e0cd248d60b1c2f14d6f00662d6661622f33c95f91a7ddd4d1f51a7bf94bb231d08ab1f1408f6a9310481f89eb1f2065348bd6d1f96e1bef745295323fa0af2f57ed68f4a3dbc681f3dd01f003328e1a1f48319f9452503f2f0060071f7f6a6cbd381f4201f942b0e2f4b16f003641fb33af0039a51fbcc4),(252,0xf8a36c48e61f8b1def942b0e2f283b9f00cb131fde502fde83d3f67c1fc88aea4cb84b842fd8535f91a7ddd4d1f70928f003328e1a1f5a892f003026881f151151f94e1581f84314f6a90b3e75cb91f89d61f948b064f5277f6accc07209d1fe8291f9452503f3019f0060071fe9e1f6a6cbd381f5be51f948b064f02201),(224,0xf6a396a5d17d1fea1c2f94e1581f46993f00ce157881f73ca1f0093d3f75e3f6a0ddbd13f9cdc2f942b0e2f57073f003641f65902f003641f9b2f00cb131f4b12f003641f1eb46f006c82fdb12f6a367c381f1687f9452503fa298f0039a51fee38f003641fa5d5f6a00838e61f5ed21),(227,0xf9452503f37c1f00cb131fee5ef006c82f2c705f0003641fe33af0060071f67c1f6a62be9255d1f02da2f009063aa4fac591f94e1581f38252f003641fe05ef6a9931be61f4ebd1f942b0e2fcc902f006667881f6e861f6a0ddbd13f442ef942b0e2f01152f003641f49a61f003641fea23),(234,0xf0003641fcde42f003641f0a44f6a00838e61fdeb71f9452503f2f0039a51fde803f000660781f10c71f003641f2f00cb131feeb71f006c82f00c71f00cb131f3f003641fbeb71f00030b581f3f3a22eda0bebd342fe5cdf9db68cdb8a542f6c7a1f00662d6661622f387c8f9142e275e39d1f93a4),(242,0xf6dd969b683d1f8934f911b2d60a3f8765f00634e7ab1fc7c9f9452503f248f0039a51fd1a1fc82d3cdc63d1f1b541f911b2d60a3f39e02f003026881f47d2f0003026881f770ef00604c123f8b12f942b0e2fd313f006c82f3413f0003641fdb12f0003026881f3fc8e914eab1d1f2cb1f91da07d683f0577),(238,0xf003026881fa093f003026881f697df94e1581f4c89f003641f70eaf6ac9574881f89c1f003026881fd6c1f9452503fc9d21f0039a51fd5e3f3a2e09b4e15c8a81c2f60ecf9d5a189084476fa3531f911b2d60a3f5d1df00634e7ab1f819cf9452503fcdbcf0039a51fb947f6a66ea1881f2f948b064f2),(251,0xfc8e64350d577842f3d864f91abc938ec702f1446f6da9433d63d1f06b72f911b2d60a3facc64f003328e1a1f906c3f9452503f8622f6a0ddbd13facdaf9452503f485f0039a51f38df003641f7d43fc8b6c45453d1f2847f91da07d683f4674f003026881f2ba2f003026881fdb7af9428991fd013f6ac9574881fe27b),(263,0xf003026881f2cd4f9452503fc977f0039a51f0a88fc8ecd1cb0616a42f1244f0039b039d8d1fdce4f911b2d60a3f6574f00634e7ab1fb9e3f6d4009de50860b81c2f01df91db6477b4e9a42f4cd4f003ce5977507ceb5d02f09d8f2fcab95f748b064f7a06f6accc07209d1fb571f009e4c77cb8d1f9127f2fc342fde2328e1a1f63301),(178,0xf2f9a031f742b0e2f41b73f2f832c3f4a0719b1a1f2815f2f8ec71f742b0e2f5c461f2f10711fde29a51f6b011f2f885e1f4acc53a1a1f3f2f3f7455b44f5cb4f2f78c81fde29a51f6cb4f2fc8c81f4a69e3738369842fc977),(243,0xf6dd969b683d1f25e8f009ec53927a5504eb2fd7b3f2fc8680af413e3b184223642f76141f2fa59554f30a29a3606ca3622fbd0da3fde2328e1a1fdc5e11f2f59e5cf742b0e2fdcc53f2f08a34fde50071f0251f8a6981e637d1f5d1bdfde534e7ab1f1ca41f942b0e2f86bc1f2f73163fa8bd5a8683d1f92d1),(231,0xf560d62aaa2c91f435711fa8bd852041ca642fcaa171f2f4a79ef7177b75bb1f59d59f2fb27285fdeebe3ca56ab1f1a9c4f2f8b5d6f4da790155eb3fa0d186f2f6d876f717ab9b453f8b344f2fdb7a61fde504c123f8d6671f2f44301fde2026881fc1092fb481570071fbc251fde5c82faec91),(203,0xf2f5ddd2f4a343dd13f6d47df94e4bc2f82131f2f6cc01fde2641fbe1b1f003641f59eb1f0003641f2d671f2f35b15fde5c82fd82fc827127683d1fd8f91aad05d63f76b32f2f08a16fde2026881fd4dabf003026881fd3e62f942e019881f01ac1f2fb7521),(216,0xf4a343dd13fe15af942b0e2f083f003641f5792f0039a51fc825fc82d3cdc63d1f9c96f914e466255f9db2f003bba1409b91fac7cf2f513a5f945a060071f72bc2f4ac712e13f59e14f2f74b94f94e4bc2f4485bf003641f42338f4a0417581f0b3f2fe7e5f742b0e2f60171),(200,0xf2f3e151f4ac6e23881fad531f2f2a826f942b0e2f02b4ef0039a51f67129fde2641fe4b9f0039a51f3f6a6959281faecf6da641c4d1d1f76e03f2f94144f71da07d683f345b11f2f5d7021fde2026881f72c22f2f783e3fde82b44651f08d26f2f0dee3),(197,0xf74b741b81f2697f2fed5e1fde2641fccee9f2fea17af4a61a9581f77e951f2f337ce1f94bd6b2f5422f006c82f8e216f4a0417581f617a1f94e4bc2f920e1f2f41632fde2641f6c05f003641f87682f6a608a9e61fb1057f2f44b0bf742b0e2f29b5),(192,0xf2f5a8ef00cb131fde757fde5c82fe7c8f2f50154f4a0a77c13f3ab1f942b0e2f50711f003641f28111f00cb131f3d411f2fb51e1fde2641fb9d6f003641fd153f0003641f6c16f2f961cf6a63860881f8d371f94e7224fec7ef006c82fc9551),(186,0xfde2641f8a3f2f31862f00cb131fa0b7f003641f8c4b1fde2641f5501f0039a51f7d13f6a30a3181f4b052f94e7224fba9f2fd9dcfde2641fa01bf003641fd3daf003641fb7b13f00cb131f31b3f2f9437fde2641f8b24f003641fb4a3),(243,0xf0003641f0409f2f5ba7fa8e5118cc823642f901b1f2fcc8b33fde8c429caba5fd27ef003c5c3c77702f0ed6f911b2d60a3f5b9af00634e7ab1f2879f942b0e2fc8af003641f09af0039a51f45b5fc82d3cdc63d1f4b85f91da07d683f7d67f003026881f92801f003328e1a1fdb801f00c8cac8a4ab1f46d01),(244,0xf942b0e2f2d8a1f2f0e303fa8bd5a8683d1f4284f911b2d60a3f9e84f94b17d8881fdbcef2fb1b4f4a61a9581fada9f9452503f45cf6a04e0b353fba01f948b064f2ccef6a3668e485d1f3f6d40542b1615642f9a521f00662d6661622fba79f911b2d60a3fd446f94881535409d1f3f3ae809b10330242f54d1),(295,0xf00682c5431adc57bb2f8cddb3f9d5cb8c462c9e522fa3be17f2fe28845fde803dbda4e2694f4dcb1f00039b039d8d1f8aee41f2f022ce1f7177b75bb1f354c97f2f54c31af4ddab80701c3fcdcde2f91a7ddd4d1fbd3402f003328e1a1f230c51f94ba071f47ab61f3a5d5bd6c431642f919b8f9db68cdb8a542f3a23a1f003c5c3c77702f2d854f00620595616c1102fda5a1),(230,0xf2f8a9661f711864241b702f40682f2fd09b61fde2328e1a1fc93a2f2f75c2af742b0e2f271ef0060071f603f6a6981e637d1f165e1f00634e7ab1f0e13f942b0e2f0b4bfc8bd5a8683d1f8331f00cb08cae395842f9d2e44f2f1504e5f7177b75bb1f1b6bc7f2fc50ccaf003026881f7e46e5),(213,0xfdebbcc3246ab1f147eaf2f297996f94ba071fc6eb01fa8eb88e45eb3f391d62f917ab9b453fd5705f2f2d61c4fde2026881fbcc92cf2fa5d4c2fde2026881f22591f94ba071fe97d7f2fc251afde2641f168bf2f2d95b1f4a3dbc681f50e92f94e1581fd3433f2fa58e9),(218,0xf4ac082be61f7dcd52f2f094c8f94bd6b2fb17a5fde2641f250bf2f38b1cfde2641f726c2f2f92bb3f4a343dd13f38758f94e4bc2f10c73f003641fbc436f003641f8a112f0003641fcced2fc884a47683d1fc326f91aad05d63f56b94f003026881fde6ea1f003026881fb252),(241,0xf94e1581fa2a11f6a01a84881f9222f942b0e2f954b6f6a343dd13f29311f942b0e2f1023f003641f30281f0039a51fb2c6fc82d3cdc63d1fd98af914e466255f2a911f20050c43a1d71f7b478f94e4bc2f28bdf4a3a58581f3f2003026881fed52cf94e7224fed52cf4a37e3481f3f20c27e3585d1f0c2a7),(217,0xf945a060071f13e02f6ac712e13fb87daf94e4bc2f1b671f003641facb75f4a0417581f9a07f942b0e2f3f2f26331f0095295651fae216f6a31c8c13fd3876f942b0e2fd5928f00cb131f1e52cf003641f6c5b5f003641f035c3fde2641fda8f20cb131f7e216f000660781f3),(248,0xf0060071f3fa88ca0c86415642fec8b07f911b6058a4c3f21186f6d71d14407d1fa6129f91a7ddd4d1f630cd2f6dd62ba9d8b91f826941f2fbd61cfde29b039d8d1f9ae496f2fee97b1f717ab9b453fd416561f2f2342c5f74ea2d981f4529f6a641e681fa80121f94ba071f4ad86f6a07c3be61f9444d2f2f5a0b32),(214,0xf94bd6b2fd735c2fde2641fa18e1f2f662d7f4a6ab1c931c3f2b12b1f00604c123f73607f94e1581fb2361f6a3dbc681fa831f94e1581fe4ebf6a906b2651f982af2f63c98f74e4bc2fb706f2f50901fde2641fb6031f6a0417581fed1ef94bd6b2f713b3f003641f59603),(217,0xf003641f7c481f003641fa61d1f00cb131f925bf2f7a503f4a31c8c13f1ed21f94e4bc2fd092f003641f83ea3f003641fc25c1f003641f2c34f00cb131f6484f003641fc6673f006c82f3be1fc8b0a9dc63d1f4088f91aad05d63fce85f003026881fad751f003026881f3e92),(216,0xf94e1581f27a51f6a3dbc681f17521f94e1581f3765f6ac082be61f134f94e4bc2fdb21f003641f2a692f6a0417581f6e121f94e4bc2fb74d1f003641f40c02f003641fe4621f0003641fa44ef6a0a77c13f2cbf942b0e2fe84f003641f6937f003641fd00cf0003641f0c56),(208,0xf003641f7c35fc8b6c45453d1f6514f914e466255fe1d5f003026881f6d81f948b064f90e2fc859b5296bc71f90ea3f2f1b6e3f71da07d683fd135f2f18ce2fdeb2dace61f5d81df2f6c7241f94872a2f7f4ac712e13f920af2fba606f94e4bc2f5fde2641f9b1d2),(190,0xf2fa0387f4a0417581f2f942b0e2f2f6ac6e23881f9b96f2feb8d2f742b0e2fbe681f2fae283f0039a51f26c01f4ac951481f2f948b064f2fc82a3a74d1d1f629e01f2f267d51f71da07d683f9c292f2f4c48afde2026881f22e33f2fa79c5),(205,0xfde82b44651f7278f2f04a66fde2026881f020e73f2fc55455f74872a2fd6a23f2f2b386fde2641f64de4f2f05a29f003026881fb8891f003641f34d411f4a3a58581fa1a32fb4e4bc2f94c23fde2641f78892f6a96cb9e61f166c7f2fb6a6bf94e4bc2f5e1dd),(202,0xf003641f8178fdebb131fe0c06f2f8b24a1f003641f96728fde2641f2f2fc1462f4a0a77c13f02e02f942b0e2f6b085f003641f9999f00cb131fe5daf003641f047a5f003641f22e86f2003641f72bf6a63860881f329b3f94e7224f79e49f003641f88cb5),(210,0xf003641f03459fde2641fc57df2f09de1f00cb131f99321f003641f0dacfde2641f3f0039a51fda8f6acee95be3d1f27383f0092b44651f6937f2f69002fde2026881f4b705f94872a2f3f006667881fa1522f006667881fe3908f006c82f03872f6accb5581fbeb71),(179,0xf9452503feeb71f6a30641651f28e4f2f62082f74e4bc2f3f2f75c2fdee2641f48e4f2f26081fde2641f3f2fe5c2f4a01a2481fb325f942b0e2f93d84f00cb131f575af2f51122fde2641fc05ef003641fab1df003641fbe803),(193,0xf00cb131f3f2f3fde5963e13feeb71f0003641fceb71f006c82fbeb71f0003641f00c71f6a0c1e6e61f41551f2f6ed7f74e7224f51551f2fded7f006c82f726a1f0003641f3f003641f336a1f4a90aa281f5ba8f94e7224fd16ef003641faecc1),(231,0xf003641fbed21f003641fbb463f00cb131f275af2f19d7fde2641f90266f003641f2cb3f0003641f3f2f5178fdee560781f2fc8ee9014b823642f283021f00638163c2c3f330e8f91a7ddd4d1feadcc1f6d71d14407d1f9811f91a7ddd4d1f562ef00c233917cb91fb565f00c87317a8d1f74a4),(238,0xf00604c123fd47eaf94e1581f2ee1f6a3dbc681fa9d41f94e1581fd4ebf000c81ee61f1458fc85868d2acb3f3ecef91aad05d63fc2971f003026881f88583f003026881f21671f94e1581f1395f6a3dbc681f96daf94e1581f3f6ac082be61f323bf942b0e2f974df6a0417581fc2db4f942b0e2f589c2),(214,0xf003641f4f6a0ddbd13f2be1f942b0e2f3456f003641f2f003641fa456f0003641f5be1f003641f4fc8b6c45453d1f44b3f91da07d683fc1a1f003026881f976f003026881fb2621f94e1581f148f6a01a84881f6c74f942b0e2fe0441f6a0417581fd9e1f942b0e2f8348),(227,0xf003641f5846f0039a51f8c1fc8bc478c3e9b1f3ecef911b2d60a3fae93f00c2dace61f406ef94ed82b81f5ee1f6a61a9581fdcb33f94e4bc2f4f003641f115d2f003641f4f6a90a13881f243af942b0e2fa951f6a37305ab1f57c1f948b064f77c1f6a034003d3d1fc6c12f003026881f3),(232,0xf00c2dace61fa6c12f94bd6b2f3f006667881f14d6f6a3a58581f9e803f942b0e2f2f003641fae803f003641f3f6a69503881f7e803f9452503f3f00cb131f4f006c82f5e216f00c5b6a057d1f3f3a8b92c4106b142fae2cf9db929ee29e24f73d8f00638163c2c3fe0271f0039b039d8d1f68ba),(255,0xf00039b039d8d1f393a1f911b2d60a3f909ef6d4753e22eb3fd079f91da07d683fe2acf003026881fb1c6f003026881fb0701f0003026881fba0bf003026881f29ef9452503f4653f0039a51fd17f3a5808e197db342f0584f9d84d8c96d296f4579f00c790db89e14bc1fe8da2f2f5eea1f71147e05e7ab1f838a2f2fe64e4),(211,0xf4d18dc278eb3f89375f2f96d02f71aad05d63fc97c6f2f7573ef003026881fc9175f94ba071fcebdefa882a13255d1f7e36f2f55c52f71da07d683f960c1f2f2b421f4d17842b0a8d1f57116f2fb022df71da07d683f825b9f2f96ad3f74b17d8881fa5826f2fe0d0b),(205,0xf6a61a9581f653eef942b0e2fc5865f4a0417581f6bd92f942b0e2f5c153f2f3e7cfde2328e1a1fe85f2fce691fde29a51fb85f2f00da2fa8518b74d1d1fdecf91da07d683f2c65f2f88ce1fde534e7ab1fcecf942b0e2f5d2df2f81efa8873660488d1fc6064),(186,0xf2f282af71add2b605fac7cf2fe96fde504c123f59e14f2f945e4fde2026881f0d832f2f2a49fdeb2dace61f9d0c8f2f2b0a1f94e4bc2fa56afde2641f9b28f2f41a32f00cb131f97a33f4a37e3481f25183f2f58711f942b0e2f954a1),(201,0xf0039a51fae281f4ac951481f2501f942b0e2f6e441f2f5e132fde29a51f6de9f2fcc26fde2641f65102f6a9612a1a1f0c3f942e634fad411f2fe39d1f003641f9a642fde2641f76d31f0003641f1c16f2fcd3dfa8e3ac6230d1f56a1f914e466255f4544),(220,0xf942e019881fc77df2f83125f4a0417581f2fcedac3b2c8aee32fe1a85f2fd84a3f7db929ee29e24f5a1c1f2fd41c6fde29b039d8d1fa3ab6f2f26b18fde29b039d8d1fc5903f2fd2992fde8e0a9ebab91fa1b02f2f28e11fde29b039d8d1f30694f2f240552f714a933b33f6836),(214,0xf2f37968fde2026881f63ee5f2f649971f4dade56485d1fc0b7af917ab9b453fa5826f2f96181fde2026881fec42cf2f046a22f94ea2d981f47166f003641f722e1fa85b503255d1f534afb1aad05d63fd99b3fde2026881f49b5f94ba071f5447f006667881f2f2fa4c23),(191,0xfa8ba444801ab1f2ce5f2f0e725f71aad05d63fe78bcf2f09ad5f003026881fe837fdeb2dace61f9b451f2f202b3f94872a2f7f4a97ea581f1d8a2f2fa6d38f74bd6b2fa5826f2fd5167f003641fe2a59f6a3a58581feda61f74e4bc2f2f2f9),(207,0xf003641f2ea61fa82842598cb3f0a1a1f91da07d683fd6071f003026881f953af00c2dace61f26daf003026881fd1601f94bd6b2f26daf003641f58252f6a3a58581f80eaf942b0e2f24828f6ac6e23881f3f2fcd8bf74e4bc2f2f203641f0e8bfdee2641f2f2f3),(197,0xfde2359a057d1f3fc85d65365e9b1fbbd7f2f9427f71add2b605f6d72f2fa857f003026881f136ef003026881f35ee1fde2026881f757df2f8ea31fdeb2dace61fd6531f2f7c47f2fa4625f74e4bc2fa8175f003641f2937fdebb131f6d72f2fc8c01),(228,0xf6a37e3481fd6093f94e4bc2f42582f003641f6b612f0003641f989b4f003641fd0bd2f000660781f5132f0039a51f4132f209eedde61fa4625f003641fa4625f2a0713b13fea8fb42e634f415cfde5c82fea8f2003641f115cfa8e3ac6230d1f0e86f91add2b605fc16ef003026881fe96b),(207,0xf003026881f6a3d2f003026881f996b1f00c2dace61f775af2f60592fde2026881f5d033f94e4bc2fdb89f003641fd07e1f00cb131f075af2f67a6fde2641f30eaf6a01a2481f9452f942b0e2f55a63f003641f2f0003641f4c5b1f003641fb374f6a66ea1881f3),(219,0xf2f8178f74e7224f3f2f7178fde5c82f2f0003641f3f2f3f2fa4625f2a0b1b02494484ebb2f2e4cb1f6daa927dd0c3f75011f91a7ddd4d1f58d95f003328e1a1fb3d34f003026881f74894f94e1581fe4642f0039a51fb2492f3a837c04ca4e542f9636f9db68cdb8a542fe8602),(276,0xf003c5c3c77702fd6a21f0039b039d8d1f9b046f91419a30dee28bc1f12cef948b064f5633f6accc07209d1fb298f6da672928777842fe87291f917ba3aecc702f6eeef9452503f6147f0060071f31c1fc827127683d1f9106f911b2d60a3fd658f00634e7ab1fa61bf9452503fd15bf0039a51f1d94fc82d3cdc63d1f5a54f003ea53d37de742fd37a8),(244,0xf911b6058a4c3f21186f6d71d14407d1fcd984f91a7ddd4d1f496821f6dd62ba9d8b91fbc1b1f2fb73c4f7115c7117cd1f794dbf0093a7ebd2c3f624b4f94e1581f3c52f00ce157881f507df006c82f962d2f003641f38caf6a0ddbd13f786b2f94e4bc2f10411f003641f807b2f003641fb7c42f003641f4503),(226,0xf00cb131f1a93f003641f979c1f006c82f3ed1fc8b0a9dc63d1f69b31f91da07d683fa1aef003026881fb4ab2f003026881f51301f94e1581f57d2f000c81ee61fbd16f6a0417581f732f9452503f3251f6a0ddbd13fd98f942b0e2fb7041f003641fd0d9f003641fc7c3f0003641f5767),(233,0xf003641fe106fc8b6c45453d1f3184f914e466255f3ae2f003026881f8db2f00c1d35100d71f87182f2fdb11f745e2722a1f258df6a0aae8057d1f47cbf2092b44651fb16d1f74b741b81f516a2f2f48a26f006667881f65d46f4a61a9581f5d831f94e4bc2f6036f003641fc21af0095295651f2),(227,0xf003ca1781f4ba5f2f30c7fde29a51fa464f6a0a77c13f986b2f9452503f22c1f00cb131f0cd9f006c82f4d663f0003641f08a3f8a63860881fd7661f94e7224fe6d42f006c82f2d981fde2641f2137f2003641f45c44fde50071f12c1fc8eed516e823642faa1c1f9175571bada5f787d2),(248,0xf6d41baaad6d1f71391f91a7ddd4d1f89b5f003026881f73382f00921c085cb91f6ac2f94ba071fdca81f6a0d6be6a8d1fd37681f945295323f72919f6a3dbc681fbcb4f94e1581f1226f6a906b2651fc5674f2f2b74f745b25b81f218f6a04593121c3fa8621f009063aa4f72281f94e1581fc8bc1f003641fe1442),(219,0xf6a9931be61f38461f942b0e2f64a83f006667881f46444f6a0ddbd13f0785f942b0e2f4615f003641fba8df003641faa86f00cb131f7029f003641f2793f003641f30e1fc8b6c45453d1f67b5f91da07d683f2f003026881f7f003026881f98d1f94e1581fcdc7f003641fb229),(228,0xf6ac9574881f1ae2f942b0e2f1ba3f6a0417581f0a7ef942b0e2fbc46f003641fbb511f0039a51fdd31f6a32791a5ab91fb9b74f2f3a7cfde860bd287d1fb8d73f0092b44651f42d61f003026881fd382f94ed82b81f2a7d4f00c30a881f3927f0009c4881f3f6a66a51651fb18bf2f485b2),(195,0xf74e7224f7a671f2fd4a51f4a37e3481f08b2f942b0e2fa1237f00cb131fc6d11f2f4d271fde83d3f3f0099e2323f3f6a0c1e6e61f00201f2f1323f74e7224fd18d2f2f338a1f4a37e3481f8ec3f94e7224f79e21f003641f2c061f006c82fda482),(185,0xf00cb131f8a33f2fdabc2fde2641fed54f003641f10e1f0003641f93acf2f2b51f4a68d91935d1f2f003026881f4f94ed82b81f3f003026881fb1a38f003026881f3f003641f7f0093d3f5f6a09131651f2f94e7224f2f6a37e3481f2),(241,0xf942b0e2fb1a38f0039a51f3f003ca1781f3f00cb131f7f0060071f5fc8292e559141642fdca7f009c429caba5fe3443f91a7ddd4d1fc9271f003026881f8c0b3f0036b405409d1fa4181f9455529881f45d2fc8e101598cb3fb182f91da07d683f2c831f00604c123f4d14f94e1581f7d751f003641fdeb5),(207,0xf6a9931be61fcd42f003026881f2a1f9452503fb427f6accb5581fed36f94e4bc2f2381f003641f5192f003641fe7d7f003641f1b43f0003641fb92cf009294e29d8d1f2f003641f4f6a6623d6a8d1f2f94bb62da4f2f6a96cb9e61f3f948b064f3f006667881f3),(260,0xf3ab131b26d5b142f1a33f9de3e92913d44f1649f0039b039d8d1fa1e3f0039b039d8d1f4052f911eb973429d1f3957f6d1d82b835d1fd3e1f914b4409b3f5e2df6d7b4bc2c5e14bc1f31b4f2f4b53fde2336426508a42f95393f2f0dba4fde29b039d8d1fd0822f2fa7cd1fde8e0a9ebab91f6bd5f2f66091f717464652cd1f3426),(226,0xf2f35984f0069d6b209d1fbb5bf4dade56485d1f6d5b1f91aad05d63fe67ef2f97a61fde2026881f162d2f003026881f23251f94e1581f75631f2f7b1c4f4a965b2094ab1f3a2c2f2f0c391f745e2722a1fae2f2f7ab7afa82842598cb3fc53b1f911b2d60a3feadcf94b17d8881f49621),(213,0xf6a61a9581f1b85f9452503f45cf00cba06881f0027f2f99791fa8843407a68d1fbc041f2fae081f91add2b605f3adbfde8063aa4f44c4f2f6a642f74edd90071f1512f2f30111f003026881f00def4a0417581f7d3f942b0e2fd756f6a0719b1a1f1162f948b064f3e1a),(220,0xfc8e6128230d1f77ae2f91add2b605f4b58f009063aa4f7e464f00c2dace61f3abef2f2b5e2f745b25b81fa9844f00cb131fb29c1f2fa6931f4a37e3481f742af9452503f2ed4f0039a51f7e13f6a66ea1881f9b05f2f0a42f74e7224f1eec2f2f9dae1fa82d5a6c3476442fd158),(246,0xf009e0a9ebab91fa38f0039b039d8d1f559ef91a48aed3cd1fa9ebf0039b039d8d1f41211f003026881f1ea72f00604c123fe8831f94e1581f0cdd4f6a074180c8d1f3f945295323f3fc8516c7507b91fc7663f2fb0571f71add2b605fd6361f2f71524f74ed82b81f9ace1f006667881f2fc825c220a3d1fcea82),(231,0xf91da07d683f0888f00c2dace61fd24d3f2f98d27f748b4b423fad881f6a96cb9e61f3f94e7224f3f00cc570c61c3f2fc884b6365e9b1f767a2f2f12001f71add2b605fb3c21f2f84131f4d7acc62d3d1f1528f91add2b605f63a92f003026881f146c1f00604c123fa8132f00c2dace61fb752),(195,0xf2fd0e85f74e4bc2f5036f6a3a58581fe7313f942b0e2f1c7f00cb131f431b3f2fe7804f4a37e3481fed36f942b0e2fc726f0003641f6036f006c82f592cf6a66ea1881f080bf2fe9302f74e7224f626d1f2f2e032fde5c82fb464f0039a51fa464),(283,0xf3a28e0e2446e34ebb2f9cb32f9d2daa530cb64fe926f91dda8454edc3102fa642f009c1d056ed9a42f02b5f6da9433d63d1f3e76f00cb08cae395842f062bf911eb973429d1fbdd11f6d4753e22eb3f3a9f911b2d60a3faea24f003026881f6e73f00634e7ab1f2ed1f942b0e2f8093f006c82fb093f0003641f3ed1fc8ec165453d1f9d44f911b2d60a3fe62a),(249,0xf00634e7ab1f4e34f00658b4dd2ab1f3f0092b44651f3f6d44493a39d8642fb9a51f36642c1cc39d1fd2afc8e101598cb3f1043f91da07d683fae43f003026881f2727f003026881f52aaf00c2dace61f38b8f003026881f72f9452503f5b1af6accb5581f3692f9452503f62dcf003641f1c06fc889286594a3842f5),(318,0xf0039b039d8d1f9e31f003c5c3c77702f5f914b4409b3f6d16f6d1c79918ad4a522f8bcaf003336426508a42f8963fc5a1cbae0b6b6936b2fd4b5f9a167b8c70d4b508fe31f9d577b8cd5a84fdd74f00662d6661622f7356f914b4409b3fa8b8f003328e1a1fe732fced41e3297db342f5ab1f9d577b8cd5a84f4344f003c5c3c77702f1621f6197848ca64740b1c2f1ab1f9d827a83c0a4b473d02fe2a611),(213,0xf2f0ecd1f71da07d683f4c503f2f361e14fde534e7ab1fcc571f2f816d1f742b0e2fc4d52f2fed28fa8e191d8e8d9a42fe2211f2fca351f41c71d91d0b0442f2b41f2f372f7db3e64bc33c1622f6d4f2f76ae3f71147e05e7ab1fd6d66f2f362a9f4d18dc278eb3f3a8e2),(196,0xf2f37ea6f71da07d683fc4ec2f2f7c784f4d4da84255d1f0023f2f1501f71da07d683f47cdf2fa4d4f4d17842b0a8d1fae1c2f2f6d621f71da07d683f40165f2fdd8fde2328e1a1f481a1f2f139401f942b0e2f4b713f4a0417581fbc7a1f2f3a864),(188,0xf742b0e2f143a3f2f2b3c1f4a0719b1a1fe45c1f2f08b03f742b0e2f7e002f2f75641fde29a51f86dd1f2f983e1fde2641f11b21f2fa66dfa82a3a74d1d1f726bf2f659b1f714e466255f74822f2fa82bf4da34590488d1fb2861f2fb581),(192,0xf71add2b605f6145f2fe6721f00604c123f3a4e5fde2026881f5a47f2fa894f74edd90071fc127f2fb342fdebb131f6145f2f8659f4a37e3481f684df2f8ac31f942b0e2f3a05f0039a51faa442f4ac951481f7ce61f2f011d1f742b0e2fc1e8),(164,0xf2f357fde29a51fb3ed1f2f07d1fde2641f37711f2fe1bbf4a9612a1a1f73541f2f40802f742e634f937df2fd628fde2641f1c2e1f2f072fde2641f85e6f2f13dafdee2641f986a1f2f48e7fde2641fe2d31),(228,0xf2f01531fa886c73a85d8642f6ce22f2f3ec4fde2c5c3c77702fd5204f914e466255fbbe63f6ddc06c922702fe2891f2f56511f714e466255fd659f2f38781fde2328e1a1fb268f948b064f5ebafe820c6d9b791ee62f3014fde8c429caba5f1894f2fdda1f71a4d2b048ab1f2025f2f2e04),(238,0xf4d77797b3eb3f7e8bf2f3b721f714e466255f17032f6ddc06c922702f9a69f2f55231f714e466255fc2681f2f3adbfde2328e1a1fe8db1f948b064fd2511f3a2a138a92e330d8b2f95aaf2f80432fde8993d631191e6f101781f2f5475a3f7d8cbba2a1722fb326d1f2fb361abfde29b039d8d1f25e76),(227,0xf2fb1b861f416b9855c993842fcbdb1f2fd4092f7de26d5ba17d5102f8ae59f2fe54aefde538163c2c3fd8f2f6c0561f7177b75bb1fc32def2f20dd1f4da108cc17d1f5888f2f65312f4162726aa72b194fc8dac1f2f62b63f7d8068b540114fbd3551f2f650861fde538163c2c3f88e251),(221,0xf91a7ddd4d1f29a81f2f61a752f4d71d14407d1f839c1f91a7ddd4d1fc5a91f2f34b222f4d11ebd3c2ab1f6d3d7f2fa89e2f717ab9b453f3ccbb3f2f1c26efde504c123f30614f2f6ec64f74ba071fca1af2f2d6a2fa8bb626b3eb3f613e4f91aad05d63fb6a02f003026881fc148),(231,0xf003026881f50d3f94e1581f08931f6a01a84881fd85f2f98773f742b0e2f41a6f6a343dd13f3241f942b0e2f6437f003641f2322f0039a51f2241f3abb89556aa0442f91932f9db929ee29e24fcd954f2f57c44fde29b039d8d1f323d7f0039b039d8d1f60ee1f91a7ddd4d1f31861f2fc8711),(256,0xf4d4aac1dab8d1fe534f2f30b32f71da07d683faec47f2fd2476f4d77797b3eb3f3211f91da07d683f4e44f003026881f94a8f94e1581f2584f6a31cec1a1f9431f942b0e2f4705f3a23e6c491cd342f1a9f9d2daa530cb64f35df003c5c3c77702f6c3f20c790db89e14bc1f28bdf003c5c3c77702f28bdf16679b46bc702f2),(215,0xf6ac9880737d1f2f6ddc54d0c107642f8b751f2f2c762f71147e05e7ab1fa5883f2f81261f4d18dc278eb3f6055f2f248d5f71aad05d63f1a9c4f2fa59e5f003026881feb9af74ba071fc29df2fca547f003641f6e216fa85b503255d1f3ad2f2f6683f71da07d683fd0e51),(216,0xf2f44b42f9487c9385cb91f0e52cfa88ea9d2acb3f4d1ef2f88c75f91da07d683f63b1bfdee2026881f9a108f2f8dda11f94bd6b2f31549f6a61a9581f566c21f942b0e2f8bd04f4a0417581fda193f94e4bc2f3f003641f70273f2f40826fde2328e1a1fb85f0039a51fc85),(201,0xf2f1a263fa8518b74d1d1f3f91da07d683f5d981f2f5b224fde2328e1a1f8d981f2f842a1f745b25b81f2f2f7d7afdee2026881f2f0039a51f2f3ae292486130242fb0021f2f06209f7de3e92913d44fae084f2fce21a1fde29b039d8d1f44171f2fe6d53),(217,0xfde8e0a9ebab91f5ac35f2f8d031fde29b039d8d1f90e87f2f9aa91f714a933b33f53831f2f80292fde2026881f272d11f2f323831f4dade56485d1fc6679f2fe75b21f717ab9b453f693bf2f85241f945295323f959b3fa85b503255d1f6aa1f91aad05d63f12847f2f38945),(189,0xfde2026881f3b34f94ba071f85bd4f6a641e681fbaa81f94e1581fb7405f2f9b577f003641f2fa884034801ab1f8c962f2f4c82f71aad05d63f21ba6f2f83526fde2026881fe73cf2f75693fdeb2dace61f20c71f2f1567f74872a2f3f2f2),(216,0xf006667881fba2221f4a61a9581f0da66f2f026d3f94e4bc2f3fde2641f0e2b3f2fa4a94fa82842598cb3fdc063f91da07d683f6dda4f003026881f8598f00c2dace61fb2795f2fd9a74fde2026881f59435f94bd6b2fee535f2f925d2f4a61a9581f97312f94e4bc2f0bb61),(194,0xf003641fe6184f003641f74e8f6a90a13881f95d15f2f5c1ef742b0e2fd7404f2f3855fdee2641f4f2f3f003641fcb98fdeeb08a057d1f91a38fc85d65365e9b1f32131f2f311df91add2b605f5af00604c123f7d4dfde2026881fb1c1f2f22152),(201,0xfdeb2dace61f64262f2f0b7af94e4bc2f01912fde2641f369a1f2f07341f00cb131fadb12f6a37e3481fc9ac2f942b0e2f91854f0003641fc9763f003641f18002f4ac951481f3501f942b0e2f721d4f2f033a1fde29a51f57545f2fa96dfde2641f9a112),(210,0xf6a9612a1a1fe314f942e634f999c4f2f007a2f003641f0371fde2641fab51f0003641f94285f2fc2391fa8e3ac6230d1f28311f91add2b605f4d901f2fab29fde2026881fea881f003026881f9a57f003026881f454ef00c2dace61f16a2f2fd7e71f74e4bc2f43a9),(186,0xf2fe58bf4a3a58581f2c7af942b0e2fb0b5f00cb131f3e62f2f6207fde2641fd013f6a01a2481f2c52f942b0e2fe7c4f003641f2258f00cb131f53a9f2faba2fde2641fbcf003641fe1351f6a66ea1881fc309f2f8ba7f74e7224f0409),(210,0xf2f5ba7fde5c82f9ea5f2f826ef0003641f2fde2641faea5f2f726ef1a5856e837aee32fe4b01f9d2daa530cb64f7c22f00c8cac8a4ab1f64edf2f4d752f71a48aed3cd1fd8a5f2f3d571f4dade56485d1f5d7df911b2d60a3f45cf00c275797d8d1f5c521f2f3c632),(228,0xf742306a7a4c3f2f003641f2fc821cdc6288d1fdadf914e466255fe22af942e019881fdd83f2f77503fa88cad3172983a42fdd36f2f3335fde538163c2c3f3ce02f2f77b01fde29b039d8d1f11211f2fb3bcf91a4d2b048ab1f830cf00c2dace61f3516f94872a2f3fa8e2a242d3d1f928b1),(213,0xf2f7d05f91dd094025f2d9d1f94bd6b2f1d493f6a61a9581f7ecaf942b0e2f30e91fa8ed7120a3d1f4501f91da07d683fe467f2f60b1fde2328e1a1f907af2f173c1f94e4bc2f7f4a3a58581f3501f942b0e2fea03f2fa7ed1fa8b1079922702f7231f91dd094025f9422),(220,0xf2f2d9a2f003026881fb6e21fde2026881f3296f0003026881f8e7f2f18791f742b0e2fd3a2f2f83792fdee2641f2f003ca1781f3f0060071f3f3a5ebc62c8aee32f03c2f9dbcb503c7816f91b4f2fc2d31fde29b039d8d1fc9e8f00638163c2c3fbb471f00c8cac8a4ab1f9ab11),(210,0xf2feb1b1f71aad05d63fd124f2fe6a6fde59d6b209d1f328a1f00c2dace61fb71af2f52204f4d7acc62d3d1f6a9f911b2d60a3fc1721f00c2dace61f94edf2f2ca53f74ed82b81f2a2cf2f2631f4a61a9581f6b2e1f9452503f15cfc851e460488d1f0eb81f2f89421),(266,0xf71add2b605f875f2f918c1fde504c123f8434f2f467e1f745e2722a1f5492f2f90215f1ae4026d9bc530d8b2fe55a8f9d2de9716665894fda84f616b9855c993842fbc87f9db68cdb8a542f51888f0039b039d8d1fc4b23f6132d72bd0b1842fe5a1f9db68cdb8a542f58d9f6191029059d14bc1fe48cf2f82536f7d8068b540114f03ee5),(274,0xf2fb8645fde29b039d8d1f86303f9177b75bb1f9a422f6da108cc17d1fe137f0095d3a4a842a42f4bbc4f2f6e5a41fde8c429caba5fa49b4f91a7ddd4d1f90692f6d71d14407d1fdcacf00c81ae61e4a594fc3a71f0039b039d8d1f50232f00638163c2c3f5ca86f91a7ddd4d1fa8132f003026881f5116f6d41baaad6d1fa949f91a7ddd4d1f2d912),(253,0xf003026881fc8371f0032ced52cb91fb2d19f00604c123fe4221f94ba071fa9281fc882a13255d1f973d1f917ab9b453f295b1f00604c123fbba13f94e1581f1367f6a3dbc681f6bb9f94e1581fa6891f000c81ee61f8357fc85868d2acb3fbc7f91aad05d63f4a74f003026881f79831f003026881f7445f94e1581fc0b7),(208,0xf6a3dbc681f0ba5f94e1581f3f003641f2257f6a9931be61f388f942b0e2f4b14f6a0417581fb5462f94e4bc2f3f003641f84aaf003641f2f0003641f2f003686023fe5e5f003641f2f003641f06e5f0039a51f2f3a2b519261cd342f4be5f9db929ee29e24fc1aa),(257,0xf0039b039d8d1f6776f0039b039d8d1f3e19f0039b039d8d1f9896f91a7ddd4d1f32c1f003026881f2605f6dd0c55aa2ab1f5acf91da07d683f5e06f6d4da84255d1f6ddef911b2d60a3f719df6d4753e22eb3fd901f91da07d683fed76f003026881fc003f003026881f3d98f94e1581f62c1f003641f103f6ac9574881fa301),(258,0xf942b0e2f0404f6a0417581f6f942b0e2f4468f003641f81c4f0039a51f888f3a5808e197db342fd44f9de3e92913d44feba4f0039b039d8d1f2c23f0039b039d8d1f5daf00039b039d8d1f476f0039b039d8d1fb471f00c790db89e14bc1f1d5f2fd6ac2fde2c5c3c77702fe6c21f91da07d683f7d952f003c5c3c77702f84aa1),(265,0xf94e19422a1f2f6a9a6a8209d1f3fce4b59e10330242f43991f9de3e92913d44fc2e76f0039b039d8d1f57cbf009e0a9ebab91fa29d1f2f6ed47f717464652cd1f93692f2f85ed5f0069d6b209d1fa0d2af945295323f260a41fa85b503255d1fea6bf91aad05d63f7036f003026881f46e41f94227e981f6036f200ed2062cb91f76ae22),(221,0xf4a61a9581f2f94e4bc2f3f6a31019057d1fb8ddf2fd9151fde2328e1a1fd464f942b0e2fa464f6a0417581f2f6d143ae07cb3f9a9f91da07d683f358a2f003026881f2493f00c2dace61f47bbf003026881f12355f94bd6b2f789f6a61a9581f73aa1f942b0e2f0ce55f003641f3),(230,0xf6a90a13881f7cc1f942b0e2f1ce6f6a0aae8057d1f2f003328e1a1f2f8d465b64ac9b1fd23e1f91add2b605fdbd03f00604c123f2ae21fde2026881fe037f94edd90071f039f2f20cf6a0417581f641c2f942b0e2f6a862f0039a51fa34cfdee560781f3f6a0719b1a1f42c1f942e634f5ac1),(255,0xf006c82f22c1f0003641f5ac1fc880bbec0d58442f10532f009e0a9ebab91f0e461f0039b039d8d1f20e82f91a48aed3cd1fc8014f0039b039d8d1f31211f003026881f42a7f00604c123fc345f94e1581f1c09f6a074180c8d1f3f94227e981feeb71f003026881f3fc8516c7507b91f36d92f2fdc082f71aad05d63f5a931),(221,0xf0003026881f25a9f2f6dad2f74ed82b81fe80d2f006667881f2fc825c220a3d1f5b073f91da07d683f9d1e3f00c2dace61f41845f2f2a725f742ea8423f2f006c82f66b21f6a96cb9e61f3f94e7224f3f00cc570c61c3fee803f006667881f3f003641f3fc8e60d9c3e9b1fd65a1),(215,0xf2fd2d72f71add2b605fa8eef2f5d2e2f74be6444d1fcbc3fc8ba582de1d1fdd39f91add2b605fbb1af003026881fd9bef00604c123f98141f00c2dace61f140af2f222a1f74e4bc2f4036f6a3a58581f413c3f942b0e2f66ed2f00cb131f09633f2f393f4a37e3481f5692),(216,0xf942b0e2f2825f0003641f5036f003641f534df003641f93e7f6a66ea1881f1ec11f2f15ad2f74e7224f39c12f2f5393fde5c82fa464f0039a51fb464fc886125c3476442fe3d6f00039b039d8d1f8963f914e884a56c3f2f0066da8d509d1f3f94bea62cd2c3f4f003641f2),(241,0xf3ae127946aaa3522f695a1f2f5aecf7dbcb503c7816fdd36f2f868d1fde538163c2c3f3ce02f2fc9272fde29b039d8d1f433cf91a4d2b048ab1f9671f2fba1b1f4d77797b3eb3f6d3f91da07d683f3904f003328e1a1fb6c21f003026881f7d3f942b0e2f01d61fc8b1079922702fa5bf914e466255fd4ea),(255,0xf942e019881f443cf3aeeda1bd8aee32fe922f9dbcb503c7816f6c8bf0039b039d8d1fde331f0039b039d8d1f6731f0039b039d8d1fe74e1f00c8cac8a4ab1f2129f2f18121fde29b039d8d1f9d6af91da07d683fe1331f00c2dace61f156f2f952bf4d7acc62d3d1f2f91da07d683fee62f0003026881f3f003026881fbe58),(270,0xf003026881f9c71f942b0e2f235cf003641f3fc851e460488d1fe2301f2f17e41f71add2b605f0009f2f38b91faea476a28dc530d8b2fe4871f00ccc9299612c39fd9ef9de05d1674462fd37c1f000c595e38c7e522faa74f91d7057de1f2a541f6da72840b2e2694f0754f9112c5a7dad1f8cb2f00c233917cb91f08001f00985c7d88d1f9eda),(234,0xf009063aa4fecc1f003026881f2996f9428991fadf000c81ee61f74b1fc8e101598cb3fec5f91aad05d63fe307f003026881fdd471f003026881f7c71f003026881f2aa4f003026881f7797f9428991f49f6a691a2651fd521f942b0e2f1ca2f6a0417581f8954f9452503f4902f6accb5581f3681),(273,0xf9452503f73e7f003641f5de1f0003641fc152f3a5808e197db342f35bf9de3e92913d44fa127f0039b039d8d1f3841f0039b039d8d1f2a68f9112c5a7dad1f5d26f6dd0c55aa2ab1fe301f911b2d60a3f24d6f6d1d82b835d1f8b31f914b4409b3f4419f6d1c79918ad4a522f2ddef91488aac2b702f75462f0039b039d8d1f2f003c5c3c77702f2),(280,0xf94b59eaab1f3fc821cdc6288d1fac5f91add2b605fdb22f009063aa4f8d82f94857822a1f2f0039a51fa152fc820c6d9b791ee62fdc6f009c429caba5f6577f91488aac2b702f0de1f6d736238329000cbb2f7998f610ed007d457194f9f9d814cb6ce8a4f1226f00039b039d8d1fdf6133e2acdaa7c994762fb6793f2faed81f7d2694ad17761622f629b6),(230,0xf2f8512f4100c40864d1294fccb54f2f1eb33f7de3e92913d44fe6817f2f11242f91a7ddd4d1f9e216fae765c236023642fe1e1f2fd982f7de3e92913d44fc423f2fc944f71a43ae366ce3102f3fce490d369b9ae84f5471f2f015f7de3e92913d44f0cac4f2f77105fde2c5c3c77702f3eca1),(209,0xf2f2901af91da07d683f92311f94e1581fde502fa85b503255d1f75d94f2fb94c2f71aad05d63f3f003026881f30935f2fc6e44f7428030b56ab1f2fc82842598cb3fcbe41f2f9373f71da07d683f09201f2f5804fde2328e1a1f902df2f06653fde2026881f34491),(203,0xf942b0e2fc94d1f2fba56f1a205ab10330242fc26bf2f4287f7d5a189084476f726bf0065d0c669997a42f1b441f2f1105fde538163c2c3f1d115f2f7eb7fde29b039d8d1fed18f2f64e5f71a4d2b048ab1f2f2f5fdeb2dace61fd6533f2f3a36f74872a2f3),(201,0xfc8e2a242d3d1f8d473f2f5a94f71da07d683f7a182f2f690d3f003328e1a1f04a41f942b0e2fb0651fa8ed7120a3d1face61f2f95e72f71da07d683f5471f2f69d7fde2328e1a1fec731f2fc5d3fde2026881fbd751f2f3856f742b0e2f20041f2fa4061),(187,0xfa8b1079922702fdbe81f2f87891f71dd094025f0b0cf2f9b021fde2026881f3b902f2f78d01fde2026881f8d8af2f292bfdee2026881f94ba1f2f42e8f742b0e2fadb1f2f27091f4a0417581fc12cf2f04a41f742b0e2f902df2fc6881),(239,0xf2f49c4afbe29a51f6a721f2fc84dfde2641f19611f3a5ebc62c8aee32fc656f2fa4331f7d5a189084476fa5cbf003c5c3c77702fd0b8f914e466255f31b8f3405775d7e0a9dd3b2fa9e8f2f44081f7a789441286a1b35f76b94f2f0bd91fde2336426508a42fe899f2f78b6fde8bb5ce4a4e1102f4b264),(236,0xf2f59d3f7d89cdcdbb27e42fd3d9f2f08372fde5ce67b4ed9a42fa983f2fa7c66f4192cc7b15e6642f1343f9db929ee29e24f5ad11f2f5464fde29b039d8d1fed604f0039b039d8d1f6414f91a7ddd4d1f6ad11f2f35e4f003026881f2f4dac2669c465c522f188c1f2f048b1fde2c5c3c77702f4423),(238,0xf2f831d2f71da07d683f81d2f2f4d694f94e1581f4f1a57a4269b9ae84f93c31f9d2daa530cb64f3b151f00c8cac8a4ab1f92d31f91a48aed3cd1fd179f6dade56485d1f87d7f911b2d60a3f25cf6dd66d82e98d1fd08df2f79131f71da07d683f9d571f2f15c04f74e19422a1f2f6acd91d46ed9a42f3),(225,0xfced720c15d7e3522fa5301f2f7a17f7dbcb503c7816fbb96f2f99b32fde538163c2c3f928b1f2fd259fde29b039d8d1f1a03f2f67d2f71a4d2b048ab1f5e3bf2f68942f6d4da84255d1f0d121f91da07d683fc597f4d4da84255d1f3f91da07d683fe955f2fea994fde2328e1a1f2aed),(232,0xf2f23d14f745b25b81f15541f2fc3033fa8b1079922702f1c01f91dd094025f3291f2f3cb73fde504c123f4b96f0003026881f04cdf2f14152f742b0e2fba36f2f31501f1aeeda1bd8aee32fce93f9dbcb503c7816f16851f0039b039d8d1facb5f00638163c2c3f4ac6f00c8cac8a4ab1fd0572),(232,0xf2f18842f71aad05d63f41571f6d7dceca65d1f4eaa1f91da07d683f757d4f00c2dace61f138d1f2f558b1f4d7acc62d3d1fcc4df911b2d60a3f0954f00c2dace61f73821f94ed82b81fc31e1f6a61a9581f4eacf9452503f15cfc851e460488d1fca722f2f0d5a1f71add2b605f8d5af2fa1562),(283,0xfde504c123f8219f945e2722a1f2433f3a8e9545dcde4e49b2f5ed6f9d54251a88208072fbc7f91dbebd017c31592f5f6d10e12ccba77a42fab22f009c429caba5f78b4f917ba3aecc702f5681fce147240b5a3ea951c2fb866f2f7503fde8993d631191e6f5342f2f6421f7db3e64bc33c1622f47a7f2fc924f4162726aa72b194f8e8bf9d5a189084476f5e8b),(172,0xf61ca41160711ce62f009af2f7a17f7d5a189084476f9a27f003c5c3c77702f2091f914e466255fce81f3405775d7e0a9dd3b2fea51f9a489163d8b2e167facd1f009993d631191e6f957bf9d54251a88208072f74e2)]
def p0B:List (Nat×Nat):=[(403,0xff3001c2885092fccc763e4dba9d57e77ae40505f18d4674d245ef4c244496b0e574fbdae24d15d47f00136408db62a8f6c0d8504b112f4b152805c6f1e4624d2be981f4a33a2fb1b37e09431bfb4ca8238a6f1a6d6150993f4ab045f1a61dc20d85f008c82fb6e9ecabbc7f001a25f10aa0c0e4afec1cdb700cd65ea111e047fb5cded230b92f4d17a154674cb43b021fbb0ed2c22727f4ca5769aa627c8f1a3bdbc26527f00136408db62a8f632e356d82df4b152805c6f5dd78dbd977f008e1a1453f15d51054aa3),(398,0xf4ab045fbbccba760e012fb44dee28a6f058c0432752f4a4dc7f15318ce8e54f008c82f00aa2b063c8f3b2adaaa59db04a395f532193ecc7f4ca5769aa627c8fa168211e6c1f00813204e53154fb114c876bb1f00136408db62a8fb6e99b27b83f4b9443292af158d1caa405f008e1a1453f1051c3b90c1f4ab045f0008e948391f008c82f0a1aa502701fec0c06e350468729c4d047f15981e9e4301f4d9a7c1647d35bee971fb16e5e3d482f4c37a89e9c582df685cd016332f00136408db62a8f63c4e61649),(431,0xf4b9443292af6dd80a685b1f008e1a1453f1a6081879a1f4a4dc7f1a14e22a441f3ba566cab6aaae9395f0a65127c23f4c37a89e9c582df6d3b36aee21f00813204e53154f58a282bc0c2f748ca374e4e055653ec047fabca15054cf4d2e48d7277ad2b34d1f0008395928f4cb8da939399721fab21e18012f748ca374e4e055653ec047f058053b11fc6cbd70e25d0c6ac72abe45f005d87eab0e71f4ac0561aeb3f5dd970414d3fb437e5918493154f00abc6d101341f4acb1d5fb490c18ceeb1f00856b2f005b773454e8fb42c808353f1b9ed7aed34),(399,0xf4acb1d5f53de1736451f00779b8b4a3a81bc130147f0582966d24203f00976842e162b04f0a6c23a0e623fb4176088e8e054f00a1ba2624e42f4a48394453f005d87eab0e71fb4b50bd353fb6e28c09ca8df4ab81e2f685980976a1f0071a0bcd13f100a1ba7a2d62f008c82f043547431b0ef0081a238a6f0671915350ee1f00130e2f659e255c6d633f00002871453f1009c995a954f0008c82f105dd0047e952f008c82f100372046ed3f00856b2f1000585ee0361fb4713a2b04712c6395fb16438ba3da81),(353,0xf0023be032816bd4f6d31390638d6f4ab1e75f000e37e2719a1f00856b2f51d7565989d1f009bc738a6f1532b967d4e4fb493deebd13f15d395d4d78f4acb1d5f10a9ce9bac72f007a362f100bd14087c2f001a25f0a6e9ea2928f00856b2f10a16751b513fb496245353fbbc61ad3090e1f4acb1d5f5324961bea421f008c82f005ca9d9e271f00ec932f0001e22d1771f008c82f5d307037c54b2f00856b2f00033ed07534f00130e2f100481bb5de9),(436,0xf006a2493e53154f005121d8e3c1f00130e2f000580c779c2f007b1bd353f10a261deba3f00260d5f105aa55324fb4d6b8227c4466397ce047f0243bd7d98f4a55e668a6f580c5cc311dfb41118e97a4562d7313d746f1001c6e5332f4aae554b7d84694f000a64147161f00b4863e404f105dd512d491f78523b31c113c23c339047f53cdecbb7a44fb2b8a8ccac25d81395f5801e6b4da42f886ce890b8a79498935f5d721681188f00871cb5983fbdd83c403011f4acb1d5f148c02468ecc2fb42ce6cc4ce054f58a82e79791f4ad3554aeb3f10598bb064a),(396,0xf78debca093312c6395f0586cadd1341f4b1d1aa61c3fab78531c649f000eecd1e162b04f1222b37c3301fb36c2c7a26e1a8f1a142bd31786f4b161c58527f57396b5c587f001e3538a6f58031bce3221f4ab9d902453f0ee6e103d87f001a25f1a678554ca5f0081a238a6f00a63ccd66d7f00130e2f058b475211e6fb487456495e054f58ac93065701f4ad3554aeb3f00a19469a61fb412a5e4aed1b04f10099b4ab06f00871cb5983fa641aba9702f4acb1d5f005be6062efb4aaed55983fb16762a7ce3),(358,0xf4a52898f00539c6a86a7f78d81b35993054fb6e7ce144b1f4b255291197f6328b2d9e92f008e1a1453f10accc6246f00e8ab688d2f5d3a368b775f4a41137453fa1110e836a51fb4bc22b353f0a629a4215a1f4ab1e75f158424a99a3f001a25fb11eeb83051f0002871453f0a6e9497a34fb4294b2cd13fa6e7ceb68c82f4acb1d5f000a513b13f007a362f10abab44321f001a25f0532647e3af0094a168a6f10a16751b513f00675071453f00a063b6817),(431,0xf0097b7f00a6809a3ef0008c82f058c940969f00ed78d353f0008e98d19f00130e2f0058a88a5101f00130e2f005d475e3def789094663e98091395f6c2314347bf8631b73d5d6c7c9f15d3e505788f00e6d1de823154f153a3371655f00aaadd5339686b395f005807751b2f3bd1c0144a905db3272047f6d3e99126233f4c230ba534ecb008935f15dd8e087378f0091eba7e4c287c73bf58a94ae4b47f4b1d1aa61c3fa113c65b03d32f761d5643e4e18807935f1abd9e357da1f4c38dede2b20589fb3de6daa265f4bae97b54e15694f05d9562ae95),(387,0xf00871cb5983f05da6dbe37f006921eb04712c6395f00a1b01c7be52fb363174cc8e054f6ddceeca30dbf4b1d1aa61c3f6d8c714ecc99f008e1a1453f00a689b6a2f4a2b34d83a52b04f10abc63ba2281fb4439dd353f064436cbba7f4ab81e2f19562700cb581fb4b92aa38862a8fb3c4eeb8ae2f008e1a1453fbbc5e38da37af4a48394453f00a8b60ce2a54f008c82f58adb48889561fb4a14071453fb70e69986da6f4ab1e75fab1e8e672b79f008c82f68a1ad68a38f008c82f0a64c8ed751),(385,0xfb423031de823154f0a17d201941f4aac2cdcd13f058d211e928a1fb44ab4b353f10585514ed94f4ab1e75f10585514ed94fb4bc22b353f00a9bd9943f4a4e7a5f00585a4b9d41f001d78e5983f10add8d66abf008c82f005d39aae088f78ce2cc957beb76395f65a62dbda881f00813204e53154fb6e63ac983a7f4b161c58527fb1b448da58521f00871cb5983f040e6656b833f4ab1e75f6125e7de7e44f008c82f0532647b3a47fb44304bb3072a8f15d80d4acb2f4a4e7a5f05d3c1648c2),(373,0xf0015864453f10058500d182f78d379239561b04f100a6419143f4b255291197f10a56ba648f0078c68cd13f6dde2cccd17f001e3538a6f0532647e3af4acb1d5f1532647e3af78e6943b337054fb6e27694967f4b255291197fa64eca2e792f008e1a1453f00ad8204353f00e8ab688d2f5803e02a55f008e1a1453f1a60dc2aa032f4ab1e75fbb2e77c42294f001cac1453f00078cd4b9f008e1a1453f000a119c9d21fb4294b2cd13fbb754ac03b21f4a4e7a5f10005ddb369),(342,0xf008c82f005a1bab11f007a362f6804c23bab6f008c82f10a1b0666e884f00224468a6f100058a87501fb4100bd0453f0a6534a9d84f4a47548f05d72ce92ef008c82f0000000147741f008c82f00a9bd9943f0008c82f0a65b887da2f008c82f00537609e525fb479bb6deba054f10522425cb1f4a56b24aeb3f0058ad62211f00856b2f0058ad62211f0015864453f005328692902fb42ca805983f005aa55324f4a47548f005aa55324),(397,0xf00a5287453f10580c06ed4f3bcb166141da822a395f68077350364f4cb912e32261ac9fa69c7136826f4b0dc2605792b04fa16c369e852fb37b62b3dce1a8f6803024e981f4b95377ca57f15d11b4c7cf008e1a1453f10076627a24f4ab81e2f0537c4c5406f7882b032dba054f15dde4ad471f4b255291197f1000b7e4343fb3c2b08d25d2154f6d81dcbd9b4f4b255291197fa1606b1ce9cf4ab9d902453f0a1d90c7602f0099402453f10005ddb369f001737d9eb3f1537e136a49f00856b2f1580b76b13),(368,0xfb48e43b250b054fb6493432da6f4ad3554aeb3f0ab76c9d93af78dd5a333892154f105c12299e4f4b9d292eeaaf158a7aa62e2f001e3538a6f6d3cd95edb4f008e1a1453f1002aca6121f0078c68cd13f1a641301ea7f4a4e7a5f15d58435d42fb4309ea353fa6e494d08c4f4acb1d5f0a10892206f008e1a1453f1abcd86cea8f00856b2f1532647e3af000a79b5983f10005ddb369f008c82f10005ddb369f00856b2f00537609e525f006d12b8e8e054f053711c7eb1),(415,0xf3b76dabcb914462295fbbc62e2b8d5f4c38dede2b20589f5857bea332f00813204e53154f68acb791d73f00813204e53154f105eb8791a1f00e4ad1752e06b3fb69ea6e0351f00813204e53154fbb2a8c0be93f4b161c58527f15dd53595482f00813204e53154f0537b81d365f008e1a1453fa6e6ac04cbc41f4a48394453fa11b108aad632f008c82f105323320ac4f006aedc83a52b04f000a69e4a403f78111074e97054fa640361e327f4b95377ca57f6dd0a9aa23bf008e1a1453f105a1bab11f0078c68cd13f158aa609925),(371,0xf4a34555f10ab73b39521fb44ab4b353f5d3e3cbea3d5f4ab1e75f1ab2a0d66d92f008c82f100a1ba8aa101f008e1a1453f10a16278d4c1f00ea348cd13f10053ce9c971f00ae3c319372a8f105d39ab5765f00856b2f00a114dc4704f00549ba29122b04f10053ce9c971f7888e2ad414054f6d311906a82f4b9d292eeaaf158601b8001f001e3538a6f10a9bd9943f0008e1a1453fbb26289ec6b1f4a4e7a5f00005ddb369f008c82f10abc689381f007a362f05d44bbd0c1),(381,0xf008641e353f1058a8343e25f008c82f10a1ba26de05f0008c82f10a1ba28dc49f008c82f005d3e3280b1f0009add353f00005ddb369f00856b2f00005ddb369f00e31dacd13f15323899c971f008c82f15323899c971f009bc738a6f00537609e525f00ed08ae823154f100abc13ec16f00856b2f0a646baa95b2f782790777e46d8589c8047f6cb4c9dbb44f4b31d9b93556bd4f10018828a96f000a0981d76154f00553ac34c6f4ab3707453f10a8125b632f001cac1453f10acd8ae76),(420,0xf001327a1453f1a1601a69e1f00827d0aeb3f10a33586d51f0090913f1009a567c7fb4e11017a0712c6395f1005d77a585f008945243594694f1a16ee3c2e4f009869ddd27154f000a9eca6b2f4ac67e9453f005d7584dc1fb430b735983f058aede8583f4aec7c0553f1a6453085a3f78136c8383a5a807935f10581450661f0083cab1de8686b395f585b3dc16bdf00813204e53154f1a643ba802f00e4ad1752e06b3fb6412063d9f4b182448e4a154f15308d32721f00115c18493154f1000deb5946f00115c18493154fab21861c6e1),(402,0xf4a55e668a6f15302a40314fb49014c6e422b04f05de399e232f4a543a26983f1004497c817f009a71cd75a2a8f1a65ee137e2f78d56881e262154f6dd7a495943f4b9d292eeaaf0057edc9d23f009d505c0af0585d163c9f4a45e4ecd13f100a2338eef008e1a1453f100074e987a3fb425e87e823154f058ae043c51f001737d9eb3f0abc6a261ef4a47548f10057d3d94f78c01310c74d636395f100a9eca6b2f4b9d292eeaaf000a9eca6b2f00813204e53154f1587751e3a6fb3da1be439d3694f158aede8583),(423,0xf4b9d292eeaaf00a1a893b04f4a60e883467154f00a8125b632fb430b735983f15d3a80d831f4a47548f0a1601a69e1f7823da8a367e49110e5dbb6f68179deb57cf4b255291197fb5c690d1781f001737d9eb3f05894dc7d41f4acb1d5f0058b1507db1f78ea45d8be07dab395f158989440d4fb2ac21a4815e1ab295f000551d54bf4c3e73dd50c38e48935f5d3e8a544f4b0dc2605792b04f537b3deba012fb37b62b3dce1a8f5ddabd8db56f4b255291197f10abb00ced1fb354e2822b14694f00a97c77147f4b255291197fbb7890682b4),(364,0xf00871cb5983fbb741627646f4acb1d5f15dad2e975fb4a20ca353f0056b08ccdbf00871cb5983f0002698a0a1f4ade1c8f1a613ea36df78cb5d11463054f1053d27422f4b3c897b06bf00006d5e8c4fb3ba78933892154f63c4e6dad31f4b9d292eeaaf15376065871f001e3538a6f10051eb14d1f008e1a1453f00a63b11eaf4a45e4ecd13f0053c92cba62f007a362f0abcb607b031fb437b58353fb6ea2292452f4acb1d5f005d6ab285f00856b2f105c59db9aa),(426,0xf001cac1453f105583dd0b6fb497ee25983f05389546a2f4ade1c8f1587e0a5364f00856b2f153397c3082f783d0593125c072395f1054b5a0285f00149a486a39c39f10a21543c1f4b3c897b06bf0007cae3e95fb3953b9b98d12d7ece5f100a808c864f0094960cc2a30df10a6c9b64f4b9b33bc52a2b04f0053a819a82fb3dc0266c2e1a8f10a21543c1f008945243594694f058ada39d41f4b3c897b06bf0a1551652c3f762d7b3d473cb5ba0bae37f15cbcbee971f009a62559eb4a44bc11fb113481dcb8f4cad89bae58add4f058b7309294),(444,0xf00813204e53154f6ee46999255fb2430ee1e2c9436395f1a6407b7171f4c161110ac78e9740d4f68d9339059af00136408db62a8f10119e4d927f4b1d1aa61c3f04125320782fb363174cc8e054f153cb6d9863f0004328ac2ba64773bf65acc9641b81f4ba0a9c35ca2a8fa963bbc73c33f00813204e53154f105de59e422fb3c89a40d7d1b04f1052c6e2803f4b161c58527f146a34195983f4ac75468a6f10ae38e52c28fb4c1629d75a2a8f05d6c534932fb338913c0abd636395fbbcdb6e5301f4ba0a9c35ca2a8fa648bacab79fb35acc44cd13154f637d75bc5a),(401,0xf4b255291197fa6e94626a14f7666ca6ddb3433e20d4f6d8b8312b73f4c4ddca50208346495fa64bc4aa924f4b0dc2605792b04fbb209d64023fb37b62b3dce1a8f1a1b0bc3a4f4b95377ca57fb6402cc76d4f008e1a1453f0abd420ca4f4ab81e2f1a14e6c90174f7882b032dba054f05dde4ad471f4b255291197f0000b7e4343fb3c2b08d25d2154fb646ba306cf4b255291197f0abcb362076f0008e1a1453f1582ca3b91df4ab1e75f1a636d0c8a04fb4bc22b353f1000329115c1f4acb1d5f100a1ba7a2d62),(415,0xf008e1a1453f1058a30da298f001d78e5983f0ab75ba581fb48e43b250b054f53ca0bb5133f00871cb5983fb1650d5a091f4a4d7842e162b04f00a16cd3a403f78d105b9c8e79cc295fa1ba4b63901f00813204e53154f00accc6246f00e4ad1752e06b3fa1be57e8336f00813204e53154f68ad664b607f4b161c58527fa16a823bc582fb36a159a83b054fb6e65458655f4b161c58527f532887be666f4a55e668a6f00532d968101fb4aa55ae823154f0532647e3af4a55e668a6f1532647e3af786aa135da91b04fa114398a222),(364,0xf4b95377ca57f6856023c054f008e1a1453f1005b26736f0078c68cd13f6d34e77eb2f001e3538a6f1532647e3af4acb1d5f0585348bd689f009a71cd75a2a8f0053ce0c9b79f00856b2f000ece3a27b01f78500c51e262154f15d371baca2f4b9d292eeaaf10a557ca5c2f001e3538a6f1058263e8b5f008e1a1453f0002aca6121f0078c68cd13f15dd0a41b12f4a4e7a5f00594717e1fb4309ea353f058c940969f4acb1d5f005be6062ef0008c82f058b3c1dd22),(385,0xf008c82f10a6b5d91582f0009add353f1532647e3af00856b2f0532647e3af00871cb5983f10ab784c02d1f00856b2f00537609e525fb4e9915998a054f1008e98d19f4a56b24aeb3f105376a6504fb4b7ab79eb3f000a513b13f4a47548f000a513b13f001a25f000a6e22d704f00856b2f000a6e22d704f78a52baa82a8091395fbb2b9e3d933f4b974e5c48a154f58574e7b476f00988a5cdb94694f53702a84281f4ae7ce156d46bd4f100a1821341f3bd3a52448480a420d4f05d3e25732),(428,0xf0083cab1de8686b395f053eb492332f0083cab1de8686b395f058e743b9b2f4c3103107a836ddf1531ec6e092f00136408db62a8f5d8b8c6775ef00813204e53154f10a6809a3ef000813204e53154f5853055ecdf4b255291197f105a038c67df4a490526983f000a69e4a403f001a25f00532d968101f0066b4ac2193154f100a69e4a403f0092294453f0053c9c75906f785294c9752a5d1395f1a11a5a9b7f001b77282bc5bd4f158ae043c51f4b95377ca57fb11095432cbf008924a53b6154f058ae043c51f00115c18493154fab2b9e3d933),(443,0xf4a41137453f05d3e505788f7878aa578b92154f1ab2528cecf4b9d292eeaaf0a64789d8c1f001e3538a6f1a6600d7606f4a543a26983f05367e36e6af3b56a6ade5cd1aeada1047f6db8e5a3ba4f4ca6acda35ede39f14290907ec9f000298bcd85532b395f10ac1b5a364fb2c2b1c4cd3bb8ca395f00a1e83211f4c4ddca50208346495f0ab00c20a43f000aabdc28b8470495f1a186e0cb82f4b182448e4a154f00a8125b632f00115c18493154f10036bce901f00175858e563154f0580dc2dd82f00845ea51d06bd4f1003d583721f4ad3554aeb3f10580c52a7a1),(423,0xfb4a20ca353f0009a567c7f4acb1d5f000909835d61f00856b2f00ab204a1491fb400980d49a12c6395f00a3cb01a65f008945243594694f1a16a99957f4a60e883467154f10a8125b632fb430b735983f05d3a80d831f4a47548f153257980bf3be7e8b16e3628c9395fbb2a96c831f4c3103107a836ddf10587cb4386f00136408db62a8fb16cbeedac1f4b2d65b158d3154f10a942854c2f00813204e53154f1053d9e0e64fb3d7bd440baae01495f15d3a80d831f4b9d292eeaaf105d7584dc1f76c72c9263a6d8bc529d047fabc1962a16),(440,0xf4c99dbc18c108148935f10a699313e5fb2d12b9b60707dd63bf100e10da428f4cb912e32261ac9f680d9304c24f008b087dec800030de5f1abbe2b1312f008945243594694f1abea9c86ef4b255291197f05dad2e975fb35bce52dba054f1ab12cd8a0bf008945243594694f05894dc7d41f8619a7db06bf00a641d35314f78436360dd7687cece5f05d3c231142f00136408db62a8f000910010d6f00813204e53154f10a63b11eaf4b151a4a44d2b04fbb7d745d6c2fb3d208c4e97054fa6eb88d6ce4f4b255291197fbb25c93b724f00871cb5983f15dad2e975),(428,0xf4acb1d5f1051dbde38fb4343ea7493154f005583dd0b6fb34caa972ec3694f15389546a2f4b3c897b06bf00035c02183f00871cb5983f1a613ea36df4acb1d5f1a646144a403f00856b2f10ab784c02d1f3bcd473c4db17a07dcbe37f0057cde7507f0083cab1de8686b395f153cdd1025f4caed99753e76c0c395fb69e240cabf00150db5c5c7dab395fbb26b76ec74f4ba0a9c35ca2a8fab26b76ec74fb345e81ac6d08c97935f005a312043f008945243594694fa116291a6af4b255291197f5ddd5678d3fb36b8916da4287c73bf0a19abaea63),(432,0xf4b255291197f10a8e365211fb33520ecd161551b395f632050bd6e1f00136408db62a8fb1b54d6a251f00813204e53154f053cdd1025f4b9b33bc52a2b04f00ae1e4c4c1fb35bce52dba054f10a6ac8a88f4b255291197f10abb55c442f00813204e53154fab26b76ec74f00871cb5983fbb26b76ec74f000a2a00d194694f0a152ed7bb4f001737d9eb3f1a1ed3658e2f4acb1d5f1a61194adb1f78dedd2e8c5432b395f0058a2d75f4b9d292eeaaf100047c37e1f765435216147d8ec320e047f00a21543c1f007d417ce0d79ca141e047f63c9817d28),(458,0xf009a62559eb4a44bc11f10006e3bf4c3e73dd50c38e48935f005d7bd7b5f86525079a6748b5d4d22ec85f1058508a8c1df0097cd1acdc4694f10532334f0010d4c01b093cac130147f00ab73b402e93f0009dde18493154f0000a6ede3d47f008c82f10a69e69c6ad1fb4a8a14dd26c44f10ab2045f4abab291aeb3f00a6ec5c2a3b1f001e3538a6f10ab2045f0008e1a1453f005371223c265f00ce6e68b0669c84f10580c01f009e477b9b04f10a11912f00a8942a2cdad82e85f005376ad8c1df001935a885b090397eb05b7f00ab73be8c1df00e7135754500030de5f005376ad8c1d),(473,0xf005b04ecda0017d4f00a11912f00ab3ba386b7c3dd85f10ab2045f001ad16c3e53154f10a69e69c6ad1f004e26112556bd4f10ab2045f00a9983c27b13344f10532334f000d6935950554f005dd0a78011f00a17d4a2cdad82e85f1058adb0017c1f0076625d4c18e194f10a69e69c6ad1f00ecb95576b6be5b395f100a1623f0091aabc7b58a3e3bc2047f00abc686c531f0029b75714b947d8756f005dd0a78011f008cd0003c87dab395f00abc1502122fb476507ed3e45376395f005ddabad29f4ab543cbd793154f005ddabad29f006c7c76413c7c9f00580c01f00a50b823a853344f10a69e69c6ad1),(429,0xf00c9a09daab2bd4f00580c01f002478386c57f1053c975c531f00124340665d6c627a915b7f00580c01f00c567be0ad280252a3dd127f005dd0a78011f00856b2f005dd0a78011f001ab26d2b17943b16628ef100a1623fb4962453b09cc748cc694b7f00ab73be8c1df4abe9b85d468694f00a114803a3b1f00856b2f00580c01f0009add353f00585aed2c265f00130e2f10ab2045f001c13eb3072a8f00a699d702e93f00884ca8983f100a1623fb491833a2da2be5b395f005dd0a8c531f4ac64ab9ca99bd4f00580c01f001cac1453f100a699c),(452,0xfb410a7bd4cdbb76395f00580c01f4a74702bcbda135f1058ad1d9b62f00092294453f10053c46fb487aad111194620de5f000a1623f4a0c8cd1752b135f10abc686c531f0070a754d3b4023ed185f10a11912f003a5d371e47135f1053c9282a3b1f002b1e9956c3f10a16c8b8c1df001262e9cdc4694f10a11912f007370b693e2717395f0053c9282a3b1f009c082ba6f00a16c8b8c1df00e4aecd7493154f10a6940b9b62f00156144b83530c395f10a69e69c6ad1f00d1903c7778dbcece5f000a1623f0095ec66040154f00abc152ab62f009d5b70b34dc39f00a1ba2e9b62),(480,0xf00a6932eb416bd4f00053c46f003804a92da23bb09e8937f10abc686c531fb4b4cae053f00a16c8b8c1df4a47d123f00053c468c1df00a332ab2b7e7e68dc56f000a1623fb4b5147d5292055357094b7f10abc686c531f4a933011b5bc29453531f10a16c8b8c1df009dde18493154f10580c01f00a403040b7ab05e0225f100a1623f0047d0ea4c440e44756f005dd0a8c531f0076e7b21a294e33b81a6137f00058a38914f0047d3e5837b387b1832938f00058a38914f00130e2f00058a38914f008129a929c7dab395f0000a1b9d4cf00ee3233286627b4d8b05b7f100a1623f00813204e53154f1053c975c531),(401,0xf001cac1453f10a1ba2e9b62f0031a7a28444dbc73bf1053c975c531f006dad3a0683f100a1623f00856b2f100a1623fb42e7b031a25686b395f0053c975c531f4a5e190deb3f100a1623f009c46ad2e99bd4f10a6940b9b62f005daba45c2e31a20de5f1053c975c531f002cc62cd8816bd4f10a6940b9b62f00856b2f00a6940b9b62f0093039ade36a8f0053c975c531f008db2e2f0053c975c531f00d5a2693b8e054f10a6940b9b62f003997900014f10a6940b9b62f007730a4e6815430de5f10a6940b9b62)]
def l1Mix:Nat:=233649618647040
set_option maxRecDepth 500000 in
theorem certQ:checkStageQ qBlocksData qMB=true:=by decide +kernel
set_option maxRecDepth 500000 in
theorem certSC:checkStageSC sB cB scB=true:=by decide +kernel
set_option maxRecDepth 500000 in
theorem certMid:checkStageMid qMB scB pB p0B l1Mix=true:=by decide +kernel
set_option maxRecDepth 500000 in
theorem certSw:checkStageSw p0B l1Mix=true:=by decide +kernel
end Part3Cert
theorem OMA.solution : type_of% @OMA.S_mo_467292.main := by
 intro H hH
 rcases Part1Test.orthogonal_decomp_to_mub H hH with ⟨U,hunit,hmub,h2design⟩
 exact Part3Cert.no_mub_family ⟨U,hunit,hmub,h2design⟩ Part3Cert.qBlocksData Part3Cert.sB Part3Cert.cB Part3Cert.pB Part3Cert.qMB Part3Cert.scB Part3Cert.p0B Part3Cert.l1Mix Part3Cert.certQ Part3Cert.certSC Part3Cert.certMid Part3Cert.certSw
