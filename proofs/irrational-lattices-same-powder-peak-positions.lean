import OMAStatements.S_irrational_lattices_same_powder_peak_positions

/-!
Proof of Kaplansky's conjecture for irrational ternary positive-definite quadratic forms
(irrational-lattices-same-powder-peak-positions).
-/

namespace IrrationalLattices.QBasis
def formR (A:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ):ℝ :=
 ∑ i,∑ j,A i j*x i*x j
def formQ (A:Matrix (Fin 3) (Fin 3) ℚ) (x:Fin 3→ ℤ):ℚ :=
 ∑ i,∑ j,A i j*(x i:ℚ)*(x j:ℚ)
def castMat (Q:Matrix (Fin 3) (Fin 3) ℚ):Matrix (Fin 3) (Fin 3) ℝ :=
 Q.map (Rat.cast:ℚ→ ℝ)
def IsPosDef3 (A:Matrix (Fin 3) (Fin 3) ℝ):Prop :=
 A.IsSymm ∧ ∀ x:Fin 3→ ℝ,x≠0→ 0< formR A x
def values3 (A:Matrix (Fin 3) (Fin 3) ℝ):Set ℝ :=
 {r | ∃ v:Fin 3→ ℤ,v≠0∧formR A (fun k=>(v k:ℝ))=r}
def IsRatMult3 (A:Matrix (Fin 3) (Fin 3) ℝ):Prop :=
 ∃(c:ℝ) (Q:Matrix (Fin 3) (Fin 3) ℚ),A=c•castMat Q
lemma formR_castMat (Q:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ) :
   formR (castMat Q) (fun k=>(v k:ℝ))=((formQ Q v:ℚ):ℝ):=by
 simp only [formR,formQ,castMat,Matrix.map_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
lemma formR_sum {ι : Type*} (s:Finset ι) (c : ι→ ℝ) (M : ι→ Matrix (Fin 3) (Fin 3) ℝ)
   (x:Fin 3→ ℝ) :
   formR (∑ k ∈ s,c k•M k) x = ∑ k ∈ s,c k*formR (M k) x:=by
 simp only [formR,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 trans ∑ i:Fin 3,∑ j:Fin 3,∑ k ∈ s,c k*(M k i j*x i*x j)
 · refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
   rw [Finset.sum_mul,Finset.sum_mul]
   refine Finset.sum_congr rfl fun k _=>by ring
 · rw [Finset.sum_comm]
   trans ∑ i:Fin 3,∑ k ∈ s,∑ j:Fin 3,c k*(M k i j*x i*x j)
   · rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun i _=>Finset.sum_comm
   · rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun k _=>?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun i _=>?_
     rw [Finset.mul_sum]
lemma formR_continuous (A:Matrix (Fin 3) (Fin 3) ℝ):Continuous (formR A):=by
 unfold formR
 fun_prop
lemma formR_smul_vec (A:Matrix (Fin 3) (Fin 3) ℝ) (t:ℝ) (x:Fin 3→ ℝ) :
   formR A (t•x)=t^2*formR A x:=by
 simp only [formR,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
lemma formR_single (A:Matrix (Fin 3) (Fin 3) ℝ) (i:Fin 3) :
   formR A (Pi.single i 1)=A i i:=by
 simp [formR,Pi.single_apply]
lemma formR_single_add_single (A:Matrix (Fin 3) (Fin 3) ℝ) (hA:A.IsSymm) (i j:Fin 3)
   (_hij:i≠j) :
   formR A (Pi.single i 1+Pi.single j 1)=A i i+2*A i j+A j j:=by
 have hji:A j i=A i j:=by
   have:=congrFun (congrFun hA i) j
   simpa [Matrix.transpose_apply] using this
 simp only [formR,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
 simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,
   Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,hji]
 ring
lemma posSemidef_iff_of_int_values_eq {A B:Matrix (Fin 3) (Fin 3) ℝ}
   (_hAs:A.IsSymm) (_hBs:B.IsSymm)
   (heq : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     formR B (fun k=>(w k:ℝ))=formR A (fun k=>(v k:ℝ)))
   (heq' : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     formR A (fun k=>(v k:ℝ))=formR B (fun k=>(w k:ℝ))) :
   (∀ x:Fin 3→ ℝ,0≤ formR A x)↔(∀ x:Fin 3→ ℝ,0≤ formR B x):=by
 have one_dir : ∀ {M N:Matrix (Fin 3) (Fin 3) ℝ},
     (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
       formR M (fun k=>(v k:ℝ))=formR N (fun k=>(w k:ℝ))) →
     (∀ x:Fin 3→ ℝ,0≤ formR M x)→ (∀ x:Fin 3→ ℝ,0≤ formR N x):=by
   intro M N hmap hM
   have hrat : ∀ q:Fin 3→ ℚ,0≤ formR N (fun k=>(q k:ℝ)):=by
     intro q
     by_cases hq0:q=0
     · subst hq0;simp [formR]
     · set D:ℕ:=(q 0).den*(q 1).den*(q 2).den
       have hDpos:0< D:=by
         have h0:=(q 0).pos;have h1:=(q 1).pos;have h2:=(q 2).pos
         positivity
       let v:Fin 3→ ℤ:=fun k=>(D:ℤ)/((q k).den:ℤ)*(q k).num
       have hv_eq : ∀ k:Fin 3,(v k:ℝ)=(D:ℝ)*(q k:ℝ):=by
         intro k
         have hdk:((q k).den:ℤ)∣ (D:ℤ):=by
           fin_cases k
           · exact ⟨((q 1).den*(q 2).den:ℕ),by push_cast [D];ring⟩
           · exact ⟨((q 0).den*(q 2).den:ℕ),by push_cast [D];ring⟩
           · exact ⟨((q 0).den*(q 1).den:ℕ),by push_cast [D];ring⟩
         have hmul:(v k:ℤ)*((q k).den:ℤ)=(D:ℤ)*(q k).num:=by
           calc (v k:ℤ)*((q k).den:ℤ)
               = ((D:ℤ)/((q k).den:ℤ)*((q k).den:ℤ))*(q k).num:=by dsimp [v];ring
             _=(D:ℤ)*(q k).num:=by rw [Int.ediv_mul_cancel hdk]
         have hmulR:(v k:ℝ)*((q k).den:ℝ)=(D:ℝ)*((q k).num:ℝ):=by
           exact_mod_cast hmul
         have hqden:((q k).den:ℝ)≠0:=by exact_mod_cast (q k).den_nz
         have hqcast:(q k:ℝ)=((q k).num:ℝ)/((q k).den:ℝ):=Rat.cast_def (q k)
         rw [hqcast]
         field_simp [hqden]
         linarith
       have hv_ne:v≠0:=by
         intro hv0
         apply hq0;ext k
         have h1:=hv_eq k
         rw [congrFun hv0 k] at h1
         simp only [Pi.zero_apply,Int.cast_zero] at h1
         have hDR:(D:ℝ)≠0:=by exact_mod_cast hDpos.ne'
         have hqkR:(q k:ℝ)=0:=(mul_eq_zero.mp h1.symm).resolve_left hDR
         exact_mod_cast hqkR
       obtain ⟨u,_,hu⟩:=hmap v hv_ne
       have hN_v:0≤ formR N (fun k=>(v k:ℝ)):=by
         rw [← hu];exact hM _
       have hscale:(fun k=>(v k:ℝ))=(D:ℝ)•(fun k=>(q k:ℝ)):=by
         ext k;exact hv_eq k
       rw [hscale,formR_smul_vec] at hN_v
       have hD2:(0:ℝ)< (D:ℝ)^2:=by positivity
       exact nonneg_of_mul_nonneg_right hN_v hD2
   intro x
   by_contra hlt
   push Not at hlt
   have hopen:IsOpen {y:Fin 3→ ℝ | formR N y< 0} :=
     isOpen_lt (formR_continuous N) continuous_const
   rw [Metric.isOpen_iff] at hopen
   obtain ⟨ε,hε,hball⟩:=hopen x hlt
   have hq_ex : ∀ k:Fin 3,∃ q:ℚ,|(q:ℝ) - x k| < ε:=fun k=>by
     obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show x k - ε < x k + ε by linarith)
     exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
   choose q hq using hq_ex
   have hmem:(fun k=>(q k:ℝ)) ∈ Metric.ball x ε:=by
     rw [Metric.mem_ball,dist_pi_lt_iff hε]
     intro k
     rw [Real.dist_eq]
     exact hq k
   exact not_lt_of_ge (hrat q) (hball hmem)
 exact ⟨one_dir heq',one_dir heq⟩
theorem qbasis_decomposition (A B:Matrix (Fin 3) (Fin 3) ℝ)
   (hA:IsPosDef3 A) (hB:IsPosDef3 B)
   (hval:values3 A=values3 B) (hnotrat : ¬ IsRatMult3 A) :
   ∃(r:ℕ) (α : Fin r→ ℝ) (As Bs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ),
     2≤ r∧LinearIndependent ℚ α ∧ LinearIndependent ℚ As ∧
     (∀ k,(As k).IsSymm∧(Bs k).IsSymm) ∧
     A = ∑ k,α k•castMat (As k) ∧
     B = ∑ k,α k•castMat (Bs k) ∧
     (∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧ ∀ k,formQ (Bs k) w=formQ (As k) v) ∧
     (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧ ∀ k,formQ (As k) v=formQ (Bs k) w) ∧
     (∀ c:Fin r→ ℝ,
       (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*formR (castMat (As k)) x) ↔
       (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*formR (castMat (Bs k)) x)) ∧
     (∃ q₀:Fin r→ ℚ,IsPosDef3 (∑ k,(q₀ k:ℝ)•castMat (As k)) ∧
       IsPosDef3 (∑ k,(q₀ k:ℝ)•castMat (Bs k))):=by
 classical
 let S:Finset ℝ:=Finset.univ.image (fun p:Fin 3 × Fin 3=>A p.1 p.2)
 let V:Submodule ℚ ℝ:=Submodule.span ℚ (S:Set ℝ)
 have hV_fin:Module.Finite ℚ V:=Module.Finite.span_of_finite ℚ S.finite_toSet
 let r:=Module.finrank ℚ V
 let b:Module.Basis (Fin r) ℚ V:=Module.finBasis ℚ V
 let α : Fin r→ ℝ:=fun k=>(b k:ℝ)
 have hα_li:LinearIndependent ℚ α:=by
   have h:=b.linearIndependent
   exact h.map' V.subtype V.ker_subtype
 have hA_mem : ∀ i j:Fin 3,A i j ∈ V:=fun i j =>
   Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
 have hvalA_mem : ∀ val ∈ values3 A,val ∈ V:=by
   rintro val ⟨v,_,rfl⟩
   unfold formR
   refine Submodule.sum_mem V fun i _=>Submodule.sum_mem V fun j _=>?_
   have hmul:A i j*(v i:ℝ)*(v j:ℝ)=((v i*v j:ℤ):ℚ)•A i j:=by
     simp [Algebra.smul_def];ring
   rw [hmul]
   exact V.smul_mem _ (hA_mem i j)
 have hB_mem : ∀ i j:Fin 3,B i j ∈ V:=by
   intro i j
   have hdiag : ∀ k:Fin 3,B k k ∈ V:=fun k=>by
     have hmem:formR B (Pi.single k 1) ∈ values3 A:=by
       rw [hval]
       refine ⟨Pi.single k 1,?_,?_⟩
       · intro h0;have:=congrFun h0 k;simp at this
       · congr 1;ext t;by_cases ht:t=k<;>simp [ht]
     rw [formR_single] at hmem
     exact hvalA_mem _ hmem
   by_cases hij:i=j
   · subst hij;exact hdiag i
   · have hsum_mem:formR B (Pi.single i 1+Pi.single j 1) ∈ values3 A:=by
       rw [hval]
       refine ⟨Pi.single i 1+Pi.single j 1,?_,?_⟩
       · intro h0;have:=congrFun h0 i;simp [hij] at this
       · congr 1;ext t;by_cases hti:t=i<;>by_cases htj:t=j<;>simp [hti,htj,Pi.single_apply]
     rw [formR_single_add_single B hB.1 i j hij] at hsum_mem
     have h2B:2*B i j ∈ V:=by
       have h1:=V.sub_mem (hvalA_mem _ hsum_mem) (hdiag i)
       have h2:=V.sub_mem h1 (hdiag j)
       convert h2 using 1;ring
     have hhalf:B i j=(1/2:ℚ)•(2*B i j):=by simp [Algebra.smul_def]
     rw [hhalf]
     exact V.smul_mem _ h2B
 let As:Fin r→ Matrix (Fin 3) (Fin 3) ℚ:=fun k i j=>b.repr ⟨A i j,hA_mem i j⟩ k
 let Bs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ:=fun k i j=>b.repr ⟨B i j,hB_mem i j⟩ k
 have hAs_li:LinearIndependent ℚ As:=by
   rw [Fintype.linearIndependent_iff]
   intro c hc
   have hV_orth : ∀ v:V,∑ k:Fin r,c k*b.repr v k=0:=by
     intro ⟨x,hx⟩
     induction hx using Submodule.span_induction with
     | mem y hy =>
       rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨⟨i,j⟩,_,rfl⟩
       have h:=congrFun (congrFun hc i) j
       simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at h
       exact h
     | zero =>
       change ∑ k:Fin r,c k*b.repr 0 k=0
       simp
     | add x y hx hy ihx ihy =>
       have hsub:(⟨x+y,V.add_mem hx hy⟩ : V) = ⟨x,hx⟩ + ⟨y,hy⟩:=rfl
       rw [hsub,map_add]
       simp only [Finsupp.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
       rw [ihx,ihy,add_zero]
     | smul q x hx ihx =>
       have hsub:(⟨q•x,V.smul_mem q hx⟩ : V)=q•⟨x,hx⟩:=rfl
       rw [hsub,map_smul]
       simp only [Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
       have : ∑ k:Fin r,c k*(q*b.repr ⟨x,hx⟩ k)=q * ∑ k:Fin r,c k*b.repr ⟨x,hx⟩ k:=by
         rw [Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>by ring
       rw [this,ihx,mul_zero]
   intro k₀
   have hk:=hV_orth (b k₀)
   simpa [Module.Basis.repr_self,Finsupp.single_apply] using hk
 have hA_eq:A = ∑ k,α k•castMat (As k):=by
   ext i j
   simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,castMat,As,α]
   have hsum:=b.sum_repr ⟨A i j,hA_mem i j⟩
   have hval':=congrArg Subtype.val hsum
   simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,Algebra.smul_def] at hval'
   rw [← hval']
   exact Finset.sum_congr rfl fun k _=>mul_comm _ _
 have hB_eq:B = ∑ k,α k•castMat (Bs k):=by
   ext i j
   simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,castMat,Bs,α]
   have hsum:=b.sum_repr ⟨B i j,hB_mem i j⟩
   have hval':=congrArg Subtype.val hsum
   simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,Algebra.smul_def] at hval'
   rw [← hval']
   exact Finset.sum_congr rfl fun k _=>mul_comm _ _
 have hr2:2≤ r:=by
   by_contra hlt
   have hr01:r=0∨r=1:=by omega
   rcases hr01 with hr0 | hr1
   · have hA0:A=0:=by
       rw [hA_eq];ext i j
       have:IsEmpty (Fin r):=by rw [hr0];infer_instance
       simp
     have hpos:=hA.2 (Pi.single 0 1) (by intro h;have:=congrFun h 0;simp at this)
     rw [hA0] at hpos;simp [formR] at hpos
   · apply hnotrat
     let k0:Fin r:=⟨0,by omega⟩
     refine ⟨α k0,As k0,?_⟩
     rw [hA_eq]
     have huniv:(Finset.univ:Finset (Fin r))={k0}:=by
       ext k;simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
       ext;omega
     rw [huniv,Finset.sum_singleton]
 have hsym : ∀ k,(As k).IsSymm∧(Bs k).IsSymm:=by
   intro k
   constructor
   · ext i j
     change b.repr ⟨A j i,hA_mem j i⟩ k=b.repr ⟨A i j,hA_mem i j⟩ k
     have hji:A j i=A i j:=by
       have:=congrFun (congrFun hA.1 i) j;simpa [Matrix.transpose_apply] using this
     have hsub:(⟨A j i,hA_mem j i⟩ : V) = ⟨A i j,hA_mem i j⟩:=Subtype.ext hji
     rw [hsub]
   · ext i j
     change b.repr ⟨B j i,hB_mem j i⟩ k=b.repr ⟨B i j,hB_mem i j⟩ k
     have hji:B j i=B i j:=by
       have:=congrFun (congrFun hB.1 i) j;simpa [Matrix.transpose_apply] using this
     have hsub:(⟨B j i,hB_mem j i⟩ : V) = ⟨B i j,hB_mem i j⟩:=Subtype.ext hji
     rw [hsub]
 have hjoint_AB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     ∀ k,formQ (Bs k) w=formQ (As k) v:=by
   intro v hv
   have hmem:formR A (fun i=>(v i:ℝ)) ∈ values3 B:=by
     rw [← hval];exact ⟨v,hv,rfl⟩
   obtain ⟨w,hw,hw_eq⟩:=hmem
   refine ⟨w,hw,?_⟩
   rw [hA_eq,hB_eq,formR_sum,formR_sum] at hw_eq
   have hlin : ∑ k:Fin r,(formQ (Bs k) w - formQ (As k) v)•α k=0:=by
     have hterm : ∀ k:Fin r,(formQ (Bs k) w - formQ (As k) v)•α k =
         α k*formR (castMat (Bs k)) (fun i=>(w i:ℝ)) -
         α k*formR (castMat (As k)) (fun i=>(v i:ℝ)):=by
       intro k
       rw [Algebra.smul_def,map_sub,eq_ratCast,eq_ratCast,sub_mul,formR_castMat,formR_castMat]
       ring
     simp_rw [hterm]
     rw [Finset.sum_sub_distrib]
     linarith
   have hcoeff:=(Fintype.linearIndependent_iff.mp hα_li) (fun k=>formQ (Bs k) w - formQ (As k) v) hlin
   intro k
   exact sub_eq_zero.mp (hcoeff k)
 have hjoint_BA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     ∀ k,formQ (As k) v=formQ (Bs k) w:=by
   intro w hw
   have hmem:formR B (fun i=>(w i:ℝ)) ∈ values3 A:=by
     rw [hval];exact ⟨w,hw,rfl⟩
   obtain ⟨v,hv,hv_eq⟩:=hmem
   refine ⟨v,hv,?_⟩
   rw [hA_eq,hB_eq,formR_sum,formR_sum] at hv_eq
   have hlin : ∑ k:Fin r,(formQ (As k) v - formQ (Bs k) w)•α k=0:=by
     have hterm : ∀ k:Fin r,(formQ (As k) v - formQ (Bs k) w)•α k =
         α k*formR (castMat (As k)) (fun i=>(v i:ℝ)) -
         α k*formR (castMat (Bs k)) (fun i=>(w i:ℝ)):=by
       intro k
       rw [Algebra.smul_def,map_sub,eq_ratCast,eq_ratCast,sub_mul,formR_castMat,formR_castMat]
       ring
     simp_rw [hterm]
     rw [Finset.sum_sub_distrib]
     linarith
   have hcoeff:=(Fintype.linearIndependent_iff.mp hα_li) (fun k=>formQ (As k) v - formQ (Bs k) w) hlin
   intro k
   exact sub_eq_zero.mp (hcoeff k)
 have hspec : ∀ c:Fin r→ ℝ,
     (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*formR (castMat (As k)) x) ↔
     (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*formR (castMat (Bs k)) x):=by
   intro c
   have hMAs:(∑ k,c k•castMat (As k)).IsSymm:=by
     ext i j;simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,castMat,Matrix.map_apply]
     refine Finset.sum_congr rfl fun k _=>?_
     have:=congrFun (congrFun (hsym k).1 i) j
     simp only [Matrix.transpose_apply] at this;rw [this]
   have hMBs:(∑ k,c k•castMat (Bs k)).IsSymm:=by
     ext i j;simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,castMat,Matrix.map_apply]
     refine Finset.sum_congr rfl fun k _=>?_
     have:=congrFun (congrFun (hsym k).2 i) j
     simp only [Matrix.transpose_apply] at this;rw [this]
   have hiff:=posSemidef_iff_of_int_values_eq hMAs hMBs
     (fun v hv=>by
       obtain ⟨w,hw,hkw⟩:=hjoint_AB v hv
       refine ⟨w,hw,?_⟩
       rw [formR_sum,formR_sum]
       refine Finset.sum_congr rfl fun k _=>by rw [formR_castMat,formR_castMat,hkw k])
     (fun w hw=>by
       obtain ⟨v,hv,hkv⟩:=hjoint_BA w hw
       refine ⟨v,hv,?_⟩
       rw [formR_sum,formR_sum]
       refine Finset.sum_congr rfl fun k _=>by rw [formR_castMat,formR_castMat,hkv k])
   simpa only [formR_sum] using hiff
 have hq0_ex : ∃ q₀:Fin r→ ℚ,IsPosDef3 (∑ k,(q₀ k:ℝ)•castMat (As k)) ∧
     IsPosDef3 (∑ k,(q₀ k:ℝ)•castMat (Bs k)):=by
   let S2:Set (Fin 3→ ℝ) := {x | ∑ i,x i^2=1}
   have hS2_ne:S2.Nonempty:=⟨Pi.single 0 1,by simp [S2,Fin.sum_univ_three]⟩
   have hS2_closed:IsClosed S2 :=
     isClosed_eq (by fun_prop) continuous_const
   have hS2_bdd:Bornology.IsBounded S2:=by
     rw [Metric.isBounded_iff_subset_closedBall (0:Fin 3→ ℝ)]
     refine ⟨1,fun x hx=>?_⟩
     rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num)]
     intro i
     rw [Real.dist_eq,Pi.zero_apply,sub_zero]
     have hsq:x i^2≤ 1:=by
       have h1 : ∑ j:Fin 3,x j^2=1:=hx
       have h2:x i^2≤ ∑ j:Fin 3,x j^2 :=
         Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
       linarith
     nlinarith [sq_abs (x i),abs_nonneg (x i)]
   have hS2_comp:IsCompact S2:=Metric.isCompact_of_isClosed_isBounded hS2_closed hS2_bdd
   obtain ⟨xA,hxA_mem,hxA_min⟩:=hS2_comp.exists_isMinOn hS2_ne (formR_continuous A).continuousOn
   obtain ⟨xB,hxB_mem,hxB_min⟩:=hS2_comp.exists_isMinOn hS2_ne (formR_continuous B).continuousOn
   have hxA_ne:xA≠0:=by intro h0;rw [h0] at hxA_mem;simp [S2] at hxA_mem
   have hxB_ne:xB≠0:=by intro h0;rw [h0] at hxB_mem;simp [S2] at hxB_mem
   set m:=min (formR A xA) (formR B xB)
   have hm_pos:0< m:=lt_min (hA.2 xA hxA_ne) (hB.2 xB hxB_ne)
   let M:ℝ:=1 + ∑ k:Fin r,∑ i:Fin 3,∑ j:Fin 3,
     (|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|)
   have hM_pos:0< M:=by
     have:0≤ ∑ k:Fin r,∑ i:Fin 3,∑ j:Fin 3,
         (|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|) :=
       Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>by positivity
     linarith
   set δ:=m/(2*M)
   have hδ_pos:0< δ:=by positivity
   have hrat_approx : ∀ k:Fin r,∃ q:ℚ,|(q:ℝ) - α k| < δ:=fun k=>by
     obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show α k - δ < α k + δ by linarith)
     exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
   choose q₀ hq₀ using hrat_approx
   have hentry_le : ∀ x ∈ S2,∀ i:Fin 3,|x i| ≤ 1:=by
     intro x hx i
     have hsq:x i^2≤ 1:=by
       have h1 : ∑ j:Fin 3,x j^2=1:=hx
       have h2:x i^2≤ ∑ j:Fin 3,x j^2 :=
         Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
       linarith
     nlinarith [sq_abs (x i),abs_nonneg (x i)]
   have hpos_of_S2 : ∀(M0:Matrix (Fin 3) (Fin 3) ℝ),M0.IsSymm →
       (∀ x ∈ S2,0< formR M0 x)→ IsPosDef3 M0:=by
     intro M0 hM0s hS2pos
     refine ⟨hM0s,fun x hx=>?_⟩
     set s:=∑ i:Fin 3,x i^2
     have hs_pos:0< s:=by
       have hne : ∃ i,x i≠0:=by
         by_contra h;push Not at h;exact hx (funext h)
       obtain ⟨i,hi⟩:=hne
       have hle:x i^2≤ s:=Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
       have hsq:0< x i^2:=sq_pos_of_ne_zero hi
       linarith
     let t:=Real.sqrt s
     have ht_pos:0< t:=Real.sqrt_pos.mpr hs_pos
     let u:Fin 3→ ℝ:=t⁻¹•x
     have hu_mem:u ∈ S2:=by
       simp only [S2,Set.mem_ofPred_eq,u,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
       have:t^2=s:=Real.sq_sqrt hs_pos.le
       rw [inv_pow,this,inv_mul_cancel₀ hs_pos.ne']
     have hu_pos:=hS2pos u hu_mem
     have hxu:x=t•u:=by
       ext i;simp [u,ht_pos.ne']
     rw [hxu,formR_smul_vec]
     exact mul_pos (sq_pos_of_pos ht_pos) hu_pos
   refine ⟨q₀,hpos_of_S2 _ ?_ ?_,hpos_of_S2 _ ?_ ?_⟩
   · ext i j;simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,castMat,Matrix.map_apply]
     refine Finset.sum_congr rfl fun k _=>by
       have:=congrFun (congrFun (hsym k).1 i) j;simp [Matrix.transpose_apply] at this;rw [this]
   · intro x hx
     have hAx:m≤ formR A x:=(min_le_left _ _).trans (hxA_min hx)
     have hdiff : |formR (∑ k,(q₀ k:ℝ)•castMat (As k)) x - formR A x| ≤ m/2:=by
       rw [hA_eq,formR_sum,formR_sum,← Finset.sum_sub_distrib]
       calc |∑ k,((q₀ k:ℝ)*formR (castMat (As k)) x - α k*formR (castMat (As k)) x)|
           ≤ ∑ k,|((q₀ k:ℝ) - α k)*formR (castMat (As k)) x|:=by
             refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
             refine Finset.sum_congr rfl fun k _=>by ring_nf
         _≤ ∑ k,δ * (∑ i:Fin 3,∑ j:Fin 3,(|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|)):=by
             refine Finset.sum_le_sum fun k _=>?_
             rw [abs_mul]
             have hfk : |formR (castMat (As k)) x| ≤
                 ∑ i:Fin 3,∑ j:Fin 3,(|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|):=by
               unfold formR
               calc |∑ i,∑ j,castMat (As k) i j*x i*x j|
                   ≤ ∑ i,|∑ j,castMat (As k) i j*x i*x j|:=Finset.abs_sum_le_sum_abs _ _
                 _≤ ∑ i,∑ j,|castMat (As k) i j*x i*x j| :=
                     Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
                 _≤ ∑ i,∑ j,(|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|):=by
                     refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
                     rw [abs_mul,abs_mul,castMat,Matrix.map_apply]
                     have hi:=hentry_le x hx i
                     have hj:=hentry_le x hx j
                     have hmul1 : |((As k i j:ℚ):ℝ)| * |x i| * |x j| ≤ |((As k i j:ℚ):ℝ)|:=by
                       have h1 : |((As k i j:ℚ):ℝ)| * |x i| ≤ |((As k i j:ℚ):ℝ)| :=
                         mul_le_of_le_one_right (abs_nonneg _) hi
                       exact (mul_le_of_le_one_right (by positivity) hj).trans h1
                     linarith [abs_nonneg ((Bs k i j:ℚ):ℝ)]
             exact mul_le_mul (hq₀ k).le hfk (abs_nonneg _) hδ_pos.le
         _ = δ * (M - 1):=by rw [← Finset.mul_sum];simp [M]
         _≤ δ * M:=by nlinarith
         _=m/2:=by simp [δ];field_simp [hM_pos.ne']
     linarith [(abs_le.mp hdiff).1]
   · ext i j;simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,castMat,Matrix.map_apply]
     refine Finset.sum_congr rfl fun k _=>by
       have:=congrFun (congrFun (hsym k).2 i) j;simp [Matrix.transpose_apply] at this;rw [this]
   · intro x hx
     have hBx:m≤ formR B x:=(min_le_right _ _).trans (hxB_min hx)
     have hdiff : |formR (∑ k,(q₀ k:ℝ)•castMat (Bs k)) x - formR B x| ≤ m/2:=by
       rw [hB_eq,formR_sum,formR_sum,← Finset.sum_sub_distrib]
       calc |∑ k,((q₀ k:ℝ)*formR (castMat (Bs k)) x - α k*formR (castMat (Bs k)) x)|
           ≤ ∑ k,|((q₀ k:ℝ) - α k)*formR (castMat (Bs k)) x|:=by
             refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
             refine Finset.sum_congr rfl fun k _=>by ring_nf
         _≤ ∑ k,δ * (∑ i:Fin 3,∑ j:Fin 3,(|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|)):=by
             refine Finset.sum_le_sum fun k _=>?_
             rw [abs_mul]
             have hfk : |formR (castMat (Bs k)) x| ≤
                 ∑ i:Fin 3,∑ j:Fin 3,(|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|):=by
               unfold formR
               calc |∑ i,∑ j,castMat (Bs k) i j*x i*x j|
                   ≤ ∑ i,|∑ j,castMat (Bs k) i j*x i*x j|:=Finset.abs_sum_le_sum_abs _ _
                 _≤ ∑ i,∑ j,|castMat (Bs k) i j*x i*x j| :=
                     Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
                 _≤ ∑ i,∑ j,(|((As k i j:ℚ):ℝ)| + |((Bs k i j:ℚ):ℝ)|):=by
                     refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
                     rw [abs_mul,abs_mul,castMat,Matrix.map_apply]
                     have hi:=hentry_le x hx i
                     have hj:=hentry_le x hx j
                     have hmul1 : |((Bs k i j:ℚ):ℝ)| * |x i| * |x j| ≤ |((Bs k i j:ℚ):ℝ)|:=by
                       have h1 : |((Bs k i j:ℚ):ℝ)| * |x i| ≤ |((Bs k i j:ℚ):ℝ)| :=
                         mul_le_of_le_one_right (abs_nonneg _) hi
                       exact (mul_le_of_le_one_right (by positivity) hj).trans h1
                     linarith [abs_nonneg ((As k i j:ℚ):ℝ)]
             exact mul_le_mul (hq₀ k).le hfk (abs_nonneg _) hδ_pos.le
         _ = δ * (M - 1):=by rw [← Finset.mul_sum];simp [M]
         _≤ δ * M:=by nlinarith
         _=m/2:=by simp [δ];field_simp [hM_pos.ne']
     linarith [(abs_le.mp hdiff).1]
 exact ⟨r,α,As,Bs,hr2,hα_li,hAs_li,hsym,hA_eq,hB_eq,hjoint_AB,hjoint_BA,hspec,hq0_ex⟩
end IrrationalLattices.QBasis

namespace IrrationalLattices.SignRigidity
lemma not_union_two_proper {G:Type*} [AddCommGroup G] (A B:AddSubgroup G)
   (hcov : ∀ x:G,x ∈ A∨x ∈ B):(∀ x,x ∈ A)∨(∀ x,x ∈ B):=by
 by_contra h
 push Not at h
 obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=h
 have haB:a ∈ B:=(hcov a).resolve_left ha
 have hbA:b ∈ A:=(hcov b).resolve_right hb
 rcases hcov (a+b) with h1 | h2
 · exact ha (by simpa using A.sub_mem h1 hbA)
 · exact hb (by simpa using B.sub_mem h2 haB)
lemma cover_three_index_two {G:Type*} [AddCommGroup G] (A B C:AddSubgroup G)
   (hcov : ∀ x:G,x ∈ A∨x ∈ B∨x ∈ C)
   (hA : ∃ a,a ∉ B∧a ∉ C) (hB : ∃ b,b ∉ A∧b ∉ C) (hC : ∃ c,c ∉ A∧c ∉ B) :
   (∀ x,x ∈ A→ x ∈ B→ x ∈ C) ∧
   (∀ x,x ∈ A→ x ∈ C→ x ∈ B) ∧
   (∀ x,x ∈ B→ x ∈ C→ x ∈ A) ∧
   (∀ x,x+x ∈ A ⊓ B ⊓ C):=by
 obtain ⟨a,haB,haC⟩:=hA
 obtain ⟨b,hbA,hbC⟩:=hB
 obtain ⟨c,hcA,hcB⟩:=hC
 have haA:a ∈ A:=(hcov a).resolve_right (by tauto)
 have hbB:b ∈ B:=((hcov b).resolve_left hbA).resolve_right hbC
 have hcC:c ∈ C:=((hcov c).resolve_left hcA).resolve_left hcB
 have hAB : ∀ x,x ∈ A→ x ∈ B→ x ∈ C:=by
   intro x hxA hxB
   by_contra hxC
   rcases hcov (x+c) with h1 | h2 | h3
   · exact hcA (by simpa using A.sub_mem h1 hxA)
   · exact hcB (by simpa using B.sub_mem h2 hxB)
   · exact hxC (by simpa using C.sub_mem h3 hcC)
 have hAC : ∀ x,x ∈ A→ x ∈ C→ x ∈ B:=by
   intro x hxA hxC
   by_contra hxB
   rcases hcov (x+b) with h1 | h2 | h3
   · exact hbA (by simpa using A.sub_mem h1 hxA)
   · exact hxB (by simpa using B.sub_mem h2 hbB)
   · exact hbC (by simpa using C.sub_mem h3 hxC)
 have hBC : ∀ x,x ∈ B→ x ∈ C→ x ∈ A:=by
   intro x hxB hxC
   by_contra hxA
   rcases hcov (x+a) with h1 | h2 | h3
   · exact hxA (by simpa using A.sub_mem h1 haA)
   · exact haB (by simpa using B.sub_mem h2 hxB)
   · exact haC (by simpa using C.sub_mem h3 hxC)
 refine ⟨hAB,hAC,hBC,?_⟩
 intro x
 suffices h:(x+x ∈ A∧x+x ∈ B)∧x+x ∈ C from h
 rcases hcov x with hxA | hxB | hxC
 · by_cases hxB:x ∈ B
   · have hxC:=hAB x hxA hxB
     exact ⟨⟨A.add_mem hxA hxA,B.add_mem hxB hxB⟩,C.add_mem hxC hxC⟩
   · have hxC:x ∉ C:=fun hc=>hxB (hAC x hxA hc)
     have hxbC:x+b ∈ C:=by
       rcases hcov (x+b) with h1 | h2 | h3
       · exact (hbA (by simpa using A.sub_mem h1 hxA)).elim
       · exact (hxB (by simpa using B.sub_mem h2 hbB)).elim
       · exact h3
     have hxmbC:x - b ∈ C:=by
       rcases hcov (x - b) with h1 | h2 | h3
       · exact (hbA (by simpa using A.sub_mem hxA h1)).elim
       · exact (hxB (by simpa using B.add_mem h2 hbB)).elim
       · exact h3
     have h2xC:x+x ∈ C:=by
       have:=C.add_mem hxbC hxmbC
       simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     have h2xA:x+x ∈ A:=A.add_mem hxA hxA
     exact ⟨⟨h2xA,hAC _ h2xA h2xC⟩,h2xC⟩
 · by_cases hxA:x ∈ A
   · have hxC:=hAB x hxA hxB
     exact ⟨⟨A.add_mem hxA hxA,B.add_mem hxB hxB⟩,C.add_mem hxC hxC⟩
   · have hxC:x ∉ C:=fun hc=>hxA (hBC x hxB hc)
     have hxaC:x+a ∈ C:=by
       rcases hcov (x+a) with h1 | h2 | h3
       · exact (hxA (by simpa using A.sub_mem h1 haA)).elim
       · exact (haB (by simpa using B.sub_mem h2 hxB)).elim
       · exact h3
     have hxmaC:x - a ∈ C:=by
       rcases hcov (x - a) with h1 | h2 | h3
       · exact (hxA (by simpa using A.add_mem h1 haA)).elim
       · exact (haB (by simpa using B.sub_mem hxB h2)).elim
       · exact h3
     have h2xC:x+x ∈ C:=by
       have:=C.add_mem hxaC hxmaC
       simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     have h2xB:x+x ∈ B:=B.add_mem hxB hxB
     exact ⟨⟨hBC _ h2xB h2xC,h2xB⟩,h2xC⟩
 · by_cases hxA:x ∈ A
   · have hxB:=hAC x hxA hxC
     exact ⟨⟨A.add_mem hxA hxA,B.add_mem hxB hxB⟩,C.add_mem hxC hxC⟩
   · have hxB:x ∉ B:=fun hb=>hxA (hBC x hb hxC)
     have hxaB:x+a ∈ B:=by
       rcases hcov (x+a) with h1 | h2 | h3
       · exact (hxA (by simpa using A.sub_mem h1 haA)).elim
       · exact h2
       · exact (haC (by simpa using C.sub_mem h3 hxC)).elim
     have hxmaB:x - a ∈ B:=by
       rcases hcov (x - a) with h1 | h2 | h3
       · exact (hxA (by simpa using A.add_mem h1 haA)).elim
       · exact h2
       · exact (haC (by simpa using C.sub_mem hxC h3)).elim
     have h2xB:x+x ∈ B:=by
       have:=B.add_mem hxaB hxmaB
       simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     have h2xC:x+x ∈ C:=C.add_mem hxC hxC
     exact ⟨⟨hBC _ h2xB h2xC,h2xB⟩,h2xC⟩
def signOp:Fin 4→ (Fin 3→ ℝ) →+ (Fin 3→ ℝ)
 | 0=>AddMonoidHom.id _
 | 1 => { toFun := fun x i => if i=0 then -x i else x i
          map_zero':=by ext i;split_ifs<;>simp
          map_add':=fun x y=>by ext i;dsimp;split_ifs<;>ring }
 | 2 => { toFun := fun x i => if i=1 then -x i else x i
          map_zero':=by ext i;split_ifs<;>simp
          map_add':=fun x y=>by ext i;dsimp;split_ifs<;>ring }
 | 3 => { toFun := fun x i => if i=2 then -x i else x i
          map_zero':=by ext i;split_ifs<;>simp
          map_add':=fun x y=>by ext i;dsimp;split_ifs<;>ring }
lemma signOp_eq_of_abs_eq {x y:Fin 3→ ℝ} (h : ∀ i,|x i| = |y i|) :
   ∃ k:Fin 4,signOp k x=y∨signOp k x = -y:=by
 have h0:x 0=y 0∨x 0 = -y 0:=abs_eq_abs.mp (h 0)
 have h1:x 1=y 1∨x 1 = -y 1:=abs_eq_abs.mp (h 1)
 have h2:x 2=y 2∨x 2 = -y 2:=abs_eq_abs.mp (h 2)
 rcases h0 with h0 | h0<;>rcases h1 with h1 | h1<;>rcases h2 with h2 | h2
 · exact ⟨0,Or.inl (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨3,Or.inl (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨2,Or.inl (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨1,Or.inr (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨1,Or.inl (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨2,Or.inr (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨3,Or.inr (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
 · exact ⟨0,Or.inr (by ext i;fin_cases i<;>simp [signOp,h0,h1,h2])⟩
lemma signOp_sub_01 (x:Fin 3→ ℝ):signOp 0 x - signOp 1 x=Pi.single 0 (2*x 0):=by
 ext i;fin_cases i<;>(simp [signOp];try ring)
lemma signOp_add_23 (x:Fin 3→ ℝ):signOp 2 x+signOp 3 x=Pi.single 0 (2*x 0):=by
 ext i;fin_cases i<;>(simp [signOp];try ring)
lemma signOp_sub_02 (x:Fin 3→ ℝ):signOp 0 x - signOp 2 x=Pi.single 1 (2*x 1):=by
 ext i;fin_cases i<;>(simp [signOp];try ring)
lemma signOp_add_13 (x:Fin 3→ ℝ):signOp 1 x+signOp 3 x=Pi.single 1 (2*x 1):=by
 ext i;fin_cases i<;>(simp [signOp];try ring)
lemma signOp_sub_03 (x:Fin 3→ ℝ):signOp 0 x - signOp 3 x=Pi.single 2 (2*x 2):=by
 ext i;fin_cases i<;>(simp [signOp];try ring)
lemma signOp_add_12 (x:Fin 3→ ℝ):signOp 1 x+signOp 2 x=Pi.single 2 (2*x 2):=by
 ext i;fin_cases i<;>(simp [signOp];try ring)
lemma signOp_sum_123 (x:Fin 3→ ℝ):signOp 1 x+signOp 2 x+signOp 3 x=signOp 0 x:=by
 ext i;fin_cases i<;>simp [signOp]
lemma three_coset_partition {G:Type*} [AddCommGroup G] (A B C:AddSubgroup G) (a b:G)
   (hcov : ∀ g:G,g ∈ A∨g - a ∈ B∨g - b ∈ C)
   (hAB : ∀ g:G,g ∈ A→ g - a ∉ B)
   (hAC : ∀ g:G,g ∈ A→ g - b ∉ C)
   (hBC : ∀ g:G,g - a ∈ B→ g - b ∉ C) :
   A=B∨A=C∨B=C:=by
 have hcomp:A≤ B∨B≤ A:=by
   by_contra h
   push Not at h
   obtain ⟨hAB_not,hBA_not⟩:=h
   have ⟨u,huA,huB⟩ : ∃ u,u ∈ A∧u ∉ B:=by
     by_contra h';push Not at h';exact hAB_not fun x hx=>h' x hx
   have ⟨w,hwB,hwA⟩ : ∃ w,w ∈ B∧w ∉ A:=by
     by_contra h';push Not at h';exact hBA_not fun x hx=>h' x hx
   have haA:a ∉ A:=fun ha=>hAB a ha (by simp)
   have huaC:(u+a) - b ∈ C:=by
     rcases hcov (u+a) with h1 | h2 | h3
     · exact (haA (by simpa using A.sub_mem h1 huA)).elim
     · exact (huB (by simpa using h2)).elim
     · exact h3
   have hwbC:w - b ∈ C:=by
     rcases hcov w with h1 | h2 | h3
     · exact (hwA h1).elim
     · exact (hAB 0 A.zero_mem (by simpa using B.sub_mem h2 hwB)).elim
     · exact h3
   have huwbC:(u+w) - b ∈ C:=by
     rcases hcov (u+w) with h1 | h2 | h3
     · exact (hwA (by simpa using A.sub_mem h1 huA)).elim
     · exact (hAB u huA (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using B.sub_mem h2 hwB)).elim
     · exact h3
   have huC:u ∈ C:=by
     have:=C.sub_mem huwbC hwbC
     simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
   have habC:a - b ∈ C:=by
     have:=C.sub_mem huaC huC
     simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
   exact hBC a (by simp) habC
 have hstrict : ∀(X Y Z:AddSubgroup G) (x y:G),
     (∀ g:G,g ∈ X∨g - x ∈ Y∨g - y ∈ Z) →
     (∀ g:G,g ∈ X→ g - x ∉ Y) →
     (∀ g:G,g ∈ X→ g - y ∉ Z) →
     (∀ g:G,g - x ∈ Y→ g - y ∉ Z) →
     Y≤ X→ Y≠X→ Y=Z:=by
   intro X Y Z x y hcov' hXY hXZ hYZ hYX hne
   have ⟨u,huX,huY⟩ : ∃ u,u ∈ X∧u ∉ Y:=by
     by_contra h';push Not at h'
     exact hne (le_antisymm hYX fun g hg=>h' g hg)
   have hxX:x ∉ X:=fun hx=>hXY x hx (by simp)
   have huxZ:(u+x) - y ∈ Z:=by
     rcases hcov' (u+x) with h1 | h2 | h3
     · exact (hxX (by simpa using X.sub_mem h1 huX)).elim
     · exact (huY (by simpa using h2)).elim
     · exact h3
   have hYZ_le:Y≤ Z:=by
     intro v hvY
     have huvX:u+v ∈ X:=X.add_mem huX (hYX hvY)
     have huvY:u+v ∉ Y:=fun h=>huY (by simpa using Y.sub_mem h hvY)
     have huvZ:(u+v+x) - y ∈ Z:=by
       rcases hcov' (u+v+x) with h1 | h2 | h3
       · exact (hxX (by simpa [add_assoc] using X.sub_mem h1 huvX)).elim
       · exact (huvY (by convert h2 using 1;abel)).elim
       · exact h3
     have:=Z.sub_mem huvZ huxZ
     convert this using 1;abel
   by_contra hYZ_ne
   have ⟨c,hcZ,hcY⟩ : ∃ c,c ∈ Z∧c ∉ Y:=by
     by_contra h';push Not at h'
     exact hYZ_ne (le_antisymm hYZ_le fun g hg=>h' g hg)
   have hcX:c ∉ X:=by
     intro hcX
     have hcxZ:(c+x) - y ∈ Z:=by
       rcases hcov' (c+x) with h1 | h2 | h3
       · exact (hxX (by simpa using X.sub_mem h1 hcX)).elim
       · exact (hcY (by simpa using h2)).elim
       · exact h3
     have hxyZ:x - y ∈ Z:=by
       have:=Z.sub_mem hcxZ hcZ
       simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     exact hYZ x (by simp) hxyZ
   have hcyZ:c - y ∉ Z:=fun h=>hXZ 0 X.zero_mem (by simpa using Z.sub_mem h hcZ)
   have hcxY:c - x ∈ Y:=((hcov' c).resolve_left hcX).resolve_right hcyZ
   have hxZ:x ∈ Z:=by
     have:=Z.sub_mem hcZ (hYZ_le hcxY)
     simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
   have huyZ:u - y ∈ Z:=by
     have:=Z.sub_mem huxZ hxZ
     convert this using 1;abel
   exact hXZ u huX huyZ
 by_cases hAB_eq:A=B
 · exact Or.inl hAB_eq
 · rcases hcomp with hAleB | hBleA
   · right;left
     refine hstrict B A C (-a) (b - a) ?_ ?_ ?_ ?_ hAleB hAB_eq
     · intro g
       rcases hcov (g+a) with h1 | h2 | h3
       · right;left;simpa [sub_neg_eq_add] using h1
       · left;simpa using h2
       · right;right;simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using h3
     · intro g hgB hgA
       exact hAB (g+a) (by simpa [sub_neg_eq_add] using hgA) (by simpa using hgB)
     · intro g hgB hgC
       exact hBC (g+a) (by simpa using hgB)
         (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hgC)
     · intro g hgA hgC
       exact hAC (g+a) (by simpa [sub_neg_eq_add] using hgA)
         (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hgC)
   · right;right
     exact hstrict A B C a b hcov hAB hAC hBC hBleA (Ne.symm hAB_eq)
lemma discrete_subgroup_real (S:AddSubgroup ℝ)
   (hdisc : ∃ ε > 0,∀ t ∈ S,t≠0→ ε ≤ |t|) :
   (∀ t ∈ S,t=0)∨(∃ s>0,s ∈ S ∧ ∀ t ∈ S,∃ m:ℤ,t=(m:ℝ)*s):=by
 obtain ⟨ε,hε,hmin⟩:=hdisc
 let P:Set ℝ := {t | 0< t∧t ∈ S}
 by_cases hP:P.Nonempty
 · right
   have hP_bdd:BddBelow P:=⟨ε,fun t ⟨ht0,htS⟩=>by
     have:=hmin t htS ht0.ne'
     rwa [abs_of_pos ht0] at this⟩
   set s:=sInf P
   have hs_ge : ε ≤ s:=le_csInf hP fun t ⟨ht0,htS⟩=>by
     have:=hmin t htS ht0.ne'
     rwa [abs_of_pos ht0] at this
   have hs_pos:0< s:=lt_of_lt_of_le hε hs_ge
   obtain ⟨t₁,⟨ht1_pos,ht1S⟩,ht1_lt⟩:=Real.lt_sInf_add_pos hP (half_pos hε)
   have hs_eq:t₁=s:=by
     by_contra hne
     have hs_lt:s< t₁:=lt_of_le_of_ne (csInf_le hP_bdd ⟨ht1_pos,ht1S⟩) (Ne.symm hne)
     obtain ⟨t₂,⟨ht2_pos,ht2S⟩,ht2_lt⟩:=exists_lt_of_csInf_lt hP hs_lt
     have hdiffS:t₁ - t₂ ∈ S:=S.sub_mem ht1S ht2S
     have hdiff_pos:0< t₁ - t₂:=sub_pos.mpr ht2_lt
     have ht2_ge:s≤ t₂:=csInf_le hP_bdd ⟨ht2_pos,ht2S⟩
     have hdiff_lt:t₁ - t₂< ε:=by linarith
     have:=hmin (t₁ - t₂) hdiffS hdiff_pos.ne'
     rw [abs_of_pos hdiff_pos] at this
     linarith
   have hsS:s ∈ S:=hs_eq ▸ ht1S
   refine ⟨s,hs_pos,hsS,fun t htS=>?_⟩
   set m:ℤ:=Int.floor (t/s)
   have hrS:t - (m:ℝ)*s ∈ S:=by
     have hms:(m:ℝ)*s ∈ S:=by
       simpa [zsmul_eq_mul] using S.zsmul_mem hsS m
     exact S.sub_mem htS hms
   have hr0:0≤ t - (m:ℝ)*s:=by
     have:=Int.floor_le (t/s)
     have:=(le_div_iff₀ hs_pos).mp this
     linarith
   have hr_lt:t - (m:ℝ)*s< s:=by
     have:=Int.lt_floor_add_one (t/s)
     have:=(div_lt_iff₀ hs_pos).mp this
     linarith
   have hr_zero:t - (m:ℝ)*s=0:=by
     by_contra hne
     have hr_pos:0< t - (m:ℝ)*s:=lt_of_le_of_ne hr0 (Ne.symm hne)
     have:=csInf_le hP_bdd ⟨hr_pos,hrS⟩
     linarith
   exact ⟨m,by linarith⟩
 · left
   intro t htS
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · exact hP ⟨-t,neg_pos.mpr hlt,S.neg_mem htS⟩
   · exact hP ⟨t,hgt,htS⟩
lemma tor_pigeonhole_coord (Λ₁ Λ₂:AddSubgroup (Fin 3→ ℝ)) (j:Fin 3)
   (hdisc : ∃ ε > 0,∀ t:ℝ,Pi.single j t ∈ Λ₂→ t≠0→ ε ≤ |t|)
   (n:ℕ) (hn:0< n) (u:Fin (n+1)→ Λ₁)
   (hu : ∀ i,Pi.single j (2*((n•u i : Λ₁).val j)) ∈ Λ₂) :
   ∃ i₁ i₂:Fin (n+1),i₁≠i₂∧Pi.single j (2*((u i₁ - u i₂ : Λ₁).val j)) ∈ Λ₂:=by
 let S:AddSubgroup ℝ :=
   { carrier := {t | Pi.single j t ∈ Λ₂}
     add_mem':=fun ha hb=>by simpa [Pi.single_add] using Λ₂.add_mem ha hb
     zero_mem':=by simp [Λ₂.zero_mem]
     neg_mem':=fun ha=>by simpa [Pi.single_neg] using Λ₂.neg_mem ha }
 have hS:=discrete_subgroup_real S hdisc
 rcases hS with hzero | ⟨s,hs_pos,hsS,hmult⟩
 · let i0:Fin (n+1):=⟨0,by omega⟩
   let i1:Fin (n+1):=⟨1,by omega⟩
   refine ⟨i0,i1,by simp [i0,i1,Fin.ext_iff],?_⟩
   have h0:(n:ℝ)*(2*(u i0).val j)=0:=by
     have:=hzero _ (hu i0)
     simpa [nsmul_eq_mul,mul_assoc,mul_left_comm] using this
   have h1:(n:ℝ)*(2*(u i1).val j)=0:=by
     have:=hzero _ (hu i1)
     simpa [nsmul_eq_mul,mul_assoc,mul_left_comm] using this
   have hnR:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
   have h0':(u i0).val j=0:=by
     have:=(mul_eq_zero.mp h0).resolve_left hnR;linarith
   have h1':(u i1).val j=0:=by
     have:=(mul_eq_zero.mp h1).resolve_left hnR;linarith
   have hsub0:2*((u i0 - u i1 : Λ₁).val j)=0:=by
     change 2*((u i0).val j - (u i1).val j)=0
     rw [h0',h1'];ring
   rw [hsub0];simp [Λ₂.zero_mem]
 · have hm_ex : ∀ i:Fin (n+1),∃ m:ℤ,(n:ℝ)*(2*(u i).val j)=(m:ℝ)*s:=by
     intro i
     obtain ⟨m,hm⟩:=hmult _ (hu i)
     refine ⟨m,?_⟩
     have:2*((n•u i : Λ₁).val j)=(n:ℝ)*(2*(u i).val j):=by
       simp [nsmul_eq_mul];ring
     linarith
   choose m hm using hm_ex
   let f:Fin (n+1)→ Fin n:=fun i =>
     ⟨Int.toNat (m i % (n:ℤ)),by
       have hnZ:(0:ℤ)< (n:ℤ):=by exact_mod_cast hn
       have hlt:=Int.emod_lt_of_pos (m i) hnZ
       have hge:=Int.emod_nonneg (m i) hnZ.ne'
       omega⟩
   have hcard:Fintype.card (Fin n)< Fintype.card (Fin (n+1)):=by simp
   obtain ⟨i₁,i₂,hne,hfeq⟩:=Fintype.exists_ne_map_eq_of_card_lt f hcard
   have hmod:m i₁ % (n:ℤ)=m i₂ % (n:ℤ):=by
     have hnZ:(0:ℤ)< (n:ℤ):=by exact_mod_cast hn
     have h1:=Int.emod_nonneg (m i₁) hnZ.ne'
     have h2:=Int.emod_nonneg (m i₂) hnZ.ne'
     have hval:Int.toNat (m i₁ % (n:ℤ))=Int.toNat (m i₂ % (n:ℤ)):=congrArg Fin.val hfeq
     omega
   have hdvd:(n:ℤ)∣ (m i₁ - m i₂):=by
     refine ⟨m i₁/(n:ℤ) - m i₂/(n:ℤ),?_⟩
     have h1:=Int.emod_add_mul_ediv (m i₁) (n:ℤ)
     have h2:=Int.emod_add_mul_ediv (m i₂) (n:ℤ)
     linarith
   obtain ⟨q,hq⟩:=hdvd
   have hdiff:(n:ℝ)*(2*((u i₁ - u i₂ : Λ₁).val j))=(n:ℝ)*((q:ℝ)*s):=by
     have h1:=hm i₁
     have h2:=hm i₂
     have hqR:(m i₁:ℝ) - (m i₂:ℝ)=(n:ℝ)*(q:ℝ):=by exact_mod_cast hq
     have hsub:((u i₁ - u i₂ : Λ₁).val j)=(u i₁).val j - (u i₂).val j:=rfl
     rw [hsub]
     linear_combination h1 - h2+s*hqR
   have hnR:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
   have hval_eq:2*((u i₁ - u i₂ : Λ₁).val j)=(q:ℝ)*s:=mul_left_cancel₀ hnR hdiff
   refine ⟨i₁,i₂,hne,?_⟩
   rw [hval_eq]
   have:(q:ℝ)*s ∈ S:=by simpa [zsmul_eq_mul] using S.zsmul_mem hsS q
   exact this
lemma tor2_obstruction {G:Type*} [AddCommGroup G] (L:AddSubgroup G)
   (htor2 : ∀ u:Fin 3→ G,(∀ i,2•u i ∈ L)→ ∃ i₁ i₂,i₁≠i₂∧u i₁ - u i₂ ∈ L)
   {x y:G} (hx:2•x ∈ L) (hy:2•y ∈ L) :
   x ∈ L∨y ∈ L∨x - y ∈ L:=by
 let u:Fin 3→ G:=![0,x,y]
 have hu : ∀ i,2•u i ∈ L:=by
   intro i;fin_cases i
   · simp [u]
   · simpa [u] using hx
   · simpa [u] using hy
 obtain ⟨i₁,i₂,hne,hmem⟩:=htor2 u hu
 fin_cases i₁<;>fin_cases i₂<;>try exact (hne rfl).elim
 · left;simpa [u] using L.neg_mem hmem
 · right;left;simpa [u] using L.neg_mem hmem
 · left;simpa [u] using hmem
 · right;right;simpa [u] using hmem
 · right;left;simpa [u] using hmem
 · right;right;simpa [u] using L.neg_mem hmem
lemma tor3_obstruction {G:Type*} [AddCommGroup G] (L:AddSubgroup G)
   (htor3 : ∀ u:Fin 4→ G,(∀ i,3•u i ∈ L)→ ∃ i₁ i₂,i₁≠i₂∧u i₁ - u i₂ ∈ L)
   {x y:G} (hx:3•x ∈ L) (hy:3•y ∈ L) :
   x ∈ L∨y ∈ L∨2•x ∈ L∨x - y ∈ L∨x+y ∈ L:=by
 let u:Fin 4→ G:=![0,x,-x,y]
 have hu : ∀ i,3•u i ∈ L:=by
   intro i;fin_cases i
   · simp [u]
   · simpa [u] using hx
   · simpa [u,smul_neg] using L.neg_mem hx
   · simpa [u] using hy
 obtain ⟨i₁,i₂,hne,hmem⟩:=htor3 u hu
 fin_cases i₁<;>fin_cases i₂<;>try exact (hne rfl).elim
 · left;simpa [u] using L.neg_mem hmem
 · left;simpa [u] using hmem
 · right;left;simpa [u] using L.neg_mem hmem
 · left;simpa [u] using hmem
 · right;right;left;simpa [u,sub_neg_eq_add,two_nsmul] using hmem
 · right;right;right;left;simpa [u] using hmem
 · left;simpa [u] using L.neg_mem hmem
 · right;right;left
   have:=L.neg_mem hmem
   simpa [u,sub_eq_add_neg,two_nsmul] using this
 · right;right;right;right
   have:=L.neg_mem hmem
   simpa [u,sub_eq_add_neg,add_comm] using this
 · right;left;simpa [u] using hmem
 · right;right;right;left;simpa [u] using L.neg_mem hmem
 · right;right;right;right;simpa [u,sub_neg_eq_add,add_comm] using hmem
lemma no_four_cover_star {G:Type*} [AddCommGroup G]
   (H₀ H₁ H₂ H₃:AddSubgroup G)
   (hcov : ∀ x:G,x ∈ H₀∨x ∈ H₁∨x ∈ H₂∨x ∈ H₃)
   (h12:H₁ ⊓ H₂≤ H₀) (h13:H₁ ⊓ H₃≤ H₀) (h23:H₂ ⊓ H₃≤ H₀)
   (htor2_1 : ∀ x y:G,2•x ∈ H₀ ⊓ H₁→ 2•y ∈ H₀ ⊓ H₁→ x ∈ H₀ ⊓ H₁∨y ∈ H₀ ⊓ H₁∨x - y ∈ H₀ ⊓ H₁)
   (htor2_2 : ∀ x y:G,2•x ∈ H₀ ⊓ H₂→ 2•y ∈ H₀ ⊓ H₂→ x ∈ H₀ ⊓ H₂∨y ∈ H₀ ⊓ H₂∨x - y ∈ H₀ ⊓ H₂)
   (htor2_3 : ∀ x y:G,2•x ∈ H₀ ⊓ H₃→ 2•y ∈ H₀ ⊓ H₃→ x ∈ H₀ ⊓ H₃∨y ∈ H₀ ⊓ H₃∨x - y ∈ H₀ ⊓ H₃)
   (htor3_1 : ∀ x y:G,3•x ∈ H₀ ⊓ H₁→ 3•y ∈ H₀ ⊓ H₁ →
     x ∈ H₀ ⊓ H₁∨y ∈ H₀ ⊓ H₁∨2•x ∈ H₀ ⊓ H₁∨x - y ∈ H₀ ⊓ H₁∨x+y ∈ H₀ ⊓ H₁)
   (htor3_2 : ∀ x y:G,3•x ∈ H₀ ⊓ H₂→ 3•y ∈ H₀ ⊓ H₂ →
     x ∈ H₀ ⊓ H₂∨y ∈ H₀ ⊓ H₂∨2•x ∈ H₀ ⊓ H₂∨x - y ∈ H₀ ⊓ H₂∨x+y ∈ H₀ ⊓ H₂)
   (_htor3_3 : ∀ x y:G,3•x ∈ H₀ ⊓ H₃→ 3•y ∈ H₀ ⊓ H₃ →
     x ∈ H₀ ⊓ H₃∨y ∈ H₀ ⊓ H₃∨2•x ∈ H₀ ⊓ H₃∨x - y ∈ H₀ ⊓ H₃∨x+y ∈ H₀ ⊓ H₃)
   (hx : ∃ x,x ∈ H₁∧x ∉ H₀) (hy : ∃ y,y ∈ H₂∧y ∉ H₀) (hz : ∃ z,z ∈ H₃∧z ∉ H₀) :
   False:=by
 obtain ⟨x,hx1,hx0⟩:=hx
 obtain ⟨y,hy2,hy0⟩:=hy
 obtain ⟨z,hz3,hz0⟩:=hz
 have hx2:x ∉ H₂:=fun h=>hx0 (h12 ⟨hx1,h⟩)
 have hx3:x ∉ H₃:=fun h=>hx0 (h13 ⟨hx1,h⟩)
 have hy1:y ∉ H₁:=fun h=>hy0 (h12 ⟨h,hy2⟩)
 have hy3:y ∉ H₃:=fun h=>hy0 (h23 ⟨hy2,h⟩)
 have hz1:z ∉ H₁:=fun h=>hz0 (h13 ⟨h,hz3⟩)
 have hz2:z ∉ H₂:=fun h=>hz0 (h23 ⟨h,hz3⟩)
 have hx23:2•x ∈ H₀∨3•x ∈ H₀:=by
   by_cases h2x:2•x ∈ H₀
   · exact Or.inl h2x
   · right
     have h_in03 : ∀ t:ℤ,t•x ∉ H₀→ y+t•x ∈ H₀∨y+t•x ∈ H₃:=by
       intro t ht0
       have ht1:t•x ∈ H₁:=H₁.zsmul_mem hx1 t
       rcases hcov (y+t•x) with h0 | h1 | h2 | h3
       · exact Or.inl h0
       · exact (hy1 (by simpa using H₁.sub_mem h1 ht1)).elim
       · exact (ht0 (h12 ⟨ht1,by simpa using H₂.sub_mem h2 hy2⟩)).elim
       · exact Or.inr h3
     have h1:=h_in03 1 (by simpa using hx0)
     have hneg1:=h_in03 (-1) (by simpa using fun h=>hx0 (by simpa using H₀.neg_mem h))
     have h2:=h_in03 2 (by simpa [two_zsmul,two_nsmul] using h2x)
     have hdiff_H0 : ∀ s t:ℤ,(y+s•x ∈ H₀∧y+t•x ∈ H₀)∨(y+s•x ∈ H₃∧y+t•x ∈ H₃) →
         (s - t)•x ∈ H₀:=by
       intro s t hst
       have hsub:(y+s•x) - (y+t•x)=(s - t)•x:=by
         rw [sub_zsmul];abel
       rcases hst with ⟨hs,ht⟩ | ⟨hs,ht⟩
       · rw [← hsub];exact H₀.sub_mem hs ht
       · have h3mem:(s - t)•x ∈ H₃:=by rw [← hsub];exact H₃.sub_mem hs ht
         exact h13 ⟨H₁.zsmul_mem hx1 (s - t),h3mem⟩
     rcases h1 with h1 | h1<;>rcases hneg1 with hn1 | hn1<;>rcases h2 with h2 | h2
     · exact False.elim (hx0 (by simpa using hdiff_H0 2 1 (Or.inl ⟨h2,h1⟩)))
     · exact False.elim (h2x (by simpa [two_nsmul,two_zsmul] using hdiff_H0 1 (-1) (Or.inl ⟨h1,hn1⟩)))
     · exact False.elim (hx0 (by simpa using hdiff_H0 2 1 (Or.inl ⟨h2,h1⟩)))
     · simpa [show (3:ℕ)•x=(2 - (-1:ℤ))•x by norm_num;abel] using
         hdiff_H0 2 (-1) (Or.inr ⟨h2,hn1⟩)
     · simpa [show (3:ℕ)•x=(2 - (-1:ℤ))•x by norm_num;abel] using
         hdiff_H0 2 (-1) (Or.inl ⟨h2,hn1⟩)
     · exact False.elim (hx0 (by simpa using hdiff_H0 2 1 (Or.inr ⟨h2,h1⟩)))
     · exact False.elim (h2x (by simpa [two_nsmul,two_zsmul] using hdiff_H0 1 (-1) (Or.inr ⟨h1,hn1⟩)))
     · exact False.elim (hx0 (by simpa using hdiff_H0 2 1 (Or.inr ⟨h2,h1⟩)))
 have halign : ∃(y' z':G),y' ∈ H₂∧y' ∉ H₀∧z' ∈ H₃∧z' ∉ H₀ ∧
     y' - x ∈ H₀∧z' - x ∈ H₀:=by
   rcases hx23 with h2x | h3x
   ·
     have hy_align:y - x ∈ H₀:=by
       by_contra hymx0
       have hypx0:y+x ∉ H₀:=fun h0=>hymx0 (by
         have:=H₀.sub_mem h0 h2x
         convert this using 1;abel)
       have hypx3:y+x ∈ H₃:=by
         rcases hcov (y+x) with h0 | h1 | h2 | h3
         · exact (hypx0 h0).elim
         · exact (hy1 (by simpa using H₁.sub_mem h1 hx1)).elim
         · exact (hx2 (by simpa using H₂.sub_mem h2 hy2)).elim
         · exact h3
       have hymx3:y - x ∈ H₃:=by
         rcases hcov (y - x) with h0 | h1 | h2 | h3
         · exact (hymx0 h0).elim
         · exact (hy1 (by simpa using H₁.add_mem h1 hx1)).elim
         · exact (hx2 (by simpa using H₂.sub_mem hy2 h2)).elim
         · exact h3
       have h2y3:2•y ∈ H₃:=by
         have:=H₃.add_mem hypx3 hymx3
         convert this using 1;abel
       have h2y0:2•y ∈ H₀:=h23 ⟨H₂.nsmul_mem hy2 2,h2y3⟩
       have h2x3:2•x ∈ H₃:=by
         have:=H₃.sub_mem hypx3 hymx3
         convert this using 1;abel
       rcases htor2_3 x y ⟨h2x,h2x3⟩ ⟨h2y0,h2y3⟩ with h | h | h
       · exact hx0 h.1
       · exact hy0 h.1
       · exact hymx0 (by convert H₀.neg_mem h.1 using 1;abel)
     have hz_align:z - x ∈ H₀:=by
       by_contra hzmx0
       have hzpx0:z+x ∉ H₀:=fun h0=>hzmx0 (by
         have:=H₀.sub_mem h0 h2x
         convert this using 1;abel)
       have hzpx2:z+x ∈ H₂:=by
         rcases hcov (z+x) with h0 | h1 | h2 | h3
         · exact (hzpx0 h0).elim
         · exact (hz1 (by simpa using H₁.sub_mem h1 hx1)).elim
         · exact h2
         · exact (hx3 (by simpa using H₃.sub_mem h3 hz3)).elim
       have hzmx2:z - x ∈ H₂:=by
         rcases hcov (z - x) with h0 | h1 | h2 | h3
         · exact (hzmx0 h0).elim
         · exact (hz1 (by simpa using H₁.add_mem h1 hx1)).elim
         · exact h2
         · exact (hx3 (by simpa using H₃.sub_mem hz3 h3)).elim
       have h2z2:2•z ∈ H₂:=by
         have:=H₂.add_mem hzpx2 hzmx2
         convert this using 1;abel
       have h2z0:2•z ∈ H₀:=h23 ⟨h2z2,H₃.nsmul_mem hz3 2⟩
       have h2x2:2•x ∈ H₂:=by
         have:=H₂.sub_mem hzpx2 hzmx2
         convert this using 1;abel
       rcases htor2_2 x z ⟨h2x,h2x2⟩ ⟨h2z0,h2z2⟩ with h | h | h
       · exact hx0 h.1
       · exact hz0 h.1
       · exact hzmx0 (by convert H₀.neg_mem h.1 using 1;abel)
     exact ⟨y,z,hy2,hy0,hz3,hz0,hy_align,hz_align⟩
   ·
     by_cases h2x:2•x ∈ H₀
     ·
       have:x ∈ H₀:=by
         have:=H₀.sub_mem h3x h2x
         simpa [show 3•x - 2•x=x by abel] using this
       exact (hx0 this).elim
     ·
       have hy_pm:y - x ∈ H₀∨y+x ∈ H₀:=by
         by_contra h
         push Not at h
         have hypx3:y+x ∈ H₃:=by
           rcases hcov (y+x) with h0 | h1 | h2 | h3
           · exact (h.2 h0).elim
           · exact (hy1 (by simpa using H₁.sub_mem h1 hx1)).elim
           · exact (hx2 (by simpa using H₂.sub_mem h2 hy2)).elim
           · exact h3
         have hymx3:y - x ∈ H₃:=by
           rcases hcov (y - x) with h0 | h1 | h2 | h3
           · exact (h.1 h0).elim
           · exact (hy1 (by simpa using H₁.add_mem h1 hx1)).elim
           · exact (hx2 (by simpa using H₂.sub_mem hy2 h2)).elim
           · exact h3
         have h2x3:2•x ∈ H₃:=by
           have:=H₃.sub_mem hypx3 hymx3
           simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
         exact h2x (h13 ⟨H₁.nsmul_mem hx1 2,h2x3⟩)
       have hz_pm:z - x ∈ H₀∨z+x ∈ H₀:=by
         by_contra h
         push Not at h
         have hzpx2:z+x ∈ H₂:=by
           rcases hcov (z+x) with h0 | h1 | h2 | h3
           · exact (h.2 h0).elim
           · exact (hz1 (by simpa using H₁.sub_mem h1 hx1)).elim
           · exact h2
           · exact (hx3 (by simpa using H₃.sub_mem h3 hz3)).elim
         have hzmx2:z - x ∈ H₂:=by
           rcases hcov (z - x) with h0 | h1 | h2 | h3
           · exact (h.1 h0).elim
           · exact (hz1 (by simpa using H₁.add_mem h1 hx1)).elim
           · exact h2
           · exact (hx3 (by simpa using H₃.sub_mem hz3 h3)).elim
         have h2x2:2•x ∈ H₂:=by
           have:=H₂.sub_mem hzpx2 hzmx2
           simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
         exact h2x (h12 ⟨H₁.nsmul_mem hx1 2,h2x2⟩)
       have ⟨y',hy'2,hy'0,hy'x⟩ : ∃ y',y' ∈ H₂∧y' ∉ H₀∧y' - x ∈ H₀:=by
         rcases hy_pm with hm | hp
         · exact ⟨y,hy2,hy0,hm⟩
         · exact ⟨-y,H₂.neg_mem hy2,fun h=>hy0 (by simpa using H₀.neg_mem h),
             by simpa [sub_eq_add_neg,add_comm] using H₀.neg_mem hp⟩
       have ⟨z',hz'3,hz'0,hz'x⟩ : ∃ z',z' ∈ H₃∧z' ∉ H₀∧z' - x ∈ H₀:=by
         rcases hz_pm with hm | hp
         · exact ⟨z,hz3,hz0,hm⟩
         · exact ⟨-z,H₃.neg_mem hz3,fun h=>hz0 (by simpa using H₀.neg_mem h),
             by simpa [sub_eq_add_neg,add_comm] using H₀.neg_mem hp⟩
       exact ⟨y',z',hy'2,hy'0,hz'3,hz'0,hy'x,hz'x⟩
 obtain ⟨y',z',hy'2,hy'0,hz'3,hz'0,hy'x,hz'x⟩:=halign
 let A:AddSubgroup H₀ :=
   { carrier := {h | h.val ∈ H₁}
     add_mem':=fun ha hb=>H₁.add_mem ha hb
     zero_mem':=H₁.zero_mem
     neg_mem':=fun ha=>H₁.neg_mem ha }
 let B:AddSubgroup H₀ :=
   { carrier := {h | h.val ∈ H₂}
     add_mem':=fun ha hb=>H₂.add_mem ha hb
     zero_mem':=H₂.zero_mem
     neg_mem':=fun ha=>H₂.neg_mem ha }
 let C:AddSubgroup H₀ :=
   { carrier := {h | h.val ∈ H₃}
     add_mem':=fun ha hb=>H₃.add_mem ha hb
     zero_mem':=H₃.zero_mem
     neg_mem':=fun ha=>H₃.neg_mem ha }
 let a:H₀:=⟨y' - x,hy'x⟩
 let b:H₀:=⟨z' - x,hz'x⟩
 have hpart:=three_coset_partition A B C a b
   (fun h=>by
     have hne0:h.val+x ∉ H₀:=fun h0=>hx0 (by simpa using H₀.sub_mem h0 h.prop)
     rcases hcov (h.val+x) with h0 | h1 | h2 | h3
     · exact (hne0 h0).elim
     · left;show h.val ∈ H₁;simpa using H₁.sub_mem h1 hx1
     · right;left
       show (h - a).val ∈ H₂
       have:=H₂.sub_mem h2 hy'2
       simpa [a,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     · right;right
       show (h - b).val ∈ H₃
       have:=H₃.sub_mem h3 hz'3
       simpa [b,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this)
   (fun h hA hB=>by
     have h1:h.val+x ∈ H₁:=H₁.add_mem hA hx1
     have h2:h.val+x ∈ H₂:=by
       have:=H₂.add_mem hB hy'2
       simpa [a,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     exact hx0 (by simpa using H₀.sub_mem (h12 ⟨h1,h2⟩) h.prop))
   (fun h hA hC=>by
     have h1:h.val+x ∈ H₁:=H₁.add_mem hA hx1
     have h3:h.val+x ∈ H₃:=by
       have:=H₃.add_mem hC hz'3
       simpa [b,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     exact hx0 (by simpa using H₀.sub_mem (h13 ⟨h1,h3⟩) h.prop))
   (fun h hB hC=>by
     have h2:h.val+x ∈ H₂:=by
       have:=H₂.add_mem hB hy'2
       simpa [a,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     have h3:h.val+x ∈ H₃:=by
       have:=H₃.add_mem hC hz'3
       simpa [b,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     exact hx0 (by simpa using H₀.sub_mem (h23 ⟨h2,h3⟩) h.prop))
 have kill_equal_pair : ∀(Hi Hj:AddSubgroup G) (ui uj:G),
     Hi ⊓ Hj≤ H₀ →
     (∀ g,g ∈ H₀ ⊓ Hi↔g ∈ H₀ ⊓ Hj) →
     (∀ u v:G,2•u ∈ H₀ ⊓ Hi→ 2•v ∈ H₀ ⊓ Hi→ u ∈ H₀ ⊓ Hi∨v ∈ H₀ ⊓ Hi∨u - v ∈ H₀ ⊓ Hi) →
     (∀ u v:G,3•u ∈ H₀ ⊓ Hi→ 3•v ∈ H₀ ⊓ Hi →
       u ∈ H₀ ⊓ Hi∨v ∈ H₀ ⊓ Hi∨2•u ∈ H₀ ⊓ Hi∨u - v ∈ H₀ ⊓ Hi∨u+v ∈ H₀ ⊓ Hi) →
     ui ∈ Hi→ ui ∉ H₀→ uj ∈ Hj→ uj ∉ H₀→ ui - uj ∈ H₀ →
     (2•ui ∈ H₀∨3•ui ∈ H₀)→ False:=by
   intro Hi Hj ui uj hij heq h2L h3L huii hui0 hujj huj0 huij h23ui
   have huij_not_i:ui - uj ∉ Hi:=fun h=>huj0 (hij ⟨by simpa using Hi.sub_mem huii h,hujj⟩)
   rcases h23ui with h2ui | h3ui
   · have h2uj:2•uj ∈ H₀:=by
       have:=H₀.sub_mem h2ui (H₀.nsmul_mem huij 2)
       simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     have h2ui_L:2•ui ∈ H₀ ⊓ Hi:=⟨h2ui,Hi.nsmul_mem huii 2⟩
     have h2uj_L:2•uj ∈ H₀ ⊓ Hi:=(heq _).mpr ⟨h2uj,Hj.nsmul_mem hujj 2⟩
     rcases h2L ui uj h2ui_L h2uj_L with h | h | h
     · exact hui0 h.1
     · exact huj0 h.1
     · exact huij_not_i h.2
   · by_cases h2ui:2•ui ∈ H₀
     · have:ui ∈ H₀:=by
         have:=H₀.sub_mem h3ui h2ui
         simpa [show 3•ui - 2•ui=ui by abel] using this
       exact hui0 this
     · have h3uj:3•uj ∈ H₀:=by
         have:=H₀.sub_mem h3ui (H₀.nsmul_mem huij 3)
         simpa [show 3•ui - 3•(ui - uj)=3•uj by abel] using this
       have h3ui_L:3•ui ∈ H₀ ⊓ Hi:=⟨h3ui,Hi.nsmul_mem huii 3⟩
       have h3uj_L:3•uj ∈ H₀ ⊓ Hi:=(heq _).mpr ⟨h3uj,Hj.nsmul_mem hujj 3⟩
       have hui_add_uj:ui+uj ∉ H₀:=fun h0=>h2ui (by
         have:=H₀.add_mem h0 huij
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this)
       rcases h3L ui uj h3ui_L h3uj_L with h | h | h | h | h
       · exact hui0 h.1
       · exact huj0 h.1
       · exact h2ui h.1
       · exact huij_not_i h.2
       · exact hui_add_uj h.1
 rcases hpart with hAB | hAC | hBC
 · refine kill_equal_pair H₁ H₂ x y' h12 (fun g=>?_) htor2_1 htor3_1 hx1 hx0 hy'2 hy'0
     (by simpa using H₀.neg_mem hy'x) hx23
   constructor
   · rintro ⟨hg0,hg1⟩
     have:(⟨g,hg0⟩ : H₀) ∈ B:=hAB ▸ hg1
     exact ⟨hg0,this⟩
   · rintro ⟨hg0,hg2⟩
     have:(⟨g,hg0⟩ : H₀) ∈ A:=hAB.symm ▸ hg2
     exact ⟨hg0,this⟩
 · refine kill_equal_pair H₁ H₃ x z' h13 (fun g=>?_) htor2_1 htor3_1 hx1 hx0 hz'3 hz'0
     (by simpa using H₀.neg_mem hz'x) hx23
   constructor
   · rintro ⟨hg0,hg1⟩
     have:(⟨g,hg0⟩ : H₀) ∈ C:=hAC ▸ hg1
     exact ⟨hg0,this⟩
   · rintro ⟨hg0,hg3⟩
     have:(⟨g,hg0⟩ : H₀) ∈ A:=hAC.symm ▸ hg3
     exact ⟨hg0,this⟩
 · have hy23:2•y' ∈ H₀∨3•y' ∈ H₀:=by
     rcases hx23 with h2x | h3x
     · left;have:=H₀.add_mem h2x (H₀.nsmul_mem hy'x 2)
       simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     · right;have:=H₀.add_mem h3x (H₀.nsmul_mem hy'x 3)
       simpa [show 3•x+3•(y' - x)=3•y' by abel] using this
   refine kill_equal_pair H₂ H₃ y' z' h23 (fun g=>?_) htor2_2 htor3_2 hy'2 hy'0 hz'3 hz'0
     (by have:=H₀.sub_mem hy'x hz'x;convert this using 1;abel) hy23
   constructor
   · rintro ⟨hg0,hg2⟩
     have:(⟨g,hg0⟩ : H₀) ∈ C:=hBC ▸ hg2
     exact ⟨hg0,this⟩
   · rintro ⟨hg0,hg3⟩
     have:(⟨g,hg0⟩ : H₀) ∈ B:=hBC.symm ▸ hg3
     exact ⟨hg0,this⟩
lemma no_four_cover_triangle {G:Type*} [AddCommGroup G]
   (A B C D:AddSubgroup G)
   (hcov : ∀ x:G,x ∈ A∨x ∈ B∨x ∈ C∨x ∈ D)
   (hABC_D:A ⊓ B ⊓ C≤ D)
   (hCD_AB:C ⊓ D≤ A ⊓ B) (hBD_AC:B ⊓ D≤ A ⊓ C) (hAD_BC:A ⊓ D≤ B ⊓ C)
   (htor2_AB : ∀ x y:G,2•x ∈ A ⊓ B→ 2•y ∈ A ⊓ B→ x ∈ A ⊓ B∨y ∈ A ⊓ B∨x - y ∈ A ⊓ B)
   (htor2_AC : ∀ x y:G,2•x ∈ A ⊓ C→ 2•y ∈ A ⊓ C→ x ∈ A ⊓ C∨y ∈ A ⊓ C∨x - y ∈ A ⊓ C)
   (htor2_BC : ∀ x y:G,2•x ∈ B ⊓ C→ 2•y ∈ B ⊓ C→ x ∈ B ⊓ C∨y ∈ B ⊓ C∨x - y ∈ B ⊓ C)
   (htor3_AB : ∀ x y:G,3•x ∈ A ⊓ B→ 3•y ∈ A ⊓ B →
     x ∈ A ⊓ B∨y ∈ A ⊓ B∨2•x ∈ A ⊓ B∨x - y ∈ A ⊓ B∨x+y ∈ A ⊓ B)
   (htor3_AC : ∀ x y:G,3•x ∈ A ⊓ C→ 3•y ∈ A ⊓ C →
     x ∈ A ⊓ C∨y ∈ A ⊓ C∨2•x ∈ A ⊓ C∨x - y ∈ A ⊓ C∨x+y ∈ A ⊓ C)
   (_htor3_BC : ∀ x y:G,3•x ∈ B ⊓ C→ 3•y ∈ B ⊓ C →
     x ∈ B ⊓ C∨y ∈ B ⊓ C∨2•x ∈ B ⊓ C∨x - y ∈ B ⊓ C∨x+y ∈ B ⊓ C)
   (ha_ex : ∃ a,a ∈ A∧a ∉ B∧a ∉ C∧a ∉ D)
   (hb_ex : ∃ b,b ∈ B∧b ∉ A∧b ∉ C∧b ∉ D)
   (hc_ex : ∃ c,c ∈ C∧c ∉ A∧c ∉ B∧c ∉ D)
   (hd_ex : ∃ d,d ∈ D∧d ∉ A∧d ∉ B∧d ∉ C) :
   False:=by
 let K:AddSubgroup G:=A ⊓ B ⊓ C ⊓ D
 have hAD_K:A ⊓ D≤ K:=fun x ⟨hA,hD⟩ =>
   have ⟨hB,hC⟩:=hAD_BC ⟨hA,hD⟩;⟨⟨⟨hA,hB⟩,hC⟩,hD⟩
 have hBD_K:B ⊓ D≤ K:=fun x ⟨hB,hD⟩ =>
   have ⟨hA,hC⟩:=hBD_AC ⟨hB,hD⟩;⟨⟨⟨hA,hB⟩,hC⟩,hD⟩
 have hCD_K:C ⊓ D≤ K:=fun x ⟨hC,hD⟩ =>
   have ⟨hA,hB⟩:=hCD_AB ⟨hC,hD⟩;⟨⟨⟨hA,hB⟩,hC⟩,hD⟩
 have hABC_K:A ⊓ B ⊓ C≤ K:=fun x h=>⟨h,hABC_D h⟩
 obtain ⟨d,hdD,hdA,hdB,hdC⟩:=hd_ex
 have kill_two_K : ∀(X Y Z:AddSubgroup G),
     (∀ x,x ∈ X∨x ∈ Y∨x ∈ Z∨x ∈ D) →
     X ⊓ Z≤ K→ Y ⊓ Z≤ K→ Z ⊓ D≤ K→ X ⊓ D≤ K→ Y ⊓ D≤ K →
     K≤ X ⊓ Z→ K≤ Y ⊓ Z →
     (∀ u v,2•u ∈ X ⊓ Z→ 2•v ∈ X ⊓ Z→ u ∈ X ⊓ Z∨v ∈ X ⊓ Z∨u - v ∈ X ⊓ Z) →
     (∀ u v,2•u ∈ Y ⊓ Z→ 2•v ∈ Y ⊓ Z→ u ∈ Y ⊓ Z∨v ∈ Y ⊓ Z∨u - v ∈ Y ⊓ Z) →
     (∀ u v,3•u ∈ X ⊓ Z→ 3•v ∈ X ⊓ Z →
       u ∈ X ⊓ Z∨v ∈ X ⊓ Z∨2•u ∈ X ⊓ Z∨u - v ∈ X ⊓ Z∨u+v ∈ X ⊓ Z) →
     (∃ z,z ∈ Z∧z ∉ X∧z ∉ Y∧z ∉ D) →
     (d ∈ D∧d ∉ X∧d ∉ Y∧d ∉ Z)→ False:=by
   intro X Y Z hcov' hXZ hYZ hZD hXD hYD hK_XZ hK_YZ h2XZ h2YZ h3XZ ⟨z,hzZ,hzX,hzY,hzD⟩ ⟨hdD',hdX',hdY',hdZ'⟩
   have hzK:z ∉ K:=fun h=>hzX (hK_XZ h).1
   have hdK:d ∉ K:=fun h=>hdX' (hK_XZ h).1
   have hsplit : ∀ w ∈ Z,w ∉ K→ ∀ t ∈ D,t ∉ K →
       (w+t ∈ X∧w - t ∈ Y)∨(w+t ∈ Y∧w - t ∈ X):=by
     intro w hwZ hwK t htD htK
     have hwD:w ∉ D:=fun h=>hwK (hZD ⟨hwZ,h⟩)
     have htZ:t ∉ Z:=fun h=>htK (hZD ⟨h,htD⟩)
     have hwp:w+t ∈ X∨w+t ∈ Y:=by
       rcases hcov' (w+t) with hX | hY | hZ | hD
       · exact Or.inl hX
       · exact Or.inr hY
       · exact (htZ (by simpa using Z.sub_mem hZ hwZ)).elim
       · exact (hwD (by simpa using D.sub_mem hD htD)).elim
     have hwm:w - t ∈ X∨w - t ∈ Y:=by
       rcases hcov' (w - t) with hX | hY | hZ | hD
       · exact Or.inl hX
       · exact Or.inr hY
       · exact (htZ (by simpa using Z.sub_mem hwZ hZ)).elim
       · exact (hwD (by simpa using D.add_mem hD htD)).elim
     rcases hwp with hpX | hpY<;>rcases hwm with hmX | hmY
     ·
       have h2wX:2•w ∈ X:=by
         have:=X.add_mem hpX hmX
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       have h2tX:2•t ∈ X:=by
         have:=X.sub_mem hpX hmX
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       have h2wK:2•w ∈ K:=hXZ ⟨h2wX,Z.nsmul_mem hwZ 2⟩
       have h2tK:2•t ∈ K:=hXD ⟨h2tX,D.nsmul_mem htD 2⟩
       rcases h2YZ w t (hK_YZ h2wK) (hK_YZ h2tK) with h | h | h
       · exact (hwK (hYZ h)).elim
       · exact (htK (hYZ h)).elim
       · exact (htZ (by simpa using Z.sub_mem hwZ h.2)).elim
     · exact Or.inl ⟨hpX,hmY⟩
     · exact Or.inr ⟨hpY,hmX⟩
     ·
       have h2wY:2•w ∈ Y:=by
         have:=Y.add_mem hpY hmY
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       have h2tY:2•t ∈ Y:=by
         have:=Y.sub_mem hpY hmY
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       have h2wK:2•w ∈ K:=hYZ ⟨h2wY,Z.nsmul_mem hwZ 2⟩
       have h2tK:2•t ∈ K:=hYD ⟨h2tY,D.nsmul_mem htD 2⟩
       rcases h2XZ w t (hK_XZ h2wK) (hK_XZ h2tK) with h | h | h
       · exact (hwK (hXZ h)).elim
       · exact (htK (hXZ h)).elim
       · exact (htZ (by simpa using Z.sub_mem hwZ h.2)).elim
   have h2z_notK:2•z ∉ K:=by
     intro h2zK
     have h2zX:2•z ∈ X:=(hK_XZ h2zK).1
     have h2zY:2•z ∈ Y:=(hK_YZ h2zK).1
     rcases hsplit z hzZ hzK d hdD' hdK with ⟨hpX,hmY⟩ | ⟨hpY,hmX⟩
     · have hmX:z - d ∈ X:=by
         have:=X.sub_mem h2zX hpX
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       have h2dX:2•d ∈ X:=by
         have:=X.sub_mem hpX hmX
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       rcases h2YZ z d (hK_YZ h2zK) (hK_YZ (hXD ⟨h2dX,D.nsmul_mem hdD' 2⟩)) with h | h | h
       · exact hzK (hYZ h)
       · exact hdK (hYZ h)
       · exact hdZ' (by simpa using Z.sub_mem hzZ h.2)
     · have hmY:z - d ∈ Y:=by
         have:=Y.sub_mem h2zY hpY
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       have h2dY:2•d ∈ Y:=by
         have:=Y.sub_mem hpY hmY
         simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       rcases h2XZ z d (hK_XZ h2zK) (hK_XZ (hYD ⟨h2dY,D.nsmul_mem hdD' 2⟩)) with h | h | h
       · exact hzK (hXZ h)
       · exact hdK (hXZ h)
       · exact hdZ' (by simpa using Z.sub_mem hzZ h.2)
   have h2d_notK:2•d ∉ K:=by
     intro h2dK
     have h2dX:2•d ∈ X:=(hK_XZ h2dK).1
     have h2dY:2•d ∈ Y:=(hK_YZ h2dK).1
     rcases hsplit z hzZ hzK d hdD' hdK with ⟨hpX,hmY⟩ | ⟨hpY,hmX⟩
     · have hmX:z - d ∈ X:=by
         have:=X.sub_mem hpX h2dX
         convert this using 1;abel
       have h2zX:2•z ∈ X:=by
         have:=X.add_mem hpX hmX
         convert this using 1;abel
       exact h2z_notK (hXZ ⟨h2zX,Z.nsmul_mem hzZ 2⟩)
     · have hmY:z - d ∈ Y:=by
         have:=Y.sub_mem hpY h2dY
         convert this using 1;abel
       have h2zY:2•z ∈ Y:=by
         have:=Y.add_mem hpY hmY
         convert this using 1;abel
       exact h2z_notK (hYZ ⟨h2zY,Z.nsmul_mem hzZ 2⟩)
   have h3zd:3•z ∈ K∧3•d ∈ K:=by
     rcases hsplit z hzZ hzK d hdD' hdK with ⟨hpX,hmY⟩ | ⟨hpY,hmX⟩
     · have h2zp:=hsplit (2•z) (Z.nsmul_mem hzZ 2) h2z_notK d hdD' hdK
       have h2z_case:2•z+d ∈ Y∧2•z - d ∈ X:=by
         rcases h2zp with ⟨hX,_⟩ | hYX
         · exfalso
           have hzX':z ∈ X:=by
             have:=X.sub_mem hX hpX
             simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
           exact hzX hzX'
         · exact hYX
       have h3zK:3•z ∈ K:=by
         have h3zX:3•z ∈ X:=by
           have:=X.add_mem h2z_case.2 hpX
           simpa [show (2•z - d)+(z+d)=3•z by abel] using this
         exact hXZ ⟨h3zX,Z.nsmul_mem hzZ 3⟩
       have h2dp:=hsplit z hzZ hzK (2•d) (D.nsmul_mem hdD' 2) h2d_notK
       have h2d_case:z+2•d ∈ Y∧z - 2•d ∈ X:=by
         rcases h2dp with ⟨hX,_⟩ | hYX
         · exfalso
           have hdX'':d ∈ X:=by
             have:=X.sub_mem hX hpX
             simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
           exact hdX' hdX''
         · exact hYX
       have h3dK:3•d ∈ K:=by
         have h3dX:3•d ∈ X:=by
           have:=X.sub_mem hpX h2d_case.2
           simpa [show (z+d) - (z - 2•d)=3•d by abel] using this
         exact hXD ⟨h3dX,D.nsmul_mem hdD' 3⟩
       exact ⟨h3zK,h3dK⟩
     · have h2zp:=hsplit (2•z) (Z.nsmul_mem hzZ 2) h2z_notK d hdD' hdK
       have h2z_case:2•z+d ∈ X∧2•z - d ∈ Y:=by
         rcases h2zp with hXY | ⟨hY,_⟩
         · exact hXY
         · exfalso
           have hzY':z ∈ Y:=by
             have:=Y.sub_mem hY hpY
             simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
           exact hzY hzY'
       have h3zK:3•z ∈ K:=by
         have h3zY:3•z ∈ Y:=by
           have:=Y.add_mem h2z_case.2 hpY
           simpa [show (2•z - d)+(z+d)=3•z by abel] using this
         exact hYZ ⟨h3zY,Z.nsmul_mem hzZ 3⟩
       have h2dp:=hsplit z hzZ hzK (2•d) (D.nsmul_mem hdD' 2) h2d_notK
       have h2d_case:z+2•d ∈ X∧z - 2•d ∈ Y:=by
         rcases h2dp with hXY | ⟨hY,_⟩
         · exact hXY
         · exfalso
           have hdY'':d ∈ Y:=by
             have:=Y.sub_mem hY hpY
             simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
           exact hdY' hdY''
       have h3dK:3•d ∈ K:=by
         have h3dY:3•d ∈ Y:=by
           have:=Y.sub_mem hpY h2d_case.2
           simpa [show (z+d) - (z - 2•d)=3•d by abel] using this
         exact hYD ⟨h3dY,D.nsmul_mem hdD' 3⟩
       exact ⟨h3zK,h3dK⟩
   rcases h3XZ z d (hK_XZ h3zd.1) (hK_XZ h3zd.2) with h | h | h | h | h
   · exact hzK (hXZ h)
   · exact hdK (hXZ h)
   · exact h2z_notK (hXZ h)
   · exact hdZ' (by simpa using Z.sub_mem hzZ h.2)
   · exact hdZ' (by simpa using Z.sub_mem h.2 hzZ)
 have kill_two_strict : ∀(X Y Z:AddSubgroup G) (g₁ g₂:G),
     (∀ x,x ∈ X∨x ∈ Y∨x ∈ Z∨x ∈ D) →
     X ⊓ Y ⊓ Z≤ K→ X ⊓ D≤ K→ Y ⊓ D≤ K→ Z ⊓ D≤ K →
     K≤ X ⊓ Y →
     (∀ u v,2•u ∈ X ⊓ Y→ 2•v ∈ X ⊓ Y→ u ∈ X ⊓ Y∨v ∈ X ⊓ Y∨u - v ∈ X ⊓ Y) →
     d ∉ X→ d ∉ Y→ d ∉ Z →
     g₁ ∈ X ⊓ Y→ g₁ ∉ K→ g₂ ∈ X ⊓ Z→ g₂ ∉ K→ False:=by
   intro X Y Z g₁ g₂ hcov' hXYZ hXD hYD hZD hK_XY h2XY hdX' hdY' hdZ' hg1 hg1K hg2 hg2K
   have hg2D:g₂ ∉ D:=fun hD=>hg2K (hXD ⟨hg2.1,hD⟩)
   have h2g2_p:g₂+d ∈ Y:=by
     rcases hcov' (g₂+d) with hX | hY | hZ | hD
     · exact (hdX' (by simpa using X.sub_mem hX hg2.1)).elim
     · exact hY
     · exact (hdZ' (by simpa using Z.sub_mem hZ hg2.2)).elim
     · exact (hg2D (by simpa using D.sub_mem hD hdD)).elim
   have h2g2_m:g₂ - d ∈ Y:=by
     rcases hcov' (g₂ - d) with hX | hY | hZ | hD
     · exact (hdX' (by simpa using X.sub_mem hg2.1 hX)).elim
     · exact hY
     · exact (hdZ' (by simpa using Z.sub_mem hg2.2 hZ)).elim
     · exact (hg2D (by simpa using D.add_mem hD hdD)).elim
   have h2g2Y:2•g₂ ∈ Y:=by
     have:=Y.add_mem h2g2_p h2g2_m
     simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
   have h2dY:2•d ∈ Y:=by
     have:=Y.sub_mem h2g2_p h2g2_m
     simpa [two_nsmul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
   have h2g2K:2•g₂ ∈ K:=hXYZ ⟨⟨X.nsmul_mem hg2.1 2,h2g2Y⟩,Z.nsmul_mem hg2.2 2⟩
   have h2dK:2•d ∈ K:=hYD ⟨h2dY,D.nsmul_mem hdD 2⟩
   rcases h2XY g₂ d (hK_XY h2g2K) (hK_XY h2dK) with h | h | h
   · exact hg2K (hXYZ ⟨⟨hg2.1,h.2⟩,hg2.2⟩)
   · exact hdX' h.1
   · exact hdX' (by simpa using X.sub_mem hg2.1 h.1)
 by_cases hAB_ex : ∃ g,g ∈ A ⊓ B∧g ∉ K
 · by_cases hAC_ex : ∃ g,g ∈ A ⊓ C∧g ∉ K
   · obtain ⟨g₁,hg1,hg1K⟩:=hAB_ex
     obtain ⟨g₂,hg2,hg2K⟩:=hAC_ex
     exact kill_two_strict A B C g₁ g₂ hcov hABC_K hAD_K hBD_K hCD_K
       (fun x hx=>hx.1.1) htor2_AB hdA hdB hdC hg1 hg1K hg2 hg2K
   · by_cases hBC_ex : ∃ g,g ∈ B ⊓ C∧g ∉ K
     · obtain ⟨g₁,hg1,hg1K⟩:=hAB_ex
       obtain ⟨g₂,hg2,hg2K⟩:=hBC_ex
       exact kill_two_strict B A C g₁ g₂
         (fun x=>by rcases hcov x with hA | hB | hC | hD<;>tauto)
         (fun x ⟨⟨hB,hA⟩,hC⟩=>hABC_K ⟨⟨hA,hB⟩,hC⟩) hBD_K hAD_K hCD_K
         (fun x hx=>⟨hx.1.1.2,hx.1.1.1⟩)
         (fun u v hu hv=>by
           rcases htor2_AB u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
           · exact Or.inl ⟨h.2,h.1⟩
           · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
           · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
         hdB hdA hdC ⟨hg1.2,hg1.1⟩ hg1K hg2 hg2K
     · push Not at hAC_ex hBC_ex
       exact kill_two_K A B C hcov hAC_ex hBC_ex hCD_K hAD_K hBD_K
         (fun x hx=>⟨hx.1.1.1,hx.1.2⟩) (fun x hx=>⟨hx.1.1.2,hx.1.2⟩)
         htor2_AC htor2_BC htor3_AC hc_ex ⟨hdD,hdA,hdB,hdC⟩
 · by_cases hAC_ex : ∃ g,g ∈ A ⊓ C∧g ∉ K
   · by_cases hBC_ex : ∃ g,g ∈ B ⊓ C∧g ∉ K
     · obtain ⟨g₁,hg1,hg1K⟩:=hAC_ex
       obtain ⟨g₂,hg2,hg2K⟩:=hBC_ex
       exact kill_two_strict C A B g₁ g₂
         (fun x=>by rcases hcov x with hA | hB | hC | hD<;>tauto)
         (fun x ⟨⟨hC,hA⟩,hB⟩=>hABC_K ⟨⟨hA,hB⟩,hC⟩) hCD_K hAD_K hBD_K
         (fun x hx=>⟨hx.1.2,hx.1.1.1⟩)
         (fun u v hu hv=>by
           rcases htor2_AC u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
           · exact Or.inl ⟨h.2,h.1⟩
           · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
           · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
         hdC hdA hdB ⟨hg1.2,hg1.1⟩ hg1K ⟨hg2.2,hg2.1⟩ hg2K
     · push Not at hAB_ex hBC_ex
       exact kill_two_K A C B
         (fun x=>by rcases hcov x with hA | hB | hC | hD<;>tauto)
         hAB_ex (fun x hx=>hBC_ex x ⟨hx.2,hx.1⟩) hBD_K hAD_K hCD_K
         (fun x hx=>hx.1.1) (fun x hx=>⟨hx.1.2,hx.1.1.2⟩)
         htor2_AB
         (fun u v hu hv=>by
           rcases htor2_BC u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
           · exact Or.inl ⟨h.2,h.1⟩
           · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
           · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
         htor3_AB
         (by obtain ⟨b,hbB,hbA,hbC,hbD⟩:=hb_ex;exact ⟨b,hbB,hbA,hbC,hbD⟩)
         ⟨hdD,hdA,hdC,hdB⟩
   · push Not at hAB_ex hAC_ex
     exact kill_two_K B C A
       (fun x=>by rcases hcov x with hA | hB | hC | hD<;>tauto)
       (fun x hx=>hAB_ex x ⟨hx.2,hx.1⟩) (fun x hx=>hAC_ex x ⟨hx.2,hx.1⟩)
       hAD_K hBD_K hCD_K
       (fun x hx=>⟨hx.1.1.2,hx.1.1.1⟩) (fun x hx=>⟨hx.1.2,hx.1.1.1⟩)
       (fun u v hu hv=>by
         rcases htor2_AB u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
         · exact Or.inl ⟨h.2,h.1⟩
         · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
         · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
       (fun u v hu hv=>by
         rcases htor2_AC u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
         · exact Or.inl ⟨h.2,h.1⟩
         · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
         · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
       (fun u v hu hv=>by
         rcases htor3_AB u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
         · exact Or.inl ⟨h.2,h.1⟩
         · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
         · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
         · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
         · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
       (by obtain ⟨a,haA,haB,haC,haD⟩:=ha_ex;exact ⟨a,haA,haB,haC,haD⟩)
       ⟨hdD,hdB,hdC,hdA⟩
lemma three_cover_in_fourth {G:Type*} [AddCommGroup G]
   (A B C D L0 L1 L2:AddSubgroup G)
   (hcov : ∀ x:G,x ∈ A∨x ∈ B∨x ∈ C)
   (hA : ∃ a,a ∉ B∧a ∉ C) (hB : ∃ b,b ∉ A∧b ∉ C) (hC : ∃ c,c ∉ A∧c ∉ B)
   (hL0:L0=A ⊓ B∨L0=C ⊓ D) (hAB_L0:A ⊓ B≤ L0)
   (hL1:L1=A ⊓ C∨L1=B ⊓ D) (hAC_L1:A ⊓ C≤ L1)
   (hL2:L2=B ⊓ C∨L2=A ⊓ D) (hBC_L2:B ⊓ C≤ L2)
   (htor2_0 : ∀ u v,2•u ∈ L0→ 2•v ∈ L0→ u ∈ L0∨v ∈ L0∨u - v ∈ L0)
   (htor2_1 : ∀ u v,2•u ∈ L1→ 2•v ∈ L1→ u ∈ L1∨v ∈ L1∨u - v ∈ L1)
   (htor2_2 : ∀ u v,2•u ∈ L2→ 2•v ∈ L2→ u ∈ L2∨v ∈ L2∨u - v ∈ L2) :
   ∀ x:G,x ∈ D:=by
 have ⟨hAB,hAC,hBC,h2all⟩:=cover_three_index_two A B C hcov hA hB hC
 obtain ⟨a,haB,haC⟩:=hA
 obtain ⟨b,hbA,hbC⟩:=hB
 obtain ⟨c,hcA,hcB⟩:=hC
 have haA:a ∈ A:=(hcov a).resolve_right (by tauto)
 have hbB:b ∈ B:=((hcov b).resolve_left hbA).resolve_right hbC
 have hcC:c ∈ C:=((hcov c).resolve_left hcA).resolve_left hcB
 have h2K : ∀ x:G,2•x ∈ A ⊓ B∧2•x ∈ A ⊓ C∧2•x ∈ B ⊓ C:=fun x=>by
   have h:=h2all x
   rw [← two_nsmul] at h
   exact ⟨h.1,⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩
 have hC_D:C≤ D:=by
   have hL0_eq:L0=C ⊓ D:=by
     rcases hL0 with h | h
     · exfalso
       have h2a:2•a ∈ L0:=hAB_L0 (h2K a).1
       have h2b:2•b ∈ L0:=hAB_L0 (h2K b).1
       rcases htor2_0 a b h2a h2b with haL | hbL | habL
       · rw [h] at haL;exact haB haL.2
       · rw [h] at hbL;exact hbA hbL.1
       · rw [h] at habL;exact hbA (by simpa using A.sub_mem haA habL.1)
     · exact h
   intro w hwC
   by_cases hwA:w ∈ A
   · have hwB:=hAC w hwA hwC
     have hwL0:w ∈ L0:=hAB_L0 ⟨hwA,hwB⟩
     rw [hL0_eq] at hwL0;exact hwL0.2
   · have h2a:2•a ∈ L0:=hAB_L0 (h2K a).1
     have h2w:2•w ∈ L0:=hAB_L0 (h2K w).1
     rcases htor2_0 a w h2a h2w with haL | hwL | hawL
     · rw [hL0_eq] at haL;exact (haC haL.1).elim
     · rw [hL0_eq] at hwL;exact hwL.2
     · rw [hL0_eq] at hawL;exact (haC (by simpa using C.add_mem hawL.1 hwC)).elim
 have hB_D:B≤ D:=by
   have hL1_eq:L1=B ⊓ D:=by
     rcases hL1 with h | h
     · exfalso
       have h2a:2•a ∈ L1:=hAC_L1 (h2K a).2.1
       have h2c:2•c ∈ L1:=hAC_L1 (h2K c).2.1
       rcases htor2_1 a c h2a h2c with haL | hcL | hacL
       · rw [h] at haL;exact haC haL.2
       · rw [h] at hcL;exact hcA hcL.1
       · rw [h] at hacL;exact hcA (by simpa using A.sub_mem haA hacL.1)
     · exact h
   intro w hwB
   by_cases hwA:w ∈ A
   · have hwC:=hAB w hwA hwB
     have hwL1:w ∈ L1:=hAC_L1 ⟨hwA,hwC⟩
     rw [hL1_eq] at hwL1;exact hwL1.2
   · have h2a:2•a ∈ L1:=hAC_L1 (h2K a).2.1
     have h2w:2•w ∈ L1:=hAC_L1 (h2K w).2.1
     rcases htor2_1 a w h2a h2w with haL | hwL | hawL
     · rw [hL1_eq] at haL;exact (haB haL.1).elim
     · rw [hL1_eq] at hwL;exact hwL.2
     · rw [hL1_eq] at hawL;exact (haB (by simpa using B.add_mem hawL.1 hwB)).elim
 have hA_D:A≤ D:=by
   have hL2_eq:L2=A ⊓ D:=by
     rcases hL2 with h | h
     · exfalso
       have h2b:2•b ∈ L2:=hBC_L2 (h2K b).2.2
       have h2c:2•c ∈ L2:=hBC_L2 (h2K c).2.2
       rcases htor2_2 b c h2b h2c with hbL | hcL | hbcL
       · rw [h] at hbL;exact hbC hbL.2
       · rw [h] at hcL;exact hcB hcL.1
       · rw [h] at hbcL;exact hcB (by simpa using B.sub_mem hbB hbcL.1)
     · exact h
   intro w hwA
   by_cases hwB:w ∈ B
   · have hwC:=hAB w hwA hwB
     have hwL2:w ∈ L2:=hBC_L2 ⟨hwB,hwC⟩
     rw [hL2_eq] at hwL2;exact hwL2.2
   · have h2b:2•b ∈ L2:=hBC_L2 (h2K b).2.2
     have h2w:2•w ∈ L2:=hBC_L2 (h2K w).2.2
     rcases htor2_2 b w h2b h2w with hbL | hwL | hbwL
     · rw [hL2_eq] at hbL;exact (hbA hbL.1).elim
     · rw [hL2_eq] at hwL;exact hwL.2
     · rw [hL2_eq] at hbwL;exact (hbA (by simpa using A.add_mem hbwL.1 hwA)).elim
 intro x
 rcases hcov x with h1 | h2 | h3
 · exact hA_D h1
 · exact hB_D h2
 · exact hC_D h3
set_option maxHeartbeats 800000 in
theorem sign_rigidity_3d (Λ₁ Λ₂:AddSubgroup (Fin 3→ ℝ))
   (habs : ∀ x ∈ Λ₁,∃ y ∈ Λ₂,∀ i:Fin 3,|x i| = |y i|)
   (hdisc : ∀ j:Fin 3,∃ ε > 0,∀ t:ℝ,Pi.single j t ∈ Λ₂→ t≠0→ ε ≤ |t|) :
   ∃ k:Fin 4,∀ x ∈ Λ₁,signOp k x ∈ Λ₂:=by
 let H:Fin 4→ AddSubgroup Λ₁:=fun k =>
   { carrier := {x | signOp k x.val ∈ Λ₂}
     add_mem':=fun ha hb=>by simpa [map_add] using Λ₂.add_mem ha hb
     zero_mem':=by simp [Λ₂.zero_mem]
     neg_mem':=fun ha=>by simpa [map_neg] using Λ₂.neg_mem ha }
 let L:Fin 3→ AddSubgroup Λ₁:=fun j =>
   { carrier := {x | Pi.single j (2*x.val j) ∈ Λ₂}
     add_mem':=fun ha hb=>by
       have:=Λ₂.add_mem ha hb
       simpa [Pi.single_add,mul_add] using this
     zero_mem':=by simp [Λ₂.zero_mem]
     neg_mem':=fun ha=>by
       have:=Λ₂.neg_mem ha
       simpa [Pi.single_neg,mul_neg] using this }
 have hcov : ∀ x : Λ₁,x ∈ H 0∨x ∈ H 1∨x ∈ H 2∨x ∈ H 3:=by
   intro x
   obtain ⟨y,hy,hxy⟩:=habs x.val x.prop
   obtain ⟨k,hk⟩:=signOp_eq_of_abs_eq hxy
   have hmem:x ∈ H k:=by
     rcases hk with h | h
     · show signOp k x.val ∈ Λ₂;rw [h];exact hy
     · show signOp k x.val ∈ Λ₂;rw [h];exact Λ₂.neg_mem hy
   fin_cases k
   · exact Or.inl hmem
   · exact Or.inr (Or.inl hmem)
   · exact Or.inr (Or.inr (Or.inl hmem))
   · exact Or.inr (Or.inr (Or.inr hmem))
 have h01_L0:H 0 ⊓ H 1≤ L 0:=fun x ⟨h0,h1⟩=>by
   show Pi.single 0 (2*x.val 0) ∈ Λ₂
   rw [← signOp_sub_01];exact Λ₂.sub_mem h0 h1
 have h23_L0:H 2 ⊓ H 3≤ L 0:=fun x ⟨h2,h3⟩=>by
   show Pi.single 0 (2*x.val 0) ∈ Λ₂
   rw [← signOp_add_23];exact Λ₂.add_mem h2 h3
 have h02_L1:H 0 ⊓ H 2≤ L 1:=fun x ⟨h0,h2⟩=>by
   show Pi.single 1 (2*x.val 1) ∈ Λ₂
   rw [← signOp_sub_02];exact Λ₂.sub_mem h0 h2
 have h13_L1:H 1 ⊓ H 3≤ L 1:=fun x ⟨h1,h3⟩=>by
   show Pi.single 1 (2*x.val 1) ∈ Λ₂
   rw [← signOp_add_13];exact Λ₂.add_mem h1 h3
 have h03_L2:H 0 ⊓ H 3≤ L 2:=fun x ⟨h0,h3⟩=>by
   show Pi.single 2 (2*x.val 2) ∈ Λ₂
   rw [← signOp_sub_03];exact Λ₂.sub_mem h0 h3
 have h12_L2:H 1 ⊓ H 2≤ L 2:=fun x ⟨h1,h2⟩=>by
   show Pi.single 2 (2*x.val 2) ∈ Λ₂
   rw [← signOp_add_12];exact Λ₂.add_mem h1 h2
 have h123_0:H 1 ⊓ H 2 ⊓ H 3≤ H 0:=fun x ⟨⟨h1,h2⟩,h3⟩=>by
   show signOp 0 x.val ∈ Λ₂
   rw [← signOp_sum_123];exact Λ₂.add_mem (Λ₂.add_mem h1 h2) h3
 have h023_1:H 0 ⊓ H 2 ⊓ H 3≤ H 1:=fun x ⟨⟨h0,h2⟩,h3⟩=>by
   show signOp 1 x.val ∈ Λ₂
   have heq:signOp 1 x.val=signOp 0 x.val - signOp 2 x.val - signOp 3 x.val:=by
     rw [← signOp_sum_123];abel
   rw [heq];exact Λ₂.sub_mem (Λ₂.sub_mem h0 h2) h3
 have h013_2:H 0 ⊓ H 1 ⊓ H 3≤ H 2:=fun x ⟨⟨h0,h1⟩,h3⟩=>by
   show signOp 2 x.val ∈ Λ₂
   have heq:signOp 2 x.val=signOp 0 x.val - signOp 1 x.val - signOp 3 x.val:=by
     rw [← signOp_sum_123];abel
   rw [heq];exact Λ₂.sub_mem (Λ₂.sub_mem h0 h1) h3
 have h012_3:H 0 ⊓ H 1 ⊓ H 2≤ H 3:=fun x ⟨⟨h0,h1⟩,h2⟩=>by
   show signOp 3 x.val ∈ Λ₂
   have heq:signOp 3 x.val=signOp 0 x.val - signOp 1 x.val - signOp 2 x.val:=by
     rw [← signOp_sum_123];abel
   rw [heq];exact Λ₂.sub_mem (Λ₂.sub_mem h0 h1) h2
 have hL0_eq:L 0=H 0 ⊓ H 1∨L 0=H 2 ⊓ H 3:=by
   let P1:AddSubgroup (L 0) :=
     { carrier := {x | x.val ∈ H 0}
       add_mem':=fun ha hb=>(H 0).add_mem ha hb
       zero_mem':=(H 0).zero_mem
       neg_mem':=fun ha=>(H 0).neg_mem ha }
   let P2:AddSubgroup (L 0) :=
     { carrier := {x | x.val ∈ H 2}
       add_mem':=fun ha hb=>(H 2).add_mem ha hb
       zero_mem':=(H 2).zero_mem
       neg_mem':=fun ha=>(H 2).neg_mem ha }
   have hcovL : ∀ x:L 0,x ∈ P1∨x ∈ P2:=by
     intro x
     rcases hcov x.val with h0 | h1 | h2 | h3
     · exact Or.inl h0
     · left;show signOp 0 x.val.val ∈ Λ₂
       have:signOp 0 x.val.val=signOp 1 x.val.val+Pi.single 0 (2*x.val.val 0):=by
         rw [← signOp_sub_01];abel
       rw [this];exact Λ₂.add_mem h1 x.prop
     · exact Or.inr h2
     · right;show signOp 2 x.val.val ∈ Λ₂
       have:signOp 2 x.val.val=Pi.single 0 (2*x.val.val 0) - signOp 3 x.val.val:=by
         rw [← signOp_add_23];abel
       rw [this];exact Λ₂.sub_mem x.prop h3
   rcases not_union_two_proper P1 P2 hcovL with hP1 | hP2
   · left;refine le_antisymm ?_ h01_L0
     intro x hxL
     have h0:x ∈ H 0:=hP1 ⟨x,hxL⟩
     have h1:x ∈ H 1:=by
       show signOp 1 x.val ∈ Λ₂
       have:signOp 1 x.val=signOp 0 x.val - Pi.single 0 (2*x.val 0):=by
         rw [← signOp_sub_01];abel
       rw [this];exact Λ₂.sub_mem h0 hxL
     exact ⟨h0,h1⟩
   · right;refine le_antisymm ?_ h23_L0
     intro x hxL
     have h2:x ∈ H 2:=hP2 ⟨x,hxL⟩
     have h3:x ∈ H 3:=by
       show signOp 3 x.val ∈ Λ₂
       have:signOp 3 x.val=Pi.single 0 (2*x.val 0) - signOp 2 x.val:=by
         rw [← signOp_add_23];abel
       rw [this];exact Λ₂.sub_mem hxL h2
     exact ⟨h2,h3⟩
 have hL1_eq:L 1=H 0 ⊓ H 2∨L 1=H 1 ⊓ H 3:=by
   let P1:AddSubgroup (L 1) :=
     { carrier := {x | x.val ∈ H 0}
       add_mem':=fun ha hb=>(H 0).add_mem ha hb
       zero_mem':=(H 0).zero_mem
       neg_mem':=fun ha=>(H 0).neg_mem ha }
   let P2:AddSubgroup (L 1) :=
     { carrier := {x | x.val ∈ H 1}
       add_mem':=fun ha hb=>(H 1).add_mem ha hb
       zero_mem':=(H 1).zero_mem
       neg_mem':=fun ha=>(H 1).neg_mem ha }
   have hcovL : ∀ x:L 1,x ∈ P1∨x ∈ P2:=by
     intro x
     rcases hcov x.val with h0 | h1 | h2 | h3
     · exact Or.inl h0
     · exact Or.inr h1
     · left;show signOp 0 x.val.val ∈ Λ₂
       have:signOp 0 x.val.val=signOp 2 x.val.val+Pi.single 1 (2*x.val.val 1):=by
         rw [← signOp_sub_02];abel
       rw [this];exact Λ₂.add_mem h2 x.prop
     · right;show signOp 1 x.val.val ∈ Λ₂
       have:signOp 1 x.val.val=Pi.single 1 (2*x.val.val 1) - signOp 3 x.val.val:=by
         rw [← signOp_add_13];abel
       rw [this];exact Λ₂.sub_mem x.prop h3
   rcases not_union_two_proper P1 P2 hcovL with hP1 | hP2
   · left;refine le_antisymm ?_ h02_L1
     intro x hxL
     have h0:x ∈ H 0:=hP1 ⟨x,hxL⟩
     have h2:x ∈ H 2:=by
       show signOp 2 x.val ∈ Λ₂
       have:signOp 2 x.val=signOp 0 x.val - Pi.single 1 (2*x.val 1):=by
         rw [← signOp_sub_02];abel
       rw [this];exact Λ₂.sub_mem h0 hxL
     exact ⟨h0,h2⟩
   · right;refine le_antisymm ?_ h13_L1
     intro x hxL
     have h1:x ∈ H 1:=hP2 ⟨x,hxL⟩
     have h3:x ∈ H 3:=by
       show signOp 3 x.val ∈ Λ₂
       have:signOp 3 x.val=Pi.single 1 (2*x.val 1) - signOp 1 x.val:=by
         rw [← signOp_add_13];abel
       rw [this];exact Λ₂.sub_mem hxL h1
     exact ⟨h1,h3⟩
 have hL2_eq:L 2=H 0 ⊓ H 3∨L 2=H 1 ⊓ H 2:=by
   let P1:AddSubgroup (L 2) :=
     { carrier := {x | x.val ∈ H 0}
       add_mem':=fun ha hb=>(H 0).add_mem ha hb
       zero_mem':=(H 0).zero_mem
       neg_mem':=fun ha=>(H 0).neg_mem ha }
   let P2:AddSubgroup (L 2) :=
     { carrier := {x | x.val ∈ H 1}
       add_mem':=fun ha hb=>(H 1).add_mem ha hb
       zero_mem':=(H 1).zero_mem
       neg_mem':=fun ha=>(H 1).neg_mem ha }
   have hcovL : ∀ x:L 2,x ∈ P1∨x ∈ P2:=by
     intro x
     rcases hcov x.val with h0 | h1 | h2 | h3
     · exact Or.inl h0
     · exact Or.inr h1
     · right;show signOp 1 x.val.val ∈ Λ₂
       have:signOp 1 x.val.val=Pi.single 2 (2*x.val.val 2) - signOp 2 x.val.val:=by
         rw [← signOp_add_12];abel
       rw [this];exact Λ₂.sub_mem x.prop h2
     · left;show signOp 0 x.val.val ∈ Λ₂
       have:signOp 0 x.val.val=signOp 3 x.val.val+Pi.single 2 (2*x.val.val 2):=by
         rw [← signOp_sub_03];abel
       rw [this];exact Λ₂.add_mem h3 x.prop
   rcases not_union_two_proper P1 P2 hcovL with hP1 | hP2
   · left;refine le_antisymm ?_ h03_L2
     intro x hxL
     have h0:x ∈ H 0:=hP1 ⟨x,hxL⟩
     have h3:x ∈ H 3:=by
       show signOp 3 x.val ∈ Λ₂
       have:signOp 3 x.val=signOp 0 x.val - Pi.single 2 (2*x.val 2):=by
         rw [← signOp_sub_03];abel
       rw [this];exact Λ₂.sub_mem h0 hxL
     exact ⟨h0,h3⟩
   · right;refine le_antisymm ?_ h12_L2
     intro x hxL
     have h1:x ∈ H 1:=hP2 ⟨x,hxL⟩
     have h2:x ∈ H 2:=by
       show signOp 2 x.val ∈ Λ₂
       have:signOp 2 x.val=Pi.single 2 (2*x.val 2) - signOp 1 x.val:=by
         rw [← signOp_add_12];abel
       rw [this];exact Λ₂.sub_mem hxL h1
     exact ⟨h1,h2⟩
 have htor2 : ∀ j:Fin 3,∀ u v : Λ₁,2•u ∈ L j→ 2•v ∈ L j→ u ∈ L j∨v ∈ L j∨u - v ∈ L j :=
   fun j u v hu hv=>tor2_obstruction (L j) (tor_pigeonhole_coord Λ₁ Λ₂ j (hdisc j) 2 (by norm_num)) hu hv
 have htor3 : ∀ j:Fin 3,∀ u v : Λ₁,3•u ∈ L j→ 3•v ∈ L j →
     u ∈ L j∨v ∈ L j∨2•u ∈ L j∨u - v ∈ L j∨u+v ∈ L j :=
   fun j u v hu hv=>tor3_obstruction (L j) (tor_pigeonhole_coord Λ₁ Λ₂ j (hdisc j) 3 (by norm_num)) hu hv
 have finish_of_three : ∀(A B C D L0 L1 L2:AddSubgroup Λ₁),
     (∀ x,x ∈ A∨x ∈ B∨x ∈ C) →
     (L0=A ⊓ B∨L0=C ⊓ D)→ A ⊓ B≤ L0 →
     (L1=A ⊓ C∨L1=B ⊓ D)→ A ⊓ C≤ L1 →
     (L2=B ⊓ C∨L2=A ⊓ D)→ B ⊓ C≤ L2 →
     (∀ u v,2•u ∈ L0→ 2•v ∈ L0→ u ∈ L0∨v ∈ L0∨u - v ∈ L0) →
     (∀ u v,2•u ∈ L1→ 2•v ∈ L1→ u ∈ L1∨v ∈ L1∨u - v ∈ L1) →
     (∀ u v,2•u ∈ L2→ 2•v ∈ L2→ u ∈ L2∨v ∈ L2∨u - v ∈ L2) →
     (∀ x,x ∈ A)∨(∀ x,x ∈ B)∨(∀ x,x ∈ C)∨(∀ x,x ∈ D):=by
   intro A B C D L0 L1 L2 h3 hL0 hAB hL1 hAC hL2 hBC ht0 ht1 ht2
   by_cases hA : ∃ a,a ∉ B∧a ∉ C
   · by_cases hB : ∃ b,b ∉ A∧b ∉ C
     · by_cases hC : ∃ c,c ∉ A∧c ∉ B
       · exact Or.inr (Or.inr (Or.inr (three_cover_in_fourth A B C D L0 L1 L2 h3 hA hB hC
           hL0 hAB hL1 hAC hL2 hBC ht0 ht1 ht2)))
       · push Not at hC
         rcases not_union_two_proper A B (fun x=>by
           rcases h3 x with h1 | h2 | h3'
           · exact Or.inl h1
           · exact Or.inr h2
           · by_cases hxA:x ∈ A
             · exact Or.inl hxA
             · exact Or.inr (by_contra fun hxB=>absurd (hC x hxA) hxB)) with h | h
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
     · push Not at hB
       rcases not_union_two_proper A C (fun x=>by
         rcases h3 x with h1 | h2 | h3'
         · exact Or.inl h1
         · by_cases hxA:x ∈ A
           · exact Or.inl hxA
           · exact Or.inr (hB x hxA)
         · exact Or.inr h3') with h | h
       · exact Or.inl h
       · exact Or.inr (Or.inr (Or.inl h))
   · push Not at hA
     rcases not_union_two_proper B C (fun x=>by
       rcases h3 x with h1 | h2 | h3'
       · by_cases hxB:x ∈ B
         · exact Or.inl hxB
         · exact Or.inr (hA x hxB)
       · exact Or.inl h2
       · exact Or.inr h3') with h | h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (Or.inl h))
 have hgoal:(∀ x : Λ₁,x ∈ H 0)∨(∀ x : Λ₁,x ∈ H 1)∨(∀ x : Λ₁,x ∈ H 2)∨(∀ x : Λ₁,x ∈ H 3):=by
   by_cases h0_need : ∃ a,a ∈ H 0∧a ∉ H 1∧a ∉ H 2∧a ∉ H 3
   · by_cases h1_need : ∃ b,b ∈ H 1∧b ∉ H 0∧b ∉ H 2∧b ∉ H 3
     · by_cases h2_need : ∃ c,c ∈ H 2∧c ∉ H 0∧c ∉ H 1∧c ∉ H 3
       · by_cases h3_need : ∃ d,d ∈ H 3∧d ∉ H 0∧d ∉ H 1∧d ∉ H 2
         ·
           exfalso
           rcases hL0_eq with h0 | h0<;>rcases hL1_eq with h1 | h1<;>rcases hL2_eq with h2 | h2
           ·
             exact no_four_cover_star (H 0) (H 1) (H 2) (H 3) hcov
               (fun x hx=>(h2 ▸ h12_L2 hx).1)
               (fun x hx=>(h1 ▸ h13_L1 hx).1)
               (fun x hx=>(h0 ▸ h23_L0 hx).1)
               (h0 ▸ htor2 0) (h1 ▸ htor2 1) (h2 ▸ htor2 2)
               (h0 ▸ htor3 0) (h1 ▸ htor3 1) (h2 ▸ htor3 2)
               (by obtain ⟨b,hb1,hb0,_,_⟩:=h1_need;exact ⟨b,hb1,hb0⟩)
               (by obtain ⟨c,hc2,hc0,_,_⟩:=h2_need;exact ⟨c,hc2,hc0⟩)
               (by obtain ⟨d,hd3,hd0,_,_⟩:=h3_need;exact ⟨d,hd3,hd0⟩)
           ·
             exact no_four_cover_triangle (H 0) (H 1) (H 2) (H 3) hcov h012_3
               (h0 ▸ h23_L0) (h1 ▸ h13_L1) (h2 ▸ h03_L2)
               (h0 ▸ htor2 0) (h1 ▸ htor2 1) (h2 ▸ htor2 2)
               (h0 ▸ htor3 0) (h1 ▸ htor3 1) (h2 ▸ htor3 2)
               h0_need h1_need h2_need h3_need
           ·
             exact no_four_cover_triangle (H 0) (H 1) (H 3) (H 2)
               (fun x=>by rcases hcov x with a | b | c | d<;>tauto)
               h013_2 (h0 ▸ fun x ⟨h3,h2⟩=>h23_L0 ⟨h2,h3⟩)
               (h2 ▸ h12_L2) (h1 ▸ fun x ⟨h0',h2'⟩=>h02_L1 ⟨h0',h2'⟩)
               (h0 ▸ htor2 0) (h2 ▸ htor2 2) (h1 ▸ htor2 1)
               (h0 ▸ htor3 0) (h2 ▸ htor3 2) (h1 ▸ htor3 1)
               (by obtain ⟨a,ha0,ha1,ha2,ha3⟩:=h0_need;exact ⟨a,ha0,ha1,ha3,ha2⟩)
               (by obtain ⟨b,hb1,hb0,hb2,hb3⟩:=h1_need;exact ⟨b,hb1,hb0,hb3,hb2⟩)
               (by obtain ⟨d,hd3,hd0,hd1,hd2⟩:=h3_need;exact ⟨d,hd3,hd0,hd1,hd2⟩)
               (by obtain ⟨c,hc2,hc0,hc1,hc3⟩:=h2_need;exact ⟨c,hc2,hc0,hc1,hc3⟩)
           ·
             exact no_four_cover_star (H 1) (H 0) (H 2) (H 3)
               (fun x=>by rcases hcov x with a | b | c | d<;>tauto)
               (fun x hx=>(h1 ▸ h02_L1 hx).1)
               (fun x hx=>(h2 ▸ h03_L2 hx).1)
               (fun x hx=>(h0 ▸ h23_L0 hx).2)
               (fun u v hu hv=>by
                 rcases (h0 ▸ htor2 0) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
               (h2 ▸ htor2 2) (h1 ▸ htor2 1)
               (fun u v hu hv=>by
                 rcases (h0 ▸ htor3 0) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
                 · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
               (h2 ▸ htor3 2) (h1 ▸ htor3 1)
               (by obtain ⟨a,ha0,ha1,_,_⟩:=h0_need;exact ⟨a,ha0,ha1⟩)
               (by obtain ⟨c,hc2,_,hc1,_⟩:=h2_need;exact ⟨c,hc2,hc1⟩)
               (by obtain ⟨d,hd3,_,hd1,_⟩:=h3_need;exact ⟨d,hd3,hd1⟩)
           ·
             exact no_four_cover_triangle (H 0) (H 2) (H 3) (H 1)
               (fun x=>by rcases hcov x with a | b | c | d<;>tauto)
               h023_1 (h1 ▸ fun x ⟨h3,h1'⟩=>h13_L1 ⟨h1',h3⟩)
               (h2 ▸ fun x ⟨h2',h1'⟩=>h12_L2 ⟨h1',h2'⟩) (h0 ▸ h01_L0)
               (h1 ▸ htor2 1) (h2 ▸ htor2 2) (h0 ▸ htor2 0)
               (h1 ▸ htor3 1) (h2 ▸ htor3 2) (h0 ▸ htor3 0)
               (by obtain ⟨a,ha0,ha1,ha2,ha3⟩:=h0_need;exact ⟨a,ha0,ha2,ha3,ha1⟩)
               (by obtain ⟨c,hc2,hc0,hc1,hc3⟩:=h2_need;exact ⟨c,hc2,hc0,hc3,hc1⟩)
               (by obtain ⟨d,hd3,hd0,hd1,hd2⟩:=h3_need;exact ⟨d,hd3,hd0,hd2,hd1⟩)
               (by obtain ⟨b,hb1,hb0,hb2,hb3⟩:=h1_need;exact ⟨b,hb1,hb0,hb2,hb3⟩)
           ·
             exact no_four_cover_star (H 2) (H 0) (H 1) (H 3)
               (fun x=>by rcases hcov x with a | b | c | d<;>tauto)
               (fun x hx=>(h0 ▸ h01_L0 hx).1)
               (fun x hx=>(h2 ▸ h03_L2 hx).2)
               (fun x hx=>(h1 ▸ h13_L1 hx).2)
               (fun u v hu hv=>by
                 rcases (h1 ▸ htor2 1) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
               (fun u v hu hv=>by
                 rcases (h2 ▸ htor2 2) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
               (h0 ▸ htor2 0)
               (fun u v hu hv=>by
                 rcases (h1 ▸ htor3 1) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
                 · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
               (fun u v hu hv=>by
                 rcases (h2 ▸ htor3 2) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
                 · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
               (h0 ▸ htor3 0)
               (by obtain ⟨a,ha0,_,ha2,_⟩:=h0_need;exact ⟨a,ha0,ha2⟩)
               (by obtain ⟨b,hb1,_,hb2,_⟩:=h1_need;exact ⟨b,hb1,hb2⟩)
               (by obtain ⟨d,hd3,_,_,hd2⟩:=h3_need;exact ⟨d,hd3,hd2⟩)
           ·
             exact no_four_cover_star (H 3) (H 0) (H 1) (H 2)
               (fun x=>by rcases hcov x with a | b | c | d<;>tauto)
               (fun x hx=>(h0 ▸ h01_L0 hx).2)
               (fun x hx=>(h1 ▸ h02_L1 hx).2)
               (fun x hx=>(h2 ▸ h12_L2 hx).2)
               (fun u v hu hv=>by
                 rcases (h2 ▸ htor2 2) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
               (fun u v hu hv=>by
                 rcases (h1 ▸ htor2 1) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
               (fun u v hu hv=>by
                 rcases (h0 ▸ htor2 0) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr ⟨h.2,h.1⟩))
               (fun u v hu hv=>by
                 rcases (h2 ▸ htor3 2) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
                 · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
               (fun u v hu hv=>by
                 rcases (h1 ▸ htor3 1) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
                 · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
               (fun u v hu hv=>by
                 rcases (h0 ▸ htor3 0) u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ with h | h | h | h | h
                 · exact Or.inl ⟨h.2,h.1⟩
                 · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
                 · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩)))
                 · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))))
               (by obtain ⟨a,ha0,_,_,ha3⟩:=h0_need;exact ⟨a,ha0,ha3⟩)
               (by obtain ⟨b,hb1,_,_,hb3⟩:=h1_need;exact ⟨b,hb1,hb3⟩)
               (by obtain ⟨c,hc2,_,_,hc3⟩:=h2_need;exact ⟨c,hc2,hc3⟩)
           ·
             exact no_four_cover_triangle (H 1) (H 2) (H 3) (H 0)
               (fun x=>by rcases hcov x with a | b | c | d<;>tauto)
               h123_0 (h2 ▸ fun x ⟨h3,h0'⟩=>h03_L2 ⟨h0',h3⟩)
               (h1 ▸ fun x ⟨h2',h0'⟩=>h02_L1 ⟨h0',h2'⟩)
               (h0 ▸ fun x ⟨h1',h0'⟩=>h01_L0 ⟨h0',h1'⟩)
               (h2 ▸ htor2 2) (h1 ▸ htor2 1) (h0 ▸ htor2 0)
               (h2 ▸ htor3 2) (h1 ▸ htor3 1) (h0 ▸ htor3 0)
               (by obtain ⟨b,hb1,hb0,hb2,hb3⟩:=h1_need;exact ⟨b,hb1,hb2,hb3,hb0⟩)
               (by obtain ⟨c,hc2,hc0,hc1,hc3⟩:=h2_need;exact ⟨c,hc2,hc1,hc3,hc0⟩)
               (by obtain ⟨d,hd3,hd0,hd1,hd2⟩:=h3_need;exact ⟨d,hd3,hd1,hd2,hd0⟩)
               (by obtain ⟨a,ha0,ha1,ha2,ha3⟩:=h0_need;exact ⟨a,ha0,ha1,ha2,ha3⟩)
         ·
           push Not at h3_need
           have h3cov : ∀ x : Λ₁,x ∈ H 0∨x ∈ H 1∨x ∈ H 2:=fun x=>by
             rcases hcov x with h0 | h1 | h2 | h3
             · exact Or.inl h0
             · exact Or.inr (Or.inl h1)
             · exact Or.inr (Or.inr h2)
             · by_cases hx0:x ∈ H 0
               · exact Or.inl hx0
               · by_cases hx1:x ∈ H 1
                 · exact Or.inr (Or.inl hx1)
                 · exact Or.inr (Or.inr (h3_need x h3 hx0 hx1))
           exact finish_of_three (H 0) (H 1) (H 2) (H 3) (L 0) (L 1) (L 2) h3cov
             hL0_eq h01_L0 hL1_eq h02_L1 hL2_eq.symm h12_L2 (htor2 0) (htor2 1) (htor2 2)
       ·
         push Not at h2_need
         have h3cov : ∀ x : Λ₁,x ∈ H 0∨x ∈ H 1∨x ∈ H 3:=fun x=>by
           rcases hcov x with h0 | h1 | h2 | h3
           · exact Or.inl h0
           · exact Or.inr (Or.inl h1)
           · by_cases hx0:x ∈ H 0
             · exact Or.inl hx0
             · by_cases hx1:x ∈ H 1
               · exact Or.inr (Or.inl hx1)
               · exact Or.inr (Or.inr (h2_need x h2 hx0 hx1))
           · exact Or.inr (Or.inr h3)
         have h:=finish_of_three (H 0) (H 1) (H 3) (H 2) (L 0) (L 2) (L 1) h3cov
           (by rcases hL0_eq with a | b;exact Or.inl a;exact Or.inr (by rw [b,inf_comm]))
           h01_L0
           (by rcases hL2_eq with a | b;exact Or.inl a;exact Or.inr b)
           h03_L2
           (by rcases hL1_eq with a | b;exact Or.inr a;exact Or.inl (by rw [b,inf_comm]))
           (fun x ⟨h1,h3⟩=>h13_L1 ⟨h1,h3⟩)
           (htor2 0) (htor2 2) (htor2 1)
         rcases h with a | b | c | d<;>tauto
     ·
       push Not at h1_need
       have h3cov : ∀ x : Λ₁,x ∈ H 0∨x ∈ H 2∨x ∈ H 3:=fun x=>by
         rcases hcov x with h0 | h1 | h2 | h3
         · exact Or.inl h0
         · by_cases hx0:x ∈ H 0
           · exact Or.inl hx0
           · by_cases hx2:x ∈ H 2
             · exact Or.inr (Or.inl hx2)
             · exact Or.inr (Or.inr (h1_need x h1 hx0 hx2))
         · exact Or.inr (Or.inl h2)
         · exact Or.inr (Or.inr h3)
       have h:=finish_of_three (H 0) (H 2) (H 3) (H 1) (L 1) (L 2) (L 0) h3cov
         (by rcases hL1_eq with a | b;exact Or.inl a;exact Or.inr (by rw [b,inf_comm]))
         h02_L1
         (by rcases hL2_eq with a | b;exact Or.inl a;exact Or.inr (by rw [b,inf_comm]))
         h03_L2
         (by rcases hL0_eq with a | b;exact Or.inr a;exact Or.inl b)
         h23_L0
         (htor2 1) (htor2 2) (htor2 0)
       rcases h with a | b | c | d<;>tauto
   ·
     push Not at h0_need
     have h3cov : ∀ x : Λ₁,x ∈ H 1∨x ∈ H 2∨x ∈ H 3:=fun x=>by
       rcases hcov x with h0 | h1 | h2 | h3
       · by_cases hx1:x ∈ H 1
         · exact Or.inl hx1
         · by_cases hx2:x ∈ H 2
           · exact Or.inr (Or.inl hx2)
           · exact Or.inr (Or.inr (h0_need x h0 hx1 hx2))
       · exact Or.inl h1
       · exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)
     have h:=finish_of_three (H 1) (H 2) (H 3) (H 0) (L 2) (L 1) (L 0) h3cov
       (by rcases hL2_eq with a | b;exact Or.inr (by rw [a,inf_comm]);exact Or.inl b)
       h12_L2
       (by rcases hL1_eq with a | b;exact Or.inr (by rw [a,inf_comm]);exact Or.inl b)
       h13_L1
       (by rcases hL0_eq with a | b;exact Or.inr (by rw [a,inf_comm]);exact Or.inl b)
       h23_L0
       (htor2 2) (htor2 1) (htor2 0)
     rcases h with a | b | c | d<;>tauto
 rcases hgoal with h0 | h1 | h2 | h3
 · exact ⟨0,fun x hx=>h0 ⟨x,hx⟩⟩
 · exact ⟨1,fun x hx=>h1 ⟨x,hx⟩⟩
 · exact ⟨2,fun x hx=>h2 ⟨x,hx⟩⟩
 · exact ⟨3,fun x hx=>h3 ⟨x,hx⟩⟩
end IrrationalLattices.SignRigidity

namespace IrrationalLattices.Pencil
noncomputable def binIdx (B:ℝ) (K:ℕ) (hK:0< K) (x:ℝ):Fin K :=
 let t:=Int.floor ((x+B)*(K:ℝ)/(2*B))
 let idx:=min (K - 1) (Int.toNat t)
 ⟨idx,by omega⟩
lemma binIdx_diff_le {B:ℝ} (hB:0< B) {K:ℕ} (hK:0< K) {x y:ℝ}
   (hx1 : -B≤ x) (hx2:x≤ B) (hy1 : -B≤ y) (hy2:y≤ B)
   (heq:binIdx B K hK x=binIdx B K hK y) :
   |x - y| ≤ 2*B/(K:ℝ):=by
 have hKpos:(0:ℝ)< (K:ℝ):=by exact_mod_cast hK
 have h2B:(0:ℝ)< 2*B:=by linarith
 set ux:=(x+B)*(K:ℝ)/(2*B)
 set uy:=(y+B)*(K:ℝ)/(2*B)
 have hux0:0≤ ux:=div_nonneg (mul_nonneg (by linarith) hKpos.le) h2B.le
 have huy0:0≤ uy:=div_nonneg (mul_nonneg (by linarith) hKpos.le) h2B.le
 have huxK:ux≤ (K:ℝ):=by
   rw [div_le_iff₀ h2B];nlinarith
 have huyK:uy≤ (K:ℝ):=by
   rw [div_le_iff₀ h2B];nlinarith
 have hfl_x:(0:ℤ)≤ Int.floor ux:=Int.floor_nonneg.mpr hux0
 have hfl_y:(0:ℤ)≤ Int.floor uy:=Int.floor_nonneg.mpr huy0
 have hidx:min (K - 1) (Int.toNat (Int.floor ux))=min (K - 1) (Int.toNat (Int.floor uy)) :=
   congrArg Fin.val heq
 have hdiff_u : |ux - uy| ≤ 1:=by
   have hto_x:((Int.toNat (Int.floor ux):ℕ):ℝ)=((Int.floor ux:ℤ):ℝ):=by
     exact_mod_cast Int.toNat_of_nonneg hfl_x
   have hto_y:((Int.toNat (Int.floor uy):ℕ):ℝ)=((Int.floor uy:ℤ):ℝ):=by
     exact_mod_cast Int.toNat_of_nonneg hfl_y
   have hfl_le_x:((Int.toNat (Int.floor ux):ℕ):ℝ)≤ ux:=by
     rw [hto_x];exact Int.floor_le ux
   have hfl_lt_x:ux< ((Int.toNat (Int.floor ux):ℕ):ℝ)+1:=by
     rw [hto_x];exact Int.lt_floor_add_one ux
   have hfl_le_y:((Int.toNat (Int.floor uy):ℕ):ℝ)≤ uy:=by
     rw [hto_y];exact Int.floor_le uy
   have hfl_lt_y:uy< ((Int.toNat (Int.floor uy):ℕ):ℝ)+1:=by
     rw [hto_y];exact Int.lt_floor_add_one uy
   by_cases h1:Int.toNat (Int.floor ux)< K - 1
   · have h2:Int.toNat (Int.floor uy)< K - 1:=by omega
     have he:Int.toNat (Int.floor ux)=Int.toNat (Int.floor uy):=by omega
     rw [he] at hfl_le_x hfl_lt_x
     rw [abs_le];constructor<;>linarith
   · have h2:K - 1≤ Int.toNat (Int.floor uy):=by omega
     have hkm1_x:((K - 1:ℕ):ℝ)≤ ux:=by
       have:((K - 1:ℕ):ℝ)≤ ((Int.toNat (Int.floor ux):ℕ):ℝ):=by exact_mod_cast (show K - 1≤ Int.toNat (Int.floor ux) by omega)
       linarith
     have hkm1_y:((K - 1:ℕ):ℝ)≤ uy:=by
       have:((K - 1:ℕ):ℝ)≤ ((Int.toNat (Int.floor uy):ℕ):ℝ):=by exact_mod_cast h2
       linarith
     have hKsub:((K - 1:ℕ):ℝ)=(K:ℝ) - 1:=by
       rw [Nat.cast_sub hK,Nat.cast_one]
     rw [hKsub] at hkm1_x hkm1_y
     rw [abs_le];constructor<;>linarith
 have hsub:ux - uy=(x - y)*(K:ℝ)/(2*B):=by
   simp only [ux,uy];ring
 rw [hsub,abs_div,abs_mul,abs_of_pos hKpos,abs_of_pos h2B,div_le_one h2B] at hdiff_u
 rw [le_div_iff₀ hKpos]
 linarith
lemma dirichlet_box_step (L:(Fin 3→ ℝ) →ₗ[ℝ] (Fin 3→ ℝ))
   (M:ℝ) (hM:0< M)
   (hbound : ∀ v:Fin 3→ ℝ,∀ i:Fin 3,|L v i| ≤ M*(|v 0| + |v 1| + |v 2|))
   (m:ℕ) (hm:2≤ m) :
   ∃ p:Fin 3→ ℤ,p≠0∧(∀ j,|p j| < (m:ℤ)^2) ∧
     |L (fun j=>(p j:ℝ)) 1| ≤ 12*M/(m:ℝ) ∧
     |L (fun j=>(p j:ℝ)) 2| ≤ 12*M/(m:ℝ):=by
 have hm2_pos:0< m^2:=by positivity
 have hK_pos:0< m^3 - 1:=by
   have:8≤ m^3:=by nlinarith
   omega
 set B:=3*M*(m:ℝ)^2 with hB_def
 have hB_pos:0< B:=by positivity
 let f:(Fin 3→ Fin (m^2))→ Fin (m^3 - 1) × Fin (m^3 - 1):=fun v =>
   let vr:Fin 3→ ℝ:=fun j=>((v j).val:ℝ)
   (binIdx B (m^3 - 1) hK_pos (L vr 1),binIdx B (m^3 - 1) hK_pos (L vr 2))
 have hcard:Fintype.card (Fin (m^3 - 1) × Fin (m^3 - 1)) <
     Fintype.card (Fin 3→ Fin (m^2)):=by
   simp only [Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,
     Finset.card_univ]
   have h1:m^3 - 1< m^3:=by
     have:1≤ m^3:=by nlinarith
     omega
   have h2:(m^3 - 1)*(m^3 - 1)< m^3*m^3:=Nat.mul_lt_mul'' h1 h1
   have h3:(m^2)^3=m^3*m^3:=by ring
   omega
 obtain ⟨u,v,huv,hfeq⟩:=Fintype.exists_ne_map_eq_of_card_lt f hcard
 let p:Fin 3→ ℤ:=fun j=>((u j).val:ℤ) - ((v j).val:ℤ)
 have hp_ne:p≠0:=by
   intro hp0
   apply huv
   ext j
   have:=congrFun hp0 j
   simp only [p,Pi.zero_apply] at this
   omega
 have hp_lt : ∀ j,|p j| < (m:ℤ)^2:=by
   intro j
   have hu:((u j).val:ℤ)< (m:ℤ)^2:=by exact_mod_cast (u j).isLt
   have hv:((v j).val:ℤ)< (m:ℤ)^2:=by exact_mod_cast (v j).isLt
   have hu0:(0:ℤ)≤ (u j).val:=Nat.cast_nonneg _
   have hv0:(0:ℤ)≤ (v j).val:=Nat.cast_nonneg _
   simp only [p]
   rw [abs_lt];constructor<;>omega
 have hbox : ∀(w:Fin 3→ Fin (m^2)) (i:Fin 3),
     -B≤ L (fun j=>((w j).val:ℝ)) i∧L (fun j=>((w j).val:ℝ)) i≤ B:=by
   intro w i
   have hb:=hbound (fun j=>((w j).val:ℝ)) i
   have hw : ∀ j,|((w j).val:ℝ)| ≤ (m:ℝ)^2:=by
     intro j
     rw [abs_of_nonneg (Nat.cast_nonneg _)]
     exact_mod_cast le_of_lt (w j).isLt
   have hle : |L (fun j=>((w j).val:ℝ)) i| ≤ B:=by
     have hsum : |((w 0).val:ℝ)| + |((w 1).val:ℝ)| + |((w 2).val:ℝ)| ≤ 3*(m:ℝ)^2:=by
       linarith [hw 0,hw 1,hw 2]
     calc |L (fun j=>((w j).val:ℝ)) i|
         ≤ M*(|((w 0).val:ℝ)| + |((w 1).val:ℝ)| + |((w 2).val:ℝ)|):=hb
       _≤ M*(3*(m:ℝ)^2):=mul_le_mul_of_nonneg_left hsum hM.le
       _=B:=by ring
   exact abs_le.mp hle
 have hlin:(fun j=>(p j:ℝ)) =
     (fun j=>((u j).val:ℝ)) - (fun j=>((v j).val:ℝ)):=by
   ext j;simp [p]
 have h1eq:binIdx B (m^3 - 1) hK_pos (L (fun j=>((u j).val:ℝ)) 1) =
     binIdx B (m^3 - 1) hK_pos (L (fun j=>((v j).val:ℝ)) 1):=congrArg Prod.fst hfeq
 have h2eq:binIdx B (m^3 - 1) hK_pos (L (fun j=>((u j).val:ℝ)) 2) =
     binIdx B (m^3 - 1) hK_pos (L (fun j=>((v j).val:ℝ)) 2):=congrArg Prod.snd hfeq
 have hd1:=binIdx_diff_le hB_pos hK_pos (hbox u 1).1 (hbox u 1).2 (hbox v 1).1 (hbox v 1).2 h1eq
 have hd2:=binIdx_diff_le hB_pos hK_pos (hbox u 2).1 (hbox u 2).2 (hbox v 2).1 (hbox v 2).2 h2eq
 have hfrac:2*B/((m^3 - 1:ℕ):ℝ)≤ 12*M/(m:ℝ):=by
   have hmR:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
   have hKposR:(0:ℝ)< ((m^3 - 1:ℕ):ℝ):=by exact_mod_cast hK_pos
   have hKge:(m:ℝ)^3/2≤ ((m^3 - 1:ℕ):ℝ):=by
     have:(1:ℕ)≤ m^3:=by nlinarith
     rw [Nat.cast_sub this,Nat.cast_pow,Nat.cast_one]
     nlinarith
   rw [div_le_div_iff₀ hKposR (by positivity:(0:ℝ)< (m:ℝ))]
   simp only [hB_def]
   nlinarith
 refine ⟨p,hp_ne,hp_lt,?_,?_⟩
 · rw [hlin,map_sub];simpa only [Pi.sub_apply] using hd1.trans hfrac
 · rw [hlin,map_sub];simpa only [Pi.sub_apply] using hd2.trans hfrac
def z2r (v:Fin 3→ ℤ):Fin 3→ ℝ:=fun i=>(v i:ℝ)
lemma z2r_add (u v:Fin 3→ ℤ):z2r (u+v)=z2r u+z2r v:=by
 ext i;simp [z2r]
lemma z2r_sub (u v:Fin 3→ ℤ):z2r (u - v)=z2r u - z2r v:=by
 ext i;simp [z2r]
lemma z2r_neg (u:Fin 3→ ℤ):z2r (-u) = -z2r u:=by
 ext i;simp [z2r]
lemma z2r_zsmul (n:ℤ) (u:Fin 3→ ℤ):z2r (n•u)=(n:ℝ)•z2r u:=by
 ext i;simp [z2r]
lemma z2r_eq_zero_iff (u:Fin 3→ ℤ):z2r u=0↔u=0:=by
 constructor
 · intro h;ext i;have:=congrFun h i;simp [z2r] at this;exact this
 · rintro rfl;ext i;simp [z2r]
lemma linear_coord_bound (L:(Fin 3→ ℝ) →ₗ[ℝ] (Fin 3→ ℝ)) :
   ∃ M>0,∀ v:Fin 3→ ℝ,∀ i:Fin 3,|L v i| ≤ M*(|v 0| + |v 1| + |v 2|):=by
 let M:ℝ:=1 + ∑ i:Fin 3,∑ j:Fin 3,|L (Pi.single j 1) i|
 have hM:0< M:=by
   have:0≤ ∑ i:Fin 3,∑ j:Fin 3,|L (Pi.single j 1) i| :=
     Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _
   linarith
 refine ⟨M,hM,fun v i=>?_⟩
 have hv_decomp:v = ∑ j:Fin 3,v j•Pi.single j (1:ℝ):=by
   ext k;simp [Finset.sum_apply,Pi.single_apply]
 have hLv:L v i = ∑ j:Fin 3,v j*L (Pi.single j 1) i:=by
   conv_lhs=>rw [hv_decomp]
   simp [map_sum,map_smul,Finset.sum_apply]
 rw [hLv]
 calc |∑ j:Fin 3,v j*L (Pi.single j 1) i|
     ≤ ∑ j:Fin 3,|v j*L (Pi.single j 1) i|:=Finset.abs_sum_le_sum_abs _ _
   _ = ∑ j:Fin 3,|v j| * |L (Pi.single j 1) i|:=by
       refine Finset.sum_congr rfl fun j _=>abs_mul _ _
   _≤ ∑ j:Fin 3,|v j| * M:=by
       refine Finset.sum_le_sum fun j _=>?_
       have hle : |L (Pi.single j 1) i| ≤ M:=by
         have h1 : |L (Pi.single j 1) i| ≤ ∑ j':Fin 3,|L (Pi.single j' 1) i| :=
           Finset.single_le_sum (f:=fun j'=>|L (Pi.single j' 1) i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
         have h2 : ∑ j':Fin 3,|L (Pi.single j' 1) i| ≤
             ∑ i':Fin 3,∑ j':Fin 3,|L (Pi.single j' 1) i'| :=
           Finset.single_le_sum (f:=fun i'=>∑ j':Fin 3,|L (Pi.single j' 1) i'|)
             (fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ i)
         linarith
       exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
   _=M*(|v 0| + |v 1| + |v 2|):=by simp [Fin.sum_univ_three];ring
lemma exists_const_subseq_of_bounded (w:ℕ→ Fin 3→ ℤ) (N:ℕ)
   (hbdd : ∀ k:ℕ,∀ j:Fin 3,|w k j| ≤ (N:ℤ)) :
   ∃ w₀:Fin 3→ ℤ,∀ M:ℕ,∃ k≥M,w k=w₀:=by
 let I:Finset ℤ:=Finset.Icc (-(N:ℤ)) (N:ℤ)
 let box:Finset (Fin 3→ ℤ):=Fintype.piFinset (fun _:Fin 3=>I)
 have hmem : ∀ k:ℕ,w k ∈ box:=by
   intro k
   simp only [box,Fintype.mem_piFinset,I,Finset.mem_Icc]
   intro j
   exact abs_le.mp (hbdd k j)
 by_contra h
 push Not at h
 choose M hM using h
 let Mmax:ℕ:=box.sup M
 have hcontra:=hM (w Mmax) Mmax (Finset.le_sup (hmem Mmax))
 exact hcontra rfl
lemma exists_axis_approx (X:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ))
   (K:ℝ) (hK:0< K) (ε : ℝ) (hε : 0< ε) :
   ∃ p:Fin 3→ ℤ,p≠0∧K< X (z2r p) 0 ∧ |X (z2r p) 1| < ε ∧ |X (z2r p) 2| < ε:=by
 by_cases hrat : ∃ p₀:Fin 3→ ℤ,p₀≠0∧X (z2r p₀) 1=0∧X (z2r p₀) 2=0
 · obtain ⟨p₀,hp0,h1,h2⟩:=hrat
   have h0_ne:X (z2r p₀) 0≠0:=by
     intro h0
     have hX0:X (z2r p₀)=0:=by ext i;fin_cases i<;>assumption
     have hz0:z2r p₀=0:=X.injective (by simpa using hX0)
     exact hp0 ((z2r_eq_zero_iff p₀).mp hz0)
   let p₁:Fin 3→ ℤ:=if 0< X (z2r p₀) 0 then p₀ else -p₀
   have hp1_0:0< X (z2r p₁) 0:=by
     dsimp only [p₁]
     split_ifs with hpos
     · exact hpos
     · rw [z2r_neg,map_neg,Pi.neg_apply]
       have:X (z2r p₀) 0< 0:=lt_of_le_of_ne (not_lt.mp hpos) h0_ne
       linarith
   have hp1_1:X (z2r p₁) 1=0:=by
     dsimp only [p₁];split_ifs<;>simp [z2r_neg,h1]
   have hp1_2:X (z2r p₁) 2=0:=by
     dsimp only [p₁];split_ifs<;>simp [z2r_neg,h2]
   let N:ℕ:=Nat.floor (K/X (z2r p₁) 0)+1
   have hN_pos:0< N:=Nat.succ_pos _
   let p:Fin 3→ ℤ:=(N:ℤ)•p₁
   have hp_z2r:X (z2r p)=(N:ℝ)•X (z2r p₁):=by
     change X (z2r ((N:ℤ)•p₁))=(N:ℝ)•X (z2r p₁)
     rw [z2r_zsmul,map_smul];simp
   have hp0_val:K< X (z2r p) 0:=by
     have:X (z2r p) 0=(N:ℝ)*X (z2r p₁) 0:=by
       rw [hp_z2r];simp
     rw [this]
     have hlt:K/X (z2r p₁) 0< (N:ℝ):=by
       dsimp [N];push_cast;exact Nat.lt_floor_add_one _
     exact (div_lt_iff₀ hp1_0).mp hlt
   have hp1_val:X (z2r p) 1=0:=by rw [hp_z2r];simp [hp1_1]
   have hp2_val:X (z2r p) 2=0:=by rw [hp_z2r];simp [hp1_2]
   have hp_ne:p≠0:=by
     intro h0;rw [h0] at hp0_val
     have:X (z2r 0)=0:=by rw [(z2r_eq_zero_iff 0).mpr rfl];simp
     rw [this] at hp0_val;simp at hp0_val;linarith
   refine ⟨p,hp_ne,hp0_val,?_,?_⟩
   · rw [hp1_val,abs_zero];exact hε
   · rw [hp2_val,abs_zero];exact hε
 · push Not at hrat
   obtain ⟨M,hM,hbound⟩:=linear_coord_bound X.toLinearMap
   obtain ⟨Mi,hMi,hbound_i⟩:=linear_coord_bound X.symm.toLinearMap
   let B:ℝ:=max K 1
   have hB:0< B:=lt_of_lt_of_le one_pos (le_max_right K 1)
   let R:ℕ:=Nat.ceil (3*Mi*B)
   let I:Finset ℤ:=Finset.Icc (-(R:ℤ)) (R:ℤ)
   let box:Finset (Fin 3→ ℤ):=Fintype.piFinset (fun _:Fin 3=>I)
   let S:Finset (Fin 3→ ℤ):=box.filter (fun v=>v≠0)
   have hmem_S : ∀ v:Fin 3→ ℤ,v≠0→ |X (z2r v) 0| ≤ K→ |X (z2r v) 1| ≤ 1→ |X (z2r v) 2| ≤ 1 →
       v ∈ S:=by
     intro v hv h0 h1 h2
     rw [Finset.mem_filter]
     refine ⟨?_,hv⟩
     rw [Fintype.mem_piFinset]
     intro j
     rw [Finset.mem_Icc]
     have hinv:z2r v j=X.symm (X (z2r v)) j:=by simp
     have hle : |X.symm (X (z2r v)) j| ≤ Mi*(|X (z2r v) 0| + |X (z2r v) 1| + |X (z2r v) 2|) :=
       hbound_i (X (z2r v)) j
     rw [← hinv] at hle
     have hsum : |X (z2r v) 0| + |X (z2r v) 1| + |X (z2r v) 2| ≤ 3*B:=by
       have hK_B:K≤ B:=le_max_left K 1
       have h1_B:(1:ℝ)≤ B:=le_max_right K 1
       linarith
     have hvR : |(v j:ℝ)| ≤ (R:ℝ):=by
       calc |(v j:ℝ)| = |z2r v j|:=rfl
         _≤ Mi*(|X (z2r v) 0| + |X (z2r v) 1| + |X (z2r v) 2|):=hle
         _≤ Mi*(3*B):=mul_le_mul_of_nonneg_left hsum hMi.le
         _=3*Mi*B:=by ring
         _≤ (R:ℝ):=Nat.le_ceil _
     have hvR_Z : |v j| ≤ (R:ℤ):=by exact_mod_cast hvR
     exact abs_le.mp hvR_Z
   let g:(Fin 3→ ℤ)→ ℝ:=fun v=>max |X (z2r v) 1| |X (z2r v) 2|
   have hg_pos : ∀ v ∈ S,0< g v:=by
     intro v hv
     have hvne:v≠0:=(Finset.mem_filter.mp hv).2
     by_cases h1:X (z2r v) 1=0
     · have h2:X (z2r v) 2≠0:=hrat v hvne h1
       exact lt_of_lt_of_le (abs_pos.mpr h2) (le_max_right _ _)
     · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
   let δ : ℝ:=min (min ε 1) (if hS:S.Nonempty then S.inf' hS g else 1)
   have hδ_pos:0< δ:=by
     refine lt_min (lt_min hε one_pos) ?_
     split_ifs with hS
     · rw [Finset.lt_inf'_iff];exact hg_pos
     · exact one_pos
   let m:ℕ:=max 2 (Nat.floor (12*M / δ)+1)
   have hm2:2≤ m:=le_max_left _ _
   have hfrac:12*M/(m:ℝ)< δ:=by
     have hm_gt:12*M / δ < (m:ℝ):=by
       have h1:12*M / δ < (Nat.floor (12*M / δ)+1:ℕ):=by
         push_cast;exact Nat.lt_floor_add_one _
       exact lt_of_lt_of_le h1 (by exact_mod_cast le_max_right 2 _)
     have hm_pos:(0:ℝ)< (m:ℝ):=by exact_mod_cast (show 0< m by omega)
     rw [div_lt_iff₀ hm_pos]
     have:=(div_lt_iff₀ hδ_pos).mp hm_gt
     linarith
   obtain ⟨p,hp_ne,_,hp1,hp2⟩:=dirichlet_box_step X.toLinearMap M hM hbound m hm2
   have hp1_δ : |X (z2r p) 1| < δ:=lt_of_le_of_lt hp1 hfrac
   have hp2_δ : |X (z2r p) 2| < δ:=lt_of_le_of_lt hp2 hfrac
   have hp1_ε : |X (z2r p) 1| < ε:=lt_of_lt_of_le hp1_δ ((min_le_left _ _).trans (min_le_left _ _))
   have hp2_ε : |X (z2r p) 2| < ε:=lt_of_lt_of_le hp2_δ ((min_le_left _ _).trans (min_le_left _ _))
   have hp1_1 : |X (z2r p) 1| ≤ 1:=(lt_of_lt_of_le hp1_δ ((min_le_left _ _).trans (min_le_right _ _))).le
   have hp2_1 : |X (z2r p) 2| ≤ 1:=(lt_of_lt_of_le hp2_δ ((min_le_left _ _).trans (min_le_right _ _))).le
   have hp0_gt:K< |X (z2r p) 0|:=by
     by_contra hle
     have hpS:p ∈ S:=hmem_S p hp_ne (not_lt.mp hle) hp1_1 hp2_1
     have hS_ne:S.Nonempty:=⟨p,hpS⟩
     have hδ_le : δ ≤ g p:=by
       have h1 : δ ≤ (if hS:S.Nonempty then S.inf' hS g else 1):=min_le_right _ _
       rw [dif_pos hS_ne] at h1
       exact h1.trans (Finset.inf'_le g hpS)
     have hgp_lt:g p< δ:=max_lt hp1_δ hp2_δ
     linarith
   by_cases hpos:0≤ X (z2r p) 0
   · rw [abs_of_nonneg hpos] at hp0_gt
     exact ⟨p,hp_ne,hp0_gt,hp1_ε,hp2_ε⟩
   · have hneg:X (z2r p) 0< 0:=not_le.mp hpos
     rw [abs_of_neg hneg] at hp0_gt
     refine ⟨-p,neg_ne_zero.mpr hp_ne,?_,?_,?_⟩
     · simpa [z2r_neg] using hp0_gt
     · simpa [z2r_neg] using hp1_ε
     · simpa [z2r_neg] using hp2_ε
set_option maxHeartbeats 800000 in
lemma pencil_matched_vector
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ))
   {l₀ l₁ l₂ m₁:ℝ} (hl01:l₀< l₁) (hl12:l₁< l₂) (hm01:l₀< m₁) (hm12:m₁< l₂)
   (hAB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     (Y (z2r w) 0^2+Y (z2r w) 1^2+Y (z2r w) 2^2 =
       X (z2r v) 0^2+X (z2r v) 1^2+X (z2r v) 2^2) ∧
     (l₀*Y (z2r w) 0^2+m₁*Y (z2r w) 1^2+l₂*Y (z2r w) 2^2 =
       l₀*X (z2r v) 0^2+l₁*X (z2r v) 1^2+l₂*X (z2r v) 2^2))
   (v₀:Fin 3→ ℤ) :
   ∃ w₀:Fin 3→ ℤ,
     Y (z2r w₀) 0=X (z2r v₀) 0 ∧
     Y (z2r w₀) 1^2+Y (z2r w₀) 2^2=X (z2r v₀) 1^2+X (z2r v₀) 2^2 ∧
     (m₁ - l₀)*Y (z2r w₀) 1^2+(l₂ - l₀)*Y (z2r w₀) 2^2 =
       (l₁ - l₀)*X (z2r v₀) 1^2+(l₂ - l₀)*X (z2r v₀) 2^2:=by
 have hl02:l₀< l₂:=lt_trans hl01 hl12
 have hp_ex : ∀ k:ℕ,∃ p:Fin 3→ ℤ,p≠0 ∧
     |X (z2r v₀) 0| + (k:ℝ)+2< X (z2r p) 0 ∧
     |X (z2r p) 1| < 1/((k:ℝ)+1) ∧
     |X (z2r p) 2| < 1/((k:ℝ)+1):=fun k =>
   exists_axis_approx X (|X (z2r v₀) 0| + (k:ℝ)+2) (by positivity)
     (1/((k:ℝ)+1)) (by positivity)
 choose p hp_ne hp0 hp1 hp2 using hp_ex
 have hq_ex : ∀ k:ℕ,∃ q:Fin 3→ ℤ,0≤ Y (z2r q) 0 ∧
     (Y (z2r q) 0^2+Y (z2r q) 1^2+Y (z2r q) 2^2 =
       X (z2r (p k)) 0^2+X (z2r (p k)) 1^2+X (z2r (p k)) 2^2) ∧
     ((m₁ - l₀)*Y (z2r q) 1^2+(l₂ - l₀)*Y (z2r q) 2^2 =
       (l₁ - l₀)*X (z2r (p k)) 1^2+(l₂ - l₀)*X (z2r (p k)) 2^2):=by
   intro k
   obtain ⟨q,_,h1,h2⟩:=hAB (p k) (hp_ne k)
   have hdiff:(m₁ - l₀)*Y (z2r q) 1^2+(l₂ - l₀)*Y (z2r q) 2^2 =
       (l₁ - l₀)*X (z2r (p k)) 1^2+(l₂ - l₀)*X (z2r (p k)) 2^2:=by
     linear_combination h2 - l₀*h1
   by_cases hpos:0≤ Y (z2r q) 0
   · exact ⟨q,hpos,h1,hdiff⟩
   · refine ⟨-q,?_,?_,?_⟩
     · rw [z2r_neg,map_neg,Pi.neg_apply];linarith
     · simpa [z2r_neg] using h1
     · simpa [z2r_neg] using hdiff
 choose q hq0 hq1 hq2 using hq_ex
 have hvp_ne : ∀ k:ℕ,v₀+p k≠0:=by
   intro k h0
   have:X (z2r (v₀+p k)) 0=0:=by
     rw [h0,(z2r_eq_zero_iff 0).mpr rfl];simp
   rw [z2r_add,map_add,Pi.add_apply] at this
   have:=hp0 k
   linarith [neg_abs_le (X (z2r v₀) 0)]
 have hw_ex : ∀ k:ℕ,∃ w:Fin 3→ ℤ,0≤ Y (z2r w) 0 ∧
     (Y (z2r w) 0^2+Y (z2r w) 1^2+Y (z2r w) 2^2 =
       X (z2r (v₀+p k)) 0^2+X (z2r (v₀+p k)) 1^2+X (z2r (v₀+p k)) 2^2) ∧
     ((m₁ - l₀)*Y (z2r w) 1^2+(l₂ - l₀)*Y (z2r w) 2^2 =
       (l₁ - l₀)*X (z2r (v₀+p k)) 1^2+(l₂ - l₀)*X (z2r (v₀+p k)) 2^2):=by
   intro k
   obtain ⟨w,_,h1,h2⟩:=hAB (v₀+p k) (hvp_ne k)
   have hdiff:(m₁ - l₀)*Y (z2r w) 1^2+(l₂ - l₀)*Y (z2r w) 2^2 =
       (l₁ - l₀)*X (z2r (v₀+p k)) 1^2+(l₂ - l₀)*X (z2r (v₀+p k)) 2^2:=by
     linear_combination h2 - l₀*h1
   by_cases hpos:0≤ Y (z2r w) 0
   · exact ⟨w,hpos,h1,hdiff⟩
   · refine ⟨-w,?_,?_,?_⟩
     · rw [z2r_neg,map_neg,Pi.neg_apply];linarith
     · simpa [z2r_neg] using h1
     · simpa [z2r_neg] using hdiff
 choose w hw0 hw1 hw2 using hw_ex
 set Cq:ℝ:=(l₁ - l₀+(l₂ - l₀))/(m₁ - l₀) with hCq_def
 have hCq_pos:0< Cq:=div_pos (by linarith) (by linarith)
 have hq12_sq : ∀ k:ℕ,Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2≤ Cq/((k:ℝ)+1)^2:=by
   intro k
   have h1:=hp1 k
   have h2:=hp2 k
   have h1sq:X (z2r (p k)) 1^2≤ 1/((k:ℝ)+1)^2:=by
     rw [← sq_abs]
     exact (pow_le_pow_left₀ (abs_nonneg _) h1.le 2).trans_eq (by rw [div_pow,one_pow])
   have h2sq:X (z2r (p k)) 2^2≤ 1/((k:ℝ)+1)^2:=by
     rw [← sq_abs]
     exact (pow_le_pow_left₀ (abs_nonneg _) h2.le 2).trans_eq (by rw [div_pow,one_pow])
   have hlhs:(m₁ - l₀)*(Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2) ≤
       (m₁ - l₀)*Y (z2r (q k)) 1^2+(l₂ - l₀)*Y (z2r (q k)) 2^2:=by
     nlinarith [sq_nonneg (Y (z2r (q k)) 2)]
   rw [hq2 k] at hlhs
   have hrhs:(l₁ - l₀)*X (z2r (p k)) 1^2+(l₂ - l₀)*X (z2r (p k)) 2^2 ≤
       (l₁ - l₀+(l₂ - l₀))*(1/((k:ℝ)+1)^2):=by
     nlinarith
   have hcomb:(m₁ - l₀)*(Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2) ≤
       (l₁ - l₀+(l₂ - l₀))/((k:ℝ)+1)^2:=by
     calc _≤ _:=hlhs.trans hrhs
       _=_:=by ring
   have hmpos:0< m₁ - l₀:=by linarith
   have hk2pos:(0:ℝ)< ((k:ℝ)+1)^2:=by positivity
   have hcomb2:(m₁ - l₀)*(Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2)*((k:ℝ)+1)^2 ≤
       l₁ - l₀+(l₂ - l₀):=(le_div_iff₀ hk2pos).mp hcomb
   rw [hCq_def,div_div,le_div_iff₀ (by positivity)]
   linarith
 have hq0_diff : ∀ k:ℕ,|Y (z2r (q k)) 0 - X (z2r (p k)) 0| ≤
     (2+Cq)/(((k:ℝ)+1)^2*((k:ℝ)+2)):=by
   intro k
   have hXpos:(k:ℝ)+2≤ X (z2r (p k)) 0:=by linarith [hp0 k,abs_nonneg (X (z2r v₀) 0)]
   have hsum_pos:(k:ℝ)+2≤ Y (z2r (q k)) 0+X (z2r (p k)) 0:=by linarith [hq0 k]
   have hdenom_pos:0< Y (z2r (q k)) 0+X (z2r (p k)) 0:=by linarith
   have hsq_diff:(Y (z2r (q k)) 0 - X (z2r (p k)) 0)*(Y (z2r (q k)) 0+X (z2r (p k)) 0) =
       X (z2r (p k)) 1^2+X (z2r (p k)) 2^2 - (Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2):=by
     linarith [hq1 k]
   have h1sq:X (z2r (p k)) 1^2≤ 1/((k:ℝ)+1)^2:=by
     rw [← sq_abs]
     exact (pow_le_pow_left₀ (abs_nonneg _) (hp1 k).le 2).trans_eq (by rw [div_pow,one_pow])
   have h2sq:X (z2r (p k)) 2^2≤ 1/((k:ℝ)+1)^2:=by
     rw [← sq_abs]
     exact (pow_le_pow_left₀ (abs_nonneg _) (hp2 k).le 2).trans_eq (by rw [div_pow,one_pow])
   have hnum_abs : |X (z2r (p k)) 1^2+X (z2r (p k)) 2^2 -
       (Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2)| ≤ (2+Cq)/((k:ℝ)+1)^2:=by
     have hqbd:=hq12_sq k
     have hsplit:(2+Cq)/((k:ℝ)+1)^2=2/((k:ℝ)+1)^2+Cq/((k:ℝ)+1)^2:=by ring
     have h2div:2/((k:ℝ)+1)^2=1/((k:ℝ)+1)^2+1/((k:ℝ)+1)^2:=by ring
     have hpos1:(0:ℝ)≤ 1/((k:ℝ)+1)^2:=by positivity
     have hposC:(0:ℝ)≤ Cq/((k:ℝ)+1)^2:=by positivity
     rw [abs_le]
     constructor
     · linarith [sq_nonneg (X (z2r (p k)) 1),sq_nonneg (X (z2r (p k)) 2)]
     · linarith [sq_nonneg (Y (z2r (q k)) 1),sq_nonneg (Y (z2r (q k)) 2)]
   have hprod_abs : |Y (z2r (q k)) 0 - X (z2r (p k)) 0| * (Y (z2r (q k)) 0+X (z2r (p k)) 0) ≤
       (2+Cq)/((k:ℝ)+1)^2:=by
     rw [← abs_of_pos hdenom_pos,← abs_mul,hsq_diff]
     exact hnum_abs
   have hstep : |Y (z2r (q k)) 0 - X (z2r (p k)) 0| * ((k:ℝ)+2) ≤
       (2+Cq)/((k:ℝ)+1)^2 :=
     (mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)).trans hprod_abs
   rw [le_div_iff₀ (by positivity)]
   have : |Y (z2r (q k)) 0 - X (z2r (p k)) 0| * (((k:ℝ)+1)^2*((k:ℝ)+2)) =
       (|Y (z2r (q k)) 0 - X (z2r (p k)) 0| * ((k:ℝ)+2))*((k:ℝ)+1)^2:=by ring
   rw [this]
   have hmul:=mul_le_mul_of_nonneg_right hstep (by positivity:(0:ℝ)≤ ((k:ℝ)+1)^2)
   rwa [div_mul_cancel₀ _ (by positivity)] at hmul
 set Bx:ℝ:=(|X (z2r v₀) 1| + 1)^2+(|X (z2r v₀) 2| + 1)^2 with hBx_def
 set Cw:ℝ:=(l₂ - l₀)*Bx/(m₁ - l₀) with hCw_def
 have hBx_nonneg:0≤ Bx:=by positivity
 have hCw_nonneg:0≤ Cw:=div_nonneg (mul_nonneg (by linarith) hBx_nonneg) (by linarith)
 have hXvp12_le : ∀ k:ℕ,X (z2r (v₀+p k)) 1^2+X (z2r (v₀+p k)) 2^2≤ Bx:=by
   intro k
   have h1 : |X (z2r (v₀+p k)) 1| ≤ |X (z2r v₀) 1| + 1:=by
     rw [z2r_add,map_add,Pi.add_apply]
     have h1k : |X (z2r (p k)) 1| ≤ 1:=(hp1 k).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
     exact (abs_add_le _ _).trans (by linarith)
   have h2 : |X (z2r (v₀+p k)) 2| ≤ |X (z2r v₀) 2| + 1:=by
     rw [z2r_add,map_add,Pi.add_apply]
     have h2k : |X (z2r (p k)) 2| ≤ 1:=(hp2 k).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
     exact (abs_add_le _ _).trans (by linarith)
   have h1sq:X (z2r (v₀+p k)) 1^2≤ (|X (z2r v₀) 1| + 1)^2:=by
     rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h1 2
   have h2sq:X (z2r (v₀+p k)) 2^2≤ (|X (z2r v₀) 2| + 1)^2:=by
     rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h2 2
   linarith [hBx_def]
 have hw12_sq : ∀ k:ℕ,Y (z2r (w k)) 1^2+Y (z2r (w k)) 2^2≤ Cw:=by
   intro k
   have hlhs:(m₁ - l₀)*(Y (z2r (w k)) 1^2+Y (z2r (w k)) 2^2) ≤
       (m₁ - l₀)*Y (z2r (w k)) 1^2+(l₂ - l₀)*Y (z2r (w k)) 2^2:=by
     nlinarith [sq_nonneg (Y (z2r (w k)) 2)]
   rw [hw2 k] at hlhs
   have hrhs:(l₁ - l₀)*X (z2r (v₀+p k)) 1^2+(l₂ - l₀)*X (z2r (v₀+p k)) 2^2 ≤
       (l₂ - l₀)*Bx:=by
     have:=hXvp12_le k
     nlinarith [sq_nonneg (X (z2r (v₀+p k)) 1)]
   have hmpos:0< m₁ - l₀:=by linarith
   rw [hCw_def,le_div_iff₀ hmpos]
   linarith
 have hw0_diff : ∀ k:ℕ,|Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0| ≤ (Bx+Cw)/((k:ℝ)+2):=by
   intro k
   have hXvp0:(k:ℝ)+2≤ X (z2r (v₀+p k)) 0:=by
     rw [z2r_add,map_add,Pi.add_apply]
     linarith [hp0 k,neg_abs_le (X (z2r v₀) 0)]
   have hsum_pos:(k:ℝ)+2≤ Y (z2r (w k)) 0+X (z2r (v₀+p k)) 0:=by linarith [hw0 k]
   have hdenom_pos:0< Y (z2r (w k)) 0+X (z2r (v₀+p k)) 0:=by linarith
   have hsq_diff:(Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0)*(Y (z2r (w k)) 0+X (z2r (v₀+p k)) 0) =
       X (z2r (v₀+p k)) 1^2+X (z2r (v₀+p k)) 2^2 -
         (Y (z2r (w k)) 1^2+Y (z2r (w k)) 2^2):=by
     linarith [hw1 k]
   have hnum_abs : |X (z2r (v₀+p k)) 1^2+X (z2r (v₀+p k)) 2^2 -
       (Y (z2r (w k)) 1^2+Y (z2r (w k)) 2^2)| ≤ Bx+Cw:=by
     rw [abs_le]
     constructor<;>linarith [hXvp12_le k,hw12_sq k,
       sq_nonneg (X (z2r (v₀+p k)) 1),sq_nonneg (X (z2r (v₀+p k)) 2),
       sq_nonneg (Y (z2r (w k)) 1),sq_nonneg (Y (z2r (w k)) 2)]
   have hprod_abs : |Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0| *
       (Y (z2r (w k)) 0+X (z2r (v₀+p k)) 0)≤ Bx+Cw:=by
     rw [← abs_of_pos hdenom_pos,← abs_mul,hsq_diff]
     exact hnum_abs
   rw [le_div_iff₀ (by positivity)]
   exact (mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)).trans hprod_abs
 obtain ⟨Mi,hMi,hbound_i⟩:=linear_coord_bound Y.symm.toLinearMap
 set Btotal:ℝ:=|X (z2r v₀) 0| + (Bx+Cw)+(2+Cq)+2*(1+Cw+Cq) with hBtot_def
 let N:ℕ:=Nat.ceil (3*Mi*Btotal)
 have hdiff_bdd : ∀ k:ℕ,∀ j:Fin 3,|(w k - q k) j| ≤ (N:ℤ):=by
   intro k j
   have h0 : |Y (z2r (w k - q k)) 0| ≤ |X (z2r v₀) 0| + (Bx+Cw)+(2+Cq):=by
     rw [z2r_sub,map_sub,Pi.sub_apply]
     have hdecomp:Y (z2r (w k)) 0 - Y (z2r (q k)) 0 =
         X (z2r v₀) 0+(Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0) -
           (Y (z2r (q k)) 0 - X (z2r (p k)) 0):=by
       rw [z2r_add,map_add,Pi.add_apply];ring
     rw [hdecomp]
     have hd1 : |Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0| ≤ Bx+Cw :=
       (hw0_diff k).trans (div_le_self (by linarith) (by linarith))
     have hd2 : |Y (z2r (q k)) 0 - X (z2r (p k)) 0| ≤ 2+Cq :=
       (hq0_diff k).trans (div_le_self (by linarith) (by nlinarith))
     have htri1:=abs_sub (X (z2r v₀) 0+(Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0))
       (Y (z2r (q k)) 0 - X (z2r (p k)) 0)
     have htri2:=abs_add_le (X (z2r v₀) 0) (Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0)
     linarith
   have h1 : |Y (z2r (w k - q k)) 1| ≤ 1+Cw+Cq:=by
     rw [z2r_sub,map_sub,Pi.sub_apply]
     have hw1' : |Y (z2r (w k)) 1| ≤ 1/2+Cw:=by
       nlinarith [sq_abs (Y (z2r (w k)) 1),sq_nonneg (|Y (z2r (w k)) 1| - 1),
         sq_nonneg (Y (z2r (w k)) 2),hw12_sq k]
     have hq1' : |Y (z2r (q k)) 1| ≤ 1/2+Cq:=by
       have hk0:(0:ℝ)≤ (k:ℝ):=Nat.cast_nonneg k
       have hk1ge:(1:ℝ)≤ ((k:ℝ)+1)^2:=by nlinarith
       have hqle:Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2≤ Cq :=
         (hq12_sq k).trans (div_le_self hCq_pos.le hk1ge)
       nlinarith [sq_abs (Y (z2r (q k)) 1),sq_nonneg (|Y (z2r (q k)) 1| - 1),
         sq_nonneg (Y (z2r (q k)) 2)]
     linarith [abs_sub (Y (z2r (w k)) 1) (Y (z2r (q k)) 1)]
   have h2 : |Y (z2r (w k - q k)) 2| ≤ 1+Cw+Cq:=by
     rw [z2r_sub,map_sub,Pi.sub_apply]
     have hw2' : |Y (z2r (w k)) 2| ≤ 1/2+Cw:=by
       nlinarith [sq_abs (Y (z2r (w k)) 2),sq_nonneg (|Y (z2r (w k)) 2| - 1),
         sq_nonneg (Y (z2r (w k)) 1),hw12_sq k]
     have hq2' : |Y (z2r (q k)) 2| ≤ 1/2+Cq:=by
       have hk0:(0:ℝ)≤ (k:ℝ):=Nat.cast_nonneg k
       have hk1ge:(1:ℝ)≤ ((k:ℝ)+1)^2:=by nlinarith
       have hqle:Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2≤ Cq :=
         (hq12_sq k).trans (div_le_self hCq_pos.le hk1ge)
       nlinarith [sq_abs (Y (z2r (q k)) 2),sq_nonneg (|Y (z2r (q k)) 2| - 1),
         sq_nonneg (Y (z2r (q k)) 1)]
     linarith [abs_sub (Y (z2r (w k)) 2) (Y (z2r (q k)) 2)]
   have hinv:z2r (w k - q k) j=Y.symm (Y (z2r (w k - q k))) j:=by simp
   have hle : |Y.symm (Y (z2r (w k - q k))) j| ≤
       Mi*(|Y (z2r (w k - q k)) 0| + |Y (z2r (w k - q k)) 1| + |Y (z2r (w k - q k)) 2|) :=
     hbound_i (Y (z2r (w k - q k))) j
   rw [← hinv] at hle
   have hR : |((w k - q k) j:ℝ)| ≤ (N:ℝ):=by
     have hBt0:0≤ Btotal:=by linarith [abs_nonneg (X (z2r v₀) 0)]
     calc |((w k - q k) j:ℝ)| = |z2r (w k - q k) j|:=rfl
       _≤ Mi*(|Y (z2r (w k - q k)) 0| + |Y (z2r (w k - q k)) 1| + |Y (z2r (w k - q k)) 2|):=hle
       _≤ Mi*Btotal:=mul_le_mul_of_nonneg_left (by linarith [hBtot_def]) hMi.le
       _≤ Mi*(3*Btotal):=mul_le_mul_of_nonneg_left (by linarith) hMi.le
       _=3*Mi*Btotal:=by ring
       _≤ (N:ℝ):=Nat.le_ceil _
   exact_mod_cast hR
 obtain ⟨w₀,hw0_inf⟩:=exists_const_subseq_of_bounded (fun k=>w k - q k) N hdiff_bdd
 have eq_of_eps : ∀ a b:ℝ,(∀ ε > 0,|a - b| ≤ ε)→ a=b:=by
   intro a b h
   by_contra hne
   have hpos:0< |a - b|:=abs_pos.mpr (sub_ne_zero.mpr hne)
   linarith [h (|a - b| / 2) (half_pos hpos)]
 have hY0_eq:Y (z2r w₀) 0=X (z2r v₀) 0:=by
   apply eq_of_eps
   intro ε hε
   let M:ℕ:=Nat.ceil ((Bx+Cw+(2+Cq)) / ε)+1
   obtain ⟨k,hkM,hwk⟩:=hw0_inf M
   have hwk':Y (z2r w₀) 0=Y (z2r (w k)) 0 - Y (z2r (q k)) 0:=by
     rw [← hwk,z2r_sub,map_sub,Pi.sub_apply]
   have hdecomp:Y (z2r w₀) 0 - X (z2r v₀) 0 =
       (Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0) - (Y (z2r (q k)) 0 - X (z2r (p k)) 0):=by
     rw [hwk',z2r_add,map_add,Pi.add_apply];ring
   rw [hdecomp]
   have hd1:=hw0_diff k
   have hd2 : |Y (z2r (q k)) 0 - X (z2r (p k)) 0| ≤ (2+Cq)/((k:ℝ)+2):=by
     refine (hq0_diff k).trans ?_
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hk0:(0:ℝ)≤ (k:ℝ):=Nat.cast_nonneg k
     have hge1:(1:ℝ)≤ ((k:ℝ)+1)^2:=by nlinarith
     have hden:(k:ℝ)+2≤ ((k:ℝ)+1)^2*((k:ℝ)+2):=by nlinarith
     nlinarith
   have hk_ge:(Bx+Cw+(2+Cq)) / ε ≤ (k:ℝ)+2:=by
     have h1:(Bx+Cw+(2+Cq)) / ε ≤ (M:ℝ):=by
       dsimp [M];push_cast;linarith [Nat.le_ceil ((Bx+Cw+(2+Cq)) / ε)]
     have h2:(M:ℝ)≤ (k:ℝ):=by exact_mod_cast hkM
     linarith
   have hsum_le:(Bx+Cw+(2+Cq))/((k:ℝ)+2)≤ ε:=by
     rw [div_le_iff₀ (by positivity)]
     have:=(div_le_iff₀ hε).mp hk_ge
     linarith
   calc |(Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0) - (Y (z2r (q k)) 0 - X (z2r (p k)) 0)|
       ≤ |Y (z2r (w k)) 0 - X (z2r (v₀+p k)) 0| + |Y (z2r (q k)) 0 - X (z2r (p k)) 0|:=abs_sub _ _
     _≤ (Bx+Cw)/((k:ℝ)+2)+(2+Cq)/((k:ℝ)+2):=add_le_add hd1 hd2
     _=(Bx+Cw+(2+Cq))/((k:ℝ)+2):=by ring
     _≤ ε:=hsum_le
 have hq_abs : ∀ k:ℕ,∀ j:Fin 3,j=1∨j=2→ |Y (z2r (q k)) j| ≤ (1+Cq)/((k:ℝ)+1):=by
   intro k j hj
   have hsq:Y (z2r (q k)) j^2≤ Cq/((k:ℝ)+1)^2:=by
     rcases hj with rfl | rfl
     · linarith [hq12_sq k,sq_nonneg (Y (z2r (q k)) 2)]
     · linarith [hq12_sq k,sq_nonneg (Y (z2r (q k)) 1)]
   have hsq2:(|Y (z2r (q k)) j| * ((k:ℝ)+1))^2≤ Cq:=by
     rw [mul_pow,sq_abs]
     have:=(le_div_iff₀ (by positivity:(0:ℝ)< ((k:ℝ)+1)^2)).mp hsq
     linarith
   have hle1 : |Y (z2r (q k)) j| * ((k:ℝ)+1)≤ 1+Cq:=by
     nlinarith [sq_nonneg (|Y (z2r (q k)) j| * ((k:ℝ)+1) - 1)]
   exact (le_div_iff₀ (by positivity)).mpr hle1
 have h12_eq:Y (z2r w₀) 1^2+Y (z2r w₀) 2^2=X (z2r v₀) 1^2+X (z2r v₀) 2^2:=by
   apply eq_of_eps
   intro ε hε
   set K1:ℝ:=2 * |X (z2r v₀) 0| * (2+Cq) +
       2*(|Y (z2r w₀) 1| + |Y (z2r w₀) 2|)*(1+Cq) +
       2*(|X (z2r v₀) 1| + |X (z2r v₀) 2|)+1
   have hK1_pos:0< K1:=by positivity
   let M:ℕ:=Nat.ceil (K1 / ε)+1
   obtain ⟨k,hkM,hwk⟩:=hw0_inf M
   have hwk_add:w k=w₀+q k:=by rw [← hwk];abel
   have hsub:=congrArg id (sub_eq_sub_iff_add_eq_add.mpr (by linarith [hw1 k,hq1 k] :
     (Y (z2r (w k)) 0^2+Y (z2r (w k)) 1^2+Y (z2r (w k)) 2^2) +
       (X (z2r (p k)) 0^2+X (z2r (p k)) 1^2+X (z2r (p k)) 2^2) =
     (X (z2r (v₀+p k)) 0^2+X (z2r (v₀+p k)) 1^2+X (z2r (v₀+p k)) 2^2) +
       (Y (z2r (q k)) 0^2+Y (z2r (q k)) 1^2+Y (z2r (q k)) 2^2)))
   have hdiff_id:(Y (z2r w₀) 1^2+Y (z2r w₀) 2^2) - (X (z2r v₀) 1^2+X (z2r v₀) 2^2) =
       2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0) +
       2*X (z2r v₀) 1*X (z2r (p k)) 1+2*X (z2r v₀) 2*X (z2r (p k)) 2 -
       2*Y (z2r w₀) 1*Y (z2r (q k)) 1 - 2*Y (z2r w₀) 2*Y (z2r (q k)) 2:=by
     have hw0':Y (z2r (w k)) 0=Y (z2r w₀) 0+Y (z2r (q k)) 0:=by
       rw [hwk_add,z2r_add,map_add,Pi.add_apply]
     have hw1':Y (z2r (w k)) 1=Y (z2r w₀) 1+Y (z2r (q k)) 1:=by
       rw [hwk_add,z2r_add,map_add,Pi.add_apply]
     have hw2':Y (z2r (w k)) 2=Y (z2r w₀) 2+Y (z2r (q k)) 2:=by
       rw [hwk_add,z2r_add,map_add,Pi.add_apply]
     have hv0':X (z2r (v₀+p k)) 0=X (z2r v₀) 0+X (z2r (p k)) 0:=by
       rw [z2r_add,map_add,Pi.add_apply]
     have hv1':X (z2r (v₀+p k)) 1=X (z2r v₀) 1+X (z2r (p k)) 1:=by
       rw [z2r_add,map_add,Pi.add_apply]
     have hv2':X (z2r (v₀+p k)) 2=X (z2r v₀) 2+X (z2r (p k)) 2:=by
       rw [z2r_add,map_add,Pi.add_apply]
     have heq1:=hw1 k
     have heq2:=hq1 k
     rw [hw0',hw1',hw2',hv0',hv1',hv2',hY0_eq] at heq1
     linear_combination heq1 - heq2
   rw [hdiff_id]
   have hq0_le : |X (z2r (p k)) 0 - Y (z2r (q k)) 0| ≤ (2+Cq)/((k:ℝ)+1):=by
     rw [abs_sub_comm]
     refine (hq0_diff k).trans ?_
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hk0:(0:ℝ)≤ (k:ℝ):=Nat.cast_nonneg k
     have hge1:(1:ℝ)≤ ((k:ℝ)+1)*((k:ℝ)+2):=by nlinarith
     have hden:(k:ℝ)+1≤ ((k:ℝ)+1)^2*((k:ℝ)+2):=by nlinarith
     nlinarith
   have hq1_le:=hq_abs k 1 (Or.inl rfl)
   have hq2_le:=hq_abs k 2 (Or.inr rfl)
   have hp1_le:=(hp1 k).le
   have hp2_le:=(hp2 k).le
   have ht1 : |2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0)| ≤
       2 * |X (z2r v₀) 0| * (2+Cq)/((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),mul_div_assoc]
     exact mul_le_mul_of_nonneg_left hq0_le (by positivity)
   have ht2 : |2*X (z2r v₀) 1*X (z2r (p k)) 1| ≤ 2 * |X (z2r v₀) 1| / ((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),
       show 2 * |X (z2r v₀) 1| / ((k:ℝ)+1)=2 * |X (z2r v₀) 1| * (1/((k:ℝ)+1)) by ring]
     exact mul_le_mul_of_nonneg_left hp1_le (by positivity)
   have ht3 : |2*X (z2r v₀) 2*X (z2r (p k)) 2| ≤ 2 * |X (z2r v₀) 2| / ((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),
       show 2 * |X (z2r v₀) 2| / ((k:ℝ)+1)=2 * |X (z2r v₀) 2| * (1/((k:ℝ)+1)) by ring]
     exact mul_le_mul_of_nonneg_left hp2_le (by positivity)
   have ht4 : |2*Y (z2r w₀) 1*Y (z2r (q k)) 1| ≤
       2 * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),mul_div_assoc]
     exact mul_le_mul_of_nonneg_left hq1_le (by positivity)
   have ht5 : |2*Y (z2r w₀) 2*Y (z2r (q k)) 2| ≤
       2 * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),mul_div_assoc]
     exact mul_le_mul_of_nonneg_left hq2_le (by positivity)
   have hall : |2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0) +
       2*X (z2r v₀) 1*X (z2r (p k)) 1+2*X (z2r v₀) 2*X (z2r (p k)) 2 -
       2*Y (z2r w₀) 1*Y (z2r (q k)) 1 - 2*Y (z2r w₀) 2*Y (z2r (q k)) 2| ≤
       K1/((k:ℝ)+1):=by
     have htri:=abs_sub (2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0) +
         2*X (z2r v₀) 1*X (z2r (p k)) 1+2*X (z2r v₀) 2*X (z2r (p k)) 2 -
         2*Y (z2r w₀) 1*Y (z2r (q k)) 1) (2*Y (z2r w₀) 2*Y (z2r (q k)) 2)
     have htri2:=abs_sub (2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0) +
         2*X (z2r v₀) 1*X (z2r (p k)) 1+2*X (z2r v₀) 2*X (z2r (p k)) 2)
         (2*Y (z2r w₀) 1*Y (z2r (q k)) 1)
     have htri3:=abs_add_le (2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0) +
         2*X (z2r v₀) 1*X (z2r (p k)) 1) (2*X (z2r v₀) 2*X (z2r (p k)) 2)
     have htri4:=abs_add_le (2*X (z2r v₀) 0*(X (z2r (p k)) 0 - Y (z2r (q k)) 0))
         (2*X (z2r v₀) 1*X (z2r (p k)) 1)
     have hdiv_pos:(0:ℝ)< (k:ℝ)+1:=by positivity
     have hcomb:2 * |X (z2r v₀) 0| * (2+Cq)/((k:ℝ)+1) +
         2 * |X (z2r v₀) 1| / ((k:ℝ)+1)+2 * |X (z2r v₀) 2| / ((k:ℝ)+1) +
         2 * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1) +
         2 * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1)≤ K1/((k:ℝ)+1):=by
       rw [show K1/((k:ℝ)+1) =
         2 * |X (z2r v₀) 0| * (2+Cq)/((k:ℝ)+1) +
         2 * |X (z2r v₀) 1| / ((k:ℝ)+1)+2 * |X (z2r v₀) 2| / ((k:ℝ)+1) +
         2 * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1) +
         2 * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1)+1/((k:ℝ)+1) by simp [K1];ring]
       linarith only [show (0:ℝ)< 1/((k:ℝ)+1) by positivity]
     linarith only [ht1,ht2,ht3,ht4,ht5,htri,htri2,htri3,htri4,hcomb]
   refine hall.trans ?_
   rw [div_le_iff₀ (by positivity)]
   have hk_ge:K1 / ε ≤ (k:ℝ)+1:=by
     have h1:K1 / ε ≤ (M:ℝ):=by dsimp [M];push_cast;linarith [Nat.le_ceil (K1 / ε)]
     have h2:(M:ℝ)≤ (k:ℝ):=by exact_mod_cast hkM
     linarith
   have:=(div_le_iff₀ hε).mp hk_ge
   linarith
 have h2_eq:(m₁ - l₀)*Y (z2r w₀) 1^2+(l₂ - l₀)*Y (z2r w₀) 2^2 =
     (l₁ - l₀)*X (z2r v₀) 1^2+(l₂ - l₀)*X (z2r v₀) 2^2:=by
   apply eq_of_eps
   intro ε hε
   set K2:ℝ:=2*(l₂ - l₀)*((|Y (z2r w₀) 1| + |Y (z2r w₀) 2|)*(1+Cq) +
       (|X (z2r v₀) 1| + |X (z2r v₀) 2|))+1
   have hK2_pos:0< K2:=by
     have:0≤ (|Y (z2r w₀) 1| + |Y (z2r w₀) 2|)*(1+Cq) +
         (|X (z2r v₀) 1| + |X (z2r v₀) 2|):=by positivity
     nlinarith
   let M:ℕ:=Nat.ceil (K2 / ε)+1
   obtain ⟨k,hkM,hwk⟩:=hw0_inf M
   have hwk_add:w k=w₀+q k:=by rw [← hwk];abel
   have hdiff_id:((m₁ - l₀)*Y (z2r w₀) 1^2+(l₂ - l₀)*Y (z2r w₀) 2^2) -
       ((l₁ - l₀)*X (z2r v₀) 1^2+(l₂ - l₀)*X (z2r v₀) 2^2) =
       2*(l₁ - l₀)*X (z2r v₀) 1*X (z2r (p k)) 1 +
       2*(l₂ - l₀)*X (z2r v₀) 2*X (z2r (p k)) 2 -
       2*(m₁ - l₀)*Y (z2r w₀) 1*Y (z2r (q k)) 1 -
       2*(l₂ - l₀)*Y (z2r w₀) 2*Y (z2r (q k)) 2:=by
     have hw1':Y (z2r (w k)) 1=Y (z2r w₀) 1+Y (z2r (q k)) 1:=by
       rw [hwk_add,z2r_add,map_add,Pi.add_apply]
     have hw2':Y (z2r (w k)) 2=Y (z2r w₀) 2+Y (z2r (q k)) 2:=by
       rw [hwk_add,z2r_add,map_add,Pi.add_apply]
     have hv1':X (z2r (v₀+p k)) 1=X (z2r v₀) 1+X (z2r (p k)) 1:=by
       rw [z2r_add,map_add,Pi.add_apply]
     have hv2':X (z2r (v₀+p k)) 2=X (z2r v₀) 2+X (z2r (p k)) 2:=by
       rw [z2r_add,map_add,Pi.add_apply]
     have heq1:=hw2 k
     have heq2:=hq2 k
     rw [hw1',hw2',hv1',hv2'] at heq1
     linear_combination heq1 - heq2
   rw [hdiff_id]
   have hq1_le:=hq_abs k 1 (Or.inl rfl)
   have hq2_le:=hq_abs k 2 (Or.inr rfl)
   have hp1_le:=(hp1 k).le
   have hp2_le:=(hp2 k).le
   have ht1 : |2*(l₁ - l₀)*X (z2r v₀) 1*X (z2r (p k)) 1| ≤
       2*(l₂ - l₀) * |X (z2r v₀) 1| / ((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),abs_of_pos (by linarith)]
     have hmul:2*(l₁ - l₀) * |X (z2r v₀) 1| ≤ 2*(l₂ - l₀) * |X (z2r v₀) 1| :=
       mul_le_mul_of_nonneg_right (by linarith only [hl12]) (abs_nonneg _)
     calc 2*(l₁ - l₀) * |X (z2r v₀) 1| * |X (z2r (p k)) 1|
         ≤ 2*(l₂ - l₀) * |X (z2r v₀) 1| * (1/((k:ℝ)+1)) :=
           mul_le_mul hmul hp1_le (abs_nonneg _) (by positivity)
       _=2*(l₂ - l₀) * |X (z2r v₀) 1| / ((k:ℝ)+1):=by ring
   have ht2 : |2*(l₂ - l₀)*X (z2r v₀) 2*X (z2r (p k)) 2| ≤
       2*(l₂ - l₀) * |X (z2r v₀) 2| / ((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),abs_of_pos (by linarith)]
     calc 2*(l₂ - l₀) * |X (z2r v₀) 2| * |X (z2r (p k)) 2|
         ≤ 2*(l₂ - l₀) * |X (z2r v₀) 2| * (1/((k:ℝ)+1)) :=
           mul_le_mul_of_nonneg_left hp2_le (by positivity)
       _=2*(l₂ - l₀) * |X (z2r v₀) 2| / ((k:ℝ)+1):=by ring
   have ht3 : |2*(m₁ - l₀)*Y (z2r w₀) 1*Y (z2r (q k)) 1| ≤
       2*(l₂ - l₀) * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),abs_of_pos (by linarith)]
     have hmul:2*(m₁ - l₀) * |Y (z2r w₀) 1| ≤ 2*(l₂ - l₀) * |Y (z2r w₀) 1| :=
       mul_le_mul_of_nonneg_right (by linarith only [hm12]) (abs_nonneg _)
     calc 2*(m₁ - l₀) * |Y (z2r w₀) 1| * |Y (z2r (q k)) 1|
         ≤ 2*(l₂ - l₀) * |Y (z2r w₀) 1| * ((1+Cq)/((k:ℝ)+1)) :=
           mul_le_mul hmul hq1_le (abs_nonneg _) (by positivity)
       _=2*(l₂ - l₀) * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1):=by ring
   have ht4 : |2*(l₂ - l₀)*Y (z2r w₀) 2*Y (z2r (q k)) 2| ≤
       2*(l₂ - l₀) * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1):=by
     rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2),abs_of_pos (by linarith)]
     calc 2*(l₂ - l₀) * |Y (z2r w₀) 2| * |Y (z2r (q k)) 2|
         ≤ 2*(l₂ - l₀) * |Y (z2r w₀) 2| * ((1+Cq)/((k:ℝ)+1)) :=
           mul_le_mul_of_nonneg_left hq2_le (by positivity)
       _=2*(l₂ - l₀) * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1):=by ring
   have hall : |2*(l₁ - l₀)*X (z2r v₀) 1*X (z2r (p k)) 1 +
       2*(l₂ - l₀)*X (z2r v₀) 2*X (z2r (p k)) 2 -
       2*(m₁ - l₀)*Y (z2r w₀) 1*Y (z2r (q k)) 1 -
       2*(l₂ - l₀)*Y (z2r w₀) 2*Y (z2r (q k)) 2| ≤ K2/((k:ℝ)+1):=by
     have htri1:=abs_sub (2*(l₁ - l₀)*X (z2r v₀) 1*X (z2r (p k)) 1 +
         2*(l₂ - l₀)*X (z2r v₀) 2*X (z2r (p k)) 2 -
         2*(m₁ - l₀)*Y (z2r w₀) 1*Y (z2r (q k)) 1)
         (2*(l₂ - l₀)*Y (z2r w₀) 2*Y (z2r (q k)) 2)
     have htri2:=abs_sub (2*(l₁ - l₀)*X (z2r v₀) 1*X (z2r (p k)) 1 +
         2*(l₂ - l₀)*X (z2r v₀) 2*X (z2r (p k)) 2)
         (2*(m₁ - l₀)*Y (z2r w₀) 1*Y (z2r (q k)) 1)
     have htri3:=abs_add_le (2*(l₁ - l₀)*X (z2r v₀) 1*X (z2r (p k)) 1)
         (2*(l₂ - l₀)*X (z2r v₀) 2*X (z2r (p k)) 2)
     have hcomb:2*(l₂ - l₀) * |X (z2r v₀) 1| / ((k:ℝ)+1) +
         2*(l₂ - l₀) * |X (z2r v₀) 2| / ((k:ℝ)+1) +
         2*(l₂ - l₀) * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1) +
         2*(l₂ - l₀) * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1)≤ K2/((k:ℝ)+1):=by
       rw [show K2/((k:ℝ)+1) =
         2*(l₂ - l₀) * |X (z2r v₀) 1| / ((k:ℝ)+1) +
         2*(l₂ - l₀) * |X (z2r v₀) 2| / ((k:ℝ)+1) +
         2*(l₂ - l₀) * |Y (z2r w₀) 1| * (1+Cq)/((k:ℝ)+1) +
         2*(l₂ - l₀) * |Y (z2r w₀) 2| * (1+Cq)/((k:ℝ)+1)+1/((k:ℝ)+1) by
           simp [K2];ring]
       linarith only [show (0:ℝ)< 1/((k:ℝ)+1) by positivity]
     linarith only [ht1,ht2,ht3,ht4,htri1,htri2,htri3,hcomb]
   refine hall.trans ?_
   rw [div_le_iff₀ (by positivity)]
   have hk_ge:K2 / ε ≤ (k:ℝ)+1:=by
     have h1:K2 / ε ≤ (M:ℝ):=by dsimp [M];push_cast;linarith [Nat.le_ceil (K2 / ε)]
     have h2:(M:ℝ)≤ (k:ℝ):=by exact_mod_cast hkM
     linarith
   have:=(div_le_iff₀ hε).mp hk_ge
   linarith
 exact ⟨w₀,hY0_eq,h12_eq,h2_eq⟩
theorem pencil_distinct_eigenvalues_abs_eq
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ))
   {l₀ l₁ l₂ m₁:ℝ} (hl01:l₀< l₁) (hl12:l₁< l₂) (hm01:l₀< m₁) (hm12:m₁< l₂)
   (hAB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     (Y (z2r w) 0^2+Y (z2r w) 1^2+Y (z2r w) 2^2 =
       X (z2r v) 0^2+X (z2r v) 1^2+X (z2r v) 2^2) ∧
     (l₀*Y (z2r w) 0^2+m₁*Y (z2r w) 1^2+l₂*Y (z2r w) 2^2 =
       l₀*X (z2r v) 0^2+l₁*X (z2r v) 1^2+l₂*X (z2r v) 2^2))
   (hBA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     (X (z2r v) 0^2+X (z2r v) 1^2+X (z2r v) 2^2 =
       Y (z2r w) 0^2+Y (z2r w) 1^2+Y (z2r w) 2^2) ∧
     (l₀*X (z2r v) 0^2+l₁*X (z2r v) 1^2+l₂*X (z2r v) 2^2 =
       l₀*Y (z2r w) 0^2+m₁*Y (z2r w) 1^2+l₂*Y (z2r w) 2^2)) :
   m₁=l₁ ∧
   (∀ v:Fin 3→ ℤ,∃ w:Fin 3→ ℤ,∀ i:Fin 3,|Y (z2r w) i| = |X (z2r v) i|) ∧
   (∀ w:Fin 3→ ℤ,∃ v:Fin 3→ ℤ,∀ i:Fin 3,|X (z2r v) i| = |Y (z2r w) i|):=by
 have hle_dir : ∀(X' Y':(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l1 m1:ℝ),
     l₀< l1→ l1< l₂→ l₀< m1→ m1< l₂ →
     (∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
       (Y' (z2r w) 0^2+Y' (z2r w) 1^2+Y' (z2r w) 2^2 =
         X' (z2r v) 0^2+X' (z2r v) 1^2+X' (z2r v) 2^2) ∧
       (l₀*Y' (z2r w) 0^2+m1*Y' (z2r w) 1^2+l₂*Y' (z2r w) 2^2 =
         l₀*X' (z2r v) 0^2+l1*X' (z2r v) 1^2+l₂*X' (z2r v) 2^2)) →
     m1≤ l1:=by
   intro X' Y' l1 m1 hl01 hl12 hm01 hm12 hmap
   by_contra hgt
   have hml:0< m1 - l1:=by linarith
   let swap01:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ) :=
     LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0:Fin 3) 1)
   let Xswap:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ):=X'.trans swap01
   set ε : ℝ:=min 1 ((m1 - l1)/(2*(l₂ - m1)))
   have hε : 0< ε:=lt_min one_pos (div_pos hml (by linarith))
   obtain ⟨v₀,_,hv1,_,hv2⟩:=exists_axis_approx Xswap 1 one_pos ε hε
   have hv1':1< X' (z2r v₀) 1:=by
     change 1< X' (z2r v₀) ((Equiv.swap (0:Fin 3) 1).symm 0) at hv1
     simpa using hv1
   have hv2' : |X' (z2r v₀) 2| < ε:=by
     change |X' (z2r v₀) ((Equiv.swap (0:Fin 3) 1).symm 2)| < ε at hv2
     have hsw:(Equiv.swap (0:Fin 3) 1).symm 2=2:=by decide
     rwa [hsw] at hv2
   obtain ⟨w₀,_,h12,h2⟩:=pencil_matched_vector X' Y' hl01 hl12 hm01 hm12 hmap v₀
   have hineq:(m1 - l₀)*(X' (z2r v₀) 1^2+X' (z2r v₀) 2^2) ≤
       (l1 - l₀)*X' (z2r v₀) 1^2+(l₂ - l₀)*X' (z2r v₀) 2^2:=by
     rw [← h12,← h2]
     nlinarith [sq_nonneg (Y' (z2r w₀) 2)]
   have hv2_sq:X' (z2r v₀) 2^2≤ ε^2:=by
     rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hv2'.le 2
   have hε_le1 : ε ≤ 1:=min_le_left _ _
   have hε_le2 : ε ≤ (m1 - l1)/(2*(l₂ - m1)):=min_le_right _ _
   have hε_sq_le : ε^2≤ ε:=by nlinarith
   have hprod:(l₂ - m1)*X' (z2r v₀) 2^2≤ (m1 - l1)/2:=by
     have h1:(l₂ - m1) * ε ≤ (m1 - l1)/2:=by
       have:=(le_div_iff₀ (by linarith:0< 2*(l₂ - m1))).mp hε_le2
       linarith
     nlinarith
   have hv1_sq:1< X' (z2r v₀) 1^2:=by nlinarith
   nlinarith
 have hm_le:m₁≤ l₁:=hle_dir X Y l₁ m₁ hl01 hl12 hm01 hm12 hAB
 have hl_le:l₁≤ m₁:=hle_dir Y X m₁ l₁ hm01 hm12 hl01 hl12 hBA
 have hm_eq:m₁=l₁:=le_antisymm hm_le hl_le
 have abs_of_sq_eq : ∀ a b:ℝ,a^2=b^2→ |a| = |b|:=fun a b h =>
   abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h)
 refine ⟨hm_eq,?_,?_⟩
 · intro v₀
   obtain ⟨w₀,h0,h12,h2⟩:=pencil_matched_vector X Y hl01 hl12 hm01 hm12 hAB v₀
   rw [hm_eq] at h2
   have h2sq:Y (z2r w₀) 2^2=X (z2r v₀) 2^2:=by
     have:(l₂ - l₁)*Y (z2r w₀) 2^2=(l₂ - l₁)*X (z2r v₀) 2^2:=by
       linear_combination h2 - (l₁ - l₀)*h12
     exact mul_left_cancel₀ (by linarith:l₂ - l₁≠0) this
   have h1sq:Y (z2r w₀) 1^2=X (z2r v₀) 1^2:=by linarith
   refine ⟨w₀,fun i=>?_⟩
   fin_cases i
   · simp [h0]
   · exact abs_of_sq_eq _ _ h1sq
   · exact abs_of_sq_eq _ _ h2sq
 · intro w₀
   obtain ⟨v₀,h0,h12,h2⟩:=pencil_matched_vector Y X hm01 hm12 hl01 hl12 hBA w₀
   rw [hm_eq] at h2
   have h2sq:X (z2r v₀) 2^2=Y (z2r w₀) 2^2:=by
     have:(l₂ - l₁)*X (z2r v₀) 2^2=(l₂ - l₁)*Y (z2r w₀) 2^2:=by
       linear_combination h2 - (l₁ - l₀)*h12
     exact mul_left_cancel₀ (by linarith:l₂ - l₁≠0) this
   have h1sq:X (z2r v₀) 1^2=Y (z2r w₀) 1^2:=by linarith
   refine ⟨v₀,fun i=>?_⟩
   fin_cases i
   · simp [h0]
   · exact abs_of_sq_eq _ _ h1sq
   · exact abs_of_sq_eq _ _ h2sq
end IrrationalLattices.Pencil

namespace IrrationalLattices.Spectral
open scoped Matrix
def qform (A:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ):ℝ :=
 ∑ i:Fin 3,∑ j:Fin 3,A i j*x i*x j
def IsPD (A:Matrix (Fin 3) (Fin 3) ℝ):Prop :=
 A.IsSymm ∧ ∀ x:Fin 3→ ℝ,x≠0→ 0< qform A x
lemma qform_eq_dotProduct_mulVec (A:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ) :
   qform A x=dotProduct x (A.mulVec x):=by
 simp only [qform,dotProduct,Matrix.mulVec,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
lemma qform_mulVec_transpose (A P:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ) :
   qform (Pᵀ * A*P) x=qform A (P.mulVec x):=by
 rw [qform_eq_dotProduct_mulVec,qform_eq_dotProduct_mulVec,
   ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
   Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
lemma symm_orth_diag (S:Matrix (Fin 3) (Fin 3) ℝ) (hS:S.IsSymm) :
   ∃(Q:Matrix (Fin 3) (Fin 3) ℝ) (l:Fin 3→ ℝ),
     Qᵀ * Q=1∧Q*Qᵀ = 1∧l 0≤ l 1∧l 1≤ l 2 ∧
     Q*S*Qᵀ = Matrix.diagonal l ∧
     ∀ x:Fin 3→ ℝ,qform S x = ∑ i:Fin 3,l i*(Q.mulVec x i)^2:=by
 have hH:S.IsHermitian:=hS
 let ev:Fin 3→ ℝ:=hH.eigenvalues
 let eb:=hH.eigenvectorBasis
 let σ : Equiv.Perm (Fin 3):=Tuple.sort ev
 let l:Fin 3→ ℝ:=ev ∘ σ
 have hl_mono:Monotone l:=Tuple.monotone_sort ev
 have hl01:l 0≤ l 1:=hl_mono (by decide)
 have hl12:l 1≤ l 2:=hl_mono (by decide)
 let U:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of (fun i j=>(eb (σ j)).ofLp i)
 have hUtU:Uᵀ * U=1:=by
   ext i j
   simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,U]
   have horth:=orthonormal_iff_ite.mp eb.orthonormal (σ i) (σ j)
   rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
   simp only [star_trivial,dotProduct] at horth
   have hcomm : ∑ k:Fin 3,(eb (σ i)).ofLp k*(eb (σ j)).ofLp k =
       ∑ k:Fin 3,(eb (σ j)).ofLp k*(eb (σ i)).ofLp k :=
     Finset.sum_congr rfl fun k _=>mul_comm _ _
   rw [hcomm,horth,Matrix.one_apply]
   simp [σ.injective.eq_iff]
 have hUUt:U*Uᵀ = 1:=mul_eq_one_comm.mp hUtU
 have hSU:S*U=U*Matrix.diagonal l:=by
   ext i j
   simp only [Matrix.mul_apply,Matrix.diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
     Finset.mem_univ,↓reduceIte,Matrix.of_apply,U,l,Function.comp_apply]
   have heig:=hH.mulVec_eigenvectorBasis (σ j)
   have hi:=congrFun heig i
   simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at hi
   rw [hi,mul_comm]
 have hdiag:Uᵀ * S*U=Matrix.diagonal l:=by
   rw [Matrix.mul_assoc,hSU,← Matrix.mul_assoc,hUtU,Matrix.one_mul]
 refine ⟨Uᵀ,l,by simpa using hUUt,by simpa using hUtU,hl01,hl12,
   by simpa using hdiag,fun x=>?_⟩
 have hS_eq:S=(Uᵀ)ᵀ * Matrix.diagonal l*Uᵀ:=by
   calc S=1*S*1:=by simp
     _=(U*Uᵀ)*S*(U*Uᵀ):=by rw [hUUt]
     _=U*(Uᵀ * S*U)*Uᵀ:=by simp only [Matrix.mul_assoc]
     _=(Uᵀ)ᵀ * Matrix.diagonal l*Uᵀ:=by rw [hdiag,Matrix.transpose_transpose]
 conv_lhs=>rw [hS_eq]
 rw [qform_mulVec_transpose]
 simp only [qform,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
   ↓reduceIte]
 refine Finset.sum_congr rfl fun i _=>by ring
lemma congruence_to_identity (A₁:Matrix (Fin 3) (Fin 3) ℝ) (hA₁:IsPD A₁) :
   ∃(T Tinv:Matrix (Fin 3) (Fin 3) ℝ),
     T*Tinv=1∧Tinv*T=1∧Tᵀ * A₁*T=1 ∧
     ∀ x:Fin 3→ ℝ,qform A₁ x = ∑ i:Fin 3,(Tinv.mulVec x i)^2:=by
 obtain ⟨Q₁,d,hQ1tQ1,hQ1Q1t,_,_,hdiag1,hqA1⟩:=symm_orth_diag A₁ hA₁.1
 have hd_pos : ∀ i:Fin 3,0< d i:=by
   intro i
   let e:Fin 3→ ℝ:=Q₁ᵀ.mulVec (Pi.single i 1)
   have hQ1e:Q₁.mulVec e=Pi.single i 1:=by
     simp only [e,Matrix.mulVec_mulVec,hQ1Q1t,Matrix.one_mulVec]
   have he_ne:e≠0:=by
     intro h0
     have:Q₁.mulVec e=0:=by rw [h0];simp
     rw [hQ1e] at this
     have:=congrFun this i;simp at this
   have hpos:=hA₁.2 e he_ne
   rw [hqA1 e,hQ1e] at hpos
   simpa [Pi.single_apply] using hpos
 let Dinv:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.diagonal (fun i=>(Real.sqrt (d i))⁻¹)
 let Dpos:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.diagonal (fun i=>Real.sqrt (d i))
 have hDD:Dpos*Dinv=1:=by
   ext i j
   simp only [Dpos,Dinv,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply]
   split_ifs with h
   · subst h;exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
   · rfl
 have hDD':Dinv*Dpos=1:=mul_eq_one_comm.mp hDD
 let T:Matrix (Fin 3) (Fin 3) ℝ:=Q₁ᵀ * Dinv
 let Tinv:Matrix (Fin 3) (Fin 3) ℝ:=Dpos*Q₁
 have hTTinv:T*Tinv=1:=by
   calc Q₁ᵀ * Dinv*(Dpos*Q₁)=Q₁ᵀ * (Dinv*Dpos)*Q₁:=by simp only [Matrix.mul_assoc]
     _=Q₁ᵀ * Q₁:=by rw [hDD',Matrix.mul_one]
     _=1:=hQ1tQ1
 have hTinvT:Tinv*T=1:=mul_eq_one_comm.mp hTTinv
 have hTAT:Tᵀ * A₁*T=1:=by
   have hDinv_t:Dinvᵀ = Dinv:=Matrix.diagonal_transpose _
   calc (Q₁ᵀ * Dinv)ᵀ * A₁*(Q₁ᵀ * Dinv)
       = Dinv*(Q₁*A₁*Q₁ᵀ)*Dinv:=by
           simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hDinv_t,Matrix.mul_assoc]
     _=Dinv*Matrix.diagonal d*Dinv:=by rw [hdiag1]
     _=1:=by
           ext i j
           simp only [Dinv,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply]
           split_ifs with h
           · subst h
             have hsq:Real.sqrt (d i)*Real.sqrt (d i)=d i:=Real.mul_self_sqrt (hd_pos i).le
             have hne:Real.sqrt (d i)≠0:=(Real.sqrt_pos.mpr (hd_pos i)).ne'
             field_simp [hne];linarith
           · rfl
 refine ⟨T,Tinv,hTTinv,hTinvT,hTAT,fun x=>?_⟩
 rw [hqA1 x]
 refine Finset.sum_congr rfl fun i _=>?_
 have hyi:Tinv.mulVec x i=Real.sqrt (d i)*Q₁.mulVec x i:=by
   simp only [Tinv,← Matrix.mulVec_mulVec,Dpos,Matrix.mulVec_diagonal]
 rw [hyi,mul_pow,Real.sq_sqrt (hd_pos i).le]
theorem simultaneous_diag (A₁ A₂:Matrix (Fin 3) (Fin 3) ℝ) (hA₁:IsPD A₁) (hA₂:A₂.IsSymm) :
   ∃(X:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l:Fin 3→ ℝ),
     l 0≤ l 1∧l 1≤ l 2 ∧
     (∀ x:Fin 3→ ℝ,qform A₁ x=(X x 0)^2+(X x 1)^2+(X x 2)^2) ∧
     (∀ x:Fin 3→ ℝ,qform A₂ x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2):=by
 obtain ⟨T,Tinv,hTTinv,hTinvT,hTAT,hq1⟩:=congruence_to_identity A₁ hA₁
 let S:Matrix (Fin 3) (Fin 3) ℝ:=Tᵀ * A₂*T
 have hS_symm:S.IsSymm:=by
   simp only [S,Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_transpose,hA₂.eq,Matrix.mul_assoc]
 obtain ⟨Q₂,l,hQ2tQ2,hQ2Q2t,hl01,hl12,_,hqS⟩:=symm_orth_diag S hS_symm
 let P:Matrix (Fin 3) (Fin 3) ℝ:=Q₂*Tinv
 let Pinv:Matrix (Fin 3) (Fin 3) ℝ:=T*Q₂ᵀ
 have hPPinv:P*Pinv=1:=by
   calc Q₂*Tinv*(T*Q₂ᵀ)=Q₂*(Tinv*T)*Q₂ᵀ:=by simp only [Matrix.mul_assoc]
     _=Q₂*Q₂ᵀ:=by rw [hTinvT,Matrix.mul_one]
     _=1:=hQ2Q2t
 have hPinvP:Pinv*P=1:=mul_eq_one_comm.mp hPPinv
 let X:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ) :=
   { toFun:=P.mulVec
     map_add':=Matrix.mulVec_add P
     map_smul':=fun r x=>by simp [Matrix.mulVec_smul]
     invFun:=Pinv.mulVec
     left_inv:=fun x=>by simp [Matrix.mulVec_mulVec,hPinvP]
     right_inv:=fun x=>by simp [Matrix.mulVec_mulVec,hPPinv] }
 refine ⟨X,l,hl01,hl12,?_,?_⟩
 · intro x
   rw [hq1 x]
   let y:Fin 3→ ℝ:=Tinv.mulVec x
   have hXy:X x=Q₂.mulVec y:=by
     simp only [X,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,P,y,Matrix.mulVec_mulVec]
   have h1:dotProduct (Q₂.mulVec y) (Q₂.mulVec y)=dotProduct y y:=by
     rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQ2tQ2,Matrix.vecMul_one]
   have hsum : ∑ i:Fin 3,(y i)^2 = ∑ i:Fin 3,(X x i)^2:=by
     rw [hXy];simpa only [dotProduct,sq] using h1.symm
   rw [hsum,Fin.sum_univ_three]
 · intro x
   let y:Fin 3→ ℝ:=Tinv.mulVec x
   have hxTy:x=T.mulVec y:=by
     simp only [y,Matrix.mulVec_mulVec,hTTinv,Matrix.one_mulVec]
   have hA2x:qform A₂ x=qform S y:=by
     conv_lhs=>rw [hxTy]
     rw [← qform_mulVec_transpose]
   rw [hA2x,hqS y]
   have hXy:X x=Q₂.mulVec y:=by
     simp only [X,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,P,y,Matrix.mulVec_mulVec]
   rw [← hXy,Fin.sum_univ_three]
lemma spectrahedral_extremes_eq
   (A₁ A₂ B₁ B₂:Matrix (Fin 3) (Fin 3) ℝ)
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ)
   (hl01:l 0≤ l 1) (hl12:l 1≤ l 2) (hm01:m 0≤ m 1) (hm12:m 1≤ m 2)
   (hA1 : ∀ x,qform A₁ x=(X x 0)^2+(X x 1)^2+(X x 2)^2)
   (hA2 : ∀ x,qform A₂ x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2)
   (hB1 : ∀ x,qform B₁ x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2)
   (hB2 : ∀ x,qform B₂ x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2)
   (hspec : ∀ c₁ c₂:ℝ,
     (∀ x,0≤ c₁*qform A₁ x+c₂*qform A₂ x) ↔
     (∀ x,0≤ c₁*qform B₁ x+c₂*qform B₂ x)) :
   m 0=l 0∧m 2=l 2:=by
 have hmin_iff : ∀(Z:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (e:Fin 3→ ℝ) (M₁ M₂:Matrix (Fin 3) (Fin 3) ℝ),
     e 0≤ e 1→ e 1≤ e 2 →
     (∀ x,qform M₁ x=(Z x 0)^2+(Z x 1)^2+(Z x 2)^2) →
     (∀ x,qform M₂ x=e 0*(Z x 0)^2+e 1*(Z x 1)^2+e 2*(Z x 2)^2) →
     ∀ t:ℝ,(∀ x,0≤ (-t)*qform M₁ x+1*qform M₂ x)↔t≤ e 0:=by
   intro Z e M₁ M₂ he01 he12 h1 h2 t
   constructor
   · intro hall
     have h0:=hall (Z.symm (Pi.single 0 1))
     rw [h1,h2] at h0
     simp only [LinearEquiv.apply_symm_apply,Pi.single_apply,Fin.reduceEq,↓reduceIte] at h0
     norm_num at h0;linarith
   · intro hle x
     rw [h1,h2]
     nlinarith [sq_nonneg (Z x 0),sq_nonneg (Z x 1),sq_nonneg (Z x 2)]
 have hmax_iff : ∀(Z:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (e:Fin 3→ ℝ) (M₁ M₂:Matrix (Fin 3) (Fin 3) ℝ),
     e 0≤ e 1→ e 1≤ e 2 →
     (∀ x,qform M₁ x=(Z x 0)^2+(Z x 1)^2+(Z x 2)^2) →
     (∀ x,qform M₂ x=e 0*(Z x 0)^2+e 1*(Z x 1)^2+e 2*(Z x 2)^2) →
     ∀ t:ℝ,(∀ x,0≤ t*qform M₁ x+(-1)*qform M₂ x)↔e 2≤ t:=by
   intro Z e M₁ M₂ he01 he12 h1 h2 t
   constructor
   · intro hall
     have h0:=hall (Z.symm (Pi.single 2 1))
     rw [h1,h2] at h0
     simp only [LinearEquiv.apply_symm_apply,Pi.single_apply,Fin.reduceEq,↓reduceIte] at h0
     norm_num at h0;linarith
   · intro hle x
     rw [h1,h2]
     nlinarith [sq_nonneg (Z x 0),sq_nonneg (Z x 1),sq_nonneg (Z x 2)]
 constructor
 · have hiff : ∀ t:ℝ,t≤ l 0↔t≤ m 0:=fun t=>by
     rw [← hmin_iff X l A₁ A₂ hl01 hl12 hA1 hA2 t,hspec (-t) 1,
       hmin_iff Y m B₁ B₂ hm01 hm12 hB1 hB2 t]
   exact le_antisymm ((hiff (m 0)).mpr le_rfl) ((hiff (l 0)).mp le_rfl)
 · have hiff : ∀ t:ℝ,l 2≤ t↔m 2≤ t:=fun t=>by
     rw [← hmax_iff X l A₁ A₂ hl01 hl12 hA1 hA2 t,hspec t (-1),
       hmax_iff Y m B₁ B₂ hm01 hm12 hB1 hB2 t]
   exact le_antisymm ((hiff (l 2)).mp le_rfl) ((hiff (m 2)).mpr le_rfl)
noncomputable def symmDisc3 (S:Matrix (Fin 3) (Fin 3) ℝ):ℝ :=
 let p1:=S.trace
 let p2:=(p1^2 - (S*S).trace)/2
 let p3:=S.det
 p1^2*p2^2 - 4*p2^3 - 4*p1^3*p3 - 27*p3^2+18*p1*p2*p3
lemma symmDisc3_eq_eig_prod (S:Matrix (Fin 3) (Fin 3) ℝ) (Q:Matrix (Fin 3) (Fin 3) ℝ)
   (l:Fin 3→ ℝ) (hQtQ:Qᵀ * Q=1) (hQQt:Q*Qᵀ = 1) (hdiag:Q*S*Qᵀ = Matrix.diagonal l) :
   symmDisc3 S=((l 1 - l 0)*(l 2 - l 1)*(l 2 - l 0))^2:=by
 have hS_eq:S=Qᵀ * Matrix.diagonal l*Q:=by
   calc S=1*S*1:=by simp
     _=(Qᵀ * Q)*S*(Qᵀ * Q):=by rw [hQtQ]
     _=Qᵀ * (Q*S*Qᵀ)*Q:=by simp only [Matrix.mul_assoc]
     _=Qᵀ * Matrix.diagonal l*Q:=by rw [hdiag]
 have htr1:S.trace=l 0+l 1+l 2:=by
   rw [hS_eq,Matrix.trace_mul_cycle,hQQt,Matrix.one_mul]
   simp [Matrix.trace,Fin.sum_univ_three]
 have hS2:S*S=Qᵀ * Matrix.diagonal (fun i=>l i^2)*Q:=by
   rw [hS_eq]
   calc Qᵀ * Matrix.diagonal l*Q*(Qᵀ * Matrix.diagonal l*Q)
       = Qᵀ * Matrix.diagonal l*(Q*Qᵀ)*Matrix.diagonal l*Q:=by simp only [Matrix.mul_assoc]
     _=Qᵀ * (Matrix.diagonal l*Matrix.diagonal l)*Q:=by
           rw [hQQt,Matrix.mul_one];simp only [Matrix.mul_assoc]
     _=Qᵀ * Matrix.diagonal (fun i=>l i^2)*Q:=by
           congr 2;ext i j
           simp only [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,sq]
 have htr2:(S*S).trace=l 0^2+l 1^2+l 2^2:=by
   rw [hS2,Matrix.trace_mul_cycle,hQQt,Matrix.one_mul]
   simp [Matrix.trace,Fin.sum_univ_three]
 have hdet:S.det=l 0*l 1*l 2:=by
   rw [hS_eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
   have hdetQ:Qᵀ.det*Q.det=1:=by
     rw [← Matrix.det_mul,hQtQ,Matrix.det_one]
   have:Qᵀ.det*(∏ i:Fin 3,l i)*Q.det=(Qᵀ.det*Q.det)*(∏ i:Fin 3,l i):=by ring
   rw [this,hdetQ,one_mul,Fin.prod_univ_three]
 simp only [symmDisc3,htr1,htr2,hdet]
 ring
lemma repeated_cubic_roots_rat {a b c:ℚ} {r s:ℝ} (hrs:r≠s)
   (h1:2*r+s=(a:ℝ))
   (h2:r^2+2*r*s=(b:ℝ))
   (h3:r^2*s=(c:ℝ)) :
   ∃ r_q s_q:ℚ,r=(r_q:ℝ)∧s=(s_q:ℝ):=by
 have hden:((a:ℝ)^2 - 3*(b:ℝ))=(r - s)^2:=by
   rw [← h1,← h2];ring
 have hden_ne:(a^2 - 3*b:ℚ)≠0:=by
   intro h0
   have h0R:(a:ℝ)^2 - 3*(b:ℝ)=0:=by exact_mod_cast h0
   rw [hden] at h0R
   exact hrs (sub_eq_zero.mp (sq_eq_zero_iff.mp h0R))
 let r_q:ℚ:=(a*b - 9*c)/(2*(a^2 - 3*b))
 let s_q:ℚ:=a - 2*r_q
 refine ⟨r_q,s_q,?_,?_⟩
 · have hnum:2*((a:ℝ)^2 - 3*(b:ℝ))*r=(a:ℝ)*(b:ℝ) - 9*(c:ℝ):=by
     rw [← h1,← h2,← h3];ring
   have hdenR:(2*((a:ℝ)^2 - 3*(b:ℝ)))≠0:=by
     rw [hden];exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hrs))
   simp only [r_q,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
   rw [eq_div_iff hdenR]
   linarith
 · have hr_eq:r=(r_q:ℝ):=by
     have hnum:2*((a:ℝ)^2 - 3*(b:ℝ))*r=(a:ℝ)*(b:ℝ) - 9*(c:ℝ):=by
       rw [← h1,← h2,← h3];ring
     have hdenR:(2*((a:ℝ)^2 - 3*(b:ℝ)))≠0:=by
       rw [hden];exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hrs))
     simp only [r_q,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
     rw [eq_div_iff hdenR]
     linarith
   simp only [s_q,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
   linarith
lemma symmDisc3_rank1_combo_pos (u v:Fin 3→ ℝ)
   (hu:dotProduct u u=1) (hv:dotProduct v v=1)
   (huv:(dotProduct u v)^2< 1) :
   0< symmDisc3 (Matrix.vecMulVec u u+(2:ℝ)•Matrix.vecMulVec v v):=by
 let S:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.vecMulVec u u+(2:ℝ)•Matrix.vecMulVec v v
 let c:ℝ:=dotProduct u v
 have htr1:S.trace=3:=by
   simp only [S,Matrix.trace,Matrix.diag_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
     Matrix.vecMulVec_apply,Finset.sum_add_distrib,← Finset.mul_sum]
   change dotProduct u u+2*dotProduct v v=3
   rw [hu,hv];ring
 have htr2:(S*S).trace=5+4*c^2:=by
   have hmul : ∀ a b:Fin 3→ ℝ,
       (Matrix.vecMulVec a a*Matrix.vecMulVec b b).trace=(dotProduct a b)^2:=by
     intro a b
     simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,
       dotProduct,sq]
     calc ∑ i,∑ k,a i*a k*(b k*b i)
         = ∑ i,∑ k,(a i*b i)*(a k*b k) :=
             Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun k _=>by ring
       _=(∑ i,a i*b i)*(∑ k,a k*b k):=by
             rw [Finset.sum_mul]
             refine Finset.sum_congr rfl fun i _=>(Finset.mul_sum _ _ _).symm
   have hS2:S*S =
       Matrix.vecMulVec u u*Matrix.vecMulVec u u +
       (2:ℝ)•(Matrix.vecMulVec u u*Matrix.vecMulVec v v) +
       (2:ℝ)•(Matrix.vecMulVec v v*Matrix.vecMulVec u u) +
       (4:ℝ)•(Matrix.vecMulVec v v*Matrix.vecMulVec v v):=by
     ext i j
     simp only [S,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
       Fin.sum_univ_three]
     ring
   rw [hS2,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
     Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
     hmul u u,hmul u v,hmul v u,hmul v v,hu,hv,dotProduct_comm v u]
   dsimp [c];ring
 have hdet:S.det=0:=by
   simp only [S,Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
     Matrix.vecMulVec_apply]
   ring
 dsimp only [symmDisc3]
 change S.trace^2*((S.trace^2 - (S*S).trace)/2)^2 -
     4*((S.trace^2 - (S*S).trace)/2)^3 - 4*S.trace^3*S.det -
     27*S.det^2+18*S.trace*((S.trace^2 - (S*S).trace)/2)*S.det>0
 rw [htr1,htr2,hdet]
 have hval:3^2*((3^2 - (5+4*c^2))/2)^2 -
     4*((3^2 - (5+4*c^2))/2)^3 - 4*3^3*0 - 27*0^2 +
     18*3*((3^2 - (5+4*c^2))/2)*0 =
     4*(1 - c^2)^2*(1+8*c^2):=by ring
 rw [hval]
 have h1:0< (1 - c^2)^2:=sq_pos_of_pos (by linarith)
 have h2:0< 1+8*c^2:=by positivity
 positivity
theorem exists_distinct_eigs_of_dim_three
   (M₁ M₂:Matrix (Fin 3) (Fin 3) ℝ) (hM₁:M₁.IsSymm) (hM₂:M₂.IsSymm)
   (hli : ∀ a b c:ℝ,a•(1:Matrix (Fin 3) (Fin 3) ℝ)+b•M₁+c•M₂=0 →
     a=0∧b=0∧c=0) :
   ∃ a b c:ℝ,symmDisc3 (a•(1:Matrix (Fin 3) (Fin 3) ℝ)+b•M₁+c•M₂)≠0:=by
 by_contra hall
 push Not at hall
 have to_rank1 : ∀ S:Matrix (Fin 3) (Fin 3) ℝ,S.IsSymm→ symmDisc3 S=0 →
     (∀ t:ℝ,S≠t•(1:Matrix (Fin 3) (Fin 3) ℝ)) →
     ∃(u:Fin 3→ ℝ) (α β : ℝ),dotProduct u u=1 ∧ β ≠ 0 ∧
       α•(1:Matrix (Fin 3) (Fin 3) ℝ) + β•S=Matrix.vecMulVec u u:=by
   intro S hSs hSd hns
   obtain ⟨Q,l,hQtQ,hQQt,hl01,hl12,hdiag,_⟩:=symm_orth_diag S hSs
   rw [symmDisc3_eq_eig_prod S Q l hQtQ hQQt hdiag] at hSd
   have hprod0:(l 1 - l 0)*(l 2 - l 1)*(l 2 - l 0)=0:=sq_eq_zero_iff.mp hSd
   have hne02:l 0≠l 2:=by
     intro h02
     have h01:l 1=l 0:=le_antisymm (h02 ▸ hl12) hl01
     apply hns (l 0)
     calc S=Qᵀ * Matrix.diagonal l*Q:=by
             calc S=1*S*1:=by simp
               _=(Qᵀ * Q)*S*(Qᵀ * Q):=by rw [hQtQ]
               _=Qᵀ * (Q*S*Qᵀ)*Q:=by simp only [Matrix.mul_assoc]
               _=Qᵀ * Matrix.diagonal l*Q:=by rw [hdiag]
       _=Qᵀ * (l 0•(1:Matrix (Fin 3) (Fin 3) ℝ))*Q:=by
             congr 2;ext i j;fin_cases i<;>fin_cases j<;>simp [h01,h02]
       _=l 0•(1:Matrix (Fin 3) (Fin 3) ℝ):=by
             rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hQtQ]
   have hidx : ∃ k:Fin 3,∃ ls ld:ℝ,ls≠ld ∧
       (∀ i:Fin 3,l i=if i=k then ls else ld):=by
     rcases mul_eq_zero.mp hprod0 with h01_12 | h02
     · rcases mul_eq_zero.mp h01_12 with h01 | h12
       · refine ⟨2,l 2,l 0,hne02.symm,fun i=>?_⟩
         fin_cases i<;>simp [sub_eq_zero.mp h01]
       · refine ⟨0,l 0,l 2,hne02,fun i=>?_⟩
         fin_cases i<;>simp [sub_eq_zero.mp h12]
     · exact (hne02 (sub_eq_zero.mp h02).symm).elim
   obtain ⟨k,ls,ld,hne,hl_eq⟩:=hidx
   let u:Fin 3→ ℝ:=fun i=>Q k i
   have hu:dotProduct u u=1:=by
     have:=congrFun (congrFun hQQt k) k
     simpa [u,dotProduct,Matrix.mul_apply,Matrix.transpose_apply] using this
   let β : ℝ:=(ls - ld)⁻¹
   let α : ℝ:=-ld * β
   have hβ_ne : β ≠ 0:=inv_ne_zero (sub_ne_zero.mpr hne)
   refine ⟨u,α,β,hu,hβ_ne,?_⟩
   have hS_eq:S=Qᵀ * Matrix.diagonal l*Q:=by
     calc S=1*S*1:=by simp
       _=(Qᵀ * Q)*S*(Qᵀ * Q):=by rw [hQtQ]
       _=Qᵀ * (Q*S*Qᵀ)*Q:=by simp only [Matrix.mul_assoc]
       _=Qᵀ * Matrix.diagonal l*Q:=by rw [hdiag]
   have hcombo_diag : α•(1:Matrix (Fin 3) (Fin 3) ℝ) + β•Matrix.diagonal l =
       Matrix.diagonal (fun i=>if i=k then (1:ℝ) else 0):=by
     ext i j
     simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
       Matrix.diagonal_apply]
     split_ifs with hij hik
     · subst hij;rw [hl_eq i,if_pos hik]
       simp only [α,β];field_simp [sub_ne_zero.mpr hne];ring
     · subst hij;rw [hl_eq i,if_neg hik]
       simp only [α,β];ring
     · simp
   calc α•(1:Matrix (Fin 3) (Fin 3) ℝ) + β•S
       = Qᵀ * (α•(1:Matrix (Fin 3) (Fin 3) ℝ) + β•Matrix.diagonal l)*Q:=by
           rw [hS_eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
             Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hQtQ]
     _=Qᵀ * Matrix.diagonal (fun i=>if i=k then (1:ℝ) else 0)*Q:=by rw [hcombo_diag]
     _=Matrix.vecMulVec u u:=by
           ext i j
           simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
             Matrix.vecMulVec_apply,u]
           simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
             ite_mul,zero_mul]
 have hM1_ns : ∀ t:ℝ,M₁≠t•(1:Matrix (Fin 3) (Fin 3) ℝ):=fun t h=>by
   have:=hli (-t) 1 0 (by rw [h];simp [neg_smul])
   norm_num at this
 have hM2_ns : ∀ t:ℝ,M₂≠t•(1:Matrix (Fin 3) (Fin 3) ℝ):=fun t h=>by
   have:=hli (-t) 0 1 (by rw [h];simp [neg_smul])
   norm_num at this
 obtain ⟨u,α₁,β₁,hu,hβ1,hP1⟩:=to_rank1 M₁ hM₁ (by simpa using hall 0 1 0) hM1_ns
 obtain ⟨v,α₂,β₂,hv,hβ2,hP2⟩:=to_rank1 M₂ hM₂ (by simpa using hall 0 0 1) hM2_ns
 have huv_lt:(dotProduct u v)^2< 1:=by
   have hcs:(dotProduct u v)^2≤ 1:=by
     have h0:0≤ dotProduct (u - (dotProduct u v)•v) (u - (dotProduct u v)•v):=by
       simp only [dotProduct];exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
     have hexp:dotProduct (u - (dotProduct u v)•v) (u - (dotProduct u v)•v) =
         dotProduct u u - 2*dotProduct u v*dotProduct u v+(dotProduct u v)^2*dotProduct v v:=by
       simp only [dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three];ring
     rw [hexp,hu,hv] at h0
     nlinarith
   refine lt_of_le_of_ne hcs (fun heq=>?_)
   have hdiff0:dotProduct (u - (dotProduct u v)•v) (u - (dotProduct u v)•v)=0:=by
     have hexp:dotProduct (u - (dotProduct u v)•v) (u - (dotProduct u v)•v) =
         dotProduct u u - 2*dotProduct u v*dotProduct u v+(dotProduct u v)^2*dotProduct v v:=by
       simp only [dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three];ring
     rw [hexp,hu,hv];linarith
   have hu_eq:u=(dotProduct u v)•v:=by
     ext i
     have hsq:(u i - dotProduct u v*v i)^2=0:=by
       have hsum : ∑ j:Fin 3,(u j - dotProduct u v*v j)^2=0:=by
         simpa only [dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sq] using hdiff0
       exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sq_nonneg _)).mp hsum i (Finset.mem_univ i)
     exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
   have hP_eq:Matrix.vecMulVec u u=Matrix.vecMulVec v v:=by
     ext i j
     simp only [Matrix.vecMulVec_apply]
     have hui:u i=dotProduct u v*v i:=congrFun hu_eq i
     have huj:u j=dotProduct u v*v j:=congrFun hu_eq j
     rw [hui,huj]
     calc dotProduct u v*v i*(dotProduct u v*v j)=(dotProduct u v)^2*(v i*v j):=by ring
       _=v i*v j:=by rw [heq,one_mul]
   have hdep:=hli (α₁ - α₂) β₁ (-β₂) (by
     have:(α₁ - α₂)•(1:Matrix (Fin 3) (Fin 3) ℝ) + β₁•M₁+(-β₂)•M₂ =
         (α₁•(1:Matrix (Fin 3) (Fin 3) ℝ) + β₁•M₁) -
         (α₂•(1:Matrix (Fin 3) (Fin 3) ℝ) + β₂•M₂):=by
       rw [sub_smul,neg_smul];abel
     rw [this,hP1,hP2,hP_eq,sub_self])
   exact hβ1 hdep.2.1
 have hpos:=symmDisc3_rank1_combo_pos u v hu hv huv_lt
 have hzero:=hall (α₁+2 * α₂) β₁ (2 * β₂)
 have hcombo:(α₁+2 * α₂)•(1:Matrix (Fin 3) (Fin 3) ℝ) + β₁•M₁+(2 * β₂)•M₂ =
     Matrix.vecMulVec u u+(2:ℝ)•Matrix.vecMulVec v v:=by
   rw [← hP1,← hP2,add_smul,smul_add,smul_smul,smul_smul];abel
 rw [hcombo] at hzero
 linarith
lemma finite_gl3z_isometries (A₁ B₁:Matrix (Fin 3) (Fin 3) ℝ) (hA₁:IsPD A₁) :
   Set.Finite {U:Matrix (Fin 3) (Fin 3) ℤ | IsUnit U.det ∧
     ∀ x:Fin 3→ ℝ,qform B₁ x=qform A₁ ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)}:=by
 obtain ⟨Q,d,hQtQ,hQQt,hd01,hd12,_,hqA1⟩:=symm_orth_diag A₁ hA₁.1
 have hd0_pos:0< d 0:=by
   let e:Fin 3→ ℝ:=Qᵀ.mulVec (Pi.single 0 1)
   have hQe:Q.mulVec e=Pi.single 0 1:=by
     simp only [e,Matrix.mulVec_mulVec,hQQt,Matrix.one_mulVec]
   have he_ne:e≠0:=by
     intro h0;have:Q.mulVec e=0:=by rw [h0];simp
     rw [hQe] at this;have:=congrFun this 0;simp at this
   have hpos:=hA₁.2 e he_ne
   rw [hqA1 e,hQe] at hpos
   simpa [Pi.single_apply] using hpos
 have hlb : ∀ v:Fin 3→ ℝ,d 0*(∑ i:Fin 3,(v i)^2)≤ qform A₁ v:=by
   intro v
   rw [hqA1 v]
   have hnorm : ∑ i:Fin 3,(Q.mulVec v i)^2 = ∑ i:Fin 3,(v i)^2:=by
     have h1:dotProduct (Q.mulVec v) (Q.mulVec v)=dotProduct v v:=by
       rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQtQ,Matrix.vecMul_one]
     simpa only [dotProduct,sq] using h1
   rw [← hnorm,Finset.mul_sum]
   refine Finset.sum_le_sum fun i _=>?_
   have hdi:d 0≤ d i:=by fin_cases i<;>dsimp<;>linarith
   exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
 let Mmax:ℝ:=max (|B₁ 0 0|) (max (|B₁ 1 1|) (|B₁ 2 2|))
 let R:ℕ:=Nat.ceil (Real.sqrt (Mmax/d 0))+1
 let I:Finset ℤ:=Finset.Icc (-(R:ℤ)) (R:ℤ)
 let boxFun:Finset (Fin 3→ Fin 3→ ℤ) :=
   Fintype.piFinset (fun _:Fin 3=>Fintype.piFinset (fun _:Fin 3=>I))
 let box:Finset (Matrix (Fin 3) (Fin 3) ℤ):=boxFun.image Matrix.of
 refine box.finite_toSet.subset ?_
 intro U ⟨_,hUeq⟩
 rw [Finset.mem_coe,Finset.mem_image]
 refine ⟨fun i j=>U i j,?_,rfl⟩
 rw [Fintype.mem_piFinset]
 intro i
 rw [Fintype.mem_piFinset]
 intro j
 rw [Finset.mem_Icc]
 have hcol:=hUeq (Pi.single j 1)
 have hBjj:qform B₁ (Pi.single j 1)=B₁ j j:=by
   simp [qform,Pi.single_apply]
 rw [hBjj] at hcol
 let v:Fin 3→ ℝ:=(U.map (Int.cast:ℤ→ ℝ)).mulVec (Pi.single j 1)
 have hvi:v i=(U i j:ℝ):=by
   simp [v]
 have hsq_le:d 0*(U i j:ℝ)^2≤ Mmax:=by
   have h1:(U i j:ℝ)^2≤ ∑ k:Fin 3,(v k)^2:=by
     rw [← hvi]
     exact Finset.single_le_sum (f:=fun k=>(v k)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
   have h2:d 0*(U i j:ℝ)^2≤ d 0*(∑ k:Fin 3,(v k)^2) :=
     mul_le_mul_of_nonneg_left h1 hd0_pos.le
   have h3:B₁ j j≤ Mmax:=by
     have habs:B₁ j j≤ |B₁ j j|:=le_abs_self _
     fin_cases j
     · exact habs.trans (le_max_left _ _)
     · exact habs.trans ((le_max_left _ _).trans (le_max_right _ _))
     · exact habs.trans ((le_max_right _ _).trans (le_max_right _ _))
   linarith [hlb v]
 have habs_le : |(U i j:ℝ)| ≤ (R:ℝ):=by
   have hdiv:(U i j:ℝ)^2≤ Mmax/d 0:=(le_div_iff₀ hd0_pos).mpr (by linarith)
   have hsqrt : |(U i j:ℝ)| ≤ Real.sqrt (Mmax/d 0):=by
     rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt hdiv
   have hceil:Real.sqrt (Mmax/d 0)≤ (R:ℝ):=by
     dsimp [R];push_cast;linarith [Nat.le_ceil (Real.sqrt (Mmax/d 0))]
   exact hsqrt.trans hceil
 have habs_Z : |U i j| ≤ (R:ℤ):=by exact_mod_cast habs_le
 exact abs_le.mp habs_Z
end IrrationalLattices.Spectral

namespace IrrationalLattices.GaussShifts
structure BForm where
 a:ℝ
 b:ℝ
 c:ℝ
def BForm.eval (f:BForm) (x y:ℝ):ℝ :=
 f.a*x^2+f.b*x*y+f.c*y^2
def BForm.evalZ (f:BForm) (x y:ℤ):ℝ :=
 f.eval (x:ℝ) (y:ℝ)
def BForm.PosDef (f:BForm):Prop :=
 0< f.a∧0< 4*f.a*f.c - f.b^2
def BForm.Reduced (f:BForm):Prop :=
 0< f.a∧0≤ f.b∧f.b≤ f.a∧f.a≤ f.c
def BForm.values (f:BForm):Set ℝ :=
 {r | ∃ x y:ℤ,(x≠0∨y≠0)∧f.evalZ x y=r}
def BForm.disc (f:BForm):ℝ:=4*f.a*f.c - f.b^2
def BForm.comp (f:BForm) (p q r s:ℝ):BForm :=
 ⟨f.a*p^2+f.b*p*r+f.c*r^2,
  2*f.a*p*q+f.b*(p*s+q*r)+2*f.c*r*s,
  f.a*q^2+f.b*q*s+f.c*s^2⟩
lemma BForm.comp_eval (f:BForm) (p q r s x y:ℝ) :
   (f.comp p q r s).eval x y=f.eval (p*x+q*y) (r*x+s*y):=by
 simp only [BForm.comp,BForm.eval];ring
lemma BForm.comp_disc (f:BForm) (p q r s:ℝ) :
   (f.comp p q r s).disc=(p*s - q*r)^2*f.disc:=by
 simp only [BForm.comp,BForm.disc];ring
lemma BForm.comp_values_eq (f:BForm) {p q r s:ℤ} (hdet:p*s - q*r=1∨p*s - q*r = -1) :
   (f.comp (p:ℝ) (q:ℝ) (r:ℝ) (s:ℝ)).values=f.values:=by
 ext val
 constructor
 · rintro ⟨x,y,hxy,heq⟩
   refine ⟨p*x+q*y,r*x+s*y,?_,?_⟩
   · by_contra h0;push Not at h0
     have hx0:(p*s - q*r)*x=0:=by linear_combination s*h0.1 - q*h0.2
     have hy0:(p*s - q*r)*y=0:=by linear_combination -r*h0.1+p*h0.2
     rcases hdet with hd | hd<;>rw [hd] at hx0 hy0 <;>
       exact hxy.elim (fun h=>h (by linarith)) (fun h=>h (by linarith))
   · rw [← heq,BForm.evalZ,BForm.evalZ,BForm.comp_eval];push_cast;rfl
 · rintro ⟨u,v,huv,heq⟩
   set d:ℤ:=p*s - q*r
   have hd2:d*d=1:=by rcases hdet with hd | hd<;>simp [d,hd]
   let x:ℤ:=d*(s*u - q*v)
   let y:ℤ:=d*(-r*u+p*v)
   have hpx:p*x+q*y=u:=by
     have:p*x+q*y=(d*d)*u:=by simp only [x,y,d];ring
     rw [this,hd2,one_mul]
   have hrx:r*x+s*y=v:=by
     have:r*x+s*y=(d*d)*v:=by simp only [x,y,d];ring
     rw [this,hd2,one_mul]
   refine ⟨x,y,?_,?_⟩
   · by_contra h0;push Not at h0
     rw [h0.1,h0.2] at hpx hrx
     exact huv.elim (fun h=>h (by linarith)) (fun h=>h (by linarith))
   · rw [BForm.evalZ,BForm.comp_eval]
     have h1:(p:ℝ)*(x:ℝ)+(q:ℝ)*(y:ℝ)=(u:ℝ):=by exact_mod_cast hpx
     have h2:(r:ℝ)*(x:ℝ)+(s:ℝ)*(y:ℝ)=(v:ℝ):=by exact_mod_cast hrx
     rw [h1,h2];exact heq
lemma BForm.posDef_bounds {f:BForm} (hf:f.PosDef) :
   0< f.c ∧
   (∀ x y:ℝ,(x≠0∨y≠0)→ 0< f.eval x y) ∧
   (∀ x y:ℝ,f.disc*y^2≤ 4*f.a*f.eval x y) ∧
   (∀ x y:ℝ,f.disc*x^2≤ 4*f.c*f.eval x y):=by
 obtain ⟨ha,hd⟩:=hf
 have hc:0< f.c:=by nlinarith [sq_nonneg f.b]
 have hy : ∀ x y:ℝ,f.disc*y^2≤ 4*f.a*f.eval x y:=fun x y=>by
   have hid:4*f.a*f.eval x y=(2*f.a*x+f.b*y)^2+f.disc*y^2:=by
     simp only [BForm.eval,BForm.disc];ring
   nlinarith [sq_nonneg (2*f.a*x+f.b*y)]
 have hx : ∀ x y:ℝ,f.disc*x^2≤ 4*f.c*f.eval x y:=fun x y=>by
   have hid:4*f.c*f.eval x y=(2*f.c*y+f.b*x)^2+f.disc*x^2:=by
     simp only [BForm.eval,BForm.disc];ring
   nlinarith [sq_nonneg (2*f.c*y+f.b*x)]
 refine ⟨hc,fun x y hxy=>?_,hy,hx⟩
 rcases hxy with hx0 | hy0
 · have h1:=hx x y
   have h2:0< f.disc*x^2:=mul_pos hd (sq_pos_of_ne_zero hx0)
   nlinarith
 · have h1:=hy x y
   have h2:0< f.disc*y^2:=mul_pos hd (sq_pos_of_ne_zero hy0)
   nlinarith
theorem gauss_reduction {f:BForm} (hf:f.PosDef) :
   ∃ p q r s:ℤ,(p*s - q*r=1∨p*s - q*r = -1) ∧
     (f.comp (p:ℝ) (q:ℝ) (r:ℝ) (s:ℝ)).Reduced:=by
 have ⟨ha,hd⟩:=hf
 have ⟨hc,hpos,hby,hbx⟩:=BForm.posDef_bounds hf
 let Rx:ℕ:=Nat.ceil (Real.sqrt (4*f.c*f.a/f.disc))+1
 let Ry:ℕ:=Nat.ceil (Real.sqrt (4*f.a*f.a/f.disc))+1
 let Ix:Finset ℤ:=Finset.Icc (-(Rx:ℤ)) (Rx:ℤ)
 let Iy:Finset ℤ:=Finset.Icc (-(Ry:ℤ)) (Ry:ℤ)
 let S:Finset (ℤ × ℤ):=(Ix ×ˢ Iy).filter (fun v=>v.1≠0∨v.2≠0)
 have h10_mem:((1:ℤ),(0:ℤ)) ∈ S:=by
   rw [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
   refine ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,Or.inl one_ne_zero⟩
 have hS_ne:S.Nonempty:=⟨(1,0),h10_mem⟩
 obtain ⟨⟨x₁,y₁⟩,hv1_mem,hv1_min⟩:=S.exists_min_image (fun v=>f.evalZ v.1 v.2) hS_ne
 have hv1_ne:x₁≠0∨y₁≠0:=(Finset.mem_filter.mp hv1_mem).2
 have hv1_le_a:f.evalZ x₁ y₁≤ f.a:=by
   have h1:=hv1_min (1,0) h10_mem
   simpa [BForm.evalZ,BForm.eval] using h1
 have hv1_global : ∀ x y:ℤ,(x≠0∨y≠0)→ f.evalZ x₁ y₁≤ f.evalZ x y:=by
   intro x y hxy
   by_cases hle:f.evalZ x y≤ f.a
   · apply hv1_min (x,y)
     rw [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
     have hx_le : |(x:ℝ)| ≤ (Rx:ℝ):=by
       have h1:f.disc*(x:ℝ)^2≤ 4*f.c*f.a:=by
         have:=hbx (x:ℝ) (y:ℝ);change f.eval (x:ℝ) (y:ℝ)≤ f.a at hle;nlinarith
       have h2:(x:ℝ)^2≤ 4*f.c*f.a/f.disc:=(le_div_iff₀ hd).mpr (by rw [mul_comm];exact h1)
       have h3 : |(x:ℝ)| ≤ Real.sqrt (4*f.c*f.a/f.disc):=by
         rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt h2
       dsimp [Rx];push_cast;linarith [Nat.le_ceil (Real.sqrt (4*f.c*f.a/f.disc))]
     have hy_le : |(y:ℝ)| ≤ (Ry:ℝ):=by
       have h1:f.disc*(y:ℝ)^2≤ 4*f.a*f.a:=by
         have:=hby (x:ℝ) (y:ℝ);change f.eval (x:ℝ) (y:ℝ)≤ f.a at hle;nlinarith
       have h2:(y:ℝ)^2≤ 4*f.a*f.a/f.disc:=(le_div_iff₀ hd).mpr (by rw [mul_comm];exact h1)
       have h3 : |(y:ℝ)| ≤ Real.sqrt (4*f.a*f.a/f.disc):=by
         rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt h2
       dsimp [Ry];push_cast;linarith [Nat.le_ceil (Real.sqrt (4*f.a*f.a/f.disc))]
     have hxZ : |x| ≤ (Rx:ℤ):=by exact_mod_cast hx_le
     have hyZ : |y| ≤ (Ry:ℤ):=by exact_mod_cast hy_le
     exact ⟨⟨abs_le.mp hxZ,abs_le.mp hyZ⟩,hxy⟩
   · linarith
 set g:ℕ:=Int.gcd x₁ y₁ with hg_def
 have hg_pos:0< g:=by
   rcases hv1_ne with hx1 | hy1
   · exact Nat.pos_of_ne_zero (fun h=>hx1 (Int.gcd_eq_zero_iff.mp h).1)
   · exact Nat.pos_of_ne_zero (fun h=>hy1 (Int.gcd_eq_zero_iff.mp h).2)
 have hg_one:g=1:=by
   by_contra hne
   have hg2:2≤ g:=by omega
   have hgx:(g:ℤ)∣ x₁:=Int.gcd_dvd_left x₁ y₁
   have hgy:(g:ℤ)∣ y₁:=Int.gcd_dvd_right x₁ y₁
   obtain ⟨x₁',hx₁'⟩:=hgx
   obtain ⟨y₁',hy₁'⟩:=hgy
   have hne':x₁'≠0∨y₁'≠0:=by
     rcases hv1_ne with h | h
     · left;intro h0;subst h0;simp at hx₁';exact h hx₁'
     · right;intro h0;subst h0;simp at hy₁';exact h hy₁'
   have hscale:f.evalZ x₁ y₁=(g:ℝ)^2*f.evalZ x₁' y₁':=by
     have hxR:(x₁:ℝ)=(g:ℝ)*(x₁':ℝ):=by exact_mod_cast hx₁'
     have hyR:(y₁:ℝ)=(g:ℝ)*(y₁':ℝ):=by exact_mod_cast hy₁'
     simp only [BForm.evalZ,BForm.eval,hxR,hyR];ring
   have hpos':0< f.evalZ x₁' y₁':=hpos (x₁':ℝ) (y₁':ℝ)
     (by rcases hne' with h | h;exact Or.inl (Int.cast_ne_zero.mpr h);exact Or.inr (Int.cast_ne_zero.mpr h))
   have hgR:(2:ℝ)≤ (g:ℝ):=by exact_mod_cast hg2
   have hgsq:(4:ℝ)≤ (g:ℝ)^2:=by nlinarith
   have hmin':=hv1_global x₁' y₁' hne'
   nlinarith
 have hbez:x₁ * Int.gcdA x₁ y₁+y₁ * Int.gcdB x₁ y₁=1:=by
   have:=Int.gcd_eq_gcd_ab x₁ y₁
   rw [← hg_def,hg_one] at this
   simpa using this.symm
 let x₂₀:ℤ:=-Int.gcdB x₁ y₁
 let y₂₀:ℤ:=Int.gcdA x₁ y₁
 have hdet0:x₁*y₂₀ - x₂₀*y₁=1:=by
   simp only [x₂₀,y₂₀];linarith
 let f₀:=f.comp (x₁:ℝ) (x₂₀:ℝ) (y₁:ℝ) (y₂₀:ℝ)
 have hf0a:f₀.a=f.evalZ x₁ y₁:=by simp [f₀,BForm.comp,BForm.evalZ,BForm.eval]
 have hf0a_pos:0< f₀.a:=by
   rw [hf0a]
   exact hpos (x₁:ℝ) (y₁:ℝ)
     (by rcases hv1_ne with h | h;exact Or.inl (Int.cast_ne_zero.mpr h);exact Or.inr (Int.cast_ne_zero.mpr h))
 let k:ℤ:=-Int.floor ((f₀.b+f₀.a)/(2*f₀.a))
 let x₂₁:ℤ:=x₂₀+k*x₁
 let y₂₁:ℤ:=y₂₀+k*y₁
 have hdet1:x₁*y₂₁ - x₂₁*y₁=1:=by
   simp only [x₂₁,y₂₁];linarith
 let f₁:=f.comp (x₁:ℝ) (x₂₁:ℝ) (y₁:ℝ) (y₂₁:ℝ)
 have hf1a:f₁.a=f₀.a:=by simp [f₁,f₀,BForm.comp]
 have hf1b:f₁.b=f₀.b+2*(k:ℝ)*f₀.a:=by
   simp only [f₁,f₀,BForm.comp,x₂₁,y₂₁];push_cast;ring
 have hf1b_bounds : -f₁.a≤ f₁.b∧f₁.b≤ f₁.a:=by
   rw [hf1a,hf1b]
   have hfl1:=Int.floor_le ((f₀.b+f₀.a)/(2*f₀.a))
   have hfl2:=Int.lt_floor_add_one ((f₀.b+f₀.a)/(2*f₀.a))
   have h2a:0< 2*f₀.a:=by linarith
   have hk_cast:(k:ℝ) = -(Int.floor ((f₀.b+f₀.a)/(2*f₀.a)):ℝ):=by
     simp [k]
   rw [le_div_iff₀ h2a] at hfl1
   rw [div_lt_iff₀ h2a] at hfl2
   rw [hk_cast]
   constructor<;>nlinarith
 let sgn:ℤ:=if 0≤ f₁.b then 1 else -1
 let x₂:ℤ:=sgn*x₂₁
 let y₂:ℤ:=sgn*y₂₁
 have hdet2:x₁*y₂ - x₂*y₁=1∨x₁*y₂ - x₂*y₁ = -1:=by
   dsimp [x₂,y₂,sgn]
   split_ifs
   · left;linarith
   · right;linarith
 let f₂:=f.comp (x₁:ℝ) (x₂:ℝ) (y₁:ℝ) (y₂:ℝ)
 have hf2a:f₂.a=f₀.a:=by simp [f₂,f₀,BForm.comp]
 have hf2b:f₂.b=(sgn:ℝ)*f₁.b:=by
   simp only [f₂,f₁,BForm.comp,x₂,y₂];push_cast;ring
 have hf2c:f₂.c=f.evalZ x₂ y₂:=by simp [f₂,BForm.comp,BForm.evalZ,BForm.eval]
 have hv2_ne:x₂≠0∨y₂≠0:=by
   by_contra h0;push Not at h0
   rw [h0.1,h0.2] at hdet2;norm_num at hdet2
 refine ⟨x₁,x₂,y₁,y₂,hdet2,?_,?_,?_,?_⟩
 · change 0< f₂.a;rw [hf2a];exact hf0a_pos
 · change 0≤ f₂.b;rw [hf2b];dsimp [sgn];split_ifs with h
   · simpa using h
   · push_cast;linarith [not_le.mp h]
 · change f₂.b≤ f₂.a;rw [hf2b,hf2a];dsimp [sgn];split_ifs with h
   · simp;linarith [hf1a,hf1b_bounds.2]
   · push_cast;linarith [hf1a,hf1b_bounds.1]
 · change f₂.a≤ f₂.c;rw [hf2a,hf0a,hf2c];exact hv1_global x₂ y₂ hv2_ne
lemma superlattice_basis (p₁ p₂:ℚ) :
   let m:ℕ:=Nat.lcm p₁.den p₂.den
   0< m ∧
   (∀ k:ℤ,(∃ x y:ℤ,(x:ℝ)+(k:ℝ)*(p₁:ℝ)=0∧(y:ℝ)+(k:ℝ)*(p₂:ℝ)=0) ↔
     (m:ℤ)∣ k) ∧
   ∃(e₁₁ e₁₂ e₂₁ e₂₂:ℝ) (c:ℤ),
     e₁₁*e₂₂ - e₁₂*e₂₁=1/(m:ℝ) ∧
     (∀ x y:ℤ,∃ u v:ℤ,
       e₁₁*(x:ℝ)+e₁₂*(y:ℝ)=(u:ℝ)+((c*x:ℤ):ℝ)*(p₁:ℝ) ∧
       e₂₁*(x:ℝ)+e₂₂*(y:ℝ)=(v:ℝ)+((c*x:ℤ):ℝ)*(p₂:ℝ)) ∧
     (∀ k u v:ℤ,∃ x y:ℤ,
       (m:ℤ)∣ (c*x - k) ∧
       e₁₁*(x:ℝ)+e₁₂*(y:ℝ)=(u:ℝ)+(k:ℝ)*(p₁:ℝ) ∧
       e₂₁*(x:ℝ)+e₂₂*(y:ℝ)=(v:ℝ)+(k:ℝ)*(p₂:ℝ)):=by
 intro m
 have hm_pos:0< m:=Nat.lcm_pos p₁.pos p₂.pos
 have hd1:p₁.den∣ m:=Nat.dvd_lcm_left _ _
 have hd2:p₂.den∣ m:=Nat.dvd_lcm_right _ _
 obtain ⟨q₁,hq₁⟩:=hd1
 obtain ⟨q₂,hq₂⟩:=hd2
 let u₀:ℤ:=(q₁:ℤ)*p₁.num
 let v₀:ℤ:=(q₂:ℤ)*p₂.num
 have hp1_eq:(p₁:ℝ)=(u₀:ℝ)/(m:ℝ):=by
   have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
   have hq1R:(m:ℝ)=(p₁.den:ℝ)*(q₁:ℝ):=by exact_mod_cast hq₁
   have hq1_ne:(q₁:ℝ)≠0:=by intro h0;rw [h0,mul_zero] at hq1R;exact hmR hq1R
   rw [Rat.cast_def]
   have hden_ne:(p₁.den:ℝ)≠0:=Nat.cast_ne_zero.mpr p₁.pos.ne'
   simp only [u₀];push_cast
   rw [hq1R];field_simp [hden_ne,hq1_ne]
 have hp2_eq:(p₂:ℝ)=(v₀:ℝ)/(m:ℝ):=by
   have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
   have hq2R:(m:ℝ)=(p₂.den:ℝ)*(q₂:ℝ):=by exact_mod_cast hq₂
   have hq2_ne:(q₂:ℝ)≠0:=by intro h0;rw [h0,mul_zero] at hq2R;exact hmR hq2R
   rw [Rat.cast_def]
   have hden_ne:(p₂.den:ℝ)≠0:=Nat.cast_ne_zero.mpr p₂.pos.ne'
   simp only [v₀];push_cast
   rw [hq2R];field_simp [hden_ne,hq2_ne]
 have hord : ∀ k:ℤ,
     (∃ x y:ℤ,(x:ℝ)+(k:ℝ)*(p₁:ℝ)=0∧(y:ℝ)+(k:ℝ)*(p₂:ℝ)=0) ↔
     (m:ℤ)∣ k:=by
   intro k
   constructor
   · rintro ⟨x,y,hx,hy⟩
     have h1:(p₁.den:ℤ)∣ k:=by
       have hmul:(x:ℝ)*(p₁.den:ℝ)+(k:ℝ)*(p₁.num:ℝ)=0:=by
         rw [Rat.cast_def] at hx
         have hden_ne:(p₁.den:ℝ)≠0:=Nat.cast_ne_zero.mpr p₁.pos.ne'
         field_simp [hden_ne] at hx;linarith
       have hmulZ:x*(p₁.den:ℤ)+k*p₁.num=0:=by exact_mod_cast hmul
       have hdvd_prod:(p₁.den:ℤ)∣ k*p₁.num:=⟨-x,by linarith⟩
       have hcop:IsCoprime (p₁.den:ℤ) p₁.num:=by
         exact Int.isCoprime_iff_gcd_eq_one.mpr (by
           rw [Int.gcd_comm];change Nat.gcd p₁.num.natAbs (p₁.den:ℤ).natAbs=1
           rw [Int.natAbs_natCast];exact p₁.reduced.gcd_eq_one)
       exact hcop.dvd_of_dvd_mul_right hdvd_prod
     have h2:(p₂.den:ℤ)∣ k:=by
       have hmul:(y:ℝ)*(p₂.den:ℝ)+(k:ℝ)*(p₂.num:ℝ)=0:=by
         rw [Rat.cast_def] at hy
         have hden_ne:(p₂.den:ℝ)≠0:=Nat.cast_ne_zero.mpr p₂.pos.ne'
         field_simp [hden_ne] at hy;linarith
       have hmulZ:y*(p₂.den:ℤ)+k*p₂.num=0:=by exact_mod_cast hmul
       have hdvd_prod:(p₂.den:ℤ)∣ k*p₂.num:=⟨-y,by linarith⟩
       have hcop:IsCoprime (p₂.den:ℤ) p₂.num:=by
         exact Int.isCoprime_iff_gcd_eq_one.mpr (by
           rw [Int.gcd_comm];change Nat.gcd p₂.num.natAbs (p₂.den:ℤ).natAbs=1
           rw [Int.natAbs_natCast];exact p₂.reduced.gcd_eq_one)
       exact hcop.dvd_of_dvd_mul_right hdvd_prod
     have h1n:p₁.den∣ k.natAbs:=Int.natCast_dvd.mp h1
     have h2n:p₂.den∣ k.natAbs:=Int.natCast_dvd.mp h2
     exact Int.natCast_dvd.mpr (Nat.lcm_dvd h1n h2n)
   · rintro ⟨t,rfl⟩
     refine ⟨-(t*u₀),-(t*v₀),?_,?_⟩
     · rw [hp1_eq];push_cast
       have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
       field_simp [hmR];ring
     · rw [hp2_eq];push_cast
       have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
       field_simp [hmR];ring
 refine ⟨hm_pos,hord,?_⟩
 by_cases huv0:u₀=0∧v₀=0
 ·
   have hm1:m=1:=by
     have h1:(m:ℤ)∣ 1:=(hord 1).mp ⟨0,0,by simp [hp1_eq,huv0.1],by simp [hp2_eq,huv0.2]⟩
     have:m∣ 1:=Int.natCast_dvd_natCast.mp h1
     exact Nat.eq_one_of_dvd_one this
   refine ⟨1,0,0,1,1,by simp [hm1],?_,?_⟩
   · intro x y;refine ⟨x,y,?_,?_⟩<;>simp [hp1_eq,hp2_eq,huv0.1,huv0.2]
   · intro k u v;refine ⟨u,v,by simp [hm1],?_,?_⟩<;>simp [hp1_eq,hp2_eq,huv0.1,huv0.2]
 · set g:ℕ:=Int.gcd u₀ v₀ with hg_def
   have hg_pos:0< g:=by
     by_contra h0
     have hg0:g=0:=by omega
     exact huv0 (Int.gcd_eq_zero_iff.mp hg0)
   have hg_cop:Nat.gcd g m=1:=by
     set d:=Nat.gcd g m
     have hd_g:d∣ g:=Nat.gcd_dvd_left g m
     have hd_m:d∣ m:=Nat.gcd_dvd_right g m
     have hd_pos:0< d:=Nat.gcd_pos_of_pos_left m hg_pos
     obtain ⟨k₀,hk₀⟩:=hd_m
     have hd_u:(d:ℤ)∣ u₀:=(Int.natCast_dvd_natCast.mpr hd_g).trans (Int.gcd_dvd_left u₀ v₀)
     have hd_v:(d:ℤ)∣ v₀:=(Int.natCast_dvd_natCast.mpr hd_g).trans (Int.gcd_dvd_right u₀ v₀)
     obtain ⟨au,hau⟩:=hd_u
     obtain ⟨av,hav⟩:=hd_v
     have hmk0:(m:ℤ)∣ (k₀:ℤ):=(hord k₀).mp ⟨-au,-av,?_,?_⟩
     · have hmk0n:m∣ k₀:=Int.natCast_dvd_natCast.mp hmk0
       obtain ⟨t,ht⟩:=hmk0n
       have hdt:d*t=1:=by
         have:m*1=m*(d*t):=by
           calc m*1=m:=mul_one m
             _=d*k₀:=hk₀
             _=d*(m*t):=by rw [ht]
             _=m*(d*t):=by ring
         exact Nat.eq_of_mul_eq_mul_left hm_pos this.symm
       exact Nat.eq_one_of_mul_eq_one_right hdt
     · rw [hp1_eq,hau,hk₀];push_cast
       have hdR:(d:ℝ)≠0:=Nat.cast_ne_zero.mpr hd_pos.ne'
       have hk0R:(k₀:ℝ)≠0:=by
         intro h0;have:k₀=0:=by exact_mod_cast h0
         rw [this,mul_zero] at hk₀;omega
       field_simp [hdR,hk0R];ring
     · rw [hp2_eq,hav,hk₀];push_cast
       have hdR:(d:ℝ)≠0:=Nat.cast_ne_zero.mpr hd_pos.ne'
       have hk0R:(k₀:ℝ)≠0:=by
         intro h0;have:k₀=0:=by exact_mod_cast h0
         rw [this,mul_zero] at hk₀;omega
       field_simp [hdR,hk0R];ring
   obtain ⟨u₁,hu₁⟩:=Int.gcd_dvd_left u₀ v₀
   obtain ⟨v₁,hv₁⟩:=Int.gcd_dvd_right u₀ v₀
   have hg_u1v1:Int.gcd u₁ v₁=1:=by
     have hmul:g * Int.gcd u₁ v₁=g:=by
       calc g * Int.gcd u₁ v₁=Int.gcd ((g:ℤ)*u₁) ((g:ℤ)*v₁):=by
             rw [Int.gcd_mul_left,Int.natAbs_natCast]
         _=Int.gcd u₀ v₀:=by rw [← hu₁,← hv₁]
         _=g:=hg_def.symm
     exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
   have hbez1:u₁ * Int.gcdA u₁ v₁+v₁ * Int.gcdB u₁ v₁=1:=by
     have:=Int.gcd_eq_gcd_ab u₁ v₁
     rw [hg_u1v1] at this;simpa using this.symm
   let r:ℤ:=-Int.gcdB u₁ v₁
   let s:ℤ:=Int.gcdA u₁ v₁
   have hdet1:u₁*s - v₁*r=1:=by simp only [r,s];linarith
   have hbez2:(g:ℤ) * Int.gcdA (g:ℤ) (m:ℤ)+(m:ℤ) * Int.gcdB (g:ℤ) (m:ℤ)=1:=by
     have:=Int.gcd_eq_gcd_ab (g:ℤ) (m:ℤ)
     have hg_int:Int.gcd (g:ℤ) (m:ℤ)=1:=by
       simpa [Int.gcd,Int.natAbs_natCast] using hg_cop
     rw [hg_int] at this;simpa using this.symm
   let c:ℤ:=Int.gcdA (g:ℤ) (m:ℤ)
   let q:ℤ:=Int.gcdB (g:ℤ) (m:ℤ)
   have hcg:c*(g:ℤ)+q*(m:ℤ)=1:=by simp only [c,q];linarith
   have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
   refine ⟨(u₁:ℝ)/(m:ℝ),(r:ℝ),(v₁:ℝ)/(m:ℝ),(s:ℝ),c,?_,?_,?_⟩
   · have hdetR:(u₁:ℝ)*(s:ℝ) - (v₁:ℝ)*(r:ℝ)=1:=by exact_mod_cast hdet1
     field_simp [hmR];linarith
   · intro x y
     refine ⟨q*u₁*x+r*y,q*v₁*x+s*y,?_,?_⟩
     · rw [hp1_eq,hu₁];push_cast
       have hcgR:(c:ℝ)*(g:ℝ)+(q:ℝ)*(m:ℝ)=1:=by exact_mod_cast hcg
       field_simp [hmR];linear_combination -(u₁:ℝ)*(x:ℝ)*hcgR
     · rw [hp2_eq,hv₁];push_cast
       have hcgR:(c:ℝ)*(g:ℝ)+(q:ℝ)*(m:ℝ)=1:=by exact_mod_cast hcg
       field_simp [hmR];linear_combination -(v₁:ℝ)*(x:ℝ)*hcgR
   · intro k u v
     let x:ℤ:=(m:ℤ)*(s*u - r*v)+k*(g:ℤ)
     let y:ℤ:=-v₁*u+u₁*v
     refine ⟨x,y,?_,?_,?_⟩
     · refine ⟨c*(s*u - r*v) - k*q,?_⟩
       simp only [x];linear_combination k*hcg
     · rw [hp1_eq,hu₁];push_cast
       have hdetR:(u₁:ℝ)*(s:ℝ) - (v₁:ℝ)*(r:ℝ)=1:=by exact_mod_cast hdet1
       simp only [x,y];push_cast;field_simp [hmR]
       linear_combination (u:ℝ)*(m:ℝ)*hdetR
     · rw [hp2_eq,hv₁];push_cast
       have hdetR:(u₁:ℝ)*(s:ℝ) - (v₁:ℝ)*(r:ℝ)=1:=by exact_mod_cast hdet1
       simp only [x,y];push_cast;field_simp [hmR]
       linear_combination (v:ℝ)*(m:ℝ)*hdetR
set_option maxHeartbeats 800000 in
theorem hex_shift_rigidity {a:ℝ} (ha:0< a) (p₁₁ p₁₂ p₂₁ p₂₂:ℚ)
   (hwatson : ∀ f g:BForm,f.Reduced→ g.Reduced→ f.values=g.values →
     f=g∨(f = ⟨f.a,f.a,f.a⟩ ∧ g = ⟨f.a,0,3*f.a⟩) ∨
       (g = ⟨f.a,f.a,f.a⟩ ∧ f = ⟨f.a,0,3*f.a⟩))
   (hk : ∀ k:ℤ,
     {val:ℝ | ∃ x y:ℤ,(⟨a,a,a⟩ : BForm).eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ))
       ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))=val} =
     {val:ℝ | ∃ x y:ℤ,(⟨a,0,3*a⟩ : BForm).eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ))
       ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))=val}) :
   (∃ z₁₁ z₁₂ z₂₁ z₂₂:ℤ,(p₁₁:ℝ)=z₁₁∧(p₁₂:ℝ)=z₁₂∧(p₂₁:ℝ)=z₂₁∧(p₂₂:ℝ)=z₂₂) ∨
   (∃(s₁ s₂:ℤ) (k₁₁ k₁₂ k₂₁ k₂₂:ℤ),(s₁=1∨s₁ = -1)∧(s₂=1∨s₂ = -1) ∧
     (p₁₁:ℝ)=(k₁₁:ℝ)+(s₁:ℝ)*(-1/3:ℝ) ∧
     (p₁₂:ℝ)=(k₁₂:ℝ)+(s₁:ℝ)*(-1/3:ℝ) ∧
     (p₂₁:ℝ)=(k₂₁:ℝ) ∧
     (p₂₂:ℝ)=(k₂₂:ℝ)+(s₂:ℝ)*(-1/3:ℝ)):=by
 let Q₁:BForm:=⟨a,a,a⟩
 let Q₂:BForm:=⟨a,0,3*a⟩
 have hQ1_pd:Q₁.PosDef:=⟨ha,by simp only [Q₁];nlinarith⟩
 have hQ2_pd:Q₂.PosDef:=⟨ha,by simp only [Q₂];nlinarith⟩
 have hQ1_zero : ∀ u v:ℝ,Q₁.eval u v=0↔u=0∧v=0:=by
   intro u v;constructor
   · intro h;by_contra hne;push Not at hne
     have hpos:=(BForm.posDef_bounds hQ1_pd).2.1 u v (by by_cases hu:u=0;exact Or.inr (hne hu);exact Or.inl hu)
     linarith
   · rintro ⟨rfl,rfl⟩;simp [Q₁,BForm.eval]
 have hQ2_zero : ∀ u v:ℝ,Q₂.eval u v=0↔u=0∧v=0:=by
   intro u v;constructor
   · intro h;by_contra hne;push Not at hne
     have hpos:=(BForm.posDef_bounds hQ2_pd).2.1 u v (by by_cases hu:u=0;exact Or.inr (hne hu);exact Or.inl hu)
     linarith
   · rintro ⟨rfl,rfl⟩;simp [Q₂,BForm.eval]
 obtain ⟨hm1_pos,hord1,e₁₁,e₁₂,e₂₁,e₂₂,c₁,hdetE1,hE1_to,hE1_from⟩:=superlattice_basis p₁₁ p₁₂
 obtain ⟨hm2_pos,hord2,f₁₁,f₁₂,f₂₁,f₂₂,c₂,hdetE2,hE2_to,hE2_from⟩:=superlattice_basis p₂₁ p₂₂
 set m₁:ℕ:=Nat.lcm p₁₁.den p₁₂.den
 set m₂:ℕ:=Nat.lcm p₂₁.den p₂₂.den
 have hm_eq:m₁=m₂:=by
   have hdvd_iff : ∀ k:ℤ,(m₁:ℤ)∣ k↔(m₂:ℤ)∣ k:=by
     intro k
     rw [← hord1 k,← hord2 k]
     have h0:(0:ℝ) ∈ {val:ℝ | ∃ x y:ℤ,Q₁.eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ))
         ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))=val} ↔
         (0:ℝ) ∈ {val:ℝ | ∃ x y:ℤ,Q₂.eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ))
         ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))=val}:=by rw [hk k]
     simpa only [Set.mem_ofPred_eq,hQ1_zero,hQ2_zero] using h0
   have h12:m₁∣ m₂:=Int.natCast_dvd_natCast.mp ((hdvd_iff m₂).mpr dvd_rfl)
   have h21:m₂∣ m₁:=Int.natCast_dvd_natCast.mp ((hdvd_iff m₁).mp dvd_rfl)
   exact Nat.dvd_antisymm h12 h21
 set m:ℕ:=m₁
 have hm_pos:0< m:=hm1_pos
 have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
 let M₁:BForm:=Q₁.comp e₁₁ e₁₂ e₂₁ e₂₂
 let M₂:BForm:=Q₂.comp f₁₁ f₁₂ f₂₁ f₂₂
 have hM1_pd:M₁.PosDef:=by
   have hdisc:M₁.disc=(1/(m:ℝ))^2*Q₁.disc:=by
     simp only [M₁,BForm.comp_disc,hdetE1]
   have hdisc_pos:0< M₁.disc:=by
     rw [hdisc];have:0< Q₁.disc:=hQ1_pd.2;positivity
   have ha_pos:0< M₁.a:=by
     have hne:e₁₁≠0∨e₂₁≠0:=by
       by_contra h0;push Not at h0;rw [h0.1,h0.2] at hdetE1;simp at hdetE1;exact hmR hdetE1.symm
     have:=(BForm.posDef_bounds hQ1_pd).2.1 e₁₁ e₂₁ hne
     simpa [M₁,BForm.comp,BForm.eval] using this
   exact ⟨ha_pos,hdisc_pos⟩
 have hM2_pd:M₂.PosDef:=by
   have hdisc:M₂.disc=(1/(m:ℝ))^2*Q₂.disc:=by
     simp only [M₂,BForm.comp_disc,hdetE2,hm_eq]
   have hdisc_pos:0< M₂.disc:=by
     rw [hdisc];have:0< Q₂.disc:=hQ2_pd.2;positivity
   have ha_pos:0< M₂.a:=by
     have hne:f₁₁≠0∨f₂₁≠0:=by
       by_contra h0;push Not at h0;rw [h0.1,h0.2] at hdetE2;simp at hdetE2
       exact Nat.cast_ne_zero.mpr hm2_pos.ne' hdetE2.symm
     have:=(BForm.posDef_bounds hQ2_pd).2.1 f₁₁ f₂₁ hne
     simpa [M₂,BForm.comp,BForm.eval] using this
   exact ⟨ha_pos,hdisc_pos⟩
 have hM_vals:M₁.values=M₂.values:=by
   ext val
   constructor
   · rintro ⟨x,y,hxy,hval⟩
     have hpos_v:0< val:=by
       rw [← hval]
       exact (BForm.posDef_bounds hM1_pd).2.1 (x:ℝ) (y:ℝ)
         (by rcases hxy with h | h;exact Or.inl (Int.cast_ne_zero.mpr h);exact Or.inr (Int.cast_ne_zero.mpr h))
     obtain ⟨u,v,hu,hv⟩:=hE1_to x y
     have hmem:val ∈ {r:ℝ | ∃ x' y':ℤ,Q₁.eval ((x':ℝ)+((c₁*x:ℤ):ℝ)*(p₁₁:ℝ))
         ((y':ℝ)+((c₁*x:ℤ):ℝ)*(p₁₂:ℝ))=r}:=by
       refine ⟨u,v,?_⟩
       rw [← hu,← hv,← BForm.comp_eval];exact hval
     rw [hk (c₁*x)] at hmem
     obtain ⟨u',v',huv'⟩:=hmem
     obtain ⟨x',y',_,hx',hy'⟩:=hE2_from (c₁*x) u' v'
     have heval':M₂.evalZ x' y'=val:=by
       rw [BForm.evalZ,BForm.comp_eval,hx',hy'];exact huv'
     have hxy':x'≠0∨y'≠0:=by
       by_contra h0;push Not at h0;rw [h0.1,h0.2] at heval'
       simp [BForm.evalZ,BForm.eval] at heval';linarith
     exact ⟨x',y',hxy',heval'⟩
   · rintro ⟨x,y,hxy,hval⟩
     have hpos_v:0< val:=by
       rw [← hval]
       exact (BForm.posDef_bounds hM2_pd).2.1 (x:ℝ) (y:ℝ)
         (by rcases hxy with h | h;exact Or.inl (Int.cast_ne_zero.mpr h);exact Or.inr (Int.cast_ne_zero.mpr h))
     obtain ⟨u,v,hu,hv⟩:=hE2_to x y
     have hmem:val ∈ {r:ℝ | ∃ x' y':ℤ,Q₂.eval ((x':ℝ)+((c₂*x:ℤ):ℝ)*(p₂₁:ℝ))
         ((y':ℝ)+((c₂*x:ℤ):ℝ)*(p₂₂:ℝ))=r}:=by
       refine ⟨u,v,?_⟩
       rw [← hu,← hv,← BForm.comp_eval];exact hval
     rw [← hk (c₂*x)] at hmem
     obtain ⟨u',v',huv'⟩:=hmem
     obtain ⟨x',y',_,hx',hy'⟩:=hE1_from (c₂*x) u' v'
     have heval':M₁.evalZ x' y'=val:=by
       rw [BForm.evalZ,BForm.comp_eval,hx',hy'];exact huv'
     have hxy':x'≠0∨y'≠0:=by
       by_contra h0;push Not at h0;rw [h0.1,h0.2] at heval'
       simp [BForm.evalZ,BForm.eval] at heval';linarith
     exact ⟨x',y',hxy',heval'⟩
 obtain ⟨r₁,s₁,t₁,w₁,hdet1,hR1⟩:=gauss_reduction hM1_pd
 obtain ⟨r₂,s₂,t₂,w₂,hdet2,hR2⟩:=gauss_reduction hM2_pd
 let R₁:BForm:=M₁.comp (r₁:ℝ) (s₁:ℝ) (t₁:ℝ) (w₁:ℝ)
 let R₂:BForm:=M₂.comp (r₂:ℝ) (s₂:ℝ) (t₂:ℝ) (w₂:ℝ)
 have hR_vals:R₁.values=R₂.values:=by
   rw [BForm.comp_values_eq M₁ hdet1,BForm.comp_values_eq M₂ hdet2,hM_vals]
 have hdet1_sq:((r₁:ℝ)*(w₁:ℝ) - (s₁:ℝ)*(t₁:ℝ))^2=1:=by
   rcases hdet1 with h | h
   · have hR:(r₁:ℝ)*(w₁:ℝ) - (s₁:ℝ)*(t₁:ℝ)=1:=by exact_mod_cast h
     rw [hR];norm_num
   · have hR:(r₁:ℝ)*(w₁:ℝ) - (s₁:ℝ)*(t₁:ℝ) = -1:=by exact_mod_cast h
     rw [hR];norm_num
 have hdet2_sq:((r₂:ℝ)*(w₂:ℝ) - (s₂:ℝ)*(t₂:ℝ))^2=1:=by
   rcases hdet2 with h | h
   · have hR:(r₂:ℝ)*(w₂:ℝ) - (s₂:ℝ)*(t₂:ℝ)=1:=by exact_mod_cast h
     rw [hR];norm_num
   · have hR:(r₂:ℝ)*(w₂:ℝ) - (s₂:ℝ)*(t₂:ℝ) = -1:=by exact_mod_cast h
     rw [hR];norm_num
 have hR1_disc:R₁.disc=3*a^2/(m:ℝ)^2:=by
   dsimp only [R₁,M₁]
   rw [BForm.comp_disc,BForm.comp_disc,hdet1_sq,hdetE1]
   simp only [Q₁,BForm.disc];ring
 have hR2_disc:R₂.disc=12*a^2/(m:ℝ)^2:=by
   dsimp only [R₂,M₂]
   rw [BForm.comp_disc,BForm.comp_disc,hdet2_sq,hdetE2,hm_eq]
   simp only [Q₂,BForm.disc];ring
 have hR_pair:R₁ = ⟨a/(m:ℝ),a/(m:ℝ),a/(m:ℝ)⟩ ∧
     R₂ = ⟨a/(m:ℝ),0,3*(a/(m:ℝ))⟩:=by
   have hα_pos:0< R₁.a:=hR1.1
   have ham2_pos:0< a^2/(m:ℝ)^2:=div_pos (sq_pos_of_pos ha) (sq_pos_of_pos (Nat.cast_pos.mpr hm_pos))
   have hR12_ne:R₁.disc≠R₂.disc:=by
     rw [hR1_disc,hR2_disc]
     have h1:3*a^2/(m:ℝ)^2=3*(a^2/(m:ℝ)^2):=by ring
     have h2:12*a^2/(m:ℝ)^2=12*(a^2/(m:ℝ)^2):=by ring
     linarith
   rcases hwatson R₁ R₂ hR1 hR2 hR_vals with heq | ⟨h1,h2⟩ | ⟨h2,h1⟩
   · exfalso;exact hR12_ne (by rw [heq])
   · have hd1:R₁.disc=3*R₁.a^2:=by rw [h1];simp [BForm.disc];ring
     have hsq:R₁.a^2=(a/(m:ℝ))^2:=by
       rw [hR1_disc] at hd1;field_simp [hmR] at hd1 ⊢;linarith
     have hα_eq:R₁.a=a/(m:ℝ):=by
       nlinarith [div_pos ha (Nat.cast_pos.mpr hm_pos)]
     rw [hα_eq] at h1 h2;exact ⟨h1,h2⟩
   · exfalso
     have hd1:R₁.disc=12*R₁.a^2:=by rw [h1];simp [BForm.disc];ring
     have hd2:R₂.disc=3*R₁.a^2:=by rw [h2];simp [BForm.disc];ring
     have h1':3*a^2/(m:ℝ)^2=3*(a^2/(m:ℝ)^2):=by ring
     have h2':12*a^2/(m:ℝ)^2=12*(a^2/(m:ℝ)^2):=by ring
     linarith [hR1_disc,hR2_disc]
 let k₀:ℤ:=c₂*r₂
 have ha_m_only_k0 : ∀ k:ℤ,
     a/(m:ℝ) ∈ {val:ℝ | ∃ x y:ℤ,Q₂.eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ))
       ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))=val} →
     (m:ℤ)∣ (k - k₀)∨(m:ℤ)∣ (k+k₀):=by
   intro k ⟨u,v,huv⟩
   obtain ⟨x,y,hdiv,hx,hy⟩:=hE2_from k u v
   set d₂:ℤ:=r₂*w₂ - s₂*t₂
   have hd2_sq:d₂*d₂=1:=by rcases hdet2 with h | h<;>simp [d₂,h]
   let x':ℤ:=d₂*(w₂*x - s₂*y)
   let y':ℤ:=d₂*(-t₂*x+r₂*y)
   have hx_eq:r₂*x'+s₂*y'=x:=by
     have:r₂*x'+s₂*y'=(d₂*d₂)*x:=by simp only [x',y',d₂];ring
     rw [this,hd2_sq,one_mul]
   have hy_eq:t₂*x'+w₂*y'=y:=by
     have:t₂*x'+w₂*y'=(d₂*d₂)*y:=by simp only [x',y',d₂];ring
     rw [this,hd2_sq,one_mul]
   have hR2_eval:R₂.evalZ x' y'=a/(m:ℝ):=by
     rw [BForm.evalZ,BForm.comp_eval]
     have hxR:(r₂:ℝ)*(x':ℝ)+(s₂:ℝ)*(y':ℝ)=(x:ℝ):=by exact_mod_cast hx_eq
     have hyR:(t₂:ℝ)*(x':ℝ)+(w₂:ℝ)*(y':ℝ)=(y:ℝ):=by exact_mod_cast hy_eq
     rw [hxR,hyR,BForm.comp_eval,hx,hy];exact huv
   rw [hR_pair.2] at hR2_eval
   have hnorm:(x':ℝ)^2+3*(y':ℝ)^2=1:=by
     simp only [BForm.evalZ,BForm.eval] at hR2_eval
     have ham:0< a/(m:ℝ):=div_pos ha (Nat.cast_pos.mpr hm_pos)
     nlinarith
   have hnormZ:x'^2+3*y'^2=1:=by exact_mod_cast hnorm
   have hy'0:y'=0:=by nlinarith
   have hx'1:x'=1∨x' = -1:=by
     have:x'^2=1:=by rw [hy'0] at hnormZ;linarith
     exact sq_eq_one_iff.mp this
   rw [← hm_eq] at hdiv
   rcases hx'1 with hx' | hx'
   · left
     have hx_r2:x=r₂:=by rw [hx',hy'0] at hx_eq;linarith
     rw [hx_r2] at hdiv
     have:k - k₀ = -(c₂*r₂ - k):=by simp [k₀]
     rw [this];exact dvd_neg.mpr hdiv
   · right
     have hx_r2:x = -r₂:=by rw [hx',hy'0] at hx_eq;linarith
     rw [hx_r2] at hdiv
     have:k+k₀ = -(c₂*(-r₂) - k):=by simp [k₀]
     rw [this];exact dvd_neg.mpr hdiv
 let k₁:ℤ:=c₁*r₁
 let k₂:ℤ:=c₁*s₁
 have hmem_R1 : ∀ u v:ℤ,R₁.evalZ u v=a/(m:ℝ) →
     (m:ℤ)∣ (c₁*(r₁*u+s₁*v) - k₀)∨(m:ℤ)∣ (c₁*(r₁*u+s₁*v)+k₀):=by
   intro u v huv
   apply ha_m_only_k0 (c₁*(r₁*u+s₁*v))
   rw [← hk]
   obtain ⟨u0,v0,hu0,hv0⟩:=hE1_to (r₁*u+s₁*v) (t₁*u+w₁*v)
   refine ⟨u0,v0,?_⟩
   rw [← hu0,← hv0,← BForm.comp_eval]
   have:M₁.eval ((r₁*u+s₁*v:ℤ):ℝ) ((t₁*u+w₁*v:ℤ):ℝ)=R₁.evalZ u v:=by
     simp only [R₁,BForm.evalZ,BForm.comp_eval];push_cast;rfl
   rw [this];exact huv
 have hk1_pm:(m:ℤ)∣ (k₁ - k₀)∨(m:ℤ)∣ (k₁+k₀):=by
   simpa [k₁] using hmem_R1 1 0 (by rw [hR_pair.1];simp [BForm.evalZ,BForm.eval])
 have hk2_pm:(m:ℤ)∣ (k₂ - k₀)∨(m:ℤ)∣ (k₂+k₀):=by
   simpa [k₂] using hmem_R1 0 1 (by rw [hR_pair.1];simp [BForm.evalZ,BForm.eval])
 have hk12_pm:(m:ℤ)∣ (k₁ - k₂ - k₀)∨(m:ℤ)∣ (k₁ - k₂+k₀):=by
   have h1:c₁*(r₁*1+s₁*(-1))=k₁ - k₂:=by simp [k₁,k₂];ring
   rw [← h1]
   exact hmem_R1 1 (-1) (by rw [hR_pair.1];simp [BForm.evalZ,BForm.eval])
 have hsurj : ∃ a1 a2:ℤ,(m:ℤ)∣ (a1*k₁+a2*k₂ - 1):=by
   obtain ⟨x,y,hdiv,_,_⟩:=hE1_from 1 0 0
   set d₁:ℤ:=r₁*w₁ - s₁*t₁
   have hd1_sq:d₁*d₁=1:=by rcases hdet1 with h | h<;>simp [d₁,h]
   let a1:ℤ:=d₁*(w₁*x - s₁*y)
   let a2:ℤ:=d₁*(-t₁*x+r₁*y)
   have hx_eq:r₁*a1+s₁*a2=x:=by
     have:r₁*a1+s₁*a2=(d₁*d₁)*x:=by simp only [a1,a2,d₁];ring
     rw [this,hd1_sq,one_mul]
   refine ⟨a1,a2,?_⟩
   have:a1*k₁+a2*k₂ - 1=c₁*x - 1:=by rw [← hx_eq];simp [k₁,k₂];ring
   rw [this];exact hdiv
 have hm_dvd_3:m∣ 3:=by
   have h3k0:(m:ℤ)∣ (3*k₀):=by
     rcases hk1_pm with h1 | h1<;>rcases hk2_pm with h2 | h2<;>rcases hk12_pm with h3 | h3
     · have h0:(m:ℤ)∣ k₀:=by
         have:=dvd_sub (dvd_sub h1 h2) h3
         simpa [show k₁ - k₀ - (k₂ - k₀) - (k₁ - k₂ - k₀)=k₀ by ring] using this
       exact dvd_mul_of_dvd_right h0 3
     · have h0:(m:ℤ)∣ k₀:=by
         have:=dvd_sub h3 (dvd_sub h1 h2)
         simpa [show k₁ - k₂+k₀ - (k₁ - k₀ - (k₂ - k₀))=k₀ by ring] using this
       exact dvd_mul_of_dvd_right h0 3
     · have h0:(m:ℤ)∣ k₀:=by
         have:=dvd_sub (dvd_sub h1 h2) h3
         have heq:k₁ - k₀ - (k₂+k₀) - (k₁ - k₂ - k₀) = -k₀:=by ring
         rw [heq] at this;exact dvd_neg.mp this
       exact dvd_mul_of_dvd_right h0 3
     · have:=dvd_sub h3 (dvd_sub h1 h2)
       have heq:k₁ - k₂+k₀ - (k₁ - k₀ - (k₂+k₀))=3*k₀:=by ring
       rwa [heq] at this
     · have:=dvd_sub (dvd_sub h1 h2) h3
       have heq:k₁+k₀ - (k₂ - k₀) - (k₁ - k₂ - k₀)=3*k₀:=by ring
       rwa [heq] at this
     · have h0:(m:ℤ)∣ k₀:=by
         have:=dvd_sub (dvd_sub h1 h2) h3
         simpa [show k₁+k₀ - (k₂ - k₀) - (k₁ - k₂+k₀)=k₀ by ring] using this
       exact dvd_mul_of_dvd_right h0 3
     · have h0:(m:ℤ)∣ k₀:=by
         have:=dvd_sub (dvd_sub h1 h2) h3
         simpa [show k₁+k₀ - (k₂+k₀) - (k₁ - k₂ - k₀)=k₀ by ring] using this
       exact dvd_mul_of_dvd_right h0 3
     · have h0:(m:ℤ)∣ k₀:=by
         have:=dvd_sub h3 (dvd_sub h1 h2)
         simpa [show k₁ - k₂+k₀ - (k₁+k₀ - (k₂+k₀))=k₀ by ring] using this
       exact dvd_mul_of_dvd_right h0 3
   obtain ⟨a1,a2,hcomb⟩:=hsurj
   have ht_ex : ∃ t:ℤ,(m:ℤ)∣ (t*k₀ - 1):=by
     rcases hk1_pm with ⟨q1,hq1⟩ | ⟨q1,hq1⟩<;>rcases hk2_pm with ⟨q2,hq2⟩ | ⟨q2,hq2⟩
     · refine ⟨a1+a2,?_⟩
       obtain ⟨q3,hq3⟩:=hcomb
       refine ⟨q3 - a1*q1 - a2*q2,?_⟩;linear_combination hq3 - a1*hq1 - a2*hq2
     · refine ⟨a1 - a2,?_⟩
       obtain ⟨q3,hq3⟩:=hcomb
       refine ⟨q3 - a1*q1 - a2*q2,?_⟩;linear_combination hq3 - a1*hq1 - a2*hq2
     · refine ⟨-a1+a2,?_⟩
       obtain ⟨q3,hq3⟩:=hcomb
       refine ⟨q3 - a1*q1 - a2*q2,?_⟩;linear_combination hq3 - a1*hq1 - a2*hq2
     · refine ⟨-a1 - a2,?_⟩
       obtain ⟨q3,hq3⟩:=hcomb
       refine ⟨q3 - a1*q1 - a2*q2,?_⟩;linear_combination hq3 - a1*hq1 - a2*hq2
   obtain ⟨t,ht⟩:=ht_ex
   have hm3Z:(m:ℤ)∣ 3:=by
     have h1:(m:ℤ)∣ (t*(3*k₀) - 3*(t*k₀ - 1)) :=
       dvd_sub (dvd_mul_of_dvd_right h3k0 t) (dvd_mul_of_dvd_right ht 3)
     simpa [show t*(3*k₀) - 3*(t*k₀ - 1)=3 by ring] using h1
   exact Int.natCast_dvd_natCast.mp hm3Z
 have hm_1_or_3:m=1∨m=3:=by
   have hle:m≤ 3:=Nat.le_of_dvd (by norm_num) hm_dvd_3
   have hm_ne2:m≠2:=by intro h2;rw [h2] at hm_dvd_3;norm_num at hm_dvd_3
   omega
 rcases hm_1_or_3 with hm1 | hm3
 ·
   left
   have h1 : ∃ x y:ℤ,(x:ℝ)+(1:ℤ)*(p₁₁:ℝ)=0∧(y:ℝ)+(1:ℤ)*(p₁₂:ℝ)=0 :=
     (hord1 1).mpr (by simp [m,hm1])
   have h2 : ∃ x y:ℤ,(x:ℝ)+(1:ℤ)*(p₂₁:ℝ)=0∧(y:ℝ)+(1:ℤ)*(p₂₂:ℝ)=0 :=
     (hord2 1).mpr (by simp [m,← hm_eq,hm1])
   obtain ⟨x1,y1,hx1,hy1⟩:=h1
   obtain ⟨x2,y2,hx2,hy2⟩:=h2
   exact ⟨-x1,-y1,-x2,-y2,by push_cast at hx1 ⊢;linarith,by push_cast at hy1 ⊢;linarith,
     by push_cast at hx2 ⊢;linarith,by push_cast at hy2 ⊢;linarith⟩
 ·
   right
   have hp1_int : ∃ u₁ v₁:ℤ,(p₁₁:ℝ)=(u₁:ℝ)/3∧(p₁₂:ℝ)=(v₁:ℝ)/3:=by
     obtain ⟨x,y,hx,hy⟩:=(hord1 3).mpr (by simp [m,hm3])
     exact ⟨-x,-y,by push_cast at hx ⊢;linarith,by push_cast at hy ⊢;linarith⟩
   have hp2_int : ∃ u₂ v₂:ℤ,(p₂₁:ℝ)=(u₂:ℝ)/3∧(p₂₂:ℝ)=(v₂:ℝ)/3:=by
     obtain ⟨x,y,hx,hy⟩:=(hord2 3).mpr (by simp [m,← hm_eq,hm3])
     exact ⟨-x,-y,by push_cast at hx ⊢;linarith,by push_cast at hy ⊢;linarith⟩
   obtain ⟨u₁,v₁,hu₁,hv₁⟩:=hp1_int
   obtain ⟨u₂,v₂,hu₂,hv₂⟩:=hp2_int
   have hk0_not3 : ¬ ((3:ℤ)∣ k₀):=by
     intro hd
     obtain ⟨a1,a2,hcomb⟩:=hsurj
     have hm3Z:(m:ℤ)=3:=by exact_mod_cast hm3
     rw [hm3Z] at hk1_pm hk2_pm hcomb
     have h3k1:(3:ℤ)∣ k₁:=by
       rcases hk1_pm with h | h
       · have:=dvd_add h hd;simpa using this
       · have:=dvd_sub h hd;simpa using this
     have h3k2:(3:ℤ)∣ k₂:=by
       rcases hk2_pm with h | h
       · have:=dvd_add h hd;simpa using this
       · have:=dvd_sub h hd;simpa using this
     have h3_1:(3:ℤ)∣ 1:=by
       have:=dvd_sub (dvd_add (dvd_mul_of_dvd_right h3k1 a1) (dvd_mul_of_dvd_right h3k2 a2)) hcomb
       simp at this
     norm_num at h3_1
   have h_a3_in_k0:a/3 ∈ {val:ℝ | ∃ x y:ℤ,Q₂.eval ((x:ℝ)+(k₀:ℝ)*(p₂₁:ℝ))
       ((y:ℝ)+(k₀:ℝ)*(p₂₂:ℝ))=val}:=by
     obtain ⟨u0,v0,hu0,hv0⟩:=hE2_to r₂ t₂
     refine ⟨u0,v0,?_⟩
     change Q₂.eval ((u0:ℝ)+((c₂*r₂:ℤ):ℝ)*(p₂₁:ℝ))
       ((v0:ℝ)+((c₂*r₂:ℤ):ℝ)*(p₂₂:ℝ))=a/3
     rw [← hu0,← hv0,← BForm.comp_eval]
     have hR2_10:R₂.evalZ 1 0=a/3:=by
       rw [hR_pair.2,hm3];simp [BForm.evalZ,BForm.eval]
     have hM2_eq:M₂.eval (r₂:ℝ) (t₂:ℝ)=R₂.evalZ 1 0:=by
       simp [R₂,BForm.evalZ,BForm.comp_eval]
     rw [hM2_eq];exact hR2_10
   have h_a3_in_1_Q2 : ∃ x y:ℤ,Q₂.eval ((x:ℝ)+(p₂₁:ℝ)) ((y:ℝ)+(p₂₂:ℝ))=a/3:=by
     obtain ⟨x0,y0,hxy0⟩:=h_a3_in_k0
     have hmod:k₀ % 3=1∨k₀ % 3=2:=by omega
     rcases hmod with h1 | h2
     · obtain ⟨q,hq⟩ : ∃ q:ℤ,k₀=1+3*q:=⟨k₀/3,by omega⟩
       refine ⟨x0+q*u₂,y0+q*v₂,?_⟩
       rw [hu₂,hv₂] at hxy0 ⊢
       have hx':((x0+q*u₂:ℤ):ℝ)+(u₂:ℝ)/3=(x0:ℝ)+(k₀:ℝ)*((u₂:ℝ)/3):=by
         rw [hq];push_cast;ring
       have hy':((y0+q*v₂:ℤ):ℝ)+(v₂:ℝ)/3=(y0:ℝ)+(k₀:ℝ)*((v₂:ℝ)/3):=by
         rw [hq];push_cast;ring
       rw [hx',hy'];exact hxy0
     · obtain ⟨q,hq⟩ : ∃ q:ℤ,k₀ = -1+3*q:=⟨k₀/3+1,by omega⟩
       refine ⟨-(x0+q*u₂),-(y0+q*v₂),?_⟩
       rw [hu₂,hv₂] at hxy0 ⊢
       have hx':((-(x0+q*u₂):ℤ):ℝ)+(u₂:ℝ)/3 = -((x0:ℝ)+(k₀:ℝ)*((u₂:ℝ)/3)):=by
         rw [hq];push_cast;ring
       have hy':((-(y0+q*v₂):ℤ):ℝ)+(v₂:ℝ)/3 = -((y0:ℝ)+(k₀:ℝ)*((v₂:ℝ)/3)):=by
         rw [hq];push_cast;ring
       rw [hx',hy']
       have hneg : ∀ u v:ℝ,Q₂.eval (-u) (-v)=Q₂.eval u v:=fun u v=>by
         simp only [Q₂,BForm.eval];ring
       rw [hneg];exact hxy0
   have h_a3_in_1_Q1 : ∃ x y:ℤ,Q₁.eval ((x:ℝ)+(p₁₁:ℝ)) ((y:ℝ)+(p₁₂:ℝ))=a/3:=by
     have hmem:a/3 ∈ {val:ℝ | ∃ x y:ℤ,Q₂.eval ((x:ℝ)+(1:ℤ)*(p₂₁:ℝ))
         ((y:ℝ)+(1:ℤ)*(p₂₂:ℝ))=val}:=by
       obtain ⟨x,y,hxy⟩:=h_a3_in_1_Q2;exact ⟨x,y,by simpa using hxy⟩
     rw [← hk 1] at hmem
     obtain ⟨x,y,hxy⟩:=hmem
     exact ⟨x,y,by simpa using hxy⟩
   obtain ⟨x1,y1,hxy1⟩:=h_a3_in_1_Q1
   let r1:ℤ:=3*x1+u₁
   let s1:ℤ:=3*y1+v₁
   have hq1_eq3:r1^2+r1*s1+s1^2=3:=by
     rw [hu₁,hv₁] at hxy1
     have hR:(r1:ℝ)^2+(r1:ℝ)*(s1:ℝ)+(s1:ℝ)^2=3:=by
       simp only [Q₁,BForm.eval,r1,s1] at hxy1 ⊢;push_cast;nlinarith
     exact_mod_cast hR
   have hr1_bd1 : -2≤ r1:=by nlinarith [sq_nonneg (2*s1+r1)]
   have hr1_bd2:r1≤ 2:=by nlinarith [sq_nonneg (2*s1+r1)]
   have hs1_bd1 : -2≤ s1:=by nlinarith [sq_nonneg (2*r1+s1)]
   have hs1_bd2:s1≤ 2:=by nlinarith [sq_nonneg (2*r1+s1)]
   have h_p1_form : ∃(sg₁ k₁₁ k₁₂:ℤ),(sg₁=1∨sg₁ = -1) ∧
       (p₁₁:ℝ)=(k₁₁:ℝ)+(sg₁:ℝ)*(-1/3:ℝ) ∧
       (p₁₂:ℝ)=(k₁₂:ℝ)+(sg₁:ℝ)*(-1/3:ℝ):=by
     have hmod1:(r1 % 3=1∧s1 % 3=1)∨(r1 % 3=2∧s1 % 3=2):=by
       interval_cases r1<;>interval_cases s1<;>(try norm_num at hq1_eq3)<;>norm_num
     rcases hmod1 with ⟨hr,hs⟩ | ⟨hr,hs⟩
     · refine ⟨-1,(u₁ - 1)/3,(v₁ - 1)/3,Or.inr rfl,?_,?_⟩
       · rw [hu₁];have:u₁=3*((u₁ - 1)/3)+1:=by omega
         have hR:(u₁:ℝ)=3*(((u₁ - 1)/3:ℤ):ℝ)+1:=by exact_mod_cast this
         rw [hR];push_cast;ring
       · rw [hv₁];have:v₁=3*((v₁ - 1)/3)+1:=by omega
         have hR:(v₁:ℝ)=3*(((v₁ - 1)/3:ℤ):ℝ)+1:=by exact_mod_cast this
         rw [hR];push_cast;ring
     · refine ⟨1,(u₁+1)/3,(v₁+1)/3,Or.inl rfl,?_,?_⟩
       · rw [hu₁];have:u₁=3*((u₁+1)/3) - 1:=by omega
         have hR:(u₁:ℝ)=3*(((u₁+1)/3:ℤ):ℝ) - 1:=by exact_mod_cast this
         rw [hR];push_cast;ring
       · rw [hv₁];have:v₁=3*((v₁+1)/3) - 1:=by omega
         have hR:(v₁:ℝ)=3*(((v₁+1)/3:ℤ):ℝ) - 1:=by exact_mod_cast this
         rw [hR];push_cast;ring
   obtain ⟨x2,y2,hxy2⟩:=h_a3_in_1_Q2
   let r2:ℤ:=3*x2+u₂
   let s2:ℤ:=3*y2+v₂
   have hq2_eq3:r2^2+3*s2^2=3:=by
     rw [hu₂,hv₂] at hxy2
     have hR:(r2:ℝ)^2+3*(s2:ℝ)^2=3:=by
       simp only [Q₂,BForm.eval,r2,s2] at hxy2 ⊢;push_cast;nlinarith
     exact_mod_cast hR
   have hr2_0:r2=0:=by
     by_cases hs20:s2=0
     · exfalso
       have hr2_sq3:r2^2=3:=by rw [hs20] at hq2_eq3;linarith
       have h1 : -2≤ r2:=by nlinarith
       have h2:r2≤ 2:=by nlinarith
       interval_cases r2<;>norm_num at hr2_sq3
     · have hs2_ge1:1≤ s2^2:=by
         have:=Int.one_le_abs hs20
         nlinarith [sq_abs s2]
       nlinarith
   have hs2_pm:s2=1∨s2 = -1:=by
     have:s2^2=1:=by nlinarith
     exact sq_eq_one_iff.mp this
   have h_p2_form : ∃(sg₂ k₂₁ k₂₂:ℤ),(sg₂=1∨sg₂ = -1) ∧
       (p₂₁:ℝ)=(k₂₁:ℝ)∧(p₂₂:ℝ)=(k₂₂:ℝ)+(sg₂:ℝ)*(-1/3:ℝ):=by
     have hu2_eq:u₂=3*(-x2):=by omega
     have hp21:(p₂₁:ℝ)=((-x2:ℤ):ℝ):=by
       rw [hu₂,hu2_eq];push_cast;ring
     rcases hs2_pm with hs | hs
     · refine ⟨-1,-x2,-y2,Or.inr rfl,hp21,?_⟩
       rw [hv₂];have:v₂=3*(-y2)+1:=by omega
       have hR:(v₂:ℝ)=3*((-y2:ℤ):ℝ)+1:=by exact_mod_cast this
       rw [hR];push_cast;ring
     · refine ⟨1,-x2,-y2,Or.inl rfl,hp21,?_⟩
       rw [hv₂];have:v₂=3*(-y2) - 1:=by omega
       have hR:(v₂:ℝ)=3*((-y2:ℤ):ℝ) - 1:=by exact_mod_cast this
       rw [hR];push_cast;ring
   obtain ⟨sg₁,k₁₁,k₁₂,hsg1,hp11',hp12'⟩:=h_p1_form
   obtain ⟨sg₂,k₂₁,k₂₂,hsg2,hp21',hp22'⟩:=h_p2_form
   exact ⟨sg₁,sg₂,k₁₁,k₁₂,k₂₁,k₂₂,hsg1,hsg2,hp11',hp12',hp21',hp22'⟩
end IrrationalLattices.GaussShifts

namespace IrrationalLattices.Binary
structure BinForm where
 a:ℝ
 b:ℝ
 c:ℝ
lemma BinForm.mk_eq {f g:BinForm} (ha:f.a=g.a) (hb:f.b=g.b) (hc:f.c=g.c):f=g:=by
 cases f;cases g;simp only [mk.injEq];exact ⟨ha,hb,hc⟩
def BinForm.eval (f:BinForm) (x y:ℤ):ℝ :=
 f.a*(x:ℝ)^2+f.b*(x:ℝ)*(y:ℝ)+f.c*(y:ℝ)^2
def BinForm.disc (f:BinForm):ℝ :=
 4*f.a*f.c - f.b^2
def BinForm.PosDef (f:BinForm):Prop :=
 0< f.a∧0< f.disc
def BinForm.Reduced (f:BinForm):Prop :=
 0< f.a∧0≤ f.b∧f.b≤ f.a∧f.a≤ f.c
def BinForm.values (f:BinForm):Set ℝ :=
 {r | ∃ x y:ℤ,(x≠0∨y≠0)∧f.eval x y=r}
def BinForm.applyGL (f:BinForm) (p q r s:ℤ):BinForm where
 a:=f.eval p r
 b:=2*f.a*(p:ℝ)*(q:ℝ)+f.b*((p:ℝ)*(s:ℝ)+(q:ℝ)*(r:ℝ)) +
      2*f.c*(r:ℝ)*(s:ℝ)
 c:=f.eval q s
def BinForm.Equiv (f g:BinForm):Prop :=
 ∃ p q r s:ℤ,(p*s - q*r=1∨p*s - q*r = -1)∧g=f.applyGL p q r s
lemma BinForm.applyGL_eval (f:BinForm) (p q r s x y:ℤ) :
   (f.applyGL p q r s).eval x y=f.eval (p*x+q*y) (r*x+s*y):=by
 simp only [BinForm.applyGL,BinForm.eval,Int.cast_add,Int.cast_mul]
 ring
lemma BinForm.equiv_symm {f g:BinForm} (h:f.Equiv g):g.Equiv f:=by
 obtain ⟨p,q,r,s,hdet,rfl⟩:=h
 rcases hdet with hd | hd
 · refine ⟨s,-q,-r,p,Or.inl (by linarith),?_⟩
   have hdR:(p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ)=1:=by exact_mod_cast hd
   apply BinForm.mk_eq<;>simp only [BinForm.applyGL,BinForm.eval,Int.cast_neg]
   · linear_combination -f.a*((p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ)+1)*hdR
   · linear_combination -f.b*((p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ)+1)*hdR
   · linear_combination -f.c*((p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ)+1)*hdR
 · refine ⟨-s,q,r,-p,Or.inr (by linarith),?_⟩
   have hdR:(p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ) = -1:=by exact_mod_cast hd
   apply BinForm.mk_eq<;>simp only [BinForm.applyGL,BinForm.eval,Int.cast_neg]
   · linear_combination -f.a*((p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ) - 1)*hdR
   · linear_combination -f.b*((p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ) - 1)*hdR
   · linear_combination -f.c*((p:ℝ)*(s:ℝ) - (q:ℝ)*(r:ℝ) - 1)*hdR
lemma BinForm.reduced_ge_of_abs_y_ge_two {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hy:2≤ |y|):4*f.c - f.a≤ f.eval x y:=by
 obtain ⟨ha,hb0,hba,hac⟩:=hf
 have hy2:(4:ℝ)≤ (y:ℝ)^2:=by
   have:(2:ℝ)≤ |(y:ℝ)|:=by exact_mod_cast hy
   nlinarith [sq_abs (y:ℝ)]
 have hsq:0≤ (2*f.a*(x:ℝ)+f.b*(y:ℝ))^2:=sq_nonneg _
 have hid:4*f.a*f.eval x y =
     (2*f.a*(x:ℝ)+f.b*(y:ℝ))^2+(4*f.a*f.c - f.b^2)*(y:ℝ)^2:=by
   simp only [BinForm.eval];ring
 have hdisc:4*f.a*f.c - f.a^2≤ 4*f.a*f.c - f.b^2:=by nlinarith
 have hpos:0≤ 4*f.a*f.c - f.a^2:=by nlinarith
 have hmul:4*f.a*(4*f.c - f.a)≤ 4*f.a*f.eval x y:=by
   nlinarith
 nlinarith
lemma BinForm.reduced_y_abs_one_ge {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hy : |y| = 1):f.c≤ f.eval x y:=by
 obtain ⟨ha,hb0,hba,hac⟩:=hf
 rcases abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp hy with rfl | rfl
 · simp only [BinForm.eval,Int.cast_one,one_pow,mul_one]
   have hx:(x:ℝ)^2 - |(x:ℝ)| ≥ 0:=by
     rcases le_or_gt 0 x with h | h
     · have h0:(0:ℝ)≤ (x:ℝ):=by exact_mod_cast h
       rw [abs_of_nonneg h0]
       rcases eq_or_lt_of_le h with rfl | hpos
       · simp
       · have h1:(1:ℝ)≤ (x:ℝ):=by exact_mod_cast (show 1≤ x by omega)
         nlinarith
     · have h0:(x:ℝ)< 0:=by exact_mod_cast h
       rw [abs_of_neg h0]
       have h1:(x:ℝ)≤ -1:=by exact_mod_cast (show x≤ -1 by omega)
       nlinarith
   have hbx : -(f.b * |(x:ℝ)|)≤ f.b*(x:ℝ):=by
     have:=neg_abs_le (x:ℝ)
     nlinarith
   nlinarith
 · simp only [BinForm.eval,Int.cast_neg,Int.cast_one,neg_sq,one_pow,mul_one,mul_neg]
   have hx:(x:ℝ)^2 - |(x:ℝ)| ≥ 0:=by
     rcases le_or_gt 0 x with h | h
     · have h0:(0:ℝ)≤ (x:ℝ):=by exact_mod_cast h
       rw [abs_of_nonneg h0]
       rcases eq_or_lt_of_le h with rfl | hpos
       · simp
       · have h1:(1:ℝ)≤ (x:ℝ):=by exact_mod_cast (show 1≤ x by omega)
         nlinarith
     · have h0:(x:ℝ)< 0:=by exact_mod_cast h
       rw [abs_of_neg h0]
       have h1:(x:ℝ)≤ -1:=by exact_mod_cast (show x≤ -1 by omega)
       nlinarith
   have hbx:f.b*(x:ℝ)≤ f.b * |(x:ℝ)|:=by
     have:=le_abs_self (x:ℝ)
     nlinarith
   nlinarith
lemma BinForm.reduced_ge_c_of_y_ne_zero {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hy:y≠0):f.c≤ f.eval x y:=by
 have hy1:1≤ |y|:=Int.one_le_abs hy
 rcases eq_or_lt_of_le hy1 with h1 | h2
 · exact BinForm.reduced_y_abs_one_ge hf h1.symm
 · have hge:=BinForm.reduced_ge_of_abs_y_ge_two hf (x:=x) (by omega:2≤ |y|)
   obtain ⟨ha,_,_,hac⟩:=hf
   linarith
lemma BinForm.reduced_ge_a {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hxy:x≠0∨y≠0):f.a≤ f.eval x y:=by
 by_cases hy:y=0
 · subst hy
   have hx:x≠0:=hxy.resolve_right (by simp)
   have hx1:(1:ℝ)≤ (x:ℝ)^2:=by
     have:(1:ℝ)≤ |(x:ℝ)|:=by exact_mod_cast Int.one_le_abs hx
     nlinarith [sq_abs (x:ℝ)]
   simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero]
   nlinarith [hf.1]
 · exact hf.2.2.2.trans (BinForm.reduced_ge_c_of_y_ne_zero hf hy)
lemma BinForm.reduced_y_one_x_ge_two {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hy : |y| = 1) (hx:2≤ |x|):f.c+4*f.a - 2*f.b≤ f.eval x y:=by
 obtain ⟨ha,hb0,hba,hac⟩:=hf
 have hxR:(2:ℝ)≤ |(x:ℝ)|:=by exact_mod_cast hx
 have hsq:(x:ℝ)^2 = |(x:ℝ)|^2:=(sq_abs (x:ℝ)).symm
 have hxy_abs : |(x:ℝ)*(y:ℝ)| = |(x:ℝ)|:=by
   rw [abs_mul,show |(y:ℝ)| = 1 from by exact_mod_cast hy,mul_one]
 have hy2:(y:ℝ)^2=1:=by
   rw [← sq_abs,show |(y:ℝ)| = 1 from by exact_mod_cast hy];norm_num
 have hprod : -|(x:ℝ)| ≤ (x:ℝ)*(y:ℝ):=by
   have:=neg_abs_le ((x:ℝ)*(y:ℝ))
   linarith [hxy_abs]
 have hmain:f.a*(|(x:ℝ)|^2 - 4)≥f.b*(|(x:ℝ)| - 2):=by
   have:(|(x:ℝ)| - 2)*(f.a*(|(x:ℝ)| + 2) - f.b)≥0 :=
     mul_nonneg (by linarith) (by nlinarith)
   linarith
 simp only [BinForm.eval]
 nlinarith
lemma BinForm.reduced_y_one_x_ge_three {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hy : |y| = 1) (hx:3≤ |x|):f.c+9*f.a - 3*f.b≤ f.eval x y:=by
 obtain ⟨ha,hb0,hba,hac⟩:=hf
 have hxR:(3:ℝ)≤ |(x:ℝ)|:=by exact_mod_cast hx
 have hsq:(x:ℝ)^2 = |(x:ℝ)|^2:=(sq_abs (x:ℝ)).symm
 have hxy_abs : |(x:ℝ)*(y:ℝ)| = |(x:ℝ)|:=by
   rw [abs_mul,show |(y:ℝ)| = 1 from by exact_mod_cast hy,mul_one]
 have hy2:(y:ℝ)^2=1:=by
   rw [← sq_abs,show |(y:ℝ)| = 1 from by exact_mod_cast hy];norm_num
 have hprod : -|(x:ℝ)| ≤ (x:ℝ)*(y:ℝ):=by
   have:=neg_abs_le ((x:ℝ)*(y:ℝ))
   linarith [hxy_abs]
 have hmain:f.a*(|(x:ℝ)|^2 - 9)≥f.b*(|(x:ℝ)| - 3):=by
   have:(|(x:ℝ)| - 3)*(f.a*(|(x:ℝ)| + 3) - f.b)≥0 :=
     mul_nonneg (by linarith) (by nlinarith)
   linarith
 simp only [BinForm.eval]
 nlinarith
lemma BinForm.reduced_small_values {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hxy:x≠0∨y≠0) (h1:f.eval x y< 4*f.c - f.a)
   (h2:f.eval x y< f.c+4*f.a - 2*f.b) :
   (∃ k:ℕ,1≤ k∧f.eval x y=(k:ℝ)^2*f.a) ∨
     f.eval x y=f.c∨f.eval x y=f.c+f.a - f.b∨f.eval x y=f.c+f.a+f.b:=by
 by_cases hy0:y=0
 · subst hy0
   have hx:x≠0:=hxy.resolve_right (by simp)
   left
   refine ⟨x.natAbs,by omega,?_⟩
   simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero]
   have:((x.natAbs:ℝ)^2)=(x:ℝ)^2:=by
     rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (x:ℝ)
   rw [this];ring
 · have hy1 : |y| = 1:=by
     by_contra hne
     have hy0':1≤ |y|:=Int.one_le_abs hy0
     have hge:2≤ |y|:=by omega
     linarith [BinForm.reduced_ge_of_abs_y_ge_two hf (x:=x) hge]
   have hxlt : |x| ≤ 1:=by
     by_contra hge
     linarith [BinForm.reduced_y_one_x_ge_two hf hy1 (by omega:2≤ |x|)]
   right
   rcases abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp hy1 with rfl | rfl
   · have hxb:=abs_le.mp hxlt
     have:x = -1∨x=0∨x=1:=by omega
     rcases this with rfl | rfl | rfl
     · right;left;simp [BinForm.eval];ring
     · left;simp [BinForm.eval]
     · right;right;simp [BinForm.eval];ring
   · have hxb:=abs_le.mp hxlt
     have:x = -1∨x=0∨x=1:=by omega
     rcases this with rfl | rfl | rfl
     · right;right;simp [BinForm.eval];ring
     · left;simp [BinForm.eval]
     · right;left;simp [BinForm.eval];ring
lemma no_two_sq_in_len_two {L:ℝ} {k m:ℕ} (hk:1≤ k) (hm:1≤ m)
   (h1:L< (k:ℝ)^2) (h2:(k:ℝ)^2< L+2)
   (h3:L< (m:ℝ)^2) (h4:(m:ℝ)^2< L+2):k=m:=by
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have:(k:ℝ)+1≤ (m:ℝ):=by exact_mod_cast hlt
   have hkR:(1:ℝ)≤ (k:ℝ):=by exact_mod_cast hk
   nlinarith
 · have:(m:ℝ)+1≤ (k:ℝ):=by exact_mod_cast hgt
   have hmR:(1:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
   nlinarith
lemma no_sq_in_gap_five {k m:ℕ} (hk:2≤ k)
   (h1:(k:ℝ)^2< (m:ℝ)^2) (h2:(m:ℝ)^2< (k:ℝ)^2+5):False:=by
 have hlt:k< m:=by
   by_contra hle
   push Not at hle
   have:(m:ℝ)≤ (k:ℝ):=by exact_mod_cast hle
   nlinarith
 have hm:(k:ℝ)+1≤ (m:ℝ):=by exact_mod_cast hlt
 have hkR:(2:ℝ)≤ (k:ℝ):=by exact_mod_cast hk
 nlinarith
lemma BinForm.reduced_a_eq {f g:BinForm} (hf:f.Reduced) (hg:g.Reduced)
   (hval:f.values=g.values):f.a=g.a:=by
 have hfa:f.a ∈ g.values:=by
   rw [← hval];exact ⟨1,0,Or.inl one_ne_zero,by simp [BinForm.eval]⟩
 have hga:g.a ∈ f.values:=by
   rw [hval];exact ⟨1,0,Or.inl one_ne_zero,by simp [BinForm.eval]⟩
 obtain ⟨x,y,hxy,hx⟩:=hfa
 obtain ⟨u,v,huv,hu⟩:=hga
 linarith [BinForm.reduced_ge_a hg hxy,BinForm.reduced_ge_a hf huv]
lemma hex_not_five (x y:ℤ):x^2+x*y+y^2≠5:=by
 intro h
 have hy:y^2≤ 6:=by nlinarith [sq_nonneg (2*x+y)]
 have hx:x^2≤ 6:=by nlinarith [sq_nonneg (x+2*y)]
 have hy1 : -2≤ y:=by nlinarith
 have hy2:y≤ 2:=by nlinarith
 have hx1 : -2≤ x:=by nlinarith
 have hx2:x≤ 2:=by nlinarith
 interval_cases x<;>interval_cases y<;>norm_num at h
lemma sq_sum_not_seven (x y:ℤ):x^2+y^2≠7:=by
 intro h
 have hy1 : -2≤ y:=by nlinarith
 have hy2:y≤ 2:=by nlinarith
 have hx1 : -2≤ x:=by nlinarith
 have hx2:x≤ 2:=by nlinarith
 interval_cases x<;>interval_cases y<;>norm_num at h
lemma form212_not_fourteen (x y:ℤ):2*x^2+x*y+2*y^2≠14:=by
 intro h
 have hy:15*y^2≤ 112:=by nlinarith [sq_nonneg (4*x+y)]
 have hx:15*x^2≤ 112:=by nlinarith [sq_nonneg (x+4*y)]
 have hy1 : -2≤ y:=by nlinarith
 have hy2:y≤ 2:=by nlinarith
 have hx1 : -2≤ x:=by nlinarith
 have hx2:x≤ 2:=by nlinarith
 interval_cases x<;>interval_cases y<;>norm_num at h
lemma BinForm.reduced_medium_values {f:BinForm} (hf:f.Reduced) {x y:ℤ}
   (hxy:x≠0∨y≠0) (h1:f.eval x y< 4*f.c - f.a)
   (h2:f.eval x y< f.c+9*f.a - 3*f.b) :
   (∃ k:ℕ,1≤ k∧f.eval x y=(k:ℝ)^2*f.a) ∨
     f.eval x y=f.c∨f.eval x y=f.c+f.a - f.b∨f.eval x y=f.c+f.a+f.b ∨
     f.eval x y=f.c+4*f.a - 2*f.b∨f.eval x y=f.c+4*f.a+2*f.b:=by
 by_cases hy0:y=0
 · subst hy0
   have hx:x≠0:=hxy.resolve_right (by simp)
   left
   refine ⟨x.natAbs,by omega,?_⟩
   simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero]
   have:((x.natAbs:ℝ)^2)=(x:ℝ)^2:=by
     rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (x:ℝ)
   rw [this];ring
 · have hy1 : |y| = 1:=by
     by_contra hne
     have hy0':1≤ |y|:=Int.one_le_abs hy0
     linarith [BinForm.reduced_ge_of_abs_y_ge_two hf (x:=x) (by omega:2≤ |y|)]
   have hxle : |x| ≤ 2:=by
     by_contra hge
     linarith [BinForm.reduced_y_one_x_ge_three hf hy1 (by omega:3≤ |x|)]
   right
   rcases abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp hy1 with rfl | rfl
   · have hxb:=abs_le.mp hxle
     have:x = -2∨x = -1∨x=0∨x=1∨x=2:=by omega
     rcases this with rfl | rfl | rfl | rfl | rfl
     · right;right;right;left;simp [BinForm.eval];ring
     · right;left;simp [BinForm.eval];ring
     · left;simp [BinForm.eval]
     · right;right;left;simp [BinForm.eval];ring
     · right;right;right;right;simp [BinForm.eval];ring
   · have hxb:=abs_le.mp hxle
     have:x = -2∨x = -1∨x=0∨x=1∨x=2:=by omega
     rcases this with rfl | rfl | rfl | rfl | rfl
     · right;right;right;right;simp [BinForm.eval];ring
     · right;right;left;simp [BinForm.eval];ring
     · left;simp [BinForm.eval]
     · right;left;simp [BinForm.eval];ring
     · right;right;right;left;simp [BinForm.eval];ring
lemma watson_reduced_same_c_lt_b {f g:BinForm} (hf:f.Reduced) (hg:g.Reduced)
   (hval:f.values=g.values) (ha:f.a=g.a) (hc:f.c=g.c) (hblt:f.b< g.b):False:=by
 have ⟨ha_pos,hfb0,hfba,hfac⟩:=hf
 have ⟨_,hgb0,hgba,hgac⟩:=hg
 by_cases hba:g.b< g.a
 ·
   have hmem1:f.c+f.a - g.b ∈ f.values:=by
     rw [hval]
     refine ⟨-1,1,Or.inr one_ne_zero,?_⟩
     simp [BinForm.eval,ha,hc];ring
   obtain ⟨x,y,hxy,hxy_eq⟩:=hmem1
   have hsmall:=BinForm.reduced_small_values hf hxy
     (by linarith) (by linarith)
   rcases hsmall with ⟨k,hk1,hkeq⟩ | heq | heq | heq
   ·
     have hk2:2≤ k:=by
       by_contra hlt
       have hk1':k=1:=by omega
       subst hk1';simp at hkeq;linarith
     have hca_lt:f.a< f.c:=by
       by_contra hle
       have hce:f.c=f.a:=by linarith
       have hkR:(2:ℝ)≤ (k:ℝ):=by exact_mod_cast hk2
       have hksq:(4:ℝ)≤ (k:ℝ)^2:=by nlinarith
       nlinarith
     have hmem2:f.c+f.a+g.b ∈ f.values:=by
       rw [hval]
       refine ⟨1,1,Or.inr one_ne_zero,?_⟩
       simp [BinForm.eval,ha,hc];ring
     obtain ⟨u,v,huv,huv_eq⟩:=hmem2
     have hsmall2:=BinForm.reduced_small_values hf huv (by linarith) (by linarith)
     rcases hsmall2 with ⟨m,hm1,hmeq⟩ | heq | heq | heq
     ·
       have hlt1:(k:ℝ)^2< (m:ℝ)^2:=by nlinarith
       have hlt2:(m:ℝ)^2< (k:ℝ)^2+5:=by nlinarith
       exact no_sq_in_gap_five hk2 hlt1 hlt2
     · linarith
     · linarith
     · linarith
   · linarith
   · linarith
   · linarith
 ·
   have hgb_eq:g.b=f.a:=by linarith
   by_cases hca:f.c=f.a
   · have hmem:2*f.a - f.b ∈ g.values:=by
       rw [← hval]
       refine ⟨-1,1,Or.inr one_ne_zero,?_⟩
       simp [BinForm.eval,hca];ring
     obtain ⟨x,y,hxy,hxy_eq⟩:=hmem
     have hsmall:=BinForm.reduced_small_values hg hxy (by linarith) (by linarith)
     rcases hsmall with ⟨k,hk1,hkeq⟩ | heq | heq | heq
     · have hk2:2≤ k:=by
         by_contra hlt
         have hk1':k=1:=by omega
         subst hk1';simp at hkeq;linarith
       have hkR:(2:ℝ)≤ (k:ℝ):=by exact_mod_cast hk2
       have hksq:(4:ℝ)≤ (k:ℝ)^2:=by nlinarith
       nlinarith
     · linarith
     · linarith
     · linarith
   · have hca_lt:f.a< f.c:=lt_of_le_of_ne hfac (Ne.symm hca)
     have check_in_g : ∀ val:ℝ,val ∈ g.values→ f.c< val→ val< f.c+2*f.a →
         ∃ k:ℕ,1≤ k∧val=(k:ℝ)^2*f.a:=by
       intro val ⟨x,y,hxy,hxy_eq⟩ hlo hhi
       have hsmall:=BinForm.reduced_small_values hg hxy (by linarith) (by linarith)
       rcases hsmall with ⟨k,hk1,hkeq⟩ | heq | heq | heq
       · exact ⟨k,hk1,by rw [ha];linarith⟩
       · linarith
       · linarith
       · linarith
     have h1:f.c+f.a - f.b ∈ g.values:=by
       rw [← hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval];ring⟩
     have h2:f.c+f.a+f.b ∈ g.values:=by
       rw [← hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval];ring⟩
     obtain ⟨k1,hk1,hkeq1⟩:=check_in_g _ h1 (by linarith) (by linarith)
     obtain ⟨k2,hk2,hkeq2⟩:=check_in_g _ h2 (by linarith) (by linarith)
     have hk12:k1=k2:=no_two_sq_in_len_two hk1 hk2
       (L:=f.c/f.a)
       (by rw [div_lt_iff₀ ha_pos];linarith)
       (by have hdiv:f.c/f.a+2=(f.c+2*f.a)/f.a:=by field_simp
           rw [hdiv,lt_div_iff₀ ha_pos];linarith)
       (by rw [div_lt_iff₀ ha_pos];linarith)
       (by have hdiv:f.c/f.a+2=(f.c+2*f.a)/f.a:=by field_simp
           rw [hdiv,lt_div_iff₀ ha_pos];linarith)
     subst hk12
     have hfb_zero:f.b=0:=by linarith
     have hk1_ge2:2≤ k1:=by
       by_contra hlt
       have:k1=1:=by omega
       subst this;simp at hkeq1;linarith
     have hmem3:f.c+4*f.a ∈ g.values:=by
       rw [← hval]
       refine ⟨2,1,Or.inr one_ne_zero,?_⟩
       simp [BinForm.eval,hfb_zero];ring
     obtain ⟨x,y,hxy,hxy_eq⟩:=hmem3
     have hk1R:(2:ℝ)≤ (k1:ℝ):=by exact_mod_cast hk1_ge2
     have hk1sq:(4:ℝ)≤ (k1:ℝ)^2:=by nlinarith
     have hmed:=BinForm.reduced_medium_values hg hxy (by nlinarith) (by linarith)
     rcases hmed with ⟨m,hm1,hmeq⟩ | heq | heq | heq | heq | heq
     · rw [← ha] at hmeq
       exact no_sq_in_gap_five hk1_ge2 (m:=m) (by nlinarith) (by nlinarith)
     · linarith
     · linarith
     · linarith
     · linarith
     · linarith
set_option maxHeartbeats 800000 in
lemma watson_reduced_lt_c {f g:BinForm} (hf:f.Reduced) (hg:g.Reduced)
   (hval:f.values=g.values) (ha:f.a=g.a) (hclt:f.c< g.c) :
   f = ⟨f.a,f.a,f.a⟩ ∧ g = ⟨f.a,0,3*f.a⟩:=by
 have ⟨ha_pos,hfb0,hfba,hfac⟩:=hf
 have ⟨_,hgb0,hgba,hgac⟩:=hg
 have hfc_in_g:f.c ∈ g.values:=by
   rw [← hval];exact ⟨0,1,Or.inr one_ne_zero,by simp [BinForm.eval]⟩
 obtain ⟨x0,y0,hxy0,hfc_eq⟩:=hfc_in_g
 have hy0:y0=0:=by
   by_contra hne
   linarith [BinForm.reduced_ge_c_of_y_ne_zero hg (x:=x0) hne]
 subst hy0
 have hx0:x0≠0:=hxy0.resolve_right (by simp)
 set k:=x0.natAbs with hk_def
 have hk1:1≤ k:=by omega
 have hfc_sq:f.c=(k:ℝ)^2*f.a:=by
   simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at hfc_eq
   have:((k:ℝ)^2)=(x0:ℝ)^2:=by
     rw [hk_def,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (x0:ℝ)
   rw [← this,← ha] at hfc_eq;linarith
 by_cases hk1_eq:k=1
 ·
   rw [hk1_eq] at hfc_sq
   simp only [Nat.cast_one,one_pow,one_mul] at hfc_sq
   by_cases hfba_eq:f.b=f.a
   ·
     have h3a:3*f.a ∈ g.values:=by
       rw [← hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,hfc_sq,hfba_eq];ring⟩
     have hgc_le:g.c≤ 3*f.a:=by
       obtain ⟨u,v,huv,huv_eq⟩:=h3a
       by_cases hv:v=0
       · subst hv
         simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at huv_eq
         have:(u:ℝ)^2=3:=by nlinarith
         have hu2:u^2=3:=by exact_mod_cast this
         have hub1 : -2≤ u:=by nlinarith
         have hub2:u≤ 2:=by nlinarith
         interval_cases u<;>norm_num at hu2
       · linarith [BinForm.reduced_ge_c_of_y_ne_zero hg (x:=u) hv]
     have hhex_lt4 : ∀ u v:ℤ,u≠0∨v≠0→ f.eval u v< 4*f.a →
         f.eval u v=f.a∨f.eval u v=3*f.a:=by
       intro u v huv hlt4
       have hid:4*(f.eval u v)=f.a*((2*(u:ℝ)+(v:ℝ))^2+3*(v:ℝ)^2):=by
         simp only [BinForm.eval,hfc_sq,hfba_eq];ring
       have hlt16:(2*(u:ℝ)+(v:ℝ))^2+3*(v:ℝ)^2< 16:=by nlinarith
       have hv2:(v:ℝ)^2< 6:=by nlinarith [sq_nonneg (2*(u:ℝ)+(v:ℝ))]
       have hvb1 : -2≤ v:=by
         by_contra h;have:(v:ℝ)≤ -3:=by exact_mod_cast (show v≤ -3 by omega)
         nlinarith
       have hvb2:v≤ 2:=by
         by_contra h;have:(3:ℝ)≤ (v:ℝ):=by exact_mod_cast (show 3≤ v by omega)
         nlinarith
       have hid2:4*(f.eval u v)=f.a*((2*(v:ℝ)+(u:ℝ))^2+3*(u:ℝ)^2):=by
         simp only [BinForm.eval,hfc_sq,hfba_eq];ring
       have hu2:(u:ℝ)^2< 6:=by nlinarith [sq_nonneg (2*(v:ℝ)+(u:ℝ))]
       have hub1 : -2≤ u:=by
         by_contra h;have:(u:ℝ)≤ -3:=by exact_mod_cast (show u≤ -3 by omega)
         nlinarith
       have hub2:u≤ 2:=by
         by_contra h;have:(3:ℝ)≤ (u:ℝ):=by exact_mod_cast (show 3≤ u by omega)
         nlinarith
       interval_cases u<;>interval_cases v
       all_goals
         first
         | (exfalso;exact huv.elim (fun h=>h rfl) (fun h=>h rfl))
         | (left;simp only [BinForm.eval,hfc_sq,hfba_eq];push_cast;ring1)
         | (right;simp only [BinForm.eval,hfc_sq,hfba_eq];push_cast;ring1)
         | (exfalso;simp only [BinForm.eval,hfc_sq,hfba_eq] at hlt4;push_cast at hlt4;linarith)
     have hgc_in_f:g.c ∈ f.values:=by
       rw [hval];exact ⟨0,1,Or.inr one_ne_zero,by simp [BinForm.eval]⟩
     have hgc_eq:g.c=3*f.a:=by
       obtain ⟨u,v,huv,huv_eq⟩:=hgc_in_f
       rcases hhex_lt4 u v huv (by linarith) with h1 | h3<;>linarith
     have hgm1:4*f.a - g.b ∈ f.values:=by
       rw [hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq];ring⟩
     have hgb_cases:g.b=0∨g.b=f.a:=by
       obtain ⟨u,v,huv,huv_eq⟩:=hgm1
       by_cases hgb0':g.b=0
       · exact Or.inl hgb0'
       · have hgb_pos:0< g.b:=lt_of_le_of_ne hgb0 (Ne.symm hgb0')
         rcases hhex_lt4 u v huv (by linarith) with h1 | h3
         · exfalso;linarith
         · right;linarith
     rcases hgb_cases with hgb0' | hgba'
     · exact ⟨by apply BinForm.mk_eq<;>simp [hfba_eq,hfc_sq],by apply BinForm.mk_eq<;>simp [ha,hgb0',hgc_eq]⟩
     ·
       exfalso
       have h5a:5*f.a ∈ f.values:=by
         rw [hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgba',hgc_eq];ring⟩
       obtain ⟨u,v,_,huv_eq⟩:=h5a
       have h5:(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=5:=by
         simp only [BinForm.eval,hfba_eq,hfc_sq] at huv_eq;nlinarith
       exact hex_not_five u v (by exact_mod_cast h5)
   ·
     exfalso
     have hfblt:f.b< f.a:=lt_of_le_of_ne hfba hfba_eq
     by_cases hfb0_eq:f.b=0
     ·
       have h2a:2*f.a ∈ g.values:=by
         rw [← hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,hfb0_eq,hfc_sq];ring⟩
       have hgc_le:g.c≤ 2*f.a:=by
         obtain ⟨u,v,_,huv_eq⟩:=h2a
         by_cases hv:v=0
         · subst hv
           simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at huv_eq
           have hu2:u^2=2:=by exact_mod_cast (show (u:ℝ)^2=2 by nlinarith)
           have hub1 : -2≤ u:=by nlinarith
           have hub2:u≤ 2:=by nlinarith
           interval_cases u<;>norm_num at hu2
         · linarith [BinForm.reduced_ge_c_of_y_ne_zero hg (x:=u) hv]
       have hgc_in_f:g.c ∈ f.values:=by
         rw [hval];exact ⟨0,1,Or.inr one_ne_zero,by simp [BinForm.eval]⟩
       have hgc_eq:g.c=2*f.a:=by
         obtain ⟨u,v,huv,huv_eq⟩:=hgc_in_f
         have hsmall:=BinForm.reduced_small_values hf huv (by linarith) (by linarith)
         rcases hsmall with ⟨m,hm1,hmeq⟩ | heq | heq | heq
         · have hm2:2≤ m:=by
             by_contra hlt;have hm1':m=1:=by omega
             rw [hm1'] at hmeq;simp at hmeq;linarith
           have hmR:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm2
           have hmsq:(4:ℝ)≤ (m:ℝ)^2:=by nlinarith
           nlinarith
         · linarith
         · linarith
         · linarith
       have hgm1:3*f.a - g.b ∈ f.values:=by
         rw [hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq];ring⟩
       have hgb_eq:g.b=f.a:=by
         obtain ⟨u,v,huv,huv_eq⟩:=hgm1
         by_cases hlt:3*f.a - g.b< 3*f.a
         · have hsmall:=BinForm.reduced_small_values hf huv (by linarith) (by linarith)
           rcases hsmall with ⟨m,hm1,hmeq⟩ | heq | heq | heq
           · have hm2:2≤ m:=by
               by_contra hlt';have hm1':m=1:=by omega
               rw [hm1'] at hmeq;simp at hmeq;linarith
             have hmR:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm2
             have hmsq:(4:ℝ)≤ (m:ℝ)^2:=by nlinarith
             nlinarith
           · linarith
           · linarith
           · linarith
         ·
           have h3:(u:ℝ)^2+(v:ℝ)^2=3:=by
             simp only [BinForm.eval,hfb0_eq,hfc_sq] at huv_eq;nlinarith
           have h3z:u^2+v^2=3:=by exact_mod_cast h3
           have hub1 : -2≤ u:=by nlinarith
           have hub2:u≤ 2:=by nlinarith
           have hvb1 : -2≤ v:=by nlinarith
           have hvb2:v≤ 2:=by nlinarith
           interval_cases u<;>interval_cases v<;>norm_num at h3z
       have h7a:7*f.a ∈ f.values:=by
         rw [hval];exact ⟨1,-2,Or.inr (by norm_num),by simp [BinForm.eval,ha,hgb_eq,hgc_eq];ring⟩
       obtain ⟨u,v,_,huv_eq⟩:=h7a
       have h7:(u:ℝ)^2+(v:ℝ)^2=7:=by
         simp only [BinForm.eval,hfb0_eq,hfc_sq] at huv_eq;nlinarith
       exact sq_sum_not_seven u v (by exact_mod_cast h7)
     ·
       have hfb_pos:0< f.b:=lt_of_le_of_ne hfb0 (Ne.symm hfb0_eq)
       have h2amb:2*f.a - f.b ∈ g.values:=by
         rw [← hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval,hfc_sq];ring⟩
       have hgc_le:g.c≤ 2*f.a - f.b:=by
         obtain ⟨u,v,_,huv_eq⟩:=h2amb
         by_cases hv:v=0
         · subst hv
           simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at huv_eq
           have hune:u≠0:=by intro h;subst h;simp at huv_eq;linarith
           have hu1:1≤ |u|:=Int.one_le_abs hune
           have hu2:2≤ |u|:=by
             by_contra hlt;have hu_abs1 : |u| = 1:=by omega
             have:(u:ℝ)^2=1:=by rw [← sq_abs,show |(u:ℝ)| = 1 from by exact_mod_cast hu_abs1];norm_num
             nlinarith
           have husq:(4:ℝ)≤ (u:ℝ)^2:=by
             have:(2:ℝ)≤ |(u:ℝ)|:=by exact_mod_cast hu2
             nlinarith [sq_abs (u:ℝ)]
           nlinarith
         · linarith [BinForm.reduced_ge_c_of_y_ne_zero hg (x:=u) hv]
       have hgc_eq:g.c=2*f.a - f.b:=by
         have hgc_in_f:g.c ∈ f.values:=by
           rw [hval];exact ⟨0,1,Or.inr one_ne_zero,by simp [BinForm.eval]⟩
         obtain ⟨u,v,huv,huv_eq⟩:=hgc_in_f
         have hsmall:=BinForm.reduced_small_values hf huv (by linarith) (by linarith)
         rcases hsmall with ⟨m,hm1,hmeq⟩ | heq | heq | heq
         · have hm2:2≤ m:=by
             by_contra hlt;have hm1':m=1:=by omega
             rw [hm1'] at hmeq;simp at hmeq;linarith
           have hmR:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm2
           have hmsq:(4:ℝ)≤ (m:ℝ)^2:=by nlinarith
           nlinarith
         · linarith
         · linarith
         · linarith
       have h2apb:2*f.a+f.b ∈ g.values:=by
         rw [← hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,hfc_sq];ring⟩
       obtain ⟨u,v,huv,huv_eq⟩:=h2apb
       have hsmall_g:=BinForm.reduced_small_values hg huv (by linarith) (by linarith)
       have hcase_half:2*f.b=f.a∧g.b=0:=by
         rcases hsmall_g with ⟨m,hm1,hmeq⟩ | heq | heq | heq
         · have hm2:2≤ m:=by
             by_contra hlt;have hm1':m=1:=by omega
             rw [hm1'] at hmeq;simp at hmeq;linarith
           have hmR:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm2
           have hmsq:(4:ℝ)≤ (m:ℝ)^2:=by nlinarith
           nlinarith
         · linarith
         ·
           have hgb_val:g.b=f.a - 2*f.b:=by linarith
           by_cases hhalf:2*f.b=f.a
           · exact ⟨hhalf,by linarith⟩
           ·
             have hlt_half:2*f.b< f.a:=lt_of_le_of_ne (by linarith) hhalf
             have hg11:4*f.a - 3*f.b ∈ f.values:=by
               rw [hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq,hgb_val];ring⟩
             obtain ⟨p,q,hpq,hpq_eq⟩:=hg11
             by_cases hq2:2≤ |q|
             ·
               have hqsq:(4:ℝ)≤ (q:ℝ)^2:=by
                 have:(2:ℝ)≤ |(q:ℝ)|:=by exact_mod_cast hq2
                 nlinarith [sq_abs (q:ℝ)]
               have hid:4*f.a*f.eval p q =
                   (2*f.a*(p:ℝ)+f.b*(q:ℝ))^2+(4*f.a*f.a - f.b^2)*(q:ℝ)^2:=by
                 simp only [BinForm.eval,hfc_sq];ring
               have hpos_d:0< 4*f.a*f.a - f.b^2:=by nlinarith
               have hmul4:4*(4*f.a*f.a - f.b^2)≤ (4*f.a*f.a - f.b^2)*(q:ℝ)^2:=by
                 nlinarith
               nlinarith [sq_nonneg (2*f.a*(p:ℝ)+f.b*(q:ℝ))]
             ·
               have hqle : |q| ≤ 1:=by omega
               by_cases hq0:q=0
               · subst hq0
                 simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at hpq_eq
                 have hpne:p≠0:=hpq.resolve_right (by simp)
                 have hp1:1≤ |p|:=Int.one_le_abs hpne
                 have hp2:2≤ |p|:=by
                   by_contra h0
                   have hp_abs1 : |p| = 1:=by omega
                   have:(p:ℝ)^2=1:=by
                     rw [← sq_abs,show |(p:ℝ)| = 1 from by exact_mod_cast hp_abs1];norm_num
                   nlinarith
                 have hpsq:(4:ℝ)≤ (p:ℝ)^2:=by
                   have:(2:ℝ)≤ |(p:ℝ)|:=by exact_mod_cast hp2
                   nlinarith [sq_abs (p:ℝ)]
                 nlinarith
               · have hq1 : |q| = 1:=by
                   have:=Int.one_le_abs hq0;omega
                 by_cases hp2:2≤ |p|
                 · linarith [BinForm.reduced_y_one_x_ge_two hf hq1 hp2]
                 · have hple : |p| ≤ 1:=by omega
                   have hp_cases:p = -1∨p=0∨p=1:=by
                     rcases abs_le.mp hple with ⟨h1,h2⟩;omega
                   rcases abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp hq1 with rfl | rfl
                   · rcases hp_cases with rfl | rfl | rfl<;>(simp [BinForm.eval,hfc_sq] at hpq_eq;linarith)
                   · rcases hp_cases with rfl | rfl | rfl<;>(simp [BinForm.eval,hfc_sq] at hpq_eq;linarith)
         ·
           have hgb_val:g.b=2*f.b - f.a:=by linarith
           by_cases hhalf:2*f.b=f.a
           · exact ⟨hhalf,by linarith⟩
           ·
             have hgb_pos:0< g.b:=lt_of_le_of_ne hgb0 (by intro h;exact hhalf (by linarith))
             have hgm1:4*f.a - 3*f.b ∈ f.values:=by
               rw [hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq,hgb_val];ring⟩
             obtain ⟨p,q,hpq,hpq_eq⟩:=hgm1
             have hsmall_f:=BinForm.reduced_small_values hf hpq (by linarith) (by linarith)
             rcases hsmall_f with ⟨m,hm1,hmeq⟩ | heq | heq | heq
             · have hm2:2≤ m:=by
                 by_contra hlt';have hm1':m=1:=by omega
                 rw [hm1'] at hmeq;simp at hmeq;linarith
               have hmR:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm2
               have hmsq:(4:ℝ)≤ (m:ℝ)^2:=by nlinarith
               nlinarith
             · linarith
             · linarith
             · linarith
       obtain ⟨hhalf,hgb0'⟩:=hcase_half
       have h7a:7*f.a ∈ f.values:=by
         rw [hval];exact ⟨1,2,Or.inr (by norm_num),by simp [BinForm.eval,ha,hgb0',hgc_eq];linarith⟩
       obtain ⟨u,v,_,huv_eq⟩:=h7a
       have h14:2*(u:ℝ)^2+(u:ℝ)*(v:ℝ)+2*(v:ℝ)^2=14:=by
         simp only [BinForm.eval,hfc_sq] at huv_eq;nlinarith
       exact form212_not_fourteen u v (by exact_mod_cast h14)
 ·
   exfalso
   have hk2:2≤ k:=by omega
   have hkR:(2:ℝ)≤ (k:ℝ):=by exact_mod_cast hk2
   have hksq:(4:ℝ)≤ (k:ℝ)^2:=by nlinarith
   by_cases hfba_eq:f.b=f.a
   ·
     have hf11:f.c+2*f.a ∈ g.values:=by
       rw [← hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,hfba_eq];ring⟩
     have hgc_le:g.c≤ f.c+2*f.a:=by
       obtain ⟨u,v,huv,huv_eq⟩:=hf11
       by_cases hv:v=0
       · subst hv
         simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at huv_eq
         have:((u.natAbs:ℝ)^2)=(u:ℝ)^2:=by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (u:ℝ)
         exact False.elim (no_sq_in_gap_five hk2 (m:=u.natAbs) (by nlinarith) (by nlinarith))
       · linarith [BinForm.reduced_ge_c_of_y_ne_zero hg (x:=u) hv]
     have hgc_eq:g.c=f.c+2*f.a:=by
       have hgc_in_f:g.c ∈ f.values:=by
         rw [hval];exact ⟨0,1,Or.inr one_ne_zero,by simp [BinForm.eval]⟩
       obtain ⟨u,v,huv,huv_eq⟩:=hgc_in_f
       have hmed:=BinForm.reduced_medium_values hf huv (by nlinarith) (by linarith)
       rcases hmed with ⟨m,hm1,hmeq⟩ | heq | heq | heq | heq | heq
       · exact False.elim (no_sq_in_gap_five hk2 (m:=m) (by nlinarith) (by nlinarith))
       · linarith
       · linarith
       · linarith
       · linarith
       · linarith
     have hg11:f.c+3*f.a+g.b ∈ f.values:=by
       rw [hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq];ring⟩
     obtain ⟨u,v,huv,huv_eq⟩:=hg11
     have hmed:=BinForm.reduced_medium_values hf huv (by nlinarith) (by linarith)
     rcases hmed with ⟨m,hm1,hmeq⟩ | heq | heq | heq | heq | heq
     · exact no_sq_in_gap_five hk2 (m:=m) (by nlinarith) (by nlinarith)
     · linarith
     · linarith
     · linarith
     · linarith
     · linarith
   ·
     have hfblt:f.b< f.a:=lt_of_le_of_ne hfba hfba_eq
     have hfm1:f.c+f.a - f.b ∈ g.values:=by
       rw [← hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval];ring⟩
     have hgc_le:g.c≤ f.c+f.a - f.b:=by
       obtain ⟨u,v,_,huv_eq⟩:=hfm1
       by_cases hv:v=0
       · subst hv
         simp only [BinForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at huv_eq
         have:((u.natAbs:ℝ)^2)=(u:ℝ)^2:=by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (u:ℝ)
         exact False.elim (no_sq_in_gap_five hk2 (m:=u.natAbs) (by nlinarith) (by nlinarith))
       · linarith [BinForm.reduced_ge_c_of_y_ne_zero hg (x:=u) hv]
     have hgc_eq:g.c=f.c+f.a - f.b:=by
       have hgc_in_f:g.c ∈ f.values:=by
         rw [hval];exact ⟨0,1,Or.inr one_ne_zero,by simp [BinForm.eval]⟩
       obtain ⟨u,v,huv,huv_eq⟩:=hgc_in_f
       have hsmall:=BinForm.reduced_small_values hf huv (by nlinarith) (by linarith)
       rcases hsmall with ⟨m,hm1,hmeq⟩ | heq | heq | heq
       · exact False.elim (no_sq_in_gap_five hk2 (m:=m) (by nlinarith) (by nlinarith))
       · linarith
       · linarith
       · linarith
     have hg11:f.c+2*f.a - f.b+g.b ∈ f.values:=by
       rw [hval];exact ⟨1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq];ring⟩
     obtain ⟨u,v,huv,huv_eq⟩:=hg11
     have hmed:=BinForm.reduced_medium_values hf huv (by nlinarith) (by linarith)
     rcases hmed with ⟨m,hm1,hmeq⟩ | heq | heq | heq | heq | heq
     · exact no_sq_in_gap_five hk2 (m:=m) (by nlinarith) (by nlinarith)
     · linarith
     · linarith
     ·
       have hgb_val:g.b=2*f.b - f.a:=by linarith
       have hgm1:f.c+3*f.a - 3*f.b ∈ f.values:=by
         rw [hval];exact ⟨-1,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq,hgb_val];ring⟩
       obtain ⟨p,q,hpq,hpq_eq⟩:=hgm1
       have hmed2:=BinForm.reduced_medium_values hf hpq (by nlinarith) (by linarith)
       rcases hmed2 with ⟨m,hm1,hmeq⟩ | heq | heq | heq | heq | heq
       · exact no_sq_in_gap_five hk2 (m:=m) (by nlinarith) (by nlinarith)
       · linarith
       · linarith
       ·
         have hfb_half:2*f.b=f.a:=by linarith
         have hgb_zero:g.b=0:=by linarith
         have hg21:f.c+4*f.a+f.b ∈ f.values:=by
           rw [hval];exact ⟨2,1,Or.inr one_ne_zero,by simp [BinForm.eval,ha,hgc_eq,hgb_zero];linarith⟩
         obtain ⟨r,s,hrs,hrs_eq⟩:=hg21
         have hmed3:=BinForm.reduced_medium_values hf hrs (by nlinarith) (by linarith)
         rcases hmed3 with ⟨m,hm1,hmeq⟩ | heq | heq | heq | heq | heq
         · exact no_sq_in_gap_five hk2 (m:=m) (by nlinarith) (by nlinarith)
         · linarith
         · linarith
         · linarith
         · linarith
         · linarith
       · linarith
       · linarith
     · linarith
     · linarith
theorem watson_reduced {f g:BinForm} (hf:f.Reduced) (hg:g.Reduced)
   (hval:f.values=g.values) :
   f=g∨(f = ⟨f.a,f.a,f.a⟩ ∧ g = ⟨f.a,0,3*f.a⟩) ∨
     (g = ⟨f.a,f.a,f.a⟩ ∧ f = ⟨f.a,0,3*f.a⟩):=by
 have ha:f.a=g.a:=BinForm.reduced_a_eq hf hg hval
 rcases lt_trichotomy f.c g.c with hclt | hceq | hcgt
 · right;left;exact watson_reduced_lt_c hf hg hval ha hclt
 · left
   rcases lt_trichotomy f.b g.b with hblt | hbeq | hbgt
   · exact (watson_reduced_same_c_lt_b hf hg hval ha hceq hblt).elim
   · exact BinForm.mk_eq ha hbeq hceq
   · exact (watson_reduced_same_c_lt_b hg hf hval.symm ha.symm hceq.symm hbgt).elim
 · right;right
   have h:=watson_reduced_lt_c hg hf hval.symm ha.symm hcgt
   rw [← ha] at h
   exact h
end IrrationalLattices.Binary

namespace IrrationalLattices.SameFormShifts
structure SForm where
 a:ℝ
 b:ℝ
 c:ℝ
def SForm.eval (f:SForm) (x y:ℝ):ℝ :=
 f.a*x^2+f.b*x*y+f.c*y^2
def SForm.evalZ (f:SForm) (x y:ℤ):ℝ :=
 f.eval (x:ℝ) (y:ℝ)
def SForm.Reduced (f:SForm):Prop :=
 0< f.a∧0≤ f.b∧f.b≤ f.a∧f.a≤ f.c
def HasAut {A:Type*} [AddCommGroup A] (f:SForm) (r₁ s₁ r₂ s₂:A):Prop :=
 ∃ p q r s:ℤ,(p*s - q*r=1∨p*s - q*r = -1) ∧
   (∀ x y:ℝ,f.eval ((p:ℝ)*x+(q:ℝ)*y) ((r:ℝ)*x+(s:ℝ)*y)=f.eval x y) ∧
   p•r₁+r•s₁=r₂∧q•r₁+s•s₁=s₂
lemma hasAut_refl {A:Type*} [AddCommGroup A] (f:SForm) (r s:A) :
   HasAut f r s r s :=
 ⟨1,0,0,1,Or.inl (by norm_num),fun x y=>by simp [SForm.eval],by simp,by simp⟩
lemma hasAut_trans {A:Type*} [AddCommGroup A] {f:SForm} {r₁ s₁ r₂ s₂ r₃ s₃:A}
   (h1:HasAut f r₁ s₁ r₂ s₂) (h2:HasAut f r₂ s₂ r₃ s₃):HasAut f r₁ s₁ r₃ s₃:=by
 obtain ⟨p1,q1,r1,s1,hd1,hf1,hr1,hs1⟩:=h1
 obtain ⟨p2,q2,r2,s2,hd2,hf2,hr2,hs2⟩:=h2
 refine ⟨p1*p2+q1*r2,p1*q2+q1*s2,r1*p2+s1*r2,r1*q2+s1*s2,?_,?_,?_,?_⟩
 · have hmul:(p1*p2+q1*r2)*(r1*q2+s1*s2) -
       (p1*q2+q1*s2)*(r1*p2+s1*r2) =
       (p1*s1 - q1*r1)*(p2*s2 - q2*r2):=by ring
   rw [hmul];rcases hd1 with h | h<;>rcases hd2 with h' | h'<;>simp [h,h']
 · intro x y
   have h1':=hf1 ((p2:ℝ)*x+(q2:ℝ)*y) ((r2:ℝ)*x+(s2:ℝ)*y)
   rw [hf2 x y] at h1'
   rw [← h1'];congr 1<;>(push_cast;ring)
 · calc (p1*p2+q1*r2)•r₁+(r1*p2+s1*r2)•s₁
       = (p2*p1)•r₁+(r2*q1)•r₁+((p2*r1)•s₁+(r2*s1)•s₁):=by
           rw [add_zsmul,add_zsmul,mul_comm p1 p2,mul_comm q1 r2,mul_comm r1 p2,mul_comm s1 r2]
     _=p2•(p1•r₁+r1•s₁)+r2•(q1•r₁+s1•s₁):=by
           simp only [smul_add,mul_zsmul];abel
     _=p2•r₂+r2•s₂:=by rw [hr1,hs1]
     _=r₃:=hr2
 · calc (p1*q2+q1*s2)•r₁+(r1*q2+s1*s2)•s₁
       = (q2*p1)•r₁+(s2*q1)•r₁+((q2*r1)•s₁+(s2*s1)•s₁):=by
           rw [add_zsmul,add_zsmul,mul_comm p1 q2,mul_comm q1 s2,mul_comm r1 q2,mul_comm s1 s2]
     _=q2•(p1•r₁+r1•s₁)+s2•(q1•r₁+s1•s₁):=by
           simp only [smul_add,mul_zsmul];abel
     _=q2•r₂+s2•s₂:=by rw [hr1,hs1]
     _=s₃:=hs2
def FiberEq {A:Type*} [AddCommGroup A] (f:SForm) (r₁ s₁ r₂ s₂:A):Prop :=
 ∀ k:A,{val:ℝ | ∃ u v:ℤ,u•r₁+v•s₁=k∧f.evalZ u v=val} =
          {val:ℝ | ∃ u v:ℤ,u•r₂+v•s₂=k∧f.evalZ u v=val}
lemma fiberEq_of_hasAut {A:Type*} [AddCommGroup A] {f:SForm} {r₁ s₁ r₂ s₂:A}
   (h:HasAut f r₁ s₁ r₂ s₂):FiberEq f r₁ s₁ r₂ s₂:=by
 obtain ⟨p,q,r,s,hdet,hfeq,hr,hs⟩:=h
 intro k;ext val;constructor
 · rintro ⟨u,v,huv,hval⟩
   set d:ℤ:=p*s - q*r
   have hd2:d*d=1:=by rcases hdet with hd | hd<;>simp [d,hd]
   let u':ℤ:=d*(s*u - q*v)
   let v':ℤ:=d*(-r*u+p*v)
   have hu:p*u'+q*v'=u:=by
     have:p*u'+q*v'=(d*d)*u:=by simp only [u',v',d];ring
     rw [this,hd2,one_mul]
   have hv:r*u'+s*v'=v:=by
     have:r*u'+s*v'=(d*d)*v:=by simp only [u',v',d];ring
     rw [this,hd2,one_mul]
   refine ⟨u',v',?_,?_⟩
   · calc u'•r₂+v'•s₂
         = u'•(p•r₁+r•s₁)+v'•(q•r₁+s•s₁):=by rw [hr,hs]
       _=(p*u'+q*v')•r₁+(r*u'+s*v')•s₁:=by
           simp only [smul_add,add_zsmul,← mul_zsmul,mul_comm];abel
       _=u•r₁+v•s₁:=by rw [hu,hv]
       _=k:=huv
   · rw [← hval,SForm.evalZ,SForm.evalZ,← hfeq (u':ℝ) (v':ℝ)]
     have huR:(p:ℝ)*(u':ℝ)+(q:ℝ)*(v':ℝ)=(u:ℝ):=by exact_mod_cast hu
     have hvR:(r:ℝ)*(u':ℝ)+(s:ℝ)*(v':ℝ)=(v:ℝ):=by exact_mod_cast hv
     rw [huR,hvR]
 · rintro ⟨u',v',huv',hval'⟩
   refine ⟨p*u'+q*v',r*u'+s*v',?_,?_⟩
   · calc (p*u'+q*v')•r₁+(r*u'+s*v')•s₁
         = u'•(p•r₁+r•s₁)+v'•(q•r₁+s•s₁):=by
           simp only [smul_add,add_zsmul,← mul_zsmul,mul_comm];abel
       _=u'•r₂+v'•s₂:=by rw [hr,hs]
       _=k:=huv'
   · rw [← hval',SForm.evalZ,SForm.evalZ,← hfeq (u':ℝ) (v':ℝ)];push_cast;rfl
lemma fiberEq_trans {A:Type*} [AddCommGroup A] {f:SForm} {r₁ s₁ r₂ s₂ r₃ s₃:A}
   (h1:FiberEq f r₁ s₁ r₂ s₂) (h2:FiberEq f r₂ s₂ r₃ s₃):FiberEq f r₁ s₁ r₃ s₃ :=
 fun k=>(h1 k).trans (h2 k)
lemma fiberEq_symm {A:Type*} [AddCommGroup A] {f:SForm} {r₁ s₁ r₂ s₂:A}
   (h:FiberEq f r₁ s₁ r₂ s₂):FiberEq f r₂ s₂ r₁ s₁ :=
 fun k=>(h k).symm
lemma pair_sym_eq {A:Type*} [AddCommGroup A] {R s₁ s₂:A}
   (heq : ∀ t:A,(t=s₁∨t = -s₁∨t=R - s₁∨t = -(R - s₁)) ↔
                   (t=s₂∨t = -s₂∨t=R - s₂∨t = -(R - s₂))) :
   s₂=s₁∨s₂=R - s₁∨(2•R=0∧(s₂ = -s₁∨s₂=s₁ - R)):=by
 have hs2_in:s₂=s₁∨s₂ = -s₁∨s₂=R - s₁∨s₂ = -(R - s₁) :=
   (heq s₂).mpr (Or.inl rfl)
 rcases hs2_in with h | h | h | h
 · exact Or.inl h
 ·
   have hrs2_in:R - s₂=s₁∨R - s₂ = -s₁∨R - s₂=R - s₁∨R - s₂ = -(R - s₁) :=
     (heq (R - s₂)).mpr (Or.inr (Or.inr (Or.inl rfl)))
   rw [h,sub_neg_eq_add] at hrs2_in
   rcases hrs2_in with h1 | h1 | h1 | h1
   · have hR0:R=0:=by
       have:=congrArg (fun z=>z - s₁) h1;simpa using this
     right;right;exact ⟨by simp [hR0],Or.inl h⟩
   ·
     have hR:R = -(2•s₁):=by
       have:=congrArg (fun z=>z - s₁) h1
       rw [add_sub_cancel_right] at this
       simpa [two_nsmul,sub_eq_add_neg,neg_add] using this
     have hr1_in:=(heq (R - s₁)).mp (Or.inr (Or.inr (Or.inl rfl)))
     have hsub_eq:R - s₂ = -s₁:=by rw [h,sub_neg_eq_add];exact h1
     rw [hsub_eq,h,neg_neg] at hr1_in
     rcases hr1_in with h2 | h2 | h2 | h2
     ·
       have hR0:R=0:=by have:=congrArg (fun z=>z+s₁) h2;simpa using this
       right;right;exact ⟨by simp [hR0],Or.inl h⟩
     ·
       have h2s:2•s₁=R:=by
         have:=congrArg (fun z=>z+s₁) h2;simpa [two_nsmul] using this.symm
       have h2R:2•R=0:=by
         rw [two_nsmul];calc R+R=2•s₁ + -(2•s₁):=congrArg₂ (· + ·) h2s.symm hR
           _=0:=add_neg_cancel _
       right;right;exact ⟨h2R,Or.inl h⟩
     · have hR0:R=0:=by have:=congrArg (fun z=>z+s₁) h2;simpa using this
       right;right;exact ⟨by simp [hR0],Or.inl h⟩
     · have h2s:2•s₁=R:=by
         have:=congrArg (fun z=>z+s₁) h2;simpa [two_nsmul] using this.symm
       have h2R:2•R=0:=by
         rw [two_nsmul];calc R+R=2•s₁ + -(2•s₁):=congrArg₂ (· + ·) h2s.symm hR
           _=0:=add_neg_cancel _
       right;right;exact ⟨h2R,Or.inl h⟩
   ·
     have hs_eq:s₁ = -s₁:=by
       have:=congrArg (fun z=>z - R) h1
       simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
     left;rw [h,← hs_eq]
   ·
     have h2R:2•R=0:=by
       have:=congrArg (fun z=>z+R - s₁) h1
       have hl:R+s₁+R - s₁=2•R:=by rw [two_nsmul];abel
       have hr : -(R - s₁)+R - s₁=0:=by abel
       rw [hl,hr] at this;exact this
     right;right;exact ⟨h2R,Or.inl h⟩
 · exact Or.inr (Or.inl h)
 ·
   have hs2_eq:s₂=s₁ - R:=by rw [h];abel
   have hrs2_in:R - s₂=s₁∨R - s₂ = -s₁∨R - s₂=R - s₁∨R - s₂ = -(R - s₁) :=
     (heq (R - s₂)).mpr (Or.inr (Or.inr (Or.inl rfl)))
   rw [hs2_eq] at hrs2_in
   rcases hrs2_in with h1 | h1 | h1 | h1
   ·
     right;left;rw [hs2_eq]
     have:=congrArg (fun z=>z - R) h1
     have hl:R - (s₁ - R) - R=R - s₁:=by abel
     rw [hl] at this;exact this.symm
   ·
     have h2R:2•R=0:=by
       have:=congrArg (fun z=>z+s₁) h1
       have hl:R - (s₁ - R)+s₁=2•R:=by rw [two_nsmul];abel
       have hr : -s₁+s₁=0:=by abel
       rw [hl,hr] at this;exact this
     right;right;exact ⟨h2R,Or.inr hs2_eq⟩
   ·
     have hR0:R=0:=by
       have:=congrArg (fun z=>z - (R - s₁)) h1
       have hl:R - (s₁ - R) - (R - s₁)=R:=by abel
       rw [hl,sub_self] at this;exact this
     right;right;exact ⟨by simp [hR0],Or.inr hs2_eq⟩
   ·
     have hsub_eq:R - s₂=s₂:=by rw [hs2_eq];simpa [neg_sub] using h1
     have hs1_in:=(heq s₁).mp (Or.inl rfl)
     rw [hsub_eq] at hs1_in
     rcases hs1_in with h2 | h2 | h2 | h2
     ·
       have hR0:R=0:=by
         rw [hs2_eq] at h2;have:=congrArg (fun z=>s₁ - z) h2;simpa using this.symm
       right;right;exact ⟨by simp [hR0],Or.inr hs2_eq⟩
     ·
       have h3R:3•R=2•s₁:=by
         have:=congrArg (fun z=>z+(s₁+R)) h1
         have hl:R - (s₁ - R)+(s₁+R)=3•R:=by
           simp only [show (3:ℕ)•R=R+R+R by abel];abel
         have hr : -(R - s₁)+(s₁+R)=2•s₁:=by rw [two_nsmul];abel
         rw [hl,hr] at this;exact this
       have h2s:2•s₁=R:=by
         rw [hs2_eq] at h2
         have:=congrArg (fun z=>z+s₁) h2
         have hl:s₁+s₁=2•s₁:=(two_nsmul s₁).symm
         have hr : -(s₁ - R)+s₁=R:=by abel
         rw [hl,hr] at this;exact this
       have h2R:2•R=0:=by
         have:=h3R.trans h2s
         have:=congrArg (fun z=>z - R) this
         have hl:3•R - R=2•R:=by
           simp only [show (3:ℕ)•R=R+R+R by abel,two_nsmul];abel
         rw [hl,sub_self] at this;exact this
       right;right;exact ⟨h2R,Or.inr hs2_eq⟩
     · have hR0:R=0:=by
         rw [hs2_eq] at h2;have:=congrArg (fun z=>s₁ - z) h2;simpa using this.symm
       right;right;exact ⟨by simp [hR0],Or.inr hs2_eq⟩
     · have h3R:3•R=2•s₁:=by
         have:=congrArg (fun z=>z+(s₁+R)) h1
         have hl:R - (s₁ - R)+(s₁+R)=3•R:=by
           simp only [show (3:ℕ)•R=R+R+R by abel];abel
         have hr : -(R - s₁)+(s₁+R)=2•s₁:=by rw [two_nsmul];abel
         rw [hl,hr] at this;exact this
       have h2s:2•s₁=R:=by
         rw [hs2_eq] at h2
         have:=congrArg (fun z=>z+s₁) h2
         have hl:s₁+s₁=2•s₁:=(two_nsmul s₁).symm
         have hr : -(s₁ - R)+s₁=R:=by abel
         rw [hl,hr] at this;exact this
       have h2R:2•R=0:=by
         have:=h3R.trans h2s
         have:=congrArg (fun z=>z - R) this
         have hl:3•R - R=2•R:=by
           simp only [show (3:ℕ)•R=R+R+R by abel,two_nsmul];abel
         rw [hl,sub_self] at this;exact this
       right;right;exact ⟨h2R,Or.inr hs2_eq⟩
lemma reduced_ge_c {f:SForm} (hf:f.Reduced) {x y:ℤ} (hy:y≠0) :
   f.c≤ f.evalZ x y:=by
 have ⟨ha,hb0,hba,hac⟩:=hf
 have hy1:(1:ℝ)≤ |(y:ℝ)|:=by exact_mod_cast Int.one_le_abs hy
 have hy2:(1:ℝ)≤ (y:ℝ)^2:=by nlinarith [sq_abs (y:ℝ)]
 have h1:f.a*(x:ℝ)^2+f.b*(x:ℝ)*(y:ℝ)+f.c*(y:ℝ)^2 ≥
     f.a * |(x:ℝ)|^2 - f.b * |(x:ℝ)| * |(y:ℝ)| + f.c * |(y:ℝ)|^2:=by
   rw [sq_abs,sq_abs]
   have hneg : -(f.b * |(x:ℝ)| * |(y:ℝ)|)≤ f.b*(x:ℝ)*(y:ℝ):=by
     have habs : |f.b*(x:ℝ)*(y:ℝ)| = f.b * |(x:ℝ)| * |(y:ℝ)|:=by
       rw [abs_mul,abs_mul,abs_of_nonneg hb0]
     linarith [neg_abs_le (f.b*(x:ℝ)*(y:ℝ))]
   linarith
 have h2:f.a * |(x:ℝ)|^2 - f.b * |(x:ℝ)| * |(y:ℝ)| + f.c * |(y:ℝ)|^2 ≥
     f.a*(|(x:ℝ)| - |(y:ℝ)| / 2)^2+(f.c - f.a/4) * |(y:ℝ)|^2:=by
   have:f.b * |(x:ℝ)| * |(y:ℝ)| ≤ f.a * |(x:ℝ)| * |(y:ℝ)|:=by
     have:0≤ |(x:ℝ)| * |(y:ℝ)|:=mul_nonneg (abs_nonneg _) (abs_nonneg _)
     nlinarith
   nlinarith
 by_cases hx:x=0
 · subst hx;simp [SForm.evalZ,SForm.eval];nlinarith
 · have hx1:(1:ℝ)≤ |(x:ℝ)|:=by exact_mod_cast Int.one_le_abs hx
   have hxy : |(x:ℝ)| * |(y:ℝ)| ≤ |(x:ℝ)|^2 ∨ |(x:ℝ)| * |(y:ℝ)| ≤ |(y:ℝ)|^2:=by
     rcases le_total |(x:ℝ)| |(y:ℝ)| with hle | hle
     · right;nlinarith
     · left;nlinarith
   simp only [SForm.evalZ,SForm.eval] at h1 ⊢
   rcases hxy with hle | hle
   · have:f.b * |(x:ℝ)| * |(y:ℝ)| ≤ f.a * |(x:ℝ)|^2:=by
       have h1':f.b*(|(x:ℝ)| * |(y:ℝ)|)≤ f.a*(|(x:ℝ)| * |(y:ℝ)|) :=
         mul_le_mul_of_nonneg_right hba (mul_nonneg (abs_nonneg _) (abs_nonneg _))
       have h2':f.a*(|(x:ℝ)| * |(y:ℝ)|)≤ f.a * |(x:ℝ)|^2 :=
         mul_le_mul_of_nonneg_left hle ha.le
       linarith
     nlinarith [sq_abs (x:ℝ),sq_abs (y:ℝ)]
   · have:f.b * |(x:ℝ)| * |(y:ℝ)| ≤ f.a * |(y:ℝ)|^2:=by
       have h1':f.b*(|(x:ℝ)| * |(y:ℝ)|)≤ f.a*(|(x:ℝ)| * |(y:ℝ)|) :=
         mul_le_mul_of_nonneg_right hba (mul_nonneg (abs_nonneg _) (abs_nonneg _))
       have h2':f.a*(|(x:ℝ)| * |(y:ℝ)|)≤ f.a * |(y:ℝ)|^2 :=
         mul_le_mul_of_nonneg_left hle ha.le
       linarith
     have hx2:(1:ℝ)≤ |(x:ℝ)|^2:=by nlinarith
     have hy2':(1:ℝ)≤ |(y:ℝ)|^2:=by rw [sq_abs];exact hy2
     have:f.c≤ f.a+(f.c - f.a) * |(y:ℝ)|^2:=by nlinarith
     nlinarith [sq_abs (x:ℝ),sq_abs (y:ℝ)]
lemma reduced_ge_4c_sub_a {f:SForm} (hf:f.Reduced) {x y:ℤ} (hy2:2≤ |y|) :
   4*f.c - f.a≤ f.evalZ x y:=by
 have ⟨ha,hb0,hba,hac⟩:=hf
 have hyR:(2:ℝ)≤ |(y:ℝ)|:=by exact_mod_cast hy2
 have hysq:(4:ℝ)≤ (y:ℝ)^2:=by nlinarith [sq_abs (y:ℝ)]
 have hid:4*f.a*f.evalZ x y =
     (2*f.a*(x:ℝ)+f.b*(y:ℝ))^2+(4*f.a*f.c - f.b^2)*(y:ℝ)^2:=by
   simp only [SForm.evalZ,SForm.eval];ring
 have hd:4*f.a*f.c - f.a^2≤ 4*f.a*f.c - f.b^2:=by nlinarith
 have hd_pos:0< 4*f.a*f.c - f.a^2:=by nlinarith
 have hmul:4*(4*f.a*f.c - f.a^2)≤ (4*f.a*f.c - f.b^2)*(y:ℝ)^2:=by
   nlinarith
 nlinarith [sq_nonneg (2*f.a*(x:ℝ)+f.b*(y:ℝ))]
lemma no_two_sq_in_open2 {k₁ k₂:ℕ} (hk1:1≤ k₁) (hk2:1≤ k₂) {L:ℝ}
   (h1:L< (k₁:ℝ)^2) (h1':(k₁:ℝ)^2< L+2)
   (h2:L< (k₂:ℝ)^2) (h2':(k₂:ℝ)^2< L+2):k₁=k₂:=by
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hge:k₁+1≤ k₂:=hlt
   have hgeR:(k₁:ℝ)+1≤ (k₂:ℝ):=by exact_mod_cast hge
   have hk1R:(1:ℝ)≤ (k₁:ℝ):=by exact_mod_cast hk1
   nlinarith
 · have hge:k₂+1≤ k₁:=hgt
   have hgeR:(k₂:ℝ)+1≤ (k₁:ℝ):=by exact_mod_cast hge
   have hk2R:(1:ℝ)≤ (k₂:ℝ):=by exact_mod_cast hk2
   nlinarith
lemma no_sq_add_six (k m:ℤ):m^2≠k^2+6:=by
 intro h
 have hmod:(m^2 - k^2) % 4=2:=by omega
 have hm2:m^2 % 4=0∨m^2 % 4=1:=by
   have:m % 2=0∨m % 2=1:=by omega
   rcases this with h0 | h1
   · left;obtain ⟨t,rfl⟩ : ∃ t,m=2*t:=⟨m/2,by omega⟩
     have:(2*t)^2=4*t^2:=by ring
     omega
   · right;obtain ⟨t,rfl⟩ : ∃ t,m=2*t+1:=⟨m/2,by omega⟩
     have:(2*t+1)^2=4*(t^2+t)+1:=by ring
     omega
 have hk2:k^2 % 4=0∨k^2 % 4=1:=by
   have:k % 2=0∨k % 2=1:=by omega
   rcases this with h0 | h1
   · left;obtain ⟨t,rfl⟩ : ∃ t,k=2*t:=⟨k/2,by omega⟩
     have:(2*t)^2=4*t^2:=by ring
     omega
   · right;obtain ⟨t,rfl⟩ : ∃ t,k=2*t+1:=⟨k/2,by omega⟩
     have:(2*t+1)^2=4*(t^2+t)+1:=by ring
     omega
 omega
lemma no_sq_add_two (k m:ℤ):m^2≠k^2+2:=by
 intro h
 have hm2:m^2 % 4=0∨m^2 % 4=1:=by
   have:m % 2=0∨m % 2=1:=by omega
   rcases this with h0 | h1
   · left;obtain ⟨t,rfl⟩ : ∃ t,m=2*t:=⟨m/2,by omega⟩
     have:(2*t)^2=4*t^2:=by ring
     omega
   · right;obtain ⟨t,rfl⟩ : ∃ t,m=2*t+1:=⟨m/2,by omega⟩
     have:(2*t+1)^2=4*(t^2+t)+1:=by ring
     omega
 have hk2:k^2 % 4=0∨k^2 % 4=1:=by
   have:k % 2=0∨k % 2=1:=by omega
   rcases this with h0 | h1
   · left;obtain ⟨t,rfl⟩ : ∃ t,k=2*t:=⟨k/2,by omega⟩
     have:(2*t)^2=4*t^2:=by ring
     omega
   · right;obtain ⟨t,rfl⟩ : ∃ t,k=2*t+1:=⟨k/2,by omega⟩
     have:(2*t+1)^2=4*(t^2+t)+1:=by ring
     omega
 omega
lemma evalZ_eq_a_of_a_lt_c {f:SForm} (hf:f.Reduced) (hlt:f.a< f.c) {u v:ℤ}
   (h:f.evalZ u v=f.a):(u=1∧v=0)∨(u = -1∧v=0):=by
 have hv0:v=0:=by
   by_contra hne;linarith [reduced_ge_c hf (x:=u) hne]
 subst hv0
 have hu2:(u:ℝ)^2=1:=by
   simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero] at h
   nlinarith [hf.1]
 have hu2Z:u^2=1:=by exact_mod_cast hu2
 rcases sq_eq_one_iff.mp hu2Z with rfl | rfl
 · exact Or.inl ⟨rfl,rfl⟩
 · exact Or.inr ⟨rfl,rfl⟩
lemma evalZ_eq_c_of_a_lt_c_lt_ba {f:SForm} (hf:f.Reduced) (hlt:f.a< f.c) (hba:f.b< f.a)
   {u v:ℤ} (h:f.evalZ u v=f.c) :
   (u=0∧(v=1∨v = -1))∨(v=0∧(u:ℝ)^2*f.a=f.c):=by
 have ⟨ha,hb0,_,hac⟩:=hf
 by_cases hv0:v=0
 · subst hv0;right;refine ⟨rfl,?_⟩
   simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero] at h
   linarith
 · left
   have hvle1 : |v| ≤ 1:=by
     by_contra hgt;have hv2:2≤ |v|:=by omega
     linarith [reduced_ge_4c_sub_a hf (x:=u) hv2]
   have hv1:v=1∨v = -1:=by
     have hv1':1≤ |v|:=Int.one_le_abs hv0
     have : |v| = 1:=by omega
     exact abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp this
   refine ⟨?_,hv1⟩
   by_contra hu0
   have hu1:(1:ℝ)≤ |(u:ℝ)|:=by exact_mod_cast Int.one_le_abs hu0
   have hu_le_sq : |(u:ℝ)| ≤ |(u:ℝ)|^2:=by nlinarith
   have hgt:f.c< f.evalZ u v:=by
     rcases hv1 with rfl | rfl
     · simp only [SForm.evalZ,SForm.eval,Int.cast_one,one_pow,mul_one]
       have : -f.b * |(u:ℝ)| ≤ f.b*(u:ℝ):=by
         have:=neg_abs_le (f.b*(u:ℝ))
         rw [abs_mul,abs_of_nonneg hb0] at this;linarith
       nlinarith [sq_abs (u:ℝ)]
     · simp only [SForm.evalZ,SForm.eval,Int.cast_neg,Int.cast_one,neg_sq,one_pow,mul_one,
         mul_neg]
       have : -f.b * |(u:ℝ)| ≤ -(f.b*(u:ℝ)):=by
         have:=neg_abs_le (-(f.b*(u:ℝ)))
         rw [abs_neg,abs_mul,abs_of_nonneg hb0] at this;linarith
       nlinarith [sq_abs (u:ℝ)]
   linarith
lemma evalZ_eq_c_of_a_lt_c_eq_ba {f:SForm} (hf:f.Reduced) (hlt:f.a< f.c) (hba:f.b=f.a)
   {u v:ℤ} (h:f.evalZ u v=f.c) :
   ((u=0∧v=1)∨(u=0∧v = -1)∨(u=1∧v = -1)∨(u = -1∧v=1)) ∨
   (v=0∧(u:ℝ)^2*f.a=f.c):=by
 have ⟨ha,hb0,_,hac⟩:=hf
 by_cases hv0:v=0
 · subst hv0;right;refine ⟨rfl,?_⟩
   simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero] at h
   linarith
 · left
   have hvle1 : |v| ≤ 1:=by
     by_contra hgt;have hv2:2≤ |v|:=by omega
     linarith [reduced_ge_4c_sub_a hf (x:=u) hv2]
   have hv1:v=1∨v = -1:=by
     have hv1':1≤ |v|:=Int.one_le_abs hv0
     exact abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp (by omega)
   have hule1 : |u| ≤ 1:=by
     by_contra hgt;have hu2:(2:ℝ)≤ |(u:ℝ)|:=by exact_mod_cast (show 2≤ |u| by omega)
     have husq:2 * |(u:ℝ)| ≤ |(u:ℝ)|^2:=by nlinarith
     rcases hv1 with rfl | rfl
     · simp only [SForm.evalZ,SForm.eval,hba,Int.cast_one,one_pow,mul_one] at h
       have : -f.a * |(u:ℝ)| ≤ f.a*(u:ℝ):=by
         have:=neg_abs_le (f.a*(u:ℝ));rw [abs_mul,abs_of_pos ha] at this;linarith
       nlinarith [sq_abs (u:ℝ)]
     · simp only [SForm.evalZ,SForm.eval,hba,Int.cast_neg,Int.cast_one,neg_sq,one_pow,
         mul_one,mul_neg] at h
       have : -f.a * |(u:ℝ)| ≤ -(f.a*(u:ℝ)):=by
         have:=neg_abs_le (-(f.a*(u:ℝ)));rw [abs_neg,abs_mul,abs_of_pos ha] at this;linarith
       nlinarith [sq_abs (u:ℝ)]
   have hu1 : -1≤ u:=(abs_le.mp hule1).1
   have hu2:u≤ 1:=(abs_le.mp hule1).2
   rcases hv1 with rfl | rfl<;>(interval_cases u<;>simp only [SForm.evalZ,SForm.eval,hba] at h<;>push_cast at h<;>first | linarith | decide)
lemma evalZ_eq_c_add_a_pm_b {f:SForm} (hf:f.Reduced) (hlt:f.a< f.c)
   (hb0:0< f.b) (hba:f.b< f.a) (s:ℤ) (hs:s=1∨s = -1)
   (hnot_sq : ∀ k:ℤ,(k:ℝ)^2*f.a≠f.c+f.a+(s:ℝ)*f.b)
   {u v:ℤ} (h:f.evalZ u v=f.c+f.a+(s:ℝ)*f.b) :
   (u=s∧v=1)∨(u = -s∧v = -1):=by
 have ⟨ha,_,_,hac⟩:=hf
 have hv_ne:v≠0:=by
   intro hv0;subst hv0
   simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero] at h
   exact hnot_sq u (by linarith)
 have hvle1 : |v| ≤ 1:=by
   by_contra hgt;have hv2:2≤ |v|:=by omega
   have h4:=reduced_ge_4c_sub_a hf (x:=u) hv2
   rcases hs with rfl | rfl<;>(push_cast at h;linarith)
 have hv1:v=1∨v = -1:=by
   have hv1':1≤ |v|:=Int.one_le_abs hv_ne
   exact abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp (by omega)
 have hule1 : |u| ≤ 1:=by
   by_contra hgt;have hu2:(2:ℝ)≤ |(u:ℝ)|:=by exact_mod_cast (show 2≤ |u| by omega)
   have husq:(4:ℝ)≤ (u:ℝ)^2:=by nlinarith [sq_abs (u:ℝ)]
   have hlow:f.c+4*f.a - 2*f.b≤ f.evalZ u v:=by
     have hquad:4*f.a - 2*f.b≤ f.a * |(u:ℝ)|^2 - f.b * |(u:ℝ)|:=by
       have hdiff:f.a * |(u:ℝ)|^2 - f.b * |(u:ℝ)| - (4*f.a - 2*f.b) =
           (|(u:ℝ)| - 2)*(f.a*(|(u:ℝ)| + 2) - f.b):=by ring
       have h1':0≤ |(u:ℝ)| - 2:=by linarith
       have h2':0≤ f.a*(|(u:ℝ)| + 2) - f.b:=by nlinarith
       nlinarith [mul_nonneg h1' h2']
     rcases hv1 with rfl | rfl
     · simp only [SForm.evalZ,SForm.eval,Int.cast_one,one_pow,mul_one]
       have : -f.b * |(u:ℝ)| ≤ f.b*(u:ℝ):=by
         have:=neg_abs_le (f.b*(u:ℝ));rw [abs_mul,abs_of_pos hb0] at this;linarith
       nlinarith [sq_abs (u:ℝ)]
     · simp only [SForm.evalZ,SForm.eval,Int.cast_neg,Int.cast_one,neg_sq,one_pow,
         mul_one,mul_neg]
       have : -f.b * |(u:ℝ)| ≤ -(f.b*(u:ℝ)):=by
         have:=neg_abs_le (-(f.b*(u:ℝ)));rw [abs_neg,abs_mul,abs_of_pos hb0] at this;linarith
       nlinarith [sq_abs (u:ℝ)]
   rcases hs with rfl | rfl<;>(push_cast at h;linarith)
 have hu1 : -1≤ u:=(abs_le.mp hule1).1
 have hu2:u≤ 1:=(abs_le.mp hule1).2
 rcases hs with rfl | rfl<;>rcases hv1 with rfl | rfl <;>
   (interval_cases u<;>simp only [SForm.evalZ,SForm.eval] at h<;>push_cast at h<;>first | linarith | decide)
lemma evalZ_eq_c_add_2a_of_ba {f:SForm} (hf:f.Reduced) (hba:f.b=f.a)
   {k:ℤ} (hk2:2≤ |k|) (hc:f.c=(k:ℝ)^2*f.a)
   {u v:ℤ} (h:f.evalZ u v=f.c+2*f.a) :
   (u=1∧v=1)∨(u = -1∧v = -1)∨(u = -2∧v=1)∨(u=2∧v = -1):=by
 have ⟨ha,_,_,_⟩:=hf
 have hksq:(4:ℝ)≤ (k:ℝ)^2:=by
   have:(2:ℝ)≤ |(k:ℝ)|:=by exact_mod_cast hk2
   nlinarith [sq_abs (k:ℝ)]
 have hv_ne:v≠0:=by
   intro hv0;subst hv0
   simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero,hc] at h
   have hu2:(u:ℝ)^2=(k:ℝ)^2+2:=by nlinarith
   exact no_sq_add_two k u (by exact_mod_cast hu2)
 have hvle1 : |v| ≤ 1:=by
   by_contra hgt;have hv2:2≤ |v|:=by omega
   have h4:=reduced_ge_4c_sub_a hf (x:=u) hv2
   nlinarith
 have hv1:v=1∨v = -1:=abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp (by have:=Int.one_le_abs hv_ne;omega)
 rcases hv1 with rfl | rfl
 · have hu_eq:(u:ℝ)^2+(u:ℝ)=2:=by
     simp only [SForm.evalZ,SForm.eval,hba,Int.cast_one,one_pow,mul_one] at h;nlinarith
   have huZ:u^2+u=2:=by exact_mod_cast hu_eq
   have hu1 : -2≤ u:=by nlinarith
   have hu2:u≤ 2:=by nlinarith
   interval_cases u<;>norm_num at huZ<;>tauto
 · have hu_eq:(u:ℝ)^2 - (u:ℝ)=2:=by
     simp only [SForm.evalZ,SForm.eval,hba,Int.cast_neg,Int.cast_one,neg_sq,one_pow,
       mul_one,mul_neg] at h;nlinarith
   have huZ:u^2 - u=2:=by exact_mod_cast hu_eq
   have hu1 : -2≤ u:=by nlinarith
   have hu2:u≤ 2:=by nlinarith
   interval_cases u<;>norm_num at huZ<;>tauto
lemma evalZ_eq_c_add_6a_of_ba {f:SForm} (hf:f.Reduced) (hba:f.b=f.a)
   {k:ℤ} (hk2:2≤ |k|) (hc:f.c=(k:ℝ)^2*f.a)
   {u v:ℤ} (h:f.evalZ u v=f.c+6*f.a) :
   (u=2∧v=1)∨(u = -2∧v = -1)∨(u = -3∧v=1)∨(u=3∧v = -1):=by
 have ⟨ha,_,_,_⟩:=hf
 have hksq:(4:ℝ)≤ (k:ℝ)^2:=by
   have:(2:ℝ)≤ |(k:ℝ)|:=by exact_mod_cast hk2
   nlinarith [sq_abs (k:ℝ)]
 have hv_ne:v≠0:=by
   intro hv0;subst hv0
   simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero,hc] at h
   have hu2:(u:ℝ)^2=(k:ℝ)^2+6:=by nlinarith
   exact no_sq_add_six k u (by exact_mod_cast hu2)
 have hvle1 : |v| ≤ 1:=by
   by_contra hgt;have hv2:2≤ |v|:=by omega
   have h4:=reduced_ge_4c_sub_a hf (x:=u) hv2
   nlinarith
 have hv1:v=1∨v = -1:=abs_eq (by norm_num:(0:ℤ)≤ 1) |>.mp (by have:=Int.one_le_abs hv_ne;omega)
 rcases hv1 with rfl | rfl
 · have hu_eq:(u:ℝ)^2+(u:ℝ)=6:=by
     simp only [SForm.evalZ,SForm.eval,hba,Int.cast_one,one_pow,mul_one] at h;nlinarith
   have huZ:u^2+u=6:=by exact_mod_cast hu_eq
   have hu1 : -3≤ u:=by nlinarith
   have hu2:u≤ 3:=by nlinarith
   interval_cases u<;>norm_num at huZ<;>tauto
 · have hu_eq:(u:ℝ)^2 - (u:ℝ)=6:=by
     simp only [SForm.evalZ,SForm.eval,hba,Int.cast_neg,Int.cast_one,neg_sq,one_pow,
       mul_one,mul_neg] at h;nlinarith
   have huZ:u^2 - u=6:=by exact_mod_cast hu_eq
   have hu1 : -3≤ u:=by nlinarith
   have hu2:u≤ 3:=by nlinarith
   interval_cases u<;>norm_num at huZ<;>tauto
lemma evalZ_eq_a_of_a_eq_c_lt_ba {f:SForm} (hf:f.Reduced) (hac:f.c=f.a) (hba:f.b< f.a)
   {u v:ℤ} (h:f.evalZ u v=f.a) :
   (u=1∧v=0)∨(u = -1∧v=0)∨(u=0∧v=1)∨(u=0∧v = -1):=by
 have ⟨ha,hb0,_,_⟩:=hf
 have h1:f.a*((u:ℝ)^2+(v:ℝ)^2) - f.b * |(u:ℝ)| * |(v:ℝ)| ≤ f.a:=by
   have hneg : -(f.b * |(u:ℝ)| * |(v:ℝ)|)≤ f.b*(u:ℝ)*(v:ℝ):=by
     have:=neg_abs_le (f.b*(u:ℝ)*(v:ℝ))
     rw [abs_mul,abs_mul,abs_of_nonneg hb0] at this;linarith
   simp only [SForm.evalZ,SForm.eval,hac] at h;linarith
 by_cases hv0:v=0
 · subst hv0;simp only [SForm.evalZ,SForm.eval,Int.cast_zero,zero_pow (by norm_num:2≠0),
     mul_zero,add_zero] at h
   have hu2:u^2=1:=by exact_mod_cast (show (u:ℝ)^2=1 by nlinarith)
   rcases sq_eq_one_iff.mp hu2 with rfl | rfl<;>tauto
 · by_cases hu0:u=0
   · subst hu0;simp only [SForm.evalZ,SForm.eval,hac,Int.cast_zero,zero_pow (by norm_num:2≠0),
       mul_zero,zero_mul,zero_add] at h
     have hv2:v^2=1:=by exact_mod_cast (show (v:ℝ)^2=1 by nlinarith)
     rcases sq_eq_one_iff.mp hv2 with rfl | rfl<;>tauto
   · exfalso
     have hu1:(1:ℝ)≤ |(u:ℝ)|:=by exact_mod_cast Int.one_le_abs hu0
     have hv1:(1:ℝ)≤ |(v:ℝ)|:=by exact_mod_cast Int.one_le_abs hv0
     have hxy : |(u:ℝ)| * |(v:ℝ)| ≤ |(u:ℝ)|^2 ∨ |(u:ℝ)| * |(v:ℝ)| ≤ |(v:ℝ)|^2:=by
       rcases le_total |(u:ℝ)| |(v:ℝ)| with hle | hle
       · right;nlinarith
       · left;nlinarith
     rcases hxy with hle | hle
     · have h1':f.b * |(u:ℝ)| * |(v:ℝ)| ≤ f.b * |(u:ℝ)|^2:=by nlinarith
       have h2':(f.a - f.b) * |(u:ℝ)|^2≥f.a - f.b:=by
         have:(1:ℝ)≤ |(u:ℝ)|^2:=by nlinarith
         nlinarith
       have h3':f.a * |(v:ℝ)|^2≥f.a:=by
         have:(1:ℝ)≤ |(v:ℝ)|^2:=by nlinarith
         nlinarith
       nlinarith [sq_abs (u:ℝ),sq_abs (v:ℝ)]
     · have h1':f.b * |(u:ℝ)| * |(v:ℝ)| ≤ f.b * |(v:ℝ)|^2:=by nlinarith
       have h2':(f.a - f.b) * |(v:ℝ)|^2≥f.a - f.b:=by
         have:(1:ℝ)≤ |(v:ℝ)|^2:=by nlinarith
         nlinarith
       have h3':f.a * |(u:ℝ)|^2≥f.a:=by
         have:(1:ℝ)≤ |(u:ℝ)|^2:=by nlinarith
         nlinarith
       nlinarith [sq_abs (u:ℝ),sq_abs (v:ℝ)]
lemma evalZ_eq_2a_sub_b_of_rhombic {f:SForm} (hf:f.Reduced) (hac:f.c=f.a)
   (hb0:0< f.b) (hba:f.b< f.a) {u v:ℤ} (h:f.evalZ u v=2*f.a - f.b) :
   (u=1∧v = -1)∨(u = -1∧v=1):=by
 have ⟨ha,_,_,_⟩:=hf
 have hvle1 : |v| ≤ 1:=by
   by_contra hgt;have hv2:2≤ |v|:=by omega
   have h4:=reduced_ge_4c_sub_a hf (x:=u) hv2
   linarith
 have hule1 : |u| ≤ 1:=by
   by_contra hgt;have hu2:(2:ℝ)≤ |(u:ℝ)|:=by exact_mod_cast (show 2≤ |u| by omega)
   have husq:(4:ℝ)≤ (u:ℝ)^2:=by nlinarith [sq_abs (u:ℝ)]
   have hid:4*f.a*f.evalZ u v =
       (2*f.a*(v:ℝ)+f.b*(u:ℝ))^2+(4*f.a*f.a - f.b^2)*(u:ℝ)^2:=by
     simp only [SForm.evalZ,SForm.eval,hac];ring
   have hd:3*f.a*f.a< 4*f.a*f.a - f.b^2:=by nlinarith
   have hmul:4*(3*f.a*f.a)≤ (4*f.a*f.a - f.b^2)*(u:ℝ)^2:=by nlinarith
   nlinarith [sq_nonneg (2*f.a*(v:ℝ)+f.b*(u:ℝ))]
 have hu1 : -1≤ u:=(abs_le.mp hule1).1
 have hu2:u≤ 1:=(abs_le.mp hule1).2
 have hv1 : -1≤ v:=(abs_le.mp hvle1).1
 have hv2:v≤ 1:=(abs_le.mp hvle1).2
 interval_cases u<;>interval_cases v <;>
   (simp only [SForm.evalZ,SForm.eval,hac] at h;push_cast at h;first | linarith | decide)
lemma hex_norm1_sols {u v:ℤ} (h:u^2+u*v+v^2=1) :
   (u=1∧v=0)∨(u = -1∧v=0)∨(u=0∧v=1)∨(u=0∧v = -1) ∨
   (u=1∧v = -1)∨(u = -1∧v=1):=by
 have hu1 : -1≤ u:=by nlinarith [sq_nonneg (2*v+u)]
 have hu2:u≤ 1:=by nlinarith [sq_nonneg (2*v+u)]
 have hv1 : -1≤ v:=by nlinarith [sq_nonneg (2*u+v)]
 have hv2:v≤ 1:=by nlinarith [sq_nonneg (2*u+v)]
 interval_cases u<;>interval_cases v<;>norm_num at h<;>tauto
lemma hex_norm3_sols {u v:ℤ} (h:u^2+u*v+v^2=3) :
   (u=1∧v=1)∨(u = -1∧v = -1)∨(u=2∧v = -1)∨(u = -2∧v=1) ∨
   (u=1∧v = -2)∨(u = -1∧v=2):=by
 have hu1 : -2≤ u:=by nlinarith [sq_nonneg (2*v+u)]
 have hu2:u≤ 2:=by nlinarith [sq_nonneg (2*v+u)]
 have hv1 : -2≤ v:=by nlinarith [sq_nonneg (2*u+v)]
 have hv2:v≤ 2:=by nlinarith [sq_nonneg (2*u+v)]
 interval_cases u<;>interval_cases v<;>norm_num at h<;>tauto
lemma hex_aut_of_S1_S3 {A:Type*} [AddCommGroup A] {a:ℝ} (ha:0< a)
   {r₁ s₁ r₂ s₂:A} (hfib:FiberEq ⟨a,a,a⟩ r₁ s₁ r₂ s₂) :
   HasAut ⟨a,a,a⟩ r₁ s₁ r₂ s₂:=by
 let f:SForm:=⟨a,a,a⟩
 have hS1 : ∀ k:A,(k=r₁∨k = -r₁∨k=s₁∨k = -s₁∨k=r₁ - s₁∨k=s₁ - r₁) ↔
                     (k=r₂∨k = -r₂∨k=s₂∨k = -s₂∨k=r₂ - s₂∨k=s₂ - r₂):=by
   intro k
   have hmem_iff : ∀ r s:A,
       a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s=k∧f.evalZ u v=val} ↔
       (k=r∨k = -r∨k=s∨k = -s∨k=r - s∨k=s - r):=by
     intro r s;constructor
     · rintro ⟨u,v,huv,heval⟩
       have h1:(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=1:=by
         simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
       rcases hex_norm1_sols (by exact_mod_cast h1) with
         ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
         simp only [one_zsmul,neg_zsmul,zero_zsmul,add_zero,zero_add] at huv
       · exact Or.inl huv.symm
       · exact Or.inr (Or.inl huv.symm)
       · exact Or.inr (Or.inr (Or.inl huv.symm))
       · exact Or.inr (Or.inr (Or.inr (Or.inl huv.symm)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv,sub_eq_add_neg])))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← huv,sub_eq_add_neg,add_comm])))))
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
       · exact ⟨1,0,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
       · exact ⟨-1,0,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
       · exact ⟨0,1,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
       · exact ⟨0,-1,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
       · exact ⟨1,-1,by simp [sub_eq_add_neg],by simp [f,SForm.evalZ,SForm.eval]⟩
       · exact ⟨-1,1,by simp [sub_eq_add_neg,add_comm],by simp [f,SForm.evalZ,SForm.eval]⟩
   rw [← hmem_iff r₁ s₁,hfib k,hmem_iff r₂ s₂]
 have hreduce : ∀ r s1 s2:A,FiberEq f r s1 r s2→ HasAut f r s1 r s2:=by
   intro r s1 s2 hfib'
   have hS1' : ∀ k:A,(k=r∨k = -r∨k=s1∨k = -s1∨k=r - s1∨k=s1 - r) ↔
                        (k=r∨k = -r∨k=s2∨k = -s2∨k=r - s2∨k=s2 - r):=by
     intro k
     have hmem_iff : ∀ r' s':A,
         a ∈ {val:ℝ | ∃ u v:ℤ,u•r'+v•s'=k∧f.evalZ u v=val} ↔
         (k=r'∨k = -r'∨k=s'∨k = -s'∨k=r' - s'∨k=s' - r'):=by
       intro r' s';constructor
       · rintro ⟨u,v,huv,heval⟩
         have h1:(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=1:=by
           simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
         rcases hex_norm1_sols (by exact_mod_cast h1) with
           ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
           simp only [one_zsmul,neg_zsmul,zero_zsmul,add_zero,zero_add] at huv
         · exact Or.inl huv.symm
         · exact Or.inr (Or.inl huv.symm)
         · exact Or.inr (Or.inr (Or.inl huv.symm))
         · exact Or.inr (Or.inr (Or.inr (Or.inl huv.symm)))
         · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv,sub_eq_add_neg])))))
         · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← huv,sub_eq_add_neg,add_comm])))))
       · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
         · exact ⟨1,0,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
         · exact ⟨-1,0,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
         · exact ⟨0,1,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
         · exact ⟨0,-1,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
         · exact ⟨1,-1,by simp [sub_eq_add_neg],by simp [f,SForm.evalZ,SForm.eval]⟩
         · exact ⟨-1,1,by simp [sub_eq_add_neg,add_comm],by simp [f,SForm.evalZ,SForm.eval]⟩
     rw [← hmem_iff r s1,hfib' k,hmem_iff r s2]
   have hS3' : ∀ k:A,
       (k=r+s1∨k = -(r+s1)∨k=2•r - s1∨k=s1 - 2•r∨k=r - 2•s1∨k=2•s1 - r) ↔
       (k=r+s2∨k = -(r+s2)∨k=2•r - s2∨k=s2 - 2•r∨k=r - 2•s2∨k=2•s2 - r):=by
     intro k
     have hmem3 : ∀ r' s':A,
         3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r'+v•s'=k∧f.evalZ u v=val} ↔
         (k=r'+s'∨k = -(r'+s')∨k=2•r' - s'∨k=s' - 2•r'∨k=r' - 2•s'∨k=2•s' - r'):=by
       intro r' s';constructor
       · rintro ⟨u,v,huv,heval⟩
         have h3:(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
           simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
         rcases hex_norm3_sols (by exact_mod_cast h3) with
           ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         · exact Or.inl (by simpa using huv.symm)
         · exact Or.inr (Or.inl (by rw [← huv];simp;abel))
         · exact Or.inr (Or.inr (Or.inl (by rw [← huv];simp [two_nsmul,two_zsmul,sub_eq_add_neg])))
         · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel))))
         · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel)))))
         · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel)))))
       · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
         · exact ⟨1,1,by simp,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         · exact ⟨-1,-1,by simp;abel,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         · exact ⟨2,-1,by simp [two_nsmul,sub_eq_add_neg];abel,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         · exact ⟨-2,1,by simp [two_nsmul,sub_eq_add_neg];abel,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         · exact ⟨1,-2,by simp [two_nsmul,sub_eq_add_neg];abel,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         · exact ⟨-1,2,by simp [two_nsmul,sub_eq_add_neg];abel,by simp [f,SForm.evalZ,SForm.eval];ring⟩
     rw [← hmem3 r s1,hfib' k,hmem3 r s2]
   have hT0 : ∀ x y:A,HasAut f x y x (x - y):=fun x y =>
     ⟨1,1,0,-1,Or.inr (by norm_num),
      fun u v=>by simp only [f,SForm.eval];push_cast;ring,by simp,by simp [sub_eq_add_neg]⟩
   have hnegI : ∀ x y:A,HasAut f x y (-x) (-y):=fun x y =>
     ⟨-1,0,0,-1,Or.inl (by norm_num),
      fun u v=>by simp only [f,SForm.eval];push_cast;ring,by simp,by simp⟩
   have h5_kill : ∀ x:A,x+x+x+x+x=0 →
       (x+x=0∨x+x+x=0∨x+x+x+x=0)→ x=0:=by
     intro x h5 hc
     rcases hc with h2 | h3 | h4
     · have hx:x=(x+x+x+x+x) - (x+x) - (x+x):=by abel
       rw [h5,h2] at hx;simpa using hx
     · have h2:x+x=0:=by
         have:x+x=(x+x+x+x+x) - (x+x+x):=by abel
         rw [h5,h3] at this;simpa using this
       have hx:x=(x+x+x) - (x+x):=by abel
       rw [h3,h2] at hx;simpa using hx
     · have hx:x=(x+x+x+x+x) - (x+x+x+x):=by abel
       rw [h5,h4] at hx;simpa using hx
   have h5_norm3_a : ∀(x:A) (u v:ℤ),x+x+x+x+x=0 →
       u^2+u*v+v^2=3→ u•x+v•(x+x)=x→ x=0:=by
     intro x u v h5 h3 huv
     rcases hex_norm3_sols h3 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact h5_kill x h5 (Or.inl (by simp only [one_zsmul] at huv;have:=congrArg (fun z=>z - x) huv;convert this using 1<;>abel))
     · exact h5_kill x h5 (Or.inr (Or.inr (by simp only [neg_zsmul,one_zsmul] at huv;have:=congrArg (fun z=>z+(x+x+x)) huv;convert this.symm using 1<;>abel)))
     · simp only [two_zsmul,neg_zsmul,one_zsmul] at huv;have:(0:A)=x:=by convert huv using 1;abel
       exact this.symm
     · simp only [neg_zsmul,two_zsmul,one_zsmul] at huv;have:(0:A)=x:=by convert huv using 1;abel
       exact this.symm
     · exact h5_kill x h5 (Or.inr (Or.inr (by simp only [one_zsmul,neg_zsmul,two_zsmul] at huv;have:=congrArg (fun z=>z - x) huv;have:=congrArg (fun z=>-z) this;convert this using 1<;>abel)))
     · exact h5_kill x h5 (Or.inl (by simp only [one_zsmul,neg_zsmul,two_zsmul] at huv;have:=congrArg (fun z=>z - x) huv;convert this using 1<;>abel))
   have h5_norm3_b : ∀(x:A) (u v:ℤ),x+x+x+x+x=0 →
       u^2+u*v+v^2=3→ u•(2•x)+v•(-(2•x)) = -(x+x+x)→ x=0:=by
     intro x u v h5 h3 huv
     have h9_kill:x+x+x+x+x+x+x+x+x=0→ x=0:=fun h9 =>
       h5_kill x h5 (Or.inr (Or.inr (by
         have:x+x+x+x=(x+x+x+x+x+x+x+x+x) - (x+x+x+x+x):=by abel
         rw [h9,h5] at this;simpa using this)))
     rcases hex_norm3_sols h3 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact h5_kill x h5 (Or.inr (Or.inl (by simp only [one_zsmul,two_nsmul] at huv;have:=congrArg (fun z=>-z) huv;convert this.symm using 1<;>abel)))
     · exact h5_kill x h5 (Or.inr (Or.inl (by simp only [neg_zsmul,one_zsmul,neg_neg,two_nsmul] at huv;have:=congrArg (fun z=>-z) huv;convert this.symm using 1<;>abel)))
     · exact h9_kill (by simp only [two_zsmul,neg_zsmul,one_zsmul,neg_neg,two_nsmul] at huv;have:=congrArg (fun z=>z+(x+x+x)) huv;convert this using 1<;>abel)
     · exact h5_kill x h5 (Or.inr (Or.inl (by simp only [neg_zsmul,two_zsmul,one_zsmul,two_nsmul] at huv;have:=congrArg (fun z=>z+(x+x+x+x+x+x)) huv;convert this.symm using 1<;>abel)))
     · exact h9_kill (by simp only [one_zsmul,neg_zsmul,two_zsmul,smul_neg,neg_neg,two_nsmul] at huv;have:=congrArg (fun z=>z+(x+x+x)) huv;convert this using 1<;>abel)
     · exact h5_kill x h5 (Or.inr (Or.inl (by simp only [one_zsmul,neg_zsmul,two_zsmul,smul_neg,two_nsmul] at huv;have:=congrArg (fun z=>z+(x+x+x+x+x+x)) huv;convert this.symm using 1<;>abel)))
   have hkill_neg : ∀ s:A,FiberEq f r s r (-s)→ HasAut f r s r (-s):=by
     intro s hfn
     have h1_in:r+s=r∨r+s = -r∨r+s=s∨r+s = -s∨r+s=r - s∨r+s=s - r:=by
       have hmem:a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•(-s)=r+s∧f.evalZ u v=val} :=
         ⟨1,-1,by simp,by simp [f,SForm.evalZ,SForm.eval]⟩
       rw [← hfn (r+s)] at hmem
       obtain ⟨u,v,huv,heval⟩:=hmem
       have h1:(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=1:=by
         simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
       rcases hex_norm1_sols (by exact_mod_cast h1) with
         ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
         simp only [one_zsmul,neg_zsmul,zero_zsmul,add_zero,zero_add] at huv
       · exact Or.inl huv.symm
       · exact Or.inr (Or.inl huv.symm)
       · exact Or.inr (Or.inr (Or.inl huv.symm))
       · exact Or.inr (Or.inr (Or.inr (Or.inl huv.symm)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv,sub_eq_add_neg])))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← huv,sub_eq_add_neg,add_comm])))))
     have h0_S3 : ∀ k:A,
         3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s=k∧f.evalZ u v=val} →
         k=r+s∨k = -(r+s)∨k=2•r - s∨k=s - 2•r∨k=r - 2•s∨k=2•s - r:=by
       intro k ⟨u,v,huv,heval⟩
       have h3:(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
         simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
       rcases hex_norm3_sols (by exact_mod_cast h3) with
         ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       · exact Or.inl (by simpa using huv.symm)
       · exact Or.inr (Or.inl (by rw [← huv];simp;abel))
       · exact Or.inr (Or.inr (Or.inl (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel)))
       · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel)))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← huv];simp [two_nsmul,sub_eq_add_neg];abel)))))
     rcases h1_in with h | h | h | h | h | h
     · have hs0:s=0:=by have:=congrArg (fun z=>z - r) h;simpa using this
       rw [hs0,neg_zero];exact hasAut_refl f r 0
     ·
       have hs_eq:s = -(r+r):=by
         have:=congrArg (fun z=>z - r) h
         rw [add_sub_cancel_left] at this
         rw [this];abel
       have h0_mem:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s=0∧f.evalZ u v=val}:=by
         rw [hfn 0];refine ⟨2,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         rw [hs_eq];simp [two_zsmul]
       rcases h0_S3 0 h0_mem with h3 | h3 | h3 | h3 | h3 | h3
       · have hr0:r=0:=by rw [h] at h3;simpa using h3.symm
         rw [hr0];simpa using hnegI 0 s
       · have hr0:r=0:=by rw [h,neg_neg] at h3;exact h3.symm
         rw [hr0];simpa using hnegI 0 s
       · have hseq:s = -s:=by
           rw [hs_eq] at h3 ⊢;simp only [two_nsmul] at h3
           have:=congrArg (fun z=>z - (r+r)) h3
           convert this using 1<;>abel
         rw [← hseq];exact hasAut_refl f r s
       · have hseq:s = -s:=by
           rw [hs_eq] at h3 ⊢;simp only [two_nsmul] at h3
           have:=congrArg (fun z=>z+(r+r)) h3
           convert this.symm using 1<;>abel
         rw [← hseq];exact hasAut_refl f r s
       · have h5':r+r+r+r+r=0:=by
           rw [hs_eq] at h3;simp only [two_nsmul] at h3
           convert h3.symm using 1;abel
         have hr_mem:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•(-s)=r∧f.evalZ u v=val}:=by
           rw [← hfn r];refine ⟨-1,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
           rw [hs_eq];simp
         obtain ⟨u,v,huv,heval⟩:=hr_mem
         have h3':(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
           simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
         have hr0:r=0:=h5_norm3_a r u v h5' (by exact_mod_cast h3') (by rwa [hs_eq,neg_neg] at huv)
         rw [hr0];simpa using hnegI 0 s
       · have h5':r+r+r+r+r=0:=by
           rw [hs_eq] at h3;simp only [two_nsmul] at h3
           have:=congrArg (fun z=>-z) h3;convert this.symm using 1<;>abel
         have hr_mem:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•(-s)=r∧f.evalZ u v=val}:=by
           rw [← hfn r];refine ⟨-1,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
           rw [hs_eq];simp
         obtain ⟨u,v,huv,heval⟩:=hr_mem
         have h3':(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
           simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
         have hr0:r=0:=h5_norm3_a r u v h5' (by exact_mod_cast h3') (by rwa [hs_eq,neg_neg] at huv)
         rw [hr0];simpa using hnegI 0 s
     ·
       have hr0:r=0:=by have:=congrArg (fun z=>z - s) h;simpa using this
       rw [hr0];simpa using hnegI 0 s
     ·
       have hr_eq:r = -(s+s):=by
         have:=congrArg (fun z=>z - s) h
         rw [add_sub_cancel_right] at this
         rw [this];abel
       have h0_mem:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s=0∧f.evalZ u v=val}:=by
         rw [hfn 0];refine ⟨1,-2,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
         rw [hr_eq];simp [two_zsmul]
       rcases h0_S3 0 h0_mem with h3 | h3 | h3 | h3 | h3 | h3
       · have hs0:s=0:=by rw [h] at h3;simpa using h3.symm
         rw [hs0,neg_zero];exact hasAut_refl f r 0
       · have hs0:s=0:=by rw [h,neg_neg] at h3;exact h3.symm
         rw [hs0,neg_zero];exact hasAut_refl f r 0
       · have h5':s+s+s+s+s=0:=by
           rw [hr_eq] at h3;simp only [two_nsmul] at h3
           have:=congrArg (fun z=>-z) h3;convert this.symm using 1<;>abel
         have hs_mem:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•(-s)=s∧f.evalZ u v=val}:=by
           rw [← hfn s];refine ⟨-1,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
           rw [hr_eq];simp
         obtain ⟨u,v,huv,heval⟩:=hs_mem
         have h3':(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
           simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
         have hs0:s=0:=by
           have h3Z:u^2+u*v+v^2=3:=by exact_mod_cast h3'
           refine h5_norm3_a s (-v) (-u) h5' (by linear_combination h3Z) ?_
           rw [hr_eq] at huv
           rw [neg_zsmul,neg_zsmul,add_comm]
           simpa [smul_neg] using huv
         rw [hs0,neg_zero];exact hasAut_refl f r 0
       · have h5':s+s+s+s+s=0:=by
           rw [hr_eq] at h3;simp only [two_nsmul] at h3
           convert h3.symm using 1;abel
         have hs_mem:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•(-s)=s∧f.evalZ u v=val}:=by
           rw [← hfn s];refine ⟨-1,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
           rw [hr_eq];simp
         obtain ⟨u,v,huv,heval⟩:=hs_mem
         have h3':(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
           simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
         have hs0:s=0:=by
           have h3Z:u^2+u*v+v^2=3:=by exact_mod_cast h3'
           refine h5_norm3_a s (-v) (-u) h5' (by linear_combination h3Z) ?_
           rw [hr_eq] at huv
           rw [neg_zsmul,neg_zsmul,add_comm]
           simpa [smul_neg] using huv
         rw [hs0,neg_zero];exact hasAut_refl f r 0
       · have hr_neg : -r=r:=by
           rw [hr_eq] at h3 ⊢;simp only [two_nsmul] at h3
           have:=congrArg (fun z=>z+(s+s)) h3
           convert this using 1<;>abel
         have:=hnegI r s;rwa [hr_neg] at this
       · have hr_neg : -r=r:=by
           rw [hr_eq] at h3 ⊢;simp only [two_nsmul] at h3
           have:=congrArg (fun z=>z - (s+s)) h3
           convert this.symm using 1<;>abel
         have:=hnegI r s;rwa [hr_neg] at this
     ·
       have hs_eq:s = -s:=by
         have:=congrArg (fun z=>z - r) h
         simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
       rw [← hs_eq];exact hasAut_refl f r s
     ·
       have hr_eq : -r=r:=by
         have:=congrArg (fun z=>z - s) h
         simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this.symm
       have:=hnegI r s;rwa [hr_eq] at this
   have hs2_in:=(hS1' s2).mpr (Or.inr (Or.inr (Or.inl rfl)))
   rcases hs2_in with hs2 | hs2 | hs2 | hs2 | hs2 | hs2
   ·
     rw [hs2] at hS1' hS3' hfib' ⊢
     have hs1_in:=(hS1' s1).mp (Or.inr (Or.inr (Or.inl rfl)))
     rcases hs1_in with h | h | h | h | h | h
     · rw [h];exact hasAut_refl f r r
     ·
       rw [h] at hS3' ⊢
       have h0_in:=(hS3' 0).mp (Or.inl (by abel))
       have hr_eq : -r=r:=by
         rcases h0_in with h3 | h3 | h3 | h3 | h3 | h3
         · have:r+r=0:=h3.symm
           have:=congrArg (fun z=>z - r) this;simpa using this.symm
         · have:r+r=0:=neg_eq_zero.mp h3.symm
           have:=congrArg (fun z=>z - r) this;simpa using this.symm
         · have hr0:r=0:=by
             have:2•r - r=r:=by rw [two_nsmul];abel
             rw [this] at h3;exact h3.symm
           simp [hr0]
         · have hr0:r=0:=by
             have:r - 2•r = -r:=by rw [two_nsmul];abel
             rw [this] at h3;exact neg_eq_zero.mp h3.symm
           simp [hr0]
         · have hr0:r=0:=by
             have:r - 2•r = -r:=by rw [two_nsmul];abel
             rw [this] at h3;exact neg_eq_zero.mp h3.symm
           simp [hr0]
         · have hr0:r=0:=by
             have:2•r - r=r:=by rw [two_nsmul];abel
             rw [this] at h3;exact h3.symm
           simp [hr0]
       rw [hr_eq];exact hasAut_refl f r r
     · rw [h];exact hasAut_refl f r r
     ·
       have h':s1 = -r:=h
       rw [h'] at hS3' ⊢
       have h0_in:=(hS3' 0).mp (Or.inl (by abel))
       have hr_eq : -r=r:=by
         rcases h0_in with h3 | h3 | h3 | h3 | h3 | h3
         · have:=congrArg (fun z=>z - r) h3.symm;simpa using this.symm
         · have:=congrArg (fun z=>z - r) (neg_eq_zero.mp h3.symm);simpa using this.symm
         · have:r=0:=by rw [show 2•r - r=r by rw [two_nsmul];abel] at h3;exact h3.symm
           simp [this]
         · have:r=0:=by rw [show r - 2•r = -r by rw [two_nsmul];abel] at h3;exact neg_eq_zero.mp h3.symm
           simp [this]
         · have:r=0:=by rw [show r - 2•r = -r by rw [two_nsmul];abel] at h3;exact neg_eq_zero.mp h3.symm
           simp [this]
         · have:r=0:=by rw [show 2•r - r=r by rw [two_nsmul];abel] at h3;exact h3.symm
           simp [this]
       rw [hr_eq];exact hasAut_refl f r r
     ·
       rw [sub_self] at h;rw [h]
       simpa using hT0 r 0
     · rw [sub_self] at h;rw [h]
       simpa using hT0 r 0
   ·
     rw [hs2] at hS1' hS3' hfib' ⊢
     have h0_in:=(hS3' 0).mpr (Or.inl (by abel))
     rcases h0_in with h3 | h3 | h3 | h3 | h3 | h3
     · have hs1:s1 = -r:=by have:=congrArg (fun z=>z - r) h3.symm;simpa using this
       rw [hs1];exact hasAut_refl f r (-r)
     · have hs1:s1 = -r:=by
         have:=congrArg (fun z=>z - r) (neg_eq_zero.mp h3.symm);simpa using this
       rw [hs1];exact hasAut_refl f r (-r)
     ·
       have hs1:s1=2•r:=(sub_eq_zero.mp h3.symm).symm
       rw [hs1]
       have:=hT0 r (2•r)
       simpa [show r - 2•r = -r by rw [two_nsmul];abel] using this
     · have hs1:s1=2•r:=sub_eq_zero.mp h3.symm
       rw [hs1]
       have:=hT0 r (2•r)
       simpa [show r - 2•r = -r by rw [two_nsmul];abel] using this
     ·
       have hr_eq:r=2•s1:=sub_eq_zero.mp h3.symm
       have hs1_in:=(hS1' s1).mp (Or.inr (Or.inr (Or.inl rfl)))
       rw [hr_eq] at hs1_in hfib' ⊢
       have hcases:s1 = -(2•s1)∨s1=0:=by
         rcases hs1_in with h | h | h | h | h | h
         · right;have:=congrArg (fun z=>z - s1) h;simpa [two_nsmul] using this.symm
         · left;exact h
         · left;exact h
         · right;have:=congrArg (fun z=>z - s1) h;simpa [two_nsmul] using this.symm
         ·
           left
           have h3s:s1+s1+s1=0:=by
             simp only [two_nsmul] at h
             have:=congrArg (fun z=>z - s1) h
             convert this.symm using 1<;>abel
           have:=congrArg (fun z=>z - (s1+s1)) h3s
           simp only [two_nsmul];convert this using 1<;>abel
         ·
           right
           have h5s:s1+s1+s1+s1+s1=0:=by
             simp only [two_nsmul] at h
             have:=congrArg (fun z=>z+(s1+s1)+(s1+s1)) h
             convert this using 1<;>abel
           have h2s_in:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•(2•s1)+v•(-(2•s1)) = -(s1+s1+s1)∧f.evalZ u v=val}:=by
             rw [← hfib' (-(s1+s1+s1))]
             refine ⟨-1,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
             simp only [one_zsmul,neg_zsmul,two_nsmul];abel
           obtain ⟨u,v,huv,heval⟩:=h2s_in
           have h3':(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
             simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
           exact h5_norm3_b s1 u v h5s (by exact_mod_cast h3') huv
       rcases hcases with heq | h0
       · rw [← heq];exact hasAut_refl f (2•s1) s1
       · rw [h0];simp;exact hasAut_refl f 0 0
     · have hr_eq:r=2•s1:=(sub_eq_zero.mp h3.symm).symm
       have hs1_in:=(hS1' s1).mp (Or.inr (Or.inr (Or.inl rfl)))
       rw [hr_eq] at hs1_in hfib' ⊢
       have hcases:s1 = -(2•s1)∨s1=0:=by
         rcases hs1_in with h | h | h | h | h | h
         · right;have:=congrArg (fun z=>z - s1) h;simpa [two_nsmul] using this.symm
         · left;exact h
         · left;exact h
         · right;have:=congrArg (fun z=>z - s1) h;simpa [two_nsmul] using this.symm
         · left
           have h3s:s1+s1+s1=0:=by
             simp only [two_nsmul] at h
             have:=congrArg (fun z=>z - s1) h
             convert this.symm using 1<;>abel
           have:=congrArg (fun z=>z - (s1+s1)) h3s
           simp only [two_nsmul];convert this using 1<;>abel
         · right
           have h5s:s1+s1+s1+s1+s1=0:=by
             simp only [two_nsmul] at h
             have:=congrArg (fun z=>z+(s1+s1)+(s1+s1)) h
             convert this using 1<;>abel
           have h2s_in:3*a ∈ {val:ℝ | ∃ u v:ℤ,u•(2•s1)+v•(-(2•s1)) = -(s1+s1+s1)∧f.evalZ u v=val}:=by
             rw [← hfib' (-(s1+s1+s1))]
             refine ⟨-1,-1,?_,by simp [f,SForm.evalZ,SForm.eval];ring⟩
             simp only [one_zsmul,neg_zsmul,two_nsmul];abel
           obtain ⟨u,v,huv,heval⟩:=h2s_in
           have h3':(u:ℝ)^2+(u:ℝ)*(v:ℝ)+(v:ℝ)^2=3:=by
             simp only [f,SForm.evalZ,SForm.eval] at heval;nlinarith
           exact h5_norm3_b s1 u v h5s (by exact_mod_cast h3') huv
       rcases hcases with heq | h0
       · rw [← heq];exact hasAut_refl f (2•s1) s1
       · rw [h0];simp;exact hasAut_refl f 0 0
   · rw [hs2];exact hasAut_refl f r s1
   · rw [hs2] at hfib' ⊢;exact hkill_neg s1 hfib'
   · rw [hs2];exact hT0 r s1
   ·
     have h1:=hT0 r s1
     have hs2':s2 = -(r - s1):=by rw [hs2];abel
     rw [hs2'] at hfib' ⊢
     have hfib'':FiberEq f r (r - s1) r (-(r - s1)) :=
       fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib'
     exact hasAut_trans h1 (hkill_neg (r - s1) hfib'')
 have hr2_in:=(hS1 r₂).mpr (Or.inl rfl)
 rcases hr2_in with h | h | h | h | h | h
 · rw [h] at hfib ⊢;exact hreduce r₁ s₁ s₂ hfib
 · have h1:HasAut f r₁ s₁ (-r₁) (-s₁) :=
     ⟨-1,0,0,-1,Or.inl (by norm_num),fun x y=>by simp only [f,SForm.eval];push_cast;ring,by simp,by simp⟩
   rw [h] at hfib ⊢
   exact hasAut_trans h1 (hreduce (-r₁) (-s₁) s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
 · have h1:HasAut f r₁ s₁ s₁ r₁ :=
     ⟨0,1,1,0,Or.inr (by norm_num),fun x y=>by simp only [f,SForm.eval];push_cast;ring,by simp,by simp⟩
   rw [h] at hfib ⊢
   exact hasAut_trans h1 (hreduce s₁ r₁ s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
 · have h1:HasAut f r₁ s₁ (-s₁) (-r₁) :=
     ⟨0,-1,-1,0,Or.inr (by norm_num),fun x y=>by simp only [f,SForm.eval];push_cast;ring,by simp,by simp⟩
   rw [h] at hfib ⊢
   exact hasAut_trans h1 (hreduce (-s₁) (-r₁) s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
 · have h1:HasAut f r₁ s₁ (r₁ - s₁) r₁ :=
     ⟨1,1,-1,0,Or.inl (by norm_num),fun x y=>by simp only [f,SForm.eval];push_cast;ring,
      by simp [sub_eq_add_neg],by simp⟩
   rw [h] at hfib ⊢
   exact hasAut_trans h1 (hreduce (r₁ - s₁) r₁ s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
 · have h1:HasAut f r₁ s₁ (s₁ - r₁) (-r₁) :=
     ⟨-1,-1,1,0,Or.inl (by norm_num),fun x y=>by simp only [f,SForm.eval];push_cast;ring,
      by simp [sub_eq_add_neg,add_comm],by simp⟩
   rw [h] at hfib ⊢
   exact hasAut_trans h1 (hreduce (s₁ - r₁) (-r₁) s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
set_option maxHeartbeats 800000 in
theorem reduced_aut_of_fiber_values {A:Type*} [AddCommGroup A]
   {f:SForm} (hf:f.Reduced) (r₁ s₁ r₂ s₂:A)
   (hfib:FiberEq f r₁ s₁ r₂ s₂) :
   HasAut f r₁ s₁ r₂ s₂:=by
 have ⟨ha,hb0,hba,hac⟩:=hf
 have hneg_aut : ∀ r s:A,HasAut f r s (-r) (-s):=fun r s =>
   ⟨-1,0,0,-1,Or.inl (by norm_num),
    fun x y=>by simp only [SForm.eval];push_cast;ring,by simp,by simp⟩
 rcases lt_or_eq_of_le hac with hlt | heq_ac
 ·
   have hr_pm:r₂=r₁∨r₂ = -r₁:=by
     have hmem:f.a ∈ {val:ℝ | ∃ u v:ℤ,u•r₂+v•s₂=r₂∧f.evalZ u v=val} :=
       ⟨1,0,by simp,by simp [SForm.evalZ,SForm.eval]⟩
     rw [← hfib r₂] at hmem
     obtain ⟨u,v,huv,heval⟩:=hmem
     rcases evalZ_eq_a_of_a_lt_c hf hlt heval with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · left;simpa using huv.symm
     · right;simpa using huv.symm
   suffices hsame_r : ∀ r s1 s2:A,FiberEq f r s1 r s2→ HasAut f r s1 r s2 by
     rcases hr_pm with hr | hr
     · rw [hr] at hfib ⊢;exact hsame_r r₁ s₁ s₂ hfib
     · rw [hr] at hfib ⊢
       have h1:=hneg_aut r₁ s₁
       exact hasAut_trans h1
         (hsame_r (-r₁) (-s₁) s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
   intro r s1 s2 hfib'
   rcases lt_or_eq_of_le hba with hba_lt | hba_eq
   ·
     have hs_pm:s2=s1∨s2 = -s1:=by
       have hmem2:f.c ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s2=s2∧f.evalZ u v=val} :=
         ⟨0,1,by simp,by simp [SForm.evalZ,SForm.eval]⟩
       rw [← hfib' s2] at hmem2
       obtain ⟨u,v,huv,heval⟩:=hmem2
       rcases evalZ_eq_c_of_a_lt_c_lt_ba hf hlt hba_lt heval with ⟨rfl,rfl | rfl⟩ | ⟨rfl,hu2⟩
       · left;simpa using huv.symm
       · right;simpa using huv.symm
       ·
         have hs2_ur:s2=u•r:=by simpa using huv.symm
         have hmem1:f.c ∈ {val:ℝ | ∃ u' v':ℤ,u'•r+v'•s1=s1∧f.evalZ u' v'=val} :=
           ⟨0,1,by simp,by simp [SForm.evalZ,SForm.eval]⟩
         rw [hfib' s1] at hmem1
         obtain ⟨u',v',huv',heval'⟩:=hmem1
         rcases evalZ_eq_c_of_a_lt_c_lt_ba hf hlt hba_lt heval' with ⟨rfl,rfl | rfl⟩ | ⟨rfl,hu'2⟩
         · left;simpa using huv'
         · right;simpa using (neg_eq_iff_eq_neg.mp (by simpa using huv' : -s2=s1))
         · have hsq:u'^2=u^2:=by exact_mod_cast (show (u':ℝ)^2=(u:ℝ)^2 by nlinarith)
           rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
           · left;rw [hs2_ur];simpa using huv'
           · right;rw [hs2_ur];simp at huv';rw [← huv'];simp
     rcases hs_pm with hs | hs
     · rw [hs];exact hasAut_refl f r s1
     · rw [hs] at hfib' ⊢
       rcases eq_or_lt_of_le hb0 with hb_eq0 | hb_pos
       · exact ⟨1,0,0,-1,Or.inr (by norm_num),
           fun x y=>by simp only [SForm.eval,← hb_eq0];push_cast;ring,by simp,by simp⟩
       ·
         have hnot_both:(∀ k:ℤ,(k:ℝ)^2*f.a≠f.c+f.a+((-1:ℤ):ℝ)*f.b) ∨
                          (∀ k:ℤ,(k:ℝ)^2*f.a≠f.c+f.a+((1:ℤ):ℝ)*f.b):=by
           by_contra hboth;push Not at hboth
           obtain ⟨⟨k1,hk1⟩,⟨k2,hk2⟩⟩:=hboth
           have hk1_pos:1≤ k1.natAbs:=by
             by_contra h0;have:k1=0:=by omega
             subst this;push_cast at hk1;linarith
           have hk2_pos:1≤ k2.natAbs:=by
             by_contra h0;have:k2=0:=by omega
             subst this;push_cast at hk2;linarith
           have hk1sq:((k1.natAbs:ℕ):ℝ)^2=(k1:ℝ)^2:=by
             rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (k1:ℝ)
           have hk2sq:((k2.natAbs:ℕ):ℝ)^2=(k2:ℝ)^2:=by
             rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact sq_abs (k2:ℝ)
           have hkeq:=no_two_sq_in_open2 hk1_pos hk2_pos (L:=f.c/f.a)
             (by rw [div_lt_iff₀ ha,hk1sq];push_cast at hk1;linarith)
             (by have hdiv:f.c/f.a+2=(f.c+2*f.a)/f.a:=by field_simp
                 rw [hdiv,lt_div_iff₀ ha,hk1sq];push_cast at hk1;linarith)
             (by rw [div_lt_iff₀ ha,hk2sq];push_cast at hk2;linarith)
             (by have hdiv:f.c/f.a+2=(f.c+2*f.a)/f.a:=by field_simp
                 rw [hdiv,lt_div_iff₀ ha,hk2sq];push_cast at hk2;linarith)
           have hsq_eq:(k1:ℝ)^2=(k2:ℝ)^2:=by rw [← hk1sq,← hk2sq,hkeq]
           push_cast at hk1 hk2;nlinarith
         have hpm_done : ∀ s:ℤ,(s=1∨s = -1) →
             (∀ k:ℤ,(k:ℝ)^2*f.a≠f.c+f.a+(s:ℝ)*f.b)→ HasAut f r s1 r (-s1):=by
           intro s hs hnsq
           have hmem:f.c+f.a+(s:ℝ)*f.b ∈
               {val:ℝ | ∃ u v:ℤ,u•r+v•(-s1)=s•r - s1∧f.evalZ u v=val}:=by
             refine ⟨s,1,by simp [sub_eq_add_neg],?_⟩
             rcases hs with rfl | rfl<;>(simp only [SForm.evalZ,SForm.eval];push_cast;ring)
           rw [← hfib' (s•r - s1)] at hmem
           obtain ⟨u,v,huv,heval⟩:=hmem
           rcases evalZ_eq_c_add_a_pm_b hf hlt hb_pos hba_lt s hs hnsq heval with ⟨hu,hv⟩ | ⟨hu,hv⟩
           · rw [hu,hv] at huv
             have hs_eq:s1 = -s1:=by
               have:=congrArg (fun z=>z - s•r) huv
               simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
             rw [← hs_eq];exact hasAut_refl f r s1
           · rw [hu,hv] at huv
             have hr_eq : -r=r:=by
               have h1:(-s)•r+(-1:ℤ)•s1=s•r - s1:=huv
               rcases hs with rfl | rfl
               · have:=congrArg (fun z=>z+s1) h1
                 simpa [sub_eq_add_neg] using this
               · have:=congrArg (fun z=>z+s1) h1
                 simpa [sub_eq_add_neg] using this.symm
             have:=hneg_aut r s1;rwa [hr_eq] at this
         rcases hnot_both with h1 | h2
         · exact hpm_done (-1) (Or.inr rfl) h1
         · exact hpm_done 1 (Or.inl rfl) h2
   ·
     have hT0:HasAut f r s1 r (r - s1) :=
       ⟨1,1,0,-1,Or.inr (by norm_num),
        fun x y=>by simp only [SForm.eval,hba_eq];push_cast;ring,by simp,by simp [sub_eq_add_neg]⟩
     have hnegT0:HasAut f r s1 (-r) (s1 - r) :=
       ⟨-1,-1,0,1,Or.inr (by norm_num),
        fun x y=>by simp only [SForm.eval,hba_eq];push_cast;ring,by simp,by simp [sub_eq_add_neg,add_comm]⟩
     by_cases hcsq : ∃ k:ℤ,(k:ℝ)^2*f.a=f.c
     ·
       obtain ⟨k,hkc⟩:=hcsq
       have hk2:2≤ |k|:=by
         by_contra hlt2
         have hle1 : |k| ≤ 1:=by omega
         have hksq1:(k:ℝ)^2≤ 1:=by
           have h1 : |(k:ℝ)| ≤ 1:=by exact_mod_cast hle1
           have h2 : |(k:ℝ)|^2≤ 1:=by nlinarith [abs_nonneg (k:ℝ)]
           rwa [sq_abs] at h2
         nlinarith
       have h2a_iff : ∀ t:A,
           (t=r+s1∨t = -(r+s1)∨t=3•r - (r+s1)∨t = -(3•r - (r+s1))) ↔
           (t=r+s2∨t = -(r+s2)∨t=3•r - (r+s2)∨t = -(3•r - (r+s2))):=by
         intro t
         have hmem : ∀ s':A,
             f.c+2*f.a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s'=t∧f.evalZ u v=val} ↔
             (t=r+s'∨t = -(r+s')∨t=3•r - (r+s')∨t = -(3•r - (r+s'))):=by
           intro s';constructor
           · rintro ⟨u,v,huv,heval⟩
             rcases evalZ_eq_c_add_2a_of_ba hf hba_eq hk2 hkc.symm heval with
               ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact Or.inl (by simpa using huv.symm)
             · exact Or.inr (Or.inl (by rw [← huv];simp;abel))
             · exact Or.inr (Or.inr (Or.inr (by rw [← huv];simp [show (3:ℕ)•r=r+r+r by abel];abel)))
             · exact Or.inr (Or.inr (Or.inl (by rw [← huv];simp [show (3:ℕ)•r=r+r+r by abel];abel)))
           · rintro (rfl | rfl | rfl | rfl)
             · exact ⟨1,1,by simp,by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
             · exact ⟨-1,-1,by simp;abel,by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
             · exact ⟨2,-1,by simp [show (3:ℕ)•r=r+r+r by abel];abel,
                 by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
             · exact ⟨-2,1,by simp [show (3:ℕ)•r=r+r+r by abel];abel,
                 by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
         rw [← hmem s1,hfib' t,hmem s2]
       have h6a_iff : ∀ t:A,
           (t=2•r+s1∨t = -(2•r+s1)∨t=5•r - (2•r+s1)∨t = -(5•r - (2•r+s1))) ↔
           (t=2•r+s2∨t = -(2•r+s2)∨t=5•r - (2•r+s2)∨t = -(5•r - (2•r+s2))):=by
         intro t
         have hmem : ∀ s':A,
             f.c+6*f.a ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s'=t∧f.evalZ u v=val} ↔
             (t=2•r+s'∨t = -(2•r+s')∨t=5•r - (2•r+s')∨t = -(5•r - (2•r+s'))):=by
           intro s';constructor
           · rintro ⟨u,v,huv,heval⟩
             rcases evalZ_eq_c_add_6a_of_ba hf hba_eq hk2 hkc.symm heval with
               ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact Or.inl (by rw [← huv];simp [two_nsmul];abel)
             · exact Or.inr (Or.inl (by rw [← huv];simp [two_nsmul];abel))
             · exact Or.inr (Or.inr (Or.inr (by rw [← huv];simp [show (5:ℕ)•r=r+r+r+r+r by abel,two_nsmul];abel)))
             · exact Or.inr (Or.inr (Or.inl (by rw [← huv];simp [show (5:ℕ)•r=r+r+r+r+r by abel,two_nsmul];abel)))
           · rintro (rfl | rfl | rfl | rfl)
             · exact ⟨2,1,by simp [two_nsmul];abel,by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
             · exact ⟨-2,-1,by simp [two_nsmul];abel,by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
             · exact ⟨3,-1,by simp [show (5:ℕ)•r=r+r+r+r+r by abel,two_nsmul];abel,
                 by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
             · exact ⟨-3,1,by simp [show (5:ℕ)•r=r+r+r+r+r by abel,two_nsmul];abel,
                 by simp [SForm.evalZ,SForm.eval,hba_eq];ring⟩
         rw [← hmem s1,hfib' t,hmem s2]
       rcases pair_sym_eq h2a_iff with h2_1 | h2_2 | ⟨h6r,h2_3⟩
       · have hs_eq:s2=s1:=by have:=congrArg (fun z=>z - r) h2_1;simpa using this
         rw [hs_eq];exact hasAut_refl f r s1
       · have hs_eq:s2=r - s1:=by
           have:=congrArg (fun z=>z - r) h2_2
           convert this using 1;simp;abel
         rw [hs_eq];exact hT0
       · rcases pair_sym_eq h6a_iff with h6_1 | h6_2 | ⟨h10r,_⟩
         · have hs_eq:s2=s1:=by have:=congrArg (fun z=>z - 2•r) h6_1;simpa using this
           rw [hs_eq];exact hasAut_refl f r s1
         · have hs_eq:s2=r - s1:=by
             have:=congrArg (fun z=>z - 2•r) h6_2
             convert this using 1;simp [two_nsmul];abel
           rw [hs_eq];exact hT0
         ·
           have h2r:2•r=0:=by
             have h12:2•(2•(3•r))=0:=by rw [h6r,smul_zero]
             have h10:2•(5•r)=0:=h10r
             have heq:2•r=2•(2•(3•r)) - 2•(5•r):=by
               simp only [← mul_nsmul];norm_num
               simp only [show (12:ℕ)•r=2•r+10•r by rw [← add_nsmul]];abel
             rw [heq,h12,h10,sub_zero]
           have hr_neg : -r=r:=by
             have:=congrArg (fun z=>z - r) h2r;simpa [two_nsmul] using this.symm
           rcases h2_3 with h3 | h3
           · have hs_eq:s2 = -s1:=by
               have:=congrArg (fun z=>z - r) h3
               have h2r':r+r=0:=by simpa [two_nsmul] using h2r
               have hsub : -(r+s1) - r = -s1 - (r+r):=by abel
               rw [add_sub_cancel_left,hsub,h2r',sub_zero] at this;exact this
             rw [hs_eq];have:=hneg_aut r s1;rwa [hr_neg] at this
           · have hs_eq:s2=s1 - r:=by
               have:=congrArg (fun z=>z - r) h3
               have h2r':r+r=0:=by simpa [two_nsmul] using h2r
               have hsub:r+s1 - 3•r - r=s1 - r - (r+r):=by
                 simp only [show (3:ℕ)•r=r+r+r by abel];abel
               rw [add_sub_cancel_left,hsub,h2r',sub_zero] at this;exact this
             rw [hs_eq];rwa [hr_neg] at hnegT0
     ·
       push Not at hcsq
       have hc_iff : ∀ t:A,
           (t=s1∨t = -s1∨t=r - s1∨t = -(r - s1)) ↔
           (t=s2∨t = -s2∨t=r - s2∨t = -(r - s2)):=by
         intro t
         have hmem : ∀ s':A,
             f.c ∈ {val:ℝ | ∃ u v:ℤ,u•r+v•s'=t∧f.evalZ u v=val} ↔
             (t=s'∨t = -s'∨t=r - s'∨t = -(r - s')):=by
           intro s';constructor
           · rintro ⟨u,v,huv,heval⟩
             rcases evalZ_eq_c_of_a_lt_c_eq_ba hf hlt hba_eq heval with
               (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,hu2⟩
             · exact Or.inl (by simpa using huv.symm)
             · exact Or.inr (Or.inl (by simpa using huv.symm))
             · exact Or.inr (Or.inr (Or.inl (by rw [← huv];simp [sub_eq_add_neg])))
             · exact Or.inr (Or.inr (Or.inr (by rw [← huv];simp [sub_eq_add_neg,add_comm])))
             · exact (hcsq u hu2).elim
           · rintro (rfl | rfl | rfl | rfl)
             · exact ⟨0,1,by simp,by simp [SForm.evalZ,SForm.eval]⟩
             · exact ⟨0,-1,by simp,by simp [SForm.evalZ,SForm.eval]⟩
             · exact ⟨1,-1,by simp [sub_eq_add_neg],by simp [SForm.evalZ,SForm.eval,hba_eq]⟩
             · exact ⟨-1,1,by simp [sub_eq_add_neg,add_comm],by simp [SForm.evalZ,SForm.eval,hba_eq]⟩
         rw [← hmem s1,hfib' t,hmem s2]
       rcases pair_sym_eq hc_iff with h1 | h2 | ⟨h2r,h3⟩
       · rw [h1];exact hasAut_refl f r s1
       · rw [h2];exact hT0
       · have hr_neg : -r=r:=by
           have:=congrArg (fun z=>z - r) h2r;simpa [two_nsmul] using this.symm
         rcases h3 with hs | hs
         · rw [hs];have:=hneg_aut r s1;rwa [hr_neg] at this
         · rw [hs];rwa [hr_neg] at hnegT0
 ·
   have hac_eq:f.c=f.a:=heq_ac.symm
   rcases lt_or_eq_of_le hba with hba_lt | hba_eq
   ·
     have hswap_aut : ∀ r s:A,HasAut f r s s r:=fun r s =>
       ⟨0,1,1,0,Or.inr (by norm_num),
        fun x y=>by simp only [SForm.eval,hac_eq];push_cast;ring,by simp,by simp⟩
     have hnorm_a : ∀ t:A,(t=r₁∨t = -r₁∨t=s₁∨t = -s₁) ↔
                             (t=r₂∨t = -r₂∨t=s₂∨t = -s₂):=by
       intro t
       have hmem : ∀ r' s':A,
           f.a ∈ {val:ℝ | ∃ u v:ℤ,u•r'+v•s'=t∧f.evalZ u v=val} ↔
           (t=r'∨t = -r'∨t=s'∨t = -s'):=by
         intro r' s';constructor
         · rintro ⟨u,v,huv,heval⟩
           rcases evalZ_eq_a_of_a_eq_c_lt_ba hf hac_eq hba_lt heval with
             ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · exact Or.inl (by simpa using huv.symm)
           · exact Or.inr (Or.inl (by simpa using huv.symm))
           · exact Or.inr (Or.inr (Or.inl (by simpa using huv.symm)))
           · exact Or.inr (Or.inr (Or.inr (by simpa using huv.symm)))
         · rintro (rfl | rfl | rfl | rfl)
           · exact ⟨1,0,by simp,by simp [SForm.evalZ,SForm.eval]⟩
           · exact ⟨-1,0,by simp,by simp [SForm.evalZ,SForm.eval]⟩
           · exact ⟨0,1,by simp,by simp [SForm.evalZ,SForm.eval,hac_eq]⟩
           · exact ⟨0,-1,by simp,by simp [SForm.evalZ,SForm.eval,hac_eq]⟩
       rw [← hmem r₁ s₁,hfib t,hmem r₂ s₂]
     suffices hsame_r : ∀ r s1 s2:A,FiberEq f r s1 r s2→ HasAut f r s1 r s2 by
       rcases (hnorm_a r₂).mpr (Or.inl rfl) with hr | hr | hr | hr
       · rw [hr] at hfib ⊢;exact hsame_r r₁ s₁ s₂ hfib
       · rw [hr] at hfib ⊢
         have h1:=hneg_aut r₁ s₁
         exact hasAut_trans h1
           (hsame_r (-r₁) (-s₁) s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
       · rw [hr] at hfib ⊢
         have h1:=hswap_aut r₁ s₁
         exact hasAut_trans h1
           (hsame_r s₁ r₁ s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
       · rw [hr] at hfib ⊢
         have h1:=hasAut_trans (hswap_aut r₁ s₁) (hneg_aut s₁ r₁)
         exact hasAut_trans h1
           (hsame_r (-s₁) (-r₁) s₂ (fiberEq_trans (fiberEq_symm (fiberEq_of_hasAut h1)) hfib))
     intro r s1 s2 hfib'
     have hnorm_a' : ∀ t:A,(t=r∨t = -r∨t=s1∨t = -s1) ↔
                              (t=r∨t = -r∨t=s2∨t = -s2):=by
       intro t
       have hmem : ∀ r' s':A,
           f.a ∈ {val:ℝ | ∃ u v:ℤ,u•r'+v•s'=t∧f.evalZ u v=val} ↔
           (t=r'∨t = -r'∨t=s'∨t = -s'):=by
         intro r' s';constructor
         · rintro ⟨u,v,huv,heval⟩
           rcases evalZ_eq_a_of_a_eq_c_lt_ba hf hac_eq hba_lt heval with
             ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · exact Or.inl (by simpa using huv.symm)
           · exact Or.inr (Or.inl (by simpa using huv.symm))
           · exact Or.inr (Or.inr (Or.inl (by simpa using huv.symm)))
           · exact Or.inr (Or.inr (Or.inr (by simpa using huv.symm)))
         · rintro (rfl | rfl | rfl | rfl)
           · exact ⟨1,0,by simp,by simp [SForm.evalZ,SForm.eval]⟩
           · exact ⟨-1,0,by simp,by simp [SForm.evalZ,SForm.eval]⟩
           · exact ⟨0,1,by simp,by simp [SForm.evalZ,SForm.eval,hac_eq]⟩
           · exact ⟨0,-1,by simp,by simp [SForm.evalZ,SForm.eval,hac_eq]⟩
       rw [← hmem r s1,hfib' t,hmem r s2]
     have hs_pm:s2=s1∨s2 = -s1:=by
       rcases (hnorm_a' s2).mpr (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
       ·
         rcases (hnorm_a' s1).mp (Or.inr (Or.inr (Or.inl rfl))) with h1 | h1 | h1 | h1
         · left;rw [h,h1]
         · right;rw [h,h1,neg_neg]
         · left;exact h1.symm
         · right;exact (show -s1=s2 by rw [h1,neg_neg]).symm
       · rcases (hnorm_a' s1).mp (Or.inr (Or.inr (Or.inl rfl))) with h1 | h1 | h1 | h1
         · right;rw [h,h1]
         · left;rw [h,h1]
         · left;exact h1.symm
         · right;exact (show -s1=s2 by rw [h1,neg_neg]).symm
       · exact Or.inl h
       · exact Or.inr h
     rcases hs_pm with hs | hs
     · rw [hs];exact hasAut_refl f r s1
     · rw [hs] at hfib' ⊢
       rcases eq_or_lt_of_le hb0 with hb_eq0 | hb_pos
       · exact ⟨1,0,0,-1,Or.inr (by norm_num),
           fun x y=>by simp only [SForm.eval,← hb_eq0];push_cast;ring,by simp,by simp⟩
       ·
         have hmem:2*f.a - f.b ∈
             {val:ℝ | ∃ u v:ℤ,u•r+v•(-s1)=r+s1∧f.evalZ u v=val} :=
           ⟨1,-1,by simp,by simp [SForm.evalZ,SForm.eval,hac_eq];ring⟩
         rw [← hfib' (r+s1)] at hmem
         obtain ⟨u,v,huv,heval⟩:=hmem
         rcases evalZ_eq_2a_sub_b_of_rhombic hf hac_eq hb_pos hba_lt heval with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         · have hs_eq:s1 = -s1:=by
             have:=congrArg (fun z=>z - r) huv
             simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this.symm
           rw [← hs_eq];exact hasAut_refl f r s1
         · have hr_eq : -r=r:=by
             have:=congrArg (fun z=>z - s1) huv
             simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using this
           have:=hneg_aut r s1;rwa [hr_eq] at this
   ·
     have hf_eq:f = ⟨f.a,f.a,f.a⟩:=by cases f;dsimp at hba_eq hac_eq;subst hba_eq hac_eq;rfl
     rw [hf_eq] at hfib ⊢
     exact hex_aut_of_S1_S3 ha hfib
end IrrationalLattices.SameFormShifts

namespace IrrationalLattices.Bridge12
open scoped Matrix
def qform (A:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ):ℝ :=
 ∑ i,∑ j,A i j*x i*x j
def qformQ (Q:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ):ℚ :=
 ∑ i,∑ j,Q i j*(v i:ℚ)*(v j:ℚ)
def castMat (Q:Matrix (Fin 3) (Fin 3) ℚ):Matrix (Fin 3) (Fin 3) ℝ :=
 Q.map (Rat.cast:ℚ→ ℝ)
def IsPD (A:Matrix (Fin 3) (Fin 3) ℝ):Prop :=
 A.IsSymm ∧ ∀ x:Fin 3→ ℝ,x≠0→ 0< qform A x
def z2r (v:Fin 3→ ℤ):Fin 3→ ℝ:=fun i=>(v i:ℝ)
def signOp:Fin 4→ (Fin 3→ ℝ) →+ (Fin 3→ ℝ)
 | 0=>AddMonoidHom.id _
 | 1 => { toFun := fun x i => if i=0 then -x 0 else x i
          map_zero':=by ext i;split_ifs<;>simp
          map_add':=fun x y=>by ext i;by_cases hi:i=0<;>simp [hi];ring }
 | 2 => { toFun := fun x i => if i=1 then -x 1 else x i
          map_zero':=by ext i;split_ifs<;>simp
          map_add':=fun x y=>by ext i;by_cases hi:i=1<;>simp [hi];ring }
 | 3 => { toFun := fun x i => if i=2 then -x 2 else x i
          map_zero':=by ext i;split_ifs<;>simp
          map_add':=fun x y=>by ext i;by_cases hi:i=2<;>simp [hi];ring }
noncomputable def symmDisc3 (S:Matrix (Fin 3) (Fin 3) ℝ):ℝ :=
 let p1:=S.trace
 let p2:=(p1^2 - (S*S).trace)/2
 let p3:=S.det
 p1^2*p2^2 - 4*p2^3 - 4*p1^3*p3 - 27*p3^2+18*p1*p2*p3
lemma qform_castMat (Q:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ) :
   qform (castMat Q) (z2r v)=(qformQ Q v:ℝ):=by
 simp [qform,qformQ,castMat,z2r]
lemma qform_add (A:Matrix (Fin 3) (Fin 3) ℝ) (hA:A.IsSymm) (x y:Fin 3→ ℝ) :
   qform A (x+y) - qform A x - qform A y=2 * ∑ i,∑ j,A i j*x i*y j:=by
 have hsym : ∀ i j,A j i=A i j:=fun i j=>by
   have:=congrFun (congrFun hA.eq i) j;simpa [Matrix.transpose_apply] using this
 simp only [qform,Pi.add_apply,Fin.sum_univ_three]
 rw [hsym 1 0,hsym 2 0,hsym 2 1]
 ring
lemma qform_single (A:Matrix (Fin 3) (Fin 3) ℝ) (i₀:Fin 3) :
   qform A (Pi.single i₀ 1)=A i₀ i₀:=by
 simp [qform,Pi.single_apply]
lemma qform_smul_vec (A:Matrix (Fin 3) (Fin 3) ℝ) (t:ℝ) (x:Fin 3→ ℝ) :
   qform A (t•x)=t^2*qform A x:=by
 simp only [qform,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three];ring
lemma qform_linear_combo {ι : Type*} (s:Finset ι) (c : ι→ ℝ)
   (M : ι→ Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ) :
   qform (∑ k ∈ s,c k•M k) x = ∑ k ∈ s,c k*qform (M k) x:=by
 simp only [qform,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 have h1 : ∀ i j:Fin 3,(∑ k ∈ s,c k*M k i j)*x i*x j =
     ∑ k ∈ s,c k*(M k i j*x i*x j):=fun i j=>by
   rw [Finset.sum_mul,Finset.sum_mul]
   exact Finset.sum_congr rfl fun k _=>by ring
 simp_rw [h1]
 have h2 : ∑ i:Fin 3,∑ j:Fin 3,∑ k ∈ s,c k*(M k i j*x i*x j) =
     ∑ i:Fin 3,∑ k ∈ s,∑ j:Fin 3,c k*(M k i j*x i*x j) :=
   Finset.sum_congr rfl fun _ _=>Finset.sum_comm
 rw [h2,Finset.sum_comm]
 refine Finset.sum_congr rfl fun k _=>?_
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [Finset.mul_sum]
lemma qform_eq_iff_mat_eq (A B:Matrix (Fin 3) (Fin 3) ℝ) (hA:A.IsSymm) (hB:B.IsSymm) :
   (∀ x,qform A x=qform B x)↔A=B:=by
 constructor
 · intro h
   ext i j
   by_cases hij:i=j
   · subst hij
     have:=h (Pi.single i 1)
     simpa [qform_single] using this
   · have h1:=qform_add A hA (Pi.single i 1) (Pi.single j 1)
     have h2:=qform_add B hB (Pi.single i 1) (Pi.single j 1)
     rw [h,h,h] at h1
     have heq:2 * ∑ a,∑ b,A a b*((Pi.single i (1:ℝ):Fin 3→ ℝ) a)*((Pi.single j (1:ℝ):Fin 3→ ℝ) b) =
                2 * ∑ a,∑ b,B a b*((Pi.single i (1:ℝ):Fin 3→ ℝ) a)*((Pi.single j (1:ℝ):Fin 3→ ℝ) b):=by
       linarith
     simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
       Finset.mem_univ,↓reduceIte] at heq
     linarith
 · rintro rfl _;rfl
lemma rank1_rational_line (H:Matrix (Fin 3) (Fin 3) ℚ) (hH:H.IsSymm)
   (Z:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) {c:ℝ} (hc:0< c)
   (hq : ∀ x:Fin 3→ ℝ,qform (castMat H) x=c*(Z x 2)^2) :
   ∃ i₀:Fin 3,0< H i₀ i₀ ∧
     (∀ x:Fin 3→ ℝ,qform (castMat H) x =
       (1/(H i₀ i₀:ℝ))*(∑ j:Fin 3,(H i₀ j:ℝ)*x j)^2) ∧
     (∀ x:Fin 3→ ℝ,Z x 2=0 ↔ ∑ j:Fin 3,(H i₀ j:ℝ)*x j=0):=by
 have hex : ∃ i₀:Fin 3,Z (Pi.single i₀ 1) 2≠0:=by
   by_contra hall;push Not at hall
   have h0:Z (Z.symm (Pi.single 2 1)) 2=0:=by
     have hexp:Z.symm (Pi.single 2 1) =
         ∑ i:Fin 3,(Z.symm (Pi.single 2 1) i)•Pi.single i (1:ℝ):=by
       ext k;simp [Pi.single_apply]
     rw [hexp,map_sum]
     simp [Finset.sum_apply,hall]
   simp at h0
 obtain ⟨i₀,hi₀⟩:=hex
 have hdiag_posR:0< (H i₀ i₀:ℝ):=by
   have h:=hq (Pi.single i₀ 1)
   rw [qform_single] at h
   change castMat H i₀ i₀=c*(Z (Pi.single i₀ 1) 2)^2 at h
   simp only [castMat,Matrix.map_apply] at h
   rw [h];exact mul_pos hc (sq_pos_of_ne_zero hi₀)
 have hdiag_pos:0< H i₀ i₀:=by exact_mod_cast hdiag_posR
 have hcast_symm:(castMat H).IsSymm:=by
   ext i j;simp only [Matrix.transpose_apply,castMat,Matrix.map_apply]
   have:=congrFun (congrFun hH.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
 have hpol : ∀ x:Fin 3→ ℝ,
     ∑ j:Fin 3,(H i₀ j:ℝ)*x j=c*(Z (Pi.single i₀ 1) 2)*(Z x 2):=by
   intro x
   have h1:=qform_add (castMat H) hcast_symm (Pi.single i₀ 1) x
   rw [hq,hq,hq,map_add,Pi.add_apply] at h1
   have hlhs : ∑ i:Fin 3,∑ j:Fin 3,castMat H i j*((Pi.single i₀ (1:ℝ):Fin 3→ ℝ) i)*x j =
       ∑ j:Fin 3,(H i₀ j:ℝ)*x j:=by
     simp [castMat,Pi.single_apply]
   rw [hlhs] at h1
   linarith
 have hHii:(H i₀ i₀:ℝ)=c*(Z (Pi.single i₀ 1) 2)^2:=by
   have:=hq (Pi.single i₀ 1);rwa [qform_single,castMat,Matrix.map_apply] at this
 refine ⟨i₀,hdiag_pos,?_,?_⟩
 · intro x
   rw [hpol x,hq x,hHii]
   have hne:c*(Z (Pi.single i₀ 1) 2)^2≠0:=(mul_pos hc (sq_pos_of_ne_zero hi₀)).ne'
   field_simp [hne]
 · intro x
   rw [hpol x]
   have hne:c*Z (Pi.single i₀ 1) 2≠0:=mul_ne_zero hc.ne' hi₀
   constructor
   · intro h;simp [h]
   · intro h;exact (mul_eq_zero.mp h).resolve_left hne
lemma two_indep_int_in_ker (r:Fin 3→ ℚ) {i₀:Fin 3} (hi₀:r i₀≠0) :
   ∃ u v:Fin 3→ ℤ,
     (∑ j:Fin 3,(r j:ℝ)*(u j:ℝ)=0) ∧
     (∑ j:Fin 3,(r j:ℝ)*(v j:ℝ)=0) ∧
     (∀ a b:ℤ,a•u+b•v=0→ a=0∧b=0):=by
 let D:ℕ:=(r 0).den*(r 1).den*(r 2).den
 have hD_pos:0< D:=Nat.mul_pos (Nat.mul_pos (r 0).den_pos (r 1).den_pos) (r 2).den_pos
 let L:Fin 3→ ℤ:=fun j =>
   match j with
   | 0=>(r 0).num*((r 1).den:ℤ)*((r 2).den:ℤ)
   | 1=>(r 1).num*((r 0).den:ℤ)*((r 2).den:ℤ)
   | 2=>(r 2).num*((r 0).den:ℤ)*((r 1).den:ℤ)
 have hL_eq : ∀ j:Fin 3,(L j:ℝ)=(D:ℝ)*(r j:ℝ):=by
   intro j
   have hrat : ∀ q:ℚ,(q.num:ℝ)=(q:ℝ)*(q.den:ℝ):=fun q=>by
     have hne:(q.den:ℝ)≠0:=Nat.cast_ne_zero.mpr q.den_pos.ne'
     rw [Rat.cast_def];field_simp [hne]
   fin_cases j<;>(dsimp [L,D];push_cast;simp only [hrat];ring)
 have hLi₀:L i₀≠0:=by
   intro h0
   have hR:(D:ℝ)*(r i₀:ℝ)=0:=by rw [← hL_eq i₀,h0,Int.cast_zero]
   have hDne:(D:ℝ)≠0:=Nat.cast_ne_zero.mpr hD_pos.ne'
   have hr0:(r i₀:ℝ)=0:=(mul_eq_zero.mp hR).resolve_left hDne
   exact hi₀ (Rat.cast_eq_zero.mp hr0)
 have hDne:(D:ℝ)≠0:=Nat.cast_ne_zero.mpr hD_pos.ne'
 have build : ∀(j₁ j₂:Fin 3),j₁≠i₀→ j₂≠i₀→ j₁≠j₂ →
     ∃ u v:Fin 3→ ℤ,
       (∑ j:Fin 3,(r j:ℝ)*(u j:ℝ)=0) ∧
       (∑ j:Fin 3,(r j:ℝ)*(v j:ℝ)=0) ∧
       (∀ a b:ℤ,a•u+b•v=0→ a=0∧b=0):=by
   intro j₁ j₂ hj1 hj2 hj12
   let u:Fin 3→ ℤ:=(-L j₁)•Pi.single i₀ 1+(L i₀)•Pi.single j₁ 1
   let v:Fin 3→ ℤ:=(-L j₂)•Pi.single i₀ 1+(L i₀)•Pi.single j₂ 1
   refine ⟨u,v,?_,?_,?_⟩
   · apply mul_left_cancel₀ hDne
     rw [mul_zero,Finset.mul_sum]
     have hstep : ∑ j:Fin 3,(D:ℝ)*((r j:ℝ)*(u j:ℝ)) =
         ∑ j:Fin 3,(L j:ℝ)*(u j:ℝ) :=
       Finset.sum_congr rfl fun j _=>by rw [← mul_assoc,← hL_eq j]
     rw [hstep]
     have hu_sum : ∀ j:Fin 3,(u j:ℝ) =
         -(L j₁:ℝ)*(if j=i₀ then 1 else 0)+(L i₀:ℝ)*(if j=j₁ then 1 else 0):=by
       intro j;simp [u,Pi.single_apply];split_ifs<;>ring
     simp_rw [hu_sum,mul_add,Finset.sum_add_distrib]
     have h1 : ∑ j:Fin 3,(L j:ℝ)*(-(L j₁:ℝ)*if j=i₀ then 1 else 0) =
         -(L i₀:ℝ)*(L j₁:ℝ):=by
       have : ∀ j:Fin 3,(L j:ℝ)*(-(L j₁:ℝ)*if j=i₀ then 1 else 0) =
           if j=i₀ then -(L i₀:ℝ)*(L j₁:ℝ) else 0:=by
         intro j;split_ifs with h<;>[subst h;skip]<;>ring
       simp_rw [this];simp
     have h2 : ∑ j:Fin 3,(L j:ℝ)*((L i₀:ℝ)*if j=j₁ then 1 else 0) =
         (L j₁:ℝ)*(L i₀:ℝ):=by
       have : ∀ j:Fin 3,(L j:ℝ)*((L i₀:ℝ)*if j=j₁ then 1 else 0) =
           if j=j₁ then (L j₁:ℝ)*(L i₀:ℝ) else 0:=by
         intro j;split_ifs with h<;>[subst h;skip]<;>ring
       simp_rw [this];simp
     rw [h1,h2];ring
   · apply mul_left_cancel₀ hDne
     rw [mul_zero,Finset.mul_sum]
     have hstep : ∑ j:Fin 3,(D:ℝ)*((r j:ℝ)*(v j:ℝ)) =
         ∑ j:Fin 3,(L j:ℝ)*(v j:ℝ) :=
       Finset.sum_congr rfl fun j _=>by rw [← mul_assoc,← hL_eq j]
     rw [hstep]
     have hv_sum : ∀ j:Fin 3,(v j:ℝ) =
         -(L j₂:ℝ)*(if j=i₀ then 1 else 0)+(L i₀:ℝ)*(if j=j₂ then 1 else 0):=by
       intro j;simp [v,Pi.single_apply];split_ifs<;>ring
     simp_rw [hv_sum,mul_add,Finset.sum_add_distrib]
     have h1 : ∑ j:Fin 3,(L j:ℝ)*(-(L j₂:ℝ)*if j=i₀ then 1 else 0) =
         -(L i₀:ℝ)*(L j₂:ℝ):=by
       have : ∀ j:Fin 3,(L j:ℝ)*(-(L j₂:ℝ)*if j=i₀ then 1 else 0) =
           if j=i₀ then -(L i₀:ℝ)*(L j₂:ℝ) else 0:=by
         intro j;split_ifs with h<;>[subst h;skip]<;>ring
       simp_rw [this];simp
     have h2 : ∑ j:Fin 3,(L j:ℝ)*((L i₀:ℝ)*if j=j₂ then 1 else 0) =
         (L j₂:ℝ)*(L i₀:ℝ):=by
       have : ∀ j:Fin 3,(L j:ℝ)*((L i₀:ℝ)*if j=j₂ then 1 else 0) =
           if j=j₂ then (L j₂:ℝ)*(L i₀:ℝ) else 0:=by
         intro j;split_ifs with h<;>[subst h;skip]<;>ring
       simp_rw [this];simp
     rw [h1,h2];ring
   · intro a b hab
     have h1:=congrFun hab j₁
     have h2:=congrFun hab j₂
     simp [u,v,hj1,hj2,hj12,hj12.symm] at h1 h2
     exact ⟨h1.resolve_right hLi₀,h2.resolve_right hLi₀⟩
 fin_cases i₀
 · exact build 1 2 (by decide) (by decide) (by decide)
 · exact build 0 2 (by decide) (by decide) (by decide)
 · exact build 0 1 (by decide) (by decide) (by decide)
lemma int_eq_sq_of_rat_sq {N:ℤ} {t:ℚ} (h:(N:ℚ)=t^2) : ∃ m:ℤ,N=m^2:=by
 have hmul:N*(t.den:ℤ)^2=t.num^2:=by
   have hq:(N:ℚ)*(t.den:ℚ)^2=(t.num:ℚ)^2:=by
     have hden:(t.den:ℚ)≠0:=Nat.cast_ne_zero.mpr t.den_pos.ne'
     have htd:t*(t.den:ℚ)=(t.num:ℚ):=(div_eq_iff hden).mp (Rat.num_div_den t) |>.symm
     rw [h];linear_combination (t*(t.den:ℚ)+(t.num:ℚ))*htd
   exact_mod_cast hq
 have hdvd:(t.den:ℤ)∣ t.num^2:=⟨N*t.den,by linarith⟩
 have hdvdN:t.den∣ t.num.natAbs^2:=by
   have:(t.den:ℤ)∣ (t.num.natAbs:ℤ)^2:=by
     simpa [sq_abs,Int.natCast_natAbs] using hdvd
   exact_mod_cast this
 have hcop:Nat.Coprime t.den (t.num.natAbs^2):=(t.reduced.symm).pow_right 2
 have hden1:t.den=1:=Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvdN))
 refine ⟨t.num,?_⟩
 rw [hden1] at hmul;simpa using hmul
lemma not_all_rat_sq_ratio_of_pd_bin (Q₁:Matrix (Fin 3) (Fin 3) ℚ) (hQ₁:IsPD (castMat Q₁))
   (u v:Fin 3→ ℤ) (hli : ∀ a b:ℤ,a•u+b•v=0→ a=0∧b=0)
   (hratio : ∀ a b:ℤ,(a≠0∨b≠0)→ ∃ t:ℚ,qformQ Q₁ (a•u+b•v)=t^2*qformQ Q₁ u) :
   False:=by
 have hsymQ : ∀ i j,Q₁ j i=Q₁ i j:=fun i j=>by
   have h:=congrFun (congrFun hQ₁.1.eq i) j
   simp only [Matrix.transpose_apply,castMat,Matrix.map_apply] at h
   exact Rat.cast_injective h
 let α : ℚ:=qformQ Q₁ u
 let γ : ℚ:=qformQ Q₁ v
 let β : ℚ:=2 * ∑ i,∑ j,Q₁ i j*(u i:ℚ)*(v j:ℚ)
 have hexp : ∀ a b:ℤ,qformQ Q₁ (a•u+b•v) =
     α * (a:ℚ)^2 + β * (a:ℚ)*(b:ℚ) + γ * (b:ℚ)^2:=by
   intro a b
   simp only [qformQ,α,β,γ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,
     Int.cast_mul,Fin.sum_univ_three]
   rw [hsymQ 1 0,hsymQ 2 0,hsymQ 2 1]
   ring
 have hpos_of_ne : ∀ a b:ℤ,(a≠0∨b≠0)→ 0< qformQ Q₁ (a•u+b•v):=by
   intro a b hab
   have hne:z2r (a•u+b•v)≠0:=by
     intro h0
     have hz:a•u+b•v=0:=by
       ext i
       have h1:((a*u i+b*v i:ℤ):ℝ)=((0:ℤ):ℝ):=by
         push_cast;simpa [z2r] using congrFun h0 i
       exact Int.cast_injective h1
     have:=hli a b hz;omega
   have hR:0< (qformQ Q₁ (a•u+b•v):ℝ):=by
     rw [← qform_castMat];exact hQ₁.2 _ hne
   exact Rat.cast_pos.mp hR
 have hα_pos:0< α:=by
   have:=hpos_of_ne 1 0 (Or.inl one_ne_zero);simpa [α] using this
 let D:ℕ:=α.den * β.den * γ.den
 have hD_pos:0< D:=Nat.mul_pos (Nat.mul_pos α.den_pos β.den_pos) γ.den_pos
 let A':ℤ:=α.num*(β.den:ℤ)*(γ.den:ℤ)
 let B':ℤ:=β.num*(α.den:ℤ)*(γ.den:ℤ)
 let C':ℤ:=γ.num*(α.den:ℤ)*(β.den:ℤ)
 have hrat_num : ∀ q:ℚ,(q.num:ℚ)=q*(q.den:ℚ):=fun q=>by
   have hne:(q.den:ℚ)≠0:=Nat.cast_ne_zero.mpr q.den_pos.ne'
   exact (div_eq_iff hne).mp (Rat.num_div_den q)
 have hA'_eq:(A':ℚ)=(D:ℚ) * α:=by
   dsimp [A',D];push_cast;rw [hrat_num α];ring
 have hB'_eq:(B':ℚ)=(D:ℚ) * β:=by
   dsimp [B',D];push_cast;rw [hrat_num β];ring
 have hC'_eq:(C':ℚ)=(D:ℚ) * γ:=by
   dsimp [C',D];push_cast;rw [hrat_num γ];ring
 have hA'_pos:0< A':=by
   have:(0:ℚ)< (A':ℚ):=by rw [hA'_eq];positivity
   exact_mod_cast this
 let K:ℤ:=4*A'*C' - B'^2
 have hK_pos:0< K:=by
   have hpos0:=hpos_of_ne (-B') (2*A') (Or.inr (by omega))
   have hDK:(0:ℚ)< (4*(A':ℚ))*((D:ℚ)*qformQ Q₁ ((-B')•u+(2*A')•v)):=by
     have hA'Q:(0:ℚ)< (A':ℚ):=by exact_mod_cast hA'_pos
     have hDQ:(0:ℚ)< (D:ℚ):=Nat.cast_pos.mpr hD_pos
     positivity
   rw [hexp] at hDK
   have hid:(4*(A':ℚ))*((D:ℚ)*(α * ((-B':ℤ):ℚ)^2 + β * ((-B':ℤ):ℚ)*((2*A':ℤ):ℚ) +
       γ * ((2*A':ℤ):ℚ)^2))=(4*(A':ℚ)^2)*(K:ℚ):=by
     have hlin:(D:ℚ)*(α * ((-B':ℤ):ℚ)^2 + β * ((-B':ℤ):ℚ)*((2*A':ℤ):ℚ) +
         γ * ((2*A':ℤ):ℚ)^2) =
         (A':ℚ)*(-(B':ℚ))^2+(B':ℚ)*(-(B':ℚ))*(2*(A':ℚ)) +
         (C':ℚ)*(2*(A':ℚ))^2:=by
       push_cast
       linear_combination (-(B':ℚ))^2*hA'_eq.symm+(-(B':ℚ))*(2*(A':ℚ))*hB'_eq.symm +
         (2*(A':ℚ))^2*hC'_eq.symm
     rw [hlin];dsimp [K];push_cast;ring
   rw [hid] at hDK
   have hK_posQ:(0:ℚ)< (K:ℚ):=by nlinarith [sq_pos_of_pos (show (0:ℚ)< A' by exact_mod_cast hA'_pos)]
   exact_mod_cast hK_posQ
 let n:ℤ:=K + |B'| + 1
 let M:ℤ:=2*A'*n+B'
 have hM_gt:K< M:=by
   have h1 : -B'≤ |B'|:=neg_le_abs B'
   have h2:1≤ A':=hA'_pos
   have h3:0≤ |B'|:=abs_nonneg B'
   dsimp [M,n];nlinarith
 obtain ⟨t,ht⟩:=hratio n 1 (Or.inr one_ne_zero)
 have hsq_rat:((M^2+K:ℤ):ℚ)=(2*(A':ℚ)*t)^2:=by
   have hq:=congrArg (fun z:ℚ=>(4*(A':ℚ))*((D:ℚ)*z)) ht
   rw [hexp] at hq
   have hlhs:4*(A':ℚ)*((D:ℚ)*(α * (n:ℚ)^2 + β * (n:ℚ)*((1:ℤ):ℚ) + γ * ((1:ℤ):ℚ)^2)) =
       ((M^2+K:ℤ):ℚ):=by
     have hlin:(D:ℚ)*(α * (n:ℚ)^2 + β * (n:ℚ)*((1:ℤ):ℚ) + γ * ((1:ℤ):ℚ)^2) =
         (A':ℚ)*(n:ℚ)^2+(B':ℚ)*(n:ℚ)+(C':ℚ):=by
       push_cast
       linear_combination (n:ℚ)^2*hA'_eq.symm+(n:ℚ)*hB'_eq.symm+hC'_eq.symm
     rw [hlin];dsimp [M,K];push_cast;ring
   have hrhs:4*(A':ℚ)*((D:ℚ)*(t^2 * α))=(2*(A':ℚ)*t)^2:=by
     have:(D:ℚ)*(t^2 * α)=t^2*(A':ℚ):=by linear_combination t^2*hA'_eq.symm
     rw [this];ring
   rw [hlhs,hrhs] at hq;exact hq
 obtain ⟨m,hm⟩:=int_eq_sq_of_rat_sq hsq_rat
 have habs_m:M< |m|:=by
   have hsq:M^2< |m|^2:=by rw [sq_abs];linarith
   nlinarith [abs_nonneg m]
 have hge:M+1≤ |m|:=by omega
 have hsq_ge:(M+1)^2≤ m^2:=by
   rw [← sq_abs m];nlinarith [abs_nonneg m]
 nlinarith
lemma repeated_gen_eigs_rat (R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ)
   (hR₁:IsPD (castMat R₁)) (hR₂:R₂.IsSymm)
   (Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (m:Fin 3→ ℝ)
   (hm_eq:m 0=m 1) (hm_lt:m 1< m 2)
   (hB1 : ∀ x,qform (castMat R₁) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2)
   (hB2 : ∀ x,qform (castMat R₂) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2)
   (hrep : ∀ {a b c:ℚ} {r s:ℝ},r≠s→ 2*r+s=(a:ℝ) →
     r^2+2*r*s=(b:ℝ)→ r^2*s=(c:ℝ) →
     ∃ r_q s_q:ℚ,r=(r_q:ℝ)∧s=(s_q:ℝ)) :
   ∃ r_q s_q:ℚ,m 0=(r_q:ℝ)∧m 2=(s_q:ℝ):=by
 let P:Matrix (Fin 3) (Fin 3) ℝ:=LinearMap.toMatrix' Y.toLinearMap
 let Pinv:Matrix (Fin 3) (Fin 3) ℝ:=LinearMap.toMatrix' Y.symm.toLinearMap
 have hP_mulVec : ∀ x,P.mulVec x=Y x:=fun x=>by
   simp [P,LinearMap.toMatrix'_mulVec]
 have hPinv_mulVec : ∀ x,Pinv.mulVec x=Y.symm x:=fun x=>by
   simp [Pinv,LinearMap.toMatrix'_mulVec]
 have hPPinv:P*Pinv=1:=by
   apply Matrix.ext_of_mulVec_single
   intro j
   rw [← Matrix.mulVec_mulVec,hPinv_mulVec,hP_mulVec,LinearEquiv.apply_symm_apply,Matrix.one_mulVec]
 have hPinvP:Pinv*P=1:=mul_eq_one_comm.mp hPPinv
 have hcast_mul : ∀ A B:Matrix (Fin 3) (Fin 3) ℚ,castMat (A*B)=castMat A*castMat B:=fun A B=>by
   ext i j;simp [castMat,Matrix.mul_apply]
 have hcast_det : ∀ A:Matrix (Fin 3) (Fin 3) ℚ,(castMat A).det=(A.det:ℝ):=fun A=>by
   simpa [castMat,RingHom.mapMatrix_apply] using ((Rat.castHom ℝ).map_det A).symm
 have hR1_eq:castMat R₁=Pᵀ * P:=by
   have hsym:(Pᵀ * P).IsSymm:=by simp [Matrix.IsSymm,Matrix.transpose_mul]
   refine (qform_eq_iff_mat_eq (castMat R₁) (Pᵀ * P) hR₁.1 hsym).mp fun x=>?_
   rw [hB1 x]
   have h1:qform (Pᵀ * P) x=dotProduct (P.mulVec x) (P.mulVec x):=by
     have:qform (Pᵀ * P) x=dotProduct x ((Pᵀ * P).mulVec x):=by
       simp only [qform,dotProduct,Matrix.mulVec,Fin.sum_univ_three];ring
     rw [this,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
   rw [h1,hP_mulVec x]
   simp [dotProduct,Fin.sum_univ_three,sq]
 have hR2_eq:castMat R₂=Pᵀ * Matrix.diagonal m*P:=by
   have hR2s:(castMat R₂).IsSymm:=by
     ext i j;simp only [Matrix.transpose_apply,castMat,Matrix.map_apply]
     have:=congrFun (congrFun hR₂.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
   have hsym:(Pᵀ * Matrix.diagonal m*P).IsSymm:=by
     simp [Matrix.IsSymm,Matrix.transpose_mul,Matrix.mul_assoc]
   refine (qform_eq_iff_mat_eq (castMat R₂) (Pᵀ * Matrix.diagonal m*P) hR2s hsym).mp fun x=>?_
   rw [hB2 x]
   have h1:qform (Pᵀ * Matrix.diagonal m*P) x =
       dotProduct (P.mulVec x) ((Matrix.diagonal m).mulVec (P.mulVec x)):=by
     have:qform (Pᵀ * Matrix.diagonal m*P) x=dotProduct x ((Pᵀ * Matrix.diagonal m*P).mulVec x):=by
       simp only [qform,dotProduct,Matrix.mulVec,Fin.sum_univ_three];ring
     rw [this,Matrix.mul_assoc,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
       Matrix.vecMul_transpose,← Matrix.mulVec_mulVec]
   rw [h1,hP_mulVec x]
   simp [dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_three];ring
 have hdetP_ne:P.det≠0:=by
   intro h0;have:=congrArg Matrix.det hPPinv;simp [h0] at this
 have hdetR1_ne:R₁.det≠0:=by
   intro h0
   have hR:(castMat R₁).det=0:=by rw [hcast_det,h0,Rat.cast_zero]
   rw [hR1_eq,Matrix.det_mul,Matrix.det_transpose] at hR
   exact hdetP_ne (mul_self_eq_zero.mp hR)
 have hR1_inv:R₁⁻¹ * R₁=1:=Matrix.nonsing_inv_mul R₁ (isUnit_iff_ne_zero.mpr hdetR1_ne)
 let M_q:Matrix (Fin 3) (Fin 3) ℚ:=R₁⁻¹ * R₂
 have hM_eq:castMat M_q=Pinv*Matrix.diagonal m*P:=by
   have hcast_inv:castMat R₁⁻¹ * castMat R₁=1:=by
     rw [← hcast_mul,hR1_inv];ext i j;simp [castMat,Matrix.one_apply];split_ifs<;>simp
   have hcast_M:castMat M_q=castMat R₁⁻¹ * castMat R₂:=hcast_mul R₁⁻¹ R₂
   have hR1_mul:castMat R₁*(Pinv*Matrix.diagonal m*P)=castMat R₂:=by
     rw [hR1_eq,hR2_eq]
     calc Pᵀ * P*(Pinv*Matrix.diagonal m*P)
         = Pᵀ * (P*Pinv)*Matrix.diagonal m*P:=by simp only [Matrix.mul_assoc]
       _=Pᵀ * Matrix.diagonal m*P:=by rw [hPPinv,Matrix.mul_one]
   calc castMat M_q=castMat R₁⁻¹ * castMat R₂:=hcast_M
     _=castMat R₁⁻¹ * (castMat R₁*(Pinv*Matrix.diagonal m*P)):=by rw [hR1_mul]
     _=(castMat R₁⁻¹ * castMat R₁)*(Pinv*Matrix.diagonal m*P):=by simp only [Matrix.mul_assoc]
     _=Pinv*Matrix.diagonal m*P:=by rw [hcast_inv,Matrix.one_mul]
 let a:ℚ:=M_q.trace
 let b:ℚ:=(a^2 - (M_q*M_q).trace)/2
 let c:ℚ:=M_q.det
 have htr1:(a:ℝ)=m 0+m 1+m 2:=by
   have hcast:(a:ℝ)=(castMat M_q).trace:=by
     simp [a,castMat,Matrix.trace]
   rw [hcast,hM_eq,Matrix.trace_mul_cycle,hPPinv,Matrix.one_mul]
   simp [Matrix.trace,Fin.sum_univ_three]
 have hM2_eq:castMat (M_q*M_q)=Pinv*Matrix.diagonal (fun i=>m i^2)*P:=by
   rw [hcast_mul,hM_eq]
   calc Pinv*Matrix.diagonal m*P*(Pinv*Matrix.diagonal m*P)
       = Pinv*Matrix.diagonal m*(P*Pinv)*Matrix.diagonal m*P:=by simp only [Matrix.mul_assoc]
     _=Pinv*(Matrix.diagonal m*Matrix.diagonal m)*P:=by
           rw [hPPinv,Matrix.mul_one];simp only [Matrix.mul_assoc]
     _=Pinv*Matrix.diagonal (fun i=>m i^2)*P:=by
           congr 2;ext i j;by_cases hij:i=j<;>simp [hij,sq]
 have htr2:((M_q*M_q).trace:ℝ)=m 0^2+m 1^2+m 2^2:=by
   have hcast:((M_q*M_q).trace:ℝ)=(castMat (M_q*M_q)).trace:=by
     simp [castMat,Matrix.trace]
   rw [hcast,hM2_eq,Matrix.trace_mul_cycle,hPPinv,Matrix.one_mul]
   simp [Matrix.trace,Fin.sum_univ_three]
 have hdetM:(c:ℝ)=m 0*m 1*m 2:=by
   have hcast:(c:ℝ)=(castMat M_q).det:=(hcast_det M_q).symm
   rw [hcast,hM_eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
   have hdetP:Pinv.det*P.det=1:=by rw [← Matrix.det_mul,hPinvP,Matrix.det_one]
   have:Pinv.det*(∏ i:Fin 3,m i)*P.det=(Pinv.det*P.det)*(∏ i:Fin 3,m i):=by ring
   rw [this,hdetP,one_mul,Fin.prod_univ_three]
 refine hrep (by linarith:m 0≠m 2) (a:=a) (b:=b) (c:=c) ?_ ?_ ?_
 · linarith
 · simp only [b,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
   rw [htr1,htr2,hm_eq];ring
 · rw [hdetM,hm_eq];ring
lemma middle_eigenvalue_strict (Q₁ Q₂ R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ)
   (_hQ₁:IsPD (castMat Q₁)) (hQ₂:Q₂.IsSymm) (hR₁:IsPD (castMat R₁)) (hR₂:R₂.IsSymm)
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ)
   (hl01:l 0< l 1) (hl12:l 1< l 2) (hm01:m 0≤ m 1) (hm12:m 1≤ m 2)
   (hm0:m 0=l 0) (hm2:m 2=l 2)
   (hA1 : ∀ x,qform (castMat Q₁) x=(X x 0)^2+(X x 1)^2+(X x 2)^2)
   (hA2 : ∀ x,qform (castMat Q₂) x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2)
   (hB1 : ∀ x,qform (castMat R₁) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2)
   (hB2 : ∀ x,qform (castMat R₂) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2)
   (hBA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     qformQ Q₁ v=qformQ R₁ w∧qformQ Q₂ v=qformQ R₂ w)
   (hrep : ∀ {a b c:ℚ} {r s:ℝ},r≠s→ 2*r+s=(a:ℝ) →
     r^2+2*r*s=(b:ℝ)→ r^2*s=(c:ℝ) →
     ∃ r_q s_q:ℚ,r=(r_q:ℝ)∧s=(s_q:ℝ)) :
   m 0< m 1∧m 1< m 2:=by
 have hno_left : ∀(Q2 R2:Matrix (Fin 3) (Fin 3) ℚ) (X' Y':(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ))
     (l' m':Fin 3→ ℝ),Q2.IsSymm→ R2.IsSymm →
     l' 0< l' 1→ l' 1< l' 2→ m' 0=m' 1→ m' 1< m' 2→ m' 0=l' 0 →
     (∀ x,qform (castMat Q₁) x=(X' x 0)^2+(X' x 1)^2+(X' x 2)^2) →
     (∀ x,qform (castMat Q2) x=l' 0*(X' x 0)^2+l' 1*(X' x 1)^2+l' 2*(X' x 2)^2) →
     (∀ x,qform (castMat R₁) x=(Y' x 0)^2+(Y' x 1)^2+(Y' x 2)^2) →
     (∀ x,qform (castMat R2) x=m' 0*(Y' x 0)^2+m' 1*(Y' x 1)^2+m' 2*(Y' x 2)^2) →
     (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
       qformQ Q₁ v=qformQ R₁ w∧qformQ Q2 v=qformQ R2 w)→ False:=by
   intro Q2 R2 X' Y' l' m' _hQ2 hR2 hl01' hl12' hm01' hm12' hm0' hA1' hA2' hB1' hB2' hBA'
   obtain ⟨r_q,_,hr_eq,_⟩:=repeated_gen_eigs_rat R₁ R2 hR₁ hR2 Y' m' hm01' hm12' hB1' hB2' hrep
   let H:Matrix (Fin 3) (Fin 3) ℚ:=R2 - r_q•R₁
   have hH_symm:H.IsSymm:=by
     have hR1s:R₁.IsSymm:=by
       ext i j;have h:=congrFun (congrFun hR₁.1.eq i) j
       simp only [Matrix.transpose_apply,castMat,Matrix.map_apply] at h;exact Rat.cast_injective h
     simp [H,Matrix.IsSymm,Matrix.transpose_sub,Matrix.transpose_smul,hR2.eq,hR1s.eq]
   have hHq : ∀ x:Fin 3→ ℝ,qform (castMat H) x=(m' 2 - m' 0)*(Y' x 2)^2:=by
     intro x
     have hsub:castMat H=castMat R2 - (r_q:ℝ)•castMat R₁:=by
       ext i j;simp [H,castMat]
     have hlin:qform (castMat H) x=qform (castMat R2) x - (r_q:ℝ)*qform (castMat R₁) x:=by
       rw [hsub];simp only [qform,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
         Fin.sum_univ_three];ring
     rw [hlin,hB1' x,hB2' x,← hr_eq,hm01'];ring
   obtain ⟨i₀,hi₀_pos,_,hker_iff⟩:=rank1_rational_line H hH_symm Y' (by linarith) hHq
   obtain ⟨u,v,hu_ker,hv_ker,hli_uv⟩:=two_indep_int_in_ker (fun j=>H i₀ j) hi₀_pos.ne'
   have huY2:Y' (z2r u) 2=0:=(hker_iff (z2r u)).mpr hu_ker
   have hvY2:Y' (z2r v) 2=0:=(hker_iff (z2r v)).mpr hv_ker
   have hline : ∀ w:Fin 3→ ℤ,w≠0→ Y' (z2r w) 2=0 →
       ∃ x:Fin 3→ ℤ,x≠0∧qformQ Q₁ x=qformQ R₁ w∧X' (z2r x) 1=0∧X' (z2r x) 2=0:=by
     intro w hw hYw2
     obtain ⟨x,hx,h1,h2⟩:=hBA' w hw
     have h2R:qform (castMat Q2) (z2r x)=l' 0*qform (castMat Q₁) (z2r x):=by
       rw [qform_castMat Q2 x,h2,← qform_castMat R2 w,qform_castMat Q₁ x,h1,← qform_castMat R₁ w,
         hB2' (z2r w),hB1' (z2r w),hYw2,← hm01',hm0'];ring
     rw [hA2' (z2r x),hA1' (z2r x)] at h2R
     have hsum0:(l' 1 - l' 0)*(X' (z2r x) 1)^2+(l' 2 - l' 0)*(X' (z2r x) 2)^2=0:=by
       linarith
     have hx1:X' (z2r x) 1=0:=by
       have hsq:(X' (z2r x) 1)^2=0:=by
         nlinarith [sq_nonneg (X' (z2r x) 1),sq_nonneg (X' (z2r x) 2)]
       exact sq_eq_zero_iff.mp hsq
     have hx2:X' (z2r x) 2=0:=by
       have hsq:(X' (z2r x) 2)^2=0:=by
         nlinarith [sq_nonneg (X' (z2r x) 1),sq_nonneg (X' (z2r x) 2)]
       exact sq_eq_zero_iff.mp hsq
     exact ⟨x,hx,h1,hx1,hx2⟩
   have hu_ne:u≠0:=fun h0=>one_ne_zero (hli_uv 1 0 (by simp [h0])).1
   obtain ⟨x₀,hx₀_ne,hx₀_val,hx₀1,hx₀2⟩:=hline u hu_ne huY2
   have hx₀0_ne:X' (z2r x₀) 0≠0:=by
     intro h0
     have hX0:X' (z2r x₀)=0:=by
       ext i;fin_cases i<;>assumption
     have hzx0:z2r x₀=0:=X'.injective (by simpa using hX0)
     exact hx₀_ne (funext fun i=>Int.cast_injective (show ((x₀ i:ℤ):ℝ)=((0:ℤ):ℝ) by simpa [z2r] using congrFun hzx0 i))
   have hk₀_ex : ∃ k₀:Fin 3,x₀ k₀≠0:=by
     by_contra hall;push Not at hall;exact hx₀_ne (funext hall)
   obtain ⟨k₀,hk₀⟩:=hk₀_ex
   refine not_all_rat_sq_ratio_of_pd_bin R₁ hR₁ u v hli_uv ?_
   intro a b hab
   let w:Fin 3→ ℤ:=a•u+b•v
   have hw_ne:w≠0:=fun h0=>by have:=hli_uv a b h0;omega
   have hwY2:Y' (z2r w) 2=0:=by
     have hwR:z2r w=(a:ℝ)•z2r u+(b:ℝ)•z2r v:=by
       ext i;simp [w,z2r]
     rw [hwR,map_add,map_smul,map_smul];simp [huY2,hvY2]
   obtain ⟨x,hx_ne,hx_val,hx1,hx2⟩:=hline w hw_ne hwY2
   let tR:ℝ:=X' (z2r x) 0/X' (z2r x₀) 0
   have hX_eq:X' (z2r x)=tR•X' (z2r x₀):=by
     ext i;fin_cases i
     · simp [tR,div_mul_cancel₀ _ hx₀0_ne]
     · simp [hx1,hx₀1]
     · simp [hx2,hx₀2]
   have hx_eq:z2r x=tR•z2r x₀:=X'.injective (by rw [map_smul,hX_eq])
   let tQ:ℚ:=(x k₀:ℚ)/(x₀ k₀:ℚ)
   have ht_eq:tR=(tQ:ℝ):=by
     have hkR:=congrFun hx_eq k₀
     simp only [z2r,Pi.smul_apply,smul_eq_mul] at hkR
     have hk0R:(x₀ k₀:ℝ)≠0:=Int.cast_ne_zero.mpr hk₀
     simp only [tQ,Rat.cast_div,Rat.cast_intCast]
     rw [eq_div_iff hk0R];linarith
   refine ⟨tQ,?_⟩
   have hvalR:(qformQ R₁ w:ℝ)=((tQ^2*qformQ R₁ u:ℚ):ℝ):=by
     rw [← hx_val,← qform_castMat,hx_eq,qform_smul_vec,ht_eq,qform_castMat,hx₀_val]
     push_cast;ring
   exact Rat.cast_injective hvalR
 constructor
 · refine lt_of_le_of_ne hm01 fun h=>?_
   exact hno_left Q₂ R₂ X Y l m hQ₂ hR₂ hl01 hl12 h (by linarith) hm0 hA1 hA2 hB1 hB2 hBA
 · refine lt_of_le_of_ne hm12 fun h=>?_
   let sw:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ) :=
     LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0:Fin 3) 2)
   let X':=X.trans sw
   let Y':=Y.trans sw
   let l':Fin 3→ ℝ:=fun i=>-l ((Equiv.swap (0:Fin 3) 2) i)
   let m':Fin 3→ ℝ:=fun i=>-m ((Equiv.swap (0:Fin 3) 2) i)
   have hsw0:Equiv.swap (0:Fin 3) 2 0=2:=by decide
   have hsw1:Equiv.swap (0:Fin 3) 2 1=1:=by decide
   have hsw2:Equiv.swap (0:Fin 3) 2 2=0:=by decide
   have hQ2n:(-Q₂).IsSymm:=by simp [Matrix.IsSymm,hQ₂.eq]
   have hR2n:(-R₂).IsSymm:=by simp [Matrix.IsSymm,hR₂.eq]
   have hneg_qform : ∀(M:Matrix (Fin 3) (Fin 3) ℚ) (x:Fin 3→ ℝ),
       qform (castMat (-M)) x = -qform (castMat M) x:=fun M x=>by
     simp [qform,castMat,Fin.sum_univ_three];ring
   have hneg_qformQ : ∀(M:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ),
       qformQ (-M) v = -qformQ M v:=fun M v=>by
     simp [qformQ,Fin.sum_univ_three];ring
   refine hno_left (-Q₂) (-R₂) X' Y' l' m' hQ2n hR2n
     (by simp [l',hsw0,hsw1];linarith)
     (by simp [l',hsw1,hsw2];linarith)
     (by simp [m',hsw0,hsw1];linarith)
     (by simp [m',hsw1,hsw2];linarith)
     (by simp [l',m',hsw0];linarith)
     (fun x=>by rw [hA1 x];change _=X x (Equiv.swap 0 2 0)^2+X x (Equiv.swap 0 2 1)^2+X x (Equiv.swap 0 2 2)^2;rw [hsw0,hsw1,hsw2];ring)
     (fun x=>by rw [hneg_qform,hA2 x];change _=l' 0*X x (Equiv.swap 0 2 0)^2+l' 1*X x (Equiv.swap 0 2 1)^2+l' 2*X x (Equiv.swap 0 2 2)^2;simp only [l',hsw0,hsw1,hsw2];ring)
     (fun x=>by rw [hB1 x];change _=Y x (Equiv.swap 0 2 0)^2+Y x (Equiv.swap 0 2 1)^2+Y x (Equiv.swap 0 2 2)^2;rw [hsw0,hsw1,hsw2];ring)
     (fun x=>by rw [hneg_qform,hB2 x];change _=m' 0*Y x (Equiv.swap 0 2 0)^2+m' 1*Y x (Equiv.swap 0 2 1)^2+m' 2*Y x (Equiv.swap 0 2 2)^2;simp only [m',hsw0,hsw1,hsw2];ring)
     (fun w hw=>by
       obtain ⟨v,hv,h1,h2⟩:=hBA w hw
       exact ⟨v,hv,h1,by rw [hneg_qformQ,hneg_qformQ,h2]⟩)
theorem distinct_eigs_equiv (Q₁ Q₂ R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ)
   (hQ₁:IsPD (castMat Q₁)) (hQ₂:Q₂.IsSymm) (hR₁:IsPD (castMat R₁)) (hR₂:R₂.IsSymm)
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ)
   (hl01:l 0< l 1) (hl12:l 1< l 2) (hm01:m 0≤ m 1) (hm12:m 1≤ m 2)
   (hm0:m 0=l 0) (hm2:m 2=l 2)
   (hA1 : ∀ x,qform (castMat Q₁) x=(X x 0)^2+(X x 1)^2+(X x 2)^2)
   (hA2 : ∀ x,qform (castMat Q₂) x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2)
   (hB1 : ∀ x,qform (castMat R₁) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2)
   (hB2 : ∀ x,qform (castMat R₂) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2)
   (hAB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     qformQ R₁ w=qformQ Q₁ v∧qformQ R₂ w=qformQ Q₂ v)
   (hBA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     qformQ Q₁ v=qformQ R₁ w∧qformQ Q₂ v=qformQ R₂ w)
   (hrep : ∀ {a b c:ℚ} {r s:ℝ},r≠s→ 2*r+s=(a:ℝ) →
     r^2+2*r*s=(b:ℝ)→ r^2*s=(c:ℝ) →
     ∃ r_q s_q:ℚ,r=(r_q:ℝ)∧s=(s_q:ℝ))
   (hpencil : ∀(X' Y':(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l₀ l₁ l₂ m₁:ℝ),
     l₀< l₁→ l₁< l₂→ l₀< m₁→ m₁< l₂ →
     (∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
       (Y' (z2r w) 0^2+Y' (z2r w) 1^2+Y' (z2r w) 2^2 =
         X' (z2r v) 0^2+X' (z2r v) 1^2+X' (z2r v) 2^2) ∧
       (l₀*Y' (z2r w) 0^2+m₁*Y' (z2r w) 1^2+l₂*Y' (z2r w) 2^2 =
         l₀*X' (z2r v) 0^2+l₁*X' (z2r v) 1^2+l₂*X' (z2r v) 2^2)) →
     (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
       (X' (z2r v) 0^2+X' (z2r v) 1^2+X' (z2r v) 2^2 =
         Y' (z2r w) 0^2+Y' (z2r w) 1^2+Y' (z2r w) 2^2) ∧
       (l₀*X' (z2r v) 0^2+l₁*X' (z2r v) 1^2+l₂*X' (z2r v) 2^2 =
         l₀*Y' (z2r w) 0^2+m₁*Y' (z2r w) 1^2+l₂*Y' (z2r w) 2^2)) →
     m₁=l₁ ∧
     (∀ v:Fin 3→ ℤ,∃ w:Fin 3→ ℤ,∀ i:Fin 3,|Y' (z2r w) i| = |X' (z2r v) i|) ∧
     (∀ w:Fin 3→ ℤ,∃ v:Fin 3→ ℤ,∀ i:Fin 3,|X' (z2r v) i| = |Y' (z2r w) i|))
   (hsign : ∀(Λ₁ Λ₂:AddSubgroup (Fin 3→ ℝ)),
     (∀ x ∈ Λ₁,∃ y ∈ Λ₂,∀ i:Fin 3,|x i| = |y i|) →
     (∀ j:Fin 3,∃ ε > 0,∀ t:ℝ,Pi.single j t ∈ Λ₂→ t≠0→ ε ≤ |t|) →
     ∃ k:Fin 4,∀ x ∈ Λ₁,signOp k x ∈ Λ₂) :
   ∃ U:Matrix (Fin 3) (Fin 3) ℤ,IsUnit U.det ∧
     (∀ x:Fin 3→ ℝ,qform (castMat R₁) x=qform (castMat Q₁) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)) ∧
     (∀ x:Fin 3→ ℝ,qform (castMat R₂) x=qform (castMat Q₂) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)):=by
 have ⟨hm01_lt,hm12_lt⟩:=middle_eigenvalue_strict Q₁ Q₂ R₁ R₂ hQ₁ hQ₂ hR₁ hR₂
   X Y l m hl01 hl12 hm01 hm12 hm0 hm2 hA1 hA2 hB1 hB2 hBA hrep
 have ⟨hm1_eq,habs_AB,habs_BA⟩:=hpencil X Y (l 0) (l 1) (l 2) (m 1)
   hl01 hl12 (by linarith) (by linarith)
   (fun v hv=>by
     obtain ⟨w,hw,h1,h2⟩:=hAB v hv
     refine ⟨w,hw,?_,?_⟩
     · rw [← hB1,← hA1,qform_castMat,qform_castMat,h1]
     · rw [← hA2,qform_castMat,← h2,← qform_castMat,hB2,hm0,hm2])
   (fun w hw=>by
     obtain ⟨v,hv,h1,h2⟩:=hBA w hw
     refine ⟨v,hv,?_,?_⟩
     · rw [← hA1,← hB1,qform_castMat,qform_castMat,h1]
     · rw [← hA2,qform_castMat,h2,← qform_castMat,hB2,hm0,hm2])
 let zHom:(Fin 3→ ℤ) →+ (Fin 3→ ℝ) :=
   { toFun:=z2r
     map_zero':=by ext i;simp [z2r]
     map_add':=fun a b=>by ext i;simp [z2r] }
 let Λ₁:AddSubgroup (Fin 3→ ℝ):=(X.toAddMonoidHom.comp zHom).range
 let Λ₂:AddSubgroup (Fin 3→ ℝ):=(Y.toAddMonoidHom.comp zHom).range
 have hdisc_of_pd : ∀(M:Matrix (Fin 3) (Fin 3) ℚ) (Z:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)),
     IsPD (castMat M)→ (∀ x,qform (castMat M) x=(Z x 0)^2+(Z x 1)^2+(Z x 2)^2) →
     ∀ j:Fin 3,∃ ε > 0,∀ t:ℝ,Pi.single j t ∈ (Z.toAddMonoidHom.comp zHom).range →
       t≠0→ ε ≤ |t|:=by
   intro M Z hM hZq j
   let D:ℕ:=∏ p:Fin 3 × Fin 3,(M p.1 p.2).den
   have hD_pos:0< D:=Finset.prod_pos fun p _=>(M p.1 p.2).den_pos
   refine ⟨Real.sqrt (1/(D:ℝ)),Real.sqrt_pos.mpr (by positivity),?_⟩
   intro t ⟨v,hv⟩ ht0
   have hv_ne:v≠0:=by
     intro h0;subst h0
     have:(0:Fin 3→ ℝ)=Pi.single j t:=by simpa using hv
     have:=congrFun this j;simp at this;exact ht0 this.symm
   have hZval:t^2=(qformQ M v:ℝ):=by
     rw [← qform_castMat,hZq]
     have hZv:Z (z2r v)=Pi.single j t:=hv
     rw [hZv];fin_cases j<;>simp
   have hposQ:0< qformQ M v:=by
     have:0< (qformQ M v:ℝ):=by rw [← hZval];exact sq_pos_of_ne_zero ht0
     exact_mod_cast this
   have hDmul_int : ∃ N:ℤ,((D:ℚ)*qformQ M v)=(N:ℚ):=by
     have hterm : ∀ i j:Fin 3,∃ n:ℤ,(D:ℚ)*(M i j*(v i:ℚ)*(v j:ℚ))=(n:ℚ):=by
       intro i j
       have hdvd:(M i j).den∣ D:=Finset.dvd_prod_of_mem _ (Finset.mem_univ (i,j))
       obtain ⟨q,hq⟩:=hdvd
       refine ⟨(q:ℤ)*(M i j).num*v i*v j,?_⟩
       have hMij:((M i j).den:ℚ)*M i j=((M i j).num:ℚ):=by
         have hne:((M i j).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (M i j).den_pos.ne'
         rw [mul_comm];exact ((div_eq_iff hne).mp (Rat.num_div_den (M i j))).symm
       rw [hq];push_cast
       linear_combination (q:ℚ)*(v i:ℚ)*(v j:ℚ)*hMij
     choose f hf using hterm
     refine ⟨∑ i:Fin 3,∑ j:Fin 3,f i j,?_⟩
     simp only [qformQ,Finset.mul_sum,Int.cast_sum]
     exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>hf i j
   obtain ⟨N,hN⟩:=hDmul_int
   have hN_pos:0< N:=by
     have:(0:ℚ)< (N:ℚ):=by rw [← hN];positivity
     exact_mod_cast this
   have hN_ge1:(1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN_pos
   have hge:1/(D:ℝ)≤ t^2:=by
     rw [hZval,div_le_iff₀ (Nat.cast_pos.mpr hD_pos)]
     have hNR:(D:ℝ)*(qformQ M v:ℝ)=(N:ℝ):=by exact_mod_cast hN
     linarith
   calc Real.sqrt (1/(D:ℝ))≤ Real.sqrt (t^2):=Real.sqrt_le_sqrt hge
     _ = |t|:=Real.sqrt_sq_eq_abs t
 obtain ⟨k₁,hk₁⟩:=hsign Λ₁ Λ₂
   (fun x ⟨v,hv⟩=>by
     obtain ⟨w,hw⟩:=habs_AB v
     exact ⟨Y (z2r w),⟨w,rfl⟩,fun i=>by rw [← hv];exact (hw i).symm⟩)
   (hdisc_of_pd R₁ Y hR₁ hB1)
 obtain ⟨k₂,hk₂⟩:=hsign Λ₂ Λ₁
   (fun y ⟨w,hw⟩=>by
     obtain ⟨v,hv⟩:=habs_BA w
     exact ⟨X (z2r v),⟨v,rfl⟩,fun i=>by rw [← hw];exact (hv i).symm⟩)
   (hdisc_of_pd Q₁ X hQ₁ hA1)
 have hex_U : ∀ j:Fin 3,∃ v:Fin 3→ ℤ,X (z2r v)=signOp k₂ (Y (z2r (Pi.single j 1))) :=
   fun j=>hk₂ _ ⟨Pi.single j 1,rfl⟩
 have hex_V : ∀ j:Fin 3,∃ w:Fin 3→ ℤ,Y (z2r w)=signOp k₁ (X (z2r (Pi.single j 1))) :=
   fun j=>hk₁ _ ⟨Pi.single j 1,rfl⟩
 choose ucol hucol using hex_U
 choose vcol hvcol using hex_V
 let U:Matrix (Fin 3) (Fin 3) ℤ:=Matrix.of fun i j=>ucol j i
 let V:Matrix (Fin 3) (Fin 3) ℤ:=Matrix.of fun i j=>vcol j i
 have hsign_lin : ∀(k:Fin 4) (c:ℝ) (x:Fin 3→ ℝ),signOp k (c•x)=c•signOp k x:=by
   intro k c x;fin_cases k<;>ext i<;>simp only [signOp,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
     AddMonoidHom.id_apply,Pi.smul_apply,smul_eq_mul]<;>split_ifs<;>ring
 have hXU : ∀ x:Fin 3→ ℝ,X ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)=signOp k₂ (Y x):=by
   intro x
   have hx:x = ∑ j:Fin 3,x j•Pi.single j (1:ℝ):=by ext i;simp [Pi.single_apply]
   conv_lhs=>rw [hx]
   conv_rhs=>rw [hx]
   rw [Matrix.mulVec_sum,map_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [Matrix.mulVec_smul,map_smul,map_smul,hsign_lin]
   congr 1
   have hcol:(U.map (Int.cast:ℤ→ ℝ)).mulVec (Pi.single j (1:ℝ))=z2r (ucol j):=by
     ext i;simp [U,z2r,Matrix.mulVec,dotProduct,Pi.single_apply]
   have hpe:Pi.single j (1:ℝ)=z2r (Pi.single j 1):=by
     ext i;simp [z2r,Pi.single_apply]
   rw [hcol,hpe,hucol j]
 have hYV : ∀ x:Fin 3→ ℝ,Y ((V.map (Int.cast:ℤ→ ℝ)).mulVec x)=signOp k₁ (X x):=by
   intro x
   have hx:x = ∑ j:Fin 3,x j•Pi.single j (1:ℝ):=by ext i;simp [Pi.single_apply]
   conv_lhs=>rw [hx]
   conv_rhs=>rw [hx]
   rw [Matrix.mulVec_sum,map_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [Matrix.mulVec_smul,map_smul,map_smul,hsign_lin]
   congr 1
   have hcol:(V.map (Int.cast:ℤ→ ℝ)).mulVec (Pi.single j (1:ℝ))=z2r (vcol j):=by
     ext i;simp [V,z2r,Matrix.mulVec,dotProduct,Pi.single_apply]
   have hpe:Pi.single j (1:ℝ)=z2r (Pi.single j 1):=by
     ext i;simp [z2r,Pi.single_apply]
   rw [hcol,hpe,hvcol j]
 let sMat:Fin 4→ Matrix (Fin 3) (Fin 3) ℝ:=fun k =>
   match k with
   | 0=>1
   | 1=>Matrix.diagonal ![-1,1,1]
   | 2=>Matrix.diagonal ![1,-1,1]
   | 3=>Matrix.diagonal ![1,1,-1]
 have hsMat_mul : ∀(k:Fin 4) (y:Fin 3→ ℝ),(sMat k).mulVec y=signOp k y:=by
   intro k y;fin_cases k<;>ext i<;>fin_cases i <;>
     simp [sMat,signOp,Matrix.mulVec_diagonal]
 have hsMat_det : ∀ k:Fin 4,(sMat k).det^2=1:=by
   intro k;fin_cases k<;>simp [sMat,Matrix.det_diagonal,Fin.prod_univ_three]
 let PY:Matrix (Fin 3) (Fin 3) ℝ:=LinearMap.toMatrix' Y.toLinearMap
 let PYinv:Matrix (Fin 3) (Fin 3) ℝ:=LinearMap.toMatrix' Y.symm.toLinearMap
 have hPY_mv : ∀ x,PY.mulVec x=Y x:=fun x=>by simp [PY,LinearMap.toMatrix'_mulVec]
 have hPYinv_mv : ∀ x,PYinv.mulVec x=Y.symm x:=fun x=>by simp [PYinv,LinearMap.toMatrix'_mulVec]
 have hPY_inv:PY*PYinv=1:=by
   apply Matrix.ext_of_mulVec_single
   intro j
   rw [← Matrix.mulVec_mulVec,hPYinv_mv,hPY_mv,LinearEquiv.apply_symm_apply,Matrix.one_mulVec]
 have hPY_VU:PY*((V*U).map (Int.cast:ℤ→ ℝ))=sMat k₁*sMat k₂*PY:=by
   apply Matrix.ext_of_mulVec_single
   intro j
   rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
   have hmap:((V*U).map (Int.cast:ℤ→ ℝ)) =
       (V.map (Int.cast:ℤ→ ℝ))*(U.map (Int.cast:ℤ→ ℝ)):=by
     ext a b;simp [Matrix.mul_apply]
   rw [hmap,← Matrix.mulVec_mulVec,hPY_mv,hPY_mv,hYV,hXU,← hsMat_mul k₂,← hsMat_mul k₁,
     Matrix.mulVec_mulVec]
 have hdet_sq:((V*U).det:ℝ)^2=1:=by
   have hPYdet_ne:PY.det≠0:=by
     intro h0;have:=congrArg Matrix.det hPY_inv;simp [h0] at this
   have h1:=congrArg Matrix.det hPY_VU
   simp only [Matrix.det_mul] at h1
   have h2:(((V*U).map (Int.cast:ℤ→ ℝ)).det)=(sMat k₁).det*(sMat k₂).det:=by
     apply mul_left_cancel₀ hPYdet_ne;linarith
   have h3:(((V*U).map (Int.cast:ℤ→ ℝ)).det)=((V*U).det:ℝ):=by
     simpa [RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det (V*U)).symm
   rw [h3] at h2
   rw [h2,mul_pow,hsMat_det k₁,hsMat_det k₂,one_mul]
 have hdet_unit:IsUnit U.det:=by
   have hZ:(V.det*U.det)^2=1:=by
     have:(V*U).det^2=1:=by exact_mod_cast hdet_sq
     rwa [Matrix.det_mul] at this
   rcases sq_eq_one_iff.mp hZ with h1 | hm1
   · exact isUnit_iff_exists_inv.mpr ⟨V.det,by linarith⟩
   · exact isUnit_iff_exists_inv.mpr ⟨-V.det,by linarith⟩
 have hsign_sq : ∀(k:Fin 4) (y:Fin 3→ ℝ) (i:Fin 3),(signOp k y i)^2=(y i)^2:=by
   intro k y i;fin_cases k<;>fin_cases i<;>simp [signOp]
 refine ⟨U,hdet_unit,?_,?_⟩
 · intro x
   rw [hB1 x,hA1,hXU x]
   simp only [hsign_sq]
 · intro x
   rw [hB2 x,hA2,hXU x,hm0,hm1_eq,hm2]
   simp only [hsign_sq]
lemma castMat_linearIndependent_real {r:ℕ} (M:Fin r→ Matrix (Fin 3) (Fin 3) ℚ)
   (hM:LinearIndependent ℚ M) :
   ∀ c:Fin r→ ℝ,∑ k,c k•castMat (M k)=0→ ∀ k,c k=0:=by
 let f:(Fin r→ ℚ) →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ:=Fintype.linearCombination ℚ M
 have hf_inj:LinearMap.ker f = ⊥ :=
   LinearMap.ker_eq_bot'.mpr fun c hc=>funext ((Fintype.linearIndependent_iff.mp hM) c hc)
 obtain ⟨g,hg⟩:=f.exists_leftInverse_of_injective hf_inj
 let E:Fin 3→ Fin 3→ Matrix (Fin 3) (Fin 3) ℚ:=fun i j =>
   Matrix.of fun a b=>if a=i∧b=j then 1 else 0
 have hdecomp : ∀ A:Matrix (Fin 3) (Fin 3) ℚ,A = ∑ i:Fin 3,∑ j:Fin 3,A i j•E i j:=by
   intro A;ext a b
   simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,E,Matrix.of_apply]
   fin_cases a<;>fin_cases b<;>simp [Fin.sum_univ_three]
 have hleft : ∀ l k:Fin r,∑ i:Fin 3,∑ j:Fin 3,(g (E i j) l)*M k i j=if l=k then 1 else 0:=by
   intro l k
   have h1:=congrArg (fun φ=>φ (Pi.single k 1) l) hg
   simp only [LinearMap.comp_apply,LinearMap.id_apply,Pi.single_apply] at h1
   have hfk:f (Pi.single k 1)=M k:=by
     simp [f,Fintype.linearCombination_apply]
   rw [hfk] at h1
   conv_lhs at h1=>rw [hdecomp (M k)]
   simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h1
   rw [← h1]
   exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>mul_comm _ _
 intro c hc l
 have hzero : ∑ i:Fin 3,∑ j:Fin 3,((g (E i j) l:ℚ):ℝ) *
     (∑ k:Fin r,c k•castMat (M k)) i j=0:=by
   rw [hc];simp
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,castMat,Matrix.map_apply] at hzero
 have hswap : ∑ i:Fin 3,∑ j:Fin 3,((g (E i j) l:ℚ):ℝ) *
     ∑ k:Fin r,c k*(M k i j:ℝ) =
     ∑ k:Fin r,c k * ∑ i:Fin 3,∑ j:Fin 3,((g (E i j) l:ℚ):ℝ)*(M k i j:ℝ):=by
   trans ∑ i:Fin 3,∑ j:Fin 3,∑ k:Fin r,c k*(((g (E i j) l:ℚ):ℝ)*(M k i j:ℝ))
   · refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
     rw [Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>by ring
   · have hstep : ∑ i:Fin 3,∑ j:Fin 3,∑ k:Fin r,c k*(((g (E i j) l:ℚ):ℝ)*(M k i j:ℝ)) =
         ∑ i:Fin 3,∑ k:Fin r,∑ j:Fin 3,c k*(((g (E i j) l:ℚ):ℝ)*(M k i j:ℝ)) :=
       Finset.sum_congr rfl fun _ _=>Finset.sum_comm
     rw [hstep,Finset.sum_comm]
     refine Finset.sum_congr rfl fun k _=>?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun i _=>?_
     rw [Finset.mul_sum]
 rw [hswap] at hzero
 have hinner : ∀ k:Fin r,
     ∑ i:Fin 3,∑ j:Fin 3,((g (E i j) l:ℚ):ℝ)*(M k i j:ℝ)=if l=k then 1 else 0:=by
   intro k
   have hR:((∑ i:Fin 3,∑ j:Fin 3,g (E i j) l*M k i j:ℚ):ℝ) =
       ((if l=k then (1:ℚ) else 0:ℚ):ℝ):=congrArg Rat.cast (hleft l k)
   split_ifs at hR ⊢<;>simpa using hR
 simp_rw [hinner] at hzero
 simpa using hzero
set_option maxHeartbeats 800000 in
theorem r_ge_3_equiv {r:ℕ} (hr3:3≤ r)
   (α : Fin r→ ℝ) (As Bs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ)
   (hAs_li:LinearIndependent ℚ As)
   (hsym : ∀ k,(As k).IsSymm∧(Bs k).IsSymm)
   (A B:Matrix (Fin 3) (Fin 3) ℝ)
   (hA_eq:A = ∑ k,α k•castMat (As k))
   (hB_eq:B = ∑ k,α k•castMat (Bs k))
   (hjoint_AB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧ ∀ k,qformQ (Bs k) w=qformQ (As k) v)
   (hjoint_BA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧ ∀ k,qformQ (As k) v=qformQ (Bs k) w)
   (hspec : ∀ c:Fin r→ ℝ,
     (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*qform (castMat (As k)) x) ↔
     (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*qform (castMat (Bs k)) x))
   (q₀:Fin r→ ℚ)
   (hA0_pd:IsPD (∑ k,(q₀ k:ℝ)•castMat (As k)))
   (hB0_pd:IsPD (∑ k,(q₀ k:ℝ)•castMat (Bs k)))
   (hcong : ∀ A₁:Matrix (Fin 3) (Fin 3) ℝ,IsPD A₁ →
     ∃ T Tinv:Matrix (Fin 3) (Fin 3) ℝ,T*Tinv=1∧Tinv*T=1 ∧
       Tᵀ * A₁*T=1 ∧ ∀ x,qform A₁ x = ∑ i:Fin 3,(Tinv.mulVec x i)^2)
   (hdiag : ∀ S:Matrix (Fin 3) (Fin 3) ℝ,S.IsSymm →
     ∃(Q:Matrix (Fin 3) (Fin 3) ℝ) (l:Fin 3→ ℝ),
       Qᵀ * Q=1∧Q*Qᵀ = 1∧l 0≤ l 1∧l 1≤ l 2 ∧
       Q*S*Qᵀ = Matrix.diagonal l ∧
       ∀ x,qform S x = ∑ i:Fin 3,l i*(Q.mulVec x i)^2)
   (hdisc_eig : ∀(S Q:Matrix (Fin 3) (Fin 3) ℝ) (l:Fin 3→ ℝ),
     Qᵀ * Q=1→ Q*Qᵀ = 1→ Q*S*Qᵀ = Matrix.diagonal l →
     symmDisc3 S=((l 1 - l 0)*(l 2 - l 1)*(l 2 - l 0))^2)
   (hdim3 : ∀ M₁ M₂:Matrix (Fin 3) (Fin 3) ℝ,M₁.IsSymm→ M₂.IsSymm →
     (∀ a b c:ℝ,a•(1:Matrix (Fin 3) (Fin 3) ℝ)+b•M₁+c•M₂=0→ a=0∧b=0∧c=0) →
     ∃ a b c:ℝ,symmDisc3 (a•(1:Matrix (Fin 3) (Fin 3) ℝ)+b•M₁+c•M₂)≠0)
   (hsim : ∀ A₁ A₂:Matrix (Fin 3) (Fin 3) ℝ,IsPD A₁→ A₂.IsSymm →
     ∃(X:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l:Fin 3→ ℝ),
       l 0≤ l 1∧l 1≤ l 2 ∧
       (∀ x,qform A₁ x=(X x 0)^2+(X x 1)^2+(X x 2)^2) ∧
       (∀ x,qform A₂ x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2))
   (hspec_ext : ∀(A₁ A₂ B₁ B₂:Matrix (Fin 3) (Fin 3) ℝ)
     (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ),
     l 0≤ l 1→ l 1≤ l 2→ m 0≤ m 1→ m 1≤ m 2 →
     (∀ x,qform A₁ x=(X x 0)^2+(X x 1)^2+(X x 2)^2) →
     (∀ x,qform A₂ x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2) →
     (∀ x,qform B₁ x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2) →
     (∀ x,qform B₂ x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2) →
     (∀ c₁ c₂:ℝ,(∀ x,0≤ c₁*qform A₁ x+c₂*qform A₂ x) ↔
                   (∀ x,0≤ c₁*qform B₁ x+c₂*qform B₂ x)) →
     m 0=l 0∧m 2=l 2)
   (hfin : ∀ A₁ B₁:Matrix (Fin 3) (Fin 3) ℝ,IsPD A₁ →
     Set.Finite {U:Matrix (Fin 3) (Fin 3) ℤ | IsUnit U.det ∧
       ∀ x:Fin 3→ ℝ,qform B₁ x=qform A₁ ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)})
   (hdistinct : ∀(Q₁ Q₂ R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ),
     IsPD (castMat Q₁)→ Q₂.IsSymm→ IsPD (castMat R₁)→ R₂.IsSymm →
     ∀(X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ),
     l 0< l 1→ l 1< l 2→ m 0≤ m 1→ m 1≤ m 2→ m 0=l 0→ m 2=l 2 →
     (∀ x,qform (castMat Q₁) x=(X x 0)^2+(X x 1)^2+(X x 2)^2) →
     (∀ x,qform (castMat Q₂) x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2) →
     (∀ x,qform (castMat R₁) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2) →
     (∀ x,qform (castMat R₂) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2) →
     (∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0∧qformQ R₁ w=qformQ Q₁ v∧qformQ R₂ w=qformQ Q₂ v) →
     (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0∧qformQ Q₁ v=qformQ R₁ w∧qformQ Q₂ v=qformQ R₂ w) →
     ∃ U:Matrix (Fin 3) (Fin 3) ℤ,IsUnit U.det ∧
       (∀ x:Fin 3→ ℝ,qform (castMat R₁) x=qform (castMat Q₁) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)) ∧
       (∀ x:Fin 3→ ℝ,qform (castMat R₂) x=qform (castMat Q₂) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x))) :
   ∃ U:Matrix (Fin 3) (Fin 3) ℤ,IsUnit U.det ∧
     ∀ x:Fin 3→ ℝ,qform B x=qform A ((U.map (Int.cast:ℤ→ ℝ)).mulVec x):=by
 have:NeZero r:=⟨by omega⟩
 have hq0_ne : ∃ k₀:Fin r,q₀ k₀≠0:=by
   by_contra hall;push Not at hall
   have h0 : ∑ k,(q₀ k:ℝ)•castMat (As k)=0:=by simp [hall]
   have hpos:=hA0_pd.2 (Pi.single 0 1) (by intro h;have:=congrFun h 0;simp at this)
   rw [h0] at hpos;simp [qform] at hpos
 obtain ⟨k₀,hk₀⟩:=hq0_ne
 let σ : Equiv.Perm (Fin r):=Equiv.swap 0 k₀
 let A₀q:Matrix (Fin 3) (Fin 3) ℚ:=∑ k,q₀ k•As k
 let B₀q:Matrix (Fin 3) (Fin 3) ℚ:=∑ k,q₀ k•Bs k
 let M:Fin r→ Matrix (Fin 3) (Fin 3) ℚ:=fun j=>if j=0 then A₀q else As (σ j)
 let N:Fin r→ Matrix (Fin 3) (Fin 3) ℚ:=fun j=>if j=0 then B₀q else Bs (σ j)
 have hcast_sum : ∀(f:Fin r→ ℚ) (Ms:Fin r→ Matrix (Fin 3) (Fin 3) ℚ),
     castMat (∑ k,f k•Ms k) = ∑ k,(f k:ℝ)•castMat (Ms k):=fun f Ms=>by
   ext i j;simp [castMat,Matrix.sum_apply,Matrix.smul_apply]
 have hM0_pd:IsPD (castMat (M 0)):=by simpa [M,A₀q,hcast_sum] using hA0_pd
 have hN0_pd:IsPD (castMat (N 0)):=by simpa [N,B₀q,hcast_sum] using hB0_pd
 have hMN_symm : ∀ j,(M j).IsSymm∧(N j).IsSymm:=by
   intro j;by_cases hj:j=0
   · subst hj;simp only [M,N,↓reduceIte,A₀q,B₀q]
     constructor
     · ext a b;simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply]
       refine Finset.sum_congr rfl fun k _=>?_
       have:=congrFun (congrFun (hsym k).1.eq a) b;simp [Matrix.transpose_apply] at this;rw [this]
     · ext a b;simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply]
       refine Finset.sum_congr rfl fun k _=>?_
       have:=congrFun (congrFun (hsym k).2.eq a) b;simp [Matrix.transpose_apply] at this;rw [this]
   · simp only [M,N,hj,↓reduceIte];exact hsym (σ j)
 have hM_li:LinearIndependent ℚ M:=by
   rw [Fintype.linearIndependent_iff]
   intro c hc
   have hrewrite : ∑ k:Fin r,(c 0*q₀ k+if k=k₀ then 0 else c (σ.symm k))•As k=0:=by
     have h0 : ∑ j:Fin r,c j•M j =
         c 0•(∑ k,q₀ k•As k) + ∑ j ∈ Finset.univ.erase (0:Fin r),c j•As (σ j):=by
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r))]
       simp only [M,↓reduceIte,A₀q]
       congr 1
       refine Finset.sum_congr rfl fun j hj=>by
         have hj0:j≠0:=Finset.ne_of_mem_erase hj
         simp [hj0]
     rw [h0,Finset.smul_sum] at hc
     have hreidx : ∑ j ∈ Finset.univ.erase (0:Fin r),c j•As (σ j) =
         ∑ k:Fin r,(if k=k₀ then 0 else c (σ.symm k))•As k:=by
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
       simp only [↓reduceIte,zero_smul,zero_add]
       refine Finset.sum_bij (fun j _=>σ j)
         (fun j hj=>Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hj (by
           have : σ j = σ 0:=by simpa [σ] using h
           exact σ.injective this),Finset.mem_univ _⟩)
         (fun j₁ _ j₂ _ h=>σ.injective h)
         (fun k hk=>⟨σ.symm k,Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hk (by
           have:=congrArg σ h;simpa [σ] using this),Finset.mem_univ _⟩,by simp⟩)
         (fun j hj=>by
           have hne : σ j≠k₀:=fun h=>Finset.ne_of_mem_erase hj (σ.injective (by simpa [σ] using h))
           simp [hne])
     rw [hreidx,← Finset.sum_add_distrib] at hc
     convert hc using 1
     refine Finset.sum_congr rfl fun k _=>by rw [smul_smul,add_smul]
   have hcoeff:=(Fintype.linearIndependent_iff.mp hAs_li) _ hrewrite
   have hc0:c 0=0:=by
     have hk:=hcoeff k₀;simp at hk;exact hk.resolve_right hk₀
   intro j
   by_cases hj:j=0
   · subst hj;exact hc0
   · have hk:=hcoeff (σ j)
     have hne : σ j≠k₀:=fun h=>hj (σ.injective (by simpa [σ] using h))
     simpa [hc0,hne] using hk
 have hM_liR:=castMat_linearIndependent_real M hM_li
 let β : Fin r→ ℝ:=fun j =>
   if j=0 then α k₀/(q₀ k₀:ℝ)
   else α (σ j) - (α k₀/(q₀ k₀:ℝ))*(q₀ (σ j):ℝ)
 have hq0k0R:(q₀ k₀:ℝ)≠0:=Rat.cast_ne_zero.mpr hk₀
 have hlin_comb : ∀(Xs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ)
     (Ys:Fin r→ Matrix (Fin 3) (Fin 3) ℚ),
     Ys 0 = ∑ k,q₀ k•Xs k→ (∀ j≠0,Ys j=Xs (σ j)) →
     ∑ j:Fin r,β j•castMat (Ys j) = ∑ k:Fin r,α k•castMat (Xs k):=by
   intro Xs Ys hY0 hYj
   rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r)),hY0,hcast_sum,Finset.smul_sum]
   have h1 : ∑ j ∈ Finset.univ.erase (0:Fin r),β j•castMat (Ys j) =
       ∑ k ∈ Finset.univ.erase k₀,(α k - (α k₀/(q₀ k₀:ℝ))*(q₀ k:ℝ))•castMat (Xs k):=by
     refine Finset.sum_bij (fun j _=>σ j)
       (fun j hj=>Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hj (σ.injective (by simpa [σ] using h)),
         Finset.mem_univ _⟩)
       (fun j₁ _ j₂ _ h=>σ.injective h)
       (fun k hk=>⟨σ.symm k,Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hk (by
         have:=congrArg σ h;simpa [σ] using this),Finset.mem_univ _⟩,by simp⟩)
       (fun j hj=>by
         have hj0:j≠0:=Finset.ne_of_mem_erase hj
         simp [β,hj0,hYj j hj0])
   rw [h1]
   rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
   conv_rhs=>rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
   have hk0_term : β 0•((q₀ k₀:ℝ)•castMat (Xs k₀)) = α k₀•castMat (Xs k₀):=by
     simp only [β,↓reduceIte,smul_smul];rw [div_mul_cancel₀ _ hq0k0R]
   rw [hk0_term,add_assoc]
   congr 1
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun k _=>?_
   simp only [β,↓reduceIte,smul_smul,sub_smul];abel
 have hA_M:A = ∑ j,β j•castMat (M j):=by
   rw [hA_eq];exact (hlin_comb As M (by simp [M,A₀q]) (fun j hj=>by simp [M,hj])).symm
 have hB_N:B = ∑ j,β j•castMat (N j):=by
   rw [hB_eq];exact (hlin_comb Bs N (by simp [N,B₀q]) (fun j hj=>by simp [N,hj])).symm
 have hMN_AB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧ ∀ j,qformQ (N j) w=qformQ (M j) v:=by
   intro v hv
   obtain ⟨w,hw,hkw⟩:=hjoint_AB v hv
   refine ⟨w,hw,fun j=>?_⟩
   by_cases hj:j=0
   · subst hj;simp only [M,N,↓reduceIte,A₀q,B₀q]
     have hqsum : ∀(Xs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ) (x:Fin 3→ ℤ),
         qformQ (∑ k,q₀ k•Xs k) x = ∑ k,q₀ k*qformQ (Xs k) x:=fun Xs x=>by
       have hR:((qformQ (∑ k,q₀ k•Xs k) x:ℚ):ℝ)=((∑ k,q₀ k*qformQ (Xs k) x:ℚ):ℝ):=by
         rw [← qform_castMat,hcast_sum,qform_linear_combo]
         simp [qform_castMat]
       exact Rat.cast_injective hR
     rw [hqsum Bs w,hqsum As v]
     exact Finset.sum_congr rfl fun k _=>by rw [hkw k]
   · simp [M,N,hj,hkw]
 have hMN_BA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧ ∀ j,qformQ (M j) v=qformQ (N j) w:=by
   intro w hw
   obtain ⟨v,hv,hkv⟩:=hjoint_BA w hw
   refine ⟨v,hv,fun j=>?_⟩
   by_cases hj:j=0
   · subst hj;simp only [M,N,↓reduceIte,A₀q,B₀q]
     have hqsum : ∀(Xs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ) (x:Fin 3→ ℤ),
         qformQ (∑ k,q₀ k•Xs k) x = ∑ k,q₀ k*qformQ (Xs k) x:=fun Xs x=>by
       have hR:((qformQ (∑ k,q₀ k•Xs k) x:ℚ):ℝ)=((∑ k,q₀ k*qformQ (Xs k) x:ℚ):ℝ):=by
         rw [← qform_castMat,hcast_sum,qform_linear_combo]
         simp [qform_castMat]
       exact Rat.cast_injective hR
     rw [hqsum As v,hqsum Bs w]
     exact Finset.sum_congr rfl fun k _=>by rw [hkv k]
   · simp [M,N,hj,hkv]
 have hMN_spec : ∀ d:Fin r→ ℝ,
     (∀ x:Fin 3→ ℝ,0≤ ∑ j,d j*qform (castMat (M j)) x) ↔
     (∀ x:Fin 3→ ℝ,0≤ ∑ j,d j*qform (castMat (N j)) x):=by
   intro d
   let c:Fin r→ ℝ:=fun k=>d 0*(q₀ k:ℝ)+if k=k₀ then 0 else d (σ.symm k)
   have hrew : ∀(Xs Ys:Fin r→ Matrix (Fin 3) (Fin 3) ℚ),
       Ys 0 = ∑ k,q₀ k•Xs k→ (∀ j≠0,Ys j=Xs (σ j)) →
       ∀ x,∑ j,d j*qform (castMat (Ys j)) x = ∑ k,c k*qform (castMat (Xs k)) x:=by
     intro Xs Ys hY0 hYj x
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r)),hY0,hcast_sum,qform_linear_combo,
       Finset.mul_sum]
     have h1 : ∑ j ∈ Finset.univ.erase (0:Fin r),d j*qform (castMat (Ys j)) x =
         ∑ k:Fin r,(if k=k₀ then 0 else d (σ.symm k))*qform (castMat (Xs k)) x:=by
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
       simp only [↓reduceIte,zero_mul,zero_add]
       refine Finset.sum_bij (fun j _=>σ j)
         (fun j hj=>Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hj (σ.injective (by simpa [σ] using h)),
           Finset.mem_univ _⟩)
         (fun j₁ _ j₂ _ h=>σ.injective h)
         (fun k hk=>⟨σ.symm k,Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase hk (by
           have:=congrArg σ h;simpa [σ] using this),Finset.mem_univ _⟩,by simp⟩)
         (fun j hj=>by
           have hj0:j≠0:=Finset.ne_of_mem_erase hj
           have hne : σ j≠k₀:=fun h=>hj0 (σ.injective (by simpa [σ] using h))
           simp [hne,hYj j hj0])
     rw [h1,← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun k _=>by simp only [c];ring
   simp_rw [hrew As M (by simp [M,A₀q]) (fun j hj=>by simp [M,hj]),
     hrew Bs N (by simp [N,B₀q]) (fun j hj=>by simp [N,hj])]
   exact hspec c
 obtain ⟨T,Tinv,hTTinv,hTinvT,hTM0T,_⟩:=hcong (castMat (M 0)) hM0_pd
 let S:Fin r→ Matrix (Fin 3) (Fin 3) ℝ:=fun k=>Tᵀ * castMat (M k)*T
 have hS0:S 0=1:=hTM0T
 have hS_symm : ∀ k,(S k).IsSymm:=fun k=>by
   have hMs:(castMat (M k)).IsSymm:=by
     ext i j;simp only [Matrix.transpose_apply,castMat,Matrix.map_apply]
     have:=congrFun (congrFun (hMN_symm k).1.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
   simp [S,Matrix.IsSymm,Matrix.transpose_mul,Matrix.mul_assoc,hMs.eq]
 let idx1:Fin r:=⟨1,by omega⟩
 let idx2:Fin r:=⟨2,by omega⟩
 have h012_li : ∀ a b c:ℝ,
     a•(1:Matrix (Fin 3) (Fin 3) ℝ)+b•S idx1+c•S idx2=0 →
     a=0∧b=0∧c=0:=by
   intro a b c habc
   let d:Fin r→ ℝ:=fun k=>if k=0 then a else if k=idx1 then b else if k=idx2 then c else 0
   have hsum : ∑ k:Fin r,d k•S k=0:=by
     have h1 : ∑ k:Fin r,d k•S k=a•S 0+b•S idx1+c•S idx2:=by
       have hne01:(0:Fin r)≠idx1:=by intro h;have:=congrArg Fin.val h;simp [idx1] at this
       have hne02:(0:Fin r)≠idx2:=by intro h;have:=congrArg Fin.val h;simp [idx2] at this
       have hne12:idx1≠idx2:=by intro h;have:=congrArg Fin.val h;simp [idx1,idx2] at this
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r))]
       have hmem1:idx1 ∈ Finset.univ.erase (0:Fin r):=Finset.mem_erase.mpr ⟨hne01.symm,Finset.mem_univ _⟩
       rw [← Finset.add_sum_erase _ _ hmem1]
       have hmem2:idx2 ∈ (Finset.univ.erase (0:Fin r)).erase idx1 :=
         Finset.mem_erase.mpr ⟨hne12.symm,Finset.mem_erase.mpr ⟨hne02.symm,Finset.mem_univ _⟩⟩
       rw [← Finset.add_sum_erase _ _ hmem2]
       have hrest : ∑ k ∈ ((Finset.univ.erase (0:Fin r)).erase idx1).erase idx2,d k•S k=0 :=
         Finset.sum_eq_zero fun k hk=>by
           have hk2:k≠idx2:=Finset.ne_of_mem_erase hk
           have hk1:k≠idx1:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
           have hk0:k≠0:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
           simp [d,hk0,hk1,hk2]
       rw [hrest,add_zero]
       simp [d,hne01.symm,hne02.symm,hne12.symm,add_assoc]
     rw [h1,hS0];exact habc
   have hMsum : ∑ k:Fin r,d k•castMat (M k)=0:=by
     have hconj:Tᵀ * (∑ k:Fin r,d k•castMat (M k))*T=0:=by
       rw [Matrix.mul_sum,Matrix.sum_mul]
       convert hsum using 1
       refine Finset.sum_congr rfl fun k _=>by simp [S]
     have hTinvTt:Tinvᵀ * Tᵀ = 1:=by rw [← Matrix.transpose_mul,hTTinv,Matrix.transpose_one]
     calc ∑ k:Fin r,d k•castMat (M k)
         = (Tinvᵀ * Tᵀ)*(∑ k:Fin r,d k•castMat (M k))*(T*Tinv):=by
             rw [hTinvTt,hTTinv,Matrix.one_mul,Matrix.mul_one]
       _=Tinvᵀ * (Tᵀ * (∑ k:Fin r,d k•castMat (M k))*T)*Tinv:=by simp only [Matrix.mul_assoc]
       _=0:=by rw [hconj,Matrix.mul_zero,Matrix.zero_mul]
   have hd0:=hM_liR d hMsum
   have hne01:idx1≠0:=by intro h;have:=congrArg Fin.val h;simp [idx1] at this
   have hne02:idx2≠0:=by intro h;have:=congrArg Fin.val h;simp [idx2] at this
   have hne12:idx2≠idx1:=by intro h;have:=congrArg Fin.val h;simp [idx1,idx2] at this
   exact ⟨by simpa [d] using hd0 0,by simpa [d,hne01] using hd0 idx1,
     by simpa [d,hne02,hne12] using hd0 idx2⟩
 obtain ⟨a₀,b₀,c₀,hdisc0⟩:=hdim3 (S idx1) (S idx2) (hS_symm idx1) (hS_symm idx2) h012_li
 let discFn:ℝ × ℝ × ℝ→ ℝ:=fun p =>
   symmDisc3 (p.1•(1:Matrix (Fin 3) (Fin 3) ℝ)+p.2.1•S idx1+p.2.2•S idx2)
 have hcont_disc:Continuous discFn:=by
   let F:ℝ × ℝ × ℝ→ Matrix (Fin 3) (Fin 3) ℝ:=fun p =>
     p.1•(1:Matrix (Fin 3) (Fin 3) ℝ)+p.2.1•S idx1+p.2.2•S idx2
   have hent : ∀ i j:Fin 3,Continuous (fun p:ℝ × ℝ × ℝ=>F p i j):=fun i j=>by
     simp only [F,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
     exact ((continuous_fst.mul continuous_const).add
       ((continuous_fst.comp continuous_snd).mul continuous_const)).add
       ((continuous_snd.comp continuous_snd).mul continuous_const)
   have hp1:Continuous (fun p=>(F p).trace):=by
     simp only [Matrix.trace,Matrix.diag_apply]
     exact continuous_finsetSum _ fun i _=>hent i i
   have htr2:Continuous (fun p=>(F p*F p).trace):=by
     simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
     exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _ =>
       (hent i j).mul (hent j i)
   have hp2:Continuous (fun p=>((F p).trace^2 - (F p*F p).trace)/2) :=
     ((hp1.pow 2).sub htr2).div_const 2
   have hp3:Continuous (fun p=>(F p).det):=by
     simp only [Matrix.det_fin_three]
     exact (((((((hent 0 0).mul (hent 1 1)).mul (hent 2 2)).sub
       (((hent 0 0).mul (hent 1 2)).mul (hent 2 1))).sub
       (((hent 0 1).mul (hent 1 0)).mul (hent 2 2))).add
       (((hent 0 1).mul (hent 1 2)).mul (hent 2 0))).add
       (((hent 0 2).mul (hent 1 0)).mul (hent 2 1))).sub
       (((hent 0 2).mul (hent 1 1)).mul (hent 2 0))
   change Continuous (fun p=>symmDisc3 (F p))
   unfold symmDisc3
   exact (((((hp1.pow 2).mul (hp2.pow 2)).sub (continuous_const.mul (hp2.pow 3))).sub
     ((continuous_const.mul (hp1.pow 3)).mul hp3)).sub
     (continuous_const.mul (hp3.pow 2))).add
     (((continuous_const.mul hp1).mul hp2).mul hp3)
 have hopen:IsOpen {p:ℝ × ℝ × ℝ | discFn p≠0}:=isOpen_ne.preimage hcont_disc
 obtain ⟨ε,hε_pos,hball⟩:=Metric.isOpen_iff.mp hopen (a₀,b₀,c₀) hdisc0
 obtain ⟨aq,haq1,haq2⟩:=exists_rat_btwn (show a₀ - ε / 2< a₀ + ε / 2 by linarith)
 obtain ⟨bq,hbq1,hbq2⟩:=exists_rat_btwn (show b₀ - ε / 2< b₀ + ε / 2 by linarith)
 obtain ⟨cq,hcq1,hcq2⟩:=exists_rat_btwn (show c₀ - ε / 2< c₀ + ε / 2 by linarith)
 have hdisc_q:discFn ((aq:ℝ),(bq:ℝ),(cq:ℝ))≠0:=by
   have hmem:((aq:ℝ),(bq:ℝ),(cq:ℝ)) ∈ Metric.ball (a₀,b₀,c₀) ε:=by
     rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
     simp only [Real.dist_eq,max_lt_iff]
     exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
       abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
   exact hball hmem
 let v:Fin r→ ℚ:=fun k=>if k=0 then aq else if k=idx1 then bq else if k=idx2 then cq else 0
 have hv_disc:symmDisc3 (∑ k:Fin r,(v k:ℝ)•S k)≠0:=by
   have hsum : ∑ k:Fin r,(v k:ℝ)•S k =
       (aq:ℝ)•(1:Matrix (Fin 3) (Fin 3) ℝ)+(bq:ℝ)•S idx1+(cq:ℝ)•S idx2:=by
     have hne01:(0:Fin r)≠idx1:=by intro h;have:=congrArg Fin.val h;simp [idx1] at this
     have hne02:(0:Fin r)≠idx2:=by intro h;have:=congrArg Fin.val h;simp [idx2] at this
     have hne12:idx1≠idx2:=by intro h;have:=congrArg Fin.val h;simp [idx1,idx2] at this
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r))]
     have hmem1:idx1 ∈ Finset.univ.erase (0:Fin r):=Finset.mem_erase.mpr ⟨hne01.symm,Finset.mem_univ _⟩
     rw [← Finset.add_sum_erase _ _ hmem1]
     have hmem2:idx2 ∈ (Finset.univ.erase (0:Fin r)).erase idx1 :=
       Finset.mem_erase.mpr ⟨hne12.symm,Finset.mem_erase.mpr ⟨hne02.symm,Finset.mem_univ _⟩⟩
     rw [← Finset.add_sum_erase _ _ hmem2]
     have hrest : ∑ k ∈ ((Finset.univ.erase (0:Fin r)).erase idx1).erase idx2,(v k:ℝ)•S k=0 :=
       Finset.sum_eq_zero fun k hk=>by
         have hk2:k≠idx2:=Finset.ne_of_mem_erase hk
         have hk1:k≠idx1:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
         have hk0:k≠0:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
         simp [v,hk0,hk1,hk2]
     rw [hrest,add_zero,hS0]
     simp [v,hne01.symm,hne02.symm,hne12.symm,add_assoc]
   rwa [hsum]
 let entryP:Fin 3→ Fin 3→ Polynomial ℝ:=fun i j =>
   ∑ k:Fin r,(Polynomial.C (v k:ℝ)+if k=0 then 0 else Polynomial.X^(k:ℕ)) *
     Polynomial.C (S k i j)
 let p1P:Polynomial ℝ:=entryP 0 0+entryP 1 1+entryP 2 2
 let tr2P:Polynomial ℝ:=∑ i:Fin 3,∑ j:Fin 3,entryP i j*entryP j i
 let p2P:Polynomial ℝ:=(p1P^2 - tr2P)*Polynomial.C (1/2:ℝ)
 let p3P:Polynomial ℝ :=
   entryP 0 0*entryP 1 1*entryP 2 2 - entryP 0 0*entryP 1 2*entryP 2 1 -
   entryP 0 1*entryP 1 0*entryP 2 2+entryP 0 1*entryP 1 2*entryP 2 0 +
   entryP 0 2*entryP 1 0*entryP 2 1 - entryP 0 2*entryP 1 1*entryP 2 0
 let P:Polynomial ℝ :=
   p1P^2*p2P^2 - Polynomial.C 4*p2P^3 - Polynomial.C 4*p1P^3*p3P -
   Polynomial.C 27*p3P^2+Polynomial.C 18*p1P*p2P*p3P
 let Sc:ℝ→ Matrix (Fin 3) (Fin 3) ℝ:=fun t =>
   ∑ k:Fin r,((v k:ℝ)+if k=0 then 0 else t^(k:ℕ))•S k
 have hP_eval : ∀ t:ℝ,P.eval t=symmDisc3 (Sc t):=by
   intro t
   have hent : ∀ i j:Fin 3,(entryP i j).eval t=Sc t i j:=fun i j=>by
     simp only [entryP,Sc,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_add,
       Polynomial.eval_C,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
     refine Finset.sum_congr rfl fun k _=>?_
     split_ifs<;>simp [Polynomial.eval_pow,Polynomial.eval_X]
   have hp1:p1P.eval t=(Sc t).trace:=by
     simp [p1P,Matrix.trace,Fin.sum_univ_three,hent]
   have htr2:tr2P.eval t=((Sc t)*(Sc t)).trace:=by
     simp only [tr2P,Polynomial.eval_finsetSum,Polynomial.eval_mul,hent,
       Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
   have hp2:p2P.eval t=((Sc t).trace^2 - ((Sc t)*(Sc t)).trace)/2:=by
     simp only [p2P,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
       Polynomial.eval_C,hp1,htr2];ring
   have hp3:p3P.eval t=(Sc t).det:=by
     simp only [p3P,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,hent,
       Matrix.det_fin_three]
   simp only [P,symmDisc3,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
     Polynomial.eval_pow,Polynomial.eval_C,hp1,hp2,hp3]
 have hP_ne0:P≠0:=by
   intro h0
   have hev:=hP_eval 0
   rw [h0,Polynomial.eval_zero] at hev
   have hSc0:Sc 0 = ∑ k:Fin r,(v k:ℝ)•S k:=by
     refine Finset.sum_congr rfl fun k _=>?_
     by_cases hk:k=0
     · simp [hk]
     · have hval:(k:ℕ)≠0:=fun h=>hk (Fin.ext h)
       simp [hk,zero_pow hval]
   rw [hSc0] at hev
   exact hv_disc hev.symm
 let goodN:Set ℕ := {n:ℕ | P.eval (n:ℝ)≠0}
 have hgood_inf:goodN.Infinite:=by
   have hbad_fin:{n:ℕ | P.eval (n:ℝ)=0}.Finite:=by
     have hroots:{x:ℝ | P.IsRoot x}.Finite:=P.finite_setOfPred_isRoot hP_ne0
     exact hroots.preimage (Nat.cast_injective.injOn)
   exact Set.infinite_univ.sdiff hbad_fin |>.mono fun n hn=>hn.2
 let cQ:ℕ→ Fin r→ ℚ:=fun n k=>v k+if k=0 then 0 else (n:ℚ)^(k:ℕ)
 let Q2:ℕ→ Matrix (Fin 3) (Fin 3) ℚ:=fun n=>∑ k:Fin r,cQ n k•M k
 let R2:ℕ→ Matrix (Fin 3) (Fin 3) ℚ:=fun n=>∑ k:Fin r,cQ n k•N k
 let ℱ : Set (Matrix (Fin 3) (Fin 3) ℤ) :=
   {U | IsUnit U.det ∧ ∀ x:Fin 3→ ℝ,
     qform (castMat (N 0)) x=qform (castMat (M 0)) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)}
 have hℱ_fin : ℱ.Finite:=hfin (castMat (M 0)) (castMat (N 0)) hM0_pd
 have hU_ex : ∀ n ∈ goodN,∃ U ∈ ℱ,
     ∀ x:Fin 3→ ℝ,qform (castMat (R2 n)) x=qform (castMat (Q2 n)) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x):=by
   intro n hn
   have hQ2s:(Q2 n).IsSymm:=by
     ext i j;simp only [Q2,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply]
     refine Finset.sum_congr rfl fun k _=>?_
     have:=congrFun (congrFun (hMN_symm k).1.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
   have hR2s:(R2 n).IsSymm:=by
     ext i j;simp only [R2,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply]
     refine Finset.sum_congr rfl fun k _=>?_
     have:=congrFun (congrFun (hMN_symm k).2.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
   have hQ2Rs:(castMat (Q2 n)).IsSymm:=by
     ext i j;simp only [Matrix.transpose_apply,castMat,Matrix.map_apply]
     have:=congrFun (congrFun hQ2s.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
   have hR2Rs:(castMat (R2 n)).IsSymm:=by
     ext i j;simp only [Matrix.transpose_apply,castMat,Matrix.map_apply]
     have:=congrFun (congrFun hR2s.eq i) j;simp [Matrix.transpose_apply] at this;rw [this]
   have hS_eq:Tᵀ * castMat (Q2 n)*T=Sc (n:ℝ):=by
     simp only [Q2,hcast_sum,Matrix.mul_sum,Matrix.sum_mul,Sc]
     refine Finset.sum_congr rfl fun k _=>?_
     have hck:(cQ n k:ℝ)=(v k:ℝ)+if k=0 then 0 else (n:ℝ)^(k:ℕ):=by
       simp only [cQ];split_ifs<;>simp
     rw [hck,Matrix.mul_smul,Matrix.smul_mul]
   have hSc_symm:(Sc (n:ℝ)).IsSymm:=by
     rw [← hS_eq];simp [Matrix.IsSymm,Matrix.transpose_mul,Matrix.mul_assoc,hQ2Rs.eq]
   obtain ⟨Q,l,hQtQ,hQQt,hl01,hl12,hQdiag,hqSc⟩:=hdiag (Sc (n:ℝ)) hSc_symm
   have hdisc_ne:symmDisc3 (Sc (n:ℝ))≠0:=by rw [← hP_eval (n:ℝ)];exact hn
   rw [hdisc_eig (Sc (n:ℝ)) Q l hQtQ hQQt hQdiag] at hdisc_ne
   have hl01_lt:l 0< l 1:=lt_of_le_of_ne hl01 fun h=>hdisc_ne (by simp [h])
   have hl12_lt:l 1< l 2:=lt_of_le_of_ne hl12 fun h=>hdisc_ne (by simp [h])
   let Pmat:=Q*Tinv
   let PinvMat:=T*Qᵀ
   have hPPinv:Pmat*PinvMat=1:=by
     calc Q*Tinv*(T*Qᵀ)=Q*(Tinv*T)*Qᵀ:=by simp only [Matrix.mul_assoc]
       _=Q*Qᵀ:=by rw [hTinvT,Matrix.mul_one]
       _=1:=hQQt
   have hPinvP:PinvMat*Pmat=1:=mul_eq_one_comm.mp hPPinv
   let X:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ) :=
     { toFun:=Pmat.mulVec
       map_add':=Matrix.mulVec_add Pmat
       map_smul':=fun r x=>by simp [Matrix.mulVec_smul]
       invFun:=PinvMat.mulVec
       left_inv:=fun x=>by simp [Matrix.mulVec_mulVec,hPinvP]
       right_inv:=fun x=>by simp [Matrix.mulVec_mulVec,hPPinv] }
   have hA1X : ∀ x,qform (castMat (M 0)) x=(X x 0)^2+(X x 1)^2+(X x 2)^2:=by
     intro x
     have hx:x=T.mulVec (Tinv.mulVec x):=by simp [Matrix.mulVec_mulVec,hTTinv]
     have h1:qform (castMat (M 0)) x=dotProduct (Tinv.mulVec x) (Tinv.mulVec x):=by
       conv_lhs=>rw [hx]
       have:qform (castMat (M 0)) (T.mulVec (Tinv.mulVec x)) =
           qform (Tᵀ * castMat (M 0)*T) (Tinv.mulVec x):=by
         have hqmv : ∀(A' B':Matrix (Fin 3) (Fin 3) ℝ) (y:Fin 3→ ℝ),
             qform A' (B'.mulVec y)=qform (B'ᵀ * A'*B') y:=fun A' B' y=>by
           simp only [qform,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,
             Fin.sum_univ_three];ring
         exact hqmv _ _ _
       rw [this,hTM0T]
       simp [qform,dotProduct,Fin.sum_univ_three]
     have h2:dotProduct (Q.mulVec (Tinv.mulVec x)) (Q.mulVec (Tinv.mulVec x)) =
         dotProduct (Tinv.mulVec x) (Tinv.mulVec x):=by
       rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQtQ,Matrix.vecMul_one]
     have hX_eq:X x=Q.mulVec (Tinv.mulVec x):=by
       simp [X,Pmat,Matrix.mulVec_mulVec]
     rw [h1,← h2,← hX_eq]
     simp [dotProduct,Fin.sum_univ_three,sq]
   have hA2X : ∀ x,qform (castMat (Q2 n)) x =
       l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2:=by
     intro x
     have hx:x=T.mulVec (Tinv.mulVec x):=by simp [Matrix.mulVec_mulVec,hTTinv]
     have h1:qform (castMat (Q2 n)) x=qform (Sc (n:ℝ)) (Tinv.mulVec x):=by
       conv_lhs=>rw [hx]
       rw [← hS_eq]
       simp only [qform,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,
         Fin.sum_univ_three];ring
     rw [h1,hqSc (Tinv.mulVec x)]
     have hX_eq:X x=Q.mulVec (Tinv.mulVec x):=by
       simp [X,Pmat,Matrix.mulVec_mulVec]
     rw [← hX_eq,Fin.sum_univ_three]
   obtain ⟨Y,m,hm01,hm12,hB1Y,hB2Y⟩:=hsim (castMat (N 0)) (castMat (R2 n)) hN0_pd hR2Rs
   have hpair_spec : ∀ c₁ c₂:ℝ,
       (∀ x,0≤ c₁*qform (castMat (M 0)) x+c₂*qform (castMat (Q2 n)) x) ↔
       (∀ x,0≤ c₁*qform (castMat (N 0)) x+c₂*qform (castMat (R2 n)) x):=by
     intro c₁ c₂
     let d:Fin r→ ℝ:=fun k=>(if k=0 then c₁ else 0)+c₂*(cQ n k:ℝ)
     have hrew : ∀(Xs:Fin r→ Matrix (Fin 3) (Fin 3) ℚ) (x:Fin 3→ ℝ),
         c₁*qform (castMat (Xs 0)) x+c₂*qform (castMat (∑ k,cQ n k•Xs k)) x =
         ∑ k:Fin r,d k*qform (castMat (Xs k)) x:=by
       intro Xs x
       rw [hcast_sum,qform_linear_combo,Finset.mul_sum]
       simp only [d,add_mul,Finset.sum_add_distrib]
       congr 1
       · simp [ite_mul]
       · refine Finset.sum_congr rfl fun k _=>by ring
     simp_rw [Q2,R2,hrew M,hrew N]
     exact hMN_spec d
   obtain ⟨hm0,hm2⟩:=hspec_ext (castMat (M 0)) (castMat (Q2 n)) (castMat (N 0)) (castMat (R2 n))
     X Y l m hl01 hl12 hm01 hm12 hA1X hA2X hB1Y hB2Y hpair_spec
   have hpair_AB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
       qformQ (N 0) w=qformQ (M 0) v∧qformQ (R2 n) w=qformQ (Q2 n) v:=by
     intro v hv
     obtain ⟨w,hw,hkw⟩:=hMN_AB v hv
     refine ⟨w,hw,hkw 0,?_⟩
     have hR:((qformQ (R2 n) w:ℚ):ℝ)=((qformQ (Q2 n) v:ℚ):ℝ):=by
       rw [← qform_castMat,← qform_castMat]
       simp only [Q2,R2,hcast_sum,qform_linear_combo,qform_castMat]
       exact Finset.sum_congr rfl fun k _=>by rw [hkw k]
     exact Rat.cast_injective hR
   have hpair_BA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
       qformQ (M 0) v=qformQ (N 0) w∧qformQ (Q2 n) v=qformQ (R2 n) w:=by
     intro w hw
     obtain ⟨v,hv,hkv⟩:=hMN_BA w hw
     refine ⟨v,hv,hkv 0,?_⟩
     have hR:((qformQ (Q2 n) v:ℚ):ℝ)=((qformQ (R2 n) w:ℚ):ℝ):=by
       rw [← qform_castMat,← qform_castMat]
       simp only [Q2,R2,hcast_sum,qform_linear_combo,qform_castMat]
       exact Finset.sum_congr rfl fun k _=>by rw [hkv k]
     exact Rat.cast_injective hR
   obtain ⟨U,hUdet,hU1,hU2⟩:=hdistinct (M 0) (Q2 n) (N 0) (R2 n) hM0_pd hQ2s hN0_pd hR2s
     X Y l m hl01_lt hl12_lt hm01 hm12 hm0 hm2 hA1X hA2X hB1Y hB2Y hpair_AB hpair_BA
   exact ⟨U,⟨hUdet,hU1⟩,hU2⟩
 have hfib_inf : ∃ U ∈ ℱ,{n:ℕ | n ∈ goodN ∧
     ∀ x:Fin 3→ ℝ,qform (castMat (R2 n)) x=qform (castMat (Q2 n)) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)}.Infinite:=by
   by_contra hall;push Not at hall
   have hcov:goodN ⊆ ⋃ U ∈ ℱ,{n:ℕ | n ∈ goodN ∧
       ∀ x:Fin 3→ ℝ,qform (castMat (R2 n)) x=qform (castMat (Q2 n)) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)}:=by
     intro n hn
     obtain ⟨U,hU,hU2⟩:=hU_ex n hn
     exact Set.mem_biUnion hU ⟨hn,hU2⟩
   have hunion_fin:(⋃ U ∈ ℱ,{n:ℕ | n ∈ goodN ∧
       ∀ x:Fin 3→ ℝ,qform (castMat (R2 n)) x=qform (castMat (Q2 n)) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)}).Finite :=
     hℱ_fin.biUnion fun U hU=>hall U hU
   exact hgood_inf (hunion_fin.subset hcov)
 obtain ⟨U,⟨hUdet,hU0⟩,hS_inf⟩:=hfib_inf
 obtain ⟨Sfin,hSfin_sub,hSfin_card⟩:=hS_inf.exists_subset_card_eq r
 let e:Fin r ≃ Sfin:=(Fintype.equivOfCardEq (by simp [hSfin_card])).symm
 let ns:Fin r→ ℕ:=fun i=>(e i).val
 have hns_inj:Function.Injective ns:=fun i j h=>e.injective (Subtype.ext h)
 have hns_eq : ∀ i:Fin r,∀ x:Fin 3→ ℝ,
     qform (castMat (R2 (ns i))) x=qform (castMat (Q2 (ns i))) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x) :=
   fun i=>(hSfin_sub (e i).prop).2
 refine ⟨U,hUdet,fun x=>?_⟩
 let u:Fin 3→ ℝ:=(U.map (Int.cast:ℤ→ ℝ)).mulVec x
 let D:Fin r→ ℝ:=fun k=>qform (castMat (M k)) u - qform (castMat (N k)) x
 have hD0:D 0=0:=by simp [D,u,hU0 x]
 let E:Fin r→ ℝ:=fun k=>if k=0 then ∑ j:Fin r,(v j:ℝ)*D j else D k
 let Vmat:Matrix (Fin r) (Fin r) ℝ:=Matrix.vandermonde (fun i=>(ns i:ℝ))
 have hVE:Vmat.mulVec E=0:=by
   ext i
   simp only [Matrix.mulVec,dotProduct,Vmat,Matrix.vandermonde_apply,Pi.zero_apply]
   have hi:=hns_eq i x
   have hdiff:qform (castMat (Q2 (ns i))) u - qform (castMat (R2 (ns i))) x=0:=by
     dsimp [u];linarith
   simp only [Q2,R2,hcast_sum,qform_linear_combo] at hdiff
   rw [← Finset.sum_sub_distrib] at hdiff
   have hsplit : ∑ k:Fin r,((cQ (ns i) k:ℝ)*qform (castMat (M k)) u -
       (cQ (ns i) k:ℝ)*qform (castMat (N k)) x) =
       ∑ k:Fin r,((ns i:ℝ)^(k:ℕ))*E k:=by
     have h1 : ∀ k:Fin r,(cQ (ns i) k:ℝ)*qform (castMat (M k)) u -
         (cQ (ns i) k:ℝ)*qform (castMat (N k)) x =
         (v k:ℝ)*D k+(if k=0 then 0 else (ns i:ℝ)^(k:ℕ)*D k):=by
       intro k;simp only [cQ,D]
       split_ifs<;>push_cast<;>ring
     simp_rw [h1,Finset.sum_add_distrib]
     have hsecond : ∑ k:Fin r,(if k=0 then 0 else (ns i:ℝ)^(k:ℕ)*D k) =
         ∑ k ∈ Finset.univ.erase (0:Fin r),(ns i:ℝ)^(k:ℕ)*E k:=by
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r))]
       simp only [↓reduceIte,zero_add]
       exact Finset.sum_congr rfl fun k hk=>by simp [E,Finset.ne_of_mem_erase hk]
     rw [hsecond]
     conv_rhs=>rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin r))]
     simp only [E,↓reduceIte,Fin.val_zero,pow_zero,one_mul]
   rw [← hsplit];exact hdiff
 have hVdet_ne:Vmat.det≠0:=by
   rw [Matrix.det_vandermonde]
   refine Finset.prod_ne_zero_iff.mpr fun i _=>Finset.prod_ne_zero_iff.mpr fun j hj=>?_
   have hij:i≠j:=ne_of_lt (Finset.mem_Ioi.mp hj)
   exact sub_ne_zero.mpr (fun h=>hij (hns_inj (Nat.cast_injective h.symm)))
 have hE0:E=0:=by
   have hinv:Vmat⁻¹ * Vmat=1:=Matrix.nonsing_inv_mul Vmat (isUnit_iff_ne_zero.mpr hVdet_ne)
   calc E=(Vmat⁻¹ * Vmat).mulVec E:=by rw [hinv,Matrix.one_mulVec]
     _=Vmat⁻¹.mulVec (Vmat.mulVec E):=by rw [Matrix.mulVec_mulVec]
     _=0:=by rw [hVE,Matrix.mulVec_zero]
 have hDk0 : ∀ k:Fin r,D k=0:=by
   intro k;by_cases hk:k=0
   · subst hk;exact hD0
   · have:=congrFun hE0 k;simpa [E,hk] using this
 rw [hA_M,hB_N,qform_linear_combo,qform_linear_combo]
 refine Finset.sum_congr rfl fun k _=>?_
 have hk:=hDk0 k
 dsimp [D,u] at hk
 rw [sub_eq_zero.mp hk]
end IrrationalLattices.Bridge12

namespace IrrationalLattices.Bridge3
open scoped Matrix
def form3 (A:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ):ℝ :=
 ∑ i,∑ j,A i j*x i*x j
def form3Q (Q:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ):ℚ :=
 ∑ i,∑ j,Q i j*(v i:ℚ)*(v j:ℚ)
def castM (Q:Matrix (Fin 3) (Fin 3) ℚ):Matrix (Fin 3) (Fin 3) ℝ :=
 Q.map (Rat.cast:ℚ→ ℝ)
def IsPD3 (A:Matrix (Fin 3) (Fin 3) ℝ):Prop :=
 A.IsSymm ∧ ∀ x:Fin 3→ ℝ,x≠0→ 0< form3 A x
def EquivTo3 (f F:(Fin 3→ ℝ)→ ℝ):Prop :=
 ∃ U:Matrix (Fin 3) (Fin 3) ℤ,IsUnit U.det ∧ ∀ x,F x=f ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)
def hexF3 (c d:ℝ) (x:Fin 3→ ℝ):ℝ:=c*(x 0^2 - x 0*x 1+x 1^2)+d*x 2^2
def hexG3 (c d:ℝ) (x:Fin 3→ ℝ):ℝ:=c*(x 0^2+3*x 1^2)+d*x 2^2
def rhoF3 (c d:ℝ) (x:Fin 3→ ℝ):ℝ:=c*(x 0^2 - x 0*x 1+x 1^2)+d*(x 0+x 1+3*x 2)^2
def rhoG3 (c d:ℝ) (x:Fin 3→ ℝ):ℝ:=c*(x 0^2+3*x 1^2)+d*(x 0+3*x 2)^2
structure QForm2 where
 a:ℝ
 b:ℝ
 c:ℝ
def QForm2.eval (f:QForm2) (x y:ℝ):ℝ:=f.a*x^2+f.b*x*y+f.c*y^2
def QForm2.evalZ (f:QForm2) (x y:ℤ):ℝ:=f.eval (x:ℝ) (y:ℝ)
def QForm2.IsPosDef (f:QForm2):Prop:=0< f.a∧0< 4*f.a*f.c - f.b^2
def QForm2.Reduced (f:QForm2):Prop:=0< f.a∧0≤ f.b∧f.b≤ f.a∧f.a≤ f.c
def QForm2.values (f:QForm2):Set ℝ := {v | ∃ x y:ℤ,(x≠0∨y≠0)∧f.evalZ x y=v}
def QForm2.comp (f:QForm2) (p q r s:ℝ):QForm2 :=
 ⟨f.a*p^2+f.b*p*r+f.c*r^2,
  2*f.a*p*q+f.b*(p*s+q*r)+2*f.c*r*s,
  f.a*q^2+f.b*q*s+f.c*s^2⟩
lemma QForm2.comp_eval (f:QForm2) (p q r s x y:ℝ) :
   (f.comp p q r s).eval x y=f.eval (p*x+q*y) (r*x+s*y):=by
 simp only [QForm2.comp,QForm2.eval];ring
lemma QForm2.comp_disc (f:QForm2) (p q r s:ℝ) :
   4*(f.comp p q r s).a*(f.comp p q r s).c - (f.comp p q r s).b^2 =
     (p*s - q*r)^2*(4*f.a*f.c - f.b^2):=by
 simp only [QForm2.comp];ring
lemma QForm2.nonneg_of_pd {f:QForm2} (hf:f.IsPosDef) (x y:ℝ):0≤ f.eval x y:=by
 have h4:4*f.a*f.eval x y=(2*f.a*x+f.b*y)^2+(4*f.a*f.c - f.b^2)*y^2:=by
   simp only [QForm2.eval];ring
 have hnn:0≤ 4*f.a*f.eval x y:=by
   rw [h4];nlinarith [sq_nonneg (2*f.a*x+f.b*y),sq_nonneg y,hf.2]
 nlinarith [hf.1]
lemma int_mat_cast_mul (U V:Matrix (Fin 3) (Fin 3) ℤ) :
   ((U*V).map (Int.cast:ℤ→ ℝ))=(U.map (Int.cast:ℤ→ ℝ))*(V.map (Int.cast:ℤ→ ℝ)):=by
 ext i j;simp [Matrix.mul_apply]
lemma int_mat_inv_of_unit {U:Matrix (Fin 3) (Fin 3) ℤ} (hU:IsUnit U.det) :
   ∃ V:Matrix (Fin 3) (Fin 3) ℤ,IsUnit V.det∧U*V=1∧V*U=1:=by
 rcases Int.isUnit_iff.mp hU with h1 | hm1
 · refine ⟨Matrix.adjugate U,?_,?_,?_⟩
   · have hmul:U*Matrix.adjugate U=1:=by rw [Matrix.mul_adjugate,h1,one_smul]
     have hdet:U.det*(Matrix.adjugate U).det=1:=by
       rw [← Matrix.det_mul,hmul,Matrix.det_one]
     exact isUnit_iff_exists_inv.mpr ⟨U.det,by linarith⟩
   · rw [Matrix.mul_adjugate,h1,one_smul]
   · rw [Matrix.adjugate_mul,h1,one_smul]
 · refine ⟨-Matrix.adjugate U,?_,?_,?_⟩
   · have hmul:U*(-Matrix.adjugate U)=1:=by
       rw [Matrix.mul_neg,Matrix.mul_adjugate,hm1,neg_smul,one_smul,neg_neg]
     have hdet:U.det*(-Matrix.adjugate U).det=1:=by
       rw [← Matrix.det_mul,hmul,Matrix.det_one]
     exact isUnit_iff_exists_inv.mpr ⟨U.det,by linarith⟩
   · rw [Matrix.mul_neg,Matrix.mul_adjugate,hm1,neg_smul,one_smul,neg_neg]
   · rw [Matrix.neg_mul,Matrix.adjugate_mul,hm1,neg_smul,one_smul,neg_neg]
lemma equivTo3_symm {f g:(Fin 3→ ℝ)→ ℝ} (h:EquivTo3 f g):EquivTo3 g f:=by
 obtain ⟨U,hU,hfg⟩:=h
 obtain ⟨V,hV,hUV,_⟩:=int_mat_inv_of_unit hU
 refine ⟨V,hV,fun x=>?_⟩
 rw [hfg ((V.map (Int.cast:ℤ→ ℝ)).mulVec x),Matrix.mulVec_mulVec,← int_mat_cast_mul,hUV]
 have h1:(1:Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast:ℤ→ ℝ)=1:=by
   ext i j;by_cases h:i=j<;>simp [Matrix.one_apply,h]
 rw [h1,Matrix.one_mulVec]
lemma equivTo3_trans {f g h:(Fin 3→ ℝ)→ ℝ} (h1:EquivTo3 f g) (h2:EquivTo3 g h) :
   EquivTo3 f h:=by
 obtain ⟨U,hU,hfg⟩:=h1
 obtain ⟨V,hV,hgh⟩:=h2
 refine ⟨U*V,?_,fun x=>?_⟩
 · rw [Matrix.det_mul];exact hU.mul hV
 · rw [hgh x,hfg,Matrix.mulVec_mulVec,← int_mat_cast_mul]
lemma exists_sl3z_row (L:Fin 3→ ℤ)
   (hprim:Nat.gcd (L 0).natAbs (Nat.gcd (L 1).natAbs (L 2).natAbs)=1) :
   ∃ U:Matrix (Fin 3) (Fin 3) ℤ,U.det=1 ∧
     ∀ x:Fin 3→ ℝ,∑ j:Fin 3,(L j:ℝ)*((U.map (Int.cast:ℤ→ ℝ)).mulVec x j)=x 2:=by
 have hW_ex : ∃ W:Matrix (Fin 3) (Fin 3) ℤ,W.det=1 ∧ ∀ j:Fin 3,W 2 j=L j:=by
   let g₁₂:ℕ:=Nat.gcd (L 1).natAbs (L 2).natAbs
   by_cases hg0:g₁₂=0
   · have hL1:L 1=0:=Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0)
     have hL2:L 2=0:=Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)
     have hL0_abs:(L 0).natAbs=1:=by simpa [g₁₂,hg0] using hprim
     have hL0_sq:L 0*L 0=1:=by
       have:(L 0)^2=1:=by
         rw [← Int.natAbs_sq,hL0_abs];norm_num
       linarith
     let W:Matrix (Fin 3) (Fin 3) ℤ:=![![0,1,0],![0,0,L 0],![L 0,0,0]]
     refine ⟨W,?_,fun j=>?_⟩
     · rw [Matrix.det_fin_three];simp [W];linarith
     · fin_cases j<;>simp [W,hL1,hL2]
   · have hg_pos:0< g₁₂:=Nat.pos_of_ne_zero hg0
     have hg_int:Int.gcd (L 1) (L 2)=g₁₂:=rfl
     obtain ⟨b₁,hb₁⟩:=Int.gcd_dvd_left (L 1) (L 2)
     obtain ⟨c₁,hc₁⟩:=Int.gcd_dvd_right (L 1) (L 2)
     rw [hg_int] at hb₁ hc₁
     have hg_b1c1:Int.gcd b₁ c₁=1:=by
       have hmul:g₁₂ * Int.gcd b₁ c₁=g₁₂:=by
         calc g₁₂ * Int.gcd b₁ c₁=Int.gcd ((g₁₂:ℤ)*b₁) ((g₁₂:ℤ)*c₁):=by
               rw [Int.gcd_mul_left,Int.natAbs_natCast]
           _=Int.gcd (L 1) (L 2):=by rw [← hb₁,← hc₁]
           _=g₁₂:=hg_int
       exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
     have hbez1:b₁ * Int.gcdA b₁ c₁+c₁ * Int.gcdB b₁ c₁=1:=by
       have:=Int.gcd_eq_gcd_ab b₁ c₁;rw [hg_b1c1] at this;simpa using this.symm
     let r₁:ℤ:=-Int.gcdB b₁ c₁
     let s₁:ℤ:=Int.gcdA b₁ c₁
     have hdet1:b₁*s₁ - c₁*r₁=1:=by dsimp [r₁,s₁];linarith
     have hg0_int:Int.gcd (L 0) (g₁₂:ℤ)=1:=by
       simpa [Int.gcd,Int.natAbs_natCast,g₁₂] using hprim
     have hbez2:L 0 * Int.gcdA (L 0) (g₁₂:ℤ)+(g₁₂:ℤ) * Int.gcdB (L 0) (g₁₂:ℤ)=1:=by
       have:=Int.gcd_eq_gcd_ab (L 0) (g₁₂:ℤ);rw [hg0_int] at this;simpa using this.symm
     let p:ℤ:=Int.gcdA (L 0) (g₁₂:ℤ)
     let q:ℤ:=Int.gcdB (L 0) (g₁₂:ℤ)
     have hpq:L 0*p+(g₁₂:ℤ)*q=1:=hbez2
     let W:Matrix (Fin 3) (Fin 3) ℤ:=![![-q,p*b₁,p*c₁],![0,r₁,s₁],![L 0,L 1,L 2]]
     refine ⟨W,?_,fun j=>?_⟩
     · rw [Matrix.det_fin_three];simp [W,hb₁,hc₁]
       linear_combination (L 0*p+(g₁₂:ℤ)*q)*hdet1+hpq
     · fin_cases j<;>simp [W]
 obtain ⟨W,hWdet,hWrow⟩:=hW_ex
 let U:Matrix (Fin 3) (Fin 3) ℤ:=Matrix.adjugate W
 have hWU:W*U=1:=by rw [Matrix.mul_adjugate,hWdet,one_smul]
 have hUdet:U.det=1:=by
   have:=congrArg Matrix.det hWU;rw [Matrix.det_mul,hWdet,one_mul,Matrix.det_one] at this;exact this
 refine ⟨U,hUdet,fun x=>?_⟩
 have hmul:((W.map (Int.cast:ℤ→ ℝ))*(U.map (Int.cast:ℤ→ ℝ))).mulVec x 2=x 2:=by
   rw [← int_mat_cast_mul,hWU]
   have h1:(1:Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast:ℤ→ ℝ)=1:=by
     ext i j;by_cases h:i=j<;>simp [Matrix.one_apply,h]
   rw [h1,Matrix.one_mulVec]
 rw [← Matrix.mulVec_mulVec] at hmul
 rw [← hmul]
 simp only [Matrix.mulVec,dotProduct,Matrix.map_apply]
 exact Finset.sum_congr rfl fun j _=>by rw [hWrow j]
lemma primitive_of_rat_vec (r:Fin 3→ ℚ) (hr : ∃ i,r i≠0) {d:ℚ} (hd:0< d) :
   ∃(L:Fin 3→ ℤ) (α : ℚ),
     Nat.gcd (L 0).natAbs (Nat.gcd (L 1).natAbs (L 2).natAbs)=1∧0< α ∧
     ∀ x:Fin 3→ ℝ,(d:ℝ)*(∑ j:Fin 3,(r j:ℝ)*x j)^2 =
       (α : ℝ)*(∑ j:Fin 3,(L j:ℝ)*x j)^2:=by
 let D:ℕ:=(r 0).den*(r 1).den*(r 2).den
 have hD_pos:0< D:=Nat.mul_pos (Nat.mul_pos (r 0).den_pos (r 1).den_pos) (r 2).den_pos
 let L0:Fin 3→ ℤ:=fun j =>
   match j with
   | 0=>(r 0).num*((r 1).den:ℤ)*((r 2).den:ℤ)
   | 1=>(r 1).num*((r 0).den:ℤ)*((r 2).den:ℤ)
   | 2=>(r 2).num*((r 0).den:ℤ)*((r 1).den:ℤ)
 have hL0_eq : ∀ j:Fin 3,(L0 j:ℝ)=(D:ℝ)*(r j:ℝ):=fun j=>by
   have hrat : ∀ q:ℚ,(q.num:ℝ)=(q:ℝ)*(q.den:ℝ):=fun q=>by
     have hne:(q.den:ℝ)≠0:=Nat.cast_ne_zero.mpr q.den_pos.ne'
     rw [Rat.cast_def];field_simp [hne]
   fin_cases j<;>(dsimp [L0,D];push_cast;simp only [hrat];ring)
 let g:ℕ:=Nat.gcd (L0 0).natAbs (Nat.gcd (L0 1).natAbs (L0 2).natAbs)
 have hg_pos:0< g:=by
   obtain ⟨i,hi⟩:=hr
   have hLi:L0 i≠0:=by
     intro h0
     have hR:(D:ℝ)*(r i:ℝ)=0:=by rw [← hL0_eq i,h0,Int.cast_zero]
     have hDne:(D:ℝ)≠0:=Nat.cast_ne_zero.mpr hD_pos.ne'
     exact hi (Rat.cast_eq_zero.mp ((mul_eq_zero.mp hR).resolve_left hDne))
   have hne0:g≠0:=by
     intro hg0
     have h0:=Nat.eq_zero_of_gcd_eq_zero_left hg0
     have h12:=Nat.eq_zero_of_gcd_eq_zero_right hg0
     have h1:=Nat.eq_zero_of_gcd_eq_zero_left h12
     have h2:=Nat.eq_zero_of_gcd_eq_zero_right h12
     fin_cases i<;>exact hLi (Int.natAbs_eq_zero.mp (by assumption))
   exact Nat.pos_of_ne_zero hne0
 have hdvd_L0 : ∀ j:Fin 3,(g:ℤ)∣ L0 j:=by
   intro j
   have hdN:g∣ (L0 j).natAbs:=by
     fin_cases j
     · exact Nat.gcd_dvd_left _ _
     · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
     · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
   exact Int.natCast_dvd.mpr hdN
 let L:Fin 3→ ℤ:=fun j=>L0 j/(g:ℤ)
 have hL_mul : ∀ j:Fin 3,(g:ℤ)*L j=L0 j:=fun j=>Int.mul_ediv_cancel' (hdvd_L0 j)
 have hprim:Nat.gcd (L 0).natAbs (Nat.gcd (L 1).natAbs (L 2).natAbs)=1:=by
   have hmul:g*Nat.gcd (L 0).natAbs (Nat.gcd (L 1).natAbs (L 2).natAbs)=g:=by
     rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left]
     have habs : ∀ j:Fin 3,g*(L j).natAbs=(L0 j).natAbs:=fun j=>by
       rw [← hL_mul j,Int.natAbs_mul,Int.natAbs_natCast]
     rw [habs 0,habs 1,habs 2]
   exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
 let α : ℚ:=d*((g:ℚ)/(D:ℚ))^2
 have hα_pos:0< α:=by
   have hD_posQ:(0:ℚ)< (D:ℚ):=Nat.cast_pos.mpr hD_pos
   have hg_posQ:(0:ℚ)< (g:ℚ):=Nat.cast_pos.mpr hg_pos
   dsimp [α];positivity
 refine ⟨L,α,hprim,hα_pos,fun x=>?_⟩
 have hDne:(D:ℝ)≠0:=Nat.cast_ne_zero.mpr hD_pos.ne'
 have hsum : ∑ j:Fin 3,(r j:ℝ)*x j=((g:ℝ)/(D:ℝ)) * ∑ j:Fin 3,(L j:ℝ)*x j:=by
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   have h1:(g:ℝ)*(L j:ℝ)=(D:ℝ)*(r j:ℝ):=by
     rw [← hL0_eq j,← hL_mul j];push_cast;ring
   field_simp [hDne];linear_combination -x j*h1
 rw [hsum];simp only [α];push_cast;ring
lemma complete_square_3d (M:Matrix (Fin 3) (Fin 3) ℚ) (hM:IsPD3 (castM M)) :
   ∃(Q:QForm2) (p₁ p₂ γ : ℚ),Q.IsPosDef∧0< γ ∧
     (∀ x y:ℝ,Q.eval x y=form3 (castM M) ![x,y,0]) ∧
     (∀ x:Fin 3→ ℝ,form3 (castM M) x =
       Q.eval (x 0+(p₁:ℝ)*x 2) (x 1+(p₂:ℝ)*x 2)+(γ : ℝ)*(x 2)^2):=by
 have hsymQ : ∀ i j,M j i=M i j:=fun i j=>by
   have h:=congrFun (congrFun hM.1.eq i) j
   simp only [Matrix.transpose_apply,castM,Matrix.map_apply] at h
   exact Rat.cast_injective h
 have hM00:0< M 0 0:=by
   have hR:=hM.2 ![1,0,0] (by intro h;have:=congrFun h 0;norm_num at this)
   have hev:form3 (castM M) ![1,0,0]=(M 0 0:ℝ):=by
     simp [form3,castM,Fin.sum_univ_three]
   rw [hev] at hR;exact Rat.cast_pos.mp hR
 let Δ : ℚ:=M 0 0*M 1 1 - M 0 1^2
 have hΔ_pos:0< Δ:=by
   have hne : ![-(M 0 1:ℝ),(M 0 0:ℝ),0]≠0:=by
     intro h;have:=congrFun h 1
     have h00R:(0:ℝ)< (M 0 0:ℝ):=Rat.cast_pos.mpr hM00
     simp at this;linarith
   have hpos:=hM.2 _ hne
   have hev:form3 (castM M) ![-(M 0 1:ℝ),(M 0 0:ℝ),0]=(M 0 0:ℝ)*(Δ : ℝ):=by
     simp [form3,castM,Fin.sum_univ_three]
     rw [hsymQ 0 1];dsimp [Δ];push_cast;ring
   rw [hev] at hpos
   have h00R:(0:ℝ)< (M 0 0:ℝ):=Rat.cast_pos.mpr hM00
   have hΔR:(0:ℝ)< (Δ : ℝ):=by nlinarith
   exact Rat.cast_pos.mp hΔR
 let p₁:ℚ:=(M 1 1*M 0 2 - M 0 1*M 1 2) / Δ
 let p₂:ℚ:=(M 0 0*M 1 2 - M 0 1*M 0 2) / Δ
 let Q:QForm2:=⟨(M 0 0:ℝ),2*(M 0 1:ℝ),(M 1 1:ℝ)⟩
 let γ : ℚ:=M 2 2 - (M 0 0*p₁^2+2*M 0 1*p₁*p₂+M 1 1*p₂^2)
 have hQ_pd:Q.IsPosDef:=by
   constructor
   · exact Rat.cast_pos.mpr hM00
   · have hΔR:(0:ℝ)< (Δ : ℝ):=Rat.cast_pos.mpr hΔ_pos
     dsimp [Q,Δ] at hΔR ⊢;push_cast at hΔR;linarith
 have hQ_eq : ∀ x y:ℝ,Q.eval x y=form3 (castM M) ![x,y,0]:=fun x y=>by
   simp [Q,QForm2.eval,form3,castM,Fin.sum_univ_three]
   rw [← hsymQ 0 1];ring
 have hsq : ∀ x:Fin 3→ ℝ,form3 (castM M) x =
     Q.eval (x 0+(p₁:ℝ)*x 2) (x 1+(p₂:ℝ)*x 2)+(γ : ℝ)*(x 2)^2:=by
   intro x
   have hΔneQ : Δ ≠ 0:=hΔ_pos.ne'
   have hp1_eqQ:M 0 0*p₁+M 0 1*p₂=M 0 2:=by
     dsimp [p₁,p₂];field_simp [hΔneQ];dsimp [Δ];ring
   have hp2_eqQ:M 0 1*p₁+M 1 1*p₂=M 1 2:=by
     dsimp [p₁,p₂];field_simp [hΔneQ];dsimp [Δ];ring
   have hp1_eq:(M 0 0:ℝ)*(p₁:ℝ)+(M 0 1:ℝ)*(p₂:ℝ)=(M 0 2:ℝ):=by exact_mod_cast hp1_eqQ
   have hp2_eq:(M 0 1:ℝ)*(p₁:ℝ)+(M 1 1:ℝ)*(p₂:ℝ)=(M 1 2:ℝ):=by exact_mod_cast hp2_eqQ
   simp only [form3,castM,Matrix.map_apply,Fin.sum_univ_three,Q,QForm2.eval,γ]
   rw [hsymQ 0 1,hsymQ 0 2,hsymQ 1 2]
   push_cast
   linear_combination -2*x 0*x 2*hp1_eq - 2*x 1*x 2*hp2_eq
 have hγ_pos:0< γ:=by
   have hne : ![-(p₁:ℝ),-(p₂:ℝ),1]≠0:=by
     intro h;have:=congrFun h 2;simp at this
   have hpos:=hM.2 _ hne
   rw [hsq] at hpos
   simp [QForm2.eval] at hpos
   exact Rat.cast_pos.mp hpos
 exact ⟨Q,p₁,p₂,γ,hQ_pd,hγ_pos,hQ_eq,hsq⟩
structure ShiftDeps:Prop where
 hsuper : ∀(p₁ p₂:ℚ),
   ∃(m:ℕ) (e₁₁ e₁₂ e₂₁ e₂₂:ℝ) (c:ℤ),
     0< m∧e₁₁*e₂₂ - e₁₂*e₂₁=1/(m:ℝ) ∧
     (∀ k:ℤ,(∃ x y:ℤ,(x:ℝ)+(k:ℝ)*(p₁:ℝ)=0∧(y:ℝ)+(k:ℝ)*(p₂:ℝ)=0)↔(m:ℤ)∣ k) ∧
     (∀ x y:ℤ,∃ u v:ℤ,
       e₁₁*(x:ℝ)+e₁₂*(y:ℝ)=(u:ℝ)+((c*x:ℤ):ℝ)*(p₁:ℝ) ∧
       e₂₁*(x:ℝ)+e₂₂*(y:ℝ)=(v:ℝ)+((c*x:ℤ):ℝ)*(p₂:ℝ)) ∧
     (∀ k u v:ℤ,∃ x y:ℤ,(m:ℤ)∣ (c*x - k) ∧
       e₁₁*(x:ℝ)+e₁₂*(y:ℝ)=(u:ℝ)+(k:ℝ)*(p₁:ℝ) ∧
       e₂₁*(x:ℝ)+e₂₂*(y:ℝ)=(v:ℝ)+(k:ℝ)*(p₂:ℝ))
 hgauss : ∀ g:QForm2,g.IsPosDef →
   ∃(r s t w:ℤ),(r*w - s*t=1∨r*w - s*t = -1)∧(g.comp r s t w).Reduced
 hwatson : ∀ g₁ g₂:QForm2,g₁.Reduced→ g₂.Reduced→ g₁.values=g₂.values →
   g₁=g₂∨(g₁ = ⟨g₁.a,g₁.a,g₁.a⟩ ∧ g₂ = ⟨g₁.a,0,3*g₁.a⟩) ∨
     (g₂ = ⟨g₁.a,g₁.a,g₁.a⟩ ∧ g₁ = ⟨g₁.a,0,3*g₁.a⟩)
 hshifts : ∀(m:ℕ) (g:QForm2),g.Reduced→ ∀(r₁ s₁ r₂ s₂:ZMod m),
   (∀ k:ZMod m,
     {val:ℝ | ∃ u v:ℤ,u•r₁+v•s₁=k∧g.evalZ u v=val} =
     {val:ℝ | ∃ u v:ℤ,u•r₂+v•s₂=k∧g.evalZ u v=val}) →
   ∃(a b c d:ℤ),(a*d - b*c=1∨a*d - b*c = -1) ∧
     (∀ x y:ℝ,g.eval ((a:ℝ)*x+(b:ℝ)*y) ((c:ℝ)*x+(d:ℝ)*y)=g.eval x y) ∧
     a•r₁+c•s₁=r₂∧b•r₁+d•s₁=s₂
structure R2Deps:Prop extends ShiftDeps where
 hsim : ∀(A₁ A₂:Matrix (Fin 3) (Fin 3) ℝ),IsPD3 A₁→ A₂.IsSymm →
   ∃(X:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l:Fin 3→ ℝ),
     l 0≤ l 1∧l 1≤ l 2 ∧
     (∀ x:Fin 3→ ℝ,form3 A₁ x=(X x 0)^2+(X x 1)^2+(X x 2)^2) ∧
     (∀ x:Fin 3→ ℝ,form3 A₂ x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2)
 hspecex : ∀(A₁ A₂ B₁ B₂:Matrix (Fin 3) (Fin 3) ℝ)
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ),
   l 0≤ l 1→ l 1≤ l 2→ m 0≤ m 1→ m 1≤ m 2 →
   (∀ x,form3 A₁ x=(X x 0)^2+(X x 1)^2+(X x 2)^2) →
   (∀ x,form3 A₂ x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2) →
   (∀ x,form3 B₁ x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2) →
   (∀ x,form3 B₂ x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2) →
   (∀ c₁ c₂:ℝ,(∀ x,0≤ c₁*form3 A₁ x+c₂*form3 A₂ x) ↔
     (∀ x,0≤ c₁*form3 B₁ x+c₂*form3 B₂ x)) →
   m 0=l 0∧m 2=l 2
 hdistinct : ∀(Q₁ Q₂ R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ),
   IsPD3 (castM Q₁)→ Q₂.IsSymm→ IsPD3 (castM R₁)→ R₂.IsSymm →
   ∀(X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ),
   l 0< l 1→ l 1< l 2→ m 0≤ m 1→ m 1≤ m 2→ m 0=l 0→ m 2=l 2 →
   (∀ x,form3 (castM Q₁) x=(X x 0)^2+(X x 1)^2+(X x 2)^2) →
   (∀ x,form3 (castM Q₂) x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2) →
   (∀ x,form3 (castM R₁) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2) →
   (∀ x,form3 (castM R₂) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2) →
   (∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0∧form3Q R₁ w=form3Q Q₁ v∧form3Q R₂ w=form3Q Q₂ v) →
   (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0∧form3Q Q₁ v=form3Q R₁ w∧form3Q Q₂ v=form3Q R₂ w) →
   ∃ U:Matrix (Fin 3) (Fin 3) ℤ,IsUnit U.det ∧
     (∀ x:Fin 3→ ℝ,form3 (castM R₁) x=form3 (castM Q₁) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)) ∧
     (∀ x:Fin 3→ ℝ,form3 (castM R₂) x=form3 (castM Q₂) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x))
 hrep_gen : ∀(R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ),IsPD3 (castM R₁)→ R₂.IsSymm →
   ∀(Z:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (ev:Fin 3→ ℝ),
   ev 0=ev 1→ ev 1< ev 2 →
   (∀ x,form3 (castM R₁) x=(Z x 0)^2+(Z x 1)^2+(Z x 2)^2) →
   (∀ x,form3 (castM R₂) x=ev 0*(Z x 0)^2+ev 1*(Z x 1)^2+ev 2*(Z x 2)^2) →
   ∃ r_q s_q:ℚ,ev 0=(r_q:ℝ)∧ev 2=(s_q:ℝ)
 hmid_strict : ∀(Q₁ Q₂ R₁ R₂:Matrix (Fin 3) (Fin 3) ℚ),
   IsPD3 (castM Q₁)→ Q₂.IsSymm→ IsPD3 (castM R₁)→ R₂.IsSymm →
   ∀(X' Y':(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l' m':Fin 3→ ℝ),
   l' 0< l' 1→ l' 1< l' 2→ m' 0≤ m' 1→ m' 1≤ m' 2→ m' 0=l' 0→ m' 2=l' 2 →
   (∀ x,form3 (castM Q₁) x=(X' x 0)^2+(X' x 1)^2+(X' x 2)^2) →
   (∀ x,form3 (castM Q₂) x=l' 0*(X' x 0)^2+l' 1*(X' x 1)^2+l' 2*(X' x 2)^2) →
   (∀ x,form3 (castM R₁) x=(Y' x 0)^2+(Y' x 1)^2+(Y' x 2)^2) →
   (∀ x,form3 (castM R₂) x=m' 0*(Y' x 0)^2+m' 1*(Y' x 1)^2+m' 2*(Y' x 2)^2) →
   (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     form3Q Q₁ v=form3Q R₁ w∧form3Q Q₂ v=form3Q R₂ w) →
   m' 0< m' 1∧m' 1< m' 2
 hrank1 : ∀(H:Matrix (Fin 3) (Fin 3) ℚ),H.IsSymm →
   ∀(Z:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) {c:ℝ},0< c →
   (∀ x:Fin 3→ ℝ,form3 (castM H) x=c*(Z x 2)^2) →
   ∃ i₀:Fin 3,0< H i₀ i₀ ∧
     (∀ x:Fin 3→ ℝ,form3 (castM H) x =
       (1/(H i₀ i₀:ℝ))*(∑ j:Fin 3,(H i₀ j:ℝ)*x j)^2) ∧
     (∀ x:Fin 3→ ℝ,Z x 2=0 ↔ ∑ j:Fin 3,(H i₀ j:ℝ)*x j=0)
 htwo_ker : ∀(r:Fin 3→ ℚ) {i₀:Fin 3},r i₀≠0 →
   ∃ u v:Fin 3→ ℤ,
     (∑ j:Fin 3,(r j:ℝ)*(u j:ℝ)=0) ∧
     (∑ j:Fin 3,(r j:ℝ)*(v j:ℝ)=0) ∧
     (∀ a b:ℤ,a•u+b•v=0→ a=0∧b=0)
 hnot_sq : ∀(Q₁:Matrix (Fin 3) (Fin 3) ℚ),IsPD3 (castM Q₁) →
   ∀(u v:Fin 3→ ℤ),(∀ a b:ℤ,a•u+b•v=0→ a=0∧b=0) →
   (∀ a b:ℤ,(a≠0∨b≠0)→ ∃ t:ℚ,form3Q Q₁ (a•u+b•v)=t^2*form3Q Q₁ u)→ False
 hhex_rigid : ∀ {a:ℝ},0< a→ ∀(p₁₁ p₁₂ p₂₁ p₂₂:ℚ),
   (∀ k:ℤ,
     {val:ℝ | ∃ x y:ℤ,(⟨a,a,a⟩ : QForm2).eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ))
       ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))=val} =
     {val:ℝ | ∃ x y:ℤ,(⟨a,0,3*a⟩ : QForm2).eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ))
       ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))=val}) →
   (∃ z₁₁ z₁₂ z₂₁ z₂₂:ℤ,(p₁₁:ℝ)=z₁₁∧(p₁₂:ℝ)=z₁₂∧(p₂₁:ℝ)=z₂₁∧(p₂₂:ℝ)=z₂₂) ∨
   (∃(s₁ s₂:ℤ) (k₁₁ k₁₂ k₂₁ k₂₂:ℤ),(s₁=1∨s₁ = -1)∧(s₂=1∨s₂ = -1) ∧
     (p₁₁:ℝ)=(k₁₁:ℝ)+(s₁:ℝ)*(-1/3:ℝ) ∧
     (p₁₂:ℝ)=(k₁₂:ℝ)+(s₁:ℝ)*(-1/3:ℝ) ∧
     (p₂₁:ℝ)=(k₂₁:ℝ) ∧
     (p₂₂:ℝ)=(k₂₂:ℝ)+(s₂:ℝ)*(-1/3:ℝ))
set_option maxHeartbeats 800000 in
theorem same_form_shift_equiv (f:QForm2) (hf:f.Reduced) (p₁₁ p₁₂ p₂₁ p₂₂:ℚ)
   (hk : ∀ k:ℤ,
     {val:ℝ | ∃ x y:ℤ,f.eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))=val} =
     {val:ℝ | ∃ x y:ℤ,f.eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))=val})
   (D:ShiftDeps) :
   ∃ U:Matrix (Fin 3) (Fin 3) ℤ,IsUnit U.det ∧
     (∀ x:Fin 3→ ℝ,((U.map (Int.cast:ℤ→ ℝ)).mulVec x) 2=x 2) ∧
     (∀ x:Fin 3→ ℝ,
       f.eval (((U.map (Int.cast:ℤ→ ℝ)).mulVec x) 0+(p₁₁:ℝ)*x 2)
              (((U.map (Int.cast:ℤ→ ℝ)).mulVec x) 1+(p₁₂:ℝ)*x 2) =
       f.eval (x 0+(p₂₁:ℝ)*x 2) (x 1+(p₂₂:ℝ)*x 2)):=by
 have ⟨hsuper,hgauss,hwatson,hshifts⟩:=D
 have hf_pd:f.IsPosDef:=by
   have ⟨ha,hb0,hba,hac⟩:=hf;exact ⟨ha,by nlinarith⟩
 have hzero_iff : ∀(p₁ p₂:ℚ) (k:ℤ),
     (0:ℝ) ∈ {val:ℝ | ∃ x y:ℤ,f.eval ((x:ℝ)+(k:ℝ)*(p₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂:ℝ))=val} ↔
     ∃ x y:ℤ,(x:ℝ)+(k:ℝ)*(p₁:ℝ)=0∧(y:ℝ)+(k:ℝ)*(p₂:ℝ)=0:=by
   intro p₁ p₂ k;constructor
   · rintro ⟨x,y,hxy⟩
     have h4:(2*f.a*((x:ℝ)+(k:ℝ)*(p₁:ℝ))+f.b*((y:ℝ)+(k:ℝ)*(p₂:ℝ)))^2 +
         (4*f.a*f.c - f.b^2)*((y:ℝ)+(k:ℝ)*(p₂:ℝ))^2=0:=by
       have hid:4*f.a*f.eval ((x:ℝ)+(k:ℝ)*(p₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂:ℝ)) =
           (2*f.a*((x:ℝ)+(k:ℝ)*(p₁:ℝ))+f.b*((y:ℝ)+(k:ℝ)*(p₂:ℝ)))^2 +
           (4*f.a*f.c - f.b^2)*((y:ℝ)+(k:ℝ)*(p₂:ℝ))^2:=by
         simp only [QForm2.eval];ring
       rw [hxy,mul_zero] at hid;exact hid.symm
     have hy0:(y:ℝ)+(k:ℝ)*(p₂:ℝ)=0:=by
       have hsq:((y:ℝ)+(k:ℝ)*(p₂:ℝ))^2=0:=by
         nlinarith [sq_nonneg (2*f.a*((x:ℝ)+(k:ℝ)*(p₁:ℝ))+f.b*((y:ℝ)+(k:ℝ)*(p₂:ℝ))),
           sq_nonneg ((y:ℝ)+(k:ℝ)*(p₂:ℝ)),hf_pd.2]
       exact sq_eq_zero_iff.mp hsq
     have hx0:(x:ℝ)+(k:ℝ)*(p₁:ℝ)=0:=by
       rw [hy0] at h4
       have hsq:(2*f.a*((x:ℝ)+(k:ℝ)*(p₁:ℝ)))^2=0:=by nlinarith
       have:=sq_eq_zero_iff.mp hsq
       nlinarith [hf_pd.1]
     exact ⟨x,y,hx0,hy0⟩
   · rintro ⟨x,y,hx,hy⟩;exact ⟨x,y,by simp [QForm2.eval,hx,hy]⟩
 obtain ⟨m,e₁₁,e₁₂,e₂₁,e₂₂,c₁,hm_pos,hdetE1,hm1_dvd,hE1_to,hE1_from⟩:=hsuper p₁₁ p₁₂
 obtain ⟨m₂,f₁₁,f₁₂,f₂₁,f₂₂,c₂,hm2_pos,hdetE2,hm2_dvd,hE2_to,hE2_from⟩:=hsuper p₂₁ p₂₂
 have hm_eq:m=m₂:=by
   have hiff : ∀ k:ℤ,(m:ℤ)∣ k↔(m₂:ℤ)∣ k:=fun k=>by
     rw [← hm1_dvd,← hzero_iff p₁₁ p₁₂ k,hk k,hzero_iff p₂₁ p₂₂ k,hm2_dvd]
   have h1:m∣ m₂:=by exact_mod_cast (hiff (m₂:ℤ)).mpr dvd_rfl
   have h2:m₂∣ m:=by exact_mod_cast (hiff (m:ℤ)).mp dvd_rfl
   exact Nat.dvd_antisymm h1 h2
 subst hm_eq
 have hmR:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm_pos.ne'
 let M₁:QForm2:=f.comp e₁₁ e₁₂ e₂₁ e₂₂
 let M₂:QForm2:=f.comp f₁₁ f₁₂ f₂₁ f₂₂
 have hM1_pd:M₁.IsPosDef:=by
   have hdisc:4*M₁.a*M₁.c - M₁.b^2=(1/(m:ℝ))^2*(4*f.a*f.c - f.b^2):=by
     dsimp [M₁];rw [QForm2.comp_disc,hdetE1]
   have hdisc_pos:0< 4*M₁.a*M₁.c - M₁.b^2:=by rw [hdisc];have:=hf_pd.2;positivity
   have hM1a:0< M₁.a:=by
     have hne:e₁₁≠0∨e₂₁≠0:=by
       by_contra h;push Not at h;rw [h.1,h.2] at hdetE1;norm_num at hdetE1
       exact hmR hdetE1.symm
     have h4:4*f.a*M₁.a=(2*f.a*e₁₁+f.b*e₂₁)^2+(4*f.a*f.c - f.b^2)*e₂₁^2:=by
       simp only [M₁,QForm2.comp];ring
     by_cases he21:e₂₁=0
     · have he11:e₁₁≠0:=hne.resolve_right (not_not.mpr he21)
       have hpos2:0< (2*f.a*e₁₁)^2 :=
         sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hf_pd.1.ne') he11)
       rw [he21] at h4;nlinarith [hf_pd.1]
     · have:0< (4*f.a*f.c - f.b^2)*e₂₁^2:=mul_pos hf_pd.2 (sq_pos_of_ne_zero he21)
       nlinarith [sq_nonneg (2*f.a*e₁₁+f.b*e₂₁),hf_pd.1]
   exact ⟨hM1a,hdisc_pos⟩
 have hM2_pd:M₂.IsPosDef:=by
   have hdisc:4*M₂.a*M₂.c - M₂.b^2=(1/(m:ℝ))^2*(4*f.a*f.c - f.b^2):=by
     dsimp [M₂];rw [QForm2.comp_disc,hdetE2]
   have hdisc_pos:0< 4*M₂.a*M₂.c - M₂.b^2:=by rw [hdisc];have:=hf_pd.2;positivity
   have hM2a:0< M₂.a:=by
     have hne:f₁₁≠0∨f₂₁≠0:=by
       by_contra h;push Not at h;rw [h.1,h.2] at hdetE2;norm_num at hdetE2
       exact hmR hdetE2.symm
     have h4:4*f.a*M₂.a=(2*f.a*f₁₁+f.b*f₂₁)^2+(4*f.a*f.c - f.b^2)*f₂₁^2:=by
       simp only [M₂,QForm2.comp];ring
     by_cases hf21:f₂₁=0
     · have hf11:f₁₁≠0:=hne.resolve_right (not_not.mpr hf21)
       have hpos2:0< (2*f.a*f₁₁)^2 :=
         sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hf_pd.1.ne') hf11)
       rw [hf21] at h4;nlinarith [hf_pd.1]
     · have:0< (4*f.a*f.c - f.b^2)*f₂₁^2:=mul_pos hf_pd.2 (sq_pos_of_ne_zero hf21)
       nlinarith [sq_nonneg (2*f.a*f₁₁+f.b*f₂₁),hf_pd.1]
   exact ⟨hM2a,hdisc_pos⟩
 obtain ⟨r₁,s₁,t₁,w₁,hdet1,hR1_red⟩:=hgauss M₁ hM1_pd
 obtain ⟨r₂,s₂,t₂,w₂,hdet2,hR2_red⟩:=hgauss M₂ hM2_pd
 let R₁:QForm2:=M₁.comp r₁ s₁ t₁ w₁
 let R₂:QForm2:=M₂.comp r₂ s₂ t₂ w₂
 have hM1_eq_M2:M₁.values=M₂.values:=by
   have hval_dir : ∀(e11 e12 e21 e22:ℝ) (c:ℤ) (p1 p2:ℚ) (M:QForm2),
       M=f.comp e11 e12 e21 e22→ e11*e22 - e12*e21=1/(m:ℝ) →
       (∀ x y:ℤ,∃ u v:ℤ,e11*x+e12*y=u+((c*x:ℤ):ℝ)*p1 ∧
         e21*x+e22*y=v+((c*x:ℤ):ℝ)*p2) →
       (∀ k u v:ℤ,∃ x y:ℤ,(m:ℤ)∣ (c*x - k) ∧
         e11*x+e12*y=u+k*p1∧e21*x+e22*y=v+k*p2) →
       M.values={val:ℝ | val≠0 ∧ ∃ k u v:ℤ,f.eval (u+k*p1) (v+k*p2)=val}:=by
     intro e11 e12 e21 e22 c p1 p2 M hM hdet hto hfrom
     ext val;constructor
     · rintro ⟨x,y,hxy,rfl⟩
       obtain ⟨u,v,hu,hv⟩:=hto x y
       refine ⟨?_,c*x,u,v,?_⟩
       · intro h0
         rw [hM,QForm2.evalZ,QForm2.comp_eval] at h0
         have h4:(2*f.a*(e11*x+e12*y)+f.b*(e21*x+e22*y))^2 +
             (4*f.a*f.c - f.b^2)*(e21*x+e22*y)^2=0:=by
           have hid:4*f.a*f.eval (e11*x+e12*y) (e21*x+e22*y) =
               (2*f.a*(e11*x+e12*y)+f.b*(e21*x+e22*y))^2 +
               (4*f.a*f.c - f.b^2)*(e21*x+e22*y)^2:=by
             simp only [QForm2.eval];ring
           rw [h0,mul_zero] at hid;exact hid.symm
         have hy0:e21*x+e22*y=0:=sq_eq_zero_iff.mp (by
           nlinarith [sq_nonneg (2*f.a*(e11*x+e12*y)+f.b*(e21*x+e22*y)),
             sq_nonneg (e21*x+e22*y),hf_pd.2])
         have hx0:e11*x+e12*y=0:=by
           rw [hy0] at h4
           have:=sq_eq_zero_iff.mp (by nlinarith:(2*f.a*(e11*x+e12*y))^2=0)
           nlinarith [hf_pd.1]
         have hxZ:(x:ℝ)=0:=by
           have:(e11*e22 - e12*e21)*(x:ℝ)=0:=by linear_combination e22*hx0 - e12*hy0
           rw [hdet] at this;exact (mul_eq_zero.mp this).resolve_left (one_div_ne_zero hmR)
         have hyZ:(y:ℝ)=0:=by
           have:(e11*e22 - e12*e21)*(y:ℝ)=0:=by linear_combination -e21*hx0+e11*hy0
           rw [hdet] at this;exact (mul_eq_zero.mp this).resolve_left (one_div_ne_zero hmR)
         rcases hxy with hx | hy
         · exact hx (by exact_mod_cast hxZ)
         · exact hy (by exact_mod_cast hyZ)
       · rw [hM,QForm2.evalZ,QForm2.comp_eval,hu,hv]
     · rintro ⟨hne0,k,u,v,hval⟩
       obtain ⟨x,y,_,hx,hy⟩:=hfrom k u v
       refine ⟨x,y,?_,?_⟩
       · by_contra h0;push Not at h0
         rw [h0.1,h0.2] at hx hy;simp only [Int.cast_zero,mul_zero,add_zero] at hx hy
         rw [← hx,← hy] at hval;simp [QForm2.eval] at hval;exact hne0 hval.symm
       · rw [hM,QForm2.evalZ,QForm2.comp_eval,hx,hy,hval]
   rw [hval_dir e₁₁ e₁₂ e₂₁ e₂₂ c₁ p₁₁ p₁₂ M₁ rfl hdetE1 hE1_to hE1_from,
       hval_dir f₁₁ f₁₂ f₂₁ f₂₂ c₂ p₂₁ p₂₂ M₂ rfl hdetE2 hE2_to hE2_from]
   ext val;simp only [Set.mem_ofPred_eq]
   constructor
   · rintro ⟨hne,k,u,v,huv⟩
     have hmem:val ∈ {val':ℝ | ∃ x y:ℤ,f.eval (x+k*p₂₁) (y+k*p₂₂)=val'}:=by
       rw [← hk k];exact ⟨u,v,huv⟩
     obtain ⟨u',v',huv'⟩:=hmem
     exact ⟨hne,k,u',v',huv'⟩
   · rintro ⟨hne,k,u,v,huv⟩
     have hmem:val ∈ {val':ℝ | ∃ x y:ℤ,f.eval (x+k*p₁₁) (y+k*p₁₂)=val'}:=by
       rw [hk k];exact ⟨u,v,huv⟩
     obtain ⟨u',v',huv'⟩:=hmem
     exact ⟨hne,k,u',v',huv'⟩
 have hcomp_vals : ∀(M:QForm2) (r s t w:ℤ),(r*w - s*t=1∨r*w - s*t = -1) →
     (M.comp r s t w).values=M.values:=by
   intro M r s t w hdet
   ext val;constructor
   · rintro ⟨x,y,hxy,rfl⟩
     refine ⟨r*x+s*y,t*x+w*y,?_,?_⟩
     · by_contra h0;push Not at h0
       have h1:(r*w - s*t)*x=0:=by linear_combination w*h0.1 - s*h0.2
       have h2:(r*w - s*t)*y=0:=by linear_combination -t*h0.1+r*h0.2
       rcases hdet with hd | hd<;>rw [hd] at h1 h2<;>rcases hxy with hx | hy<;>omega
     · simp only [QForm2.evalZ,QForm2.comp_eval];push_cast;rfl
   · rintro ⟨u,v,huv,rfl⟩
     rcases hdet with hd | hd
     · refine ⟨w*u - s*v,-t*u+r*v,?_,?_⟩
       · by_contra h0;push Not at h0
         have h1:u=0:=by linear_combination r*h0.1+s*h0.2 - u*hd
         have h2:v=0:=by linear_combination t*h0.1+w*h0.2 - v*hd
         rcases huv with hu | hv<;>omega
       · simp only [QForm2.evalZ,QForm2.comp_eval];push_cast
         have hdR:(r:ℝ)*(w:ℝ) - (s:ℝ)*(t:ℝ)=1:=by exact_mod_cast hd
         congr 1
         · linear_combination (u:ℝ)*hdR
         · linear_combination (v:ℝ)*hdR
     · refine ⟨-(w*u - s*v),-(-t*u+r*v),?_,?_⟩
       · by_contra h0;push Not at h0
         have h1:u=0:=by linear_combination r*h0.1+s*h0.2+u*hd
         have h2:v=0:=by linear_combination t*h0.1+w*h0.2+v*hd
         rcases huv with hu | hv<;>omega
       · simp only [QForm2.evalZ,QForm2.comp_eval];push_cast
         have hdR:(r:ℝ)*(w:ℝ) - (s:ℝ)*(t:ℝ) = -1:=by exact_mod_cast hd
         congr 1
         · linear_combination -(u:ℝ)*hdR
         · linear_combination -(v:ℝ)*hdR
 have hR_vals:R₁.values=R₂.values:=by
   dsimp [R₁,R₂];rw [hcomp_vals M₁ r₁ s₁ t₁ w₁ hdet1,hcomp_vals M₂ r₂ s₂ t₂ w₂ hdet2,hM1_eq_M2]
 have hR_disc:4*R₁.a*R₁.c - R₁.b^2=4*R₂.a*R₂.c - R₂.b^2:=by
   have hd1:((r₁:ℝ)*(w₁:ℝ) - (s₁:ℝ)*(t₁:ℝ))^2=1:=by
     rcases hdet1 with h | h
     · have hR:(r₁:ℝ)*w₁ - s₁*t₁=1:=by exact_mod_cast h
       rw [hR];norm_num
     · have hR:(r₁:ℝ)*w₁ - s₁*t₁ = -1:=by exact_mod_cast h
       rw [hR];norm_num
   have hd2:((r₂:ℝ)*(w₂:ℝ) - (s₂:ℝ)*(t₂:ℝ))^2=1:=by
     rcases hdet2 with h | h
     · have hR:(r₂:ℝ)*w₂ - s₂*t₂=1:=by exact_mod_cast h
       rw [hR];norm_num
     · have hR:(r₂:ℝ)*w₂ - s₂*t₂ = -1:=by exact_mod_cast h
       rw [hR];norm_num
   dsimp [R₁,R₂,M₁,M₂]
   rw [QForm2.comp_disc,QForm2.comp_disc,QForm2.comp_disc,QForm2.comp_disc,hd1,hd2,hdetE1,hdetE2]
 have hR_eq:R₁=R₂:=by
   rcases hwatson R₁ R₂ hR1_red hR2_red hR_vals with heq | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact heq
   · exfalso
     have ha:0< R₁.a:=hR1_red.1
     rw [h1,h2] at hR_disc;dsimp at hR_disc;nlinarith
   · exfalso
     have ha:0< R₁.a:=hR1_red.1
     rw [h1,h2] at hR_disc;dsimp at hR_disc;nlinarith
 let gr₁:ZMod m:=((c₁*r₁:ℤ):ZMod m)
 let gs₁:ZMod m:=((c₁*s₁:ℤ):ZMod m)
 let gr₂:ZMod m:=((c₂*r₂:ℤ):ZMod m)
 let gs₂:ZMod m:=((c₂*s₂:ℤ):ZMod m)
 have hzmod_dvd : ∀ a b:ℤ,((a:ℤ):ZMod m)=((b:ℤ):ZMod m)↔(m:ℤ)∣ (a - b):=by
   intro a b
   rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
 have hfib_eq : ∀(k:ZMod m),
     {val:ℝ | ∃ u v:ℤ,u•gr₁+v•gs₁=k∧R₁.evalZ u v=val} =
     {val:ℝ | ∃ u v:ℤ,u•gr₂+v•gs₂=k∧R₁.evalZ u v=val}:=by
   intro k
   obtain ⟨kZ,hkZ⟩ : ∃ kZ:ℤ,(kZ:ZMod m)=k :=
     ⟨(ZMod.valMinAbs k:ℤ),by
       have:NeZero m:=⟨hm_pos.ne'⟩
       exact ZMod.coe_valMinAbs k⟩
   have hside : ∀(e11 e12 e21 e22:ℝ) (c r s t w:ℤ) (p1 p2:ℚ) (M R:QForm2),
       M=f.comp e11 e12 e21 e22→ R=M.comp r s t w →
       (r*w - s*t=1∨r*w - s*t = -1) →
       (∀ x y:ℤ,(m:ℤ)∣ (c*x - kZ)→ ∃ u v:ℤ,
         e11*x+e12*y=u+kZ*p1∧e21*x+e22*y=v+kZ*p2) →
       (∀ u v:ℤ,∃ x y:ℤ,(m:ℤ)∣ (c*x - kZ) ∧
         e11*x+e12*y=u+kZ*p1∧e21*x+e22*y=v+kZ*p2) →
       {val:ℝ | ∃ u v:ℤ,u•((c*r:ℤ):ZMod m)+v•((c*s:ℤ):ZMod m)=k∧R.evalZ u v=val} =
       {val:ℝ | ∃ x y:ℤ,f.eval (x+kZ*p1) (y+kZ*p2)=val}:=by
     intro e11 e12 e21 e22 c r s t w p1 p2 M R hM hR hdet hto_k hfrom_k
     ext val;constructor
     · rintro ⟨u,v,huv,rfl⟩
       have hlin:((c*(r*u+s*v):ℤ):ZMod m)=(kZ:ZMod m):=by
         rw [hkZ,← huv];simp [zsmul_eq_mul];ring
       have hdvd:(m:ℤ)∣ (c*(r*u+s*v) - kZ):=(hzmod_dvd _ _).mp hlin
       obtain ⟨u',v',hu',hv'⟩:=hto_k (r*u+s*v) (t*u+w*v) hdvd
       refine ⟨u',v',?_⟩
       rw [hR,hM,QForm2.evalZ,QForm2.comp_eval,QForm2.comp_eval]
       have h1:e11*((r:ℝ)*u+s*v)+e12*(t*u+w*v)=u'+kZ*p1:=by
         simpa [Int.cast_add,Int.cast_mul] using hu'
       have h2:e21*((r:ℝ)*u+s*v)+e22*(t*u+w*v)=v'+kZ*p2:=by
         simpa [Int.cast_add,Int.cast_mul] using hv'
       rw [h1,h2]
     · rintro ⟨u',v',hval⟩
       obtain ⟨x,y,hdvd,hx,hy⟩:=hfrom_k u' v'
       have hG_inv : ∃ u v:ℤ,r*u+s*v=x∧t*u+w*v=y:=by
         rcases hdet with hd | hd
         · exact ⟨w*x - s*y,-t*x+r*y,by linear_combination x*hd,by linear_combination y*hd⟩
         · exact ⟨-(w*x - s*y),-(-t*x+r*y),by linear_combination -x*hd,by linear_combination -y*hd⟩
       obtain ⟨u,v,hu,hv⟩:=hG_inv
       refine ⟨u,v,?_,?_⟩
       · have hmod:((c*x:ℤ):ZMod m)=(kZ:ZMod m):=(hzmod_dvd _ _).mpr hdvd
         rw [← hkZ,← hmod,← hu];simp [zsmul_eq_mul];ring
       · rw [hR,hM,QForm2.evalZ,QForm2.comp_eval,QForm2.comp_eval]
         have h1:(r:ℝ)*u+s*v=x:=by exact_mod_cast hu
         have h2:(t:ℝ)*u+w*v=y:=by exact_mod_cast hv
         rw [h1,h2,hx,hy,hval]
   have hmp_int : ∀(p1 p2:ℚ),(∀ k':ℤ,(∃ x y:ℤ,(x:ℝ)+k'*p1=0∧(y:ℝ)+k'*p2=0)↔(m:ℤ)∣ k') →
       ∃ a1 a2:ℤ,(m:ℝ)*p1=a1∧(m:ℝ)*p2=a2:=by
     intro p1 p2 hm_dvd
     obtain ⟨x,y,hx,hy⟩:=(hm_dvd m).mpr dvd_rfl
     refine ⟨-x,-y,?_,?_⟩
     · simp only [Int.cast_natCast] at hx;push_cast;linarith
     · simp only [Int.cast_natCast] at hy;push_cast;linarith
   obtain ⟨mp11,mp12,hmp11,hmp12⟩:=hmp_int p₁₁ p₁₂ hm1_dvd
   obtain ⟨mp21,mp22,hmp21,hmp22⟩:=hmp_int p₂₁ p₂₂ hm2_dvd
   have hto1_k : ∀ x y:ℤ,(m:ℤ)∣ (c₁*x - kZ) →
       ∃ u v:ℤ,e₁₁*x+e₁₂*y=u+kZ*p₁₁∧e₂₁*x+e₂₂*y=v+kZ*p₁₂:=by
     intro x y ⟨q,hq⟩
     obtain ⟨u0,v0,hu0,hv0⟩:=hE1_to x y
     refine ⟨u0+q*mp11,v0+q*mp12,?_,?_⟩
     · rw [hu0]
       have hqR:(c₁:ℝ)*(x:ℝ)=(kZ:ℝ)+(q:ℝ)*(m:ℝ):=by
         have:c₁*x=kZ+q*(m:ℤ):=by linarith
         exact_mod_cast this
       push_cast;linear_combination (p₁₁:ℝ)*hqR+(q:ℝ)*hmp11
     · rw [hv0]
       have hqR:(c₁:ℝ)*(x:ℝ)=(kZ:ℝ)+(q:ℝ)*(m:ℝ):=by
         have:c₁*x=kZ+q*(m:ℤ):=by linarith
         exact_mod_cast this
       push_cast;linear_combination (p₁₂:ℝ)*hqR+(q:ℝ)*hmp12
   have hto2_k : ∀ x y:ℤ,(m:ℤ)∣ (c₂*x - kZ) →
       ∃ u v:ℤ,f₁₁*x+f₁₂*y=u+kZ*p₂₁∧f₂₁*x+f₂₂*y=v+kZ*p₂₂:=by
     intro x y ⟨q,hq⟩
     obtain ⟨u0,v0,hu0,hv0⟩:=hE2_to x y
     refine ⟨u0+q*mp21,v0+q*mp22,?_,?_⟩
     · rw [hu0]
       have hqR:(c₂:ℝ)*(x:ℝ)=(kZ:ℝ)+(q:ℝ)*(m:ℝ):=by
         have:c₂*x=kZ+q*(m:ℤ):=by linarith
         exact_mod_cast this
       push_cast;linear_combination (p₂₁:ℝ)*hqR+(q:ℝ)*hmp21
     · rw [hv0]
       have hqR:(c₂:ℝ)*(x:ℝ)=(kZ:ℝ)+(q:ℝ)*(m:ℝ):=by
         have:c₂*x=kZ+q*(m:ℤ):=by linarith
         exact_mod_cast this
       push_cast;linear_combination (p₂₂:ℝ)*hqR+(q:ℝ)*hmp22
   have hL1:=hside e₁₁ e₁₂ e₂₁ e₂₂ c₁ r₁ s₁ t₁ w₁ p₁₁ p₁₂ M₁ R₁ rfl rfl hdet1 hto1_k (hE1_from kZ)
   have hL2:=hside f₁₁ f₁₂ f₂₁ f₂₂ c₂ r₂ s₂ t₂ w₂ p₂₁ p₂₂ M₂ R₂ rfl rfl hdet2 hto2_k (hE2_from kZ)
   rw [← hR_eq] at hL2
   rw [hL1,hL2,hk kZ]
 obtain ⟨a,b,c,d,hdetT,hT_pres,hTr,hTs⟩:=hshifts m R₁ hR1_red gr₁ gs₁ gr₂ gs₂ hfib_eq
 let G₁:Matrix (Fin 2) (Fin 2) ℤ:=![![r₁,s₁],![t₁,w₁]]
 let G₂:Matrix (Fin 2) (Fin 2) ℤ:=![![r₂,s₂],![t₂,w₂]]
 let T:Matrix (Fin 2) (Fin 2) ℤ:=![![a,b],![c,d]]
 let d2:ℤ:=r₂*w₂ - s₂*t₂
 let G₂inv:Matrix (Fin 2) (Fin 2) ℤ:=![![d2*w₂,-d2*s₂],![-d2*t₂,d2*r₂]]
 have hd2_sq:d2*d2=1:=by rcases hdet2 with h | h<;>(dsimp [d2];rw [h];norm_num)
 have hG2_inv:G₂*G₂inv=1:=by
   ext i j
   rw [Matrix.mul_apply,Fin.sum_univ_two]
   fin_cases i<;>fin_cases j<;>simp [G₂,G₂inv]
   · dsimp [d2] at hd2_sq ⊢;linear_combination hd2_sq
   · ring
   · ring
   · dsimp [d2] at hd2_sq ⊢;linear_combination hd2_sq
 let K:Matrix (Fin 2) (Fin 2) ℤ:=G₁*T*G₂inv
 have hK_det:K.det=1∨K.det = -1:=by
   have hdG1:G₁.det=1∨G₁.det = -1:=by rw [Matrix.det_fin_two];simpa [G₁] using hdet1
   have hdT:T.det=1∨T.det = -1:=by rw [Matrix.det_fin_two];simpa [T] using hdetT
   have hdG2i:G₂inv.det=1∨G₂inv.det = -1:=by
     have h1:=congrArg Matrix.det hG2_inv
     rw [Matrix.det_mul,Matrix.det_one] at h1
     have hd2':G₂.det=1∨G₂.det = -1:=by rw [Matrix.det_fin_two];simpa [G₂] using hdet2
     rcases hd2' with h | h<;>rw [h] at h1<;>[left;right]<;>linarith
   simp only [K,Matrix.det_mul]
   rcases hdG1 with h1 | h1<;>rcases hdT with h2 | h2<;>rcases hdG2i with h3 | h3 <;>
     rw [h1,h2,h3]<;>norm_num
 let E₁:Matrix (Fin 2) (Fin 2) ℝ:=![![e₁₁,e₁₂],![e₂₁,e₂₂]]
 let E₂:Matrix (Fin 2) (Fin 2) ℝ:=![![f₁₁,f₁₂],![f₂₁,f₂₂]]
 let E₂inv:Matrix (Fin 2) (Fin 2) ℝ:=(m:ℝ)•![![f₂₂,-f₁₂],![-f₂₁,f₁₁]]
 have hE2_inv:E₂*E₂inv=1:=by
   have hmdet:(m:ℝ)*(f₁₁*f₂₂ - f₁₂*f₂₁)=1:=by rw [hdetE2];field_simp [hmR]
   ext i j
   rw [Matrix.mul_apply,Fin.sum_univ_two]
   fin_cases i<;>fin_cases j<;>simp [E₂,E₂inv]
   · linear_combination hmdet
   · ring
   · ring
   · linear_combination hmdet
 have hE2_invL:E₂inv*E₂=1:=mul_eq_one_comm.mp hE2_inv
 let L:Matrix (Fin 2) (Fin 2) ℝ:=E₁*(K.map (Int.cast:ℤ→ ℝ))*E₂inv
 have hK_coset : ∀ x y:ℤ,
     ((c₁*(K.mulVec ![x,y] 0):ℤ):ZMod m)=((c₂*x:ℤ):ZMod m):=by
   intro x y
   let uv:Fin 2→ ℤ:=G₂inv.mulVec ![x,y]
   have huv_G2:G₂.mulVec uv = ![x,y]:=by
     simp only [uv,Matrix.mulVec_mulVec,hG2_inv,Matrix.one_mulVec]
   have hx_eq:r₂*uv 0+s₂*uv 1=x:=by
     have:=congrFun huv_G2 0;simpa [G₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using this
   have hK_eq:K.mulVec ![x,y]=G₁.mulVec (T.mulVec uv):=by
     simp only [K,uv,Matrix.mul_assoc,Matrix.mulVec_mulVec]
   have h0:K.mulVec ![x,y] 0=r₁*(a*uv 0+b*uv 1)+s₁*(c*uv 0+d*uv 1):=by
     rw [hK_eq];simp [G₁,T,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
   rw [h0,← hx_eq]
   have hlhs:((c₁*(r₁*(a*uv 0+b*uv 1)+s₁*(c*uv 0+d*uv 1)):ℤ):ZMod m) =
       uv 0•(a•gr₁+c•gs₁)+uv 1•(b•gr₁+d•gs₁):=by
     simp [gr₁,gs₁,zsmul_eq_mul];ring
   have hrhs:((c₂*(r₂*uv 0+s₂*uv 1):ℤ):ZMod m)=uv 0•gr₂+uv 1•gs₂:=by
     simp [gr₂,gs₂,zsmul_eq_mul];ring
   rw [hlhs,hrhs,hTr,hTs]
 have hL_on_E2 : ∀(x y:ℤ),
     L.mulVec (E₂.mulVec ![(x:ℝ),(y:ℝ)]) =
       E₁.mulVec (fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)):=by
   intro x y
   have hKcast:(K.map (Int.cast:ℤ→ ℝ)).mulVec ![(x:ℝ),(y:ℝ)] =
       fun i=>((K.mulVec ![x,y] i:ℤ):ℝ):=by
     ext i;simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
   calc L.mulVec (E₂.mulVec ![(x:ℝ),(y:ℝ)])
       = (L*E₂).mulVec ![(x:ℝ),(y:ℝ)]:=by rw [Matrix.mulVec_mulVec]
     _=(E₁*(K.map (Int.cast:ℤ→ ℝ))).mulVec ![(x:ℝ),(y:ℝ)]:=by
           simp only [L,Matrix.mul_assoc,hE2_invL,Matrix.mul_one]
     _=E₁.mulVec ((K.map (Int.cast:ℤ→ ℝ)).mulVec ![(x:ℝ),(y:ℝ)]):=by
           rw [Matrix.mulVec_mulVec]
     _=E₁.mulVec (fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)):=by rw [hKcast]
 have hmp1_ex : ∃ mp11 mp12:ℤ,(m:ℝ)*p₁₁=mp11∧(m:ℝ)*p₁₂=mp12:=by
   obtain ⟨x,y,hx,hy⟩:=(hm1_dvd m).mpr dvd_rfl
   refine ⟨-x,-y,?_,?_⟩
   · simp only [Int.cast_natCast] at hx;push_cast;linarith
   · simp only [Int.cast_natCast] at hy;push_cast;linarith
 obtain ⟨mp11,mp12,hmp11,hmp12⟩:=hmp1_ex
 have hL_int : ∀ u v:ℤ,∃ u' v':ℤ,
     L.mulVec ![(u:ℝ),(v:ℝ)] = ![(u':ℝ),(v':ℝ)]:=by
   intro u v
   obtain ⟨x,y,hdvd,hx,hy⟩:=hE2_from 0 u v
   have hE2xy:E₂.mulVec ![(x:ℝ),(y:ℝ)] = ![(u:ℝ),(v:ℝ)]:=by
     ext i;fin_cases i<;>simp [E₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
     · simpa using hx
     · simpa using hy
   rw [← hE2xy,hL_on_E2]
   let x1:ℤ:=K.mulVec ![x,y] 0
   let y1:ℤ:=K.mulVec ![x,y] 1
   have hcos:((c₁*x1:ℤ):ZMod m)=0:=by
     have h1:=hK_coset x y
     have h2:((c₂*x:ℤ):ZMod m)=0:=by
       rw [ZMod.intCast_zmod_eq_zero_iff_dvd];simpa using hdvd
     rw [h1,h2]
   rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcos
   obtain ⟨q,hq⟩:=hcos
   obtain ⟨u0,v0,hu0,hv0⟩:=hE1_to x1 y1
   refine ⟨u0+q*mp11,v0+q*mp12,?_⟩
   ext i;fin_cases i
   · have h0:(E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 0=e₁₁*(x1:ℝ)+e₁₂*(y1:ℝ):=by
       simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
       simp [E₁,x1,y1,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
     change (E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 0=_
     rw [h0,hu0]
     have hqR:(c₁:ℝ)*(x1:ℝ)=(q:ℝ)*(m:ℝ):=by
       have:c₁*x1=q*(m:ℤ):=by linarith
       exact_mod_cast this
     push_cast;linear_combination (p₁₁:ℝ)*hqR+(q:ℝ)*hmp11
   · have h1:(E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 1=e₂₁*(x1:ℝ)+e₂₂*(y1:ℝ):=by
       simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
       simp [E₁,x1,y1,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
     change (E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 1=_
     rw [h1,hv0]
     have hqR:(c₁:ℝ)*(x1:ℝ)=(q:ℝ)*(m:ℝ):=by
       have:c₁*x1=q*(m:ℤ):=by linarith
       exact_mod_cast this
     push_cast;linear_combination (p₁₂:ℝ)*hqR+(q:ℝ)*hmp12
 have hL_shift : ∃ t₀ t₁:ℤ,
     L.mulVec ![(p₂₁:ℝ),(p₂₂:ℝ)] = ![(t₀:ℝ)+(p₁₁:ℝ),(t₁:ℝ)+(p₁₂:ℝ)]:=by
   obtain ⟨x,y,hdvd,hx,hy⟩:=hE2_from 1 0 0
   have hE2xy:E₂.mulVec ![(x:ℝ),(y:ℝ)] = ![(p₂₁:ℝ),(p₂₂:ℝ)]:=by
     ext i;fin_cases i<;>simp [E₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
     · simpa using hx
     · simpa using hy
   rw [← hE2xy,hL_on_E2]
   let x1:ℤ:=K.mulVec ![x,y] 0
   let y1:ℤ:=K.mulVec ![x,y] 1
   have hcos:((c₁*x1:ℤ):ZMod m)=((1:ℤ):ZMod m):=by
     rw [hK_coset x y];exact (hzmod_dvd (c₂*x) 1).mpr hdvd
   obtain ⟨q,hq⟩:=(hzmod_dvd (c₁*x1) 1).mp hcos
   obtain ⟨u0,v0,hu0,hv0⟩:=hE1_to x1 y1
   refine ⟨u0+q*mp11,v0+q*mp12,?_⟩
   ext i;fin_cases i
   · have h0:(E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 0=e₁₁*(x1:ℝ)+e₁₂*(y1:ℝ):=by
       simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
       simp [E₁,x1,y1,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
     change (E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 0=_
     rw [h0,hu0]
     have hqR:(c₁:ℝ)*(x1:ℝ)=1+(q:ℝ)*(m:ℝ):=by
       have:c₁*x1=1+q*(m:ℤ):=by linarith
       exact_mod_cast this
     push_cast;linear_combination (p₁₁:ℝ)*hqR+(q:ℝ)*hmp11
   · have h1:(E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 1=e₂₁*(x1:ℝ)+e₂₂*(y1:ℝ):=by
       simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
       simp [E₁,x1,y1,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
     change (E₁.mulVec fun i=>((K.mulVec ![x,y] i:ℤ):ℝ)) 1=_
     rw [h1,hv0]
     have hqR:(c₁:ℝ)*(x1:ℝ)=1+(q:ℝ)*(m:ℝ):=by
       have:c₁*x1=1+q*(m:ℤ):=by linarith
       exact_mod_cast this
     push_cast;linear_combination (p₁₂:ℝ)*hqR+(q:ℝ)*hmp12
 have hL_pres : ∀ x y:ℝ,f.eval (L.mulVec ![x,y] 0) (L.mulVec ![x,y] 1)=f.eval x y:=by
   intro x y
   let v0:Fin 2→ ℝ:=E₂inv.mulVec ![x,y]
   let v1:Fin 2→ ℝ:=(G₂inv.map (Int.cast:ℤ→ ℝ)).mulVec v0
   have hv0_eq:E₂.mulVec v0 = ![x,y]:=by simp only [v0,Matrix.mulVec_mulVec,hE2_inv,Matrix.one_mulVec]
   have hv1_eq:(G₂.map (Int.cast:ℤ→ ℝ)).mulVec v1=v0:=by
     simp only [v1,Matrix.mulVec_mulVec]
     have h1:(G₂.map (Int.cast:ℤ→ ℝ))*(G₂inv.map (Int.cast:ℤ→ ℝ))=1:=by
       ext i j;have h:=congrFun (congrFun hG2_inv i) j
       simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.one_apply] at h ⊢
       fin_cases i<;>fin_cases j<;>(simp [Fin.sum_univ_two] at h ⊢;exact_mod_cast h)
     rw [h1,Matrix.one_mulVec]
   have hL_eq:L.mulVec ![x,y]=E₁.mulVec ((G₁.map (Int.cast:ℤ→ ℝ)).mulVec ((T.map (Int.cast:ℤ→ ℝ)).mulVec v1)):=by
     have hKm:K.map (Int.cast:ℤ→ ℝ) =
         (G₁.map (Int.cast:ℤ→ ℝ))*(T.map (Int.cast:ℤ→ ℝ))*(G₂inv.map (Int.cast:ℤ→ ℝ)):=by
       ext i j;simp [K,Matrix.mul_apply,Fin.sum_univ_two]
     simp only [L,v1,v0,hKm,Matrix.mulVec_mulVec,Matrix.mul_assoc]
   rw [hL_eq]
   have hstep1:f.eval (E₁.mulVec ((G₁.map (Int.cast:ℤ→ ℝ)).mulVec ((T.map (Int.cast:ℤ→ ℝ)).mulVec v1)) 0)
       (E₁.mulVec ((G₁.map (Int.cast:ℤ→ ℝ)).mulVec ((T.map (Int.cast:ℤ→ ℝ)).mulVec v1)) 1) =
       R₁.eval ((a:ℝ)*v1 0+(b:ℝ)*v1 1) ((c:ℝ)*v1 0+(d:ℝ)*v1 1):=by
     dsimp [R₁,M₁];rw [QForm2.comp_eval,QForm2.comp_eval]
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply]
     simp [E₁,G₁,T]
   rw [hstep1,hT_pres (v1 0) (v1 1),hR_eq]
   dsimp [R₂,M₂];rw [QForm2.comp_eval,QForm2.comp_eval]
   have hG2v1_0:(r₂:ℝ)*v1 0+(s₂:ℝ)*v1 1=v0 0:=by
     have h:=congrFun hv1_eq 0
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply] at h
     simpa [G₂] using h
   have hG2v1_1:(t₂:ℝ)*v1 0+(w₂:ℝ)*v1 1=v0 1:=by
     have h:=congrFun hv1_eq 1
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply] at h
     simpa [G₂] using h
   rw [hG2v1_0,hG2v1_1]
   have hE2v0_0:f₁₁*v0 0+f₁₂*v0 1=x:=by
     have:=congrFun hv0_eq 0;simpa [E₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using this
   have hE2v0_1:f₂₁*v0 0+f₂₂*v0 1=y:=by
     have:=congrFun hv0_eq 1;simpa [E₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using this
   rw [hE2v0_0,hE2v0_1]
 obtain ⟨l00,l10,hcol0⟩:=hL_int 1 0
 obtain ⟨l01,l11,hcol1⟩:=hL_int 0 1
 obtain ⟨t₀,t₁,ht⟩:=hL_shift
 have hL_entries:L = ![![(l00:ℝ),(l01:ℝ)],![(l10:ℝ),(l11:ℝ)]]:=by
   ext i j;fin_cases j
   · have h:=congrFun hcol0 i;fin_cases i<;>simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h
   · have h:=congrFun hcol1 i;fin_cases i<;>simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h
 have hLdet:L.det=1∨L.det = -1:=by
   have h1:L.det=E₁.det*(K.map (Int.cast:ℤ→ ℝ)).det*E₂inv.det:=by
     simp [L,Matrix.det_mul]
   have hE1d:E₁.det=1/(m:ℝ):=by rw [Matrix.det_fin_two];simpa [E₁] using hdetE1
   have hE2id:E₂inv.det=(m:ℝ):=by
     have h:=congrArg Matrix.det hE2_inv
     rw [Matrix.det_mul,Matrix.det_one] at h
     have hE2d:E₂.det=1/(m:ℝ):=by rw [Matrix.det_fin_two];simpa [E₂] using hdetE2
     rw [hE2d] at h;field_simp [hmR] at h;linarith
   have hKd:(K.map (Int.cast:ℤ→ ℝ)).det=1∨(K.map (Int.cast:ℤ→ ℝ)).det = -1:=by
     have hcast:(K.map (Int.cast:ℤ→ ℝ)).det=(K.det:ℝ):=by
       simp [Matrix.det_fin_two]
     rw [hcast];rcases hK_det with h | h<;>rw [h]<;>[left;right]<;>norm_num
   rw [h1,hE1d,hE2id]
   rcases hKd with h | h<;>rw [h]<;>[left;right]<;>field_simp [hmR]
 let U:Matrix (Fin 3) (Fin 3) ℤ:=![![l00,l01,t₀],![l10,l11,t₁],![0,0,1]]
 have hUdet:IsUnit U.det:=by
   have hUdet_eq:(U.det:ℝ)=L.det:=by
     rw [Matrix.det_fin_three,Matrix.det_fin_two,hL_entries];simp [U]
   rcases hLdet with h | h
   · have hZ:U.det=1:=by exact_mod_cast (hUdet_eq.trans h)
     rw [hZ];exact isUnit_one
   · have hZ:U.det = -1:=by exact_mod_cast (hUdet_eq.trans h)
     rw [hZ];exact isUnit_one.neg
 refine ⟨U,hUdet,fun x=>?_,fun x=>?_⟩
 · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply];simp [U]
 · have hlin:L.mulVec ![x 0+(p₂₁:ℝ)*x 2,x 1+(p₂₂:ℝ)*x 2] =
       ![((U.map (Int.cast:ℤ→ ℝ)).mulVec x) 0+(p₁₁:ℝ)*x 2,
         ((U.map (Int.cast:ℤ→ ℝ)).mulVec x) 1+(p₁₂:ℝ)*x 2]:=by
     have ht0:=congrFun ht 0
     have ht1:=congrFun ht 1
     rw [hL_entries] at ht0 ht1 ⊢
     ext i;fin_cases i
     · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.map_apply] at ht0 ⊢
       simp only [U,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val'] at ht0 ⊢
       simp at ht0 ⊢;linear_combination x 2*ht0
     · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.map_apply] at ht1 ⊢
       simp only [U,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val'] at ht1 ⊢
       simp at ht1 ⊢;linear_combination x 2*ht1
   rw [← hL_pres (x 0+(p₂₁:ℝ)*x 2) (x 1+(p₂₂:ℝ)*x 2),hlin]
   simp
lemma hex_rho_finish {fA fB:(Fin 3→ ℝ)→ ℝ} {c_Q c_z a:ℝ} {p₁₁ p₁₂ p₂₁ p₂₂:ℚ}
   (hA_eq:EquivTo3 fA (fun x=>c_Q*(⟨a,a,a⟩ : QForm2).eval (x 0+(p₁₁:ℝ)*x 2) (x 1+(p₁₂:ℝ)*x 2)+c_z*x 2^2))
   (hB_eq:EquivTo3 fB (fun x=>c_Q*(⟨a,0,3*a⟩ : QForm2).eval (x 0+(p₂₁:ℝ)*x 2) (x 1+(p₂₂:ℝ)*x 2)+c_z*x 2^2))
   (hshifts :
     (∃ z₁₁ z₁₂ z₂₁ z₂₂:ℤ,(p₁₁:ℝ)=z₁₁∧(p₁₂:ℝ)=z₁₂∧(p₂₁:ℝ)=z₂₁∧(p₂₂:ℝ)=z₂₂) ∨
     (∃(s₁ s₂:ℤ) (k₁₁ k₁₂ k₂₁ k₂₂:ℤ),(s₁=1∨s₁ = -1)∧(s₂=1∨s₂ = -1) ∧
       (p₁₁:ℝ)=(k₁₁:ℝ)+(s₁:ℝ)*(-1/3:ℝ) ∧
       (p₁₂:ℝ)=(k₁₂:ℝ)+(s₁:ℝ)*(-1/3:ℝ) ∧
       (p₂₁:ℝ)=(k₂₁:ℝ) ∧
       (p₂₂:ℝ)=(k₂₂:ℝ)+(s₂:ℝ)*(-1/3:ℝ))) :
   ∃ c d:ℝ,∃ F G:(Fin 3→ ℝ)→ ℝ,
     ((F=hexF3 c d∧G=hexG3 c d)∨(F=rhoF3 c d∧G=rhoG3 c d)) ∧
     EquivTo3 fA F∧EquivTo3 fB G:=by
 rcases hshifts with ⟨z₁₁,z₁₂,z₂₁,z₂₂,hp11,hp12,hp21,hp22⟩ |
                     ⟨s₁,s₂,k₁₁,k₁₂,k₂₁,k₂₂,hs1,hs2,hp11,hp12,hp21,hp22⟩
 ·
   refine ⟨c_Q*a,c_z,hexF3 (c_Q*a) c_z,hexG3 (c_Q*a) c_z,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
   · let UA:Matrix (Fin 3) (Fin 3) ℤ:=![![1,0,-z₁₁],![0,-1,-z₁₂],![0,0,1]]
     refine equivTo3_trans hA_eq ⟨UA,?_,fun x=>?_⟩
     · have:UA.det = -1:=by rw [Matrix.det_fin_three];simp [UA]
       rw [this];exact isUnit_one.neg
     · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
       simp [UA,hexF3,QForm2.eval,hp11,hp12];ring
   · let UB:Matrix (Fin 3) (Fin 3) ℤ:=![![1,0,-z₂₁],![0,1,-z₂₂],![0,0,1]]
     refine equivTo3_trans hB_eq ⟨UB,?_,fun x=>?_⟩
     · have:UB.det=1:=by rw [Matrix.det_fin_three];simp [UB]
       rw [this];exact isUnit_one
     · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
       simp [UB,hexG3,QForm2.eval,hp21,hp22];ring
 ·
   refine ⟨c_Q*a/3,c_z,rhoF3 (c_Q*a/3) c_z,rhoG3 (c_Q*a/3) c_z,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
   · let f_std:(Fin 3→ ℝ)→ ℝ:=fun x =>
       c_Q*a*((x 0 - x 2/3)^2+(x 0 - x 2/3)*(x 1 - x 2/3)+(x 1 - x 2/3)^2)+c_z*x 2^2
     have h1:EquivTo3 fA f_std:=by
       let UA:Matrix (Fin 3) (Fin 3) ℤ:=![![1,0,-k₁₁*s₁],![0,1,-k₁₂*s₁],![0,0,s₁]]
       refine equivTo3_trans hA_eq ⟨UA,?_,fun x=>?_⟩
       · have hd:UA.det=s₁:=by rw [Matrix.det_fin_three];simp [UA]
         rw [hd];rcases hs1 with rfl | rfl<;>[exact isUnit_one;exact isUnit_one.neg]
       · have h0:((UA.map (Int.cast:ℤ→ ℝ)).mulVec x) 0+(p₁₁:ℝ)*((UA.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
             x 0 - x 2/3:=by
           simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
           simp [UA,hp11];rcases hs1 with rfl | rfl<;>push_cast<;>ring
         have h1':((UA.map (Int.cast:ℤ→ ℝ)).mulVec x) 1+(p₁₂:ℝ)*((UA.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
             x 1 - x 2/3:=by
           simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
           simp [UA,hp12];rcases hs1 with rfl | rfl<;>push_cast<;>ring
         have h2:(((UA.map (Int.cast:ℤ→ ℝ)).mulVec x) 2)^2=x 2^2:=by
           simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
           simp [UA];rcases hs1 with rfl | rfl<;>push_cast<;>ring
         dsimp only [f_std];rw [h0,h1',h2];simp [QForm2.eval];ring
     have h2:EquivTo3 (rhoF3 (c_Q*a/3) c_z) f_std:=by
       let UF:Matrix (Fin 3) (Fin 3) ℤ:=![![-1,-2,1],![1,-1,0],![0,1,0]]
       refine ⟨UF,?_,fun x=>?_⟩
       · have:UF.det=1:=by rw [Matrix.det_fin_three];simp [UF]
         rw [this];exact isUnit_one
       · simp only [rhoF3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
         simp [f_std,UF];ring
     exact equivTo3_trans h1 (equivTo3_symm h2)
   · let g_std:(Fin 3→ ℝ)→ ℝ:=fun x =>
       c_Q*a*(x 0^2+3*(x 1 - x 2/3)^2)+c_z*x 2^2
     have h1:EquivTo3 fB g_std:=by
       let UB:Matrix (Fin 3) (Fin 3) ℤ:=![![1,0,-k₂₁*s₂],![0,1,-k₂₂*s₂],![0,0,s₂]]
       refine equivTo3_trans hB_eq ⟨UB,?_,fun x=>?_⟩
       · have hd:UB.det=s₂:=by rw [Matrix.det_fin_three];simp [UB]
         rw [hd];rcases hs2 with rfl | rfl<;>[exact isUnit_one;exact isUnit_one.neg]
       · have h0:((UB.map (Int.cast:ℤ→ ℝ)).mulVec x) 0+(p₂₁:ℝ)*((UB.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
             x 0:=by
           simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
           simp [UB,hp21];rcases hs2 with rfl | rfl<;>push_cast<;>ring
         have h1':((UB.map (Int.cast:ℤ→ ℝ)).mulVec x) 1+(p₂₂:ℝ)*((UB.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
             x 1 - x 2/3:=by
           simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
           simp [UB,hp22];rcases hs2 with rfl | rfl<;>push_cast<;>ring
         have h2:(((UB.map (Int.cast:ℤ→ ℝ)).mulVec x) 2)^2=x 2^2:=by
           simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
           simp [UB];rcases hs2 with rfl | rfl<;>push_cast<;>ring
         dsimp only [g_std];rw [h0,h1',h2];simp [QForm2.eval];ring
     have h2:EquivTo3 (rhoG3 (c_Q*a/3) c_z) g_std:=by
       let UG:Matrix (Fin 3) (Fin 3) ℤ:=![![0,-3,1],![1,0,0],![0,1,0]]
       refine ⟨UG,?_,fun x=>?_⟩
       · have:UG.det=1:=by rw [Matrix.det_fin_three];simp [UG]
         rw [this];exact isUnit_one
       · simp only [rhoG3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
         simp [g_std,UG];ring
     exact equivTo3_trans h1 (equivTo3_symm h2)
lemma form3_add (M N:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ) :
   form3 (M+N) x=form3 M x+form3 N x:=by
 simp only [form3,Matrix.add_apply]
 simp only [add_mul,Finset.sum_add_distrib]
lemma form3_smul (c:ℝ) (M:Matrix (Fin 3) (Fin 3) ℝ) (x:Fin 3→ ℝ) :
   form3 (c•M) x=c*form3 M x:=by
 simp only [form3,Matrix.smul_apply,smul_eq_mul]
 rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _=>?_
 rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>?_;ring
lemma form3Q_cast (Q:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ) :
   ((form3Q Q v:ℚ):ℝ)=form3 (castM Q) (fun i=>(v i:ℝ)):=by
 simp [form3Q,form3,castM]
lemma form3Q_add (Q₁ Q₂:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ) :
   form3Q (Q₁+Q₂) v=form3Q Q₁ v+form3Q Q₂ v:=by
 simp only [form3Q,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
lemma form3Q_smul (c:ℚ) (Q:Matrix (Fin 3) (Fin 3) ℚ) (v:Fin 3→ ℤ) :
   form3Q (c•Q) v=c*form3Q Q v:=by
 simp only [form3Q,Matrix.smul_apply,smul_eq_mul]
 rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _=>?_
 rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>?_;ring
lemma castM_add (Q₁ Q₂:Matrix (Fin 3) (Fin 3) ℚ):castM (Q₁+Q₂)=castM Q₁+castM Q₂:=by
 ext i j;simp [castM]
lemma castM_smul (c:ℚ) (Q:Matrix (Fin 3) (Fin 3) ℚ) :
   castM (c•Q)=(c:ℝ)•castM Q:=by
 ext i j;simp [castM]
lemma castM_mul_congr (U:Matrix (Fin 3) (Fin 3) ℤ) (Q:Matrix (Fin 3) (Fin 3) ℚ) :
   let UQ:Matrix (Fin 3) (Fin 3) ℚ:=U.map (Int.cast:ℤ→ ℚ)
   let Q':Matrix (Fin 3) (Fin 3) ℚ:=UQ.transpose*Q*UQ
   (∀ x:Fin 3→ ℝ,form3 (castM Q') x=form3 (castM Q) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x)) ∧
   (∀ v:Fin 3→ ℤ,form3Q Q' v=form3Q Q (U.mulVec v)):=by
 intro UQ Q'
 have h1 : ∀ x:Fin 3→ ℝ,form3 (castM Q') x=form3 (castM Q) ((U.map (Int.cast:ℤ→ ℝ)).mulVec x):=by
   intro x
   simp only [form3,castM,Q',UQ,Matrix.map_apply,Matrix.mul_apply,Matrix.transpose_apply,
     Matrix.mulVec,dotProduct,Fin.sum_univ_three]
   push_cast;ring
 have h2 : ∀ v:Fin 3→ ℤ,form3Q Q' v=form3Q Q (U.mulVec v):=by
   intro v
   have hR:=h1 (fun i=>(v i:ℝ))
   rw [← form3Q_cast] at hR
   have hv:(U.map (Int.cast:ℤ→ ℝ)).mulVec (fun i=>(v i:ℝ)) =
       fun i=>((U.mulVec v i:ℤ):ℝ):=by
     ext i;simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
   rw [hv,← form3Q_cast] at hR
   exact Rat.cast_injective hR
 exact ⟨h1,h2⟩
set_option maxHeartbeats 1200000 in
theorem repeated_pencil_classification
   (A B:Matrix (Fin 3) (Fin 3) ℝ) (_hA:IsPD3 A) (_hB:IsPD3 B)
   (hnotequiv : ¬ EquivTo3 (form3 A) (form3 B))
   (M₀ M₁ N₀ N₁:Matrix (Fin 3) (Fin 3) ℚ)
   (hM₀:IsPD3 (castM M₀)) (hM₁:M₁.IsSymm) (hN₀:IsPD3 (castM N₀)) (hN₁:N₁.IsSymm)
   (β₀ β₁:ℝ)
   (hA_eq:A = β₀•castM M₀ + β₁•castM M₁)
   (hB_eq:B = β₀•castM N₀ + β₁•castM N₁)
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ)
   (hl01:l 0=l 1) (hl12:l 1< l 2)
   (hm01:m 0=m 1) (hm0:m 0=l 0) (hm2:m 2=l 2)
   (hA1 : ∀ x,form3 (castM M₀) x=(X x 0)^2+(X x 1)^2+(X x 2)^2)
   (hA2 : ∀ x,form3 (castM M₁) x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2)
   (hB1 : ∀ x,form3 (castM N₀) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2)
   (hB2 : ∀ x,form3 (castM N₁) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2)
   (hAB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     form3Q N₀ w=form3Q M₀ v∧form3Q N₁ w=form3Q M₁ v)
   (hBA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     form3Q M₀ v=form3Q N₀ w∧form3Q M₁ v=form3Q N₁ w)
   (hrep_rat : ∃ r_q s_q:ℚ,l 0=(r_q:ℝ)∧l 2=(s_q:ℝ)) (deps:R2Deps) :
   ∃ c d:ℝ,∃ F G:(Fin 3→ ℝ)→ ℝ,
     ((F=hexF3 c d∧G=hexG3 c d)∨(F=rhoF3 c d∧G=rhoG3 c d)) ∧
     ((EquivTo3 (form3 A) F∧EquivTo3 (form3 B) G) ∨
      (EquivTo3 (form3 A) G∧EquivTo3 (form3 B) F)):=by
 have hrank1:=deps.hrank1;have hgauss:=deps.hgauss;have hwatson:=deps.hwatson
 obtain ⟨r_q,s_q,hr_eq,hs_eq⟩:=hrep_rat
 have hM₀_sym:M₀.IsSymm:=by
   ext i j;have h:=congrFun (congrFun hM₀.1.eq i) j
   simp only [Matrix.transpose_apply,castM,Matrix.map_apply] at h;exact Rat.cast_injective h
 have hN₀_sym:N₀.IsSymm:=by
   ext i j;have h:=congrFun (congrFun hN₀.1.eq i) j
   simp only [Matrix.transpose_apply,castM,Matrix.map_apply] at h;exact Rat.cast_injective h
 let H_A:Matrix (Fin 3) (Fin 3) ℚ:=M₁ - r_q•M₀
 let H_B:Matrix (Fin 3) (Fin 3) ℚ:=N₁ - r_q•N₀
 have hHA_sym:H_A.IsSymm:=by
   ext i j;simp [H_A,hM₁.apply,hM₀_sym.apply]
 have hHB_sym:H_B.IsSymm:=by
   ext i j;simp [H_B,hN₁.apply,hN₀_sym.apply]
 have hHA_eval : ∀ x:Fin 3→ ℝ,form3 (castM H_A) x=(l 2 - l 0)*(X x 2)^2:=by
   intro x
   have h1:castM H_A=castM M₁+(-r_q:ℝ)•castM M₀:=by
     ext i j;simp [H_A,castM];ring
   rw [h1,form3_add,form3_smul,hA1,hA2,← hl01,← hr_eq];ring
 have hHB_eval : ∀ x:Fin 3→ ℝ,form3 (castM H_B) x=(l 2 - l 0)*(Y x 2)^2:=by
   intro x
   have h1:castM H_B=castM N₁+(-r_q:ℝ)•castM N₀:=by
     ext i j;simp [H_B,castM];ring
   rw [h1,form3_add,form3_smul,hB1,hB2,← hm01,hm0,hm2,← hr_eq];ring
 have hdiff_pos:0< l 2 - l 0:=by linarith
 obtain ⟨iA,hiA_pos,hHA_sq,_⟩:=hrank1 H_A hHA_sym X hdiff_pos hHA_eval
 obtain ⟨iB,hiB_pos,hHB_sq,_⟩:=hrank1 H_B hHB_sym Y hdiff_pos hHB_eval
 have hHA_prim_in : ∀ x:Fin 3→ ℝ,form3 (castM H_A) x =
     ((H_A iA iA)⁻¹ : ℚ)*(∑ j:Fin 3,(H_A iA j:ℝ)*x j)^2:=by
   intro x;rw [hHA_sq x];push_cast;ring
 have hHB_prim_in : ∀ x:Fin 3→ ℝ,form3 (castM H_B) x =
     ((H_B iB iB)⁻¹ : ℚ)*(∑ j:Fin 3,(H_B iB j:ℝ)*x j)^2:=by
   intro x;rw [hHB_sq x];push_cast;ring
 obtain ⟨L_A,α_A,hLA_prim,hαA_pos,hHA_L⟩ :=
   primitive_of_rat_vec (fun j=>H_A iA j) ⟨iA,hiA_pos.ne'⟩ (inv_pos.mpr hiA_pos)
 obtain ⟨L_B,α_B,hLB_prim,hαB_pos,hHB_L⟩ :=
   primitive_of_rat_vec (fun j=>H_B iB j) ⟨iB,hiB_pos.ne'⟩ (inv_pos.mpr hiB_pos)
 obtain ⟨U_A,hUA_det,hUA_L⟩:=exists_sl3z_row L_A hLA_prim
 obtain ⟨U_B,hUB_det,hUB_L⟩:=exists_sl3z_row L_B hLB_prim
 have hUA_unit:IsUnit U_A.det:=by rw [hUA_det];exact isUnit_one
 have hUB_unit:IsUnit U_B.det:=by rw [hUB_det];exact isUnit_one
 obtain ⟨V_A,hVA_unit,hUAVA,hVAUA⟩:=int_mat_inv_of_unit hUA_unit
 obtain ⟨V_B,hVB_unit,hUBVB,hVBUB⟩:=int_mat_inv_of_unit hUB_unit
 let UAQ:Matrix (Fin 3) (Fin 3) ℚ:=U_A.map (Int.cast:ℤ→ ℚ)
 let UBQ:Matrix (Fin 3) (Fin 3) ℚ:=U_B.map (Int.cast:ℤ→ ℚ)
 let M₀':Matrix (Fin 3) (Fin 3) ℚ:=UAQ.transpose*M₀*UAQ
 let N₀':Matrix (Fin 3) (Fin 3) ℚ:=UBQ.transpose*N₀*UBQ
 have hM₀'_ev:=(castM_mul_congr U_A M₀).1
 have hM₀'_evQ:=(castM_mul_congr U_A M₀).2
 have hN₀'_ev:=(castM_mul_congr U_B N₀).1
 have hN₀'_evQ:=(castM_mul_congr U_B N₀).2
 have hHA_U : ∀ x:Fin 3→ ℝ,
     form3 (castM H_A) ((U_A.map (Int.cast:ℤ→ ℝ)).mulVec x)=(α_A:ℝ)*(x 2)^2:=by
   intro x;rw [hHA_prim_in,hHA_L,hUA_L x]
 have hHB_U : ∀ x:Fin 3→ ℝ,
     form3 (castM H_B) ((U_B.map (Int.cast:ℤ→ ℝ)).mulVec x)=(α_B:ℝ)*(x 2)^2:=by
   intro x;rw [hHB_prim_in,hHB_L,hUB_L x]
 have hHA_UQ : ∀ v:Fin 3→ ℤ,form3Q H_A (U_A.mulVec v) = α_A*(v 2:ℚ)^2:=by
   intro v
   have hR:=hHA_U (fun i=>(v i:ℝ))
   have hv:(U_A.map (Int.cast:ℤ→ ℝ)).mulVec (fun i=>(v i:ℝ)) =
       fun i=>((U_A.mulVec v i:ℤ):ℝ):=by
     ext i;simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
   rw [hv,← form3Q_cast] at hR
   exact @Rat.cast_injective ℝ _ _ _ _ (by rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast];exact hR)
 have hHB_UQ : ∀ v:Fin 3→ ℤ,form3Q H_B (U_B.mulVec v) = α_B*(v 2:ℚ)^2:=by
   intro v
   have hR:=hHB_U (fun i=>(v i:ℝ))
   have hv:(U_B.map (Int.cast:ℤ→ ℝ)).mulVec (fun i=>(v i:ℝ)) =
       fun i=>((U_B.mulVec v i:ℤ):ℝ):=by
     ext i;simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
   rw [hv,← form3Q_cast] at hR
   exact @Rat.cast_injective ℝ _ _ _ _ (by rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast];exact hR)
 have hUA_nz : ∀ v:Fin 3→ ℤ,v≠0→ U_A.mulVec v≠0:=fun v hv h =>
   hv (by rw [← Matrix.one_mulVec v,← hVAUA,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero])
 have hUB_nz : ∀ v:Fin 3→ ℤ,v≠0→ U_B.mulVec v≠0:=fun v hv h =>
   hv (by rw [← Matrix.one_mulVec v,← hVBUB,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero])
 have hHA_Q_sub : ∀ v:Fin 3→ ℤ,form3Q H_A v=form3Q M₁ v - r_q*form3Q M₀ v:=by
   intro v
   have h1:H_A=M₁+(-r_q)•M₀:=by ext i j;simp [H_A];ring
   rw [h1,form3Q_add,form3Q_smul];ring
 have hHB_Q_sub : ∀ v:Fin 3→ ℤ,form3Q H_B v=form3Q N₁ v - r_q*form3Q N₀ v:=by
   intro v
   have h1:H_B=N₁+(-r_q)•N₀:=by ext i j;simp [H_B];ring
   rw [h1,form3Q_add,form3Q_smul];ring
 have hα_eq : α_A = α_B:=by
   have hle1 : α_B≤ α_A:=by
     have hv0:U_A.mulVec ![0,0,1]≠0:=hUA_nz ![0,0,1] (by intro h;have:=congrFun h 2;simp at this)
     obtain ⟨w0,_,hM0,hM1⟩:=hAB (U_A.mulVec ![0,0,1]) hv0
     let u:=V_B.mulVec w0
     have hwu:U_B.mulVec u=w0:=by simp only [u,Matrix.mulVec_mulVec,hUBVB,Matrix.one_mulVec]
     have hH:form3Q H_B (U_B.mulVec u)=form3Q H_A (U_A.mulVec ![0,0,1]):=by
       rw [hwu,hHB_Q_sub,hHA_Q_sub,hM0,hM1]
     rw [hHB_UQ,hHA_UQ] at hH;simp at hH
     have hu2_ne:u 2≠0:=by intro h;rw [h] at hH;simp at hH;linarith
     have hu2_ge:(1:ℚ)≤ (u 2:ℚ)^2:=by
       have h1:(1:ℤ)≤ (u 2)^2:=by rcases lt_or_gt_of_ne hu2_ne with h | h<;>nlinarith
       exact_mod_cast h1
     nlinarith
   have hle2 : α_A≤ α_B:=by
     have hw0:U_B.mulVec ![0,0,1]≠0:=hUB_nz ![0,0,1] (by intro h;have:=congrFun h 2;simp at this)
     obtain ⟨v0,_,hN0,hN1⟩:=hBA (U_B.mulVec ![0,0,1]) hw0
     let u:=V_A.mulVec v0
     have hvu:U_A.mulVec u=v0:=by simp only [u,Matrix.mulVec_mulVec,hUAVA,Matrix.one_mulVec]
     have hH:form3Q H_A (U_A.mulVec u)=form3Q H_B (U_B.mulVec ![0,0,1]):=by
       rw [hvu,hHA_Q_sub,hHB_Q_sub,hN0,hN1]
     rw [hHA_UQ,hHB_UQ] at hH;simp at hH
     have hu2_ne:u 2≠0:=by intro h;rw [h] at hH;simp at hH;linarith
     have hu2_ge:(1:ℚ)≤ (u 2:ℚ)^2:=by
       have h1:(1:ℤ)≤ (u 2)^2:=by rcases lt_or_gt_of_ne hu2_ne with h | h<;>nlinarith
       exact_mod_cast h1
     nlinarith
   linarith
 have hM₀'_fib : ∀ k:ℤ,
     {val:ℝ | ∃ x y:ℤ,form3 (castM M₀') ![(x:ℝ),(y:ℝ),(k:ℝ)]=val} =
     {val:ℝ | ∃ x y:ℤ,form3 (castM N₀') ![(x:ℝ),(y:ℝ),(k:ℝ)]=val}:=by
   intro k;ext val;constructor
   · rintro ⟨x,y,rfl⟩
     by_cases hzero:(![x,y,k]:Fin 3→ ℤ)=0
     · have hk0:k=0:=by have:=congrFun hzero 2;simpa using this
       have hx0:x=0:=by have:=congrFun hzero 0;simpa using this
       have hy0:y=0:=by have:=congrFun hzero 1;simpa using this
       refine ⟨0,0,?_⟩;subst hk0 hx0 hy0;simp [form3,Fin.sum_univ_three]
     · obtain ⟨w,_,hM0,hM1⟩:=hAB (U_A.mulVec ![x,y,k]) (hUA_nz _ hzero)
       let u:=V_B.mulVec w
       have hwu:U_B.mulVec u=w:=by simp only [u,Matrix.mulVec_mulVec,hUBVB,Matrix.one_mulVec]
       have hH:form3Q H_B (U_B.mulVec u)=form3Q H_A (U_A.mulVec ![x,y,k]):=by
         rw [hwu,hHB_Q_sub,hHA_Q_sub,hM0,hM1]
       rw [hHB_UQ,hHA_UQ,hα_eq] at hH
       have hsq:(u 2:ℚ)^2=(k:ℚ)^2:=by
         have hne : α_B≠0:=hαB_pos.ne'
         exact mul_left_cancel₀ hne (by simpa using hH)
       have hu2:u 2=k∨u 2 = -k:=by
         have hZ:(u 2)^2=k^2:=by exact_mod_cast hsq
         exact sq_eq_sq_iff_eq_or_eq_neg.mp hZ
       have hval_u:form3 (castM N₀') (fun i=>(u i:ℝ)) =
           form3 (castM M₀') ![(x:ℝ),(y:ℝ),(k:ℝ)]:=by
         have hQ:form3Q N₀' u=form3Q M₀' ![x,y,k]:=by
           rw [hN₀'_evQ,hM₀'_evQ,hwu,hM0]
         have hR:=congrArg (Rat.cast:ℚ→ ℝ) hQ
         rw [form3Q_cast,form3Q_cast] at hR
         convert hR using 2;ext i;fin_cases i<;>rfl
       rcases hu2 with hk_eq | hk_neg
       · refine ⟨u 0,u 1,?_⟩
         rw [← hval_u];congr 1;ext i;fin_cases i<;>simp [hk_eq]
       · refine ⟨-u 0,-u 1,?_⟩
         have hneg:form3 (castM N₀') ![(↑(-u 0):ℝ),(↑(-u 1):ℝ),(k:ℝ)] =
             form3 (castM N₀') (fun i=>-(u i:ℝ)):=by
           congr 1;ext i;fin_cases i<;>simp [hk_neg]
         rw [hneg]
         have hsym_neg:form3 (castM N₀') (fun i=>-(u i:ℝ))=form3 (castM N₀') (fun i=>(u i:ℝ)):=by
           simp only [form3];refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
         rw [hsym_neg,hval_u]
   · rintro ⟨x,y,rfl⟩
     by_cases hzero:(![x,y,k]:Fin 3→ ℤ)=0
     · have hk0:k=0:=by have:=congrFun hzero 2;simpa using this
       have hx0:x=0:=by have:=congrFun hzero 0;simpa using this
       have hy0:y=0:=by have:=congrFun hzero 1;simpa using this
       refine ⟨0,0,?_⟩;subst hk0 hx0 hy0;simp [form3,Fin.sum_univ_three]
     · obtain ⟨v,_,hN0,hN1⟩:=hBA (U_B.mulVec ![x,y,k]) (hUB_nz _ hzero)
       let u:=V_A.mulVec v
       have hvu:U_A.mulVec u=v:=by simp only [u,Matrix.mulVec_mulVec,hUAVA,Matrix.one_mulVec]
       have hH:form3Q H_A (U_A.mulVec u)=form3Q H_B (U_B.mulVec ![x,y,k]):=by
         rw [hvu,hHA_Q_sub,hHB_Q_sub,hN0,hN1]
       rw [hHA_UQ,hHB_UQ,hα_eq] at hH
       have hsq:(u 2:ℚ)^2=(k:ℚ)^2:=by
         have hne : α_B≠0:=hαB_pos.ne'
         exact mul_left_cancel₀ hne (by simpa using hH)
       have hu2:u 2=k∨u 2 = -k:=by
         have hZ:(u 2)^2=k^2:=by exact_mod_cast hsq
         exact sq_eq_sq_iff_eq_or_eq_neg.mp hZ
       have hval_u:form3 (castM M₀') (fun i=>(u i:ℝ)) =
           form3 (castM N₀') ![(x:ℝ),(y:ℝ),(k:ℝ)]:=by
         have hQ:form3Q M₀' u=form3Q N₀' ![x,y,k]:=by
           rw [hM₀'_evQ,hN₀'_evQ,hvu,hN0]
         have hR:=congrArg (Rat.cast:ℚ→ ℝ) hQ
         rw [form3Q_cast,form3Q_cast] at hR
         convert hR using 2;ext i;fin_cases i<;>rfl
       rcases hu2 with hk_eq | hk_neg
       · refine ⟨u 0,u 1,?_⟩
         rw [← hval_u];congr 1;ext i;fin_cases i<;>simp [hk_eq]
       · refine ⟨-u 0,-u 1,?_⟩
         have hneg:form3 (castM M₀') ![(↑(-u 0):ℝ),(↑(-u 1):ℝ),(k:ℝ)] =
             form3 (castM M₀') (fun i=>-(u i:ℝ)):=by
           congr 1;ext i;fin_cases i<;>simp [hk_neg]
         rw [hneg]
         have hsym_neg:form3 (castM M₀') (fun i=>-(u i:ℝ))=form3 (castM M₀') (fun i=>(u i:ℝ)):=by
           simp only [form3];refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
         rw [hsym_neg,hval_u]
 have hM₀'_pd:IsPD3 (castM M₀'):=by
   refine ⟨?_,fun x hx=>?_⟩
   · ext i j;simp only [Matrix.transpose_apply,castM,Matrix.map_apply]
     have hsym:M₀'.IsSymm:=by
       simp only [M₀',Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_transpose,
         hM₀_sym.eq,Matrix.mul_assoc]
     exact congrArg (Rat.cast:ℚ→ ℝ) (hsym.apply i j)
   · rw [hM₀'_ev]
     apply hM₀.2
     intro h0
     apply hx
     have hVA:(V_A.map (Int.cast:ℤ→ ℝ)).mulVec ((U_A.map (Int.cast:ℤ→ ℝ)).mulVec x)=x:=by
       rw [Matrix.mulVec_mulVec,← int_mat_cast_mul,hVAUA]
       have h1:(1:Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast:ℤ→ ℝ)=1:=by
         ext i j;by_cases h:i=j<;>simp [Matrix.one_apply,h]
       rw [h1,Matrix.one_mulVec]
     rw [← hVA,h0,Matrix.mulVec_zero]
 have hN₀'_pd:IsPD3 (castM N₀'):=by
   refine ⟨?_,fun x hx=>?_⟩
   · ext i j;simp only [Matrix.transpose_apply,castM,Matrix.map_apply]
     have hsym:N₀'.IsSymm:=by
       simp only [N₀',Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_transpose,
         hN₀_sym.eq,Matrix.mul_assoc]
     exact congrArg (Rat.cast:ℚ→ ℝ) (hsym.apply i j)
   · rw [hN₀'_ev]
     apply hN₀.2
     intro h0
     apply hx
     have hVB:(V_B.map (Int.cast:ℤ→ ℝ)).mulVec ((U_B.map (Int.cast:ℤ→ ℝ)).mulVec x)=x:=by
       rw [Matrix.mulVec_mulVec,← int_mat_cast_mul,hVBUB]
       have h1:(1:Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast:ℤ→ ℝ)=1:=by
         ext i j;by_cases h:i=j<;>simp [Matrix.one_apply,h]
       rw [h1,Matrix.one_mulVec]
     rw [← hVB,h0,Matrix.mulVec_zero]
 obtain ⟨Q₁,p₁₁,p₁₂,γ₁,hQ1_pd,_,_,hM₀'_sq⟩:=complete_square_3d M₀' hM₀'_pd
 obtain ⟨Q₂,p₂₁,p₂₂,γ₂,hQ2_pd,_,_,hN₀'_sq⟩:=complete_square_3d N₀' hN₀'_pd
 have hγ_eq:(γ₁:ℝ)=(γ₂:ℝ):=by
   let D:ℕ:=p₁₁.den*p₁₂.den*p₂₁.den*p₂₂.den
   have hD_pos:0< D:=by positivity
   have hDR_pos:(0:ℝ)< (D:ℝ):=Nat.cast_pos.mpr hD_pos
   have hrat_mul : ∀ q:ℚ,q.den∣ D→ ∃ z:ℤ,(D:ℝ)*(q:ℝ)=(z:ℝ):=fun q ⟨t,ht⟩=>by
     refine ⟨q.num*(t:ℤ),?_⟩
     have h1:(q.num:ℚ)=q*(q.den:ℚ):=(div_eq_iff (Nat.cast_ne_zero.mpr q.den_pos.ne')).mp (Rat.num_div_den q)
     have h2:(D:ℚ)*q=(q.num*(t:ℤ):ℚ):=by
       rw [ht];push_cast;linear_combination -(t:ℚ)*h1
     exact_mod_cast h2
   obtain ⟨z11,hz11⟩:=hrat_mul p₁₁ ⟨p₁₂.den*p₂₁.den*p₂₂.den,by dsimp [D];ring⟩
   obtain ⟨z12,hz12⟩:=hrat_mul p₁₂ ⟨p₁₁.den*p₂₁.den*p₂₂.den,by dsimp [D];ring⟩
   obtain ⟨z21,hz21⟩:=hrat_mul p₂₁ ⟨p₁₁.den*p₁₂.den*p₂₂.den,by dsimp [D];ring⟩
   obtain ⟨z22,hz22⟩:=hrat_mul p₂₂ ⟨p₁₁.den*p₁₂.den*p₂₁.den,by dsimp [D];ring⟩
   have hmem1:(γ₁:ℝ)*(D:ℝ)^2 ∈
       {val:ℝ | ∃ x y:ℤ,form3 (castM N₀') ![(x:ℝ),(y:ℝ),((D:ℤ):ℝ)]=val}:=by
     rw [← hM₀'_fib (D:ℤ)]
     refine ⟨-z11,-z12,?_⟩
     rw [hM₀'_sq];simp [QForm2.eval,mul_comm (p₁₁:ℝ),mul_comm (p₁₂:ℝ),hz11,hz12]
   obtain ⟨x',y',hxy'⟩:=hmem1
   rw [hN₀'_sq] at hxy'
   have hxy'':Q₂.eval ((x':ℝ)+(p₂₁:ℝ)*(D:ℝ)) ((y':ℝ)+(p₂₂:ℝ)*(D:ℝ)) +
       (γ₂:ℝ)*(D:ℝ)^2=(γ₁:ℝ)*(D:ℝ)^2:=by simpa using hxy'
   have hle1:(γ₂:ℝ)*(D:ℝ)^2≤ (γ₁:ℝ)*(D:ℝ)^2:=by
     have hnn:=QForm2.nonneg_of_pd hQ2_pd ((x':ℝ)+(p₂₁:ℝ)*(D:ℝ)) ((y':ℝ)+(p₂₂:ℝ)*(D:ℝ))
     linarith
   have hmem2:(γ₂:ℝ)*(D:ℝ)^2 ∈
       {val:ℝ | ∃ x y:ℤ,form3 (castM M₀') ![(x:ℝ),(y:ℝ),((D:ℤ):ℝ)]=val}:=by
     rw [hM₀'_fib (D:ℤ)]
     refine ⟨-z21,-z22,?_⟩
     rw [hN₀'_sq];simp [QForm2.eval,mul_comm (p₂₁:ℝ),mul_comm (p₂₂:ℝ),hz21,hz22]
   obtain ⟨x'',y'',hxy2⟩:=hmem2
   rw [hM₀'_sq] at hxy2
   have hxy2':Q₁.eval ((x'':ℝ)+(p₁₁:ℝ)*(D:ℝ)) ((y'':ℝ)+(p₁₂:ℝ)*(D:ℝ)) +
       (γ₁:ℝ)*(D:ℝ)^2=(γ₂:ℝ)*(D:ℝ)^2:=by simpa using hxy2
   have hle2:(γ₁:ℝ)*(D:ℝ)^2≤ (γ₂:ℝ)*(D:ℝ)^2:=by
     have hnn:=QForm2.nonneg_of_pd hQ1_pd ((x'':ℝ)+(p₁₁:ℝ)*(D:ℝ)) ((y'':ℝ)+(p₁₂:ℝ)*(D:ℝ))
     linarith
   have hsq_pos:(0:ℝ)< (D:ℝ)^2:=by positivity
   nlinarith
 have hQ_fib : ∀ k:ℤ,
     {val:ℝ | ∃ x y:ℤ,Q₁.eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))=val} =
     {val:ℝ | ∃ x y:ℤ,Q₂.eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))=val}:=by
   intro k;ext val;constructor
   · rintro ⟨x,y,rfl⟩
     have hmem:Q₁.eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))+(γ₁:ℝ)*(k:ℝ)^2 ∈
         {v:ℝ | ∃ x y:ℤ,form3 (castM N₀') ![(x:ℝ),(y:ℝ),(k:ℝ)]=v}:=by
       rw [← hM₀'_fib k]
       exact ⟨x,y,by rw [hM₀'_sq];simp [mul_comm]⟩
     obtain ⟨x',y',hxy'⟩:=hmem
     rw [hN₀'_sq] at hxy'
     have hxy1:Q₂.eval ((x':ℝ)+(k:ℝ)*(p₂₁:ℝ)) ((y':ℝ)+(k:ℝ)*(p₂₂:ℝ)) +
         (γ₂:ℝ)*(k:ℝ)^2 =
         Q₁.eval ((x:ℝ)+(k:ℝ)*(p₁₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₁₂:ℝ))+(γ₁:ℝ)*(k:ℝ)^2:=by
       simpa [mul_comm (p₂₁:ℝ),mul_comm (p₂₂:ℝ)] using hxy'
     exact ⟨x',y',by rw [hγ_eq] at hxy1;linarith⟩
   · rintro ⟨x,y,rfl⟩
     have hmem:Q₂.eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))+(γ₂:ℝ)*(k:ℝ)^2 ∈
         {v:ℝ | ∃ x y:ℤ,form3 (castM M₀') ![(x:ℝ),(y:ℝ),(k:ℝ)]=v}:=by
       rw [hM₀'_fib k]
       exact ⟨x,y,by rw [hN₀'_sq];simp [mul_comm]⟩
     obtain ⟨x',y',hxy'⟩:=hmem
     rw [hM₀'_sq] at hxy'
     have hxy1:Q₁.eval ((x':ℝ)+(k:ℝ)*(p₁₁:ℝ)) ((y':ℝ)+(k:ℝ)*(p₁₂:ℝ)) +
         (γ₁:ℝ)*(k:ℝ)^2 =
         Q₂.eval ((x:ℝ)+(k:ℝ)*(p₂₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂₂:ℝ))+(γ₂:ℝ)*(k:ℝ)^2:=by
       simpa [mul_comm (p₁₁:ℝ),mul_comm (p₁₂:ℝ)] using hxy'
     exact ⟨x',y',by rw [← hγ_eq] at hxy1;linarith⟩
 let c_Q:ℝ:=β₀ + β₁*(r_q:ℝ)
 let c_z:ℝ:=c_Q*(γ₁:ℝ) + β₁*(α_A:ℝ)
 have hA_U : ∀ x:Fin 3→ ℝ,
     form3 A ((U_A.map (Int.cast:ℤ→ ℝ)).mulVec x) =
       c_Q*Q₁.eval (x 0+(p₁₁:ℝ)*x 2) (x 1+(p₁₂:ℝ)*x 2)+c_z*(x 2)^2:=by
   intro x
   have hA_dec:A=c_Q•castM M₀ + β₁•castM H_A:=by
     rw [hA_eq];ext i j;simp [c_Q,H_A,castM];ring
   rw [hA_dec,form3_add,form3_smul,form3_smul,← hM₀'_ev x,hM₀'_sq x,hHA_U x]
   dsimp [c_z];ring
 have hB_U : ∀ x:Fin 3→ ℝ,
     form3 B ((U_B.map (Int.cast:ℤ→ ℝ)).mulVec x) =
       c_Q*Q₂.eval (x 0+(p₂₁:ℝ)*x 2) (x 1+(p₂₂:ℝ)*x 2)+c_z*(x 2)^2:=by
   intro x
   have hB_dec:B=c_Q•castM N₀ + β₁•castM H_B:=by
     rw [hB_eq];ext i j;simp [c_Q,H_B,castM];ring
   rw [hB_dec,form3_add,form3_smul,form3_smul,← hN₀'_ev x,hN₀'_sq x,hHB_U x,← hγ_eq,← hα_eq]
   dsimp [c_z];ring
 obtain ⟨r₁,s₁,t₁,w₁,hdet1,hf1_red⟩:=hgauss Q₁ hQ1_pd
 obtain ⟨r₂,s₂,t₂,w₂,hdet2,hf2_red⟩:=hgauss Q₂ hQ2_pd
 let f₁:QForm2:=Q₁.comp r₁ s₁ t₁ w₁
 let f₂:QForm2:=Q₂.comp r₂ s₂ t₂ w₂
 let d₁:ℤ:=r₁*w₁ - s₁*t₁
 let d₂:ℤ:=r₂*w₂ - s₂*t₂
 let p₁₁':ℚ:=(d₁*w₁:ℤ)*p₁₁ - (d₁*s₁:ℤ)*p₁₂
 let p₁₂':ℚ:=-(d₁*t₁:ℤ)*p₁₁+(d₁*r₁:ℤ)*p₁₂
 let p₂₁':ℚ:=(d₂*w₂:ℤ)*p₂₁ - (d₂*s₂:ℤ)*p₂₂
 let p₂₂':ℚ:=-(d₂*t₂:ℤ)*p₂₁+(d₂*r₂:ℤ)*p₂₂
 have hd1_sq:d₁*d₁=1:=by rcases hdet1 with h | h<;>(dsimp [d₁];rw [h];norm_num)
 have hd2_sq:d₂*d₂=1:=by rcases hdet2 with h | h<;>(dsimp [d₂];rw [h];norm_num)
 have hp1_back1:(r₁:ℝ)*(p₁₁':ℝ)+(s₁:ℝ)*(p₁₂':ℝ)=(p₁₁:ℝ):=by
   have hd1R:((r₁:ℝ)*(w₁:ℝ) - (s₁:ℝ)*(t₁:ℝ))*(d₁:ℝ)=1:=by exact_mod_cast hd1_sq
   dsimp [p₁₁',p₁₂'];push_cast;linear_combination (p₁₁:ℝ)*hd1R
 have hp1_back2:(t₁:ℝ)*(p₁₁':ℝ)+(w₁:ℝ)*(p₁₂':ℝ)=(p₁₂:ℝ):=by
   have hd1R:((r₁:ℝ)*(w₁:ℝ) - (s₁:ℝ)*(t₁:ℝ))*(d₁:ℝ)=1:=by exact_mod_cast hd1_sq
   dsimp [p₁₁',p₁₂'];push_cast;linear_combination (p₁₂:ℝ)*hd1R
 have hp2_back1:(r₂:ℝ)*(p₂₁':ℝ)+(s₂:ℝ)*(p₂₂':ℝ)=(p₂₁:ℝ):=by
   have hd2R:((r₂:ℝ)*(w₂:ℝ) - (s₂:ℝ)*(t₂:ℝ))*(d₂:ℝ)=1:=by exact_mod_cast hd2_sq
   dsimp [p₂₁',p₂₂'];push_cast;linear_combination (p₂₁:ℝ)*hd2R
 have hp2_back2:(t₂:ℝ)*(p₂₁':ℝ)+(w₂:ℝ)*(p₂₂':ℝ)=(p₂₂:ℝ):=by
   have hd2R:((r₂:ℝ)*(w₂:ℝ) - (s₂:ℝ)*(t₂:ℝ))*(d₂:ℝ)=1:=by exact_mod_cast hd2_sq
   dsimp [p₂₁',p₂₂'];push_cast;linear_combination (p₂₂:ℝ)*hd2R
 let G₁3:Matrix (Fin 3) (Fin 3) ℤ:=![![r₁,s₁,0],![t₁,w₁,0],![0,0,1]]
 let G₂3:Matrix (Fin 3) (Fin 3) ℤ:=![![r₂,s₂,0],![t₂,w₂,0],![0,0,1]]
 have hG13_unit:IsUnit G₁3.det:=by
   have:G₁3.det=d₁:=by rw [Matrix.det_fin_three];simp [G₁3,d₁]
   rw [this];rcases hdet1 with h | h<;>(dsimp [d₁];rw [h];first | exact isUnit_one | exact isUnit_one.neg)
 have hG23_unit:IsUnit G₂3.det:=by
   have:G₂3.det=d₂:=by rw [Matrix.det_fin_three];simp [G₂3,d₂]
   rw [this];rcases hdet2 with h | h<;>(dsimp [d₂];rw [h];first | exact isUnit_one | exact isUnit_one.neg)
 have hA_f1:EquivTo3 (form3 A) (fun x =>
     c_Q*f₁.eval (x 0+(p₁₁':ℝ)*x 2) (x 1+(p₁₂':ℝ)*x 2)+c_z*(x 2)^2):=by
   refine equivTo3_trans ⟨U_A,hUA_unit,fun x=>(hA_U x).symm⟩ ⟨G₁3,hG13_unit,fun x=>?_⟩
   dsimp [f₁];rw [QForm2.comp_eval]
   have h0:((G₁3.map (Int.cast:ℤ→ ℝ)).mulVec x) 0+(p₁₁:ℝ)*((G₁3.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
       (r₁:ℝ)*(x 0+(p₁₁':ℝ)*x 2)+(s₁:ℝ)*(x 1+(p₁₂':ℝ)*x 2):=by
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
     simp [G₁3];linear_combination -x 2*hp1_back1
   have h1:((G₁3.map (Int.cast:ℤ→ ℝ)).mulVec x) 1+(p₁₂:ℝ)*((G₁3.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
       (t₁:ℝ)*(x 0+(p₁₁':ℝ)*x 2)+(w₁:ℝ)*(x 1+(p₁₂':ℝ)*x 2):=by
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
     simp [G₁3];linear_combination -x 2*hp1_back2
   have h2:((G₁3.map (Int.cast:ℤ→ ℝ)).mulVec x) 2=x 2:=by
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply];simp [G₁3]
   rw [h0,h1,h2]
 have hB_f2:EquivTo3 (form3 B) (fun x =>
     c_Q*f₂.eval (x 0+(p₂₁':ℝ)*x 2) (x 1+(p₂₂':ℝ)*x 2)+c_z*(x 2)^2):=by
   refine equivTo3_trans ⟨U_B,hUB_unit,fun x=>(hB_U x).symm⟩ ⟨G₂3,hG23_unit,fun x=>?_⟩
   dsimp [f₂];rw [QForm2.comp_eval]
   have h0:((G₂3.map (Int.cast:ℤ→ ℝ)).mulVec x) 0+(p₂₁:ℝ)*((G₂3.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
       (r₂:ℝ)*(x 0+(p₂₁':ℝ)*x 2)+(s₂:ℝ)*(x 1+(p₂₂':ℝ)*x 2):=by
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
     simp [G₂3];linear_combination -x 2*hp2_back1
   have h1:((G₂3.map (Int.cast:ℤ→ ℝ)).mulVec x) 1+(p₂₂:ℝ)*((G₂3.map (Int.cast:ℤ→ ℝ)).mulVec x) 2 =
       (t₂:ℝ)*(x 0+(p₂₁':ℝ)*x 2)+(w₂:ℝ)*(x 1+(p₂₂':ℝ)*x 2):=by
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply]
     simp [G₂3];linear_combination -x 2*hp2_back2
   have h2:((G₂3.map (Int.cast:ℤ→ ℝ)).mulVec x) 2=x 2:=by
     simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply];simp [G₂3]
   rw [h0,h1,h2]
 have hfib_change : ∀(Q:QForm2) (r s t w:ℤ) (p₁ p₂ p₁' p₂':ℚ),
     (r*w - s*t)*(r*w - s*t)=1 →
     (r:ℝ)*(p₁':ℝ)+(s:ℝ)*(p₂':ℝ)=(p₁:ℝ) →
     (t:ℝ)*(p₁':ℝ)+(w:ℝ)*(p₂':ℝ)=(p₂:ℝ) →
     ∀ k:ℤ,
       {val:ℝ | ∃ x y:ℤ,(Q.comp r s t w).eval ((x:ℝ)+(k:ℝ)*(p₁':ℝ)) ((y:ℝ)+(k:ℝ)*(p₂':ℝ))=val} =
       {val:ℝ | ∃ x y:ℤ,Q.eval ((x:ℝ)+(k:ℝ)*(p₁:ℝ)) ((y:ℝ)+(k:ℝ)*(p₂:ℝ))=val}:=by
   intro Q r s t w p₁ p₂ p₁' p₂' hdsq hb1 hb2 k
   let d:ℤ:=r*w - s*t
   ext val;constructor
   · rintro ⟨x,y,rfl⟩
     refine ⟨r*x+s*y,t*x+w*y,?_⟩
     rw [QForm2.comp_eval];congr 1
     · push_cast;linear_combination -(k:ℝ)*hb1
     · push_cast;linear_combination -(k:ℝ)*hb2
   · rintro ⟨x,y,rfl⟩
     refine ⟨d*(w*x - s*y),d*(-t*x+r*y),?_⟩
     rw [QForm2.comp_eval]
     have hdR:((r:ℝ)*(w:ℝ) - (s:ℝ)*(t:ℝ))*(d:ℝ)=1:=by exact_mod_cast hdsq
     congr 1
     · push_cast;linear_combination (x:ℝ)*hdR+(k:ℝ)*hb1
     · push_cast;linear_combination (y:ℝ)*hdR+(k:ℝ)*hb2
 have hf_fib : ∀ k:ℤ,
     {val:ℝ | ∃ x y:ℤ,f₁.eval ((x:ℝ)+(k:ℝ)*(p₁₁':ℝ)) ((y:ℝ)+(k:ℝ)*(p₁₂':ℝ))=val} =
     {val:ℝ | ∃ x y:ℤ,f₂.eval ((x:ℝ)+(k:ℝ)*(p₂₁':ℝ)) ((y:ℝ)+(k:ℝ)*(p₂₂':ℝ))=val}:=fun k=>by
   rw [hfib_change Q₁ r₁ s₁ t₁ w₁ p₁₁ p₁₂ p₁₁' p₁₂' hd1_sq hp1_back1 hp1_back2 k,
       hfib_change Q₂ r₂ s₂ t₂ w₂ p₂₁ p₂₂ p₂₁' p₂₂' hd2_sq hp2_back1 hp2_back2 k,hQ_fib k]
 have hf_vals:f₁.values=f₂.values:=by
   have hf1_pd:f₁.IsPosDef:=by rcases hf1_red with ⟨ha,hb0,hba,hac⟩;exact ⟨ha,by nlinarith⟩
   have hf2_pd:f₂.IsPosDef:=by rcases hf2_red with ⟨ha,hb0,hba,hac⟩;exact ⟨ha,by nlinarith⟩
   have hpos_iff : ∀(g:QForm2),g.IsPosDef→ ∀ x y:ℤ,(x≠0∨y≠0)→ 0< g.evalZ x y:=by
     intro g hg x y hxy
     have h4:4*g.a*g.evalZ x y=(2*g.a*(x:ℝ)+g.b*(y:ℝ))^2 +
         (4*g.a*g.c - g.b^2)*(y:ℝ)^2:=by simp [QForm2.evalZ,QForm2.eval];ring
     have hgt:0< 4*g.a*g.evalZ x y:=by
       rw [h4]
       by_cases hy:y=0
       · have hx:x≠0:=hxy.resolve_right (not_not.mpr hy)
         have hxR:(x:ℝ)≠0:=Int.cast_ne_zero.mpr hx
         rw [hy];simp
         exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hg.1.ne') hxR)
       · have hyR:(y:ℝ)≠0:=Int.cast_ne_zero.mpr hy
         have hy2:0< (y:ℝ)^2:=sq_pos_of_ne_zero hyR
         nlinarith [sq_nonneg (2*g.a*(x:ℝ)+g.b*(y:ℝ)),hg.2]
     nlinarith [hg.1]
   have h0:=hf_fib 0
   ext val;constructor
   · rintro ⟨x,y,hxy,rfl⟩
     have hpos:=hpos_iff f₁ hf1_pd x y hxy
     have hmem:f₁.evalZ x y ∈
         {v:ℝ | ∃ x y:ℤ,f₂.eval ((x:ℝ)+(0:ℤ)*(p₂₁':ℝ)) ((y:ℝ)+(0:ℤ)*(p₂₂':ℝ))=v}:=by
       rw [← h0];exact ⟨x,y,by simp [QForm2.evalZ]⟩
     obtain ⟨x',y',hxy'⟩:=hmem;simp at hxy'
     refine ⟨x',y',?_,hxy'⟩
     by_contra hcon;push Not at hcon;rw [hcon.1,hcon.2] at hxy'
     simp [QForm2.eval] at hxy';linarith
   · rintro ⟨x,y,hxy,rfl⟩
     have hpos:=hpos_iff f₂ hf2_pd x y hxy
     have hmem:f₂.evalZ x y ∈
         {v:ℝ | ∃ x y:ℤ,f₁.eval ((x:ℝ)+(0:ℤ)*(p₁₁':ℝ)) ((y:ℝ)+(0:ℤ)*(p₁₂':ℝ))=v}:=by
       rw [h0];exact ⟨x,y,by simp [QForm2.evalZ]⟩
     obtain ⟨x',y',hxy'⟩:=hmem;simp at hxy'
     refine ⟨x',y',?_,hxy'⟩
     by_contra hcon;push Not at hcon;rw [hcon.1,hcon.2] at hxy'
     simp [QForm2.eval] at hxy';linarith
 rcases hwatson f₁ f₂ hf1_red hf2_red hf_vals with hf_eq | ⟨hf1_hex,hf2_hex⟩ | ⟨hf2_hex,hf1_hex⟩
 ·
   rw [hf_eq] at hA_f1 hf_fib
   obtain ⟨Us,hUs_unit,hUs_z,hUs_ev⟩:=same_form_shift_equiv f₂ hf2_red p₁₁' p₁₂' p₂₁' p₂₂' hf_fib deps.toShiftDeps
   have hmid:EquivTo3
       (fun x=>c_Q*f₂.eval (x 0+(p₁₁':ℝ)*x 2) (x 1+(p₁₂':ℝ)*x 2)+c_z*(x 2)^2)
       (fun x=>c_Q*f₂.eval (x 0+(p₂₁':ℝ)*x 2) (x 1+(p₂₂':ℝ)*x 2)+c_z*(x 2)^2) :=
     ⟨Us,hUs_unit,fun x=>by dsimp;rw [hUs_z x,hUs_ev x]⟩
   exact (hnotequiv (equivTo3_trans (equivTo3_trans hA_f1 hmid) (equivTo3_symm hB_f2))).elim
 ·
   have ha_pos:0< f₁.a:=hf1_red.1
   rw [hf1_hex,hf2_hex] at hf_fib
   have hsh:=deps.hhex_rigid ha_pos p₁₁' p₁₂' p₂₁' p₂₂' hf_fib
   rw [hf1_hex] at hA_f1;rw [hf2_hex] at hB_f2
   obtain ⟨c,d,F,G,hFG,hAF,hBG⟩:=hex_rho_finish hA_f1 hB_f2 hsh
   exact ⟨c,d,F,G,hFG,Or.inl ⟨hAF,hBG⟩⟩
 ·
   have ha_pos:0< f₁.a:=hf1_red.1
   have hf_fib_sym : ∀ k:ℤ,
       {val:ℝ | ∃ x y:ℤ,(⟨f₁.a,f₁.a,f₁.a⟩ : QForm2).eval ((x:ℝ)+(k:ℝ)*(p₂₁':ℝ))
         ((y:ℝ)+(k:ℝ)*(p₂₂':ℝ))=val} =
       {val:ℝ | ∃ x y:ℤ,(⟨f₁.a,0,3*f₁.a⟩ : QForm2).eval ((x:ℝ)+(k:ℝ)*(p₁₁':ℝ))
         ((y:ℝ)+(k:ℝ)*(p₁₂':ℝ))=val}:=fun k=>by
     have h:=(hf_fib k).symm;rwa [hf1_hex,hf2_hex] at h
   have hsh:=deps.hhex_rigid ha_pos p₂₁' p₂₂' p₁₁' p₁₂' hf_fib_sym
   rw [hf2_hex] at hB_f2;rw [hf1_hex] at hA_f1
   obtain ⟨c,d,F,G,hFG,hBF,hAG⟩:=hex_rho_finish hB_f2 hA_f1 hsh
   exact ⟨c,d,F,G,hFG,Or.inr ⟨hAG,hBF⟩⟩
set_option maxHeartbeats 1000000 in
theorem r_eq_2_ordered
   (A B:Matrix (Fin 3) (Fin 3) ℝ) (hA:IsPD3 A) (hB:IsPD3 B)
   (hnotequiv : ¬ EquivTo3 (form3 A) (form3 B))
   (M₀ M₁ N₀ N₁:Matrix (Fin 3) (Fin 3) ℚ)
   (hM₀:IsPD3 (castM M₀)) (hM₁:M₁.IsSymm) (hN₀:IsPD3 (castM N₀)) (hN₁:N₁.IsSymm)
   (β₀ β₁:ℝ)
   (hA_eq:A = β₀•castM M₀ + β₁•castM M₁)
   (hB_eq:B = β₀•castM N₀ + β₁•castM N₁)
   (X Y:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ)) (l m:Fin 3→ ℝ)
   (hl01:l 0=l 1) (hl12:l 1< l 2)
   (hm01:m 0≤ m 1) (hm12:m 1≤ m 2) (hm0:m 0=l 0) (hm2:m 2=l 2)
   (hA1 : ∀ x,form3 (castM M₀) x=(X x 0)^2+(X x 1)^2+(X x 2)^2)
   (hA2 : ∀ x,form3 (castM M₁) x=l 0*(X x 0)^2+l 1*(X x 1)^2+l 2*(X x 2)^2)
   (hB1 : ∀ x,form3 (castM N₀) x=(Y x 0)^2+(Y x 1)^2+(Y x 2)^2)
   (hB2 : ∀ x,form3 (castM N₁) x=m 0*(Y x 0)^2+m 1*(Y x 1)^2+m 2*(Y x 2)^2)
   (hAB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
     form3Q N₀ w=form3Q M₀ v∧form3Q N₁ w=form3Q M₁ v)
   (hBA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
     form3Q M₀ v=form3Q N₀ w∧form3Q M₁ v=form3Q N₁ w)
   (deps:R2Deps) :
   ∃ c d:ℝ,∃ F G:(Fin 3→ ℝ)→ ℝ,
     ((F=hexF3 c d∧G=hexG3 c d)∨(F=rhoF3 c d∧G=rhoG3 c d)) ∧
     ((EquivTo3 (form3 A) F∧EquivTo3 (form3 B) G) ∨
      (EquivTo3 (form3 A) G∧EquivTo3 (form3 B) F)):=by
 have hrep_gen:=deps.hrep_gen;have hmid_strict:=deps.hmid_strict
 have hrank1:=deps.hrank1;have htwo_ker:=deps.htwo_ker;have hnot_sq:=deps.hnot_sq
 have hrep:=hrep_gen M₀ M₁ hM₀ hM₁ X l hl01 hl12 hA1 hA2
 have hm_eq:m 0=m 1:=by
   by_contra hmne
   have hm01_lt:m 0< m 1:=lt_of_le_of_ne hm01 hmne
   by_cases hm12_lt:m 1< m 2
   ·
     have hbad:=hmid_strict N₀ N₁ M₀ M₁ hN₀ hN₁ hM₀ hM₁ Y X m l hm01_lt hm12_lt
       (le_of_eq hl01) (le_of_lt hl12) hm0.symm hm2.symm hB1 hB2 hA1 hA2 hAB
     linarith
   ·
     have hm12_eq:m 1=m 2:=le_antisymm hm12 (not_lt.mp hm12_lt)
     obtain ⟨r_q,_,hr_eq,_⟩:=hrep
     have hM₀_sym:M₀.IsSymm:=by
       ext i j;have h:=congrFun (congrFun hM₀.1.eq i) j
       simp only [Matrix.transpose_apply,castM,Matrix.map_apply] at h;exact Rat.cast_injective h
     let H_A:Matrix (Fin 3) (Fin 3) ℚ:=M₁ - r_q•M₀
     have hHA_sym:H_A.IsSymm:=by ext i j;simp [H_A,hM₁.apply,hM₀_sym.apply]
     have hHA_ev : ∀ x:Fin 3→ ℝ,form3 (castM H_A) x=(l 2 - l 0)*(X x 2)^2:=fun x=>by
       have h1:castM H_A=castM M₁+(-r_q:ℝ)•castM M₀:=by ext i j;simp [H_A,castM];ring
       rw [h1,form3_add,form3_smul,hA1,hA2,← hl01,← hr_eq];ring
     obtain ⟨i₀,hi₀_pos,hHA_sq,_⟩:=hrank1 H_A hHA_sym X (by linarith) hHA_ev
     obtain ⟨u,v,hu_ker,hv_ker,huv_li⟩:=htwo_ker (fun j=>H_A i₀ j) hi₀_pos.ne'
     have hu_ne:u≠0:=by intro h;have:=(huv_li 1 0 (by simp [h])).1;omega
     have hker_M1 : ∀ a b:ℤ,form3Q M₁ (a•u+b•v)=r_q*form3Q M₀ (a•u+b•v):=by
       intro a b
       have hsum0 : ∑ j:Fin 3,(H_A i₀ j:ℝ)*(((a•u+b•v) j:ℤ):ℝ)=0:=by
         have : ∑ j:Fin 3,(H_A i₀ j:ℝ)*(((a•u+b•v) j:ℤ):ℝ) =
             (a:ℝ)*(∑ j:Fin 3,(H_A i₀ j:ℝ)*(u j:ℝ)) +
             (b:ℝ)*(∑ j:Fin 3,(H_A i₀ j:ℝ)*(v j:ℝ)):=by
           simp only [Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul];push_cast;ring
         rw [this,hu_ker,hv_ker];ring
       have hHA0:form3 (castM H_A) (fun j=>(((a•u+b•v) j:ℤ):ℝ))=0:=by
         rw [hHA_sq,hsum0];ring
       have h1:castM H_A=castM M₁+(-r_q:ℝ)•castM M₀:=by ext i j;simp [H_A,castM];ring
       rw [h1,form3_add,form3_smul,← form3Q_cast,← form3Q_cast] at hHA0
       exact Rat.cast_injective (show ((form3Q M₁ (a•u+b•v):ℚ):ℝ) =
           ((r_q*form3Q M₀ (a•u+b•v):ℚ):ℝ) by rw [Rat.cast_mul];linarith)
     have hY_line : ∀ w:Fin 3→ ℤ,form3Q N₁ w=r_q*form3Q N₀ w →
         Y (fun j=>(w j:ℝ)) 1=0∧Y (fun j=>(w j:ℝ)) 2=0:=by
       intro w hw
       have hR:form3 (castM N₁) (fun j=>(w j:ℝ))=l 0*form3 (castM N₀) (fun j=>(w j:ℝ)):=by
         rw [← form3Q_cast,← form3Q_cast,hw,hr_eq];push_cast;ring
       rw [hB1,hB2,hm12_eq,hm0,hm2] at hR
       have hpos:0< l 2 - l 0:=by linarith
       have hsq0:(l 2 - l 0)*(Y (fun j=>(w j:ℝ)) 1^2+Y (fun j=>(w j:ℝ)) 2^2)=0:=by linarith
       have hsum0:Y (fun j=>(w j:ℝ)) 1^2+Y (fun j=>(w j:ℝ)) 2^2=0 :=
         (mul_eq_zero.mp hsq0).resolve_left hpos.ne'
       exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Y (fun j=>(w j:ℝ)) 1),sq_nonneg (Y (fun j=>(w j:ℝ)) 2)]),
              sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Y (fun j=>(w j:ℝ)) 1),sq_nonneg (Y (fun j=>(w j:ℝ)) 2)])⟩
     obtain ⟨w_u,hwu_ne,hwu0,hwu1⟩:=hAB u hu_ne
     have hwu_ker:form3Q N₁ w_u=r_q*form3Q N₀ w_u:=by
       rw [hwu1,hwu0];simpa using hker_M1 1 0
     obtain ⟨hYwu1,hYwu2⟩:=hY_line w_u hwu_ker
     have hYwu0_ne:Y (fun j=>(w_u j:ℝ)) 0≠0:=by
       intro h0
       have hY0:Y (fun j=>(w_u j:ℝ))=0:=by
         ext i;fin_cases i<;>assumption
       have hvec0:(fun j=>(w_u j:ℝ))=0:=Y.injective (by rw [hY0,map_zero])
       apply hwu_ne;ext j;have h0:=congrFun hvec0 j;simp at h0;exact h0
     apply hnot_sq M₀ hM₀ u v huv_li
     intro a b hab
     have hv_ne:a•u+b•v≠0:=fun h=>by
       have ⟨ha,hb⟩:=huv_li a b h;exact hab.elim (fun h=>h ha) (fun h=>h hb)
     obtain ⟨w,_,hw0,hw1⟩:=hAB (a•u+b•v) hv_ne
     have hw_ker:form3Q N₁ w=r_q*form3Q N₀ w:=by rw [hw1,hw0,hker_M1 a b]
     obtain ⟨hYw1,hYw2⟩:=hY_line w hw_ker
     let tR:ℝ:=Y (fun j=>(w j:ℝ)) 0/Y (fun j=>(w_u j:ℝ)) 0
     have hYdiff:Y ((fun j=>(w j:ℝ)) - tR•(fun j=>(w_u j:ℝ)))=0:=by
       rw [map_sub,map_smul];ext i;fin_cases i
       · simp [tR];field_simp [hYwu0_ne];ring
       · simp [hYw1,hYwu1]
       · simp [hYw2,hYwu2]
     have hdiff0:(fun j=>(w j:ℝ)) - tR•(fun j=>(w_u j:ℝ))=0 :=
       Y.injective (by rw [hYdiff,map_zero])
     have hcoord : ∀ j:Fin 3,(w j:ℝ)=tR*(w_u j:ℝ):=fun j=>by
       have:=congrFun hdiff0 j;simp at this;linarith
     obtain ⟨j₀,hj₀⟩ : ∃ j:Fin 3,w_u j≠0:=by
       by_contra h;push Not at h;exact hwu_ne (funext h)
     let tQ:ℚ:=(w j₀:ℚ)/(w_u j₀:ℚ)
     have htR_eq:tR=(tQ:ℝ):=by
       have hjR:(w_u j₀:ℝ)≠0:=Int.cast_ne_zero.mpr hj₀
       have hc:=hcoord j₀
       dsimp [tQ];push_cast;field_simp [hjR];linarith
     refine ⟨tQ,@Rat.cast_injective ℝ _ _ _ _ ?_⟩
     rw [Rat.cast_mul,Rat.cast_pow,← htR_eq,form3Q_cast,form3Q_cast]
     have hM0_w:form3 (castM M₀) (fun j=>(((a•u+b•v) j:ℤ):ℝ)) =
         form3 (castM N₀) (fun j=>(w j:ℝ)):=by
       rw [← form3Q_cast,← form3Q_cast,hw0]
     have hM0_u:form3 (castM M₀) (fun j=>(u j:ℝ)) =
         form3 (castM N₀) (fun j=>(w_u j:ℝ)):=by
       rw [← form3Q_cast,← form3Q_cast,hwu0]
     rw [hM0_w,hM0_u,hB1,hB1,hYw1,hYw2,hYwu1,hYwu2]
     dsimp [tR];field_simp [hYwu0_ne];ring
 exact repeated_pencil_classification A B hA hB hnotequiv M₀ M₁ N₀ N₁ hM₀ hM₁ hN₀ hN₁
   β₀ β₁ hA_eq hB_eq X Y l m hl01 hl12 hm_eq hm0 hm2 hA1 hA2 hB1 hB2 hAB hBA hrep deps
lemma symm_mat_eq_zero_of_form3_eq_zero (D:Matrix (Fin 3) (Fin 3) ℚ) (hD:D.IsSymm)
   (h0 : ∀ x:Fin 3→ ℝ,form3 (castM D) x=0):D=0:=by
 have hdiag : ∀ a:Fin 3,D a a=0:=fun a=>by
   have h:=h0 (Pi.single a 1)
   have hv:form3 (castM D) (Pi.single a 1)=(D a a:ℝ):=by
     simp [form3,castM,Pi.single_apply]
   rw [hv] at h;exact Rat.cast_eq_zero.mp h
 ext i j
 by_cases hij:i=j
 · subst hij;exact hdiag i
 · have h:=h0 (Pi.single i 1+Pi.single j 1)
   have h1:form3 (castM D) (Pi.single i 1+Pi.single j 1) =
       (D i i:ℝ)+(D i j:ℝ)+(D j i:ℝ)+(D j j:ℝ):=by
     simp only [form3,castM,Matrix.map_apply,Pi.add_apply,Pi.single_apply]
     fin_cases i<;>fin_cases j<;>simp_all [Fin.sum_univ_three]<;>ring
   rw [h1,hdiag i,hdiag j,hD.apply i j] at h
   simp at h;exact h
set_option maxHeartbeats 1000000 in
theorem r_eq_2_classification
   (A B:Matrix (Fin 3) (Fin 3) ℝ) (hA:IsPD3 A) (hB:IsPD3 B)
   (hnotequiv : ¬ EquivTo3 (form3 A) (form3 B))
   (α : Fin 2→ ℝ) (As Bs:Fin 2→ Matrix (Fin 3) (Fin 3) ℚ)
   (hAs_li:LinearIndependent ℚ As)
   (hsym : ∀ k,(As k).IsSymm∧(Bs k).IsSymm)
   (hA_eq:A = ∑ k,α k•castM (As k))
   (hB_eq:B = ∑ k,α k•castM (Bs k))
   (hAB : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧ ∀ k,form3Q (Bs k) w=form3Q (As k) v)
   (hBA : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧ ∀ k,form3Q (As k) v=form3Q (Bs k) w)
   (hspec : ∀ c:Fin 2→ ℝ,
     (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*form3 (castM (As k)) x) ↔
     (∀ x:Fin 3→ ℝ,0≤ ∑ k,c k*form3 (castM (Bs k)) x))
   (q₀:Fin 2→ ℚ)
   (hqA:IsPD3 (∑ k,(q₀ k:ℝ)•castM (As k)))
   (hqB:IsPD3 (∑ k,(q₀ k:ℝ)•castM (Bs k)))
   (deps:R2Deps) :
   ∃ c d:ℝ,∃ F G:(Fin 3→ ℝ)→ ℝ,
     ((F=hexF3 c d∧G=hexG3 c d)∨(F=rhoF3 c d∧G=rhoG3 c d)) ∧
     ((EquivTo3 (form3 A) F∧EquivTo3 (form3 B) G) ∨
      (EquivTo3 (form3 A) G∧EquivTo3 (form3 B) F)):=by
 have hsim:=deps.hsim;have hspecex:=deps.hspecex;have hdistinct:=deps.hdistinct
 have hq0_ne:q₀ 0≠0∨q₀ 1≠0:=by
   by_contra h;push Not at h
   have h0:(∑ k:Fin 2,(q₀ k:ℝ)•castM (As k))=0:=by
     simp [Fin.sum_univ_two,h.1,h.2]
   have hpos:=hqA.2 ![1,0,0] (by intro h1;have:=congrFun h1 0;norm_num at this)
   rw [h0] at hpos;simp [form3] at hpos
 let M₀:Matrix (Fin 3) (Fin 3) ℚ:=q₀ 0•As 0+q₀ 1•As 1
 let N₀:Matrix (Fin 3) (Fin 3) ℚ:=q₀ 0•Bs 0+q₀ 1•Bs 1
 have hM₀_cast:castM M₀ = ∑ k:Fin 2,(q₀ k:ℝ)•castM (As k):=by
   ext i j;simp [M₀,castM,Fin.sum_univ_two]
 have hN₀_cast:castM N₀ = ∑ k:Fin 2,(q₀ k:ℝ)•castM (Bs k):=by
   ext i j;simp [N₀,castM,Fin.sum_univ_two]
 have hM₀_pd:IsPD3 (castM M₀):=by rw [hM₀_cast];exact hqA
 have hN₀_pd:IsPD3 (castM N₀):=by rw [hN₀_cast];exact hqB
 have hpivot : ∃(M₁ N₁:Matrix (Fin 3) (Fin 3) ℚ) (β₀ β₁:ℝ),
     M₁.IsSymm∧N₁.IsSymm ∧
     (∀ q:ℚ,M₁≠q•M₀) ∧
     A = β₀•castM M₀ + β₁•castM M₁ ∧
     B = β₀•castM N₀ + β₁•castM N₁ ∧
     (∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0∧form3Q N₀ w=form3Q M₀ v∧form3Q N₁ w=form3Q M₁ v) ∧
     (∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0∧form3Q M₀ v=form3Q N₀ w∧form3Q M₁ v=form3Q N₁ w) ∧
     (∀ c₁ c₂:ℝ,(∀ x,0≤ c₁*form3 (castM M₀) x+c₂*form3 (castM M₁) x) ↔
       (∀ x,0≤ c₁*form3 (castM N₀) x+c₂*form3 (castM N₁) x)):=by
   have hli2 : ∀ a b:ℚ,a•As 0+b•As 1=0→ a=0∧b=0:=by
     intro a b hab
     have h:=Fintype.linearIndependent_iff.mp hAs_li ![a,b] (by simpa [Fin.sum_univ_two] using hab)
     exact ⟨h 0,h 1⟩
   by_cases hq00:q₀ 0≠0
   · refine ⟨As 1,Bs 1,α 0/(q₀ 0:ℝ),α 1 - (α 0/(q₀ 0:ℝ))*(q₀ 1:ℝ),
       (hsym 1).1,(hsym 1).2,?_,?_,?_,?_,?_,?_⟩
     · intro q hq
       have hcomb:(q*q₀ 0)•As 0+(q*q₀ 1 - 1)•As 1=0:=by
         ext i j;have:=congrFun (congrFun hq i) j;simp [M₀] at this ⊢;linear_combination -this
       have ⟨h0,h1⟩:=hli2 _ _ hcomb
       have hq0:q=0:=(mul_eq_zero.mp h0).resolve_right hq00
       rw [hq0] at h1;norm_num at h1
     · have hq0R:(q₀ 0:ℝ)≠0:=Rat.cast_ne_zero.mpr hq00
       rw [hA_eq];ext i j;simp [M₀,castM,Fin.sum_univ_two];field_simp [hq0R];ring
     · have hq0R:(q₀ 0:ℝ)≠0:=Rat.cast_ne_zero.mpr hq00
       rw [hB_eq];ext i j;simp [N₀,castM,Fin.sum_univ_two];field_simp [hq0R];ring
     · intro v hv;obtain ⟨w,hw,heq⟩:=hAB v hv
       exact ⟨w,hw,by simp [M₀,N₀,form3Q_add,form3Q_smul,heq 0,heq 1],heq 1⟩
     · intro w hw;obtain ⟨v,hv,heq⟩:=hBA w hw
       exact ⟨v,hv,by simp [M₀,N₀,form3Q_add,form3Q_smul,heq 0,heq 1],heq 1⟩
     · intro c₁ c₂
       have h1:=hspec ![c₁*(q₀ 0:ℝ),c₁*(q₀ 1:ℝ)+c₂]
       have hL : ∀ x,c₁*form3 (castM M₀) x+c₂*form3 (castM (As 1)) x =
           ∑ k:Fin 2,(![c₁*(q₀ 0:ℝ),c₁*(q₀ 1:ℝ)+c₂] k)*form3 (castM (As k)) x:=fun x=>by
         rw [Fin.sum_univ_two];simp [M₀,castM_add,castM_smul,form3_add,form3_smul];ring
       have hR : ∀ x,c₁*form3 (castM N₀) x+c₂*form3 (castM (Bs 1)) x =
           ∑ k:Fin 2,(![c₁*(q₀ 0:ℝ),c₁*(q₀ 1:ℝ)+c₂] k)*form3 (castM (Bs k)) x:=fun x=>by
         rw [Fin.sum_univ_two];simp [N₀,castM_add,castM_smul,form3_add,form3_smul];ring
       simpa only [hL,hR] using h1
   · push Not at hq00
     have hq01:q₀ 1≠0:=hq0_ne.resolve_left (not_not.mpr hq00)
     refine ⟨As 0,Bs 0,α 1/(q₀ 1:ℝ),α 0,(hsym 0).1,(hsym 0).2,?_,?_,?_,?_,?_,?_⟩
     · intro q hq
       have hcomb:(-1:ℚ)•As 0+(q*q₀ 1)•As 1=0:=by
         ext i j;have:=congrFun (congrFun hq i) j;simp [M₀,hq00] at this ⊢;linear_combination -this
       have ⟨h0,_⟩:=hli2 _ _ hcomb;norm_num at h0
     · have hq1R:(q₀ 1:ℝ)≠0:=Rat.cast_ne_zero.mpr hq01
       rw [hA_eq];ext i j;simp [M₀,castM,hq00,Fin.sum_univ_two];field_simp [hq1R];ring
     · have hq1R:(q₀ 1:ℝ)≠0:=Rat.cast_ne_zero.mpr hq01
       rw [hB_eq];ext i j;simp [N₀,castM,hq00,Fin.sum_univ_two];field_simp [hq1R];ring
     · intro v hv;obtain ⟨w,hw,heq⟩:=hAB v hv
       exact ⟨w,hw,by simp [M₀,N₀,form3Q_add,form3Q_smul,heq 0,heq 1],heq 0⟩
     · intro w hw;obtain ⟨v,hv,heq⟩:=hBA w hw
       exact ⟨v,hv,by simp [M₀,N₀,form3Q_add,form3Q_smul,heq 0,heq 1],heq 0⟩
     · intro c₁ c₂
       have h1:=hspec ![c₂,c₁*(q₀ 1:ℝ)]
       have hL : ∀ x,c₁*form3 (castM M₀) x+c₂*form3 (castM (As 0)) x =
           ∑ k:Fin 2,(![c₂,c₁*(q₀ 1:ℝ)] k)*form3 (castM (As k)) x:=fun x=>by
         rw [Fin.sum_univ_two];simp [M₀,hq00,castM_smul,form3_smul];ring
       have hR : ∀ x,c₁*form3 (castM N₀) x+c₂*form3 (castM (Bs 0)) x =
           ∑ k:Fin 2,(![c₂,c₁*(q₀ 1:ℝ)] k)*form3 (castM (Bs k)) x:=fun x=>by
         rw [Fin.sum_univ_two];simp [N₀,hq00,castM_smul,form3_smul];ring
       simpa only [hL,hR] using h1
 obtain ⟨M₁,N₁,β₀,β₁,hM₁_sym,hN₁_sym,hnot_mult,hA_lin,hB_lin,hAB',hBA',hspec'⟩:=hpivot
 have hM₁_symR:(castM M₁).IsSymm:=by ext i j;simp [castM,hM₁_sym.apply]
 have hN₁_symR:(castM N₁).IsSymm:=by ext i j;simp [castM,hN₁_sym.apply]
 obtain ⟨X,l,hl01,hl12,hA1,hA2⟩:=hsim (castM M₀) (castM M₁) hM₀_pd hM₁_symR
 obtain ⟨Y,m,hm01,hm12,hB1,hB2⟩:=hsim (castM N₀) (castM N₁) hN₀_pd hN₁_symR
 obtain ⟨hm0,hm2⟩:=hspecex (castM M₀) (castM M₁) (castM N₀) (castM N₁) X Y l m
   hl01 hl12 hm01 hm12 hA1 hA2 hB1 hB2 hspec'
 have hl02_lt:l 0< l 2:=by
   refine lt_of_le_of_ne (le_trans hl01 hl12) ?_
   intro h02
   have h01:l 0=l 1:=le_antisymm hl01 (h02 ▸ hl12)
   have h12:l 1=l 2:=by linarith
   have hform_eq : ∀ x:Fin 3→ ℝ,form3 (castM M₁) x=l 0*form3 (castM M₀) x:=fun x=>by
     rw [hA1,hA2,← h01,← h02];ring
   have hM00_pos:0< (M₀ 0 0:ℝ):=by
     have h:=hM₀_pd.2 ![1,0,0] (by intro h1;have:=congrFun h1 0;norm_num at this)
     simpa [form3,castM,Fin.sum_univ_three] using h
   have hl0_rat:l 0=((M₁ 0 0/M₀ 0 0:ℚ):ℝ):=by
     have h:=hform_eq ![1,0,0]
     simp [form3,castM,Fin.sum_univ_three] at h
     push_cast;field_simp [hM00_pos.ne'];linarith
   let q:ℚ:=M₁ 0 0/M₀ 0 0
   have hM₀_symQ:M₀.IsSymm:=by
     ext i j;have h:=congrFun (congrFun hM₀_pd.1.eq i) j
     simp only [Matrix.transpose_apply,castM,Matrix.map_apply] at h;exact Rat.cast_injective h
   have hD0 : ∀ x:Fin 3→ ℝ,form3 (castM (M₁ - q•M₀)) x=0:=fun x=>by
     have h1:castM (M₁ - q•M₀)=castM M₁+(-q:ℝ)•castM M₀:=by ext i j;simp [castM];ring
     rw [h1,form3_add,form3_smul,hform_eq x,hl0_rat];ring
   apply hnot_mult q
   have hDz:M₁ - q•M₀=0:=symm_mat_eq_zero_of_form3_eq_zero (M₁ - q•M₀)
     (by ext a b;simp [hM₁_sym.apply,hM₀_symQ.apply]) hD0
   exact sub_eq_zero.mp hDz
 by_cases hdist:l 0< l 1∧l 1< l 2
 · obtain ⟨U,hU_unit,hU1,hU2⟩:=hdistinct M₀ M₁ N₀ N₁ hM₀_pd hM₁_sym hN₀_pd hN₁_sym
     X Y l m hdist.1 hdist.2 hm01 hm12 hm0 hm2 hA1 hA2 hB1 hB2 hAB' hBA'
   exact (hnotequiv ⟨U,hU_unit,fun x=>by
     rw [hB_lin,hA_lin,form3_add,form3_smul,form3_smul,form3_add,form3_smul,form3_smul,hU1,hU2]⟩).elim
 ·
   by_cases h01_eq:l 0=l 1
   · have h12_lt:l 1< l 2:=by linarith
     exact r_eq_2_ordered A B hA hB hnotequiv M₀ M₁ N₀ N₁ hM₀_pd hM₁_sym hN₀_pd hN₁_sym
       β₀ β₁ hA_lin hB_lin X Y l m h01_eq h12_lt hm01 hm12 hm0 hm2 hA1 hA2 hB1 hB2 hAB' hBA' deps
   · have h01_lt:l 0< l 1:=lt_of_le_of_ne hl01 h01_eq
     have h12_eq:l 1=l 2:=le_antisymm hl12 (not_lt.mp (fun h=>hdist ⟨h01_lt,h⟩))
     let swap02:(Fin 3→ ℝ) ≃ₗ[ℝ] (Fin 3→ ℝ) :=
       { toFun:=fun v=>![v 2,v 1,v 0]
         map_add':=fun u v=>by ext i;fin_cases i<;>simp
         map_smul':=fun r v=>by ext i;fin_cases i<;>simp
         invFun:=fun v=>![v 2,v 1,v 0]
         left_inv:=fun v=>by ext i;fin_cases i<;>simp
         right_inv:=fun v=>by ext i;fin_cases i<;>simp }
     let X':=X.trans swap02
     let Y':=Y.trans swap02
     let l':Fin 3→ ℝ:=![-l 2,-l 1,-l 0]
     let m':Fin 3→ ℝ:=![-m 2,-m 1,-m 0]
     have hA_neg:A = β₀•castM M₀+(-β₁)•castM (-M₁):=by
       rw [hA_lin];ext i j;simp [castM]
     have hB_neg:B = β₀•castM N₀+(-β₁)•castM (-N₁):=by
       rw [hB_lin];ext i j;simp [castM]
     have hM1_neg_sym:(-M₁).IsSymm:=by ext i j;simp [hM₁_sym.apply]
     have hN1_neg_sym:(-N₁).IsSymm:=by ext i j;simp [hN₁_sym.apply]
     have hA1' : ∀ x,form3 (castM M₀) x=(X' x 0)^2+(X' x 1)^2+(X' x 2)^2:=fun x=>by
       rw [hA1];simp [X',swap02];ring
     have hA2' : ∀ x,form3 (castM (-M₁)) x=l' 0*(X' x 0)^2+l' 1*(X' x 1)^2+l' 2*(X' x 2)^2:=fun x=>by
       have h1:castM (-M₁)=(-1:ℝ)•castM M₁:=by ext i j;simp [castM]
       rw [h1,form3_smul,hA2];simp [X',swap02,l'];ring
     have hB1' : ∀ x,form3 (castM N₀) x=(Y' x 0)^2+(Y' x 1)^2+(Y' x 2)^2:=fun x=>by
       rw [hB1];simp [Y',swap02];ring
     have hB2' : ∀ x,form3 (castM (-N₁)) x=m' 0*(Y' x 0)^2+m' 1*(Y' x 1)^2+m' 2*(Y' x 2)^2:=fun x=>by
       have h1:castM (-N₁)=(-1:ℝ)•castM N₁:=by ext i j;simp [castM]
       rw [h1,form3_smul,hB2];simp [Y',swap02,m'];ring
     have hAB_neg : ∀ v:Fin 3→ ℤ,v≠0→ ∃ w:Fin 3→ ℤ,w≠0 ∧
         form3Q N₀ w=form3Q M₀ v∧form3Q (-N₁) w=form3Q (-M₁) v:=fun v hv=>by
       obtain ⟨w,hw,h0,h1⟩:=hAB' v hv
       refine ⟨w,hw,h0,?_⟩
       have hneg : ∀ Q:Matrix (Fin 3) (Fin 3) ℚ,∀ u,form3Q (-Q) u = -form3Q Q u:=fun Q u=>by
         have : -Q=(-1:ℚ)•Q:=by ext i j;simp
         rw [this,form3Q_smul];ring
       rw [hneg,hneg,h1]
     have hBA_neg : ∀ w:Fin 3→ ℤ,w≠0→ ∃ v:Fin 3→ ℤ,v≠0 ∧
         form3Q M₀ v=form3Q N₀ w∧form3Q (-M₁) v=form3Q (-N₁) w:=fun w hw=>by
       obtain ⟨v,hv,h0,h1⟩:=hBA' w hw
       refine ⟨v,hv,h0,?_⟩
       have hneg : ∀ Q:Matrix (Fin 3) (Fin 3) ℚ,∀ u,form3Q (-Q) u = -form3Q Q u:=fun Q u=>by
         have : -Q=(-1:ℚ)•Q:=by ext i j;simp
         rw [this,form3Q_smul];ring
       rw [hneg,hneg,h1]
     exact r_eq_2_ordered A B hA hB hnotequiv M₀ (-M₁) N₀ (-N₁) hM₀_pd hM1_neg_sym hN₀_pd hN1_neg_sym
       β₀ (-β₁) hA_neg hB_neg X' Y' l' m'
       (by simp [l',h12_eq]) (by simp [l'];linarith)
       (by simp [m'];linarith) (by simp [m'];linarith)
       (by simp [m',l',hm2]) (by simp [m',l',hm0])
       hA1' hA2' hB1' hB2' hAB_neg hBA_neg deps
end IrrationalLattices.Bridge3

namespace IrrationalLattices.Main

open scoped Matrix

private lemma signOp_compat (k : Fin 4) (x : Fin 3 → ℝ) :
    IrrationalLattices.SignRigidity.signOp k x = IrrationalLattices.Bridge12.signOp k x := by
  fin_cases k <;> (ext i; fin_cases i <;>
    simp [IrrationalLattices.SignRigidity.signOp, IrrationalLattices.Bridge12.signOp])

private lemma bridge_distinct
    (Q₁ Q₂ R₁ R₂ : Matrix (Fin 3) (Fin 3) ℚ)
    (hQ₁ : IrrationalLattices.Bridge12.IsPD (IrrationalLattices.Bridge12.castMat Q₁))
    (hQ₂ : Q₂.IsSymm)
    (hR₁ : IrrationalLattices.Bridge12.IsPD (IrrationalLattices.Bridge12.castMat R₁))
    (hR₂ : R₂.IsSymm)
    (X Y : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (l m : Fin 3 → ℝ)
    (hl01 : l 0 < l 1) (hl12 : l 1 < l 2) (hm01 : m 0 ≤ m 1) (hm12 : m 1 ≤ m 2)
    (hm0 : m 0 = l 0) (hm2 : m 2 = l 2)
    (hA1 : ∀ x, IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat Q₁) x =
      (X x 0) ^ 2 + (X x 1) ^ 2 + (X x 2) ^ 2)
    (hA2 : ∀ x, IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat Q₂) x =
      l 0 * (X x 0) ^ 2 + l 1 * (X x 1) ^ 2 + l 2 * (X x 2) ^ 2)
    (hB1 : ∀ x, IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat R₁) x =
      (Y x 0) ^ 2 + (Y x 1) ^ 2 + (Y x 2) ^ 2)
    (hB2 : ∀ x, IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat R₂) x =
      m 0 * (Y x 0) ^ 2 + m 1 * (Y x 1) ^ 2 + m 2 * (Y x 2) ^ 2)
    (hAB : ∀ v : Fin 3 → ℤ, v ≠ 0 → ∃ w : Fin 3 → ℤ, w ≠ 0 ∧
      IrrationalLattices.Bridge12.qformQ R₁ w = IrrationalLattices.Bridge12.qformQ Q₁ v ∧
      IrrationalLattices.Bridge12.qformQ R₂ w = IrrationalLattices.Bridge12.qformQ Q₂ v)
    (hBA : ∀ w : Fin 3 → ℤ, w ≠ 0 → ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      IrrationalLattices.Bridge12.qformQ Q₁ v = IrrationalLattices.Bridge12.qformQ R₁ w ∧
      IrrationalLattices.Bridge12.qformQ Q₂ v = IrrationalLattices.Bridge12.qformQ R₂ w) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧
      (∀ x : Fin 3 → ℝ, IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat R₁) x =
        IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat Q₁) ((U.map (Int.cast : ℤ → ℝ)).mulVec x)) ∧
      (∀ x : Fin 3 → ℝ, IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat R₂) x =
        IrrationalLattices.Bridge12.qform (IrrationalLattices.Bridge12.castMat Q₂) ((U.map (Int.cast : ℤ → ℝ)).mulVec x)) :=
  IrrationalLattices.Bridge12.distinct_eigs_equiv Q₁ Q₂ R₁ R₂ hQ₁ hQ₂ hR₁ hR₂ X Y l m
    hl01 hl12 hm01 hm12 hm0 hm2 hA1 hA2 hB1 hB2 hAB hBA
    (fun hrs h1 h2 h3 => IrrationalLattices.Spectral.repeated_cubic_roots_rat hrs h1 h2 h3)
    (fun X' Y' l₀ l₁ l₂ m₁ hl01' hl12' hm01' hm12' h1 h2 =>
      IrrationalLattices.Pencil.pencil_distinct_eigenvalues_abs_eq X' Y' hl01' hl12' hm01' hm12' h1 h2)
    (fun Λ₁ Λ₂ habs hdisc => by
      obtain ⟨k, hk⟩ := IrrationalLattices.SignRigidity.sign_rigidity_3d Λ₁ Λ₂ habs hdisc
      exact ⟨k, fun x hx => by rw [← signOp_compat]; exact hk x hx⟩)

private lemma bridge_watson (g₁ g₂ : IrrationalLattices.Bridge3.QForm2)
    (hg₁ : g₁.Reduced) (hg₂ : g₂.Reduced) (hval : g₁.values = g₂.values) :
    g₁ = g₂ ∨ (g₁ = ⟨g₁.a, g₁.a, g₁.a⟩ ∧ g₂ = ⟨g₁.a, 0, 3 * g₁.a⟩) ∨
      (g₂ = ⟨g₁.a, g₁.a, g₁.a⟩ ∧ g₁ = ⟨g₁.a, 0, 3 * g₁.a⟩) := by
  let b₁ : IrrationalLattices.Binary.BinForm := ⟨g₁.a, g₁.b, g₁.c⟩
  let b₂ : IrrationalLattices.Binary.BinForm := ⟨g₂.a, g₂.b, g₂.c⟩
  have h := IrrationalLattices.Binary.watson_reduced (f := b₁) (g := b₂) hg₁ hg₂ hval
  rcases h with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; cases g₁; cases g₂; simp [b₁, b₂] at heq; simp [heq]
  · right; left; cases g₁; cases g₂; simp [b₁, b₂] at h1 h2; simp [h1, h2]
  · right; right; cases g₁; cases g₂; simp [b₁, b₂] at h1 h2; simp [h1, h2]

private lemma bridge_gauss_watson (f g : IrrationalLattices.GaussShifts.BForm)
    (hf : f.Reduced) (hg : g.Reduced) (hval : f.values = g.values) :
    f = g ∨ (f = ⟨f.a, f.a, f.a⟩ ∧ g = ⟨f.a, 0, 3 * f.a⟩) ∨
      (g = ⟨f.a, f.a, f.a⟩ ∧ f = ⟨f.a, 0, 3 * f.a⟩) := by
  let b₁ : IrrationalLattices.Binary.BinForm := ⟨f.a, f.b, f.c⟩
  let b₂ : IrrationalLattices.Binary.BinForm := ⟨g.a, g.b, g.c⟩
  have h := IrrationalLattices.Binary.watson_reduced (f := b₁) (g := b₂) hf hg hval
  rcases h with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; cases f; cases g; simp [b₁, b₂] at heq; simp [heq]
  · right; left; cases f; cases g; simp [b₁, b₂] at h1 h2; simp [h1, h2]
  · right; right; cases f; cases g; simp [b₁, b₂] at h1 h2; simp [h1, h2]

end IrrationalLattices.Main

theorem OMA.solution : type_of% @OMA.S_irrational_lattices_same_powder_peak_positions.main := by
  intro A B hA hB hval hnotequiv hnotrat
  obtain ⟨r, α, As, Bs, hr2, _hα_li, hAs_li, hsym, hA_eq, hB_eq, hAB, hBA, hspec, q₀, hqA, hqB⟩ :=
    IrrationalLattices.QBasis.qbasis_decomposition A B hA hB hval hnotrat
  by_cases hr3 : 3 ≤ r
  · exfalso
    apply hnotequiv
    exact IrrationalLattices.Bridge12.r_ge_3_equiv hr3 α As Bs hAs_li hsym A B hA_eq hB_eq
      hAB hBA hspec q₀ hqA hqB
      IrrationalLattices.Spectral.congruence_to_identity
      IrrationalLattices.Spectral.symm_orth_diag
      IrrationalLattices.Spectral.symmDisc3_eq_eig_prod
      IrrationalLattices.Spectral.exists_distinct_eigs_of_dim_three
      IrrationalLattices.Spectral.simultaneous_diag
      IrrationalLattices.Spectral.spectrahedral_extremes_eq
      IrrationalLattices.Spectral.finite_gl3z_isometries
      IrrationalLattices.Main.bridge_distinct
  · have hr_eq : r = 2 := by omega
    subst hr_eq
    exact IrrationalLattices.Bridge3.r_eq_2_classification A B hA hB hnotequiv α As Bs
      hAs_li hsym hA_eq hB_eq hAB hBA hspec q₀ hqA hqB
      { hsuper := fun p₁ p₂ => by
          have h := IrrationalLattices.GaussShifts.superlattice_basis p₁ p₂
          dsimp only at h
          obtain ⟨hm_pos, hiff, e₁₁, e₁₂, e₂₁, e₂₂, c, hdet, hto, hfrom⟩ := h
          exact ⟨Nat.lcm p₁.den p₂.den, e₁₁, e₁₂, e₂₁, e₂₂, c, hm_pos, hdet, hiff, hto, hfrom⟩
        hgauss := fun g hg => IrrationalLattices.GaussShifts.gauss_reduction (f := ⟨g.a, g.b, g.c⟩) hg
        hwatson := IrrationalLattices.Main.bridge_watson
        hshifts := fun m g hg r₁ s₁ r₂ s₂ hfib =>
          IrrationalLattices.SameFormShifts.reduced_aut_of_fiber_values
            (A := ZMod m) (f := ⟨g.a, g.b, g.c⟩) hg r₁ s₁ r₂ s₂ hfib
        hsim := IrrationalLattices.Spectral.simultaneous_diag
        hspecex := IrrationalLattices.Spectral.spectrahedral_extremes_eq
        hdistinct := IrrationalLattices.Main.bridge_distinct
        hrep_gen := fun R₁ R₂ hR₁ hR₂ Z ev hev01 hev12 h1 h2 =>
          IrrationalLattices.Bridge12.repeated_gen_eigs_rat R₁ R₂ hR₁ hR₂ Z ev hev01 hev12 h1 h2
            (fun hrs a1 a2 a3 => IrrationalLattices.Spectral.repeated_cubic_roots_rat hrs a1 a2 a3)
        hmid_strict := fun Q₁ Q₂ R₁ R₂ hQ₁ hQ₂ hR₁ hR₂ X' Y' l' m' hl01 hl12 hm01 hm12 hm0 hm2 hA1 hA2 hB1 hB2 hBA' =>
          IrrationalLattices.Bridge12.middle_eigenvalue_strict Q₁ Q₂ R₁ R₂ hQ₁ hQ₂ hR₁ hR₂ X' Y' l' m'
            hl01 hl12 hm01 hm12 hm0 hm2 hA1 hA2 hB1 hB2 hBA'
            (fun hrs a1 a2 a3 => IrrationalLattices.Spectral.repeated_cubic_roots_rat hrs a1 a2 a3)
        hrank1 := fun H hH Z c hc hq => IrrationalLattices.Bridge12.rank1_rational_line H hH Z hc hq
        htwo_ker := fun r' i₀ hi₀ => IrrationalLattices.Bridge12.two_indep_int_in_ker r' hi₀
        hnot_sq := IrrationalLattices.Bridge12.not_all_rat_sq_ratio_of_pd_bin
        hhex_rigid := fun ha p₁₁ p₁₂ p₂₁ p₂₂ hk =>
          IrrationalLattices.GaussShifts.hex_shift_rigidity ha p₁₁ p₁₂ p₂₁ p₂₂
            IrrationalLattices.Main.bridge_gauss_watson hk }
