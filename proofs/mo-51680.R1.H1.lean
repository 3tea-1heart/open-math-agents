import OMAReductions.R_mo_51680_R1

-- Proof of mo-51680.R1.H1: passing the perturbation inequality to a subgroup K
-- by lifting operators diagonally across left cosets of K in G.

namespace OMA.P_mo_51680_R1_H1

open scoped BigOperators

section Helpers

variable {ι : Type}

private noncomputable abbrev L2 (α : Type) := lp (fun _ : α => ℂ) 2

private lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num

private lemma norm_sq_eq_tsum (f : L2 ι) :
    ‖f‖ ^ 2 = ∑' x : ι, ‖(f : ι → ℂ) x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos f
  simpa [ENNReal.toReal_ofNat] using h

private lemma summable_norm_sq (f : L2 ι) :
    Summable (fun x : ι => ‖(f : ι → ℂ) x‖ ^ 2) := by
  have h := (memℓp_gen_iff two_toReal_pos).mp (lp.memℓp f)
  simpa [ENNReal.toReal_ofNat] using h

private lemma memℓp_two_iff (f : ι → ℂ) :
    Memℓp f 2 ↔ Summable (fun x : ι => ‖f x‖ ^ 2) := by
  have h := memℓp_gen_iff (E := fun _ : ι => ℂ) two_toReal_pos (f := f)
  simpa [ENNReal.toReal_ofNat] using h

private noncomputable def leftShiftVec {G : Type} [Group G] (g : G) (f : L2 G) : L2 G :=
  ⟨fun x => (f : G → ℂ) (g⁻¹ * x),
    (memℓp_two_iff _).mpr ((Equiv.mulLeft g⁻¹).summable_iff.mpr (summable_norm_sq f))⟩

private lemma leftShiftVec_norm {G : Type} [Group G] (g : G) (f : L2 G) :
    ‖leftShiftVec g f‖ = ‖f‖ := by
  have hsq : ‖leftShiftVec g f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖(f : G → ℂ) x‖ ^ 2)
  nlinarith [norm_nonneg f, norm_nonneg (leftShiftVec g f)]

private noncomputable def leftShift {G : Type} [Group G] (g : G) : L2 G →L[ℂ] L2 G :=
  LinearMap.mkContinuous
    { toFun := leftShiftVec g
      map_add' := fun f₁ f₂ => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
    1
    (fun f => by simpa [one_mul] using (leftShiftVec_norm g f).le)

private lemma leftShift_apply {G : Type} [Group G] (g : G) (f : L2 G) (x : G) :
    (leftShift g f : G → ℂ) x = (f : G → ℂ) (g⁻¹ * x) := rfl

private lemma leftShift_single {G : Type} [Group G] [DecidableEq G] (g x : G) :
    leftShift g (lp.single 2 x (1 : ℂ)) = lp.single 2 (g * x) (1 : ℂ) := by
  ext y
  rw [leftShift_apply, lp.single_apply, lp.single_apply]
  by_cases h : y = g * x
  · subst h
    simp
  · have h' : g⁻¹ * y ≠ x := fun he => h (by rw [← he, mul_inv_cancel_left])
    simp [h, h']

private lemma leftShift_norm_le {G : Type} [Group G] (g : G) : ‖leftShift g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖leftShiftVec g f‖ ≤ 1 * ‖f‖
  rw [leftShiftVec_norm, one_mul]

private lemma repr_comp_lam {G : Type} [Group G]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H)
    (hlam : ∀ g x, lam g (b x) = b (g * x)) (g : G) (v : H) :
    b.repr (lam g v) = leftShift g (b.repr v) := by
  classical
  let f1 : H →L[ℂ] L2 G := b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (lam g)
  let f2 : H →L[ℂ] L2 G := (leftShift g).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : HasSum (fun i => (b.repr v : G → ℂ) i • f1 (b i)) (f1 v) := by
    have := (b.hasSum_repr v).map f1 f1.continuous
    simpa only [Function.comp_def, map_smul] using this
  have h2 : HasSum (fun i => (b.repr v : G → ℂ) i • f2 (b i)) (f2 v) := by
    have := (b.hasSum_repr v).map f2 f2.continuous
    simpa only [Function.comp_def, map_smul] using this
  have hfun : (fun i => (b.repr v : G → ℂ) i • f1 (b i)) =
      (fun i => (b.repr v : G → ℂ) i • f2 (b i)) := by
    funext i
    congr 1
    change b.repr (lam g (b i)) = leftShift g (b.repr (b i))
    rw [hlam g i, b.repr_self, b.repr_self, leftShift_single]
  rw [hfun] at h1
  exact h1.unique h2

end Helpers

section CosetLift

variable {G : Type} [Group G] (K : Subgroup G)

private def q0 : G ⧸ K := ((1 : G) : G ⧸ K)

private noncomputable def cosetRep (q : G ⧸ K) : G := by
  classical
  exact if q = q0 K then 1 else Quotient.out q

private lemma coe_cosetRep (q : G ⧸ K) : ((cosetRep K q : G) : G ⧸ K) = q := by
  classical
  unfold cosetRep
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq q

private lemma cosetRep_q0 : cosetRep K (q0 K) = 1 := by
  classical
  simp [cosetRep]

private noncomputable def cosetEquiv : (G ⧸ K) × K ≃ G where
  toFun p := cosetRep K p.1 * (p.2 : G)
  invFun x :=
    let q : G ⧸ K := (x : G ⧸ K)
    (q, ⟨(cosetRep K q)⁻¹ * x, (QuotientGroup.eq).mp (coe_cosetRep K q)⟩)
  left_inv p := by
    rcases p with ⟨q, k⟩
    have hq : ((cosetRep K q * (k : G) : G) : G ⧸ K) = q := by
      have hk : ((cosetRep K q * (k : G) : G) : G ⧸ K) = ((cosetRep K q : G) : G ⧸ K) := by
        rw [QuotientGroup.eq]
        simp [k.2]
      exact hk.trans (coe_cosetRep K q)
    ext
    · exact hq
    · dsimp
      rw [hq]
      simp
  right_inv x := by
    dsimp
    simp

private lemma cosetEquiv_apply (q : G ⧸ K) (k : K) :
    cosetEquiv K (q, k) = cosetRep K q * (k : G) := rfl

private lemma cosetEquiv_mem_K_iff (q : G ⧸ K) (k : K) :
    cosetEquiv K (q, k) ∈ K ↔ q = q0 K := by
  constructor
  · intro hmem
    have hq1 : ((cosetEquiv K (q, k) : G) : G ⧸ K) = q0 K := by
      unfold q0
      rw [QuotientGroup.eq]
      simpa using K.inv_mem hmem
    have hq2 : ((cosetEquiv K (q, k) : G) : G ⧸ K) = q := by
      have h1 := (cosetEquiv K).left_inv (q, k)
      have := congrArg Prod.fst h1
      simpa [cosetEquiv] using this
    exact hq2.symm.trans hq1
  · intro hq
    subst hq
    rw [cosetEquiv_apply, cosetRep_q0, one_mul]
    exact k.2

private noncomputable def slice (f : L2 G) (q : G ⧸ K) : L2 K :=
  ⟨fun k : K => (f : G → ℂ) (cosetRep K q * (k : G)),
    (memℓp_two_iff _).mpr <| (summable_norm_sq f).comp_injective fun _ _ h =>
      Subtype.ext (mul_left_cancel h)⟩

private lemma slice_apply (f : L2 G) (q : G ⧸ K) (k : K) :
    (slice K f q : K → ℂ) k = (f : G → ℂ) (cosetRep K q * (k : G)) := rfl

private lemma summable_prod_slice (f : L2 G) :
    Summable (fun p : (G ⧸ K) × K => ‖(f : G → ℂ) (cosetRep K p.1 * (p.2 : G))‖ ^ 2) :=
  (cosetEquiv K).summable_iff.mpr (summable_norm_sq f)

private lemma summable_norm_sq_slice (f : L2 G) :
    Summable (fun q : G ⧸ K => ‖slice K f q‖ ^ 2) := by
  have hprod := summable_prod_slice K f
  have h := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hprod).2
  have heq : (fun q : G ⧸ K => ∑' k : K, ‖(f : G → ℂ) (cosetRep K q * (k : G))‖ ^ 2) =
      (fun q : G ⧸ K => ‖slice K f q‖ ^ 2) := by
    funext q
    rw [norm_sq_eq_tsum]
    rfl
  rwa [heq] at h

private lemma tsum_norm_sq_slice (f : L2 G) :
    (∑' q : G ⧸ K, ‖slice K f q‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  rw [← (cosetEquiv K).tsum_eq (fun x => ‖(f : G → ℂ) x‖ ^ 2)]
  change (∑' q : G ⧸ K, ‖slice K f q‖ ^ 2) =
    ∑' p : (G ⧸ K) × K, ‖(f : G → ℂ) (cosetRep K p.1 * (p.2 : G))‖ ^ 2
  rw [(summable_prod_slice K f).tsum_prod]
  congr 1
  funext q
  rw [norm_sq_eq_tsum]
  rfl

private lemma slice_norm_le (f : L2 G) (q : G ⧸ K) : ‖slice K f q‖ ≤ ‖f‖ := by
  have hle : ‖slice K f q‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← tsum_norm_sq_slice K f]
    exact (summable_norm_sq_slice K f).le_tsum q (fun _ _ => sq_nonneg _)
  nlinarith [norm_nonneg f, norm_nonneg (slice K f q)]

private noncomputable def sliceCLM (q : G ⧸ K) : L2 G →L[ℂ] L2 K :=
  LinearMap.mkContinuous
    { toFun := fun f => slice K f q
      map_add' := fun f₁ f₂ => by ext k; rfl
      map_smul' := fun c f => by ext k; rfl }
    1
    (fun f => by simpa [one_mul] using slice_norm_le K f q)

private lemma sliceCLM_norm_le (q : G ⧸ K) : ‖sliceCLM K q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖slice K f q‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact slice_norm_le K f q

private noncomputable def embedFun (v : L2 K) (x : G) : ℂ := by
  classical
  exact if hx : x ∈ K then (v : K → ℂ) ⟨x, hx⟩ else 0

private lemma embedFun_memℓp (v : L2 K) : Memℓp (embedFun K v) 2 := by
  classical
  rw [memℓp_two_iff, ← (cosetEquiv K).summable_iff]
  have h1 : ∀ q : G ⧸ K, Summable (fun k : K => ‖embedFun K v (cosetEquiv K (q, k))‖ ^ 2) := by
    intro q
    by_cases hq : q = q0 K
    · subst hq
      have heq : (fun k : K => ‖embedFun K v (cosetEquiv K (q0 K, k))‖ ^ 2) =
          (fun k : K => ‖(v : K → ℂ) k‖ ^ 2) := by
        funext k
        unfold embedFun
        have hmem : cosetEquiv K (q0 K, k) ∈ K := (cosetEquiv_mem_K_iff K (q0 K) k).mpr rfl
        have hsub : (⟨cosetEquiv K (q0 K, k), hmem⟩ : K) = k :=
          Subtype.ext ((cosetEquiv_apply K (q0 K) k).trans (by rw [cosetRep_q0, one_mul]))
        simp [hmem, hsub]
      rw [heq]
      exact summable_norm_sq v
    · have heq : (fun k : K => ‖embedFun K v (cosetEquiv K (q, k))‖ ^ 2) = fun _ => 0 := by
        funext k
        unfold embedFun
        have hnot : cosetEquiv K (q, k) ∉ K := fun h => hq ((cosetEquiv_mem_K_iff K q k).mp h)
        simp [hnot]
      rw [heq]
      exact summable_zero
  have h2 : Summable (fun q : G ⧸ K =>
      ∑' k : K, ‖embedFun K v (cosetEquiv K (q, k))‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := {q0 K})
    intro q hq
    simp only [Finset.mem_singleton] at hq
    have hzero : (fun k : K => ‖embedFun K v (cosetEquiv K (q, k))‖ ^ 2) = fun _ => 0 := by
      funext k
      unfold embedFun
      have hnot : cosetEquiv K (q, k) ∉ K := fun h => hq ((cosetEquiv_mem_K_iff K q k).mp h)
      simp [hnot]
    rw [hzero, tsum_zero]
  exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨h1, h2⟩

private noncomputable def embedVec (v : L2 K) : L2 G :=
  ⟨embedFun K v, embedFun_memℓp K v⟩

private lemma embedVec_norm (v : L2 K) : ‖embedVec K v‖ = ‖v‖ := by
  classical
  have hsq : ‖embedVec K v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    rw [← (cosetEquiv K).tsum_eq]
    have hsum : Summable (fun p : (G ⧸ K) × K => ‖embedFun K v (cosetEquiv K p)‖ ^ 2) :=
      (cosetEquiv K).summable_iff.mpr ((memℓp_two_iff _).mp (embedFun_memℓp K v))
    change (∑' p : (G ⧸ K) × K, ‖embedFun K v (cosetEquiv K p)‖ ^ 2) = _
    rw [hsum.tsum_prod, tsum_eq_single (q0 K)]
    · congr 1; funext k
      unfold embedFun
      have hmem : cosetEquiv K (q0 K, k) ∈ K := (cosetEquiv_mem_K_iff K (q0 K) k).mpr rfl
      have hsub : (⟨cosetEquiv K (q0 K, k), hmem⟩ : K) = k :=
        Subtype.ext ((cosetEquiv_apply K (q0 K) k).trans (by rw [cosetRep_q0, one_mul]))
      simp [hmem, hsub]
    · intro q hq
      have hzero : (fun k : K => ‖embedFun K v (cosetEquiv K (q, k))‖ ^ 2) = fun _ => 0 := by
        funext k
        unfold embedFun
        have hnot : cosetEquiv K (q, k) ∉ K := fun h => hq ((cosetEquiv_mem_K_iff K q k).mp h)
        simp [hnot]
      rw [hzero, tsum_zero]
  nlinarith [norm_nonneg v, norm_nonneg (embedVec K v)]

private noncomputable def embedCLM : L2 K →L[ℂ] L2 G :=
  LinearMap.mkContinuous
    { toFun := embedVec K
      map_add' := fun v₁ v₂ => by
        classical
        ext x; change embedFun K (v₁ + v₂) x = embedFun K v₁ x + embedFun K v₂ x
        unfold embedFun; split_ifs <;> simp
      map_smul' := fun c v => by
        classical
        ext x; change embedFun K (c • v) x = c * embedFun K v x
        unfold embedFun; split_ifs <;> simp }
    1
    (fun v => by simpa [one_mul] using (embedVec_norm K v).le)

private lemma embedCLM_norm_le : ‖embedCLM K‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖embedVec K v‖ ≤ 1 * ‖v‖
  rw [embedVec_norm, one_mul]

private lemma sliceCLM_q0_embedCLM (v : L2 K) :
    sliceCLM K (q0 K) (embedCLM K v) = v := by
  classical
  ext k
  change embedFun K v (cosetRep K (q0 K) * (k : G)) = (v : K → ℂ) k
  rw [cosetRep_q0, one_mul]
  unfold embedFun
  rw [dif_pos k.2]

private lemma leftShift_embedCLM (k : K) (v : L2 K) :
    leftShift (k : G) (embedCLM K v) = embedCLM K (leftShift k v) := by
  classical
  ext x
  change embedFun K v ((k : G)⁻¹ * x) = embedFun K (leftShift k v) x
  unfold embedFun
  by_cases hx : x ∈ K
  · have hx' : (k : G)⁻¹ * x ∈ K := K.mul_mem (K.inv_mem k.2) hx
    rw [dif_pos hx', dif_pos hx]
    rfl
  · have hx' : (k : G)⁻¹ * x ∉ K := fun h => hx (by simpa using K.mul_mem k.2 h)
    rw [dif_neg hx', dif_neg hx]

private lemma sliceCLM_q0_leftShift (k : K) (f : L2 G) :
    sliceCLM K (q0 K) (leftShift (k : G) f) = leftShift k (sliceCLM K (q0 K) f) := by
  ext x
  change (leftShift (k : G) f : G → ℂ) (cosetRep K (q0 K) * (x : G)) =
    (sliceCLM K (q0 K) f : K → ℂ) (k⁻¹ * x)
  rw [leftShift_apply, cosetRep_q0, one_mul]
  change (f : G → ℂ) ((k : G)⁻¹ * (x : G)) = (f : G → ℂ) (cosetRep K (q0 K) * ((k⁻¹ * x : K) : G))
  rw [cosetRep_q0, one_mul]
  rfl

private noncomputable def liftFun (T : L2 K →L[ℂ] L2 K) (f : L2 G) (x : G) : ℂ :=
  (T (slice K f ((cosetEquiv K).symm x).1) : K → ℂ) ((cosetEquiv K).symm x).2

private lemma liftFun_coset (T : L2 K →L[ℂ] L2 K) (f : L2 G) (q : G ⧸ K) (k : K) :
    liftFun K T f (cosetRep K q * (k : G)) = (T (slice K f q) : K → ℂ) k := by
  unfold liftFun
  rw [← cosetEquiv_apply, (cosetEquiv K).symm_apply_apply]

private lemma liftFun_memℓp (T : L2 K →L[ℂ] L2 K) (f : L2 G) :
    Memℓp (liftFun K T f) 2 := by
  rw [memℓp_two_iff, ← (cosetEquiv K).summable_iff]
  have h1 : ∀ q : G ⧸ K,
      Summable (fun k : K => ‖liftFun K T f (cosetEquiv K (q, k))‖ ^ 2) := by
    intro q
    simpa only [cosetEquiv_apply, liftFun_coset] using summable_norm_sq (T (slice K f q))
  have h2 : Summable (fun q : G ⧸ K =>
      ∑' k : K, ‖liftFun K T f (cosetEquiv K (q, k))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun q => tsum_nonneg (fun _ => sq_nonneg _))
      (fun q => ?_) ((summable_norm_sq_slice K f).mul_left (‖T‖ ^ 2))
    have heq : (∑' k : K, ‖liftFun K T f (cosetEquiv K (q, k))‖ ^ 2) = ‖T (slice K f q)‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      congr 1; funext k
      rw [cosetEquiv_apply, liftFun_coset]
    rw [heq]
    have hle := T.le_opNorm (slice K f q)
    nlinarith [norm_nonneg (T (slice K f q)), norm_nonneg T, norm_nonneg (slice K f q)]
  exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨h1, h2⟩

private noncomputable def liftVec (T : L2 K →L[ℂ] L2 K) (f : L2 G) : L2 G :=
  ⟨liftFun K T f, liftFun_memℓp K T f⟩

private lemma liftVec_norm_le (T : L2 K →L[ℂ] L2 K) (f : L2 G) :
    ‖liftVec K T f‖ ≤ ‖T‖ * ‖f‖ := by
  have hsq : ‖liftVec K T f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_tsum, ← (cosetEquiv K).tsum_eq]
    have hsum : Summable (fun p : (G ⧸ K) × K => ‖liftFun K T f (cosetEquiv K p)‖ ^ 2) :=
      (cosetEquiv K).summable_iff.mpr ((memℓp_two_iff _).mp (liftFun_memℓp K T f))
    change (∑' p : (G ⧸ K) × K, ‖liftFun K T f (cosetEquiv K p)‖ ^ 2) ≤ _
    rw [hsum.tsum_prod, ← tsum_norm_sq_slice K f, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_)
      (((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hsum).2)
      ((summable_norm_sq_slice K f).mul_left (‖T‖ ^ 2))
    have heq : (∑' k : K, ‖liftFun K T f (cosetEquiv K (q, k))‖ ^ 2) =
        ‖T (slice K f q)‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      congr 1; funext k
      rw [cosetEquiv_apply, liftFun_coset]
    rw [heq]
    have hle := T.le_opNorm (slice K f q)
    nlinarith [norm_nonneg (T (slice K f q)), norm_nonneg T, norm_nonneg (slice K f q),
      mul_nonneg (norm_nonneg T) (norm_nonneg (slice K f q))]
  nlinarith [norm_nonneg (liftVec K T f), mul_nonneg (norm_nonneg T) (norm_nonneg f)]

private noncomputable def liftOp (T : L2 K →L[ℂ] L2 K) : L2 G →L[ℂ] L2 G :=
  LinearMap.mkContinuous
    { toFun := liftVec K T
      map_add' := fun f₁ f₂ => by
        ext x
        have hadd : slice K (f₁ + f₂) ((cosetEquiv K).symm x).1 =
            slice K f₁ ((cosetEquiv K).symm x).1 + slice K f₂ ((cosetEquiv K).symm x).1 := by
          ext k; rfl
        change liftFun K T (f₁ + f₂) x = liftFun K T f₁ x + liftFun K T f₂ x
        unfold liftFun
        rw [hadd, map_add]
        rfl
      map_smul' := fun c f => by
        ext x
        have hsmul : slice K (c • f) ((cosetEquiv K).symm x).1 =
            c • slice K f ((cosetEquiv K).symm x).1 := by
          ext k; rfl
        change liftFun K T (c • f) x = c * liftFun K T f x
        unfold liftFun
        rw [hsmul, map_smul]
        rfl }
    ‖T‖
    (liftVec_norm_le K T)

private lemma slice_liftOp (T : L2 K →L[ℂ] L2 K) (f : L2 G) (q : G ⧸ K) :
    slice K (liftOp K T f) q = T (slice K f q) := by
  ext k
  exact liftFun_coset K T f q k

private lemma slice_leftShift (g : G) (f : L2 G) (q : G ⧸ K) :
    slice K (leftShift g f) q =
      leftShift (⟨(cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K))⁻¹ * (g⁻¹ * cosetRep K q),
        (QuotientGroup.eq).mp (coe_cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K))⟩ : K)⁻¹
        (slice K f ((g⁻¹ * cosetRep K q : G) : G ⧸ K)) := by
  ext k
  rw [slice_apply, leftShift_apply, leftShift_apply, slice_apply]
  have hmul : g⁻¹ * (cosetRep K q * (k : G)) =
      cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K) *
        (((⟨(cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K))⁻¹ * (g⁻¹ * cosetRep K q),
          (QuotientGroup.eq).mp (coe_cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K))⟩ : K)⁻¹⁻¹ * k : K) : G) := by
    simp only [inv_inv, Subgroup.coe_mul]
    group
  rw [hmul]

private lemma slice_comm_bound (T : L2 K →L[ℂ] L2 K) (g : G)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ k : K, ‖leftShift k * T - T * leftShift k‖ ≤ M) :
    ‖leftShift g * liftOp K T - liftOp K T * leftShift g‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  let D : L2 G := (leftShift g * liftOp K T - liftOp K T * leftShift g) f
  have hsq : ‖D‖ ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := by
    rw [← tsum_norm_sq_slice K D]
    let eQ : (G ⧸ K) ≃ (G ⧸ K) :=
      { toFun := fun q => ((g⁻¹ * cosetRep K q : G) : G ⧸ K)
        invFun := fun q => ((g * cosetRep K q : G) : G ⧸ K)
        left_inv := fun q => by
          have h1 : ((g⁻¹ * cosetRep K q : G) : G ⧸ K) =
              ((cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K) : G) : G ⧸ K) :=
            (coe_cosetRep K _).symm
          have hmem : (g⁻¹ * cosetRep K q)⁻¹ *
              cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K) ∈ K :=
            (QuotientGroup.eq).mp h1
          have h2 : ((g * cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K) : G) : G ⧸ K) =
              ((cosetRep K q : G) : G ⧸ K) := by
            rw [QuotientGroup.eq]
            have : (g * cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K))⁻¹ * cosetRep K q =
                ((g⁻¹ * cosetRep K q)⁻¹ *
                  cosetRep K ((g⁻¹ * cosetRep K q : G) : G ⧸ K))⁻¹ := by
              group
            rw [this]
            exact K.inv_mem hmem
          exact h2.trans (coe_cosetRep K q)
        right_inv := fun q => by
          have h1 : ((g * cosetRep K q : G) : G ⧸ K) =
              ((cosetRep K ((g * cosetRep K q : G) : G ⧸ K) : G) : G ⧸ K) :=
            (coe_cosetRep K _).symm
          have hmem : (g * cosetRep K q)⁻¹ *
              cosetRep K ((g * cosetRep K q : G) : G ⧸ K) ∈ K :=
            (QuotientGroup.eq).mp h1
          have h2 : ((g⁻¹ * cosetRep K ((g * cosetRep K q : G) : G ⧸ K) : G) : G ⧸ K) =
              ((cosetRep K q : G) : G ⧸ K) := by
            rw [QuotientGroup.eq]
            have : (g⁻¹ * cosetRep K ((g * cosetRep K q : G) : G ⧸ K))⁻¹ * cosetRep K q =
                ((g * cosetRep K q)⁻¹ *
                  cosetRep K ((g * cosetRep K q : G) : G ⧸ K))⁻¹ := by
              group
            rw [this]
            exact K.inv_mem hmem
          exact h2.trans (coe_cosetRep K q) }
    have hsum_eq : (∑' q : G ⧸ K, M ^ 2 * ‖slice K f (eQ q)‖ ^ 2) = M ^ 2 * ‖f‖ ^ 2 := by
      rw [tsum_mul_left, eQ.tsum_eq (fun q => ‖slice K f q‖ ^ 2), tsum_norm_sq_slice K f]
    rw [← hsum_eq]
    have hsum_rhs : Summable (fun q : G ⧸ K => M ^ 2 * ‖slice K f (eQ q)‖ ^ 2) :=
      (eQ.summable_iff.mpr (summable_norm_sq_slice K f)).mul_left (M ^ 2)
    refine Summable.tsum_le_tsum (fun q => ?_) (summable_norm_sq_slice K D) hsum_rhs
    let q' : G ⧸ K := eQ q
    let h : K := ⟨(cosetRep K q')⁻¹ * (g⁻¹ * cosetRep K q),
      (QuotientGroup.eq).mp (coe_cosetRep K q')⟩
    have hsliceD : slice K D q = (leftShift h⁻¹ * T - T * leftShift h⁻¹) (slice K f q') := by
      have hs1 : slice K (leftShift g (liftOp K T f)) q =
          leftShift h⁻¹ (T (slice K f q')) := by
        rw [slice_leftShift K g (liftOp K T f) q, slice_liftOp K T f _]
        rfl
      have hs2 : slice K (liftOp K T (leftShift g f)) q =
          T (leftShift h⁻¹ (slice K f q')) := by
        rw [slice_liftOp K T (leftShift g f) q, slice_leftShift K g f q]
        rfl
      ext k
      have hsub : (slice K D q : K → ℂ) k =
          (slice K (leftShift g (liftOp K T f)) q : K → ℂ) k -
            (slice K (liftOp K T (leftShift g f)) q : K → ℂ) k := rfl
      rw [hsub, hs1, hs2]
      rfl
    rw [hsliceD]
    have hle1 := (leftShift h⁻¹ * T - T * leftShift h⁻¹).le_opNorm (slice K f q')
    have hle2 := hbound h⁻¹
    have hle3 : ‖(leftShift h⁻¹ * T - T * leftShift h⁻¹) (slice K f q')‖ ≤
        M * ‖slice K f q'‖ := hle1.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _))
    nlinarith [norm_nonneg ((leftShift h⁻¹ * T - T * leftShift h⁻¹) (slice K f q')),
      mul_nonneg hM (norm_nonneg (slice K f q'))]
  have hsq' : ‖D‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by rw [mul_pow]; exact hsq
  nlinarith [norm_nonneg D, mul_nonneg hM (norm_nonneg f)]

private lemma slice_liftOp_embed (T : L2 K →L[ℂ] L2 K) (v : L2 K) :
    sliceCLM K (q0 K) (liftOp K T (embedCLM K v)) = T v := by
  change slice K (liftOp K T (embedCLM K v)) (q0 K) = T v
  rw [slice_liftOp K T (embedCLM K v) (q0 K)]
  exact congrArg T (sliceCLM_q0_embedCLM K v)

end CosetLift

end OMA.P_mo_51680_R1_H1

theorem OMA.solution : OMA.R_mo_51680_R1.H1 := by
  intro G _ _ H _ _ _ b lam C hC hlam hpert s
  let K := Subgroup.closure (s : Set G)
  let L := lp (fun _ : K => ℂ) 2
  let d : HilbertBasis K ℂ L := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L)
  let ρ : K → L →L[ℂ] L := fun k => OMA.P_mo_51680_R1_H1.leftShift k
  refine ⟨L, inferInstance, inferInstance, inferInstance, d, ρ, ?_, ?_⟩
  · intro k x
    classical
    have hd : ∀ y : K, d y = lp.single 2 y (1 : ℂ) := fun y => by
      have := d.repr_self y
      simpa [d] using this
    rw [hd x, hd (k * x)]
    exact OMA.P_mo_51680_R1_H1.leftShift_single k x
  · intro T
    let eH : H ≃L[ℂ] lp (fun _ : G => ℂ) 2 := b.repr.toContinuousLinearEquiv
    let Ttilde : H →L[ℂ] H := eH.symm.toContinuousLinearMap.comp
      ((OMA.P_mo_51680_R1_H1.liftOp K T).comp eH.toContinuousLinearMap)
    let M : ℝ := ⨆ k : K, ‖ρ k * T - T * ρ k‖
    have hbddK : BddAbove (Set.range fun k : K => ‖ρ k * T - T * ρ k‖) := by
      refine ⟨2 * ‖T‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 : ‖ρ k * T‖ ≤ ‖T‖ := by
        change ‖(ρ k).comp T‖ ≤ ‖T‖
        have := (ContinuousLinearMap.opNorm_comp_le (ρ k) T).trans
          (mul_le_mul_of_nonneg_right (OMA.P_mo_51680_R1_H1.leftShift_norm_le k) (norm_nonneg T))
        simpa using this
      have h2 : ‖T * ρ k‖ ≤ ‖T‖ := by
        change ‖T.comp (ρ k)‖ ≤ ‖T‖
        have := (ContinuousLinearMap.opNorm_comp_le T (ρ k)).trans
          (mul_le_mul_of_nonneg_left (OMA.P_mo_51680_R1_H1.leftShift_norm_le k) (norm_nonneg T))
        simpa using this
      calc ‖ρ k * T - T * ρ k‖ ≤ ‖ρ k * T‖ + ‖T * ρ k‖ := norm_sub_le _ _
        _ ≤ 2 * ‖T‖ := by linarith
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_ciSup hbddK (1 : K))
    have hM_ge : ∀ k : K, ‖ρ k * T - T * ρ k‖ ≤ M := fun k => le_ciSup hbddK k
    have hcommG : ∀ g : G, ‖lam g * Ttilde - Ttilde * lam g‖ ≤ M := by
      intro g
      apply ContinuousLinearMap.opNorm_le_bound _ hM_nonneg
      intro v
      have hconj : b.repr ((lam g * Ttilde - Ttilde * lam g) v) =
          (OMA.P_mo_51680_R1_H1.leftShift g * OMA.P_mo_51680_R1_H1.liftOp K T -
            OMA.P_mo_51680_R1_H1.liftOp K T * OMA.P_mo_51680_R1_H1.leftShift g) (b.repr v) := by
        change b.repr (lam g (Ttilde v) - Ttilde (lam g v)) = _
        rw [map_sub]
        have h1 : b.repr (lam g (Ttilde v)) =
            OMA.P_mo_51680_R1_H1.leftShift g (OMA.P_mo_51680_R1_H1.liftOp K T (b.repr v)) := by
          rw [OMA.P_mo_51680_R1_H1.repr_comp_lam b lam hlam g (Ttilde v)]
          congr 1
          change b.repr (b.repr.symm (OMA.P_mo_51680_R1_H1.liftOp K T (b.repr v))) = _
          simp
        have h2 : b.repr (Ttilde (lam g v)) =
            OMA.P_mo_51680_R1_H1.liftOp K T (OMA.P_mo_51680_R1_H1.leftShift g (b.repr v)) := by
          rw [← OMA.P_mo_51680_R1_H1.repr_comp_lam b lam hlam g v]
          change b.repr (b.repr.symm (OMA.P_mo_51680_R1_H1.liftOp K T (b.repr (lam g v)))) = _
          simp
        rw [h1, h2]
        rfl
      have hnorm : ‖(lam g * Ttilde - Ttilde * lam g) v‖ =
          ‖(OMA.P_mo_51680_R1_H1.leftShift g * OMA.P_mo_51680_R1_H1.liftOp K T -
            OMA.P_mo_51680_R1_H1.liftOp K T * OMA.P_mo_51680_R1_H1.leftShift g) (b.repr v)‖ := by
        rw [← hconj, b.repr.norm_map]
      rw [hnorm]
      have hbound := OMA.P_mo_51680_R1_H1.slice_comm_bound K T g M hM_nonneg hM_ge
      calc ‖(OMA.P_mo_51680_R1_H1.leftShift g * OMA.P_mo_51680_R1_H1.liftOp K T -
              OMA.P_mo_51680_R1_H1.liftOp K T * OMA.P_mo_51680_R1_H1.leftShift g) (b.repr v)‖
          ≤ ‖OMA.P_mo_51680_R1_H1.leftShift g * OMA.P_mo_51680_R1_H1.liftOp K T -
              OMA.P_mo_51680_R1_H1.liftOp K T * OMA.P_mo_51680_R1_H1.leftShift g‖ * ‖b.repr v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖b.repr v‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ = M * ‖v‖ := by rw [b.repr.norm_map]
    have hsupG : (⨆ g : G, ‖lam g * Ttilde - Ttilde * lam g‖) ≤ M :=
      ciSup_le hcommG
    have hinf_le : Metric.infDist T {S : L →L[ℂ] L | ∀ k, S * ρ k = ρ k * S} ≤
        Metric.infDist Ttilde {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} := by
      have hne : ({S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S}).Nonempty :=
        ⟨0, fun g => by simp⟩
      rw [Metric.le_infDist hne]
      intro S hS
      let pi : H →L[ℂ] L := (OMA.P_mo_51680_R1_H1.sliceCLM K (OMA.P_mo_51680_R1_H1.q0 K)).comp
        eH.toContinuousLinearMap
      let iota : L →L[ℂ] H := eH.symm.toContinuousLinearMap.comp
        (OMA.P_mo_51680_R1_H1.embedCLM K)
      let S0 : L →L[ℂ] L := pi.comp (S.comp iota)
      have hS0_mem : S0 ∈ {S : L →L[ℂ] L | ∀ k, S * ρ k = ρ k * S} := by
        intro k
        apply ContinuousLinearMap.ext
        intro v
        change pi (S (iota (ρ k v))) = ρ k (pi (S (iota v)))
        have hi : iota (ρ k v) = lam (k : G) (iota v) := by
          apply b.repr.injective
          rw [OMA.P_mo_51680_R1_H1.repr_comp_lam b lam hlam (k : G) (iota v)]
          change b.repr (b.repr.symm (OMA.P_mo_51680_R1_H1.embedCLM K (ρ k v))) =
            OMA.P_mo_51680_R1_H1.leftShift (k : G)
              (b.repr (b.repr.symm (OMA.P_mo_51680_R1_H1.embedCLM K v)))
          simp only [LinearIsometryEquiv.apply_symm_apply]
          exact (OMA.P_mo_51680_R1_H1.leftShift_embedCLM K k v).symm
        have hp : ∀ w : H, pi (lam (k : G) w) = ρ k (pi w) := fun w => by
          change OMA.P_mo_51680_R1_H1.sliceCLM K (OMA.P_mo_51680_R1_H1.q0 K)
              (b.repr (lam (k : G) w)) =
            ρ k (OMA.P_mo_51680_R1_H1.sliceCLM K (OMA.P_mo_51680_R1_H1.q0 K) (b.repr w))
          rw [OMA.P_mo_51680_R1_H1.repr_comp_lam b lam hlam (k : G) w]
          exact OMA.P_mo_51680_R1_H1.sliceCLM_q0_leftShift K k (b.repr w)
        have hSk : S (lam (k : G) (iota v)) = lam (k : G) (S (iota v)) := by
          have := congrArg (fun f : H →L[ℂ] H => f (iota v)) (hS (k : G))
          simpa using this
        rw [hi, hSk, hp]
      have hpi_norm : ‖pi‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro w
        have h1 := (OMA.P_mo_51680_R1_H1.sliceCLM K (OMA.P_mo_51680_R1_H1.q0 K)).le_opNorm
          (b.repr w)
        have h2 := OMA.P_mo_51680_R1_H1.sliceCLM_norm_le K (OMA.P_mo_51680_R1_H1.q0 K)
        calc ‖pi w‖ ≤ ‖OMA.P_mo_51680_R1_H1.sliceCLM K (OMA.P_mo_51680_R1_H1.q0 K)‖ * ‖b.repr w‖ := h1
          _ ≤ 1 * ‖b.repr w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = 1 * ‖w‖ := by rw [b.repr.norm_map]
      have hiota_norm : ‖iota‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        have h1 : ‖iota v‖ = ‖OMA.P_mo_51680_R1_H1.embedCLM K v‖ := b.repr.symm.norm_map _
        rw [h1]
        have h2 := (OMA.P_mo_51680_R1_H1.embedCLM K).le_opNorm v
        have h3 := OMA.P_mo_51680_R1_H1.embedCLM_norm_le K
        exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      have hcomp : T - S0 = pi.comp ((Ttilde - S).comp iota) := by
        apply ContinuousLinearMap.ext
        intro v
        change T v - pi (S (iota v)) = pi (Ttilde (iota v) - S (iota v))
        rw [map_sub]
        have hT : pi (Ttilde (iota v)) = T v := by
          change OMA.P_mo_51680_R1_H1.sliceCLM K (OMA.P_mo_51680_R1_H1.q0 K)
            (b.repr (b.repr.symm (OMA.P_mo_51680_R1_H1.liftOp K T
              (b.repr (b.repr.symm (OMA.P_mo_51680_R1_H1.embedCLM K v)))))) = T v
          simp only [LinearIsometryEquiv.apply_symm_apply]
          exact OMA.P_mo_51680_R1_H1.slice_liftOp_embed K T v
        rw [hT]
      have hdist : dist T S0 ≤ dist Ttilde S := by
        rw [dist_eq_norm, dist_eq_norm, hcomp]
        calc ‖pi.comp ((Ttilde - S).comp iota)‖
            ≤ ‖pi‖ * ‖(Ttilde - S).comp iota‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖Ttilde - S‖ * ‖iota‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖Ttilde - S‖ * 1) := by gcongr
          _ = ‖Ttilde - S‖ := by ring
      exact (Metric.infDist_le_dist_of_mem hS0_mem).trans hdist
    calc Metric.infDist T {S : L →L[ℂ] L | ∀ k, S * ρ k = ρ k * S}
        ≤ Metric.infDist Ttilde {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} := hinf_le
      _ ≤ C * ⨆ g : G, ‖lam g * Ttilde - Ttilde * lam g‖ := hpert Ttilde
      _ ≤ C * M := mul_le_mul_of_nonneg_left hsupG hC.le
