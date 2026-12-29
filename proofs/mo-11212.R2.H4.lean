import OMAReductions.R_mo_11212_R2
/-
The coordinate form lemmas below are adapted from Ralf Stephan,
Subspace-Theorems, DiophantineApproximation/LinearFormSubspaces.lean,
copyright (c) 2026 Ralf Stephan, released under Apache 2.0.
The elimination step uses the idea of UnitEquationSeveral.lean.
-/
open Module NumberField Finset Filter
open scoped Classical ComplexConjugate
namespace Module.Dual

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear form `y ↦ ∑ i, a i * y i` with coefficients `a`. -/
noncomputable def sumForm (a : ι → F) : Dual F (ι → F) := ∑ k, a k • LinearMap.proj k

omit [DecidableEq ι] in
@[simp] theorem sumForm_apply (a y : ι → F) : sumForm a y = ∑ k, a k * y k := by
  simp [sumForm, LinearMap.sum_apply]

/-- The system of coordinate forms with the `j`-th one replaced by `∑ i, a i * y i`. -/
noncomputable def projWithSum (a : ι → F) (j : ι) : ι → Dual F (ι → F) :=
  fun i ↦ if i = j then sumForm a else LinearMap.proj i

@[simp] theorem projWithSum_self (a : ι → F) (j : ι) : projWithSum a j j = sumForm a := by
  simp [projWithSum]

theorem projWithSum_of_ne {a : ι → F} {j i : ι} (h : i ≠ j) :
    projWithSum a j i = LinearMap.proj i := by
  simp [projWithSum, h]

/-- The system is linearly independent as soon as the replaced coefficient is nonzero. -/
theorem linearIndependent_projWithSum {a : ι → F} {j : ι} (hj : a j ≠ 0) :
    LinearIndependent F (projWithSum a j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hterm : ∀ k i : ι, g i • (projWithSum a j i) (Pi.single k 1)
      = if i = j then g j * a k else if i = k then g i else 0 := by
    intro k i
    by_cases hij : i = j
    · subst hij
      simp [Pi.single_apply, eq_comm]
    · simp [projWithSum_of_ne hij, hij, Pi.single_apply, eq_comm]
  have hev : ∀ k : ι, (∑ i, if i = j then g j * a k else if i = k then g i else 0) = 0 := by
    intro k
    have h : (∑ i, g i • projWithSum a j i) (Pi.single k 1) = 0 := by rw [hg]; simp
    rw [LinearMap.sum_apply] at h
    simp only [LinearMap.smul_apply] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ ↦ (hterm k i).symm
  have hj0 : g j = 0 := by
    have h := hev j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    rw [if_pos rfl, Finset.sum_eq_zero (fun i hi ↦ by
      rw [if_neg (Finset.mem_erase.mp hi).1, if_neg (Finset.mem_erase.mp hi).1]),
      add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hj
  intro k
  by_cases hk : k = j
  · rw [hk]; exact hj0
  · have h := hev k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    rw [if_pos rfl, hj0, zero_mul, zero_add] at h
    rw [Finset.sum_congr rfl (fun i hi ↦ by
      rw [if_neg (Finset.mem_erase.mp hi).1]), Finset.sum_ite_eq' (Finset.univ.erase j) k g,
      if_pos (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)] at h
    exact h

end Module.Dual

namespace PowerArgument

def SubspaceEstimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (U : Finset (InfinitePlace K)) (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → I → Dual K (I → K)),
    (∀ v ∈ U, LinearIndependent K (L v.1)) → (∀ v ∈ S, LinearIndependent K (L v.1)) →
    ∀ ε : ℝ, 0 < ε → ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
    ∀ x : I → K, x ≠ 0 →
    (∏ v ∈ U, (∏ i, v (L v.1 i x) / ⨆ j, v (x j)) ^ v.mult) *
      (∏ v ∈ S, ∏ i, v (L v.1 i x) / ⨆ j, v (x j)) ≤
      Height.mulHeight x ^ (-(Fintype.card I : ℝ) - ε) → ∃ W ∈ T, x ∈ W

variable {K I : Type} [Field K] [NumberField K] [Fintype I]

private theorem avoidFinite (v : FinitePlace K) (w : InfinitePlace K) : v.1 ≠ w.1 := by
  intro h
  have h1 : w ((2 : ℤ) : K) = 2 := by
    rw [← w.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    norm_num
  have h2 : v ((2 : ℤ) : K) ≤ 1 := by
    have hv : IsNonarchimedean v.1 := FinitePlace.add_le _
    exact hv.apply_intCast_le_one
  have h3 := congrArg (fun a : AbsoluteValue K ℝ ↦ a ((2 : ℤ) : K)) h
  change v ((2 : ℤ) : K) = w ((2 : ℤ) : K) at h3
  linarith

private theorem finiteSupport (x : I → K) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace K), ∀ v ∉ S, ∀ i, v (x i) = 1 := by
  let S := univ.biUnion fun i ↦ (FinitePlace.hasFiniteMulSupport (K := K) (hx i)).toFinset
  refine ⟨S, fun v hv i ↦ ?_⟩
  by_contra h
  exact hv (mem_biUnion.mpr ⟨i,mem_univ _,(Set.Finite.mem_toFinset _).mpr h⟩)

private theorem ratio_prod [Nonempty I] (x : I → K) (hx : ∀ i, x i ≠ 0)
    (S : Finset (FinitePlace K)) (hs : ∀ v ∉ S, ∀ i, v (x i) = 1) :
    (∏ v : InfinitePlace K, (∏ i, v (x i) / ⨆ j, v (x j)) ^ v.mult) *
      (∏ v ∈ S, ∏ i, v (x i) / ⨆ j, v (x j)) =
      1 / Height.mulHeight x ^ Fintype.card I := by
  have h1 : ∀ i, (∏ v : InfinitePlace K, v (x i) ^ v.mult) *
      (∏ v ∈ S, v (x i)) = 1 := by
    intro i
    rw [← prod_abs_eq_one (hx i)]
    congr 1
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    exact Classical.byContradiction fun hn ↦ hv (hs v hn i)
  have h0 : x ≠ 0 := fun h ↦ hx (Classical.arbitrary I) (by rw [h]; rfl)
  have hh : Height.mulHeight x =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ v ∈ S, ⨆ i, v (x i) := by
    rw [NumberField.mulHeight_eq h0]
    congr 1
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hn
    apply hv
    simp [hs v hn]
  have hnum : (∏ v : InfinitePlace K, (∏ i, v (x i)) ^ v.mult) *
      (∏ v ∈ S, ∏ i, v (x i)) = 1 := by
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm, Finset.prod_comm (s := S), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ h1 i
  simp_rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_pow]
  rw [Finset.prod_div_distrib, div_mul_div_comm, hnum, hh, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 2
  exact Finset.prod_congr rfl fun v _ ↦ pow_right_comm _ _ _

private theorem small_cover [Nontrivial I] (th : SubspaceEstimate)
    (w : InfinitePlace K) (x a : I → K) (hx : ∀ i, w (x i) = 1)
    {j : I} (ha : a j ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ T : Finset (Submodule K (I → K)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ n : ℕ, w (∑ i, a i * (x i)^n) ≤ Real.exp (-ε * n) →
        ∃ V ∈ T, x^n ∈ V := by
  have hx0 : ∀ i, x i ≠ 0 := fun i hi ↦ by simpa [hi] using hx i
  obtain ⟨S,hs⟩ := finiteSupport x hx0
  let L : AbsoluteValue K ℝ → I → Dual K (I → K) := fun v ↦
    if v = w.1 then Dual.projWithSum a j else fun i ↦ LinearMap.proj i
  have hli : ∀ v, LinearIndependent K (L v) := by
    intro v
    dsimp only [L]
    split
    · exact Dual.linearIndependent_projWithSum ha
    · refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
      have := congrArg (fun f : Dual K (I → K) ↦ f (Pi.single i 1)) hg
      simpa [Finset.sum_apply, Pi.single_apply, hi] using this
  let H := Height.mulHeight x
  have hH : 1 ≤ H := Height.one_le_mulHeight _
  let δ := ε / (Real.log H + 1)
  have hlog := Real.log_nonneg hH
  have hd : 0 < δ := div_pos he (by positivity)
  obtain ⟨T,hT,ht⟩ := th K I univ S L (fun _ _ ↦ hli _) (fun _ _ ↦ hli _) δ hd
  refine ⟨T,hT,fun n hn ↦ ?_⟩
  have hx' : ∀ i, (x ^ n) i ≠ 0 := fun i ↦ pow_ne_zero n (hx0 i)
  have hs' : ∀ v ∉ S, ∀ i, v ((x ^ n) i) = 1 := by
    intro v hv i
    simp [hs v hv i]
  apply ht (x^n) (fun h ↦ hx' j (by rw [h]; rfl))
  let t := w (∑ i, a i * (x i)^n)
  let r := fun (v : AbsoluteValue K ℝ) ↦ ∏ i, v ((x^n) i) / ⨆ k, v ((x^n) k)
  have hr (v : AbsoluteValue K ℝ) :
      (∏ i, v (L v i (x^n)) / ⨆ k, v ((x^n) k)) =
      (if v = w.1 then t else 1) * r v := by
    by_cases hv : v = w.1
    · subst v
      rw [if_pos rfl]
      unfold r
      rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← Finset.mul_prod_erase _ _ (mem_univ j)]
      rw [← mul_assoc]
      congr 1
      · have hj : w.1 ((x ^ n) j) = 1 := by rw [Pi.pow_apply, map_pow, show w.1 (x j) = 1 from hx j, one_pow]
        rw [hj, ← mul_div_assoc, mul_one]
        simp [L, t, InfinitePlace.coe_apply]
      · refine prod_congr rfl fun i hi ↦ ?_
        simp [L, Dual.projWithSum_of_ne (mem_erase.mp hi).1]
    · simp [L, hv, r]
  have hInf : (∏ v : InfinitePlace K, (if v.1 = w.1 then t else 1) ^ v.mult) = t ^ w.mult := by
    rw [Finset.prod_eq_single w]
    · simp
    · intro v _ hv
      rw [if_neg (fun h ↦ hv (Subtype.ext h)), one_pow]
    · simp
  have hratio : (∏ v : InfinitePlace K, r v.1 ^ v.mult) * (∏ v ∈ S, r v.1) =
      1 / Height.mulHeight (x^n) ^ Fintype.card I := ratio_prod _ hx' S hs'
  simp only [FinitePlace.coe_apply, InfinitePlace.coe_apply, hr, avoidFinite, if_false,
    one_mul, mul_pow, Finset.prod_mul_distrib]
  rw [hInf, mul_assoc, hratio, Height.mulHeight_pow]
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hpow : t ^ w.mult ≤ (H ^ n) ^ (-δ) := by
    have ht1 : t ≤ 1 := hn.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (Nat.cast_nonneg _)))
    calc
      t ^ w.mult ≤ t ^ 1 := pow_le_pow_of_le_one (w.1.nonneg _) ht1 InfinitePlace.mult_pos
      _ ≤ Real.exp (-ε * n) := by rwa [pow_one]
      _ ≤ (H ^ n) ^ (-δ) := by
        rw [Real.rpow_def_of_pos (pow_pos hH0 _), Real.log_pow, Real.exp_le_exp]
        have hd' : δ * (Real.log H + 1) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left (show δ * Real.log H ≤ ε by linarith)
          (Nat.cast_nonneg (α := ℝ) n)]
  change t ^ w.mult * (1 / (H ^ n) ^ Fintype.card I) ≤ (H ^ n) ^ _
  rw [sub_eq_add_neg, Real.rpow_add (pow_pos hH0 n), Real.rpow_neg (pow_pos hH0 n).le,
    Real.rpow_natCast, one_div, mul_comm]
  gcongr

private theorem eliminate (a : I → K) {V : Submodule K (I → K)} (hV : V ≠ ⊤) :
    ∃ j : I, ∃ b : I → K, b j = 0 ∧
      ∀ y ∈ V, ∑ i, b i * y i = ∑ i, a i * y i := by
  obtain ⟨f,hf,hker⟩ := V.exists_le_ker_of_lt_top hV.lt_top
  let c : I → K := fun i ↦ f fun j ↦ if i = j then 1 else 0
  have he (y : I → K) : f y = ∑ i, c i * y i := by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext fun y ↦ by simp [he,h])
  refine ⟨j, fun i ↦ a i - a j / c j * c i, sub_eq_zero.mpr (div_mul_cancel₀ _ hj).symm, ?_⟩
  intro y hy
  have hy' : f y = 0 := LinearMap.mem_ker.mp (hker hy)
  simp_rw [sub_mul, mul_assoc]
  rw [sum_sub_distrib, ← mul_sum, ← he, hy', mul_zero, sub_zero]

private theorem lower (th : SubspaceEstimate) (w : InfinitePlace K)
    (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∀ (I : Type) [Fintype I], Fintype.card I = k → ∀ (x a : I → K), (∀ i, w (x i) = 1) →
    ∀ᶠ n : ℕ in atTop, (∑ i, a i * x i ^ n) ≠ 0 →
      Real.exp (-ε * n) < w (∑ i, a i * x i ^ n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I _ hk x a hx
    by_cases ha : ∀ i, a i = 0
    · simp [ha]
    push Not at ha
    obtain ⟨j,hj⟩ := ha
    cases subsingleton_or_nontrivial I with
    | inl h =>
      have hpos := w.1.pos hj
      obtain ⟨N,hN⟩ := exists_nat_gt (-Real.log (w (a j)) / ε)
      filter_upwards [eventually_ge_atTop N] with n hn _
      rw [Fintype.sum_subsingleton _ j, map_mul, map_pow, hx j, one_pow, mul_one]
      apply (Real.lt_log_iff_exp_lt (show 0 < w (a j) from hpos)).mp
      have := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
      linarith
    | inr h =>
      obtain ⟨T,hT,ht⟩ := small_cover th w x a hx hj ε he
      have hall : ∀ᶠ n : ℕ in atTop, ∀ V ∈ T, x^n ∈ V → (∑ i, a i * x i ^ n) ≠ 0 →
          Real.exp (-ε * n) < w (∑ i, a i * x i ^ n) := by
        rw [eventually_all_finset]
        intro V hv
        obtain ⟨l,b,hb,hb'⟩ := eliminate a (hT V hv)
        let J := {i : I // i ≠ l}
        have hlt : Fintype.card J < k := hk ▸ Fintype.card_subtype_lt (p := (· ≠ l)) (not_not.mpr rfl)
        filter_upwards [ih _ hlt J rfl (fun i ↦ x i.val) (fun i ↦ b i.val)
          (fun i ↦ hx i.val)] with n hn hy
        have hsum : (∑ i : J, b i.val * x i.val ^ n) = ∑ i, a i * x i ^ n := by
          have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I ↦ i ≠ l)
            (fun i ↦ b i * x i ^ n)
          rw [Finset.sum_eq_zero (s := (univ : Finset {i : I // ¬ i ≠ l}))
            (fun i _ ↦ by rw [not_not.mp i.prop, hb, zero_mul]), add_zero] at eq
          exact eq.trans (hb' (x^n) hy)
        rw [← hsum]
        exact hn
      filter_upwards [hall] with n hn hne
      by_contra! hle
      obtain ⟨V,hv,hy⟩ := ht n hle
      exact (hn V hv hy hne).not_ge hle

private theorem complex_lower (th : SubspaceEstimate) (x a : I → ℂ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hu : ∀ i, ‖x i‖ = 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ i, a i * x i ^ n) ≠ 0 →
      Real.exp (-ε * n) < ‖∑ i, a i * x i ^ n‖ := by
  let S := Set.range x ∪ Set.range a
  let F := IntermediateField.adjoin ℚ S
  have hi : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (hx i).isIntegral
    · exact (ha i).isIntegral
  haveI : Finite S := Set.finite_coe_iff.mpr ((Set.finite_range x).union (Set.finite_range a))
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin hi
  haveI : NumberField F := {}
  let X : I → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ S (.inl ⟨i,rfl⟩)⟩
  let A : I → F := fun i ↦ ⟨a i, IntermediateField.subset_adjoin ℚ S (.inr ⟨i,rfl⟩)⟩
  let φ : F →+* ℂ := F.val.toRingHom
  let w := InfinitePlace.mk φ
  have hm (n : ℕ) : φ (∑ i, A i * X i ^ n) = ∑ i, a i * x i ^ n := by
    simp only [map_sum, map_mul, map_pow]
    rfl
  filter_upwards [lower th w ε he _ I rfl X A hu] with n hn h
  rw [← hm]
  exact hn (fun hz ↦ h ((hm n).symm.trans (by rw [hz, map_zero])))

private theorem algConj {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (conj z) :=
  IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom hz

private theorem gap (th : SubspaceEstimate) (a u v : ℂ) (ha : IsAlgebraic ℚ a)
    (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v) (huv : ‖u‖ = ‖v‖)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Complex.arg (a * u^n + v^n) ≠ 0 →
      Real.exp (-ε * (n:ℝ)) < |Complex.arg (a * u^n + v^n)| := by
  by_cases h0 : u = 0
  · have h1 : v = 0 := norm_eq_zero.mp (by rw [← huv,h0,norm_zero])
    refine ⟨1,fun n hn ↦ ?_⟩
    simp [h0,h1,zero_pow (show n ≠ 0 by omega)]
  have hnu := norm_pos_iff.mpr h0
  have divAlg {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (z / u) := by
    rw [div_eq_mul_inv]
    exact (hz.isIntegral.mul hu.inv.isIntegral).isAlgebraic
  let x : Fin 4 → ℂ := ![1, v/u, conj u/u, conj v/u]
  let c : Fin 4 → ℂ := ![a, 1, -conj a, -1]
  have hx : ∀ i, IsAlgebraic ℚ (x i) := by
    intro i
    fin_cases i
    · exact isAlgebraic_one
    · exact divAlg hv
    · exact divAlg (algConj hu)
    · exact divAlg (algConj hv)
  have hc : ∀ i, IsAlgebraic ℚ (c i) := by
    intro i
    fin_cases i
    · exact ha
    · exact isAlgebraic_one
    · exact (algConj ha).neg
    · exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  have hunit : ∀ i, ‖x i‖ = 1 := by
    intro i
    fin_cases i <;> simp [x,norm_div,← huv,div_self hnu.ne']
  have he' : 0 < ε / 2 := by positivity
  have hlow := complex_lower th x c hx hc hunit (ε/2) he'
  let C := 2 * (‖a‖ + 1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log C / (ε / 2))
  apply eventually_atTop.1
  filter_upwards [hlow, eventually_ge_atTop N] with n h nN
  let z := a * u ^ n + v ^ n
  change Complex.arg z ≠ 0 → Real.exp (-ε * (n:ℝ)) < |Complex.arg z|
  intro hz
  by_cases him : z.im = 0
  · have hneg : z.re < 0 := lt_of_not_ge fun hge ↦ hz (Complex.arg_eq_zero_iff.mpr ⟨hge,him⟩)
    rw [Complex.arg_eq_pi_iff.mpr ⟨hneg,him⟩, abs_of_pos Real.pi_pos]
    exact (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (Nat.cast_nonneg _))).trans_lt
      (by linarith [Real.pi_gt_three])
  have hsum : (∑ i, c i * x i ^ n) = (z - conj z) / u ^ n := by
    simp [Fin.sum_univ_succ, x, c, z, div_pow]
    field_simp
    <;> ring
  have hnorm : ‖∑ i, c i * x i ^ n‖ = 2 * |z.im| / ‖u‖ ^ n := by
    rw [hsum,norm_div,norm_pow,Complex.sub_conj,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Complex.norm_I,mul_one]
  have hnz : (∑ i, c i * x i ^ n) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnorm]
    positivity
  have hbound : ‖z‖ ≤ (‖a‖+1) * ‖u‖ ^ n := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, ← huv, add_mul, one_mul]
  have habs : |z.im| ≤ (‖a‖+1) * ‖u‖ ^ n * |Complex.arg z| := by
    rw [← Complex.norm_mul_sin_arg, abs_mul, abs_of_nonneg (norm_nonneg z)]
    exact mul_le_mul hbound Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
  have heC : Real.exp (-ε * (n:ℝ)) * C < Real.exp (-(ε/2) * n) := by
    have hcn := (div_lt_iff₀ he').mp (hN.trans_le (Nat.cast_le.mpr nN))
    rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_lt_exp]
    linarith
  apply lt_of_mul_lt_mul_right _ hC.le
  refine (heC.trans (h hnz)).trans_le ?_
  rw [hnorm, div_le_iff₀ (pow_pos hnu n)]
  unfold C
  linarith

end PowerArgument

theorem OMA.solution : OMA.R_mo_11212_R2.H4 := by
  intro th
  refine ⟨PowerArgument.gap th, ?_⟩
  intro n
  let t := (1/2:ℝ) ^ n
  have ht : 0 < t := by unfold t; positivity
  let z := Complex.I * (1 / 2 : ℂ) ^ n + 1
  have heq : z = Complex.I * (t : ℂ) + 1 := by simp [z,t]
  have hre : z.re = 1 := by rw [heq]; simp
  have him : z.im = t := by rw [heq]; simp
  have hp : 0 < z.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (him.symm ▸ ht.le)) ?_
    exact fun h ↦ ht.ne' (him.symm.trans (Complex.arg_eq_zero_iff.mp h.symm).2)
  have hlt : z.arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (.inl (by rw [hre]; norm_num))
  refine ⟨hp,(Real.le_tan hp.le hlt).trans_eq ?_⟩
  rw [Complex.tan_arg, hre, him, div_one]
