import OMAStatements.S_neural_code_obstructions_and_wheels_suffice
import Mathlib

namespace DisproofWheelsSuffice

open OMA.S_neural_code_obstructions_and_wheels_suffice
open scoped BigOperators RealInnerProductSpace

/-! ### Section 1: Jeffs's 8-neuron sunflower code `C3` -/

private def C3_finset : Finset (Finset (Fin 8)) :=
  { ∅,
    {0, 3}, {1, 3}, {2, 3}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
    {4}, {5}, {6}, {7},
    {1, 2, 3, 4}, {0, 2, 3, 5}, {0, 1, 3, 6}, {0, 1, 2, 3, 7},
    {4, 5, 6, 7} }

private def C3 : Set (Finset (Fin 8)) := (C3_finset : Set (Finset (Fin 8)))

private lemma C3_empty : (∅ : Finset (Fin 8)) ∈ C3 := by
  simp [C3, C3_finset]

/-! ### Section 2: `NoLocalObstruction C3` -/

private def optIns (k : Fin 8) (b : Bool) (t : Finset (Fin 8)) : Finset (Fin 8) :=
  if b then insert k t else t

private def maskToFinset (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Finset (Fin 8) :=
  optIns 0 b0 (optIns 1 b1 (optIns 2 b2 (optIns 3 b3
    (optIns 4 b4 (optIns 5 b5 (optIns 6 b6 (optIns 7 b7 ∅)))))))

private lemma mem_optIns (i k : Fin 8) (b : Bool) (t : Finset (Fin 8)) :
    i ∈ optIns k b t ↔ (i = k ∧ b = true) ∨ i ∈ t := by
  unfold optIns; cases b <;> simp [and_comm]

private lemma eq_maskToFinset (s : Finset (Fin 8)) :
    s = maskToFinset (decide ((0 : Fin 8) ∈ s)) (decide ((1 : Fin 8) ∈ s))
      (decide ((2 : Fin 8) ∈ s)) (decide ((3 : Fin 8) ∈ s))
      (decide ((4 : Fin 8) ∈ s)) (decide ((5 : Fin 8) ∈ s))
      (decide ((6 : Fin 8) ∈ s)) (decide ((7 : Fin 8) ∈ s)) := by
  ext i
  simp only [maskToFinset, mem_optIns, Finset.notMem_empty, or_false]
  fin_cases i <;> simp

private lemma forall_finset8 {P : Finset (Fin 8) → Prop}
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, P (maskToFinset b0 b1 b2 b3 b4 b5 b6 b7)) :
    ∀ s : Finset (Fin 8), P s := by
  intro s
  rw [eq_maskToFinset s]
  exact h _ _ _ _ _ _ _ _

private lemma contractible_of_star {S : Set (Fin 8 → ℝ)} (p : Fin 8 → ℝ) (hp : p ∈ S)
    (hstar : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • p ∈ S) :
    ContractibleSpace S := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨p, hp⟩, ⟨{
    toFun := fun tx => ⟨((1 : ℝ) - (tx.1 : ℝ)) • (tx.2 : Fin 8 → ℝ) + (tx.1 : ℝ) • p,
      hstar tx.2.1 tx.2.2 (tx.1 : ℝ) tx.1.2.1 tx.1.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have ht : Continuous (fun tx : unitInterval × S => (tx.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tx : unitInterval × S => (tx.2 : Fin 8 → ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub ht).smul hx).add (ht.smul continuous_const)
    map_zero_left := fun x => by
      ext i
      simp
    map_one_left := fun x => by
      ext i
      simp
  }⟩⟩

set_option maxRecDepth 8192 in
private lemma C3_missing_apex :
    ∀ σ : Finset (Fin 8), σ.Nonempty → (∃ c ∈ C3_finset, σ ⊆ c) → σ ∉ C3_finset →
      σ = {3} ∨ ∃ a : Fin 8, a ∉ σ ∧ ∀ c ∈ C3_finset, σ ⊆ c → a ∈ c :=
  forall_finset8 fun b0 b1 b2 b3 b4 b5 b6 b7 => by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

private noncomputable def retr3 (x : Fin 8 → ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => x 0 + (1 / 2) * x 5 + (1 / 2) * x 6 + (1 / 3) * x 7
  | ⟨1, _⟩ => x 1 + (1 / 2) * x 4 + (1 / 2) * x 6 + (1 / 3) * x 7
  | ⟨2, _⟩ => x 2 + (1 / 2) * x 4 + (1 / 2) * x 5 + (1 / 3) * x 7
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0

private lemma continuous_retr3 : Continuous retr3 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous (fun x : Fin 8 → ℝ => x 0 + (1 / 2) * x 5 + (1 / 2) * x 6 + (1 / 3) * x 7)
    fun_prop
  · change Continuous (fun x : Fin 8 → ℝ => x 1 + (1 / 2) * x 4 + (1 / 2) * x 6 + (1 / 3) * x 7)
    fun_prop
  · change Continuous (fun x : Fin 8 → ℝ => x 2 + (1 / 2) * x 4 + (1 / 2) * x 5 + (1 / 3) * x 7)
    fun_prop
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private lemma retr3_nonneg (x : Fin 8 → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin 8) :
    0 ≤ retr3 x i := by
  fin_cases i
  · change 0 ≤ x 0 + (1 / 2) * x 5 + (1 / 2) * x 6 + (1 / 3) * x 7
    have := hx 0; have := hx 5; have := hx 6; have := hx 7; linarith
  · change 0 ≤ x 1 + (1 / 2) * x 4 + (1 / 2) * x 6 + (1 / 3) * x 7
    have := hx 1; have := hx 4; have := hx 6; have := hx 7; linarith
  · change 0 ≤ x 2 + (1 / 2) * x 4 + (1 / 2) * x 5 + (1 / 3) * x 7
    have := hx 2; have := hx 4; have := hx 5; have := hx 7; linarith
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 0; norm_num

private lemma retr3_sum (x : Fin 8 → ℝ) (hx3 : x 3 = 0) (hsum : ∑ i : Fin 8, x i = 1) :
    ∑ i : Fin 8, retr3 x i = 1 := by
  rw [Fin.sum_univ_eight] at hsum ⊢
  change (x 0 + (1 / 2) * x 5 + (1 / 2) * x 6 + (1 / 3) * x 7) +
         (x 1 + (1 / 2) * x 4 + (1 / 2) * x 6 + (1 / 3) * x 7) +
         (x 2 + (1 / 2) * x 4 + (1 / 2) * x 5 + (1 / 3) * x 7) +
         0 + 0 + 0 + 0 + 0 = 1
  linarith

private lemma retr3_supp_sub (x : Fin 8 → ℝ) (c : Finset (Fin 8)) (hc : c ∈ C3_finset)
    (h3 : ({3} : Finset (Fin 8)) ⊆ c)
    (hsupp : ∀ i : Fin 8, x i ≠ 0 → i ∈ c ∧ i ∉ ({3} : Finset (Fin 8)))
    (i : Fin 8) (hi : retr3 x i ≠ 0) :
    i ∈ c ∧ i ∉ ({3} : Finset (Fin 8)) := by
  have hx0 : ∀ j : Fin 8, j ∉ c → x j = 0 := fun j hj => by
    by_contra hne; exact hj (hsupp j hne).1
  simp only [C3_finset, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; exact absurd h3 (by decide))
  -- Now 10 cases of c ∈ C3 containing 3:
  · -- {0, 3}
    have h4 := hx0 4 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    have h1 := hx0 1 (by decide); have h2 := hx0 2 (by decide)
    fin_cases i <;> simp [retr3, h1, h2, h4, h5, h6, h7] at hi ⊢
  · -- {1, 3}
    have h4 := hx0 4 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    have h0 := hx0 0 (by decide); have h2 := hx0 2 (by decide)
    fin_cases i <;> simp [retr3, h0, h2, h4, h5, h6, h7] at hi ⊢
  · -- {2, 3}
    have h4 := hx0 4 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    have h0 := hx0 0 (by decide); have h1 := hx0 1 (by decide)
    fin_cases i <;> simp [retr3, h0, h1, h4, h5, h6, h7] at hi ⊢
  · -- {0, 1, 3}
    have h4 := hx0 4 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    have h2 := hx0 2 (by decide)
    fin_cases i <;> simp [retr3, h2, h4, h5, h6, h7] at hi ⊢
  · -- {0, 2, 3}
    have h4 := hx0 4 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    have h1 := hx0 1 (by decide)
    fin_cases i <;> simp [retr3, h1, h4, h5, h6, h7] at hi ⊢
  · -- {1, 2, 3}
    have h4 := hx0 4 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    have h0 := hx0 0 (by decide)
    fin_cases i <;> simp [retr3, h0, h4, h5, h6, h7] at hi ⊢
  · -- {1, 2, 3, 4}
    have h0 := hx0 0 (by decide); have h5 := hx0 5 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    fin_cases i <;> simp [retr3, h0, h5, h6, h7] at hi ⊢
  · -- {0, 2, 3, 5}
    have h1 := hx0 1 (by decide); have h4 := hx0 4 (by decide)
    have h6 := hx0 6 (by decide); have h7 := hx0 7 (by decide)
    fin_cases i <;> simp [retr3, h1, h4, h6, h7] at hi ⊢
  · -- {0, 1, 3, 6}
    have h2 := hx0 2 (by decide); have h4 := hx0 4 (by decide)
    have h5 := hx0 5 (by decide); have h7 := hx0 7 (by decide)
    fin_cases i <;> simp [retr3, h2, h4, h5, h7] at hi ⊢
  · -- {0, 1, 2, 3, 7}
    fin_cases i <;> simp [retr3] at hi ⊢

private lemma retr3_supp_012 (x : Fin 8 → ℝ) (i : Fin 8) (hi : retr3 x i ≠ 0) :
    i ∈ ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∧ i ∉ ({3} : Finset (Fin 8)) := by
  fin_cases i <;> simp [retr3] at hi ⊢

private lemma contractible_link3 : ContractibleSpace (linkSpace C3 {3}) := by
  rw [contractible_iff_id_nullhomotopic]
  let p0 : Fin 8 → ℝ := Pi.single (0 : Fin 8) (1 : ℝ)
  have hp0 : p0 ∈ linkSpace C3 {3} := by
    refine ⟨fun i => ?_, ?_, {0, 1, 2, 3, 7}, by simp [C3, C3_finset], by decide, fun i hi => ?_⟩
    · by_cases h : i = 0 <;> simp [p0, h]
    · simp [p0]
    · have hi0 : i = 0 := by
        by_contra hne; exact hi (by simp [p0, hne])
      subst hi0; decide
  have hretr_mem : ∀ x : linkSpace C3 {3}, retr3 x.1 ∈ linkSpace C3 {3} := by
    rintro ⟨x, hxnn, hxsum, c, hc, h3c, hsupp⟩
    have hx3 : x 3 = 0 := by
      by_contra hne; exact (hsupp 3 hne).2 (by simp)
    exact ⟨retr3_nonneg x hxnn, retr3_sum x hx3 hxsum,
      {0, 1, 2, 3, 7}, by simp [C3, C3_finset], by decide, retr3_supp_012 x⟩
  let rMap : C(linkSpace C3 {3}, linkSpace C3 {3}) :=
    ⟨fun x => ⟨retr3 x.1, hretr_mem x⟩,
      Continuous.subtype_mk (continuous_retr3.comp continuous_subtype_val) _⟩
  have h1_mem : ∀ tx : unitInterval × linkSpace C3 {3},
      ((1 : ℝ) - (tx.1 : ℝ)) • tx.2.1 + (tx.1 : ℝ) • retr3 tx.2.1 ∈ linkSpace C3 {3} := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨x, hxnn, hxsum, c, hc, h3c, hsupp⟩⟩
    have hx3 : x 3 = 0 := by
      by_contra hne; exact (hsupp 3 hne).2 (by simp)
    refine ⟨fun i => ?_, ?_, c, hc, h3c, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1' : 0 ≤ (1 - t) * x i := mul_nonneg (by linarith) (hxnn i)
      have h2' : 0 ≤ t * retr3 x i := mul_nonneg ht0 (retr3_nonneg x hxnn i)
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hxsum, retr3_sum x hx3 hxsum]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      by_cases hxi : x i = 0
      · have hri : retr3 x i ≠ 0 := by
          intro hr; exact hi (by simp [hxi, hr])
        exact retr3_supp_sub x c hc h3c hsupp i hri
      · exact hsupp i hxi
  have h1 : (ContinuousMap.id (linkSpace C3 {3})).Homotopic rMap :=
    ⟨{
      toFun := fun tx => ⟨((1 : ℝ) - (tx.1 : ℝ)) • tx.2.1 + (tx.1 : ℝ) • retr3 tx.2.1, h1_mem tx⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have ht : Continuous (fun tx : unitInterval × linkSpace C3 {3} => (tx.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun tx : unitInterval × linkSpace C3 {3} => tx.2.1) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub ht).smul hx).add (ht.smul (continuous_retr3.comp hx))
      map_zero_left := fun x => by ext i; simp
      map_one_left := fun x => by ext i; simp [rMap]
    }⟩
  have h2_mem : ∀ tx : unitInterval × linkSpace C3 {3},
      ((1 : ℝ) - (tx.1 : ℝ)) • retr3 tx.2.1 + (tx.1 : ℝ) • p0 ∈ linkSpace C3 {3} := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨x, hxnn, hxsum, c, hc, h3c, hsupp⟩⟩
    have hx3 : x 3 = 0 := by
      by_contra hne; exact (hsupp 3 hne).2 (by simp)
    refine ⟨fun i => ?_, ?_, {0, 1, 2, 3, 7}, by simp [C3, C3_finset], by decide, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1' : 0 ≤ (1 - t) * retr3 x i := mul_nonneg (by linarith) (retr3_nonneg x hxnn i)
      have hp0nn : 0 ≤ p0 i := by by_cases h : i = 0 <;> simp [p0, h]
      have h2' : 0 ≤ t * p0 i := mul_nonneg ht0 hp0nn
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hp0sum : ∑ i : Fin 8, p0 i = 1 := by simp [p0]
      rw [retr3_sum x hx3 hxsum, hp0sum]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      by_cases hri : retr3 x i = 0
      · have hp0i : p0 i ≠ 0 := by intro hp; exact hi (by simp [hri, hp])
        have hi0 : i = 0 := by by_contra hne; exact hp0i (by simp [p0, hne])
        subst hi0; decide
      · exact retr3_supp_012 x i hri
  have h2 : rMap.Homotopic (ContinuousMap.const (linkSpace C3 {3}) ⟨p0, hp0⟩) :=
    ⟨{
      toFun := fun tx => ⟨((1 : ℝ) - (tx.1 : ℝ)) • retr3 tx.2.1 + (tx.1 : ℝ) • p0, h2_mem tx⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have ht : Continuous (fun tx : unitInterval × linkSpace C3 {3} => (tx.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun tx : unitInterval × linkSpace C3 {3} => tx.2.1) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub ht).smul (continuous_retr3.comp hx)).add
          (ht.smul continuous_const)
      map_zero_left := fun x => by ext i; simp [rMap]
      map_one_left := fun x => by ext i; simp
    }⟩
  exact ⟨⟨p0, hp0⟩, h1.trans h2⟩

private lemma C3_noLocalObstruction : NoLocalObstruction C3 := by
  intro σ hne hface hnc
  by_contra hnot
  have hnot' : σ ∉ C3_finset := hnot
  have hface' : ∃ c ∈ C3_finset, σ ⊆ c := hface
  rcases C3_missing_apex σ hne hface' hnot' with rfl | ⟨a, ha_not, ha_all⟩
  · exact hnc contractible_link3
  · apply hnc
    rcases hface' with ⟨c0, hc0, hσc0⟩
    let pa : Fin 8 → ℝ := Pi.single a (1 : ℝ)
    have hpa : pa ∈ linkSpace C3 σ := by
      refine ⟨fun i => ?_, ?_, c0, hc0, hσc0, fun i hi => ?_⟩
      · by_cases h : i = a <;> simp [pa, h]
      · simp [pa]
      · have hia : i = a := by by_contra hne; exact hi (by simp [pa, hne])
        subst hia; exact ⟨ha_all c0 hc0 hσc0, ha_not⟩
    refine contractible_of_star pa hpa fun x hx t ht0 ht1 => ?_
    rcases hx with ⟨hxnn, hxsum, c, hc, hσc, hsupp⟩
    refine ⟨fun i => ?_, ?_, c, hc, hσc, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hpann : 0 ≤ pa i := by by_cases h : i = a <;> simp [pa, h]
      have h1' : 0 ≤ (1 - t) * x i := mul_nonneg (by linarith) (hxnn i)
      have h2' : 0 ≤ t * pa i := mul_nonneg ht0 hpann
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hpasum : ∑ i : Fin 8, pa i = 1 := by simp [pa]
      rw [hxsum, hpasum]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      by_cases hxi : x i = 0
      · have hpai : pa i ≠ 0 := by intro hp; exact hi (by simp [hxi, hp])
        have hia : i = a := by by_contra hne; exact hpai (by simp [pa, hne])
        subst hia; exact ⟨ha_all c hc hσc, ha_not⟩
      · exact hsupp i hxi

/-! ### Section 3: `∀ a b c t, ¬ IsWheel C3 a b c t` via two explicit realizations `U1` (ℝ³) and `U2` (ℝ²) -/

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev R1 := EuclideanSpace ℝ (Fin 1)

private lemma isOpen_lin3 (a0 a1 a2 c : ℝ) :
    IsOpen {p : R3 | c < a0 * p 0 + a1 * p 1 + a2 * p 2} := by
  have h0 : Continuous fun p : R3 => p 0 := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have h1 : Continuous fun p : R3 => p 1 := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  have h2 : Continuous fun p : R3 => p 2 := PiLp.continuous_apply 2 (fun _ => ℝ) 2
  exact isOpen_lt continuous_const
    (((continuous_const.mul h0).add (continuous_const.mul h1)).add (continuous_const.mul h2))

private lemma convex_lin3 (a0 a1 a2 c : ℝ) :
    Convex ℝ {p : R3 | c < a0 * p 0 + a1 * p 1 + a2 * p 2} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := by linarith
    subst ht1; simpa using hy
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1 : s * c < s * (a0 * x 0 + a1 * x 1 + a2 * x 2) := mul_lt_mul_of_pos_left hx hspos
    have h2 : t * c ≤ t * (a0 * y 0 + a1 * y 1 + a2 * y 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hy) ht
    have h3 : (s + t) * c = c := by rw [hst, one_mul]
    linarith

private lemma isOpen_lin2 (a0 a1 c : ℝ) :
    IsOpen {p : R2 | c < a0 * p 0 + a1 * p 1} := by
  have h0 : Continuous fun p : R2 => p 0 := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have h1 : Continuous fun p : R2 => p 1 := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  exact isOpen_lt continuous_const ((continuous_const.mul h0).add (continuous_const.mul h1))

private lemma convex_lin2 (a0 a1 c : ℝ) :
    Convex ℝ {p : R2 | c < a0 * p 0 + a1 * p 1} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := by linarith
    subst ht1; simpa using hy
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1 : s * c < s * (a0 * x 0 + a1 * x 1) := mul_lt_mul_of_pos_left hx hspos
    have h2 : t * c ≤ t * (a0 * y 0 + a1 * y 1) := mul_le_mul_of_nonneg_left (le_of_lt hy) ht
    have h3 : (s + t) * c = c := by rw [hst, one_mul]
    linarith

private def box3 (x0 x1 y0 y1 z0 z1 : ℝ) : Set R3 :=
  {p | x0 < p 0 ∧ p 0 < x1 ∧ y0 < p 1 ∧ p 1 < y1 ∧ z0 < p 2 ∧ p 2 < z1}

private lemma box3_isOpen (x0 x1 y0 y1 z0 z1 : ℝ) : IsOpen (box3 x0 x1 y0 y1 z0 z1) := by
  have heq : box3 x0 x1 y0 y1 z0 z1 =
      {p : R3 | x0 < 1 * p 0 + 0 * p 1 + 0 * p 2} ∩
      {p : R3 | -x1 < (-1) * p 0 + 0 * p 1 + 0 * p 2} ∩
      {p : R3 | y0 < 0 * p 0 + 1 * p 1 + 0 * p 2} ∩
      {p : R3 | -y1 < 0 * p 0 + (-1) * p 1 + 0 * p 2} ∩
      {p : R3 | z0 < 0 * p 0 + 0 * p 1 + 1 * p 2} ∩
      {p : R3 | -z1 < 0 * p 0 + 0 * p 1 + (-1) * p 2} := by
    ext p; simp only [box3, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rw [heq]
  exact (((((isOpen_lin3 _ _ _ _).inter (isOpen_lin3 _ _ _ _)).inter (isOpen_lin3 _ _ _ _)).inter
    (isOpen_lin3 _ _ _ _)).inter (isOpen_lin3 _ _ _ _)).inter (isOpen_lin3 _ _ _ _)

private lemma box3_convex (x0 x1 y0 y1 z0 z1 : ℝ) : Convex ℝ (box3 x0 x1 y0 y1 z0 z1) := by
  have heq : box3 x0 x1 y0 y1 z0 z1 =
      {p : R3 | x0 < 1 * p 0 + 0 * p 1 + 0 * p 2} ∩
      {p : R3 | -x1 < (-1) * p 0 + 0 * p 1 + 0 * p 2} ∩
      {p : R3 | y0 < 0 * p 0 + 1 * p 1 + 0 * p 2} ∩
      {p : R3 | -y1 < 0 * p 0 + (-1) * p 1 + 0 * p 2} ∩
      {p : R3 | z0 < 0 * p 0 + 0 * p 1 + 1 * p 2} ∩
      {p : R3 | -z1 < 0 * p 0 + 0 * p 1 + (-1) * p 2} := by
    ext p; simp only [box3, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rw [heq]
  exact (((((convex_lin3 _ _ _ _).inter (convex_lin3 _ _ _ _)).inter (convex_lin3 _ _ _ _)).inter
    (convex_lin3 _ _ _ _)).inter (convex_lin3 _ _ _ _)).inter (convex_lin3 _ _ _ _)

private def box2 (x0 x1 y0 y1 : ℝ) : Set R2 :=
  {p | x0 < p 0 ∧ p 0 < x1 ∧ y0 < p 1 ∧ p 1 < y1}

private lemma box2_isOpen (x0 x1 y0 y1 : ℝ) : IsOpen (box2 x0 x1 y0 y1) := by
  have heq : box2 x0 x1 y0 y1 =
      {p : R2 | x0 < 1 * p 0 + 0 * p 1} ∩
      {p : R2 | -x1 < (-1) * p 0 + 0 * p 1} ∩
      {p : R2 | y0 < 0 * p 0 + 1 * p 1} ∩
      {p : R2 | -y1 < 0 * p 0 + (-1) * p 1} := by
    ext p; simp only [box2, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [heq]
  exact (((isOpen_lin2 _ _ _).inter (isOpen_lin2 _ _ _)).inter (isOpen_lin2 _ _ _)).inter
    (isOpen_lin2 _ _ _)

private lemma box2_convex (x0 x1 y0 y1 : ℝ) : Convex ℝ (box2 x0 x1 y0 y1) := by
  have heq : box2 x0 x1 y0 y1 =
      {p : R2 | x0 < 1 * p 0 + 0 * p 1} ∩
      {p : R2 | -x1 < (-1) * p 0 + 0 * p 1} ∩
      {p : R2 | y0 < 0 * p 0 + 1 * p 1} ∩
      {p : R2 | -y1 < 0 * p 0 + (-1) * p 1} := by
    ext p; simp only [box2, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [heq]
  exact (((convex_lin2 _ _ _).inter (convex_lin2 _ _ _)).inter (convex_lin2 _ _ _)).inter
    (convex_lin2 _ _ _)

-- Realization U1 in ℝ³
private def U1_base3 : Set R3 := box3 (-1) 2 (-1) 2 (-1) 2 ∩ {p | 0 < 1 * p 0 + 1 * p 1 + 1 * p 2}
private def U1_B4 : Set R3 := box3 (-4/5) (-7/10) (1/2) (3/5) (1/2) (3/5)
private def U1_B5 : Set R3 := box3 (1/2) (3/5) (-4/5) (-7/10) (1/2) (3/5)
private def U1_B6 : Set R3 := box3 (1/2) (3/5) (1/2) (3/5) (-4/5) (-7/10)
private def U1_B7 : Set R3 := box3 0 2 0 2 0 2
private def U1_E4 : Set R3 := box3 4 5 0 1 0 1
private def U1_E5 : Set R3 := box3 6 7 0 1 0 1
private def U1_E6 : Set R3 := box3 8 9 0 1 0 1
private def U1_E7 : Set R3 := box3 10 11 0 1 0 1
private def U1_Core : Set R3 := box3 12 13 0 1 0 1

private def U1 : Fin 8 → Set R3
  | ⟨0, _⟩ => U1_base3 ∩ {p | 0 < 1 * p 0 + 0 * p 1 + 0 * p 2}
  | ⟨1, _⟩ => U1_base3 ∩ {p | 0 < 0 * p 0 + 1 * p 1 + 0 * p 2}
  | ⟨2, _⟩ => U1_base3 ∩ {p | 0 < 0 * p 0 + 0 * p 1 + 1 * p 2}
  | ⟨3, _⟩ => U1_base3
  | ⟨4, _⟩ => U1_B4 ∪ U1_E4 ∪ U1_Core
  | ⟨5, _⟩ => U1_B5 ∪ U1_E5 ∪ U1_Core
  | ⟨6, _⟩ => U1_B6 ∪ U1_E6 ∪ U1_Core
  | ⟨7, _⟩ => U1_B7 ∪ U1_E7 ∪ U1_Core

private lemma U1_open (i : Fin 8) : IsOpen (U1 i) := by
  have hb3 : IsOpen U1_base3 := (box3_isOpen _ _ _ _ _ _).inter (isOpen_lin3 _ _ _ _)
  fin_cases i
  · exact hb3.inter (isOpen_lin3 _ _ _ _)
  · exact hb3.inter (isOpen_lin3 _ _ _ _)
  · exact hb3.inter (isOpen_lin3 _ _ _ _)
  · exact hb3
  · exact ((box3_isOpen _ _ _ _ _ _).union (box3_isOpen _ _ _ _ _ _)).union (box3_isOpen _ _ _ _ _ _)
  · exact ((box3_isOpen _ _ _ _ _ _).union (box3_isOpen _ _ _ _ _ _)).union (box3_isOpen _ _ _ _ _ _)
  · exact ((box3_isOpen _ _ _ _ _ _).union (box3_isOpen _ _ _ _ _ _)).union (box3_isOpen _ _ _ _ _ _)
  · exact ((box3_isOpen _ _ _ _ _ _).union (box3_isOpen _ _ _ _ _ _)).union (box3_isOpen _ _ _ _ _ _)

private def pt3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

private lemma eq_finset8_of_mem (σ τ : Finset (Fin 8))
    (h : ∀ i : Fin 8, i ∈ σ ↔ i ∈ τ) : σ = τ := Finset.ext h

private lemma U1_witness (σ : Finset (Fin 8)) (x y z : ℝ)
    (h0 : (pt3 x y z ∈ U1 0) ↔ (0 : Fin 8) ∈ σ)
    (h1 : (pt3 x y z ∈ U1 1) ↔ (1 : Fin 8) ∈ σ)
    (h2 : (pt3 x y z ∈ U1 2) ↔ (2 : Fin 8) ∈ σ)
    (h3 : (pt3 x y z ∈ U1 3) ↔ (3 : Fin 8) ∈ σ)
    (h4 : (pt3 x y z ∈ U1 4) ↔ (4 : Fin 8) ∈ σ)
    (h5 : (pt3 x y z ∈ U1 5) ↔ (5 : Fin 8) ∈ σ)
    (h6 : (pt3 x y z ∈ U1 6) ↔ (6 : Fin 8) ∈ σ)
    (h7 : (pt3 x y z ∈ U1 7) ↔ (7 : Fin 8) ∈ σ) :
    ∃ p : R3, ∀ i : Fin 8, p ∈ U1 i ↔ i ∈ σ := by
  refine ⟨pt3 x y z, fun i => ?_⟩
  fin_cases i <;> assumption

set_option maxHeartbeats 2000000 in
private lemma U1_realizes : Realizes C3 U1 := by
  intro σ
  constructor
  · intro hσ
    simp only [C3, C3_finset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact U1_witness _ (-5) 0 0
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ 1 (-1/5) (-1/5)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (-1/5) 1 (-1/5)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (-1/5) (-1/5) 1
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (1/2) (1/2) (-1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (1/2) (-1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (-1/2) (1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (9/2) (1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (13/2) (1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (17/2) (1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (21/2) (1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (-3/4) (11/20) (11/20)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (11/20) (-3/4) (11/20)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (11/20) (11/20) (-3/4)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ 1 1 1
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
    · exact U1_witness _ (25/2) (1/2) (1/2)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_base3, box3, pt3] <;> norm_num) (by simp [U1, U1_base3, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B4, U1_E4, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B5, U1_E5, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B6, U1_E6, U1_Core, box3, pt3] <;> norm_num)
        (by simp [U1, U1_B7, U1_E7, U1_Core, box3, pt3] <;> norm_num)
  · rintro ⟨p, hp⟩
    have hmem : ∀ τ : Finset (Fin 8), (∀ i : Fin 8, p ∈ U1 i ↔ i ∈ τ) → τ ∈ C3_finset → σ ∈ C3 := by
      intro τ hτ hτC
      have heq : σ = τ := Finset.ext fun i => (hp i).symm.trans (hτ i)
      subst heq; exact hτC
    by_cases hbase : p ∈ U1_base3
    · rcases hbase with ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1⟩, hsum⟩
      simp only [Set.mem_setOf_eq] at hsum
      have hnE4 : p ∉ U1_E4 := fun h => by simp [U1_E4, box3] at h; linarith
      have hnE5 : p ∉ U1_E5 := fun h => by simp [U1_E5, box3] at h; linarith
      have hnE6 : p ∉ U1_E6 := fun h => by simp [U1_E6, box3] at h; linarith
      have hnE7 : p ∉ U1_E7 := fun h => by simp [U1_E7, box3] at h; linarith
      have hnCore : p ∉ U1_Core := fun h => by simp [U1_Core, box3] at h; linarith
      have hp3 : p ∈ U1 3 := ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1⟩, hsum⟩
      by_cases px : 0 < p 0
      · have hp0 : p ∈ U1 0 := ⟨hp3, by simp; linarith⟩
        have hn4 : p ∉ U1 4 := by
          simp only [U1, Set.mem_union, hnE4, hnCore, or_false, U1_B4, box3, Set.mem_setOf_eq]
          intro h; linarith
        by_cases py : 0 < p 1
        · have hp1 : p ∈ U1 1 := ⟨hp3, by simp; linarith⟩
          have hn5 : p ∉ U1 5 := by
            simp only [U1, Set.mem_union, hnE5, hnCore, or_false, U1_B5, box3, Set.mem_setOf_eq]
            intro h; linarith
          by_cases pz : 0 < p 2
          · have hp2 : p ∈ U1 2 := ⟨hp3, by simp; linarith⟩
            have hn6 : p ∉ U1 6 := by
              simp only [U1, Set.mem_union, hnE6, hnCore, or_false, U1_B6, box3, Set.mem_setOf_eq]
              intro h; linarith
            have hp7 : p ∈ U1 7 := Or.inl (Or.inl ⟨px, hx1, py, hy1, pz, hz1⟩)
            exact hmem {0, 1, 2, 3, 7} (fun i => by fin_cases i <;> simp [hp0, hp1, hp2, hp3, hn4, hn5, hn6, hp7]) (by decide)
          · have hn2 : p ∉ U1 2 := fun h => pz (by simpa [U1] using h.2)
            have hn7 : p ∉ U1 7 := by
              simp only [U1, Set.mem_union, hnE7, hnCore, or_false, U1_B7, box3, Set.mem_setOf_eq]
              intro h; linarith
            by_cases h6 : p ∈ U1 6
            · exact hmem {0, 1, 3, 6} (fun i => by fin_cases i <;> simp [hp0, hp1, hn2, hp3, hn4, hn5, h6, hn7]) (by decide)
            · exact hmem {0, 1, 3} (fun i => by fin_cases i <;> simp [hp0, hp1, hn2, hp3, hn4, hn5, h6, hn7]) (by decide)
        · have hn1 : p ∉ U1 1 := fun h => py (by simpa [U1] using h.2)
          have hn6 : p ∉ U1 6 := by
            simp only [U1, Set.mem_union, hnE6, hnCore, or_false, U1_B6, box3, Set.mem_setOf_eq]
            intro h; linarith
          have hn7 : p ∉ U1 7 := by
            simp only [U1, Set.mem_union, hnE7, hnCore, or_false, U1_B7, box3, Set.mem_setOf_eq]
            intro h; linarith
          by_cases pz : 0 < p 2
          · have hp2 : p ∈ U1 2 := ⟨hp3, by simp; linarith⟩
            by_cases h5 : p ∈ U1 5
            · exact hmem {0, 2, 3, 5} (fun i => by fin_cases i <;> simp [hp0, hn1, hp2, hp3, hn4, h5, hn6, hn7]) (by decide)
            · exact hmem {0, 2, 3} (fun i => by fin_cases i <;> simp [hp0, hn1, hp2, hp3, hn4, h5, hn6, hn7]) (by decide)
          · have hn2 : p ∉ U1 2 := fun h => pz (by simpa [U1] using h.2)
            have hn5 : p ∉ U1 5 := by
              simp only [U1, Set.mem_union, hnE5, hnCore, or_false, U1_B5, box3, Set.mem_setOf_eq]
              intro h; linarith
            exact hmem {0, 3} (fun i => by fin_cases i <;> simp [hp0, hn1, hn2, hp3, hn4, hn5, hn6, hn7]) (by decide)
      · have hn0 : p ∉ U1 0 := fun h => px (by simpa [U1] using h.2)
        have hn5 : p ∉ U1 5 := by
          simp only [U1, Set.mem_union, hnE5, hnCore, or_false, U1_B5, box3, Set.mem_setOf_eq]
          intro h; linarith
        have hn6 : p ∉ U1 6 := by
          simp only [U1, Set.mem_union, hnE6, hnCore, or_false, U1_B6, box3, Set.mem_setOf_eq]
          intro h; linarith
        have hn7 : p ∉ U1 7 := by
          simp only [U1, Set.mem_union, hnE7, hnCore, or_false, U1_B7, box3, Set.mem_setOf_eq]
          intro h; linarith
        by_cases py : 0 < p 1
        · have hp1 : p ∈ U1 1 := ⟨hp3, by simp; linarith⟩
          by_cases pz : 0 < p 2
          · have hp2 : p ∈ U1 2 := ⟨hp3, by simp; linarith⟩
            by_cases h4 : p ∈ U1 4
            · exact hmem {1, 2, 3, 4} (fun i => by fin_cases i <;> simp [hn0, hp1, hp2, hp3, h4, hn5, hn6, hn7]) (by decide)
            · exact hmem {1, 2, 3} (fun i => by fin_cases i <;> simp [hn0, hp1, hp2, hp3, h4, hn5, hn6, hn7]) (by decide)
          · have hn2 : p ∉ U1 2 := fun h => pz (by simpa [U1] using h.2)
            have hn4 : p ∉ U1 4 := by
              simp only [U1, Set.mem_union, hnE4, hnCore, or_false, U1_B4, box3, Set.mem_setOf_eq]
              intro h; linarith
            exact hmem {1, 3} (fun i => by fin_cases i <;> simp [hn0, hp1, hn2, hp3, hn4, hn5, hn6, hn7]) (by decide)
        · have hn1 : p ∉ U1 1 := fun h => py (by simpa [U1] using h.2)
          have pz : 0 < p 2 := by linarith
          have hp2 : p ∈ U1 2 := ⟨hp3, by simp; linarith⟩
          have hn4 : p ∉ U1 4 := by
            simp only [U1, Set.mem_union, hnE4, hnCore, or_false, U1_B4, box3, Set.mem_setOf_eq]
            intro h; linarith
          exact hmem {2, 3} (fun i => by fin_cases i <;> simp [hn0, hn1, hp2, hp3, hn4, hn5, hn6, hn7]) (by decide)
    · -- Outside U1_base3: none of B4, B5, B6, B7 can contain p!
      have hn0 : p ∉ U1 0 := fun h => hbase h.1
      have hn1 : p ∉ U1 1 := fun h => hbase h.1
      have hn2 : p ∉ U1 2 := fun h => hbase h.1
      have hn3 : p ∉ U1 3 := hbase
      have hnB4 : p ∉ U1_B4 := fun h => hbase ⟨⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2]⟩, by simp; linarith [h.1, h.2.2.1, h.2.2.2.2.1]⟩
      have hnB5 : p ∉ U1_B5 := fun h => hbase ⟨⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2]⟩, by simp; linarith [h.1, h.2.2.1, h.2.2.2.2.1]⟩
      have hnB6 : p ∉ U1_B6 := fun h => hbase ⟨⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2]⟩, by simp; linarith [h.1, h.2.2.1, h.2.2.2.2.1]⟩
      have hnB7 : p ∉ U1_B7 := fun h => hbase ⟨⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2]⟩, by simp; linarith [h.1, h.2.2.1, h.2.2.2.2.1]⟩
      by_cases hC : p ∈ U1_Core
      · have h4 : p ∈ U1 4 := Or.inr hC
        have h5 : p ∈ U1 5 := Or.inr hC
        have h6 : p ∈ U1 6 := Or.inr hC
        have h7 : p ∈ U1 7 := Or.inr hC
        exact hmem {4, 5, 6, 7} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, h5, h6, h7]) (by decide)
      · by_cases hE4 : p ∈ U1_E4
        · have h4 : p ∈ U1 4 := Or.inl (Or.inr hE4)
          have hn5 : p ∉ U1 5 := by simp [U1, hnB5, hC, U1_E5, box3]; intro h; simp [U1_E4, box3] at hE4; linarith
          have hn6 : p ∉ U1 6 := by simp [U1, hnB6, hC, U1_E6, box3]; intro h; simp [U1_E4, box3] at hE4; linarith
          have hn7 : p ∉ U1 7 := by simp [U1, hnB7, hC, U1_E7, box3]; intro h; simp [U1_E4, box3] at hE4; linarith
          exact hmem {4} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, hn5, hn6, hn7]) (by decide)
        · by_cases hE5 : p ∈ U1_E5
          · have h5 : p ∈ U1 5 := Or.inl (Or.inr hE5)
            have hn4 : p ∉ U1 4 := by simp [U1, hnB4, hE4, hC]
            have hn6 : p ∉ U1 6 := by simp [U1, hnB6, hC, U1_E6, box3]; intro h; simp [U1_E5, box3] at hE5; linarith
            have hn7 : p ∉ U1 7 := by simp [U1, hnB7, hC, U1_E7, box3]; intro h; simp [U1_E5, box3] at hE5; linarith
            exact hmem {5} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, hn4, h5, hn6, hn7]) (by decide)
          · by_cases hE6 : p ∈ U1_E6
            · have h6 : p ∈ U1 6 := Or.inl (Or.inr hE6)
              have hn4 : p ∉ U1 4 := by simp [U1, hnB4, hE4, hC]
              have hn5 : p ∉ U1 5 := by simp [U1, hnB5, hE5, hC]
              have hn7 : p ∉ U1 7 := by simp [U1, hnB7, hC, U1_E7, box3]; intro h; simp [U1_E6, box3] at hE6; linarith
              exact hmem {6} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, hn4, hn5, h6, hn7]) (by decide)
            · by_cases hE7 : p ∈ U1_E7
              · have h7 : p ∈ U1 7 := Or.inl (Or.inr hE7)
                have hn4 : p ∉ U1 4 := by simp [U1, hnB4, hE4, hC]
                have hn5 : p ∉ U1 5 := by simp [U1, hnB5, hE5, hC]
                have hn6 : p ∉ U1 6 := by simp [U1, hnB6, hE6, hC]
                exact hmem {7} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, h7]) (by decide)
              · have hn4 : p ∉ U1 4 := by simp [U1, hnB4, hE4, hC]
                have hn5 : p ∉ U1 5 := by simp [U1, hnB5, hE5, hC]
                have hn6 : p ∉ U1 6 := by simp [U1, hnB6, hE6, hC]
                have hn7 : p ∉ U1 7 := by simp [U1, hnB7, hE7, hC]
                exact hmem ∅ (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]) (by decide)

-- Realization U2 in ℝ² (petals U4, U5, U6, U7 are open rectangles!)
private def U2_A4 : Set R2 := box2 3 4 (-1/2) (1/2)
private def U2_A5 : Set R2 := box2 (-4) (-3) (-1/2) (1/2)
private def U2_A6 : Set R2 := box2 (-1/2) (1/2) 3 4
private def U2_A7 : Set R2 := box2 (-1/2) (1/2) (-4) (-3)
private def U2_D03 : Set R2 := box2 10 11 0 1
private def U2_D13 : Set R2 := box2 12 13 0 1
private def U2_D23 : Set R2 := box2 14 15 0 1
private def U2_D013 : Set R2 := box2 16 17 0 1
private def U2_D023 : Set R2 := box2 18 19 0 1
private def U2_D123 : Set R2 := box2 20 21 0 1

private def U2 : Fin 8 → Set R2
  | ⟨0, _⟩ => U2_A5 ∪ U2_A6 ∪ U2_A7 ∪ U2_D03 ∪ U2_D013 ∪ U2_D023
  | ⟨1, _⟩ => U2_A4 ∪ U2_A6 ∪ U2_A7 ∪ U2_D13 ∪ U2_D013 ∪ U2_D123
  | ⟨2, _⟩ => U2_A4 ∪ U2_A5 ∪ U2_A7 ∪ U2_D23 ∪ U2_D023 ∪ U2_D123
  | ⟨3, _⟩ => U2_A4 ∪ U2_A5 ∪ U2_A6 ∪ U2_A7 ∪ U2_D03 ∪ U2_D13 ∪ U2_D23 ∪ U2_D013 ∪ U2_D023 ∪ U2_D123
  | ⟨4, _⟩ => box2 (-1) 5 (-1) 1
  | ⟨5, _⟩ => box2 (-5) 1 (-1) 1
  | ⟨6, _⟩ => box2 (-1) 1 (-1) 5
  | ⟨7, _⟩ => box2 (-1) 1 (-5) 1

private lemma U2_open (i : Fin 8) : IsOpen (U2 i) := by
  fin_cases i
  · exact (((((box2_isOpen _ _ _ _).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union
      (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)
  · exact (((((box2_isOpen _ _ _ _).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union
      (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)
  · exact (((((box2_isOpen _ _ _ _).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union
      (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)
  · exact (((((((((box2_isOpen _ _ _ _).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union
      (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union
      (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union (box2_isOpen _ _ _ _)).union
      (box2_isOpen _ _ _ _)
  · exact box2_isOpen _ _ _ _
  · exact box2_isOpen _ _ _ _
  · exact box2_isOpen _ _ _ _
  · exact box2_isOpen _ _ _ _

private def pt2 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

private lemma U2_witness (σ : Finset (Fin 8)) (x y : ℝ)
    (h0 : (pt2 x y ∈ U2 0) ↔ (0 : Fin 8) ∈ σ)
    (h1 : (pt2 x y ∈ U2 1) ↔ (1 : Fin 8) ∈ σ)
    (h2 : (pt2 x y ∈ U2 2) ↔ (2 : Fin 8) ∈ σ)
    (h3 : (pt2 x y ∈ U2 3) ↔ (3 : Fin 8) ∈ σ)
    (h4 : (pt2 x y ∈ U2 4) ↔ (4 : Fin 8) ∈ σ)
    (h5 : (pt2 x y ∈ U2 5) ↔ (5 : Fin 8) ∈ σ)
    (h6 : (pt2 x y ∈ U2 6) ↔ (6 : Fin 8) ∈ σ)
    (h7 : (pt2 x y ∈ U2 7) ↔ (7 : Fin 8) ∈ σ) :
    ∃ p : R2, ∀ i : Fin 8, p ∈ U2 i ↔ i ∈ σ := by
  refine ⟨pt2 x y, fun i => ?_⟩
  fin_cases i <;> assumption

set_option maxHeartbeats 2000000 in
private lemma U2_realizes : Realizes C3 U2 := by
  intro σ
  constructor
  · intro hσ
    simp only [C3, C3_finset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact U2_witness _ (-10) 0
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (21/2) (1/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (25/2) (1/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (29/2) (1/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (33/2) (1/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (37/2) (1/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (41/2) (1/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ 2 0
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (-2) 0
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ 0 2
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ 0 (-2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (7/2) 0
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ (-7/2) 0
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ 0 (7/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ 0 (-7/2)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
    · exact U2_witness _ 0 0
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013, U2_D023, U2_D123, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
        (by simp [U2, box2, pt2] <;> norm_num) (by simp [U2, box2, pt2] <;> norm_num)
  · rintro ⟨p, hp⟩
    have hmem : ∀ τ : Finset (Fin 8), (∀ i : Fin 8, p ∈ U2 i ↔ i ∈ τ) → τ ∈ C3_finset → σ ∈ C3 := by
      intro τ hτ hτC
      have heq : σ = τ := Finset.ext fun i => (hp i).symm.trans (hτ i)
      subst heq; exact hτC
    -- Clean box-membership helper:
    have box_disj : ∀ (x0 x1 y0 y1 a0 a1 b0 b1 : ℝ),
        (x1 ≤ a0 ∨ a1 ≤ x0 ∨ y1 ≤ b0 ∨ b1 ≤ y0) →
        p ∈ box2 x0 x1 y0 y1 → p ∉ box2 a0 a1 b0 b1 := fun _ _ _ _ _ _ _ _ hd hp ha => by
      simp only [box2, Set.mem_setOf_eq] at hp ha
      rcases hd with h | h | h | h <;> linarith
    have box_sub : ∀ (x0 x1 y0 y1 a0 a1 b0 b1 : ℝ),
        a0 ≤ x0 → x1 ≤ a1 → b0 ≤ y0 → y1 ≤ b1 →
        p ∈ box2 x0 x1 y0 y1 → p ∈ box2 a0 a1 b0 b1 := fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 hp => by
      simp only [box2, Set.mem_setOf_eq] at hp ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    by_cases hA4 : p ∈ U2_A4
    · have nA5 : p ∉ U2_A5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nA6 : p ∉ U2_A6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nA7 : p ∉ U2_A7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nD03 : p ∉ U2_D03 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nD13 : p ∉ U2_D13 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nD23 : p ∉ U2_D23 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have h4 : p ∈ U2 4 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA4
      have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA4
      have n0 : p ∉ U2 0 := by simp [U2, nA5, nA6, nA7, nD03, nD013, nD023]
      have h1 : p ∈ U2 1 := by simp [U2, hA4]
      have h2 : p ∈ U2 2 := by simp [U2, hA4]
      have h3 : p ∈ U2 3 := by simp [U2, hA4]
      exact hmem {1, 2, 3, 4} (fun i => by fin_cases i <;> simp [n0, h1, h2, h3, h4, n5, n6, n7]) (by decide)
    · by_cases hA5 : p ∈ U2_A5
      · have nA6 : p ∉ U2_A6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nA7 : p ∉ U2_A7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nD03 : p ∉ U2_D03 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nD13 : p ∉ U2_D13 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nD23 : p ∉ U2_D23 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have h5 : p ∈ U2 5 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA5
        have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA5
        have h0 : p ∈ U2 0 := by simp [U2, hA5]
        have n1 : p ∉ U2 1 := by simp [U2, hA4, nA6, nA7, nD13, nD013, nD123]
        have h2 : p ∈ U2 2 := by simp [U2, hA5]
        have h3 : p ∈ U2 3 := by simp [U2, hA5]
        exact hmem {0, 2, 3, 5} (fun i => by fin_cases i <;> simp [h0, n1, h2, h3, n4, h5, n6, n7]) (by decide)
      · by_cases hA6 : p ∈ U2_A6
        · have nA7 : p ∉ U2_A7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have nD03 : p ∉ U2_D03 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have nD13 : p ∉ U2_D13 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have nD23 : p ∉ U2_D23 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have h6 : p ∈ U2 6 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA6
          have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA6
          have h0 : p ∈ U2 0 := by simp [U2, hA6]
          have h1 : p ∈ U2 1 := by simp [U2, hA6]
          have n2 : p ∉ U2 2 := by simp [U2, hA4, hA5, nA7, nD23, nD023, nD123]
          have h3 : p ∈ U2 3 := by simp [U2, hA6]
          exact hmem {0, 1, 3, 6} (fun i => by fin_cases i <;> simp [h0, h1, n2, h3, n4, n5, h6, n7]) (by decide)
        · by_cases hA7 : p ∈ U2_A7
          · have nD03 : p ∉ U2_D03 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have nD13 : p ∉ U2_D13 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have nD23 : p ∉ U2_D23 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hA7
            have h7 : p ∈ U2 7 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA7
            have h0 : p ∈ U2 0 := by simp [U2, hA7]
            have h1 : p ∈ U2 1 := by simp [U2, hA7]
            have h2 : p ∈ U2 2 := by simp [U2, hA7]
            have h3 : p ∈ U2 3 := by simp [U2, hA7]
            exact hmem {0, 1, 2, 3, 7} (fun i => by fin_cases i <;> simp [h0, h1, h2, h3, n4, n5, n6, h7]) (by decide)
          · by_cases hD03 : p ∈ U2_D03
            · have nD13 : p ∉ U2_D13 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have nD23 : p ∉ U2_D23 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD03
              have h0 : p ∈ U2 0 := by simp [U2, hD03]
              have n1 : p ∉ U2 1 := by simp [U2, hA4, hA6, hA7, nD13, nD013, nD123]
              have n2 : p ∉ U2 2 := by simp [U2, hA4, hA5, hA7, nD23, nD023, nD123]
              have h3 : p ∈ U2 3 := by simp [U2, hD03]
              exact hmem {0, 3} (fun i => by fin_cases i <;> simp [h0, n1, n2, h3, n4, n5, n6, n7]) (by decide)
            · by_cases hD13 : p ∈ U2_D13
              · have nD23 : p ∉ U2_D23 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD13
                have n0 : p ∉ U2 0 := by simp [U2, hA5, hA6, hA7, hD03, nD013, nD023]
                have h1 : p ∈ U2 1 := by simp [U2, hD13]
                have n2 : p ∉ U2 2 := by simp [U2, hA4, hA5, hA7, nD23, nD023, nD123]
                have h3 : p ∈ U2 3 := by simp [U2, hD13]
                exact hmem {1, 3} (fun i => by fin_cases i <;> simp [n0, h1, n2, h3, n4, n5, n6, n7]) (by decide)
              · by_cases hD23 : p ∈ U2_D23
                · have nD013 : p ∉ U2_D013 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD23
                  have n0 : p ∉ U2 0 := by simp [U2, hA5, hA6, hA7, hD03, nD013, nD023]
                  have n1 : p ∉ U2 1 := by simp [U2, hA4, hA6, hA7, hD13, nD013, nD123]
                  have h2 : p ∈ U2 2 := by simp [U2, hD23]
                  have h3 : p ∈ U2 3 := by simp [U2, hD23]
                  exact hmem {2, 3} (fun i => by fin_cases i <;> simp [n0, n1, h2, h3, n4, n5, n6, n7]) (by decide)
                · by_cases hD013 : p ∈ U2_D013
                  · have nD023 : p ∉ U2_D023 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD013
                    have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD013
                    have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD013
                    have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD013
                    have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD013
                    have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD013
                    have h0 : p ∈ U2 0 := by simp [U2, hD013]
                    have h1 : p ∈ U2 1 := by simp [U2, hD013]
                    have n2 : p ∉ U2 2 := by simp [U2, hA4, hA5, hA7, hD23, nD023, nD123]
                    have h3 : p ∈ U2 3 := by simp [U2, hD013]
                    exact hmem {0, 1, 3} (fun i => by fin_cases i <;> simp [h0, h1, n2, h3, n4, n5, n6, n7]) (by decide)
                  · by_cases hD023 : p ∈ U2_D023
                    · have nD123 : p ∉ U2_D123 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD023
                      have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD023
                      have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD023
                      have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD023
                      have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD023
                      have h0 : p ∈ U2 0 := by simp [U2, hD023]
                      have n1 : p ∉ U2 1 := by simp [U2, hA4, hA6, hA7, hD13, hD013, nD123]
                      have h2 : p ∈ U2 2 := by simp [U2, hD023]
                      have h3 : p ∈ U2 3 := by simp [U2, hD023]
                      exact hmem {0, 2, 3} (fun i => by fin_cases i <;> simp [h0, n1, h2, h3, n4, n5, n6, n7]) (by decide)
                    · by_cases hD123 : p ∈ U2_D123
                      · have n4 : p ∉ U2 4 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD123
                        have n5 : p ∉ U2 5 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD123
                        have n6 : p ∉ U2 6 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD123
                        have n7 : p ∉ U2 7 := box_disj _ _ _ _ _ _ _ _ (by norm_num) hD123
                        have n0 : p ∉ U2 0 := by simp [U2, hA5, hA6, hA7, hD03, hD013, hD023]
                        have h1 : p ∈ U2 1 := by simp [U2, hD123]
                        have h2 : p ∈ U2 2 := by simp [U2, hD123]
                        have h3 : p ∈ U2 3 := by simp [U2, hD123]
                        exact hmem {1, 2, 3} (fun i => by fin_cases i <;> simp [n0, h1, h2, h3, n4, n5, n6, n7]) (by decide)
                      · -- Not in any of the 10 small boxes: p ∉ U2 0,1,2,3
                        have hn0 : p ∉ U2 0 := by simp [U2, hA5, hA6, hA7, hD03, hD013, hD023]
                        have hn1 : p ∉ U2 1 := by simp [U2, hA4, hA6, hA7, hD13, hD013, hD123]
                        have hn2 : p ∉ U2 2 := by simp [U2, hA4, hA5, hA7, hD23, hD023, hD123]
                        have hn3 : p ∉ U2 3 := by simp [U2, hA4, hA5, hA6, hA7, hD03, hD13, hD23, hD013, hD023, hD123]
                        by_cases hcore : p ∈ box2 (-1) 1 (-1) 1
                        · have h4 : p ∈ U2 4 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcore
                          have h5 : p ∈ U2 5 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcore
                          have h6 : p ∈ U2 6 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcore
                          have h7 : p ∈ U2 7 := box_sub _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcore
                          exact hmem {4, 5, 6, 7} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, h5, h6, h7]) (by decide)
                        · by_cases h4 : p ∈ U2 4
                          · have h4' := h4; simp only [U2, box2, Set.mem_setOf_eq] at h4' hcore
                            have hx : 1 ≤ p 0 := by by_contra h; exact hcore ⟨h4'.1, by linarith, h4'.2.2.1, h4'.2.2.2⟩
                            have n5 : p ∉ U2 5 := fun h => by simp only [U2, box2, Set.mem_setOf_eq] at h; linarith
                            have n6 : p ∉ U2 6 := fun h => by simp only [U2, box2, Set.mem_setOf_eq] at h; linarith
                            have n7 : p ∉ U2 7 := fun h => by simp only [U2, box2, Set.mem_setOf_eq] at h; linarith
                            exact hmem {4} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, n5, n6, n7]) (by decide)
                          · by_cases h5 : p ∈ U2 5
                            · have h5' := h5; simp only [U2, box2, Set.mem_setOf_eq] at h5' hcore
                              have hx : p 0 ≤ -1 := by by_contra h; exact hcore ⟨by linarith, h5'.2.1, h5'.2.2.1, h5'.2.2.2⟩
                              have n6 : p ∉ U2 6 := fun h => by simp only [U2, box2, Set.mem_setOf_eq] at h; linarith
                              have n7 : p ∉ U2 7 := fun h => by simp only [U2, box2, Set.mem_setOf_eq] at h; linarith
                              exact hmem {5} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, h5, n6, n7]) (by decide)
                            · by_cases h6 : p ∈ U2 6
                              · have h6' := h6; simp only [U2, box2, Set.mem_setOf_eq] at h6' hcore
                                have hy : 1 ≤ p 1 := by by_contra h; exact hcore ⟨h6'.1, h6'.2.1, h6'.2.2.1, by linarith⟩
                                have n7 : p ∉ U2 7 := fun h => by simp only [U2, box2, Set.mem_setOf_eq] at h; linarith
                                exact hmem {6} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, h5, h6, n7]) (by decide)
                              · by_cases h7 : p ∈ U2 7
                                · exact hmem {7} (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, h5, h6, h7]) (by decide)
                                · exact hmem ∅ (fun i => by fin_cases i <;> simp [hn0, hn1, hn2, hn3, h4, h5, h6, h7]) (by decide)

-- Trunk correspondence
private def tk (s : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  C3_finset.filter (fun c => s ⊆ c)

private lemma region_inter_eq {d : ℕ} (U : Fin 8 → Set (EuclideanSpace ℝ (Fin d)))
    (a b : Finset (Fin 8)) : region U a ∩ region U b = region U (a ∪ b) := by
  ext p
  simp only [region, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨ha, hb⟩ i (hi | hi)
    · exact ha i hi
    · exact hb i hi
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩

private lemma tk_union (a b : Finset (Fin 8)) : tk (a ∪ b) = tk a ∩ tk b := by
  ext c; simp only [tk, Finset.mem_filter, Finset.mem_inter, Finset.union_subset_iff]; tauto

private lemma region_eq_of_tk_eq {d : ℕ} (U : Fin 8 → Set (EuclideanSpace ℝ (Fin d)))
    (hR : Realizes C3 U) {a b : Finset (Fin 8)} (h : tk a = tk b) :
    region U a = region U b := by
  ext p
  classical
  let σ : Finset (Fin 8) := Finset.univ.filter (fun i => p ∈ U i)
  have hσ : σ ∈ C3_finset := (hR σ).mpr ⟨p, fun i => by simp [σ]⟩
  have h1 : p ∈ region U a ↔ σ ∈ tk a := by
    simp only [region, Set.mem_setOf_eq, tk, Finset.mem_filter, hσ, true_and, Finset.subset_iff,
      σ, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : p ∈ region U b ↔ σ ∈ tk b := by
    simp only [region, Set.mem_setOf_eq, tk, Finset.mem_filter, hσ, true_and, Finset.subset_iff,
      σ, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, h2, h]

private lemma tk_eq_of_region_eq {d : ℕ} (U : Fin 8 → Set (EuclideanSpace ℝ (Fin d)))
    (hR : Realizes C3 U) {a b : Finset (Fin 8)} (h : region U a = region U b) :
    tk a = tk b := by
  ext c
  simp only [tk, Finset.mem_filter]
  constructor
  · rintro ⟨hc, hac⟩
    refine ⟨hc, ?_⟩
    rcases (hR c).mp hc with ⟨p, hp⟩
    have hpa : p ∈ region U a := fun i hi => (hp i).mpr (hac hi)
    have hpb : p ∈ region U b := h ▸ hpa
    exact fun i hi => (hp i).mp (hpb i hi)
  · rintro ⟨hc, hbc⟩
    refine ⟨hc, ?_⟩
    rcases (hR c).mp hc with ⟨p, hp⟩
    have hpb : p ∈ region U b := fun i hi => (hp i).mpr (hbc hi)
    have hpa : p ∈ region U a := h.symm ▸ hpb
    exact fun i hi => (hp i).mp (hpa i hi)

private lemma tk_nonempty_of_region_nonempty {d : ℕ} (U : Fin 8 → Set (EuclideanSpace ℝ (Fin d)))
    (hR : Realizes C3 U) {a : Finset (Fin 8)} (h : (region U a).Nonempty) :
    (tk a).Nonempty := by
  classical
  rcases h with ⟨p, hp⟩
  let σ : Finset (Fin 8) := Finset.univ.filter (fun i => p ∈ U i)
  have hσ : σ ∈ C3_finset := (hR σ).mpr ⟨p, fun i => by simp [σ]⟩
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, fun i hi => by simp [σ, hp i hi]⟩⟩

private lemma region_empty_of_tk_empty {d : ℕ} (U : Fin 8 → Set (EuclideanSpace ℝ (Fin d)))
    (hR : Realizes C3 U) {a : Finset (Fin 8)} (h : tk a = ∅) :
    region U a = ∅ := by
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with hne'
  rcases tk_nonempty_of_region_nonempty U hR hne' with ⟨c, hc⟩
  rw [h] at hc; exact Finset.notMem_empty c hc

private lemma tk_empty_of_region_empty {d : ℕ} (U : Fin 8 → Set (EuclideanSpace ℝ (Fin d)))
    (hR : Realizes C3 U) {a : Finset (Fin 8)} (h : region U a = ∅) :
    tk a = ∅ := by
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨c, hc⟩
  rw [tk, Finset.mem_filter] at hc
  rcases (hR c).mp hc.1 with ⟨p, hp⟩
  have hpa : p ∈ region U a := fun i hi => (hp i).mpr (hc.2 hi)
  rw [h] at hpa; exact hpa

-- Convexity of trunks in U1 and U2
private lemma U1_region_convex (s : Finset (Fin 8))
    (hnot : tk s ≠ tk {4} ∧ tk s ≠ tk {5} ∧ tk s ≠ tk {6} ∧ tk s ≠ tk {7}) :
    Convex ℝ (region U1 s) := by
  have hclass :
      tk s = ∅ ∨ tk s = tk ∅ ∨
      tk s = tk {0} ∨ tk s = tk {1} ∨ tk s = tk {2} ∨ tk s = tk {3} ∨
      tk s = tk {0, 1} ∨ tk s = tk {0, 2} ∨ tk s = tk {1, 2} ∨
      tk s = tk {1, 2, 3, 4} ∨ tk s = tk {0, 2, 3, 5} ∨
      tk s = tk {0, 1, 3, 6} ∨ tk s = tk {0, 1, 2, 3, 7} ∨ tk s = tk {4, 5, 6, 7} :=
    (forall_finset8 (P := fun s =>
      (tk s ≠ tk {4} ∧ tk s ≠ tk {5} ∧ tk s ≠ tk {6} ∧ tk s ≠ tk {7}) →
      tk s = ∅ ∨ tk s = tk ∅ ∨
      tk s = tk {0} ∨ tk s = tk {1} ∨ tk s = tk {2} ∨ tk s = tk {3} ∨
      tk s = tk {0, 1} ∨ tk s = tk {0, 2} ∨ tk s = tk {1, 2} ∨
      tk s = tk {1, 2, 3, 4} ∨ tk s = tk {0, 2, 3, 5} ∨
      tk s = tk {0, 1, 3, 6} ∨ tk s = tk {0, 1, 2, 3, 7} ∨ tk s = tk {4, 5, 6, 7})
      (fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide)) s hnot
  have hb3 : Convex ℝ U1_base3 := (box3_convex _ _ _ _ _ _).inter (convex_lin3 _ _ _ _)
  rcases hclass with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [region_empty_of_tk_empty U1 U1_realizes h]; exact convex_empty
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 ∅ = Set.univ := by ext p; simp [region]
    rw [this]; exact convex_univ
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {0} = U1 0 := by ext p; simp [region]
    rw [this]; exact hb3.inter (convex_lin3 _ _ _ _)
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {1} = U1 1 := by ext p; simp [region]
    rw [this]; exact hb3.inter (convex_lin3 _ _ _ _)
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {2} = U1 2 := by ext p; simp [region]
    rw [this]; exact hb3.inter (convex_lin3 _ _ _ _)
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {3} = U1_base3 := by ext p; simp [region, U1]
    rw [this]; exact hb3
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {0, 1} = U1 0 ∩ U1 1 := by ext p; simp [region]
    rw [this]; exact (hb3.inter (convex_lin3 _ _ _ _)).inter (hb3.inter (convex_lin3 _ _ _ _))
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {0, 2} = U1 0 ∩ U1 2 := by ext p; simp [region]
    rw [this]; exact (hb3.inter (convex_lin3 _ _ _ _)).inter (hb3.inter (convex_lin3 _ _ _ _))
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {1, 2} = U1 1 ∩ U1 2 := by ext p; simp [region]
    rw [this]; exact (hb3.inter (convex_lin3 _ _ _ _)).inter (hb3.inter (convex_lin3 _ _ _ _))
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {1, 2, 3, 4} = U1_B4 := by
      ext p; simp only [region, U1, U1_base3, U1_B4, U1_E4, U1_Core, box3, Set.mem_setOf_eq,
        Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h4 := hp 4 (by decide)
        rcases h4 with (hB4 | hE4) | hC
        · exact hB4
        · linarith [h3.1.2.1, hE4.1]
        · linarith [h3.1.2.1, hC.1]
      · intro hB4 i hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
        · exact ⟨⟨⟨by linarith [hB4.1], by linarith [hB4.2.1], by linarith [hB4.2.2.1], by linarith [hB4.2.2.2.1], by linarith [hB4.2.2.2.2.1], by linarith [hB4.2.2.2.2.2]⟩, by linarith [hB4.1, hB4.2.2.1, hB4.2.2.2.2.1]⟩, by linarith [hB4.2.2.1]⟩
        · exact ⟨⟨⟨by linarith [hB4.1], by linarith [hB4.2.1], by linarith [hB4.2.2.1], by linarith [hB4.2.2.2.1], by linarith [hB4.2.2.2.2.1], by linarith [hB4.2.2.2.2.2]⟩, by linarith [hB4.1, hB4.2.2.1, hB4.2.2.2.2.1]⟩, by linarith [hB4.2.2.2.2.1]⟩
        · exact ⟨⟨by linarith [hB4.1], by linarith [hB4.2.1], by linarith [hB4.2.2.1], by linarith [hB4.2.2.2.1], by linarith [hB4.2.2.2.2.1], by linarith [hB4.2.2.2.2.2]⟩, by linarith [hB4.1, hB4.2.2.1, hB4.2.2.2.2.1]⟩
        · exact Or.inl (Or.inl hB4)
    rw [this]; exact box3_convex _ _ _ _ _ _
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {0, 2, 3, 5} = U1_B5 := by
      ext p; simp only [region, U1, U1_base3, U1_B5, U1_E5, U1_Core, box3, Set.mem_setOf_eq,
        Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h5 := hp 5 (by decide)
        rcases h5 with (hB5 | hE5) | hC
        · exact hB5
        · linarith [h3.1.2.1, hE5.1]
        · linarith [h3.1.2.1, hC.1]
      · intro hB5 i hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
        · exact ⟨⟨⟨by linarith [hB5.1], by linarith [hB5.2.1], by linarith [hB5.2.2.1], by linarith [hB5.2.2.2.1], by linarith [hB5.2.2.2.2.1], by linarith [hB5.2.2.2.2.2]⟩, by linarith [hB5.1, hB5.2.2.1, hB5.2.2.2.2.1]⟩, by linarith [hB5.1]⟩
        · exact ⟨⟨⟨by linarith [hB5.1], by linarith [hB5.2.1], by linarith [hB5.2.2.1], by linarith [hB5.2.2.2.1], by linarith [hB5.2.2.2.2.1], by linarith [hB5.2.2.2.2.2]⟩, by linarith [hB5.1, hB5.2.2.1, hB5.2.2.2.2.1]⟩, by linarith [hB5.2.2.2.2.1]⟩
        · exact ⟨⟨by linarith [hB5.1], by linarith [hB5.2.1], by linarith [hB5.2.2.1], by linarith [hB5.2.2.2.1], by linarith [hB5.2.2.2.2.1], by linarith [hB5.2.2.2.2.2]⟩, by linarith [hB5.1, hB5.2.2.1, hB5.2.2.2.2.1]⟩
        · exact Or.inl (Or.inl hB5)
    rw [this]; exact box3_convex _ _ _ _ _ _
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {0, 1, 3, 6} = U1_B6 := by
      ext p; simp only [region, U1, U1_base3, U1_B6, U1_E6, U1_Core, box3, Set.mem_setOf_eq,
        Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h6 := hp 6 (by decide)
        rcases h6 with (hB6 | hE6) | hC
        · exact hB6
        · linarith [h3.1.2.1, hE6.1]
        · linarith [h3.1.2.1, hC.1]
      · intro hB6 i hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
        · exact ⟨⟨⟨by linarith [hB6.1], by linarith [hB6.2.1], by linarith [hB6.2.2.1], by linarith [hB6.2.2.2.1], by linarith [hB6.2.2.2.2.1], by linarith [hB6.2.2.2.2.2]⟩, by linarith [hB6.1, hB6.2.2.1, hB6.2.2.2.2.1]⟩, by linarith [hB6.1]⟩
        · exact ⟨⟨⟨by linarith [hB6.1], by linarith [hB6.2.1], by linarith [hB6.2.2.1], by linarith [hB6.2.2.2.1], by linarith [hB6.2.2.2.2.1], by linarith [hB6.2.2.2.2.2]⟩, by linarith [hB6.1, hB6.2.2.1, hB6.2.2.2.2.1]⟩, by linarith [hB6.2.2.1]⟩
        · exact ⟨⟨by linarith [hB6.1], by linarith [hB6.2.1], by linarith [hB6.2.2.1], by linarith [hB6.2.2.2.1], by linarith [hB6.2.2.2.2.1], by linarith [hB6.2.2.2.2.2]⟩, by linarith [hB6.1, hB6.2.2.1, hB6.2.2.2.2.1]⟩
        · exact Or.inl (Or.inl hB6)
    rw [this]; exact box3_convex _ _ _ _ _ _
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {0, 1, 2, 3, 7} = U1_B7 := by
      ext p; simp only [region, U1, U1_base3, U1_B7, U1_E7, U1_Core, box3, Set.mem_setOf_eq,
        Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h7 := hp 7 (by decide)
        rcases h7 with (hB7 | hE7) | hC
        · exact hB7
        · linarith [h3.1.2.1, hE7.1]
        · linarith [h3.1.2.1, hC.1]
      · intro hB7 i hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
        · exact ⟨⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩, by linarith [hB7.1]⟩
        · exact ⟨⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩, by linarith [hB7.2.2.1]⟩
        · exact ⟨⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩, by linarith [hB7.2.2.2.2.1]⟩
        · exact ⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩
        · exact Or.inl (Or.inl hB7)
    rw [this]; exact box3_convex _ _ _ _ _ _
  · rw [region_eq_of_tk_eq U1 U1_realizes h]
    have : region U1 {4, 5, 6, 7} = U1_Core := by
      ext p; simp only [region, U1, U1_B4, U1_B5, U1_E4, U1_E5, U1_Core, box3, Set.mem_setOf_eq,
        Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h4 := hp 4 (by decide); have h5 := hp 5 (by decide)
        rcases h4 with (hB4 | hE4) | hC
        · rcases h5 with (hB5 | hE5) | hC
          · linarith [hB4.2.1, hB5.1]
          · linarith [hB4.2.1, hE5.1]
          · exact hC
        · rcases h5 with (hB5 | hE5) | hC
          · linarith [hE4.1, hB5.2.1]
          · linarith [hE4.2.1, hE5.1]
          · exact hC
        · exact hC
      · intro hC i hi
        rcases hi with rfl | rfl | rfl | rfl <;> exact Or.inr hC
    rw [this]; exact box3_convex _ _ _ _ _ _

private lemma U2_region_convex (s : Finset (Fin 8))
    (hsub : tk s = ∅ ∨ tk s = tk {4} ∨ tk s = tk {5} ∨ tk s = tk {6} ∨ tk s = tk {7} ∨
      tk s = tk {1, 2, 3, 4} ∨ tk s = tk {0, 2, 3, 5} ∨
      tk s = tk {0, 1, 3, 6} ∨ tk s = tk {0, 1, 2, 3, 7} ∨ tk s = tk {4, 5, 6, 7}) :
    Convex ℝ (region U2 s) := by
  rcases hsub with h | h | h | h | h | h | h | h | h | h
  · rw [region_empty_of_tk_empty U2 U2_realizes h]; exact convex_empty
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {4} = U2 4 := by ext p; simp [region]
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {5} = U2 5 := by ext p; simp [region]
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {6} = U2 6 := by ext p; simp [region]
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {7} = U2 7 := by ext p; simp [region]
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {1, 2, 3, 4} = U2_A4 := by
      ext p; simp only [region, U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013,
        U2_D023, U2_D123, box2, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h4 := hp 4 (by decide)
        simp only [Set.mem_union, Set.mem_setOf_eq] at h3 h4
        rcases h3 with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> first | exact h | linarith
      · intro hA4 i hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA4))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA4))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA4))))))))
        · exact ⟨by linarith [hA4.1], by linarith [hA4.2.1], by linarith [hA4.2.2.1], by linarith [hA4.2.2.2]⟩
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {0, 2, 3, 5} = U2_A5 := by
      ext p; simp only [region, U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013,
        U2_D023, U2_D123, box2, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h5 := hp 5 (by decide)
        simp only [Set.mem_union, Set.mem_setOf_eq] at h3 h5
        rcases h3 with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> first | exact h | linarith
      · intro hA5 i hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA5))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA5))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA5))))))))
        · exact ⟨by linarith [hA5.1], by linarith [hA5.2.1], by linarith [hA5.2.2.1], by linarith [hA5.2.2.2]⟩
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {0, 1, 3, 6} = U2_A6 := by
      ext p; simp only [region, U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013,
        U2_D023, U2_D123, box2, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h6 := hp 6 (by decide)
        simp only [Set.mem_union, Set.mem_setOf_eq] at h3 h6
        rcases h3 with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> first | exact h | linarith
      · intro hA6 i hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA6))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA6))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA6)))))))
        · exact ⟨by linarith [hA6.1], by linarith [hA6.2.1], by linarith [hA6.2.2.1], by linarith [hA6.2.2.2]⟩
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {0, 1, 2, 3, 7} = U2_A7 := by
      ext p; simp only [region, U2, U2_A4, U2_A5, U2_A6, U2_A7, U2_D03, U2_D13, U2_D23, U2_D013,
        U2_D023, U2_D123, box2, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h3 := hp 3 (by decide); have h7 := hp 7 (by decide)
        simp only [Set.mem_union, Set.mem_setOf_eq] at h3 h7
        rcases h3 with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> first | exact h | linarith
      · intro hA7 i hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr hA7)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hA7)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hA7)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA7))))))
        · exact ⟨by linarith [hA7.1], by linarith [hA7.2.1], by linarith [hA7.2.2.1], by linarith [hA7.2.2.2]⟩
    rw [this]; exact box2_convex _ _ _ _
  · rw [region_eq_of_tk_eq U2 U2_realizes h]
    have : region U2 {4, 5, 6, 7} = box2 (-1) 1 (-1) 1 := by
      ext p; simp only [region, U2, box2, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have h4 := hp 4 (by decide); have h5 := hp 5 (by decide)
        have h6 := hp 6 (by decide); have h7 := hp 7 (by decide)
        exact ⟨h4.1, h5.2.1, h4.2.2.1, h4.2.2.2⟩
      · intro h i hi
        rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    rw [this]; exact box2_convex _ _ _ _

-- Helper for U1 linear separation of B4, B5, B6, B7
private def petalRegion : Fin 4 → Set R3
  | ⟨0, _⟩ => U1_B4
  | ⟨1, _⟩ => U1_B5
  | ⟨2, _⟩ => U1_B6
  | ⟨3, _⟩ => U1_B7

private def petalCode : Fin 4 → Finset (Fin 8)
  | ⟨0, _⟩ => {1, 2, 3, 4}
  | ⟨1, _⟩ => {0, 2, 3, 5}
  | ⟨2, _⟩ => {0, 1, 3, 6}
  | ⟨3, _⟩ => {0, 1, 2, 3, 7}

private lemma U1_region_petal (k : Fin 4) : region U1 (petalCode k) = petalRegion k := by
  fin_cases k
  · ext p; simp only [region, petalCode, petalRegion, U1, U1_base3, U1_B4, U1_E4, U1_Core, box3,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp; have h3 := hp 3 (by decide); have h4 := hp 4 (by decide)
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union] at h3 h4
      rcases h4 with (h | h) | h <;> first | exact h | linarith [h3.1.2.1, h.1]
    · intro hB4 i hi; rcases hi with rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
      · exact ⟨⟨⟨by linarith [hB4.1], by linarith [hB4.2.1], by linarith [hB4.2.2.1], by linarith [hB4.2.2.2.1], by linarith [hB4.2.2.2.2.1], by linarith [hB4.2.2.2.2.2]⟩, by linarith [hB4.1, hB4.2.2.1, hB4.2.2.2.2.1]⟩, by linarith [hB4.2.2.1]⟩
      · exact ⟨⟨⟨by linarith [hB4.1], by linarith [hB4.2.1], by linarith [hB4.2.2.1], by linarith [hB4.2.2.2.1], by linarith [hB4.2.2.2.2.1], by linarith [hB4.2.2.2.2.2]⟩, by linarith [hB4.1, hB4.2.2.1, hB4.2.2.2.2.1]⟩, by linarith [hB4.2.2.2.2.1]⟩
      · exact ⟨⟨by linarith [hB4.1], by linarith [hB4.2.1], by linarith [hB4.2.2.1], by linarith [hB4.2.2.2.1], by linarith [hB4.2.2.2.2.1], by linarith [hB4.2.2.2.2.2]⟩, by linarith [hB4.1, hB4.2.2.1, hB4.2.2.2.2.1]⟩
      · exact Or.inl (Or.inl hB4)
  · ext p; simp only [region, petalCode, petalRegion, U1, U1_base3, U1_B5, U1_E5, U1_Core, box3,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp; have h3 := hp 3 (by decide); have h5 := hp 5 (by decide)
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union] at h3 h5
      rcases h5 with (h | h) | h <;> first | exact h | linarith [h3.1.2.1, h.1]
    · intro hB5 i hi; rcases hi with rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
      · exact ⟨⟨⟨by linarith [hB5.1], by linarith [hB5.2.1], by linarith [hB5.2.2.1], by linarith [hB5.2.2.2.1], by linarith [hB5.2.2.2.2.1], by linarith [hB5.2.2.2.2.2]⟩, by linarith [hB5.1, hB5.2.2.1, hB5.2.2.2.2.1]⟩, by linarith [hB5.1]⟩
      · exact ⟨⟨⟨by linarith [hB5.1], by linarith [hB5.2.1], by linarith [hB5.2.2.1], by linarith [hB5.2.2.2.1], by linarith [hB5.2.2.2.2.1], by linarith [hB5.2.2.2.2.2]⟩, by linarith [hB5.1, hB5.2.2.1, hB5.2.2.2.2.1]⟩, by linarith [hB5.2.2.2.2.1]⟩
      · exact ⟨⟨by linarith [hB5.1], by linarith [hB5.2.1], by linarith [hB5.2.2.1], by linarith [hB5.2.2.2.1], by linarith [hB5.2.2.2.2.1], by linarith [hB5.2.2.2.2.2]⟩, by linarith [hB5.1, hB5.2.2.1, hB5.2.2.2.2.1]⟩
      · exact Or.inl (Or.inl hB5)
  · ext p; simp only [region, petalCode, petalRegion, U1, U1_base3, U1_B6, U1_E6, U1_Core, box3,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp; have h3 := hp 3 (by decide); have h6 := hp 6 (by decide)
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union] at h3 h6
      rcases h6 with (h | h) | h <;> first | exact h | linarith [h3.1.2.1, h.1]
    · intro hB6 i hi; rcases hi with rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
      · exact ⟨⟨⟨by linarith [hB6.1], by linarith [hB6.2.1], by linarith [hB6.2.2.1], by linarith [hB6.2.2.2.1], by linarith [hB6.2.2.2.2.1], by linarith [hB6.2.2.2.2.2]⟩, by linarith [hB6.1, hB6.2.2.1, hB6.2.2.2.2.1]⟩, by linarith [hB6.1]⟩
      · exact ⟨⟨⟨by linarith [hB6.1], by linarith [hB6.2.1], by linarith [hB6.2.2.1], by linarith [hB6.2.2.2.1], by linarith [hB6.2.2.2.2.1], by linarith [hB6.2.2.2.2.2]⟩, by linarith [hB6.1, hB6.2.2.1, hB6.2.2.2.2.1]⟩, by linarith [hB6.2.2.1]⟩
      · exact ⟨⟨by linarith [hB6.1], by linarith [hB6.2.1], by linarith [hB6.2.2.1], by linarith [hB6.2.2.2.1], by linarith [hB6.2.2.2.2.1], by linarith [hB6.2.2.2.2.2]⟩, by linarith [hB6.1, hB6.2.2.1, hB6.2.2.2.2.1]⟩
      · exact Or.inl (Or.inl hB6)
  · ext p; simp only [region, petalCode, petalRegion, U1, U1_base3, U1_B7, U1_E7, U1_Core, box3,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp; have h3 := hp 3 (by decide); have h7 := hp 7 (by decide)
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union] at h3 h7
      rcases h7 with (h | h) | h <;> first | exact h | linarith [h3.1.2.1, h.1]
    · intro hB7 i hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
      · exact ⟨⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩, by linarith [hB7.1]⟩
      · exact ⟨⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩, by linarith [hB7.2.2.1]⟩
      · exact ⟨⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩, by linarith [hB7.2.2.2.2.1]⟩
      · exact ⟨⟨by linarith [hB7.1], by linarith [hB7.2.1], by linarith [hB7.2.2.1], by linarith [hB7.2.2.2.1], by linarith [hB7.2.2.2.2.1], by linarith [hB7.2.2.2.2.2]⟩, by linarith [hB7.1, hB7.2.2.1, hB7.2.2.2.2.1]⟩
      · exact Or.inl (Or.inl hB7)

private lemma seg_combo_neg (x y z : R3) (hz : z ∈ segment ℝ x y) (f : R3 → ℝ)
    (hlin : ∀ s t : ℝ, f (s • x + t • y) = s * f x + t * f y)
    (hx : f x < 0) (hy : f y < 0) (hz0 : 0 < f z) : False := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [hlin] at hz0
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have h1 : s * f x < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm hs0)) hx
    have h2 : t * f y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (le_of_lt hy)
    linarith

private lemma petal_no_segment (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : R3) (hx : x ∈ petalRegion i) (y : R3) (hy : y ∈ petalRegion k)
    (z : R3) (hzs : z ∈ segment ℝ x y) (hzj : z ∈ petalRegion j) : False := by
  have lin_xy : ∀ s t : ℝ, (s • x + t • y) 0 + (s • x + t • y) 1 =
      s * (x 0 + x 1) + t * (y 0 + y 1) := fun s t => by simp; ring
  have lin_xz : ∀ s t : ℝ, (s • x + t • y) 0 + (s • x + t • y) 2 =
      s * (x 0 + x 2) + t * (y 0 + y 2) := fun s t => by simp; ring
  have lin_yz : ∀ s t : ℝ, (s • x + t • y) 1 + (s • x + t • y) 2 =
      s * (x 1 + x 2) + t * (y 1 + y 2) := fun s t => by simp; ring
  have lin_nx : ∀ s t : ℝ, -(s • x + t • y) 0 = s * (-x 0) + t * (-y 0) := fun s t => by simp; ring
  have lin_ny : ∀ s t : ℝ, -(s • x + t • y) 1 = s * (-x 1) + t * (-y 1) := fun s t => by simp; ring
  have lin_nz : ∀ s t : ℝ, -(s • x + t • y) 2 = s * (-x 2) + t * (-y 2) := fun s t => by simp; ring
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try exact absurd rfl hij
  all_goals try exact absurd rfl hik
  all_goals try exact absurd rfl hjk
  all_goals simp only [petalRegion, U1_B4, U1_B5, U1_B6, U1_B7, box3, Set.mem_ofPred_eq] at hx hy hzj
  -- 24 remaining ordered triples of distinct elements of Fin 4:
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 2) lin_xz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 1) lin_ny (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 1) lin_xy (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 2) lin_nz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 1) lin_xy (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 2) lin_xz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 1 + p 2) lin_yz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 0) lin_nx (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 1) lin_xy (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 2) lin_nz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 1) lin_xy (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 1 + p 2) lin_yz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 1 + p 2) lin_yz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 0) lin_nx (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 2) lin_xz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 1) lin_ny (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 0 + p 2) lin_xz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => p 1 + p 2) lin_yz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 0) lin_nx (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 0) lin_nx (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 1) lin_ny (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 1) lin_ny (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 2) lin_nz (by linarith) (by linarith) (by linarith)
  · exact seg_combo_neg x y z hzs (fun p => -p 2) lin_nz (by linarith) (by linarith) (by linarith)

-- Finite combinatorics for C3 trunks (each decided via depth-8 Bool mask!)
private lemma tk_sub_petal_class (k : Fin 4) :
    ∀ s : Finset (Fin 8),
      let P := tk ({⟨k.val + 4, by omega⟩} : Finset (Fin 8))
      tk s ⊆ P →
        (tk s = ∅ ∨ tk s = P ∨ tk s = tk (petalCode k) ∨ tk s = tk {4, 5, 6, 7}) := by
  fin_cases k <;> exact forall_finset8 fun b0 b1 b2 b3 => by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma tk_nonpetal_sub (t : Finset (Fin 8))
    (ht : tk t ≠ tk ∅ ∧ tk t ≠ tk {4} ∧ tk t ≠ tk {5} ∧ tk t ≠ tk {6} ∧ tk t ≠ tk {7}) :
    ∀ s : Finset (Fin 8), tk s ⊆ tk t →
      tk s ≠ tk {4} ∧ tk s ≠ tk {5} ∧ tk s ≠ tk {6} ∧ tk s ≠ tk {7} := by
  intro s hs
  have h1 : ∀ a : Finset (Fin 8),
      (tk a ≠ tk ∅ ∧ tk a ≠ tk {4} ∧ tk a ≠ tk {5} ∧ tk a ≠ tk {6} ∧ tk a ≠ tk {7}) →
      ¬ (tk {4} ⊆ tk a) ∧ ¬ (tk {5} ⊆ tk a) ∧ ¬ (tk {6} ⊆ tk a) ∧ ¬ (tk {7} ⊆ tk a) :=
    forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  rcases h1 t ht with ⟨h4, h5, h6, h7⟩
  exact ⟨fun heq => h4 (heq ▸ hs), fun heq => h5 (heq ▸ hs),
    fun heq => h6 (heq ▸ hs), fun heq => h7 (heq ▸ hs)⟩

private lemma tk_petal_or_in_U3 :
    ∀ s : Finset (Fin 8),
      tk s = tk ∅ ∨ tk s = tk {4} ∨ tk s = tk {5} ∨ tk s = tk {6} ∨ tk s = tk {7} ∨
      tk s = tk {4, 5, 6, 7} ∨ tk s ⊆ tk {3} :=
  forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma tk_in_U3_contains_01237_or_singleton :
    ∀ s : Finset (Fin 8), tk s ⊆ tk {3} → (tk s).Nonempty →
      ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk s ∨
      tk s = tk (petalCode 0) ∨ tk s = tk (petalCode 1) ∨ tk s = tk (petalCode 2) :=
  forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma tk_in_U3_non_singleton_has_two_petals :
    ∀ s : Finset (Fin 8), tk s ⊆ tk {3} → (tk s).Nonempty →
      tk s ≠ tk (petalCode 0) → tk s ≠ tk (petalCode 1) →
      tk s ≠ tk (petalCode 2) → tk s ≠ tk (petalCode 3) →
      ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk s ∧
      (({1, 2, 3, 4} : Finset (Fin 8)) ∈ tk s ∨ ({0, 2, 3, 5} : Finset (Fin 8)) ∈ tk s ∨
       ({0, 1, 3, 6} : Finset (Fin 8)) ∈ tk s) :=
  forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma tk_meets_U3_and_outside :
    ∀ s : Finset (Fin 8), tk s ≠ tk ∅ →
      (∃ c ∈ tk s, c ∉ tk {3}) → (∃ c ∈ tk s, c ∈ tk {3}) →
      tk s = tk {4} ∨ tk s = tk {5} ∨ tk s = tk {6} ∨ tk s = tk {7} :=
  forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma tk_petal_inter_U3 (k : Fin 4) :
    tk ({⟨k.val + 4, by omega⟩} : Finset (Fin 8)) ∩ tk {3} = tk (petalCode k) := by
  fin_cases k <;> decide

private lemma tk_nonempty_petal_sub_U3 (s t : Finset (Fin 8))
    (hs : tk s = tk {4} ∨ tk s = tk {5} ∨ tk s = tk {6} ∨ tk s = tk {7})
    (ht : tk t ⊆ tk {3}) (hne : (tk s ∩ tk t).Nonempty) :
    ∃ k : Fin 4, tk s ∩ tk t = tk (petalCode k) := by
  rcases hs with h | h | h | h
  · have h0 : tk {4} ∩ tk {3} = tk (petalCode 0) := by decide
    have hsub : tk s ∩ tk t ⊆ tk (petalCode 0) := by rw [← h0, ← h]; exact Finset.inter_subset_inter_left ht
    refine ⟨0, Finset.Subset.antisymm hsub ?_⟩
    rcases hne with ⟨c, hc⟩
    have hc' := hsub hc
    have hsing : tk (petalCode 0) = {{1, 2, 3, 4}} := by decide
    rw [hsing] at hc' ⊢
    rw [Finset.mem_singleton] at hc'
    subst hc'; intro x hx; rw [Finset.mem_singleton.mp hx]; exact hc
  · have h1 : tk {5} ∩ tk {3} = tk (petalCode 1) := by decide
    have hsub : tk s ∩ tk t ⊆ tk (petalCode 1) := by rw [← h1, ← h]; exact Finset.inter_subset_inter_left ht
    refine ⟨1, Finset.Subset.antisymm hsub ?_⟩
    rcases hne with ⟨c, hc⟩
    have hc' := hsub hc
    have hsing : tk (petalCode 1) = {{0, 2, 3, 5}} := by decide
    rw [hsing] at hc' ⊢
    rw [Finset.mem_singleton] at hc'
    subst hc'; intro x hx; rw [Finset.mem_singleton.mp hx]; exact hc
  · have h2 : tk {6} ∩ tk {3} = tk (petalCode 2) := by decide
    have hsub : tk s ∩ tk t ⊆ tk (petalCode 2) := by rw [← h2, ← h]; exact Finset.inter_subset_inter_left ht
    refine ⟨2, Finset.Subset.antisymm hsub ?_⟩
    rcases hne with ⟨c, hc⟩
    have hc' := hsub hc
    have hsing : tk (petalCode 2) = {{0, 1, 3, 6}} := by decide
    rw [hsing] at hc' ⊢
    rw [Finset.mem_singleton] at hc'
    subst hc'; intro x hx; rw [Finset.mem_singleton.mp hx]; exact hc
  · have h3 : tk {7} ∩ tk {3} = tk (petalCode 3) := by decide
    have hsub : tk s ∩ tk t ⊆ tk (petalCode 3) := by rw [← h3, ← h]; exact Finset.inter_subset_inter_left ht
    refine ⟨3, Finset.Subset.antisymm hsub ?_⟩
    rcases hne with ⟨c, hc⟩
    have hc' := hsub hc
    have hsing : tk (petalCode 3) = {{0, 1, 2, 3, 7}} := by decide
    rw [hsing] at hc' ⊢
    rw [Finset.mem_singleton] at hc'
    subst hc'; intro x hx; rw [Finset.mem_singleton.mp hx]; exact hc

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private lemma C3_noWheel : ∀ a b c t : Finset (Fin 8), ¬ IsWheel C3 a b c t := by
  intro a b c t hW
  have hW1 := hW 3 U1 U1_open U1_realizes
  have hW2 := hW 2 U2 U2_open U2_realizes
  rcases hW1 with ⟨⟨hAB, hAD, hBD, hcore_ne⟩, hcoreT, hseg1⟩
  rcases hW2 with ⟨_, _, hseg2⟩
  -- Translate W(i) and W(ii) to finite trunks:
  have hAB_tk : tk a ∩ tk b = tk a ∩ tk b ∩ tk c := by
    simp only [← tk_union]
    exact tk_eq_of_region_eq U1 U1_realizes (by simpa [region_inter_eq] using hAB)
  have hAD_tk : tk a ∩ tk c = tk a ∩ tk b ∩ tk c := by
    simp only [← tk_union]
    exact tk_eq_of_region_eq U1 U1_realizes (by simpa [region_inter_eq] using hAD)
  have hBD_tk : tk b ∩ tk c = tk a ∩ tk b ∩ tk c := by
    simp only [← tk_union]
    exact tk_eq_of_region_eq U1 U1_realizes (by simpa [region_inter_eq] using hBD)
  have hcore_tk_ne : (tk a ∩ tk b ∩ tk c).Nonempty := by
    simp only [← tk_union]
    exact tk_nonempty_of_region_nonempty U1 U1_realizes (by simpa [region_inter_eq] using hcore_ne)
  have hcoreT_tk : tk a ∩ tk b ∩ tk c ∩ tk t = ∅ := by
    simp only [← tk_union]
    exact tk_empty_of_region_empty U1 U1_realizes (by simpa [region_inter_eq] using hcoreT)
  -- Case split on tk t:
  rcases tk_petal_or_in_U3 t with ht_full | ht4 | ht5 | ht6 | ht7 | ht_core | ht_U3
  · -- tk t = tk ∅: impossible since core_tk_ne and core ∩ tk t = ∅
    rcases hcore_tk_ne with ⟨x, hx⟩
    have hxt : x ∈ tk t := by
      rw [ht_full]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).1, Finset.empty_subset _⟩
    have hx' : x ∈ tk a ∩ tk b ∩ tk c ∩ tk t := Finset.mem_inter.mpr ⟨hx, hxt⟩
    rw [hcoreT_tk] at hx'; exact Finset.notMem_empty x hx'
  · -- tk t = tk {4}: use U2!
    have hconvT : Convex ℝ (region U2 t) := U2_region_convex t (Or.inr (Or.inl ht4))
    have hconvAT : Convex ℝ (region U2 a ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 0 (a ∪ t) (by rw [tk_union, ht4]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inl h))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvBT : Convex ℝ (region U2 b ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 0 (b ∪ t) (by rw [tk_union, ht4]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inl h))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvDT : Convex ℝ (region U2 c ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 0 (c ∪ t) (by rw [tk_union, ht4]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inl h))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    rcases hseg2 hconvT hconvAT hconvBT hconvDT with ⟨x, hx, y, hy, z, _, hz⟩
    have hAT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨x, hx⟩)
    have hBT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨z, hz⟩)
    have hDT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨y, hy⟩)
    -- Each nonempty sub-trunk of tk {4} contains {1,2,3,4} or {4,5,6,7} -> pigeonhole!
    have hmem2 : ∀ s : Finset (Fin 8), tk s ⊆ tk {4} → (tk s).Nonempty →
        ({1, 2, 3, 4} : Finset (Fin 8)) ∈ tk s ∨ ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk s :=
      forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have h1 := hmem2 (a ∪ t) (by rw [tk_union, ht4]; exact Finset.inter_subset_right) hAT_ne
    have h2 := hmem2 (b ∪ t) (by rw [tk_union, ht4]; exact Finset.inter_subset_right) hBT_ne
    have h3 := hmem2 (c ∪ t) (by rw [tk_union, ht4]; exact Finset.inter_subset_right) hDT_ne
    rw [tk_union] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      try (have hm : ({1, 2, 3, 4} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
      try (have hm : ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
  · -- tk t = tk {5}: use U2!
    have hconvT : Convex ℝ (region U2 t) := U2_region_convex t (Or.inr (Or.inr (Or.inl ht5)))
    have hconvAT : Convex ℝ (region U2 a ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 1 (a ∪ t) (by rw [tk_union, ht5]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inl h)))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvBT : Convex ℝ (region U2 b ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 1 (b ∪ t) (by rw [tk_union, ht5]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inl h)))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvDT : Convex ℝ (region U2 c ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 1 (c ∪ t) (by rw [tk_union, ht5]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inl h)))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    rcases hseg2 hconvT hconvAT hconvBT hconvDT with ⟨x, hx, y, hy, z, _, hz⟩
    have hAT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨x, hx⟩)
    have hBT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨z, hz⟩)
    have hDT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨y, hy⟩)
    have hmem2 : ∀ s : Finset (Fin 8), tk s ⊆ tk {5} → (tk s).Nonempty →
        ({0, 2, 3, 5} : Finset (Fin 8)) ∈ tk s ∨ ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk s :=
      forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have h1 := hmem2 (a ∪ t) (by rw [tk_union, ht5]; exact Finset.inter_subset_right) hAT_ne
    have h2 := hmem2 (b ∪ t) (by rw [tk_union, ht5]; exact Finset.inter_subset_right) hBT_ne
    have h3 := hmem2 (c ∪ t) (by rw [tk_union, ht5]; exact Finset.inter_subset_right) hDT_ne
    rw [tk_union] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      try (have hm : ({0, 2, 3, 5} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
      try (have hm : ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
  · -- tk t = tk {6}: use U2!
    have hconvT : Convex ℝ (region U2 t) := U2_region_convex t (Or.inr (Or.inr (Or.inr (Or.inl ht6))))
    have hconvAT : Convex ℝ (region U2 a ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 2 (a ∪ t) (by rw [tk_union, ht6]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvBT : Convex ℝ (region U2 b ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 2 (b ∪ t) (by rw [tk_union, ht6]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvDT : Convex ℝ (region U2 c ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 2 (c ∪ t) (by rw [tk_union, ht6]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    rcases hseg2 hconvT hconvAT hconvBT hconvDT with ⟨x, hx, y, hy, z, _, hz⟩
    have hAT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨x, hx⟩)
    have hBT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨z, hz⟩)
    have hDT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨y, hy⟩)
    have hmem2 : ∀ s : Finset (Fin 8), tk s ⊆ tk {6} → (tk s).Nonempty →
        ({0, 1, 3, 6} : Finset (Fin 8)) ∈ tk s ∨ ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk s :=
      forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have h1 := hmem2 (a ∪ t) (by rw [tk_union, ht6]; exact Finset.inter_subset_right) hAT_ne
    have h2 := hmem2 (b ∪ t) (by rw [tk_union, ht6]; exact Finset.inter_subset_right) hBT_ne
    have h3 := hmem2 (c ∪ t) (by rw [tk_union, ht6]; exact Finset.inter_subset_right) hDT_ne
    rw [tk_union] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      try (have hm : ({0, 1, 3, 6} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
      try (have hm : ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
  · -- tk t = tk {7}: use U2!
    have hconvT : Convex ℝ (region U2 t) := U2_region_convex t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht7)))))
    have hconvAT : Convex ℝ (region U2 a ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 3 (a ∪ t) (by rw [tk_union, ht7]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvBT : Convex ℝ (region U2 b ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 3 (b ∪ t) (by rw [tk_union, ht7]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have hconvDT : Convex ℝ (region U2 c ∩ region U2 t) := by
      rw [region_inter_eq]
      rcases tk_sub_petal_class 3 (c ∪ t) (by rw [tk_union, ht7]; exact Finset.inter_subset_right) with h|h|h|h
      · exact U2_region_convex _ (Or.inl h)
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact U2_region_convex _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    rcases hseg2 hconvT hconvAT hconvBT hconvDT with ⟨x, hx, y, hy, z, _, hz⟩
    have hAT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨x, hx⟩)
    have hBT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨z, hz⟩)
    have hDT_ne := tk_nonempty_of_region_nonempty U2 U2_realizes (by rw [← region_inter_eq]; exact ⟨y, hy⟩)
    have hmem2 : ∀ s : Finset (Fin 8), tk s ⊆ tk {7} → (tk s).Nonempty →
        ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk s ∨ ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk s :=
      forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have h1 := hmem2 (a ∪ t) (by rw [tk_union, ht7]; exact Finset.inter_subset_right) hAT_ne
    have h2 := hmem2 (b ∪ t) (by rw [tk_union, ht7]; exact Finset.inter_subset_right) hBT_ne
    have h3 := hmem2 (c ∪ t) (by rw [tk_union, ht7]; exact Finset.inter_subset_right) hDT_ne
    rw [tk_union] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      try (have hm : ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
      try (have hm : ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
            simp only [Finset.mem_inter] at h1 h2 h3
            first
            | (have := hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hAD_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h1.2⟩)
            | (have := hBD_tk ▸ Finset.mem_inter.mpr ⟨h2.1, h3.1⟩; exact Finset.mem_inter.mpr ⟨this, h2.2⟩)
           rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm)
  · -- tk t = tk {4,5,6,7} (singleton): use U1!
    have ht_not : tk t ≠ tk ∅ ∧ tk t ≠ tk {4} ∧ tk t ≠ tk {5} ∧ tk t ≠ tk {6} ∧ tk t ≠ tk {7} := by
      rw [ht_core]; decide
    have hconvT := U1_region_convex t ht_not.2
    have hconvAT : Convex ℝ (region U1 a ∩ region U1 t) := by
      rw [region_inter_eq]; exact U1_region_convex _ (tk_nonpetal_sub t ht_not _ (by rw [tk_union]; exact Finset.inter_subset_right))
    have hconvBT : Convex ℝ (region U1 b ∩ region U1 t) := by
      rw [region_inter_eq]; exact U1_region_convex _ (tk_nonpetal_sub t ht_not _ (by rw [tk_union]; exact Finset.inter_subset_right))
    have hconvDT : Convex ℝ (region U1 c ∩ region U1 t) := by
      rw [region_inter_eq]; exact U1_region_convex _ (tk_nonpetal_sub t ht_not _ (by rw [tk_union]; exact Finset.inter_subset_right))
    rcases hseg1 hconvT hconvAT hconvBT hconvDT with ⟨x, hx, y, hy, z, _, hz⟩
    have hAT_ne := tk_nonempty_of_region_nonempty U1 U1_realizes (by rw [← region_inter_eq]; exact ⟨x, hx⟩)
    have hBT_ne := tk_nonempty_of_region_nonempty U1 U1_realizes (by rw [← region_inter_eq]; exact ⟨z, hz⟩)
    rcases hAT_ne with ⟨c1, hc1⟩; rcases hBT_ne with ⟨c2, hc2⟩
    rw [tk_union, Finset.mem_inter] at hc1 hc2
    have hsing : tk {4, 5, 6, 7} = {{4, 5, 6, 7}} := by decide
    have hc1' : c1 = {4, 5, 6, 7} := Finset.mem_singleton.mp (hsing ▸ ht_core ▸ hc1.2)
    have hc2' : c2 = {4, 5, 6, 7} := Finset.mem_singleton.mp (hsing ▸ ht_core ▸ hc2.2)
    subst hc1'; subst hc2'
    have hm : ({4, 5, 6, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t := by
      have := hAB_tk ▸ Finset.mem_inter.mpr ⟨hc1.1, hc2.1⟩
      exact Finset.mem_inter.mpr ⟨this, hc1.2⟩
    rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm
  · -- tk t ⊆ tk {3}: use U1!
    have ht_not : tk t ≠ tk ∅ ∧ tk t ≠ tk {4} ∧ tk t ≠ tk {5} ∧ tk t ≠ tk {6} ∧ tk t ≠ tk {7} := by
      have h : ∀ s : Finset (Fin 8), tk s ⊆ tk {3} →
          tk s ≠ tk ∅ ∧ tk s ≠ tk {4} ∧ tk s ≠ tk {5} ∧ tk s ≠ tk {6} ∧ tk s ≠ tk {7} :=
        forall_finset8 fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      exact h t ht_U3
    have hconvT := U1_region_convex t ht_not.2
    have hconvAT : Convex ℝ (region U1 a ∩ region U1 t) := by
      rw [region_inter_eq]; exact U1_region_convex _ (tk_nonpetal_sub t ht_not _ (by rw [tk_union]; exact Finset.inter_subset_right))
    have hconvBT : Convex ℝ (region U1 b ∩ region U1 t) := by
      rw [region_inter_eq]; exact U1_region_convex _ (tk_nonpetal_sub t ht_not _ (by rw [tk_union]; exact Finset.inter_subset_right))
    have hconvDT : Convex ℝ (region U1 c ∩ region U1 t) := by
      rw [region_inter_eq]; exact U1_region_convex _ (tk_nonpetal_sub t ht_not _ (by rw [tk_union]; exact Finset.inter_subset_right))
    rcases hseg1 hconvT hconvAT hconvBT hconvDT with ⟨x, hx, y, hy, z, hzs, hz⟩
    have hAT_ne := tk_nonempty_of_region_nonempty U1 U1_realizes (by rw [← region_inter_eq]; exact ⟨x, hx⟩)
    have hBT_ne := tk_nonempty_of_region_nonempty U1 U1_realizes (by rw [← region_inter_eq]; exact ⟨z, hz⟩)
    have hDT_ne := tk_nonempty_of_region_nonempty U1 U1_realizes (by rw [← region_inter_eq]; exact ⟨y, hy⟩)
    rw [tk_union] at hAT_ne hBT_ne hDT_ne
    -- None of tk a, tk b, tk c can equal tk ∅ (otherwise core = one of the others, contradicting nonempty ∩ tk t):
    have ha_nfull : tk a ≠ tk ∅ := by
      intro hfull
      rcases hBT_ne with ⟨w, hw⟩
      have hw_ab : w ∈ tk a ∩ tk b := by
        refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hw).1⟩
        rw [hfull]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1, Finset.empty_subset _⟩
      have hm : w ∈ tk a ∩ tk b ∩ tk c ∩ tk t := Finset.mem_inter.mpr ⟨hAB_tk ▸ hw_ab, (Finset.mem_inter.mp hw).2⟩
      rw [hcoreT_tk] at hm; exact Finset.notMem_empty w hm
    have hb_nfull : tk b ≠ tk ∅ := by
      intro hfull
      rcases hAT_ne with ⟨w, hw⟩
      have hw_ab : w ∈ tk a ∩ tk b := by
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, ?_⟩
        rw [hfull]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1, Finset.empty_subset _⟩
      have hm : w ∈ tk a ∩ tk b ∩ tk c ∩ tk t := Finset.mem_inter.mpr ⟨hAB_tk ▸ hw_ab, (Finset.mem_inter.mp hw).2⟩
      rw [hcoreT_tk] at hm; exact Finset.notMem_empty w hm
    have hc_nfull : tk c ≠ tk ∅ := by
      intro hfull
      rcases hAT_ne with ⟨w, hw⟩
      have hw_ac : w ∈ tk a ∩ tk c := by
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, ?_⟩
        rw [hfull]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1, Finset.empty_subset _⟩
      have hm : w ∈ tk a ∩ tk b ∩ tk c ∩ tk t := Finset.mem_inter.mpr ⟨hAD_tk ▸ hw_ac, (Finset.mem_inter.mp hw).2⟩
      rw [hcoreT_tk] at hm; exact Finset.notMem_empty w hm
    rcases hcore_tk_ne with ⟨c0, hc0⟩
    have hc0_a : c0 ∈ tk a := (Finset.mem_inter.mp (Finset.mem_inter.mp hc0).1).1
    have hc0_b : c0 ∈ tk b := (Finset.mem_inter.mp (Finset.mem_inter.mp hc0).1).2
    have hc0_c : c0 ∈ tk c := (Finset.mem_inter.mp hc0).2
    have hc0_nt : c0 ∉ tk t := fun ht0 => by
      have hm : c0 ∈ tk a ∩ tk b ∩ tk c ∩ tk t := Finset.mem_inter.mpr ⟨hc0, ht0⟩
      rw [hcoreT_tk] at hm; exact Finset.notMem_empty c0 hm
    by_cases hc0_U3 : c0 ∈ tk {3}
    · -- Impossible! Every non-full trunk containing c0 ∈ tk {3} \ tk t and meeting tk t ⊆ tk {3} must contain {0,1,2,3,7} ∈ tk t!
      have h01237 : ∀ s : Finset (Fin 8), tk s ≠ tk ∅ → c0 ∈ tk s → (tk s ∩ tk t).Nonempty →
          ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk s ∩ tk t := by
        intro s hs_nf hsc0 hst
        have hcheck : ∀ s1 : Finset (Fin 8), tk s1 ≠ tk ∅ →
            ∀ c1 ∈ tk s1, c1 ∈ tk {3} → ∀ c2 ∈ tk s1, c2 ∈ tk {3} → c1 ≠ c2 →
            ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk s1 :=
          forall_finset8 fun b0 b1 b2 b3 b4 b5 b6 b7 => by
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
              cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide
        rcases hst with ⟨c2, hc2⟩
        rw [Finset.mem_inter] at hc2
        have hne : c0 ≠ c2 := fun heq => hc0_nt (heq ▸ hc2.2)
        have h1 : ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk s :=
          hcheck s hs_nf c0 hsc0 hc0_U3 c2 hc2.1 (ht_U3 hc2.2) hne
        -- Also {0,1,2,3,7} ∈ tk t because tk t ⊆ tk {3} and c2 ∈ tk t cannot be one of the 3 non-01237 singletons if c0 ∈ tk s...
        -- Wait: check if c2 could be {1,2,3,4} while tk t = {{1,2,3,4}}!
        -- If tk t = {{1,2,3,4}}, then tk a ∩ tk t and tk b ∩ tk t are both nonempty subsets of a 1-element set!
        have hcases_t := tk_in_U3_contains_01237_or_singleton t ht_U3 ⟨c2, hc2.2⟩
        rcases hcases_t with h07 | ht0 | ht1 | ht2
        · exact Finset.mem_inter.mpr ⟨h1, h07⟩
        · exfalso
          rcases hAT_ne with ⟨u1, hu1⟩; rcases hBT_ne with ⟨u2, hu2⟩
          rw [Finset.mem_inter] at hu1 hu2
          have hsing : tk (petalCode 0) = {{1, 2, 3, 4}} := by decide
          have eu1 : u1 = {1, 2, 3, 4} := Finset.mem_singleton.mp (hsing ▸ ht0 ▸ hu1.2)
          have eu2 : u2 = {1, 2, 3, 4} := Finset.mem_singleton.mp (hsing ▸ ht0 ▸ hu2.2)
          subst eu1; subst eu2
          have hm : ({1, 2, 3, 4} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
            Finset.mem_inter.mpr ⟨hAB_tk ▸ Finset.mem_inter.mpr ⟨hu1.1, hu2.1⟩, hu1.2⟩
          rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm
        · exfalso
          rcases hAT_ne with ⟨u1, hu1⟩; rcases hBT_ne with ⟨u2, hu2⟩
          rw [Finset.mem_inter] at hu1 hu2
          have hsing : tk (petalCode 1) = {{0, 2, 3, 5}} := by decide
          have eu1 : u1 = {0, 2, 3, 5} := Finset.mem_singleton.mp (hsing ▸ ht1 ▸ hu1.2)
          have eu2 : u2 = {0, 2, 3, 5} := Finset.mem_singleton.mp (hsing ▸ ht1 ▸ hu2.2)
          subst eu1; subst eu2
          have hm : ({0, 2, 3, 5} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
            Finset.mem_inter.mpr ⟨hAB_tk ▸ Finset.mem_inter.mpr ⟨hu1.1, hu2.1⟩, hu1.2⟩
          rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm
        · exfalso
          rcases hAT_ne with ⟨u1, hu1⟩; rcases hBT_ne with ⟨u2, hu2⟩
          rw [Finset.mem_inter] at hu1 hu2
          have hsing : tk (petalCode 2) = {{0, 1, 3, 6}} := by decide
          have eu1 : u1 = {0, 1, 3, 6} := Finset.mem_singleton.mp (hsing ▸ ht2 ▸ hu1.2)
          have eu2 : u2 = {0, 1, 3, 6} := Finset.mem_singleton.mp (hsing ▸ ht2 ▸ hu2.2)
          subst eu1; subst eu2
          have hm : ({0, 1, 3, 6} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
            Finset.mem_inter.mpr ⟨hAB_tk ▸ Finset.mem_inter.mpr ⟨hu1.1, hu2.1⟩, hu1.2⟩
          rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm
      have h1 := h01237 a ha_nfull hc0_a hAT_ne
      have h2 := h01237 b hb_nfull hc0_b hBT_ne
      rw [Finset.mem_inter] at h1 h2
      have hm : ({0, 1, 2, 3, 7} : Finset (Fin 8)) ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
        Finset.mem_inter.mpr ⟨hAB_tk ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩, h1.2⟩
      rw [hcoreT_tk] at hm; exact Finset.notMem_empty _ hm
    · -- c0 ∉ tk {3}: then each of tk a, tk b, tk c meets both tk {3} and its complement!
      have ha_pet : tk a = tk {4} ∨ tk a = tk {5} ∨ tk a = tk {6} ∨ tk a = tk {7} :=
        tk_meets_U3_and_outside a ha_nfull ⟨c0, hc0_a, hc0_U3⟩
          (let ⟨w, hw⟩ := hAT_ne; ⟨w, (Finset.mem_inter.mp hw).1, ht_U3 (Finset.mem_inter.mp hw).2⟩)
      have hb_pet : tk b = tk {4} ∨ tk b = tk {5} ∨ tk b = tk {6} ∨ tk b = tk {7} :=
        tk_meets_U3_and_outside b hb_nfull ⟨c0, hc0_b, hc0_U3⟩
          (let ⟨w, hw⟩ := hBT_ne; ⟨w, (Finset.mem_inter.mp hw).1, ht_U3 (Finset.mem_inter.mp hw).2⟩)
      have hc_pet : tk c = tk {4} ∨ tk c = tk {5} ∨ tk c = tk {6} ∨ tk c = tk {7} :=
        tk_meets_U3_and_outside c hc_nfull ⟨c0, hc0_c, hc0_U3⟩
          (let ⟨w, hw⟩ := hDT_ne; ⟨w, (Finset.mem_inter.mp hw).1, ht_U3 (Finset.mem_inter.mp hw).2⟩)
      rcases tk_nonempty_petal_sub_U3 a t ha_pet ht_U3 hAT_ne with ⟨ia, hia⟩
      rcases tk_nonempty_petal_sub_U3 b t hb_pet ht_U3 hBT_ne with ⟨ib, hib⟩
      rcases tk_nonempty_petal_sub_U3 c t hc_pet ht_U3 hDT_ne with ⟨ic, hic⟩
      have h_ne_ab : ia ≠ ib := by
        intro heq; subst heq
        rcases hAT_ne with ⟨w, hw⟩
        have hw' : w ∈ tk b ∩ tk t := by rw [hib, ← hia]; exact hw
        have hm : w ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
          Finset.mem_inter.mpr ⟨hAB_tk ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw').1⟩, (Finset.mem_inter.mp hw).2⟩
        rw [hcoreT_tk] at hm; exact Finset.notMem_empty w hm
      have h_ne_ac : ia ≠ ic := by
        intro heq; subst heq
        rcases hAT_ne with ⟨w, hw⟩
        have hw' : w ∈ tk c ∩ tk t := by rw [hic, ← hia]; exact hw
        have hm : w ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
          Finset.mem_inter.mpr ⟨hAD_tk ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw').1⟩, (Finset.mem_inter.mp hw).2⟩
        rw [hcoreT_tk] at hm; exact Finset.notMem_empty w hm
      have h_ne_bc : ib ≠ ic := by
        intro heq; subst heq
        rcases hBT_ne with ⟨w, hw⟩
        have hw' : w ∈ tk c ∩ tk t := by rw [hic, ← hib]; exact hw
        have hm : w ∈ tk a ∩ tk b ∩ tk c ∩ tk t :=
          Finset.mem_inter.mpr ⟨hBD_tk ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw').1⟩, (Finset.mem_inter.mp hw).2⟩
        rw [hcoreT_tk] at hm; exact Finset.notMem_empty w hm
      have hx' : x ∈ petalRegion ia := by
        rw [← U1_region_petal, ← region_eq_of_tk_eq U1 U1_realizes (by rw [tk_union, hia]), ← region_inter_eq]
        exact hx
      have hz' : z ∈ petalRegion ib := by
        rw [← U1_region_petal, ← region_eq_of_tk_eq U1 U1_realizes (by rw [tk_union, hib]), ← region_inter_eq]
        exact hz
      have hy' : y ∈ petalRegion ic := by
        rw [← U1_region_petal, ← region_eq_of_tk_eq U1 U1_realizes (by rw [tk_union, hic]), ← region_inter_eq]
        exact hy
      exact petal_no_segment ia ib ic h_ne_ab h_ne_ac h_ne_bc x hx' y hy' z hzs hz'

/-! ### Section 4: `¬ IsConvexCode C3` via Triangle Lemma + Jeffs's 4-petal Open Sunflower Theorem -/

private lemma open_convex_combo_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hopen : IsOpen U) (hconv : Convex ℝ U)
    {y z : E} (hy : y ∈ closure U) (hz : z ∈ U) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • y + t • z ∈ U := by
  by_cases ht1' : t = 1
  · subst ht1'; simpa using hz
  · have htlt : t < 1 := lt_of_le_of_ne ht1 ht1'
    rcases Metric.isOpen_iff.mp hopen z hz with ⟨r, hr, hball⟩
    have hδ : 0 < (t / (1 - t)) * r := by positivity
    rcases Metric.mem_closure_iff.mp hy ((t / (1 - t)) * r) hδ with ⟨y', hy'U, hy'd⟩
    let z' : E := z + ((1 - t) / t) • (y - y')
    have hz'U : z' ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z = ((1 - t) / t) • (y - y') := by simp [z']
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [dist_eq_norm] at hy'd
      have h1 : (1 - t) / t * ‖y - y'‖ < (1 - t) / t * ((t / (1 - t)) * r) :=
        mul_lt_mul_of_pos_left hy'd (by positivity)
      have h2 : (1 - t) / t * ((t / (1 - t)) * r) = r := by
        field_simp [ne_of_gt ht0, ne_of_gt (sub_pos.mpr htlt)]
      linarith
    have hcomb : (1 - t) • y' + t • z' = (1 - t) • y + t • z := by
      simp only [z', smul_add, smul_sub, smul_smul]
      have hmul : t * ((1 - t) / t) = 1 - t := by field_simp [ne_of_gt ht0]
      rw [hmul]
      abel
    rw [← hcomb]
    exact hconv hy'U hz'U (by linarith) (by linarith) (by ring)

private lemma triangle_triple_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U0 U1 U2 : Set E}
    (ho0 : IsOpen U0) (ho1 : IsOpen U1) (ho2 : IsOpen U2)
    (hc0 : Convex ℝ U0) (hc1 : Convex ℝ U1) (hc2 : Convex ℝ U2)
    {p0 p1 p2 : E}
    (hp0 : p0 ∈ U1 ∧ p0 ∈ U2 ∧ p0 ∉ U0)
    (hp1 : p1 ∈ U0 ∧ p1 ∈ U2 ∧ p1 ∉ U1)
    (hp2 : p2 ∈ U0 ∧ p2 ∈ U1 ∧ p2 ∉ U2)
    (hcov : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • p0 + b • p1 + c • p2 ∈ U0 ∪ U1 ∪ U2) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      a • p0 + b • p1 + c • p2 ∈ U0 ∩ U1 ∩ U2 := by
  let m : ℝ → E := fun s => (1 - s) • p1 + s • p2
  have hm_cont : Continuous m := by
    have : Continuous (fun s : ℝ => (1 - s) • p1 + s • p2) := by fun_prop
    exact this
  have hm_U0 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → m s ∈ U0 := fun s hs0 hs1 =>
    hc0 hp1.1 hp2.1 (by linarith) hs0 (by ring)
  let S : ℝ → Set ℝ := fun s => {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • p0 + t • m s ∈ U0}
  let tstar : ℝ → ℝ := fun s => sInf (S s)
  have hS_bdd : ∀ s, BddBelow (S s) := fun s => ⟨0, fun t ht => ht.1⟩
  have h1_mem : ∀ s, 0 ≤ s → s ≤ 1 → (1 : ℝ) ∈ S s := fun s hs0 hs1 =>
    ⟨by norm_num, le_rfl, by simpa using hm_U0 s hs0 hs1⟩
  have htstar_ge0 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ tstar s := fun s hs0 hs1 =>
    le_csInf ⟨1, h1_mem s hs0 hs1⟩ fun t ht => ht.1
  have htstar_lt1 : ∀ s, 0 ≤ s → s ≤ 1 → tstar s < 1 := by
    intro s hs0 hs1
    have hcont : Continuous (fun t : ℝ => (1 - t) • p0 + t • m s) := by fun_prop
    have hopen : IsOpen ((fun t : ℝ => (1 - t) • p0 + t • m s) ⁻¹' U0) := ho0.preimage hcont
    have h1in : (1 : ℝ) ∈ (fun t : ℝ => (1 - t) • p0 + t • m s) ⁻¹' U0 := by simpa using hm_U0 s hs0 hs1
    rcases Metric.isOpen_iff.mp hopen 1 h1in with ⟨δ, hδ, hball⟩
    let t1 := max (0 : ℝ) (1 - δ / 2)
    have ht1_lt : t1 < 1 := max_lt (by norm_num) (by linarith)
    have ht1_mem : t1 ∈ S s := by
      refine ⟨le_max_left _ _, le_of_lt ht1_lt, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith [le_max_right (0 : ℝ) (1 - δ / 2)]; linarith]
    exact lt_of_le_of_lt (csInf_le (hS_bdd s) ht1_mem) ht1_lt
  have hgt_mem : ∀ s, 0 ≤ s → s ≤ 1 → ∀ t, tstar s < t → t ≤ 1 → (1 - t) • p0 + t • m s ∈ U0 := by
    intro s hs0 hs1 t ht ht1
    rcases exists_lt_of_csInf_lt ⟨1, h1_mem s hs0 hs1⟩ ht with ⟨t', ht'S, ht'lt⟩
    by_cases ht1' : t = 1
    · subst ht1'; simpa using hm_U0 s hs0 hs1
    · have ht'lt1 : t' < 1 := lt_of_lt_of_le ht'lt ht1
      let α : ℝ := (1 - t) / (1 - t')
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : (1 - t) • p0 + t • m s =
          α • ((1 - t') • p0 + t' • m s) + (1 - α) • m s := by
        simp only [smul_add, smul_smul]
        have h1' : α * (1 - t') = 1 - t := by simp only [α]; field_simp [ne_of_gt (sub_pos.mpr ht'lt1)]
        have h2' : α * t' + (1 - α) = t := by
          simp only [α]; field_simp [ne_of_gt (sub_pos.mpr ht'lt1)]; ring
        rw [h1', add_assoc, ← add_smul, h2']
      rw [hcomb]
      exact hc0 ht'S.2.2 (hm_U0 s hs0 hs1) hα0 (by linarith) (by ring)
  have hq_not_U0 : ∀ s, 0 ≤ s → s ≤ 1 → (1 - tstar s) • p0 + tstar s • m s ∉ U0 := by
    intro s hs0 hs1 hin
    by_cases h0 : tstar s = 0
    · rw [h0] at hin; simp at hin; exact hp0.2.2 hin
    · have hpos : 0 < tstar s := lt_of_le_of_ne (htstar_ge0 s hs0 hs1) (Ne.symm h0)
      have hcont : Continuous (fun t : ℝ => (1 - t) • p0 + t • m s) := by fun_prop
      rcases Metric.isOpen_iff.mp (ho0.preimage hcont) (tstar s) hin with ⟨δ, hδ, hball⟩
      let t1 := max (0 : ℝ) (tstar s - δ / 2)
      have ht1_lt : t1 < tstar s := max_lt hpos (by linarith)
      have ht1_mem : t1 ∈ S s := by
        refine ⟨le_max_left _ _, le_of_lt (lt_trans ht1_lt (htstar_lt1 s hs0 hs1)), hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> [linarith [le_max_right (0 : ℝ) (tstar s - δ / 2)]; linarith]
      linarith [csInf_le (hS_bdd s) ht1_mem]
  -- Continuity of tstar on [0, 1]
  have htstar_cont : ContinuousOn tstar (Set.Icc 0 1) := by
    intro s0 hs0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Upper bound: tstar s < tstar s0 + ε
    let t1 := min (1 : ℝ) (tstar s0 + ε / 2)
    have ht1_gt : tstar s0 < t1 := lt_min (htstar_lt1 s0 hs0.1 hs0.2) (by linarith)
    have ht1_in : (1 - t1) • p0 + t1 • m s0 ∈ U0 :=
      hgt_mem s0 hs0.1 hs0.2 t1 ht1_gt (min_le_left _ _)
    have hcont1 : Continuous (fun s : ℝ => (1 - t1) • p0 + t1 • m s) := by fun_prop
    rcases Metric.isOpen_iff.mp (ho0.preimage hcont1) s0 ht1_in with ⟨δ1, hδ1, hball1⟩
    -- Lower bound: tstar s0 - ε < tstar s
    have hlow : ∃ δ2 > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, dist s s0 < δ2 → tstar s0 - ε < tstar s := by
      by_cases hsmall : tstar s0 ≤ ε / 2
      · refine ⟨1, one_pos, fun s hs _ => by linarith [htstar_ge0 s hs.1 hs.2]⟩
      · push_neg at hsmall
        let t2 := tstar s0 - ε / 2
        have ht2_pos : 0 < t2 := by dsimp only [t2]; linarith
        have ht2_lt : t2 < tstar s0 := by dsimp only [t2]; linarith
        have htstar_lt : tstar s0 < 1 := htstar_lt1 s0 hs0.1 hs0.2
        have h1mt2_pos : 0 < 1 - t2 := by linarith
        let α : ℝ := (1 - tstar s0) / (1 - t2)
        have hα0 : 0 < α := div_pos (by linarith) h1mt2_pos
        have hα1 : α < 1 := (div_lt_one h1mt2_pos).mpr (by linarith)
        let w : ℝ → E := fun s => m s0 + (α * t2 / (1 - α)) • (m s0 - m s)
        have hw_cont : Continuous w := by fun_prop
        have hw0 : w s0 ∈ U0 := by simpa [w] using hm_U0 s0 hs0.1 hs0.2
        rcases Metric.isOpen_iff.mp (ho0.preimage hw_cont) s0 hw0 with ⟨δ2, hδ2, hball2⟩
        refine ⟨δ2, hδ2, fun s hs hds => ?_⟩
        by_contra hle
        push_neg at hle
        -- tstar s ≤ tstar s0 - ε < t2, so (1 - t2) p0 + t2 m s ∈ U0!
        have hzU0 : (1 - t2) • p0 + t2 • m s ∈ U0 :=
          hgt_mem s hs.1 hs.2 t2 (by dsimp only [t2]; linarith) (by dsimp only [t2]; linarith)
        have hwU0 : w s ∈ U0 := hball2 hds
        have hcomb : α • ((1 - t2) • p0 + t2 • m s) + (1 - α) • w s =
            (1 - tstar s0) • p0 + tstar s0 • m s0 := by
          simp only [w, smul_add, smul_sub, smul_smul]
          have h1' : α * (1 - t2) = 1 - tstar s0 := by simp only [α]; field_simp [ne_of_gt h1mt2_pos]
          have h2' : (1 - α) * (α * t2 / (1 - α)) = α * t2 := by field_simp [ne_of_gt (sub_pos.mpr hα1)]
          have h3' : (1 - α) + α * t2 = tstar s0 := by
            simp only [α]; field_simp [ne_of_gt h1mt2_pos]; ring
          rw [h1', h2']
          have hcancel : (α * t2) • m s + ((1 - α) • m s0 + ((α * t2) • m s0 - (α * t2) • m s)) =
              ((1 - α) + α * t2) • m s0 := by rw [add_smul]; abel
          rw [add_assoc, hcancel, h3']
        have hq0_in : (1 - tstar s0) • p0 + tstar s0 • m s0 ∈ U0 := by
          rw [← hcomb]; exact hc0 hzU0 hwU0 (le_of_lt hα0) (by linarith) (by ring)
        exact hq_not_U0 s0 hs0.1 hs0.2 hq0_in
    rcases hlow with ⟨δ2, hδ2, hlow_fn⟩
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs hds => ?_⟩
    have hds1 : dist s s0 < δ1 := lt_of_lt_of_le hds (min_le_left _ _)
    have hds2 : dist s s0 < δ2 := lt_of_lt_of_le hds (min_le_right _ _)
    have ht1_S : t1 ∈ S s := ⟨by linarith [htstar_ge0 s0 hs0.1 hs0.2], min_le_left _ _, hball1 hds1⟩
    have hup : tstar s ≤ t1 := csInf_le (hS_bdd s) ht1_S
    have hup' : tstar s < tstar s0 + ε := lt_of_le_of_lt (le_trans hup (min_le_right _ _)) (by linarith)
    have hlo' : tstar s0 - ε < tstar s := hlow_fn s hs hds2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Define continuous curve q(s) on [0, 1] inside U1 ∪ U2
  let q : ℝ → E := fun s => (1 - tstar s) • p0 + tstar s • m s
  have hq_cont : ContinuousOn q (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun s => (1 - tstar s) • p0) (Set.Icc 0 1) :=
      (continuousOn_const.sub htstar_cont).smul continuousOn_const
    have h2 : ContinuousOn (fun s => tstar s • m s) (Set.Icc 0 1) :=
      htstar_cont.smul hm_cont.continuousOn
    exact h1.add h2
  have hq_cov : ∀ s ∈ Set.Icc (0 : ℝ) 1, q s ∈ U1 ∪ U2 := by
    intro s hs
    have hge := htstar_ge0 s hs.1 hs.2
    have hlt := htstar_lt1 s hs.1 hs.2
    have hq_eq : q s = (1 - tstar s) • p0 + (tstar s * (1 - s)) • p1 + (tstar s * s) • p2 := by
      simp only [q, m, smul_add, smul_smul]; abel
    have hmem3 := hcov (1 - tstar s) (tstar s * (1 - s)) (tstar s * s)
      (by linarith) (mul_nonneg hge (by linarith [hs.2])) (mul_nonneg hge hs.1) (by ring)
    rw [← hq_eq] at hmem3
    rcases hmem3 with (hU0 | hU1) | hU2
    · exact absurd hU0 (hq_not_U0 s hs.1 hs.2)
    · exact Or.inl hU1
    · exact Or.inr hU2
  have hq0_U2 : q 0 ∈ U2 := by
    have hge := htstar_ge0 0 le_rfl zero_le_one
    have hlt := htstar_lt1 0 le_rfl zero_le_one
    have hm0 : m 0 = p1 := by simp [m]
    simpa [q, hm0] using hc2 hp0.2.1 hp1.2.1 (by linarith) hge (by ring)
  have hq1_U1 : q 1 ∈ U1 := by
    have hge := htstar_ge0 1 zero_le_one le_rfl
    have hlt := htstar_lt1 1 zero_le_one le_rfl
    have hm1 : m 1 = p2 := by simp [m]
    simpa [q, hm1] using hc1 hp0.1 hp2.2.1 (by linarith) hge (by ring)
  -- Apply connectedness of q '' [0, 1]!
  have hconn : IsConnected (q '' Set.Icc 0 1) := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image q hq_cont
  have hsub : q '' Set.Icc 0 1 ⊆ U1 ∪ U2 := by rintro _ ⟨s, hs, rfl⟩; exact hq_cov s hs
  have hne1 : (q '' Set.Icc 0 1 ∩ U1).Nonempty := ⟨q 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hq1_U1⟩
  have hne2 : (q '' Set.Icc 0 1 ∩ U2).Nonempty := ⟨q 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hq0_U2⟩
  rcases hconn.isPreconnected U1 U2 ho1 ho2 hsub hne1 hne2 with ⟨_, ⟨s0, hs0, rfl⟩, hU1, hU2⟩
  -- Nudge t slightly above tstar s0 into U0 while remaining in U1 ∩ U2!
  have hcont_t : Continuous (fun t : ℝ => (1 - t) • p0 + t • m s0) := by fun_prop
  have hopen12 : IsOpen ((fun t : ℝ => (1 - t) • p0 + t • m s0) ⁻¹' (U1 ∩ U2)) :=
    (ho1.inter ho2).preimage hcont_t
  rcases Metric.isOpen_iff.mp hopen12 (tstar s0) ⟨hU1, hU2⟩ with ⟨δ, hδ, hball⟩
  let t3 := min (1 : ℝ) (tstar s0 + δ / 2)
  have ht3_gt : tstar s0 < t3 := lt_min (htstar_lt1 s0 hs0.1 hs0.2) (by linarith)
  have ht3_le1 : t3 ≤ 1 := min_le_left _ _
  have ht3_ge0 : 0 ≤ t3 := le_of_lt (lt_of_le_of_lt (htstar_ge0 s0 hs0.1 hs0.2) ht3_gt)
  have ht3_U0 : (1 - t3) • p0 + t3 • m s0 ∈ U0 := hgt_mem s0 hs0.1 hs0.2 t3 ht3_gt ht3_le1
  have ht3_U12 : (1 - t3) • p0 + t3 • m s0 ∈ U1 ∩ U2 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> [linarith; linarith [min_le_right (1 : ℝ) (tstar s0 + δ / 2)]]
  refine ⟨1 - t3, t3 * (1 - s0), t3 * s0, by linarith, mul_nonneg ht3_ge0 (by linarith [hs0.2]),
    mul_nonneg ht3_ge0 hs0.1, by ring, ?_⟩
  have heq : (1 - t3) • p0 + (t3 * (1 - s0)) • p1 + (t3 * s0) • p2 = (1 - t3) • p0 + t3 • m s0 := by
    simp only [m, smul_add, smul_smul]; abel
  rw [heq]
  exact ⟨⟨ht3_U0, ht3_U12.1⟩, ht3_U12.2⟩

-- Jeffs's Open Sunflower Theorem for d = 1, 2, 3 using the z0 = -t • v maximization trick!
private lemma sunflower_R1
    (V : Fin 2 → Set R1) (core : Set R1)
    (hinter : V 0 ∩ V 1 = core)
    (v : R1) (hv : v ≠ 0) (c : ℝ)
    (hcore_lt : ∀ x ∈ core, ⟪v, x⟫ < c)
    (p : Fin 2 → R1) (hpV : ∀ i, p i ∈ V i) (hpH : ∀ i, ⟪v, p i⟫ = c) : False := by
  have hv0 : v 0 ≠ 0 := by
    intro h; apply hv; ext i; fin_cases i; exact h
  have hp01 : p 0 = p 1 := by
    ext i; fin_cases i
    have h0 := hpH 0; have h1 := hpH 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one] at h0 h1
    have : v 0 * p 0 0 = v 0 * p 1 0 := by linarith
    exact mul_left_cancel₀ hv0 this
  have hmem : p 0 ∈ core := by rw [← hinter]; exact ⟨hpV 0, hp01 ▸ hpV 1⟩
  linarith [hcore_lt (p 0) hmem, hpH 0]

-- Common step: given open convex sunflower V : Fin (k+1) → Set E in EuclideanSpace ℝ (Fin d),
-- restrict to a bounded open ball B(0, R) and find a supporting hyperplane H0 = {⟪v', x - p⟫ = 0}
-- with ⟪v', x - p⟫ ≤ -(1/2) ‖x - p‖^2 for all x ∈ closure core', p ∈ closure core', and q̂_i ∈ V_i ∩ H0!
private lemma sunflower_supporting_hyperplane {d m : ℕ}
    (V : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (core : Set (EuclideanSpace ℝ (Fin d)))
    (hopen : ∀ i, IsOpen (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (hcore_sub : ∀ i, core ⊆ V i) (hcore_open : IsOpen core) (hcore_conv : Convex ℝ core)
    (h0_core : (0 : EuclideanSpace ℝ (Fin d)) ∈ core)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) (c : ℝ)
    (hcore_lt : ∀ x ∈ core, ⟪v, x⟫ < c)
    (p_in : Fin m → EuclideanSpace ℝ (Fin d)) (hpV : ∀ i, p_in i ∈ V i) (hpH : ∀ i, ⟪v, p_in i⟫ = c) :
    ∃ (R : ℝ) (v' p0 : EuclideanSpace ℝ (Fin d)) (qhat : Fin m → EuclideanSpace ℝ (Fin d)),
      0 < R ∧ v' ≠ 0 ∧ p0 ∈ closure (core ∩ Metric.ball 0 R) ∧
      (∀ x ∈ closure (core ∩ Metric.ball 0 R), ⟪v', x - p0⟫ ≤ -(1/2) * ‖x - p0‖ ^ 2) ∧
      ⟪v', (0 : EuclideanSpace ℝ (Fin d)) - p0⟫ < 0 ∧
      (∀ i, qhat i ∈ V i ∩ Metric.ball 0 R ∧ ⟪v', qhat i - p0⟫ = 0) := by
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  -- Nudge each p_in i slightly in direction +v so ⟪v, p'_i⟫ > c while still in V i:
  have hnudge : ∀ i : Fin m, ∃ p' ∈ V i, c < ⟪v, p'⟫ := by
    intro i
    rcases Metric.isOpen_iff.mp (hopen i) (p_in i) (hpV i) with ⟨r, hr, hball⟩
    let δ := r / (2 * ‖v‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    refine ⟨p_in i + δ • v, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
      have : δ * ‖v‖ = r / 2 := by simp only [δ]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
      linarith
    · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hpH i]
      nlinarith
  choose p' hp'V hp'gt using hnudge
  -- Choose R0 = 1 + ∑ i, (‖p' i‖ + 1) so all p' i ∈ B(0, R0) and 0 ∈ B(0, R0):
  let R0 : ℝ := 1 + ∑ i : Fin m, (‖p' i‖ + 1)
  have hR0_ge1 : 1 ≤ R0 := by
    have hnn : 0 ≤ ∑ i : Fin m, (‖p' i‖ + 1) :=
      Finset.sum_nonneg fun i _ => by positivity
    dsimp only [R0]; linarith
  have hp'_ball : ∀ i : Fin m, p' i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0 := by
    intro i
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖p' i‖ + 1 ≤ ∑ j : Fin m, (‖p' j‖ + 1) :=
      Finset.single_le_sum (f := fun j : Fin m => ‖p' j‖ + 1) (fun j _ => by positivity) (Finset.mem_univ i)
    dsimp only [R0]; linarith
  have hR0_pos : 0 < R0 := by linarith
  -- Let δ_min = min_i (⟪v, p' i⟫ - c) > 0? Even simpler: handle m = 0 vs m > 0, or just find t large enough for all i!
  let K : Set (EuclideanSpace ℝ (Fin d)) := closure (core ∩ Metric.ball 0 R0)
  have hK_bdd : Bornology.IsBounded K :=
    (Metric.isBounded_ball.subset Set.inter_subset_right).closure
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hK_bdd
  have h0_K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K :=
    subset_closure ⟨h0_core, Metric.mem_ball_self hR0_pos⟩
  have hK_ball : ∀ x ∈ K, ‖x‖ ≤ R0 := by
    intro x hx
    have hsub : K ⊆ Metric.closedBall 0 R0 :=
      closure_minimal (Set.inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
  have hK_le_c : ∀ x ∈ K, ⟪v, x⟫ ≤ c := by
    intro x hx
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) | ⟪v, y⟫ ≤ c} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    exact closure_minimal (fun y hy => le_of_lt (hcore_lt y hy.1)) hclosed hx
  -- Choose t > 0 large enough that for all i, ⟪p0 + t•v, p' i - p0⟫ > 0 for ANY p0 ∈ K!
  -- Note ⟪p0 + t•v, p' i - p0⟫ = t * ⟪v, p' i - p0⟫ + ⟪p0, p' i - p0⟫ ≥ t*(⟪v, p' i⟫ - c) - 2*R0^2
  have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin m, 2 * R0 ^ 2 < t * (⟪v, p' i⟫ - c) := by
    -- Pick t = max 1 (∑ i, (2 * R0^2 + 1) / (⟪v, p' i⟫ - c) + 1)
    let t : ℝ := 1 + ∑ i : Fin m, (2 * R0 ^ 2 + 1) / (⟪v, p' i⟫ - c)
    have ht_pos : 0 < t := by
      have hnn : 0 ≤ ∑ i : Fin m, (2 * R0 ^ 2 + 1) / (⟪v, p' i⟫ - c) :=
        Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (le_of_lt (sub_pos.mpr (hp'gt i)))
      linarith
    refine ⟨t, ht_pos, fun i => ?_⟩
    have hterm : (2 * R0 ^ 2 + 1) / (⟪v, p' i⟫ - c) ≤ ∑ j : Fin m, (2 * R0 ^ 2 + 1) / (⟪v, p' j⟫ - c) :=
      Finset.single_le_sum (fun j _ => div_nonneg (by positivity) (le_of_lt (sub_pos.mpr (hp'gt j)))) (Finset.mem_univ i)
    have hgap : 0 < ⟪v, p' i⟫ - c := sub_pos.mpr (hp'gt i)
    have h1 : (2 * R0 ^ 2 + 1) / (⟪v, p' i⟫ - c) < t := by linarith
    have h2 : (2 * R0 ^ 2 + 1) < t * (⟪v, p' i⟫ - c) := by
      have := mul_lt_mul_of_pos_right h1 hgap
      rwa [div_mul_cancel₀ _ (ne_of_gt hgap)] at this
    linarith
  rcases hex_t with ⟨t0, ht0_pos, ht0_big⟩
  let t : ℝ := max t0 ((R0 + 1) / ‖v‖)
  have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos (le_max_left _ _)
  let z0 : EuclideanSpace ℝ (Fin d) := (-t) • v
  -- Maximize ‖x - z0‖^2 over compact nonempty K!
  have hcont_f : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x - z0‖ ^ 2) K :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  rcases hK_cpt.exists_isMaxOn ⟨0, h0_K⟩ hcont_f with ⟨p0, hp0K, hp0max⟩
  let v' : EuclideanSpace ℝ (Fin d) := p0 - z0
  have hv'_ne : v' ≠ 0 := by
    intro heq
    have hp0z : p0 = z0 := sub_eq_zero.mp heq
    have hnorm_z : ‖z0‖ = t * ‖v‖ := by
      simp only [z0, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have h1 : R0 + 1 ≤ t * ‖v‖ := by
      have hle : (R0 + 1) / ‖v‖ ≤ t := le_max_right _ _
      have := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
      rwa [div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hv))] at this
    have h2 : ‖p0‖ ≤ R0 := hK_ball p0 hp0K
    rw [hp0z, hnorm_z] at h2
    linarith
  have hquad : ∀ x ∈ K, ⟪v', x - p0⟫ ≤ -(1 / 2) * ‖x - p0‖ ^ 2 := by
    intro x hx
    have hle : ‖x - z0‖ ^ 2 ≤ ‖p0 - z0‖ ^ 2 := hp0max hx
    have hsplit : x - z0 = (x - p0) + v' := by simp [v']
    rw [hsplit, norm_add_sq_real, real_inner_comm v' (x - p0)] at hle
    linarith
  have h0_lt : ⟪v', (0 : EuclideanSpace ℝ (Fin d)) - p0⟫ < 0 := by
    by_cases hp00 : p0 = 0
    · -- Wait: can p0 = 0? Since 0 ∈ core ∩ B(0, R0) (OPEN!), ∃ ε > 0 with ε • v ∈ core ∩ B(0, R0),
      -- whose norm to z0 = -t • v is strictly bigger than ‖0 - z0‖!
      exfalso
      have hopen0 : IsOpen (core ∩ Metric.ball 0 R0) := hcore_open.inter Metric.isOpen_ball
      rcases Metric.isOpen_iff.mp hopen0 0 ⟨h0_core, Metric.mem_ball_self hR0_pos⟩ with ⟨r, hr, hball⟩
      let δ := r / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hr (by positivity)
      have hmem : δ • v ∈ K := subset_closure (hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
        have : δ * ‖v‖ = r / 2 := by simp only [δ]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
        linarith))
      have hle := hquad (δ • v) hmem
      rw [hp00, sub_zero] at hle
      have hv'0 : v' = t • v := by simp [v', z0, hp00]
      rw [hv'0, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      simp only [conj_trivial] at hle
      have hpos : 0 < t * (δ * ‖v‖ ^ 2) := by positivity
      have hsq : 0 ≤ ‖δ • v‖ ^ 2 := sq_nonneg _
      linarith
    · have hpos : 0 < ‖(0 : EuclideanSpace ℝ (Fin d)) - p0‖ ^ 2 := by
        rw [zero_sub, norm_neg]; exact sq_pos_of_pos (norm_pos_iff.mpr hp00)
      linarith [hquad 0 h0_K]
  -- Now for each i, ⟪v', p' i - p0⟫ > 0, so the segment [0, p' i] ⊆ V i ∩ B(0, R0) crosses {⟪v', x - p0⟫ = 0}!
  have hcross : ∀ i : Fin m, ∃ q ∈ V i ∩ Metric.ball 0 R0, ⟪v', q - p0⟫ = 0 := by
    intro i
    have hgt : 0 < ⟪v', p' i - p0⟫ := by
      have hv'eq : v' = p0 + t • v := by simp [v', z0]
      rw [hv'eq, inner_add_left, inner_smul_left]
      have hsub_v : ⟪v, p' i - p0⟫ = ⟪v, p' i⟫ - ⟪v, p0⟫ := inner_sub_right _ _ _
      rw [hsub_v]
      have h1 : ⟪v, p' i⟫ - c ≤ ⟪v, p' i⟫ - ⟪v, p0⟫ := by linarith [hK_le_c p0 hp0K]
      have h2 : 2 * R0 ^ 2 < t * (⟪v, p' i⟫ - ⟪v, p0⟫) := by
        have ht_ge : t0 ≤ t := le_max_left _ _
        have hgap : 0 < ⟪v, p' i⟫ - c := sub_pos.mpr (hp'gt i)
        nlinarith [ht0_big i]
      have h3 : -(2 * R0 ^ 2) ≤ ⟪p0, p' i - p0⟫ := by
        have hcs := abs_real_inner_le_norm p0 (p' i - p0)
        have hnp0 : ‖p0‖ ≤ R0 := hK_ball p0 hp0K
        have hnp' : ‖p' i‖ ≤ R0 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hp'_ball i)
        have hndiff : ‖p' i - p0‖ ≤ 2 * R0 := le_trans (norm_sub_le _ _) (by linarith)
        have hmul : ‖p0‖ * ‖p' i - p0‖ ≤ R0 * (2 * R0) :=
          mul_le_mul hnp0 hndiff (norm_nonneg _) (le_of_lt hR0_pos)
        linarith [neg_abs_le ⟪p0, p' i - p0⟫]
      simp only [conj_trivial]
      linarith
    let a0 := ⟪v', (0 : EuclideanSpace ℝ (Fin d)) - p0⟫
    let a1 := ⟪v', p' i - p0⟫
    let s := -a0 / (a1 - a0)
    have hden : 0 < a1 - a0 := by linarith
    have hs0 : 0 < s := div_pos (by linarith) hden
    have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨(1 - s) • 0 + s • p' i, ?_, ?_⟩
    · exact ((hconv i).inter (convex_ball 0 R0))
        ⟨hcore_sub i h0_core, Metric.mem_ball_self hR0_pos⟩ ⟨hp'V i, hp'_ball i⟩
        (by linarith) (le_of_lt hs0) (by ring)
    · have hsub : (1 - s) • (0 : EuclideanSpace ℝ (Fin d)) + s • p' i - p0 =
          (1 - s) • (0 - p0) + s • (p' i - p0) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      change (1 - s) * a0 + s * a1 = 0
      simp only [s]; field_simp [ne_of_gt hden]; ring
  choose qhat hqhat using hcross
  exact ⟨R0, v', p0, qhat, hR0_pos, hv'_ne, hp0K, hquad, h0_lt, hqhat⟩

private lemma sunflower_R2
    (V : Fin 3 → Set R2) (core : Set R2)
    (hopen : ∀ i, IsOpen (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (hinter : ∀ i j : Fin 3, i ≠ j → V i ∩ V j = core)
    (h0_core : (0 : R2) ∈ core)
    (v : R2) (hv : v ≠ 0) (c : ℝ)
    (hcore_lt : ∀ x ∈ core, ⟪v, x⟫ < c)
    (p_in : Fin 3 → R2) (hpV : ∀ i, p_in i ∈ V i) (hpH : ∀ i, ⟪v, p_in i⟫ = c) : False := by
  have hcore_sub : ∀ i : Fin 3, core ⊆ V i := fun i => by
    have h01 : V 0 ∩ V 1 = core := hinter 0 1 (by decide)
    have h02 : V 0 ∩ V 2 = core := hinter 0 2 (by decide)
    fin_cases i
    · rw [← h01]; exact Set.inter_subset_left
    · rw [← h01]; exact Set.inter_subset_right
    · rw [← h02]; exact Set.inter_subset_right
  have hcore_open : IsOpen core := by rw [← hinter 0 1 (by decide)]; exact (hopen 0).inter (hopen 1)
  have hcore_conv : Convex ℝ core := by rw [← hinter 0 1 (by decide)]; exact (hconv 0).inter (hconv 1)
  rcases sunflower_supporting_hyperplane V core hopen hconv hcore_sub hcore_open hcore_conv
    h0_core v hv c hcore_lt p_in hpV hpH with
    ⟨R, v', p0, qhat, hR, hv'_ne, hp0K, hquad, h0_lt, hqhat⟩
  -- Pick nonzero w0 ⊥ v' in ℝ²: w0 = (-v' 1, v' 0)
  let w0 : R2 := pt2 (-v' 1) (v' 0)
  have hw0_ne : w0 ≠ 0 := by
    intro h; apply hv'_ne; ext i
    have h0 : w0 0 = 0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 : w0 1 = 0 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [w0, pt2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    fin_cases i <;> simp [h1] <;> linarith
  have hw0_orth : ⟪v', w0⟫ = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      w0, pt2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  -- By pigeonhole among 3 points qhat 0, qhat 1, qhat 2, two have same sign of ⟪w0, qhat i - p0⟫!
  have hpig : ∃ (w : R2) (i1 i2 : Fin 3), i1 ≠ i2 ∧ w ≠ 0 ∧ ⟪v', w⟫ = 0 ∧
      0 ≤ ⟪w, qhat i1 - p0⟫ ∧ 0 ≤ ⟪w, qhat i2 - p0⟫ := by
    by_cases s0 : 0 ≤ ⟪w0, qhat 0 - p0⟫
    · by_cases s1 : 0 ≤ ⟪w0, qhat 1 - p0⟫
      · exact ⟨w0, 0, 1, by decide, hw0_ne, hw0_orth, s0, s1⟩
      · by_cases s2 : 0 ≤ ⟪w0, qhat 2 - p0⟫
        · exact ⟨w0, 0, 2, by decide, hw0_ne, hw0_orth, s0, s2⟩
        · exact ⟨-w0, 1, 2, by decide, neg_ne_zero.mpr hw0_ne, by rw [inner_neg_right, hw0_orth, neg_zero],
            by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩
    · by_cases s1 : 0 ≤ ⟪w0, qhat 1 - p0⟫
      · by_cases s2 : 0 ≤ ⟪w0, qhat 2 - p0⟫
        · exact ⟨w0, 1, 2, by decide, hw0_ne, hw0_orth, s1, s2⟩
        · exact ⟨-w0, 0, 2, by decide, neg_ne_zero.mpr hw0_ne, by rw [inner_neg_right, hw0_orth, neg_zero],
            by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩
      · exact ⟨-w0, 0, 1, by decide, neg_ne_zero.mpr hw0_ne, by rw [inner_neg_right, hw0_orth, neg_zero],
          by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩
  rcases hpig with ⟨w, i1, i2, hne12, hw_ne, hw_orth, hge1, hge2⟩
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hv'_pos : 0 < ‖v'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv'_ne)
  -- Nudge qhat i1, qhat i2 in direction +w so ⟪w, phat - p0⟫ > 0 while staying in V i ∩ B(0, R) ∩ H0:
  have hnudge_w : ∀ i : Fin 3, 0 ≤ ⟪w, qhat i - p0⟫ →
      ∃ ph ∈ V i ∩ Metric.ball 0 R, ⟪v', ph - p0⟫ = 0 ∧ 0 < ⟪w, ph - p0⟫ := by
    intro i hge
    have hopen_i : IsOpen (V i ∩ Metric.ball 0 R) := (hopen i).inter Metric.isOpen_ball
    rcases Metric.isOpen_iff.mp hopen_i (qhat i) (hqhat i).1 with ⟨r, hr, hball⟩
    let δ := r / (2 * ‖w‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    refine ⟨qhat i + δ • w, hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
      have : δ * ‖w‖ = r / 2 := by simp only [δ]; field_simp [ne_of_gt (norm_pos_iff.mpr hw_ne)]
      linarith
    · rw [add_sub_right_comm, inner_add_right, (hqhat i).2, inner_smul_right, hw_orth]; ring
    · rw [add_sub_right_comm, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith
  rcases hnudge_w i1 hge1 with ⟨ph1, hph1V, hph1H, hph1w⟩
  rcases hnudge_w i2 hge2 with ⟨ph2, hph2V, hph2H, hph2w⟩
  let α : ℝ := min ⟪w, ph1 - p0⟫ ⟪w, ph2 - p0⟫ / 2
  have hα_pos : 0 < α := half_pos (lt_min hph1w hph2w)
  -- Take r1, r2 on open segments (p0, ph1], (p0, ph2] with ⟪w, r - p0⟫ = α!
  have hri : ∀ (i : Fin 3) (ph : R2), ph ∈ V i ∩ Metric.ball 0 R → ⟪v', ph - p0⟫ = 0 →
      α < ⟪w, ph - p0⟫ → ∃ r ∈ V i ∩ Metric.ball 0 R, ⟪v', r - p0⟫ = 0 ∧ ⟪w, r - p0⟫ = α := by
    intro i ph hphV hphH hphw
    let s := α / ⟪w, ph - p0⟫
    have hs0 : 0 < s := div_pos hα_pos (lt_trans hα_pos hphw)
    have hs1 : s ≤ 1 := le_of_lt ((div_lt_one (lt_trans hα_pos hphw)).mpr hphw)
    have hp0_cl : p0 ∈ closure (V i ∩ Metric.ball 0 R) :=
      closure_mono (Set.inter_subset_inter_left _ (hcore_sub i)) hp0K
    refine ⟨(1 - s) • p0 + s • ph,
      open_convex_combo_closure ((hopen i).inter Metric.isOpen_ball)
        ((hconv i).inter (convex_ball 0 R)) hp0_cl hphV hs0 hs1, ?_, ?_⟩
    · have hsub : (1 - s) • p0 + s • ph - p0 = s • (ph - p0) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, inner_smul_right, hphH, mul_zero]
    · have hsub : (1 - s) • p0 + s • ph - p0 = s • (ph - p0) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, inner_smul_right]
      simp only [s]; exact div_mul_cancel₀ _ (ne_of_gt (lt_trans hα_pos hphw))
  rcases hri i1 ph1 hph1V hph1H (by dsimp only [α]; linarith [min_le_left ⟪w, ph1 - p0⟫ ⟪w, ph2 - p0⟫]) with ⟨r1, hr1V, hr1H, hr1w⟩
  rcases hri i2 ph2 hph2V hph2H (by dsimp only [α]; linarith [min_le_right ⟪w, ph1 - p0⟫ ⟪w, ph2 - p0⟫]) with ⟨r2, hr2V, hr2H, hr2w⟩
  -- Wait: in ℝ², H0 = {⟪v', x - p0⟫ = 0} is a 1D LINE, so r1 = r2 ALREADY!
  -- Look! ⟪v', r1 - r2⟫ = 0 AND ⟪w, r1 - r2⟫ = α - α = 0, and {v', w} is an orthogonal basis of ℝ²!
  have hr12 : r1 = r2 := by
    have hv'd : ⟪v', r1 - r2⟫ = 0 := by
      have : r1 - r2 = (r1 - p0) - (r2 - p0) := by abel
      rw [this, inner_sub_right, hr1H, hr2H, sub_self]
    have hwd : ⟪w, r1 - r2⟫ = 0 := by
      have : r1 - r2 = (r1 - p0) - (r2 - p0) := by abel
      rw [this, inner_sub_right, hr1w, hr2w, sub_self]
    -- Since v' ⊥ w and both nonzero in ℝ², det([[v' 0, v' 1], [w 0, w 1]]) ≠ 0!
    -- Even simpler: compute ‖v'‖² ‖r1 - r2‖² using dot product!
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hv'd hwd hw_orth
    have hdet : v' 0 * w 1 - v' 1 * w 0 ≠ 0 := by
      intro hd
      have hsq : (v' 0 ^ 2 + v' 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) =
          (v' 0 * w 0 + v' 1 * w 1) ^ 2 + (v' 0 * w 1 - v' 1 * w 0) ^ 2 := by ring
      have hv'n : 0 < v' 0 ^ 2 + v' 1 ^ 2 := by
        have := hv'_pos; rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs] at this
      have hwn : 0 < w 0 ^ 2 + w 1 ^ 2 := by
        have := hw_pos; rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs] at this
      have h0 : (v' 0 ^ 2 + v' 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
        nlinarith [hsq, hw_orth, hd]
      linarith [mul_pos hv'n hwn]
    ext k; fin_cases k
    · have h0 : (v' 0 * w 1 - v' 1 * w 0) * (r1 0 - r2 0) =
          w 1 * ((r1 - r2) 0 * v' 0 + (r1 - r2) 1 * v' 1) -
          v' 1 * ((r1 - r2) 0 * w 0 + (r1 - r2) 1 * w 1) := by simp; ring
      rw [hv'd, hwd] at h0; simp only [mul_zero, sub_self] at h0
      have := (mul_eq_zero.mp h0).resolve_left hdet
      exact sub_eq_zero.mp this
    · have h1 : (v' 0 * w 1 - v' 1 * w 0) * (r1 1 - r2 1) =
          v' 0 * ((r1 - r2) 0 * w 0 + (r1 - r2) 1 * w 1) -
          w 0 * ((r1 - r2) 0 * v' 0 + (r1 - r2) 1 * v' 1) := by simp; ring
      rw [hv'd, hwd] at h1; simp only [mul_zero, sub_self] at h1
      have := (mul_eq_zero.mp h1).resolve_left hdet
      exact sub_eq_zero.mp this
  -- SO r1 ∈ (V i1 ∩ V i2) ∩ B(0, R) = core ∩ B(0, R) ⊆ K, contradicting ⟪v', r1 - p0⟫ = 0 & r1 ≠ p0!
  have hr1_K : r1 ∈ closure (core ∩ Metric.ball 0 R) := by
    apply subset_closure
    have hmem : r1 ∈ V i1 ∩ V i2 := ⟨hr1V.1, hr12 ▸ hr2V.1⟩
    rw [hinter i1 i2 hne12] at hmem
    exact ⟨hmem, hr1V.2⟩
  have hle := hquad r1 hr1_K
  rw [hr1H] at hle
  have hne_p0 : r1 - p0 ≠ 0 := by intro h; rw [h, inner_zero_right] at hr1w; linarith
  have hsq : 0 < ‖r1 - p0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_p0)
  linarith

private def cross3 (a b : R3) : R3 :=
  pt3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma inner_cross3_left (a b : R3) : ⟪a, cross3 a b⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross3, pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma inner_cross3_right (a b : R3) : ⟪b, cross3 a b⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross3, pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma norm_sq_cross3 (a b : R3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    cross3, pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

set_option maxHeartbeats 1600000 in
private lemma sunflower_R3
    (V : Fin 4 → Set R3) (core : Set R3)
    (hopen : ∀ i, IsOpen (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (hinter : ∀ i j : Fin 4, i ≠ j → V i ∩ V j = core)
    (h0_core : (0 : R3) ∈ core)
    (v : R3) (hv : v ≠ 0) (c : ℝ)
    (hcore_lt : ∀ x ∈ core, ⟪v, x⟫ < c)
    (p_in : Fin 4 → R3) (hpV : ∀ i, p_in i ∈ V i) (hpH : ∀ i, ⟪v, p_in i⟫ = c) : False := by
  have hcore_sub : ∀ i : Fin 4, core ⊆ V i := fun i => by
    have h01 : V 0 ∩ V 1 = core := hinter 0 1 (by decide)
    have h02 : V 0 ∩ V 2 = core := hinter 0 2 (by decide)
    have h03 : V 0 ∩ V 3 = core := hinter 0 3 (by decide)
    fin_cases i
    · rw [← h01]; exact Set.inter_subset_left
    · rw [← h01]; exact Set.inter_subset_right
    · rw [← h02]; exact Set.inter_subset_right
    · rw [← h03]; exact Set.inter_subset_right
  have hcore_open : IsOpen core := by rw [← hinter 0 1 (by decide)]; exact (hopen 0).inter (hopen 1)
  have hcore_conv : Convex ℝ core := by rw [← hinter 0 1 (by decide)]; exact (hconv 0).inter (hconv 1)
  rcases sunflower_supporting_hyperplane V core hopen hconv hcore_sub hcore_open hcore_conv
    h0_core v hv c hcore_lt p_in hpV hpH with
    ⟨R, v', p0, qhat, hR, hv'_ne, hp0K, hquad, h0_lt, hqhat⟩
  have hv'_pos : 0 < ‖v'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv'_ne)
  -- Pick nonzero w0 ⊥ v' with ⟪w0, qhat 0 - p0⟫ = 0:
  have hw0_ex : ∃ w0 : R3, w0 ≠ 0 ∧ ⟪v', w0⟫ = 0 ∧ ⟪w0, qhat 0 - p0⟫ = 0 := by
    by_cases hq0 : qhat 0 - p0 = 0
    · by_cases h01 : v' 0 ≠ 0 ∨ v' 1 ≠ 0
      · refine ⟨pt3 (-v' 1) (v' 0) 0, ?_, ?_, ?_⟩
        · intro h
          have e0 : (pt3 (-v' 1) (v' 0) 0) 0 = 0 := congr_fun (congr_arg WithLp.ofLp h) 0
          have e1 : (pt3 (-v' 1) (v' 0) 0) 1 = 0 := congr_fun (congr_arg WithLp.ofLp h) 1
          simp only [pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e0 e1
          rcases h01 with h0 | h1
          · exact h0 e1
          · exact h1 (by linarith)
        · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
            pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; ring
        · rw [hq0, inner_zero_right]
      · push_neg at h01
        refine ⟨pt3 1 0 0, ?_, ?_, ?_⟩
        · intro h
          have e0 : (pt3 1 0 0) 0 = 0 := congr_fun (congr_arg WithLp.ofLp h) 0
          simp [pt3] at e0
        · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
            pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, h01.1]; ring
        · rw [hq0, inner_zero_right]
    · refine ⟨cross3 v' (qhat 0 - p0), ?_, inner_cross3_left _ _, ?_⟩
      · intro h
        have hsq := norm_sq_cross3 v' (qhat 0 - p0)
        rw [h, norm_zero, zero_pow two_ne_zero, (hqhat 0).2, zero_pow two_ne_zero, sub_zero] at hsq
        have hpos : 0 < ‖v'‖ ^ 2 * ‖qhat 0 - p0‖ ^ 2 := mul_pos hv'_pos (sq_pos_of_pos (norm_pos_iff.mpr hq0))
        linarith
      · rw [real_inner_comm]; exact inner_cross3_right _ _
  rcases hw0_ex with ⟨w0, hw0_ne, hw0_orth, hw0_q0⟩
  -- Pigeonhole on {qhat 1, qhat 2, qhat 3}: at least two have same sign of ⟪w0, qhat i - p0⟫!
  have hpig : ∃ (w : R3) (j1 j2 : Fin 4), j1 ≠ 0 ∧ j2 ≠ 0 ∧ j1 ≠ j2 ∧
      w ≠ 0 ∧ ⟪v', w⟫ = 0 ∧ 0 ≤ ⟪w, qhat 0 - p0⟫ ∧ 0 ≤ ⟪w, qhat j1 - p0⟫ ∧ 0 ≤ ⟪w, qhat j2 - p0⟫ := by
    by_cases s1 : 0 ≤ ⟪w0, qhat 1 - p0⟫
    · by_cases s2 : 0 ≤ ⟪w0, qhat 2 - p0⟫
      · exact ⟨w0, 1, 2, by decide, by decide, by decide, hw0_ne, hw0_orth, le_of_eq hw0_q0.symm, s1, s2⟩
      · by_cases s3 : 0 ≤ ⟪w0, qhat 3 - p0⟫
        · exact ⟨w0, 1, 3, by decide, by decide, by decide, hw0_ne, hw0_orth, le_of_eq hw0_q0.symm, s1, s3⟩
        · exact ⟨-w0, 2, 3, by decide, by decide, by decide, neg_ne_zero.mpr hw0_ne,
            by rw [inner_neg_right, hw0_orth, neg_zero],
            by rw [inner_neg_left, hw0_q0, neg_zero],
            by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩
    · by_cases s2 : 0 ≤ ⟪w0, qhat 2 - p0⟫
      · by_cases s3 : 0 ≤ ⟪w0, qhat 3 - p0⟫
        · exact ⟨w0, 2, 3, by decide, by decide, by decide, hw0_ne, hw0_orth, le_of_eq hw0_q0.symm, s2, s3⟩
        · exact ⟨-w0, 1, 3, by decide, by decide, by decide, neg_ne_zero.mpr hw0_ne,
            by rw [inner_neg_right, hw0_orth, neg_zero],
            by rw [inner_neg_left, hw0_q0, neg_zero],
            by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩
      · exact ⟨-w0, 1, 2, by decide, by decide, by decide, neg_ne_zero.mpr hw0_ne,
          by rw [inner_neg_right, hw0_orth, neg_zero],
          by rw [inner_neg_left, hw0_q0, neg_zero],
          by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩
  rcases hpig with ⟨w, j1, j2, hj1, hj2, hj12, hw_ne, hw_orth, hge0, hge1, hge2⟩
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  -- Index the 3 selected petals by idx : Fin 3 → Fin 4
  let idx : Fin 3 → Fin 4 := ![0, j1, j2]
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢
    · exact absurd hab.symm hj1
    · exact absurd hab.symm hj2
    · exact absurd hab hj1
    · exact absurd hab hj12
    · exact absurd hab hj2
    · exact absurd hab.symm hj12
  have hge_idx : ∀ k : Fin 3, 0 ≤ ⟪w, qhat (idx k) - p0⟫ := fun k => by
    fin_cases k <;> [exact hge0; exact hge1; exact hge2]
  -- Nudge qhat (idx k) in +w direction and intersect segment (p0, ph_k] with {⟪w, x - p0⟫ = α}:
  have hnudge_w : ∀ k : Fin 3, ∃ ph ∈ V (idx k) ∩ Metric.ball 0 R, ⟪v', ph - p0⟫ = 0 ∧ 0 < ⟪w, ph - p0⟫ := by
    intro k
    have hopen_k : IsOpen (V (idx k) ∩ Metric.ball 0 R) := (hopen (idx k)).inter Metric.isOpen_ball
    rcases Metric.isOpen_iff.mp hopen_k (qhat (idx k)) (hqhat (idx k)).1 with ⟨r, hr, hball⟩
    let δ := r / (2 * ‖w‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    refine ⟨qhat (idx k) + δ • w, hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
      have : δ * ‖w‖ = r / 2 := by simp only [δ]; field_simp [ne_of_gt (norm_pos_iff.mpr hw_ne)]
      linarith
    · rw [add_sub_right_comm, inner_add_right, (hqhat (idx k)).2, inner_smul_right, hw_orth]; ring
    · rw [add_sub_right_comm, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have := hge_idx k; nlinarith
  choose ph hphV hphH hphw using hnudge_w
  let α : ℝ := min (⟪w, ph 0 - p0⟫) (min ⟪w, ph 1 - p0⟫ ⟪w, ph 2 - p0⟫) / 2
  have hα_pos : 0 < α := half_pos (lt_min (hphw 0) (lt_min (hphw 1) (hphw 2)))
  have hα_lt : ∀ k : Fin 3, α < ⟪w, ph k - p0⟫ := fun k => by
    have h0 := hphw 0; have h1 := hphw 1; have h2 := hphw 2
    fin_cases k
    · change α < ⟪w, ph 0 - p0⟫; dsimp only [α]
      linarith [min_le_left (⟪w, ph 0 - p0⟫) (min ⟪w, ph 1 - p0⟫ ⟪w, ph 2 - p0⟫)]
    · change α < ⟪w, ph 1 - p0⟫; dsimp only [α]
      linarith [min_le_right (⟪w, ph 0 - p0⟫) (min ⟪w, ph 1 - p0⟫ ⟪w, ph 2 - p0⟫),
                min_le_left ⟪w, ph 1 - p0⟫ ⟪w, ph 2 - p0⟫]
    · change α < ⟪w, ph 2 - p0⟫; dsimp only [α]
      linarith [min_le_right (⟪w, ph 0 - p0⟫) (min ⟪w, ph 1 - p0⟫ ⟪w, ph 2 - p0⟫),
                min_le_right ⟪w, ph 1 - p0⟫ ⟪w, ph 2 - p0⟫]
  have hri : ∀ k : Fin 3, ∃ r ∈ V (idx k) ∩ Metric.ball 0 R, ⟪v', r - p0⟫ = 0 ∧ ⟪w, r - p0⟫ = α := by
    intro k
    let s := α / ⟪w, ph k - p0⟫
    have hs0 : 0 < s := div_pos hα_pos (hphw k)
    have hs1 : s ≤ 1 := le_of_lt ((div_lt_one (hphw k)).mpr (hα_lt k))
    have hp0_cl : p0 ∈ closure (V (idx k) ∩ Metric.ball 0 R) :=
      closure_mono (Set.inter_subset_inter_left _ (hcore_sub (idx k))) hp0K
    refine ⟨(1 - s) • p0 + s • ph k,
      open_convex_combo_closure ((hopen (idx k)).inter Metric.isOpen_ball)
        ((hconv (idx k)).inter (convex_ball 0 R)) hp0_cl (hphV k) hs0 hs1, ?_, ?_⟩
    · have hsub : (1 - s) • p0 + s • ph k - p0 = s • (ph k - p0) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, inner_smul_right, hphH k, mul_zero]
    · have hsub : (1 - s) • p0 + s • ph k - p0 = s • (ph k - p0) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, inner_smul_right]
      simp only [s]; exact div_mul_cancel₀ _ (ne_of_gt (hphw k))
  choose rpt hrptV hrptH hrptw using hri
  -- Choose ε > 0 small enough that:
  -- (1) ε < α^2 / (4 * ‖w‖^2), so H_ε ∩ {⟪w, x - p0⟫ ≥ α} is disjoint from K!
  -- (2) ε < -⟪v', 0 - p0⟫, so the segment (0, p0) ⊆ core ∩ B(0, R) hits H_ε!
  -- (3) rpt k - (ε / ‖v'‖^2) • v' ∈ V (idx k) ∩ B(0, R) for all k : Fin 3!
  have hshift_open : ∀ k : Fin 3, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      rpt k - (ε / ‖v'‖ ^ 2) • v' ∈ V (idx k) ∩ Metric.ball 0 R := by
    intro k
    have hopen_k : IsOpen (V (idx k) ∩ Metric.ball 0 R) := (hopen (idx k)).inter Metric.isOpen_ball
    rcases Metric.isOpen_iff.mp hopen_k (rpt k) (hrptV k) with ⟨ρ, hρ, hball⟩
    refine ⟨ρ * ‖v'‖, by positivity, fun ε hε0 hεδ => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg (le_of_lt hε0) (le_of_lt hv'_pos))]
    have h1 : ε / ‖v'‖ ^ 2 * ‖v'‖ = ε / ‖v'‖ := by field_simp [ne_of_gt (norm_pos_iff.mpr hv'_ne)]
    rw [h1]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hv'_ne)).mpr hεδ
  choose δs hδs_pos hδs_mem using hshift_open
  let ε : ℝ := min (min (α ^ 2 / (4 * ‖w‖ ^ 2)) (-⟪v', (0 : R3) - p0⟫ / 2))
    (min (δs 0) (min (δs 1) (δs 2))) / 2
  have hmin_pos : 0 < min (min (α ^ 2 / (4 * ‖w‖ ^ 2)) (-⟪v', (0 : R3) - p0⟫ / 2))
      (min (δs 0) (min (δs 1) (δs 2))) := by
    have h1 : 0 < α ^ 2 / (4 * ‖w‖ ^ 2) := by positivity
    have h2 : 0 < -⟪v', (0 : R3) - p0⟫ / 2 := by linarith
    have h3 : 0 < min (δs 0) (min (δs 1) (δs 2)) := lt_min (hδs_pos 0) (lt_min (hδs_pos 1) (hδs_pos 2))
    exact lt_min (lt_min h1 h2) h3
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_quad : ε < α ^ 2 / (4 * ‖w‖ ^ 2) := by
    have h1 : ε < min (min (α ^ 2 / (4 * ‖w‖ ^ 2)) (-⟪v', (0 : R3) - p0⟫ / 2))
      (min (δs 0) (min (δs 1) (δs 2))) := half_lt_self hmin_pos
    exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_0 : ε < -⟪v', (0 : R3) - p0⟫ := by
    have h1 : ε < min (min (α ^ 2 / (4 * ‖w‖ ^ 2)) (-⟪v', (0 : R3) - p0⟫ / 2))
      (min (δs 0) (min (δs 1) (δs 2))) := half_lt_self hmin_pos
    have h2 := lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε_δ : ∀ k : Fin 3, ε < δs k := fun k => by
    have h1 : ε < min (min (α ^ 2 / (4 * ‖w‖ ^ 2)) (-⟪v', (0 : R3) - p0⟫ / 2))
      (min (δs 0) (min (δs 1) (δs 2))) := half_lt_self hmin_pos
    have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
    fin_cases k
    · exact lt_of_lt_of_le h2 (min_le_left _ _)
    · exact lt_of_lt_of_le h2 (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact lt_of_lt_of_le h2 (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Find center point q_ε ∈ (core ∩ B(0, R)) ∩ H_ε on open segment (0, p0)!
  let s_c := 1 - ε / (-⟪v', (0 : R3) - p0⟫)
  have hsc0 : 0 < 1 - s_c := by simp only [s_c]; linarith [div_pos hε_pos (show 0 < -⟪v', (0 : R3) - p0⟫ by linarith)]
  have hsc1 : 1 - s_c ≤ 1 := by
    simp only [s_c, sub_sub_cancel]; exact le_of_lt ((div_lt_one (by linarith)).mpr hε_0)
  let q_ε : R3 := s_c • p0 + (1 - s_c) • 0
  have hq_ε_core : q_ε ∈ core ∩ Metric.ball 0 R := by
    have h := open_convex_combo_closure (hcore_open.inter Metric.isOpen_ball)
      (hcore_conv.inter (convex_ball 0 R)) hp0K ⟨h0_core, Metric.mem_ball_self hR⟩ hsc0 hsc1
    simpa [q_ε] using h
  have hq_ε_H : ⟪v', q_ε - p0⟫ = -ε := by
    have hsub : q_ε - p0 = (1 - s_c) • ((0 : R3) - p0) := by
      simp only [q_ε, smul_zero, add_zero, sub_smul, one_smul, smul_sub]; abel
    rw [hsub, inner_smul_right]
    simp only [s_c, sub_sub_cancel]
    have hne : -⟪v', (0 : R3) - p0⟫ ≠ 0 := ne_of_gt (by linarith)
    have : ε / -⟪v', (0 : R3) - p0⟫ * ⟪v', (0 : R3) - p0⟫ = -ε := by
      rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
    exact this
  -- Parameterize H_ε ≅ ℝ² centered at q_ε using orthogonal basis {w, u} of v'⊥, where u = cross3 v' w!
  let u : R3 := cross3 v' w
  have hu_orth_v : ⟪v', u⟫ = 0 := inner_cross3_left v' w
  have hu_orth_w : ⟪w, u⟫ = 0 := inner_cross3_right v' w
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    rw [norm_sq_cross3, hw_orth, zero_pow two_ne_zero, sub_zero]
    exact mul_pos hv'_pos hw_pos
  let Ψ : R2 → R3 := fun ab => q_ε + ab 0 • w + ab 1 • u
  have hΨ_cont : Continuous Ψ := by
    have h0 : Continuous (fun ab : R2 => ab 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
    have h1 : Continuous (fun ab : R2 => ab 1) := PiLp.continuous_apply 2 (fun _ => ℝ) 1
    exact (continuous_const.add (h0.smul continuous_const)).add (h1.smul continuous_const)
  have hΨ_aff : ∀ (x y : R2) (a b : ℝ), a + b = 1 →
      Ψ (a • x + b • y) = a • Ψ x + b • Ψ y := by
    intro x y a b hab
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul, smul_add]
    have hq : q_ε = a • q_ε + b • q_ε := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hq]
    abel
  have hΨ_H : ∀ ab : R2, ⟪v', Ψ ab - p0⟫ = -ε := by
    intro ab
    have hsub : Ψ ab - p0 = (q_ε - p0) + ab 0 • w + ab 1 • u := by simp [Ψ]; abel
    rw [hsub, inner_add_right, inner_add_right, hq_ε_H, inner_smul_right, inner_smul_right,
      hw_orth, hu_orth_v]; ring
  -- Pull back V (idx k) ∩ B(0, R) and core ∩ B(0, R) along Ψ to ℝ²!
  let W : Fin 3 → Set R2 := fun k => Ψ ⁻¹' (V (idx k) ∩ Metric.ball 0 R)
  let core2 : Set R2 := Ψ ⁻¹' (core ∩ Metric.ball 0 R)
  have hW_open : ∀ k, IsOpen (W k) := fun k => ((hopen (idx k)).inter Metric.isOpen_ball).preimage hΨ_cont
  have hW_conv : ∀ k, Convex ℝ (W k) := by
    intro k x hx y hy a b ha hb hab
    simp only [W, Set.mem_preimage] at hx hy ⊢
    rw [hΨ_aff x y a b hab]
    exact ((hconv (idx k)).inter (convex_ball 0 R)) hx hy ha hb hab
  have hW_inter : ∀ k1 k2 : Fin 3, k1 ≠ k2 → W k1 ∩ W k2 = core2 := by
    intro k1 k2 hne
    ext ab; simp only [W, core2, Set.mem_inter_iff, Set.mem_preimage]
    have hi : idx k1 ≠ idx k2 := fun h => hne (hidx_inj h)
    constructor
    · rintro ⟨⟨h1, hb⟩, ⟨h2, _⟩⟩
      exact ⟨(hinter (idx k1) (idx k2) hi) ▸ ⟨h1, h2⟩, hb⟩
    · rintro ⟨hc, hb⟩
      rw [← hinter (idx k1) (idx k2) hi] at hc
      exact ⟨⟨hc.1, hb⟩, ⟨hc.2, hb⟩⟩
  have h0_core2 : (0 : R2) ∈ core2 := by
    simp only [core2, Set.mem_preimage, Ψ, PiLp.zero_apply, zero_smul, add_zero]
    exact hq_ε_core
  -- Vector v2 = (1, 0) in ℝ², threshold c2 = (α - ⟪w, q_ε - p0⟫) / ‖w‖^2!
  let v2 : R2 := pt2 1 0
  have hv2_ne : v2 ≠ 0 := by
    intro h; have e0 : v2 0 = 0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [v2, pt2] at e0
  let c2 : ℝ := (α - ⟪w, q_ε - p0⟫) / ‖w‖ ^ 2
  have hcore2_lt : ∀ ab ∈ core2, ⟪v2, ab⟫ < c2 := by
    intro ab hab
    have hv2_ab : ⟪v2, ab⟫ = ab 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, v2, pt2]
    rw [hv2_ab]
    by_contra hge
    push_neg at hge
    -- Then ⟪w, Ψ ab - p0⟫ = ⟪w, q_ε - p0⟫ + ab 0 * ‖w‖^2 ≥ α!
    have hw_ge : α ≤ ⟪w, Ψ ab - p0⟫ := by
      have hsub : Ψ ab - p0 = (q_ε - p0) + ab 0 • w + ab 1 • u := by simp [Ψ]; abel
      rw [hsub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu_orth_w, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_right hge (le_of_lt hw_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hw_pos)] at this
      linarith
    -- By Cauchy-Schwarz, α ≤ ‖w‖ * ‖Ψ ab - p0‖, so ‖Ψ ab - p0‖^2 ≥ α^2 / ‖w‖^2!
    have hcs : α ≤ ‖w‖ * ‖Ψ ab - p0‖ := le_trans hw_ge (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _))
    have hsq_ge : α ^ 2 ≤ ‖w‖ ^ 2 * ‖Ψ ab - p0‖ ^ 2 := by
      have := mul_self_le_mul_self (le_of_lt hα_pos) hcs
      nlinarith
    -- Contradiction with hquad (Ψ ab) (subset_closure hab): -ε = ⟪v', Ψ ab - p0⟫ ≤ -(1/2) ‖Ψ ab - p0‖^2!
    have hle := hquad (Ψ ab) (subset_closure hab)
    rw [hΨ_H ab] at hle
    have h2 : α ^ 2 ≤ ‖w‖ ^ 2 * (2 * ε) := by nlinarith
    have h3 : α ^ 2 / (4 * ‖w‖ ^ 2) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- Map each shifted point r_k' = rpt k - (ε / ‖v'‖^2) • v' ∈ H_ε ∩ V (idx k) ∩ B(0, R) to p2 k ∈ W k with ⟪v2, p2 k⟫ = c2!
  have hp2_ex : ∀ k : Fin 3, ∃ ab ∈ W k, ⟪v2, ab⟫ = c2 := by
    intro k
    let rk' : R3 := rpt k - (ε / ‖v'‖ ^ 2) • v'
    have hrk'_V : rk' ∈ V (idx k) ∩ Metric.ball 0 R := hδs_mem k ε hε_pos (hε_δ k)
    have hrk'_H : ⟪v', rk' - p0⟫ = -ε := by
      have hsub : rk' - p0 = (rpt k - p0) - (ε / ‖v'‖ ^ 2) • v' := by simp [rk']; abel
      rw [hsub, inner_sub_right, hrptH k, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (ne_of_gt hv'_pos)]
      ring
    have hrk'_w : ⟪w, rk' - p0⟫ = α := by
      have hsub : rk' - p0 = (rpt k - p0) - (ε / ‖v'‖ ^ 2) • v' := by simp [rk']; abel
      rw [hsub, inner_sub_right, hrptw k, inner_smul_right, real_inner_comm v' w, hw_orth]; ring
    -- Decompose d_k = rk' - q_ε in the orthogonal basis {v', w, u} (note ⟪v', d_k⟫ = 0!):
    let dk : R3 := rk' - q_ε
    have hdk_v : ⟪v', dk⟫ = 0 := by
      have : dk = (rk' - p0) - (q_ε - p0) := by simp [dk]
      rw [this, inner_sub_right, hrk'_H, hq_ε_H, sub_self]
    have hdk_w : ⟪w, dk⟫ = α - ⟪w, q_ε - p0⟫ := by
      have : dk = (rk' - p0) - (q_ε - p0) := by simp [dk]
      rw [this, inner_sub_right, hrk'_w]
    let a0 := ⟪w, dk⟫ / ‖w‖ ^ 2
    let b0 := ⟪u, dk⟫ / ‖u‖ ^ 2
    have hdecomp : q_ε + a0 • w + b0 • u = rk' := by
      -- Difference e = rk' - (q_ε + a0 • w + b0 • u) is orthogonal to v', w, u (orthogonal basis of ℝ³)!
      let e : R3 := dk - (a0 • w + b0 • u)
      have hev : ⟪v', e⟫ = 0 := by
        simp only [e, inner_sub_right, inner_add_right, inner_smul_right, hdk_v, hw_orth, hu_orth_v]; ring
      have hew : ⟪w, e⟫ = 0 := by
        simp only [e, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hu_orth_w, a0]
        rw [div_mul_cancel₀ _ (ne_of_gt hw_pos)]; ring
      have heu : ⟪u, e⟫ = 0 := by
        simp only [e, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm w u, hu_orth_w, b0]
        rw [div_mul_cancel₀ _ (ne_of_gt hu_pos)]; ring
      -- In ℝ³, u = cross3 v' w, so ⟪cross3 v' w, e⟫ = 0, ⟪v', e⟫ = 0, ⟪w, e⟫ = 0 ⇒ e = 0!
      have he0 : e = 0 := by
        -- Lagrange / Gram identity: ‖v'‖² ‖w‖² ‖e‖² = ‖cross3 v' w‖² ‖e‖²; wait: expand ⟪u, e⟫² + ... = ‖u‖² ‖e‖²!
        -- Even simpler: compute ‖cross3 v' e‖² = ‖v'‖² ‖e‖² - ⟪v', e⟫² = ‖v'‖² ‖e‖²,
        -- and cross3 v' e is parallel to w? Actually: dot product identity for any v', w, e with v'⊥w, v'⊥e, w⊥e:
        -- ‖v'‖² ‖w‖² ‖e‖² = det([v', w, e])² = ⟪cross3 v' w, e⟫² = ⟪u, e⟫² = 0!
        have hdet_sq : ‖v'‖ ^ 2 * ‖w‖ ^ 2 * ‖e‖ ^ 2 =
            ⟪u, e⟫ ^ 2 + ‖e‖ ^ 2 * ⟪v', w⟫ ^ 2 + ‖w‖ ^ 2 * ⟪v', e⟫ ^ 2 + ‖v'‖ ^ 2 * ⟪w, e⟫ ^ 2
              - 2 * ⟪v', w⟫ * ⟪v', e⟫ * ⟪w, e⟫ := by
          simp only [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
            u, cross3, pt3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
        rw [heu, hw_orth, hev, hew] at hdet_sq
        simp only [zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, zero_add] at hdet_sq
        have hpos : 0 < ‖v'‖ ^ 2 * ‖w‖ ^ 2 := mul_pos hv'_pos hw_pos
        have he_sq0 : ‖e‖ ^ 2 = 0 := by nlinarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp he_sq0)
      have hdk_eq : dk = a0 • w + b0 • u := sub_eq_zero.mp he0
      simp only [dk] at hdk_eq
      rw [add_assoc, ← hdk_eq]; abel
    refine ⟨pt2 a0 b0, ?_, ?_⟩
    · simp only [W, Set.mem_preimage, Ψ, pt2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hdecomp]; exact hrk'_V
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        v2, pt2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, a0, c2, hdk_w]
      ring
  choose p2 hp2W hp2H using hp2_ex
  exact sunflower_R2 W core2 hW_open hW_conv hW_inter h0_core2 v2 hv2_ne c2 hcore2_lt p2 hp2W hp2H

private lemma C3_not_convex : ¬ IsConvexCode C3 := by
  rintro ⟨d, U, hR, hOC⟩
  have hopen : ∀ i, IsOpen (U i) := fun i => (hOC i).1
  have hconv : ∀ i, Convex ℝ (U i) := fun i => (hOC i).2
  -- Extract witness points from Realizes C3 U:
  rcases (hR {1, 2, 3, 4}).mp (by simp [C3, C3_finset]) with ⟨p0, hp0⟩
  rcases (hR {0, 2, 3, 5}).mp (by simp [C3, C3_finset]) with ⟨p1, hp1⟩
  rcases (hR {0, 1, 3, 6}).mp (by simp [C3, C3_finset]) with ⟨p2, hp2⟩
  rcases (hR {4, 5, 6, 7}).mp (by simp [C3, C3_finset]) with ⟨q, hq⟩
  -- Combinatorial inclusions from Realizes C3 U:
  have hU3_cov : U 3 ⊆ U 0 ∪ U 1 ∪ U 2 := by
    intro x hx3
    classical
    let σ : Finset (Fin 8) := Finset.univ.filter (fun i => x ∈ U i)
    have hσ : σ ∈ C3_finset := (hR σ).mpr ⟨x, fun i => by simp [σ]⟩
    have h3σ : (3 : Fin 8) ∈ σ := by simp [σ, hx3]
    have hdisj : ∀ s ∈ C3_finset, (3 : Fin 8) ∈ s → (0 : Fin 8) ∈ s ∨ (1 : Fin 8) ∈ s ∨ (2 : Fin 8) ∈ s := by
      intro s hs; simp only [C3_finset, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases hdisj σ hσ h3σ with h | h | h
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h).2)
    · exact Or.inl (Or.inr (Finset.mem_filter.mp h).2)
    · exact Or.inr (Finset.mem_filter.mp h).2
  have h012_U7 : U 0 ∩ U 1 ∩ U 2 ⊆ U 7 := by
    intro x ⟨⟨hx0, hx1⟩, hx2⟩
    classical
    let σ : Finset (Fin 8) := Finset.univ.filter (fun i => x ∈ U i)
    have hσ : σ ∈ C3_finset := (hR σ).mpr ⟨x, fun i => by simp [σ]⟩
    have h7 : ∀ s ∈ C3_finset, (0 : Fin 8) ∈ s → (1 : Fin 8) ∈ s → (2 : Fin 8) ∈ s → (7 : Fin 8) ∈ s := by
      intro s hs; simp only [C3_finset, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (Finset.mem_filter.mp (h7 σ hσ (by simp [σ, hx0]) (by simp [σ, hx1]) (by simp [σ, hx2]))).2
  let core : Set (EuclideanSpace ℝ (Fin d)) := U 4 ∩ U 5 ∩ U 6 ∩ U 7
  have hpet_inter : ∀ i j : Fin 4, i ≠ j →
      U ⟨i.val + 4, by omega⟩ ∩ U ⟨j.val + 4, by omega⟩ = core := by
    intro i j hne
    ext x; classical
    let σ : Finset (Fin 8) := Finset.univ.filter (fun k => x ∈ U k)
    have hσ : σ ∈ C3_finset := (hR σ).mpr ⟨x, fun k => by simp [σ]⟩
    have hcheck : ∀ (a b : Fin 4), a ≠ b → ∀ s ∈ C3_finset,
        (⟨a.val + 4, by omega⟩ : Fin 8) ∈ s → (⟨b.val + 4, by omega⟩ : Fin 8) ∈ s →
        (4 : Fin 8) ∈ s ∧ (5 : Fin 8) ∈ s ∧ (6 : Fin 8) ∈ s ∧ (7 : Fin 8) ∈ s := by
      intro a b hab s hs; simp only [C3_finset, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (revert a b hab; decide)
    constructor
    · rintro ⟨hi, hj⟩
      rcases hcheck i j hne σ hσ (by simp [σ, hi]) (by simp [σ, hj]) with ⟨h4, h5, h6, h7⟩
      exact ⟨⟨⟨(Finset.mem_filter.mp h4).2, (Finset.mem_filter.mp h5).2⟩, (Finset.mem_filter.mp h6).2⟩, (Finset.mem_filter.mp h7).2⟩
    · rintro ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩
      constructor
      · fin_cases i <;> assumption
      · fin_cases j <;> assumption
  have hcore_disj_U3 : Disjoint core (U 3) := by
    rw [Set.disjoint_left]
    intro x ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ h3
    classical
    let σ : Finset (Fin 8) := Finset.univ.filter (fun k => x ∈ U k)
    have hσ : σ ∈ C3_finset := (hR σ).mpr ⟨x, fun k => by simp [σ]⟩
    have hno : ∀ s ∈ C3_finset, (3 : Fin 8) ∈ s → (4 : Fin 8) ∈ s → (5 : Fin 8) ∈ s → False := by
      intro s hs; simp only [C3_finset, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hno σ hσ (by simp [σ, h3]) (by simp [σ, h4]) (by simp [σ, h5])
  -- Apply Triangle Lemma to get a, b, c ≥ 0, a+b+c = 1, a•p0 + b•p1 + c•p2 ∈ U 7!
  have htri_in_U3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • p0 + b • p1 + c • p2 ∈ U 3 := by
    intro a b c ha hb hc habc
    have hp0_3 : p0 ∈ U 3 := (hp0 3).mpr (by decide)
    have hp1_3 : p1 ∈ U 3 := (hp1 3).mpr (by decide)
    have hp2_3 : p2 ∈ U 3 := (hp2 3).mpr (by decide)
    by_cases hab0 : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      subst ha0; subst hb0; subst hc1; simpa using hp2_3
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
      have hm : (a / (a + b)) • p0 + (b / (a + b)) • p1 ∈ U 3 :=
        hconv 3 hp0_3 hp1_3 (div_nonneg ha (le_of_lt hab_pos)) (div_nonneg hb (le_of_lt hab_pos))
          (by field_simp [hab0])
      have hcomb : (a + b) • ((a / (a + b)) • p0 + (b / (a + b)) • p1) + c • p2 =
          a • p0 + b • p1 + c • p2 := by
        simp only [smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hab0, mul_div_cancel₀ _ hab0]
      rw [← hcomb]
      exact hconv 3 hm hp2_3 (le_of_lt hab_pos) hc habc
  rcases triangle_triple_inter (hopen 0) (hopen 1) (hopen 2) (hconv 0) (hconv 1) (hconv 2)
    ⟨(hp0 1).mpr (by decide), (hp0 2).mpr (by decide), fun h => by have := (hp0 0).mp h; exact absurd this (by decide)⟩
    ⟨(hp1 0).mpr (by decide), (hp1 2).mpr (by decide), fun h => by have := (hp1 1).mp h; exact absurd this (by decide)⟩
    ⟨(hp2 0).mpr (by decide), (hp2 1).mpr (by decide), fun h => by have := (hp2 2).mp h; exact absurd this (by decide)⟩
    (fun a b c ha hb hc habc => hU3_cov (htri_in_U3 a b c ha hb hc habc)) with
    ⟨α0, α1, α2, hα0, hα1, hα2, hαsum, hα_in⟩
  have hα_U7 : α0 • p0 + α1 • p1 + α2 • p2 ∈ U 7 := h012_U7 hα_in
  -- Pull back U 4, U 5, U 6, U 7 along continuous affine map Φ : ℝ³ → ℝ^d!
  let Φ : R3 → EuclideanSpace ℝ (Fin d) :=
    fun x => q + x 0 • (p0 - q) + x 1 • (p1 - q) + x 2 • (p2 - q)
  have hΦ_cont : Continuous Φ := by
    have h0 : Continuous (fun x : R3 => x 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
    have h1 : Continuous (fun x : R3 => x 1) := PiLp.continuous_apply 2 (fun _ => ℝ) 1
    have h2 : Continuous (fun x : R3 => x 2) := PiLp.continuous_apply 2 (fun _ => ℝ) 2
    exact ((continuous_const.add (h0.smul continuous_const)).add (h1.smul continuous_const)).add
      (h2.smul continuous_const)
  have hΦ_aff : ∀ (x y : R3) (s t : ℝ), s + t = 1 →
      Φ (s • x + t • y) = s • Φ x + t • Φ y := by
    intro x y s t hst
    simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, smul_add, smul_smul]
    have hq' : q = s • q + t • q := by rw [← add_smul, hst, one_smul]
    calc q + ((s * x 0) • (p0 - q) + (t * y 0) • (p0 - q)) +
          ((s * x 1) • (p1 - q) + (t * y 1) • (p1 - q)) +
          ((s * x 2) • (p2 - q) + (t * y 2) • (p2 - q))
        = (s • q + t • q) + ((s * x 0) • (p0 - q) + (t * y 0) • (p0 - q)) +
          ((s * x 1) • (p1 - q) + (t * y 1) • (p1 - q)) +
          ((s * x 2) • (p2 - q) + (t * y 2) • (p2 - q)) := by rw [← hq']
      _ = s • q + (s * x 0) • (p0 - q) + (s * x 1) • (p1 - q) + (s * x 2) • (p2 - q) +
          (t • q + (t * y 0) • (p0 - q) + (t * y 1) • (p1 - q) + (t * y 2) • (p2 - q)) := by abel
  let V : Fin 4 → Set R3 := fun i => Φ ⁻¹' U ⟨i.val + 4, by omega⟩
  let core3 : Set R3 := Φ ⁻¹' core
  have hV_open : ∀ i, IsOpen (V i) := fun i => (hopen _).preimage hΦ_cont
  have hV_conv : ∀ i, Convex ℝ (V i) := fun i x hx y hy s t hs ht hst => by
    simp only [V, Set.mem_preimage] at hx hy ⊢
    rw [hΦ_aff x y s t hst]; exact hconv _ hx hy hs ht hst
  have hV_inter : ∀ i j : Fin 4, i ≠ j → V i ∩ V j = core3 := fun i j hne => by
    ext x; simp only [V, core3, Set.mem_inter_iff, Set.mem_preimage]
    rw [← Set.mem_inter_iff, hpet_inter i j hne]
  have h0_core3 : (0 : R3) ∈ core3 := by
    simp only [core3, Set.mem_preimage, Φ, PiLp.zero_apply, zero_smul, add_zero]
    exact ⟨⟨⟨(hq 4).mpr (by decide), (hq 5).mpr (by decide)⟩, (hq 6).mpr (by decide)⟩, (hq 7).mpr (by decide)⟩
  -- Define simplex Δ ⊆ ℝ³; Φ(Δ) ⊆ U 3 so Disjoint core3 Δ!
  let Δ : Set R3 := {x : R3 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1}
  have hΔ_conv : Convex ℝ Δ := by
    intro x hx y hy s t hs ht hst
    simp only [Δ, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    linear_combination s * hx.2.2.2 + t * hy.2.2.2 + hst
  have hdisj_Δ : Disjoint core3 Δ := by
    rw [Set.disjoint_left]
    intro x hxc hxΔ
    have hΦx : Φ x = x 0 • p0 + x 1 • p1 + x 2 • p2 := by
      simp only [Φ, smul_sub]
      have h1 : q - x 0 • q - x 1 • q - x 2 • q = (1 - (x 0 + x 1 + x 2)) • q := by
        simp only [sub_smul, add_smul, one_smul]; abel
      rw [hxΔ.2.2.2, sub_self, zero_smul] at h1
      calc q + (x 0 • p0 - x 0 • q) + (x 1 • p1 - x 1 • q) + (x 2 • p2 - x 2 • q)
          = (q - x 0 • q - x 1 • q - x 2 • q) + (x 0 • p0 + x 1 • p1 + x 2 • p2) := by abel
        _ = x 0 • p0 + x 1 • p1 + x 2 • p2 := by rw [h1, zero_add]
    have hU3 : Φ x ∈ U 3 := hΦx ▸ htri_in_U3 (x 0) (x 1) (x 2) hxΔ.1 hxΔ.2.1 hxΔ.2.2.1 hxΔ.2.2.2
    exact Set.disjoint_left.mp hcore_disj_U3 hxc hU3
  -- Separate open convex core3 from convex Δ using geometric_hahn_banach_open!
  have hcore3_open : IsOpen core3 := by rw [← hV_inter 0 1 (by decide)]; exact (hV_open 0).inter (hV_open 1)
  have hcore3_conv : Convex ℝ core3 := by rw [← hV_inter 0 1 (by decide)]; exact (hV_conv 0).inter (hV_conv 1)
  rcases geometric_hahn_banach_open hcore3_conv hcore3_open hΔ_conv hdisj_Δ with ⟨f, c, hf_lt, hf_ge⟩
  -- Represent f : StrongDual ℝ R3 as inner product ⟪v, ·⟫ via Riesz representation!
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_eq : ∀ x : R3, ⟪v, x⟫ = f x := fun x => InnerProductSpace.toDual_symm_apply
  have h0_lt_c : ⟪v, (0 : R3)⟫ < c := by rw [hv_eq]; exact hf_lt 0 h0_core3
  -- Build the 4 points in Δ ∩ V i:
  let e_pts : Fin 4 → R3 := fun i => match i.val with
    | 0 => pt3 1 0 0
    | 1 => pt3 0 1 0
    | 2 => pt3 0 0 1
    | _ => pt3 α0 α1 α2
  have he_Δ : ∀ i : Fin 4, e_pts i ∈ Δ := fun i => by
    fin_cases i
    · change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (1 : ℝ) + 0 + 0 = 1; norm_num
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) + 1 + 0 = 1; norm_num
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) + 0 + 1 = 1; norm_num
    · change 0 ≤ α0 ∧ 0 ≤ α1 ∧ 0 ≤ α2 ∧ α0 + α1 + α2 = 1; exact ⟨hα0, hα1, hα2, hαsum⟩
  have he_V : ∀ i : Fin 4, e_pts i ∈ V i := fun i => by
    fin_cases i
    · change q + (1 : ℝ) • (p0 - q) + (0 : ℝ) • (p1 - q) + (0 : ℝ) • (p2 - q) ∈ U 4
      simp only [one_smul, zero_smul, add_zero, add_sub_cancel]
      exact (hp0 4).mpr (by decide)
    · change q + (0 : ℝ) • (p0 - q) + (1 : ℝ) • (p1 - q) + (0 : ℝ) • (p2 - q) ∈ U 5
      simp only [one_smul, zero_smul, add_zero, add_sub_cancel]
      exact (hp1 5).mpr (by decide)
    · change q + (0 : ℝ) • (p0 - q) + (0 : ℝ) • (p1 - q) + (1 : ℝ) • (p2 - q) ∈ U 6
      simp only [one_smul, zero_smul, add_zero, add_sub_cancel]
      exact (hp2 6).mpr (by decide)
    · change q + α0 • (p0 - q) + α1 • (p1 - q) + α2 • (p2 - q) ∈ U 7
      have hΦα : q + α0 • (p0 - q) + α1 • (p1 - q) + α2 • (p2 - q) = α0 • p0 + α1 • p1 + α2 • p2 := by
        simp only [smul_sub]
        have h1 : q - α0 • q - α1 • q - α2 • q = (1 - (α0 + α1 + α2)) • q := by
          simp only [sub_smul, add_smul, one_smul]; abel
        rw [hαsum, sub_self, zero_smul] at h1
        calc q + (α0 • p0 - α0 • q) + (α1 • p1 - α1 • q) + (α2 • p2 - α2 • q)
            = (q - α0 • q - α1 • q - α2 • q) + (α0 • p0 + α1 • p1 + α2 • p2) := by abel
          _ = α0 • p0 + α1 • p1 + α2 • p2 := by rw [h1, zero_add]
      rw [hΦα]; exact hα_U7
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := hf_ge (e_pts 0) (he_Δ 0)
    rw [← hv_eq, hv0, inner_zero_left] at h1
    rw [hv0, inner_zero_left] at h0_lt_c
    linarith
  -- Project each segment [0, e_pts i] onto {⟪v, x⟫ = c}:
  have hp_on_H : ∀ i : Fin 4, ∃ p ∈ V i, ⟪v, p⟫ = c := by
    intro i
    have hge : c ≤ ⟪v, e_pts i⟫ := by rw [hv_eq]; exact hf_ge (e_pts i) (he_Δ i)
    have h0_eq : ⟪v, (0 : R3)⟫ = 0 := inner_zero_right v
    have hc_pos : 0 < c := by linarith
    have hvi_pos : 0 < ⟪v, e_pts i⟫ := by linarith
    let s := c / ⟪v, e_pts i⟫
    have hs0 : 0 ≤ s := div_nonneg (le_of_lt hc_pos) (le_of_lt hvi_pos)
    have hs1 : s ≤ 1 := (div_le_one hvi_pos).mpr hge
    have h0_Vi : (0 : R3) ∈ V i := by
      have h01 := hV_inter 0 1 (by decide)
      have h02 := hV_inter 0 2 (by decide)
      have h03 := hV_inter 0 3 (by decide)
      fin_cases i
      · exact (h01 ▸ h0_core3).1
      · exact (h01 ▸ h0_core3).2
      · exact (h02 ▸ h0_core3).2
      · exact (h03 ▸ h0_core3).2
    refine ⟨(1 - s) • 0 + s • e_pts i, hV_conv i h0_Vi (he_V i) (by linarith) hs0 (by ring), ?_⟩
    simp only [smul_zero, zero_add, inner_smul_right, s]
    exact div_mul_cancel₀ _ (ne_of_gt hvi_pos)
  choose pH hpHV hpHH using hp_on_H
  exact sunflower_R3 V core3 hV_open hV_conv hV_inter h0_core3 v hv_ne c
    (fun x hx => by rw [hv_eq]; exact hf_lt x hx) pH hpHV hpHH

end DisproofWheelsSuffice

theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_obstructions_and_wheels_suffice.main) := by
  intro h
  exact DisproofWheelsSuffice.C3_not_convex
    (h 8 DisproofWheelsSuffice.C3 DisproofWheelsSuffice.C3_empty
      DisproofWheelsSuffice.C3_noLocalObstruction DisproofWheelsSuffice.C3_noWheel)
