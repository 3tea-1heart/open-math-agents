import OMAReductions.R_opg_chromatic_number_of_random_lifts_of_complete_graphs_R1

-- Step opg-chromatic-number-of-random-lifts-of-complete-graphs.R1.H1
-- Credit: @csjune

namespace ChromaticRandomLiftsH1Proof

open OMA.S_opg_chromatic_number_of_random_lifts_of_complete_graphs
open scoped Classical

section LiftBasics

private lemma card_K5Edge : Fintype.card K5Edge = 10 := by decide

private def liftStep {h : ℕ} (σ : K5Edge → Equiv.Perm (Fin h))
    (u v : Fin 5) (hne : u ≠ v) (a : Fin h) : Fin h :=
  if hlt : u < v then σ ⟨(u, v), hlt⟩ a
  else (σ ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩).symm a

private lemma lift_adj_iff {h : ℕ} (σ : K5Edge → Equiv.Perm (Fin h))
    (u v : Fin 5) (a b : Fin h) :
    (lift σ).Adj (u, a) (v, b) ↔ ∃ hne : u ≠ v, b = liftStep σ u v hne a := by
  unfold lift
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨hlt, hb⟩ | ⟨hlt, ha⟩⟩
    · dsimp only at hlt hb
      refine ⟨ne_of_lt hlt, ?_⟩
      rw [hb]
      simp [liftStep, hlt]
    · dsimp only at hlt ha
      refine ⟨ne_of_gt hlt, ?_⟩
      have hnot : ¬ u < v := not_lt.mpr (le_of_lt hlt)
      simp only [liftStep, hnot, ↓reduceDIte]
      rw [ha, Equiv.symm_apply_apply]
  · rintro ⟨hne, rfl⟩
    refine ⟨fun heq => hne (congrArg Prod.fst heq), ?_⟩
    by_cases hlt : u < v
    · left
      exact ⟨hlt, by simp [liftStep, hlt]⟩
    · right
      have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨hgt, ?_⟩
      simp [liftStep, hlt]

private lemma lift_neighborFinset_card {h : ℕ} (σ : K5Edge → Equiv.Perm (Fin h))
    (x : Fin 5 × Fin h) : ((lift σ).neighborFinset x).card = 4 := by
  rcases x with ⟨u, a⟩
  let f : Fin 5 → Fin 5 × Fin h := fun v =>
    if hne : u ≠ v then (v, liftStep σ u v hne a) else (u, a)
  have hEq : (lift σ).neighborFinset (u, a) = (Finset.univ.erase u).image f := by
    ext ⟨v, b⟩
    simp only [SimpleGraph.mem_neighborFinset, lift_adj_iff, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hne, rfl⟩
      exact ⟨v, hne.symm, by simp [f, hne]⟩
    · rintro ⟨v', hv', hfv⟩
      have hne : u ≠ v' := hv'.symm
      dsimp only [f] at hfv
      rw [dif_pos hne] at hfv
      rcases Prod.mk.inj hfv with ⟨rfl, rfl⟩
      exact ⟨hne, rfl⟩
  rw [hEq, Finset.card_image_of_injOn]
  · simp
  · intro v₁ hv₁ v₂ hv₂ hfeq
    have h1 : u ≠ v₁ := (Finset.mem_erase.mp hv₁).1.symm
    have h2 : u ≠ v₂ := (Finset.mem_erase.mp hv₂).1.symm
    dsimp only [f] at hfeq
    rw [dif_pos h1, dif_pos h2] at hfeq
    exact (Prod.mk.inj hfeq).1

end LiftBasics

section Part1TwoColoring

private lemma card_perm_mapsTo_split {h m : ℕ}
    (S T : Finset (Fin h)) (hS : S.card = m) (hT : T.card = m) (h2m : 2 * m = h) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin h) => ∀ a, a ∈ S ↔ π a ∈ T).card =
      m.factorial * m.factorial := by
  have hSc : Sᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hTc : Tᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  let P := {π : Equiv.Perm (Fin h) // ∀ a, a ∈ S ↔ π a ∈ T}
  let Q := ({a : Fin h // a ∈ S} ≃ {b : Fin h // b ∈ T}) ×
           ({a : Fin h // a ∈ Sᶜ} ≃ {b : Fin h // b ∈ Tᶜ})
  have hcardP : (Finset.univ.filter fun π : Equiv.Perm (Fin h) => ∀ a, a ∈ S ↔ π a ∈ T).card =
      Fintype.card P := by
    rw [Fintype.card_subtype]
  rw [hcardP]
  let toQ : P → Q := fun ⟨π, hπ⟩ =>
    ( { toFun := fun ⟨a, ha⟩ => ⟨π a, (hπ a).mp ha⟩
        invFun := fun ⟨b, hb⟩ => ⟨π.symm b, (hπ (π.symm b)).mpr (by simpa using hb)⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext (π.symm_apply_apply a)
        right_inv := fun ⟨b, _⟩ => Subtype.ext (π.apply_symm_apply b) },
      { toFun := fun ⟨a, ha⟩ => ⟨π a, Finset.mem_compl.mpr fun hb =>
          Finset.mem_compl.mp ha ((hπ a).mpr hb)⟩
        invFun := fun ⟨b, hb⟩ => ⟨π.symm b, Finset.mem_compl.mpr fun ha =>
          Finset.mem_compl.mp hb (by simpa using (hπ (π.symm b)).mp ha)⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext (π.symm_apply_apply a)
        right_inv := fun ⟨b, _⟩ => Subtype.ext (π.apply_symm_apply b) } )
  let fromQ : Q → P := fun ⟨e1, e2⟩ =>
    ⟨ { toFun := fun a =>
          if ha : a ∈ S then (e1 ⟨a, ha⟩).val else (e2 ⟨a, Finset.mem_compl.mpr ha⟩).val
        invFun := fun b =>
          if hb : b ∈ T then (e1.symm ⟨b, hb⟩).val else (e2.symm ⟨b, Finset.mem_compl.mpr hb⟩).val
        left_inv := fun a => by
          by_cases ha : a ∈ S
          · simp only [ha, ↓reduceDIte]
            have hmem : (e1 ⟨a, ha⟩).val ∈ T := (e1 ⟨a, ha⟩).property
            simp only [hmem, ↓reduceDIte]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨a, ha⟩)
          · simp only [ha, ↓reduceDIte]
            have hmem : (e2 ⟨a, Finset.mem_compl.mpr ha⟩).val ∉ T :=
              Finset.mem_compl.mp (e2 ⟨a, Finset.mem_compl.mpr ha⟩).property
            simp only [hmem, ↓reduceDIte]
            exact congrArg Subtype.val (e2.symm_apply_apply ⟨a, Finset.mem_compl.mpr ha⟩)
        right_inv := fun b => by
          by_cases hb : b ∈ T
          · simp only [hb, ↓reduceDIte]
            have hmem : (e1.symm ⟨b, hb⟩).val ∈ S := (e1.symm ⟨b, hb⟩).property
            simp only [hmem, ↓reduceDIte]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨b, hb⟩)
          · simp only [hb, ↓reduceDIte]
            have hmem : (e2.symm ⟨b, Finset.mem_compl.mpr hb⟩).val ∉ S :=
              Finset.mem_compl.mp (e2.symm ⟨b, Finset.mem_compl.mpr hb⟩).property
            simp only [hmem, ↓reduceDIte]
            exact congrArg Subtype.val (e2.apply_symm_apply ⟨b, Finset.mem_compl.mpr hb⟩) },
      fun a => by
        change a ∈ S ↔
          (if ha : a ∈ S then (e1 ⟨a, ha⟩).val else (e2 ⟨a, Finset.mem_compl.mpr ha⟩).val) ∈ T
        by_cases ha : a ∈ S
        · simp only [ha, ↓reduceDIte, true_iff]
          exact (e1 ⟨a, ha⟩).property
        · simp only [ha, ↓reduceDIte, false_iff]
          exact Finset.mem_compl.mp (e2 ⟨a, Finset.mem_compl.mpr ha⟩).property ⟩
  have heq : P ≃ Q :=
    { toFun := toQ
      invFun := fromQ
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; ext a
        dsimp only [fromQ, toQ]
        simp
      right_inv := fun ⟨e1, e2⟩ => by
        ext ⟨a, ha⟩
        · dsimp only [toQ, fromQ]
          simp
        · dsimp only [toQ, fromQ]
          have hna : a ∉ S := Finset.mem_compl.mp ha
          simp [hna] }
  rw [Fintype.card_congr heq, Fintype.card_prod]
  have eS : {a : Fin h // a ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])
  have eT : {b : Fin h // b ∈ T} ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
  have eSc : {a : Fin h // a ∈ Sᶜ} ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])
  have eTc : {b : Fin h // b ∈ Tᶜ} ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])
  have c1 : Fintype.card ({a : Fin h // a ∈ S} ≃ {b : Fin h // b ∈ T}) = m.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr eS eT), Fintype.card_perm, Fintype.card_fin]
  have c2 : Fintype.card ({a : Fin h // a ∈ Sᶜ} ≃ {b : Fin h // b ∈ Tᶜ}) = m.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr eSc eTc), Fintype.card_perm, Fintype.card_fin]
  rw [c1, c2]

private lemma two_coloring_balanced {h : ℕ} {σ : K5Edge → Equiv.Perm (Fin h)}
    (c : (lift σ).Coloring (Fin 2)) :
    2 * (h / 2) = h ∧
    (∀ u : Fin 5, (Finset.univ.filter fun a : Fin h => c (u, a) = 0).card = h / 2) ∧
    (∀ e : K5Edge, ∀ a : Fin h,
      (c (e.val.1, a) = 0) ↔ (c (e.val.2, σ e a) ≠ 0)) := by
  let A : Fin 5 → Finset (Fin h) := fun u => Finset.univ.filter fun a : Fin h => c (u, a) = 0
  have hmap : ∀ e : K5Edge, ∀ a : Fin h,
      (c (e.val.1, a) = 0) ↔ (c (e.val.2, σ e a) ≠ 0) := by
    intro e a
    have hadj : (lift σ).Adj (e.val.1, a) (e.val.2, σ e a) := by
      rw [lift_adj_iff]
      exact ⟨ne_of_lt e.property, by simp [liftStep, e.property]⟩
    have hne : c (e.val.1, a) ≠ c (e.val.2, σ e a) := c.valid hadj
    constructor
    · intro h0 h1; exact hne (h0.trans h1.symm)
    · intro hne0
      generalize hc1 : c (e.val.1, a) = x1 at hne ⊢
      generalize hc2 : c (e.val.2, σ e a) = x2 at hne hne0
      fin_cases x1 <;> fin_cases x2 <;> simp_all
  have hcard_edge : ∀ e : K5Edge, (A e.val.1).card + (A e.val.2).card = h := by
    intro e
    have hcompl : (A e.val.1).image (σ e) = (A e.val.2)ᶜ := by
      ext b
      simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, A]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hmap e a).mp ha
      · intro hb
        refine ⟨(σ e).symm b, ?_, (σ e).apply_symm_apply b⟩
        exact (hmap e ((σ e).symm b)).mpr (by simpa using hb)
    have himg : ((A e.val.1).image (σ e)).card = (A e.val.1).card :=
      Finset.card_image_of_injective _ (σ e).injective
    have hc : ((A e.val.2)ᶜ).card + (A e.val.2).card = h := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ (A e.val.2))
    rw [← hcompl, himg] at hc
    exact hc
  have h01 := hcard_edge ⟨(0, 1), by decide⟩
  have h12 := hcard_edge ⟨(1, 2), by decide⟩
  have h02 := hcard_edge ⟨(0, 2), by decide⟩
  have h03 := hcard_edge ⟨(0, 3), by decide⟩
  have h04 := hcard_edge ⟨(0, 4), by decide⟩
  dsimp only at h01 h12 h02 h03 h04
  have hA0 : (A 0).card = h / 2 := by omega
  have hA1 : (A 1).card = h / 2 := by omega
  have hA2 : (A 2).card = h / 2 := by omega
  have hA3 : (A 3).card = h / 2 := by omega
  have hA4 : (A 4).card = h / 2 := by omega
  refine ⟨by omega, ?_, hmap⟩
  intro u
  fin_cases u
  · exact hA0
  · exact hA1
  · exact hA2
  · exact hA3
  · exact hA4

private lemma central_binom_lower (h : ℕ) :
    2 ^ h ≤ (h + 1) * h.choose (h / 2) := by
  calc 2 ^ h
      = ∑ k ∈ Finset.range (h + 1), h.choose k := (Nat.sum_range_choose h).symm
    _ ≤ ∑ _k ∈ Finset.range (h + 1), h.choose (h / 2) :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_middle k h
    _ = (h + 1) * h.choose (h / 2) := by simp

private lemma probChromatic_two_le (h : ℕ) (hh : 1 ≤ h) :
    probChromatic h 2 ≤ ((h + 1 : ℝ) ^ 10) / (32 : ℝ) ^ h := by
  let Ω := K5Edge → Equiv.Perm (Fin h)
  let S2 : Finset Ω := Finset.univ.filter fun σ : Ω => (lift σ).chromaticNumber = 2
  have hcardΩ : Fintype.card Ω = h.factorial ^ 10 := by
    simp [Ω, Fintype.card_perm, Fintype.card_fin, card_K5Edge]
  have hcardΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hcardΩ]; positivity
  by_cases heven : 2 * (h / 2) = h
  · let m := h / 2
    let Bal : Finset (Fin 5 × Fin h → Fin 2) :=
      Finset.univ.filter fun c => ∀ u : Fin 5, (Finset.univ.filter fun a => c (u, a) = 0).card = m
    let GoodFor (c : Fin 5 × Fin h → Fin 2) : Finset Ω :=
      Finset.univ.filter fun σ : Ω =>
        ∀ e : K5Edge, ∀ a : Fin h, (c (e.val.1, a) = 0) ↔ (c (e.val.2, σ e a) ≠ 0)
    have hsub : S2 ⊆ Bal.biUnion GoodFor := by
      intro σ hσ
      have hχ : (lift σ).chromaticNumber = 2 := (Finset.mem_filter.mp hσ).2
      have hcol : (lift σ).Colorable 2 :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hχ]; exact le_rfl)
      obtain ⟨c⟩ := hcol
      obtain ⟨_, hbal, hmap⟩ := two_coloring_balanced c
      refine Finset.mem_biUnion.mpr ⟨fun x => c x, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbal⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap⟩
    have hcard_good : ∀ c ∈ Bal, (GoodFor c).card = (m.factorial * m.factorial) ^ 10 := by
      intro c hc
      have hbal : ∀ u : Fin 5, (Finset.univ.filter fun a => c (u, a) = 0).card = m :=
        (Finset.mem_filter.mp hc).2
      let F : K5Edge → Finset (Equiv.Perm (Fin h)) := fun e =>
        Finset.univ.filter fun π : Equiv.Perm (Fin h) =>
          ∀ a : Fin h, a ∈ (Finset.univ.filter fun x => c (e.val.1, x) = 0) ↔
            π a ∈ (Finset.univ.filter fun y => c (e.val.2, y) = 0)ᶜ
      have hEq : GoodFor c = Fintype.piFinset F := by
        ext σ
        rw [Fintype.mem_piFinset]
        simp only [GoodFor, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rw [hEq, Fintype.card_piFinset]
      have hFcard : ∀ e : K5Edge, (F e).card = m.factorial * m.factorial := by
        intro e
        have hS := hbal e.val.1
        have hT : (Finset.univ.filter fun y => c (e.val.2, y) = 0)ᶜ.card = m := by
          rw [Finset.card_compl, Fintype.card_fin, hbal e.val.2]; omega
        exact card_perm_mapsTo_split _ _ hS hT heven
      simp [hFcard, card_K5Edge]
    have hS2_le : S2.card ≤ 2 ^ (5 * h) * (m.factorial * m.factorial) ^ 10 := by
      calc S2.card
          ≤ (Bal.biUnion GoodFor).card := Finset.card_le_card hsub
        _ ≤ ∑ c ∈ Bal, (GoodFor c).card := Finset.card_biUnion_le
        _ = ∑ _c ∈ Bal, (m.factorial * m.factorial) ^ 10 :=
            Finset.sum_congr rfl fun c hc => hcard_good c hc
        _ = Bal.card * (m.factorial * m.factorial) ^ 10 := by simp
        _ ≤ 2 ^ (5 * h) * (m.factorial * m.factorial) ^ 10 := by
            refine Nat.mul_le_mul_right _ ?_
            have hle := Finset.card_le_univ Bal
            simpa [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using hle
    have hchoose_fac : h.choose m * (m.factorial * m.factorial) = h.factorial := by
      have hm_le : m ≤ h := by omega
      have hsub_m : h - m = m := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial hm_le
      rw [hsub_m, mul_assoc] at h1
      exact h1
    have hbinom_pos : (0 : ℝ) < (h.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ h)
    have hprob_le1 : probChromatic h 2 ≤ (2 : ℝ) ^ (5 * h) / (h.choose m : ℝ) ^ 10 := by
      unfold probChromatic
      change (S2.card : ℝ) / (Fintype.card Ω : ℝ) ≤ _
      rw [div_le_div_iff₀ hcardΩ_pos (by positivity)]
      rw [hcardΩ, ← hchoose_fac]
      push_cast
      have hS2_r : (S2.card : ℝ) ≤ (2 : ℝ) ^ (5 * h) * ((m.factorial : ℝ) * (m.factorial : ℝ)) ^ 10 := by
        exact_mod_cast hS2_le
      calc (S2.card : ℝ) * (h.choose m : ℝ) ^ 10
          ≤ ((2 : ℝ) ^ (5 * h) * ((m.factorial : ℝ) * (m.factorial : ℝ)) ^ 10) *
              (h.choose m : ℝ) ^ 10 :=
            mul_le_mul_of_nonneg_right hS2_r (by positivity)
        _ = (2 : ℝ) ^ (5 * h) * ((h.choose m : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ))) ^ 10 := by
            ring
    have hcb : (2 : ℝ) ^ h ≤ (h + 1 : ℝ) * (h.choose m : ℝ) := by
      exact_mod_cast central_binom_lower h
    have hcb10 : (2 : ℝ) ^ (10 * h) ≤ (h + 1 : ℝ) ^ 10 * (h.choose m : ℝ) ^ 10 := by
      have h1 : ((2 : ℝ) ^ h) ^ 10 ≤ ((h + 1 : ℝ) * (h.choose m : ℝ)) ^ 10 :=
        pow_le_pow_left₀ (by positivity) hcb 10
      rw [← pow_mul, mul_comm h 10, mul_pow] at h1
      exact h1
    have hpow32 : (32 : ℝ) ^ h = (2 : ℝ) ^ (5 * h) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_mul]
    calc probChromatic h 2
        ≤ (2 : ℝ) ^ (5 * h) / (h.choose m : ℝ) ^ 10 := hprob_le1
      _ ≤ ((h + 1 : ℝ) ^ 10) / (32 : ℝ) ^ h := by
          rw [hpow32, div_le_div_iff₀ (by positivity) (by positivity)]
          have h2eq : (2 : ℝ) ^ (5 * h) * (2 : ℝ) ^ (5 * h) = (2 : ℝ) ^ (10 * h) := by
            rw [← pow_add, show 5 * h + 5 * h = 10 * h by omega]
          rw [h2eq]
          exact hcb10
  · have hempty : S2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hχ : (lift σ).chromaticNumber = 2 := (Finset.mem_filter.mp hσ).2
      have hcol : (lift σ).Colorable 2 :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hχ]; exact le_rfl)
      obtain ⟨c⟩ := hcol
      exact heven (two_coloring_balanced c).1
    have hzero : probChromatic h 2 = 0 := by
      unfold probChromatic
      change (S2.card : ℝ) / (Fintype.card Ω : ℝ) = 0
      rw [hempty]; simp
    rw [hzero]
    positivity

private lemma tendsto_probChromatic_two :
    Filter.Tendsto (fun h : ℕ => probChromatic h 2) Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto (fun h : ℕ => ((h + 1 : ℝ) ^ 10) / (32 : ℝ) ^ h)
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 10 / (32 : ℝ) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1 : ℝ) < 32)
    have hshift : Filter.Tendsto (fun h : ℕ => ((h + 1 : ℕ) : ℝ) ^ 10 / (32 : ℝ) ^ (h + 1))
        Filter.atTop (nhds 0) :=
      hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul : Filter.Tendsto (fun h : ℕ => 32 * (((h + 1 : ℕ) : ℝ) ^ 10 / (32 : ℝ) ^ (h + 1)))
        Filter.atTop (nhds (32 * 0)) := hshift.const_mul 32
    rw [mul_zero] at hmul
    refine hmul.congr fun h => ?_
    push_cast
    rw [pow_succ' (32 : ℝ) h, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (32 : ℝ) ≠ 0)]
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards with h
    unfold probChromatic
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    exact probChromatic_two_le h hh

end Part1TwoColoring

section BrooksFourRegular

variable {V : Type*}

private def StepIn (G : SimpleGraph V) (A : Finset V) (u v : V) : Prop :=
  u ∈ A ∧ v ∈ A ∧ G.Adj u v

private def ReachIn (G : SimpleGraph V) (A : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (StepIn G A) u v

private def ReachInN (G : SimpleGraph V) (A : Finset V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, ReachInN G A k u w ∧ StepIn G A w v

private def ConnIn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ReachIn G A u v

private lemma reachIn_symm {G : SimpleGraph V} {A : Finset V} {u v : V}
    (h : ReachIn G A u v) : ReachIn G A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private lemma reachIn_mono {G : SimpleGraph V} {A B : Finset V} (hAB : A ⊆ B) {u v : V}
    (h : ReachIn G A u v) : ReachIn G B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.tail ⟨hAB hstep.1, hAB hstep.2.1, hstep.2.2⟩

private lemma reachIn_iff_exists_reachInN {G : SimpleGraph V} {A : Finset V} {u v : V} :
    ReachIn G A u v ↔ ∃ k, ReachInN G A k u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, hk, hstep⟩
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero => rw [hk]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      obtain ⟨w, hw, hstep⟩ := hk
      exact (ih hw).tail hstep

private lemma reachInN_trans {G : SimpleGraph V} {A : Finset V} {k₁ k₂ : ℕ} {u w v : V}
    (h1 : ReachInN G A k₁ u w) (h2 : ReachInN G A k₂ w v) :
    ReachInN G A (k₁ + k₂) u v := by
  induction k₂ generalizing v with
  | zero => rw [← h2]; exact h1
  | succ k₂ ih =>
    obtain ⟨z, hz, hstep⟩ := h2
    exact ⟨z, ih hz, hstep⟩

private lemma reachInN_symm {G : SimpleGraph V} {A : Finset V} {k : ℕ} {u v : V}
    (h : ReachInN G A k u v) : ReachInN G A k v u := by
  induction k generalizing v with
  | zero => exact h.symm
  | succ k ih =>
    obtain ⟨w, hw, hstep⟩ := h
    have h1 : ReachInN G A 1 v w := ⟨v, rfl, hstep.2.1, hstep.1, hstep.2.2.symm⟩
    have h2 : ReachInN G A k w u := ih hw
    simpa [Nat.add_comm] using reachInN_trans h1 h2

variable [DecidableEq V]

private lemma reachIn_avoid_component {G : SimpleGraph V} {A C₀ : Finset V} {b₀ : V}
    (hclosed : ∀ x ∈ C₀, ∀ y ∈ A, G.Adj x y → y ∈ C₀ ∨ y = b₀)
    (hb0A : b₀ ∈ A) (hb0C : b₀ ∉ C₀) :
    ∀ k : ℕ, ∀ u v, u ∈ A → v ∈ A → u ∉ C₀ → v ∉ C₀ →
      ReachInN G A k u v → ReachIn G (A \ C₀) u v := by
  have hprefix : ∀ k : ℕ, ∀ u v, u ∈ A → u ∉ C₀ →
      ReachInN G A k u v →
      (v ∉ C₀ ∧ ReachIn G (A \ C₀) u v) ∨ ReachIn G (A \ C₀) u b₀ := by
    intro k
    induction k with
    | zero =>
      intro u v hu huC h0
      subst h0
      exact Or.inl ⟨huC, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro u v hu huC ⟨w, hw, hstep⟩
      rcases ih u w hu huC hw with ⟨hwC, hreach⟩ | hb0
      · by_cases hvC : v ∈ C₀
        · have hwb : w = b₀ := by
            rcases hclosed v hvC w hstep.1 hstep.2.2.symm with hw' | hw'
            · exact absurd hw' hwC
            · exact hw'
          subst hwb
          exact Or.inr hreach
        · exact Or.inl ⟨hvC, hreach.tail
            ⟨Finset.mem_sdiff.mpr ⟨hstep.1, hwC⟩,
             Finset.mem_sdiff.mpr ⟨hstep.2.1, hvC⟩, hstep.2.2⟩⟩
      · exact Or.inr hb0
  intro k u v hu hv huC hvC hwalk
  rcases hprefix k u v hu huC hwalk with ⟨_, hreach⟩ | hub
  · exact hreach
  · rcases hprefix k v u hv hvC (reachInN_symm hwalk) with ⟨_, hreach⟩ | hvb
    · exact reachIn_symm hreach
    · exact hub.trans (reachIn_symm hvb)

private lemma exists_noncut_of_connIn {G : SimpleGraph V} {A : Finset V} {r : V}
    (hconn : ConnIn G A) (hr : r ∈ A) (hcard : 2 ≤ A.card) :
    ∃ u ∈ A.erase r, ConnIn G (A.erase u) ∧ ∃ w ∈ A.erase u, G.Adj u w := by
  have hex : ∀ v ∈ A, ∃ k, ReachInN G A k r v := fun v hv =>
    reachIn_iff_exists_reachInN.mp (hconn r hr v hv)
  let dist : V → ℕ := fun v =>
    if hv : v ∈ A then Nat.find (hex v hv) else 0
  have hdist_spec : ∀ v (hv : v ∈ A), ReachInN G A (dist v) r v := by
    intro v hv; simp only [dist, hv, ↓reduceDIte]; exact Nat.find_spec (hex v hv)
  have hdist_min : ∀ v (hv : v ∈ A) k, ReachInN G A k r v → dist v ≤ k := by
    intro v hv k hk; simp only [dist, hv, ↓reduceDIte]; exact Nat.find_min' (hex v hv) hk
  have hne_er : (A.erase r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 : (A.erase r).card = 0 := by rw [he]; rfl
    rw [Finset.card_erase_of_mem hr] at h1
    omega
  obtain ⟨u, hu_er, humax⟩ := Finset.exists_max_image (A.erase r) dist hne_er
  have huA : u ∈ A := Finset.mem_of_mem_erase hu_er
  have hur : u ≠ r := (Finset.mem_erase.mp hu_er).1
  have hdist_pos : 0 < dist u := by
    by_contra h0
    have hd0 : dist u = 0 := by omega
    have hru := hdist_spec u huA
    rw [hd0] at hru
    exact hur hru.symm
  have hu_le_all : ∀ w ∈ A, dist w ≤ dist u := by
    intro w hw
    by_cases hwr : w = r
    · rw [hwr]
      have hd : dist r = 0 := Nat.eq_zero_of_le_zero (hdist_min r hr 0 rfl)
      omega
    · exact humax w (Finset.mem_erase.mpr ⟨hwr, hw⟩)
  have hreach_er : ∀ k : ℕ, ∀ w ∈ A.erase u,
      ReachInN G A k r w → k ≤ dist u → ReachIn G (A.erase u) r w := by
    intro k
    induction k with
    | zero =>
      intro w _ h0 _
      rw [h0]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro w hw ⟨p, hp, hstep⟩ hkle
      have hpA : p ∈ A := hstep.1
      have hpu : p ≠ u := by
        intro hpeq
        rw [hpeq] at hp
        have hdu : dist u ≤ k := hdist_min u huA k hp
        omega
      have hp_er : p ∈ A.erase u := Finset.mem_erase.mpr ⟨hpu, hpA⟩
      exact (ih p hp_er hp (by omega)).tail ⟨hp_er, hw, hstep.2.2⟩
  have hconn_er : ConnIn G (A.erase u) := by
    intro v₁ hv₁ v₂ hv₂
    have hr1 := hreach_er (dist v₁) v₁ hv₁ (hdist_spec v₁ (Finset.mem_of_mem_erase hv₁))
      (hu_le_all v₁ (Finset.mem_of_mem_erase hv₁))
    have hr2 := hreach_er (dist v₂) v₂ hv₂ (hdist_spec v₂ (Finset.mem_of_mem_erase hv₂))
      (hu_le_all v₂ (Finset.mem_of_mem_erase hv₂))
    exact (reachIn_symm hr1).trans hr2
  have hspec_u := hdist_spec u huA
  cases hdu : dist u with
  | zero => omega
  | succ k =>
    rw [hdu] at hspec_u
    obtain ⟨w, _, hstep⟩ := hspec_u
    exact ⟨u, hu_er, hconn_er, w, Finset.mem_erase.mpr ⟨G.ne_of_adj hstep.2.2, hstep.1⟩,
      hstep.2.2.symm⟩

private def ProperOn (G : SimpleGraph V) (S : Finset V) (c : V → Fin 4) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

variable [Fintype V]

private lemma greedy_color_except_root (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ 4) :
    ∀ n : ℕ, ∀ (A S : Finset V) (r : V) (c₀ : V → Fin 4),
      A.card = n → r ∈ A → ConnIn G A → Disjoint S A →
      ProperOn G S c₀ →
      ∃ c : V → Fin 4, (∀ v ∈ S, c v = c₀ v) ∧ ProperOn G ((S ∪ A).erase r) c := by
  intro n
  induction n with
  | zero =>
    intro A _ r _ hcard hr
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ n ih =>
    intro A S r c₀ hcard hr hconn hdisj hprop
    by_cases hn : n = 0
    · have hA1 : A = {r} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
        have hrx : r = x := Finset.mem_singleton.mp (hx ▸ hr)
        rw [hx, hrx]
      subst hA1
      refine ⟨c₀, fun _ _ => rfl, ?_⟩
      have heq : (S ∪ {r}).erase r = S := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hvr, hvS | rfl⟩
          · exact hvS
          · exact absurd rfl hvr
        · intro hvS
          exact ⟨fun hvr => Finset.disjoint_left.mp hdisj (hvr ▸ hvS) (Finset.mem_singleton_self r),
            Or.inl hvS⟩
      rw [heq]
      exact hprop
    · obtain ⟨u, hu_er, hconn_er, w, hw_er, huw⟩ :=
        exists_noncut_of_connIn hconn hr (by omega)
      have huA : u ∈ A := Finset.mem_of_mem_erase hu_er
      have hur : u ≠ r := (Finset.mem_erase.mp hu_er).1
      have huS : u ∉ S := fun h => Finset.disjoint_left.mp hdisj h huA
      have hwA : w ∈ A := Finset.mem_of_mem_erase hw_er
      have hwS : w ∉ S := fun h => Finset.disjoint_left.mp hdisj h hwA
      have hnb_lt : ((G.neighborFinset u ∩ S).image c₀).card < 4 := by
        have hsub : G.neighborFinset u ∩ S ⊆ (G.neighborFinset u).erase w := by
          intro z hz
          rw [Finset.mem_inter] at hz
          refine Finset.mem_erase.mpr ⟨?_, hz.1⟩
          intro hzw; exact hwS (hzw ▸ hz.2)
        have hw_nb : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr huw
        have h1 : (G.neighborFinset u ∩ S).card ≤ 3 := by
          have hc1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hw_nb] at hc1
          have hdu := hdeg u
          omega
        exact lt_of_le_of_lt Finset.card_image_le (by omega)
      have hfree : ((Finset.univ : Finset (Fin 4)) \ (G.neighborFinset u ∩ S).image c₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have hsub : (Finset.univ : Finset (Fin 4)) ⊆ (G.neighborFinset u ∩ S).image c₀ :=
          Finset.sdiff_eq_empty_iff_subset.mp he
        have h4 : 4 ≤ ((G.neighborFinset u ∩ S).image c₀).card := by
          simpa using Finset.card_le_card hsub
        omega
      obtain ⟨col, hcol⟩ := hfree
      have hcol_not : col ∉ (G.neighborFinset u ∩ S).image c₀ := (Finset.mem_sdiff.mp hcol).2
      let c₁ : V → Fin 4 := Function.update c₀ u col
      have hprop1 : ProperOn G (insert u S) c₁ := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxu | hxS <;>
        rcases Finset.mem_insert.mp hy with hyu | hyS
        · rw [hxu, hyu] at hxy
          exact absurd hxy (G.loopless.irrefl u)
        · have hyu : y ≠ u := fun h => huS (h ▸ hyS)
          rw [hxu] at hxy ⊢
          simp only [c₁, Function.update_self, Function.update_of_ne hyu]
          intro heq
          apply hcol_not
          exact Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G u y).mpr hxy, hyS⟩, heq.symm⟩
        · have hxu : x ≠ u := fun h => huS (h ▸ hxS)
          rw [hyu] at hxy ⊢
          simp only [c₁, Function.update_self, Function.update_of_ne hxu]
          intro heq
          apply hcol_not
          exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hxy.symm, hxS⟩, heq⟩
        · have hxu : x ≠ u := fun h => huS (h ▸ hxS)
          have hyu : y ≠ u := fun h => huS (h ▸ hyS)
          simp only [c₁, Function.update_of_ne hxu, Function.update_of_ne hyu]
          exact hprop x hxS y hyS hxy
      have hcard_er : (A.erase u).card = n := by
        rw [Finset.card_erase_of_mem huA]; omega
      have hr_er : r ∈ A.erase u := Finset.mem_erase.mpr ⟨hur.symm, hr⟩
      have hdisj1 : Disjoint (insert u S) (A.erase u) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_insert.mp hz1 with rfl | hzS
        · exact (Finset.mem_erase.mp hz2).1 rfl
        · exact Finset.disjoint_left.mp hdisj hzS (Finset.mem_of_mem_erase hz2)
      obtain ⟨c, hc_agree, hc_prop⟩ := ih (A.erase u) (insert u S) r c₁
        hcard_er hr_er hconn_er hdisj1 hprop1
      refine ⟨c, ?_, ?_⟩
      · intro v hvS
        have hvu : v ≠ u := fun h => huS (h ▸ hvS)
        rw [hc_agree v (Finset.mem_insert_of_mem hvS)]
        simp [c₁, hvu]
      · have hunion : (insert u S ∪ A.erase u) = S ∪ A := by
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hzu : z = u
          · subst hzu; simp [huA]
          · tauto
        rwa [hunion] at hc_prop

private lemma color_root_free {G : SimpleGraph V} {C : Finset V} {r : V} {c : V → Fin 4}
    (hr : r ∈ C) (hprop : ProperOn G (C.erase r) c)
    (hlt : ((G.neighborFinset r ∩ C.erase r).image c).card < 4) :
    ∃ c' : V → Fin 4, ProperOn G C c' := by
  have hfree : ((Finset.univ : Finset (Fin 4)) \ (G.neighborFinset r ∩ C.erase r).image c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h4 : 4 ≤ ((G.neighborFinset r ∩ C.erase r).image c).card := by
      simpa using Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)
    omega
  obtain ⟨col, hcol⟩ := hfree
  have hcol_not : col ∉ (G.neighborFinset r ∩ C.erase r).image c := (Finset.mem_sdiff.mp hcol).2
  refine ⟨Function.update c r col, ?_⟩
  intro x hx y hy hxy
  by_cases hxr : x = r
  · subst hxr
    have hyr : y ≠ x := G.ne_of_adj hxy.symm
    simp only [Function.update_self, Function.update_of_ne hyr]
    intro heq
    exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G x y).mpr hxy, Finset.mem_erase.mpr ⟨hyr, hy⟩⟩, heq.symm⟩)
  · by_cases hyr : y = r
    · subst hyr
      simp only [Function.update_self, Function.update_of_ne hxr]
      intro heq
      exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm, Finset.mem_erase.mpr ⟨hxr, hx⟩⟩, heq⟩)
    · simp only [Function.update_of_ne hxr, Function.update_of_ne hyr]
      exact hprop x (Finset.mem_erase.mpr ⟨hxr, hx⟩) y (Finset.mem_erase.mpr ⟨hyr, hy⟩) hxy

private lemma colorable_of_deg_lt_four {G : SimpleGraph V} {C : Finset V} {r : V}
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ 4)
    (hconn : ConnIn G C) (hr : r ∈ C) (hrdeg : (G.neighborFinset r ∩ C).card ≤ 3) :
    ∃ c : V → Fin 4, ProperOn G C c := by
  obtain ⟨c, _, hc_prop⟩ := greedy_color_except_root G hdeg C.card C ∅ r (fun _ => 0)
    rfl hr hconn (Finset.disjoint_empty_left C) (fun _ h => absurd h (Finset.notMem_empty _))
  rw [Finset.empty_union] at hc_prop
  refine color_root_free hr hc_prop ?_
  have hsub : G.neighborFinset r ∩ C.erase r ⊆ G.neighborFinset r ∩ C :=
    Finset.inter_subset_inter_left (Finset.erase_subset r C)
  exact lt_of_le_of_lt Finset.card_image_le (by have := Finset.card_le_card hsub; omega)

private lemma colorable_of_cherry {G : SimpleGraph V} {C : Finset V} {x y z : V}
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ 4)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hyz : y ≠ z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hconn : ConnIn G ((C.erase y).erase z)) :
    ∃ c : V → Fin 4, ProperOn G C c := by
  let S : Finset V := {y, z}
  let A : Finset V := (C.erase y).erase z
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxz_ne : x ≠ z := G.ne_of_adj hxz
  have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hxz_ne, Finset.mem_erase.mpr ⟨hxy_ne, hx⟩⟩
  have hdisj : Disjoint S A := by
    rw [Finset.disjoint_left]
    intro v hvS hvA
    rcases Finset.mem_insert.mp hvS with rfl | hvz
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvA)).1 rfl
    · rw [Finset.mem_singleton.mp hvz] at hvA
      exact (Finset.mem_erase.mp hvA).1 rfl
  have hpropS : ProperOn G S (fun _ => 0) := by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | huz <;>
    rcases Finset.mem_insert.mp hv with rfl | hvz
    · exact absurd huv (G.loopless.irrefl _)
    · rw [Finset.mem_singleton.mp hvz] at huv; exact absurd huv hnyz
    · rw [Finset.mem_singleton.mp huz] at huv; exact absurd huv.symm hnyz
    · rw [Finset.mem_singleton.mp huz, Finset.mem_singleton.mp hvz] at huv
      exact absurd huv (G.loopless.irrefl z)
  obtain ⟨c, hc_agree, hc_prop⟩ :=
    greedy_color_except_root G hdeg A.card A S x (fun _ => 0) rfl hxA hconn hdisj hpropS
  have hunion : S ∪ A = C := by
    ext v
    simp only [S, A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ((rfl | rfl) | ⟨_, _, hv⟩)
      · exact hy
      · exact hz
      · exact hv
    · intro hv
      by_cases hvz : v = z
      · exact Or.inl (Or.inr hvz)
      · by_cases hvy : v = y
        · exact Or.inl (Or.inl hvy)
        · exact Or.inr ⟨hvz, hvy, hv⟩
  rw [hunion] at hc_prop
  refine color_root_free hx hc_prop ?_
  have hcy : c y = 0 := hc_agree y (Finset.mem_insert_self y {z})
  have hcz : c z = 0 := hc_agree z (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have hy_mem : y ∈ G.neighborFinset x ∩ C.erase x :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x y).mpr hxy,
      Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩⟩
  have hz_mem : z ∈ G.neighborFinset x ∩ C.erase x :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr hxz,
      Finset.mem_erase.mpr ⟨hxz_ne.symm, hz⟩⟩
  have himg_sub : (G.neighborFinset x ∩ C.erase x).image c ⊆
      ((G.neighborFinset x ∩ C.erase x).erase z).image c := by
    intro col hcol
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hcol
    by_cases hvz : v = z
    · subst hvz
      refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyz, hy_mem⟩, ?_⟩
      rw [hcy, hcz]
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvz, hv⟩, rfl⟩
  have hcard_le : ((G.neighborFinset x ∩ C.erase x).erase z).card ≤ 3 := by
    rw [Finset.card_erase_of_mem hz_mem]
    have hle : (G.neighborFinset x ∩ C.erase x).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hdeg x)
    have hpos : 0 < (G.neighborFinset x ∩ C.erase x).card := Finset.card_pos.mpr ⟨z, hz_mem⟩
    omega
  exact lt_of_le_of_lt ((Finset.card_le_card himg_sub).trans Finset.card_image_le) (by omega)

private lemma exists_cherry_of_two_connected {G : SimpleGraph V} {C : Finset V}
    (hreg : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 4)
    (h2conn : ∀ a ∈ C, ConnIn G (C.erase a))
    (hnotK : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ ¬ G.Adj u v) :
    ∃ x y z, x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ y ≠ z ∧
      G.Adj x y ∧ G.Adj x z ∧ ¬ G.Adj y z ∧ ConnIn G ((C.erase y).erase z) := by
  have hconn : ConnIn G C := by
    obtain ⟨u0, hu0, v0, hv0, huv0, _⟩ := hnotK
    intro x hx y hy
    by_cases hxu : x = u0
    · subst hxu
      have h1 := h2conn v0 hv0
      by_cases hyv : y = v0
      · subst hyv
        have hnb : (G.neighborFinset x ∩ C).Nonempty := Finset.card_pos.mp (by rw [hreg x hx]; omega)
        obtain ⟨w, hw⟩ := hnb
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        have hwx : w ≠ x := G.ne_of_adj hw.1.symm
        have h2 := reachIn_mono (Finset.erase_subset x C) (h2conn x hx w (Finset.mem_erase.mpr ⟨hwx, hw.2⟩) y (Finset.mem_erase.mpr ⟨huv0.symm, hv0⟩))
        exact Relation.ReflTransGen.head ⟨hx, hw.2, hw.1⟩ h2
      · exact reachIn_mono (Finset.erase_subset v0 C)
          (h1 x (Finset.mem_erase.mpr ⟨huv0, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩))
    · by_cases hyu : y = u0
      · subst hyu
        have h1 := h2conn v0 hv0
        by_cases hxv : x = v0
        · subst hxv
          have hnb : (G.neighborFinset y ∩ C).Nonempty := Finset.card_pos.mp (by rw [hreg y hy]; omega)
          obtain ⟨w, hw⟩ := hnb
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
          have hwy : w ≠ y := G.ne_of_adj hw.1.symm
          have h2 := reachIn_mono (Finset.erase_subset y C)
            (h2conn y hy w (Finset.mem_erase.mpr ⟨hwy, hw.2⟩) x (Finset.mem_erase.mpr ⟨huv0.symm, hx⟩))
          exact reachIn_symm (Relation.ReflTransGen.head ⟨hy, hw.2, hw.1⟩ h2)
        · exact reachIn_mono (Finset.erase_subset v0 C)
            (h1 x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨huv0, hy⟩))
      · exact reachIn_mono (Finset.erase_subset u0 C)
          (h2conn u0 hu0 x (Finset.mem_erase.mpr ⟨hxu, hx⟩) y (Finset.mem_erase.mpr ⟨hyu, hy⟩))
  by_cases h3conn : ∀ a ∈ C, ∀ b ∈ C, ConnIn G ((C.erase a).erase b)
  · -- Subcase 1: 3-connected; take a shortest path between two non-adjacent vertices
    obtain ⟨u, hu, v, hv, huv, hnuv⟩ := hnotK
    have hex : ∃ k, ReachInN G C k u v := reachIn_iff_exists_reachInN.mp (hconn u hu v hv)
    let k := Nat.find hex
    have hk : ReachInN G C k u v := Nat.find_spec hex
    have hk2 : 2 ≤ k := by
      cases hk0 : k with
      | zero => rw [hk0] at hk; exact absurd hk huv
      | succ k1 =>
        cases hk1' : k1 with
        | zero =>
          rw [hk0, hk1'] at hk
          obtain ⟨w, hw, hstep⟩ := hk
          rw [← hw] at hstep
          exact absurd hstep.2.2 hnuv
        | succ k2 => omega
    -- Walk backwards to get first two edges p0 = u - p1 - p2 on shortest walk of length k
    have hsplit : ∀ m : ℕ, ∀ w, ReachInN G C (m + 2) u w →
        (∀ m' < m + 2, ¬ ReachInN G C m' u w) →
        ∃ x z, x ∈ C ∧ z ∈ C ∧ u ≠ z ∧ G.Adj x u ∧ G.Adj x z ∧ ¬ G.Adj u z := by
      intro m
      induction m with
      | zero =>
        intro w ⟨x, ⟨u', hu', hux⟩, hxw⟩ hmin
        rw [← hu'] at hux
        have huz : u ≠ w := fun h => hmin 0 (by omega) h
        have hn : ¬ G.Adj u w := fun hadj =>
          hmin 1 (by omega) ⟨u, rfl, hux.1, hxw.2.1, hadj⟩
        exact ⟨x, w, hux.2.1, hxw.2.1, huz, hux.2.2.symm, hxw.2.2, hn⟩
      | succ m ih =>
        intro w ⟨w', hw', hstep⟩ hmin
        refine ih w' hw' fun m' hm' hshort => ?_
        exact hmin (m' + 1) (by omega) ⟨w', hshort, hstep⟩
    have hk_eq : k = (k - 2) + 2 := by omega
    rw [hk_eq] at hk
    obtain ⟨x, z, hxC, hzC, huz, hxu, hxz, hnuz⟩ :=
      hsplit (k - 2) v hk fun m' hm' => Nat.find_min hex (by omega)
    exact ⟨x, u, z, hxC, hu, hzC, huz, hxu, hxz, hnuz, h3conn u hu z hzC⟩
  · -- Subcase 2: some 2-cut {a, b} disconnects C
    push Not at h3conn
    obtain ⟨a, haC, b_init, hb_init, hdisc⟩ := h3conn
    have comp_of : ∀ (b : V) (w : V), b ∈ C → w ∈ (C.erase a).erase b →
        let K := ((C.erase a).erase b).filter (ReachIn G ((C.erase a).erase b) w)
        w ∈ K ∧ K ⊆ (C.erase a).erase b ∧ ConnIn G K ∧
        (∀ x ∈ K, ∀ y ∈ C.erase a, G.Adj x y → y ∈ K ∨ y = b) := by
      intro b w hbC hw
      dsimp only
      set A := (C.erase a).erase b
      set K := A.filter (ReachIn G A w)
      have hwK : w ∈ K := Finset.mem_filter.mpr ⟨hw, Relation.ReflTransGen.refl⟩
      have hKA : K ⊆ A := Finset.filter_subset _ A
      have hconnK : ConnIn G K := by
        intro x hx y hy
        have hwx : ReachIn G A w x := (Finset.mem_filter.mp hx).2
        have hwy : ReachIn G A w y := (Finset.mem_filter.mp hy).2
        have hstep_in_K : ∀ {p q}, ReachIn G A w p → ReachIn G A p q → ReachIn G K p q := by
          intro p q hwp hpq
          induction hpq with
          | refl => exact Relation.ReflTransGen.refl
          | @tail r s hpr hrs ih =>
            have hwr : ReachIn G A w r := hwp.trans hpr
            have hws : ReachIn G A w s := hwr.tail hrs
            exact ih.tail ⟨Finset.mem_filter.mpr ⟨hrs.1, hwr⟩,
              Finset.mem_filter.mpr ⟨hrs.2.1, hws⟩, hrs.2.2⟩
        have h1 := hstep_in_K Relation.ReflTransGen.refl hwx
        have h2 := hstep_in_K Relation.ReflTransGen.refl hwy
        exact (reachIn_symm h1).trans h2
      have hclosed : ∀ x ∈ K, ∀ y ∈ C.erase a, G.Adj x y → y ∈ K ∨ y = b := by
        intro x hx y hy hxy
        by_cases hyb : y = b
        · exact Or.inr hyb
        · left
          have hyA : y ∈ A := Finset.mem_erase.mpr ⟨hyb, hy⟩
          have hxA : x ∈ A := hKA hx
          have hwx : ReachIn G A w x := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨hyA, hwx.tail ⟨hxA, hyA, hxy⟩⟩
      exact ⟨hwK, hKA, hconnK, hclosed⟩
    -- Neighbor of `a` exists in every closed nonempty component K of C \ {a, b}
    have exists_adj_a : ∀ (b : V) (K : Finset V), b ∈ C → b ≠ a → K.Nonempty →
        K ⊆ (C.erase a).erase b →
        (∀ x ∈ K, ∀ y ∈ C.erase a, G.Adj x y → y ∈ K ∨ y = b) →
        ∃ y ∈ K, G.Adj a y := by
      intro b K hbC hba hKne hKsub hclosed
      by_contra hno
      push Not at hno
      -- Then K is closed in C \ {b}, contradicting h2conn b hbC since a ∈ C \ {b} \ K!
      obtain ⟨w, hwK⟩ := hKne
      have ha_er : a ∈ C.erase b := Finset.mem_erase.mpr ⟨hba.symm, haC⟩
      have hw_er : w ∈ C.erase b := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (hKsub hwK)).1,
         Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hKsub hwK))⟩
      have hreach : ReachIn G (C.erase b) w a := h2conn b hbC w hw_er a ha_er
      have hstay : ∀ {v}, ReachIn G (C.erase b) w v → v ∈ K := by
        intro v hv
        induction hv with
        | refl => exact hwK
        | @tail p q _ hpq ih =>
          have hqa : q ≠ a := fun h => hno p ih (h ▸ hpq.2.2.symm)
          have hqb : q ≠ b := (Finset.mem_erase.mp hpq.2.1).1
          have hqCa : q ∈ C.erase a := Finset.mem_erase.mpr ⟨hqa, Finset.mem_of_mem_erase hpq.2.1⟩
          rcases hclosed p ih q hqCa hpq.2.2 with hqK | hqb'
          · exact hqK
          · exact absurd hqb' hqb
      have haK : a ∈ K := hstay hreach
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hKsub haK))).1 rfl
    -- Valid strict cut-component predicate for a given b
    let IsCutComp (b : V) (K : Finset V) : Prop :=
      b ∈ C ∧ b ≠ a ∧ K.Nonempty ∧ K ⊂ (C.erase a).erase b ∧ ConnIn G K ∧
      (∀ x ∈ K, ∀ y ∈ C.erase a, G.Adj x y → y ∈ K ∨ y = b)
    have hex_cut : ∃ m : ℕ, ∃ b K, IsCutComp b K ∧ K.card = m := by
      unfold ConnIn at hdisc
      push Not at hdisc
      obtain ⟨u, hu, v, hv, hnuv⟩ := hdisc
      have hba : b_init ≠ a := by
        intro heq; subst heq
        have h1 := h2conn b_init hb_init
        rw [Finset.erase_idem] at hnuv hu hv
        exact hnuv (h1 u hu v hv)
      obtain ⟨huK, hKsub, hKconn, hKclosed⟩ := comp_of b_init u hb_init hu
      set K := ((C.erase a).erase b_init).filter (ReachIn G ((C.erase a).erase b_init) u)
      have hv_notK : v ∉ K := fun h => hnuv (Finset.mem_filter.mp h).2
      have hKssub : K ⊂ (C.erase a).erase b_init :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hKsub, fun heq => hv_notK (heq ▸ hv)⟩
      exact ⟨K.card, b_init, K, ⟨hb_init, hba, ⟨u, huK⟩, hKssub, hKconn, hKclosed⟩, rfl⟩
    let m₀ := Nat.find hex_cut
    obtain ⟨b₀, C₀, hC₀_cut, hC₀_card⟩ := Nat.find_spec hex_cut
    rcases hC₀_cut with ⟨hb0C, hb0a, hC0ne, hC0ssub, hC0conn, hC0closed⟩
    have hC0sub : C₀ ⊆ (C.erase a).erase b₀ := hC0ssub.subset
    -- Second minimal component D₁ inside (C \ {a, b₀}) \ C₀ with b₁ ∉ C₀
    let IsDisjComp (b : V) (D : Finset V) : Prop :=
      b ∈ C ∧ b ≠ a ∧ b ∉ C₀ ∧ D.Nonempty ∧ D ⊆ ((C.erase a).erase b₀) \ C₀ ∧
      D ⊆ (C.erase a).erase b ∧ ConnIn G D ∧
      (∀ x ∈ D, ∀ y ∈ C.erase a, G.Adj x y → y ∈ D ∨ y = b)
    have hex_disj : ∃ m : ℕ, ∃ b D, IsDisjComp b D ∧ D.card = m := by
      obtain ⟨v0, hv0A, hv0notC0⟩ := Finset.exists_of_ssubset hC0ssub
      obtain ⟨hv0D, hDsub, hDconn, hDclosed⟩ := comp_of b₀ v0 hb0C hv0A
      set D := ((C.erase a).erase b₀).filter (ReachIn G ((C.erase a).erase b₀) v0)
      have hDdisj : D ⊆ ((C.erase a).erase b₀) \ C₀ := by
        intro x hxD
        refine Finset.mem_sdiff.mpr ⟨hDsub hxD, fun hxC0 => ?_⟩
        have hreach : ReachIn G ((C.erase a).erase b₀) x v0 :=
          reachIn_symm (Finset.mem_filter.mp hxD).2
        have hstay : ∀ {q}, ReachIn G ((C.erase a).erase b₀) x q → q ∈ C₀ := by
          intro q hq
          induction hq with
          | refl => exact hxC0
          | @tail p r _ hpr ih =>
            have hrb : r ≠ b₀ := (Finset.mem_erase.mp hpr.2.1).1
            have hrCa : r ∈ C.erase a := Finset.mem_of_mem_erase hpr.2.1
            rcases hC0closed p ih r hrCa hpr.2.2 with hrC0 | hrb'
            · exact hrC0
            · exact absurd hrb' hrb
        exact hv0notC0 (hstay hreach)
      have hb0_notC0 : b₀ ∉ C₀ := fun h => (Finset.mem_erase.mp (hC0sub h)).1 rfl
      exact ⟨D.card, b₀, D,
        ⟨hb0C, hb0a, hb0_notC0, ⟨v0, hv0D⟩, hDdisj, hDsub, hDconn, hDclosed⟩, rfl⟩
    let m₁ := Nat.find hex_disj
    obtain ⟨b₁, D₁, hD₁_cut, hD₁_card⟩ := Nat.find_spec hex_disj
    rcases hD₁_cut with ⟨hb1C, hb1a, hb1_notC0, hD1ne, hD1_in_rest, hD1sub, hD1conn, hD1closed⟩
    -- Pick neighbors y ∈ C₀ and z ∈ D₁ of a
    obtain ⟨y, hyC0, hay⟩ := exists_adj_a b₀ C₀ hb0C hb0a hC0ne hC0sub hC0closed
    obtain ⟨z, hzD1, haz⟩ := exists_adj_a b₁ D₁ hb1C hb1a hD1ne hD1sub hD1closed
    have hyA0 : y ∈ (C.erase a).erase b₀ := hC0sub hyC0
    have hz_rest : z ∈ ((C.erase a).erase b₀) \ C₀ := hD1_in_rest hzD1
    have hyC : y ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyA0)
    have hzC : z ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz_rest).1)
    have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hz_rest).2 (h ▸ hyC0)
    have hnyz : ¬ G.Adj y z := by
      intro hadj
      rcases hC0closed y hyC0 z (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz_rest).1) hadj with
        hzC0 | hzb0
      · exact (Finset.mem_sdiff.mp hz_rest).2 hzC0
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz_rest).1).1 hzb0
    have hb0_notC0 : b₀ ∉ C₀ := fun h => (Finset.mem_erase.mp (hC0sub h)).1 rfl
    have hb1_notD1 : b₁ ∉ D₁ := fun h => (Finset.mem_erase.mp (hD1sub h)).1 rfl
    have hy_notD1 : y ∉ D₁ := fun h => (Finset.mem_sdiff.mp (hD1_in_rest h)).2 hyC0
    have hz_notC0 : z ∉ C₀ := (Finset.mem_sdiff.mp hz_rest).2
    have hya : y ≠ a := G.ne_of_adj hay.symm
    have hza : z ≠ a := G.ne_of_adj haz.symm
    have hyb0 : y ≠ b₀ := (Finset.mem_erase.mp hyA0).1
    have hzb1 : z ≠ b₁ := (Finset.mem_erase.mp (hD1sub hzD1)).1
    have hzb0 : z ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz_rest).1).1
    -- Every u ∈ C₀ \ {y} reaches b₀ inside (C \ {a, y, z})
    have hC0_to_b0 : ∀ u ∈ C₀.erase y, ReachIn G (((C.erase y).erase z).erase a) u b₀ := by
      intro u hu
      have huC0 : u ∈ C₀ := Finset.mem_of_mem_erase hu
      have huy : u ≠ y := (Finset.mem_erase.mp hu).1
      have hu_er_ay : u ∈ (C.erase a).erase y :=
        Finset.mem_erase.mpr ⟨huy, Finset.mem_of_mem_erase (hC0sub huC0)⟩
      obtain ⟨huK, hKsub, hKconn, hKclosed⟩ := comp_of y u hyC hu_er_ay
      set K := ((C.erase a).erase y).filter (ReachIn G ((C.erase a).erase y) u)
      -- b₀ must be in K, else K ⊆ C₀.erase y contradicts minimality of C₀!
      have hb0_in_K : b₀ ∈ K := by
        by_contra hb0K
        have hK_in_C0 : K ⊆ C₀.erase y := by
          intro w hwK
          have hreach : ReachIn G ((C.erase a).erase y) u w := (Finset.mem_filter.mp hwK).2
          have hstay : ∀ {q}, ReachIn G ((C.erase a).erase y) u q → q ∈ K → q ∈ C₀.erase y := by
            intro q hq hqK
            induction hq with
            | refl => exact hu
            | @tail p r hup hpr ih =>
              have hpK : p ∈ K := Finset.mem_filter.mpr ⟨hpr.1, hup⟩
              have hpC0 : p ∈ C₀ := Finset.mem_of_mem_erase (ih hpK)
              have hrCa : r ∈ C.erase a := Finset.mem_of_mem_erase hpr.2.1
              have hry : r ≠ y := (Finset.mem_erase.mp hpr.2.1).1
              rcases hC0closed p hpC0 r hrCa hpr.2.2 with hrC0 | hrb0
              · exact Finset.mem_erase.mpr ⟨hry, hrC0⟩
              · exact absurd (hrb0 ▸ hqK) hb0K
          exact hstay hreach hwK
        have hKcard : K.card < m₀ := by
          have hle := Finset.card_le_card hK_in_C0
          rw [Finset.card_erase_of_mem hyC0, hC₀_card] at hle
          have hpos : 0 < C₀.card := Finset.card_pos.mpr ⟨y, hyC0⟩
          omega
        have hb0_er : b₀ ∈ (C.erase a).erase y :=
          Finset.mem_erase.mpr ⟨hyb0.symm, Finset.mem_erase.mpr ⟨hb0a, hb0C⟩⟩
        have hKssub : K ⊂ (C.erase a).erase y :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hKsub, fun heq => hb0K (heq ▸ hb0_er)⟩
        exact Nat.find_min hex_cut hKcard ⟨y, K, ⟨hyC, hya, ⟨u, huK⟩, hKssub, hKconn, hKclosed⟩, rfl⟩
      -- Walk inside K from u to b₀, cutting at first visit to b₀ so all prior vertices lie in C₀ \ {y} (disjoint from z!)
      have hreach_b0 : ReachIn G ((C.erase a).erase y) u b₀ := (Finset.mem_filter.mp hb0_in_K).2
      obtain ⟨len, hwalk⟩ := reachIn_iff_exists_reachInN.mp hreach_b0
      -- Use reachIn_avoid_component-like prefix up to first exit from C₀!
      have hgo : ∀ k : ℕ, ∀ w, ReachInN G ((C.erase a).erase y) k u w →
          (w ∈ C₀.erase y ∧ ReachIn G (((C.erase y).erase z).erase a) u w) ∨
          ReachIn G (((C.erase y).erase z).erase a) u b₀ := by
        intro k
        induction k with
        | zero =>
          intro w hw
          subst hw
          exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
        | succ k ih =>
          intro w ⟨p, hp, hstep⟩
          rcases ih p hp with ⟨hpC0er, hup⟩ | done
          · have hpC0 : p ∈ C₀ := Finset.mem_of_mem_erase hpC0er
            have hwCa : w ∈ C.erase a := Finset.mem_of_mem_erase hstep.2.1
            have hwy : w ≠ y := (Finset.mem_erase.mp hstep.2.1).1
            have hp_in : p ∈ ((C.erase y).erase z).erase a :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC0sub hpC0))).1,
                Finset.mem_erase.mpr ⟨fun h => hz_notC0 (h ▸ hpC0),
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hpC0er).1,
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hC0sub hpC0))⟩⟩⟩
            rcases hC0closed p hpC0 w hwCa hstep.2.2 with hwC0 | hwb0
            · have hw_in : w ∈ ((C.erase y).erase z).erase a :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwCa).1,
                  Finset.mem_erase.mpr ⟨fun h => hz_notC0 (h ▸ hwC0),
                    Finset.mem_erase.mpr ⟨hwy, Finset.mem_of_mem_erase hwCa⟩⟩⟩
              exact Or.inl ⟨Finset.mem_erase.mpr ⟨hwy, hwC0⟩, hup.tail ⟨hp_in, hw_in, hstep.2.2⟩⟩
            · rw [hwb0] at hstep
              have hb0_in : b₀ ∈ ((C.erase y).erase z).erase a :=
                Finset.mem_erase.mpr ⟨hb0a, Finset.mem_erase.mpr ⟨hzb0.symm,
                  Finset.mem_erase.mpr ⟨hyb0.symm, hb0C⟩⟩⟩
              exact Or.inr (hup.tail ⟨hp_in, hb0_in, hstep.2.2⟩)
          · exact Or.inr done
      rcases hgo len b₀ hwalk with ⟨hb0C0, _⟩ | hdone
      · exact absurd (Finset.mem_of_mem_erase hb0C0) hb0_notC0
      · exact hdone
    -- Every u ∈ D₁ \ {z} reaches b₁ inside (C \ {a, y, z})
    have hD1_to_b1 : ∀ u ∈ D₁.erase z, ReachIn G (((C.erase y).erase z).erase a) u b₁ := by
      intro u hu
      have huD1 : u ∈ D₁ := Finset.mem_of_mem_erase hu
      have huz : u ≠ z := (Finset.mem_erase.mp hu).1
      have hu_er_az : u ∈ (C.erase a).erase z :=
        Finset.mem_erase.mpr ⟨huz, Finset.mem_of_mem_erase (hD1sub huD1)⟩
      obtain ⟨huK, hKsub, hKconn, hKclosed⟩ := comp_of z u hzC hu_er_az
      set K := ((C.erase a).erase z).filter (ReachIn G ((C.erase a).erase z) u)
      have hb1_in_K : b₁ ∈ K := by
        by_contra hb1K
        have hK_in_D1 : K ⊆ D₁.erase z := by
          intro w hwK
          have hreach : ReachIn G ((C.erase a).erase z) u w := (Finset.mem_filter.mp hwK).2
          have hstay : ∀ {q}, ReachIn G ((C.erase a).erase z) u q → q ∈ K → q ∈ D₁.erase z := by
            intro q hq hqK
            induction hq with
            | refl => exact hu
            | @tail p r hup hpr ih =>
              have hpK : p ∈ K := Finset.mem_filter.mpr ⟨hpr.1, hup⟩
              have hpD1 : p ∈ D₁ := Finset.mem_of_mem_erase (ih hpK)
              have hrCa : r ∈ C.erase a := Finset.mem_of_mem_erase hpr.2.1
              have hrz : r ≠ z := (Finset.mem_erase.mp hpr.2.1).1
              rcases hD1closed p hpD1 r hrCa hpr.2.2 with hrD1 | hrb1
              · exact Finset.mem_erase.mpr ⟨hrz, hrD1⟩
              · exact absurd (hrb1 ▸ hqK) hb1K
          exact hstay hreach hwK
        have hKcard : K.card < m₁ := by
          have hle := Finset.card_le_card hK_in_D1
          rw [Finset.card_erase_of_mem hzD1, hD₁_card] at hle
          have hpos : 0 < D₁.card := Finset.card_pos.mpr ⟨z, hzD1⟩
          omega
        have hK_rest : K ⊆ ((C.erase a).erase b₀) \ C₀ :=
          hK_in_D1.trans ((Finset.erase_subset z D₁).trans hD1_in_rest)
        exact Nat.find_min hex_disj hKcard
          ⟨z, K, ⟨hzC, hza, hz_notC0, ⟨u, huK⟩, hK_rest, hKsub, hKconn, hKclosed⟩, rfl⟩
      have hreach_b1 : ReachIn G ((C.erase a).erase z) u b₁ := (Finset.mem_filter.mp hb1_in_K).2
      obtain ⟨len, hwalk⟩ := reachIn_iff_exists_reachInN.mp hreach_b1
      have hgo : ∀ k : ℕ, ∀ w, ReachInN G ((C.erase a).erase z) k u w →
          (w ∈ D₁.erase z ∧ ReachIn G (((C.erase y).erase z).erase a) u w) ∨
          ReachIn G (((C.erase y).erase z).erase a) u b₁ := by
        intro k
        induction k with
        | zero =>
          intro w hw
          subst hw
          exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
        | succ k ih =>
          intro w ⟨p, hp, hstep⟩
          rcases ih p hp with ⟨hpD1er, hup⟩ | done
          · have hpD1 : p ∈ D₁ := Finset.mem_of_mem_erase hpD1er
            have hwCa : w ∈ C.erase a := Finset.mem_of_mem_erase hstep.2.1
            have hwz : w ≠ z := (Finset.mem_erase.mp hstep.2.1).1
            have hp_in : p ∈ ((C.erase y).erase z).erase a :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (hD1sub hpD1))).1,
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hpD1er).1,
                  Finset.mem_erase.mpr ⟨fun h => hy_notD1 (h ▸ hpD1),
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hD1sub hpD1))⟩⟩⟩
            rcases hD1closed p hpD1 w hwCa hstep.2.2 with hwD1 | hwb1
            · have hw_in : w ∈ ((C.erase y).erase z).erase a :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwCa).1,
                  Finset.mem_erase.mpr ⟨hwz,
                    Finset.mem_erase.mpr ⟨fun h => hy_notD1 (h ▸ hwD1),
                      Finset.mem_of_mem_erase hwCa⟩⟩⟩
              exact Or.inl ⟨Finset.mem_erase.mpr ⟨hwz, hwD1⟩, hup.tail ⟨hp_in, hw_in, hstep.2.2⟩⟩
            · rw [hwb1] at hstep
              have hb1y : b₁ ≠ y := fun h => hb1_notC0 (h ▸ hyC0)
              have hb1_in : b₁ ∈ ((C.erase y).erase z).erase a :=
                Finset.mem_erase.mpr ⟨hb1a, Finset.mem_erase.mpr ⟨hzb1.symm,
                  Finset.mem_erase.mpr ⟨hb1y, hb1C⟩⟩⟩
              exact Or.inr (hup.tail ⟨hp_in, hb1_in, hstep.2.2⟩)
          · exact Or.inr done
      rcases hgo len b₁ hwalk with ⟨hb1D1, _⟩ | hdone
      · exact absurd (Finset.mem_of_mem_erase hb1D1) hb1_notD1
      · exact hdone
    -- Every u ∈ (C \ {a}) \ (C₀ ∪ D₁) reaches b₀ inside (C \ {a, y, z})
    have hb0Ca : b₀ ∈ C.erase a := Finset.mem_erase.mpr ⟨hb0a, hb0C⟩
    have hb1Ca : b₁ ∈ C.erase a := Finset.mem_erase.mpr ⟨hb1a, hb1C⟩
    have hb0_notD1 : b₀ ∉ D₁ := fun h =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hD1_in_rest h)).1).1 rfl
    have hrest_to_b0 : ∀ u ∈ C.erase a, u ∉ C₀ → u ∉ D₁ →
        ReachIn G (((C.erase y).erase z).erase a) u b₀ := by
      intro u huCa huC0 huD1
      obtain ⟨k1, hw1⟩ := reachIn_iff_exists_reachInN.mp (h2conn a haC u huCa b₀ hb0Ca)
      have hr1 : ReachIn G ((C.erase a) \ C₀) u b₀ :=
        reachIn_avoid_component hC0closed hb0Ca hb0_notC0 k1 u b₀ huCa hb0Ca huC0 hb0_notC0 hw1
      obtain ⟨k2, hw2⟩ := reachIn_iff_exists_reachInN.mp hr1
      have hD1closed' : ∀ x ∈ D₁, ∀ w ∈ (C.erase a) \ C₀, G.Adj x w → w ∈ D₁ ∨ w = b₁ :=
        fun x hx w hw hxw => hD1closed x hx w (Finset.mem_sdiff.mp hw).1 hxw
      have hr2 : ReachIn G (((C.erase a) \ C₀) \ D₁) u b₀ :=
        reachIn_avoid_component hD1closed' (Finset.mem_sdiff.mpr ⟨hb1Ca, hb1_notC0⟩) hb1_notD1
          k2 u b₀ (Finset.mem_sdiff.mpr ⟨huCa, huC0⟩) (Finset.mem_sdiff.mpr ⟨hb0Ca, hb0_notC0⟩)
          huD1 hb0_notD1 hw2
      refine reachIn_mono ?_ hr2
      intro w hw
      have hw1' := Finset.mem_sdiff.mp hw
      have hw2' := Finset.mem_sdiff.mp hw1'.1
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw2'.1).1,
        Finset.mem_erase.mpr ⟨fun h => hw1'.2 (h ▸ hzD1),
          Finset.mem_erase.mpr ⟨fun h => hw2'.2 (h ▸ hyC0), Finset.mem_of_mem_erase hw2'.1⟩⟩⟩
    have hb1_to_b0 : ReachIn G (((C.erase y).erase z).erase a) b₁ b₀ :=
      hrest_to_b0 b₁ hb1Ca hb1_notC0 hb1_notD1
    have hall_to_b0 : ∀ u ∈ (C.erase y).erase z, ReachIn G ((C.erase y).erase z) u b₀ := by
      have hsub_a : ((C.erase y).erase z).erase a ⊆ (C.erase y).erase z := Finset.erase_subset _ _
      have hnot_a : ∀ u ∈ ((C.erase y).erase z).erase a, ReachIn G ((C.erase y).erase z) u b₀ := by
        intro u hu
        have huCa : u ∈ C.erase a := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hu).1,
           Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))⟩
        have huy : u ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1
        have huz : u ≠ z := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
        by_cases huC0 : u ∈ C₀
        · exact reachIn_mono hsub_a (hC0_to_b0 u (Finset.mem_erase.mpr ⟨huy, huC0⟩))
        · by_cases huD1 : u ∈ D₁
          · exact reachIn_mono hsub_a ((hD1_to_b1 u (Finset.mem_erase.mpr ⟨huz, huD1⟩)).trans hb1_to_b0)
          · exact reachIn_mono hsub_a (hrest_to_b0 u huCa huC0 huD1)
      intro u hu
      by_cases hua : u = a
      · rw [hua] at hu ⊢
        -- a has 4 neighbors in C, so at least one neighbor w ∉ {y, z}
        have hnb_pos : 0 < (((G.neighborFinset a ∩ C).erase y).erase z).card := by
          have h1 := Finset.card_erase_le (a := z) (s := (G.neighborFinset a ∩ C).erase y)
          have h2 : (G.neighborFinset a ∩ C).card - 2 ≤ (((G.neighborFinset a ∩ C).erase y).erase z).card := by
            have ha1 := Finset.pred_card_le_card_erase (a := y) (s := G.neighborFinset a ∩ C)
            have ha2 := Finset.pred_card_le_card_erase (a := z) (s := (G.neighborFinset a ∩ C).erase y)
            omega
          rw [hreg a haC] at h2
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hnb_pos
        have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
        have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
        have hwnb := Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
        have haw : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp hwnb.1
        have hwa : w ≠ a := G.ne_of_adj haw.symm
        have hw_in : w ∈ ((C.erase y).erase z).erase a :=
          Finset.mem_erase.mpr ⟨hwa, Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwy, hwnb.2⟩⟩⟩
        exact Relation.ReflTransGen.head ⟨hu, hsub_a hw_in, haw⟩ (hnot_a w hw_in)
      · exact hnot_a u (Finset.mem_erase.mpr ⟨hua, hu⟩)
    refine ⟨a, y, z, haC, hyC, hzC, hyz, hay, haz, hnyz, ?_⟩
    intro u hu v hv
    exact (hall_to_b0 u hu).trans (reachIn_symm (hall_to_b0 v hv))

private lemma brooks_four_regular_component {G : SimpleGraph V} {C : Finset V}
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ 4)
    (hreg : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 4)
    (hconn : ConnIn G C)
    (hnoK5 : ¬ ∃ s : Finset V, s.card = 5 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) :
    ∃ c : V → Fin 4, ProperOn G C c := by
  by_cases hCne : C.Nonempty
  swap
  · refine ⟨fun _ => 0, fun u hu => absurd ⟨u, hu⟩ hCne⟩
  by_cases h2conn : ∀ a ∈ C, ConnIn G (C.erase a)
  · have hnotK : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hall
      push Not at hall
      obtain ⟨u, huC⟩ := hCne
      have hEq : C = insert u (G.neighborFinset u ∩ C) := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hv
          by_cases hvu : v = u
          · exact Or.inl hvu
          · exact Or.inr ⟨hall u huC v hv (Ne.symm hvu), hv⟩
        · rintro (rfl | ⟨_, hv⟩) <;> assumption
      have hu_not : u ∉ G.neighborFinset u ∩ C := fun h =>
        G.loopless.irrefl u ((SimpleGraph.mem_neighborFinset G u u).mp (Finset.mem_inter.mp h).1)
      have hcard5 : C.card = 5 := by
        rw [hEq, Finset.card_insert_of_notMem hu_not, hreg u huC]
      exact hnoK5 ⟨C, hcard5, fun x hx y hy hxy => hall x hx y hy hxy⟩
    obtain ⟨x, y, z, hx, hy, hz, hyz, hxy, hxz, hnyz, hconn'⟩ :=
      exists_cherry_of_two_connected hreg h2conn hnotK
    exact colorable_of_cherry hdeg hx hy hz hyz hxy hxz hnyz hconn'
  · -- Has a cut vertex `a ∈ C`
    push Not at h2conn
    obtain ⟨a, haC, hdisc⟩ := h2conn
    unfold ConnIn at hdisc
    push Not at hdisc
    obtain ⟨u0, hu0, v0, hv0, hnu0v0⟩ := hdisc
    -- Color each connected component of C.erase a together with `a`, aligning `a` to color 0!
    let compOf (w : V) : Finset V := (C.erase a).filter (ReachIn G (C.erase a) w)
    have hcomp_col : ∀ w ∈ C.erase a,
        ∃ cw : V → Fin 4, cw a = 0 ∧ ProperOn G (insert a (compOf w)) cw := by
      intro w hw
      have hconn_comp : ConnIn G (insert a (compOf w)) := by
        -- First show `a` has a neighbor in `compOf w` (since C is connected!)
        have hw_reach : ReachIn G C w a := hconn w (Finset.mem_of_mem_erase hw) a haC
        obtain ⟨k, hwalk⟩ := reachIn_iff_exists_reachInN.mp hw_reach
        have hadj_a : ∃ z ∈ compOf w, G.Adj z a := by
          have hgo : ∀ m : ℕ, ∀ x, ReachInN G C m w x →
              (x ∈ compOf w) ∨ (∃ z ∈ compOf w, G.Adj z a) := by
            intro m
            induction m with
            | zero =>
              intro x hx; subst hx
              exact Or.inl (Finset.mem_filter.mpr ⟨hw, Relation.ReflTransGen.refl⟩)
            | succ m ih =>
              intro x ⟨p, hp, hstep⟩
              rcases ih p hp with hpK | done
              · by_cases hxa : x = a
                · subst hxa; exact Or.inr ⟨p, hpK, hstep.2.2⟩
                · left
                  have hx_er : x ∈ C.erase a := Finset.mem_erase.mpr ⟨hxa, hstep.2.1⟩
                  have hp_er : p ∈ C.erase a := (Finset.mem_filter.mp hpK).1
                  have hwp : ReachIn G (C.erase a) w p := (Finset.mem_filter.mp hpK).2
                  exact Finset.mem_filter.mpr ⟨hx_er, hwp.tail ⟨hp_er, hx_er, hstep.2.2⟩⟩
              · exact Or.inr done
          rcases hgo k a hwalk with haK | done
          · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_filter.mp haK).1).1
          · exact done
        obtain ⟨z0, hz0, hz0a⟩ := hadj_a
        have hreach_to_a : ∀ x ∈ insert a (compOf w), ReachIn G (insert a (compOf w)) x a := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxK
          · exact Relation.ReflTransGen.refl
          · have hxz0 : ReachIn G (C.erase a) x z0 :=
              (reachIn_symm (Finset.mem_filter.mp hxK).2).trans (Finset.mem_filter.mp hz0).2
            have hxz0' : ReachIn G (insert a (compOf w)) x z0 := by
              have hstepK : ∀ {p q}, ReachIn G (C.erase a) w p → ReachIn G (C.erase a) p q →
                  ReachIn G (insert a (compOf w)) p q := by
                intro p q hwp hpq
                induction hpq with
                | refl => exact Relation.ReflTransGen.refl
                | @tail r s hpr hrs ih =>
                  have hwr : ReachIn G (C.erase a) w r := hwp.trans hpr
                  have hws : ReachIn G (C.erase a) w s := hwr.tail hrs
                  exact ih.tail ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrs.1, hwr⟩),
                    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrs.2.1, hws⟩), hrs.2.2⟩
              exact hstepK (Finset.mem_filter.mp hxK).2 hxz0
            exact hxz0'.tail ⟨Finset.mem_insert_of_mem hz0, Finset.mem_insert_self a _, hz0a⟩
        intro x hx y hy
        exact (hreach_to_a x hx).trans (reachIn_symm (hreach_to_a y hy))
      -- Show `a` has degree ≤ 3 in `insert a (compOf w)` because some other component also has a neighbor of `a`!
      have hother : ∃ w' ∈ C.erase a, w' ∉ compOf w := by
        by_cases hu : u0 ∈ compOf w
        · refine ⟨v0, hv0, fun hv => hnu0v0 ?_⟩
          exact (reachIn_symm (Finset.mem_filter.mp hu).2).trans (Finset.mem_filter.mp hv).2
        · exact ⟨u0, hu0, hu⟩
      obtain ⟨w', hw', hw'_not⟩ := hother
      have hreach_w' : ReachIn G C w' a := hconn w' (Finset.mem_of_mem_erase hw') a haC
      obtain ⟨k', hwalk'⟩ := reachIn_iff_exists_reachInN.mp hreach_w'
      have hadj_a_out : ∃ z' ∈ C.erase a, z' ∉ compOf w ∧ G.Adj a z' := by
        have hgo : ∀ m : ℕ, ∀ x, ReachInN G C m w' x →
            (x ∈ C.erase a ∧ x ∉ compOf w) ∨ (∃ z' ∈ C.erase a, z' ∉ compOf w ∧ G.Adj a z') := by
          intro m
          induction m with
          | zero => intro x hx; subst hx; exact Or.inl ⟨hw', hw'_not⟩
          | succ m ih =>
            intro x ⟨p, hp, hstep⟩
            rcases ih p hp with ⟨hp_er, hp_not⟩ | done
            · by_cases hxa : x = a
              · subst hxa; exact Or.inr ⟨p, hp_er, hp_not, hstep.2.2.symm⟩
              · left
                have hx_er : x ∈ C.erase a := Finset.mem_erase.mpr ⟨hxa, hstep.2.1⟩
                refine ⟨hx_er, fun hxK => hp_not ?_⟩
                exact Finset.mem_filter.mpr ⟨hp_er,
                  (Finset.mem_filter.mp hxK).2.tail ⟨hx_er, hp_er, hstep.2.2.symm⟩⟩
            · exact Or.inr done
        rcases hgo k' a hwalk' with ⟨ha_er, _⟩ | done
        · exact absurd rfl (Finset.mem_erase.mp ha_er).1
        · exact done
      obtain ⟨z', hz'_er, hz'_not, haz'⟩ := hadj_a_out
      have ha_deg3 : (G.neighborFinset a ∩ insert a (compOf w)).card ≤ 3 := by
        have hsub : G.neighborFinset a ∩ insert a (compOf w) ⊆ (G.neighborFinset a).erase z' := by
          intro x hx
          rw [Finset.mem_inter] at hx
          refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
          intro hxz'; subst hxz'
          rcases Finset.mem_insert.mp hx.2 with hza | hzK
          · exact (Finset.mem_erase.mp hz'_er).1 hza
          · exact hz'_not hzK
        have hz'_nb : z' ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a z').mpr haz'
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hz'_nb] at hc
        have hda := hdeg a
        omega
      obtain ⟨c, hc_prop⟩ :=
        colorable_of_deg_lt_four hdeg hconn_comp (Finset.mem_insert_self a _) ha_deg3
      let π : Equiv.Perm (Fin 4) := Equiv.swap (c a) 0
      refine ⟨fun x => π (c x), by simp [π], fun x hx y hy hxy heq =>
        hc_prop x hx y hy hxy (π.injective heq)⟩
    -- Choose canonical coloring for each component via `Classical.choose` keyed on the Finset `compOf w`
    let colOf (K : Finset V) : V → Fin 4 :=
      if hK : ∃ w ∈ C.erase a, compOf w = K then
        Classical.choose (hcomp_col (Classical.choose hK) (Classical.choose_spec hK).1)
      else fun _ => 0
    have hcolOf_spec : ∀ w ∈ C.erase a,
        colOf (compOf w) a = 0 ∧ ProperOn G (insert a (compOf w)) (colOf (compOf w)) := by
      intro w hw
      have hK : ∃ w' ∈ C.erase a, compOf w' = compOf w := ⟨w, hw, rfl⟩
      simp only [colOf, hK, ↓reduceDIte]
      have hspec := Classical.choose_spec (hcomp_col (Classical.choose hK) (Classical.choose_spec hK).1)
      have hEq : compOf (Classical.choose hK) = compOf w := (Classical.choose_spec hK).2
      exact ⟨hspec.1, fun x hx y hy hxy => hspec.2 x (hEq.symm ▸ hx) y (hEq.symm ▸ hy) hxy⟩
    refine ⟨fun x => if x = a then 0 else colOf (compOf x) x, ?_⟩
    intro x hx y hy hxy
    by_cases hxa : x = a
    · subst hxa
      have hya : y ≠ x := G.ne_of_adj hxy.symm
      have hy_er : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hya, hy⟩
      simp only [↓reduceIte, hya]
      obtain ⟨ha0, hprop⟩ := hcolOf_spec y hy_er
      rw [← ha0]
      exact hprop x (Finset.mem_insert_self x _) y
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy_er, Relation.ReflTransGen.refl⟩)) hxy
    · by_cases hya : y = a
      · subst hya
        have hx_er : x ∈ C.erase y := Finset.mem_erase.mpr ⟨hxa, hx⟩
        simp only [hxa, ↓reduceIte]
        obtain ⟨ha0, hprop⟩ := hcolOf_spec x hx_er
        rw [← ha0]
        exact hprop x
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx_er, Relation.ReflTransGen.refl⟩))
          y (Finset.mem_insert_self y _) hxy
      · simp only [hxa, hya, ↓reduceIte]
        have hx_er : x ∈ C.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
        have hy_er : y ∈ C.erase a := Finset.mem_erase.mpr ⟨hya, hy⟩
        have hsame : compOf x = compOf y := by
          ext z
          simp only [compOf, Finset.mem_filter]
          have hxy_r : ReachIn G (C.erase a) x y :=
            Relation.ReflTransGen.single ⟨hx_er, hy_er, hxy⟩
          exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, (reachIn_symm hxy_r).trans hxz⟩,
                 fun ⟨hz, hyz⟩ => ⟨hz, hxy_r.trans hyz⟩⟩
        rw [hsame]
        obtain ⟨_, hprop⟩ := hcolOf_spec y hy_er
        have hx_in : x ∈ compOf y := by
          rw [← hsame]; exact Finset.mem_filter.mpr ⟨hx_er, Relation.ReflTransGen.refl⟩
        have hy_in : y ∈ compOf y :=
          Finset.mem_filter.mpr ⟨hy_er, Relation.ReflTransGen.refl⟩
        exact hprop x (Finset.mem_insert_of_mem hx_in) y (Finset.mem_insert_of_mem hy_in) hxy

private lemma brooks_four_regular (G : SimpleGraph V)
    (hreg : ∀ v : V, (G.neighborFinset v).card = 4)
    (hnoK5 : ¬ ∃ s : Finset V, s.card = 5 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) :
    G.Colorable 4 := by
  let comp (v : V) : Finset V := Finset.univ.filter (ReachIn G Finset.univ v)
  have hcomp_color : ∀ v : V, ∃ c : V → Fin 4, ProperOn G (comp v) c := by
    intro v
    have hconn : ConnIn G (comp v) := by
      intro x hx y hy
      have hvx := (Finset.mem_filter.mp hx).2
      have hvy := (Finset.mem_filter.mp hy).2
      have hstep : ∀ {p q}, ReachIn G Finset.univ v p → ReachIn G Finset.univ p q →
          ReachIn G (comp v) p q := by
        intro p q hvp hpq
        induction hpq with
        | refl => exact Relation.ReflTransGen.refl
        | @tail r s hpr hrs ih =>
          have hvr := hvp.trans hpr
          have hvs := hvr.tail hrs
          exact ih.tail ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, hvr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, hvs⟩, hrs.2.2⟩
      exact (reachIn_symm (hstep Relation.ReflTransGen.refl hvx)).trans
        (hstep Relation.ReflTransGen.refl hvy)
    have hregC : ∀ u ∈ comp v, (G.neighborFinset u ∩ comp v).card = 4 := by
      intro u hu
      have hEq : G.neighborFinset u ∩ comp v = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro huw
        have hvu := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          hvu.tail ⟨Finset.mem_univ u, Finset.mem_univ w, huw⟩⟩
      rw [hEq, hreg u]
    exact brooks_four_regular_component (fun u => le_of_eq (hreg u)) hregC hconn hnoK5
  let colOf (K : Finset V) : V → Fin 4 :=
    if hK : ∃ v : V, comp v = K then Classical.choose (hcomp_color (Classical.choose hK))
    else fun _ => 0
  have hcol_spec : ∀ v : V, ProperOn G (comp v) (colOf (comp v)) := by
    intro v
    have hK : ∃ v' : V, comp v' = comp v := ⟨v, rfl⟩
    simp only [colOf, hK, ↓reduceDIte]
    have hspec := Classical.choose_spec (hcomp_color (Classical.choose hK))
    have hEq : comp (Classical.choose hK) = comp v := Classical.choose_spec hK
    exact fun x hx y hy hxy => hspec x (hEq.symm ▸ hx) y (hEq.symm ▸ hy) hxy
  refine ⟨SimpleGraph.Coloring.mk (fun v => colOf (comp v) v) ?_⟩
  intro x y hxy
  have hsame : comp x = comp y := by
    ext z
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    have hxy_r : ReachIn G Finset.univ x y :=
      Relation.ReflTransGen.single ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
    exact ⟨fun hxz => (reachIn_symm hxy_r).trans hxz, fun hyz => hxy_r.trans hyz⟩
  rw [hsame]
  have hx : x ∈ comp y := by
    rw [← hsame]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  have hy : y ∈ comp y := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Relation.ReflTransGen.refl⟩
  exact hcol_spec y x hx y hy hxy

end BrooksFourRegular

section Part2FiveChromatic

private lemma card_perm_fix_one {h : ℕ} (x y : Fin h) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin h) => π x = y).card = (h - 1).factorial := by
  let P := {π : Equiv.Perm (Fin h) // π x = y}
  have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin h) => π x = y).card = Fintype.card P := by
    rw [Fintype.card_subtype]
  rw [h1]
  let Q := Equiv.Perm {z : Fin h // z ≠ x}
  let s : Equiv.Perm (Fin h) := Equiv.swap x y
  have hsy : s y = x := Equiv.swap_apply_right x y
  have hsx : s x = y := Equiv.swap_apply_left x y
  let toQ : P → Q := fun ⟨π, hπ⟩ =>
    let τ := s * π
    have hτx : τ x = x := by simp [τ, hπ, hsy]
    { toFun := fun ⟨z, hz⟩ => ⟨τ z, fun h => hz (τ.injective (h.trans hτx.symm))⟩
      invFun := fun ⟨z, hz⟩ => ⟨τ.symm z, fun h => hz (by simpa [h, hτx] using τ.apply_symm_apply z |>.symm)⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (τ.symm_apply_apply z)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (τ.apply_symm_apply z) }
  let fromQ : Q → P := fun e =>
    let τ : Equiv.Perm (Fin h) :=
      { toFun := fun z => if hz : z = x then x else (e ⟨z, hz⟩).val
        invFun := fun z => if hz : z = x then x else (e.symm ⟨z, hz⟩).val
        left_inv := fun z => by
          by_cases hz : z = x
          · simp [hz]
          · simp only [hz, ↓reduceDIte]
            have hne : (e ⟨z, hz⟩).val ≠ x := (e ⟨z, hz⟩).property
            simp only [hne, ↓reduceDIte]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
        right_inv := fun z => by
          by_cases hz : z = x
          · simp [hz]
          · simp only [hz, ↓reduceDIte]
            have hne : (e.symm ⟨z, hz⟩).val ≠ x := (e.symm ⟨z, hz⟩).property
            simp only [hne, ↓reduceDIte]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩) }
    ⟨s * τ, by simp [τ, hsx]⟩
  have heq : P ≃ Q :=
    { toFun := toQ
      invFun := fromQ
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro z
        dsimp only [fromQ, toQ]
        by_cases hz : z = x
        · subst hz; simp [hsx, hπ]
        · rw [Equiv.Perm.mul_apply]
          change s (if h : z = x then x else s (π z)) = π z
          rw [dif_neg hz]
          exact Equiv.swap_apply_self x y (π z)
      right_inv := fun e => by
        ext ⟨z, hz⟩
        dsimp only [toQ, fromQ]
        simp [hz, s] }
  rw [Fintype.card_congr heq, Fintype.card_perm]
  have hcard : Fintype.card {z : Fin h // z ≠ x} = h - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard]

private lemma probChromatic_five_le (h : ℕ) (hh : 1 ≤ h) :
    probChromatic h 5 ≤ 1 / (h : ℝ) ^ 5 := by
  let Ω := K5Edge → Equiv.Perm (Fin h)
  let S5 : Finset Ω := Finset.univ.filter fun σ : Ω => (lift σ).chromaticNumber = 5
  let CliqueFor (a : Fin 5 → Fin h) : Finset Ω :=
    Finset.univ.filter fun σ : Ω => ∀ e : K5Edge, σ e (a e.val.1) = a e.val.2
  have hsub : S5 ⊆ Finset.univ.biUnion CliqueFor := by
    intro σ hσ
    have hχ : (lift σ).chromaticNumber = 5 := (Finset.mem_filter.mp hσ).2
    have hnot4 : ¬ (lift σ).Colorable 4 := by
      intro hcol
      have hle : (lift σ).chromaticNumber ≤ (4 : ℕ) := hcol.chromaticNumber_le
      rw [hχ] at hle
      norm_cast at hle
    have hK5 : ∃ s : Finset (Fin 5 × Fin h), s.card = 5 ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (lift σ).Adj x y := by
      by_contra hno
      exact hnot4 (brooks_four_regular (lift σ) (lift_neighborFinset_card σ) hno)
    obtain ⟨s, hscard, hclique⟩ := hK5
    have hinj : Set.InjOn Prod.fst (s : Set (Fin 5 × Fin h)) := by
      intro x hx y hy hxy
      by_contra hne
      have hadj := hclique x hx y hy hne
      rw [lift_adj_iff] at hadj
      exact hadj.1 hxy
    have himg : s.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, hscard]
      rfl
    have hex_fiber : ∀ u : Fin 5, ∃ b : Fin h, (u, b) ∈ s := by
      intro u
      have hu : u ∈ s.image Prod.fst := himg ▸ Finset.mem_univ u
      obtain ⟨⟨u', b⟩, hmem, heq⟩ := Finset.mem_image.mp hu
      dsimp only at heq
      subst heq
      exact ⟨b, hmem⟩
    let a : Fin 5 → Fin h := fun u => Classical.choose (hex_fiber u)
    have ha : ∀ u : Fin 5, (u, a u) ∈ s := fun u => Classical.choose_spec (hex_fiber u)
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩⟩
    intro e
    have hne : (e.val.1, a e.val.1) ≠ (e.val.2, a e.val.2) := fun heq =>
      ne_of_lt e.property (congrArg Prod.fst heq)
    have hadj := hclique _ (ha e.val.1) _ (ha e.val.2) hne
    rw [lift_adj_iff] at hadj
    obtain ⟨_, hstep⟩ := hadj
    simp only [liftStep, e.property, ↓reduceDIte] at hstep
    exact hstep.symm
  have hcard_clique : ∀ a : Fin 5 → Fin h, (CliqueFor a).card = (h - 1).factorial ^ 10 := by
    intro a
    let F : K5Edge → Finset (Equiv.Perm (Fin h)) := fun e =>
      Finset.univ.filter fun π : Equiv.Perm (Fin h) => π (a e.val.1) = a e.val.2
    have hEq : CliqueFor a = Fintype.piFinset F := by
      ext σ
      rw [Fintype.mem_piFinset]
      simp only [CliqueFor, F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hEq, Fintype.card_piFinset]
    have hF : ∀ e : K5Edge, (F e).card = (h - 1).factorial := fun e =>
      card_perm_fix_one (a e.val.1) (a e.val.2)
    simp [hF, card_K5Edge]
  have hS5_le : S5.card ≤ h ^ 5 * (h - 1).factorial ^ 10 := by
    calc S5.card
        ≤ (Finset.univ.biUnion CliqueFor).card := Finset.card_le_card hsub
      _ ≤ ∑ a : Fin 5 → Fin h, (CliqueFor a).card := Finset.card_biUnion_le
      _ = ∑ _a : Fin 5 → Fin h, (h - 1).factorial ^ 10 :=
          Finset.sum_congr rfl fun a _ => hcard_clique a
      _ = h ^ 5 * (h - 1).factorial ^ 10 := by
          simp [Fintype.card_fin]
  have hcardΩ : Fintype.card Ω = h.factorial ^ 10 := by
    simp [Ω, Fintype.card_perm, Fintype.card_fin, card_K5Edge]
  have hfac : h.factorial = h * (h - 1).factorial := by
    cases h with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  unfold probChromatic
  change (S5.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 / (h : ℝ) ^ 5
  have hposΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hcardΩ]; positivity
  have hpos5 : (0 : ℝ) < (h : ℝ) ^ 5 := by positivity
  rw [div_le_div_iff₀ hposΩ hpos5, one_mul, hcardΩ, hfac]
  push_cast
  have hS5_r : (S5.card : ℝ) ≤ (h : ℝ) ^ 5 * ((h - 1).factorial : ℝ) ^ 10 := by
    exact_mod_cast hS5_le
  calc (S5.card : ℝ) * (h : ℝ) ^ 5
      ≤ ((h : ℝ) ^ 5 * ((h - 1).factorial : ℝ) ^ 10) * (h : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right hS5_r (by positivity)
    _ = ((h : ℝ) * ((h - 1).factorial : ℝ)) ^ 10 := by ring

private lemma tendsto_probChromatic_five :
    Filter.Tendsto (fun h : ℕ => probChromatic h 5) Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto (fun h : ℕ => 1 / (h : ℝ) ^ 5) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun h : ℕ => (h : ℝ) ^ 5) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards with h
    unfold probChromatic
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    exact probChromatic_five_le h hh

end Part2FiveChromatic

theorem chromatic_lifts_H1 :
    OMA.R_opg_chromatic_number_of_random_lifts_of_complete_graphs_R1.H1 :=
  ⟨tendsto_probChromatic_two, tendsto_probChromatic_five⟩

end ChromaticRandomLiftsH1Proof

theorem OMA.solution :
    OMA.R_opg_chromatic_number_of_random_lifts_of_complete_graphs_R1.H1 :=
  ChromaticRandomLiftsH1Proof.chromatic_lifts_H1
