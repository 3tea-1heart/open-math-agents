import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3
-- Credit: @ordinarybob
-- Normalizes the 47-pair to {0, 47} via translation and reflection on ZMod 142,
-- splitting the 46-pair into outward ({0, 47, 93}), disjoint ({0, 47, a, a + 46}),
-- and inward ({0, 46, 47}) regimes.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1

open Finset

private lemma shift_cov (w : ZMod 142 → ℕ) (s : ZMod 142)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x : ZMod 142, k ≤ w (x + s) ∧ k ≤ w (x + k + s) := by
  intro k hk1 hk2
  obtain ⟨x, hx1, hx2⟩ := hw k hk1 hk2
  refine ⟨x - s, ?_, ?_⟩
  · simpa [sub_add_cancel] using hx1
  · have h : x - s + (k : ZMod 142) + s = x + (k : ZMod 142) := by ring
    rw [h]
    exact hx2

private lemma shift_sum (w : ZMod 142 → ℕ) (s : ZMod 142) :
    ∑ x : ZMod 142, w (x + s) = ∑ x : ZMod 142, w x := by
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

private lemma refl_cov (w : ZMod 142 → ℕ)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w (47 - x) ∧ k ≤ w (47 - (x + k)) := by
  intro k hk1 hk2
  obtain ⟨x, hx1, hx2⟩ := hw k hk1 hk2
  refine ⟨47 - (x + (k : ZMod 142)), ?_, ?_⟩
  · have h1 : (47 : ZMod 142) - (47 - (x + (k : ZMod 142))) = x + (k : ZMod 142) := by ring
    rw [h1]
    exact hx2
  · have h2 : (47 : ZMod 142) - (47 - (x + (k : ZMod 142)) + (k : ZMod 142)) = x := by ring
    rw [h2]
    exact hx1

private lemma refl_sum (w : ZMod 142 → ℕ) :
    ∑ x : ZMod 142, w (47 - x) = ∑ x : ZMod 142, w x := by
  let e : ZMod 142 ≃ ZMod 142 :=
    { toFun := fun x => 47 - x
      invFun := fun x => 47 - x
      left_inv := fun x => by ring
      right_inv := fun x => by ring }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Outward 46-pair regime: `{0, 47, 93}` after translation and reflection. -/
def H1 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 93 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Disjoint 46-pair regime: `{0, 47, a, a + 46}` of cardinality 4 with `a.val ≤ (1 - a).val`. -/
def H2 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a.val ≤ (1 - a : ZMod 142).val →
    ({0, 47, a, a + 46} : Finset (ZMod 142)).card = 4 →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Inward 46-pair regime: `{0, 46, 47}` after translation and reflection. -/
def H3 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3.H3 := by
  intro h1 h2 h3 w hw
  obtain ⟨x0, hx0, hx0'⟩ := hw 47 (by omega) (by omega)
  let v : ZMod 142 → ℕ := fun x => w (x + x0)
  have hsum_v : ∑ x : ZMod 142, v x = ∑ x : ZMod 142, w x := shift_sum w x0
  rw [← hsum_v]
  have hv0 : 47 ≤ v 0 := by simpa [v] using hx0
  have hv47 : 47 ≤ v 47 := by
    have h : (47 : ZMod 142) + x0 = x0 + ((47 : ℕ) : ZMod 142) := by ring
    simpa [v, h] using hx0'
  have hv_cov47 : ∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x : ZMod 142, k ≤ v x ∧ k ≤ v (x + k) := by
    intro k hk1 hk2
    obtain ⟨x, ha, hb⟩ := shift_cov w x0 hw k hk1 hk2
    exact ⟨x, ha, hb⟩
  have hv_cov45 : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ v x ∧ k ≤ v (x + k) :=
    fun k hk1 hk2 => hv_cov47 k hk1 (by omega)
  obtain ⟨a, ha1, ha2⟩ := hv_cov47 46 (by omega) (by omega)
  have ha2' : 46 ≤ v (a + 46) := by simpa using ha2
  by_cases h0 : a = 0
  · subst h0
    have h46 : 46 ≤ v 46 := by simpa using ha2'
    exact h3 v hv0 hv47 h46 hv_cov45
  by_cases h47 : a = 47
  · subst h47
    have h93 : 46 ≤ v 93 := by
      have heq : (47 : ZMod 142) + 46 = 93 := by decide
      rwa [heq] at ha2'
    exact h1 v hv0 hv47 h93 hv_cov45
  by_cases h1eq : a = 1
  · subst h1eq
    let u : ZMod 142 → ℕ := fun x => v (47 - x)
    rw [← refl_sum v]
    have hu0 : 47 ≤ u 0 := by simpa [u] using hv47
    have hu47 : 47 ≤ u 47 := by simpa [u] using hv0
    have hu46 : 46 ≤ u 46 := by
      have heq : (47 : ZMod 142) - 46 = 1 := by decide
      simpa [u, heq] using ha1
    exact h3 u hu0 hu47 hu46 (refl_cov v hv_cov45)
  by_cases h96 : a = 96
  · subst h96
    let u : ZMod 142 → ℕ := fun x => v (47 - x)
    rw [← refl_sum v]
    have hu0 : 47 ≤ u 0 := by simpa [u] using hv47
    have hu47 : 47 ≤ u 47 := by simpa [u] using hv0
    have hu93 : 46 ≤ u 93 := by
      have heq : (47 : ZMod 142) - 93 = 96 := by decide
      simpa [u, heq] using ha1
    exact h1 u hu0 hu47 hu93 (refl_cov v hv_cov45)
  have hne_a46_0 : a + 46 ≠ 0 := by
    intro h
    apply h96
    calc a = (a + 46) - 46 := by ring
      _ = 0 - 46 := by rw [h]
      _ = 96 := by decide
  have hne_a46_47 : a + 46 ≠ 47 := by
    intro h
    apply h1eq
    calc a = (a + 46) - 46 := by ring
      _ = 47 - 46 := by rw [h]
      _ = 1 := by decide
  have hne_0_47 : (0 : ZMod 142) ≠ 47 := by decide
  have hne_a_a46 : a ≠ a + 46 := by
    intro h
    have : (46 : ZMod 142) = 0 := by
      calc (46 : ZMod 142) = (a + 46) - a := by ring
        _ = a - a := by rw [← h]
        _ = 0 := sub_self a
    exact (by decide : (46 : ZMod 142) ≠ 0) this
  have hcard4 : ({0, 47, a, a + 46} : Finset (ZMod 142)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_a_a46]
    · simp [Ne.symm h47, Ne.symm hne_a46_47]
    · simp [hne_0_47, Ne.symm h0, Ne.symm hne_a46_0]
  by_cases hle : a.val ≤ (1 - a : ZMod 142).val
  · exact h2 a v hle hcard4 hv0 hv47 ha1 ha2' hv_cov45
  · let u : ZMod 142 → ℕ := fun x => v (47 - x)
    let b : ZMod 142 := 1 - a
    rw [← refl_sum v]
    have hble : b.val ≤ (1 - b : ZMod 142).val := by
      have h1b : (1 : ZMod 142) - b = a := by dsimp only [b]; ring
      rw [h1b]
      dsimp only [b]
      omega
    have hu0 : 47 ≤ u 0 := by simpa [u] using hv47
    have hu47 : 47 ≤ u 47 := by simpa [u] using hv0
    have hub1 : 46 ≤ u b := by
      have heq : (47 : ZMod 142) - b = a + 46 := by dsimp only [b]; ring
      simpa [u, heq] using ha2'
    have hub2 : 46 ≤ u (b + 46) := by
      have heq : (47 : ZMod 142) - (b + 46) = a := by dsimp only [b]; ring
      simpa [u, heq] using ha1
    have hcard4b : ({0, 47, b, b + 46} : Finset (ZMod 142)).card = 4 := by
      let e : ZMod 142 ≃ ZMod 142 :=
        { toFun := fun x => 47 - x
          invFun := fun x => 47 - x
          left_inv := fun x => by ring
          right_inv := fun x => by ring }
      have himg : ({0, 47, a, a + 46} : Finset (ZMod 142)).image e = {0, 47, b, b + 46} := by
        ext z
        simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases hx with rfl | rfl | hx | hx
          · right; left; change (47 : ZMod 142) - 0 = 47; decide
          · left; change (47 : ZMod 142) - 47 = 0; decide
          · right; right; right; rw [hx]; change (47 : ZMod 142) - a = (1 - a) + 46; ring
          · right; right; left; rw [hx]; change (47 : ZMod 142) - (a + 46) = 1 - a; ring
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨47, Or.inr (Or.inl rfl), by change (47 : ZMod 142) - 47 = 0; decide⟩
          · exact ⟨0, Or.inl rfl, by change (47 : ZMod 142) - 0 = 47; decide⟩
          · exact ⟨a + 46, Or.inr (Or.inr (Or.inr rfl)), by change (47 : ZMod 142) - (a + 46) = 1 - a; ring⟩
          · exact ⟨a, Or.inr (Or.inr (Or.inl rfl)), by change (47 : ZMod 142) - a = (1 - a) + 46; ring⟩
      rw [← himg, card_image_of_injective _ e.injective, hcard4]
    exact h2 b u hble hcard4b hu0 hu47 hub1 hub2 (refl_cov v hv_cov45)

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1
