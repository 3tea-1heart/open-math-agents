import OMAStatements.S_mo_467955_c2

namespace OMA.P_mo_467955_c2
open OMA.S_mo_467955_c2

lemma low (k : ℕ) (T : Finset (Finset (Point k))) (hT : T ⊆ family k) (hc : Covers T) :
    k ≤ T.card := by
  by_contra h
  push Not at h
  have h1 : ∀ A : T, ∃ a : Fin k → ZMod 2,
      (Finset.univ.filter fun x : Point k => a ⬝ᵥ x.1 = 1) = A.1 := by
    intro A; simpa [family] using hT A.2
  choose a ha using h1
  let M : (Fin k → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) := Matrix.mulVecLin (Matrix.of a)
  have h2 : LinearMap.ker M ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h2
  obtain ⟨A, hA, hxA⟩ := hc ⟨x, hx0⟩
  have := congrFun (LinearMap.mem_ker.1 hx) ⟨A, hA⟩
  have h3 := ha ⟨A, hA⟩
  simp only at h3
  rw [← h3] at hxA
  simp [M, Matrix.mulVec] at this hxA
  simp [this] at hxA

lemma zmod2 (z : ZMod 2) (h : z ≠ 0) : z = 1 := by revert z; decide

lemma half (k : ℕ) (x : Point k) :
    2 * (Finset.univ.filter fun a : Fin k → ZMod 2 => a ⬝ᵥ x.1 = 1).card
      = Fintype.card (Fin k → ZMod 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.2
  have hi1 : x.1 i = 1 := zmod2 _ hi
  have key : ∀ z : ZMod 2, z + 1 = 1 ↔ ¬ z = 1 := by decide
  have h : (Finset.univ.filter fun a : Fin k → ZMod 2 => a ⬝ᵥ x.1 = 1).card
      = (Finset.univ.filter fun a : Fin k → ZMod 2 => ¬ a ⬝ᵥ x.1 = 1).card := by
    apply Finset.card_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2)))
    intro a
    have := key (a ⬝ᵥ x.1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, add_dotProduct,
      single_dotProduct, hi1, mul_one]
    tauto
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → ZMod 2)))
    (fun a => a ⬝ᵥ x.1 = 1)
  rw [Finset.card_univ] at h2
  omega

lemma part (k : ℕ) : PartiallyCovers (family k) := by
  intro Y
  have h : ∑ _a : Fin k → ZMod 2, Y.card ≤ ∑ a : Fin k → ZMod 2,
      2 * ((Finset.univ.filter fun x : Point k => a ⬝ᵥ x.1 = 1) ∩ Y).card := by
    apply le_of_eq
    have e : ∀ a : Fin k → ZMod 2, ((Finset.univ.filter fun x : Point k => a ⬝ᵥ x.1 = 1) ∩ Y).card
        = ∑ x ∈ Y, if a ⬝ᵥ x.1 = 1 then 1 else 0 := by
      intro a
      rw [← Finset.card_filter]
      congr 1
      ext x; simp [and_comm]
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    simp_rw [← Finset.card_filter, half]
    simp [mul_comm]
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩
  have h' : (Y.card : ℝ) ≤ 2 * (((Finset.univ.filter fun x : Point k => a ⬝ᵥ x.1 = 1) ∩ Y).card : ℝ) := by
    exact_mod_cast ha
  have : (0 : ℝ) ≤ Y.card := by positivity
  linarith

lemma ex (k : ℕ) : ∃ T ⊆ family k, Covers T ∧ T.card = k := by
  let f : Fin k → Finset (Point k) := fun i =>
    Finset.univ.filter fun x : Point k => (Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) ⬝ᵥ x.1 = 1
  have hs : Finset.univ.image f ⊆ family k := by
    intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hc : Covers (Finset.univ.image f) := by
    intro x
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x.2
    exact ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simpa [f] using zmod2 _ hi⟩
  refine ⟨_, hs, hc, le_antisymm ?_ (low k _ hs hc)⟩
  simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f))

lemma greedy {X : Type} [Fintype X] [DecidableEq X] (F : Finset (Finset X))
    (hF : PartiallyCovers F) (r : ℕ) :
    ∃ T ⊆ F, T.card ≤ r ∧ ∃ U : Finset X, (∀ x, x ∉ U → ∃ A ∈ T, x ∈ A) ∧
      (U.card : ℝ) ≤ (99 / 100 : ℝ) ^ r * Fintype.card X := by
  induction r with
  | zero => exact ⟨∅, by simp, by simp, Finset.univ, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨T, hT, hr, U, hU, hc⟩ := ih
    obtain ⟨A, hA, h⟩ := hF U
    refine ⟨insert A T, Finset.insert_subset hA hT,
      (Finset.card_insert_le _ _).trans (by omega), U \ A, ?_, ?_⟩
    · intro x hx
      by_cases hxA : x ∈ A
      · exact ⟨A, by simp, hxA⟩
      · obtain ⟨B, hB, hxB⟩ := hU x (fun hxU => hx (Finset.mem_sdiff.2 ⟨hxU, hxA⟩))
        exact ⟨B, by simp [hB], hxB⟩
    · have e : ((U \ A).card : ℝ) + ((A ∩ U).card : ℝ) = U.card := by
        rw [Finset.inter_comm]
        exact_mod_cast Finset.card_sdiff_add_card_inter U A
      rw [pow_succ]
      nlinarith

lemma upper {X : Type} [Fintype X] [DecidableEq X] (F : Finset (Finset X))
    (h2 : 2 ≤ Fintype.card X) (hF : PartiallyCovers F) :
    ∃ T ⊆ F, Covers T ∧ (T.card : ℝ) ≤ 102 * Real.log (Fintype.card X) := by
  set n := Fintype.card X
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hl2 := Real.log_two_gt_d9
  obtain ⟨T, hT, hr, U, hU, hc⟩ := greedy F hF (⌊100 * Real.log n⌋₊ + 1)
  have hf := Nat.lt_floor_add_one (100 * Real.log n)
  have hf' := Nat.floor_le (a := 100 * Real.log n) (by linarith)
  have hU0 : U = ∅ := by
    rw [← Finset.card_eq_zero]
    have h1 : (99 / 100 : ℝ) ^ (⌊100 * Real.log n⌋₊ + 1) < (n : ℝ)⁻¹ := by
      calc (99 / 100 : ℝ) ^ (⌊100 * Real.log n⌋₊ + 1)
          ≤ (Real.exp (-(1 / 100))) ^ (⌊100 * Real.log n⌋₊ + 1) := by
            gcongr
            have := Real.add_one_le_exp (-(1 / 100 : ℝ))
            linarith
        _ = Real.exp (-((⌊100 * Real.log n⌋₊ + 1 : ℕ) / 100 : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ < Real.exp (-Real.log n) := by
            apply Real.exp_lt_exp.2
            push_cast
            linarith
        _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
    have h3 : (U.card : ℝ) < 1 := by
      refine hc.trans_lt ?_
      calc _ < (n : ℝ)⁻¹ * n := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith)
    have : U.card < 1 := by exact_mod_cast h3
    omega
  refine ⟨T, hT, fun x => hU x (by simp [hU0]), ?_⟩
  have : (T.card : ℝ) ≤ ⌊100 * Real.log n⌋₊ + 1 := by exact_mod_cast hr
  linarith

end OMA.P_mo_467955_c2

open OMA.P_mo_467955_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_467955_c2.main := by
  refine ⟨fun k _ => ⟨?_, part k, ex k, low k⟩, 102, by norm_num, ?_⟩
  · rw [Fintype.card_subtype_compl]
    simp
  · intro X _ _ F h2 hF
    exact upper F h2 hF
