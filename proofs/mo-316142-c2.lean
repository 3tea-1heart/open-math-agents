import OMAStatements.S_mo_316142_c2

private def vals : Fin 4 → ZMod 11 := ![0, 1, 2, 5]

private theorem nonzero :
    ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      vals i + 2 * vals j + 3 * vals k + 4 * vals l ≠ 0 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316142_c2.main) := by
  intro h
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A : Finset (ZMod 11) := {0, 1, 2, 5}
  have hcard : A.card = 4 := by decide
  have hc : ringChar (ZMod 11) = 11 := ZMod.ringChar_zmod_n 11
  have hb := h 4 (by decide) (ZMod 11) (Or.inr (by rw [hc]; decide)) A
    (by rw [hcard]; decide)
  rw [hc, hcard] at hb
  change 11 ≤ _ at hb
  let B : Finset (ZMod 11) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
  have hB : B.card = 10 := by decide
  have hmem : ∀ x : ZMod 11, x ≠ 0 → x ∈ B := by decide
  have hv : ∀ x ∈ A, ∃ i, vals i = x := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hsub :
      {s : ZMod 11 | ∃ a : Fin 4 → ZMod 11, Function.Injective a ∧
        (∀ k, a k ∈ A) ∧ s = ∑ k : Fin 4, ((k : ℕ) + 1 : ZMod 11) * a k}
      ⊆ (B : Set (ZMod 11)) := by
    rintro s ⟨a, ha, ham, rfl⟩
    choose f hf using fun k => hv (a k) (ham k)
    have hi : Function.Injective f := by
      intro i j hij
      apply ha
      rw [← hf i, ← hf j, hij]
    apply hmem
    rw [Fin.sum_univ_four]
    change 1 * a 0 + 2 * a 1 + 3 * a 2 + 4 * a 3 ≠ 0
    rw [one_mul, ← hf 0, ← hf 1, ← hf 2, ← hf 3]
    exact nonzero _ _ _ _ (hi.ne (by decide)) (hi.ne (by decide))
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hu := Set.ncard_le_ncard hsub B.finite_toSet
  rw [Set.ncard_coe_finset, hB] at hu
  omega
