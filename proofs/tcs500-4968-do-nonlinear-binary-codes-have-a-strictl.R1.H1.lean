import OMAReductions.R_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl_R1

open OMA.S_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl

private def pad (n m : ℕ) (x : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else 0

private def padLin (n m : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := pad n m
  map_add' x y := by
    ext j
    simp only [pad, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    simp only [pad, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private theorem padLin_injective {n m : ℕ} (hnm : n ≤ m) :
    Function.Injective (padLin n m) := by
  intro x y hxy
  ext i
  have hi : i.val < m := lt_of_lt_of_le i.isLt hnm
  have h := congr_fun hxy ⟨i.val, hi⟩
  simpa [padLin, pad, i.isLt] using h

private theorem hammingDist_le_padLin {n m : ℕ} (hnm : n ≤ m)
    (x y : Fin n → ZMod 2) :
    hammingDist x y ≤ hammingDist (padLin n m x) (padLin n m y) := by
  simp only [hammingDist]
  refine Finset.card_le_card_of_injOn (Fin.castLE hnm) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [padLin, pad, i.isLt] using hi
  · intro i _ j _ hij
    exact Fin.castLE_injective hnm hij

theorem OMA.solution : OMA.R_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl_R1.H1 := by
  intro n m d e hnm hed
  unfold A2Lin
  apply csSup_le_csSup
  · refine ⟨2 ^ m, ?_⟩
    rintro k ⟨L, _, rfl⟩
    calc
      Nat.card L ≤ Nat.card (Fin m → ZMod 2) := by
        let _ : Fintype L := Fintype.ofFinite L
        simpa [Nat.card_eq_fintype_card] using
          Fintype.card_le_of_injective (Subtype.val : L → Fin m → ZMod 2) Subtype.val_injective
      _ = 2 ^ m := by simp [Nat.card_eq_fintype_card, ZMod.card]
  · refine ⟨1, ⊥, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Submodule.mem_bot] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · simp
  · rintro k ⟨L, hdist, rfl⟩
    refine ⟨L.map (padLin n m), ?_, ?_⟩
    · rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ huv
      have hxy : x ≠ y := fun h => huv (congr_arg (padLin n m) h)
      exact le_trans hed (le_trans (hdist x hx y hy hxy) (hammingDist_le_padLin hnm x y))
    · exact (Nat.card_congr (Submodule.equivMapOfInjective (padLin n m) (padLin_injective hnm) L).toEquiv).symm
