import OMAStatements.S_oeis_a228557_c2

open OMA.S_oeis_a228557_c2

namespace OMA.P_oeis_a228557_c2

lemma prime_pair_mod (s : ℕ) (hs : s.Prime) (ht : (s + 22).Prime) : s % 3 = 1 := by
  have prime_multiple (p : ℕ) (hp : p.Prime) (hm : p % 3 = 0) : p = 3 := by
    have h := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm)
    omega
  have h0 : s % 3 ≠ 0 := by
    intro hm
    rw [prime_multiple s hs hm] at ht
    exact (by decide : ¬ (25 : ℕ).Prime) ht
  have h2 : s % 3 ≠ 2 := by
    intro hm
    have h := prime_multiple (s + 22) ht (by omega)
    omega
  omega

lemma det_zero (k : ℕ) : D 22 (2 * (3 * k + 1)) = 0 := by
  let m := 2 * (3 * k + 1)
  change (M 22 m).det = 0
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices h : (∏ i, M 22 m (σ i) i) = 0 by rw [h, smul_zero]
  by_contra hprod
  let row (a : Fin (2 * k + 1)) : Fin m := ⟨3 * a.val, by
    have := a.isLt
    dsimp [m]
    omega⟩
  have hmod (a : Fin (2 * k + 1)) : (σ (row a)).val % 3 = 2 := by
    have hentry : M 22 m (σ (row a)) (row a) ≠ 0 := by
      intro hz
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ (row a)) hz)
    have hp : (((σ (row a)).val + 1) + ((row a).val + 1)).Prime ∧
        (((σ (row a)).val + 1) + ((row a).val + 1) + 22).Prime := by
      by_contra hn
      exact hentry (if_neg hn)
    have h := prime_pair_mod _ hp.1 hp.2
    change ((σ (row a)).val + 1 + (3 * a.val + 1)) % 3 = 1 at h
    omega
  let f (a : Fin (2 * k + 1)) : Fin (2 * k) := ⟨(σ (row a)).val / 3, by
    have h := (σ (row a)).isLt
    have hm := hmod a
    dsimp [m] at h
    omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hdiv := congrArg Fin.val hab
    change (σ (row a)).val / 3 = (σ (row b)).val / 3 at hdiv
    have hval : (σ (row a)).val = (σ (row b)).val := by
      have ha := hmod a
      have hb := hmod b
      omega
    have hr := congrArg Fin.val (σ.injective (Fin.ext hval))
    change 3 * a.val = 3 * b.val at hr
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

end OMA.P_oeis_a228557_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228557_c2.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 22 (by decide) ⟨11, by decide⟩
  exact hN (3 * N + 1) (by omega) (OMA.P_oeis_a228557_c2.det_zero N)
