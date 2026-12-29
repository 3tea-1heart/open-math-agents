import OMAStatements.S_mo_345716_c2

namespace OMA.P_mo_345716_c2
open OMA.S_mo_345716_c2 MvPolynomial

lemma eval_M {p d : ℕ} (c : ZMod p) (x : Fin d → ZMod p) :
    eval x (M c) = ∑ i, x i ^ 2 - c := by simp [M]

lemma eval_L {p d : ℕ} (a : Fin d → ZMod p) (a₀ : ZMod p) (x : Fin d → ZMod p) :
    eval x (L a a₀) = ∑ i, a i * x i + a₀ := by simp [L]

/-- a zero with nonzero `i`-th coordinate, built from two coordinates -/
lemma two {p d : ℕ} {c : ZMod p} {i j : Fin d} (hij : i ≠ j) {u v : ZMod p} (hu : u ≠ 0)
    (h : u ^ 2 + v ^ 2 = c) : ∃ x : Fin d → ZMod p, ∑ k, x k ^ 2 = c ∧ x i ≠ 0 := by
  refine ⟨fun k => if k = i then u else if k = j then v else 0, ?_, by simpa using hu⟩
  rw [← h, Fintype.sum_eq_add i j hij]
  · simp [hij.symm]
  · rintro k ⟨h1, h2⟩
    simp [h1, h2]

lemma root {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (c : ZMod p)
    (hex : ¬ (d = 2 ∧ c = 0 ∧ p % 4 = 3)) (i : Fin d) :
    ∃ x : Fin d → ZMod p, ∑ k, x k ^ 2 = c ∧ x i ≠ 0 := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne i
  by_cases hc : c = 0
  · by_cases hp : p % 4 = 3
    · have hd3 : 2 < d := by
        rcases hd.lt_or_eq with h | h
        · exact h
        · exact absurd ⟨h.symm, hc, hp⟩ hex
      obtain ⟨k, hk⟩ : ∃ k : Fin d, k ∉ ({i, j} : Finset (Fin d)) := by
        by_contra hcon
        push Not at hcon
        have h1 := Finset.card_le_card (fun x _ => hcon x : (Finset.univ : Finset (Fin d)) ⊆ _)
        have h2 := Finset.card_le_two (a := i) (b := j)
        simp at h1
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      obtain ⟨u, v, h⟩ := ZMod.sq_add_sq p (-1)
      refine ⟨fun l => if l = i then 1 else if l = j then u else if l = k then v else 0, ?_,
        by simp⟩
      have hs : ∀ l : Fin d, (if l = i then (1 : ZMod p) else if l = j then u
          else if l = k then v else 0) ^ 2 =
          (if l = i then 1 else 0) + (if l = j then u ^ 2 else 0)
            + (if l = k then v ^ 2 else 0) := by
        intro l
        by_cases h1 : l = i
        · subst h1; simp [hj.symm, Ne.symm hk.1]
        · by_cases h2 : l = j
          · subst h2; simp [h1, Ne.symm hk.2]
          · by_cases h3 : l = k <;> simp [h1, h2, h3, hk.1, hk.2]
      simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hc]
      linear_combination h
    · obtain ⟨v, hv⟩ := ZMod.exists_sq_eq_neg_one_iff.2 hp
      exact two hj.symm one_ne_zero (v := v) (by rw [hc]; linear_combination -hv)
  · obtain ⟨u, v, h⟩ := ZMod.sq_add_sq p c
    by_cases hu : u = 0
    · refine two hj.symm (u := v) (v := u) ?_ (by rw [← h]; ring)
      rintro rfl
      exact hc (by rw [← h, hu]; ring)
    · exact two hj.symm hu h

end OMA.P_mo_345716_c2

open OMA.S_mo_345716_c2 OMA.P_mo_345716_c2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_345716_c2.main := by
  intro p d hp hp2 hd c a a₀ hL
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  simp only [eval_M, eval_L]
  constructor
  · intro H
    by_cases hex : d = 2 ∧ c = 0 ∧ p % 4 = 3
    · refine ⟨hex.1, hex.2.1, hex.2.2, ?_⟩
      simpa using H 0 (by simp [hex.2.1])
    · exfalso
      have ha : ∀ i, a i = 0 := by
        intro i
        obtain ⟨x, hx, hxi⟩ := root hd c hex i
        have e1 := H x (by rw [hx, sub_self])
        have e2 := H (Function.update x i (-x i)) (by
          rw [← hx, sub_eq_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk])
        have e3 : ∑ k, a k * x k - ∑ k, a k * Function.update x i (-x i) k
            = 2 * (a i * x i) := by
          rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
          · simp; ring
          · intro k hk
            simp [hk]
        have e4 : 2 * (a i * x i) = 0 := by rw [← e3]; linear_combination e1 - e2
        simpa [h2, hxi] using e4
      obtain ⟨x, hx, -⟩ := root hd c hex ⟨0, by omega⟩
      have e := H x (by rw [hx, sub_self])
      simp only [ha, zero_mul, Finset.sum_const_zero, zero_add] at e
      exact hL (by simp [L, ha, e])
  · rintro ⟨rfl, rfl, hp4, rfl⟩ x hx
    have hns : ¬ IsSquare (-1 : ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.1 h hp4
    simp only [Fin.sum_univ_two, sub_zero] at hx
    have h1 : x 1 = 0 := by
      by_contra h
      exact hns ⟨x 0 / x 1, by field_simp; linear_combination -hx⟩
    have h0 : x 0 = 0 := by simpa [h1] using hx
    simp [h0, h1]
