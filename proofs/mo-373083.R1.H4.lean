import OMAReductions.R_mo_373083_R1

-- Step mo-373083.R1.H4: hypothesis H4 of reduction mo-373083.R1
-- Credit: @dr-jun
-- H4 := ∀ (m : ℕ), 3 ≤ m → ∀ (x y : UniformMatroid3 m), x < y →     let r := u3Rank y - u3Rank x     let κ := charKernelU3 m     (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),         κ x z * barInv u3Rank κ z y) = -κ x y - barInv u3Rank κ x y ∧     κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =       X ^ r - 1 + (if r = 3 then C (((m.choose 2 : ℕ) : ℤ) - m) * (X ^ 2 - X) else 0)

section

open Polynomial OMA.S_mo_373083
open scoped Classical

private lemma su {m : ℕ} (g : UniformMatroid3 m → Polynomial ℤ) :
    ∑ z, g z = g .bot + ∑ i, g (.atom i) + ∑ p, g (.line p) + g .top := by
  refine (Finset.sum_map _ _ _).trans ?_
  simp [Fintype.sum_sum_type, add_assoc]

private lemma r2 (a : ℤ) : revPoly 2 ((X - 1) * (X - C a)) = (1 - X) * (1 - C a * X) := by
  simp [revPoly, Finset.sum_range_succ, sub_mul, mul_sub, coeff_X, -eq_intCast]
  ring

private lemma r3 (a b c : ℤ) :
    revPoly 3 (X ^ 3 - C a * X ^ 2 + C b * X - C c) = 1 - C a * X + C b * X ^ 2 - C c * X ^ 3 := by
  simp [revPoly, Finset.sum_range_succ, coeff_X_pow, coeff_X, -eq_intCast]
  ring

private lemma cl {m : ℕ} (i : Fin m) :
    (Finset.univ.filter fun p : {p : Fin m × Fin m // p.1 < p.2} => i = p.1.1 ∨ i = p.1.2).card =
      m - 1 := by
  rw [← (by simp : (Finset.univ.erase i).card = m - 1)]
  refine Finset.card_nbij (fun p => if i = p.1.1 then p.1.2 else p.1.1) (fun p h => by grind)
    (fun a ha b hb h => by grind) (fun k hk => ?_)
  rcases lt_trichotomy i k with h | rfl | h
  · exact ⟨⟨(i, k), h⟩, by simp, by simp⟩
  · simp at hk
  · exact ⟨⟨(k, i), h⟩, by simp, by simp [h.ne']⟩

theorem OMA.solution : OMA.R_mo_373083_R1.H4 := by
  intro m hm x y hxy
  have r1 : revPoly 1 (X - 1 : Polynomial ℤ) = 1 - X := by
    simp [revPoly, Finset.sum_range_succ, coeff_X, coeff_one, sub_eq_add_neg, add_comm]
  have hlt (a b : UniformMatroid3 m) : a < b ↔ u3LE a b ∧ a ≠ b := lt_iff_le_and_ne
  cases x <;> cases y <;> simp [hlt, u3LE] at hxy
  all_goals simp only [Finset.sum_filter, su, hlt, u3LE, barInv, u3Rank, charKernelU3, r1, r2, r3,
    Nat.reduceSub]
  all_goals simp
  case bot.line p =>
    have r2' : revPoly 2 ((X - 1 : Polynomial ℤ) ^ 2) = (1 - X) ^ 2 := by simpa [sq] using r2 1
    simp [Finset.sum_ite, Finset.filter_or, Finset.filter_eq', p.2.ne, r2']
    constructor <;> ring
  case bot.top =>
    have h : (m.choose 2 : Polynomial ℤ) * 2 = m * (m - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simpa using (congrArg (Nat.cast : ℕ → Polynomial ℤ) (Nat.add_one_mul_choose_eq n 1)).symm
    simp [Fintype.card_subtype, Fintype.card_product_filter_lt]
    exact ⟨by linear_combination (2 * X ^ 2 - X ^ 3 - X) * h, by ring⟩
  case atom.top i =>
    simp [Finset.sum_ite, cl, Nat.cast_pred (by omega : 0 < m)]
    constructor <;> ring

end
