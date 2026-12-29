import OMAReductions.R_mo_373083_R1

-- Step mo-373083.R1.H3: hypothesis H3 of reduction mo-373083.R1
-- Credit: @dr-jun
-- H3 := ∀ (m : ℕ), 3 ≤ m → ∀ (x y : PolygonFace m), x < y →     let r := polyRank y - polyRank x     let κ := eulerKernel (@polyRank m)     (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),         κ x z * barInv polyRank κ z y) = -κ x y - barInv polyRank κ x y ∧     κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =       X ^ r - 1 + (if r = 3 then C ((m : ℤ) - 3) * (X ^ 2 - X) else 0)

section

open Polynomial OMA.S_mo_373083
open scoped Classical

private lemma rv (d : ℕ) : revPoly d ((X - 1 : Polynomial ℤ) ^ d) = (1 - X) ^ d := by
  rw [sub_eq_neg_add 1, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ d := by simpa [Nat.lt_succ_iff] using hk
  rw [sub_eq_add_neg X, ← C_1, ← C_neg, coeff_X_add_C_pow, Nat.sub_sub_self hk,
    Nat.choose_symm hk]
  simp
  ring

theorem OMA.solution : OMA.R_mo_373083_R1.H3 := by
  intro m hm x y hxy
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hS : Finset.univ.filter (fun z => x < z ∧ z < y) = (match x, y with
      | .bot, .edge j => {.vert j, .vert (j + 1)}
      | .vert i, .top => {.edge i, .edge (i - 1)}
      | .bot, .top => Finset.univ.image .vert ∪ Finset.univ.image .edge
      | _, _ => ∅) := by
    ext z
    cases x <;> cases y <;> cases z <;>
      simp [lt_iff_le_and_ne, LE.le, polyLE, eq_sub_iff_add_eq] at hxy ⊢ <;>
      simp [Fin.ext_iff, Fin.val_add, eq_comm]
  simp only [barInv, eulerKernel, rv, hS]
  cases x <;> cases y <;> simp [lt_iff_le_and_ne, LE.le, polyLE] at hxy <;>
    simp [polyRank, Finset.sum_union, Finset.sum_image, Finset.disjoint_left,
      Function.Injective, eq_sub_iff_add_eq] <;>
    (try constructor) <;> ring

end
