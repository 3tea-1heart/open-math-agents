import OMAStatements.S_mo_264804
import Mathlib

/-! The counterexample is again a multiple of the W state, but it is defined as `∑ l, ω^(2l) • x l ⊗ x l ⊗ x l` with `ω` a primitive cube root of unity and
`x l = (a, ω^l b)`, `a² = 2/3`, `b² = 1/3`. So `projNorm W ≤ 3` holds by definition, with no tensor identity to check, and the coordinates (`t`) follow from
`1 + ω + ω² = 0`. The squared Hilbert norm is 4 and `R` gives `injNorm W ≤ 4/3`. A decomposition as in the question would then have every `‖l i‖` equal
to 0 or 4/3 with the squares adding up to 4, that is, `4 n = 9` for a natural number `n`. -/

open OMA.S_mo_264804 TensorProduct Finset
theorem R {a g c d e f r : ℝ} (q : r ^ 2 = 1 / 3) (i : a ^ 2 + g ^ 2 ≤ 1) (j : c ^ 2 + d ^ 2 ≤ 1) (k : e ^ 2 + f ^ 2 ≤ 1) (l : 0 ≤ d * f) : 2 * r * (a * c * f + a * d * e + g * (c * e)) ≤ 4 / 3 := by
  have m : (c * f + d * e) ^ 2 + (c * e) ^ 2 ≤ 4 / 3 := by nlinarith [mul_le_mul j k (by positivity) one_pos.le, sq_nonneg (d * f - 1 / 3), sq_nonneg (c - e), sq_nonneg (d - f)]
  nlinarith [sq_nonneg (2 * r * a - (c * f + d * e)), sq_nonneg (2 * r * g - c * e), mul_le_mul_of_nonneg_left i (sq_nonneg r)]

theorem OMA.solution : type_of% @OMA.S_mo_264804.main := by
  have ⟨ω, w⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by simp)⟩
  have o := w.norm'_eq_one (by simp)
  have h := w.geom_sum_eq_zero (by simp)
  have G (r : ℂ) : ∃ a : ℂ, a ^ 2 = r ∧ ‖a‖ ^ 2 = ‖r‖ := (IsAlgClosed.exists_pow_nat_eq r two_pos).imp fun a p ↦ ⟨p, by simp [← p]⟩
  have ⟨a, p, p'⟩ := G (2 / 3)
  have ⟨b, q, q'⟩ := G (1 / 3)
  have s (x y z : H) i j k : toCoord3 ((x ⊗ₜ y) ⊗ₜ z) i j k = x i * y j * z k := rfl
  let x (l : Fin 3) : H := !₂[a, ω ^ (l : ℕ) * b]
  let W := ∑ l : Fin 3, ω ^ (2 * l : ℕ) • ((x l ⊗ₜ[ℂ] x l) ⊗ₜ[ℂ] x l)
  have t i j k : toCoord3 W i j k = if (i : ℕ) + j + k = 1 then 2 * b else 0 := by
    simp [sum_range_succ] at h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [W, x, s, Fin.sum_univ_three] <;> grind
  have n (u : H) := EuclideanSpace.norm_sq_eq u
  refine ⟨W, fun ⟨N, _, l, _, _, _, _, _, A, B, C⟩ ↦ ?_⟩
  have h i : ‖l i‖ ≤ 4 / 3 := (C ▸ le_sup' (‖l ·‖) (mem_univ i)).trans <| csSup_le ⟨_, 0, 0, 0, by simp, by simp, by simp, rfl⟩ (by
    rintro _ ⟨u, v, z, i, j, k, rfl⟩
    simp [innerT, t, s, Fin.sum_univ_two]
    apply norm_add₃_le.trans
    simp only [← sq_le_one_iff₀ (norm_nonneg _), n, Fin.sum_univ_two] at i j k
    simp
    norm_num at q'
    linarith [R q' i j k (by positivity)])
  have P : projNorm W ≤ 3 := csInf_le ⟨0, by rintro _ ⟨m, c, _, _, _, _, _, rfl⟩; positivity⟩ ⟨3, _, x, x, x, fun j ↦ by rw [and_self, and_self, ← sq_le_one_iff₀ (by simp), n]; simp [x, o, p', q']; norm_num, rfl, by simp [o]⟩
  rw [hilbNorm, Real.sqrt_inj (by positivity) (by positivity)] at B
  simp [t, Fin.sum_univ_two, mul_pow, q'] at B
  choose m e using fun i ↦ show ∃ m : ℕ, ‖l i‖ ^ 2 = 16 / 9 * m by
    have f i := mul_nonneg (norm_nonneg (l i)) (sub_nonneg.2 (h i))
    have g := single_le_sum (fun i _ ↦ f i) (mem_univ i)
    simp [mul_sub, ← sq, ← sum_mul, ← B] at g
    obtain g | g := mul_eq_zero.1 (show ‖l i‖ * (4 / 3 - ‖l i‖) = 0 by linarith [f i])
    · use 0; grind
    · use 1; grind
  have : 4 * ∑ i, m i = 9 := by
    simp only [e, ← mul_sum] at B
    rify
    linarith
  omega
