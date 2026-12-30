import OMAStatements.S_mo_201554_c2
import Mathlib
open Polynomial TensorProduct
namespace OMA.P_mo_201554_c2

/-- the functional `s^a ↦ a!` -/
noncomputable def l : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun n => (n.factorial : ℚ) • LinearMap.id)

lemma l_mon (n : ℕ) (c : ℚ) : l (C c * X ^ n) = c * n.factorial := by
  rw [C_mul_X_pow_eq_monomial, l, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp [mul_comm]
  · simp

lemma l_X (n : ℕ) : l (X ^ n) = n.factorial := by simpa using l_mon n 1

noncomputable def z (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (n.descFactorial k : ℚ) * x ^ (n - k)

lemma z_succ (x : ℚ) (n : ℕ) : z x (n + 1) = (n + 1) * z x n + x ^ (n + 1) := by
  unfold z
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.succ_descFactorial_succ]
    push_cast
    ring
  · simp

lemma l_pow (x : ℚ) (n : ℕ) : l ((X + C x) ^ n) = z x n := by
  rw [add_pow, map_sum, z]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (X : ℚ[X]) ^ k * C x ^ (n - k) * (n.choose k : ℚ[X])
      = C (x ^ (n - k) * n.choose k) * X ^ k := by
    simp only [C_mul, C_pow, map_natCast]; ring
  rw [this, l_mon, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

abbrev A := ℚ[X] ⊗[ℚ] ℚ[X]

noncomputable def L : A →ₗ[ℚ] ℚ := LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map l l

lemma L_tmul (f g : ℚ[X]) : L (f ⊗ₜ g) = l f * l g := by simp [L]

noncomputable def s : A := X ⊗ₜ 1
noncomputable def t : A := 1 ⊗ₜ X

lemma L_p (a b c : ℕ) : L ((s + t) ^ a * (s ^ b * t ^ c)) * (b + c + 1).factorial
    = b.factorial * c.factorial * (a + b + c + 1).factorial := by
  induction a generalizing b c with
  | zero =>
    simp [s, t, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, L_tmul, l_X]
  | succ a ih =>
    have h1 := ih (b + 1) c
    have h2 := ih b (c + 1)
    have e : (s + t) ^ (a + 1) * (s ^ b * t ^ c) =
      (s + t) ^ a * (s ^ (b + 1) * t ^ c) + (s + t) ^ a * (s ^ b * t ^ (c + 1)) := by ring
    rw [e, map_add]
    rw [show b + 1 + c + 1 = (b + c + 1) + 1 by ring, Nat.factorial_succ (b + c + 1),
      Nat.factorial_succ b, show a + (b + 1) + c + 1 = a + 1 + b + c + 1 by ring] at h1
    rw [show b + (c + 1) + 1 = (b + c + 1) + 1 by ring, Nat.factorial_succ (b + c + 1),
      Nat.factorial_succ c, show a + b + (c + 1) + 1 = a + 1 + b + c + 1 by ring] at h2
    push_cast at h1 h2
    have : ((b : ℚ) + c + 1 + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    linear_combination h1 + h2

lemma L_pq (k m : ℕ) : L ((s + t) ^ k * (s * t) ^ m)
    = (m.factorial : ℚ) ^ 2 * k.factorial * (k + 2 * m + 1).choose k := by
  have h := L_p k m m
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + 2 * m + 1 by omega)
  rw [show k + 2 * m + 1 - k = m + m + 1 by omega] at h2
  rw [show k + m + m + 1 = k + 2 * m + 1 by ring, ← h2] at h
  have : ((m + m + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [mul_pow]
  apply mul_right_cancel₀ this
  rw [h]; push_cast; ring

/-- inner sum -/
noncomputable def c (x : ℚ) (n j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℚ) * (j - i).factorial *
    (2 * n + 1 - i - j).choose (j - i) * x ^ (i + j)

/-- `(x^2 + x p)^j q^m`-/
lemma L_inner (x : ℚ) (n j : ℕ) (hj : j ≤ n) :
    L ((algebraMap ℚ A (x ^ 2) + algebraMap ℚ A x * (s + t)) ^ j * (s * t) ^ (n - j))
      = ((n - j).factorial : ℚ) ^ 2 * c x n j := by
  rw [add_pow, Finset.sum_mul, map_sum, c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  have : algebraMap ℚ A (x ^ 2) ^ i * (algebraMap ℚ A x * (s + t)) ^ (j - i) * (j.choose i : A)
      * (s * t) ^ (n - j) = (x ^ (i + j) * j.choose i) • ((s + t) ^ (j - i) * (s * t) ^ (n - j)) := by
    have e := Algebra.smul_def (x ^ (i + j) * j.choose i : ℚ) ((s + t) ^ (j - i) * (s * t) ^ (n - j))
    rw [e, show i + j = 2 * i + (j - i) by omega, mul_pow]
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [this, map_smul, L_pq, smul_eq_mul, show j - i + 2 * (n - j) + 1 = 2 * n + 1 - i - j by omega]
  ring

lemma Q_eq (x : ℚ) : ((X + C x : ℚ[X]) ⊗ₜ[ℚ] (X + C x : ℚ[X]) : A)
    = (algebraMap ℚ A (x ^ 2) + algebraMap ℚ A x * (s + t)) + s * t := by
  have h1 : ((X + C x : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]) : A) = s + algebraMap ℚ A x := by
    rw [TensorProduct.add_tmul]; rfl
  have h2 : ((1 : ℚ[X]) ⊗ₜ[ℚ] (X + C x : ℚ[X]) : A) = t + algebraMap ℚ A x := by
    rw [TensorProduct.tmul_add, Algebra.TensorProduct.algebraMap_apply']; rfl
  have h3 : ((X + C x : ℚ[X]) ⊗ₜ[ℚ] (X + C x : ℚ[X]) : A)
     = ((X + C x : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) * ((1 : ℚ[X]) ⊗ₜ[ℚ] (X + C x : ℚ[X])) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h3, h1, h2, map_pow]; ring

lemma sq1 (x : ℚ) (n : ℕ) : z x n ^ 2 = ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℚ) * (n - j).factorial ^ 2 * c x n j := by
  have : z x n ^ 2 = L (((X + C x : ℚ[X]) ⊗ₜ[ℚ] (X + C x : ℚ[X]) : A) ^ n) := by
    rw [Algebra.TensorProduct.tmul_pow, L_tmul, l_pow, sq]
  rw [this, Q_eq, add_pow, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  rw [← nsmul_eq_mul', map_nsmul, L_inner x n j hj, nsmul_eq_mul]; ring

lemma sq2 (x : ℚ) (n : ℕ) : (n + 1) * (z x (n + 1) - x * z x n) ^ 2 =
    ∑ j ∈ Finset.range (n + 1),
    ((n + 1 : ℕ) - j : ℚ) * ((n + 1).choose j : ℚ) * (n + 1 - j).factorial ^ 2 * c x (n + 1) j := by
  have h0 : l (X * (X + C x) ^ n) = z x (n + 1) - x * z x n := by
    have : (X * (X + C x) ^ n : ℚ[X]) = (X + C x) ^ (n + 1) - x • (X + C x) ^ n := by
      rw [smul_eq_C_mul]; ring
    rw [this, map_sub, map_smul, l_pow, l_pow, smul_eq_mul]
  have : (z x (n + 1) - x * z x n) ^ 2
      = L (s * t * ((X + C x : ℚ[X]) ⊗ₜ[ℚ] (X + C x : ℚ[X]) : A) ^ n) := by
    rw [Algebra.TensorProduct.tmul_pow, s, t, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, L_tmul, one_mul, mul_one, h0, sq]
  rw [this, Q_eq, add_pow, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  have e : s * t * ((algebraMap ℚ A (x ^ 2) + algebraMap ℚ A x * (s + t)) ^ j * (s * t) ^ (n - j) *
      (n.choose j : A)) = n.choose j • ((algebraMap ℚ A (x ^ 2) + algebraMap ℚ A x * (s + t)) ^ j *
      (s * t) ^ (n + 1 - j)) := by
    rw [nsmul_eq_mul, show n + 1 - j = n - j + 1 by omega, pow_succ]; ring
  rw [e, map_nsmul, nsmul_eq_mul, L_inner x (n + 1) j (by omega)]
  have hc : ((n + 1 : ℕ) : ℚ) * n.choose j = (n + 1).choose j * ((n + 1 : ℕ) - j : ℚ) := by
    have := Nat.choose_mul_succ_eq n j
    rw [← Nat.cast_sub (by omega), mul_comm]
    exact_mod_cast this
  push_cast at hc ⊢
  linear_combination (((n + 1 - j).factorial : ℚ) ^ 2 * c x (n + 1) j) * hc

lemma z_refl (x : ℚ) (n : ℕ) : z x n =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (n - i).factorial * x ^ i := by
  rw [z, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  rw [show n + 1 - 1 - i = n - i by omega, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm hi, show n - (n - i) = i by omega]
  push_cast; ring

lemma z_der (x : ℚ) (n : ℕ) : (n + 1) * x * z x n =
    ∑ i ∈ Finset.range (n + 2), (i : ℚ) * (((n + 1).choose i : ℚ) * (n + 1 - i).factorial * x ^ i) := by
  rw [Finset.sum_range_succ', z_refl, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((n : ℚ) + 1) * n.choose i = (n + 1).choose (i + 1) * (i + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  rw [show n + 1 - (i + 1) = n - i by omega]
  push_cast
  linear_combination ((n - i).factorial * x ^ (i + 1)) * h

lemma c_top (x : ℚ) (n : ℕ) : c x (n + 1) (n + 1) =
    (n + 2) * x ^ (n + 1) * z x (n + 1) - (n + 1) * x ^ (n + 2) * z x n := by
  have h : ((n : ℚ) + 1) * x ^ (n + 2) * z x n = x ^ (n + 1) * ((n + 1) * x * z x n) := by ring
  rw [h, z_der, z_refl, c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n + 1 := by simpa [Nat.lt_succ_iff] using hi
  rw [show 2 * (n + 1) + 1 - i - (n + 1) = (n + 1 - i) + 1 by omega, Nat.choose_succ_self_right]
  push_cast [Nat.cast_sub hi]
  ring

/-- the double sum of the statement, over the rationals -/
noncomputable def r (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j + 1),
      ((n - j).factorial * (n - j - 1).factorial * (j - i).factorial *
        (n - 2).choose j * j.choose i * (2 * n + 1 - i - j).choose (j - i) : ℕ) * x ^ (i + j)

lemma r_eq (x : ℚ) (n : ℕ) : ((n : ℚ) + 2) * (n + 1) * r x (n + 2) =
    ∑ j ∈ Finset.range (n + 1), ((n + 1 : ℚ) - j) * ((n + 2).choose j : ℚ) *
      (n + 2 - j).factorial ^ 2 * c x (n + 2) j := by
  rw [r, Finset.mul_sum]
  refine Finset.sum_congr (by simp) fun j hj => ?_
  have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [c, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := Nat.choose_mul_succ_eq (j + m) j
  have h2 := Nat.choose_mul_succ_eq (j + m + 1) j
  rw [show j + m + 1 - j = m + 1 by omega] at h1
  rw [show j + m + 1 + 1 - j = m + 2 by omega] at h2
  rw [show j + m + 2 - j - 1 = m + 1 by omega, show j + m + 2 - j = m + 2 by omega,
    show j + m + 2 - 2 = j + m by omega, Nat.factorial_succ (m + 1)]
  have h3 : ((j : ℚ) + m + 2) * (j + m + 1) * (j + m).choose j
      = (j + m + 2).choose j * (m + 2) * (m + 1) := by
    have h1' : ((j + m).choose j : ℚ) * (j + m + 1) = (j + m + 1).choose j * (m + 1) := by
      exact_mod_cast h1
    have h2' : ((j + m + 1).choose j : ℚ) * (j + m + 1 + 1) = (j + m + 2).choose j * (m + 2) := by
      exact_mod_cast h2
    linear_combination (j + m + 2 : ℚ) * h1' + (m + 1 : ℚ) * h2'
  push_cast
  linear_combination ((m + 2 : ℚ) * (m + 1).factorial ^ 2 * (j - i).factorial * j.choose i *
    (2 * (j + m + 2) + 1 - i - j).choose (j - i) * x ^ (i + j)) * h3

lemma key (x : ℚ) (n : ℕ) : r x (n + 2) =
    x ^ 2 * z x (n + 1) * z x n - 2 * x * z x (n + 2) * z x n + z x (n + 2) * z x (n + 1) := by
  have h1 := sq1 x (n + 2)
  have h2 := sq2 x (n + 1)
  rw [Finset.sum_range_succ] at h1
  have h3 := r_eq x n
  have h4 : ((n + 1 : ℕ) + 1 : ℚ) * (z x (n + 1 + 1) - x * z x (n + 1)) ^ 2 - z x (n + 2) ^ 2
      = ((n : ℚ) + 2) * (n + 1) * r x (n + 2) - c x (n + 2) (n + 2) := by
    rw [h1, h2, h3, ← sub_sub, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, Nat.factorial_zero]
    rw [add_sub_assoc, sub_eq_add_neg (Finset.sum _ _)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · push_cast; ring
    · push_cast; ring
  have h5 := c_top x (n + 1)
  have e1 := z_succ x (n + 1)
  have e2 := z_succ x n
  have hn : ((n : ℚ) + 2) * (n + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [show n + 1 + 1 = n + 2 by ring] at *
  push_cast at *
  rw [h5, e1, e2] at h4
  rw [e1, e2]
  linear_combination -h4

end OMA.P_mo_201554_c2

open OMA.P_mo_201554_c2 OMA.S_mo_201554_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201554_c2.main := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hZ : ∀ (x : ℚ) (m : ℕ), Polynomial.eval₂ (Int.castRingHom ℚ) x (Z m) = z x m := by
    intro x m
    simp [Z, z, Polynomial.eval₂_finset_sum]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_map, Polynomial.eval_map]
  have h := key x n
  rw [D, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_ofNat, hZ]
  rw [← h, r, Polynomial.eval₂_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_natCast, Polynomial.eval₂_X_pow]
  rfl
