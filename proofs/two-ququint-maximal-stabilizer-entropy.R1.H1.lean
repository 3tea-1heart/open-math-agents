import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1
import Mathlib

-- Step two-ququint-maximal-stabilizer-entropy.R1.H1: sparse states (2 ≤ |supp ψ| ≤ 5)
-- Credit: @longvvy

/-!
Proof of `two-ququint-maximal-stabilizer-entropy.R1.H1`.

For any normalized state `ψ : (ZMod 5)² → ℂ` with support size at most `5`, let
`p x = ‖ψ x‖²`, `S = ∑ x, p x²`, `c u = ∑ x, p (x + u) * p x`, and
`a u v = ‖∑ x, conj(ψ (x + u)) * ω^(v · x) * ψ x‖²`.

1. `ω` is a primitive fifth root of unity, so character orthogonality on `(ZMod 5)²`
   and Parseval give `∑ v, a u v = 25 * c u` for every `u`.
2. In particular, `a 0 0 = 1`, `∑ v ≠ 0, a 0 v = 25 * S - 1`, and
   `∑ u ≠ 0, c u = 1 - S`.
3. By Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq`) on the support of size at most `5`,
   `S ≥ 1 / 5`.
4. Applying Cauchy-Schwarz to `a 0 v` (`v ≠ 0`), to `a u v` (`v ∈ F²`), and
   to `c u` (`u ≠ 0`) gives
   `24 * 25 * purity ψ ≥ 24 + (25 * S - 1)² + 25 * (1 - S)² ≥ 56 > 24 * 25 * (49 / 625)`
   for all `S ≥ 1 / 5`.
-/

namespace OMA.TwoQuquintR1H1

open OMA.S_two_ququint_maximal_stabilizer_entropy

private lemma hω : IsPrimitiveRoot ω 5 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

private lemma omega_pow_val_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hω.pow_eq_one]

private lemma sum_omega_zmod5 (c : ZMod 5) :
    ∑ t : ZMod 5, ω ^ (t * c).val = if c = 0 then 5 else 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  split_ifs with hc
  · simp [hc]
  · rw [Fintype.sum_equiv (Equiv.mulRight₀ c hc) (fun t => ω ^ (t * c).val) (fun s => ω ^ s.val)
      fun _ => rfl]
    exact (Fin.sum_univ_eq_sum_range (ω ^ ·) 5).trans (hω.geom_sum_eq_zero (by norm_num))

private lemma sum_omega_dot (z : F2) :
    ∑ v : F2, ω ^ (dot v z).val = if z = 0 then 25 else 0 := by
  have h : ∀ v : F2, ω ^ (dot v z).val = ∏ i, ω ^ (v i * z i).val := fun v => by
    rw [Fin.prod_univ_two, ← omega_pow_val_add, dot, Fin.sum_univ_two]
  simp_rw [h]
  rw [← Fintype.prod_sum fun i (t : ZMod 5) => ω ^ (t * z i).val]
  simp only [sum_omega_zmod5, Fin.prod_univ_two]
  by_cases h0 : z 0 = 0 <;> by_cases h1 : z 1 = 0 <;> norm_num [h0, h1, funext_iff, Fin.forall_fin_two]

private lemma star_omega_mul_omega (v x y : F2) :
    star (ω ^ (dot v y).val) * ω ^ (dot v x).val = ω ^ (dot v (x - y)).val := by
  have : dot v x = dot v y + dot v (x - y) := by
    simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring
  rw [this, omega_pow_val_add, ← mul_assoc, Complex.star_def, Complex.conj_mul', norm_pow,
    hω.norm'_eq_one (by norm_num)]
  simp

private lemma parseval (ψ : F2 → ℂ) (u : F2) :
    ∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 =
      25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ x, ∑ y, star (ψ (x + u)) * ψ x * star (star (ψ (y + u)) * ψ y) *
        ∑ v : F2, ω ^ (dot v (x - y)).val := by
      simp_rw [← Complex.mul_conj', starRingEnd_apply, star_sum, Finset.sum_mul_sum,
        Finset.mul_sum, ← star_omega_mul_omega, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by
      simp_rw [sum_omega_dot, sub_eq_zero, mul_ite, mul_zero, Fintype.sum_ite_eq,
        ← Complex.mul_conj', starRingEnd_apply, star_mul', star_star, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

private lemma main : OMA.R_two_ququint_maximal_stabilizer_entropy_R1.H1 := by
  classical
  intro ψ hψ _ hsupp_le
  unfold IsNormalized at hψ
  let p : F2 → ℝ := fun x => ‖ψ x‖ ^ 2
  let S : ℝ := ∑ x : F2, p x ^ 2
  let c : F2 → ℝ := fun u => ∑ x : F2, p (x + u) * p x
  let a : F2 → F2 → ℝ := fun u v =>
    ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2
  have hc0 : c 0 = S := by simp [c, S, sq]
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg (p x)
  have hS_lb : 1 ≤ 5 * S := by
    let supp : Finset F2 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
    have h1 : ∑ x ∈ supp, p x = ∑ x, p x :=
      Finset.sum_filter_of_ne fun x _ h hx => h (by simp [p, hx])
    have h2 := sq_sum_le_card_mul_sum_sq (s := supp) (f := p)
    have h3 : ∑ x ∈ supp, p x ^ 2 ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg (p x)
    have h4 : (supp.card : ℝ) ≤ 5 := by exact_mod_cast hsupp_le
    rw [h1, show ∑ x, p x = 1 from hψ] at h2
    nlinarith
  have hE : (({0}ᶜ : Finset F2).card : ℝ) = 24 := by simp [Finset.card_compl, F2]
  have ha00 : a 0 0 = 1 := by
    simp only [a, add_zero, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
      pow_zero, mul_one, ← starRingEnd_apply, Complex.conj_mul']
    rw [show ∑ x, (‖ψ x‖ : ℂ) ^ 2 = 1 by exact_mod_cast hψ]
    simp
  have hN : ∑ u, c u = 1 := by
    simp only [c, p]
    rw [Finset.sum_comm, ← hψ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, Fintype.sum_equiv (Equiv.addLeft x) (fun u => ‖ψ (x + u)‖ ^ 2)
      (‖ψ ·‖ ^ 2) fun _ => rfl, hψ, one_mul]
  have ha_sum : ∀ u, ∑ v, a u v = 25 * c u := fun u => parseval ψ u
  have ha0 : ∑ v ∈ {0}ᶜ, a 0 v = 25 * S - 1 := by
    linarith [Fintype.sum_eq_add_sum_compl 0 (a 0), ha_sum 0]
  have hc : ∑ u ∈ {0}ᶜ, c u = 1 - S := by
    linarith [Fintype.sum_eq_add_sum_compl 0 c]
  have h1 : (25 * S - 1) ^ 2 ≤ 24 * ∑ v ∈ {0}ᶜ, a 0 v ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := {0}ᶜ) (f := a 0)
    rwa [ha0, hE] at h
  have h2 : (1 - S) ^ 2 ≤ 24 * ∑ u ∈ {0}ᶜ, c u ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := {0}ᶜ) (f := c)
    rwa [hc, hE] at h
  have h3 : 25 * ∑ u ∈ {0}ᶜ, c u ^ 2 ≤ ∑ u ∈ {0}ᶜ, ∑ v, a u v ^ 2 := by
    rw [Finset.mul_sum]
    gcongr with u
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a u)
    rw [ha_sum u] at h
    norm_num [F2] at h
    linarith
  rw [show purity ψ = 1 / 25 * ∑ u, ∑ v, a u v ^ 2 by simp only [purity, a, ← pow_mul],
    Fintype.sum_eq_add_sum_compl 0 fun u => ∑ v, a u v ^ 2,
    Fintype.sum_eq_add_sum_compl 0 fun v => a 0 v ^ 2, ha00]
  nlinarith

end OMA.TwoQuquintR1H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1.H1 :=
  OMA.TwoQuquintR1H1.main
