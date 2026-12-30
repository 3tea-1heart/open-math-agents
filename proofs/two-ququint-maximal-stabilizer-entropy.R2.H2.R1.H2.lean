import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1

-- Step two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H2: hypothesis H2 of reduction two-ququint-maximal-stabilizer-entropy.R2.H2.R1
-- Credit: @chelindos-eng
-- Source: character and Parseval helpers adapted from proofs/two-ququint-maximal-stabilizer-entropy.R2.H1.lean (@longvvy)

/-!
# Fourier transform after a quadratic phase on two ququints

Given a symmetric map `Q : (ℤ/5ℤ)² → (ℤ/5ℤ)²` with `Q 0 = 0`, nondegeneracy of
the dot product implies `Q` is additive, and the quadratic phase
`q(x) = 3 * (Q x · x)` satisfies `q(x + v) - q(x) = Q v · x + q(v)` in `ℤ/5ℤ`.
Applying the phase `χ(-q(x))` followed by the discrete Fourier transform
produces a normalized state `φ` satisfying `W φ u v = W ψ v (Q v - u)`.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H2

open OMA.S_two_ququint_maximal_stabilizer_entropy
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1
open Finset

private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
  unfold χ ω
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (↑a.val / 5 : ℂ) = ↑k := by
    apply mul_right_cancel₀ hpi
    calc (↑a.val / 5 : ℂ) * (2 * ↑Real.pi * Complex.I)
        = ↑a.val * (2 * ↑Real.pi * Complex.I / 5) := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
  have heqR : (a.val : ℝ) / 5 = (k : ℝ) := by
    apply Complex.ofReal_injective; push_cast; exact heq
  have hmul : (a.val : ℤ) = 5 * k := by
    have : (a.val : ℝ) = (5 * k : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hlt : a.val < 5 := a.val_lt
  have hpos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h0 | hp
    · exfalso; apply ha
      have hcast : (a.val : ZMod 5) = 0 := by simp [h0]
      simpa [ZMod.natCast_zmod_val] using hcast
    · exact hp
  omega

private lemma chi_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma chi_zero : χ 0 = 1 := by simp [χ]

private lemma norm_chi (a : ZMod 5) : ‖χ a‖ = 1 := by simp [χ, norm_omega]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl

private lemma star_chi (a : ZMod 5) : star (χ a) = χ (-a) := by
  have h1 : χ a * star (χ a) = 1 := by rw [mul_star_eq_norm_sq, norm_chi]; simp
  have h2 : χ a * χ (-a) = 1 := by rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : χ a ≠ 0 := by
    intro h0; have := norm_chi a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_chi_zmod (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [chi_zero]
  · rw [if_neg ha]
    have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) = ∑ t : ZMod 5, χ (a * t) := by
      rw [Finset.mul_sum]
      calc ∑ t : ZMod 5, χ a * χ (a * t)
          = ∑ t : ZMod 5, χ (a * (t + 1)) :=
            Finset.sum_congr rfl fun t _ => by rw [← chi_add]; congr 1; ring
        _ = ∑ t : ZMod 5, χ (a * t) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ (fun _ => rfl)
    have hmul : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one ha))

private lemma dot_comm (x y : F2) : dot x y = dot y x := by
  simp only [dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dot_add_left (x y z : F2) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_left (x y z : F2) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma sum_chi_dot (z : F2) :
    (∑ v : F2, χ (dot v z)) = if z = 0 then 25 else 0 := by
  have hsplit : (∑ v : F2, χ (dot v z)) =
      (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
    let e : F2 ≃ ZMod 5 × ZMod 5 :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun v => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    calc ∑ v : F2, χ (dot v z)
        = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) := by
          refine Fintype.sum_equiv e _ _ fun v => ?_
          simp only [e, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, chi_add]
          congr 1 <;> ring_nf
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) :=
          Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v0 _ => by rw [Finset.mul_sum]
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz
      funext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma parseval_F2 (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2) = 25 * ∑ w : F2, ‖g w‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnorm_sq]
  calc ∑ v : F2, (∑ w : F2, g w * χ (dot v w)) * star (∑ w : F2, g w * χ (dot v w))
      = ∑ v : F2, ∑ w₁ : F2, ∑ w₂ : F2,
          g w₁ * star (g w₂) * χ (dot v (w₁ - w₂)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
    _ = ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * (∑ v : F2, χ (dot v (w₁ - w₂))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ w₁ : F2, ∑ w₂ : F2, if w₁ = w₂ then (25 : ℂ) * (g w₁ * star (g w₂)) else 0 := by
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        rw [sum_chi_dot]
        by_cases h : w₁ = w₂
        · subst h; simp [mul_comm]
        · have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr h
          simp [h, hsub]
    _ = 25 * ∑ w : F2, g w * star (g w) := by
        simp [Finset.mul_sum]

private theorem proof_H2 : H2 := by
  intro ψ hψ Q _ hsym
  have hQ_add : ∀ x y : F2, Q (x + y) = Q x + Q y := by
    intro x y
    have hd : ∀ z : F2, dot (Q (x + y)) z = dot (Q x + Q y) z := fun z => by
      calc dot (Q (x + y)) z = dot (Q z) (x + y) := hsym _ _
        _ = dot (Q z) x + dot (Q z) y := dot_add_right _ _ _
        _ = dot (Q x) z + dot (Q y) z := by rw [hsym z x, hsym z y]
        _ = dot (Q x + Q y) z := (dot_add_left _ _ _).symm
    funext i
    fin_cases i
    · simpa [dot, Fin.sum_univ_two] using hd ![1, 0]
    · simpa [dot, Fin.sum_univ_two] using hd ![0, 1]
  let q : F2 → ZMod 5 := fun x => 3 * dot (Q x) x
  have hq_diff : ∀ x v : F2, q (x + v) - q x = dot (Q v) x + q v := by
    intro x v
    change 3 * dot (Q (x + v)) (x + v) - 3 * dot (Q x) x = dot (Q v) x + 3 * dot (Q v) v
    rw [hQ_add, dot_add_left, dot_add_right, dot_add_right, hsym x v]
    have h6 : (6 : ZMod 5) = 1 := by decide
    calc 3 * (dot (Q x) x + dot (Q v) x + (dot (Q v) x + dot (Q v) v)) - 3 * dot (Q x) x
        = 6 * dot (Q v) x + 3 * dot (Q v) v := by ring
      _ = dot (Q v) x + 3 * dot (Q v) v := by rw [h6, one_mul]
  let φ : F2 → ℂ := fun y => (1 / 5 : ℂ) * ∑ x : F2, (ψ x * χ (-q x)) * χ (dot y x)
  have hnormφ : IsNormalized φ := by
    unfold IsNormalized
    have hrew : ∀ y : F2, ‖φ y‖ ^ 2 = (1 / 25 : ℝ) * ‖∑ x : F2, (ψ x * χ (-q x)) * χ (dot y x)‖ ^ 2 := by
      intro y
      simp only [φ, norm_mul]
      have h15 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by norm_num
      rw [h15]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [parseval_F2]
    have hunit : ∀ x : F2, ‖ψ x * χ (-q x)‖ ^ 2 = ‖ψ x‖ ^ 2 := fun x => by
      rw [norm_mul, norm_chi, mul_one]
    simp_rw [hunit]
    have : ∑ x : F2, ‖ψ x‖ ^ 2 = 1 := hψ
    linarith
  refine ⟨φ, hnormφ, ?_⟩
  intro u v
  dsimp only
  have hcoeff :
      (∑ y : F2, star (φ (y + u)) * ω ^ (dot v y).val * φ y) =
        χ (q v - dot u v) * ∑ x : F2, star (ψ (x + v)) * ω ^ (dot (Q v - u) x).val * ψ x := by
    have hlhs :
        (∑ y : F2, star (φ (y + u)) * ω ^ (dot v y).val * φ y) =
          (1 / 25 : ℂ) * ∑ x₁ : F2, ∑ x₂ : F2,
            star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) *
              (∑ y : F2, χ (dot y (x₂ - x₁ + v))) := by
      calc ∑ y : F2, star (φ (y + u)) * ω ^ (dot v y).val * φ y
          = ∑ y : F2, (1 / 25 : ℂ) * ∑ x₁ : F2, ∑ x₂ : F2,
              star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) * χ (dot y (x₂ - x₁ + v)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hs1 : star (φ (y + u)) =
                (1 / 5 : ℂ) * ∑ x₁ : F2, star (ψ x₁) * χ (q x₁) * χ (-dot (y + u) x₁) := by
              simp only [φ, star_mul, star_sum, star_chi, neg_neg]
              norm_num
              rw [mul_comm]
              congr 1
              exact Finset.sum_congr rfl fun x₁ _ => by ring
            change star (φ (y + u)) * χ (dot v y) * φ y = _
            rw [hs1]
            simp only [φ]
            have hmul : (1 / 5 : ℂ) * (1 / 5 : ℂ) = 1 / 25 := by norm_num
            calc (1 / 5 : ℂ) * (∑ x₁ : F2, star (ψ x₁) * χ (q x₁) * χ (-dot (y + u) x₁)) * χ (dot v y) *
                  ((1 / 5 : ℂ) * ∑ x₂ : F2, ψ x₂ * χ (-q x₂) * χ (dot y x₂))
                = (1 / 25 : ℂ) * ((∑ x₁ : F2, star (ψ x₁) * χ (q x₁) * χ (-dot (y + u) x₁)) *
                    (∑ x₂ : F2, ψ x₂ * χ (-q x₂) * χ (dot y x₂)) * χ (dot v y)) := by
                  rw [← hmul]; ring
              _ = (1 / 25 : ℂ) * ∑ x₁ : F2, ∑ x₂ : F2,
                    star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) * χ (dot y (x₂ - x₁ + v)) := by
                  congr 1
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x₁ _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x₂ _ => ?_
                  have hphase : χ (q x₁) * χ (-dot (y + u) x₁) * χ (-q x₂) * χ (dot y x₂) * χ (dot v y) =
                      χ (q x₁ - q x₂ - dot u x₁) * χ (dot y (x₂ - x₁ + v)) := by
                    rw [← chi_add, ← chi_add, ← chi_add, ← chi_add, ← chi_add]
                    congr 1
                    rw [dot_add_left, dot_add_right, dot_sub_right, dot_comm v y]
                    ring
                  calc star (ψ x₁) * χ (q x₁) * χ (-dot (y + u) x₁) *
                        (ψ x₂ * χ (-q x₂) * χ (dot y x₂)) * χ (dot v y)
                      = star (ψ x₁) * ψ x₂ *
                          (χ (q x₁) * χ (-dot (y + u) x₁) * χ (-q x₂) * χ (dot y x₂) * χ (dot v y)) := by ring
                    _ = star (ψ x₁) * ψ x₂ * (χ (q x₁ - q x₂ - dot u x₁) * χ (dot y (x₂ - x₁ + v))) := by
                          rw [hphase]
                    _ = star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) * χ (dot y (x₂ - x₁ + v)) := by ring
        _ = (1 / 25 : ℂ) * ∑ y : F2, ∑ x₁ : F2, ∑ x₂ : F2,
              star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) * χ (dot y (x₂ - x₁ + v)) := by
            rw [← Finset.mul_sum]
        _ = (1 / 25 : ℂ) * ∑ x₁ : F2, ∑ x₂ : F2,
              star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) *
                (∑ y : F2, χ (dot y (x₂ - x₁ + v))) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x₂ _ => by rw [Finset.mul_sum]
    rw [hlhs]
    have heval : ∑ x₁ : F2, ∑ x₂ : F2,
        star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) *
          (∑ y : F2, χ (dot y (x₂ - x₁ + v))) =
        ∑ x₂ : F2, (25 : ℂ) * (star (ψ (x₂ + v)) * ψ x₂ *
          χ (q (x₂ + v) - q x₂ - dot u (x₂ + v))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hterm : ∀ x₁ : F2,
          star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁) *
            (∑ y : F2, χ (dot y (x₂ - x₁ + v))) =
          if x₁ = x₂ + v then
            (25 : ℂ) * (star (ψ x₁) * ψ x₂ * χ (q x₁ - q x₂ - dot u x₁))
          else 0 := by
        intro x₁
        rw [sum_chi_dot]
        by_cases h : x₁ = x₂ + v
        · subst h
          simp [mul_comm]
        · have hz : x₂ - x₁ + v ≠ 0 := by
            intro h0
            apply h
            funext i
            have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
            linear_combination -hi
          simp [h, hz]
      simp_rw [hterm]
      simp
    rw [heval, ← Finset.mul_sum]
    have h25 : (1 / 25 : ℂ) * (25 : ℂ) = 1 := by norm_num
    rw [← mul_assoc, h25, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = χ (q v - dot u v) * (star (ψ (x + v)) * χ (dot (Q v - u) x) * ψ x)
    have hph : χ (q (x + v) - q x - dot u (x + v)) = χ (q v - dot u v) * χ (dot (Q v - u) x) := by
      rw [← chi_add]
      congr 1
      rw [hq_diff, dot_add_right, dot_sub_left]
      ring
    rw [hph]
    ring
  rw [hcoeff, norm_mul, norm_chi, one_mul]

end OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H2

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.H2 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H2.proof_H2
