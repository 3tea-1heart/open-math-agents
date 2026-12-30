-- Credit: @longvvy
import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2

/-!
# Fourth-moment autocorrelation expansion for two-ququint stabilizer purity

For any normalized pure state `ψ : (ℤ/5ℤ)² → ℂ`, discrete Parseval on `(ℤ/5ℤ)²`
rewrites the stabilizer purity `P(ψ)` as the sum of squared moduli of the
four-point autocorrelation sums indexed by shifts `(u, w) ∈ F² × F²`. Separating
the axes `u = 0` and `w = 0` yields `P(ψ) = c² + 2 ∑_{u ≠ 0} C(u)² + E`, and
summing `C(u)` over all `u ∈ F²` gives `∑_{u ≠ 0} C(u) = 1 - c`.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2
open Finset

private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
  unfold χ ω
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (↑a.val / 5 : ℂ) = ↑k := by
    apply mul_right_cancel₀ hpi
    calc
      (↑a.val / 5 : ℂ) * (2 * ↑Real.pi * Complex.I)
          = ↑a.val * (2 * ↑Real.pi * Complex.I / 5) := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
  have heqR : (a.val : ℝ) / 5 = (k : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact heq
  have hmul : (a.val : ℤ) = 5 * k := by
    have : (a.val : ℝ) = (5 * k : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hlt : a.val < 5 := a.val_lt
  have hpos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h0 | hp
    · exfalso
      apply ha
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

private lemma chi_zero : χ 0 = 1 := by
  simp [χ]

private lemma norm_chi (a : ZMod 5) : ‖χ a‖ = 1 := by
  simp [χ, norm_omega]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

private lemma star_chi (a : ZMod 5) : star (χ a) = χ (-a) := by
  have h1 : χ a * star (χ a) = 1 := by
    rw [mul_star_eq_norm_sq, norm_chi]
    simp
  have h2 : χ a * χ (-a) = 1 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : χ a ≠ 0 := by
    intro h0
    have := norm_chi a
    simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_chi_zmod (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [chi_zero]
  · rw [if_neg ha]
    have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) = ∑ t : ZMod 5, χ (a * t) := by
      rw [Finset.mul_sum]
      calc
        ∑ t : ZMod 5, χ a * χ (a * t)
            = ∑ t : ZMod 5, χ (a * (t + 1)) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← chi_add]
              congr 1
              ring
        _ = ∑ t : ZMod 5, χ (a * t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ (fun _ => rfl)
    have hmul : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one ha))

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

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
    calc
      ∑ v : F2, χ (dot v z)
          = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) := by
            refine Fintype.sum_equiv e _ _ fun v => ?_
            simp only [e, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, chi_add]
            congr 1 <;> ring_nf
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) :=
            Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v0 _ => ?_
            rw [Finset.mul_sum]
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz
    norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext i
      fin_cases i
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
  calc
    ∑ v : F2, (∑ w : F2, g w * χ (dot v w)) * star (∑ w : F2, g w * χ (dot v w))
        = ∑ v : F2, ∑ w₁ : F2, ∑ w₂ : F2,
            g w₁ * star (g w₂) * χ (dot v (w₁ - w₂)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]
          ring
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
          · subst h
            simp [mul_comm]
          · have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr h
            simp [h, hsub]
    _ = 25 * ∑ w : F2, g w * star (g w) := by
          simp [Finset.mul_sum]

private lemma fourth_moment_sum (f : F2 → ℂ) :
    (1 / 25 : ℝ) * ∑ v : F2, ‖∑ x : F2, f x * χ (dot v x)‖ ^ 4 =
      ∑ w : F2, ‖∑ x : F2, f (x + w) * star (f x)‖ ^ 2 := by
  have hinner : ∀ v : F2,
      ‖∑ x : F2, f x * χ (dot v x)‖ ^ 4 =
        ‖∑ w : F2, (∑ x : F2, f (x + w) * star (f x)) * χ (dot v w)‖ ^ 2 := by
    intro v
    have hsq : ((‖∑ x : F2, f x * χ (dot v x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : F2, (∑ x : F2, f (x + w) * star (f x)) * χ (dot v w) := by
      rw [show ((‖∑ x : F2, f x * χ (dot v x)‖ ^ 2 : ℝ) : ℂ) =
          (∑ x : F2, f x * χ (dot v x)) * star (∑ y : F2, f y * χ (dot v y)) from
            (mul_star_eq_norm_sq _).symm]
      rw [star_sum, Finset.sum_mul]
      calc
        ∑ x : F2, f x * χ (dot v x) * ∑ y : F2, star (f y * χ (dot v y))
            = ∑ x : F2, ∑ y : F2, f x * star (f y) * χ (dot v (x - y)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]
              ring
        _ = ∑ y : F2, ∑ x : F2, f x * star (f y) * χ (dot v (x - y)) := Finset.sum_comm
        _ = ∑ y : F2, ∑ w : F2, f (y + w) * star (f y) * χ (dot v w) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
              simp only [Equiv.subRight_apply, add_sub_cancel]
        _ = ∑ w : F2, (∑ x : F2, f (x + w) * star (f x)) * χ (dot v w) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
    rw [← hsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  simp_rw [hinner]
  rw [parseval_F2]
  ring

private lemma real_term_norm_sq (a : F2 → ℝ) (ha : ∀ x, 0 ≤ a x) :
    ‖∑ x : F2, (a x : ℂ)‖ ^ 2 = (∑ x : F2, a x) ^ 2 := by
  rw [← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => ha x)]

private lemma proof_H1 : H1 := by
  intro ψ hψ
  dsimp only
  set S : Finset F2 := (Finset.univ : Finset F2).erase 0
  set C : F2 → ℝ := fun u => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  set c : ℝ := C 0
  set E : ℝ := ∑ u ∈ S, ∑ w ∈ S,
    ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
  have hsum_all : ∑ u : F2, C u = 1 := by
    calc
      ∑ u : F2, C u = ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := Finset.sum_comm
      _ = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, (∑ y : F2, ‖ψ y‖ ^ 2) * ‖ψ x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      _ = 1 := by
            simp [IsNormalized] at hψ
            simp [hψ]
  have hmass : (∑ u ∈ S, C u) = 1 - c := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset F2) C (Finset.mem_univ 0)
    change c + ∑ u ∈ S, C u = ∑ u : F2, C u at hsplit
    linarith
  have hpurity : purity ψ = ∑ u : F2, ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
    unfold purity
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hrew : (1 / 25 : ℝ) * ∑ v : F2,
        ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 =
      (1 / 25 : ℝ) * ∑ v : F2,
        ‖∑ x : F2, (star (ψ (x + u)) * ψ x) * χ (dot v x)‖ ^ 4 := by
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold χ
      ring
    rw [hrew, fourth_moment_sum (fun x => star (ψ (x + u)) * ψ x)]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul, star_star]
    ring
  have hterm_u0 : ∀ w : F2,
      ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2 =
        C w ^ 2 := by
    intro w
    have harg : ∀ x : F2,
        star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x)) =
          ((‖ψ (x + w)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simp only [add_zero]
      have h1 : star (ψ (x + w)) * ψ (x + w) = ((‖ψ (x + w)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, mul_star_eq_norm_sq]
      have h2 : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
        mul_star_eq_norm_sq _
      rw [h1, h2]
      push_cast
      rfl
    simp_rw [harg]
    exact real_term_norm_sq (fun x => ‖ψ (x + w)‖ ^ 2 * ‖ψ x‖ ^ 2) (fun _ => by positivity)
  have hterm_w0 : ∀ u : F2,
      ‖∑ x : F2, star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x))‖ ^ 2 =
        C u ^ 2 := by
    intro u
    have harg : ∀ x : F2,
        star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x)) =
          ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simp only [add_zero]
      have h1 : star (ψ (x + u)) * ψ (x + u) = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, mul_star_eq_norm_sq]
      have h2 : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
        mul_star_eq_norm_sq _
      calc
        star (ψ (x + u)) * ψ x * (ψ (x + u) * star (ψ x))
            = (star (ψ (x + u)) * ψ (x + u)) * (ψ x * star (ψ x)) := by ring
        _ = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2]
        _ = ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    simp_rw [harg]
    exact real_term_norm_sq (fun x => ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) (fun _ => by positivity)
  have hdecomp : purity ψ = c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E := by
    rw [hpurity, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2))]
    have hu0 : ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2 =
        c ^ 2 + ∑ w ∈ S, C w ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2))]
      simp_rw [hterm_u0]
      rfl
    have huS : ∑ u ∈ S, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 =
        (∑ u ∈ S, C u ^ 2) + E := by
      have hstep : ∀ u ∈ S,
          ∑ w : F2,
            ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 =
          C u ^ 2 + ∑ w ∈ S,
            ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
        intro u _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2)), hterm_w0]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [hu0, huS]
    ring
  exact ⟨hmass, hdecomp⟩

end OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H1 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1
