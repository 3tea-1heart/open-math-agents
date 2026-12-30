import OMAReductions.R_mo_332336_R2
import Mathlib

/-!
Step H1 of the reduction `mo-332336.R2` (Padé approximants of power series with coefficients 0 or 1).

What the step says: let `f` be a power series with coefficients 0 or 1. Suppose that for infinitely many
radii `r` in `(0,1)` the circle `|z| = r` carries at least one and at most three zeros of `f`, all simple.
Then for every `K` there is a normalized reduced Padé pair `(P, Q)` of `f` of some type `(m, n)` with
`K ≤ m`, `K ≤ deg Q`, such that every zero of `Q` in the complex plane is simple.

This does not settle the problem: the other step `H2` of the reduction remains to be proved.
The author of the reduction states there that `H1` is proved in an accompanying manuscript by
interpolation on zero circles. We have not seen that manuscript. The proof below formalizes our own
paper proof, which was written with that remark in view.

Outline. Scale the circle to the unit circle and write `F U = W D` near the closed unit disc, where `W`
carries the zeros inside, `D` the at most three zeros on the circle and `U` has no zero. A kernel argument
gives `A` near `W`, of degree `m`, and `H` of degree less than `deg D` such that `W D Q = T(A U) - x^L H`,
where `T` cuts the series at degree `L = m + n + 1`. For infinitely many `L` the polynomial `H` is close
to a fixed polynomial without double zeros, also after reversal (discriminant and recurrence of phases).
Comparing `Q` with its derivative then excludes double zeros inside, near and outside the circle.
-/

section
/-! Algebra for Lemmas 6 and 7. -/
namespace P2

/-- Discriminant-type identity (Lemma 6). -/
lemma disc_id (x y z a b c : ℂ) :
    ((a*x^2+b*x+c)*(y-z)^2)^2 + ((a*y^2+b*y+c)*(x-z)^2)^2 + ((a*z^2+b*z+c)*(x-y)^2)^2
      - 2*(((a*x^2+b*x+c)*(y-z)^2)*((a*y^2+b*y+c)*(x-z)^2)
        + ((a*x^2+b*x+c)*(y-z)^2)*((a*z^2+b*z+c)*(x-y)^2)
        + ((a*y^2+b*y+c)*(x-z)^2)*((a*z^2+b*z+c)*(x-y)^2))
      = (b^2-4*a*c)*((x-y)*(y-z)*(x-z))^2 := by ring

/-- The five shifts cannot all fail (Lemma 7, three nodes). -/
lemma five_shifts (t p q s : ℂ) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ^ 2 ≠ 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (h : ∀ j : ℕ, j ≤ 4 → q^2 + (-2*p*q)*t^j + (p^2-2*q*s)*(t^j)^2 + (-2*p*s)*(t^j)^3
      + s^2*(t^j)^4 = 0) : False := by
  have E0 := h 0 (by norm_num)
  have E1 := h 1 (by norm_num)
  have E2 := h 2 (by norm_num)
  have E3 := h 3 (by norm_num)
  have E4 := h 4 (by norm_num)
  by_cases h3 : t ^ 3 = 1
  · have ht : t^2 + t + 1 = 0 := by
      have : (t - 1) * (t^2 + t + 1) = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht1)
    have F0 : (q^2 - 2*p*s) + (s^2 - 2*p*q) + (p^2 - 2*q*s) = 0 := by linear_combination E0
    have F1 : (q^2 - 2*p*s) + (s^2 - 2*p*q)*t + (p^2 - 2*q*s)*t^2 = 0 := by
      linear_combination E1 + (2*p*s - s^2*t) * h3
    have F2 : (q^2 - 2*p*s) + (s^2 - 2*p*q)*t^2 + (p^2 - 2*q*s)*t = 0 := by
      linear_combination E2 + (2*p*s*(t^3+1) - s^2*t^2*(t^3+1) - (p^2-2*q*s)*t) * h3
    have G0 : q^2 = 2*p*s := by
      linear_combination (1/3)*(F0 + F1 + F2) - (1/3)*((s^2-2*p*q)+(p^2-2*q*s))*ht
    have G1 : s^2 = 2*p*q := by
      linear_combination (1/3)*(F0 + t^2*F1 + t*F2) - (1/3)*((q^2-2*p*s)+(p^2-2*q*s))*ht
        - (1/3)*(2*(s^2-2*p*q) + (p^2-2*q*s)*t)*h3
    have G2 : p^2 = 2*q*s := by linear_combination F0 - G0 - G1
    have : 7 * (p*q*s)^2 = 0 := by
      have e : p^2*q^2*s^2 = (2*q*s)*(2*p*s)*(2*p*q) := by rw [G0, G1, G2]
      linear_combination -e
    have h7 : (7:ℂ) ≠ 0 := by norm_num
    exact (mul_ne_zero h7 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hp hq) hs))) this
  · have key : (-2*p*q) * ((t-1)*(t-t^2)*(t-t^3)*(t-t^4)) = 0 := by
      linear_combination (1*t^2*t^3*t^4)*E0
        - (t^2*t^3*t^4 + 1*t^3*t^4 + 1*t^2*t^4 + 1*t^2*t^3)*E1
        + (t^2+t^3+t^4+t^2*t^3+t^2*t^4+t^3*t^4)*E2 - (1+t^2+t^3+t^4)*E3 + E4
    have e : (t-1)*(t-t^2)*(t-t^3)*(t-t^4) = -(t^3 * (t-1)^2 * (t^2-1) * (t^3-1)) := by ring
    rw [e] at key
    refine (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq) (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht0)
      (pow_ne_zero 2 (sub_ne_zero.mpr ht1))) (sub_ne_zero.mpr ht2)) (sub_ne_zero.mpr h3)))) key

end P2
end

section
/-! Lemmas 6 and 7: the choice of a good shift. -/
open Polynomial
namespace P2

/-- `P` has no common zero with its derivative. -/
def NoDbl (P : ℂ[X]) : Prop := ∀ x : ℂ, P.eval x = 0 → P.derivative.eval x ≠ 0

lemma eval_deg2 (P : ℂ[X]) (hP : P.natDegree < 3) (x : ℂ) :
    P.eval x = P.coeff 2 * x^2 + P.coeff 1 * x + P.coeff 0 := by
  rw [eval_eq_sum_range' hP]; simp [Finset.sum_range_succ]; ring

lemma deval_deg2 (P : ℂ[X]) (hP : P.natDegree < 3) (x : ℂ) :
    P.derivative.eval x = 2 * P.coeff 2 * x + P.coeff 1 := by
  have h : P.derivative.natDegree < 3 := lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
  have h3 : P.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt hP
  rw [eval_eq_sum_range' h]; simp [Finset.sum_range_succ, coeff_derivative, h3]; ring

lemma natDegree_reflect_lt (P : ℂ[X]) (d : ℕ) (h : P.natDegree ≤ d) :
    (reflect d P).natDegree ≤ d := by
  have := natDegree_reflect_le (N := d) (p := P)
  rwa [max_eq_left h] at this

lemma noDbl_of_disc (P : ℂ[X]) (hP : P.natDegree < 3)
    (h : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0) : NoDbl P := by
  intro x h0 h1
  rw [eval_deg2 P hP] at h0
  rw [deval_deg2 P hP] at h1
  exact h (by linear_combination (P.coeff 1 + 2 * P.coeff 2 * x) * h1 - 4 * P.coeff 2 * h0)

lemma noDbl_reflect_of_disc (P : ℂ[X]) (hP : P.natDegree < 3)
    (h : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0) : NoDbl (reflect 2 P) := by
  apply noDbl_of_disc
  · have := natDegree_reflect_lt P 2 (by omega); omega
  · have e0 : revAt 2 0 = 2 := by simp
    have e1 : revAt 2 1 = 1 := by simp
    have e2 : revAt 2 2 = 0 := by simp
    rw [coeff_reflect, coeff_reflect, coeff_reflect, e0, e1, e2]
    intro h'; apply h; linear_combination h'

lemma noDbl_of_deg1 (P : ℂ[X]) (hP : P.natDegree < 2) (h0 : P ≠ 0) : NoDbl P := by
  intro x h h1
  have h2 : P.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt hP
  rw [deval_deg2 P (by omega), h2] at h1
  rw [eval_deg2 P (by omega), h2] at h
  have c1 : P.coeff 1 = 0 := by simpa using h1
  have c0 : P.coeff 0 = 0 := by simpa [c1] using h
  apply h0
  ext k
  rcases k with _ | _ | k
  · simpa using c0
  · simpa using c1
  · simpa using coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 1 + 1)

/-- The interpolant with phase `j`. -/
noncomputable def Hj (s : Finset ℂ) (V : ℂ → ℂ) (j : ℕ) : ℂ[X] :=
  Lagrange.interpolate s id (fun a => (a⁻¹) ^ j * V a)

lemma Hj_eval (s : Finset ℂ) (V : ℂ → ℂ) (j : ℕ) (a : ℂ) (ha : a ∈ s) :
    (Hj s V j).eval a = (a⁻¹) ^ j * V a :=
  Lagrange.eval_interpolate_at_node (v := id) _ Function.injective_id.injOn ha

lemma Hj_degree (s : Finset ℂ) (V : ℂ → ℂ) (j : ℕ) : (Hj s V j).degree < s.card :=
  Lagrange.degree_interpolate_lt _ Function.injective_id.injOn

lemma nd_lt {s : Finset ℂ} (hs : s.Nonempty) {P : ℂ[X]} (h : P.degree < s.card) :
    P.natDegree < s.card := by
  by_cases h0 : P = 0
  · simpa [h0] using hs.card_pos
  · exact (natDegree_lt_iff_degree_lt h0).mpr h

/-- Admissible node sets. -/
def Nodes (s : Finset ℂ) : Prop :=
  s = {1} ∨ ∃ t : ℂ, ‖t‖ = 1 ∧ t.im ≠ 0 ∧ (s = {t, t⁻¹} ∨ s = {1, t, t⁻¹})

lemma t_facts {t : ℂ} (h1 : ‖t‖ = 1) (him : t.im ≠ 0) :
    t ≠ 0 ∧ t ≠ 1 ∧ t ^ 2 ≠ 1 ∧ t ≠ t⁻¹ := by
  have a0 : t ≠ 0 := by rintro rfl; simp at him
  have a1 : t ≠ 1 := by rintro rfl; simp at him
  have a2 : t ^ 2 ≠ 1 := by
    intro h
    have h' : (t - 1) * (t + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h | h
    · exact a1 (sub_eq_zero.mp h)
    · rw [eq_neg_of_add_eq_zero_left h] at him; simp at him
  refine ⟨a0, a1, a2, fun h => a2 ?_⟩
  have := mul_inv_cancel₀ a0
  rw [← h] at this
  rw [pow_two]; exact this

lemma nodes_norm {s : Finset ℂ} (hs : Nodes s) : ∀ a ∈ s, ‖a‖ = 1 := by
  rcases hs with rfl | ⟨t, h1, -, rfl | rfl⟩
  · simp
  · simp [h1]
  · simp [h1]

lemma nodes_card {s : Finset ℂ} (hs : Nodes s) : 1 ≤ s.card ∧ s.card ≤ 3 := by
  rcases hs with rfl | ⟨t, h1, -, rfl | rfl⟩
  · simp
  · exact ⟨Finset.card_pos.mpr (by simp), Finset.card_le_two.trans (by norm_num)⟩
  · exact ⟨Finset.card_pos.mpr (by simp), Finset.card_le_three⟩

/-- Lemma 7. -/
theorem good_shift (s : Finset ℂ) (hs : Nodes s) (V : ℂ → ℂ) (hV : ∀ a ∈ s, V a ≠ 0) :
    ∃ j ≤ 4, NoDbl (Hj s V j) ∧ NoDbl (reflect (s.card - 1) (Hj s V j)) := by
  have hne : s.Nonempty := Finset.card_pos.mp (nodes_card hs).1
  have hnd := fun j => nd_lt hne (Hj_degree s V j)
  have small : s.card ≤ 2 → ∃ j ≤ 4, NoDbl (Hj s V j) ∧
      NoDbl (reflect (s.card - 1) (Hj s V j)) := by
    intro hc
    refine ⟨0, by norm_num, ?_⟩
    have h0 : Hj s V 0 ≠ 0 := by
      intro h
      obtain ⟨a, ha⟩ := hne
      have := Hj_eval s V 0 a ha
      rw [h] at this
      simp at this
      exact hV a ha this.symm
    have := hnd 0
    refine ⟨noDbl_of_deg1 _ (by omega) h0, noDbl_of_deg1 _ ?_ (by simpa using h0)⟩
    have := natDegree_reflect_lt (Hj s V 0) (s.card - 1) (by omega)
    omega
  rcases hs with rfl | ⟨t, h1, him, rfl | rfl⟩
  · exact small (by simp)
  · exact small Finset.card_le_two
  · obtain ⟨a0, a1, a2, a3⟩ := t_facts h1 him
    have a4 : t⁻¹ ≠ 1 := by simpa using a1
    have hc : ({1, t, t⁻¹} : Finset ℂ).card = 3 :=
      Finset.card_eq_three.mpr ⟨1, t, t⁻¹, a1.symm, a4.symm, a3, rfl⟩
    rw [hc] at hnd ⊢
    by_contra hcon
    push Not at hcon
    have hd : ∀ j ≤ 4, (Hj {1, t, t⁻¹} V j).coeff 1 ^ 2
        - 4 * (Hj {1, t, t⁻¹} V j).coeff 2 * (Hj {1, t, t⁻¹} V j).coeff 0 = 0 := by
      intro j hj
      by_contra hne
      exact hcon j hj (noDbl_of_disc _ (hnd j) hne) (noDbl_reflect_of_disc _ (hnd j) hne)
    refine five_shifts t (V 1 * (t - t⁻¹)^2) (V t * (1 - t⁻¹)^2) (V t⁻¹ * (1 - t)^2) a0 a1 a2
      (mul_ne_zero (hV _ (by simp)) (pow_ne_zero 2 (sub_ne_zero.mpr a3)))
      (mul_ne_zero (hV _ (by simp)) (pow_ne_zero 2 (sub_ne_zero.mpr a4.symm)))
      (mul_ne_zero (hV _ (by simp)) (pow_ne_zero 2 (sub_ne_zero.mpr a1.symm))) ?_
    intro j hj
    have id := disc_id 1 t t⁻¹ ((Hj {1, t, t⁻¹} V j).coeff 2) ((Hj {1, t, t⁻¹} V j).coeff 1)
      ((Hj {1, t, t⁻¹} V j).coeff 0)
    rw [hd j hj, ← eval_deg2 _ (hnd j), ← eval_deg2 _ (hnd j), ← eval_deg2 _ (hnd j),
      Hj_eval _ V j 1 (by simp), Hj_eval _ V j t (by simp), Hj_eval _ V j t⁻¹ (by simp),
      inv_inv, inv_one, one_pow, one_mul, zero_mul] at id
    have hw : (t⁻¹)^j * t^j = 1 := by rw [← mul_pow, inv_mul_cancel₀ a0, one_pow]
    generalize (t⁻¹)^j = w at id hw
    generalize t^j = T at id hw ⊢
    generalize V 1 * (t - t⁻¹)^2 = p at id ⊢
    have e2 : w * V t * (1 - t⁻¹)^2 = w * (V t * (1 - t⁻¹)^2) := by ring
    have e3 : T * V t⁻¹ * (1 - t)^2 = T * (V t⁻¹ * (1 - t)^2) := by ring
    rw [e2, e3] at id
    generalize V t * (1 - t⁻¹)^2 = q at id ⊢
    generalize V t⁻¹ * (1 - t)^2 = r at id ⊢
    linear_combination T^2 * id + (-(q^2)*(w*T+1) + 2*p*q*T + 2*q*r*T^2) * hw
end P2
end

section
/-! Lemma 8: recurrence of the phase, and closeness of `H L` to the limit interpolant. -/
open Polynomial
namespace P2

lemma phase (t : ℂ) (ht : ‖t‖ = 1) (N : ℕ) :
    ∃ q : ℕ, N ≤ q ∧ 0 < q ∧ ‖t ^ q - 1‖ ≤ 2 * Real.pi / q := by
  by_cases hfin : ∃ k : ℕ, 0 < k ∧ t ^ k = 1
  · obtain ⟨k, hk, h⟩ := hfin
    refine ⟨k * (N + 1), by nlinarith, by positivity, ?_⟩
    rw [pow_mul, h, one_pow, sub_self, norm_zero]
    positivity
  push Not at hfin
  -- a positive lower bound for the first N powers
  obtain ⟨μ, hμ, hμN⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ k ∈ Finset.Icc 1 N, μ ≤ ‖t ^ k - 1‖ := by
    rcases (Finset.Icc 1 N).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨k, hk, hm⟩ := Finset.exists_min_image _ (fun k => ‖t ^ k - 1‖) h
      exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr (hfin k (Finset.mem_Icc.mp hk).1)), hm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / μ)
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨q, hq0, hqn, hq⟩ := Real.exists_nat_abs_mul_sub_round_le (t.arg / (2 * Real.pi)) hn0
  have hpi := Real.pi_pos
  set r : ℤ := round ((q:ℝ) * (t.arg / (2 * Real.pi)))
  have hexp : t ^ q = Complex.exp (Complex.I * ((2 * Real.pi *
      ((q:ℝ) * (t.arg / (2 * Real.pi)) - r) : ℝ) : ℂ)) := by
    have h1 : t = Complex.exp (t.arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I t
      rw [ht] at this; simpa using this.symm
    conv_lhs => rw [h1]
    rw [← Complex.exp_nat_mul]
    have : Complex.I * ((2 * Real.pi * ((q:ℝ) * (t.arg / (2 * Real.pi)) - r) : ℝ) : ℂ)
        = (q:ℂ) * (t.arg * Complex.I) - r * (2 * Real.pi * Complex.I) := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hb : ‖t ^ q - 1‖ ≤ 2 * Real.pi / (n + 1) := by
    rw [hexp]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc _ ≤ 2 * Real.pi * (1 / (n + 1)) := by gcongr
      _ = _ := by ring
  have hqR : (0:ℝ) < q := by exact_mod_cast hq0
  have hqn' : (q:ℝ) ≤ n := by exact_mod_cast hqn
  refine ⟨q, ?_, hq0, hb.trans ?_⟩
  · by_contra hlt
    have h2 := hμN q (Finset.mem_Icc.mpr ⟨hq0, by omega⟩)
    have h3 : 2 * Real.pi / (n + 1) < μ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hμ] at hn
      nlinarith
    linarith
  · gcongr; linarith

lemma phase_nodes (s : Finset ℂ) (hs : Nodes s) (N : ℕ) :
    ∃ q : ℕ, N ≤ q ∧ 0 < q ∧ ∀ a ∈ s, ‖a ^ q - 1‖ ≤ 2 * Real.pi / q := by
  have hpi := Real.pi_pos
  have main : ∀ t : ℂ, ‖t‖ = 1 → (∀ a ∈ s, a = 1 ∨ a = t ∨ a = t⁻¹) →
      ∃ q : ℕ, N ≤ q ∧ 0 < q ∧ ∀ a ∈ s, ‖a ^ q - 1‖ ≤ 2 * Real.pi / q := by
    intro t ht hcov
    obtain ⟨q, h1, h2, h3⟩ := phase t ht N
    refine ⟨q, h1, h2, fun a ha => ?_⟩
    rcases hcov a ha with rfl | rfl | rfl
    · simp; positivity
    · exact h3
    · have h0 : t ^ q ≠ 0 := by
        apply pow_ne_zero; rintro rfl; simp at ht
      have : (t⁻¹) ^ q - 1 = -((t ^ q)⁻¹ * (t ^ q - 1)) := by
        rw [inv_pow]; field_simp; ring
      rw [this, norm_neg, norm_mul, norm_inv, norm_pow, ht]
      simpa using h3
  rcases hs with rfl | ⟨t, h1, -, rfl | rfl⟩
  · exact main 1 (by simp) (by simp)
  · exact main t h1 (by simp)
  · exact main t h1 (by simp)

/-- coefficients of an interpolant are controlled by its values -/
lemma interp_coeff (s : Finset ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ P : ℂ[X], P.degree < s.card →
    ∀ e : ℝ, (∀ a ∈ s, ‖P.eval a‖ ≤ e) → ∀ k, ‖P.coeff k‖ ≤ K * e := by
  classical
  set F : ℂ → ℕ → ℝ := fun a k => ‖(Lagrange.basis s id a).coeff k‖
  refine ⟨∑ k ∈ Finset.range s.card, ∑ a ∈ s, F a k,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro P hP e he k
  by_cases hk : k < s.card
  · have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0⟩ := hs
    have he0 : 0 ≤ e := (norm_nonneg _).trans (he a0 ha0)
    have h := Lagrange.eq_interpolate_of_eval_eq (v := id) (r := fun a => P.eval a)
      Function.injective_id.injOn hP (fun _ _ => rfl)
    have hc : P.coeff k = ∑ a ∈ s, P.eval a * (Lagrange.basis s id a).coeff k := by
      conv_lhs => rw [h, Lagrange.interpolate_apply, finsetSum_coeff]
      simp only [coeff_C_mul]
    rw [hc]
    calc _ ≤ ∑ a ∈ s, e * F a k := by
          refine norm_sum_le_of_le _ fun a ha => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (he a ha) (norm_nonneg _)
      _ = (∑ a ∈ s, F a k) * e := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ he0
          exact Finset.single_le_sum (f := fun k => ∑ a ∈ s, F a k)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
  · have hz : P.coeff k = 0 := coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hP (by exact_mod_cast not_lt.mp hk))
    rw [hz, norm_zero]
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · simp
    · have he0 : 0 ≤ e := (norm_nonneg _).trans (he a0 ha0)
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) he0

/-- Lemma 8. -/
theorem recurrence (s : Finset ℂ) (hs : Nodes s) (V : ℂ → ℂ) (j : ℕ) (hj : j ≤ 4)
    (L0 : ℕ) (H : ℕ → ℂ[X]) (v : ℕ → ℂ → ℂ) (C τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hHdeg : ∀ L ≥ L0, (H L).degree < s.card)
    (hv : ∀ L ≥ L0, ∀ a ∈ s, a ^ L * (H L).eval a = v L a)
    (hvV : ∀ L ≥ L0, ∀ a ∈ s, ‖v L a - V a‖ ≤ C * τ ^ L) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ N : ℕ, ∃ L, N ≤ L ∧ L0 ≤ L ∧ 0 < L ∧
      ∀ k, ‖(H L - Hj s V j).coeff k‖ ≤ C1 / L := by
  obtain ⟨K, hK0, hK⟩ := interp_coeff s
  obtain ⟨B, hB⟩ := (tendsto_self_mul_const_pow_of_lt_one hτ0 hτ1).bddAbove_range
  have hB' : ∀ L : ℕ, (L:ℝ) * τ ^ L ≤ B := fun L => hB ⟨L, rfl⟩
  have hB0 : 0 ≤ B := by simpa using hB' 0
  set Vs : ℝ := ∑ a ∈ s, ‖V a‖
  have hVs0 : 0 ≤ Vs := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpi := Real.pi_pos
  set E : ℝ := |C| * B + 4 * Real.pi * Vs
  refine ⟨K * E, by positivity, fun N => ?_⟩
  obtain ⟨q, hq1, hq0, hq⟩ := phase_nodes s hs (N + L0 + 4)
  refine ⟨q + j, by omega, by omega, by omega, fun k => ?_⟩
  set L := q + j with hL
  have hLpos : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq0
  have hL2q : (L:ℝ) ≤ 2 * q := by exact_mod_cast (by omega : L ≤ 2 * q)
  rw [mul_div_assoc]
  refine hK _ (lt_of_le_of_lt (degree_sub_le _ _)
    (max_lt (hHdeg L (by omega)) (Hj_degree s V j))) _ (fun a ha => ?_) k
  have hna := nodes_norm hs a ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at hna
  rw [eval_sub, Hj_eval s V j a ha]
  have hn : ‖a ^ L * ((H L).eval a - (a⁻¹) ^ j * V a)‖
      = ‖(H L).eval a - (a⁻¹) ^ j * V a‖ := by
    rw [norm_mul, norm_pow, hna, one_pow, one_mul]
  have hs' : a ^ L * ((H L).eval a - (a⁻¹) ^ j * V a)
      = (v L a - V a) - (a ^ q - 1) * V a := by
    have : a ^ L * (a⁻¹) ^ j = a ^ q := by
      rw [hL, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, mul_one]
    rw [mul_sub, hv L (by omega) a ha, ← mul_assoc, this]; ring
  rw [← hn, hs']
  have e1 : ‖v L a - V a‖ ≤ |C| * B / L := by
    refine (hvV L (by omega) a ha).trans ?_
    rw [le_div_iff₀ hLpos]
    calc C * τ ^ L * L ≤ |C| * τ ^ L * L := by gcongr; exact le_abs_self C
      _ = |C| * (L * τ ^ L) := by ring
      _ ≤ _ := by gcongr; exact hB' L
  have e2 : ‖(a ^ q - 1) * V a‖ ≤ 4 * Real.pi * Vs / L := by
    rw [norm_mul]
    have h1 : ‖a ^ q - 1‖ ≤ 4 * Real.pi / L := by
      refine (hq a ha).trans ?_
      rw [div_le_div_iff₀ hqpos hLpos]
      nlinarith
    have h2 : ‖V a‖ ≤ Vs := Finset.single_le_sum (f := fun a => ‖V a‖)
      (fun _ _ => norm_nonneg _) ha
    calc _ ≤ 4 * Real.pi / L * Vs := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ |C| * B / L + 4 * Real.pi * Vs / L := add_le_add e1 e2
    _ = E / L := by rw [← add_div]
end P2
end

section
/-! Lemmas 9 and 10: the annulus. -/
open Polynomial Filter Topology
namespace P2

/-- Lemma 9. -/
theorem radial (K : ℂ[X]) (hK : NoDbl K) (β : ℝ) (hβ : 1 < β) :
    ∃ σ γ : ℝ, 1 < σ ∧ σ < β ∧ 0 < γ ∧
      ∀ x : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ σ → γ * (‖x‖ - 1) ≤ ‖K.eval x‖ := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ x : ℂ, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + (β - 1) / 2 * (1 / ((n:ℝ) + 1)) ∧
      ‖K.eval x‖ < 1 / ((n:ℝ) + 1) * (‖x‖ - 1) := by
    intro n
    have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hp1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hcon _ _ (by nlinarith) (by nlinarith) hp
  choose x hx1 hx2 hx3 using hseq
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x0, -, φ, hφ, hx0⟩ := (isCompact_closedBall (0:ℂ) β).tendsto_subseq (x := x) (by
    intro n
    have hp1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_closedBall_zero_iff]
    nlinarith [hx2 n])
  have hl := hlim0.comp hφ.tendsto_atTop
  have hn0 : ‖x0‖ = 1 := by
    refine tendsto_nhds_unique hx0.norm ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => 1 + (β - 1) / 2 * (1 / ((φ n:ℝ) + 1))) ?_
      (fun n => hx1 _) (fun n => hx2 _)
    simpa using (hl.const_mul ((β - 1) / 2)).const_add 1
  have hKx : Tendsto (fun n => K.eval (x (φ n))) atTop (𝓝 (K.eval x0)) :=
    (K.continuous.tendsto x0).comp hx0
  have hK0 : K.eval x0 = 0 := by
    refine tendsto_nhds_unique hKx ?_
    refine squeeze_zero_norm (a := fun n => 1 / ((φ n:ℝ) + 1) * (‖x (φ n)‖ - 1))
      (fun n => (hx3 _).le) ?_
    simpa using hl.mul (hx0.norm.sub_const 1)
  obtain ⟨J, hJ⟩ := dvd_iff_isRoot.mpr (show K.IsRoot x0 from hK0)
  have hJ0 : J.eval x0 = 0 := by
    refine tendsto_nhds_unique ((J.continuous.tendsto x0).comp hx0) ?_
    refine squeeze_zero_norm (fun n => ?_) hl
    have h3 := hx3 (φ n)
    have hp : (0:ℝ) < 1 / ((φ n:ℝ) + 1) := by positivity
    have hpos : 0 < ‖x (φ n)‖ - 1 := by
      by_contra h
      have : 1 / ((φ n:ℝ) + 1) * (‖x (φ n)‖ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp h)
      linarith [norm_nonneg (K.eval (x (φ n)))]
    have hd : ‖x (φ n)‖ - 1 ≤ ‖x (φ n) - x0‖ := by
      have := norm_sub_norm_le (x (φ n)) x0
      rwa [hn0] at this
    rw [hJ, eval_mul, norm_mul, eval_sub, eval_X, eval_C] at h3
    have h4 : ‖x (φ n)‖ - 1 > 0 := hpos
    show ‖J.eval (x (φ n))‖ ≤ 1 / ((φ n:ℝ) + 1)
    by_contra hgt
    push Not at hgt
    have := mul_le_mul hd hgt.le hp.le (norm_nonneg _)
    linarith
  apply hK x0 hK0
  rw [hJ, derivative_mul]
  simp [hJ0]

/-- The pointwise contradiction in Lemma 10. -/
lemma annulus_pt (L : ℕ) (hL : 0 < L) (x s s' h h' k : ℂ) (σ γ c Bs Bh E : ℝ)
    (hσ : 1 < σ) (hγ : 0 < γ) (hc : 0 < c) (hBh : 0 ≤ Bh) (hE : 0 ≤ E)
    (hx : ‖x‖ ≤ σ) (e0 : s = x ^ L * h) (e1 : x * s' = x ^ L * (L * h + x * h'))
    (hs : c ≤ ‖s‖) (hs' : ‖s'‖ ≤ Bs) (hh' : ‖h'‖ ≤ Bh) (hk : ‖h - k‖ ≤ E / L)
    (hrad : 1 ≤ ‖x‖ → γ * (‖x‖ - 1) ≤ ‖k‖)
    (t1 : 2 * σ * Bs ≤ c * L)
    (t2 : Real.exp ((2 * σ * Bh + E) / γ) * (2 * σ * Bh) < c * L) : False := by
  have hLR : (0:ℝ) < L := by exact_mod_cast hL
  have hid : s * L * h = h * (x * s') - s * (x * h') := by
    rw [e1, e0]; ring
  have hsn := hs
  have hspos : 0 < ‖s‖ := lt_of_lt_of_le hc hs
  have hb : ‖s‖ * L * ‖h‖ ≤ ‖h‖ * (σ * Bs) + ‖s‖ * (σ * Bh) := by
    have : ‖s * L * h‖ = ‖s‖ * L * ‖h‖ := by simp
    rw [← this, hid]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    gcongr
  have hh : ‖h‖ ≤ 2 * σ * Bh / L := by
    rw [le_div_iff₀ hLR]
    have h1 : ‖h‖ * (2 * σ * Bs) ≤ ‖h‖ * (‖s‖ * L) :=
      mul_le_mul_of_nonneg_left (t1.trans (mul_le_mul_of_nonneg_right hs hLR.le)) (norm_nonneg _)
    have h2 : ‖s‖ * (‖h‖ * L) ≤ ‖s‖ * (2 * σ * Bh) := by nlinarith
    exact le_of_mul_le_mul_left h2 hspos
  set C3 := 2 * σ * Bh + E with hC3
  have hC30 : 0 ≤ C3 := by positivity
  have hkn : ‖k‖ ≤ C3 / L := by
    have : k = h - (h - k) := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [hC3, add_div]; exact add_le_add hh hk
  have hpow : ‖x‖ ^ L ≤ Real.exp (C3 / γ) := by
    rcases le_total 1 ‖x‖ with h1 | h1
    · have h2 : ‖x‖ ≤ 1 + C3 / γ / L := by
        have := (hrad h1).trans hkn
        have h3 : ‖x‖ - 1 ≤ C3 / L / γ := by rw [le_div_iff₀ hγ]; linarith
        have h4 : C3 / L / γ = C3 / γ / L := by ring
        linarith
      calc ‖x‖ ^ L ≤ (Real.exp (C3 / γ / L)) ^ L := by
            gcongr
            exact h2.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
        _ = Real.exp (C3 / γ) := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
    · exact (pow_le_one₀ (norm_nonneg _) h1).trans (Real.one_le_exp (by positivity))
  have : c ≤ Real.exp (C3 / γ) * (2 * σ * Bh / L) := by
    refine hs.trans ?_
    rw [e0, norm_mul, norm_pow]
    exact mul_le_mul hpow hh (norm_nonneg _) (Real.exp_pos _).le
  rw [← mul_div_assoc, le_div_iff₀ hLR] at this
  linarith

/-- Uniform bound for `S'` (second half of (3)). -/
lemma deriv_bound (β σ M : ℝ) (hσ : 1 < σ) (hσβ : σ < β) (L0 : ℕ) (S : ℕ → ℂ[X])
    (hSc : ∀ L ≥ L0, ∀ k, ‖(S L).coeff k‖ ≤ M * (β⁻¹) ^ k) :
    ∃ Bs : ℝ, ∀ L ≥ L0, ∀ x : ℂ, ‖x‖ ≤ σ → ‖(S L).derivative.eval x‖ ≤ Bs := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hSc L0 le_rfl 0)
  have hβ : 0 < β := by linarith
  set r := β⁻¹ * σ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, inv_mul_lt_iff₀ hβ]; linarith
  have hsum : Summable (fun k : ℕ => M * β⁻¹ * (((k:ℝ) + 1) * r ^ k)) := by
    apply Summable.mul_left
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by rwa [Real.norm_of_nonneg hr0])
    have h2 := summable_geometric_of_lt_one hr0 hr1
    refine (h1.add h2).congr fun k => ?_
    ring
  refine ⟨∑' k : ℕ, M * β⁻¹ * (((k:ℝ) + 1) * r ^ k), fun L hL x hx => ?_⟩
  rw [eval_eq_sum_range]
  refine le_trans (norm_sum_le_of_le (n := fun k : ℕ => M * β⁻¹ * (((k:ℝ) + 1) * r ^ k)) _
    (fun k _ => ?_)) (hsum.sum_le_tsum _ (fun k _ => by positivity))
  rw [coeff_derivative, norm_mul, norm_mul, norm_pow]
  have hk1 : ‖((k:ℂ) + 1)‖ = (k:ℝ) + 1 := by
    have : ((k:ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_natCast]; push_cast; rfl
  rw [hk1]
  calc _ ≤ M * (β⁻¹) ^ (k + 1) * ((k:ℝ) + 1) * σ ^ k := by
        gcongr; exact hSc L hL (k + 1)
    _ = _ := by rw [hr, mul_pow, pow_succ]; ring

lemma small_bounds (P : ℂ[X]) (hP : P.natDegree < 3) (c r : ℝ) (hr : 1 ≤ r)
    (h : ∀ k, ‖P.coeff k‖ ≤ c) (x : ℂ) (hx : ‖x‖ ≤ r) :
    ‖P.eval x‖ ≤ 3 * r ^ 2 * c ∧ ‖P.derivative.eval x‖ ≤ 3 * r ^ 2 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have h1c : 1 ≤ r ^ 2 := by nlinarith
  rw [eval_deg2 P hP, deval_deg2 P hP]
  constructor
  · calc _ ≤ ‖P.coeff 2‖ * ‖x‖ ^ 2 + ‖P.coeff 1‖ * ‖x‖ + ‖P.coeff 0‖ := by
          refine (norm_add₃_le).trans ?_
          simp
      _ ≤ c * r ^ 2 + c * r + c := by gcongr <;> exact h _
      _ ≤ _ := by nlinarith
  · calc _ ≤ 2 * ‖P.coeff 2‖ * ‖x‖ + ‖P.coeff 1‖ := by
          refine (norm_add_le _ _).trans ?_
          simp
      _ ≤ 2 * c * r + c := by gcongr <;> exact h _
      _ ≤ _ := by nlinarith
end P2
end

section
/-! Lemma 11 and the final statement of sections 3 and 4. -/
open Polynomial Filter Topology
namespace P2

lemma reflect_sub' (N : ℕ) (f g : ℂ[X]) : reflect N (f - g) = reflect N f - reflect N g := by
  ext k; simp only [coeff_reflect, coeff_sub]

lemma reflect_shift (L h : ℕ) (H : ℂ[X]) (hH : H.natDegree ≤ h) :
    reflect (L + h) (X ^ L * H) = reflect h H := by
  rw [reflect_mul _ _ (natDegree_X_pow_le L) hH, reflect_monomial, revAt_le le_rfl,
    Nat.sub_self, pow_zero, one_mul]

/-- A multiple zero at `x ≠ 0` becomes a multiple zero at `x⁻¹` of the reversal. -/
lemma reflect_dbl (N : ℕ) (G : ℂ[X]) (hG : G.natDegree ≤ N) (x : ℂ) (hx : x ≠ 0)
    (h0 : G.eval x = 0) (h1 : G.derivative.eval x = 0) :
    (reflect N G).eval x⁻¹ = 0 ∧ (reflect N G).derivative.eval x⁻¹ = 0 := by
  by_cases hG0 : G = 0
  · simp [hG0]
  have hd : (X - C x) ^ 2 ∣ G := by
    rw [← le_rootMultiplicity_iff hG0]
    exact (one_lt_rootMultiplicity_iff_isRoot hG0).mpr ⟨h0, h1⟩
  obtain ⟨J, hJ⟩ := hd
  have hJ0 : J ≠ 0 := by rintro rfl; exact hG0 (by simpa using hJ)
  have hm : ((X - C x) ^ 2).Monic := (monic_X_sub_C x).pow 2
  have hdeg : G.natDegree = 2 + J.natDegree := by
    rw [hJ, hm.natDegree_mul' hJ0, natDegree_pow, natDegree_X_sub_C]
  have hN : N = 2 + (N - 2) := by omega
  have hr1 : reflect 1 (X - C x) = 1 - C x * X := by
    rw [reflect_sub', reflect_one_X, reflect_C, pow_one]
  have hr2 : reflect 2 ((X - C x) ^ 2) = (1 - C x * X) ^ 2 := by
    rw [pow_two, show (2:ℕ) = 1 + 1 from rfl,
      reflect_mul _ _ (natDegree_X_sub_C_le x) (natDegree_X_sub_C_le x), hr1]
    ring
  have hr : reflect N G = (1 - C x * X) ^ 2 * reflect (N - 2) J := by
    conv_lhs => rw [hN, hJ]
    rw [reflect_mul _ _ (by rw [natDegree_pow, natDegree_X_sub_C]) (by omega), hr2]
  have hz : (1 - C x * X : ℂ[X]).eval x⁻¹ = 0 := by simp [hx]
  rw [hr]
  constructor
  · rw [eval_mul, eval_pow, hz]; ring
  · rw [derivative_mul, derivative_pow, eval_add, eval_mul, eval_mul, eval_mul, eval_mul,
      eval_pow, eval_pow, hz]; ring

/-- The reversal of `S` is tiny on the small disk. -/
lemma reflect_small (M β η : ℝ) (hM : 0 ≤ M) (hβ : 0 < β) (hη : β⁻¹ ≤ η) (hη1 : η ≤ 1)
    (n : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ n + 1) (hc : ∀ k, ‖P.coeff k‖ ≤ M * (β⁻¹) ^ k)
    (y : ℂ) (hy : ‖y‖ ≤ η) :
    ‖(reflect (n + 1) P).eval y‖ ≤ M * (((n:ℝ) + 2) ^ 2 * η ^ n) ∧
    ‖(reflect (n + 1) P).derivative.eval y‖ ≤ M * (((n:ℝ) + 2) ^ 2 * η ^ n) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hnd := natDegree_reflect_lt P (n + 1) hP
  have hc' : ∀ k, ‖P.coeff k‖ ≤ M * η ^ k := fun k => (hc k).trans (by gcongr)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · rw [eval_eq_sum_range' (n := n + 2) (by omega)]
    calc _ ≤ ∑ i ∈ Finset.range (n + 2), M * η ^ n := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          have hi' : i ≤ n + 1 := by have := Finset.mem_range.mp hi; omega
          rw [coeff_reflect, revAt_le hi', norm_mul, norm_pow]
          calc _ ≤ M * η ^ (n + 1 - i) * η ^ i := by gcongr; exact hc' _
            _ = M * η ^ (n + 1) := by rw [mul_assoc, ← pow_add]; congr 2; omega
            _ ≤ _ := by gcongr M * ?_; exact pow_le_pow_of_le_one hη0 hη1 (by omega)
      _ = M * (((n:ℝ) + 2) * η ^ n) := by simp; ring
      _ ≤ _ := by gcongr; nlinarith
  · rw [eval_eq_sum_range' (n := n + 1)
      (lt_of_le_of_lt (natDegree_derivative_le _) (by omega))]
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), M * η ^ n * ((n:ℝ) + 1) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
          have hiR : (i:ℝ) ≤ n := by exact_mod_cast hi'
          have hk1 : ‖((i:ℂ) + 1)‖ = (i:ℝ) + 1 := by
            have : ((i:ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_natCast]; push_cast; rfl
          rw [coeff_derivative, coeff_reflect, revAt_le (by omega), norm_mul, norm_mul,
            norm_pow, hk1]
          calc _ ≤ M * η ^ (n + 1 - (i + 1)) * ((n:ℝ) + 1) * η ^ i := by
                gcongr; exact hc' _
            _ = M * (η ^ (n + 1 - (i + 1)) * η ^ i) * ((n:ℝ) + 1) := by ring
            _ = _ := by rw [← pow_add]; congr 3; omega
      _ = M * (((n:ℝ) + 1) ^ 2 * η ^ n) := by simp; ring
      _ ≤ _ := by gcongr; linarith

lemma reflect_small_tendsto (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    Tendsto (fun n : ℕ => ((n:ℝ) + 2) ^ 2 * η ^ n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (by rwa [abs_of_pos h0] : |η| < 1)).comp (tendsto_add_atTop_nat 2)
  have h2 := h.const_mul ((η ^ 2)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp]
  push_cast
  rw [pow_add]
  field_simp

lemma delta (K : ℂ[X]) (hK : NoDbl K) : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℂ, ‖y‖ ≤ 1 →
    δ ≤ ‖K.eval y‖ + ‖K.derivative.eval y‖ := by
  obtain ⟨y0, -, h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn ⟨0, by simp⟩
    (f := fun y => ‖K.eval y‖ + ‖K.derivative.eval y‖)
    (K.continuous.norm.add K.derivative.continuous.norm).continuousOn
  refine ⟨_, ?_, fun y hy => h (mem_closedBall_zero_iff.mpr hy)⟩
  by_cases h0 : K.eval y0 = 0
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr (hK y0 h0))
  · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h0) (norm_nonneg _)

theorem main
    (s : Finset ℂ)
    (hs : s = {1} ∨ ∃ t : ℂ, ‖t‖ = 1 ∧ t.im ≠ 0 ∧ (s = {t, t⁻¹} ∨ s = {1, t, t⁻¹}))
    (m : ℕ) (W D : Polynomial ℂ)
    (hW : W.Monic) (hWm : W.natDegree = m)
    (hD : D.Monic) (hDd : D.natDegree = s.card) (hDs : ∀ a ∈ s, D.eval a = 0)
    (b β : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hβ : 1 < β)
    (V : ℂ → ℂ) (hVc : ContinuousOn V (Metric.ball 0 β))
    (hV0 : ∀ x : ℂ, b ≤ ‖x‖ → ‖x‖ < β → V x ≠ 0)
    (L0 : ℕ) (S H Q : ℕ → Polynomial ℂ)
    (hSdeg : ∀ L ≥ L0, ∀ k ≥ L, (S L).coeff k = 0)
    (M : ℝ) (hScoeff : ∀ L ≥ L0, ∀ k, ‖(S L).coeff k‖ ≤ M * (β⁻¹) ^ k)
    (hSconv : ∀ u : ℝ, 0 < u → u < β → ∃ C τ : ℝ, 0 ≤ τ ∧ τ < 1 ∧
      ∀ L ≥ L0, ∀ x : ℂ, ‖x‖ ≤ u → ‖(S L).eval x - V x‖ ≤ C * τ ^ L)
    (hHdeg : ∀ L ≥ L0, (H L).degree < s.card)
    (hid : ∀ L ≥ L0, W * D * Q L = S L - Polynomial.X ^ L * H L) :
    ∀ N : ℕ, ∃ L, N ≤ L ∧ L0 ≤ L ∧
      (∀ x : ℂ, b ≤ ‖x‖ → (Q L).eval x = 0 → (Q L).derivative.eval x ≠ 0) ∧
      L ≤ (Q L).natDegree + m + 2 := by
  have hs' : Nodes s := hs
  have hnn := nodes_norm hs'
  obtain ⟨hc1, hc3⟩ := nodes_card hs'
  have hne : s.Nonempty := Finset.card_pos.mp hc1
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hScoeff L0 le_rfl 0)
  -- Lemma 7
  obtain ⟨j, hj, hK, hKr⟩ := good_shift s hs' V (fun a ha =>
    hV0 a (by rw [hnn a ha]; exact hb1.le) (by rw [hnn a ha]; exact hβ))
  set K := Hj s V j with hKdef
  have hKd := Hj_degree s V j
  rw [← hKdef] at hKd
  -- Lemma 8
  obtain ⟨C, τ, hτ0, hτ1, hconv⟩ := hSconv 1 one_pos hβ
  obtain ⟨C1, hC1, hrec⟩ := recurrence s hs' V j hj L0 H (fun L a => (S L).eval a) C τ hτ0 hτ1
    hHdeg (fun L hL a ha => by
      have h := congrArg (eval a) (hid L hL)
      simp only [eval_mul, eval_sub, eval_pow, eval_X, hDs a ha] at h
      linear_combination h) (fun L hL a ha => hconv L hL a (hnn a ha).le)
  -- Lemma 9
  obtain ⟨σ, γ, hσ1, hσβ, hγ, hrad⟩ := radial K hK β hβ
  have hσ0 : 0 < σ := by linarith
  -- lower bound for V on the annulus
  obtain ⟨c, hc, hVlow⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x : ℂ, b ≤ ‖x‖ → ‖x‖ ≤ σ → 2 * c ≤ ‖V x‖ := by
    have hcpt : IsCompact (Metric.closedBall (0:ℂ) σ ∩ {x | b ≤ ‖x‖}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨x0, hx0, hmin⟩ := hcpt.exists_isMinOn ⟨1, by simp [hσ1.le, hb1.le]⟩
      (f := fun x => ‖V x‖) ((hVc.mono (fun x hx => by
        have := mem_closedBall_zero_iff.mp hx.1
        exact mem_ball_zero_iff.mpr (by linarith))).norm)
    have hx1 := mem_closedBall_zero_iff.mp hx0.1
    have hp : 0 < ‖V x0‖ := norm_pos_iff.mpr (hV0 x0 hx0.2 (by linarith))
    refine ⟨‖V x0‖ / 2, by linarith, fun x h1 h2 => ?_⟩
    have h3 : ‖V x0‖ ≤ ‖V x‖ := hmin ⟨mem_closedBall_zero_iff.mpr h2, h1⟩
    linarith
  obtain ⟨C', τ', hτ0', hτ1', hconv'⟩ := hSconv σ hσ0 hσβ
  obtain ⟨Bs, hBs⟩ := deriv_bound β σ M hσ1 hσβ L0 S hScoeff
  obtain ⟨δ, hδ, hδK⟩ := delta _ hKr
  -- coefficient bound for K
  obtain ⟨BK, hBK0, hBK⟩ : ∃ BK : ℝ, 0 ≤ BK ∧ ∀ k, ‖K.coeff k‖ ≤ BK := by
    obtain ⟨A, hA0, hA⟩ := interp_coeff s
    refine ⟨A * ∑ a ∈ s, ‖K.eval a‖, mul_nonneg hA0 (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      hA K hKd _ fun a ha => Finset.single_le_sum (f := fun a => ‖K.eval a‖)
        (fun _ _ => norm_nonneg _) ha⟩
  set Bh := 3 * σ ^ 2 * (C1 + BK) with hBh
  set E := 3 * σ ^ 2 * C1 with hE
  have hη0 : 0 < σ⁻¹ := by positivity
  have hη1 : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hσ1
  -- thresholds
  have T1 : ∀ᶠ L : ℕ in atTop, C' * τ' ^ L < c := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hτ0' hτ1').const_mul C'
    rw [mul_zero] at this
    exact this.eventually_lt_const hc
  have hlin : Tendsto (fun L : ℕ => c * (L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have T2 := hlin.eventually_ge_atTop (2 * σ * Bs)
  have T3 := hlin.eventually_gt_atTop (Real.exp ((2 * σ * Bh + E) / γ) * (2 * σ * Bh))
  have T4 : ∀ᶠ n : ℕ in atTop, M * (((n:ℝ) + 2) ^ 2 * (σ⁻¹) ^ n) < δ / 8 := by
    have := (reflect_small_tendsto σ⁻¹ hη0 hη1).const_mul M
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  have T5 : ∀ᶠ L : ℕ in atTop, 3 * 1 ^ 2 * (C1 / (L:ℝ)) < δ / 8 := by
    have := (tendsto_const_div_atTop_nhds_zero_nat C1).const_mul (3 * 1 ^ 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (T1.and (T2.and (T3.and (T4.and T5))))
  intro N
  obtain ⟨L, hL1, hL0, hLpos, hLc⟩ := hrec (N + N1 + 1)
  obtain ⟨t1, t2, t3, -, t5⟩ := hN1 L (by omega)
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hLpos
  set h := s.card - 1 with hh
  have hHn : (H L).natDegree < s.card := nd_lt hne (hHdeg L hL0)
  have hKn : K.natDegree < s.card := nd_lt hne hKd
  have hDn : (H L - K).natDegree < s.card :=
    nd_lt hne (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hHdeg L hL0) hKd))
  obtain ⟨n, hn⟩ : ∃ n, L + h = n + 1 := ⟨L + h - 1, by omega⟩
  obtain ⟨-, -, -, t4, -⟩ := hN1 n (by omega)
  set G := W * D * Q L with hG
  have hGe := hid L hL0
  rw [← hG] at hGe
  have hSn : (S L).natDegree ≤ n + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact hSdeg L hL0 k (by omega)
  have hGn : G.natDegree ≤ n + 1 := by
    rw [hGe]
    refine (natDegree_sub_le _ _).trans (max_le hSn ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]; omega
  -- a double zero of Q is one of G
  have hdbl : ∀ x, (Q L).eval x = 0 → (Q L).derivative.eval x = 0 →
      G.eval x = 0 ∧ G.derivative.eval x = 0 := by
    intro x h0 h1
    rw [hG]
    constructor
    · rw [eval_mul, h0, mul_zero]
    · rw [derivative_mul, eval_add, eval_mul, eval_mul, h0, h1, mul_zero, mul_zero, add_zero]
  -- Lemma 11, disk bound
  have hdisk : ∀ y : ℂ, ‖y‖ ≤ σ⁻¹ →
      ¬ ((reflect (n + 1) G).eval y = 0 ∧ (reflect (n + 1) G).derivative.eval y = 0) := by
    rintro y hy ⟨y0, y1⟩
    have hy1 : ‖y‖ ≤ 1 := hy.trans hη1.le
    have hY : reflect (n + 1) G = reflect (n + 1) (S L) - reflect h (H L) := by
      rw [hGe, reflect_sub', ← hn, reflect_shift L h _ (by omega)]
    have hsplit : reflect h K = reflect (n + 1) (S L) - reflect h (H L - K)
        - reflect (n + 1) G := by
      rw [hY, reflect_sub']; ring
    obtain ⟨a1, a2⟩ := reflect_small M β σ⁻¹ hM (by linarith)
      (inv_anti₀ hσ0 hσβ.le) hη1.le n (S L) hSn (hScoeff L hL0) y hy
    obtain ⟨b1, b2⟩ := small_bounds (reflect h (H L - K))
      (lt_of_le_of_lt (natDegree_reflect_lt _ h (by omega)) (by omega)) (C1 / L) 1 le_rfl
      (fun k => by rw [coeff_reflect]; exact hLc _) y hy1
    have hd := hδK y hy1
    rw [hsplit] at hd
    simp only [derivative_sub, eval_sub, y0, y1, sub_zero] at hd
    have n1 := norm_sub_le ((reflect (n + 1) (S L)).eval y) ((reflect h (H L - K)).eval y)
    have n2 := norm_sub_le ((reflect (n + 1) (S L)).derivative.eval y)
      ((reflect h (H L - K)).derivative.eval y)
    simp only [reflect_sub', derivative_sub, eval_sub] at hd n1 n2 b1 b2
    linarith
  refine ⟨L, by omega, hL0, ?_, ?_⟩
  · intro x hbx h0 h1
    obtain ⟨g0, g1⟩ := hdbl x h0 h1
    have hxpos : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
    rcases le_total ‖x‖ σ with hxσ | hxσ
    · -- Lemma 10
      rw [hGe] at g0 g1
      simp only [eval_sub, eval_mul, eval_pow, eval_X, derivative_sub, derivative_mul,
        derivative_X_pow, eval_add, eval_C] at g0 g1
      have hSlow : c ≤ ‖(S L).eval x‖ := by
        have h2 := hVlow x hbx hxσ
        have h3 := hconv' L hL0 x hxσ
        have h4 := norm_sub_norm_le (V x) ((S L).eval x)
        rw [norm_sub_rev] at h4
        linarith
      have hsb := small_bounds (H L - K) (by omega) (C1 / L) σ hσ1.le hLc x hxσ
      have hHb := small_bounds (H L) (by omega) (C1 + BK) σ hσ1.le (fun k => by
        have h2 : (H L).coeff k = (H L - K).coeff k + K.coeff k := by rw [coeff_sub]; ring
        rw [h2]
        exact (norm_add_le _ _).trans (add_le_add ((hLc k).trans (div_le_self hC1 hLR)) (hBK k)))
        x hxσ
      refine annulus_pt L hLpos x ((S L).eval x) ((S L).derivative.eval x) ((H L).eval x)
        ((H L).derivative.eval x) (K.eval x) σ γ c Bs Bh E hσ1 hγ hc (by positivity)
        (by positivity) hxσ (by linear_combination g0) ?_ hSlow (hBs L hL0 x hxσ) hHb.2 ?_
        (fun h => hrad x h hxσ) t2 t3
      · obtain ⟨l, hl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
        have e : x * x ^ (L - 1) = x ^ L := by rw [hl, Nat.add_sub_cancel]; ring
        linear_combination x * g1 + (L:ℂ) * (H L).eval x * e
      · rw [← eval_sub, hE, mul_div_assoc]; exact hsb.1
    · exact hdisk x⁻¹ (by rw [norm_inv]; exact inv_anti₀ hσ0 hxσ)
        (reflect_dbl (n + 1) G hGn x hx0 g0 g1)
  · by_contra hlt
    push Not at hlt
    have hGd : G.natDegree < n := by
      have h1 : G.natDegree ≤ W.natDegree + D.natDegree + (Q L).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
      omega
    refine hdisk 0 (by simp [hσ0.le]) ⟨?_, ?_⟩
    · rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect, revAt_le (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
end P2
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial

lemma hsc {f g : ℕ → ℂ} {a : ℂ} (h : ∀ k, f k = g k) : HasSum f a ↔ HasSum g a := by
  rw [funext h]

/-- An analytic function is a product of powers of linear factors times an analytic
function which does not vanish at the listed points. -/
lemma factor (S : Set ℂ) (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G S)
    (hne : ∀ z ∈ S, ¬ ∀ᶠ x in 𝓝 z, G x = 0) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z ∈ S) :
    ∃ (n : ℂ → ℕ) (U : ℂ → ℂ), AnalyticOnNhd ℂ U S ∧
      (∀ x, G x = (∏ z ∈ Z, (x - z) ^ n z) * U x) ∧ ∀ z ∈ Z, U z ≠ 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, G, hG, by simp, by simp⟩
  | insert z Z hz ih =>
    obtain ⟨n, U, hU, he, hn⟩ := ih (fun x hx => hZ x (Finset.mem_insert_of_mem hx))
    have hzS := hZ z (Finset.mem_insert_self _ _)
    have hUz : ¬ ∀ᶠ x in 𝓝 z, U x = 0 := by
      intro h
      apply hne z hzS
      filter_upwards [h] with x hx
      rw [he, hx, mul_zero]
    obtain ⟨k, g, hg, hgz, hk⟩ :=
      (hU z hzS).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hUz
    let U1 : ℂ → ℂ := fun x => if x = z then g z else U x / (x - z) ^ k
    have h1 (x : ℂ) : U x = (x - z) ^ k * U1 x := by
      by_cases hx : x = z
      · subst hx
        have := hk.self_of_nhds
        simpa [U1] using this
      · have : (x - z) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
        simp only [U1, hx, if_false]
        field_simp
    refine ⟨Function.update n z k, U1, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxz : x = z
      · subst hxz
        refine hg.congr ?_
        filter_upwards [hk] with y hy
        by_cases hyx : y = x
        · simp [U1, hyx]
        · have : (y - x) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hyx)
          simp only [U1, hyx, if_false, hy, smul_eq_mul]
          field_simp
      · have h2 : AnalyticAt ℂ (fun y => U y / (y - z) ^ k) x :=
          (hU x hx).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hxz))
        refine h2.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hxz] with y hy
        simp [U1, show y ≠ z from hy]
    · intro x
      rw [Finset.prod_insert hz, Function.update_self, he, h1 x]
      have : ∏ y ∈ Z, (x - y) ^ Function.update n z k y = ∏ y ∈ Z, (x - y) ^ n y := by
        refine Finset.prod_congr rfl fun y hy => ?_
        rw [Function.update_of_ne]
        rintro rfl
        exact hz hy
      rw [this]
      ring
    · intro x hx hx0
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [U1] at hx0
        exact hgz hx0
      · exact hn x hx (by rw [h1, hx0, mul_zero])

/-- Finitely many zeros on a compact subset of a disc. -/
lemma finite_zeros (ρ R : ℝ) (hR : R < ρ) (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ)) (x0 : ℂ) (hx0 : x0 ∈ Metric.ball 0 ρ)
    (h0 : G x0 ≠ 0) : {x | x ∈ Metric.closedBall (0:ℂ) R ∧ G x = 0}.Finite := by
  by_contra h
  obtain ⟨z, hz, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall (0:ℂ) R) (fun x hx => hx.1)
  have hzb : z ∈ Metric.ball (0:ℂ) ρ := Metric.closedBall_subset_ball hR hz
  refine h0 (hG.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected hzb ?_ hx0)
  exact (accPt_iff_frequently_nhdsNE.mp ha).mono fun x hx => hx.2

/-- `a` is a power series which converges to `g` on the disc of radius `δ`. -/
def Rep (a : PowerSeries ℂ) (g : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∀ x : ℂ, ‖x‖ < δ → HasSum (fun k => PowerSeries.coeff k a * x ^ k) (g x)

lemma Rep.unique {a b : PowerSeries ℂ} {g : ℂ → ℂ} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (ha : Rep a g δ) (hb : Rep b g δ') : a = b := by
  have key : ∀ (a : PowerSeries ℂ) (δ : ℝ), 0 < δ → Rep a g δ →
      HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ fun k => PowerSeries.coeff k a) 0 := by
    intro a δ hδ ha
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδ] with z hz
    have := ha z (by simpa using hz)
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using this
  have h := (key a δ hδ ha).eq_formalMultilinearSeries (key b δ' hδ' hb)
  ext k
  have := congrArg (fun p => FormalMultilinearSeries.coeff p k) h
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

lemma Rep.summable {a : PowerSeries ℂ} {g : ℂ → ℂ} {δ : ℝ} (ha : Rep a g δ) {x : ℂ}
    (hx : ‖x‖ < δ) : Summable fun k => ‖PowerSeries.coeff k a * x ^ k‖ := (ha x hx).summable.norm

lemma Rep.mul {a b : PowerSeries ℂ} {g h : ℂ → ℂ} {δ : ℝ}
    (ha : Rep a g δ) (hb : Rep b h δ) : Rep (a * b) (fun x => g x * h x) δ := by
  intro x hx
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm (ha.summable hx) (hb.summable hx)
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (ha.summable hx) (hb.summable hx)
  rw [(ha x hx).tsum_eq, (hb x hx).tsum_eq] at ht
  have hc : (fun k => PowerSeries.coeff k (a * b) * x ^ k) = fun n =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff kl.1 a * x ^ kl.1 *
        (PowerSeries.coeff kl.2 b * x ^ kl.2) := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  simp only [hc]
  rw [ht]
  exact hs.of_norm.hasSum

lemma Rep.mono {a : PowerSeries ℂ} {g : ℂ → ℂ} {δ δ' : ℝ} (ha : Rep a g δ) (h : δ' ≤ δ) :
    Rep a g δ' := fun x hx => ha x (hx.trans_le h)

lemma Rep.congr {a : PowerSeries ℂ} {g h : ℂ → ℂ} {δ : ℝ} (ha : Rep a g δ)
    (e : ∀ x : ℂ, ‖x‖ < δ → g x = h x) : Rep a h δ := fun x hx => e x hx ▸ ha x hx

lemma rep_poly (p : ℂ[X]) (δ : ℝ) : Rep (p : PowerSeries ℂ) (fun x => p.eval x) δ := by
  intro x _
  have := hasSum_sum_of_ne_finset_zero (f := fun k => p.coeff k * x ^ k)
    (s := Finset.range (p.natDegree + 1)) (L := SummationFilter.unconditional ℕ) (by
      intro k hk
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul])
  rw [← eval_eq_sum_range] at this
  simpa using this

/-- Taylor series of an analytic function, with the Cauchy bound. -/
lemma exists_rep (β : ℝ) (hβ : 0 < β) (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 β)) :
    ∃ (a : PowerSeries ℂ) (M : ℝ), 0 < M ∧ Rep a g β ∧
      ∀ k, ‖PowerSeries.coeff k a‖ ≤ M * (β⁻¹) ^ k := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) β).exists_bound_of_continuousOn hg.continuousOn
  have hd : DifferentiableOn ℂ g (Metric.ball 0 β) := fun x hx =>
    (hg x (Metric.ball_subset_closedBall hx)).differentiableAt.differentiableWithinAt
  refine ⟨PowerSeries.mk fun k => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k g 0, max M 1,
    lt_max_of_lt_right one_pos, ?_, ?_⟩
  · intro x hx
    have := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := β) (f := g) hd
      (z := x) (by simpa using hx)
    simp only [sub_zero, smul_eq_mul] at this
    simp only [PowerSeries.coeff_mk]
    exact (hsc fun k => by ring).mpr this
  · intro k
    have hdc : DiffContOnCl ℂ g (Metric.ball 0 β) := by
      refine ⟨hd, hg.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hβ hdc
      (C := max M 1) (fun z hz => (hM z (Metric.sphere_subset_closedBall hz)).trans (le_max_left _ _))
    rw [PowerSeries.coeff_mk, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := this
      _ = _ := by rw [inv_pow]; ring
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

/-- The power series of the statement as a function. -/
noncomputable def fn (c : ℕ → Bool) (z : ℂ) : ℂ := ∑' k : ℕ, coefficient c k * z ^ k

lemma norm_coef (c : ℕ → Bool) (k : ℕ) : ‖coefficient c k‖ ≤ 1 := by
  unfold coefficient; split <;> simp

lemma fn_summable (c : ℕ → Bool) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable fun k => coefficient c k * z ^ k := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun k => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_coef c k)

lemma fn_analytic (c : ℕ → Bool) : AnalyticOnNhd ℂ (fn c) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  obtain ⟨ρ, h1, h2⟩ := exists_between hz'
  have h0 : 0 ≤ ρ := (norm_nonneg z).trans h1.le
  have hd : DifferentiableOn ℂ (fn c) (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => ρ ^ k)
      (summable_geometric_of_lt_one h0 h2) (fun k => by fun_prop) Metric.isOpen_ball ?_
    intro k w hw
    have hw' : ‖w‖ < ρ := by simpa using hw
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_coef c k)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw'.le _)
  exact hd.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using h1))

lemma fn_conj (c : ℕ → Bool) (z : ℂ) :
    fn c (starRingEnd ℂ z) = starRingEnd ℂ (fn c z) := by
  unfold fn
  rw [Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  rw [map_mul, map_pow]
  congr 1
  unfold coefficient; split <;> simp

lemma fn_pos (c : ℕ → Bool) (k : ℕ) (hk : c k = true) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    fn c r ≠ 0 := by
  have hs := fn_summable c r (by simpa [abs_of_pos h0] using h1)
  have he : ∀ k, (coefficient c k * (r:ℂ) ^ k).re = (if c k then 1 else 0) * r ^ k := by
    intro k
    unfold coefficient
    split
    · rw [one_mul, one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp
  have hr : (fn c r).re = ∑' k, (if c k then (1:ℝ) else 0) * r ^ k := by
    unfold fn
    rw [Complex.re_tsum hs]
    exact tsum_congr he
  have hsr : Summable fun k => (if c k then (1:ℝ) else 0) * r ^ k := by
    have := (Complex.hasSum_re hs.hasSum).summable
    simpa only [he] using this
  have hp : 0 < (fn c r).re := by
    rw [hr]
    refine hsr.tsum_pos (fun j => ?_) k ?_
    · split <;> positivity
    · simp [hk, h0]
  intro h
  rw [h] at hp
  simp at hp

/-- A set of at most three points of the unit circle, closed under inversion and
without the point -1. -/
lemma node_set (s : Finset ℂ) (hne : s.Nonempty) (h3 : s.card ≤ 3)
    (h1 : ∀ x ∈ s, ‖x‖ = 1) (hc : ∀ x ∈ s, x⁻¹ ∈ s) (hm : (-1 : ℂ) ∉ s) :
    s = {1} ∨ ∃ t : ℂ, ‖t‖ = 1 ∧ t.im ≠ 0 ∧ (s = {t, t⁻¹} ∨ s = {1, t, t⁻¹}) := by
  classical
  have hinv : ∀ x ∈ s, x⁻¹ = starRingEnd ℂ x := fun x hx => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1 x hx]; simp
  have hreal : ∀ x ∈ s, x.im = 0 → x = 1 := by
    intro x hx hi
    have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hn := h1 x hx
    rw [hxr, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases eq_or_eq_neg_of_abs_eq hn with h | h
    · rw [hxr, h]; simp
    · exfalso; apply hm; rw [hxr, h] at hx; simpa using hx
  have hself : ∀ x ∈ s, x.im ≠ 0 → x ≠ x⁻¹ := by
    intro x hx hi h
    rw [hinv x hx] at h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    exact hi (by linarith)
  by_cases h : ∀ x ∈ s, x.im = 0
  · left
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun x hx => hreal x hx (h x hx)⟩
  · right
    push Not at h
    obtain ⟨t, ht, hti⟩ := h
    have hu : ∀ u ∈ s, u = t ∨ u = t⁻¹ ∨ u = 1 := by
      intro u hu
      by_contra hcon
      push Not at hcon
      obtain ⟨a1, a2, a3⟩ := hcon
      have hui : u.im ≠ 0 := fun h => a3 (hreal u hu h)
      have b1 : u⁻¹ ≠ t := fun h => a2 (by rw [← h, inv_inv])
      have b2 : u⁻¹ ≠ t⁻¹ := fun h => a1 (inv_injective h)
      have hsub : ({t, t⁻¹, u, u⁻¹} : Finset ℂ) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [ht, hc _ ht, hu, hc _ hu]
      have hcard : ({t, t⁻¹, u, u⁻¹} : Finset ℂ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hself u hu hui
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨a2.symm, b2.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hself t ht hti, a1.symm, b1.symm⟩
      have := Finset.card_le_card hsub
      omega
    refine ⟨t, h1 t ht, hti, ?_⟩
    by_cases h1s : (1:ℂ) ∈ s
    · right
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; have := hu x hx; tauto
      · rintro (rfl | rfl | rfl)
        exacts [h1s, ht, hc _ ht]
    · left
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hu x hx with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ hx) h1s
      · rintro (rfl | rfl)
        exacts [ht, hc _ ht]

/-- A zero of order at least two is a zero of the derivative. -/
lemma deriv_zero_of_order (F U : ℂ → ℂ) (Z : Finset ℂ) (n : ℂ → ℕ) (z : ℂ) (hz : z ∈ Z)
    (h2 : 2 ≤ n z) (hF : ∀ x, F x = (∏ y ∈ Z, (x - y) ^ n y) * U x)
    (hU : DifferentiableAt ℂ U z) : HasDerivAt F 0 z := by
  classical
  let p : ℂ → ℂ := fun x => ∏ y ∈ Z.erase z, (x - y) ^ n y
  have h3 : DifferentiableAt ℂ p z := by
    refine DifferentiableAt.fun_finsetProd fun y _ => ?_
    exact (differentiableAt_id.sub_const y).pow _
  have h1 : DifferentiableAt ℂ (fun x : ℂ => (x - z) ^ (n z - 2)) z :=
    (differentiableAt_id.sub_const z).pow _
  have hq : DifferentiableAt ℂ (fun x => (x - z) ^ (n z - 2) * p x * U x) z := (h1.mul h3).mul hU
  have he : F = fun x => (x - z) ^ 2 * ((x - z) ^ (n z - 2) * p x * U x) := by
    funext x
    rw [hF, ← Finset.mul_prod_erase Z _ hz]
    have : (x - z) ^ n z = (x - z) ^ 2 * (x - z) ^ (n z - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    simp only [p]
    ring
  rw [he]
  have hp : HasDerivAt (fun x : ℂ => (x - z) ^ 2) 0 z :=
    HasDerivAt.congr_deriv (((hasDerivAt_id z).sub_const z).pow 2) (by simp)
  exact HasDerivAt.congr_deriv (hp.mul hq.hasDerivAt) (by simp)

end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

/-- A radius slightly larger than 1 without further zeros. -/
lemma radius (F : ℂ → ℂ) (ρ' : ℝ) (h1 : 1 < ρ') (hF : AnalyticOnNhd ℂ F (Metric.ball 0 ρ'))
    (hF1 : F (-1) ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ R < ρ' ∧ ∀ x : ℂ, ‖x‖ ≤ R → F x = 0 → ‖x‖ ≤ 1 := by
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between h1
  have hm1 : (-1:ℂ) ∈ Metric.ball (0:ℂ) ρ' := by simpa using h1
  have hfin := finite_zeros ρ' ρ hρ2 F hF (-1) hm1 hF1
  have h2 : ∀ᶠ R in 𝓝[>] (1:ℝ), ∀ x ∈ {x | x ∈ Metric.closedBall (0:ℂ) ρ ∧ F x = 0},
      1 < ‖x‖ → R < ‖x‖ := by
    rw [Filter.eventually_all_finite hfin]
    intro x _
    by_cases hx : 1 < ‖x‖
    · filter_upwards [Ioo_mem_nhdsGT hx] with R hR _ using hR.2
    · exact Eventually.of_forall fun R h => absurd h hx
  obtain ⟨R, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT hρ1)).exists
  refine ⟨R, h4.1, h4.2.trans hρ2, fun x hx hFx => ?_⟩
  by_contra hcon
  exact absurd (h3 x ⟨by simpa using hx.trans h4.2.le, hFx⟩ (not_le.mp hcon)) (not_lt.mpr hx)

/-- Factorization near the closed unit disc of a function with simple zeros on the circle. -/
lemma factor_disc (F : ℂ → ℂ) (ρ' : ℝ) (h1 : 1 < ρ') (hF : AnalyticOnNhd ℂ F (Metric.ball 0 ρ'))
    (hF1 : F (-1) ≠ 0) (hsimple : ∀ z : ℂ, ‖z‖ = 1 → F z = 0 → ¬ HasDerivAt F 0 z) :
    ∃ (s : Finset ℂ) (W : ℂ[X]) (R : ℝ) (U : ℂ → ℂ),
      (∀ x, x ∈ s ↔ ‖x‖ = 1 ∧ F x = 0) ∧ W.Monic ∧
      (∀ T : Finset ℂ, (∀ x ∈ T, ‖x‖ < 1 ∧ F x = 0) → T.card ≤ W.natDegree) ∧
      (∀ x, W.eval x = 0 → ‖x‖ < 1) ∧ 1 < R ∧ R < ρ' ∧
      AnalyticOnNhd ℂ U (Metric.closedBall 0 R) ∧ (∀ x : ℂ, ‖x‖ ≤ R → U x ≠ 0) ∧
      ∀ x : ℂ, F x = (W * ∏ a ∈ s, (X - Polynomial.C a)).eval x * U x := by
  classical
  obtain ⟨R, hR1, hRr, hRz⟩ := radius F ρ' h1 hF hF1
  have hm1 : (-1:ℂ) ∈ Metric.ball (0:ℂ) ρ' := by simpa using h1
  have hsub : Metric.closedBall (0:ℂ) R ⊆ Metric.ball 0 ρ' := Metric.closedBall_subset_ball hRr
  have hfin : {x | x ∈ Metric.closedBall (0:ℂ) R ∧ F x = 0}.Finite :=
    finite_zeros ρ' R hRr F hF (-1) hm1 hF1
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℂ, ∀ x, x ∈ Z ↔ ‖x‖ ≤ R ∧ F x = 0 :=
    ⟨hfin.toFinset, fun x => by simp⟩
  obtain ⟨n, U, hU, hFU, hUZ⟩ := factor (Metric.closedBall 0 R) F
    (fun x hx => hF x (hsub hx)) (fun z hz hcon => hF1
      (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
        (hsub hz) hcon hm1)) Z (fun z hz => by simpa using ((hZ z).mp hz).1)
  have hn1 : ∀ z ∈ Z, n z ≠ 0 := by
    intro z hz hn0
    have hF := ((hZ z).mp hz).2
    rw [hFU] at hF
    rcases mul_eq_zero.mp hF with hF | hF
    · obtain ⟨y, hy, hy0⟩ := Finset.prod_eq_zero_iff.mp hF
      have hzy : z = y := sub_eq_zero.mp (pow_eq_zero_iff'.mp hy0).1
      exact (pow_eq_zero_iff'.mp hy0).2 (hzy ▸ hn0)
    · exact hUZ z hz hF
  have hcirc : ∀ z ∈ Z, ‖z‖ = 1 → n z = 1 := by
    intro z hz hz1
    by_contra hcon
    have h2 : 2 ≤ n z := by have := hn1 z hz; omega
    obtain ⟨hzR, hzF⟩ := (hZ z).mp hz
    exact hsimple z hz1 hzF
      (deriv_zero_of_order F U Z n z hz h2 hFU (hU z (by simpa using hzR)).differentiableAt)
  have hprod : ∀ (I : Finset ℂ) (x : ℂ), (∏ z ∈ I, (X - Polynomial.C z) ^ n z).eval x =
      ∏ z ∈ I, (x - z) ^ n z := fun I x => by
    rw [eval_prod]
    exact Finset.prod_congr rfl fun z _ => by rw [eval_pow, eval_sub, eval_X, eval_C]
  refine ⟨Z.filter fun z => ‖z‖ = 1, ∏ z ∈ Z.filter fun z => ‖z‖ < 1, (X - Polynomial.C z) ^ n z,
    R, U, ?_, monic_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow _, ?_, ?_, hR1, hRr, hU, ?_, ?_⟩
  · intro x
    rw [Finset.mem_filter, hZ]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_le hR1.le, h.2⟩, h.1⟩⟩
  · intro T hT
    rw [natDegree_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow _]
    have h3 : T ⊆ Z.filter fun z => ‖z‖ < 1 := fun x hx =>
      Finset.mem_filter.mpr ⟨(hZ x).mpr ⟨(hT x hx).1.le.trans hR1.le, (hT x hx).2⟩, (hT x hx).1⟩
    refine (Finset.card_le_card h3).trans ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [(monic_X_sub_C z).natDegree_pow, natDegree_X_sub_C, mul_one]
    exact Nat.one_le_iff_ne_zero.mpr (hn1 z (Finset.mem_filter.mp hz).1)
  · intro x hx
    rw [hprod] at hx
    obtain ⟨y, hy, hy0⟩ := Finset.prod_eq_zero_iff.mp hx
    rw [sub_eq_zero.mp (pow_eq_zero_iff'.mp hy0).1]
    exact (Finset.mem_filter.mp hy).2
  · intro x hx hx0
    have : F x = 0 := by rw [hFU, hx0, mul_zero]
    exact hUZ x ((hZ x).mpr ⟨hx, this⟩) hx0
  · intro x
    rw [hFU x, eval_mul, hprod, eval_prod]
    congr 1
    have h4 : ∏ z ∈ Z.filter (fun z => ‖z‖ = 1), (X - Polynomial.C z).eval x =
        ∏ z ∈ Z.filter (fun z => ¬ ‖z‖ < 1), (x - z) ^ n z := by
      have h5 : Z.filter (fun z => ‖z‖ = 1) = Z.filter (fun z => ¬ ‖z‖ < 1) := by
        refine Finset.filter_congr fun z hz => ?_
        have := hRz z ((hZ z).mp hz).1 ((hZ z).mp hz).2
        exact ⟨fun h => h.not_lt, fun h => le_antisymm this (not_lt.mp h)⟩
      rw [h5]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hy' := Finset.mem_filter.mp hy
      have := hRz y ((hZ y).mp hy'.1).1 ((hZ y).mp hy'.1).2
      rw [hcirc y hy'.1 (le_antisymm this (not_lt.mp hy'.2)), pow_one, eval_sub, eval_X, eval_C]
    rw [h4]
    exact (Finset.prod_filter_mul_prod_filter_not Z (fun z => ‖z‖ < 1) _).symm
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

/-- The set of good radii in H1. -/
def Good (c : ℕ → Bool) : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧
      ∃ a b e : ℂ, ‖a‖ = r ∧ fn c a = 0 ∧
        ∀ z : ℂ, ‖z‖ = r → fn c z = 0 → deriv (fn c) z ≠ 0 ∧ (z = a ∨ z = b ∨ z = e)}

lemma norm_scale (r : ℝ) (hr : 0 < r) (x : ℂ) : ‖-(r:ℂ) * x‖ = r * ‖x‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]

lemma scaled_analytic (c : ℕ → Bool) (r : ℝ) (hr : 0 < r) :
    AnalyticOnNhd ℂ (fun x => fn c (-(r:ℂ) * x)) (Metric.ball 0 (1 / r)) := by
  intro x hx
  have hx' : ‖x‖ < 1 / r := by simpa using hx
  have h1 : ‖-(r:ℂ) * x‖ < 1 := by
    rw [norm_scale r hr, mul_comm]; exact (lt_div_iff₀ hr).mp hx'
  have h2 : AnalyticAt ℂ (fn c) (-(r:ℂ) * x) := fn_analytic c _ (by simpa using h1)
  have h3 : AnalyticAt ℂ (fun x : ℂ => -(r:ℂ) * x) x := analyticAt_const.mul analyticAt_id
  exact AnalyticAt.fun_comp h2 h3

lemma scaled_simple (c : ℕ → Bool) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (z : ℂ) (hz : ‖z‖ = 1)
    (hd : deriv (fn c) (-(r:ℂ) * z) ≠ 0) : ¬ HasDerivAt (fun x => fn c (-(r:ℂ) * x)) 0 z := by
  intro h0
  have h1 : HasDerivAt (fun x : ℂ => -(r:ℂ) * x) (-r) z :=
    HasDerivAt.congr_deriv ((hasDerivAt_id z).const_mul (-(r:ℂ))) (by simp)
  have h2 : DifferentiableAt ℂ (fn c) (-(r:ℂ) * z) :=
    (fn_analytic c _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_scale r hr, hz, mul_one]; exact hr1)).differentiableAt
  have h3 : HasDerivAt (fun x => fn c (-(r:ℂ) * x)) (deriv (fn c) (-(r:ℂ) * z) * -r) z :=
    HasDerivAt.comp z h2.hasDerivAt h1
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact mul_ne_zero hd (neg_ne_zero.mpr hrc) (h3.unique h0)

/-- Lemma 1: selection of the circle and factorization. -/
lemma selection (c : ℕ → Bool) (h : (Good c).Infinite) (K : ℕ) :
    ∃ (r : ℝ) (s : Finset ℂ) (W : ℂ[X]) (R : ℝ) (U : ℂ → ℂ),
      0 < r ∧ r < 1 ∧
      (s = {1} ∨ ∃ t : ℂ, ‖t‖ = 1 ∧ t.im ≠ 0 ∧ (s = {t, t⁻¹} ∨ s = {1, t, t⁻¹})) ∧
      (∀ a ∈ s, ‖a‖ = 1) ∧
      W.Monic ∧ K ≤ W.natDegree ∧ (∀ x, W.eval x = 0 → ‖x‖ < 1) ∧
      1 < R ∧ R * r < 1 ∧ AnalyticOnNhd ℂ U (Metric.closedBall 0 R) ∧
      (∀ x : ℂ, ‖x‖ ≤ R → U x ≠ 0) ∧
      ∀ x : ℂ, fn c (-r * x) = (W * ∏ a ∈ s, (X - Polynomial.C a)).eval x * U x := by
  classical
  obtain ⟨T, hTs, hTc⟩ := h.exists_subset_card_eq (K + 1)
  have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr, hmax⟩ : ∃ r ∈ T, ∀ r' ∈ T, r' ≤ r :=
    ⟨T.max' hTn, T.max'_mem hTn, fun r' hr' => T.le_max' r' hr'⟩
  have hw : ∀ r' ∈ T, ∃ a : ℂ, ‖a‖ = r' ∧ fn c a = 0 := fun r' hr' => by
    obtain ⟨_, _, a, _, _, h1, h2, _⟩ := hTs hr'
    exact ⟨a, h1, h2⟩
  choose! w hw1 hw2 using hw
  obtain ⟨hr0, hr1, a, b, e, ha, hfa, hall⟩ := hTs hr
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  obtain ⟨k, hk⟩ : ∃ k, c k = true := by
    by_contra hcon
    have hcon' : ∀ k, coefficient c k = 0 := fun k => by
      unfold coefficient
      rw [if_neg fun h => hcon ⟨k, h⟩]
    have h0 : fn c = fun _ => 0 := by
      funext z
      show ∑' k : ℕ, coefficient c k * z ^ k = 0
      simp only [hcon', zero_mul, tsum_zero]
    apply (hall a ha hfa).1
    rw [h0, deriv_const]
  have hrr : 1 < 1 / r := by rwa [lt_div_iff₀ hr0, one_mul]
  have hF1 : fn c (-(r:ℂ) * (-1)) ≠ 0 := by
    rw [neg_mul_neg, mul_one]; exact fn_pos c k hk r hr0 hr1
  have hnorm := norm_scale r hr0
  obtain ⟨s, W, R, U, hs, hWm, hWc, hWr, hR1, hRr, hU, hU0, hFU⟩ :=
    factor_disc (fun x => fn c (-(r:ℂ) * x)) (1 / r) hrr (scaled_analytic c r hr0) hF1
      (fun z hz hz0 => scaled_simple c r hr0 hr1 z hz
        (hall _ (by rw [hnorm, hz, mul_one]) hz0).1)
  have hscale (x : ℂ) : -(r:ℂ) * (-x / r) = x := by
    rw [neg_mul, mul_div_cancel₀ _ hrc, neg_neg]
  have hback (x y : ℂ) (h : -(r:ℂ) * x = y) : x = -y / r := by
    rw [← h, neg_mul, neg_neg, mul_div_cancel_left₀ _ hrc]
  have hnormdiv (x : ℂ) : ‖-x / (r:ℂ)‖ = ‖x‖ / r := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  refine ⟨r, s, W, R, U, hr0, hr1, ?_, fun x hx => ((hs x).mp hx).1, hWm, ?_, hWr, hR1,
    (lt_div_iff₀ hr0).mp hRr, hU, hU0, hFU⟩
  · refine node_set s ⟨-a / r, (hs _).mpr ⟨?_, ?_⟩⟩ ?_ (fun x hx => ((hs x).mp hx).1) ?_ ?_
    · rw [hnormdiv, ha, div_self hr0.ne']
    · show fn c _ = 0
      rw [hscale, hfa]
    · have : s ⊆ ({-a / r, -b / r, -e / r} : Finset ℂ) := by
        intro x hx
        obtain ⟨h1, h2⟩ := (hs x).mp hx
        have h3 := (hall (-r * x) (by rw [hnorm, h1, mul_one]) h2).2
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        exact h3.imp (hback x a) (Or.imp (hback x b) (hback x e))
      exact (Finset.card_le_card this).trans Finset.card_le_three
    · intro x hx
      obtain ⟨h1, h2⟩ := (hs x).mp hx
      have hinv : x⁻¹ = starRingEnd ℂ x := Complex.inv_eq_conj h1
      refine (hs _).mpr ⟨by rw [norm_inv, h1, inv_one], ?_⟩
      show fn c _ = 0
      have h3 : -(r:ℂ) * x⁻¹ = starRingEnd ℂ (-r * x) := by
        rw [hinv, map_mul, map_neg, Complex.conj_ofReal]
      have h4 : fn c (-(r:ℂ) * x) = 0 := h2
      rw [h3, fn_conj, h4, map_zero]
    · intro hx
      exact hF1 ((hs _).mp hx).2
  · have h2 := hWc ((T.erase r).image fun r' => -w r' / r) (fun x hx => by
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hx
      have hr'' := Finset.mem_erase.mp hr'
      have hlt : r' < r := lt_of_le_of_ne (hmax r' hr''.2) hr''.1
      constructor
      · rw [hnormdiv, hw1 r' hr''.2, div_lt_one hr0]; exact hlt
      · show fn c _ = 0
        rw [hscale, hw2 r' hr''.2])
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hr] at h2
    · omega
    · intro x hx y hy hxy
      have h1 := congrArg norm hxy
      simp only [hnormdiv] at h1
      rw [hw1 x (Finset.mem_of_mem_erase hx), hw1 y (Finset.mem_of_mem_erase hy)] at h1
      exact (div_left_inj' hr0.ne').mp h1
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial

/-- Remainders of the powers of `X` modulo a product of linear factors with small roots. -/
lemma rem_bound (b : ℝ) (hb : 0 < b) (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖ < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k i : ℕ,
      ‖((X ^ k : ℂ[X]) %ₘ (t.map fun a => X - Polynomial.C a).prod).coeff i‖ ≤ C * b ^ k := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, fun k i => by simp⟩
  | cons a t ih =>
    obtain ⟨C', hC', hr⟩ := ih fun x hx => ht x (Multiset.mem_cons_of_mem hx)
    have hab := ht a (Multiset.mem_cons_self _ _)
    set W' : ℂ[X] := (t.map fun a => X - Polynomial.C a).prod with hW'
    have hm : W'.Monic := monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
    have hW1 : ((a ::ₘ t).map fun a => X - Polynomial.C a).prod = (X - Polynomial.C a) * W' := by
      simp [hW']
    rw [hW1]
    set r : ℕ → ℂ[X] := fun k => (X ^ k : ℂ[X]) %ₘ W' with hrdef
    set q : ℕ → ℂ[X] := fun k => (X ^ k : ℂ[X]) /ₘ W' with hqdef
    have hdr : ∀ k, (r k).degree < W'.degree := fun k => degree_modByMonic_lt _ hm
    have hdiv : ∀ k, r k + W' * q k = X ^ k := fun k => modByMonic_add_div _ W'
    set l : ℕ → ℂ := fun k => (X * r k).coeff W'.natDegree with hl
    have hlb : ∀ k, ‖l k‖ ≤ C' * b ^ k := by
      intro k
      simp only [hl]
      rcases Nat.eq_zero_or_pos W'.natDegree with h | h
      · rw [h, mul_coeff_zero, coeff_X_zero, zero_mul, norm_zero]; positivity
      · obtain ⟨j, hj⟩ : ∃ j, W'.natDegree = j + 1 := ⟨W'.natDegree - 1, by omega⟩
        rw [hj, coeff_X_mul]
        exact hr k _
    have hstep : ∀ k, q (k + 1) = X * q k + Polynomial.C (l k) := by
      intro k
      refine (div_modByMonic_unique (X * q k + Polynomial.C (l k)) (X * r k - W' * Polynomial.C (l k)) hm ⟨?_, ?_⟩).1
      · rw [pow_succ, ← hdiv k]; ring
      · rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
        intro i hi
        rw [coeff_sub, coeff_mul_C]
        rcases hi.eq_or_lt with h | h
        · rw [← h, hm.coeff_natDegree, one_mul, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul, sub_zero]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [coeff_X_mul]
          refine coeff_eq_zero_of_degree_lt ((hdr k).trans_le ?_)
          rw [degree_eq_natDegree hm.ne_zero]
          exact_mod_cast Nat.lt_succ_iff.mp h
    set e : ℕ → ℂ := fun k => (q k).eval a with he
    have hes : ∀ k, e (k + 1) = a * e k + l k := by
      intro k; simp only [he]; rw [hstep]; simp
    have hba : 0 < b - ‖a‖ := by linarith
    set Q : ℝ := C' / (b - ‖a‖) + ‖e 0‖ with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have heb : ∀ k, ‖e k‖ ≤ Q * b ^ k := by
      intro k
      induction k with
      | zero =>
        have : 0 ≤ C' / (b - ‖a‖) := by positivity
        rw [pow_zero, mul_one, hQ]; linarith
      | succ k ih =>
        have h1 : ‖a‖ * Q + C' ≤ Q * b := by
          have : C' ≤ Q * (b - ‖a‖) := by
            rw [← div_le_iff₀ hba, hQ]
            linarith [norm_nonneg (e 0)]
          linarith
        calc ‖e (k + 1)‖ ≤ ‖a‖ * ‖e k‖ + ‖l k‖ := by
              rw [hes, ← norm_mul]; exact norm_add_le _ _
          _ ≤ ‖a‖ * (Q * b ^ k) + C' * b ^ k :=
              add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) (hlb k)
          _ = (‖a‖ * Q + C') * b ^ k := by ring
          _ ≤ (Q * b) * b ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
    have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖W'.coeff i‖ ≤ B := by
      refine ⟨∑ i ∈ W'.support, ‖W'.coeff i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i => ?_⟩
      by_cases hi : i ∈ W'.support
      · exact Finset.single_le_sum (f := fun i => ‖W'.coeff i‖) (fun _ _ => norm_nonneg _) hi
      · rw [notMem_support_iff.mp hi, norm_zero]
        exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨B, hB0, hB⟩ := hbd
    refine ⟨C' + B * Q, by positivity, fun k i => ?_⟩
    have hrem : (X ^ k : ℂ[X]) %ₘ ((X - Polynomial.C a) * W') = r k + W' * Polynomial.C (e k) := by
      refine (div_modByMonic_unique (q k /ₘ (X - Polynomial.C a)) _ ((monic_X_sub_C a).mul hm) ⟨?_, ?_⟩).2
      · have h1 := modByMonic_add_div (q k) (X - Polynomial.C a)
        rw [modByMonic_X_sub_C_eq_C_eval] at h1
        calc _ = r k + W' * (Polynomial.C ((q k).eval a) + (X - Polynomial.C a) * (q k /ₘ (X - Polynomial.C a))) := by
              ring
          _ = _ := by rw [h1, hdiv]
      · have h2 : ((X - Polynomial.C a) * W').degree = W'.degree + 1 := by
          rw [degree_mul, degree_X_sub_C, add_comm]
        rw [h2, degree_eq_natDegree hm.ne_zero]
        have h3 : (r k + W' * Polynomial.C (e k)).degree ≤ (W'.natDegree : WithBot ℕ) := by
          refine (degree_add_le _ _).trans (max_le ?_ ?_)
          · rw [← degree_eq_natDegree hm.ne_zero]; exact (hdr k).le
          · rw [degree_le_iff_coeff_zero]
            intro j hj
            rw [coeff_mul_C, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj), zero_mul]
        exact h3.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    rw [hrem, coeff_add, coeff_mul_C]
    calc _ ≤ ‖(r k).coeff i‖ + ‖W'.coeff i‖ * ‖e k‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ C' * b ^ k + B * (Q * b ^ k) :=
          add_le_add (hr k i) (mul_le_mul (hB i) (heb k) (norm_nonneg _) hB0)
      _ = _ := by ring

/-- Lower bound away from the roots. -/
lemma prod_lower (b : ℝ) (hb : 0 < b) (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖ < b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℂ, b ≤ ‖x‖ →
      κ * ‖x‖ ^ t.card ≤ ‖((t.map fun a => X - Polynomial.C a).prod).eval x‖ := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, fun x _ => by simp⟩
  | cons a t ih =>
    obtain ⟨κ, h0, h⟩ := ih fun x hx => ht x (Multiset.mem_cons_of_mem hx)
    have hab := ht a (Multiset.mem_cons_self _ _)
    have h1 : 0 < 1 - ‖a‖ / b := by rw [sub_pos, div_lt_one hb]; exact hab
    refine ⟨(1 - ‖a‖ / b) * κ, by positivity, fun x hx => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, Multiset.card_cons]
    have h2 : (1 - ‖a‖ / b) * ‖x‖ ≤ ‖(X - Polynomial.C a).eval x‖ := by
      rw [eval_sub, eval_X, eval_C]
      have h3 := norm_sub_norm_le x a
      have h4 : ‖a‖ ≤ ‖a‖ / b * ‖x‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      linarith
    calc _ = ((1 - ‖a‖ / b) * ‖x‖) * (κ * ‖x‖ ^ t.card) := by ring
      _ ≤ _ := mul_le_mul h2 (h x hx) (by positivity) (norm_nonneg _)

/-- Coefficient norm of polynomials of degree at most `m`. -/
noncomputable def nrm (m : ℕ) (A : ℂ[X]) : ℝ := ∑ i ∈ Finset.range (m + 1), ‖A.coeff i‖

lemma nrm_nonneg (m : ℕ) (A : ℂ[X]) : 0 ≤ nrm m A := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma mul_coeff_bound (m : ℕ) (A : ℂ[X]) (hA : A.natDegree ≤ m) (u : PowerSeries ℂ) (M y : ℝ)
    (hM : 0 < M) (hy : 0 < y) (hy1 : y < 1) (hu : ∀ k, ‖PowerSeries.coeff k u‖ ≤ M * y ^ k) (k : ℕ) :
    ‖PowerSeries.coeff k ((A : PowerSeries ℂ) * u)‖ ≤ nrm m A * (M * (y⁻¹) ^ m) * y ^ k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (A : PowerSeries ℂ) * PowerSeries.coeff j u) k]
  have hinv : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1.le
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), ‖A.coeff i‖ * ((M * (y⁻¹) ^ m) * y ^ k) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, Polynomial.coeff_coe]
        by_cases him : m < i
        · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt him)]; simp
        · refine mul_le_mul_of_nonneg_left ((hu _).trans ?_) (norm_nonneg _)
          have h1 : y ^ (k - i) = (y⁻¹) ^ i * y ^ k := by
            rw [← Nat.sub_add_cancel hik, pow_add, Nat.add_sub_cancel, inv_pow]
            field_simp
          rw [h1, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hM.le
          exact pow_le_pow_right₀ hinv (by omega)
    _ = (∑ i ∈ Finset.range (k + 1), ‖A.coeff i‖) * ((M * (y⁻¹) ^ m) * y ^ k) := by
        rw [Finset.sum_mul]
    _ ≤ nrm m A * ((M * (y⁻¹) ^ m) * y ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rcases le_total k m with hkm | hkm
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => norm_nonneg _
        · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).ge
          rw [Finset.mem_range] at hi
          rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    _ = _ := by ring

lemma conv_bound (v g : PowerSeries ℂ) (M y G : ℝ) (hM : 0 < M) (hy : 0 < y) (hy1 : y < 1)
    (hv : ∀ k, ‖PowerSeries.coeff k v‖ ≤ M * y ^ k) (hG : ∀ k, ‖PowerSeries.coeff k g‖ ≤ G) (k : ℕ) :
    ‖PowerSeries.coeff k (v * g)‖ ≤ M / (1 - y) * G := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i v * PowerSeries.coeff j g) k]
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), M * y ^ i * G := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hv i) (hG _) (norm_nonneg _) (by positivity)
    _ = M * G * ∑ i ∈ Finset.range (k + 1), y ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ M * G * (1 - y)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hy.le hy1]
        exact (summable_geometric_of_lt_one hy.le hy1).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by ring

/-- Passing a linear functional through multiplication by a polynomial. -/
lemma ell (l : ℂ[X] →ₗ[ℂ] ℂ) (C b : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (hl : ∀ k, ‖l (X ^ k)‖ ≤ C * b ^ k) (h : PowerSeries ℂ) (G : ℝ)
    (hG : ∀ k, ‖PowerSeries.coeff k h‖ ≤ G) (P : ℂ[X]) :
    ∃ S, HasSum (fun k => PowerSeries.coeff k ((P : PowerSeries ℂ) * h) * l (X ^ k)) S ∧
      HasSum (fun k => PowerSeries.coeff k h * l (P * X ^ k)) S := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨S, h1, h2⟩ := hp
    obtain ⟨S', h1', h2'⟩ := hq
    refine ⟨S + S', ?_, ?_⟩
    · exact (hsc fun k => by rw [Polynomial.coe_add, add_mul, map_add, add_mul]).mpr (h1.add h1')
    · exact (hsc fun k => by rw [add_mul, map_add, mul_add]).mpr (h2.add h2')
  | monomial n a =>
    have hterm : ∀ k, l (monomial n a * X ^ k) = a * l (X ^ (k + n)) := by
      intro k
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul,
        smul_eq_mul, add_comm]
    have hs : Summable fun k => PowerSeries.coeff k h * l (monomial n a * X ^ k) := by
      refine Summable.of_norm_bounded (g := fun k => G * ‖a‖ * C * b ^ n * b ^ k)
        ((summable_geometric_of_lt_one hb.le hb1).mul_left _) fun k => ?_
      rw [hterm, norm_mul, norm_mul]
      calc _ ≤ G * (‖a‖ * (C * b ^ (k + n))) :=
            mul_le_mul (hG k) (mul_le_mul_of_nonneg_left (hl _) (norm_nonneg _))
              (by positivity) hG0
        _ = _ := by rw [pow_add]; ring
    refine ⟨_, ?_, hs.hasSum⟩
    have hc : ∀ k, PowerSeries.coeff k (((monomial n a : ℂ[X]) : PowerSeries ℂ) * h) =
        if n ≤ k then a * PowerSeries.coeff (k - n) h else 0 := by
      intro k
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split <;> simp
    rw [← hasSum_nat_add_iff' n]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [hc, if_neg (by have := Finset.mem_range.mp hi; omega), zero_mul]), sub_zero]
    refine (hsc fun k => ?_).mpr hs.hasSum
    rw [hc, if_pos (by omega), Nat.add_sub_cancel, hterm]
    ring
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial

/-- `A ↦ T_L (A u)`. -/
noncomputable def trL (u : PowerSeries ℂ) (L : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun A := PowerSeries.trunc L ((A : PowerSeries ℂ) * u)
  map_add' A B := by
    ext k; simp only [Polynomial.coe_add, add_mul, PowerSeries.coeff_trunc, coeff_add, map_add]
  map_smul' c A := by
    ext k
    simp only [smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc,
      PowerSeries.coeff_trunc, coeff_C_mul, PowerSeries.coeff_C_mul, RingHom.id_apply]
    split <;> simp

/-- The interpolation polynomial `H_L`. -/
noncomputable def HL (s : Finset ℂ) (u : PowerSeries ℂ) (L : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (Lagrange.interpolate s (id : ℂ → ℂ)).comp
    ((LinearMap.pi fun a : ℂ => ((a⁻¹) ^ L) • (leval a : ℂ[X] →ₗ[ℂ] ℂ)).comp (trL u L))

/-- `E_L A = T_L (A u) - x^L H_L A`. -/
noncomputable def EL (s : Finset ℂ) (u : PowerSeries ℂ) (L : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  trL u L - (LinearMap.mulLeft ℂ (X ^ L : ℂ[X])).comp (HL s u L)

lemma EL_apply (s : Finset ℂ) (u : PowerSeries ℂ) (L : ℕ) (A : ℂ[X]) :
    EL s u L A = trL u L A - X ^ L * HL s u L A := by simp [EL]

lemma trL_coeff (u : PowerSeries ℂ) (L : ℕ) (A : ℂ[X]) (k : ℕ) :
    (trL u L A).coeff k = if k < L then PowerSeries.coeff k ((A : PowerSeries ℂ) * u) else 0 := by
  simp [trL, PowerSeries.coeff_trunc]

lemma trL_eval (u : PowerSeries ℂ) (L : ℕ) (A : ℂ[X]) (x : ℂ) :
    (trL u L A).eval x = ∑ k ∈ Finset.range L, PowerSeries.coeff k ((A : PowerSeries ℂ) * u) * x ^ k := by
  have h : trL u L A = ∑ k ∈ Finset.range L,
      monomial k (PowerSeries.coeff k ((A : PowerSeries ℂ) * u)) := by
    ext k
    rw [trL_coeff, finsetSum_coeff]
    simp [coeff_monomial]
  rw [h, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ => eval_monomial

lemma HL_eval (s : Finset ℂ) (u : PowerSeries ℂ) (L : ℕ) (A : ℂ[X]) (a : ℂ) (ha : a ∈ s) :
    (HL s u L A).eval a = (a⁻¹) ^ L * (trL u L A).eval a := by
  have := Lagrange.eval_interpolate_at_node (s := s) (v := (id : ℂ → ℂ)) (i := a)
    (fun b => (b⁻¹) ^ L * (trL u L A).eval b) (Function.injective_id.injOn) ha
  exact this

lemma HL_degree (s : Finset ℂ) (u : PowerSeries ℂ) (L : ℕ) (A : ℂ[X]) :
    (HL s u L A).degree < s.card :=
  Lagrange.degree_interpolate_lt _ (Function.injective_id.injOn)

lemma HL_bound (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ = 1) (m : ℕ) (u : PowerSeries ℂ) (M y : ℝ)
    (hM : 0 < M) (hy : 0 < y) (hy1 : y < 1) (hu : ∀ k, ‖PowerSeries.coeff k u‖ ≤ M * y ^ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (A : ℂ[X]), A.natDegree ≤ m → ∀ i,
      ‖(HL s u L A).coeff i‖ ≤ C * nrm m A := by
  set B : ℂ → ℂ[X] := fun a => Lagrange.basis s (id : ℂ → ℂ) a
  set Mm := M * (y⁻¹) ^ m with hMm
  have hMm0 : 0 < Mm := by positivity
  have h1y : 0 < 1 - y := by linarith
  have hle : ∀ (p : ℂ[X]) i, ‖p.coeff i‖ ≤ ∑ j ∈ p.support, ‖p.coeff j‖ := by
    intro p i
    by_cases hi : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _) hi
    · rw [notMem_support_iff.mp hi, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨∑ a ∈ s, Mm / (1 - y) * ∑ j ∈ (B a).support, ‖(B a).coeff j‖, by positivity,
    fun L A hA i => ?_⟩
  have h1 : ∀ a ∈ s, ‖(trL u L A).eval a‖ ≤ nrm m A * (Mm / (1 - y)) := by
    intro a ha
    rw [trL_eval]
    calc _ ≤ ∑ k ∈ Finset.range L, nrm m A * Mm * y ^ k := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, norm_pow, hs a ha, one_pow, mul_one]
          exact mul_coeff_bound m A hA u M y hM hy hy1 hu k
      _ = nrm m A * Mm * ∑ k ∈ Finset.range L, y ^ k := by rw [Finset.mul_sum]
      _ ≤ nrm m A * Mm * (1 - y)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (nrm_nonneg _ _) hMm0.le)
          rw [← tsum_geometric_of_lt_one hy.le hy1]
          exact (summable_geometric_of_lt_one hy.le hy1).sum_le_tsum _ fun _ _ => by positivity
      _ = _ := by ring
  have h2 : HL s u L A = ∑ a ∈ s, Polynomial.C ((a⁻¹) ^ L * (trL u L A).eval a) * B a := rfl
  rw [h2, finsetSum_coeff, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [coeff_C_mul, norm_mul, norm_mul, norm_pow, norm_inv, hs a ha, inv_one, one_pow, one_mul]
  calc _ ≤ (nrm m A * (Mm / (1 - y))) * ∑ j ∈ (B a).support, ‖(B a).coeff j‖ :=
        mul_le_mul (h1 a ha) (hle _ _) (norm_nonneg _)
          (mul_nonneg (nrm_nonneg _ _) (by positivity))
    _ = _ := by ring

/-- The analytic part of Lemma 4: if `W` divides `E_L A`, then `A` is close to a multiple of `W`. -/
lemma near (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ = 1) (m : ℕ) (u v : PowerSeries ℂ)
    (huv : v * u = 1) (M M' y : ℝ)
    (hM : 0 < M) (hM' : 0 < M') (hy : 0 < y) (hy1 : y < 1)
    (hu : ∀ k, ‖PowerSeries.coeff k u‖ ≤ M * y ^ k)
    (hv : ∀ k, ‖PowerSeries.coeff k v‖ ≤ M' * y ^ k)
    (W : ℂ[X]) (hW : W.Monic) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (Cr : ℝ)
    (hr : ∀ k i : ℕ, ‖((X ^ k : ℂ[X]) %ₘ W).coeff i‖ ≤ Cr * (q ^ 2) ^ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ) (A : ℂ[X]), A.natDegree ≤ m → W ∣ EL s u L A →
      ∀ i, ‖(A %ₘ W).coeff i‖ ≤ K * q ^ L * nrm m A := by
  obtain ⟨CH, hCH, hH⟩ := HL_bound s hs m u M y hM hy hy1 hu
  have h1y : 0 < 1 - y := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hCr : 0 ≤ Cr := by
    have := (norm_nonneg _).trans (hr 0 0); simpa using this
  set Mm := M * (y⁻¹) ^ m with hMm
  have hMm0 : 0 < Mm := by positivity
  refine ⟨M' / (1 - y) * (Mm + CH) * Cr * (1 - q)⁻¹, by positivity, fun L A hA hdvd i => ?_⟩
  obtain ⟨p, hp⟩ := hdvd
  set l : ℂ[X] →ₗ[ℂ] ℂ := (lcoeff ℂ i).comp (modByMonicHom W) with hl
  have hlX : ∀ P, l P = (P %ₘ W).coeff i := fun P => rfl
  have hb0 : 0 < q ^ 2 := by positivity
  have hb1 : q ^ 2 < 1 := by nlinarith
  have hN := nrm_nonneg m A
  set g : PowerSeries ℂ := (A : PowerSeries ℂ) * u - (EL s u L A : ℂ[X]) with hg
  have hgc : ∀ k, PowerSeries.coeff k g = if k < L then 0 else
      PowerSeries.coeff k ((A : PowerSeries ℂ) * u) + (HL s u L A).coeff (k - L) := by
    intro k
    rw [hg, map_sub, Polynomial.coeff_coe, EL_apply, coeff_sub, trL_coeff, coeff_X_pow_mul']
    by_cases h : k < L
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have hgb : ∀ k, ‖PowerSeries.coeff k g‖ ≤ (Mm + CH) * nrm m A := by
    intro k
    rw [hgc]
    split
    · rw [norm_zero]; positivity
    · refine (norm_add_le _ _).trans ?_
      have h1 := mul_coeff_bound m A hA u M y hM hy hy1 hu k
      have h2 := hH L A hA (k - L)
      have h3 : nrm m A * Mm * y ^ k ≤ nrm m A * Mm :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.le hy1.le)
      linarith
  have hvg := conv_bound v g M' y _ hM' hy hy1 hv hgb
  have hvg0 : ∀ k < L, PowerSeries.coeff k (v * g) = 0 := by
    refine PowerSeries.X_pow_dvd_iff.mp (Dvd.dvd.mul_left ?_ v)
    refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
    rw [hgc, if_pos hk]
  -- the functional on `W * (p v)` vanishes
  have hpv : ∃ G, ∀ k, ‖PowerSeries.coeff k ((p : PowerSeries ℂ) * v)‖ ≤ G := by
    refine ⟨nrm p.natDegree p * (M' * (y⁻¹) ^ p.natDegree), fun k => ?_⟩
    refine (mul_coeff_bound _ p le_rfl v M' y hM' hy hy1 hv k).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg (nrm_nonneg _ _) (by positivity))
      (pow_le_one₀ hy.le hy1.le)
  obtain ⟨G, hG⟩ := hpv
  obtain ⟨S, hS1, hS2⟩ := ell l Cr (q ^ 2) hb0 hb1 (fun k => hr k i) _ G hG W
  have hS0 : S = 0 := by
    refine hS2.unique ?_
    refine (hsc fun k => ?_).mpr hasSum_zero
    rw [hlX, self_mul_modByMonic hW, coeff_zero, mul_zero]
  rw [hS0] at hS1
  obtain ⟨S', hT1, hT2⟩ := ell l Cr (q ^ 2) hb0 hb1 (fun k => hr k i) 1 1 (fun k => by
    rw [PowerSeries.coeff_one]; split <;> simp) A
  have hS' : S' = l A := by
    refine hT2.unique ?_
    refine (hsc fun k => ?_).mpr (hasSum_ite_eq (0:ℕ) (l A))
    rw [PowerSeries.coeff_one]
    split
    · next h => subst h; simp
    · simp
  rw [hS'] at hT1
  have hsum := hT1.sub hS1
  rw [sub_zero] at hsum
  have he : (A : PowerSeries ℂ) * 1 = W * ((p : PowerSeries ℂ) * v) + v * g := by
    have h1 : (v * u) * (A : PowerSeries ℂ) = v * ((EL s u L A : ℂ[X]) + g) := by rw [hg]; ring
    rw [huv, hp, Polynomial.coe_mul] at h1
    rw [mul_one, ← one_mul (A : PowerSeries ℂ), h1]; ring
  rw [← hlX]
  have hfin : ∀ k, ‖PowerSeries.coeff k ((A : PowerSeries ℂ) * 1) * l (X ^ k) -
      PowerSeries.coeff k ((W : PowerSeries ℂ) * ((p : PowerSeries ℂ) * v)) * l (X ^ k)‖ ≤
      (M' / (1 - y) * ((Mm + CH) * nrm m A) * Cr * q ^ L) * q ^ k := by
    intro k
    rw [he, map_add, add_mul, add_sub_cancel_left, norm_mul]
    by_cases hk : k < L
    · rw [hvg0 k hk, norm_zero, zero_mul]; positivity
    · have h1 : ‖l (X ^ k)‖ ≤ Cr * (q ^ L * q ^ k) := by
        refine (hr k i).trans (mul_le_mul_of_nonneg_left ?_ hCr)
        rw [← pow_mul, two_mul, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq1.le (not_lt.mp hk))
          (by positivity)
      calc _ ≤ (M' / (1 - y) * ((Mm + CH) * nrm m A)) * (Cr * (q ^ L * q ^ k)) :=
            mul_le_mul (hvg k) h1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine (HasSum.norm_le_of_bounded hsum
    ((hasSum_geometric_of_lt_one hq.le hq1).mul_left _) hfin).trans (le_of_eq ?_)
  ring

/-- The kernel argument. -/
lemma kernel (s : Finset ℂ) (u : PowerSeries ℂ) (W : ℂ[X]) (hW : W.Monic) (L : ℕ) :
    ∃ A : ℂ[X], A ≠ 0 ∧ A.natDegree ≤ W.natDegree ∧ W ∣ EL s u L A := by
  set m := W.natDegree with hm
  let e := degreeLTEquiv ℂ (m + 1)
  let f : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun i : Fin m =>
    (lcoeff ℂ (i : ℕ)).comp ((modByMonicHom W).comp ((EL s u L).comp
      ((degreeLT ℂ (m + 1)).subtype.comp e.symm.toLinearMap)))
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨(e.symm w : ℂ[X]), ?_, ?_, ?_⟩
  · intro h
    apply hw0
    have : e.symm w = 0 := Subtype.ext h
    simpa using this
  · have := mem_degreeLT.mp (e.symm w).2
    exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
      coeff_eq_zero_of_degree_lt (this.trans_le (by exact_mod_cast Nat.succ_le_of_lt hk))
  · rw [← modByMonic_eq_zero_iff_dvd hW]
    ext i
    by_cases hi : i < m
    · have := congrFun (LinearMap.mem_ker.mp hw) ⟨i, hi⟩
      simpa [f] using this
    · rw [coeff_zero]
      refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ hW).trans_le ?_)
      rw [degree_eq_natDegree hW.ne_zero]
      exact_mod_cast not_lt.mp hi
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial

/-- Lemma 4: the rows. -/
lemma rows (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ = 1) (u v : PowerSeries ℂ)
    (huv : v * u = 1) (M M' y : ℝ)
    (hM : 0 < M) (hM' : 0 < M') (hy : 0 < y) (hy1 : y < 1)
    (hu : ∀ k, ‖PowerSeries.coeff k u‖ ≤ M * y ^ k)
    (hv : ∀ k, ‖PowerSeries.coeff k v‖ ≤ M' * y ^ k)
    (W : ℂ[X]) (hW : W.Monic) (hWr : ∀ x, W.eval x = 0 → ‖x‖ < 1)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (Cr : ℝ)
    (hr : ∀ k i : ℕ, ‖((X ^ k : ℂ[X]) %ₘ W).coeff i‖ ≤ Cr * (q ^ 2) ^ k) :
    ∃ (L0 : ℕ) (K BA : ℝ), 0 ≤ K ∧ 0 ≤ BA ∧ ∀ L ≥ L0, ∃ A : ℂ[X], A.Monic ∧
      A.natDegree = W.natDegree ∧ (W * ∏ a ∈ s, (X - Polynomial.C a)) ∣ EL s u L A ∧
      (∀ i, ‖(A - W).coeff i‖ ≤ K * q ^ L) ∧ nrm W.natDegree A ≤ BA := by
  set m := W.natDegree with hm
  obtain ⟨K0, hK0, hnear⟩ := near s hs m u v huv M M' y hM hM' hy hy1 hu hv W hW q hq hq1 Cr hr
  have hlim : Tendsto (fun L : ℕ => ((m + 1 : ℕ) : ℝ) * K0 * q ^ L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul (((m + 1 : ℕ) : ℝ) * K0)
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  have hNW := nrm_nonneg m W
  refine ⟨L0, K0 * (2 * nrm m W), 2 * nrm m W, by positivity, by positivity, fun L hL => ?_⟩
  obtain ⟨A, hA0, hAm, hAW⟩ := kernel s u W hW L
  have hNA : 0 < nrm m A := by
    rcases (nrm_nonneg m A).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hA0
      ext i
      by_cases hi : i ≤ m
      · have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp h.symm i
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
        simpa using this
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  set B := A %ₘ W with hB
  have hBi := hnear L A hAm hAW
  obtain ⟨a, ha⟩ : ∃ a, A /ₘ W = Polynomial.C a := by
    refine ⟨_, eq_C_of_natDegree_eq_zero ?_⟩
    rw [natDegree_divByMonic _ hW]; omega
  have hdec : A = Polynomial.C a * W + B := by
    have := modByMonic_add_div A W
    rw [ha] at this
    rw [hB]; linear_combination -this
  have hN : nrm m A ≤ 2 * (‖a‖ * nrm m W) := by
    have h1 : nrm m A ≤ ‖a‖ * nrm m W + ((m + 1 : ℕ) : ℝ) * (K0 * q ^ L * nrm m A) := by
      unfold nrm
      rw [Finset.mul_sum]
      calc _ ≤ ∑ i ∈ Finset.range (m + 1), (‖a‖ * ‖W.coeff i‖ + K0 * q ^ L * nrm m A) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h2 : A.coeff i = a * W.coeff i + B.coeff i := by
              conv_lhs => rw [hdec]
              rw [coeff_add, coeff_C_mul]
            rw [h2, ← norm_mul]
            exact (norm_add_le _ _).trans (add_le_add le_rfl (hBi i))
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rfl
    have h2 := hL0 L hL
    have h3 : ((m + 1 : ℕ) : ℝ) * (K0 * q ^ L * nrm m A) ≤ 1 / 2 * nrm m A := by
      rw [show ((m + 1 : ℕ) : ℝ) * (K0 * q ^ L * nrm m A) =
        ((m + 1 : ℕ) : ℝ) * K0 * q ^ L * nrm m A by ring]
      exact mul_le_mul_of_nonneg_right h2.le hNA.le
    linarith
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_mul, mul_zero] at hN
    linarith
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hN' : ‖a‖⁻¹ * nrm m A ≤ 2 * nrm m W := by
    rw [inv_mul_le_iff₀ han]; linarith
  have hA' : Polynomial.C a⁻¹ * A = W + Polynomial.C a⁻¹ * B := by
    conv_lhs => rw [hdec]
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha0, Polynomial.C_1, one_mul]
  have hdB : (Polynomial.C a⁻¹ * B).degree < W.degree := by
    rw [degree_C_mul (inv_ne_zero ha0)]
    exact degree_modByMonic_lt _ hW
  have hDdvd : (∏ a ∈ s, (X - Polynomial.C a)) ∣ EL s u L A := by
    refine Finset.prod_dvd_of_coprime ?_ fun x hx => ?_
    · intro x _ z _ hxz
      exact pairwise_coprime_X_sub_C Function.injective_id hxz
    · rw [dvd_iff_isRoot, IsRoot, EL_apply, eval_sub, eval_mul, eval_pow, eval_X, HL_eval s u L A x hx]
      have hx0 : x ≠ 0 := by
        rintro rfl; have := hs 0 hx; simp at this
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul, sub_self]
  have hcop : IsCoprime W (∏ a ∈ s, (X - Polynomial.C a)) := by
    refine IsCoprime.prod_right fun x hx => IsCoprime.symm ?_
    rw [(irreducible_X_sub_C x).coprime_iff_not_dvd, dvd_iff_isRoot]
    intro h
    have := hWr x h
    rw [hs x hx] at this
    exact lt_irrefl _ this
  refine ⟨Polynomial.C a⁻¹ * A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA']; exact hW.add_of_left hdB
  · rw [hA']; exact natDegree_add_eq_left_of_degree_lt hdB
  · have := (hcop.mul_dvd hAW hDdvd).mul_left (Polynomial.C a⁻¹)
    rwa [← smul_eq_C_mul, ← map_smul, smul_eq_C_mul] at this
  · intro i
    rw [hA', add_sub_cancel_left, coeff_C_mul, norm_mul, norm_inv]
    calc _ ≤ ‖a‖⁻¹ * (K0 * q ^ L * nrm m A) := mul_le_mul_of_nonneg_left (hBi i) (by positivity)
      _ = K0 * q ^ L * (‖a‖⁻¹ * nrm m A) := by ring
      _ ≤ K0 * q ^ L * (2 * nrm m W) := mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = _ := by ring
  · refine le_trans (le_of_eq ?_) hN'
    unfold nrm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, norm_mul, norm_inv]

/-- First half of (3): convergence of `S_L` to `W U`. -/
lemma conv (m : ℕ) (u : PowerSeries ℂ) (U : ℂ → ℂ) (R : ℝ) (hR : 1 < R) (hrep : Rep u U R)
    (M : ℝ) (hM : 0 < M) (hu : ∀ k, ‖PowerSeries.coeff k u‖ ≤ M * (R⁻¹) ^ k)
    (W : ℂ[X]) (hWm : W.natDegree ≤ m) (K q : ℝ) (hK : 0 ≤ K) (hq : 0 < q) (hq1 : q < 1)
    (w : ℝ) (hw : 0 < w) (hwR : w < R) :
    ∃ C τ : ℝ, 0 ≤ τ ∧ τ < 1 ∧ ∀ (L : ℕ) (A : ℂ[X]), A.natDegree ≤ m →
      (∀ i, ‖(A - W).coeff i‖ ≤ K * q ^ L) → ∀ x : ℂ, ‖x‖ ≤ w →
        ‖(trL u L A).eval x - W.eval x * U x‖ ≤ C * τ ^ L := by
  have hR0 : 0 < R := by linarith
  have hy : 0 < R⁻¹ := by positivity
  have hy1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  set y := R⁻¹
  set z := √(w * y) with hz
  have hwy : w * y < 1 := by rw [← div_eq_mul_inv, div_lt_one hR0]; exact hwR
  have hz0 : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hz1 : z < 1 := by rw [hz, Real.sqrt_lt' one_pos]; simpa using hwy
  have hzz : w * y = z * z := (Real.mul_self_sqrt (by positivity)).symm
  set Mm := M * (y⁻¹) ^ m with hMm
  have hMm0 : 0 < Mm := by positivity
  set τ := max q z with hτ
  have hτ0 : 0 < τ := lt_max_of_lt_left hq
  have hNW := nrm_nonneg m W
  set c := ((m + 1 : ℕ) : ℝ) * K * Mm + nrm m W * Mm with hc
  have hc1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * K * Mm := by positivity
  have hc2 : 0 ≤ nrm m W * Mm := by positivity
  have hc0 : 0 ≤ c := add_nonneg hc1 hc2
  refine ⟨c * (1 - z)⁻¹, τ, hτ0.le, max_lt hq1 hz1, fun L A hA hAW x hx => ?_⟩
  have h1 := (rep_poly (trL u L A) R x (hx.trans_lt hwR)).sub
    (((rep_poly W R).mul hrep) x (hx.trans_lt hwR))
  have hb : ∀ k, ‖PowerSeries.coeff k (trL u L A : PowerSeries ℂ) * x ^ k -
      PowerSeries.coeff k ((W : PowerSeries ℂ) * u) * x ^ k‖ ≤ (c * τ ^ L) * z ^ k := by
    intro k
    rw [← sub_mul, norm_mul, norm_pow, Polynomial.coeff_coe, trL_coeff]
    have hxk : ‖x‖ ^ k ≤ w ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
    have hyw : y ^ k * w ^ k = z ^ k * z ^ k := by rw [← mul_pow, ← mul_pow, ← hzz, mul_comm]
    have hzk : z ^ k ≤ 1 := pow_le_one₀ hz0.le hz1.le
    by_cases hk : k < L
    · rw [if_pos hk, ← map_sub, ← sub_mul, ← Polynomial.coe_sub]
      have h2 := mul_coeff_bound m (A - W) ((natDegree_sub_le _ _).trans (max_le hA hWm)) u M y
        hM hy hy1 hu k
      have h3 : nrm m (A - W) ≤ ((m + 1 : ℕ) : ℝ) * (K * q ^ L) := by
        unfold nrm
        refine (Finset.sum_le_sum fun i _ => hAW i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hqτ : q ^ L ≤ τ ^ L := pow_le_pow_left₀ hq.le (le_max_left _ _) L
      calc _ ≤ (nrm m (A - W) * Mm * y ^ k) * w ^ k :=
            mul_le_mul h2 hxk (by positivity) ((norm_nonneg _).trans h2)
        _ = nrm m (A - W) * (Mm * (z ^ k * z ^ k)) := by rw [← hyw]; ring
        _ ≤ (((m + 1 : ℕ) : ℝ) * (K * τ ^ L)) * (Mm * (1 * z ^ k)) := by
            refine mul_le_mul (h3.trans ?_) ?_ (by positivity) (by positivity)
            · gcongr
            · gcongr
        _ = ((m + 1 : ℕ) : ℝ) * K * Mm * (τ ^ L * z ^ k) := by ring
        _ ≤ c * (τ ^ L * z ^ k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    · rw [if_neg hk, zero_sub, norm_neg]
      have h2 := mul_coeff_bound m W hWm u M y hM hy hy1 hu k
      have hzL : z ^ k ≤ τ ^ L := (pow_le_pow_of_le_one hz0.le hz1.le (not_lt.mp hk)).trans
        (pow_le_pow_left₀ hz0.le (le_max_right _ _) L)
      calc _ ≤ (nrm m W * Mm * y ^ k) * w ^ k :=
            mul_le_mul h2 hxk (by positivity) ((norm_nonneg _).trans h2)
        _ = nrm m W * Mm * (z ^ k * z ^ k) := by rw [← hyw]; ring
        _ ≤ nrm m W * Mm * (τ ^ L * z ^ k) := by gcongr
        _ ≤ c * (τ ^ L * z ^ k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  refine (HasSum.norm_le_of_bounded h1
    ((hasSum_geometric_of_lt_one hz0.le hz1).mul_left _) hb).trans (le_of_eq ?_)
  ring

/-- For large `L` no root of `A_L` lies in `b ≤ |x|`. -/
lemma roots_inside (b : ℝ) (hb : 0 < b) (hb1 : b < 1) (W : ℂ[X]) (κ : ℝ) (hκ : 0 < κ)
    (hlow : ∀ x : ℂ, b ≤ ‖x‖ → κ * ‖x‖ ^ W.natDegree ≤ ‖W.eval x‖)
    (K q : ℝ) (hK : 0 ≤ K) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ A : ℂ[X], A.natDegree = W.natDegree →
      (∀ i, ‖(A - W).coeff i‖ ≤ K * q ^ L) → ∀ x : ℂ, b ≤ ‖x‖ → A.eval x ≠ 0 := by
  set m := W.natDegree with hm
  have hlim : Tendsto (fun L : ℕ => (((m + 1 : ℕ) : ℝ) * K * (b⁻¹) ^ m) * q ^ L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul
      (((m + 1 : ℕ) : ℝ) * K * (b⁻¹) ^ m)
  filter_upwards [hlim.eventually (gt_mem_nhds hκ)] with L hL A hA hAW x hx hx0
  have hx1 : 0 < ‖x‖ := hb.trans_le hx
  have hr : 1 ≤ b⁻¹ * ‖x‖ := by rw [← div_eq_inv_mul, one_le_div hb]; exact hx
  have hpow : ∀ i ≤ m, ‖x‖ ^ i ≤ (b⁻¹) ^ m * ‖x‖ ^ m := by
    intro i hi
    calc ‖x‖ ^ i ≤ (b⁻¹ * ‖x‖) ^ i := by
          refine pow_le_pow_left₀ hx1.le ?_ i
          exact le_mul_of_one_le_left hx1.le ((one_le_inv₀ hb).mpr hb1.le)
      _ ≤ (b⁻¹ * ‖x‖) ^ m := pow_le_pow_right₀ hr hi
      _ = _ := mul_pow _ _ _
  have h1 : ‖(A - W).eval x‖ ≤ ((m + 1 : ℕ) : ℝ) * ((K * q ^ L) * ((b⁻¹) ^ m * ‖x‖ ^ m)) := by
    rw [eval_eq_sum_range' (n := m + 1) (by
      have := natDegree_sub_le A W
      rw [hA, max_self] at this
      omega)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (K * q ^ L) * ((b⁻¹) ^ m * ‖x‖ ^ m)) fun i hi => ?_).trans
      (le_of_eq ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul (hAW i) (hpow i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (by positivity) (by positivity)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := hlow x hx
  rw [eval_sub, hx0, zero_sub, norm_neg] at h1
  have h3 : κ * ‖x‖ ^ m < κ * ‖x‖ ^ m := by
    calc _ ≤ _ := h2.trans h1
      _ = ((((m + 1 : ℕ) : ℝ) * K * (b⁻¹) ^ m) * q ^ L) * ‖x‖ ^ m := by ring
      _ < _ := mul_lt_mul_of_pos_right hL (by positivity)
  exact lt_irrefl _ h3
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

/-- For large `L` the polynomial `Q_L` has no zero in `|x| ≤ b`. -/
lemma no_small_zero (b : ℝ) (hb : 0 < b) (hb1 : b < 1) (W D : ℂ[X]) (κ : ℝ) (hκ : 0 < κ)
    (hlow : ∀ x : ℂ, b ≤ ‖x‖ → κ * ‖x‖ ^ W.natDegree ≤ ‖W.eval x‖)
    (U : ℂ → ℂ) (hU : AnalyticOnNhd ℂ U (Metric.closedBall 0 b)) (δ : ℝ) (hδ : 0 < δ)
    (hUδ : ∀ x : ℂ, ‖x‖ ≤ b → δ ≤ ‖U x‖)
    (L0 : ℕ) (S H Q : ℕ → ℂ[X]) (C τ CH : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ < 1)
    (hS : ∀ L ≥ L0, ∀ x : ℂ, ‖x‖ ≤ b → ‖(S L).eval x - W.eval x * U x‖ ≤ C * τ ^ L)
    (hH : ∀ L ≥ L0, ∀ x : ℂ, ‖x‖ ≤ b → ‖(H L).eval x‖ ≤ CH)
    (hid : ∀ L ≥ L0, W * D * Q L = S L - X ^ L * H L) :
    ∀ᶠ L : ℕ in atTop, ∀ x : ℂ, ‖x‖ ≤ b → (Q L).eval x ≠ 0 := by
  have hlim : Tendsto (fun L : ℕ => C * τ ^ L + CH * b ^ L) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ hτ1).const_mul C).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).const_mul CH)
  have hk : 0 < κ * b ^ W.natDegree := by positivity
  have hpos : 0 < δ / 2 * (κ * b ^ W.natDegree) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hpos), eventually_ge_atTop L0] with L hL hL0 x hx hx0
  let g : ℂ → ℂ := fun x => (D * Q L).eval x - U x
  have hg : DiffContOnCl ℂ g (Metric.ball 0 b) := by
    have h1 : AnalyticOnNhd ℂ g (Metric.closedBall 0 b) := fun z hz => by
      have h2 : AnalyticAt ℂ (fun x => (D * Q L).eval x) z :=
        (D * Q L).differentiable.analyticAt z
      exact h2.sub (hU z hz)
    exact ⟨fun z hz => (h1 z (Metric.ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      h1.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hbd : ∀ z ∈ frontier (Metric.ball (0:ℂ) b), ‖g z‖ ≤ δ / 2 := by
    intro z hz
    rw [frontier_ball _ hb.ne', mem_sphere_zero_iff_norm] at hz
    have h1 := hlow z hz.ge
    rw [hz] at h1
    have h2 : W.eval z * g z = ((S L).eval z - W.eval z * U z) - z ^ L * (H L).eval z := by
      have := congrArg (eval z) (hid L hL0)
      simp only [eval_mul, eval_sub, eval_pow, eval_X] at this
      simp only [g, eval_mul]
      linear_combination this
    have h3 : ‖W.eval z‖ * ‖g z‖ ≤ C * τ ^ L + CH * b ^ L := by
      rw [← norm_mul, h2]
      refine (norm_sub_le _ _).trans (add_le_add (hS L hL0 z hz.le) ?_)
      rw [norm_mul, norm_pow, hz, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH L hL0 z hz.le) (by positivity)
    have h4 : (κ * b ^ W.natDegree) * ‖g z‖ ≤ (κ * b ^ W.natDegree) * (δ / 2) := by
      calc _ ≤ ‖W.eval z‖ * ‖g z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ _ := h3.trans (hL.le.trans (le_of_eq (mul_comm _ _)))
    exact le_of_mul_le_mul_left h4 hk
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg hbd
    (z := x) (by rw [closure_ball _ hb.ne']; simpa using hx)
  have h6 : g x = -U x := by simp [g, hx0]
  rw [h6, norm_neg] at h5
  linarith [hUδ x hx]

end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

lemma alg (a q c z p t : ℂ) (h : z * p = 1) :
    a * (q * (c * z) * (p * t)) = a * (q * t) * c := by
  linear_combination a * q * c * t * h

/-- The change of variables back to the original series. -/
lemma unscale (c : ℕ → Bool) (r : ℝ) (hr : 0 < r) (m n : ℕ) (A Q : ℂ[X])
    (hAm : A.natDegree = m) (hQn : Q.natDegree ≤ n) (hQ0 : Q.eval 0 ≠ 0)
    (hno : ∀ x, A.eval x = 0 → Q.eval x ≠ 0)
    (hsimple : ∀ x, Q.eval x = 0 → Q.derivative.eval x ≠ 0)
    (hser : ∀ k ≤ m + n, A.coeff k = ∑ j ∈ Finset.range (k + 1),
      Q.coeff j * (coefficient c (k - j) * (-(r:ℂ)) ^ (k - j))) :
    ∃ P T : ℂ[X], T.natDegree = Q.natDegree ∧ IsPadePair c m n P T ∧
      ∀ z : ℂ, T.eval z = 0 → T.derivative.eval z ≠ 0 := by
  have hrc : -(r:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hr.ne')
  set w : ℂ := (-(r:ℂ))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hrc
  set a : ℂ := (Q.eval 0)⁻¹ with ha
  have ha0 : a ≠ 0 := inv_ne_zero hQ0
  have hc (B : ℂ[X]) (k : ℕ) :
      (Polynomial.C a * B.comp (Polynomial.C w * X)).coeff k = a * (B.coeff k * w ^ k) := by
    rw [coeff_C_mul, comp_C_mul_X_coeff]
  have he (B : ℂ[X]) (z : ℂ) :
      (Polynomial.C a * B.comp (Polynomial.C w * X)).eval z = a * B.eval (w * z) := by
    simp [eval_comp]
  have hd (B : ℂ[X]) : (Polynomial.C a * B.comp (Polynomial.C w * X)).natDegree = B.natDegree := by
    rw [natDegree_C_mul ha0, natDegree_comp, natDegree_C_mul_X _ hw0, mul_one]
  refine ⟨Polynomial.C a * A.comp (Polynomial.C w * X), Polynomial.C a * Q.comp (Polynomial.C w * X),
    hd Q, ⟨(hd A).trans hAm |>.le, (hd Q).trans_le hQn, ?_, ?_, ?_⟩, ?_⟩
  · rw [hc, pow_zero, mul_one, coeff_zero_eq_eval_zero, ha, inv_mul_cancel₀ hQ0]
  · refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr ?_
    intro z
    simp only [coe_aeval_eq_eval, he]
    by_cases h : A.eval (w * z) = 0
    · exact Or.inr (mul_ne_zero ha0 (hno _ h))
    · exact Or.inl (mul_ne_zero ha0 h)
  · intro k hk
    rw [hc, hser k hk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hc]
    have h1 : w ^ k = w ^ (k - j) * w ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
    have h2 : (-(r:ℂ)) ^ (k - j) * w ^ (k - j) = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ hrc, one_pow]
    rw [h1]
    exact alg _ _ _ _ _ _ h2
  · intro z hz
    rw [he] at hz
    have h1 := hsimple _ ((mul_eq_zero.mp hz).resolve_left ha0)
    have h2 : (Polynomial.C a * Q.comp (Polynomial.C w * X)).derivative.eval z =
        a * (w * Q.derivative.eval (w * z)) := by
      simp [derivative_comp, eval_comp]
    rw [h2]
    exact mul_ne_zero ha0 (mul_ne_zero hw0 h1)

end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

/-- A radius below 1 outside all roots of `W`. -/
lemma root_radius (W : ℂ[X]) (hW : W.Monic) (hWr : ∀ x, W.eval x = 0 → ‖x‖ < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      (∃ Cr : ℝ, ∀ k i : ℕ, ‖((X ^ k : ℂ[X]) %ₘ W).coeff i‖ ≤ Cr * b ^ k) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℂ, b ≤ ‖x‖ → κ * ‖x‖ ^ W.natDegree ≤ ‖W.eval x‖ := by
  have h1 : ∀ᶠ b in 𝓝[<] (1:ℝ), ∀ a ∈ W.roots.toFinset, ‖a‖ < b := by
    rw [Filter.eventually_all_finset]
    intro a ha
    have : ‖a‖ < 1 := hWr a (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha))
    filter_upwards [Ioo_mem_nhdsLT this] with b hb using hb.1
  obtain ⟨b, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  have hbr : ∀ a ∈ W.roots, ‖a‖ < b := fun a ha => h2 a (Multiset.mem_toFinset.mpr ha)
  have hsplit : (W.roots.map fun a => X - Polynomial.C a).prod = W :=
    ((IsAlgClosed.splits W).eq_prod_roots_of_monic hW).symm
  have hcard : W.roots.card = W.natDegree := (IsAlgClosed.splits W).natDegree_eq_card_roots.symm
  obtain ⟨Cr, -, hr⟩ := rem_bound b h3.1 W.roots hbr
  obtain ⟨κ, hκ, hlow⟩ := prod_lower b h3.1 W.roots hbr
  rw [hsplit] at hr
  rw [hsplit, hcard] at hlow
  exact ⟨b, h3.1, h3.2, ⟨Cr, hr⟩, κ, hκ, hlow⟩

lemma small_eval (H : ℂ[X]) (d : ℕ) (hd : H.degree < d) (B : ℝ) (hB : ∀ i, ‖H.coeff i‖ ≤ B)
    (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖H.eval x‖ ≤ d * B := by
  have hev : H.eval x = ∑ i ∈ Finset.range d, H.coeff i * x ^ i := by
    by_cases h0 : H = 0
    · simp [h0]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).mpr hd) x
  rw [hev]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B) fun i _ => ?_).trans
    (le_of_eq ?_))
  · rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (hB i)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma quot_degree (s : Finset ℂ) (hs1 : 1 ≤ s.card) (u : PowerSeries ℂ) (L : ℕ) (A W D Q : ℂ[X])
    (hW : W.Monic) (hD : D.Monic) (hDd : D.natDegree = s.card) (hQ : Q ≠ 0)
    (hid : W * D * Q = trL u L A - X ^ L * HL s u L A) :
    W.natDegree + Q.natDegree + 1 ≤ L := by
  have h1 : (W * D * Q).natDegree = W.natDegree + s.card + Q.natDegree := by
    rw [natDegree_mul (mul_ne_zero hW.ne_zero hD.ne_zero) hQ,
      natDegree_mul hW.ne_zero hD.ne_zero, hDd]
  have h2 : (W * D * Q).natDegree ≤ L + s.card - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h3 : s.card ≤ k - L := by omega
    rw [hid, coeff_sub, trL_coeff, if_neg (by omega), coeff_X_pow_mul', if_pos (by omega),
      coeff_eq_zero_of_degree_lt ((HL_degree s u L A).trans_le (by exact_mod_cast h3)),
      sub_zero]
  omega

/-- The rescaled series of the statement. -/
noncomputable def ser (c : ℕ → Bool) (r : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => coefficient c k * (-(r:ℂ)) ^ k

lemma ser_rep (c : ℕ → Bool) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Rep (ser c r) (fun x => fn c (-(r:ℂ) * x)) 1 := by
  intro x hx
  have h2 : ‖-(r:ℂ) * x‖ < 1 := by
    rw [norm_scale r hr0]
    exact (mul_lt_mul_of_pos_left hx hr0).trans (by rwa [mul_one])
  refine (hsc fun k => ?_).mpr (fn_summable c _ h2).hasSum
  rw [ser, PowerSeries.coeff_mk, mul_pow, mul_assoc]

/-- Taylor agreement below degree `L`. -/
lemma agreement (s : Finset ℂ) (u v φ : PowerSeries ℂ) (huv : v * u = 1) (L : ℕ) (A E Q : ℂ[X])
    (hφ : φ = (E : PowerSeries ℂ) * v) (hQ : EL s u L A = E * Q) (k : ℕ) (hk : k < L) :
    A.coeff k = ∑ j ∈ Finset.range (k + 1), Q.coeff j * PowerSeries.coeff (k - j) φ := by
  have h1 : (PowerSeries.X ^ L : PowerSeries ℂ) ∣
      (A : PowerSeries ℂ) * u - (EL s u L A : ℂ[X]) := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
    rw [map_sub, Polynomial.coeff_coe, EL_apply, coeff_sub, trL_coeff, if_pos hk,
      coeff_X_pow_mul', if_neg (not_le.mpr hk), sub_zero, sub_self]
  have h3 : (A : PowerSeries ℂ) - (Q : PowerSeries ℂ) * φ =
      v * ((A : PowerSeries ℂ) * u - (EL s u L A : ℂ[X])) := by
    rw [hQ, hφ, Polynomial.coe_mul]
    linear_combination -(A : PowerSeries ℂ) * huv
  have h4 := PowerSeries.X_pow_dvd_iff.mp (h3 ▸ h1.mul_left v) k hk
  rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at h4
  rw [h4, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (Q : PowerSeries ℂ) * PowerSeries.coeff j φ) k]
  exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_coe]
end OMA.PadeRow
end

section
namespace OMA.PadeRow
open Filter Topology Polynomial OMA.S_mo_332336

theorem main (c : ℕ → Bool) (h : (Good c).Infinite) (K : ℕ) :
    ∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧ IsPadePair c m n P Q ∧
      ∀ z : ℂ, Q.eval z = 0 → Q.derivative.eval z ≠ 0 := by
  obtain ⟨r, s, W, R, G, hr0, hr1, hsform, hs, hW, hKm, hWr, hR, hRr, hG, hG0, hF⟩ := selection c h K
  set D : ℂ[X] := ∏ a ∈ s, (X - Polynomial.C a) with hD
  have hDm : D.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hDd : D.natDegree = s.card := by
    rw [hD, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]; simp
  have hR0 : 0 < R := by linarith
  have hy : 0 < R⁻¹ := by positivity
  have hy1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  let U : ℂ → ℂ := fun x => (G x)⁻¹
  have hU : AnalyticOnNhd ℂ U (Metric.closedBall 0 R) := fun x hx =>
    (hG x hx).inv (hG0 x (by simpa using hx))
  obtain ⟨u, M, hM, hurep, hu⟩ := exists_rep R hR0 U hU
  obtain ⟨v, M', hM', hvrep, hv⟩ := exists_rep R hR0 G hG
  have huv : v * u = 1 := by
    have h1 : Rep (v * u) (fun x => (1 : ℂ[X]).eval x) R :=
      (hvrep.mul hurep).congr fun x hx => by
        simp only [eval_one, U]; exact mul_inv_cancel₀ (hG0 x hx.le)
    have := h1.unique hR0 hR0 (rep_poly 1 R)
    simpa using this
  obtain ⟨b, hb0, hb1, ⟨Cr, hr⟩, κ, hκ, hlow⟩ := root_radius W hW hWr
  set q := √b with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.mpr hb0
  have hq1 : q < 1 := by rw [hqdef, Real.sqrt_lt' one_pos]; simpa using hb1
  have hqq : q ^ 2 = b := Real.sq_sqrt hb0.le
  rw [← hqq] at hr
  obtain ⟨L0, KA, BA, hKA, hBA, hrows⟩ := rows s hs u v huv M M' R⁻¹ hM hM' hy hy1 hu hv W hW hWr
    q hq0 hq1 Cr hr
  set m := W.natDegree with hm
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ[X], ∀ L ≥ L0, (A L).Monic ∧
      (A L).natDegree = m ∧ (W * D) ∣ EL s u L (A L) ∧
      (∀ i, ‖(A L - W).coeff i‖ ≤ KA * q ^ L) ∧ nrm m (A L) ≤ BA := by
    choose! A hA using hrows
    exact ⟨A, hA⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℂ[X], ∀ L ≥ L0, EL s u L (A L) = W * D * Q L := by
    have h1 : ∀ L ≥ L0, ∃ q, EL s u L (A L) = W * D * q := fun L hL => (hA L hL).2.2.1
    choose! Q hQ using h1
    exact ⟨Q, hQ⟩
  have hid : ∀ L ≥ L0, W * D * Q L = trL u L (A L) - X ^ L * HL s u L (A L) := fun L hL => by
    rw [← hQ L hL, EL_apply]
  obtain ⟨CH, hCH, hHb⟩ := HL_bound s hs m u M R⁻¹ hM hy hy1 hu
  have hconv : ∀ w : ℝ, 0 < w → w < R → ∃ C τ : ℝ, 0 ≤ τ ∧ τ < 1 ∧
      ∀ L ≥ L0, ∀ x : ℂ, ‖x‖ ≤ w → ‖(trL u L (A L)).eval x - W.eval x * U x‖ ≤ C * τ ^ L := by
    intro w hw hwR
    obtain ⟨C, τ, h1, h2, h3⟩ := conv m u U R hR hurep M hM hu W le_rfl KA q hKA hq0 hq1 w hw hwR
    exact ⟨C, τ, h1, h2, fun L hL => h3 L (A L) (hA L hL).2.1.le (hA L hL).2.2.2.1⟩
  have hbR : b < R := by linarith
  -- no small zeros
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hG.continuousOn
  have hBpos : 0 < B :=
    (norm_pos_iff.mpr (hG0 0 (by simpa using hR0.le))).trans_le (hB 0 (by simpa using hR0.le))
  obtain ⟨Cb, τb, hτ0, hτ1, hSb⟩ := hconv b hb0 hbR
  have hsmall := no_small_zero b hb0 hb1 W D κ hκ hlow U
    (fun x hx => hU x (Metric.closedBall_subset_closedBall hbR.le hx)) B⁻¹ (by positivity)
    (fun x hx => by
      have h1 := hB x (by simpa using hx.trans hbR.le)
      have h2 := norm_pos_iff.mpr (hG0 x (hx.trans hbR.le))
      simp only [U, norm_inv]
      exact inv_anti₀ h2 h1)
    L0 (fun L => trL u L (A L)) (fun L => HL s u L (A L)) Q Cb τb
    ((s.card : ℝ) * (CH * BA)) hτ0 hτ1 hSb (fun L hL x hx => by
      refine small_eval _ _ (HL_degree s u L (A L)) _ (fun i => ?_) x (hx.trans hb1.le)
      exact (hHb L (A L) (hA L hL).2.1.le i).trans
        (mul_le_mul_of_nonneg_left (hA L hL).2.2.2.2 hCH)) hid
  have hroots := roots_inside b hb0 hb1 W κ hκ hlow KA q hKA hq0 hq1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hroots)
  -- sections 3 and 4
  obtain ⟨L, hNL, hL0, hsimple, hdeg⟩ := P2.main s hsform m W D hW rfl hDm hDd
    (fun a ha => by
      rw [hD, eval_prod]
      exact Finset.prod_eq_zero ha (by simp))
    b R hb0 hb1 hR (fun x => W.eval x * U x)
    (W.continuous.continuousOn.mul (hU.continuousOn.mono Metric.ball_subset_closedBall))
    (fun x hx hxR => mul_ne_zero (fun h0 => by
        have h1 := hlow x hx
        rw [h0, norm_zero] at h1
        have : 0 < κ * ‖x‖ ^ m := mul_pos hκ (pow_pos (hb0.trans_le hx) _)
        linarith) (inv_ne_zero (hG0 x hxR.le)))
    L0 (fun L => trL u L (A L)) (fun L => HL s u L (A L)) Q
    (fun L _ k hk => by rw [trL_coeff, if_neg (not_lt.mpr hk)])
    (BA * (M * (R⁻¹⁻¹) ^ m)) (fun L hL k => by
      rw [trL_coeff]
      split
      · refine (mul_coeff_bound m (A L) (hA L hL).2.1.le u M R⁻¹ hM hy hy1 hu k).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (hA L hL).2.2.2.2 (by positivity)
      · rw [norm_zero]; positivity)
    hconv (fun L _ => HL_degree s u L (A L)) hid (max N (m + K + 2))
  have hNL1 : N ≤ L := (le_max_left _ _).trans hNL
  have hNL2 : m + K + 2 ≤ L := (le_max_right _ _).trans hNL
  obtain ⟨hz1, hz2⟩ := hN L hNL1
  obtain ⟨hAmon, hAdeg, -, hAW, hAB⟩ := hA L hL0
  have hz2' := hz2 (A L) hAdeg hAW
  have hQ0 : (Q L).eval 0 ≠ 0 := hz1 0 (by simpa using hb0.le)
  have hQne : Q L ≠ 0 := by intro h0; rw [h0] at hQ0; simp at hQ0
  have hQdeg : (Q L).natDegree ≤ L - m - 1 := by
    have hcard1 : 1 ≤ s.card := by
      rcases hsform with h | ⟨t, _, _, h | h⟩ <;> rw [h] <;> exact Finset.card_pos.mpr (by simp)
    have h2 := quot_degree s hcard1 u L (A L) W D (Q L) hW hDm hDd hQne (hid L hL0)
    omega
  have hφ : ser c r = ((W * D : ℂ[X]) : PowerSeries ℂ) * v :=
    (ser_rep c r hr0 hr1).unique one_pos hR0
      (((rep_poly (W * D) R).mul hvrep).congr fun x _ => (hF x).symm)
  obtain ⟨P, T, hTd, hpair, hTs⟩ := unscale c r hr0 m (L - m - 1) (A L) (Q L) hAdeg hQdeg hQ0
    (fun x hx => by
      by_cases hxb : ‖x‖ ≤ b
      · exact hz1 x hxb
      · exact absurd hx (hz2' x (not_le.mp hxb).le))
    (fun x hx => by
      by_cases hxb : ‖x‖ ≤ b
      · exact absurd hx (hz1 x hxb)
      · exact hsimple x (not_le.mp hxb).le hx)
    (fun k hk => by
      rw [agreement s u v _ huv L (A L) (W * D) (Q L) hφ (hQ L hL0) k (by omega)]
      exact Finset.sum_congr rfl fun j _ => by rw [ser, PowerSeries.coeff_mk])
  exact ⟨m, L - m - 1, P, T, hKm, by omega, hpair, hTs⟩
end OMA.PadeRow
end

/-- The step, exactly as the reduction states it. -/
theorem OMA.solution : OMA.R_mo_332336_R2.H1 := fun c h K => OMA.PadeRow.main c h K
