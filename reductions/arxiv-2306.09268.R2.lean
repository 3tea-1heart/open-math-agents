import OMAStatements.S_arxiv_2306_09268

/-!
# A reduction using the simplex dimension comparison and two moment conditions

Credit: @PythonProgrammer77

The normalization here multiplies the given integral by n! in the
one-variable simplex estimates only. All the geometric comparisons have
the normalization of the public problem. The log ratio bound for n ≥ 6
comes from a power tangent for the simplex integral and its Laplace
transform. The moment conditions come from moving the center separately
in a body and its polar.
-/

namespace OMA.R_arxiv_2306_09268_R2
open MeasureTheory Real Set

/-- Orthant estimates. In small dimensions a comparison of successive
powers suffices. For higher dimensions the input is the explicit
analytic estimate, before showing its right side is negative. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r →
    let C := fun k : ℕ => (k.factorial:ℝ) * (∫ x in (fun y : Fin k → ℝ =>
        (fun _ => 1 / ((k:ℝ)+1)) + (1 - exp (-r)) • (y - (fun _ => 1 / ((k:ℝ)+1)))) ''
      {y | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1},
      (volume {z : Fin k → ℝ | ∀ w : Fin k → ℝ, ((∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1) →
        (∑ i, z i * (w - x) i) ≤ 1}).toReal)
    (∀ k : ℕ, 0 < k → 0 < C k) ∧ C 1 = 2 * log (2 * exp r - 1) ∧
    ∀ k : ℕ, 0 < k →
      let n := (k:ℝ)+1
      let D := (k:ℝ) * log (C (k+1)) - n * log (C k)
      (k+1 < 6 → D < 0) ∧
      (6 ≤ k+1 → 2*D ≤ 2*(n-1)*log ((n+1)/n) - log n + log π + 1/(2*n)-1)

/-- The symmetric Funk volume inequality of Fradelizi and Lin. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (K : Set (Fin n → ℝ)), Convex ℝ K → IsCompact K →
    (0 : Fin n → ℝ) ∈ interior K → ∀ r : ℝ, 0 < r →
    (∀ x : Fin n → ℝ, x ∈ K ↔ -x ∈ K) →
    (2:ℝ)^n / (n.factorial:ℝ) * (log (2 * exp r - 1))^n ≤
    (∫ x in (fun y : Fin n → ℝ =>
        (0 : Fin n → ℝ) + (1 - exp (-r)) • (y - 0)) '' K,
      (volume {z : Fin n → ℝ | ∀ w ∈ K, (∑ i, z i * (w - x) i) ≤ 1}).toReal)

/-- Compactness, polarity and stationary first moments at a minimizer. -/
def H3 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (K : Set (Fin n → ℝ)), Convex ℝ K → IsCompact K →
    (0 : Fin n → ℝ) ∈ interior K → ∀ r : ℝ, 0 < r →
    let balanced := fun J : Set (Fin n → ℝ) =>
      ∀ i : Fin n,
        (∫ x in J, ∫ y in {z : Fin n → ℝ | ∀ w ∈ J, (∑ j, z j * w j) ≤ 1},
          x i / (1 - (1-exp (-r)) * (∑ j, x j * y j))^(n+2)) = 0 ∧
        (∫ x in J, ∫ y in {z : Fin n → ℝ | ∀ w ∈ J, (∑ j, z j * w j) ≤ 1},
          y i / (1 - (1-exp (-r)) * (∑ j, x j * y j))^(n+2)) = 0
    let V := fun J : Set (Fin n → ℝ) => (∫ x in (fun y : Fin n → ℝ =>
        (0 : Fin n → ℝ) + (1 - exp (-r)) • (y - 0)) '' J,
      (volume {z : Fin n → ℝ | ∀ w ∈ J, (∑ i, z i * (w - x) i) ≤ 1}).toReal)
    ∃ J : Set (Fin n → ℝ), Convex ℝ J ∧ IsCompact J ∧
      (0 : Fin n → ℝ) ∈ interior J ∧ balanced J ∧ V J ≤ V K

/-- Remaining comparison for nonsymmetric bodies in the joint moment position. -/
def H4 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (J : Set (Fin n → ℝ)), Convex ℝ J → IsCompact J →
    (0 : Fin n → ℝ) ∈ interior J → ∀ r : ℝ, 0 < r →
    let balanced := fun J : Set (Fin n → ℝ) =>
      ∀ i : Fin n,
        (∫ x in J, ∫ y in {z : Fin n → ℝ | ∀ w ∈ J, (∑ j, z j * w j) ≤ 1},
          x i / (1 - (1-exp (-r)) * (∑ j, x j * y j))^(n+2)) = 0 ∧
        (∫ x in J, ∫ y in {z : Fin n → ℝ | ∀ w ∈ J, (∑ j, z j * w j) ≤ 1},
          y i / (1 - (1-exp (-r)) * (∑ j, x j * y j))^(n+2)) = 0
    ¬ (∀ x : Fin n → ℝ, x ∈ J ↔ -x ∈ J) → balanced J →
    (∫ x in (fun y : Fin n → ℝ =>
        (fun _ => 1 / ((n:ℝ)+1)) + (1 - exp (-r)) • (y - (fun _ => 1 / ((n:ℝ)+1)))) ''
      {y | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1},
      (volume {z : Fin n → ℝ | ∀ w : Fin n → ℝ, ((∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1) →
        (∑ i, z i * (w - x) i) ≤ 1}).toReal) ≤
    (∫ x in (fun y : Fin n → ℝ =>
        (0 : Fin n → ℝ) + (1 - exp (-r)) • (y - 0)) '' J,
      (volume {z : Fin n → ℝ | ∀ w ∈ J, (∑ i, z i * (w - x) i) ≤ 1}).toReal)

section

private lemma factor_decay :
    StrictAntiOn (fun x : ℝ => 2*(x-1)*log ((x+1)/x) - log x) (Ici 6) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    have xp : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6) hx
    fun_prop (disch := positivity)
  · intro x hx
    have hx6 : 6 ≤ x := interior_subset hx
    have xp : 0 < x := by linarith
    have dx := hasDerivAt_id' x
    have dq := ((dx.add_const (1:ℝ)).div dx xp.ne').log
      (by change (x+1)/x ≠ 0; positivity)
    have hd := ((((dx.sub_const (1:ℝ)).const_mul 2).mul dq).sub (dx.log xp.ne'))
    simp only [Pi.mul_def, Pi.div_def, Pi.sub_def] at hd
    rw [hd.deriv]
    have b := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    have neg : (3-x)/(x*(x+1)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have eq : 2*1*log ((x+1)/x) + 2*(x-1)*((1*x-(x+1)*1)/x^2/((x+1)/x)) - 1/x =
        2*(log ((x+1)/x)-((x+1)/x-1)) + (3-x)/(x*(x+1)) := by
      field_simp
      ring
    linarith

private lemma factor_lt (n : ℕ) (hn : 6 ≤ n) :
    2*((n:ℝ)-1)*log (((n:ℝ)+1)/n) - log n + log π + 1/(2*n)-1 < 0 := by
  have n6 : (6:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have dec := factor_decay.antitoneOn (show (6:ℝ) ∈ Ici 6 from Set.mem_Ici.mpr le_rfl)
    (show (n:ℝ) ∈ Ici 6 from n6) n6
  have inv : 1/(2*(n:ℝ)) ≤ 1/12 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have expb := Real.sum_le_exp_of_nonneg (show 0 ≤ (11:ℝ)/12 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at expb
  have val : (((6:ℝ)+1)/6)^10/6 * π < exp (11/12) := by
    linarith [Real.pi_lt_d4]
  have l := Real.log_lt_log (by positivity) val
  rw [log_mul (by positivity) Real.pi_pos.ne', log_div (by positivity) (by norm_num),
    log_pow, log_exp] at l
  norm_num only [Nat.cast_ofNat] at l
  linarith

end

private lemma compare (C : ℕ → ℝ)
    (pos : ∀ k : ℕ, 0 < k → 0 < C k)
    (step : ∀ k : ℕ, 0 < k →
      let n := (k:ℝ)+1
      let D := (k:ℝ) * log (C (k+1)) - n * log (C k)
      (k+1 < 6 → D < 0) ∧
      (6 ≤ k+1 → 2*D ≤ 2*(n-1)*log ((n+1)/n) - log n + log π + 1/(2*n)-1))
    (n : ℕ) (hn : 0 < n) : C n ≤ C 1 ^ n := by
  have logs (m : ℕ) (hm : 0 < m) : log (C m) ≤ (m:ℝ)*log (C 1) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
      have ineq := step k hk
      dsimp only at ineq
      have lt : (k:ℝ) * log (C (k+1)) - ((k:ℝ)+1)*log (C k) < 0 := by
        rcases lt_or_ge (k+1) 6 with sm|lg
        · exact ineq.1 sm
        · have f := factor_lt (k+1) lg
          rw [Nat.cast_succ] at f
          linarith only [f, ineq.2 lg]
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ kp
      linarith only [lt, mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ k+1 by positivity)]
  have pos1 := pos 1 (by decide)
  apply Real.strictMonoOn_log.le_iff_le (show C n ∈ Ioi 0 from pos n hn)
    (show C 1 ^ n ∈ Ioi 0 from pow_pos pos1 n) |>.mp
  rw [Real.log_pow]
  exact logs n hn

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2306_09268.main := by
  intro h1 h2 h3 h4 n hn K hcv hco hz r hr
  refine ⟨?_, h2 n hn K hcv hco hz r hr⟩
  obtain ⟨J,jcv,jco,jz,mom,jle⟩ := h3 n hn K hcv hco hz r hr
  refine le_trans ?_ jle
  by_cases sym : ∀ x : Fin n → ℝ, x ∈ J ↔ -x ∈ J
  · refine le_trans ?_ (h2 n hn J jcv jco jz r hr sym)
    obtain ⟨pos,base,step⟩ := h1 r hr
    have cmp := compare _ pos step n hn
    dsimp only at base
    rw [base, mul_pow] at cmp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n), mul_comm]
    exact cmp
  · exact h4 n hn J jcv jco jz r hr sym mom

end OMA.R_arxiv_2306_09268_R2
