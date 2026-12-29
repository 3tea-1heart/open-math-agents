import OMAReductions.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1
import Mathlib

/-!
The two integer estimates below are coarse versions of the enumerative
bounds in arXiv:2609.22402, equations (18) and (24). The first only needs
a lower bound on the total number of types. The second keeps the two
shifted binomial coefficients but drops the small prefactor.

Tilt the binomial expansions in opposite directions. The shifts by three
then cancel, leaving a penalty quadratic in the vertex-face imbalance.
This gives an exponential bound even at the endpoints of the support.
-/

namespace OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1_H1_R1

open OMA.S_opg_asymptotic_distribution_of_form_of_polyhedra
open Filter Finset Real
open scoped Topology

private lemma tilted (n k : ℕ) (x : ℝ) :
    (n.choose k : ℝ) * exp ((2 * k - (n : ℝ)) * x) ≤
      2 ^ n * exp (n * (x ^ 2 / 2)) := by
  by_cases hk : k ≤ n
  · calc
      _ = exp x ^ k * exp (-x) ^ (n - k) * (n.choose k : ℝ) := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, Nat.cast_sub hk, mul_comm]
        congr 2
        ring
      _ ≤ (exp x + exp (-x)) ^ n := by
        rw [add_pow]
        exact single_le_sum (f := fun m => exp x ^ m * exp (-x) ^ (n - m) * (n.choose m : ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
      _ ≤ (2 * exp (x ^ 2 / 2)) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        have h := cosh_le_exp_half_sq x
        rw [cosh_eq] at h
        linarith
      _ = _ := by rw [mul_pow, exp_nat_mul]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk), Nat.cast_zero, zero_mul]
    positivity

private lemma paired (i j : ℕ) (x : ℝ) :
    ((2 * i).choose (j + 3) : ℝ) * ((2 * j).choose (i + 3) : ℝ) ≤
      4 ^ (i + j) * exp (((i : ℝ) + j) * x ^ 2 - 4 * ((j : ℝ) - i) * x) := by
  have h := mul_le_mul (tilted (2*i) (j+3) x) (tilted (2*j) (i+3) (-x))
    (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← exp_add, mul_mul_mul_comm (2 ^ (2*i) : ℝ), ← exp_add,
    ← pow_add, ← Nat.mul_add, pow_mul] at h
  push_cast at h
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, exp_sub, ← mul_div_assoc,
    le_div_iff₀ (exp_pos _)]
  convert h using 2 <;> congr 1 <;> ring

private lemma count_bound {e v : ℕ} (i j : ℕ) (hv : v = i + 1) (he : e = i + j)
    (hc : polyhedraCount e v ≤ (2*i).choose (j+3) * (2*j).choose (i+3)) :
    (polyhedraCount e v : ℝ) ≤ 4 ^ e * exp (-(e : ℝ) * (form e v - 1/2)^2) := by
  let x := 1 / 2 - form e v
  have hx : (j : ℝ) - i = 2 * ((e : ℝ) + 2) * x := by
    dsimp [x, form]
    rw [hv, he]
    push_cast
    field_simp
    ring
  have he' : (i : ℝ) + j = e := by exact_mod_cast he.symm
  have h := paired i j x
  rw [← he, he', hx] at h
  refine le_trans (by exact_mod_cast hc :
    (polyhedraCount e v : ℝ) ≤ ((2*i).choose (j+3) : ℝ) * ((2*j).choose (i+3) : ℝ)) ?_
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  rw [show form e v - 1/2 = -x by dsimp [x]; ring]
  nlinarith [sq_nonneg x, mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (sq_nonneg x)]

private lemma local_bound {e v : ℕ} (hv : v ≤ e)
    (hc : 0 < polyhedraCount e v → ∃ i j : ℕ, v = i + 1 ∧ e = i + j ∧
      polyhedraCount e v ≤ (2 * i).choose (j + 3) * (2 * j).choose (i + 3))
    {a : ℝ} (ha : 0 < a) :
    (polyhedraCount e v : ℝ) * (form e v - 1/2)^2 ≤
      (polyhedraCount e v : ℝ) * a + 4 ^ e * exp (-a) ^ e := by
  by_cases small : (form e v - 1/2)^2 ≤ a
  · exact (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  by_cases hp : 0 < polyhedraCount e v
  · obtain ⟨i, j, hvi, he, hi⟩ := hc hp
    have hlo : 0 ≤ form e v := by unfold form; positivity
    have hhi : form e v ≤ 1 := by
      unfold form
      rw [div_le_iff₀ (by positivity), one_mul]
      exact (Nat.cast_le.mpr hv).trans (by linarith)
    have hs : (form e v - 1/2)^2 ≤ 1 := by nlinarith
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ (polyhedraCount e v : ℝ) := mul_le_of_le_one_right (by positivity) hs
      _ ≤ _ := count_bound i j hvi he hi
      _ ≤ _ := by
        rw [← exp_nat_mul, neg_mul, mul_neg]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_not_ge small) (Nat.cast_nonneg _))))
          (by positivity)
  · rw [Nat.eq_zero_of_not_pos hp, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    positivity

/-- A polynomial-loss lower bound for the number of types at fixed edge count. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ e ≥ N, 0 < totalCount e → 4 ^ e ≤ e ^ 4 * totalCount e

/-- A uniform upper bound at fixed vertex and face counts, indexed by
the vertex and face counts minus one. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ e ≥ N, ∀ v ≤ e, 0 < polyhedraCount e v →
    ∃ i j : ℕ, v = i + 1 ∧ e = i + j ∧
      polyhedraCount e v ≤ (2 * i).choose (j + 3) * (2 * j).choose (i + 3)

theorem main : H1 → H2 → OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1.H1 := by
  rintro ⟨M, hl⟩ ⟨N, hu⟩
  rw [OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1.H1, Metric.tendsto_nhds]
  intro ε hε
  let a := ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have decay := tendsto_pow_const_mul_const_pow_of_lt_one 5
    (exp_pos (-a)).le (exp_lt_one_iff.mpr (by linarith))
  have ev : ∀ᶠ e : ℕ in atTop, (e : ℝ)^5 * exp (-a)^e < a / 2 :=
    decay.eventually (gt_mem_nhds (by positivity))
  have htop : admissibleEdgeLimit ≤ atTop := inf_le_left
  filter_upwards [OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1.eventually_totalCount_pos,
    (eventually_ge_atTop M).filter_mono htop, (eventually_ge_atTop N).filter_mono htop,
    (eventually_ge_atTop 1).filter_mono htop, ev.filter_mono htop] with e hp hem hen he hedec
  have hpos : (0 : ℝ) < totalCount e := by exact_mod_cast hp
  have hlow : (4 : ℝ)^e ≤ (e : ℝ)^4 * totalCount e := by exact_mod_cast hl e hem hp
  have hlen : (e : ℝ) + 1 ≤ 2 * e := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he
    linarith
  have hsum := sum_le_sum (s := range (e+1)) fun v hv =>
    local_bound (Nat.le_of_lt_succ (mem_range.mp hv)) (hu e hen v
      (Nat.le_of_lt_succ (mem_range.mp hv))) ha
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  rw [Real.dist_eq, sub_zero, uniformAverage, abs_of_nonneg (by positivity),
    div_lt_iff₀ hpos]
  refine lt_of_le_of_lt hsum ?_
  change (totalCount e : ℝ) * a + _ < _
  calc
    _ ≤ (totalCount e : ℝ) * a + 2 * e * ((e : ℝ)^4 * totalCount e * exp (-a)^e) := by
      gcongr
    _ = (a + 2 * ((e : ℝ)^5 * exp (-a)^e)) * totalCount e := by ring
    _ < _ := mul_lt_mul_of_pos_right (by dsimp [a] at *; linarith) hpos

end OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1_H1_R1
