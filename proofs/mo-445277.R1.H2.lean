import OMAReductions.R_mo_445277_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of `mo-445277.R1.H2`

Truncation and rounding error bound `|pieceSq d j - (integerSq d j : ℝ) / scale^2| < 1 / 10`
for all `d ∈ examples` (`p ∈ {19, 109, 379, 577}`) and `j ∈ {1, 4}`:

1. **Inductive Taylor bounds for `exp (-x)` (`x ≥ 0`):** Proved cleanly for all orders via
   monotonicity from nonnegative derivatives (`monotoneOn_of_deriv_nonneg`), combined with
   `Real.pi_gt_d20` / `Real.pi_lt_d20` and 14-digit rational brackets for `√p`, certifying
   `|exp (-π / (9 √p)) - d.qNumerator / scale| ≤ 10⁻¹⁰` for all four `d ∈ examples`.
2. **Inductive power-rounding bound:** Every entry `weights[n]` (`n ≤ 900`) of `powers d j`
   satisfies `0 ≤ weights[n] ≤ scale` and `|weights[n] / scale - r^n| ≤ 6 · 10⁻¹⁰ · n`.
3. **Finite-box comparison and primary fiber tail bound:** Every nonzero term of `componentSum`
   with `normIndex ≤ 900` lies in the `25 × 25` primary grid `B`, whose total weight sum
   `∑ |c|/n` is bounded by `27`. For `n ≥ 901`, the primary fiber `{v | normIndex v = n, a%3=1, b%3=0}`
   has cardinality at most `4 ⌊√(4n/27)⌋ + 2`, giving per-norm contribution `≤ 2 r^n` and geometric
   tail `≤ 2 r^901 / (1 - r) < 3.1 · 10⁻⁴`. Combining component error `≤ 3.3 · 10⁻⁴` with
   component magnitude `≤ 28` gives quadratic error `< 1 / 10`.
-/

namespace MO445277R1H2

open Finset OMA.S_mo_445277

section ExpTaylor

private lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact hpos y (le_of_lt (by simpa [interior_Ici] using hy))
  exact le_trans h0 (hmono (le_refl (0 : ℝ)) hx hx)

private noncomputable def taylorExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (Nat.factorial k : ℝ)

private lemma taylorExp_zero (x : ℝ) : taylorExp 0 x = 1 := by
  simp [taylorExp]

private lemma taylorExp_succ (n : ℕ) (x : ℝ) :
    taylorExp (n + 1) x = taylorExp n x + (-x) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  simp only [taylorExp, Finset.sum_range_succ]

private lemma taylorExp_at_zero (n : ℕ) : taylorExp n 0 = 1 := by
  induction n with
  | zero => exact taylorExp_zero 0
  | succ n ih =>
    rw [taylorExp_succ, ih]
    simp [zero_pow (Nat.succ_ne_zero n)]

private lemma hasDerivAt_taylorExp (n : ℕ) (x : ℝ) :
    HasDerivAt (taylorExp (n + 1)) (-taylorExp n x) x := by
  induction n with
  | zero =>
    have hfun : taylorExp 1 = fun t : ℝ => 1 + (-t) / 1 := by
      funext t; rw [taylorExp_succ, taylorExp_zero]; simp
    rw [hfun, taylorExp_zero]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-t) / 1) (0 + (-1) / 1) x :=
      (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_neg x).div_const (1 : ℝ))
    simpa using hd
  | succ n ih =>
    have hfun : taylorExp (n + 2) =
        fun t : ℝ => taylorExp (n + 1) t + (-t) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
      funext t; exact taylorExp_succ (n + 1) t
    rw [hfun]
    have hterm : HasDerivAt (fun t : ℝ => (-t) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
        (-((-x) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))) x := by
      have hp : HasDerivAt (fun t : ℝ => (-t) ^ (n + 2))
          (((n + 2 : ℕ) : ℝ) * (-x) ^ (n + 1) * (-1)) x :=
        ((hasDerivAt_pow (n + 2) (-x)).comp x (hasDerivAt_neg x)).congr_deriv
          (by rw [show n + 2 - 1 = n + 1 from rfl])
      have hdiv := hp.div_const (Nat.factorial (n + 2) : ℝ)
      refine hdiv.congr_deriv ?_
      have hfac : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (n + 1)
      have hne1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hne1, hne2]
    exact (ih.add hterm).congr_deriv (by rw [taylorExp_succ]; ring)

private lemma exp_neg_taylor_bounds : ∀ k : ℕ, ∀ {x : ℝ}, 0 ≤ x →
    Real.exp (-x) ≤ taylorExp (2 * k) x ∧ taylorExp (2 * k + 1) x ≤ Real.exp (-x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    constructor
    · rw [Nat.mul_zero, taylorExp_zero]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · rw [Nat.mul_zero, zero_add, taylorExp_succ, taylorExp_zero]
      have := Real.add_one_le_exp (-x)
      norm_num
      linarith
  | succ k ih =>
    intro x hx
    have hup : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ taylorExp (2 * k + 2) t := by
      intro t ht
      have h := nonneg_of_hasDerivAt (f := fun s => taylorExp (2 * k + 2) s - Real.exp (-s))
        (f' := fun s => Real.exp (-s) - taylorExp (2 * k + 1) s)
        (by rw [taylorExp_at_zero]; norm_num)
        (fun s => by
          have h1 := hasDerivAt_taylorExp (2 * k + 1) s
          have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
            (hasDerivAt_neg s).exp
          exact (h1.sub h2).congr_deriv (by ring))
        (fun s hs => by linarith [(ih hs).2])
        ht
      linarith
    have hlo : taylorExp (2 * k + 3) x ≤ Real.exp (-x) := by
      have h := nonneg_of_hasDerivAt (f := fun s => Real.exp (-s) - taylorExp (2 * k + 3) s)
        (f' := fun s => taylorExp (2 * k + 2) s - Real.exp (-s))
        (by rw [taylorExp_at_zero]; norm_num)
        (fun s => by
          have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
            (hasDerivAt_neg s).exp
          have h2 := hasDerivAt_taylorExp (2 * k + 2) s
          exact (h1.sub h2).congr_deriv (by ring))
        (fun s hs => by linarith [hup s hs])
        hx
      linarith
    exact ⟨by simpa [Nat.mul_add] using hup x hx, by simpa [Nat.mul_add] using hlo⟩

private lemma taylorExp_6 (x : ℝ) :
    taylorExp 6 x = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
  simp only [taylorExp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num
  ring

private lemma taylorExp_7 (x : ℝ) :
    taylorExp 7 x = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
      x ^ 6 / 720 - x ^ 7 / 5040 := by
  rw [taylorExp_succ, taylorExp_6]
  have : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [this]
  ring

private lemma q_bracket_of_sqrt {p : ℕ} {qnum : ℤ} {sLo sHi : ℝ}
    (hsLo_pos : 0 < sLo) (hsLo : sLo ^ 2 ≤ (p : ℝ)) (hsHi : (p : ℝ) ≤ sHi ^ 2) (hsHi_pos : 0 < sHi)
    (hlo : (qnum : ℝ) / (scale : ℝ) - 1 / (10 ^ 10 : ℝ) ≤
      let a := (3.14159265358979323847 : ℝ) / (9 * sLo)
      1 - a + a ^ 2 / 2 - a ^ 3 / 6 + a ^ 4 / 24 - a ^ 5 / 120 + a ^ 6 / 720 - a ^ 7 / 5040)
    (hhi :
      let a := (3.14159265358979323846 : ℝ) / (9 * sHi)
      1 - a + a ^ 2 / 2 - a ^ 3 / 6 + a ^ 4 / 24 - a ^ 5 / 120 + a ^ 6 / 720 ≤
      (qnum : ℝ) / (scale : ℝ) + 1 / (10 ^ 10 : ℝ)) :
    |Real.exp (-Real.pi / (9 * Real.sqrt (p : ℝ))) - (qnum : ℝ) / (scale : ℝ)| ≤ 1 / (10 ^ 10 : ℝ) := by
  have hsqLo : sLo ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq hsLo_pos.le]
    exact Real.sqrt_le_sqrt hsLo
  have hsqHi : Real.sqrt (p : ℝ) ≤ sHi := by
    rw [← Real.sqrt_sq hsHi_pos.le]
    exact Real.sqrt_le_sqrt hsHi
  have hsqPos : 0 < Real.sqrt (p : ℝ) := lt_of_lt_of_le hsLo_pos hsqLo
  have hpiLo := Real.pi_gt_d20
  have hpiHi := Real.pi_lt_d20
  set aLo : ℝ := (3.14159265358979323846 : ℝ) / (9 * sHi)
  set aHi : ℝ := (3.14159265358979323847 : ℝ) / (9 * sLo)
  set α : ℝ := Real.pi / (9 * Real.sqrt (p : ℝ))
  have haLo_le : aLo ≤ α := by
    dsimp only [aLo, α]
    have h1 : (3.14159265358979323846 : ℝ) / (9 * sHi) ≤ (3.14159265358979323846 : ℝ) / (9 * Real.sqrt (p : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : (3.14159265358979323846 : ℝ) / (9 * Real.sqrt (p : ℝ)) ≤ Real.pi / (9 * Real.sqrt (p : ℝ)) :=
      div_le_div_of_nonneg_right hpiLo.le (by positivity)
    exact le_trans h1 h2
  have haHi_ge : α ≤ aHi := by
    dsimp only [aHi, α]
    have h1 : Real.pi / (9 * Real.sqrt (p : ℝ)) ≤ (3.14159265358979323847 : ℝ) / (9 * Real.sqrt (p : ℝ)) :=
      div_le_div_of_nonneg_right hpiHi.le (by positivity)
    have h2 : (3.14159265358979323847 : ℝ) / (9 * Real.sqrt (p : ℝ)) ≤ (3.14159265358979323847 : ℝ) / (9 * sLo) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact le_trans h1 h2
  have haLo_nonneg : 0 ≤ aLo := by dsimp only [aLo]; positivity
  have haHi_nonneg : 0 ≤ aHi := by dsimp only [aHi]; positivity
  have hexp_ge : Real.exp (-aHi) ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  have hexp_le : Real.exp (-α) ≤ Real.exp (-aLo) := Real.exp_le_exp.mpr (by linarith)
  have ht7 : taylorExp 7 aHi ≤ Real.exp (-aHi) := (exp_neg_taylor_bounds 3 haHi_nonneg).2
  have ht6 : Real.exp (-aLo) ≤ taylorExp 6 aLo := (exp_neg_taylor_bounds 3 haLo_nonneg).1
  rw [taylorExp_7] at ht7
  rw [taylorExp_6] at ht6
  have hlow := le_trans hlo (le_trans ht7 hexp_ge)
  have hupp := le_trans hexp_le (le_trans ht6 hhi)
  have hneg : -Real.pi / (9 * Real.sqrt (p : ℝ)) = -α := by dsimp only [α]; ring
  rw [hneg, abs_le]
  constructor <;> linarith

private lemma q_approx_examples (d : CaseData) (hd : d ∈ examples) :
    |Real.exp (-Real.pi / (9 * Real.sqrt (d.p : ℝ))) - (d.qNumerator : ℝ) / (scale : ℝ)| ≤
      1 / (10 ^ 10 : ℝ) ∧
    (0 : ℤ) ≤ d.qNumerator ∧ d.qNumerator ≤ 9855732755 := by
  simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨q_bracket_of_sqrt (sLo := 43588989435406 / 10 ^ 13) (sHi := 43588989435407 / 10 ^ 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [scale]; norm_num) (by simp only [scale]; norm_num),
      by norm_num, by norm_num⟩
  · refine ⟨q_bracket_of_sqrt (sLo := 104403065089105 / 10 ^ 13) (sHi := 104403065089106 / 10 ^ 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [scale]; norm_num) (by simp only [scale]; norm_num),
      by norm_num, by norm_num⟩
  · refine ⟨q_bracket_of_sqrt (sLo := 194679223339317 / 10 ^ 13) (sHi := 194679223339318 / 10 ^ 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [scale]; norm_num) (by simp only [scale]; norm_num),
      by norm_num, by norm_num⟩
  · refine ⟨q_bracket_of_sqrt (sLo := 240208242989286 / 10 ^ 13) (sHi := 240208242989287 / 10 ^ 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [scale]; norm_num) (by simp only [scale]; norm_num),
      by norm_num, by norm_num⟩

end ExpTaylor

section IntDivAndPowers

private lemma int_ediv_real_bound (x y : ℤ) (hy : 0 < y) :
    |((x / y : ℤ) : ℝ) - (x : ℝ) / (y : ℝ)| ≤ 1 := by
  have hyr : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hmod_nonneg : 0 ≤ x % y := Int.emod_nonneg x (ne_of_gt hy)
  have hmod_lt : x % y < y := Int.emod_lt_of_pos x hy
  have hdiv : y * (x / y) + x % y = x := Int.mul_ediv_add_emod x y
  have hdivr : (y : ℝ) * ((x / y : ℤ) : ℝ) + ((x % y : ℤ) : ℝ) = (x : ℝ) := by
    exact_mod_cast hdiv
  have hmr0 : (0 : ℝ) ≤ ((x % y : ℤ) : ℝ) := by exact_mod_cast hmod_nonneg
  have hmry : ((x % y : ℤ) : ℝ) < (y : ℝ) := by exact_mod_cast hmod_lt
  have hdiff : ((x / y : ℤ) : ℝ) - (x : ℝ) / (y : ℝ) = -(((x % y : ℤ) : ℝ) / (y : ℝ)) := by
    field_simp [hyr.ne']
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hmr0 hyr.le)]
  exact (div_le_one hyr).mpr hmry.le

private lemma q_pow_approx {q q0 : ℝ} {qnum : ℤ} {j : ℕ}
    (hj : j = 1 ∨ j = 4)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq0_eq : q0 = (qnum : ℝ) / (scale : ℝ))
    (hqnum0 : 0 ≤ qnum) (hqnum1 : qnum ≤ scale)
    (herr : |q - q0| ≤ 1 / (10 ^ 10 : ℝ)) :
    let qj : ℤ := qnum ^ j / scale ^ (j - 1)
    0 ≤ qj ∧ qj ≤ scale ∧ |((qj : ℤ) : ℝ) / (scale : ℝ) - q ^ j| ≤ 5 / (10 ^ 10 : ℝ) := by
  have hscr : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hq0_0 : 0 ≤ q0 := by rw [hq0_eq]; exact div_nonneg (by exact_mod_cast hqnum0) hscr.le
  have hq0_1 : q0 ≤ 1 := by
    rw [hq0_eq]
    exact (div_le_one hscr).mpr (by exact_mod_cast hqnum1)
  rcases hj with rfl | rfl
  · dsimp only
    have hqj : qnum ^ 1 / scale ^ (1 - 1) = qnum := by simp
    rw [hqj]
    refine ⟨hqnum0, hqnum1, ?_⟩
    rw [pow_one, ← hq0_eq, abs_sub_comm]
    linarith
  · dsimp only
    have hpow_pos : (0 : ℤ) < scale ^ 3 := by norm_num [scale]
    have hqj0 : 0 ≤ qnum ^ 4 / scale ^ 3 := Int.ediv_nonneg (pow_nonneg hqnum0 4) hpow_pos.le
    have hqj1 : qnum ^ 4 / scale ^ 3 ≤ scale := by
      have hle : qnum ^ 4 ≤ scale * scale ^ 3 := by
        have h1 : qnum ^ 4 ≤ scale ^ 4 := pow_le_pow_left₀ hqnum0 hqnum1 4
        have h2 : scale ^ 4 = scale * scale ^ 3 := by ring
        linarith
      exact Int.ediv_le_of_le_mul hpow_pos (by linarith)
    refine ⟨hqj0, hqj1, ?_⟩
    have hdiv_err : |((qnum ^ 4 / scale ^ 3 : ℤ) : ℝ) - (qnum : ℝ) ^ 4 / (scale : ℝ) ^ 3| ≤ 1 := by
      have h := int_ediv_real_bound (qnum ^ 4) (scale ^ 3) hpow_pos
      simpa using h
    have hstep1 : |((qnum ^ 4 / scale ^ 3 : ℤ) : ℝ) / (scale : ℝ) - q0 ^ 4| ≤ 1 / (scale : ℝ) := by
      have heq : ((qnum ^ 4 / scale ^ 3 : ℤ) : ℝ) / (scale : ℝ) - q0 ^ 4 =
          (((qnum ^ 4 / scale ^ 3 : ℤ) : ℝ) - (qnum : ℝ) ^ 4 / (scale : ℝ) ^ 3) / (scale : ℝ) := by
        rw [hq0_eq]
        field_simp [hscr.ne']
      rw [heq, abs_div, abs_of_pos hscr]
      exact div_le_div_of_nonneg_right hdiv_err hscr.le
    have hstep2 : |q0 ^ 4 - q ^ 4| ≤ 4 * |q - q0| := by
      have hfac : q0 ^ 4 - q ^ 4 = -(q - q0) * (q0 ^ 3 + q0 ^ 2 * q + q0 * q ^ 2 + q ^ 3) := by ring
      rw [hfac, abs_mul, abs_neg]
      have hsum_le : |q0 ^ 3 + q0 ^ 2 * q + q0 * q ^ 2 + q ^ 3| ≤ 4 := by
        have hnonneg : 0 ≤ q0 ^ 3 + q0 ^ 2 * q + q0 * q ^ 2 + q ^ 3 := by positivity
        rw [abs_of_nonneg hnonneg]
        have h1 : q0 ^ 3 ≤ 1 := pow_le_one₀ hq0_0 hq0_1
        have h2 : q0 ^ 2 ≤ 1 := pow_le_one₀ hq0_0 hq0_1
        have h3 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
        have h4 : q ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1
        nlinarith
      nlinarith [abs_nonneg (q - q0)]
    have htri : |((qnum ^ 4 / scale ^ 3 : ℤ) : ℝ) / (scale : ℝ) - q ^ 4| ≤
        |((qnum ^ 4 / scale ^ 3 : ℤ) : ℝ) / (scale : ℝ) - q0 ^ 4| + |q0 ^ 4 - q ^ 4| :=
      abs_sub_le _ _ _
    have hsc_eq : (1 : ℝ) / (scale : ℝ) = 1 / (10 ^ 10 : ℝ) := by norm_num [scale]
    linarith

private lemma powers_fold_inv (q_int : ℤ) (r : ℝ)
    (hq0 : 0 ≤ q_int) (hq1 : q_int ≤ scale)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (herr : |(q_int : ℝ) / (scale : ℝ) - r| ≤ 5 / (10 ^ 10 : ℝ)) :
    ∀ (steps : List ℕ) (acc : Array ℤ),
      0 < acc.size →
      (∀ i (hi : i < acc.size),
        0 ≤ acc[i] ∧ acc[i] ≤ scale ∧
        |(acc[i] : ℝ) / (scale : ℝ) - r ^ i| ≤ (i : ℝ) * (6 / (10 ^ 10 : ℝ))) →
      let out := steps.foldl (fun (v : Array ℤ) _ => v.push (v.back! * q_int / scale)) acc
      out.size = acc.size + steps.length ∧
      (∀ i (hi : i < out.size),
        0 ≤ out[i] ∧ out[i] ≤ scale ∧
        |(out[i] : ℝ) / (scale : ℝ) - r ^ i| ≤ (i : ℝ) * (6 / (10 ^ 10 : ℝ))) := by
  have hsc_pos : (0 : ℤ) < scale := by norm_num [scale]
  have hscr : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  intro steps
  induction steps with
  | nil =>
    intro acc _ hacc
    exact ⟨by simp, hacc⟩
  | cons _ rest ih =>
    intro acc hpos hacc
    let last_idx := acc.size - 1
    have hlast_lt : last_idx < acc.size := Nat.sub_lt hpos Nat.one_pos
    have hback : acc.back! = acc[last_idx] := by
      simp [Array.back!, hlast_lt, last_idx]
    obtain ⟨hw0, hw1, hwerr⟩ := hacc last_idx hlast_lt
    let next_w : ℤ := acc.back! * q_int / scale
    have hnext0 : 0 ≤ next_w := by
      dsimp only [next_w]; rw [hback]
      exact Int.ediv_nonneg (mul_nonneg hw0 hq0) hsc_pos.le
    have hnext1 : next_w ≤ scale := by
      dsimp only [next_w]; rw [hback]
      apply Int.ediv_le_of_le_mul hsc_pos
      have : acc[last_idx] * q_int ≤ scale * scale := mul_le_mul hw1 hq1 hq0 hsc_pos.le
      linarith
    have hnext_err : |(next_w : ℝ) / (scale : ℝ) - r ^ acc.size| ≤
        (acc.size : ℝ) * (6 / (10 ^ 10 : ℝ)) := by
      have hdiv := int_ediv_real_bound (acc[last_idx] * q_int) scale hsc_pos
      have hstep1 : |(next_w : ℝ) / (scale : ℝ) -
          ((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ))| ≤ 1 / (scale : ℝ) := by
        have heq : (next_w : ℝ) / (scale : ℝ) -
            ((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ)) =
            (((acc[last_idx] * q_int / scale : ℤ) : ℝ) -
              ((acc[last_idx] * q_int : ℤ) : ℝ) / (scale : ℝ)) / (scale : ℝ) := by
          dsimp only [next_w]; rw [hback]
          push_cast
          field_simp [hscr.ne']
        rw [heq, abs_div, abs_of_pos hscr]
        exact div_le_div_of_nonneg_right hdiv hscr.le
      have hwr0 : (0 : ℝ) ≤ (acc[last_idx] : ℝ) / (scale : ℝ) :=
        div_nonneg (by exact_mod_cast hw0) hscr.le
      have hwr1 : (acc[last_idx] : ℝ) / (scale : ℝ) ≤ 1 :=
        (div_le_one hscr).mpr (by exact_mod_cast hw1)
      have hpow_eq : r ^ acc.size = r ^ last_idx * r := by
        have hsz : acc.size = last_idx + 1 := (Nat.sub_add_cancel hpos).symm
        rw [hsz, pow_succ]
      have hstep2 : |((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ)) -
          r ^ last_idx * r| ≤
          |(acc[last_idx] : ℝ) / (scale : ℝ) - r ^ last_idx| + |(q_int : ℝ) / (scale : ℝ) - r| := by
        have hsplit : ((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ)) -
            r ^ last_idx * r =
            ((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ) - r) +
            ((acc[last_idx] : ℝ) / (scale : ℝ) - r ^ last_idx) * r := by ring
        rw [hsplit]
        have htri := abs_add_le
          (((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ) - r))
          (((acc[last_idx] : ℝ) / (scale : ℝ) - r ^ last_idx) * r)
        rw [abs_mul, abs_mul, abs_of_nonneg hwr0, abs_of_nonneg hr0] at htri
        nlinarith [abs_nonneg ((q_int : ℝ) / (scale : ℝ) - r),
                   abs_nonneg ((acc[last_idx] : ℝ) / (scale : ℝ) - r ^ last_idx)]
      have htri := abs_sub_le ((next_w : ℝ) / (scale : ℝ))
        (((acc[last_idx] : ℝ) / (scale : ℝ)) * ((q_int : ℝ) / (scale : ℝ))) (r ^ acc.size)
      rw [hpow_eq] at htri ⊢
      have hsc_eq : (1 : ℝ) / (scale : ℝ) = 1 / (10 ^ 10 : ℝ) := by norm_num [scale]
      have hszr : (acc.size : ℝ) = (last_idx : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hpos).symm
      linarith
    let acc' := acc.push next_w
    have hacc' : ∀ i (hi : i < acc'.size),
        0 ≤ acc'[i] ∧ acc'[i] ≤ scale ∧
        |(acc'[i] : ℝ) / (scale : ℝ) - r ^ i| ≤ (i : ℝ) * (6 / (10 ^ 10 : ℝ)) := by
      intro i hi
      have hisz : i < acc.size + 1 := by simpa [acc'] using hi
      by_cases hilt : i < acc.size
      · have hget : acc'[i] = acc[i] := Array.getElem_push_lt hilt
        rw [hget]
        exact hacc i hilt
      · have hieq : i = acc.size := by omega
        subst hieq
        have hget : acc'[acc.size] = next_w := by simp [acc']
        rw [hget]
        exact ⟨hnext0, hnext1, hnext_err⟩
    obtain ⟨hsz', hall'⟩ := ih acc' (by simp [acc']) hacc'
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons, List.length_cons]
      have hsz'' : (rest.foldl (fun (v : Array ℤ) _ => v.push (v.back! * q_int / scale)) acc').size =
          acc'.size + rest.length := hsz'
      have h1 : acc'.size = acc.size + 1 := by simp [acc']
      change (rest.foldl (fun (v : Array ℤ) _ => v.push (v.back! * q_int / scale)) acc').size =
        acc.size + (rest.length + 1)
      omega
    · simpa only [List.foldl_cons] using hall'

private lemma powers_approx (d : CaseData) (hd : d ∈ examples) (j : ℕ) (hj : j = 1 ∨ j = 4) :
    let r := Real.exp (-Real.pi * (j : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
    let weights := powers d j
    weights.size = cutoff + 1 ∧
    ∀ n : ℕ, n ≤ cutoff →
      let v := weights[n]?.getD 0
      0 ≤ v ∧ v ≤ scale ∧
      |(v : ℝ) / (scale : ℝ) - r ^ n| ≤ (n : ℝ) * (6 / (10 ^ 10 : ℝ)) := by
  obtain ⟨hqerr, hqnum0, hqnum_hi⟩ := q_approx_examples d hd
  have hqnum1 : d.qNumerator ≤ scale := by norm_num [scale]; omega
  set q := Real.exp (-Real.pi / (9 * Real.sqrt (d.p : ℝ)))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hsq : 0 ≤ Real.sqrt (d.p : ℝ) := Real.sqrt_nonneg _
    have hpi : 0 < Real.pi := Real.pi_pos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨hqj0, hqj1, hqjerr⟩ := q_pow_approx hj hq0 hq1 rfl hqnum0 hqnum1 hqerr
  set r := Real.exp (-Real.pi * (j : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
  have hr_eq : r = q ^ j := by
    dsimp only [r, q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := by rw [hr_eq]; exact pow_le_one₀ hq0 hq1
  rw [← hr_eq] at hqjerr
  have hbase : ∀ i (hi : i < (#[scale] : Array ℤ).size),
      0 ≤ (#[scale] : Array ℤ)[i] ∧ (#[scale] : Array ℤ)[i] ≤ scale ∧
      |((#[scale] : Array ℤ)[i] : ℝ) / (scale : ℝ) - r ^ i| ≤ (i : ℝ) * (6 / (10 ^ 10 : ℝ)) := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hscr : (scale : ℝ) ≠ 0 := by norm_num [scale]
    refine ⟨by norm_num [scale], le_refl _, ?_⟩
    simp [div_self hscr]
  obtain ⟨hsz, hall⟩ := powers_fold_inv (d.qNumerator ^ j / scale ^ (j - 1)) r hqj0 hqj1 hr0 hr1 hqjerr
    (List.range cutoff) #[scale] (by simp) hbase
  have hsz' : (powers d j).size = cutoff + 1 := by
    dsimp only [powers]
    rw [hsz]
    simp [Nat.add_comm]
  refine ⟨hsz', ?_⟩
  intro n hn
  have hlt : n < (powers d j).size := by omega
  have hget : (powers d j)[n]?.getD 0 = (powers d j)[n] := by
    rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
  dsimp only
  rw [hget]
  exact hall n hlt

end IntDivAndPowers

section GeometryAndTail

private lemma normIndex_identities (a b : ℤ) :
    4 * normIndex a b = 3 * a ^ 2 + (2 * b - a) ^ 2 ∧
    4 * normIndex a b = 3 * b ^ 2 + (2 * a - b) ^ 2 ∧
    4 * normIndex a b = 3 * (a - b) ^ 2 + (a + b) ^ 2 := by
  dsimp only [normIndex]
  refine ⟨by ring, by ring, by ring⟩

private lemma normIndex_nonneg (a b : ℤ) : 0 ≤ normIndex a b := by
  have h := (normIndex_identities a b).1
  nlinarith [sq_nonneg a, sq_nonneg (2 * b - a)]

private lemma charCoefficient_zero_of_not_primary (d : CaseData) (a b : ℤ)
    (h : ¬ (a % 3 = 1 ∧ b % 3 = 0)) : charCoefficient d a b = (0, 0) := by
  dsimp only [charCoefficient]
  have hcond : a % 3 ≠ 1 ∨ b % 3 ≠ 0 ∨ (a + d.root * b) % (d.p : ℤ) = 0 := by tauto
  rw [if_pos hcond]

private lemma charCoefficient_abs_le (d : CaseData) (a b : ℤ) (comp : ℤ × ℤ → ℤ)
    (hcomp : comp = Prod.fst ∨ comp = Prod.snd) :
    3 * (comp (charCoefficient d a b)) ^ 2 ≤ 4 * normIndex a b := by
  obtain ⟨h1, h2, h3⟩ := normIndex_identities a b
  have ha : 3 * a ^ 2 ≤ 4 * normIndex a b := by nlinarith [sq_nonneg (2 * b - a)]
  have hb : 3 * b ^ 2 ≤ 4 * normIndex a b := by nlinarith [sq_nonneg (2 * a - b)]
  have hab : 3 * (a - b) ^ 2 ≤ 4 * normIndex a b := by nlinarith [sq_nonneg (a + b)]
  have hba : 3 * (b - a) ^ 2 ≤ 4 * normIndex a b := by
    have : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    linarith
  have hna : 3 * (-a) ^ 2 ≤ 4 * normIndex a b := by
    have : (-a) ^ 2 = a ^ 2 := by ring
    linarith
  have hnb : 3 * (-b) ^ 2 ≤ 4 * normIndex a b := by
    have : (-b) ^ 2 = b ^ 2 := by ring
    linarith
  have h0 : 3 * (0 : ℤ) ^ 2 ≤ 4 * normIndex a b := by
    have := normIndex_nonneg a b; omega
  dsimp only [charCoefficient]
  split_ifs <;> rcases hcomp with rfl | rfl <;> dsimp only <;> assumption

private lemma charCoefficient_abs_le_max (d : CaseData) (a b : ℤ) (comp : ℤ × ℤ → ℤ)
    (hcomp : comp = Prod.fst ∨ comp = Prod.snd) :
    |comp (charCoefficient d a b)| ≤ max |a| (max |b| |a - b|) := by
  dsimp only [charCoefficient]
  split_ifs <;> rcases hcomp with rfl | rfl <;> dsimp only <;>
    (try simp only [abs_zero, abs_neg]) <;>
    first
    | exact le_trans (abs_nonneg _) (le_max_left _ _)
    | exact le_max_left _ _
    | exact le_trans (le_max_left _ _) (le_max_right _ _)
    | exact le_trans (le_max_right _ _) (le_max_right _ _)
    | (rw [abs_sub_comm]; exact le_trans (le_max_right _ _) (le_max_right _ _))

private lemma normIndex_pos_of_primary {a b : ℤ} (ha : a % 3 = 1) : 1 ≤ normIndex a b := by
  have h := (normIndex_identities a b).1
  have ha0 : a ≠ 0 := by omega
  have hsq : 1 ≤ a ^ 2 := by
    rcases lt_or_gt_of_ne ha0 with hlt | hgt <;> nlinarith
  nlinarith [sq_nonneg (2 * b - a)]

private noncomputable def primaryFiber (n : ℕ) : Finset (ℤ × ℤ) :=
  let K : ℤ := (Nat.sqrt (4 * n / 27) : ℤ)
  (Finset.Icc (-K) K).biUnion fun k =>
    let b : ℤ := 3 * k
    let s : ℤ := (Nat.sqrt (4 * n - 3 * b.natAbs ^ 2) : ℤ)
    ({((b + s) / 2, b), ((b - s) / 2, b)} : Finset (ℤ × ℤ)).filter
      (fun v => normIndex v.1 v.2 = (n : ℤ) ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)

private lemma mem_primaryFiber {n : ℕ} {v : ℤ × ℤ} :
    v ∈ primaryFiber n ↔ normIndex v.1 v.2 = (n : ℤ) ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0 := by
  constructor
  · intro hv
    simp only [primaryFiber, Finset.mem_biUnion, Finset.mem_filter] at hv
    rcases hv with ⟨_, _, _, h⟩
    exact h
  · rintro ⟨hn, ha, hb⟩
    rcases v with ⟨a, b⟩
    simp only at hn ha hb
    let k : ℤ := b / 3
    have hbk : b = 3 * k := by omega
    have h2 : 4 * normIndex a b = 3 * b ^ 2 + (2 * a - b) ^ 2 := (normIndex_identities a b).2.1
    have h27 : 27 * k ^ 2 ≤ 4 * (n : ℤ) := by
      have : 3 * b ^ 2 = 27 * k ^ 2 := by rw [hbk]; ring
      nlinarith [sq_nonneg (2 * a - b)]
    have hkabs_sq : k.natAbs ^ 2 ≤ 4 * n / 27 := by
      have hnat : 27 * k.natAbs ^ 2 ≤ 4 * n := by
        have hcast : (27 * (k.natAbs ^ 2 : ℕ) : ℤ) = 27 * k ^ 2 := by
          push_cast; rw [sq_abs]
        omega
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hkabs_le : k.natAbs ≤ Nat.sqrt (4 * n / 27) := Nat.le_sqrt.mpr (by simpa [sq] using hkabs_sq)
    have hk_mem : k ∈ Finset.Icc (-(Nat.sqrt (4 * n / 27) : ℤ)) (Nat.sqrt (4 * n / 27) : ℤ) := by
      rw [Finset.mem_Icc]
      have habs : |k| ≤ (Nat.sqrt (4 * n / 27) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hkabs_le
      exact abs_le.mp habs
    simp only [primaryFiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨k, hk_mem, ?_, hn, ha, hb⟩
    set s : ℤ := (Nat.sqrt (4 * n - 3 * (3 * k).natAbs ^ 2) : ℤ)
    have hnat_eq : (2 * a - b).natAbs ^ 2 = 4 * n - 3 * b.natAbs ^ 2 := by
      have hcast : ((2 * a - b).natAbs ^ 2 : ℤ) + (3 * b.natAbs ^ 2 : ℤ) = (4 * n : ℤ) := by
        push_cast; rw [sq_abs, sq_abs]; linarith
      have h1 : (2 * a - b).natAbs ^ 2 + 3 * b.natAbs ^ 2 = 4 * n := by exact_mod_cast hcast
      omega
    have hs_eq : (2 * a - b).natAbs = Nat.sqrt (4 * n - 3 * (3 * k).natAbs ^ 2) := by
      rw [← hbk, ← hnat_eq, Nat.sqrt_eq']
    have h2ab : 2 * a - b = s ∨ 2 * a - b = -s := by
      have h1 : ((2 * a - b).natAbs : ℤ) = s := by
        dsimp only [s]; exact_mod_cast hs_eq
      rcases Int.natAbs_eq (2 * a - b) with h | h
      · left; linarith
      · right; linarith
    rcases h2ab with hpos | hneg
    · left
      ext
      · dsimp only
        have h2a : 2 * a = 3 * k + s := by linarith
        change a = (3 * k + s) / 2
        omega
      · exact hbk
    · right
      ext
      · dsimp only
        have h2a : 2 * a = 3 * k - s := by linarith
        change a = (3 * k - s) / 2
        omega
      · exact hbk

private lemma card_primaryFiber_le (n : ℕ) :
    (primaryFiber n).card ≤ 4 * Nat.sqrt (4 * n / 27) + 2 := by
  dsimp only [primaryFiber]
  set K := Nat.sqrt (4 * n / 27)
  let F : ℤ → Finset (ℤ × ℤ) := fun k =>
    let b : ℤ := 3 * k
    let s : ℤ := (Nat.sqrt (4 * n - 3 * b.natAbs ^ 2) : ℤ)
    ({((b + s) / 2, b), ((b - s) / 2, b)} : Finset (ℤ × ℤ)).filter
      (fun v => normIndex v.1 v.2 = (n : ℤ) ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)
  have h1 : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion F).card ≤
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (F k).card := Finset.card_biUnion_le
  have h2 : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (F k).card ≤ 2 := by
    intro k _
    dsimp only [F]
    exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by simp))
  have h3 := Finset.sum_le_sum h2
  have hcard_icc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]; omega
  rw [Finset.sum_const, hcard_icc, smul_eq_mul] at h3
  have h4 := h1.trans h3
  change ((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion F).card ≤ 4 * K + 2
  omega

private lemma fiber_sum_le (d : CaseData) (j : ℕ) (comp : ℤ × ℤ → ℤ)
    (hcomp : comp = Prod.fst ∨ comp = Prod.snd) (n : ℕ) (hn : 1 ≤ n) :
    let r := Real.exp (-Real.pi * (j : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
    (∑ v ∈ primaryFiber n,
      |(comp (charCoefficient d v.1 v.2) : ℝ) / (normIndex v.1 v.2 : ℝ) *
        Real.exp (-Real.pi * (j : ℝ) * (normIndex v.1 v.2 : ℝ) / (9 * Real.sqrt (d.p : ℝ)))|) ≤
      (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * r ^ n := by
  intro r
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ v ∈ primaryFiber n,
      |(comp (charCoefficient d v.1 v.2) : ℝ) / (normIndex v.1 v.2 : ℝ) *
        Real.exp (-Real.pi * (j : ℝ) * (normIndex v.1 v.2 : ℝ) / (9 * Real.sqrt (d.p : ℝ)))| ≤
      ((Nat.sqrt (4 * n / 3) : ℝ) / (n : ℝ)) * r ^ n := by
    intro v hv
    obtain ⟨hvn, _, _⟩ := mem_primaryFiber.mp hv
    rw [hvn, Int.cast_natCast]
    have hexp : Real.exp (-Real.pi * (j : ℝ) * (n : ℝ) / (9 * Real.sqrt (d.p : ℝ))) = r ^ n := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hexp, abs_mul, abs_div, abs_of_pos (pow_pos (Real.exp_pos _) n), abs_of_pos hnr]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.exp_pos _).le n)
    apply div_le_div_of_nonneg_right _ hnr.le
    have hsq := charCoefficient_abs_le d v.1 v.2 comp hcomp
    rw [hvn] at hsq
    have hnat : (comp (charCoefficient d v.1 v.2)).natAbs ^ 2 ≤ 4 * n / 3 := by
      have h1 : 3 * (comp (charCoefficient d v.1 v.2)).natAbs ^ 2 ≤ 4 * n := by
        have hcast : (3 * ((comp (charCoefficient d v.1 v.2)).natAbs ^ 2 : ℕ) : ℤ) =
            3 * (comp (charCoefficient d v.1 v.2)) ^ 2 := by
          push_cast; rw [sq_abs]
        omega
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hle : (comp (charCoefficient d v.1 v.2)).natAbs ≤ Nat.sqrt (4 * n / 3) :=
      Nat.le_sqrt.mpr (by simpa [sq] using hnat)
    have habs : |(comp (charCoefficient d v.1 v.2) : ℝ)| =
        ((comp (charCoefficient d v.1 v.2)).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact_mod_cast hle
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((primaryFiber n).card : ℝ) ≤ (4 * Nat.sqrt (4 * n / 27) + 2 : ℕ) := by
    exact_mod_cast card_primaryFiber_le n
  have hK1 : (Nat.sqrt (4 * n / 27)) ^ 2 ≤ 4 * n / 27 := by
    simpa [sq] using Nat.sqrt_le (4 * n / 27)
  have hK2 : (Nat.sqrt (4 * n / 3)) ^ 2 ≤ 4 * n / 3 := by
    simpa [sq] using Nat.sqrt_le (4 * n / 3)
  have hK1_mul : 27 * (Nat.sqrt (4 * n / 27)) ^ 2 ≤ 4 * n :=
    (Nat.le_div_iff_mul_le (by norm_num)).mp hK1 |> fun h => by linarith
  have hK2_mul : 3 * (Nat.sqrt (4 * n / 3)) ^ 2 ≤ 4 * n :=
    (Nat.le_div_iff_mul_le (by norm_num)).mp hK2 |> fun h => by linarith
  have hprod_le : ((4 * Nat.sqrt (4 * n / 27) + 2 : ℕ) : ℝ) * (Nat.sqrt (4 * n / 3) : ℝ) ≤
      (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * (n : ℝ) := by
    split_ifs with h901
    · have hK1_ge : 11 ≤ Nat.sqrt (4 * n / 27) := by
        apply Nat.le_sqrt.mpr
        have : 121 ≤ 4 * n / 27 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
        omega
      have hnat_sq : ((4 * Nat.sqrt (4 * n / 27) + 2) * Nat.sqrt (4 * n / 3)) ^ 2 ≤ (2 * n) ^ 2 := by
        set A := Nat.sqrt (4 * n / 27)
        set B := Nat.sqrt (4 * n / 3)
        have hA10 : 10 * (4 * A + 2) ≤ 42 * A := by omega
        have h1 : (10 * (4 * A + 2)) ^ 2 * B ^ 2 ≤ (42 * A) ^ 2 * B ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA10 2)
        have h2 : 81 * ((42 * A) ^ 2 * B ^ 2) = 1764 * (27 * A ^ 2) * (3 * B ^ 2) := by ring
        have h3 : 1764 * (27 * A ^ 2) * (3 * B ^ 2) ≤ 1764 * (4 * n) * (4 * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hK1_mul) hK2_mul
        have h4 : 81 * (100 * ((4 * A + 2) * B) ^ 2) ≤ 81 * (100 * (2 * n) ^ 2) := by
          have hl : 81 * (100 * ((4 * A + 2) * B) ^ 2) = 81 * ((10 * (4 * A + 2)) ^ 2 * B ^ 2) := by ring
          have hr : 81 * (100 * (2 * n) ^ 2) = 32400 * n ^ 2 := by ring
          have h3' : 1764 * (4 * n) * (4 * n) = 28224 * n ^ 2 := by ring
          have h1' : 81 * ((10 * (4 * A + 2)) ^ 2 * B ^ 2) ≤ 81 * ((42 * A) ^ 2 * B ^ 2) :=
            Nat.mul_le_mul_left 81 h1
          omega
        omega
      have hnat : (4 * Nat.sqrt (4 * n / 27) + 2) * Nat.sqrt (4 * n / 3) ≤ 2 * n := by
        by_contra h
        push Not at h
        have hlt : (2 * n) ^ 2 < ((4 * Nat.sqrt (4 * n / 27) + 2) * Nat.sqrt (4 * n / 3)) ^ 2 :=
          Nat.pow_lt_pow_left h (by decide)
        omega
      exact_mod_cast hnat
    · have hnat_sq : ((4 * Nat.sqrt (4 * n / 27) + 2) * Nat.sqrt (4 * n / 3)) ^ 2 ≤ (6 * n) ^ 2 := by
        set A := Nat.sqrt (4 * n / 27)
        set B := Nat.sqrt (4 * n / 3)
        have h1 : (4 * A + 2) ^ 2 ≤ 32 * A ^ 2 + 8 := by
          cases A with
          | zero => norm_num
          | succ a =>
            have : (4 * (a + 1) + 2) ^ 2 = 16 * a ^ 2 + 48 * a + 36 := by ring
            have : 32 * (a + 1) ^ 2 + 8 = 32 * a ^ 2 + 64 * a + 40 := by ring
            omega
        have h2 : 27 * (4 * A + 2) ^ 2 ≤ 128 * n + 216 := by
          have : 27 * (4 * A + 2) ^ 2 ≤ 27 * (32 * A ^ 2 + 8) := Nat.mul_le_mul_left 27 h1
          omega
        have h3 : 81 * ((4 * A + 2) * B) ^ 2 ≤ (128 * n + 216) * (4 * n) := by
          have : 81 * ((4 * A + 2) * B) ^ 2 = (27 * (4 * A + 2) ^ 2) * (3 * B ^ 2) := by ring
          rw [this]
          exact Nat.mul_le_mul h2 hK2_mul
        have h4 : (128 * n + 216) * (4 * n) ≤ 81 * (6 * n) ^ 2 := by
          have hl : (128 * n + 216) * (4 * n) = 512 * n ^ 2 + 864 * n := by ring
          have hr : 81 * (6 * n) ^ 2 = 2916 * n ^ 2 := by ring
          have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
          omega
        omega
      have hnat : (4 * Nat.sqrt (4 * n / 27) + 2) * Nat.sqrt (4 * n / 3) ≤ 6 * n := by
        by_contra h
        push Not at h
        have hlt : (6 * n) ^ 2 < ((4 * Nat.sqrt (4 * n / 27) + 2) * Nat.sqrt (4 * n / 3)) ^ 2 :=
          Nat.pow_lt_pow_left h (by decide)
        omega
      exact_mod_cast hnat
  have hstep : ((primaryFiber n).card : ℝ) * (((Nat.sqrt (4 * n / 3) : ℝ) / (n : ℝ)) * r ^ n) ≤
      (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * r ^ n := by
    have hrpow_nonneg : 0 ≤ r ^ n := pow_nonneg (Real.exp_pos _).le n
    have hfrac : ((4 * Nat.sqrt (4 * n / 27) + 2 : ℕ) : ℝ) * ((Nat.sqrt (4 * n / 3) : ℝ) / (n : ℝ)) ≤
        (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hnr).mpr hprod_le
    calc ((primaryFiber n).card : ℝ) * (((Nat.sqrt (4 * n / 3) : ℝ) / (n : ℝ)) * r ^ n)
        ≤ ((4 * Nat.sqrt (4 * n / 27) + 2 : ℕ) : ℝ) * (((Nat.sqrt (4 * n / 3) : ℝ) / (n : ℝ)) * r ^ n) := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (((4 * Nat.sqrt (4 * n / 27) + 2 : ℕ) : ℝ) * ((Nat.sqrt (4 * n / 3) : ℝ) / (n : ℝ))) * r ^ n := by ring
      _ ≤ (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * r ^ n := mul_le_mul_of_nonneg_right hfrac hrpow_nonneg
  exact le_trans hsum hstep

private def gridPt (i k : ℕ) : ℤ × ℤ :=
  (1 + 3 * ((i : ℤ) - 12), 3 * ((k : ℤ) - 12))

private noncomputable def boxPts : Finset (ℤ × ℤ) :=
  ((Finset.range 25 ×ˢ Finset.range 25).image (fun ik => gridPt ik.1 ik.2)).filter
    (fun v => 1 ≤ normIndex v.1 v.2 ∧ normIndex v.1 v.2 ≤ (cutoff : ℤ))

private lemma primary_le_cutoff_mem_box {v : ℤ × ℤ}
    (ha : v.1 % 3 = 1) (hb : v.2 % 3 = 0) (hle : normIndex v.1 v.2 ≤ (cutoff : ℤ)) :
    v ∈ boxPts := by
  rcases v with ⟨a, b⟩
  simp only at ha hb hle
  have hle900 : normIndex a b ≤ 900 := by simpa [cutoff] using hle
  have h1 := normIndex_pos_of_primary (b := b) ha
  obtain ⟨ha_id, hb_id, _⟩ := normIndex_identities a b
  have ha_sq : a ^ 2 ≤ 1200 := by
    have : 3 * a ^ 2 ≤ 4 * 900 := by nlinarith [sq_nonneg (2 * b - a)]
    omega
  have hb_sq : b ^ 2 ≤ 1200 := by
    have : 3 * b ^ 2 ≤ 4 * 900 := by nlinarith [sq_nonneg (2 * a - b)]
    omega
  have ha_lo : -35 ≤ a := by by_contra h; push Not at h; nlinarith
  have ha_hi : a ≤ 37 := by by_contra h; push Not at h; nlinarith
  have hb_lo : -36 ≤ b := by by_contra h; push Not at h; nlinarith
  have hb_hi : b ≤ 36 := by by_contra h; push Not at h; nlinarith
  let i : ℕ := ((a - 1) / 3 + 12).toNat
  let k : ℕ := (b / 3 + 12).toNat
  have hi : i < 25 := by omega
  have hk : k < 25 := by omega
  have hgrid : gridPt i k = (a, b) := by
    dsimp only [gridPt, i, k]
    ext <;> omega
  simp only [boxPts, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨(i, k), ⟨hi, hk⟩, hgrid⟩, h1, hle⟩

private lemma term_eq_zero_of_not_primary (d : CaseData) (j : ℕ) (comp : ℤ × ℤ → ℤ)
    (hcomp : comp = Prod.fst ∨ comp = Prod.snd) (v : ℤ × ℤ)
    (h : ¬ (v.1 % 3 = 1 ∧ v.2 % 3 = 0)) :
    (comp (charCoefficient d v.1 v.2) : ℝ) / (normIndex v.1 v.2 : ℝ) *
      Real.exp (-Real.pi * (j : ℝ) * (normIndex v.1 v.2 : ℝ) / (9 * Real.sqrt (d.p : ℝ))) = 0 := by
  rw [charCoefficient_zero_of_not_primary d v.1 v.2 h]
  rcases hcomp with rfl | rfl <;> simp

private lemma subset_biUnion_primaryFiber (S' : Finset (ℤ × ℤ)) (m N : ℕ)
    (hm : ∀ v ∈ S', m ≤ (normIndex v.1 v.2).toNat)
    (hN : ∀ v ∈ S', (normIndex v.1 v.2).toNat ≤ N)
    (hp : ∀ v ∈ S', v.1 % 3 = 1 ∧ v.2 % 3 = 0) :
    S' ⊆ (Finset.Icc m N).biUnion primaryFiber := by
  intro v hv
  obtain ⟨ha, hb⟩ := hp v hv
  set n := (normIndex v.1 v.2).toNat
  have hn_eq : normIndex v.1 v.2 = (n : ℤ) :=
    (Int.toNat_of_nonneg (normIndex_nonneg v.1 v.2)).symm
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_Icc.mpr ⟨hm v hv, hN v hv⟩, mem_primaryFiber.mpr ⟨hn_eq, ha, hb⟩⟩

private lemma summable_and_tail (d : CaseData) (hd : d ∈ examples) (j : ℕ) (hj : j = 1 ∨ j = 4)
    (comp : ℤ × ℤ → ℤ) (hcomp : comp = Prod.fst ∨ comp = Prod.snd) :
    let f : ℤ × ℤ → ℝ := fun v =>
      (comp (charCoefficient d v.1 v.2) : ℝ) / (normIndex v.1 v.2 : ℝ) *
        Real.exp (-Real.pi * (j : ℝ) * (normIndex v.1 v.2 : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
    let r := Real.exp (-Real.pi * (j : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
    Summable f ∧ |∑' v : ℤ × ℤ, f v - ∑ v ∈ boxPts, f v| ≤ 2 * r ^ 901 / (1 - r) := by
  intro f r
  have hr0 : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    apply Real.exp_lt_one_iff.mpr
    have hp_pos : (0 : ℝ) < (d.p : ℝ) := by
      simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> norm_num
    have hj_pos : (0 : ℝ) < (j : ℝ) := by rcases hj with rfl | rfl <;> norm_num
    have hsq_pos : 0 < Real.sqrt (d.p : ℝ) := Real.sqrt_pos.mpr hp_pos
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (by positivity)
  have h1mr : 0 < 1 - r := by linarith
  have hdisj_fibers : ∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → Disjoint (primaryFiber n₁) (primaryFiber n₂) := by
    intro n₁ n₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (mem_primaryFiber.mp hv1).1
    have h2 := (mem_primaryFiber.mp hv2).1
    exact hne (by omega)
  have hgeom_le : ∀ a b : ℕ, ∑ n ∈ Finset.Icc a b, r ^ n ≤ r ^ a / (1 - r) := by
    intro a b
    by_cases hab : b < a
    · rw [Finset.Icc_eq_empty (not_le.mpr hab), Finset.sum_empty]
      positivity
    · push Not at hab
      have hmul : (1 - r) * ∑ n ∈ Finset.Icc a b, r ^ n = r ^ a - r ^ (b + 1) := by
        have h1 : (1 - r) * ∑ n ∈ Finset.Icc a b, r ^ n =
            (∑ n ∈ Finset.Icc a b, r ^ n) - (∑ n ∈ Finset.Icc a b, r ^ (n + 1)) := by
          rw [sub_mul, one_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro n _; ring
        rw [h1]
        have hshift : ∑ n ∈ Finset.Icc a b, r ^ (n + 1) = ∑ n ∈ Finset.Icc (a + 1) (b + 1), r ^ n := by
          symm
          apply Finset.sum_bij (fun n _ => n - 1)
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n1 hn1 n2 hn2 heq; simp only [Finset.mem_Icc] at hn1 hn2; omega
          · intro n hn; exact ⟨n + 1, by simp only [Finset.mem_Icc] at hn ⊢; omega, by omega⟩
          · intro n hn; simp only [Finset.mem_Icc] at hn; congr 1; omega
        rw [hshift]
        have hsplit1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
        ring
      have hpos_pow : 0 ≤ r ^ (b + 1) := pow_nonneg hr0.le _
      exact (le_div_iff₀' h1mr).mpr (by linarith)
  have hnorm_sum_le : ∀ S : Finset (ℤ × ℤ), ∑ v ∈ S, ‖f v‖ ≤ 6 / (1 - r) := by
    intro S
    let S' := S.filter (fun v => v.1 % 3 = 1 ∧ v.2 % 3 = 0)
    have hseq : ∑ v ∈ S, ‖f v‖ = ∑ v ∈ S', ‖f v‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ S)
      intro v hv hv'
      have hnot : ¬ (v.1 % 3 = 1 ∧ v.2 % 3 = 0) := by
        intro hp; exact hv' (Finset.mem_filter.mpr ⟨hv, hp⟩)
      dsimp only [f]
      rw [term_eq_zero_of_not_primary d j comp hcomp v hnot, norm_zero]
    rw [hseq]
    let N := S'.sup (fun v => (normIndex v.1 v.2).toNat)
    have hsub : S' ⊆ (Finset.Icc 1 N).biUnion primaryFiber := by
      intro v hv
      have hp := (Finset.mem_filter.mp hv).2
      have hpos := normIndex_pos_of_primary (b := v.2) hp.1
      set n := (normIndex v.1 v.2).toNat
      have hn_eq : normIndex v.1 v.2 = (n : ℤ) := by omega
      have hn1 : 1 ≤ n := by omega
      have hnN : n ≤ N := Finset.le_sup (f := fun w => (normIndex w.1 w.2).toNat) hv
      exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnN⟩, mem_primaryFiber.mpr ⟨hn_eq, hp.1, hp.2⟩⟩
    have h1 : ∑ v ∈ S', ‖f v‖ ≤ ∑ v ∈ (Finset.Icc 1 N).biUnion primaryFiber, ‖f v‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    have h2 : ∑ v ∈ (Finset.Icc 1 N).biUnion primaryFiber, ‖f v‖ =
        ∑ n ∈ Finset.Icc 1 N, ∑ v ∈ primaryFiber n, ‖f v‖ :=
      Finset.sum_biUnion (fun n1 _ n2 _ hne => hdisj_fibers n1 n2 hne)
    have h3 : ∑ n ∈ Finset.Icc 1 N, ∑ v ∈ primaryFiber n, ‖f v‖ ≤
        ∑ n ∈ Finset.Icc 1 N, 6 * r ^ n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hfib : ∑ v ∈ primaryFiber n, ‖f v‖ ≤ (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * r ^ n := by
        simpa only [Real.norm_eq_abs] using fiber_sum_le d j comp hcomp n hn1
      have hle6 : (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * r ^ n ≤ 6 * r ^ n := by
        split_ifs <;> nlinarith [pow_nonneg hr0.le n]
      exact le_trans hfib hle6
    have h4 : ∑ n ∈ Finset.Icc 1 N, 6 * r ^ n ≤ 6 / (1 - r) := by
      rw [← Finset.mul_sum]
      have hg := hgeom_le 1 N
      have hr1_le : r ^ 1 ≤ 1 := by rw [pow_one]; exact hr_lt1.le
      calc 6 * ∑ n ∈ Finset.Icc 1 N, r ^ n ≤ 6 * (r ^ 1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hg (by norm_num)
        _ ≤ 6 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr1_le h1mr.le) (by norm_num)
        _ = 6 / (1 - r) := by ring
    linarith
  have hsumm_norm : Summable (fun v => ‖f v‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hnorm_sum_le
  have hsumm : Summable f := Summable.of_norm hsumm_norm
  refine ⟨hsumm, ?_⟩
  let g : ℤ × ℤ → ℝ := fun v => if v ∈ boxPts then 0 else f v
  have hfg : ∑' v : ℤ × ℤ, f v - ∑ v ∈ boxPts, f v = ∑' v : ℤ × ℤ, g v := by
    have hsplit : f = fun v => (if v ∈ boxPts then f v else 0) + g v := by
      funext v; dsimp only [g]; split_ifs <;> ring
    have hs1 : Summable (fun v => if v ∈ boxPts then f v else 0) :=
      summable_of_ne_finset_zero (s := boxPts) (fun v hv => if_neg hv)
    have hs2 : Summable g := by
      have : g = fun v => f v - (if v ∈ boxPts then f v else 0) := by
        funext v; dsimp only [g]; split_ifs <;> ring
      rw [this]
      exact hsumm.sub hs1
    have hts1 : ∑' v, (if v ∈ boxPts then f v else 0) = ∑ v ∈ boxPts, f v := by
      rw [tsum_eq_sum (s := boxPts) (fun v hv => if_neg hv)]
      apply Finset.sum_congr rfl
      intro v hv; exact if_pos hv
    have hadd : ∑' v, f v = (∑' v, if v ∈ boxPts then f v else 0) + ∑' v, g v := by
      conv_lhs => rw [hsplit]
      exact hs1.tsum_add hs2
    linarith
  rw [hfg]
  have htail_fin : ∀ S : Finset (ℤ × ℤ), ∑ v ∈ S, ‖g v‖ ≤ 2 * r ^ 901 / (1 - r) := by
    intro S
    let S' := S.filter (fun v => v ∉ boxPts ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)
    have hseq : ∑ v ∈ S, ‖g v‖ = ∑ v ∈ S', ‖f v‖ := by
      calc ∑ v ∈ S, ‖g v‖ = ∑ v ∈ S', ‖g v‖ := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ S)
            intro v hv hv'
            dsimp only [g]
            by_cases hbox : v ∈ boxPts
            · simp [hbox]
            · have hnot : ¬ (v.1 % 3 = 1 ∧ v.2 % 3 = 0) := by
                intro hp; exact hv' (Finset.mem_filter.mpr ⟨hv, hbox, hp⟩)
              rw [if_neg hbox]
              dsimp only [f]
              rw [term_eq_zero_of_not_primary d j comp hcomp v hnot, norm_zero]
        _ = ∑ v ∈ S', ‖f v‖ := by
            apply Finset.sum_congr rfl
            intro v hv
            dsimp only [g]
            rw [if_neg (Finset.mem_filter.mp hv).2.1]
    rw [hseq]
    let N := S'.sup (fun v => (normIndex v.1 v.2).toNat)
    have hsub : S' ⊆ (Finset.Icc 901 N).biUnion primaryFiber := by
      refine subset_biUnion_primaryFiber S' 901 N ?_ ?_ ?_
      · intro v hv
        have hnotbox : v ∉ boxPts := (Finset.mem_filter.mp hv).2.1
        have ha : v.1 % 3 = 1 := (Finset.mem_filter.mp hv).2.2.1
        have hb : v.2 % 3 = 0 := (Finset.mem_filter.mp hv).2.2.2
        have hgt900 : (900 : ℤ) < normIndex v.1 v.2 := by
          by_contra hle
          push Not at hle
          exact hnotbox (primary_le_cutoff_mem_box ha hb (by simpa [cutoff] using hle))
        have hn_eq : normIndex v.1 v.2 = ((normIndex v.1 v.2).toNat : ℤ) :=
          (Int.toNat_of_nonneg (normIndex_nonneg v.1 v.2)).symm
        omega
      · intro v hv
        exact Finset.le_sup (f := fun w => (normIndex w.1 w.2).toNat) hv
      · intro v hv
        exact (Finset.mem_filter.mp hv).2.2
    have h1 : ∑ v ∈ S', ‖f v‖ ≤ ∑ v ∈ (Finset.Icc 901 N).biUnion primaryFiber, ‖f v‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    have h2 : ∑ v ∈ (Finset.Icc 901 N).biUnion primaryFiber, ‖f v‖ =
        ∑ n ∈ Finset.Icc 901 N, ∑ v ∈ primaryFiber n, ‖f v‖ :=
      Finset.sum_biUnion (fun n1 _ n2 _ hne => hdisj_fibers n1 n2 hne)
    have h3 : ∑ n ∈ Finset.Icc 901 N, ∑ v ∈ primaryFiber n, ‖f v‖ ≤
        ∑ n ∈ Finset.Icc 901 N, 2 * r ^ n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn901 : 901 ≤ n := (Finset.mem_Icc.mp hn).1
      have hfib : ∑ v ∈ primaryFiber n, ‖f v‖ ≤ (if 901 ≤ n then (2 : ℝ) else (6 : ℝ)) * r ^ n := by
        simpa only [Real.norm_eq_abs] using fiber_sum_le d j comp hcomp n (by omega)
      rw [if_pos hn901] at hfib
      exact hfib
    have h4 : ∑ n ∈ Finset.Icc 901 N, 2 * r ^ n ≤ 2 * r ^ 901 / (1 - r) := by
      rw [← Finset.mul_sum]
      calc 2 * ∑ n ∈ Finset.Icc 901 N, r ^ n ≤ 2 * (r ^ 901 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (hgeom_le 901 N) (by norm_num)
        _ = 2 * r ^ 901 / (1 - r) := by ring
    linarith
  have hsumm_gnorm : Summable (fun v => ‖g v‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) htail_fin
  have hle_norm : |∑' v, g v| ≤ ∑' v, ‖g v‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_gnorm
  have htsum_le : ∑' v, ‖g v‖ ≤ 2 * r ^ 901 / (1 - r) :=
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) htail_fin
  linarith

end GeometryAndTail

section BoxComparison

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

private lemma foldl_add_pair {α : Type*} (l : List α) (f1 f2 : α → ℤ) (s0 : ℤ × ℤ) :
    l.foldl (fun s x => (s.1 + f1 x, s.2 + f2 x)) s0 =
      (s0.1 + (l.map f1).sum, s0.2 + (l.map f2).sum) := by
  induction l generalizing s0 with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ext <;> simp <;> ring

private lemma rounded_eq_sum (d : CaseData) (j : ℕ) :
    let weights := powers d j
    let term1 (ik : ℕ × ℕ) : ℤ :=
      let a : ℤ := 1 + 3 * ((ik.1 : ℤ) - 12)
      let b : ℤ := 3 * ((ik.2 : ℤ) - 12)
      let n := normIndex a b
      if 1 ≤ n ∧ n ≤ (cutoff : ℤ) then
        (charCoefficient d a b).1 * (weights[n.toNat]?.getD 0) / n
      else 0
    let term2 (ik : ℕ × ℕ) : ℤ :=
      let a : ℤ := 1 + 3 * ((ik.1 : ℤ) - 12)
      let b : ℤ := 3 * ((ik.2 : ℤ) - 12)
      let n := normIndex a b
      if 1 ≤ n ∧ n ≤ (cutoff : ℤ) then
        (charCoefficient d a b).2 * (weights[n.toNat]?.getD 0) / n
      else 0
    (rounded d j).1 = ∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, term1 ik ∧
    (rounded d j).2 = ∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, term2 ik := by
  intro weights term1 term2
  have hinner : ∀ (i : ℕ) (s : ℤ × ℤ),
      (List.range 25).foldl (fun (s : ℤ × ℤ) (k : ℕ) =>
        let a : ℤ := 1 + 3 * ((i : ℤ) - 12)
        let b : ℤ := 3 * ((k : ℤ) - 12)
        let n := normIndex a b
        if 1 ≤ n ∧ n ≤ (cutoff : ℤ) then
          let c := charCoefficient d a b
          let v := weights[n.toNat]?.getD 0
          (s.1 + c.1 * v / n, s.2 + c.2 * v / n)
        else s) s =
      (s.1 + ((List.range 25).map (fun k => term1 (i, k))).sum,
       s.2 + ((List.range 25).map (fun k => term2 (i, k))).sum) := by
    intro i s
    have hfun : (fun (s : ℤ × ℤ) (k : ℕ) =>
        let a : ℤ := 1 + 3 * ((i : ℤ) - 12)
        let b : ℤ := 3 * ((k : ℤ) - 12)
        let n := normIndex a b
        if 1 ≤ n ∧ n ≤ (cutoff : ℤ) then
          let c := charCoefficient d a b
          let v := weights[n.toNat]?.getD 0
          (s.1 + c.1 * v / n, s.2 + c.2 * v / n)
        else s) =
      (fun (s : ℤ × ℤ) (k : ℕ) => (s.1 + term1 (i, k), s.2 + term2 (i, k))) := by
      funext s k
      dsimp only [term1, term2]
      split_ifs <;> simp
    rw [hfun]
    exact foldl_add_pair (List.range 25) (fun k => term1 (i, k)) (fun k => term2 (i, k)) s
  have houter : rounded d j =
      (0 + ((List.range 25).map (fun i => ((List.range 25).map (fun k => term1 (i, k))).sum)).sum,
       0 + ((List.range 25).map (fun i => ((List.range 25).map (fun k => term2 (i, k))).sum)).sum) := by
    have hdo : (do let a ← List.range 25; pure (a : ℤ)) = (List.range 25).map (Nat.cast : ℕ → ℤ) := by
      decide
    dsimp only [rounded]
    rw [hdo, List.foldl_map]
    have hfun : (fun (s : ℤ × ℤ) (i : ℕ) =>
        List.foldl (fun (s : ℤ × ℤ) (k : ℤ) =>
          let a : ℤ := 1 + 3 * ((i : ℤ) - 12)
          let b : ℤ := 3 * (k - 12)
          let n := normIndex a b
          if 1 ≤ n ∧ n ≤ (cutoff : ℤ) then
            let c := charCoefficient d a b
            let v := (powers d j)[n.toNat]?.getD 0
            (s.1 + c.1 * v / n, s.2 + c.2 * v / n)
          else s) s ((List.range 25).map (Nat.cast : ℕ → ℤ))) =
      (fun (s : ℤ × ℤ) (i : ℕ) => (s.1 + ((List.range 25).map (fun k => term1 (i, k))).sum,
                   s.2 + ((List.range 25).map (fun k => term2 (i, k))).sum)) := by
      funext s i
      rw [List.foldl_map]
      exact hinner i s
    rw [hfun]
    exact foldl_add_pair (List.range 25)
      (fun i => ((List.range 25).map (fun k => term1 (i, k))).sum)
      (fun i => ((List.range 25).map (fun k => term2 (i, k))).sum) (0, 0)
  have hlist_sum : ∀ f : ℕ × ℕ → ℤ,
      ((List.range 25).map (fun i => ((List.range 25).map (fun k => f (i, k))).sum)).sum =
      ∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, f ik := by
    intro f
    rw [Finset.sum_product, list_range_map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact list_range_map_sum 25 (fun k => f (i, k))
  rw [houter]
  constructor
  · simp only [zero_add]; exact hlist_sum term1
  · simp only [zero_add]; exact hlist_sum term2

private lemma gridPt_inj : Function.Injective (fun ik : ℕ × ℕ => gridPt ik.1 ik.2) := by
  rintro ⟨i1, k1⟩ ⟨i2, k2⟩ h
  simp only [gridPt, Prod.mk.injEq] at h
  ext <;> omega

private def maxRatioMill (ik : ℕ × ℕ) : ℕ :=
  let a : ℤ := 1 + 3 * ((ik.1 : ℤ) - 12)
  let b : ℤ := 3 * ((ik.2 : ℤ) - 12)
  let n := normIndex a b
  if 1 ≤ n ∧ n ≤ 900 then
    let M : ℕ := max a.natAbs (max b.natAbs (a - b).natAbs)
    (M * 1000 + n.toNat - 1) / n.toNat
  else 0

private def rowRatioMill (i : ℕ) : ℕ :=
  ((List.range 25).map (fun k => maxRatioMill (i, k))).sum

private lemma box_weight_list_le :
    ((List.range 25).map rowRatioMill).sum ≤ 27000 := by
  decide

private lemma box_weight_sum_le :
    (∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, maxRatioMill ik) ≤ 27000 := by
  have heq : ∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, maxRatioMill ik =
      ((List.range 25).map rowRatioMill).sum := by
    rw [Finset.sum_product, list_range_map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (list_range_map_sum 25 (fun k => maxRatioMill (i, k))).symm
  rw [heq]
  exact box_weight_list_le

private lemma box_abs_ratio_sum_le (d : CaseData) (comp : ℤ × ℤ → ℤ)
    (hcomp : comp = Prod.fst ∨ comp = Prod.snd) :
    (∑ ik ∈ (Finset.range 25 ×ˢ Finset.range 25).filter
        (fun ik => 1 ≤ normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ∧
                   normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ≤ (cutoff : ℤ)),
      |(comp (charCoefficient d (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2) : ℝ)| /
        (normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 : ℝ)) ≤ 27 := by
  have hterm : ∀ ik ∈ (Finset.range 25 ×ˢ Finset.range 25).filter
      (fun ik => 1 ≤ normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ∧
                 normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ≤ (cutoff : ℤ)),
      |(comp (charCoefficient d (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2) : ℝ)| /
        (normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 : ℝ) ≤
      (maxRatioMill ik : ℝ) / 1000 := by
    intro ik hik
    obtain ⟨h1, h900⟩ := (Finset.mem_filter.mp hik).2
    set a := (gridPt ik.1 ik.2).1
    set b := (gridPt ik.1 ik.2).2
    set n := normIndex a b
    have hnpos : 0 < n.toNat := by omega
    have hnr : (n : ℝ) = (n.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hnr_pos : (0 : ℝ) < (n.toNat : ℝ) := by exact_mod_cast hnpos
    have hc_le := charCoefficient_abs_le_max d a b comp hcomp
    set M : ℕ := max a.natAbs (max b.natAbs (a - b).natAbs)
    have hc_le_M : |(comp (charCoefficient d a b) : ℝ)| ≤ (M : ℝ) := by
      have h1' : max |a| (max |b| |a - b|) = (M : ℤ) := by
        dsimp only [M]
        simp only [Int.abs_eq_natAbs, Nat.cast_max]
      have h2' : |comp (charCoefficient d a b)| ≤ (M : ℤ) := by rw [← h1']; exact hc_le
      have h3' : |(comp (charCoefficient d a b) : ℝ)| = ((|comp (charCoefficient d a b)| : ℤ) : ℝ) := by
        simp [Int.cast_abs]
      rw [h3']
      exact_mod_cast h2'
    have hmill : maxRatioMill ik = (M * 1000 + n.toNat - 1) / n.toNat := by
      dsimp only [maxRatioMill]
      have ha_eq : 1 + 3 * ((ik.1 : ℤ) - 12) = a := rfl
      have hb_eq : 3 * ((ik.2 : ℤ) - 12) = b := rfl
      rw [ha_eq, hb_eq]
      rw [if_pos ⟨h1, by simpa [cutoff] using h900⟩]
    rw [hmill, hnr]
    have hceil : M * 1000 ≤ ((M * 1000 + n.toNat - 1) / n.toNat) * n.toNat := by
      have hdiv := Nat.div_add_mod (M * 1000 + n.toNat - 1) n.toNat
      have hmod := Nat.mod_lt (M * 1000 + n.toNat - 1) hnpos
      rw [Nat.mul_comm] at hdiv
      omega
    have hceilr : (M : ℝ) * 1000 ≤ (((M * 1000 + n.toNat - 1) / n.toNat : ℕ) : ℝ) * (n.toNat : ℝ) := by
      exact_mod_cast hceil
    rw [div_le_div_iff₀ hnr_pos (by norm_num : (0 : ℝ) < 1000)]
    nlinarith
  have hsum1 := Finset.sum_le_sum hterm
  have hsum2 : ∑ ik ∈ (Finset.range 25 ×ˢ Finset.range 25).filter
      (fun ik => 1 ≤ normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ∧
                 normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ≤ (cutoff : ℤ)),
      (maxRatioMill ik : ℝ) / 1000 ≤
      ∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, (maxRatioMill ik : ℝ) / 1000 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hsum3 : ∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, (maxRatioMill ik : ℝ) / 1000 ≤ 27 := by
    rw [← Finset.sum_div]
    have hnat : ((∑ ik ∈ Finset.range 25 ×ˢ Finset.range 25, maxRatioMill ik : ℕ) : ℝ) ≤ 27000 := by
      exact_mod_cast box_weight_sum_le
    rw [Nat.cast_sum] at hnat
    linarith
  linarith

private lemma component_error_and_bound (d : CaseData) (hd : d ∈ examples) (j : ℕ) (hj : j = 1 ∨ j = 4)
    (comp : ℤ × ℤ → ℤ) (hcomp : comp = Prod.fst ∨ comp = Prod.snd) :
    let r := Real.exp (-Real.pi * (j : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
    |componentSum d j comp - (comp (rounded d j) : ℝ) / (scale : ℝ)| ≤
      2 * (10 ^ 5 : ℝ)⁻¹ + 2 * r ^ 901 / (1 - r) ∧
    |(comp (rounded d j) : ℝ) / (scale : ℝ)| ≤ 28 := by
  intro r
  obtain ⟨_, htail⟩ := summable_and_tail d hd j hj comp hcomp
  obtain ⟨_, hpow⟩ := powers_approx d hd j hj
  obtain ⟨hr1, hr2⟩ := rounded_eq_sum d j
  set G := (Finset.range 25 ×ˢ Finset.range 25).filter
    (fun ik => 1 ≤ normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ∧
               normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 ≤ (cutoff : ℤ))
  have hscr : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hbox_eq : boxPts = G.image (fun ik => gridPt ik.1 ik.2) := by
    ext v
    simp only [boxPts, G, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨ik, hik, rfl⟩, h1, h2⟩
      exact ⟨ik, ⟨hik, h1, h2⟩, rfl⟩
    · rintro ⟨ik, ⟨hik, h1, h2⟩, rfl⟩
      exact ⟨⟨ik, hik, rfl⟩, h1, h2⟩
  let f : ℤ × ℤ → ℝ := fun v =>
    (comp (charCoefficient d v.1 v.2) : ℝ) / (normIndex v.1 v.2 : ℝ) *
      Real.exp (-Real.pi * (j : ℝ) * (normIndex v.1 v.2 : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
  have hsum_box : ∑ v ∈ boxPts, f v = ∑ ik ∈ G, f (gridPt ik.1 ik.2) := by
    rw [hbox_eq, Finset.sum_image (fun a _ b _ h => gridPt_inj h)]
  let rTerm (ik : ℕ × ℕ) : ℤ :=
    let a := (gridPt ik.1 ik.2).1
    let b := (gridPt ik.1 ik.2).2
    let n := normIndex a b
    comp (charCoefficient d a b) * ((powers d j)[n.toNat]?.getD 0) / n
  have hround_eq : (comp (rounded d j) : ℝ) / (scale : ℝ) =
      ∑ ik ∈ G, (rTerm ik : ℝ) / (scale : ℝ) := by
    have hcomp_sum : comp (rounded d j) = ∑ ik ∈ G, rTerm ik := by
      rcases hcomp with rfl | rfl
      · rw [hr1, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ik _
        dsimp only [rTerm, gridPt]; rfl
      · rw [hr2, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ik _
        dsimp only [rTerm, gridPt]; rfl
    rw [hcomp_sum, Int.cast_sum, Finset.sum_div]
  have hdiff_term : ∀ ik ∈ G,
      |f (gridPt ik.1 ik.2) - (rTerm ik : ℝ) / (scale : ℝ)| ≤
        |(comp (charCoefficient d (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2) : ℝ)| /
          (normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 : ℝ) *
          ((cutoff : ℝ) * (6 / (10 ^ 10 : ℝ))) + 1 / (scale : ℝ) := by
    intro ik hik
    obtain ⟨h1, h900⟩ := (Finset.mem_filter.mp hik).2
    set a := (gridPt ik.1 ik.2).1
    set b := (gridPt ik.1 ik.2).2
    set n := normIndex a b
    set c := comp (charCoefficient d a b)
    set v := (powers d j)[n.toNat]?.getD 0
    have hn_pos : (0 : ℤ) < n := by omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hn_le : n.toNat ≤ cutoff := Int.toNat_le.mpr h900
    obtain ⟨_, _, hverr⟩ := hpow n.toNat hn_le
    have hexp : Real.exp (-Real.pi * (j : ℝ) * (n : ℝ) / (9 * Real.sqrt (d.p : ℝ))) = r ^ n.toNat := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      apply congrArg Real.exp
      have hn_eq : (n : ℝ) = (n.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
      rw [hn_eq]; ring
    have hdiv := int_ediv_real_bound (c * v) n hn_pos
    have hstep1 : |(rTerm ik : ℝ) / (scale : ℝ) - ((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ))| ≤
        1 / (scale : ℝ) := by
      have hrTerm : rTerm ik = c * v / n := rfl
      have heq : (rTerm ik : ℝ) / (scale : ℝ) - ((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ)) =
          (((c * v / n : ℤ) : ℝ) - ((c * v : ℤ) : ℝ) / (n : ℝ)) / (scale : ℝ) := by
        rw [hrTerm]; push_cast; field_simp [hscr.ne', hnr_pos.ne']
      rw [heq, abs_div, abs_of_pos hscr]
      exact div_le_div_of_nonneg_right hdiv hscr.le
    have hstep2 : |f (gridPt ik.1 ik.2) - ((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ))| ≤
        |(c : ℝ)| / (n : ℝ) * ((cutoff : ℝ) * (6 / (10 ^ 10 : ℝ))) := by
      have heq : f (gridPt ik.1 ik.2) - ((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ)) =
          ((c : ℝ) / (n : ℝ)) * (r ^ n.toNat - (v : ℝ) / (scale : ℝ)) := by
        dsimp only [f]
        change (c : ℝ) / (n : ℝ) * Real.exp (-Real.pi * (j : ℝ) * (n : ℝ) / (9 * Real.sqrt (d.p : ℝ))) - _ = _
        rw [hexp]; ring
      rw [heq, abs_mul, abs_div, abs_of_pos hnr_pos, abs_sub_comm]
      have hle_cut : (n.toNat : ℝ) ≤ (cutoff : ℝ) := by exact_mod_cast hn_le
      have hmul_le : |(v : ℝ) / (scale : ℝ) - r ^ n.toNat| ≤ (cutoff : ℝ) * (6 / (10 ^ 10 : ℝ)) :=
        le_trans hverr (mul_le_mul_of_nonneg_right hle_cut (by norm_num))
      exact mul_le_mul_of_nonneg_left hmul_le (div_nonneg (abs_nonneg _) hnr_pos.le)
    have htri := abs_sub_le (f (gridPt ik.1 ik.2)) (((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ)))
      ((rTerm ik : ℝ) / (scale : ℝ))
    rw [abs_sub_comm (((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ))) ((rTerm ik : ℝ) / (scale : ℝ))] at htri
    linarith
  have hGcard : (G.card : ℝ) ≤ 625 := by
    have h1 : G.card ≤ (Finset.range 25 ×ˢ Finset.range 25).card := Finset.card_filter_le _ _
    have h2 : (Finset.range 25 ×ˢ Finset.range 25).card = 625 := by
      rw [Finset.card_product, Finset.card_range]
    exact_mod_cast (h1.trans h2.le)
  have hbox_err : |∑ v ∈ boxPts, f v - (comp (rounded d j) : ℝ) / (scale : ℝ)| ≤ 2 * (10 ^ 5 : ℝ)⁻¹ := by
    rw [hsum_box, hround_eq, ← Finset.sum_sub_distrib]
    have h1 := Finset.abs_sum_le_sum_abs (fun ik => f (gridPt ik.1 ik.2) - (rTerm ik : ℝ) / (scale : ℝ)) G
    have h2 := Finset.sum_le_sum hdiff_term
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h2
    have hratio : ∑ ik ∈ G,
        |(comp (charCoefficient d (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2) : ℝ)| /
          (normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 : ℝ) ≤ 27 :=
      box_abs_ratio_sum_le d comp hcomp
    have hcut : (cutoff : ℝ) = 900 := by norm_num [cutoff]
    have hsc : (scale : ℝ) = 10 ^ 10 := by norm_num [scale]
    rw [hcut, hsc] at h2
    rw [hsc] at h1 ⊢
    linarith
  have hcomp_err : |componentSum d j comp - (comp (rounded d j) : ℝ) / (scale : ℝ)| ≤
      2 * (10 ^ 5 : ℝ)⁻¹ + 2 * r ^ 901 / (1 - r) := by
    have htri := abs_sub_le (componentSum d j comp) (∑ v ∈ boxPts, f v) ((comp (rounded d j) : ℝ) / (scale : ℝ))
    have hcs : componentSum d j comp = ∑' v : ℤ × ℤ, f v := rfl
    rw [hcs] at htri ⊢
    linarith
  have hround_bnd : |(comp (rounded d j) : ℝ) / (scale : ℝ)| ≤ 28 := by
    rw [hround_eq]
    have h1 := Finset.abs_sum_le_sum_abs (fun ik => (rTerm ik : ℝ) / (scale : ℝ)) G
    have hterm_bnd : ∀ ik ∈ G, |(rTerm ik : ℝ) / (scale : ℝ)| ≤
        |(comp (charCoefficient d (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2) : ℝ)| /
          (normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 : ℝ) + 1 / (scale : ℝ) := by
      intro ik hik
      obtain ⟨h1', h900'⟩ := (Finset.mem_filter.mp hik).2
      set a := (gridPt ik.1 ik.2).1
      set b := (gridPt ik.1 ik.2).2
      set n := normIndex a b
      set c := comp (charCoefficient d a b)
      set v := (powers d j)[n.toNat]?.getD 0
      have hn_pos : (0 : ℤ) < n := by omega
      have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      obtain ⟨hv0, hv1, _⟩ := hpow n.toNat (Int.toNat_le.mpr h900')
      have hdiv := int_ediv_real_bound (c * v) n hn_pos
      have hstep1 : |(rTerm ik : ℝ) / (scale : ℝ) - ((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ))| ≤
          1 / (scale : ℝ) := by
        have hrTerm : rTerm ik = c * v / n := rfl
        have heq : (rTerm ik : ℝ) / (scale : ℝ) - ((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ)) =
            (((c * v / n : ℤ) : ℝ) - ((c * v : ℤ) : ℝ) / (n : ℝ)) / (scale : ℝ) := by
          rw [hrTerm]; push_cast; field_simp [hscr.ne', hnr_pos.ne']
        rw [heq, abs_div, abs_of_pos hscr]
        exact div_le_div_of_nonneg_right hdiv hscr.le
      have hv_le1 : |(v : ℝ) / (scale : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hv0) hscr.le)]
        exact (div_le_one hscr).mpr (by exact_mod_cast hv1)
      have hprod : |((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ))| ≤ |(c : ℝ)| / (n : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos hnr_pos]
        calc |(c : ℝ)| / (n : ℝ) * |(v : ℝ) / (scale : ℝ)|
            ≤ |(c : ℝ)| / (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hv_le1 (div_nonneg (abs_nonneg _) hnr_pos.le)
          _ = |(c : ℝ)| / (n : ℝ) := mul_one _
      have htri := abs_sub_abs_le_abs_sub ((rTerm ik : ℝ) / (scale : ℝ)) (((c : ℝ) / (n : ℝ)) * ((v : ℝ) / (scale : ℝ)))
      linarith
    have h2 := Finset.sum_le_sum hterm_bnd
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    have hratio : ∑ ik ∈ G,
        |(comp (charCoefficient d (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2) : ℝ)| /
          (normIndex (gridPt ik.1 ik.2).1 (gridPt ik.1 ik.2).2 : ℝ) ≤ 27 :=
      box_abs_ratio_sum_le d comp hcomp
    have hsc : (scale : ℝ) = 10 ^ 10 := by norm_num [scale]
    rw [hsc] at h1 h2 ⊢
    linarith
  exact ⟨hcomp_err, hround_bnd⟩

end BoxComparison

private lemma tail_bound_numeric (d : CaseData) (hd : d ∈ examples) (j : ℕ) (hj : j = 1 ∨ j = 4) :
    let r := Real.exp (-Real.pi * (j : ℝ) / (9 * Real.sqrt (d.p : ℝ)))
    2 * r ^ 901 / (1 - r) ≤ 31 / (10 ^ 5 : ℝ) := by
  intro r
  obtain ⟨hqerr, _, hqnum_hi⟩ := q_approx_examples d hd
  set q := Real.exp (-Real.pi / (9 * Real.sqrt (d.p : ℝ)))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq_le : q ≤ 9856 / 10000 := by
    have h1 : (d.qNumerator : ℝ) / (scale : ℝ) ≤ 9855732755 / (10 ^ 10 : ℝ) := by
      have hsc : (scale : ℝ) = 10 ^ 10 := by norm_num [scale]
      rw [hsc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hqnum_hi) (by positivity)
    have h2 := (abs_le.mp hqerr).2
    linarith
  have hr_eq : r = q ^ j := by
    dsimp only [r, q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hr_le : r ≤ 9856 / 10000 := by
    rw [hr_eq]
    rcases hj with rfl | rfl
    · simpa using hq_le
    · have h1 : q ^ 4 ≤ q ^ 1 := pow_le_pow_of_le_one hq0 (by linarith) (by decide)
      rw [pow_one] at h1
      exact le_trans h1 hq_le
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hpow25 : ((9856 / 10000 : ℝ)) ^ 25 ≤ 6959 / 10000 := by norm_num
  have hpow150 : ((9856 / 10000 : ℝ)) ^ 150 ≤ 1138 / 10000 := by
    have h1 : ((9856 / 10000 : ℝ)) ^ 150 = (((9856 / 10000 : ℝ)) ^ 25) ^ 6 := by
      rw [← pow_mul]
    rw [h1]
    exact le_trans (pow_le_pow_left₀ (by positivity) hpow25 6) (by norm_num)
  have hpow900 : ((9856 / 10000 : ℝ)) ^ 900 ≤ 218 / (10 ^ 8 : ℝ) := by
    have h1 : ((9856 / 10000 : ℝ)) ^ 900 = (((9856 / 10000 : ℝ)) ^ 150) ^ 6 := by
      rw [← pow_mul]
    rw [h1]
    exact le_trans (pow_le_pow_left₀ (by positivity) hpow150 6) (by norm_num)
  have hpow901 : r ^ 901 ≤ 218 / (10 ^ 8 : ℝ) := by
    have h1 : r ^ 901 ≤ (9856 / 10000 : ℝ) ^ 901 := pow_le_pow_left₀ hr0 hr_le 901
    have h2 : (9856 / 10000 : ℝ) ^ 901 ≤ (9856 / 10000 : ℝ) ^ 900 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    exact le_trans h1 (le_trans h2 hpow900)
  have h1mr : 144 / 10000 ≤ 1 - r := by linarith
  have hdiv : 2 * r ^ 901 / (1 - r) ≤ 2 * (218 / (10 ^ 8 : ℝ)) / (144 / 10000) := by
    apply div_le_div₀ (by positivity) (by linarith) (by norm_num) h1mr
  linarith

private lemma h2_proof : OMA.R_mo_445277_R1.H2 := by
  intro d hd j hj
  obtain ⟨ha_err, ha_bnd⟩ := component_error_and_bound d hd j hj Prod.fst (.inl rfl)
  obtain ⟨hb_err, hb_bnd⟩ := component_error_and_bound d hd j hj Prod.snd (.inr rfl)
  have htail := tail_bound_numeric d hd j hj
  set a := componentSum d j Prod.fst
  set b := componentSum d j Prod.snd
  set r1 := ((rounded d j).1 : ℝ) / (scale : ℝ)
  set r2 := ((rounded d j).2 : ℝ) / (scale : ℝ)
  have ha_e : |a - r1| ≤ 33 / (10 ^ 5 : ℝ) := by linarith
  have hb_e : |b - r2| ≤ 33 / (10 ^ 5 : ℝ) := by linarith
  have ha_m : |a| ≤ 29 := by
    have := abs_sub_abs_le_abs_sub a r1
    linarith
  have hb_m : |b| ≤ 29 := by
    have := abs_sub_abs_le_abs_sub b r2
    linarith
  have hisq : (integerSq d j : ℝ) / (scale : ℝ) ^ 2 = r1 ^ 2 - r1 * r2 + r2 ^ 2 := by
    dsimp only [integerSq, normIndex, r1, r2]
    have hscr : (scale : ℝ) ≠ 0 := by norm_num [scale]
    push_cast
    field_simp [hscr]
  have hpsq : pieceSq d j = a ^ 2 - a * b + b ^ 2 := rfl
  rw [hpsq, hisq]
  have hfac : (a ^ 2 - a * b + b ^ 2) - (r1 ^ 2 - r1 * r2 + r2 ^ 2) =
      (a - r1) * (a + r1 - b) + (b - r2) * (b + r2 - r1) := by ring
  rw [hfac]
  have htri := abs_add_le ((a - r1) * (a + r1 - b)) ((b - r2) * (b + r2 - r1))
  rw [abs_mul, abs_mul] at htri
  have h1 : |a + r1 - b| ≤ 86 := by
    have t1 := abs_sub (a + r1) b
    have t2 := abs_add_le a r1
    linarith
  have h2 : |b + r2 - r1| ≤ 85 := by
    have t1 := abs_sub (b + r2) r1
    have t2 := abs_add_le b r2
    linarith
  have hm1 : |a - r1| * |a + r1 - b| ≤ 33 / (10 ^ 5 : ℝ) * 86 :=
    mul_le_mul ha_e h1 (abs_nonneg _) (by norm_num)
  have hm2 : |b - r2| * |b + r2 - r1| ≤ 33 / (10 ^ 5 : ℝ) * 85 :=
    mul_le_mul hb_e h2 (abs_nonneg _) (by norm_num)
  linarith

end MO445277R1H2

theorem OMA.solution : OMA.R_mo_445277_R1.H2 :=
  MO445277R1H2.h2_proof
