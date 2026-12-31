import OMAStatements.S_mo_389979
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.MO389979

open Polynomial
open scoped BigOperators

def recurrence {R : Type*} [Ring R] (a c : R) (n : ℕ) : R × R :=
  match n with
  | 0 => (2, a)
  | n + 1 => let p := recurrence a c n; (p.2, a * p.2 - c * p.1)

def term {R : Type*} [Ring R] (a c : R) (n : ℕ) : R :=
  (recurrence a c n).1

lemma term_zero {R : Type*} [Ring R] (a c : R) : term a c 0 = 2 := rfl

lemma term_one {R : Type*} [Ring R] (a c : R) : term a c 1 = a := rfl

lemma term_step {R : Type*} [Ring R] (a c : R) (n : ℕ) :
    term a c (n + 2) = a * term a c (n + 1) - c * term a c n := rfl

lemma map_term {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a c : R) (n : ℕ) :
    f (term a c n) = term (f a) (f c) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [term_zero, term_zero]
    exact map_natCast f 2
  | one => simp [term_one]
  | more n h₁ h₂ => rw [term_step, map_sub, map_mul, map_mul, h₁, h₂, term_step]

-- The factor 2 (2d)^n clears the denominators of the shifted Chebyshev polynomial.
noncomputable def sample (d : ℤ) (n : ℕ) : ℤ[X] :=
  term (C (5 * (d + 1)) * X - C 4) (C (4 * d * d)) n

lemma sample_eval (d : ℤ) (n : ℕ) (x : ℤ) :
    (sample d n).eval x = term (5 * (d + 1) * x - 4) (4 * d * d) n := by
  change evalRingHom x (term _ _ _) = _
  rw [map_term]
  simp only [coe_evalRingHom, eval_sub, eval_mul, eval_C, eval_X]

lemma sample_degree (d : ℤ) (n : ℕ) : (sample d n).natDegree ≤ n := by
  have ha : (C (5 * (d + 1)) * X - C 4 : ℤ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X, zero_add])
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [sample, term_zero, show (2 : ℤ[X]) = C 2 from (map_natCast C 2).symm, natDegree_C]
  | one => simpa only [sample, term_one] using ha
  | more n h₁ h₂ =>
    rw [sample, term_step]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      change (C (5 * (d + 1)) * X - C 4 : ℤ[X]).natDegree + (sample d (n + 1)).natDegree ≤ n + 2
      omega
    · apply natDegree_mul_le.trans
      change (C (4 * d * d) : ℤ[X]).natDegree + (sample d n).natDegree ≤ n + 2
      simp only [natDegree_C, zero_add]
      omega

lemma sample_bound (d : ℤ) (hd : 238 ≤ d ∧ d ≤ 239) (n j : ℕ) :
    |(sample d n).coeff j| ≤ 2 * (2048 : ℤ)^n := by
  have ha : |5 * (d + 1)| ≤ 1200 := by
    rw [abs_of_nonneg (by omega)]
    omega
  have hc : |4 * d * d| ≤ 228484 := by
    have h0 : 0 ≤ d := by omega
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ 239 + d by omega)]
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
    simp only [sample, term_zero, pow_zero, mul_one]
    rw [show (2 : ℤ[X]) = C 2 from (map_natCast C 2).symm, coeff_C]
    split <;> norm_num
  | one =>
    rw [sample, term_one, coeff_sub, coeff_C_mul, coeff_C]
    calc
      _ ≤ |5 * (d + 1) * (X : ℤ[X]).coeff j| + |ite (j = 0) (4 : ℤ) 0| :=
        abs_sub _ _
      _ ≤ 2 * (2048 : ℤ)^1 := by
        rw [coeff_X, pow_one]
        have hb : 0 ≤ d + 1 := by omega
        split <;> split <;> simp_all [abs_mul, abs_of_nonneg hb]
        omega
  | more n h₁ h₂ =>
    have hrec : sample d (n + 2) =
        (C (5 * (d + 1)) * X - C 4) * sample d (n + 1) -
          C (4 * d * d) * sample d n := term_step _ _ _
    rw [hrec]
    simp only [sub_mul, mul_assoc, coeff_sub, coeff_C_mul]
    have hx : |(X * sample d (n + 1)).coeff j| ≤ 2 * (2048 : ℤ)^(n + 1) := by
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul]
        exact h₂ j
    have hb (m : ℕ) : 0 ≤ 2 * (2048 : ℤ)^m := by positivity
    calc
      _ ≤ (|5 * (d + 1)| * |(X * sample d (n + 1)).coeff j| +
            4 * |(sample d (n + 1)).coeff j|) + |4 * d * d| * |(sample d n).coeff j| := by
        let u := 5 * (d + 1) * (X * sample d (n + 1)).coeff j
        let v := 4 * (sample d (n + 1)).coeff j
        let w := 4 * d * d * (sample d n).coeff j
        have hh := (abs_sub (u-v) w).trans (add_le_add_left (abs_sub u v) |w|)
        simpa only [u, v, w, mul_assoc, abs_mul, show |(4 : ℤ)| = 4 by norm_num] using hh
      _ ≤ (1200 * (2 * (2048 : ℤ)^(n + 1)) + 4 * (2 * (2048 : ℤ)^(n + 1))) +
            228484 * (2 * (2048 : ℤ)^n) := by
        exact add_le_add
          (add_le_add (mul_le_mul ha hx (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left (h₂ j) (by norm_num)))
          (mul_le_mul hc (h₁ j) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by
        simp only [pow_succ']
        linarith [hb n]

-- Sum the absolute values of the balanced digits, starting with the constant term.
def digits (b : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, x =>
    let y := x + b / 2
    (y % b - b / 2).natAbs + digits b n (y / b)

lemma digits_eq (b : ℤ) (hb : 0 < b) (n : ℕ) (p : ℤ[X])
    (h : ∀ j, - (b / 2) ≤ p.coeff j ∧ p.coeff j < b - b / 2) :
    digits b n (p.eval b) = ∑ j ∈ Finset.range n, (p.coeff j).natAbs := by
  induction n generalizing p with
  | zero => simp [digits]
  | succ n ih =>
    have hh : 0 ≤ p.coeff 0 + b / 2 ∧ p.coeff 0 + b / 2 < b := by
      obtain ⟨h₁, h₂⟩ := h 0
      omega
    have he : p.eval b + b / 2 = p.divX.eval b * b + (p.coeff 0 + b / 2) := by
      have he := congrArg (eval b) (divX_mul_X_add p)
      simp only [eval_add, eval_mul, eval_X, eval_C] at he
      omega
    rw [digits, he, add_comm (p.divX.eval b * b), mul_comm (p.divX.eval b) b,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt hh.1 hh.2,
      Int.add_mul_ediv_left _ _ (ne_of_gt hb),
      Int.ediv_eq_zero_of_lt_abs hh.1 (by simpa only [abs_of_pos hb] using hh.2),
      zero_add,
      add_sub_cancel_right, ih]
    · rw [Finset.sum_range_succ']
      simp [coeff_divX, add_comm]
    · simpa only [coeff_divX] using fun j => h (j + 1)

lemma scaled (s : ℝ) (p : ℝ[X]) (n : ℕ) :
    term (C (2 * s) * p) (C (s * s)) n =
    C (2 * s^n) * (Chebyshev.T ℝ (n : ℤ)).comp p := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term_zero, map_ofNat]
  | one => simp [term_one]
  | more n h₁ h₂ =>
    push_cast
    have htwo : (2 : ℝ[X]).comp p = C 2 := by
      rw [show (2 : ℝ[X]) = C 2 from (map_natCast C 2).symm, C_comp]
    rw [term_step, h₁, h₂, Chebyshev.T_add_two, sub_comp, mul_comp, mul_comp,
      X_comp, htwo]
    push_cast
    simp only [pow_succ, map_mul]
    ring

noncomputable def shift (d : ℤ) : ℝ := (4/5) * ((d : ℝ) - 1) / ((d : ℝ) + 1)

lemma shifted_sample (d : ℤ) (hd : 0 < d) (n : ℕ) :
    S_mo_389979.shifted n (4/5) (shift d) =
      C (|(↑((sample d n).eval 1) : ℝ)|⁻¹) * (sample d n).map (Int.castRingHom ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let a : ℝ := 2 / (4/5 + shift d)
  let b : ℝ := 2 * shift d / (4/5 + shift d) - 1
  let p : ℝ[X] := C a * X + C b
  let s : ℝ := 2 * (d : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hab : (2 * s) * a = 5 * ((d : ℝ) + 1) ∧ (2 * s) * b = -4 := by
    have hadd : (d : ℝ) + 1 ≠ 0 := by positivity
    have hsum : (4/5 : ℝ) + shift d = (8/5) * d / ((d : ℝ) + 1) := by
      unfold shift
      field_simp
      ring
    dsimp [a, b, s]
    rw [hsum]
    unfold shift
    constructor <;> field_simp <;> ring
  have hp : (sample d n).map (Int.castRingHom ℝ) =
      C (2 * s^n) * (Chebyshev.T ℝ (n : ℤ)).comp p := by
    rw [sample]
    change (mapRingHom (Int.castRingHom ℝ)) (term _ _ _) = _
    rw [map_term, ← scaled]
    congr 1
    · simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul,
        map_C, map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
        Int.cast_one]
      dsimp [p]
      change C (5 * ((d : ℝ) + 1)) * X - C 4 = C (2 * s) * (C a * X + C b)
      rw [mul_add (C (2 * s)) (C a * X) (C b),
        ← mul_assoc (C (2 * s)) (C a) X, ← C.map_mul, ← C.map_mul,
        hab.1, hab.2, map_neg, sub_eq_add_neg]
    · simp only [coe_mapRingHom, map_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat]
      congr 1
      dsimp [s]
      ring
  have harg : p.eval 1 = 2 * (1 + shift d) / (4/5 + shift d) - 1 := by
    simp [p, a, b]
    ring
  have hm : ((sample d n).map (Int.castRingHom ℝ)).eval 1 = ↑((sample d n).eval 1) := by
    simpa only [map_one, Int.coe_castRingHom] using
      (eval_map_apply (p := sample d n) (Int.castRingHom ℝ) (1 : ℤ))
  have he := congrArg (eval (1 : ℝ)) hp
  rw [hm, eval_mul, eval_C, eval_comp, harg] at he
  unfold S_mo_389979.shifted
  change C _ * (Chebyshev.T ℝ (n : ℤ)).comp p = _
  rw [hp, he, abs_mul, abs_of_pos (show 0 < 2 * s^n by positivity), mul_inv_rev,
    ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (show 2 * s^n ≠ 0 by positivity), mul_one]

-- Each coefficient is at most 2 * 2048^550 in absolute value.
def base : ℤ := 16 * ((2048 : ℤ)^22)^25

lemma base_pos : 0 < base := by unfold base; positivity

def numerator (d : ℤ) : ℕ :=
  digits base 551 (term (5 * (d + 1) * base - 4) (4 * d * d) 550)

def denominator (d : ℤ) : ℕ :=
  (term (5 * (d + 1) - 4) (4 * d * d) 550).natAbs

lemma norm_eq (d : ℤ) (hd : 238 ≤ d ∧ d ≤ 239) :
    S_mo_389979.coefficientNorm (S_mo_389979.shifted 550 (4/5) (shift d)) =
      (numerator d : ℝ) / (denominator d : ℝ) := by
  let q := sample d 550
  let p := C (|((q.eval 1 : ℤ) : ℝ)|⁻¹) * q.map (Int.castRingHom ℝ)
  have hcoeff (j : ℕ) : |p.coeff j| = |((q.eval 1 : ℤ) : ℝ)|⁻¹ * ((q.coeff j).natAbs : ℝ) := by
    simp only [p, coeff_C_mul, coeff_map, Int.coe_castRingHom, abs_mul, abs_inv, abs_abs,
      Nat.cast_natAbs, Int.cast_abs]
  have hs : p.support ⊆ Finset.range 551 := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! h
    have hzero : q.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by
      have := sample_degree d 550
      change q.natDegree ≤ 550 at this
      omega)
    exact (mem_support_iff.mp hj) (by simp [p, hzero])
  have hdigit : ∀ j, - (base / 2) ≤ q.coeff j ∧ q.coeff j < base - base / 2 := by
    intro j
    have hj := sample_bound d hd 550 j
    have hbase : base = 16 * (2048 : ℤ)^550 := by unfold base; rw [← pow_mul]
    have hpow : 0 < (2048 : ℤ)^550 := by positivity
    change |q.coeff j| ≤ _ at hj
    obtain ⟨hl, hu⟩ := abs_le.mp hj
    rw [hbase]
    omega
  rw [shifted_sample d (by omega), S_mo_389979.coefficientNorm]
  change ∑ j ∈ p.support, |p.coeff j| = _
  rw [Finset.sum_subset hs (fun j _ hj => by simp [notMem_support_iff.mp hj])]
  simp_rw [hcoeff]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← digits_eq base base_pos 551 q hdigit]
  simp only [q, sample_eval, mul_one]
  rw [mul_comm, ← div_eq_mul_inv]
  change _ = (numerator d : ℝ) / ((term (5 * (d + 1) - 4) (4 * d * d) 550).natAbs : ℝ)
  rw [Nat.cast_natAbs, Int.cast_abs]
  rfl


-- An integer strictly between the two norms separates the two
-- kernel calculations. Neither full coefficient list is stored.
-- Lucas addition identity. Halving the index at every step avoids
-- building a table of 550 very wide integers in the kernel.
lemma product (a c : ℤ) (m n : ℕ) :
    term a c m * term a c (m+n) = term a c (2*m+n) + c^m * term a c n := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp [term_zero,two_mul]
  | one =>
    rw [term_one,pow_one,show 1+n=n+1 by omega,show 2*1+n=n+2 by omega,term_step]
    ring
  | more m h j =>
    rw [term_step a c m,sub_mul,mul_assoc,mul_assoc c,
      show m+2+n=m+1+(n+1) by omega,j (n+1),
      show m+1+(n+1)=m+(n+2) by omega,h (n+2),
      show 2*(m+2)+n=2*m+(n+2)+2 by omega,term_step a c (2*m+(n+2)),
      show 2*(m+1)+(n+1)=2*m+(n+2)+1 by omega,term_step a c n]
    ring

def fast (a c : ℤ) : ℕ → ℕ → ℤ
  | 0,n => term a c n
  | j+1,n => fast a c j (n/2) * fast a c j (n/2+n%2) - c^(n/2)*term a c (n%2)

lemma fast_eq (a c : ℤ) (j n : ℕ) : fast a c j n = term a c n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [fast,ih,product,add_sub_cancel_right,Nat.div_add_mod]

def cutoff : ℕ := 14560472959439296594364562312818841203077316405506319871174851035006736089873082842979

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma below : numerator 238 < cutoff * denominator 238 := by
  unfold numerator
  rw [← fast_eq _ _ 10 550]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma above : cutoff * denominator 239 < numerator 239 := by
  unfold numerator
  rw [← fast_eq _ _ 10 550]
  decide +kernel

set_option maxRecDepth 16000 in
lemma positive : 0 < denominator 238 ∧ 0 < denominator 239 := by decide +kernel

end OMA.MO389979

open OMA.MO389979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389979.main) := by
  intro h
  have hm₁ : shift 238 ∈ Set.Icc (0 : ℝ) (4/5) := by
    constructor <;> norm_num [shift]
  have hm₂ : shift 239 ∈ Set.Icc (0 : ℝ) (4/5) := by
    constructor <;> norm_num [shift]
  have hshift : shift 238 ≤ shift 239 := by norm_num [shift]
  have hle := h (4/5) (by norm_num) (by norm_num) 550 (by norm_num) hm₁ hm₂ hshift
  change S_mo_389979.coefficientNorm (S_mo_389979.shifted 550 (4/5) (shift 239)) ≤
    S_mo_389979.coefficientNorm (S_mo_389979.shifted 550 (4/5) (shift 238)) at hle
  rw [norm_eq 238 (by norm_num), norm_eq 239 (by norm_num)] at hle

  apply not_lt_of_ge hle
  refine lt_trans (b := (cutoff : ℝ)) ?_ ?_
  · apply (div_lt_iff₀ (Nat.cast_pos.mpr positive.1)).mpr
    rw [← Nat.cast_mul]
    exact Nat.cast_lt.mpr below
  · apply (lt_div_iff₀ (Nat.cast_pos.mpr positive.2)).mpr
    rw [← Nat.cast_mul]
    exact Nat.cast_lt.mpr above
