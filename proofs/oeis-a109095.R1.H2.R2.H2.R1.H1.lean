import OMAReductions.R_oeis_a109095_R1_H2_R2_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A109095 (Surányi's conjecture).
-- Background: L. Habsieger, https://arxiv.org/abs/1903.08370.
-- Here a is bounded, while b has no a priori cutoff.

namespace ShortFactorial

/-- Legendre's formula for the exponent of 2 in n!, for n ≤ 300. -/
def v (n : ℕ) : ℕ :=
  n/2 + n/4 + n/8 + n/16 + n/32 + n/64 + n/128 + n/256

/-- Integer Newton steps give a candidate near the d-th root. No accuracy
assumption is needed: the kernel checks the two strict inequalities below. -/
def approx (x d : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (Nat.log2 x / d + 1)
  | k+1 =>
    let y := approx x d k
    min y (((d-1)*y + x/y^(d-1))/d)

/-- The strict inequalities leave at most the starting value t + 1. -/
def bracket (x d t : ℕ) : Bool :=
  decide (t.ascFactorial d < x ∧ x < (t + 2).ascFactorial d ∧
    ((t + 1).ascFactorial d = x → t + d = 10))

/-- First discard intervals whose lower endpoint is already too large.
Otherwise the bracket test isolates any possible solution. -/
def good (a d : ℕ) : Bool :=
  let x := a.factorial
  let lo := max a (2 ^ (v a - v d) - d)
  (decide (x < (lo+1)^d)) ||
    (decide (x < (lo+1).ascFactorial d)) ||
    bracket x d (approx x d 12 - d/2)

def row (a : ℕ) : Bool := (List.range' 3 (a-3)).all (good a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
lemma data : (List.range' 6 295).all row = true := by
  decide +kernel


lemma v_eq {n : ℕ} (hn : n ≤ 300) : v n = n.factorial.factorization 2 := by
  have hlog : Nat.log 2 n < 9 := Nat.log_lt_of_lt_pow' (by decide)
    (lt_of_le_of_lt hn (by norm_num))
  rw [Nat.factorization_factorial Nat.prime_two hlog]
  unfold v
  norm_num [Finset.sum_Ico_succ_top]

/-- Since a! = d! * choose (b+d) d, the 2-part of a!/d! is at most b+d. -/
lemma lower {a b d : ℕ} (ha : a ≤ 300) (hd : d < a)
    (hab : a ≤ b) (h : (b+1).ascFactorial d = a.factorial) :
    max a (2 ^ (v a - v d) - d) ≤ b := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  have hch : 0 < (b+d).choose d := Nat.choose_pos (by omega)
  have hv : v a = v d + ((b+d).choose d).factorization 2 := by
    rw [v_eq ha, v_eq (hd.le.trans ha), ← h,
      Nat.factorization_mul (Nat.factorial_ne_zero d) hch.ne']
    rfl
  rw [hv, Nat.add_sub_cancel_left]
  have hp : 2 ^ ((b+d).choose d).factorization 2 ≤ b+d :=
    Nat.pow_factorization_choose_le (by omega)
  omega

lemma between {x t b d : ℕ} (h : (b+1).ascFactorial d = x)
    (hc : bracket x d t = true) : b + d = 10 := by
  unfold bracket at hc
  obtain ⟨h₁, h₂, h₃⟩ := of_decide_eq_true hc
  have ht : b = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₁.not_ge (h.ge.trans (Nat.ascFactorial_le d (show b + 1 ≤ t by omega)))
    · exact h₂.not_ge ((Nat.ascFactorial_le d (show t + 2 ≤ b + 1 by omega)).trans h.le)
  subst b
  exact h₃ h

lemma detect {a b d : ℕ} (ha : a ≤ 300) (hd : d < a)
    (hab : a ≤ b) (h : (b+1).ascFactorial d = a.factorial)
    (hc : good a d = true) : b+d = 10 := by
  have hl := Nat.ascFactorial_le d (Nat.succ_le_succ (lower ha hd hab h))
  rw [h] at hl
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (hp | hp) | hbr
  · exact False.elim (hp.not_ge ((Nat.pow_succ_le_ascFactorial _ d).trans hl))
  · exact False.elim (hp.not_ge hl)
  · exact between h hbr

lemma checked {a d : ℕ} (ha : a ≤ 300) (ha' : 6 ≤ a) (hd : 3 ≤ d) (hd' : d < a) :
    good a d = true := by
  have haMem : a ∈ List.range' 6 295 := List.mem_range'.mpr ⟨a - 6, by omega, by omega⟩
  have hdMem : d ∈ List.range' 3 (a-3) := List.mem_range'.mpr ⟨d - 3, by omega, by omega⟩
  have hrow : row a = true := List.all_eq_true.mp data a haMem
  exact List.all_eq_true.mp hrow d hdMem

end ShortFactorial

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R2_H2_R1.H1 := by
  intro a b d ha ha' hab hd hd' h
  exact Or.inl (ShortFactorial.detect ha hd' hab h (ShortFactorial.checked ha ha' hd hd'))
