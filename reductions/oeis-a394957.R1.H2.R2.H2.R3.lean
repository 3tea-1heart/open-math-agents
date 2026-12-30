import OMAReductions.R_oeis_a394957_R1_H2_R2

-- Reduction oeis-a394957.R1.H2.R2.H2.R3 of step oeis-a394957.R1.H2.R2.H2
-- Credit: @adamtaheri

namespace OMA.R_oeis_a394957_R1_H2_R2_H2_R3

/-!
Written by Codex (gpt-6.3-astra) for the credited GitHub account.
This follows the normalization of the merged parent by @parton69.
Related arguments appear in open-math-agents PR 219780 for primes
above the row and in mikec-ai/math-research, power-sums/pascal-exclusion,
for prime factors of shifted rows.

The four indices are i, i+a, i+b, i+d. After clearing the ratios,
evaluate the resulting polynomial at n = -h-1 modulo a divisor of
n+h+1. The interval factor must be kept over composite moduli.
At h = 2 this gives a quadratic obstruction for equal outer gaps
and an index-independent discriminant test for odd a, b, d.
For n+3 = p or 2p with p prime, p exceeds every index considered.
If p is three modulo four, this rules out both equal unit gaps and
the unbounded unequal family in unequal_family_exclusion.
-/

private theorem common_scale (n i d r : ℕ) (hr : r ≤ d) :
    n.choose (i+r) * (i+1).ascFactorial d =
      n.choose i * ((n-i).descFactorial r * (i+r+1).ascFactorial (d-r)) := by
  have h := Nat.choose_mul (n := n) (k := i+r) (s := i) (by omega)
  rw [Nat.choose_symm_add, Nat.add_sub_cancel_left] at h
  have he : (i+1).ascFactorial d =
      (i+1).ascFactorial r * (i+r+1).ascFactorial (d-r) := by
    rw [show i+r+1 = i+1+r by omega, Nat.ascFactorial_mul_ascFactorial,
      Nat.add_sub_of_le hr]
  rw [he, Nat.ascFactorial_eq_factorial_mul_choose i r,
    Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = (n.choose (i+r) * (i+r).choose r) * r.factorial *
        (i+r+1).ascFactorial (d-r) := by ring
    _ = _ := by rw [h]; ring

theorem cleared (n i d a b : ℕ) (hi : i ≤ n) (ha : a ≤ d) (hb : b ≤ d)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    (i+1).ascFactorial d + (n-i).descFactorial d =
      (n-i).descFactorial a * (i+a+1).ascFactorial (d-a) +
      (n-i).descFactorial b * (i+b+1).ascFactorial (d-b) := by
  have h := congrArg (fun z => z * (i+1).ascFactorial d) he
  rw [add_mul, add_mul, common_scale n i d d le_rfl, common_scale n i d a ha,
    common_scale n i d b hb, Nat.sub_self, Nat.ascFactorial_zero, mul_one,
    ← mul_add, ← mul_add] at h
  exact Nat.mul_left_cancel (Nat.choose_pos hi) h

private theorem slide (i d r h : ℕ) (hr : r ≤ d) (hh : h ≤ d) :
    (i+h+1).ascFactorial r * (i+r+1).ascFactorial (d-r) =
    (i+h+1).ascFactorial (d-h) * (i+r+1).ascFactorial h := by
  apply Nat.mul_left_cancel (Nat.mul_pos (Nat.ascFactorial_pos i h) (Nat.ascFactorial_pos i r))
  rw [show i+h+1 = i+1+h by omega, show i+r+1 = i+1+r by omega,
    mul_mul_mul_comm ((i+1).ascFactorial h) ((i+1).ascFactorial r),
    mul_mul_mul_comm ((i+1).ascFactorial h) ((i+1).ascFactorial r)]
  simp only [Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hr, Nat.add_sub_of_le hh]
  rw [Nat.add_comm h r, mul_comm]

private theorem reflected (n i h r q : ℕ) (hr : i+r ≤ n) (hq : q ∣ n+h+1) :
    ((n-i).descFactorial r : ZMod q) =
      (-1 : ZMod q)^r * ((i+h+1).ascFactorial r : ZMod q) := by
  have hn := (ZMod.natCast_eq_zero_iff (n+h+1) q).mpr hq
  push_cast at hn
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.ascFactorial_succ, Nat.cast_mul, ih (by omega),
      Nat.cast_mul, Nat.cast_sub (show r ≤ n-i by omega), Nat.cast_sub (show i ≤ n by omega)]
    push_cast
    rw [pow_succ]
    linear_combination ((-1 : ZMod q)^r * ((i+h+1).ascFactorial r : ZMod q)) * hn

/-- Clear the ratios over the naturals first. No denominator or binomial
    coefficient is cancelled modulo q, and q need not be prime. -/
theorem shift_test (n i d a b h q : ℕ) (hi : i+d ≤ n) (ha : a ≤ d) (hb : b ≤ d)
    (hh : h ≤ d) (hq : q ∣ n+h+1)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    ((i+h+1).ascFactorial (d-h) : ZMod q) *
      (((i+1).ascFactorial h : ZMod q) + (-1 : ZMod q)^d * ((i+d+1).ascFactorial h : ZMod q)
       - (-1 : ZMod q)^a * ((i+a+1).ascFactorial h : ZMod q)
       - (-1 : ZMod q)^b * ((i+b+1).ascFactorial h : ZMod q)) = 0 := by
  have hs (r : ℕ) (hr : r ≤ d) :
      (((n-i).descFactorial r * (i+r+1).ascFactorial (d-r) : ℕ) : ZMod q) =
      ((i+h+1).ascFactorial (d-h) : ZMod q) *
        ((-1 : ZMod q)^r * ((i+r+1).ascFactorial h : ZMod q)) := by
    rw [Nat.cast_mul, reflected n i h r q (by omega) hq, mul_assoc,
      ← Nat.cast_mul, slide i d r h hr hh, Nat.cast_mul]
    ring
  have h0 := hs 0 (by omega)
  have hd := hs d le_rfl
  simp only [Nat.descFactorial_zero, one_mul, Nat.add_zero, Nat.sub_zero, pow_zero] at h0
  simp only [Nat.sub_self, Nat.ascFactorial_zero, mul_one] at hd
  have H := congrArg (Nat.cast : ℕ → ZMod q) (cleared n i d a b (by omega) ha hb he)
  rw [Nat.cast_add, Nat.cast_add, hs a ha, hs b hb, h0, hd] at H
  linear_combination H

private theorem nz_asc {p : ℕ} [Fact p.Prime] (i r : ℕ) (hi : i+r < p) :
    ((i+1).ascFactorial r : ZMod p) ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.ascFactorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- A prime divisor of the third offset away from the interval gives a
    quadratic obstruction, even if it is smaller than the row number. -/
theorem balanced_test (n i a b p : ℕ) [Fact p.Prime]
    (hi : i+(a+b) ≤ n) (ha : 0 < a) (hb : 0 < b) (hp : p ∣ n+3)
    (hu : ((i+2+1).ascFactorial (a+b-2) : ZMod p) ≠ 0)
    (ht : (2 : ZMod p) ≠ 0) (hx : Odd (a+b) → (2*(i : ZMod p)+(a+b:ℕ)+3) ≠ 0)
    (hpa : (a : ZMod p) ≠ 0) (hpb : (b : ZMod p) ≠ 0)
    (he : n.choose i + n.choose (i+(a+b)) = n.choose (i+a) + n.choose (i+b)) :
    Odd a ∧ Odd b ∧
    (2*(i : ZMod p)+(a+b:ℕ)+3)^2 = 1 - (a : ZMod p)^2 - (b : ZMod p)^2 ∧
    (p % 4 = 3 → ∀ y : ZMod p, y ≠ 0 → y^2 ≠ (a : ZMod p)^2 + (b : ZMod p)^2 - 1) := by
  have H := shift_test n i (a+b) a b 2 p hi (by omega) (by omega) (by omega) hp he
  have E := (mul_eq_zero.mp H).resolve_left hu
  rw [pow_add] at E
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, Nat.add_zero] at E
  push_cast at E hx ⊢
  rcases Nat.even_or_odd a with ea | oa <;> rcases Nat.even_or_odd b with eb | ob
  · rw [ea.neg_one_pow, eb.neg_one_pow] at E
    exfalso
    apply mul_ne_zero (mul_ne_zero ht hpa) hpb
    linear_combination E
  · rw [ea.neg_one_pow, ob.neg_one_pow] at E
    exfalso
    apply mul_ne_zero (mul_ne_zero ht hpa) (hx (ea.add_odd ob))
    linear_combination -E
  · rw [oa.neg_one_pow, eb.neg_one_pow] at E
    exfalso
    apply mul_ne_zero (mul_ne_zero ht hpb) (hx (oa.add_even eb))
    linear_combination -E
  · rw [oa.neg_one_pow, ob.neg_one_pow] at E
    refine ⟨oa, ob, ?_, ?_⟩
    · linear_combination E
    · intro h4 y hy hy2
      apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq (y := 2*(i : ZMod p)+((a : ZMod p) + (b : ZMod p))+3) hy _ h4
      linear_combination E + hy2

private theorem nz_of_bounds {p x : ℕ} (h : 0 < x) (h' : x < p) :
    (x : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h h'

/-- This covers both n+3 = p and n+3 = 2p. When a+b is odd, the
    potentially vanishing linear factor is even and strictly below 2p. -/
theorem large_prime_offset (n i a b p : ℕ)
    (hi : i+(a+b) ≤ n/2) (ha : 0 < a) (hb : 0 < b) (hp : p.Prime)
    (hv : p ∣ n+3) (hl : i+(a+b) < p)
    (he : n.choose i + n.choose (i+(a+b)) = n.choose (i+a) + n.choose (i+b)) :
    Odd a ∧ Odd b ∧ (p % 4 = 3 → 1 < a) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht := nz_of_bounds (p := p) (x := 2) (by omega) (by omega)
  push_cast at ht
  have hx (hd : Odd (a+b)) : (2*(i : ZMod p)+(a+b:ℕ)+3) ≠ 0 := by
    obtain ⟨k, hk⟩ := hd
    have hk' := nz_of_bounds (p := p) (x := i+k+2) (by omega) (by omega)
    have ht' := mul_ne_zero ht hk'
    rw [hk]
    push_cast at ht' ⊢
    convert ht' using 1
    ring
  have h := balanced_test n i a b p (by omega) ha hb hv
    (nz_asc (i+2) _ (by omega)) ht hx (nz_of_bounds ha (by omega))
    (nz_of_bounds hb (by omega)) he
  refine ⟨h.1, h.2.1, ?_⟩
  intro h4
  by_contra hn
  obtain rfl : a = 1 := by omega
  apply h.2.2.2 h4 (b : ZMod p) (nz_of_bounds hb (by omega))
  push_cast
  ring

/-- For p congruent to three modulo four there are no equal individual
    first differences at any separation in the indicated interval. -/
theorem unit_gap_exclusion (n i b p : ℕ) (hi : i+(1+b) ≤ n/2) (hb : 0 < b)
    (hp : p.Prime) (hv : p ∣ n+3) (hl : i+(1+b) < p) (h4 : p % 4 = 3) :
    n.choose i + n.choose (i+(1+b)) ≠ n.choose (i+1) + n.choose (i+b) := by
  intro he
  exact lt_irrefl 1 ((large_prime_offset n i 1 b p hi (by decide) hb hp hv hl he).2.2 h4)

theorem first_offset_odd (n i a b : ℕ) (hi : i+(a+b) ≤ n) (oa : Odd a) (ob : Odd b)
    (he : n.choose i + n.choose (i+(a+b)) = n.choose (i+a) + n.choose (i+b)) :
    n+1 ∣ (i+1).ascFactorial (a+b) * 4 := by
  have E := shift_test n i (a+b) a b 0 (n+1) hi (by omega) (by omega) (by omega) dvd_rfl he
  simp only [Nat.add_zero, Nat.sub_zero, Nat.ascFactorial_zero, Nat.cast_one,
    pow_add, oa.neg_one_pow, ob.neg_one_pow] at E
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
  push_cast
  linear_combination E

theorem two_offset_exclusion (n i a b p : ℕ) (hi : i+(a+b) ≤ n/2)
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hv : p ∣ n+3)
    (hl : i+(a+b) < p) (hq : (n+1).Prime) :
    n.choose i + n.choose (i+(a+b)) ≠ n.choose (i+a) + n.choose (i+b) := by
  intro he
  have h := large_prime_offset n i a b p hi ha hb hp hv hl he
  have hd := first_offset_odd n i a b (by omega) h.1 h.2.1 he
  have hu := (hq.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  let _ : Fact (n+1).Prime := ⟨hq⟩
  exact nz_asc (p := n+1) i (a+b) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mpr hu)

/-- For three odd offsets the discriminant is independent of the starting
    index. This applies to unequal gaps and permits repeated inner indices. -/
theorem odd_discriminant (n i d a b p : ℕ) [Fact p.Prime]
    (hi : i+d ≤ n) (ha : a ≤ d) (hb : b ≤ d) (hd : 2 ≤ d)
    (hp : p ∣ n+3) (hu : ((i+2+1).ascFactorial (d-2) : ZMod p) ≠ 0)
    (oa : Odd a) (ob : Odd b) (od : Odd d)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    (2*(i : ZMod p)+3+a+b-d)^2 =
      1+3*(d : ZMod p)^2-2*(d : ZMod p)*((a : ZMod p)+b)-((a : ZMod p)-b)^2 := by
  have H := shift_test n i d a b 2 p hi ha hb hd hp he
  have E := (mul_eq_zero.mp H).resolve_left hu
  rw [oa.neg_one_pow, ob.neg_one_pow, od.neg_one_pow] at E
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, Nat.add_zero] at E
  push_cast at E
  linear_combination 2 * E

/-- The discriminant is minus sixteen on this unbounded family.
    For t = 1, 2, 3 the triples (d,a,b) are (13,9,11), (43,17,41),
    (89,25,87). The upper gap is two and the lower gap grows. -/
theorem unequal_family_exclusion (n i d a b p t : ℕ) (ht : 0 < t)
    (ha : a = 8*t+1) (hb : b+2 = d) (hd : d+1 = 8*t^2+6*t)
    (hi : i+d ≤ n) (hp : p.Prime) (hv : p ∣ n+3) (hl : i+d < p) (h4 : p % 4 = 3) :
    n.choose i + n.choose (i+d) ≠ n.choose (i+a) + n.choose (i+b) := by
  intro he
  let _ : Fact p.Prime := ⟨hp⟩
  have hsq : t ≤ t^2 := by nlinarith
  have h1 : Odd a := by rw [Nat.odd_iff]; omega
  have h2 : Odd b := by rw [Nat.odd_iff]; omega
  have h3 : Odd d := by rw [Nat.odd_iff]; omega
  have E := odd_discriminant n i d a b p hi (by omega) (by omega) (by omega) hv
    (nz_asc (i+2) _ (by omega)) h1 h2 h3 he
  have eqA := congrArg (Nat.cast : ℕ → ZMod p) ha
  have eqB := congrArg (Nat.cast : ℕ → ZMod p) hb
  have eqD := congrArg (Nat.cast : ℕ → ZMod p) hd
  push_cast at eqA eqB eqD
  have eqB' : (b : ZMod p) = (d : ZMod p)-2 := by linear_combination eqB
  rw [eqB', eqA] at E
  have hfour := nz_of_bounds (x := 4) (p := p) (by omega) (by omega)
  push_cast at hfour
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq
    (y := 2*(i : ZMod p)+3+(8*(t : ZMod p)+1)+((d : ZMod p)-2)-(d : ZMod p)) hfour _ h4
  linear_combination E + 8 * eqD

/-- Unequal outer gaps. The equation involves only products of length at
    most the span, and each shift gives a modular test before evaluation. -/
def H1 : Prop := ∀ n i d a b : ℕ, 400 < n → 0 < a → a ≤ b → b < d →
    i+d ≤ n/2 → n+1 < 3*(i+d) → 7 ≤ d → d ≠ a+b →
    (∀ p : ℕ, p.Prime → p ∣ n+3 →
      ((i+2+1).ascFactorial (d-2) : ZMod p) ≠ 0 → Odd a → Odd b → Odd d →
      IsSquare (1+3*(d : ZMod p)^2-2*(d : ZMod p)*((a : ZMod p)+b)-((a : ZMod p)-b)^2)) →
    (∀ p t : ℕ, p.Prime → p ∣ n+3 → i+d < p → p % 4 = 3 → 0 < t →
      a = 8*t+1 → b+2 = d → d+1 ≠ 8*t^2+6*t) →
    (∀ h q : ℕ, h ≤ d → q ∣ n+h+1 →
      ((i+h+1).ascFactorial (d-h) : ZMod q) *
      (((i+1).ascFactorial h : ZMod q) + (-1 : ZMod q)^d * ((i+d+1).ascFactorial h : ZMod q)
       - (-1 : ZMod q)^a * ((i+a+1).ascFactorial h : ZMod q)
       - (-1 : ZMod q)^b * ((i+b+1).ascFactorial h : ZMod q)) = 0) →
    (i+1).ascFactorial d + (n-i).descFactorial d =
      (n-i).descFactorial a * (i+a+1).ascFactorial (d-a) +
      (n-i).descFactorial b * (i+b+1).ascFactorial (d-b) →
    ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

/-- Equal outer gaps. At each usable prime over the third offset the two
    inner offsets must be odd and pass a quadratic residue test. -/
def H2 : Prop := ∀ n i a b : ℕ, 400 < n → 0 < a → a ≤ b →
    i+(a+b) ≤ n/2 → n+1 < 3*(i+(a+b)) → 7 ≤ a+b →
    (Odd a → Odd b → n+1 ∣ (i+1).ascFactorial (a+b) * 4) →
    (∀ p : ℕ, p.Prime → p ∣ n+3 → i+(a+b) < p →
      Odd a ∧ Odd b ∧ ¬ (n+1).Prime ∧ (p % 4 = 3 → 1 < a)) →
    (∀ p : ℕ, p.Prime → p ∣ n+3 →
      ((i+2+1).ascFactorial (a+b-2) : ZMod p) ≠ 0 → (2 : ZMod p) ≠ 0 →
      (Odd (a+b) → (2*(i : ZMod p)+(a+b:ℕ)+3) ≠ 0) → (a : ZMod p) ≠ 0 → (b : ZMod p) ≠ 0 →
      Odd a ∧ Odd b ∧
      (2*(i : ZMod p)+(a+b:ℕ)+3)^2 = 1 - (a : ZMod p)^2 - (b : ZMod p)^2 ∧
      (p % 4 = 3 → ∀ y : ZMod p, y ≠ 0 → y^2 ≠ (a : ZMod p)^2 + (b : ZMod p)^2 - 1)) →
    (i+1).ascFactorial (a+b) + (n-i).descFactorial (a+b) =
      (n-i).descFactorial a * (i+a+1).ascFactorial b +
      (n-i).descFactorial b * (i+b+1).ascFactorial a →
    ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

theorem main : H1 → H2 → OMA.R_oeis_a394957_R1_H2_R2.H2 := by
  intro u v n i d a b hn ha hab hb hi hj hd he
  have hc := cleared n i d a b (by omega) (by omega) hb.le he
  by_cases heq : d = a+b
  · subst d
    refine v n i a b hn ha hab hi hj hd (fun oa ob =>
      first_offset_odd n i a b (by omega) oa ob he) ?_ ?_ ?_
    · intro p hp hv hl
      have h := large_prime_offset n i a b p hi ha (by omega) hp hv hl he
      exact ⟨h.1, h.2.1, fun hq =>
        two_offset_exclusion n i a b p hi ha (by omega) hp hv hl hq he, h.2.2⟩
    · intro p hp hdiv hu ht hx hpa hpb
      let _ : Fact p.Prime := ⟨hp⟩
      exact balanced_test n i a b p (by omega) ha (by omega) hdiv hu ht hx hpa hpb he
    · simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using hc
  · refine u n i d a b hn ha hab hb hi hj hd heq ?_ ?_
      (fun h q hh hq => shift_test n i d a b h q (by omega) (by omega) hb.le hh hq he) hc
    · intro p hp hv hu oa ob od
      let _ : Fact p.Prime := ⟨hp⟩
      have E := odd_discriminant n i d a b p (by omega) (by omega) hb.le
        (by omega) hv hu oa ob od he
      exact ⟨_, E.symm.trans (pow_two _)⟩
    · intro p t hp hv hl h4 ht hta htb htd
      exact unequal_family_exclusion n i d a b p t ht hta htb htd (by omega) hp hv hl h4 he

end OMA.R_oeis_a394957_R1_H2_R2_H2_R3
