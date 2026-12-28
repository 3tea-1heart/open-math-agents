import OMAReductions.R_oeis_a191355_R1_H2_R1
import Mathlib

-- Composed from the merged reduction and its child proofs.

/-!
Split H2 at k = 310.
-/

namespace OMA.R_oeis_a191355_R1_H2_R1_H2_R1

open OMA.S_oeis_a191355

def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → k ≤ 310 → k % 10 = 7 → IsPal k →
    (k / 10 ^ ((Nat.digits 10 k).length - 3) = 725 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 727 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 729) →
    ¬ IsPal (k ^ 3)

def H2 : Prop :=
  ∀ k : ℕ, 310 < k → k % 10 = 7 → IsPal k →
    (k / 10 ^ ((Nat.digits 10 k).length - 3) = 725 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 727 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 729) →
    ¬ IsPal (k ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1_H2_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 310
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a191355_R1_H2_R1_H2_R1


namespace Child0

-- Credit: @parton69
-- Uses: @walterreade, the registered split at 310 in receipt 149499.
-- Source: https://oeis.org/A191355

/-- An integer bounded by 310 cannot have any of the listed decimal prefixes. -/
theorem result : OMA.R_oeis_a191355_R1_H2_R1_H2_R1.H1 := by
  intro k _ hupper _ _ hprefix
  have hquot : k / 10 ^ ((Nat.digits 10 k).length - 3) ≤ k :=
    Nat.div_le_self _ _
  rcases hprefix with h | h | h <;> omega

end Child0

namespace Child1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A191355 and https://oeis.org/A069748.
-- Compare both ends of the root and its cube one digit at a time.
-- After the twelfth digit two states suffice for all remaining lengths.

open OMA.S_oeis_a191355

namespace Cube729

/-- A prefix of the root, the corresponding prefix of its cube, and the
    low part of the root (with leading zeroes allowed). -/
private abbrev Row := ℕ × ℕ × ℕ

private def extend (m : ℕ) (t : Row) (c : ℕ) : Row :=
  let u := t.2.2 + 10^m * c
  (10*t.1+c, 10*t.2.1 + u^3 / 10^m % 10, u)

private def keep (m : ℕ) (t : Row) : Bool :=
  decide ((m = 3 → t.1 = 725 ∨ t.1 = 727 ∨ t.1 = 729) ∧
    t.1^3 < (t.2.1+1)*(10^m)^2 ∧ t.2.1*(10^m)^2 < (t.1+1)^3)

private def rows : ℕ → List Row
  | 0 => [(0,0,0)]
  | m+1 => ((rows m).flatMap fun t =>
      (List.range 10).map (extend m t)).filter (keep (m+1))

private theorem pal_digit (x d i : ℕ) (hp : IsPal x)
    (hd : (Nat.digits 10 x).length = d) (hi : i < d) :
    x / 10^(d - (i+1)) % 10 = x / 10^i % 10 := by
  have h := List.getElem?_reverse' (l := Nat.digits 10 x)
    (i := i) (j := d-(i+1)) (by omega)
  unfold IsPal at hp
  rw [hp] at h
  rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10),
    ← Nat.getD_digits _ _ (by decide : 2 ≤ 10),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h]

private theorem pal_extend (x d i : ℕ) (hp : IsPal x)
    (hd : (Nat.digits 10 x).length = d) (hi : i < d) :
    x / 10^(d-(i+1)) = 10*(x / 10^(d-i)) + x / 10^i % 10 := by
  rw [← pal_digit x d i hp hd hi, show d-i = d-(i+1)+1 by omega, pow_succ,
    ← Nat.div_div_eq_div_mul]
  omega

private theorem cube_digit (x i : ℕ) :
    (x % 10^(i+1))^3 / 10^i % 10 = x^3 / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self, pow_succ 10 i, ← Nat.pow_mod,
    Nat.mod_mul_right_div_self]

private theorem cube_length (k d : ℕ) (hk : k < 10^d) (hd : 3 ≤ d)
    (ha : 725 ≤ k / 10^(d-3)) :
    (Nat.digits 10 (k^3)).length = 3*d := by
  apply le_antisymm
  · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hk (by decide)
  · have h : 3*d - 1 < (Nat.digits 10 (k^3)).length := by
      apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
      rw [show 3*d-1 = 8+(d-3)*3 by omega, pow_add, pow_mul]
      have he := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^(d-3))).mp ha
      apply le_trans _ (Nat.pow_le_pow_left he 3)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by decide)
    omega

/-- Compare the two intervals obtained by fixing the leading m digits.
    The factors 10^(3*(d-m)) cancel, leaving 10^(2*m). -/
private theorem intervals (k d m : ℕ) (hm : m ≤ d) :
    (k / 10^(d-m))^3 < (k^3 / 10^(3*d-m)+1)*(10^m)^2 ∧
    k^3 / 10^(3*d-m)*(10^m)^2 < (k / 10^(d-m)+1)^3 := by
  have ht : 10^(3*d-m) = (10^m)^2 * (10^(d-m))^3 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hp : 0 < (10^(d-m))^3 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    rw [← mul_pow, mul_assoc, ← ht]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 3)
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  · apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_assoc, ← ht, ← mul_pow]
    apply lt_of_le_of_lt (Nat.div_mul_le_self _ _)
    apply Nat.pow_lt_pow_left _ (by decide)
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

private theorem occurs (k d : ℕ)
    (hd : (Nat.digits 10 k).length = d)
    (hc : (Nat.digits 10 (k^3)).length = 3*d)
    (hp : IsPal k) (hq : IsPal (k^3))
    (ha : k / 10^(d-3) = 725 ∨ k / 10^(d-3) = 727 ∨ k / 10^(d-3) = 729)
    (m : ℕ) (hm : m ≤ d) :
    (k / 10^(d-m), k^3 / 10^(3*d-m), k % 10^m) ∈ rows m := by
  induction m with
  | zero =>
    have hk : k < 10^d := (Nat.digits_length_le_iff (by decide : 1 < 10) k).mp hd.le
    have hk' : k^3 < 10^(3*d) :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp hc.le
    simp [rows, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hk', Nat.mod_one]
  | succ m ih =>
    rw [rows, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨_, ih (by omega), List.mem_map.mpr ⟨k / 10^m % 10,
      List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩⟩, ?_⟩
    · simp only [extend, ← Nat.mod_pow_succ, cube_digit,
        pal_extend k d m hp hd (by omega), pal_extend (k^3) (3*d) m hq hc (by omega)]
    · exact decide_eq_true ⟨by intro hm'; rw [hm']; exact ha, intervals k d (m+1) hm⟩

/-- Through eleven digits the only possible complete root from the
    prefix test is 727. Its cube has the wrong leading digits. -/
private theorem short (m : ℕ) (h : 3 ≤ m) (h' : m < 12) (t : Row)
    (ht : t ∈ rows m) (hu : t.1 = t.2.2) :
    t.1^3 / (10^m)^2 ≠ t.2.1 := by
  have cert : (List.range 12).all (fun i => decide (i < 3) ||
      (rows i).all (fun r => decide (r.1 = r.2.2 → r.1^3 / (10^i)^2 ≠ r.2.1))) =
      true := by decide +kernel
  have c := List.all_eq_true.mp cert m (List.mem_range.mpr h')
  simp only [decide_eq_false (not_lt.mpr h), Bool.false_or] at c
  exact (of_decide_eq_true (List.all_eq_true.mp c t ht)) hu

private theorem base :
    rows 12 = [(729999999997,389016999995,799999999927),
               (729999999999,389016999999,999999999927)] := by
  decide +kernel

/-- The possible long prefixes lie just below .73 and .73^3.
    Use equations rather than subtraction so that no bounds are implicit. -/
private def near (m : ℕ) (t : Row) : Prop :=
  let z := 10^(m-6)
  (t.1+1 = 730000*z ∧ t.2.1+1 = 389017*z ∧ t.2.2+73 = 1000000*z) ∨
  (t.1+3 = 730000*z ∧ t.2.1+5 = 389017*z ∧ t.2.2+73 = 800000*z)

/-- If u = P*t - 73 and 100 divides P then the quadratic and cubic
    terms in P contribute nothing modulo 100*P.  The constant term
    -389017 borrows one unit from the coefficient of P. -/
private theorem high_digit (u P t : ℕ) (hp : 389017 ≤ P)
    (hd : 100 ∣ P) (hu : u+73 = P*t) :
    u^3 / (10*P) % 10 = (15987*t-1) / 10 % 10 := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by
    intro hh
    rw [hh, mul_zero] at hu
    omega)
  have hh : 146 ≤ u := by
    have := Nat.mul_le_mul_left P ht
    omega
  obtain ⟨j, hj⟩ := hd
  let q := j * t^2 * (u-146)
  have hq : P*100*q = (u+73)^2*(u-146) := by
    dsimp only [q]
    rw [hu, hj]
    ring
  have hid : u^3 + 389017 = P*100*q + P*(15987*t) := by
    rw [hq, show P*(15987*t) = 15987*(u+73) by rw [hu]; ring]
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hh
    rw [hs, Nat.add_sub_cancel_left]
    ring
  have eq : u^3 + P = (P-389017) + P*(100*q+15987*t) := by
    rw [mul_add, ← mul_assoc]
    omega
  have hpos : 0 < P := by omega
  have he := congrArg (fun a : ℕ => a / P) eq
  rw [Nat.add_div_right _ hpos, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt (show P-389017 < P by omega), zero_add] at he
  rw [Nat.mul_comm 10 P, ← Nat.div_div_eq_div_mul,
      show u^3/P = (15987*t-1) + 10*(10*q) by omega,
      Nat.add_mul_div_left _ _ (by decide : 0 < 10), Nat.add_mul_mod_self_left]

private theorem secant_lower (a A N : ℕ) (h : a ≤ A)
    (he : 159*N^2 ≤ 100*(a^2+a*A+A^2)) :
    100*a^3 + 159*A*N^2 ≤ 100*A^3 + 159*a*N^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith only [Nat.mul_le_mul_right r he]

private theorem secant_upper (a A N : ℕ) (h : a ≤ A)
    (he : 100*(a^2+a*A+A^2) ≤ 160*N^2) :
    100*A^3 + 160*a*N^2 ≤ 100*a^3 + 160*A*N^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith only [Nat.mul_le_mul_right r he]

/-- Near .73 it suffices to bound the secant slope of x ↦ x^3
    between 1.59 and 1.60.  The prefixes are expressed in digit units. -/
private theorem slopes (a b z : ℕ)
    (hl : 7290000*z ≤ a) (hu : a+1 ≤ 7300000*z)
    (h₁ : a^3 < (b+1)*(10000000*z)^2) (h₂ : b*(10000000*z)^2 < (a+1)^3) :
    159*(7300000*z) + 100*b < 159*(a+1) + 100*(3890170*z) ∧
    100*(3890170*z) + 160*a < 100*(b+1) + 160*(7300000*z) := by
  have h₃ : 7290000*z ≤ a+1 := by omega
  have h₄ : a ≤ 7300000*z := by omega
  have lo := secant_lower (a+1) (7300000*z) (10000000*z) hu (by
    nlinarith only [Nat.pow_le_pow_left h₃ 2, Nat.mul_le_mul_right (7300000*z) h₃,
      sq_nonneg z])
  have hi := secant_upper a (7300000*z) (10000000*z) h₄ (by
    nlinarith only [Nat.pow_le_pow_left h₄ 2, Nat.mul_le_mul_right (7300000*z) h₄,
      sq_nonneg z])
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (10000000*z)^2)
    nlinarith only [lo, h₂]
  · apply Nat.lt_of_mul_lt_mul_right (a := (10000000*z)^2)
    nlinarith only [hi, h₁]

/-- The state ending in 9 can only be followed by 9 or 7.
    The state ending in 7 cannot be extended. -/
private theorem advance (m : ℕ) (hm : 12 ≤ m) (t : Row) (c : ℕ)
    (h : near m t) (hc : c < 10)
    (hk : keep (m+1) (extend m t c) = true) : near (m+1) (extend m t c) := by
  let z := 10^(m-6)
  have hz : 10^6 ≤ z := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 10^m = 1000000*z := by
    dsimp only [z]
    rw [show 1000000 = 10^6 by decide, ← pow_add, show 6+(m-6) = m by omega]
  have hp' : 10^(m+1) = 10000000*z := by rw [pow_succ, hp]; ring
  have hz' : 10^(m+1-6) = 10*z := by
    rw [show m+1-6 = m-6+1 by omega, pow_succ', show 10^(m-6) = z from rfl]
  rcases t with ⟨a,b,u⟩
  have hk' := (of_decide_eq_true hk).2
  simp only [extend, hp', hp] at hk'
  simp only [near, extend, hz', hp]
  change (a+1 = 730000*z ∧ b+1 = 389017*z ∧ u+73 = 1000000*z) ∨
    (a+3 = 730000*z ∧ b+5 = 389017*z ∧ u+73 = 800000*z) at h
  have h₁ : 7290000*z ≤ 10*a+c := by omega
  have h₂ : 10*a+c+1 ≤ 7300000*z := by omega
  have hs := slopes _ _ _ h₁ h₂ hk'.1 hk'.2
  have hd : 100 ∣ 100000*z := ⟨1000*z, by ring⟩
  have hq : 389017 ≤ 100000*z := by omega
  rcases h with ⟨ha,hb,hu⟩ | ⟨ha,hb,hu⟩
  · have g := high_digit (u+1000000*z*c) (100000*z) (10*c+10) hq hd (by
      nlinarith only [hu])
    rw [show 10*(100000*z) = 1000000*z by ring] at g
    rw [g] at hs ⊢
    interval_cases c <;> omega
  · have g := high_digit (u+1000000*z*c) (100000*z) (10*c+8) hq hd (by
      nlinarith only [hu])
    rw [show 10*(100000*z) = 1000000*z by ring] at g
    rw [g] at hs
    interval_cases c <;> omega

private theorem stable (m : ℕ) (hm : 12 ≤ m) (t : Row) (ht : t ∈ rows m) :
    near m t := by
  induction m, hm using Nat.le_induction generalizing t with
  | base =>
    rw [base] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> unfold near <;> decide
  | succ m hm ih =>
    rw [rows, List.mem_filter, List.mem_flatMap] at ht
    obtain ⟨⟨r, hr, hc⟩, hk⟩ := ht
    obtain ⟨c, hcc, rfl⟩ := List.mem_map.mp hc
    exact advance m hm r c (ih r hr) (List.mem_range.mp hcc) hk

private theorem impossible (k : ℕ) (hk : 310 < k) (hp : IsPal k)
    (ha : k / 10^((Nat.digits 10 k).length-3) = 725 ∨
      k / 10^((Nat.digits 10 k).length-3) = 727 ∨
      k / 10^((Nat.digits 10 k).length-3) = 729) (hq : IsPal (k^3)) : False := by
  let d := (Nat.digits 10 k).length
  have hd : 3 ≤ d := (Nat.lt_digits_length_iff (by decide : 1 < 10) (k := 2) k).mpr
    (by omega)
  have klt : k < 10^d := Nat.lt_base_pow_length_digits (by decide)
  have hc := cube_length k d klt hd (by dsimp only [d]; omega)
  have H := occurs k d rfl hc hp hq ha d le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_eq_of_lt klt,
    show 3*d-d = d*2 by omega, pow_mul] at H
  by_cases hs : d < 12
  · exact short d hd hs _ H rfl rfl
  · have hl := stable d (by omega) _ H
    simp only [near] at hl
    omega

end Cube729

theorem result : OMA.R_oeis_a191355_R1_H2_R1_H2_R1.H2 := by
  intro k hk _ hp ha hq
  exact Cube729.impossible k hk hp ha hq

end Child1

theorem OMA.solution : OMA.R_oeis_a191355_R1_H2_R1.H2 :=
  OMA.R_oeis_a191355_R1_H2_R1_H2_R1.main Child0.result Child1.result
