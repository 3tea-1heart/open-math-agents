import OMAReductions.R_oeis_a062730_R3_H1_R1

-- Step oeis-a062730.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a062730.R3.H1.R1
-- Credit: @PythonProgrammer77
-- The gap bound and cross-products identity are from @yuka30240, R3.
open OMA.R_oeis_a062730_R3

namespace PascalSpacing

/- For spacing four, write w = (r - 2j)^2 - r. On clearing the
denominators of the ratios, the polynomial below must vanish.
For r ≥ 34 the sign changes strictly between w = 12 and w = 13. -/
private def P (r w : ℤ) :=
  (w-12)*r^4 + (10*w-152)*r^3 + (2*w^2+w-524)*r^2 +
    (2*w^2+36*w-848)*r + w^3-56*w^2+784*w-2304

private lemma noZero (r x : ℤ) (hr : 34 ≤ r) : P r (x^2-r) ≠ 0 := by
  have pos : 0 < r := by omega
  rcases le_or_gt (x^2-r) 12 with le | gt
  · let u := 12-(x^2-r)
    have hu : 0 ≤ u := by unfold u; omega
    have hp : 0 < 2*r^2+2*r-20 := by nlinarith
    have ht : 0 < r^3+7*r^2+4*r-24 := by
      have : 0 < r^3 := by positivity
      nlinarith
    have eq : -P r (x^2-r) =
        u * (u^2 + (2*r^2+2*r-20)*x^2 + (r^4+8*r^3+23*r^2+80*r+112)) +
          32*(r^3+7*r^2+4*r-24) := by unfold P u; ring
    have : 0 < -P r (x^2-r) := by rw [eq]; positivity
    omega
  · let v := x^2-r-13
    have hv : 0 ≤ v := by unfold v; omega
    have hp : 0 < 2*r^2+2*r-17 := by nlinarith
    have ht : 0 < r^4+10*r^3+53*r^2+88*r-165 := by
      have h3 : 0 < r^3 := by positivity
      have h4 : 0 < r^4 := by positivity
      nlinarith
    have hc : 0 < r^4-22*r^3-173*r^2-42*r+621 := by
      have he : r^4-22*r^3-173*r^2-42*r+621 =
          (r-34)*r^3+(12*r-174)*r^2+r*(r-42)+621 := by ring
      have a : 0 ≤ (r-34)*r^3 := mul_nonneg (by omega) (by positivity)
      have b : 0 ≤ (12*r-174)*r^2 := mul_nonneg (by omega) (by positivity)
      nlinarith only [he, a, b, sq_nonneg (r-21)]
    have eq : P r (x^2-r) = v^3 + (2*r^2+2*r-17)*v^2 +
        (r^4+10*r^3+53*r^2+88*r-165)*v + (r^4-22*r^3-173*r^2-42*r+621) := by
      unfold P v
      ring
    have : 0 < P r (x^2-r) := by rw [eq]; positivity
    omega

private def four (z : ℤ) := z * (z-1) * (z-2) * (z-3)

private lemma chooseFour (n : ℕ) (hn : 4 ≤ n) :
    four n = 24 * (n.choose 4 : ℤ) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose n 4
  rw [show Nat.factorial 4 = 24 by decide] at he
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at he
  have e := congrArg (fun t : ℕ => (t : ℤ)) he
  push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n)] at e
  unfold four
  linear_combination e

set_option maxHeartbeats 1500000 in
private lemma identity (r j : ℤ) :
    (r+1)*(r+2)*P r ((r-2*j)^2-r) =
      4*(four j * four (j+4) + four (r-j+4) * four (r-j) -
        2 * four (r-j+4) * four (j+4)) := by
  unfold P four
  ring

set_option maxHeartbeats 5000000 in
private lemma smallRows : ∀ a b : Fin 34, 4 ≤ b.val → b.val+4 ≤ a.val →
    P a.val (((a.val : ℤ)-2*b.val)^2-a.val) ≠ 0 := by decide +kernel

/-- No row bound and no restriction to the increasing side. In any
row of Pascal's triangle, three entries spaced four columns apart
cannot form an arithmetic progression, even across the center. -/
theorem spacingFour {r i j k : ℕ} (a : j-i = 4) (b : k-j = 4) (hk : k ≤ r) :
    2*r.choose j ≠ r.choose i + r.choose k := by
  intro hap
  have ij : i < j := by omega
  have jk : j < k := by omega
  have nz : P r (((r:ℤ)-2*j)^2-r) ≠ 0 := by
    by_cases large : 34 ≤ r
    · exact noZero _ _ (by omega)
    · exact smallRows ⟨r, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have cross := cross_products r i j k ij jk (by omega) hap
  rw [a, b] at cross
  have e := congrArg (fun t : ℕ => (t : ℤ)) cross
  push_cast at e
  have h := identity r j
  rw [show (j:ℤ)+4 = k by omega, show (r:ℤ)-j+4 = ((r-i:ℕ):ℤ) by omega,
    show (r:ℤ)-j = ((r-j:ℕ):ℤ) by omega, chooseFour j (by omega),
    chooseFour k (by omega), chooseFour (r-i) (by omega), chooseFour (r-j) (by omega)] at h
  have ne := mul_ne_zero (show ((r:ℤ)+1)*((r:ℤ)+2) ≠ 0 by positivity)
    nz
  apply ne
  linear_combination h - 2304*e

private def five (z : ℤ) := z * (z-1) * (z-2) * (z-3) * (z-4)

private lemma chooseFive (n : ℕ) (hn : 5 ≤ n) :
    five n = 120 * (n.choose 5 : ℤ) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose n 5
  rw [show Nat.factorial 5 = 120 by decide] at he
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at he
  have e := congrArg (fun t : ℕ => (t : ℤ)) he
  push_cast [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n)] at e
  unfold five
  linear_combination e

/- For spacing five, put u = r-90, y = (r-2j)^2 and z = y-r-18.
Clearing the two denominators gives z*(A+G)-A. The translation by
90 makes A and G polynomials with nonnegative coefficients and
positive constant terms. The identity below is checked symbolically. -/
private def A (u : ℤ) :=
  2240*u^7 + 1446400*u^6 + 400235904*u^5 +
  61522636800*u^4 + 5673728679872*u^3 + 313918267235328*u^2 +
  9648391058357248*u + 127080470555025408

private def G (u y : ℤ) :=
  25*u^8 + 16160*u^7 + 100*u^6*y +
  4478760*u^6 + 54560*u^5*y + 690132416*u^5 +
  110*u^4*y^2 + 12397640*u^4*y + 63894794256*u^4 +
  40160*u^3*y^2 + 1501757696*u^3*y + 3559565865280*u^3 +
  20*u^2*y^3 + 5497016*u^2*y^2 + 102276606624*u^2*y +
  110967610507584*u^2 + 3616*u*y^3 + 334335616*u*y^2 +
  3713127312960*u*y + 1525111976604928*u + y^4 +
  163288*y^3 + 7623923472*y^2 + 56140388362496*y +
  1485695413999616

set_option maxHeartbeats 4000000 in
private lemma fiveIdentity (r j : ℤ) :
    256*(five j * five (j+5) + five (r-j+5)*five (r-j) - 2*five (r-j+5)*five (j+5)) =
    ((r-2*j)^2-r-18)*(A (r-90) + G (r-90) ((r-2*j)^2)) - A (r-90) := by
  unfold five A G
  ring

private lemma fiveLarge (r j : ℤ) (hr : 90 ≤ r) :
    five j * five (j+5) + five (r-j+5)*five (r-j) ≠ 2*five (r-j+5)*five (j+5) := by
  intro h
  have id := fiveIdentity r j
  rw [h, sub_self, mul_zero] at id
  have hu : 0 ≤ r-90 := by omega
  have ha : 0 < A (r-90) := by unfold A; positivity
  have hg : 0 < G (r-90) ((r-2*j)^2) := by unfold G; positivity
  have hab := add_pos ha hg
  rcases le_or_gt ((r-2*j)^2-r-18) 0 with a | a
  · have := mul_nonpos_of_nonpos_of_nonneg a hab.le
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ (r-2*j)^2-r-18 by omega) hab.le
    linarith only [this, hg, id]

set_option maxHeartbeats 10000000 in
private lemma fiveSmall : ∀ a b : Fin 90, 5 ≤ b.val → b.val+5 ≤ a.val →
    let r : ℤ := a.val
    let j : ℤ := b.val
    five j * five (j+5) + five (r-j+5)*five (r-j) ≠
      2*five (r-j+5)*five (j+5) := by decide +kernel

/-- The analogous exclusion at spacing five, anywhere in any row. -/
theorem spacingFive {r i j k : ℕ} (a : j-i = 5) (b : k-j = 5) (hk : k ≤ r) :
    2*r.choose j ≠ r.choose i + r.choose k := by
  intro hap
  have ij : i < j := by omega
  have jk : j < k := by omega
  have cross := cross_products r i j k ij jk (by omega) hap
  rw [a, b] at cross
  have e := congrArg (fun t : ℕ => (t : ℤ)) cross
  push_cast at e
  have h : five j * five (j+5) + five ((r:ℤ)-j+5) * five ((r:ℤ)-j) =
      2 * five ((r:ℤ)-j+5) * five (j+5) := by
    rw [show (j:ℤ)+5 = k by omega, show (r:ℤ)-j+5 = ((r-i:ℕ):ℤ) by omega,
      show (r:ℤ)-j = ((r-j:ℕ):ℤ) by omega, chooseFive j (by omega),
      chooseFive k (by omega), chooseFive (r-i) (by omega), chooseFive (r-j) (by omega)]
    linear_combination -14400*e
  by_cases large : 90 ≤ r
  · exact fiveLarge (r:ℤ) j (by omega) h
  · exact fiveSmall ⟨r, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
/- For larger spacings use d = k-j and u = r-2k. The strict bound
d*(u+d) < k, and the curvature bound (u+2)^2 ≤ r+2, are the two
necessary conditions from R3. We certify just the small products in
the cross-products equation, without computing an entire row. -/
private abbrev prod (k u d : ℕ) :=
  2 * (k+u+2*d).descFactorial d * k.descFactorial d =
    (k-d).descFactorial d * k.descFactorial d +
    (k+u+2*d).descFactorial d * (k+u+d).descFactorial d

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
private lemma table : ∀ a : Fin 10, ∀ b : Fin 21, ∀ c : Fin 257,
    let d := a.val+6
    d*(b.val+d) < c.val → ¬ prod c.val b.val d := by decide +kernel

/-- Through row 512 there is no such progression of any equal spacing
at least four. No extra arithmetic assumptions are needed. -/
theorem through512 {r i j k : ℕ} (h : r ≤ 512) (hk : 2*k ≤ r)
    (hd : 4 ≤ k-j) (eq : j-i = k-j) :
    2*r.choose j ≠ r.choose i + r.choose k := by
  intro hap
  by_cases four : k-j = 4
  · exact spacingFour (eq.trans four) four (by omega) hap
  by_cases five : k-j = 5
  · exact spacingFive (eq.trans five) five (by omega) hap
  have ij : i < j := by omega
  have jk : j < k := by omega
  have inc : r.choose i ≤ r.choose j := by
    have aux (a b : ℕ) (hab : a ≤ b) (hb : 2*b ≤ r) : r.choose a ≤ r.choose b := by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact aux i j ij.le (by omega)
  let d := k-j
  let u := r-2*k
  have gg := right_gap_bound r i j k ij jk hk hap
  have gap : d*(u+d) < k := by
    rw [show u+d = r-j-k by unfold u d; omega]
    exact gg
  have low := (curvature_bounds r i j k ij jk hk hap inc).1 eq.le
  have boundU : u < 21 := by
    change (u+2)^2 ≤ r+2 at low
    by_contra! big
    nlinarith
  have boundD : d < 16 := by
    by_contra! big
    have hx := Nat.mul_le_mul big (show 16 ≤ u+d by omega)
    omega
  have lo : 6 ≤ d := by unfold d; omega
  have test : ¬ prod k u d := by
    have t := table ⟨d-6, by omega⟩ ⟨u, boundU⟩ ⟨k, by omega⟩
    dsimp only at t
    rw [Nat.sub_add_cancel lo] at t
    exact t gap
  have cross := cross_products r i j k ij jk (by omega) hap
  rw [eq, show k-j = d by rfl, show r-i = k+u+2*d by unfold u d; omega,
    show r-j = k+u+d by unfold u d; omega, show j = k-d by unfold d; omega] at cross
  apply test
  unfold prod
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  linear_combination d.factorial^2 * cross

end PascalSpacing

theorem OMA.solution : OMA.R_oeis_a062730_R3_H1_R1.H1 := by
  intro r i j k bound _ _ _ hk hd eq _ _ _ _ _ _ hap
  exact (PascalSpacing.through512 (by omega) hk hd eq hap).elim
