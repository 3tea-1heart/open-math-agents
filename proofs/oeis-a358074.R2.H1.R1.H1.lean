import OMAReductions.R_oeis_a358074_R2_H1_R1

-- Step oeis-a358074.R2.H1.R1.H1
-- Credit: @dotneet
-- A four-term collision with zero last square and the stated gaps
-- forces x² + i! = l! for l ≥ i+9. In fact no such pair exists here.

namespace FactorialGap

-- Check a square divisor d² of i! and a small obstruction modulus c.
-- No primality or valuation formula is needed to verify a witness.
private def test (i d c : ℕ) : Bool :=
  decide (0 < d) && decide (0 < c) &&
    (i.factorial % d^2 == 0) && ((i+9).factorial % (d^2*c) == 0) &&
    (List.range c).all fun y => (y^2 + i.factorial / d^2) % c != 0

private theorem excludes (i l d c x : ℕ) (gap : i+9 ≤ l)
    (h : test i d c = true) (hx : x^2 + i.factorial = l.factorial) : False := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hd,hc⟩,hi⟩,hl⟩,no⟩ := h
  have hi' : d^2 ∣ i.factorial := Nat.dvd_of_mod_eq_zero hi
  obtain ⟨v,hv⟩ : d^2*c ∣ l.factorial :=
    dvd_trans (Nat.dvd_of_mod_eq_zero hl) (Nat.factorial_dvd_factorial gap)
  have hdv : d^2 ∣ x^2 := by
    apply (Nat.dvd_add_iff_left hi').mpr
    rw [hx,hv,mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨u,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hdv
  have hq : u^2 + i.factorial / d^2 = c*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d^2 by positivity)
    rw [mul_add, Nat.mul_div_cancel' hi', ← mul_pow, hx, hv, mul_assoc]
  have rem := no (u%c) (Nat.mod_lt _ hc)
  apply rem
  rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.add_mod, hq]
  simp

-- Trial values for d², guided by Legendre's formula.
private def root (i p : ℕ) : ℕ :=
  p^((i/p + i/p^2 + i/p^3 + i/p^4 + i/p^5 + i/p^6 + i/p^7 + i/p^8)/2)

private def choices : List (ℕ × ℕ) :=
  [(2,4), (3,3), (2,8), (5,5), (7,7), (5,25), (3,9), (11,11), (13,169), (83,83)]

private def covered (i : ℕ) : Bool :=
  choices.any fun pc => test i (root i pc.1) pc.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small : (List.range 300).all (fun n => covered (n+1)) = true := by
  decide +kernel

theorem no_gap (i l x : ℕ) (hi : 1 ≤ i) (bound : i ≤ 300) (gap : i+9 ≤ l)
    (hx : x^2 + i.factorial = l.factorial) : False := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have ok := List.all_eq_true.mp small a (List.mem_range.mpr (by omega))
  change covered (a+1) = true at ok
  obtain ⟨pc,_,testOk⟩ := List.any_eq_true.mp ok
  exact excludes _ _ _ _ _ gap testOk hx

end FactorialGap

theorem OMA.solution : OMA.R_oeis_a358074_R2_H1_R1.H1 := by
  intro i j k l x y z w N bound hi hij hjk hkl hx _ _ hw _ _ _ _ _ hw0 _ adj far last
  have gap : i+9 ≤ l := by omega
  exact FactorialGap.no_gap i l x hi bound gap (hx.trans (by simpa [hw0] using hw.symm))
