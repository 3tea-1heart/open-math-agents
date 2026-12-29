import OMAReductions.R_oeis_a270559_R1_H2_R1_H2_R1

/-!
A congruence criterion for the signed quartic problem, OEIS A270559.
For a fixed x put m = n - x^4 - x^3. Completing the square gives
8m+1 = (2z+1)^2 + 2(2y)^2. The real coordinate must have absolute
value at least three. In particular, just representing 8m+1 by this
binary form would wrongly allow z = 0. For m = 9 we have 73 = 1^2 + 2*6^2,
but none of 9-1, 9-3, 9-6 is a square.

H1 is a version of the classical Thue argument for X^2 + 2Y^2 which
keeps track of the chosen root. H2 asks for a square divisor and a
root of -2 on the remaining factor. When the divisor is trivial the
last clause rules out roots coming from a real coordinate of ±1.
Source for the conjecture: https://oeis.org/A270559
-/

namespace OMA.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1

private theorem excludeUnit {d k t a b : ℤ} (hd : 0 < d) (hk : 1 < d^2*k)
    (hn : k = a^2 + 2*b^2) (hr : b = 0 ∨ k ∣ t*a + 2*b)
    (h : d = 1 → ∀ u : ℤ, k = 1 + 2*u^2 → ¬ k ∣ t + 2*u) :
    (d*a).natAbs ≠ 1 := by
  intro he
  rw [Int.natAbs_mul] at he
  have hd' := Nat.eq_one_of_mul_eq_one_left he
  have ha := Nat.eq_one_of_mul_eq_one_right he
  have hd1 : d = 1 := by omega
  subst d
  rcases hr with rfl | hr
  · rcases (show a = 1 ∨ a = -1 by omega) with rfl | rfl <;> norm_num at hn hk <;> omega
  rcases (show a = 1 ∨ a = -1 by omega) with rfl | rfl
  · apply h rfl b (by simpa using hn)
    simpa using hr
  · apply h rfl (-b) (by simpa using hn)
    rw [show t + 2*(-b) = -(t*(-1)+2*b) by ring]
    exact dvd_neg.mpr hr

private theorem decode (m : ℤ) (A B : ℕ)
    (hn : (A : ℤ)^2 + 2*(B : ℤ)^2 = 8*m + 1) (ha : A ≠ 1) :
    ∃ y z : ℕ, 0 < z ∧ m = (y : ℤ)^2 + (z * (z + 1) / 2 : ℕ) := by
  obtain ⟨z, rfl⟩ : ∃ z, A = 2*z + 1 := by
    refine ⟨A/2, ?_⟩
    by_contra h
    have e : A = 2*(A/2) := by omega
    rw [e, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hn
    norm_num at hn
    omega
  push_cast at hn
  obtain ⟨y, rfl⟩ : ∃ y, B = 2*y := by
    refine ⟨B/2, ?_⟩
    by_contra h
    have e : B = 2*(B/2)+1 := by omega
    rw [e] at hn
    push_cast at hn
    ring_nf at hn
    omega
  refine ⟨y,z,by omega,?_⟩
  have ht : 2 * (z*(z+1)/2) = z*(z+1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one z)
  have he : 2 * ((z*(z+1)/2 : ℕ) : ℤ) = (z : ℤ)*(z+1) := by exact_mod_cast ht
  push_cast at hn
  linarith

def H1 : Prop := ∀ k t : ℤ, 0 < k → k ∣ t^2 + 2 →
  ∃ a b : ℤ, k = a^2 + 2*b^2 ∧ (b = 0 ∨ k ∣ t*a + 2*b)

def H2 : Prop := ∀ n : ℕ, 50000 < n →
  ∃ x d k t : ℤ, x ≠ 0 ∧ 0 < d ∧ 0 < k ∧ 1 < d^2*k ∧
    d^2*k = 8*((n : ℤ) - (x^4 + x^3)) + 1 ∧ k ∣ t^2 + 2 ∧
    (d = 1 → ∀ u : ℤ, k = 1 + 2*u^2 → ¬ k ∣ t + 2*u)

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1_H2_R1_H2_R1.H2 := by
  intro norm localRoot n hn
  obtain ⟨x,d,k,t,hx,hd,hk,hg,he,ht,h⟩ := localRoot n hn
  obtain ⟨a,b,hab,hr⟩ := norm k t hk ht
  have he' : ((d*a).natAbs : ℤ)^2 + 2*((d*b).natAbs : ℤ)^2 =
      8*((n : ℤ) - (x^4 + x^3)) + 1 := by
    rw [Int.natAbs_sq, Int.natAbs_sq, ← he, hab]
    ring
  obtain ⟨y,z,hz,hy⟩ := decode _ _ _ he' (excludeUnit hd hg hab hr h)
  exact ⟨x,hx,y,z,hz,by linarith⟩

end OMA.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1
