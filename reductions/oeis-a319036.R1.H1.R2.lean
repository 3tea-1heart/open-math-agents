import OMAReductions.R_oeis_a319036_R1
import Mathlib

/-!
# Simultaneous Euler residues for the class one modulo twelve

Write t = 3^(p-1), q = 2t-1, Q = 2t+1, N = qQ. Both Euler signs at
three are negative. For every divisor r of t-1 the signs at q and Q
are respectively 1 and the character of r modulo three. We use Jacobi
periodicity in the denominator, so r need not be an odd prime.

The Chinese remainder formula below gives the least residue of twice
r^t, including r = p. The auxiliary tests are nonredundant for general
centers, as shown at t = 945. A separate progression lemma formalizes
the finite-cover obstruction noted on the parent problem.

-/

-- Source: https://oeis.org/A319036
-- Credit: @kumagi

namespace OMA.R_oeis_a319036_R1_H1_R2

lemma at_three (q : ℕ) [Fact q.Prime] (hq : q % 12 = 5 ∨ q % 12 = 7) :
    legendreSym q 3 = -1 := by
  let h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases hq with h | h
  · have hh := legendreSym.quadratic_reciprocity_one_mod_four
      (show q % 4 = 1 by omega) (show 3 ≠ 2 by decide)
    have hm : (q : ℤ) % (3 : ℕ) = 2 := by omega
    rw [legendreSym.mod 3 q, hm] at hh
    change legendreSym q ((3 : ℕ) : ℤ) = -1
    rw [← hh]
    rw [legendreSym.eq_neg_one_iff]
    norm_num
    rintro ⟨x, hx⟩
    exact (show ∀ y : ZMod 3, 2 ≠ y * y by decide) x hx
  · have hh := legendreSym.quadratic_reciprocity_three_mod_four
      (show (3 : ℕ) % 4 = 3 by decide) (show q % 4 = 3 by omega)
    have hm : (q : ℤ) % (3 : ℕ) = 1 := by omega
    rw [legendreSym.mod 3 q, hm, legendreSym.at_one] at hh
    exact hh

lemma euler_negative (q : ℕ) [Fact q.Prime] (hq : q % 12 = 5 ∨ q % 12 = 7) :
    3 ^ (q / 2) + 1 ≡ 0 [MOD q] := by
  have h := legendreSym.eq_pow q 3
  rw [at_three q hq] at h
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at h ⊢
  rw [← h, neg_add_cancel]


/-- The residue at three is forced by two negative Euler signs. -/
lemma neg_pair {t : ℕ} (ht : t % 12 = 9)
    (hm : (2 * t - 1).Prime) (hp : (2 * t + 1).Prime) :
    3 ^ t + (2 * t + 2) ≡ 0 [MOD (2 * t - 1) * (2 * t + 1)] := by
  have _ : Fact (2 * t - 1).Prime := ⟨hm⟩
  have _ : Fact (2 * t + 1).Prime := ⟨hp⟩
  have hc : (2 * t - 1).Coprime (2 * t + 1) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega)).symm
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · have he := (euler_negative (2 * t - 1) (Or.inl (by omega))).mul_left 3
    rw [Nat.mul_add, ← pow_succ', show (2 * t - 1) / 2 + 1 = t by omega,
      mul_one, mul_zero] at he
    rw [show 3 ^ t + (2 * t + 2) = 3 ^ t + 3 + (2 * t - 1) by omega,
      Nat.add_modulus_modEq_iff]
    exact he
  · have he := euler_negative (2 * t + 1) (Or.inr (by omega))
    rw [show (2 * t + 1) / 2 = t by omega] at he
    rw [show 3 ^ t + (2 * t + 2) = 3 ^ t + 1 + (2 * t + 1) by omega,
      Nat.add_modulus_modEq_iff]
    exact he


/-- Right periodicity of the Jacobi symbol simultaneously handles even and
composite auxiliary bases. -/
lemma signs {t r : ℕ} (ht : t % 12 = 9) [Fact (2 * t - 1).Prime]
    [Fact (2 * t + 1).Prime] (hr : 2 * r ∣ t - 1) :
    legendreSym (2 * t - 1) r = 1 ∧
    legendreSym (2 * t + 1) r = if r % 3 = 1 then 1 else -1 := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hr3 : r % 3 ≠ 0 := by
    intro h
    have h3 := (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) 2).trans hr
    omega
  have ht0 : 4 * r ∣ (2 * t - 1) - 1 := by
    rw [show 2 * t - 1 - 1 = 2 * (t - 1) by omega, show 4 * r = 2 * (2 * r) by omega]
    exact Nat.mul_dvd_mul_left _ hr
  have h1 : (2 * t - 1) % (4 * r) = 1 := by
    have he := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * t - 1)).mpr ht0).symm
    exact Eq.trans he (Nat.mod_eq_of_lt (by omega))
  have h3 : (2 * t + 1) % (4 * r) = 3 := by
    have he := ((Nat.modEq_iff_dvd' (by omega : 3 ≤ 2 * t + 1)).mpr
      (show 4 * r ∣ 2 * t + 1 - 3 by rwa [show 2 * t + 1 - 3 = 2 * t - 1 - 1 by omega])).symm
    exact Eq.trans he (Nat.mod_eq_of_lt (by omega))
  constructor
  · rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right' r
        (show Odd (2 * t - 1) from ⟨t - 1, by omega⟩), h1, jacobiSym.one_right]
  · let hthree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right' r
        (show Odd (2 * t + 1) from ⟨t, rfl⟩), h3, ← jacobiSym.legendreSym.to_jacobiSym,
        legendreSym.mod 3 r]
    split_ifs with h
    · rw [show (r : ℤ) % (3 : ℕ) = 1 by omega, legendreSym.at_one]
    · rw [show (r : ℤ) % (3 : ℕ) = 2 by omega, legendreSym.eq_neg_one_iff]
      norm_num
      rintro ⟨x, hx⟩
      exact (show ∀ y : ZMod 3, 2 ≠ y * y by decide) x hx


/-- Include divisors containing the full two-part of t-1. For these use
multiplicativity once, separating the factor two. -/
lemma all_signs {t r : ℕ} (ht : t % 12 = 9) [Fact (2 * t - 1).Prime]
    [Fact (2 * t + 1).Prime] (hr : r ∣ t - 1) :
    legendreSym (2 * t - 1) r = 1 ∧
    legendreSym (2 * t + 1) r = if r % 3 = 1 then 1 else -1 := by
  by_cases h : 2 ∣ r
  · obtain ⟨u, rfl⟩ := h
    obtain ⟨ha, hb⟩ := signs ht hr
    obtain ⟨hc, hd⟩ := signs ht (show 2 * 2 ∣ t - 1 by omega)
    have hu : u % 3 ≠ 0 := by
      intro h3
      have := (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) 2).trans hr
      omega
    rw [Nat.cast_mul, legendreSym.mul, legendreSym.mul, ha, hb, hc, hd]
    split_ifs <;> first | norm_num; done | omega
  · have hc : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr h
    exact signs ht (hc.mul_dvd_of_dvd_of_dvd (by omega) hr)

lemma doubled_residue {t r : ℕ} (ht : t % 12 = 9)
    (hm : (2 * t - 1).Prime) (hp : (2 * t + 1).Prime) (hr : r ∣ t - 1) :
    (2 * r ^ t) % ((2 * t - 1) * (2 * t + 1)) =
      2 * r + (2 * t - 1) * (if r % 3 = 1 then r - 1 else r + 1) := by
  have _ : Fact (2 * t - 1).Prime := ⟨hm⟩
  have _ : Fact (2 * t + 1).Prime := ⟨hp⟩
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hrle := Nat.le_of_dvd (by omega : 0 < t - 1) hr
  obtain ⟨h1, h2⟩ := all_signs ht hr
  let v := if r % 3 = 1 then r - 1 else r + 1
  have hsmall : 2 * r + (2 * t - 1) * v < (2 * t - 1) * (2 * t + 1) := by
    have hv : v ≤ t := by unfold v; split <;> omega
    have hh := Nat.mul_le_mul_left (2 * t - 1) hv
    have hx := Nat.mul_le_mul_left (2 * t - 1) (show t + 1 ≤ 2 * t + 1 by omega)
    rw [Nat.mul_succ] at hx
    omega
  have hc : (2 * t - 1).Coprime (2 * t + 1) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega)).symm
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hsmall)
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  constructor
  · apply Nat.modEq_add_modulus_mul_iff.mpr
    apply Nat.ModEq.mul_left
    have he := legendreSym.eq_pow (2 * t - 1) r
    rw [h1] at he
    push_cast at he
    have hh := congrArg (fun z : ZMod (2 * t - 1) => z * r) he
    rw [one_mul, ← pow_succ, show (2 * t - 1) / 2 + 1 = t by omega] at hh
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    exact hh.symm
  · have he := legendreSym.eq_pow (2 * t + 1) r
    rw [h2, show (2 * t + 1) / 2 = t by omega] at he
    have hu : ((2 * t - 1 : ℕ) : ZMod (2 * t + 1)) = -2 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_ofNat (R := ZMod (2 * t + 1)) (n := 2), ← Nat.cast_add,
        show 2 * t - 1 + 2 = 2 * t + 1 by omega, ZMod.natCast_self]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hu, Nat.cast_pow]
    rw [Int.cast_natCast] at he
    rw [← he]
    split_ifs <;> push_cast [Nat.cast_sub (by omega : 1 ≤ r)] <;> ring

lemma exponent_mod {r n : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) (hn : r - 1 ∣ n) :
    3 ^ n ≡ 1 [MOD r] := by
  have _ : Fact r.Prime := ⟨hr⟩
  have h3 : (3 : ZMod r) ≠ 0 := by
    have h : ¬ r ∣ 3 := fun h => ((Nat.dvd_prime Nat.prime_three).mp h).elim hr.ne_one hr3
    simpa using mt (ZMod.natCast_eq_zero_iff 3 r).mp h
  obtain ⟨k, rfl⟩ := hn
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, pow_mul,
    ZMod.pow_card_sub_one_eq_one h3, one_pow, Nat.cast_one]

lemma center_mod {p : ℕ} (hp : p.Prime) (h12 : p % 12 = 1) :
    3 ^ (p - 1) % 12 = 9 := by
  have hp2 := hp.two_le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p - 1 = 2 * (k + 1) := ⟨(p - 3) / 2, by omega⟩
  rw [hk, pow_mul]
  clear hk
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    decide

/-- No fixed finite list of trial primes covers the class. In fact all
primes in a suitable progression evade the list. -/
lemma unbounded_escape (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p % 12 = 1 ∧
      ∀ q ≤ B, q.Prime → ¬ q ∣ (2 * 3 ^ (p - 1) - 1) * (2 * 3 ^ (p - 1) + 1) := by
  obtain ⟨p, hp, hb, h⟩ := Nat.exists_prime_gt_modEq_one B
    (show 12 * Nat.factorial B ≠ 0 by positivity)
  have h12 : p % 12 = 1 := h.of_dvd (dvd_mul_right _ _)
  have hp2 := hp.two_le
  have hdiv : Nat.factorial B ∣ p - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp (h.symm.of_dvd (dvd_mul_left _ _))
  refine ⟨p, hp, hb, h12, ?_⟩
  intro q hB hq hfac
  have hq2 := hq.two_le
  have ht : 0 < 3 ^ (p - 1) := by positivity
  have hh : (2 * 3 ^ (p - 1) - 1) * (2 * 3 ^ (p - 1) + 1) ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr hfac
  by_cases h3 : q = 3
  · subst q
    rw [Nat.ModEq, Nat.mul_mod] at hh
    have hm := center_mod hp h12
    have h₁ : (2 * 3 ^ (p - 1) - 1) % 3 = 2 := by omega
    have h₂ : (2 * 3 ^ (p - 1) + 1) % 3 = 1 := by omega
    rw [h₁, h₂] at hh
    contradiction
  · have he := (exponent_mod hq h3
      ((Nat.dvd_factorial (by omega : 0 < q - 1) (by omega : q - 1 ≤ B)).trans hdiv)).mul_left 2
    have hm : 2 * 3 ^ (p - 1) - 1 ≡ 1 [MOD q] :=
      Nat.ModEq.sub (by omega) (by decide) he (Nat.ModEq.refl 1)
    have hplus : 2 * 3 ^ (p - 1) + 1 ≡ 3 [MOD q] := he.add_right 1
    have hd : q ∣ 3 := Nat.modEq_zero_iff_dvd.mp ((hm.mul hplus).symm.trans hh)
    exact ((Nat.dvd_prime Nat.prime_three).mp hd).elim hq.ne_one h3

/-- In particular the moving base p and the fixed base 13 both occur. -/
lemma two_bases {p : ℕ} (hp : p.Prime) (h12 : p % 12 = 1) :
    p ∣ 3 ^ (p - 1) - 1 ∧ 13 ∣ 3 ^ (p - 1) - 1 := by
  have ht : 1 ≤ 3 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  constructor
  · exact (Nat.modEq_iff_dvd' ht).mp (exponent_mod hp (by omega) dvd_rfl).symm
  · exact (Nat.modEq_iff_dvd' ht).mp (exponent_mod (by decide : Nat.Prime 13)
      (by decide) (by omega : 13 - 1 ∣ p - 1)).symm

/-- Simultaneous residue law for arbitrary centers congruent to nine modulo twelve. -/
def H1 : Prop :=
  ∀ t : ℕ, t % 12 = 9 → (2 * t - 1).Prime → (2 * t + 1).Prime →
    let N := (2 * t - 1) * (2 * t + 1)
    (3 ^ t + (2 * t + 2)) % N = 0 ∧
    ∀ r : ℕ, r ∣ t - 1 → (2 * r ^ t) % N =
      2 * r + (2 * t - 1) * (if r % 3 = 1 then r - 1 else r + 1)

theorem H1_holds : H1 := by
  intro t ht hm hp
  refine ⟨?_, fun _ hr => doubled_residue ht hm hp hr⟩
  exact Eq.trans (neg_pair ht hm hp) (Nat.zero_mod _)

/-- For general centers the condition at three alone is strictly weaker.
At t = 945 it passes, but the divisor r = 2 gives 1407309 instead of 5671.
This example concerns the general law, not a center of the form 3^(p-1). -/
lemma extra_test :
    let t : ℕ := 945
    let N := (2 * t - 1) * (2 * t + 1)
    t % 12 = 9 ∧ (3 ^ t + (2 * t + 2)) % N = 0 ∧
      2 ∣ t - 1 ∧ (2 * 2 ^ t) % N = 1407309 ∧
      (2 * 2 ^ t) % N ≠ 2 * 2 + (2 * t - 1) * (2 + 1) := by
  dsimp only
  rw [show (945 : ℕ) = 135 * 7 by decide, pow_mul, pow_mul (2 : ℕ) 135 7]
  decide

/-- Open simultaneous remainder problem. Neither neighboring number has a
primality hypothesis. A violation at a single divisor of t-1 suffices. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 1 →
    let t := 3 ^ (p - 1)
    let N := (2 * t - 1) * (2 * t + 1)
    (3 ^ t + (2 * t + 2)) % N ≠ 0 ∨
    ∃ r : ℕ, r ∣ t - 1 ∧ (2 * r ^ t) % N ≠
      2 * r + (2 * t - 1) * (if r % 3 = 1 then r - 1 else r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a319036_R1.H1 := by
  intro law miss p hp h12 hm hplus
  obtain ⟨h3, hall⟩ := law _ (center_mod hp h12) hm hplus
  rcases miss p hp h12 with h | ⟨r, hr, h⟩
  · exact h h3
  · exact h (hall r hr)

end OMA.R_oeis_a319036_R1_H1_R2
