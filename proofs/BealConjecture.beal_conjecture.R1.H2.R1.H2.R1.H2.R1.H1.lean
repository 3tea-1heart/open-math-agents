import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA_Helpers

theorem sq4 (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  rw [Nat.pow_mod]
  have : n % 2 = n % 4 % 2 := by omega
  rw [this]
  have hr := Nat.mod_lt n (by decide : 0 < 4)
  generalize n % 4 = r at *
  interval_cases r <;> decide

theorem sq8 (n : ℕ) (ho : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have hr := Nat.mod_lt n (by decide : 0 < 8)
  have he : n % 8 % 2 = 1 := by omega
  generalize n % 8 = r at *
  interval_cases r <;> first | decide | omega

theorem not5 (n : ℕ) : n ^ 2 % 8 ≠ 5 := by
  rw [Nat.pow_mod]
  have hr := Nat.mod_lt n (by decide : 0 < 8)
  generalize n % 8 = r at *
  interval_cases r <;> decide

theorem not20 (n : ℕ) : n ^ 2 % 32 ≠ 20 := by
  rw [Nat.pow_mod]
  have hr := Nat.mod_lt n (by decide : 0 < 32)
  generalize n % 32 = r at *
  interval_cases r <;> decide

theorem neg_case {x y z : ℕ} (hc : Nat.Coprime x y)
    (h : z ^ 2 + (x ^ 4 + 125 * y ^ 4) = 50 * (x * y) ^ 2) : False := by
  have he : x % 2 = 1 ∧ y % 2 = 1 := by
    have hm : z ^ 2 + (x ^ 2 + y ^ 2) ^ 2 + 124 * y ^ 4 = 52 * (x * y) ^ 2 := by
      linarith only [h]
    have hz := sq4 z
    have hs := sq4 (x ^ 2 + y ^ 2)
    have evenSum : (x ^ 2 + y ^ 2) % 2 = 0 := by omega
    have hx := sq4 x
    have hy := sq4 y
    have hxy : x % 2 = y % 2 := by omega
    have hn : ¬ (2 ∣ x ∧ 2 ∣ y) := fun hxy => by
      have := Nat.eq_one_of_dvd_coprimes hc hxy.1 hxy.2
      omega
    omega
  have hx : x ^ 2 = 1 + 8 * (x ^ 2 / 8) := by have := sq8 x he.1; omega
  have hy : y ^ 2 = 1 + 8 * (y ^ 2 / 8) := by have := sq8 y he.2; omega
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, show y ^ 4 = (y ^ 2) ^ 2 by ring,
    mul_pow, hx, hy] at h
  ring_nf at h
  exact not20 z (by omega)

theorem split_aux {P Q y : ℕ}
    (h : P * Q = 125 * y ^ 4) (hc : Nat.Coprime P Q) (h5 : ¬ 5 ∣ P) :
    ∃ a b : ℕ, y = a * b ∧ P + Q = a ^ 4 + 125 * b ^ 4 ∧
      a.Coprime b ∧ ¬ 5 ∣ a := by
  have hp : Nat.Coprime 125 P :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr h5).pow_left 3
  obtain ⟨r, hr⟩ := hp.dvd_of_dvd_mul_left (show 125 ∣ P * Q from ⟨_, h⟩)
  have he : P * r = y ^ 4 := by
    rw [hr] at h
    linarith
  have hcr := hc.coprime_dvd_right (show r ∣ Q from ⟨125, by rw [hr, mul_comm]⟩)
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcr.gcd_eq_one) he
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcr.symm.gcd_eq_one)
    ((mul_comm r P).trans he)
  rw [ha, hb] at hcr he
  rw [ha] at h5
  refine ⟨a, b, (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp ?_, by rw [ha, hr, hb],
    (hcr.coprime_dvd_left (dvd_pow_self a (by decide : 4 ≠ 0))).coprime_dvd_right
      (dvd_pow_self b (by decide : 4 ≠ 0)), fun hd => h5 (dvd_trans hd (dvd_pow_self a (by decide)))⟩
  rw [mul_pow, he]

theorem split_prod {P Q y : ℕ}
    (h : P * Q = 125 * y ^ 4) (hc : Nat.Coprime (P + Q) y) (h5 : ¬ 5 ∣ P + Q) :
    ∃ a b : ℕ, y = a * b ∧ P + Q = a ^ 4 + 125 * b ^ 4 ∧
      a.Coprime b ∧ ¬ 5 ∣ a := by
  have hpq : Nat.Coprime P Q := by
    by_contra hn
    obtain ⟨q, hq, hp, hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hs := dvd_add hp hq'
    have hqprod : q ∣ 125 * y ^ 4 := h ▸ dvd_mul_of_dvd_left hp Q
    rcases hq.dvd_mul.mp hqprod with hd | hd
    · have hq5 := hq.dvd_of_dvd_pow (show q ∣ 5 ^ 3 from hd)
      have := (Nat.dvd_prime Nat.prime_five).mp hq5
      rcases this with e | e
      · exact hq.ne_one e
      · exact h5 (e ▸ hs)
    · exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hc hs (hq.dvd_of_dvd_pow hd))
  by_cases hp : 5 ∣ P
  · have hn : ¬ 5 ∣ Q := fun hq => h5 (dvd_add hp hq)
    rw [add_comm P Q]
    exact split_aux ((mul_comm Q P).trans h) hpq.symm hn
  exact split_aux h hpq hp

-- The two half-sums have product 125 times a fourth power.
theorem split_diff {T Z y : ℕ}
    (h : T ^ 2 = Z ^ 2 + 500 * y ^ 4) (hc : Nat.Coprime T y) (h5 : ¬ 5 ∣ T) :
    ∃ a b : ℕ, y = a * b ∧ T = a ^ 4 + 125 * b ^ 4 ∧
      a.Coprime b ∧ ¬ 5 ∣ a := by
  have he : T % 2 = Z % 2 := by
    have ht := sq4 T
    have hz := sq4 Z
    omega
  have hle : Z ≤ T := by
    by_contra! hlt
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hlt
    omega
  let P := (T + Z) / 2
  let Q := (T - Z) / 2
  have hp : 2 * P = T + Z := by dsimp [P]; omega
  have hq : 2 * Q + Z = T := by dsimp [Q]; omega
  have hs : P + Q = T := by omega
  have hprod : P * Q = 125 * y ^ 4 := by
    have hh : P = Q + Z := by omega
    rw [← hs, hh] at h
    rw [hh]
    linarith only [h]
  rw [← hs] at hc h5 ⊢
  exact split_prod hprod hc h5

-- Completing the square gives the second factorization, with either sign.
theorem difference {a y Z : ℕ}
    (hc : Nat.Coprime a y) (h5 : ¬ 5 ∣ a)
    (h : a ^ 4 + 2000 * y ^ 4 = Z ^ 2 + 100 * a ^ 2 * y ^ 2) :
    ∃ c d : ℕ, y = c * d ∧ a ^ 2 = c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4 ∧
      c.Coprime d ∧ ¬ 5 ∣ c := by
  obtain ⟨T, ht⟩ : ∃ T : ℕ, a ^ 2 = T + 50 * y ^ 2 ∨ 50 * y ^ 2 = T + a ^ 2 := by
    rcases le_total (50 * y ^ 2) (a ^ 2) with hl | hl
    · exact ⟨a ^ 2 - 50 * y ^ 2, Or.inl (by omega)⟩
    · exact ⟨50 * y ^ 2 - a ^ 2, Or.inr (by omega)⟩
  have he : T ^ 2 = Z ^ 2 + 500 * y ^ 4 := by
    rcases ht with ht | ht
    · have h1 := congrArg (fun n : ℕ => n ^ 2) ht
      have h2 := congrArg (fun n : ℕ => n * y ^ 2) ht
      linarith only [h1, h2, h]
    · have h1 := congrArg (fun n : ℕ => n ^ 2) ht
      have h2 := congrArg (fun n : ℕ => n * a ^ 2) ht
      linarith only [h1, h2, h]
  have hd (q : ℕ) (hqprime : q.Prime) (hq : q ∣ T) (hr : q ∣ 50 * y ^ 2) : q ∣ a := by
    have hh : q ∣ a ^ 2 := by
      rcases ht with ht | ht
      · rw [ht]
        exact dvd_add hq hr
      · rw [ht] at hr
        exact (Nat.dvd_add_right hq).mp hr
    exact hqprime.dvd_of_dvd_pow hh
  have htc : T.Coprime y := by
    by_contra hn
    obtain ⟨q, hq, hqt, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqa := hd q hq hqt (dvd_mul_of_dvd_right (dvd_trans hqy (dvd_pow_self y (by decide))) _)
    exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hc hqa hqy)
  have ht5 : ¬ 5 ∣ T := fun ht' => h5 (hd 5 Nat.prime_five ht'
    (dvd_mul_of_dvd_left (by decide : 5 ∣ 50) _))
  obtain ⟨c, d, hycd, hT, hcd, hc5⟩ := split_diff he htc ht5
  rw [hT, hycd] at ht
  rcases ht with ht | ht
  · exact ⟨c, d, hycd, by linarith only [ht], hcd, hc5⟩
  · exact (neg_case hcd (z := a) (by linarith only [ht])).elim

theorem quartic {x y z : ℕ} (hy : 0 < y) (hc : Nat.Coprime x y) (h5 : ¬ 5 ∣ x)
    (h : z ^ 2 = x ^ 4 + 50 * x ^ 2 * y ^ 2 + 125 * y ^ 4) : False := by
  induction y using Nat.strong_induction_on generalizing x z with
  | h y ih =>
    have ht : Nat.Coprime (x ^ 2 + 25 * y ^ 2) y :=
      (Nat.add_coprime_iff_left (dvd_mul_of_dvd_right
        (dvd_pow_self y (by decide : 2 ≠ 0)) 25)).mpr (hc.pow_left 2)
    have ht5 : ¬ 5 ∣ x ^ 2 + 25 * y ^ 2 := by
      intro hd
      have hr : 5 ∣ 25 * y ^ 2 := dvd_mul_of_dvd_left (by decide : 5 ∣ 25) _
      exact h5 (Nat.prime_five.dvd_of_dvd_pow ((Nat.dvd_add_left hr).mp hd))
    have he : (x ^ 2 + 25 * y ^ 2) ^ 2 = z ^ 2 + 500 * y ^ 4 := by
      rw [h]; ring
    obtain ⟨a, b, hyab, hab, hcop, ha5⟩ := split_diff he ht ht5
    rw [hyab] at hab
    have ha : 0 < a := Nat.pos_of_ne_zero (fun e => ha5 (e ▸ dvd_zero 5))
    have hb : 0 < b := by
      by_contra! h0
      rw [show b = 0 by omega, mul_zero] at hyab
      omega
    have step {A B Z : ℕ} (hB : 0 < B) (hlt : B < y) (hc' : A.Coprime B) (ha' : ¬ 5 ∣ A)
        (he' : A ^ 4 + 2000 * B ^ 4 = Z ^ 2 + 100 * A ^ 2 * B ^ 2) : False := by
      obtain ⟨c, d, hcd, heq, hcp, hc5⟩ := difference hc' ha' he'
      have hd : 0 < d := by
        by_contra! h0
        rw [show d = 0 by omega, mul_zero] at hcd
        omega
      have hle : d ≤ B := Nat.le_of_dvd hB ⟨c, by rw [hcd, mul_comm]⟩
      exact ih d (lt_of_le_of_lt hle hlt) (x := c) (z := A) hd hcp hc5 heq
    -- Use B = b / 2 for even b. For odd b, double a and use B = b.
    by_cases h2 : 2 ∣ b
    · obtain ⟨t, rfl⟩ := h2
      have ht' : 0 < t := by omega
      have hlt : t < y := by
        have hle : 2 * t ≤ y := Nat.le_of_dvd hy ⟨a, by rw [hyab, mul_comm]⟩
        omega
      exact step (A := a) (Z := x) ht' hlt
        (hcop.coprime_dvd_right (dvd_mul_left t 2)) ha5 (by linarith only [hab])
    · have hbo : b % 2 = 1 := by omega
      have ha1 : a ≠ 1 := by
        intro e
        rw [e, one_mul, one_pow] at hab
        have hbs := sq8 b hbo
        have hb4 : b ^ 4 % 8 = 1 := by
          rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Nat.pow_mod, hbs]
        exact not5 x (by omega)
      have ha2 : 2 ≤ a := by omega
      have hlt : b < y := by
        have := Nat.mul_le_mul_right b ha2
        omega
      have hcop' : Nat.Coprime (2 * a) b :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2).mul_left hcop
      have h5' : ¬ 5 ∣ 2 * a :=
        fun e => ha5 ((Nat.prime_five.dvd_mul.mp e).resolve_left (by decide))
      exact step (Z := 4 * x) hb hlt hcop' h5' (by linarith only [hab])

theorem cofactor {w U D R : ℕ} (hlt : U < w) (hd : w - U = D)
    (he : w ^ 5 - U ^ 5 = D * R) :
    5 * U ^ 4 + 10 * U ^ 3 * D + 10 * U ^ 2 * D ^ 2 + 5 * U * D ^ 3 + D ^ 4 = R := by
  have hw : w = U + D := by omega
  have hD : 0 < D := by omega
  have hl : U ^ 5 ≤ w ^ 5 := Nat.pow_le_pow_left hlt.le _
  have hh : w ^ 5 = U ^ 5 + D * R := by omega
  apply Nat.eq_of_mul_eq_mul_left hD
  rw [hw] at hh
  linarith only [hh]

-- Set x = u ^ 2 + 5 * y and y = (w - u ^ 2) / 10.
theorem ramified {u w b : ℕ} (hlt : u ^ 2 < w) (hc : Nat.Coprime u w)
    (hd : 5 ∣ w - u ^ 2) (h16 : 16 ∣ w - u ^ 2)
    (he : w ^ 5 - (u ^ 2) ^ 5 = (w - u ^ 2) * (5 * b ^ 5)) (hb : ∃ t : ℕ, b = t ^ 2) :
    False := by
  obtain ⟨t, rfl⟩ := hb
  obtain ⟨y, hy⟩ : 10 ∣ w - u ^ 2 :=
    (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd
      (dvd_trans (by decide : 2 ∣ 16) h16) hd
  have hyp : 0 < y := by omega
  have hw : w = u ^ 2 + 10 * y := by omega
  have hcd : Nat.Coprime (u ^ 2) (w - u ^ 2) :=
    (Nat.coprime_sub_self_right hlt.le).mpr (hc.pow_left 2)
  have hc' : Nat.Coprime (u ^ 2 + 5 * y) y :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr
      (hcd.coprime_dvd_right ⟨10, by rw [hy, mul_comm]⟩)
  have h5 : ¬ 5 ∣ u ^ 2 + 5 * y := by
    intro hn
    have hu := (Nat.dvd_add_left (dvd_mul_right 5 y)).mp hn
    have hqw : 5 ∣ w := by omega
    exact Nat.prime_five.ne_one (Nat.eq_one_of_dvd_coprimes (hc.pow_left 2) hu hqw)
  rw [hy] at he
  have hh := cofactor hlt hy he
  exact quartic (z := t ^ 5) hyp hc' h5 (by linarith only [hh])

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v w k hk hu hv hw huo hvo hwo huv huw hvw hw8 hpr hlt h17 h16 hw16 hsplit he
  rcases hsplit with ⟨_, a, b, _, _, hab, hd, heq, hv2, _⟩ |
    ⟨h5, a, b, _, _, hab, hb5, hd, heq, hv2, _⟩
  · obtain ⟨t, rfl⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab.symm.gcd_eq_one)
      ((mul_comm b a).trans hv2.symm)
    have hh := cofactor hlt hd heq
    rw [← hd] at hh
    obtain ⟨d, hD⟩ := h16
    rw [hD] at hh
    ring_nf at hh
    have hu8 := sq8 u huo
    have hu8' : u ^ 8 % 8 = 1 := by
      rw [show u ^ 8 = (u ^ 2) ^ 4 by ring, Nat.pow_mod, hu8]
    apply not5 (t ^ 5)
    rw [show (t ^ 5) ^ 2 = t ^ 10 by ring]
    omega
  · have hc : Nat.Coprime b (5 * a) :=
      (Nat.prime_five.coprime_iff_not_dvd.mpr hb5).symm.mul_right hab.symm
    have hb := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one)
      ((mul_comm b (5 * a)).trans hv2.symm)
    refine ramified hlt huw h5 h16 ?_ hb
    rw [hd, heq]
    ring
