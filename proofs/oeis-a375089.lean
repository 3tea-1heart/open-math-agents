import OMAStatements.S_oeis_a375089

/-!
The record conjecture fails at j = 3: compare a(1440) with a(1500).
Any modulus with period 3000 divides gcd(F(3000), F(3001) - 1), which has
exactly 515396075520 divisors. At period 2880, the modulus 858241 has
that exact period. It can be multiplied by any divisor of
gcd(F(2880), F(2881) - 1) / 858241; all these moduli still have period 2880.
This quotient has 41 pairwise coprime factors greater than one, so it
already yields at least 2199023255552 distinct moduli.

Candidate factors were read from the TKoz Fibonacci factor table
(https://fdb.tkoz.me/tables/fibonacci). The Lean proof checks the products,
coprimality and period residues and certifies all primes used for the
upper bound by Lucas tests with explicit recursive factorizations.
-/

-- Sources for the prime certificates in the previous version
-- 2251, 2521, 3001, 9001, 1153, 9781, 2617, 1051
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean (proof of this lemma)
-- 12301, 18451, 10657, 2693, 8377, 6883, 3433
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- 1091
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H1.lean (proof of this lemma)
-- 1279
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a180493.lean (proof of this lemma)

namespace PisanoPeriodWork
open Nat renaming fib → Fₙ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
section

open OMA.S_oeis_a375089

def Returns (m k : ℕ) : Prop :=
  Fₙ k ≡ 0 [MOD m] ∧ Fₙ (k + 1) ≡ 1 [MOD m]

theorem returnsModDvd {d m k : ℕ} (h : d ∣ m) (hk : Returns m k) : Returns d k :=
  ⟨hk.1.of_dvd h, hk.2.of_dvd h⟩

theorem returnAtPisano {m k : ℕ} (hk : 0 < k) (h : Returns m k) :
    0 < pisano m ∧ Returns m (pisano m) := by
  exact Nat.sInf_mem (s := {a : ℕ | 0 < a ∧ Returns m a}) ⟨k, hk, h⟩

theorem pisanoLeOfReturn {m k : ℕ} (hk : 0 < k) (h : Returns m k) : pisano m ≤ k :=
  Nat.sInf_le (s := {a : ℕ | 0 < a ∧ Returns m a}) ⟨hk, h⟩

lemma shift {m p : ℕ} (h : Returns m p) (k : ℕ) :
    Fₙ (p + k) ≡ Fₙ k [MOD m] ∧
      Fₙ (p + (k + 1)) ≡ Fₙ (k + 1) [MOD m] := by
  induction k with
  | zero => simpa only [Returns, Nat.add_zero, Nat.zero_add, Nat.fib_zero, Nat.fib_one] using h
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hh : Fₙ (p + k + 2) ≡ Fₙ (k + 2) [MOD m] := by
        rw [Nat.fib_add_two, Nat.fib_add_two]
        simpa only [Nat.add_assoc] using ih.1.add ih.2
      simpa only [Nat.add_assoc] using hh

lemma shiftReturns {m p k : ℕ} (h : Returns m p) :
    Returns m (p + k) ↔ Returns m k := by
  have h' := shift h k
  have h₁ : Fₙ (p + k + 1) ≡ Fₙ (k + 1) [MOD m] := by
    simpa only [Nat.add_assoc] using h'.2
  constructor
  · intro hpk
    exact ⟨h'.1.symm.trans hpk.1, h₁.symm.trans hpk.2⟩
  · intro hk
    exact ⟨h'.1.trans hk.1, h₁.trans hk.2⟩

theorem returnsOfDvd {m p k : ℕ} (hp : Returns m p) (hk : p ∣ k) : Returns m k := by
  obtain ⟨a, rfl⟩ := hk
  induction a with
  | zero => simp [Returns, Nat.ModEq]
  | succ a ih =>
      rw [Nat.mul_succ, Nat.add_comm]
      exact (shiftReturns hp).mpr ih

theorem pisanoDvdOfReturn {m k : ℕ} (hk : 0 < k) (h : Returns m k) : pisano m ∣ k := by
  obtain ⟨hp0, hp⟩ := returnAtPisano hk h
  have go (u : ℕ) (hu : Returns m u) : pisano m ∣ u := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases hu0 : u = 0
      · simp [hu0]
      have hpu := pisanoLeOfReturn (Nat.pos_of_ne_zero hu0) hu
      have hs : Returns m (u - pisano m) := by
        apply (shiftReturns hp).mp
        simpa only [Nat.add_sub_of_le hpu] using hu
      have hd := ih (u - pisano m) (by omega) hs
      have hadd := Nat.dvd_add (dvd_refl (pisano m)) hd
      simpa only [Nat.add_sub_of_le hpu] using hadd
  exact go k h

theorem pisanoEqLift {d m k : ℕ} (hd : d ∣ m) (hkd : pisano d = k)
    (hk : 0 < k) (hm : Returns m k) : pisano m = k := by
  have hp := returnAtPisano hk hm
  have hle := pisanoLeOfReturn hk hm
  have hdvd : k ∣ pisano m := hkd ▸ pisanoDvdOfReturn hp.1 (returnsModDvd hd hp.2)
  exact Nat.le_antisymm hle (Nat.le_of_dvd hp.1 hdvd)

theorem returnsIffDvdGcd (m k : ℕ) :
    Returns m k ↔ m ∣ Nat.gcd (Fₙ k) (Fₙ (k + 1) - 1) := by
  have h₁ : 1 ≤ Fₙ (k + 1) := by
    exact Nat.fib_pos.mpr (by omega)
  rw [Returns, Nat.modEq_zero_iff_dvd, Nat.dvd_gcd_iff]
  rw [← (Nat.modEq_iff_dvd' h₁)]
  exact ⟨λ h ↦ ⟨h.1, h.2.symm⟩, λ h ↦ ⟨h.1, h.2.symm⟩⟩

set_option maxRecDepth 14000 in
lemma divisorCases : ∀ p : Fin 2881,
    0 < p.val → p.val ∣ 2880 →
      p.val = 2880 ∨ p.val ∣ 1440 ∨ p.val ∣ 960 ∨ p.val ∣ 576 := by
  decide +kernel

theorem period858241 : pisano 858241 = 2880 := by
  have hret : Returns 858241 2880 := by norm_num [Returns, Nat.ModEq]
  have h₁ : ¬ Returns 858241 1440 := by norm_num [Returns, Nat.ModEq]
  have h₂ : ¬ Returns 858241 960 := by norm_num [Returns, Nat.ModEq]
  have h₃ : ¬ Returns 858241 576 := by norm_num [Returns, Nat.ModEq]
  obtain ⟨hp, hpr⟩ := returnAtPisano (by decide) hret
  have hle := pisanoLeOfReturn (by decide) hret
  have hd := pisanoDvdOfReturn (by decide) hret
  rcases divisorCases ⟨pisano 858241, by omega⟩ hp hd with hc | hc | hc | hc
  · exact hc
  · exact (h₁ (returnsOfDvd hpr hc)).elim
  · exact (h₂ (returnsOfDvd hpr hc)).elim
  · exact (h₃ (returnsOfDvd hpr hc)).elim

end

end PisanoPeriodWork
namespace PisanoCountWork
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
section

def powmod (p a n : ℕ) : ℕ :=
  Nat.binaryRec (motive := λ _ ↦ ℕ) (1 % p)
    (λ b _ t ↦ if b then (t * t % p * a) % p else t * t % p) n

lemma cast_powmod (p a n : ℕ) :
    ((powmod p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp [powmod, Nat.binaryRec_zero, ZMod.natCast_mod]
  | bit b n h ih =>
    unfold powmod
    rw [Nat.binaryRec_eq _ _ (Or.inr h)]
    change ((if b then (powmod p a n * powmod p a n % p * a) % p
      else powmod p a n * powmod p a n % p : ℕ) : ZMod p) = _
    cases b
    · simp only [Bool.false_eq_true, if_false, ZMod.natCast_mod, Nat.cast_mul, ih]
      change (a : ZMod p) ^ n * (a : ZMod p) ^ n = (a : ZMod p) ^ (2 * n)
      rw [two_mul, pow_add]
    · simp only [if_true, ZMod.natCast_mod, Nat.cast_mul, ih]
      change (a : ZMod p) ^ n * (a : ZMod p) ^ n * (a : ZMod p) = (a : ZMod p) ^ (2 * n + 1)
      rw [pow_succ, two_mul, pow_add]

lemma dvd_prod_list {q : ℕ} (hq : q.Prime) {xs : List ℕ}
    (h : q ∣ xs.prod) : ∃ y ∈ xs, q ∣ y := by
  induction xs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons x xs ih =>
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, hy, hq⟩ := ih h
      exact ⟨y, by simp [hy], hq⟩

lemma cert_prime {p : ℕ} (a : ℕ) (ps : List (ℕ × ℕ)) (hp : 1 < p := by decide)
    (hprod : (ps.map λ z ↦ z.1 ^ z.2).prod = p - 1 := by decide)
    (hpr : ∀ pe ∈ ps, pe.1.Prime := by simp)
    (hpow : powmod p a (p - 1) = 1 := by decide)
    (hres : ps.all (λ z ↦ powmod p a ((p - 1) / z.1) != 1) = true := by decide) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_powmod, hpow, Nat.cast_one]
  · intro q hq hd H
    rw [← hprod] at hd
    obtain ⟨y, hy, hydiv⟩ := dvd_prod_list hq hd
    obtain ⟨⟨r, e⟩, hre, rfl⟩ := List.mem_map.mp hy
    have hqr := hq.dvd_of_dvd_pow hydiv
    have hr : r.Prime := hpr _ hre
    have eq : r = q := (hr.dvd_iff_eq hq.ne_one).mp hqr
    subst r
    have htest := List.all_eq_true.mp hres _ hre
    have hcast : ((powmod p a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_powmod, Nat.cast_one, H]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : powmod p a ((p - 1) / q) < p := by
      unfold powmod
      rw [Nat.binaryRec]
      split
      · exact Nat.mod_lt _ (by omega)
      · dsimp only
        split <;> exact Nat.mod_lt _ (by omega)
    change powmod p a ((p - 1) / q) % p = 1 % p at hmod
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at hmod
    simp [hmod] at htest

open Nat renaming Prime → IsP
@[simp] lemma certificate2 : IsP 2 := by
  decide

@[simp] lemma certificate3 : IsP 3 := by
  decide

@[simp] lemma certificate5 : IsP 5 := by
  decide

@[simp] lemma certificate11 : IsP 11 := by
  decide

@[simp] lemma certificate31 : IsP 31 := by
  decide

@[simp] lemma certificate41 : IsP 41 := by
  decide

@[simp] lemma certificate61 : IsP 61 := by
  decide

@[simp] lemma certificate101 : IsP 101 := by
  decide

@[simp] lemma certificate151 : IsP 151 := by
  decide

@[simp] lemma certificate251 : IsP 251 := by
  decide

@[simp] lemma certificate401 : IsP 401 := by
  decide

@[simp] lemma certificate601 : IsP 601 := by
  decide

@[simp] lemma certificate751 : IsP 751 := by
  decide

@[simp] lemma certificate2251 : IsP 2251 :=
  cert_prime 7 [(2, 1), (3, 2), (5, 3)]

@[simp] lemma certificate7 : IsP 7 := by
  decide

@[simp] lemma certificate2521 : IsP 2521 :=
  cert_prime 17 [(2, 3), (3, 2), (5, 1), (7, 1)]

@[simp] lemma certificate3001 : IsP 3001 :=
  cert_prime 14 [(2, 3), (3, 1), (5, 3)]

@[simp] lemma certificate9001 : IsP 9001 :=
  cert_prime 7 [(2, 3), (3, 2), (5, 3)]

@[simp] lemma certificate12301 : IsP 12301 :=
  cert_prime 2 [(2, 2), (3, 1), (5, 2), (41, 1)]

@[simp] lemma certificate18451 : IsP 18451 :=
  cert_prime 3 [(2, 1), (3, 2), (5, 2), (41, 1)]

@[simp] lemma certificate113 : IsP 113 := by
  decide

@[simp] lemma certificate169501 : IsP 169501 :=
  cert_prime 2 [(2, 2), (3, 1), (5, 3), (113, 1)]

@[simp] lemma certificate317 : IsP 317 := by
  decide

@[simp] lemma certificate570601 : IsP 570601 :=
  cert_prime 14 [(2, 3), (3, 2), (5, 2), (317, 1)]

@[simp] lemma certificate73 : IsP 73 := by
  decide

@[simp] lemma certificate112128001 : IsP 112128001 :=
  cert_prime 7 [(2, 12), (3, 1), (5, 3), (73, 1)]

@[simp] lemma certificate230686501 : IsP 230686501 :=
  cert_prime 7 [(2, 2), (3, 1), (5, 3), (11, 2), (31, 1), (41, 1)]

@[simp] lemma certificate127 : IsP 127 := by
  decide

@[simp] lemma certificate37 : IsP 37 := by
  decide

@[simp] lemma certificate10657 : IsP 10657 :=
  cert_prime 7 [(2, 5), (3, 2), (37, 1)]

@[simp] lemma certificate1353439001 : IsP 1353439001 :=
  cert_prime 7 [(2, 3), (5, 3), (127, 1), (10657, 1)]

@[simp] lemma certificate521 : IsP 521 := by
  decide

@[simp] lemma certificate28143378001 : IsP 28143378001 :=
  cert_prime 19 [(2, 4), (3, 2), (5, 3), (521, 1), (3001, 1)]

@[simp] lemma certificate13 : IsP 13 := by
  decide

@[simp] lemma certificate53 : IsP 53 := by
  decide

@[simp] lemma certificate181 : IsP 181 := by
  decide

@[simp] lemma certificate249419 : IsP 249419 :=
  cert_prime 2 [(2, 1), (13, 1), (53, 1), (181, 1)]

@[simp] lemma certificate4988381 : IsP 4988381 :=
  cert_prime 3 [(2, 2), (5, 1), (249419, 1)]

@[simp] lemma certificate329233146001 : IsP 329233146001 :=
  cert_prime 13 [(2, 4), (3, 1), (5, 3), (11, 1), (4988381, 1)]

@[simp] lemma certificate1153 : IsP 1153 :=
  cert_prime 5 [(2, 7), (3, 2)]

@[simp] lemma certificate25367 : IsP 25367 :=
  cert_prime 5 [(2, 1), (11, 1), (1153, 1)]

@[simp] lemma certificate673 : IsP 673 := by
  decide

@[simp] lemma certificate2693 : IsP 2693 :=
  cert_prime 2 [(2, 2), (673, 1)]

@[simp] lemma certificate53861 : IsP 53861 :=
  cert_prime 2 [(2, 2), (5, 1), (2693, 1)]

@[simp] lemma certificate5465167948001 : IsP 5465167948001 :=
  cert_prime 3 [(2, 5), (5, 3), (25367, 1), (53861, 1)]

@[simp] lemma certificate97 : IsP 97 := by
  decide

@[simp] lemma certificate43 : IsP 43 := by
  decide

@[simp] lemma certificate349 : IsP 349 := by
  decide

@[simp] lemma certificate8377 : IsP 8377 :=
  cert_prime 5 [(2, 3), (3, 1), (349, 1)]

@[simp] lemma certificate50263 : IsP 50263 :=
  cert_prime 3 [(2, 1), (3, 1), (8377, 1)]

@[simp] lemma certificate8645237 : IsP 8645237 :=
  cert_prime 2 [(2, 2), (43, 1), (50263, 1)]

@[simp] lemma certificate41510105455501 : IsP 41510105455501 :=
  cert_prime 10 [(2, 2), (3, 2), (5, 3), (11, 1), (97, 1), (8645237, 1)]

@[simp] lemma certificate109 : IsP 109 := by
  decide

@[simp] lemma certificate1091 : IsP 1091 :=
  cert_prime 2 [(2, 1), (5, 1), (109, 1)]

@[simp] lemma certificate149 : IsP 149 := by
  decide

@[simp] lemma certificate997 : IsP 997 := by
  decide

@[simp] lemma certificate33275873 : IsP 33275873 :=
  cert_prime 3 [(2, 5), (7, 1), (149, 1), (997, 1)]

@[simp] lemma certificate66551747 : IsP 66551747 :=
  cert_prime 2 [(2, 1), (33275873, 1)]

@[simp] lemma certificate87129547172401 : IsP 87129547172401 :=
  cert_prime 11 [(2, 4), (3, 1), (5, 2), (1091, 1), (66551747, 1)]

@[simp] lemma certificate859 : IsP 859 := by
  decide

@[simp] lemma certificate587 : IsP 587 := by
  decide

@[simp] lemma certificate6883 : IsP 6883 :=
  cert_prime 2 [(2, 1), (3, 1), (31, 1), (37, 1)]

@[simp] lemma certificate363628891 : IsP 363628891 :=
  cert_prime 2 [(2, 1), (3, 2), (5, 1), (587, 1), (6883, 1)]

@[simp] lemma certificate468535826053501 : IsP 468535826053501 :=
  cert_prime 2 [(2, 2), (3, 1), (5, 3), (859, 1), (363628891, 1)]

@[simp] lemma certificate137 : IsP 137 := by
  decide

@[simp] lemma certificate281 : IsP 281 := by
  decide

@[simp] lemma certificate29 : IsP 29 := by
  decide

@[simp] lemma certificate163 : IsP 163 := by
  decide

@[simp] lemma certificate9781 : IsP 9781 :=
  cert_prime 6 [(2, 2), (3, 1), (5, 1), (163, 1)]

@[simp] lemma certificate297831451 : IsP 297831451 :=
  cert_prime 3 [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (9781, 1)]

@[simp] lemma certificate6025725916633 : IsP 6025725916633 :=
  cert_prime 5 [(2, 3), (3, 2), (281, 1), (297831451, 1)]

@[simp] lemma certificate6604195604629769 : IsP 6604195604629769 :=
  cert_prime 3 [(2, 3), (137, 1), (6025725916633, 1)]

@[simp] lemma certificate9906293406944653501 : IsP 9906293406944653501 :=
  cert_prime 2 [(2, 2), (3, 1), (5, 3), (6604195604629769, 1)]

@[simp] lemma certificate17 : IsP 17 := by
  decide

@[simp] lemma certificate71 : IsP 71 := by
  decide

@[simp] lemma certificate1279 : IsP 1279 :=
  cert_prime 3 [(2, 1), (3, 2), (71, 1)]

@[simp] lemma certificate43487 : IsP 43487 :=
  cert_prime 5 [(2, 1), (17, 1), (1279, 1)]

@[simp] lemma certificate467 : IsP 467 := by
  decide

@[simp] lemma certificate12421267 : IsP 12421267 :=
  cert_prime 2 [(2, 1), (3, 1), (11, 1), (13, 1), (31, 1), (467, 1)]

@[simp] lemma certificate2617 : IsP 2617 :=
  cert_prime 5 [(2, 3), (3, 1), (109, 1)]

@[simp] lemma certificate78511 : IsP 78511 :=
  cert_prime 3 [(2, 1), (3, 1), (5, 1), (2617, 1)]

@[simp] lemma certificate84817574770589638001 : IsP 84817574770589638001 :=
  cert_prime 3 [(2, 4), (5, 3), (43487, 1), (12421267, 1), (78511, 1)]

@[simp] lemma certificate23 : IsP 23 := by
  decide

@[simp] lemma certificate233 : IsP 233 := by
  decide

@[simp] lemma certificate158414167964045700001 : IsP 158414167964045700001 :=
  cert_prime 34 [(2, 5), (3, 2), (5, 5), (7, 1), (23, 1), (233, 1), (521, 1), (3001, 2)]

@[simp] lemma certificate792081397330050024751 : IsP 792081397330050024751 :=
  cert_prime 3 [(2, 1), (3, 1), (5, 3), (7, 1), (23, 1), (41, 1), (233, 1), (401, 1), (3001, 1), (570601, 1)]

@[simp] lemma certificate967 : IsP 967 := by
  decide

@[simp] lemma certificate3433 : IsP 3433 :=
  cert_prime 5 [(2, 3), (3, 1), (11, 1), (13, 1)]

@[simp] lemma certificate150582090961 : IsP 150582090961 :=
  cert_prime 43 [(2, 4), (3, 4), (5, 1), (7, 1), (967, 1), (3433, 1)]

@[simp] lemma certificate79 : IsP 79 := by
  decide

@[simp] lemma certificate54881 : IsP 54881 :=
  cert_prime 3 [(2, 5), (5, 1), (7, 3)]

@[simp] lemma certificate4526365357 : IsP 4526365357 :=
  cert_prime 2 [(2, 2), (3, 2), (29, 1), (79, 1), (54881, 1)]

@[simp] lemma certificate5282319089306322595096751 : IsP 5282319089306322595096751 :=
  cert_prime 7 [(2, 1), (5, 3), (31, 1), (150582090961, 1), (4526365357, 1)]

@[simp] lemma certificate31693914535837935570580506001 : IsP 31693914535837935570580506001 :=
  cert_prime 11 [(2, 4), (3, 1), (5, 3), (5282319089306322595096751, 1)]

@[simp] lemma certificate139 : IsP 139 := by
  decide

@[simp] lemma certificate563 : IsP 563 := by
  decide

@[simp] lemma certificate109201 : IsP 109201 :=
  cert_prime 17 [(2, 4), (3, 1), (5, 2), (7, 1), (13, 1)]

@[simp] lemma certificate368880979 : IsP 368880979 :=
  cert_prime 2 [(2, 1), (3, 1), (563, 1), (109201, 1)]

@[simp] lemma certificate170423012299 : IsP 170423012299 :=
  cert_prime 10 [(2, 1), (3, 1), (7, 1), (11, 1), (368880979, 1)]

@[simp] lemma certificate107 : IsP 107 := by
  decide

@[simp] lemma certificate1051 : IsP 1051 :=
  cert_prime 7 [(2, 1), (3, 1), (5, 2), (7, 1)]

@[simp] lemma certificate409 : IsP 409 := by
  decide

@[simp] lemma certificate41719 : IsP 41719 :=
  cert_prime 6 [(2, 1), (3, 1), (17, 1), (409, 1)]

@[simp] lemma certificate10513189 : IsP 10513189 :=
  cert_prime 6 [(2, 2), (3, 2), (7, 1), (41719, 1)]

@[simp] lemma certificate1514466928207 : IsP 1514466928207 :=
  cert_prime 3 [(2, 1), (3, 2), (53, 1), (151, 1), (10513189, 1)]

@[simp] lemma certificate27260404707727 : IsP 27260404707727 :=
  cert_prime 3 [(2, 1), (3, 2), (1514466928207, 1)]

@[simp] lemma certificate1140411879584670148909 : IsP 1140411879584670148909 :=
  cert_prime 2 [(2, 2), (3, 1), (31, 1), (107, 1), (1051, 1), (27260404707727, 1)]

@[simp] lemma certificate85903773078929704927324487446851623 : IsP 85903773078929704927324487446851623 :=
  cert_prime 5 [(2, 1), (13, 1), (17, 1), (170423012299, 1), (1140411879584670148909, 1)]

@[simp] lemma certificate37720432662731112363293109762399994510923001 : IsP 37720432662731112363293109762399994510923001 :=
  cert_prime 17 [(2, 3), (3, 5), (5, 3), (13, 1), (139, 1), (85903773078929704927324487446851623, 1)]

def factorsHigh : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 3), (11, 1), (31, 1), (41, 1), (61, 1), (101, 1), (151, 1), (251, 1), (401, 1), (601, 1), (751, 1), (2251, 1), (2521, 1), (3001, 1), (9001, 1), (12301, 1), (18451, 1), (169501, 1), (570601, 1), (112128001, 1), (230686501, 1), (1353439001, 1), (28143378001, 1), (329233146001, 1), (5465167948001, 1), (41510105455501, 1), (87129547172401, 1), (468535826053501, 1), (9906293406944653501, 1), (84817574770589638001, 1), (158414167964045700001, 1), (792081397330050024751, 1), (31693914535837935570580506001, 1), (37720432662731112363293109762399994510923001, 1)]
lemma factorsHigh_prime : ∀ pe ∈ factorsHigh, pe.1.Prime := by
  simp only [factorsHigh, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    true_and, certificate2, certificate3, certificate5, certificate11, certificate31, certificate41, certificate61, certificate101, certificate151, certificate251, certificate401, certificate601, certificate751, certificate2251, certificate2521, certificate3001, certificate9001, certificate12301, certificate18451, certificate169501, certificate570601, certificate112128001, certificate230686501, certificate1353439001, certificate28143378001, certificate329233146001, certificate5465167948001, certificate41510105455501, certificate87129547172401, certificate468535826053501, certificate9906293406944653501, certificate84817574770589638001, certificate158414167964045700001, certificate792081397330050024751, certificate31693914535837935570580506001, certificate37720432662731112363293109762399994510923001]
def blocksLow : List ℕ := [128, 27, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 241, 541, 769, 1103, 1601, 2161, 2207, 2521, 3041, 3167, 8641, 20641, 103681, 109441, 5208481, 281490241, 10749957121, 10783342081, 23725145626561, 23735900452321, 13373763765986881, 362660972372910721, 1999653272832963841, 115561578124838522881, 33364102626696976997761, 2563987147105929622138082038024801, 17173718030064788332433726155286401]

lemma coprime_prod (x : ℕ) (xs : List ℕ) (h : ∀ d ∈ xs, x.Coprime d) :
    x.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    exact (h b (by simp)).mul_right (ih λ d hd ↦ h d (by simp [hd]))

lemma card_prod (xs : List ℕ) (h : xs.Pairwise Nat.Coprime) :
    xs.prod.divisors.card = (xs.map λ x ↦ x.divisors.card).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [List.prod_cons, List.map_cons, (coprime_prod x xs h1).card_divisors_mul, ih h2]

lemma card_factors (xs : List (ℕ × ℕ)) (h : ∀ pe ∈ xs, pe.1.Prime)
    (hp : (xs.map λ z : ℕ × ℕ => z.1 ^ z.2).Pairwise Nat.Coprime) :
    (xs.map λ z : ℕ × ℕ => z.1 ^ z.2).prod.divisors.card = (xs.map λ z : ℕ × ℕ => z.2 + 1).prod := by
  rw [card_prod _ hp, List.map_map]
  congr 1
  apply List.map_congr_left
  intro pe hpe
  dsimp only [Function.comp_apply]
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (h pe hpe)]

lemma two_le_card {n : ℕ} (h : 1 < n) : 2 ≤ n.divisors.card := by
  have h₁ : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have hn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hsubset : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, h₁, hn]
  simpa [show 1 ≠ n by omega] using Finset.card_le_card hsubset

lemma two_pow_le_prod (xs : List ℕ) (h : ∀ x ∈ xs, 1 < x)
    (hp : xs.Pairwise Nat.Coprime) : 2 ^ xs.length ≤ xs.prod.divisors.card := by
  rw [card_prod _ hp]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (two_le_card (h _ (by simp)))
      (ih (λ y hy ↦ h y (by simp [hy])) (List.pairwise_cons.mp hp).2)

def factorProductHigh : ℕ := (factorsHigh.map λ z : ℕ × ℕ => z.1 ^ z.2).prod
def blockProductLow : ℕ := blocksLow.prod

theorem highGcd : Nat.gcd (Nat.fib 3000) (Nat.fib 3001 - 1) = factorProductHigh := by
  rw [← Nat.fastFib_eq, ← Nat.fastFib_eq]
  decide

theorem lowGcd : 858241 * blockProductLow = Nat.gcd (Nat.fib 2880) (Nat.fib 2881 - 1) := by
  rw [← Nat.fastFib_eq, ← Nat.fastFib_eq]
  decide

theorem highDivisorCount :
    (Nat.gcd (Nat.fib 3000) (Nat.fib 3001 - 1)).divisors.card = 515396075520 := by
  rw [highGcd, factorProductHigh, card_factors _ factorsHigh_prime (by decide)]
  decide

theorem lowDivisorCount : 2199023255552 ≤ blockProductLow.divisors.card := by
  change 2 ^ blocksLow.length ≤ blocksLow.prod.divisors.card
  exact two_pow_le_prod blocksLow (by simp [blocksLow]) (by decide)

theorem highGcd_ne_zero : Nat.gcd (Nat.fib 3000) (Nat.fib 3001 - 1) ≠ 0 := by
  rw [highGcd]
  decide

theorem lowGcd_ne_zero : Nat.gcd (Nat.fib 2880) (Nat.fib 2881 - 1) ≠ 0 := by
  rw [← lowGcd]
  decide
end

end PisanoCountWork
namespace PisanoCounterexample
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
section

open OMA.S_oeis_a375089 PisanoPeriodWork PisanoCountWork

lemma belongsToGcd (n : ℕ) (hn : 0 < n)
    (hG : Nat.gcd (Nat.fib (2 * n)) (Nat.fib (2 * n + 1) - 1) ≠ 0) :
    {m : ℕ | 0 < m ∧ pisano m = 2 * n} ⊆
      ((Nat.gcd (Nat.fib (2 * n)) (Nat.fib (2 * n + 1) - 1)).divisors : Set ℕ) := by
  intro m hm
  change 0 < m ∧ pisano m = 2 * n at hm
  have hne : {t : ℕ | 0 < t ∧ Returns m t}.Nonempty := by
    by_contra h
    have hzero := hm.2
    change sInf {t : ℕ | 0 < t ∧ Returns m t} = 2 * n at hzero
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hzero
    omega
  obtain ⟨t, ht0, ht⟩ := hne
  have hr := (returnAtPisano ht0 ht).2
  rw [hm.2] at hr
  exact Nat.mem_divisors.mpr ⟨(returnsIffDvdGcd _ _).mp hr, hG⟩

lemma highBound : a 1500 ≤ 515396075520 := by
  have hG : Nat.gcd (Nat.fib (2 * 1500)) (Nat.fib (2 * 1500 + 1) - 1) ≠ 0 := by
    simpa only [show 2 * (1500 : ℕ) = 3000 by decide,
      show (3000 : ℕ) + 1 = 3001 by decide] using highGcd_ne_zero
  have h := Set.ncard_le_ncard (belongsToGcd 1500 (by decide) hG)
    (Nat.gcd (Nat.fib (2 * 1500)) (Nat.fib (2 * 1500 + 1) - 1)).divisors.finite_toSet
  simpa only [a, Set.ncard_coe_finset, show 2 * (1500 : ℕ) = 3000 by decide,
    show (3000 : ℕ) + 1 = 3001 by decide, highDivisorCount] using h

lemma lowBound : 2199023255552 ≤ a 1440 := by
  let I : Set ℕ := blockProductLow.divisors
  let f (d : ℕ) := 858241 * d
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by decide) h
  have hsubset : f '' I ⊆ {m : ℕ | 0 < m ∧ pisano m = 2 * 1440} := by
    rintro m ⟨d, hd, rfl⟩
    have hmem := Nat.mem_divisors.mp hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hmem.1 (Nat.pos_of_ne_zero hmem.2)
    change 0 < 858241 * d ∧ pisano (858241 * d) = 2880
    refine ⟨Nat.mul_pos (by decide) hpos, pisanoEqLift (dvd_mul_right _ _) period858241
      (by decide) ((returnsIffDvdGcd _ _).mpr ?_)⟩
    rw [← lowGcd]
    exact Nat.mul_dvd_mul_left _ hmem.1
  have hG : Nat.gcd (Nat.fib (2 * 1440)) (Nat.fib (2 * 1440 + 1) - 1) ≠ 0 := by
    simpa only [show 2 * (1440 : ℕ) = 2880 by decide,
      show (2880 : ℕ) + 1 = 2881 by decide] using lowGcd_ne_zero
  have hfin : {m : ℕ | 0 < m ∧ pisano m = 2 * 1440}.Finite :=
    (Nat.gcd (Nat.fib (2 * 1440)) (Nat.fib (2 * 1440 + 1) - 1)).divisors.finite_toSet.subset
      (belongsToGcd 1440 (by decide) hG)
  have hcount := Set.ncard_le_ncard hsubset hfin
  rw [Set.ncard_image_of_injective _ hinj] at hcount
  exact le_trans lowDivisorCount (by simpa only [I, Set.ncard_coe_finset, a] using hcount)

theorem disproof : ¬ (
    (∀ j : ℕ, ∀ m : ℕ, 1 ≤ m → m < 12 * 5 ^ j → a m < a (12 * 5 ^ j)) ∧
    (∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = k)) := by
  intro h
  have hm := h.1 3 1440 (by decide) (by decide)
  change a 1440 < a 1500 at hm
  have hl := lowBound
  have hh := highBound
  omega

end

end PisanoCounterexample


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375089.main) :=
  PisanoCounterexample.disproof
