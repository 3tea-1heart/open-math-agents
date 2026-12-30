import OMAReductions.R_OeisA234642_conjecture_R1_H2_R1
import Mathlib

/-!
# Strip the full 3-part before looking for half-totient remainders

Credit: @retiredrats
Source: https://oeis.org/A234642
See @AdrienPortier's lifted semiprimes (OeisA234642.conjecture.R3),
@Antamansid's scaling observation in the parent discussion and
@theopavlove's prime-support analysis in this step.

If a core d is the ordinary totient remainder of an odd v prime to 3
and 3d < φ(v), one witness v handles all 3^j d, with no bound on j.
Already at j=1 the half-totient is φ(v). Every later factor of 3
multiplies the modulus and the remainder by exactly three.
The two remaining questions concern only cores 1 and 5 modulo 6.
-/

namespace OMA.R_OeisA234642_conjecture_R1_H2_R1_H2_R2

theorem triple_again {v d : ℕ} (hv : 2 < v) (hd : 3 ∣ v)
    (h : v % (v.totient / 2) = d) :
    3*v % ((3*v).totient / 2) = 3*d := by
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three hd,
      Nat.mul_div_assoc _ (Nat.totient_even hv).two_dvd,
      Nat.mul_mod_mul_left, h]

/-- This transfer does not assume any particular prime factorization of v. -/
theorem three_tower {v d : ℕ} (odd : Odd v) (unit : ¬ 3 ∣ v) (dp : 0 < d)
    (room : 3*d < v.totient) (eq : v % v.totient = d) (j : ℕ) :
    Odd (3^j*v) ∧ 2 < 3^j*v ∧
      (3^j*v) % ((3^j*v).totient / 2) = 3^j*d := by
  have hv : 2 < v := by have := Nat.totient_le v; omega
  have vo : Odd (3^j*v) := (show Odd (3:ℕ) by decide).pow.mul odd
  have vl : 2 < 3^j*v := hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨vo,vl,?_⟩
  clear vo vl
  cases j with
  | zero =>
    rw [pow_zero,one_mul,one_mul]
    have hb : v ≡ d [MOD v.totient] := eq.trans (Nat.mod_eq_of_lt (by omega : d < v.totient)).symm
    have div : v.totient / 2 ∣ v.totient := Nat.div_dvd_of_dvd (Nat.totient_even hv).two_dvd
    exact Nat.mod_eq_of_modEq (hb.of_dvd div) (by have := (Nat.totient_even hv).two_dvd; omega)
  | succ j =>
    induction j with
    | zero =>
      rw [pow_one,Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three unit]
      have e : (3-1)*v.totient / 2 = v.totient := by omega
      rw [e]
      have hb : v ≡ d [MOD v.totient] := eq.trans (Nat.mod_eq_of_lt (by omega : d < v.totient)).symm
      exact Nat.mod_eq_of_modEq (hb.mul_left 3) room
    | succ j ih =>
      have large : 2 < 3^(j+1)*v := hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
      have div : 3 ∣ 3^(j+1)*v := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      rw [pow_succ' 3 (j+1),mul_assoc,mul_assoc]
      exact triple_again large div ih

theorem single_prime {p : ℕ} (hp : p.Prime) (lb : 5 ≤ p) (a : ℕ) :
    ∃ v : ℕ, Odd v ∧ ¬ 3 ∣ v ∧ 3*p^a < v.totient ∧ v % v.totient = p^a := by
  refine ⟨p^(a+1), (hp.odd_of_ne_two (by omega)).pow, ?_, ?_⟩
  · intro h
    have h3 := Nat.prime_three.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime hp).mp h3 with h|h <;> omega
  rw [Nat.totient_prime_pow_succ hp]
  have room : 3*p^a < p^a*(p-1) := by
    rw [mul_comm 3]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos _)
  refine ⟨room,?_⟩
  have e : p^(a+1) = p^a + p^a*(p-1) := by
    rw [pow_succ]
    calc
      _ = p^a*(1+(p-1)) := by rw [show 1+(p-1) = p by omega]
      _ = _ := by ring
  rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : p^a < p^a*(p-1))]

/-- Multiplying a witness by a prime already in its support preserves
both the quotient and the strict room estimate. -/
theorem extend {p v d : ℕ} (hp : p.Prime) (pv : p ∣ v) (h5 : 5 ≤ p)
    (vodd : Odd v) (v3 : ¬ 3 ∣ v) (room : 3*d < v.totient)
    (res : v % v.totient = d) (a : ℕ) :
    Odd (p^a*v) ∧ ¬ 3 ∣ p^a*v ∧ 3*(p^a*d) < (p^a*v).totient ∧
      (p^a*v) % (p^a*v).totient = p^a*d := by
  have pn : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have ht : (p^a*v).totient = p^a*v.totient := by
    induction a with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,Nat.totient_mul_of_prime_of_dvd hp
        (dvd_mul_of_dvd_right pv _),ih,mul_assoc]
  rw [ht, Nat.mul_mod_mul_left, res, mul_left_comm 3 (p^a)]
  refine ⟨(hp.odd_of_ne_two (by omega)).pow.mul vodd,?_,
    Nat.mul_lt_mul_of_pos_left room (pow_pos hp.pos _),rfl⟩
  intro h
  exact (Nat.prime_three.dvd_mul.mp h).elim
    (fun hh => pn (Nat.prime_three.dvd_of_dvd_pow hh)) v3

/-- A pair of distinct primes gives room for the entire powers-of-three
family, even after both exponents are raised independently. -/
theorem pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (h17 : 17 ≤ q) (hlt : p < q) (a b : ℕ) :
    ∃ v : ℕ, Odd v ∧ ¬ 3 ∣ v ∧ 3*(p^a*q^b*(p+q-1)) < v.totient ∧
      v % v.totient = p^a*q^b*(p+q-1) := by
  have odd := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have unit : ¬ 3 ∣ p*q := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    · rcases (Nat.dvd_prime hq).mp h with h|h <;> omega
  have tot : (p*q).totient = (p-1)*(q-1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hlt.ne),
        Nat.totient_prime hp, Nat.totient_prime hq]
  have room : 3*(p+q-1) < (p*q).totient := by
    rw [tot]
    have prod := Nat.mul_le_mul (show 1 ≤ p-4 by omega) (show 13 ≤ q-4 by omega)
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ p+q by omega,
      show 4 ≤ p by omega, show 4 ≤ q by omega] at prod ⊢
    nlinarith
  have res : p*q % (p*q).totient = p+q-1 := by
    have e : p*q = p+q-1+(p*q).totient := by
      rw [tot]
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ p+q by omega]
      ring
    exact Nat.mod_eq_of_modEq (by conv_lhs => rw [e]
                                  exact Nat.add_modEq_left_iff.mpr (dvd_refl _)) (by omega)
  obtain ⟨ho,hu,hr,he⟩ := extend hq (dvd_mul_left q p) (by omega) odd unit room res b
  rw [mul_assoc (p^a)]
  exact ⟨_,extend hp (dvd_mul_of_dvd_right (dvd_mul_right p q) _) h5 ho hu hr he a⟩


/-- Only the ordinary 3-free cores 1 modulo 6 remain here. -/
def H1 : Prop := ∀ d : ℕ, d % 6 = 1 → 35 ≤ d → ¬ IsPrimePow d →
  ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 17 ≤ q ∧ p < q ∧
    d = p^a*q^b*(p+q-1)

/-- The other prime-to-six class. As in H1 the exponents may be zero. -/
def H2 : Prop := ∀ d : ℕ, d % 6 = 5 → 35 ≤ d → ¬ IsPrimePow d →
  ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 17 ≤ q ∧ p < q ∧
    d = p^a*q^b*(p+q-1)

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R1_H2_R1.H2 := by
  intro left right m odd gt _
  obtain ⟨j,d,unit,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (by omega : m ≠ 0) 3 (by decide)
  have od := odd.of_dvd_nat (dvd_mul_left d (3^j))
  have dp := od.pos
  suffices ∃ v : ℕ, Odd v ∧ ¬ 3 ∣ v ∧ 3*d < v.totient ∧ v % v.totient = d by
    obtain ⟨v,hv,hu,hr,he⟩ := this
    exact ⟨_, three_tower hv hu dp hr he j⟩
  by_cases hd : d = 1
  · subst d
    exact single_prime (by decide : Nat.Prime 5) (by decide) 0
  by_cases pp : IsPrimePow d
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    apply single_prime hp
    have pd : p ∣ p^k := dvd_pow_self p hk.ne'
    have op := od.of_dvd_nat pd
    exact hp.five_le_of_ne_two_of_ne_three
      (fun h => by subst p; exact op.not_two_dvd_nat (dvd_refl _))
      (fun h => unit (h ▸ pd))
  have rc : d%6 = 1 ∨ d%6 = 5 := by rw [Nat.odd_iff] at od; omega
  have low : 35 ≤ d := by
    by_contra! bad
    rw [Nat.odd_iff] at od
    have hd3 : d % 3 ≠ 0 := by omega
    have small : d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨ d = 23 ∨ d = 25 ∨ d = 29 ∨ d = 31 := by omega
    apply pp
    rw [isPrimePow_nat_iff]
    rcases small with h|h|h|h|h|h|h|h|h|h <;> subst d
    · exact ⟨5,1,by decide,by decide,rfl⟩
    · exact ⟨7,1,by decide,by decide,rfl⟩
    · exact ⟨11,1,by decide,by decide,rfl⟩
    · exact ⟨13,1,by decide,by decide,rfl⟩
    · exact ⟨17,1,by decide,by decide,rfl⟩
    · exact ⟨19,1,by decide,by decide,rfl⟩
    · exact ⟨23,1,by decide,by decide,rfl⟩
    · exact ⟨5,2,by decide,by decide,rfl⟩
    · exact ⟨29,1,by decide,by decide,rfl⟩
    · exact ⟨31,1,by decide,by decide,rfl⟩
  obtain ⟨p,q,a,b,hp,hq,p5,q17,lt,rfl⟩ := rc.elim
    (fun h => left d h low pp) (fun h => right d h low pp)
  exact pair hp hq p5 q17 lt a b
end OMA.R_OeisA234642_conjecture_R1_H2_R1_H2_R2
