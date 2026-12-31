import OMAReductions.R_Erdos820_erdos_820_R1_H2_R1
import Mathlib

-- Reduction Erdos820.erdos_820.R1.H2.R1.H2.R1
-- Credit: @kumagi
-- Source: https://www.erdosproblems.com/820

/-!
# A factorial obstruction to many large common divisors

Let D(X) be the product of gcd(2^q − 1, 3^q − 1) over all primes q ≤ X.
If b prime exponents from any tail through X have a common divisor
larger than q², then (2b+1)! ≤ D(X). Indeed, the exponents are distinct
odd numbers at least three. The i-th exponent in increasing order pays
for the two consecutive factors 2i and 2i+1, counting from i = 1.

The open arithmetic input is a bound on D along an unbounded sequence.
The second input is purely about prime counts. For each fixed N, the
prime number theorem gives k log X ~ X for the number k of primes in
[N,X]. A lower bound of 4X/5 suffices, by the exponential series below.
-/

namespace OMA.R_Erdos820_erdos_820_R1_H2_R1_H2_R1

open Finset

/-- A sparse sequence of upper bounds for the cumulative common factors.
No prime divisor selection or density condition occurs in this estimate. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ X ≥ L,
    (∏ q ∈ (Icc 0 X).filter Nat.Prime, Nat.gcd (2^q - 1) (3^q - 1)) ≤ 2^X

/-- A lower bound for each tail, weaker than the prime number theorem. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ L : ℕ, ∀ X ≥ L,
    4 * (X:ℝ) ≤ 5 * (((Icc N X).filter Nat.Prime).card : ℝ) * Real.log X

/-- One term of the exponential series at X/32 controls the factorial.
This avoids requiring a Stirling error bound or a lower bound on log k. -/
lemma factorial_growth {k X : ℕ} (hx : 0 < (X:ℝ))
    (hlog : 20 * Real.log 32 ≤ Real.log X)
    (hk : 4 * (X:ℝ) ≤ 5 * (k:ℝ) * Real.log X) :
    2^X < Nat.factorial k := by
  have hf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hb := Real.pow_div_factorial_le_exp ((X:ℝ)/32) (by positivity) k
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp,
    Real.log_div hx.ne' (by norm_num)] at he
  have hlt : Real.log ((2:ℝ)^X) < Real.log (Nat.factorial k) := by
    rw [Real.log_pow]
    linarith only [he,hk,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k),
      mul_lt_mul_of_pos_left Real.log_two_lt_d9 hx, hx]
  have hv : (2:ℝ)^X < Nat.factorial k :=
    lt_of_not_ge fun h => hlt.not_ge (Real.log_le_log hf h)
  exact_mod_cast hv

lemma factorial_tail (lower : H2) (N : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, 2^X < Nat.factorial ((Icc N X).filter Nat.Prime).card := by
  obtain ⟨L,hL⟩ := lower N
  have ht : Filter.Tendsto (fun X : ℕ => Real.log X) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (ht.eventually
    (Filter.eventually_ge_atTop (20 * Real.log 32)))
  refine ⟨max (max L M) 1, fun X hX => ?_⟩
  have hpos : 0 < X := by omega
  exact factorial_growth (by exact_mod_cast hpos) (hM X (by omega)) (hL X (by omega))

lemma odd_product (s : Finset ℕ) (hs : ∀ q ∈ s, Odd q ∧ 3 ≤ q) :
    Nat.factorial (2*s.card + 1) ≤ ∏ q ∈ s, q^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hprev : ∀ q ∈ s, Odd q ∧ 3 ≤ q := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨⟨u,hu⟩,ha3⟩ := hs a (mem_insert_self _ _)
    have hnot : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hsize : s.card ≤ u-1 := by
      have hcount : s.card ≤ (range (u-1)).card := by
        apply Finset.card_le_card_of_injOn (fun q => q/2-1)
        · intro q hq
          obtain ⟨⟨v,hv⟩,hq3⟩ := hprev q hq
          have hlt := ha q hq
          exact mem_range.mpr (show q / 2 - 1 < u - 1 by omega)
        · intro q hq r hr hqr
          obtain ⟨⟨v,hv⟩,hq3⟩ := hprev q hq
          obtain ⟨⟨w,hw⟩,hr3⟩ := hprev r hr
          change q/2-1 = r/2-1 at hqr
          omega
      simpa using hcount
    rw [card_insert_of_notMem hnot, prod_insert hnot,
      show 2*(s.card+1)+1 = 2*s.card+1+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc, sq a]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (ih hprev)

lemma gcd_pos {q : ℕ} (hq : q.Prime) : 0 < Nat.gcd (2^q - 1) (3^q - 1) :=
  Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hq.ne_zero))

/-- Even if different exponents share factors, the product counts each
contribution. Neither independence nor a restriction on p modulo q is needed. -/
theorem factorial_bound {X : ℕ} (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≤ X ∧ q^2 < Nat.gcd (2^q - 1) (3^q - 1)) :
    Nat.factorial (2*s.card + 1) ≤
      ∏ q ∈ (Icc 0 X).filter Nat.Prime, Nat.gcd (2^q - 1) (3^q - 1) := by
  have ho : ∀ q ∈ s, Odd q ∧ 3 ≤ q := by
    intro q hq
    obtain ⟨hp,_,h⟩ := hs q hq
    have hn : q ≠ 2 := by
      intro he
      subst q
      norm_num at h
    exact ⟨hp.odd_of_ne_two hn,by have := hp.two_le; omega⟩
  calc
    _ ≤ ∏ q ∈ s, q^2 := odd_product s ho
    _ ≤ ∏ q ∈ s, Nat.gcd (2^q - 1) (3^q - 1) := by
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => (hs q hq).2.2.le
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le _ (fun _ _ => Nat.zero_le _)
      · intro q hq _
        exact gcd_pos (mem_filter.mp hq).2
      · intro q hq
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(hs q hq).2.1⟩,(hs q hq).1⟩

lemma common_factor {q p : ℕ} (hq : q.Prime) (hp : q^2 < p)
    (h2 : 2^q % p = 1) (h3 : 3^q % p = 1) :
    q^2 < Nat.gcd (2^q - 1) (3^q - 1) := by
  apply hp.trans_le
  apply Nat.le_of_dvd (gcd_pos hq)
  apply Nat.dvd_gcd
  · simpa only [h2] using (Nat.dvd_sub_mod (n := p) (2^q))
  · simpa only [h3] using (Nat.dvd_sub_mod (n := p) (3^q))

theorem main : H1 → H2 → OMA.R_Erdos820_erdos_820_R1_H2_R1.H2 := by
  classical
  intro upper lower N X₀
  obtain ⟨L,hL⟩ := factorial_tail lower N
  obtain ⟨X,hX,hprod⟩ := upper (max L X₀)
  obtain ⟨hle,hx⟩ := max_le_iff.mp hX
  let P := (Icc N X).filter Nat.Prime
  let B := P.filter fun q => ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ q^2 < p ∧ q ∣ p-1 ∧
    2^q % p = 1 ∧ 3^q % p = 1
  refine ⟨X,hx,?_⟩
  change 2 * B.card < P.card
  have hB : ∀ q ∈ B, q.Prime ∧ q ≤ X ∧ q^2 < Nat.gcd (2^q - 1) (3^q - 1) := by
    intro q hq
    obtain ⟨hmem,p,_,_,hp,_,h2,h3⟩ := mem_filter.mp hq
    obtain ⟨hI,hq'⟩ := mem_filter.mp hmem
    exact ⟨hq',(mem_Icc.mp hI).2,common_factor hq' hp h2 h3⟩
  have hlt : Nat.factorial (2*B.card+1) < Nat.factorial P.card :=
    ((factorial_bound B hB).trans hprod).trans_lt (hL X hle)
  have : 2*B.card+1 < P.card := lt_of_not_ge fun h => (not_le.mpr hlt) (Nat.factorial_le h)
  omega

end OMA.R_Erdos820_erdos_820_R1_H2_R1_H2_R1
