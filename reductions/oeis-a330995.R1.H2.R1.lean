import OMAReductions.R_oeis_a330995_R1
import Mathlib

-- Reduction oeis-a330995.R1.H2.R1 of step oeis-a330995.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a330995_R1_H2_R1

-- A330995. Let E be the signed pentagonal series.
--
-- The two coefficient sequences come from E⁻¹ and E(X²) E⁻¹.
-- The finite_part proof checks the two convolutions through index 127.
-- Modulo 2 we get a separate unconditional result in unbounded_success.
-- For k = 49m+4 the coefficient at g(k)+3 forces a witness at least
-- 2k+2, where g is the generalized pentagonal number.
--
-- At any remaining exceptional index the strict count divides the
-- unrestricted count. Write the strict count as s r, putting all prime
-- powers with base at most n² into s.
--
-- If s ≥ n², it has a divisor between n² and n⁴. After deleting all
-- moduli at most n, the divisors of this intermediate divisor still
-- carry totient mass at least n²/3. H1 bounds the mass across the
-- entire dyadic interval using one truncated integer geometric sum.
--
-- If s < n², the subset injection and tilted product bound force r
-- into the window in H2. Every positive index through n is a unit
-- modulo r. Differentiation therefore shows that E^r is 1 through
-- degree n, even for a composite r. The two coefficients tested in
-- H2 would then both vanish. Small shared factors are allowed.

open Finset Nat.Partition PowerSeries
open scoped PowerSeries.WithPiTopology

def H1 : Prop :=
  ∀ j : ℕ, 7 ≤ j →
  let N := 2^j
  let E := PowerSeries.pentagonalSeries ℤ
  let T := ∑ i ∈ Finset.range (2*N), (1-E)^i
  let V := T * PowerSeries.expand 2 (by decide) E
  let score := fun n : ℕ =>
      if coeff n E ≠ 0 ∨ 2 ∣ coeff n T then
        ∑ c ∈ Finset.Ioc n (n^4),
          if (∀ p ∈ c.primeFactors, p ≤ n^2) ∧ (c:ℤ) ∣ coeff n T ∧ (c:ℤ) ∣ coeff n V
          then Nat.totient c else 0
      else 0
  3 * (∑ n ∈ Finset.Ico N (2*N), score n) < N^2

def H2 : Prop :=
  ∀ r : ℕ, 1 < r → ∀ n : ℕ, 128 ≤ n →
  (∀ p : ℕ, p.Prime → p ∣ r → n^2 < p) →
  2^(2*n.sqrt-4) < n^2*r → r ≤ 2^(3*(n.sqrt+1)) →
  let E := PowerSeries.pentagonalSeries (ZMod r)
  let T := E^(r-1)
  coeff n T ≠ 0 ∨ coeff n (T * PowerSeries.expand 2 (by decide) E) ≠ 0

open OMA.S_oeis_a330995 (P Q a)

lemma strict_pos {n : ℕ} (hn : 0 < n) : 0 < Q n := by
  apply card_pos.mpr
  refine ⟨indiscrete n,?_⟩
  simp [distincts,indiscrete_parts hn.ne']

lemma integer_test {n : ℕ} (hn : 0 < n) : a n = 1 ↔ Q n ∣ P n := by
  have hq : (Q n : ℚ) ≠ 0 := by exact_mod_cast (strict_pos hn).ne'
  unfold a
  constructor
  · intro ha
    let u := ((P n : ℚ) / Q n).num
    have hu : (u:ℚ) = (P n : ℚ) / Q n := (Rat.den_eq_one_iff _).mp ha
    apply Int.natCast_dvd_natCast.mp
    refine ⟨u,?_⟩
    have h : (P n:ℚ) = (Q n:ℚ)*u := by rw [mul_comm, (eq_div_iff hq).mp hu]
    exact_mod_cast h
  · rintro ⟨m,hm⟩
    rw [hm,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ hq]
    simp

lemma parity_obstruction {n : ℕ} (hn : 0 < n)
    (hx : (P n : ZMod 2) ≠ 0) (hy : (Q n : ZMod 2) = 0) : a n ≠ 1 := by
  intro h
  exact hx ((ZMod.natCast_eq_zero_iff _ _).mpr
    (((ZMod.natCast_eq_zero_iff _ _).mp hy).trans ((integer_test hn).mp h)))

lemma p_euler (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    (PowerSeries.mk fun n => (P n : R)) * pentagonalSeries R = 1 := by
  have hP : HasProd (fun i : ℕ => ∑' j : ℕ, (X:R⟦X⟧)^((i+1)*j))
      (PowerSeries.mk fun n => (P n : R)) := by
    simpa [restricted,P] using hasProd_powerSeriesMk_card_restricted R (fun _ => True)
  have h1 (i : ℕ) : (∑' j : ℕ, (X:R⟦X⟧)^((i+1)*j)) * (1-X^(i+1)) = 1 := by
    simp_rw [pow_mul]
    let y := (X:R⟦X⟧)^(i+1)
    have h0 : constantCoeff y = 0 := by simp [y]
    have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
    have h := hs.tsum_eq_zero_add
    simp only [pow_zero,pow_succ,hs.tsum_mul_right] at h
    change (∑' j : ℕ, y^j)*(1-y) = 1
    rw [mul_sub,mul_one,sub_eq_iff_eq_add]
    exact h
  have ht := hP.mul (WithPiTopology.hasProd_one_sub_X_pow R)
  simp only [h1] at ht
  exact ht.unique hasProd_one

lemma q_euler :
    (PowerSeries.mk fun n => (Q n : ZMod 2)) = pentagonalSeries (ZMod 2) := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have he := WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have hq := hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (by decide : 0 < 2)
  simp only [countRestricted_two, Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,mul_zero,mul_one,pow_zero] at hq
  have hneg : -(1:(ZMod 2)⟦X⟧) = 1 := by
    simpa only [map_neg,map_one] using congrArg (C : ZMod 2 →+* (ZMod 2)⟦X⟧)
      (by decide : -(1:ZMod 2) = 1)
  have hs (y : (ZMod 2)⟦X⟧) : 1-y = 1+y := by
    rw [sub_eq_add_neg,← neg_one_mul y,hneg,one_mul]
  simp only [hs] at he
  exact hq.unique he

lemma strict_parity (n : ℕ) : (Q n : ZMod 2) = 0 ↔ n ∉ Set.range pentagonal := by
  have h := congrArg (coeff n) q_euler
  rw [coeff_mk] at h
  rw [h,coeff_pentagonalSeries_eq_zero_iff]

lemma parity_convolution {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range (m+1), (P i : ZMod 2) * (Q (m-i) : ZMod 2) = 0 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hh := congrArg (coeff m) (p_euler (ZMod 2))
  rw [← q_euler,coeff_mul,coeff_one,if_neg hm.ne',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (PowerSeries.mk fun n => (P n : ZMod 2)).coeff i *
      (PowerSeries.mk fun n => (Q n : ZMod 2)).coeff j)] at hh
  simpa only [coeff_mk] using hh

lemma pent_twice (j : ℤ) : 2 * (pentagonal j : ℤ) = j*(3*j-1) := by
  have he : 2 ∣ j*(3*j-1) := by
    rcases Int.even_or_odd j with ⟨b,hb⟩|⟨b,hb⟩
    · exact ⟨b*(3*j-1), by rw [hb]; ring⟩
    · exact ⟨j*(3*b+1), by rw [hb]; ring⟩
  have hp : 0 ≤ j*(3*j-1) := by
    rcases le_or_gt j 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  rw [pentagonal_def,Int.toNat_of_nonneg (by omega),mul_comm,Int.ediv_mul_cancel he]

lemma pent_square (j : ℤ) : 24 * (pentagonal j : ℤ) + 1 = (6*j-1)^2 := by
  linear_combination 12 * pent_twice j

lemma pent_gap {k : ℕ} (hk : 4 ≤ k) (j : ℤ)
    (hj : pentagonal j ≤ pentagonal k + 3) (hne : pentagonal j ≠ pentagonal k) :
    pentagonal j + 2*k ≤ pentagonal k + 1 := by
  have hj' := pent_twice j
  have hk' := pent_twice k
  have hu : j ≠ k := fun h => hne (congrArg pentagonal h)
  rcases lt_or_ge j (k:ℤ) with h|h
  · by_cases h' : -(k:ℤ) < j
    · have h1 : 0 ≤ (k:ℤ)-1-j := by omega
      have h2 : 0 ≤ 3*((k:ℤ)-1+j) := by omega
      have h3 := mul_nonneg h1 h2
      have he : (pentagonal j:ℤ) + 2*k ≤ (pentagonal k:ℤ) + 1 := by
        nlinarith
      exact_mod_cast he
    · have h1 : 0 ≤ -(k:ℤ)-j := by omega
      have h2 : 0 ≤ 3*((k:ℤ)-j)+1 := by omega
      have h3 := mul_nonneg h1 h2
      have he : (pentagonal k:ℤ) + k ≤ (pentagonal j:ℤ) := by nlinarith
      omega
  · have h1 : 0 ≤ j-((k:ℤ)+1) := by omega
    have h2 : 0 ≤ 3*((k:ℤ)+1+j)-1 := by omega
    have h3 := mul_nonneg h1 h2
    have he : (pentagonal k:ℤ) + k ≤ (pentagonal j:ℤ) := by nlinarith
    omega

lemma square_pair_seven {a b : ℤ} (h : 7 ∣ a^2 + b^2) : 49 ∣ a^2 + b^2 := by
  have hf : ∀ x y : ZMod 7, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have hz : ((a^2+b^2:ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hz
  obtain ⟨hx,hy⟩ := hf _ _ hz
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  exact ⟨u^2+v^2,by rw [hu,hv]; norm_num; ring⟩

lemma no_pair (m : ℕ) (i j : ℤ) :
    pentagonal i + pentagonal j ≠ pentagonal ((49*m+4:ℕ):ℤ) + 3 := by
  intro he
  have he' : (pentagonal i:ℤ) + pentagonal j =
      (pentagonal ((49*m+4:ℕ):ℤ):ℤ) + 3 := by exact_mod_cast he
  have hx : (6*i-1)^2 + (6*j-1)^2 =
      49 * (1764*(m:ℤ)^2 + 276*m + 12) + 14 := by
    rw [← pent_square,← pent_square]
    have ht := pent_square ((49*m+4:ℕ):ℤ)
    push_cast at ht he'
    linear_combination 24*he' + ht
  have hd : 7 ∣ (6*i-1)^2+(6*j-1)^2 := by rw [hx]; omega
  have h := square_pair_seven hd
  rw [hx] at h
  omega

set_option maxHeartbeats 600000 in
lemma three_odd : (P 3 : ZMod 2) ≠ 0 := by
  have h0 : (P 0:ZMod 2) = 1 := by simp [P,Fintype.card_unique]
  have ho (j : ℤ) : (Q (pentagonal j) : ZMod 2) = 1 := by
    have hx : (Q (pentagonal j) : ZMod 2) ≠ 0 := fun h => (strict_parity _).mp h ⟨j,rfl⟩
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hx
  have hq0 : (Q 0:ZMod 2) = 1 := by rw [← show pentagonal 0 = 0 by decide]; exact ho _
  have hq1 : (Q 1:ZMod 2) = 1 := by rw [← show pentagonal 1 = 1 by decide]; exact ho _
  have hq2 : (Q 2:ZMod 2) = 1 := by simpa only [show pentagonal (-1) = 2 by decide] using ho (-1)
  have hq3 : (Q 3:ZMod 2) = 0 := by
    rw [strict_parity]
    rintro ⟨j,hj⟩
    have hh := pent_square j
    rw [hj] at hh
    have h : 6*j-1 ≤ 8 ∧ -8 ≤ 6*j-1 := by
      constructor <;> by_contra! ht <;> norm_num at hh <;> nlinarith
    have hu : -1 ≤ j := by omega
    have hv : j ≤ 1 := by omega
    interval_cases j <;> norm_num at hh
  have h2 := parity_convolution (m:=2) (by decide)
  have h3 := parity_convolution (m:=3) (by decide)
  norm_num [sum_range_succ,h0,hq0,hq1,hq2,hq3] at h2 h3
  intro h
  rw [h] at h3
  apply one_ne_zero (α:=ZMod 2)
  linear_combination h2 - h3

/-- In each of these explicit windows a strict partition count is even
while the unrestricted count is odd. -/
lemma parity_window (m : ℕ) :
    let k := 49*m+4
    let t := pentagonal (k:ℤ)+3
    ∃ i : ℕ, 2*k+2 ≤ i ∧ i ≤ t ∧ (P i : ZMod 2) ≠ 0 ∧ (Q i : ZMod 2) = 0 := by
  intro k t
  have hk : 4 ≤ k := by unfold k; omega
  have ht : 3 ≤ t := by unfold t; omega
  by_contra! hx
  have he : ∀ i ∈ range (t+1), i ≠ 3 → (P i : ZMod 2) * (Q (t-i):ZMod 2) = 0 := by
    intro i hi hi3
    have hit : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hp : (P i : ZMod 2) = 0
    · rw [hp,zero_mul]
    apply mul_eq_zero.mpr
    right
    rw [strict_parity]
    rintro ⟨j,hj⟩
    have hji : pentagonal j + i = pentagonal (k:ℤ)+3 := by
      change _ = t
      rw [hj,Nat.sub_add_cancel hit]
    have hg := pent_gap hk j (by omega) (by omega)
    apply hx i (by omega) hit hp
    rw [strict_parity]
    rintro ⟨a,ha⟩
    apply no_pair m j a
    rw [ha]
    exact hji
  have h := parity_convolution (m:=t) (by omega)
  rw [sum_eq_single_of_mem 3 (mem_range.mpr (by omega)) he] at h
  have hc : (Q (t-3):ZMod 2) ≠ 0 := by
    intro h0
    apply (strict_parity _).mp h0
    exact ⟨k,by simp [t]⟩
  exact mul_ne_zero three_odd hc h

lemma unbounded_success (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 30 < n ∧ a n ≠ 1 := by
  obtain ⟨n,hn,_,hp,hq⟩ := parity_window (N+1)
  exact ⟨n,by omega,by omega,parity_obstruction (by omega) hp hq⟩

lemma strict_euler (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    (PowerSeries.mk fun n => (Q n : R)) * pentagonalSeries R =
      PowerSeries.expand 2 (by decide) (pentagonalSeries R) := by
  have hc : Continuous (PowerSeries.expand (R:=R) 2 (by decide)) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    rw [ContinuousAt,WithPiTopology.tendsto_iff_coeff_tendsto R]
    intro n
    by_cases hn : 2 ∣ n
    · simp only [coeff_expand,if_pos hn]
      exact (WithPiTopology.continuous_coeff R _).continuousAt
    · simp only [coeff_expand,if_neg hn]
      exact tendsto_const_nhds
  have he := WithPiTopology.hasProd_one_sub_X_pow R
  have ht := he.map (PowerSeries.expand 2 (by decide)) hc
  have hq := hasProd_powerSeriesMk_card_countRestricted R (by decide : 0 < 2)
  simp only [countRestricted_two,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    mul_zero,mul_one,pow_zero] at hq
  have hu := hq.mul he
  have hid (i : ℕ) : (1+(X:R⟦X⟧)^(i+1)) * (1-X^(i+1)) =
      PowerSeries.expand 2 (by decide) (1-X^(i+1)) := by
    rw [map_sub,map_one,map_pow,expand_X,← pow_mul,mul_comm 2,pow_mul]
    ring
  simp only [hid] at hu
  exact hu.unique ht

lemma trunc_coeff {R : Type} [CommRing R] {A B T E : R⟦X⟧} {b n : ℕ}
    (h : n < b) (ha : A*E = B) (ht : X^b ∣ (1 - T*E)) :
    coeff n (T*B) = coeff n A := by
  have hd : X^b ∣ A - T*B := by
    rw [← ha,show A-T*(A*E) = (1-T*E)*A by ring]
    exact dvd_mul_of_dvd_left ht _
  have hz := X_pow_dvd_iff.mp hd n h
  rw [map_sub,sub_eq_zero] at hz
  exact hz.symm

lemma euler_tail (R : Type) [CommRing R] :
    (X:R⟦X⟧) ∣ 1 - pentagonalSeries R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h := congrArg constantCoeff (p_euler R)
  simp only [map_mul,map_one,constantCoeff_mk,P,Fintype.card_unique,Nat.cast_one,one_mul] at h
  rw [X_dvd_iff,map_sub,map_one,h,sub_self]

lemma trunc_pair {b n : ℕ} (hn : n < b) :
    let E := pentagonalSeries ℤ
    let T := ∑ j ∈ range b, (1-E)^j
    coeff n T = (P n:ℤ) ∧
      coeff n (T * PowerSeries.expand 2 (by decide) E) = (Q n:ℤ) := by
  intro E T
  have ht : X^b ∣ (1-T*E) := by
    have hu := geom_sum_mul_neg (1-E) b
    rw [sub_sub_cancel] at hu
    unfold T
    rw [hu,sub_sub_cancel]
    exact pow_dvd_pow_of_dvd (euler_tail ℤ) b
  have hp := trunc_coeff hn (p_euler ℤ) ht
  have hq := trunc_coeff hn (strict_euler ℤ) ht
  rw [mul_one,coeff_mk] at hp
  rw [coeff_mk] at hq
  exact ⟨hp,hq⟩

/-- Low coefficients of a power in composite characteristic.
The positive indices up to n are units even when r has square factors. -/
lemma flat_power {n r : ℕ} (hr : ∀ p : ℕ, p.Prime → p ∣ r → n^2 < p)
    (E : (ZMod r)⟦X⟧) (he : constantCoeff E = 1) :
    X^(n+1) ∣ 1 - E^r := by
  have hz : (r : (ZMod r)⟦X⟧) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (C : ZMod r →+* (ZMod r)⟦X⟧) (ZMod.natCast_self r)
  have hd : derivative (ZMod r) (E^r) = 0 := by
    rw [derivative_pow,hz,zero_mul,zero_mul]
  rw [X_pow_dvd_iff]
  rintro (_|i) hi
  · rw [coeff_zero_eq_constantCoeff,map_sub,map_one,map_pow,he,one_pow,sub_self]
  · have hu : IsUnit ((i+1:ℕ) : ZMod r) := by
      apply (ZMod.isUnit_iff_coprime _ _).mpr
      apply Nat.coprime_of_dvd
      intro p hp hpi hpr
      have hle := Nat.le_of_dvd (Nat.succ_pos i) hpi
      have hn := Nat.le_self_pow (by decide : 2 ≠ 0) n
      have hgt := hr p hp hpr
      omega
    have h := congrArg (coeff i) hd
    rw [coeff_derivative,map_zero,← Nat.cast_succ] at h
    have hh : coeff (i+1) (E^r) = 0 :=
      hu.mul_left_inj.mp (by rw [h,zero_mul])
    rw [map_sub,coeff_one,if_neg (Nat.succ_ne_zero i),hh,sub_self]

lemma split_by_primes (b : ℕ) {g : ℕ} (hg : 0 < g) :
    ∃ s r : ℕ, g = s*r ∧
      (∀ p : ℕ, p.Prime → p ∣ s → p ≤ b) ∧
      (∀ p : ℕ, p.Prime → p ∣ r → b < p) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases hall : ∀ p : ℕ, p.Prime → p ∣ g → b < p
    · exact ⟨1,g, by simp,fun p hp h => (hp.not_dvd_one h).elim,hall⟩
    push Not at hall
    obtain ⟨p,hp,hd,hb⟩ := hall
    obtain ⟨s,r,he,hs,hr⟩ := ih (g/p) (Nat.div_lt_self hg hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hg hd) hp.pos)
    refine ⟨p*s,r,?_,?_,hr⟩
    · rw [mul_assoc,← he,Nat.mul_div_cancel' hd]
    · intro q hq hqd
      rcases hq.dvd_mul.mp hqd with h|h
      · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
      · exact hs q hq h

lemma rough_pair {r n : ℕ} (hr : 1 < r)
    (h : ∀ p : ℕ, p.Prime → p ∣ r → n^2 < p) :
    let E := pentagonalSeries (ZMod r)
    let T := E^(r-1)
    coeff n T = (P n : ZMod r) ∧
      coeff n (T * PowerSeries.expand 2 (by decide) E) = (Q n : ZMod r) := by
  intro E T
  let : TopologicalSpace (ZMod r) := ⊥
  have : DiscreteTopology (ZMod r) := ⟨rfl⟩
  have ht : X^(n+1) ∣ (1-T*E) := by
    unfold T
    rw [← pow_succ,Nat.sub_add_cancel hr.le]
    apply flat_power h
    have h0 := X_dvd_iff.mp (euler_tail (ZMod r))
    rw [map_sub,map_one,sub_eq_zero] at h0
    exact h0.symm
  have hP := trunc_coeff (Nat.lt_succ_self n) (p_euler (ZMod r)) ht
  have hQ := trunc_coeff (Nat.lt_succ_self n) (strict_euler (ZMod r)) ht
  rw [mul_one,coeff_mk] at hP
  rw [coeff_mk] at hQ
  exact ⟨hP,hQ⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- The two base-2^32 integers give candidate digits only. Both complete
Euler convolutions and every claimed residue are checked by the kernel. -/
lemma check_initial :
  ∃ (e : ℕ → ℤ) (p q : ℕ → ℕ),
  (∀ j : Fin 19, e (pentagonal (j.val - 9 : ℤ)) = ((j.val - 9 : ℤ).negOnePow : ℤ)) ∧
  (∀ t : Fin 128, e t.val ≠ 0 → ∃ j : Fin 19, pentagonal (j.val - 9 : ℤ) = t.val) ∧
  (∀ t : Fin 128, 30 < t.val → ¬ q t.val ∣ p t.val) ∧
  (∀ t : Fin 128, ∑ i ∈ range (t.val+1), e i * (p (t.val-i) : ℤ) = if t.val = 0 then 1 else 0) ∧
  (∀ t : Fin 128, ∑ i ∈ range (t.val+1), e i * (q (t.val-i) : ℤ) =
    if 2 ∣ t.val then e (t.val / 2) else 0) := by
  let e := fun i : ℕ => ((((1272602360385517289584260546721 : ℕ) / 2^i) % 2 : ℕ) : ℤ) -
      ((((85236745229707882646275701420406640646 : ℕ) / 2^i) % 2 : ℕ) : ℤ)
  let p := fun i : ℕ => (951717690078933051261852089978899205079924959511653962369607325901561909476701252907586325266580107455517685565566531271551069779559091525450458153175930995567595414147122085852703158328873942963027759583831439774273192808435534544281602651025729002096821067466039280377531937799916671392647469847022924818710968602409702517536575288271754834346347895054529419818643209618649679514535343026855452658519279318838803733278882817535055352242918641613997186798524473072114840023977729098344555731416152382156393256852259100922729593195665273915961519336890374145534971427388464196486403188306370259102859138158890980801726611764092649146006388758986918605239298725954354068181475401071169335913096181385113804476249603028939925837646849191140162340721978694986756094081165509348193080392798165436092308134327013169550113381505888378198161100585494471851791952573026577736954266070253489548591801486847362116314720868243014967187883590735782359968142319324774871011038036261389667122199929013152610838069179172773790544434891650945527271490277944379375265067015076625341110922902495398890762282071091204098657723578003361867559051811300489820755800440445145846134675109335411530809446380878917420135612507018224697464769883823072381763585 : ℕ) / (4294967296^i) % 4294967296
  let q := fun i : ℕ => (905892062826548468596399459689941688224007215459136382386698442496474921737546834843147747158666675450785109046968861901616837552087145130185894967647174530462634484204321860002757190067443183887798272258402067510878462897005768186699679347869080321407990880166437200885107790657560523207619776506161922942023725535090558732977340244390244950260099516877300953622645756478236212877590002824095361609030846564018867587453565378432630170448941453987119329677679606974744308051687990931243730811177014297714383815732921048572246786077900237238191812312163636565500838576975962082588281838975654197235036832650507620172049290493210771493227310168650715387767150370980983918774949739693761800503345215628028021817382312722490757843448081983224314154219062390906431199271759700240224874681950543036252561238664271043994516285729079338569009628242905460368057075522773359606049800033182236922097356599066629509292501631941006515172889440891744770808313973162951463262477498487529959814922424211900530721455932312775225331849859810410441033618378364654588074247019379222505862468736941896971444890235173055703281172548367955899726800208451315950579587184927356510965131654888140002855701094311046358472874293044623907653788650215686799361 : ℕ) / (4294967296^i) % 4294967296
  refine ⟨e,p,q,?_,?_,?_,?_,?_⟩ <;> simp only [e,p,q] <;> decide +kernel

lemma mask_correct (e : ℕ → ℤ)
    (signs : ∀ j : Fin 19, e (pentagonal (j.val - 9 : ℤ)) = ((j.val - 9 : ℤ).negOnePow : ℤ))
    (support : ∀ t : Fin 128, e t.val ≠ 0 → ∃ j : Fin 19, pentagonal (j.val - 9 : ℤ) = t.val)
    {n : ℕ} (hn : n < 128) : coeff n (pentagonalSeries ℤ) = e n := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    have hs := pent_square k
    have h1 : -9 ≤ k := by
      by_contra! hh
      have h2 : 6*k-1 ≤ -61 := by omega
      nlinarith
    have h2 : k ≤ 9 := by
      by_contra! hh
      have h3 : 59 ≤ 6*k-1 := by omega
      nlinarith
    let j : Fin 19 := ⟨(k+9).toNat, by omega⟩
    have hj := signs j
    rw [show (j.val:ℤ)-9 = k by unfold j; simp; omega] at hj
    rw [coeff_pentagonalSeries_pentagonal,hj,Int.cast_id]
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    symm
    by_contra he
    obtain ⟨j,hj⟩ := support ⟨n,hn⟩ he
    exact h ⟨_,hj⟩

lemma inverse_transfer (U V B : ℤ⟦X⟧)
    (hu : U * pentagonalSeries ℤ = B) (hv : X^128 ∣ pentagonalSeries ℤ * V - B)
    {n : ℕ} (hn : n < 128) : coeff n U = coeff n V := by
  let I := PowerSeries.mk fun n => (P n : ℤ)
  have hi : I * pentagonalSeries ℤ = 1 := p_euler ℤ
  have h : X^128 ∣ V - U := by
    have hw : V-U = I * (pentagonalSeries ℤ * V - B) := by
      rw [mul_sub,← mul_assoc,hi,one_mul,← hu,mul_left_comm I U,hi,mul_one]
    rw [hw]
    exact dvd_mul_of_dvd_right hv I
  have hx := X_pow_dvd_iff.mp h n hn
  rw [map_sub,sub_eq_zero] at hx
  exact hx.symm

lemma finite_part {n : ℕ} (hn : 30 < n) (h : n < 128) : a n ≠ 1 := by
  obtain ⟨e,p,q,hs,hm,ht,hp,hq⟩ := check_initial
  have hx (w : ℕ → ℕ) (B : ℤ⟦X⟧)
      (hh : ∀ t : Fin 128, ∑ i ∈ range (t.val+1), e i * (w (t.val-i) : ℤ) = coeff t.val B) :
      X^128 ∣ pentagonalSeries ℤ * (PowerSeries.mk fun i => (w i : ℤ)) - B := by
    rw [X_pow_dvd_iff]
    intro m hm'
    rw [map_sub,sub_eq_zero,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (pentagonalSeries ℤ) * coeff j (PowerSeries.mk fun i => (w i : ℤ)))]
    apply Eq.trans _ (hh ⟨m,hm'⟩)
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [mask_correct e hs hm (by omega : i < 128),coeff_mk]
  have h1 := inverse_transfer _ _ _ (p_euler ℤ)
    (hx p 1 (by intro t; rw [coeff_one]; exact hp t)) h
  have h2 := inverse_transfer _ _ _ (strict_euler ℤ)
    (hx q _ (by
      intro t
      rw [coeff_expand,mask_correct e hs hm (by omega : t.val/2 < 128)]
      exact hq t)) h
  simp only [coeff_mk,Int.natCast_inj] at h1 h2
  rw [ne_eq,integer_test (by omega),h1,h2]
  exact ht ⟨n,h⟩ hn

/-- Add a single large part to a small subset, which can then be recovered by size. -/
lemma lift_subsets (b n : ℕ) :
    Finset.card (((Icc 1 b).powerset).filter (fun s => s.sum id + b < n)) ≤ Q n := by
  let T := ((Icc 1 b).powerset).filter (fun s => s.sum id + b < n)
  have hb (s : T) {i : ℕ} (hi : i ∈ s.val) : 1 ≤ i ∧ i ≤ b :=
    mem_Icc.mp ((mem_powerset.mp (mem_filter.mp s.property).1) hi)
  have hn (s : T) : b < n - s.val.sum id := by
    have := (mem_filter.mp s.property).2
    omega
  let f : T → Nat.Partition n := fun s =>
    ⟨(n-s.val.sum id) ::ₘ s.val.val, by
      intro i hi
      rw [Multiset.mem_cons] at hi
      rcases hi with h|h
      · rw [h]; exact Nat.zero_lt_of_lt (hn s)
      · exact (hb s h).1, by
      rw [Multiset.sum_cons,Finset.sum_val]
      have := hn s
      omega⟩
  have hm (s : T) : f s ∈ distincts n := by
    rw [distincts,mem_filter]
    refine ⟨mem_univ _,Multiset.nodup_cons.mpr ⟨?_,s.val.nodup⟩⟩
    intro hi
    exact (hn s).not_ge (hb s hi).2
  have hmem (s : T) (i : ℕ) : i ∈ s.val ↔ i ∈ (f s).parts ∧ i ≤ b := by
    change _ ↔ i ∈ (n-s.val.sum id) ::ₘ s.val.val ∧ i ≤ b
    rw [Multiset.mem_cons]
    refine ⟨fun hi => ⟨Or.inr hi,(hb s hi).2⟩,?_⟩
    rintro ⟨h|h,hi⟩
    · exact False.elim ((hn s).not_ge (h ▸ hi))
    · exact h
  apply Finset.card_le_card_of_injective (f:=fun s : T => (⟨f s,hm s⟩ : distincts n))
  intro s t he
  have h : f s = f t := congrArg Subtype.val he
  apply Subtype.ext
  ext i
  rw [hmem s,hmem t,h]

lemma half_powerset (b n : ℕ) (h : (b+1)*b + 4*b < 4*n) :
    2^b ≤ 2 * Q n := by
  let I := Icc 1 b
  let good := fun s : Finset ℕ => s.sum id + b < n
  have hsum : I.sum id * 2 ≤ (b+1)*b := by
    have hs : I ⊆ range (b+1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
    have hu : I.sum id ≤ (range (b+1)).sum id := sum_le_sum_of_subset hs
    have hx : (range (b+1)).sum id * 2 = (b+1)*b := by
      simpa only [id, Nat.add_sub_cancel] using sum_range_id_mul_two (b+1)
    omega
  have hbad : Finset.card (I.powerset.filter (fun s => ¬good s)) ≤ Finset.card (I.powerset.filter good) := by
    apply Finset.card_le_card_of_injOn (fun s => I \ s)
    · intro s hs
      obtain ⟨hs,hg⟩ := mem_filter.mp hs
      have he : (I \ s).sum id + s.sum id = I.sum id := sum_sdiff (mem_powerset.mp hs)
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr sdiff_subset,?_⟩
      change (I \ s).sum id + b < n
      unfold good at hg
      omega
    · intro s hs t ht he
      have hx := congrArg (fun u => I \ u) he
      dsimp only at hx
      rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ht).1)] at hx
  have hh := card_filter_add_card_filter_not (s:=I.powerset) good
  have hcard : Finset.card I = b := by simp [I,Nat.card_Icc]
  rw [card_powerset,hcard] at hh
  have hgood : Finset.card (I.powerset.filter good) ≤ Q n := lift_subsets b n
  omega

lemma block_lower {m n : ℕ} (hm : 5 ≤ m) (hn : m*m ≤ n) :
    (2:ℕ)^(2*m-4) ≤ Q n := by
  have h : (2*m-3+1)*(2*m-3) + 4*(2*m-3) < 4*n := by
    have hb : 2*m-3+3 = 2*m := by omega
    nlinarith
  have hQ := half_powerset _ _ h
  rw [show 2*m-3 = (2*m-4)+1 by omega,pow_succ] at hQ
  omega

lemma fourth_below {m : ℕ} (hm : 9 ≤ m) : (m+1)^4 ≤ 2^(2*m-4) := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show 2*(m+1)-4 = (2*m-4)+2 by omega,pow_add]
    have h : (m+1+1)^4 ≤ (m+1)^4*4 := by
      have h2 : 3*(m+1+1) ≤ 4*(m+1) := by omega
      nlinarith only [Nat.pow_le_pow_left h2 4,Nat.zero_le ((m+1)^4)]
    norm_num
    omega

lemma strict_square {n : ℕ} (hn : 81 ≤ n) : n^2 < Q n := by
  have hm : 9 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  calc
    _ < (n.sqrt + 1)^4 := by
      rw [show (n.sqrt+1)^4 = ((n.sqrt+1)^2)^2 by ring]
      exact Nat.pow_lt_pow_left (Nat.lt_succ_sqrt' n) (by decide)
    _ ≤ _ := (fourth_below hm).trans (block_lower (by omega) (Nat.sqrt_le n))

lemma strict_product (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Q n : ℝ) * r^n ≤ ∏ i ∈ Icc 1 n, (1+r^i) := by
  let f := fun p : Nat.Partition n => p.parts.toFinset
  have hp (p : Nat.Partition n) (h : p ∈ distincts n) : (f p).val = p.parts := by
    have hnd := (mem_filter.mp h).2
    exact Multiset.dedup_eq_self.mpr hnd
  have hi : Set.InjOn f (distincts n) := by
    intro a ha b hb he
    apply Nat.Partition.ext
    rw [← hp a ha,← hp b hb,he]
  have hs : (distincts n).image f ⊆ (Icc 1 n).powerset := by
    intro s h
    obtain ⟨p,hm,rfl⟩ := mem_image.mp h
    apply mem_powerset.mpr
    intro i h'
    have hh := Multiset.mem_toFinset.mp h'
    exact mem_Icc.mpr ⟨p.parts_pos hh,le_of_mem_parts hh⟩
  rw [prod_one_add]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun s _ _ => prod_nonneg (fun _ _ => pow_nonneg hr.le _)))
  rw [sum_image hi]
  calc
    _ = ∑ _p ∈ distincts n, r^n := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := by
      apply le_of_eq
      apply sum_congr rfl
      intro p hm
      have hx : ∑ i ∈ f p, i = n := by
        change (f p).sum id = n
        rw [← Finset.sum_val,hp p hm,p.parts_sum]
      rw [prod_pow_eq_pow_sum,hx]

lemma tilt_cost (n : ℕ) {m : ℝ} (hm : 0 < m) :
    let r := m/(m+1)
    ∏ i ∈ Icc 1 n, (1+r^i) ≤ Real.exp m := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hs : (∑ i ∈ Icc 1 n, r^i) ≤ m := by
    have h := geom_sum_mul_neg r (n+1)
    have he : range (n+1) = insert 0 (Icc 1 n) := by
      ext i
      rw [mem_range,mem_insert,mem_Icc]
      omega
    rw [he,sum_insert (by simp),pow_zero] at h
    have h1 : 1-r = 1/(m+1) := by unfold r; field_simp; ring
    rw [h1,← mul_div_assoc,mul_one,div_eq_iff (by positivity)] at h
    nlinarith [mul_nonneg (pow_pos hr (n+1)).le (by linarith : 0 ≤ m+1)]
  apply le_trans _ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- The upper cutoff on prime tests grows exponentially in √n. -/
lemma strict_upper (n : ℕ) : Q n ≤ 2^(3*(n.sqrt+1)) := by
  let m : ℕ := n.sqrt+1
  have hm : (0:ℝ) < m := by unfold m; positivity
  let r := (m:ℝ) / ((m:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hc : (Q n:ℝ)*r^n ≤ Real.exp m :=
    (strict_product n hr).trans (tilt_cost n hm)
  have hi : r⁻¹ ≤ Real.exp (1/(m:ℝ)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold r
    rw [inv_div]
    field_simp
    linarith
  have hu : (r⁻¹)^n ≤ Real.exp m := by
    apply (pow_le_pow_left₀ (inv_pos.mpr hr).le hi n).trans
    rw [← Real.exp_nat_mul,mul_one_div]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hm]
    exact_mod_cast (Nat.lt_succ_sqrt n).le
  have he : Real.exp 2 ≤ 2^3 := by
    have hb : Real.exp 1 < 2.75 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hq : (Q n:ℝ) ≤ (2:ℝ)^(3*m) := by
    calc
      _ = ((Q n:ℝ) * r^n) * (r⁻¹)^n := by rw [inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ hr.ne')]
      _ ≤ Real.exp m * Real.exp m := mul_le_mul hc hu (by positivity) (Real.exp_pos _).le
      _ = Real.exp 2 ^ m := by rw [← Real.exp_add,← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he m
  exact_mod_cast hq

/-- If all prime factors are at most B, there is no jump over the
whole interval from B to B² in the divisor lattice. -/
lemma intermediate_divisor {b g : ℕ} (hb : 2 ≤ b) (hg : b ≤ g)
    (hp : ∀ p : ℕ, p.Prime → p ∣ g → p ≤ b) : ∃ d, d ∣ g ∧ b ≤ d ∧ d ≤ b^2 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    obtain ⟨p,hpr,hpg⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 by omega)
    have hpb := hp p hpr hpg
    have hd : g/p ∣ g := Nat.div_dvd_of_dvd hpg
    by_cases h : b ≤ g/p
    · obtain ⟨d,hd',h1,h2⟩ := ih (g/p) (Nat.div_lt_self (by omega) hpr.one_lt)
        h (fun q hq hq' => hp q hq (hq'.trans hd))
      exact ⟨d,hd'.trans hd,h1,h2⟩
    · refine ⟨g,dvd_refl _,hg,?_⟩
      calc
        g = g/p * p := (Nat.div_mul_cancel hpg).symm
        _ ≤ b*b := Nat.mul_le_mul (by omega) hpb
        _ = b^2 := (sq _).symm

/-- For d ≥ n², deleting all moduli through n retains at least a third
of the totient mass carried by the divisors of d. -/
lemma mass_above {d n : ℕ} (hn : 3 ≤ n) (hd : n^2 ≤ d) :
    n^2 ≤ 3 * (∑ c ∈ d.divisors.filter (fun c => n < c), c.totient) := by
  have hsubset : d.divisors.filter (fun c => ¬ n < c) ⊆ range (n+1) := by
    intro c hc
    exact mem_range.mpr (by have := (mem_filter.mp hc).2; omega)
  have small : (∑ c ∈ d.divisors.filter (fun c => ¬ n < c), c.totient) ≤
      ∑ c ∈ range (n+1), c := by
    exact le_trans (sum_le_sum (fun c _ => Nat.totient_le c)) (sum_le_sum_of_subset hsubset)
  have htotal := sum_filter_add_sum_filter_not d.divisors (fun c => n < c) Nat.totient
  rw [Nat.sum_totient] at htotal
  have hcount := sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at hcount
  have haux : 3*n ≤ n^2 := by nlinarith
  nlinarith only [htotal,hcount,haux,hd,small]

lemma divisor_weight {n d : ℕ} {u v : ℤ} (hn : 3 ≤ n)
    (hd : n^2 ≤ d) (hdb : d ≤ n^4) (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ n^2)
    (hu : (d:ℤ) ∣ u) (hv : (d:ℤ) ∣ v) :
    let f := fun c : ℕ =>
      if (∀ p ∈ c.primeFactors, p ≤ n^2) ∧ (c:ℤ) ∣ u ∧ (c:ℤ) ∣ v then Nat.totient c else 0
    n^2 ≤ 3 * (∑ c ∈ Ioc n (n^4), f c) := by
  intro f
  let S := d.divisors.filter (fun c => n < c)
  have hc (c) (h : c ∈ S) : c ∣ d := (Nat.mem_divisors.mp (mem_filter.mp h).1).1
  have hsub : S ⊆ Ioc n (n^4) := by
    intro c h
    have hpos : 0 < d := lt_of_lt_of_le (by exact pow_pos (by omega : 0 < n) 2) hd
    exact mem_Ioc.mpr ⟨(mem_filter.mp h).2,(Nat.le_of_dvd hpos (hc c h)).trans hdb⟩
  have hf : ∑ c ∈ S, c.totient = ∑ c ∈ S, f c := by
    apply sum_congr rfl
    intro c h
    have hcd := hc c h
    have hcd' := Int.natCast_dvd_natCast.mpr hcd
    have hprime (p : ℕ) (hp : p ∈ c.primeFactors) : p ≤ n^2 :=
      hs p (Nat.mem_primeFactors.mp hp).1 ((Nat.mem_primeFactors.mp hp).2.1.trans hcd)
    unfold f
    rw [if_pos ⟨hprime,hcd'.trans hu,hcd'.trans hv⟩]
  exact (mass_above hn hd).trans (Nat.mul_le_mul_left _ (hf.le.trans (sum_le_sum_of_subset hsub)))

lemma power_window {n : ℕ} (hn : 128 ≤ n) :
    ∃ j : ℕ, 7 ≤ j ∧ 2^j ≤ n ∧ n < 2*2^j := by
  have h := Nat.log_mono_right (b:=2) hn
  have h7 : Nat.log 2 128 = 7 := by decide
  rw [h7] at h
  exact ⟨Nat.log 2 n,h,Nat.pow_log_le_self _ (by omega),by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _⟩

lemma large_exclusion (h₂ : H2) {n r : ℕ} (hn : 128 ≤ n)
    (hr : 1 < r) (hf : ∀ p : ℕ, p.Prime → p ∣ r → n^2 < p)
    (hsize : 2^(2*n.sqrt-4) < n^2*r) (hu : r ∣ P n) (hv : r ∣ Q n) : False := by
  obtain ⟨h1,h2⟩ := rough_pair hr hf
  have hmax := (Nat.le_of_dvd (strict_pos (by omega)) hv).trans (strict_upper n)
  rcases h₂ r hr n hn hf hsize hmax with hU|hV
  · exact hU (h1.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hu))
  · exact hV (h2.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hv))

lemma medium_exclusion (hmass : H1) {d n : ℕ} (hn : 128 ≤ n)
    (helig : coeff n (pentagonalSeries ℤ) ≠ 0 ∨ 2 ∣ P n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ n^2)
    (hlo : n^2 ≤ d) (hhi : d ≤ n^4) (hu : d ∣ P n) (hv : d ∣ Q n) : False := by
  obtain ⟨j,hj,hleft,hright⟩ := power_window hn
  let N := 2^j
  let E := PowerSeries.pentagonalSeries ℤ
  let T := ∑ i ∈ Finset.range (2*N), (1-E)^i
  let V := T * PowerSeries.expand 2 (by decide) E
  let score := fun n : ℕ =>
      if coeff n E ≠ 0 ∨ 2 ∣ coeff n T then
        ∑ c ∈ Finset.Ioc n (n^4),
          if (∀ p ∈ c.primeFactors, p ≤ n^2) ∧ (c:ℤ) ∣ coeff n T ∧ (c:ℤ) ∣ coeff n V
          then Nat.totient c else 0
      else 0
  have hT : coeff n T = (P n:ℤ) := (trunc_pair hright).1
  have hV : coeff n V = (Q n:ℤ) := (trunc_pair hright).2
  have hfilter : coeff n E ≠ 0 ∨ 2 ∣ coeff n T := by
    rw [hT]
    exact helig.imp_right (fun h => Int.natCast_dvd_natCast.mpr h)
  have hw : n^2 ≤ 3 * score n := by
    unfold score
    rw [if_pos hfilter,hT,hV]
    exact divisor_weight (by omega) hlo hhi hs (Int.natCast_dvd_natCast.mpr hu) (Int.natCast_dvd_natCast.mpr hv)
  have hc : score n ≤ ∑ i ∈ Ico N (2*N), score i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨hleft,hright⟩)
  have hb : 3 * (∑ i ∈ Ico N (2*N), score i) < N^2 := hmass j hj
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hleft 2).trans (hw.trans (Nat.mul_le_mul_left 3 hc)))) hb

lemma eligible_obstruction {n : ℕ} (hn : 0 < n) (hint : a n = 1) :
    coeff n (pentagonalSeries ℤ) ≠ 0 ∨ 2 ∣ P n := by
  by_cases h : n ∈ Set.range pentagonal
  · exact Or.inl (fun he => (coeff_pentagonalSeries_eq_zero_iff ℤ).mp he h)
  right
  by_contra hp
  exact parity_obstruction hn (fun h0 => hp ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    ((strict_parity _).mpr h) hint

lemma remaining (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 128 ≤ n) : a n ≠ 1 := by
  intro ha
  have hn' : 0 < n := by omega
  have hq := strict_pos hn'
  have hdiv := (integer_test hn').mp ha
  obtain ⟨s,r,he,hs,hr⟩ := split_by_primes (n^2) hq
  rcases le_or_gt (n^2) s with h|h
  · have hb : 2 ≤ n^2 := by nlinarith
    obtain ⟨d,hd,hd1,hd2⟩ := intermediate_divisor hb h hs
    have hdq : d ∣ Q n := hd.trans ⟨r,he⟩
    rw [← pow_mul] at hd2
    exact medium_exclusion h₁ hn (eligible_obstruction hn' ha)
      (fun p hpr hpd => hs p hpr (hpd.trans hd)) hd1 hd2 (hdq.trans hdiv) hdq
  · have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h0; rw [he,h0,mul_zero] at hq; omega)
    have hr1 : 1 < r := by
      by_contra! hle
      have hx := strict_square (show 81 ≤ n by omega)
      rw [he,show r = 1 by omega,mul_one] at hx
      omega
    have hsize : 2^(2*n.sqrt-4) < n^2*r := by
      have hm : 5 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      exact (block_lower hm (Nat.sqrt_le n)).trans_lt (he.trans_lt (Nat.mul_lt_mul_of_pos_right h hr0))
    have hrd : r ∣ Q n := ⟨s,he.trans (Nat.mul_comm s r)⟩
    exact large_exclusion h₂ hn hr1 hr hsize (hrd.trans hdiv) hrd

theorem main : H1 → H2 → OMA.R_oeis_a330995_R1.H2 := by
  intro h₁ h₂ n hn
  rcases lt_or_ge n 128 with hs|hs
  · exact finite_part hn hs
  exact remaining h₁ h₂ hs

end OMA.R_oeis_a330995_R1_H2_R1
