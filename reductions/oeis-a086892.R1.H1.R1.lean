import OMAReductions.R_oeis_a086892_R1
import Mathlib

-- Reduction oeis-a086892.R1.H1.R1 of step oeis-a086892.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a086892_R1_H1_R1

/-!
Two digit estimates sufficient for infinitely many Mersenne primes.

For each odd n at least 49, read n binary digits of t(n-2)/(2^n-1)
after the binary point, using the terminating expansion at integers.
The recurrence for t starts at 4 and sends x to x squared minus 2.

H1 sums the products of the signs of two digits over nonzero cyclic
shifts. H2 uses the fourth power of the mean sign, weighted by the
number of ones. Each estimate concerns running sums over all the rows.
Neither demands a pointwise bound.

The pair sum in a row is the square of its sign sum minus n. When
there is at least one 1, variance_bound controls the second moment
by the weighted fourth moment with an explicit error. Thus unbounded
excess in H1 together with the bound in H2 forces infinitely many
all-zero rows. The identities expand and empty_word relate such rows
to divisibility, and Mathlib supplies the Lucas–Lehmer criterion.

The two estimates remain conjectural. No independence assumption
on the binary digits is used.
-/

def H1 : Prop :=
  let t := Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => x^2-2)
  let bit := fun n j : ℕ => (2^(j+1) * t (n-2) / (2^n-1)) % 2
  let sig := fun n j => 1 - 2*(bit n j:ℝ)
  let pairs := fun n : ℕ => ∑ r ∈ (Finset.range n).erase 0, ∑ i ∈ Finset.range n, sig n i * sig n ((i+r)%n)
  ∀ C : ℝ, ∃ N : ℕ, C < ∑ n ∈ Finset.Icc 49 N with Odd n, (pairs n - 2*n) / (n:ℝ)^2

def H2 : Prop :=
  let t := Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => x^2-2)
  let w := fun n : ℕ => ∑ j ∈ Finset.range n, (2^(j+1) * t (n-2) / (2^n-1)) % 2
  let d := fun n : ℕ => 1 - 2*(w n:ℝ)/n
  ∃ C : ℝ, ∀ N : ℕ, (∑ n ∈ Finset.Icc 49 N with Odd n, ((w n:ℝ)*d n ^ 4 - 2/n)) ≤ C

/- Compare the iterate hint in Mersenne.infinitely_many_mersenne_primes.R1.H1.
   Here a direct two-way proof uses the public sequence. -/
lemma test_equiv {n : ℕ} (hn : 3 ≤ n) :
    Nat.Prime (2^n-1) ↔ ((2^n-1 : ℕ) : ℤ) ∣ LucasLehmer.s (n-2) := by
  have h : Nat.Prime (2^n-1) ↔ LucasLehmerTest n :=
    ⟨lucas_lehmer_necessity n hn,lucas_lehmer_sufficiency n (by omega)⟩
  rw [h]
  unfold LucasLehmerTest LucasLehmer.lucasLehmerResidue
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [LucasLehmer.sZMod_eq_s,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma step (j : ℕ) : LucasLehmer.s (j+1) = LucasLehmer.s j ^ 2 - 2 := rfl

open Finset

lemma expand (x M k : ℕ) :
    2^(k+1)*x/M = 2*(2^k*x/M) + (2^(k+1)*x/M)%2 := by
  have he : (2^(k+1)*x/M)/2 = 2^k*x/M := by
    rw [Nat.div_div_eq_div_mul,mul_comm M,← Nat.div_div_eq_div_mul,
      pow_succ, mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have h := Nat.mod_add_div (2^(k+1)*x/M) 2
  omega

lemma empty_word (x M n : ℕ) (hw : (∑ j ∈ range n, (2^(j+1)*x/M)%2) = 0) :
    2^n*x/M = 2^n*(x/M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (∑ j ∈ range (n+1), (2^(j+1)*x/M)%2)=0 at hw
    rw [sum_range_succ, Nat.add_eq_zero_iff] at hw
    rw [expand, ih hw.1,hw.2,add_zero,pow_succ']
    ring

lemma digits_iff (x n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range n, (2^(j+1)*x/(2^n-1))%2) = 0 ↔ 2^n-1 ∣ x := by
  have hp : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  let M := 2^n-1
  have hM : 0 < M := by unfold M;omega
  have he : 2^n = M+1 := by unfold M;omega
  change (∑ j ∈ range n, (2^(j+1)*x/M)%2) = 0 ↔ M ∣ x
  constructor
  · intro h
    have h' := empty_word x M n h
    rw [he,add_mul,one_mul,add_comm,Nat.add_mul_div_left _ _ hM,add_mul,one_mul] at h'
    exact ⟨x/M,by omega⟩
  · rintro ⟨t,rfl⟩
    apply sum_eq_zero
    intro j _
    rw [mul_left_comm,Nat.mul_div_cancel_left _ hM,pow_succ',mul_assoc]
    simp

lemma lag_pairs (n : ℕ) (sig : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ (range n).erase i, sig i * sig j) =
      ∑ r ∈ (range n).erase 0, ∑ i ∈ range n, sig i * sig ((i+r)%n) := by
  rw [Finset.sum_comm (s := (range n).erase 0)]
  apply sum_congr rfl
  intro i hi
  have hii := mem_range.mp hi
  symm
  refine sum_bij (fun r _ => (i+r)%n) ?_ ?_ ?_ (by intros; rfl)
  · intro r hr
    obtain ⟨hr0,hrn⟩ := mem_erase.mp hr
    have h := mem_range.mp hrn
    apply mem_erase.mpr
    refine ⟨?_,mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    by_cases hh : i+r<n
    · rw [Nat.mod_eq_of_lt hh];omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  · intro r hr s hs he
    have h := mem_range.mp (mem_erase.mp hr).2
    have h' := mem_range.mp (mem_erase.mp hs).2
    have reduce (k : ℕ) (hk : k<n) : (i+k)%n = if i+k<n then i+k else i+k-n := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [reduce r h,reduce s h'] at he
    split_ifs at he <;> omega
  · intro j hj
    obtain ⟨hji,hjn⟩ := mem_erase.mp hj
    have h := mem_range.mp hjn
    by_cases he : i<j
    · refine ⟨j-i,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,?_⟩
      rw [Nat.add_sub_of_le he.le,Nat.mod_eq_of_lt h]
    · refine ⟨j+n-i,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,?_⟩
      rw [Nat.add_sub_of_le (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt h]

lemma correlation_identities (n : ℕ) (b : ℕ → ℕ) (hb : ∀ i, b i < 2) :
    let w := ∑ i ∈ range n, b i
    let sig := fun i => 1-2*(b i:ℝ)
    let off := ∑ i ∈ range n, ∑ j ∈ (range n).erase i, sig i * sig j
    let d := 1-2*(w:ℝ)/n
    0 < n →
    (d^2 - 3/n = (off-2*n) / (n:ℝ)^2) ∧
    ((w:ℝ)*d^4 = (∑ i ∈ range n, (b i:ℝ)*(off+n)^2) / (n:ℝ)^4) := by
  intro w sig off d hn
  have hp : (n:ℝ) ≠ 0 := by positivity
  have hs : (∑ i ∈ range n, sig i) = (n:ℝ)-2*w := by
    unfold sig w
    rw [sum_sub_distrib,← Finset.mul_sum, Nat.cast_sum]
    simp
  have hq (i : ℕ) (hi : i ∈ range n) :
      (∑ j ∈ (range n).erase i, sig i * sig j) =
        sig i * (∑ j ∈ range n, sig j) - 1 := by
    have hd : sig i * sig i = 1 := by
      unfold sig
      have h := hb i
      rcases (show b i=0 ∨ b i=1 by omega) with ht|ht <;> norm_num [ht]
    rw [Finset.mul_sum,← sum_erase_add _ _ hi,hd,add_sub_cancel_right]
  have he : off = ((n:ℝ)-2*w)^2 - n := by
    unfold off
    rw [sum_congr rfl hq,sum_sub_distrib,← Finset.sum_mul,hs,pow_two]
    simp
  rw [he,← Finset.sum_mul, ← Nat.cast_sum,sub_add_cancel]
  change d^2 - 3/n = _ ∧ (w:ℝ)*d^4 = (w:ℝ)*_ / _
  unfold d
  constructor <;> field_simp
  all_goals ring

lemma variance_bound {n w : ℕ} (hn : 49 ≤ n) (hw : 0 < w) :
    let d := 1 - 2*(w:ℝ)/n
    d^2 - 3/n ≤ (7/6)*((w:ℝ)*d^4 - 2/n) := by
  intro d
  have hN : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  suffices h : d^2 ≤ (7/6)*(w:ℝ)*d^4 + (2/3)/n by
    rw [div_eq_mul_one_div (3:ℝ),div_eq_mul_one_div (2:ℝ)]
    rw [div_eq_mul_one_div ((2:ℝ)/3)] at h
    linarith
  by_cases he : n ≤ 3*w
  · have h : (n:ℝ) ≤ 3*w := by exact_mod_cast he
    have hi : (3:ℝ)/8*n ≤ 7/6*w := by linarith
    rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg hp.le (by positivity : 0 ≤ d^4)),
      sq_nonneg (3*(n:ℝ)*d^2 - 4)]
  · have hb : 1 ≤ (7/6)*(w:ℝ)*d^2 := by
      by_cases h : w=1
      · have hd : 47/49 ≤ d := by
          unfold d
          rw [h,Nat.cast_one,le_sub_comm,div_le_iff₀ hp]
          linarith
        rw [h,Nat.cast_one]
        nlinarith
      by_cases h' : w ≤ 7
      · have hw' : (2:ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
        have hw'' : (w:ℝ) ≤ 7 := by exact_mod_cast h'
        have hd : 5/7 ≤ d := by
          unfold d
          rw [le_sub_comm,div_le_iff₀ hp]
          linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sq_nonneg d)]
      · have hw' : (8:ℝ) ≤ w := by exact_mod_cast (by omega : 8 ≤ w)
        have ha : (3:ℝ)*w < n := by exact_mod_cast (by omega : 3*w < n)
        have hd : 1/3 ≤ d := by
          unfold d
          rw [le_sub_comm,div_le_iff₀ hp]
          linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sq_nonneg d)]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg d),
      (by positivity : (0:ℝ) < (2/3)/n)]

lemma row_bound (w : ℕ → ℕ) {n : ℕ} (hn : 49 ≤ n) (hh : w n = 0 ↔ Nat.Prime (2^n-1)) :
    let d := 1 - 2*(w n:ℝ)/n
    d^2 - 3/n ≤ (7/6)*((w n:ℝ)*d^4 - 2/n) + if Nat.Prime (2^n-1) then 1 else 0 := by
  intro d
  by_cases h : w n=0
  · have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold d
    rw [if_pos (hh.mp h),h,Nat.cast_zero,div_eq_mul_one_div (3:ℝ),div_eq_mul_one_div (2:ℝ)]
    simp only [mul_zero,zero_div,sub_zero,one_pow,zero_mul,zero_sub]
    linarith [one_div_pos.mpr hp]
  · rw [if_neg (mt hh.mpr h),add_zero]
    exact variance_bound hn (Nat.pos_of_ne_zero h)

lemma words :
  let t := Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => x^2-2)
  let w := fun n : ℕ => ∑ j ∈ Finset.range n, (2^(j+1) * t (n-2) / (2^n-1)) % 2
  ∀ n : ℕ, 3 ≤ n → (w n=0 ↔ Nat.Prime (2^n-1)) := by
  intro t w n hn
  have he (j : ℕ) : 4 ≤ t j ∧ (t j:ℤ) = LucasLehmer.s j := by
    induction j with
    | zero => exact ⟨le_rfl,rfl⟩
    | succ j ih =>
      have hh : 16 ≤ (t j)^2 := Nat.pow_le_pow_left ih.1 2
      change 4 ≤ (t j)^2-2 ∧ (((t j)^2-2 : ℕ):ℤ) = LucasLehmer.s (j+1)
      rw [Nat.cast_sub (by omega : 2 ≤ t j ^ 2),step]
      push_cast
      exact ⟨by omega, by rw [ih.2]⟩
  unfold w
  rw [digits_iff _ _ (by omega),test_equiv hn,← (he (n-2)).2,Int.natCast_dvd_natCast]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a086892_R1.H1 := by
  intro hu hb
  change Set.Infinite {n : ℕ | 3 ≤ n ∧ Odd n ∧ Nat.Prime (2^n-1)}
  intro hf
  let t := Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => x^2-2)
  let w := fun n : ℕ => ∑ j ∈ Finset.range n, (2^(j+1) * t (n-2) / (2^n-1)) % 2
  let d := fun n : ℕ => 1 - 2*(w n:ℝ)/n
  let bit := fun n j : ℕ => (2^(j+1) * t (n-2) / (2^n-1)) % 2
  let sig := fun n j => 1 - 2*(bit n j:ℝ)
  let pairs := fun n : ℕ => ∑ r ∈ (Finset.range n).erase 0, ∑ i ∈ Finset.range n, sig n i * sig n ((i+r)%n)
  obtain ⟨B,hB⟩ := hb
  obtain ⟨N,hN⟩ := hu ((7/6)*B + hf.toFinset.card)
  let S := (Finset.Icc 49 N).filter Odd
  have hm (n : ℕ) (hn : n ∈ S) : 49 ≤ n ∧ Odd n :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩
  have hc : (S.filter (fun n => Nat.Prime (2^n-1))).card ≤ hf.toFinset.card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,ho⟩ := hm n hn
    exact hf.mem_toFinset.mpr ⟨by omega,ho,hp⟩
  have ht (n : ℕ) (hn : n ∈ S) :
      (pairs n - 2*n) / (n:ℝ)^2 ≤ (7/6)*((w n:ℝ)*d n^4 - 2/n) +
        if Nat.Prime (2^n-1) then 1 else 0 := by
    have h := (hm n hn).1
    have he : d n^2 - 3/n = (pairs n - 2*n) / (n:ℝ)^2 :=
      (correlation_identities n (bit n) (fun _ => Nat.mod_lt _ (by decide)) (by omega)).1.trans
        (by unfold pairs; rw [← lag_pairs n (sig n)])
    rw [← he]
    exact row_bound w h (words n (by omega))
  have hsum := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole] at hsum
  exact (not_le_of_gt hN) (hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hB N) (by norm_num)) (by exact_mod_cast hc)))

end OMA.R_oeis_a086892_R1_H1_R1
