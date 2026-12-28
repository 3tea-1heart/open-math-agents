import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R2
import Mathlib

-- Reduction OeisA237578.conjecture_3.R1.H2.R2.H2.R1
-- Credit: @TheBeems
-- Use @bravehon8690's index convention from the parent.
-- Beyond 16^18 even a unit contribution per selected index suffices
-- under a weak generic prime counting estimate, applied twice.

namespace OMA.R_OeisA237578_conjecture_3_R1_H2_R2_H2_R1
open Finset

private theorem absorb (b : ℕ) (hb : 18 ≤ b) :
    2 * (2 * (8*(b+1)))^2 < 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ 2 b]
    nlinarith

private theorem block (n : ℕ) (hn : 16^18 ≤ n) :
    ∃ b : ℕ, 18 ≤ b ∧ 16^b ≤ n ∧ n < 16^(b+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨18, le_rfl, le_rfl, by norm_num⟩
  | succ n _ ih =>
    obtain ⟨b, hb, lo, hi⟩ := ih
    by_cases h : n+1 < 16^(b+1)
    · exact ⟨b, hb, by omega, h⟩
    · refine ⟨b+1, by omega, by omega, ?_⟩
      rw [pow_succ 16 (b+1)]
      omega

private theorem prime_card_range_le (x : ℕ) :
    ((range x).filter Nat.Prime).card ≤ Nat.primeCounting x := by
  have hc (n : ℕ) : ((range n).filter Nat.Prime).card = Nat.count Nat.Prime n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : n ∉ (range n).filter Nat.Prime := by simp
      change ((range (n+1)).filter Nat.Prime).card = Nat.count Nat.Prime (n+1)
      rw [range_add_one, filter_insert, Nat.count_succ]
      by_cases hp : n.Prime <;> simp [hp, hn, ih]
  rw [hc]
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  by_cases hp : x.Prime <;> simp [hp] <;> omega

private theorem sum_gaps_of_card (n K : ℕ) (S : Finset ℕ)
    (hp : ∀ q ∈ S, Nat.Prime q) (hc : 2 * n * K.sqrt < S.card) :
    (∑ q ∈ S, (Nat.nth Nat.Prime (q - 1) - 1)) + 2 * n * K.sqrt <
      ∑ q ∈ S, (Nat.nth Nat.Prime q - 1) := by
  have hs : (∑ q ∈ S, (Nat.nth Nat.Prime (q - 1) - 1 + 1)) ≤
      ∑ q ∈ S, (Nat.nth Nat.Prime q - 1) := by
    apply sum_le_sum
    intro q hq
    have hpred : Nat.primeCounting (Nat.nth Nat.Prime (q - 1)) = q := by
      rw [OMA.R_OeisA237578_conjecture_3_R1_H2_R2.inside, Nat.sub_add_cancel (hp q hq).one_le]
    have hlt : Nat.nth Nat.Prime (q - 1) < Nat.nth Nat.Prime q := by
      by_contra! h
      have hm := Nat.monotone_primeCounting h
      rw [OMA.R_OeisA237578_conjecture_3_R1_H2_R2.inside q, hpred] at hm
      omega
    have hpos := (Nat.prime_nth_prime (q - 1)).pos
    omega
  have hones : (∑ _q ∈ S, (1 : ℕ)) = S.card := by simp
  rw [sum_add_distrib, hones] at hs
  omega

def H1 : Prop :=
  ∀ n : ℕ, 10000000 < n → n < 16^18 →
    let K := 3 * n.sqrt
    let S := (range (Nat.primeCounting (K*n))).filter Nat.Prime
    (∑ q ∈ S, (Nat.nth Nat.Prime (q-1) - 1)) + 2 * n * K.sqrt <
      ∑ q ∈ S, (Nat.nth Nat.Prime q - 1)

def H2 : Prop :=
  ∀ L x : ℕ, 4 ≤ x → x ≤ 2^L →
    x ≤ 2 * L * ((range x).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_OeisA237578_conjecture_3_R1_H2_R2.H2 := by
  intro small count n hn
  by_cases cut : n < 16^18
  · exact small n hn cut
  obtain ⟨b, hb, lo, hi⟩ := block n (by omega)
  let K := 3 * n.sqrt
  let L := 8 * (b+1)
  let x := K*n
  let m := ((range x).filter Nat.Prime).card
  have low : 2^b ≤ K.sqrt := by
    have h : 2^b * 2^b ≤ n.sqrt := Nat.le_sqrt.mpr (by
      calc
        _ = (2^4)^b := by rw [← pow_mul, mul_comm 4 b, pow_mul]; ring
        _ = 16^b := by norm_num
        _ ≤ n := lo)
    exact Nat.le_sqrt.mpr (by dsimp [K]; omega)
  have gain : 2 * (2*L)^2 < K.sqrt := lt_of_lt_of_le (absorb b hb) low
  have kn : K ≤ n := by
    have sq : n.sqrt * n.sqrt ≤ n := Nat.le_sqrt.mp le_rfl
    have large : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp [K]
    nlinarith
  have cap : x ≤ 2^L := by
    calc
      x ≤ n * n := Nat.mul_le_mul_right _ kn
      _ ≤ 16^(b+1) * 16^(b+1) := Nat.mul_le_mul hi.le hi.le
      _ = 2^L := by
        dsimp [L]
        rw [pow_mul, ← mul_pow] <;> norm_num
  have lx : 2 * (2*L)^2 < x := by
    have kx : K ≤ x := Nat.le_mul_of_pos_right _ (by omega)
    have sq : K.sqrt*K.sqrt ≤ K := Nat.le_sqrt.mp le_rfl
    have smallRoot : K.sqrt ≤ K := by nlinarith
    exact gain.trans_le (smallRoot.trans kx)
  have big : 8 ≤ L := by dsimp [L]; omega
  have first : x ≤ 2*L*m := count L x (by nlinarith) cap
  have mc : m ≤ x := (card_filter_le _ _).trans_eq (card_range x)
  have second := count L m (by
    by_contra! bad
    have le := Nat.mul_le_mul_left (2*L) (show m ≤ 3 by omega)
    nlinarith) (mc.trans cap)
  have enough : 2*n*K.sqrt < ((range m).filter Nat.Prime).card := by
    by_contra! bad
    have upper : x ≤ 2*L*(2*L*(2*n*K.sqrt)) :=
      first.trans (Nat.mul_le_mul_left _ (second.trans (Nat.mul_le_mul_left _ bad)))
    have sq : K.sqrt*K.sqrt ≤ K := Nat.le_sqrt.mp le_rfl
    have lt : 2*(2*L)^2*K.sqrt < K :=
      (Nat.mul_lt_mul_of_pos_right gain (by omega : 0 < K.sqrt)).trans_le sq
    have lower := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < n)
    dsimp [x] at upper
    nlinarith only [upper, lower]
  apply sum_gaps_of_card n K ((range (Nat.primeCounting x)).filter Nat.Prime)
  · exact fun _ h => (mem_filter.mp h).2
  · apply enough.trans_le
    apply card_le_card
    intro q hq
    obtain ⟨hq, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hq).trans_le
      (prime_card_range_le x)), hp⟩

end OMA.R_OeisA237578_conjecture_3_R1_H2_R2_H2_R1
