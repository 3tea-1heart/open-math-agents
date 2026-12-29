import OMAReductions.R_oeis_a074636_R2_H2_R1_H2_R1
import Mathlib

/-!
# Splitting small states from the largest jumps
Credit: @Zihanbubu. Source: https://oeis.org/A074636.
For the quadratic stopping test of PR #381125, fit jumps outside
a central band into a quarter of the twelfth-power budget. Only
nonzero states in the band can contribute to the remaining cost.
Both frequency and amplitude assumptions are conjectural.
-/
namespace OMA.R_oeis_a074636_R2_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a074636 Filter Finset

private lemma modest (x t s : ℤ) (hs : 4 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 2*s^2)
    (hx : 8*s ≤ |x|) : 4*(Int.fdiv t x)^2 ≤ s^2 := by
  have remPos (y z : ℤ) (hz : 0 < z) : |y.fmod z| ≤ |z| := by
    rw [abs_of_nonneg (Int.fmod_nonneg_of_pos _ hz), abs_of_pos hz]
    exact (Int.fmod_lt_of_pos _ hz).le
  have rem : |t.fmod x| ≤ |x| := by
    rcases lt_or_ge 0 x with h|h
    · exact remPos t x h
    have h' : 0 < -x := by rw [abs_of_nonpos h] at hx; omega
    simpa only [Int.neg_fmod_neg,abs_neg] using remPos (-t) (-x) h'
  have bound : |t.fdiv x| * |x| ≤ 2*s^2+|x| := by
    rw [← abs_mul,Int.fdiv_mul_self]
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg ht).trans_le ht') rem)
  have small : 2*|t.fdiv x| ≤ s := by
    by_contra! bad
    have xx : 0 < |x| := by omega
    nlinarith [mul_lt_mul_of_pos_right bad xx,
       mul_le_mul_of_nonneg_left hx (by omega : 0 ≤ s-2)]
  nlinarith [sq_abs (t.fdiv x),pow_le_pow_left₀ (by positivity) small 2]

private lemma budget (n N : ℕ) :
    2*(∑ i ∈ range N, ((n:ℤ)+i)) = (N:ℤ)*(2*n+N-1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ C : ℕ, ∀ᶠ r : ℕ in atTop,
    ((range (r^6)).filter fun i => b n (n+i) ≠ 0 ∧
      |b n (n+i)| < 8*(r:ℤ)^3).card ≤ C*r^3

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ B : ℕ, ∀ᶠ r : ℕ in atTop, ∀ i < r^6,
    |b n (n+i+1)-b n (n+i)| ≤ B*(r:ℤ)^4

theorem main : H1 → H2 → OMA.R_oeis_a074636_R2_H2_R1_H2_R1.H2 := by
  intro visits peak n hn
  obtain ⟨C,hC⟩ := visits n hn
  obtain ⟨B,hB⟩ := peak n hn
  obtain ⟨r,hc,hb,hr⟩ := (hC.and (hB.and
    (eventually_gt_atTop (8*C*B^2+8*n^2+10)))).exists
  let R := (r:ℤ)
  let I := range (r^6)
  let low := fun i : ℕ => b n (n+i) ≠ 0 ∧ |b n (n+i)| < 8*R^3
  let j := fun i : ℕ => b n (n+i+1)-b n (n+i)
  have rp : 2 < R := by unfold R; omega
  have nr : (n:ℤ) < R := by
    have : n < r := by nlinarith
    unfold R
    exact_mod_cast this
  have sr : 4 ≤ R^3 := by nlinarith [show 2^3 ≤ R^3 by gcongr <;> linarith]
  have limit : (8:ℤ)*C*(B:ℤ)^2+8*(n:ℤ)^2+10 < R := by unfold R; exact_mod_cast hr
  have each (i : ℕ) (hi : i ∈ I) :
      4*(j i)^2 ≤ R^6 + (if low i then 4*((B:ℤ)*R^4)^2 else 0) := by
    have idx : i < r^6 := mem_range.mp hi
    split_ifs with h
    · have up := pow_le_pow_left₀ (abs_nonneg _) (hb i idx) 2
      rw [sq_abs] at up
      unfold j R
      nlinarith [show 0 ≤ (r:ℤ)^6 by positivity]
    have eq : j i = -Int.fdiv ((n:ℤ)+i) (b n (n+i)) := by
      unfold j
      rw [OMA.R_oeis_a074636_R2_H2_R1_H2_R1.step n (n+i) (by omega),Nat.cast_add]
      ring
    rw [eq,neg_sq,add_zero]
    by_cases z : b n (n+i)=0
    · rw [z,Int.fdiv_zero]; norm_num; positivity
    have hi' : (i:ℤ) < R^6 := by unfold R; exact_mod_cast idx
    have hbig : 8*R^3 ≤ |b n (n+i)| := le_of_not_gt (fun he => h ⟨z,he⟩)
    have hi'' : (n:ℤ)+i ≤ 2*(R^3)^2 := by
      have hr6 : R ≤ R^6 := by
        simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ R by omega) (by decide : 1 ≤ 6)
      nlinarith
    simpa only [← pow_mul] using modest _ _ _ sr (by positivity : 0 ≤ (n:ℤ)+i) hi'' hbig
  have total : 4*(∑ i ∈ I, j i ^ 2) ≤ R^12 + 4*C*(B:ℤ)^2*R^11 := by
    have all := sum_le_sum each
    rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at all
    have size : (I.card:ℤ) = R^6 := by simp [R,I]
    have band : ((I.filter low).card:ℤ) ≤ (C:ℤ)*R^3 := by
      have h := Int.ofNat_le.mpr hc
      push_cast at h
      exact h
    rw [mul_sum]
    refine all.trans ?_
    rw [size]
    calc
      _ ≤ R^6*R^6 + (C*R^3)*(4*((B:ℤ)*R^4)^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right band (by positivity))
      _ = _ := by ring
  refine ⟨r^6,?_⟩
  change (n:ℤ)^2 + (∑ i ∈ I, j i^2) < ∑ i ∈ range (r^6), ((n:ℤ)+i)
  have cash := budget n (r^6)
  push_cast at cash
  change 2*(∑ i ∈ range (r^6), ((n:ℤ)+i)) = R^6*(2*n+R^6-1) at cash
  have u : 1 ≤ R^11 := one_le_pow₀ (by omega : 1 ≤ R)
  have v := mul_lt_mul_of_pos_right limit (show 0 < R^11 by positivity)
  nlinarith [mul_nonneg (show 0 ≤ 2*(n:ℤ)-1 by omega) (show 0 ≤ R^6 by positivity),
    mul_nonneg (sq_nonneg (n:ℤ)) (sub_nonneg.mpr u),
    mul_nonneg (show (0:ℤ) ≤ C by positivity) (show 0 ≤ (B:ℤ)^2*R^11 by positivity)]

end OMA.R_oeis_a074636_R2_H2_R1_H2_R1_H2_R1
