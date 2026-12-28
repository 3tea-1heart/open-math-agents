import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H1.R2.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H1
-- Lean version: 4.33.1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H1.R2.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H1`):

Splits the small-exponent minimal adjacent dyadic-cell regime (`2 ≤ e ≤ 4`,
`5 ≤ k`, `k < 2 ^ (e + 1) ≤ 2 * k`, `m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1`)
into three disjoint subgoals:
1. `H1`: finite leaf regime `e = 2`, `5 ≤ k ≤ 7`, `n < 2048` (`n / 8 < 256`).
2. `H2`: large-`n` regime `e = 2`, `5 ≤ k ≤ 7`, `2048 ≤ n`.
3. `H3`: higher small-exponent regime `3 ≤ e ≤ 4`, `8 ≤ k < 2 ^ (e + 1) ≤ 2 * k`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1

/-- Finite `e = 2` minimal adjacent-cell leaf (`5 ≤ k ≤ 7`, `n < 2048`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → n < 2048 → n + k ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 1 →
    (m + k) / 8 = n / 8 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 2` minimal adjacent-cell regime (`5 ≤ k ≤ 7`, `2048 ≤ n`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 2048 ≤ n → n + k ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 1 →
    (m + k) / 8 = n / 8 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Minimal adjacent-cell regime for `3 ≤ e ≤ 4` (`8 ≤ k < 2 ^ (e + 1) ≤ 2 * k`). -/
def H3 : Prop :=
  ∀ n m k e : ℕ, 8 ≤ k → 3 ≤ e → e ≤ 4 → n + k ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    m - n ≤ 2 * 2 ^ (e + 1) - k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H1
  try dsimp only
  intro n m k e hk he2 he4 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift
  rcases (show e = 2 ∨ 3 ≤ e by omega) with rfl | he3
  · have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have h23 : (2 : ℕ) ^ (2 + 1) = 8 := by norm_num
    rw [h22] at hnq hmq
    rw [h23] at hkB hndiv hmdiv hmkdiv
    have hk7 : k ≤ 7 := by omega
    rcases lt_or_ge n 2048 with hn_lt | hn_ge
    · exact h1 n m k hk hk7 hn_lt hnm hnq hmq hndiv hmdiv hmkdiv
    · exact h2 n m k hk hk7 hn_ge hnm hnq hmq hndiv hmdiv hmkdiv
  · have hB16 : 16 ≤ 2 ^ (e + 1) := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk8 : 8 ≤ k := by omega
    exact h3 n m k e hk8 he3 he4 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1

namespace Child0

/-!
Finite leaf: for every admissible (n, m, k) a small odd prime power p^a (p ≤ 59)
separates the two windows. Checked by kernel evaluation of a Boolean search.
-/

namespace Leaf677

def PP : List (ℕ × ℕ) := [(3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (5,1), (5,2), (5,3), (5,4), (7,1), (7,2), (7,3), (11,1), (11,2), (11,3), (13,1), (13,2), (17,1), (17,2), (19,1), (19,2), (23,1), (23,2), (29,1), (29,2), (31,1), (31,2), (37,1), (37,2), (41,1), (41,2), (43,1), (43,2), (47,1), (53,1), (59,1)]

def good (n m k : ℕ) : Bool :=
  PP.any fun x => decide (n / x.1 ^ x.2 < (n + k) / x.1 ^ x.2) != decide (m / x.1 ^ x.2 < (m + k) / x.1 ^ x.2)

def pre (n m k : ℕ) : Bool :=
  decide (n / 4 < (n + k) / 4) && decide (m / 4 < (m + k) / 4) && decide (n / 8 = (n + k) / 8) &&
    decide (m / 8 = n / 8 + 1) && decide ((m + k) / 8 = n / 8 + 1)

def allOK : Bool :=
  (List.range 2048).all fun n => (List.range 3).all fun j => (List.range 16).all fun d =>
    !(pre n (n + (j + 5) + d) (j + 5)) || good n (n + (j + 5) + d) (j + 5)

theorem allOK_true : allOK = true := by decide +kernel

theorem PP_prime : ∀ x ∈ PP, x.1.Prime ∧ x.1 ≠ 2 := by
  intro x hx
  simp only [PP, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Leaf677

open Leaf677 in
theorem result : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1.H1 := by
  intro n m k hk5 hk7 hn hnm h1 h2 h3 h4 h5
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = n + (j + 5) + d := ⟨m - (n + (j + 5)), by omega⟩
  have hj : j < 3 := by omega
  have hd : d < 16 := by omega
  have hall := allOK_true
  simp only [allOK, List.all_eq_true, List.mem_range] at hall
  have hc := hall n hn j hj d hd
  have hpre : pre n (n + (j + 5) + d) (j + 5) = true := by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rw [hpre] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  simp only [good, List.any_eq_true] at hc
  obtain ⟨x, hx, hxp⟩ := hc
  refine ⟨x.1, x.2, (PP_prime x hx).1, (PP_prime x hx).2, ?_⟩
  by_cases hA : n / x.1 ^ x.2 < (n + (j + 5)) / x.1 ^ x.2 <;>
    by_cases hB : (n + (j + 5) + d) / x.1 ^ x.2 < (n + (j + 5) + d + (j + 5)) / x.1 ^ x.2 <;>
    simp_all

end Child0

namespace Child1

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, formalized by the
-- Formal Conjectures authors. Reductions by @sntntHb, @tshephard-ca
-- (citing @MacChan1203 and Danesh–Bianchetti), and @Ethan-prog-netizen.
-- Related common-divisor observations in the root notes of @Ethant35 and
-- @vincentmstark-spec. This proof uses the fourth finite difference of
-- reciprocals to force a large prime power in just the first five entries.

namespace FiveConsecutive

-- If five consecutive integers divide L, their product divides 4! L.
private lemma five {n L : ℕ} (h₁ : n+1 ∣ L) (h₂ : n+2 ∣ L)
    (h₃ : n+3 ∣ L) (h₄ : n+4 ∣ L) (h₅ : n+5 ∣ L) :
    (n+1)*(n+2)*(n+3)*(n+4)*(n+5) ∣ 24 * L := by
  rw [← Int.natCast_dvd_natCast] at *
  push_cast at *
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  obtain ⟨d, hd⟩ := h₄
  obtain ⟨e, he⟩ := h₅
  refine ⟨a - 4*b + 6*c - 4*d + e, ?_⟩
  linear_combination
    ((n:ℤ)+2)*(n+3)*(n+4)*(n+5)*ha -
    4*((n:ℤ)+1)*(n+3)*(n+4)*(n+5)*hb +
    6*((n:ℤ)+1)*(n+2)*(n+4)*(n+5)*hc -
    4*((n:ℤ)+1)*(n+2)*(n+3)*(n+5)*hd +
    ((n:ℤ)+1)*(n+2)*(n+3)*(n+4)*he

private lemma large {n : ℕ} (hn : 1024 ≤ n) :
    ∃ x p a : ℕ, n < x ∧ x ≤ n+5 ∧ p.Prime ∧ p^a ∣ x ∧ 31 ≤ p^a := by
  by_contra! bad
  have h (x : ℕ) (lo : n < x) (hi : x ≤ n+5) : x ∣ 2329089562800 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpx
    have h0 : 0 < p^a := pow_pos hp.pos _
    have hall : ∀ t : ℕ, t < 31 → 0 < t → t ∣ 2329089562800 := by decide
    exact hall _ (bad x p a lo hi hp hpx) h0
  have d := five (h (n+1) (by omega) (by omega)) (h (n+2) (by omega) (by omega))
    (h (n+3) (by omega) (by omega)) (h (n+4) (by omega) (by omega))
    (h (n+5) (by omega) (by omega))
  have hle := Nat.le_of_dvd (by norm_num : 0 < 24 * 2329089562800) d
  have lb : 1024 * 1024 * 1024 * 1024 * 1024 ≤ (n+1)*(n+2)*(n+3)*(n+4)*(n+5) := by
    have h1 : 1024 ≤ n+1 := by omega
    have h2 : 1024 ≤ n+2 := by omega
    have h3 : 1024 ≤ n+3 := by omega
    have h4 : 1024 ≤ n+4 := by omega
    have h5 : 1024 ≤ n+5 := by omega
    gcongr
  omega

private lemma separate {n m k : ℕ} (hn : 1024 ≤ n) (hk : 5 ≤ k) (hm : n+k ≤ m)
    (hgap : m+k ≤ n+31) (h16 : n / 16 = (n+k) / 16) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  obtain ⟨x,p,a,hx,hx',hp,hd,hl⟩ := large hn
  have cross (q : ℕ) (dq : q ∣ x) : n / q < (n+k) / q :=
    lt_of_lt_of_le (Nat.div_lt_div_of_lt_of_dvd dq hx) (Nat.div_le_div_right (by omega))
  have hodd : p ≠ 2 := by
    rintro rfl
    have ha : 4 ≤ a := by
      by_contra! he
      interval_cases a <;> norm_num at hl
    exact (cross 16 (dvd_trans (Nat.pow_dvd_pow 2 ha) hd)).ne h16
  refine ⟨p,a,hp,hodd,iff_of_true (cross _ hd) ?_⟩
  obtain ⟨u, hu⟩ := hd
  rw [mul_comm] at hu
  have below : u ≤ m / p^a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have above : (m+k) / p^a < u+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.add_mul, one_mul]
    omega
  omega

end FiveConsecutive

theorem result : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1.H2 := by
  intro n m k hk _ hn hm _ _ hnn _ hmk
  exact FiveConsecutive.separate (by omega) hk hm (by omega) (by omega)

end Child1

namespace Child2

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, Formal Conjectures authors.
-- Reductions by @sntntHb, @tshephard-ca (citing @MacChan1203 and
-- Danesh–Bianchetti), @Ethan-prog-netizen. Related common divisor
-- observations by @Ethant35 and @vincentmstark-spec in the root notes.
-- Extends my argument on the e=2 branch and uses my consecutive product
-- lemma from the shift-2k case. Here the separator hits the SECOND block.

namespace WideCell

-- Subtract the two length-j windows. The products times their
-- respective missing endpoints are the same length-(j+1) product.
private lemma consecutive {L : ℕ} (j x : ℕ)
    (h : ∀ y : ℕ, x ≤ y → y ≤ x+j → y ∣ L) :
    x.ascFactorial (j+1) ∣ j.factorial * L := by
  induction j generalizing x with
  | zero => simpa [Nat.ascFactorial] using h x le_rfl (by omega)
  | succ j ih =>
    have left := ih x (fun y hy hz => h y hy (by omega))
    have right := ih (x+1) (fun y hy hz => h y (by omega) (by omega))
    have h₁ : x.ascFactorial (j+1+1) ∣ (x+(j+1)) * (j.factorial * L) := by
      rw [Nat.ascFactorial_succ]
      exact Nat.mul_dvd_mul_left _ left
    have h₂ : x.ascFactorial (j+1+1) ∣ x * (j.factorial * L) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      exact Nat.mul_dvd_mul_left _ right
    rw [Nat.factorial_succ, Nat.mul_assoc]
    rw [Nat.add_mul] at h₁
    exact (Nat.dvd_add_right h₂).mp h₁

private def Separates (m n k : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
    (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

-- In the initial range a prime strictly beyond m suffices.
private theorem small {m n k w : ℕ} (hm : 2 ≤ m) (hdis : n+k ≤ m) (hw : w ≤ k)
    (h : ∃ p : ℕ, m < p ∧ p ≤ m+w ∧ p.Prime) : Separates m n k := by
  obtain ⟨p, hi, hi', hp⟩ := h
  refine ⟨p,1,hp,by omega,?_⟩
  rw [pow_one, Nat.div_eq_of_lt (show n < p by omega),
    Nat.div_eq_of_lt (show n+k < p by omega),
    Nat.div_eq_of_lt (show m < p by omega)]
  have pos : 1 ≤ (m+k)/(p) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

-- In the tail, forcing every entry to divide L contradicts the size
-- of their rising factorial. One prime power must exceed the full span.
private theorem tail {m n k B j L : ℕ} (hd : n+k ≤ m) (hw : j+1 ≤ k)
    (hgap : m+k < n+2*B) (hcell : m/B = (m+k)/B)
    (hB : B = 16 ∨ B = 32)
    (hL : ∀ t : ℕ, t < 2*B-1 → 0 < t → t ∣ L)
    (hLp : 0 < L) (big : j.factorial * L < (m+1)^(j+1)) : Separates m n k := by
  suffices hit : ∃ x p a : ℕ, m < x ∧ x ≤ m+(j+1) ∧ p.Prime ∧ p^a ∣ x ∧ 2*B-1 ≤ p^a by
    obtain ⟨x,p,a,hx,hx',hp,hdx,hl⟩ := hit
    have cross (q : ℕ) (hq : q ∣ x) : m/q < (m+k)/q :=
      lt_of_lt_of_le (Nat.div_lt_div_of_lt_of_dvd hq hx) (Nat.div_le_div_right (by omega))
    have hodd : p ≠ 2 := by
      rintro rfl
      have ha : 5 ≤ a := by
        by_contra! he
        interval_cases a <;> norm_num at hl <;> omega
      have hb : B ∣ 2^a := by
        apply dvd_trans _ (Nat.pow_dvd_pow 2 ha)
        rcases hB with rfl|rfl <;> decide
      exact (cross _ (hb.trans hdx)).ne hcell
    refine ⟨p,a,hp,hodd,iff_of_false ?_ (not_not.mpr (cross _ hdx))⟩
    obtain ⟨u,hu⟩ := hdx
    rw [mul_comm] at hu
    have hq : 0 < p^a := pow_pos hp.pos _
    have up : (n+k)/p^a < u := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have low : u ≤ n/p^a+1 := by
      have := Nat.lt_mul_div_succ n hq
      rw [mul_comm] at this
      by_contra! hu'
      have hm := Nat.mul_le_mul_right (p^a) (show n/p^a+1+1 ≤ u by omega)
      rw [Nat.add_mul, one_mul] at hm
      omega
    omega
  by_contra! bad
  have all (x : ℕ) (hx : m+1 ≤ x) (hy : x ≤ m+1+j) : x ∣ L := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpx
    exact hL _ (bad x p a (by omega) (by omega) hp hpx) (pow_pos hp.pos _)
  have ub := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hLp) (consecutive j (m+1) all)
  exact big.not_ge ((Nat.pow_succ_le_ascFactorial _ _).trans ub)

end WideCell

open WideCell

set_option maxHeartbeats 800000 in
theorem result : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1.H3 := by
  intro n m k e hk he he' hdis hB hB' _ _ _ h1 h2 _
  interval_cases e <;> norm_num at hB hB' h1 h2
  · by_cases hm : m < 103
    · have cert : ∃ p : ℕ, m < p ∧ p ≤ m+8 ∧ p.Prime := by
        by_cases h23 : m < 23
        · exact ⟨23, h23, by omega, by norm_num⟩
        by_cases h31 : m < 31
        · exact ⟨31, h31, by omega, by norm_num⟩
        by_cases h37 : m < 37
        · exact ⟨37, h37, by omega, by norm_num⟩
        by_cases h43 : m < 43
        · exact ⟨43, h43, by omega, by norm_num⟩
        by_cases h47 : m < 47
        · exact ⟨47, h47, by omega, by norm_num⟩
        by_cases h53 : m < 53
        · exact ⟨53, h53, by omega, by norm_num⟩
        by_cases h61 : m < 61
        · exact ⟨61, h61, by omega, by norm_num⟩
        by_cases h67 : m < 67
        · exact ⟨67, h67, by omega, by norm_num⟩
        by_cases h73 : m < 73
        · exact ⟨73, h73, by omega, by norm_num⟩
        by_cases h79 : m < 79
        · exact ⟨79, h79, by omega, by norm_num⟩
        by_cases h83 : m < 83
        · exact ⟨83, h83, by omega, by norm_num⟩
        by_cases h89 : m < 89
        · exact ⟨89, h89, by omega, by norm_num⟩
        by_cases h97 : m < 97
        · exact ⟨97, h97, by omega, by norm_num⟩
        exact ⟨103, by omega, by omega, by norm_num⟩
      exact small (by omega) hdis (by omega) cert
    · apply tail (B := 16) (j := 7) (L := 2329089562800) hdis hk
        (by omega) (by omega) (Or.inl rfl) (by decide) (by decide)
      exact lt_of_lt_of_le (by decide : Nat.factorial 7 * 2329089562800 < 104^8)
        (Nat.pow_le_pow_left (by omega) _)
  · by_cases hm : m < 270
    · have cert : ∃ p : ℕ, m < p ∧ p ≤ m+16 ∧ p.Prime := by
        by_cases h47 : m < 47
        · exact ⟨47, h47, by omega, by norm_num⟩
        by_cases h61 : m < 61
        · exact ⟨61, h61, by omega, by norm_num⟩
        by_cases h73 : m < 73
        · exact ⟨73, h73, by omega, by norm_num⟩
        by_cases h89 : m < 89
        · exact ⟨89, h89, by omega, by norm_num⟩
        by_cases h103 : m < 103
        · exact ⟨103, h103, by omega, by norm_num⟩
        by_cases h113 : m < 113
        · exact ⟨113, h113, by omega, by norm_num⟩
        by_cases h127 : m < 127
        · exact ⟨127, h127, by omega, by norm_num⟩
        by_cases h139 : m < 139
        · exact ⟨139, h139, by omega, by norm_num⟩
        by_cases h151 : m < 151
        · exact ⟨151, h151, by omega, by norm_num⟩
        by_cases h167 : m < 167
        · exact ⟨167, h167, by omega, by norm_num⟩
        by_cases h181 : m < 181
        · exact ⟨181, h181, by omega, by norm_num⟩
        by_cases h197 : m < 197
        · exact ⟨197, h197, by omega, by norm_num⟩
        by_cases h211 : m < 211
        · exact ⟨211, h211, by omega, by norm_num⟩
        by_cases h227 : m < 227
        · exact ⟨227, h227, by omega, by norm_num⟩
        by_cases h241 : m < 241
        · exact ⟨241, h241, by omega, by norm_num⟩
        by_cases h257 : m < 257
        · exact ⟨257, h257, by omega, by norm_num⟩
        exact ⟨271, by omega, by omega, by norm_num⟩
      exact small (by omega) hdis (by omega) cert
    · apply tail (B := 32) (j := 15) (L := 591133442051411133755680800) hdis
        (by omega) (by omega) (by omega) (Or.inr rfl) (by decide) (by decide)
      exact lt_of_lt_of_le (by decide : Nat.factorial 15 * 591133442051411133755680800 < 271^16)
        (Nat.pow_le_pow_left (by omega) _)

end Child2

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H1 :=
  OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1.main Child0.result Child1.result Child2.result
