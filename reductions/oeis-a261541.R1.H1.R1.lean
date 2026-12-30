import OMAReductions.R_oeis_a261541_R1
import Mathlib

-- Reduction oeis-a261541.R1.H1.R1 of step oeis-a261541.R1.H1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A261541 (Zhi-Wei Sun), part (i)
-- The six-prime criterion comes from @OriRune in the parent reduction #169022.

namespace OMA.R_oeis_a261541_R1_H1_R1

open Finset

/-!
The rank k in the parent is the one-based index of the second prime.
The six primes have zero-based indices k-2 through k+3. We recognize
these blocks just by the distance between the two extreme primes.

For a finite set S of such ranks up to N and a < b, the modulus bN+1
lets additive orthogonality detect bx = ay with no wraparound. The zero
frequency gives the square of the number of ranks. The remaining task
splits into abundance of single short spans and control of the negative
contribution from the nonzero frequencies.
-/

lemma wheel_bound (x : ℕ) (hx : 5 < x) :
    let c := Nat.count Nat.Prime
    c (x+17) ≤ c x + 6 ∧ (c x + 6 ≤ c (x+17) → x % 30 = 7) := by
  intro c
  let V := (range 17).filter fun j => (x+j).Prime
  let W := fun r : ℕ => (range 17).filter fun j => (r+j).Coprime 30
  have inc : V ⊆ W (x%30) := by
    intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj, ?_⟩
    have he : x % 30 + j ≡ x + j [MOD 30] := by
      simp [Nat.ModEq, Nat.add_mod]
    apply he.gcd_eq.trans
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (show x+j ∣ 2*(3*5) from hd) with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
    · rcases hp.dvd_mul.mp h with h|h <;>
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  have tab : ∀ r : Fin 30, (W r).card ≤ 6 ∧ (6 ≤ (W r).card → r.val = 7) := by
    unfold W
    decide +kernel
  obtain ⟨bound, forced⟩ := tab ⟨x%30, by omega⟩
  have sub := card_le_card inc
  have h := Nat.count_add Nat.Prime x 17
  rw [Nat.count_eq_card_filter_range (fun j => (x+j).Prime)] at h
  change c (x+17) = c x + V.card at h
  exact ⟨by rw [h]; exact Nat.add_le_add_left (sub.trans bound) _,
    fun he => forced ((Nat.le_of_add_le_add_left (he.trans_eq h)).trans sub)⟩

/-- A sharp span criterion, with small primes excluded. -/
theorem span_iff (k : ℕ) :
    (5 ≤ k ∧ Nat.nth Nat.Prime (k+3) ≤ Nat.nth Nat.Prime (k-2) + 16) ↔
    ∃ t : ℕ, Nat.count Nat.Prime (30*t+24) = Nat.count Nat.Prime (30*t+7)+6 ∧
      k = Nat.count Nat.Prime (30*t+7)+2 := by
  have h7 : Nat.count Nat.Prime 7 = 3 := by decide
  constructor
  · rintro ⟨hk, hs⟩
    let x := Nat.nth Nat.Prime (k-2)
    have hcnt : Nat.count Nat.Prime x = k-2 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
    have hx : 5 < x := by
      have hl := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime
        (a := 7) (b := k-2)).mp (by omega)
      exact lt_of_lt_of_le (by decide) hl
    have h6 : k+3 < Nat.count Nat.Prime (x+17) :=
      (Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_of_le hs)
    obtain ⟨hbound, hres⟩ := wheel_bound x hx
    have hres := hres (by omega)
    refine ⟨x / 30, ?_⟩
    rw [show 30*(x/30)+7 = x by omega, show 30*(x/30)+24 = x+17 by omega]
    constructor <;> omega
  · rintro ⟨t,h,rfl⟩
    have hc := Nat.count_monotone Nat.Prime (show 7 ≤ 30*t+7 by omega)
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    have hl := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime
      (a := 30*t+7) (b := Nat.count Nat.Prime (30*t+7))).mp le_rfl
    have hr := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := 30*t+24)
      (k := Nat.count Nat.Prime (30*t+7)+2+3) (by omega)
    omega

lemma orthogonality (a b N : ℕ) (hab : a ≤ b) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ N) :
    let F := fun r : ZMod (b*N+1) =>
      (∑ x ∈ S, ZMod.stdAddChar (r * (↑(b*x) : ZMod (b*N+1)))) *
      (∑ y ∈ S, ZMod.stdAddChar (r * (-(↑(a*y) : ZMod (b*N+1)))))
    (S.card : ℂ)^2 + ∑ r ∈ univ.erase 0, F r =
      ∑ x ∈ S, ∑ y ∈ S, if b*x = a*y then (↑(b*N+1) : ℂ) else 0 := by
  intro F
  have hzero : F 0 = (S.card : ℂ)^2 := by simp [F, sq]
  rw [← hzero, add_sum_erase _ _ (mem_univ _)]
  simp only [F, sum_mul]
  simp only [mul_sum, ← AddChar.map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have he : (↑(b*x) + -↑(a*y) : ZMod (b*N+1)) = 0 ↔ b*x = a*y := by
    rw [← sub_eq_add_neg, sub_eq_zero]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have hx' : b*x < b*N+1 := Nat.lt_succ_of_le (Nat.mul_le_mul_left b (hs _ hx))
    have hy' : a*y < b*N+1 := Nat.lt_succ_of_le (Nat.mul_le_mul hab (hs _ hy))
    exact (ZMod.val_natCast_of_lt hx').symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt hy'))
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  simp only [he]
  split <;> simp

/-- If the single-set mass dominates the possible loss off zero,
there is an exact common multiplier. -/
lemma dilate_pair (a b N C : ℕ) (ha : 0 < a) (hab : a ≤ b) (cop : a.Coprime b)
    (S : Finset ℕ) (hs : ∀ x ∈ S, 0 < x ∧ x ≤ N) (many : C*N < S.card^2)
    (loss :
      let F := fun r : ZMod (b*N+1) =>
        (∑ x ∈ S, ZMod.stdAddChar (r * (↑(b*x) : ZMod (b*N+1)))) *
        (∑ y ∈ S, ZMod.stdAddChar (r * (-(↑(a*y) : ZMod (b*N+1)))))
      (-(↑(C*N) : ℝ)) ≤ (∑ r ∈ univ.erase 0, F r).re) :
    ∃ d > 0, a*d ∈ S ∧ b*d ∈ S := by
  let F := fun r : ZMod (b*N+1) =>
    (∑ x ∈ S, ZMod.stdAddChar (r * (↑(b*x) : ZMod (b*N+1)))) *
    (∑ y ∈ S, ZMod.stdAddChar (r * (-(↑(a*y) : ZMod (b*N+1)))))
  change (-(↑(C*N) : ℝ)) ≤ (∑ r ∈ univ.erase 0, F r).re at loss
  by_contra h
  have ne (x) (hx : x ∈ S) (y) (hy : y ∈ S) : b*x ≠ a*y := by
    intro he
    obtain ⟨d, rfl⟩ := cop.dvd_of_dvd_mul_left (show a ∣ b*x from ⟨y, he⟩)
    rw [mul_left_comm] at he
    have hy' := Nat.eq_of_mul_eq_mul_left ha he
    exact h ⟨d, Nat.pos_of_ne_zero (by
      intro hd
      have := (hs _ hx).1
      simp [hd] at this), hx, hy'.symm ▸ hy⟩
  have hz : (S.card : ℂ)^2 + ∑ r ∈ univ.erase 0, F r = 0 := by
    refine (orthogonality a b N hab S fun x hx => (hs x hx).2).trans ?_
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (ne x hx y hy)
  have hr := congrArg Complex.re hz
  rw [Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.zero_re] at hr
  have lt : (↑(C*N) : ℝ) < (S.card : ℝ)^2 := by exact_mod_cast many
  linarith

/-- The number of short spans up to N divided by √N is unbounded.
This only concerns one sequence of ranks. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ N : ℕ,
    let S := (Icc 5 N).filter fun k =>
      Nat.nth Nat.Prime (k+3) ≤ Nat.nth Nat.Prime (k-2) + 16
    C*N < S.card^2

/-- For fixed distinct dilates the total nonzero frequency contribution
is bounded below by a negative linear function of the cutoff. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → a.Coprime b → ∃ C : ℕ, ∀ N : ℕ,
    let S := (Icc 5 N).filter fun k =>
      Nat.nth Nat.Prime (k+3) ≤ Nat.nth Nat.Prime (k-2) + 16
    let F := fun r : ZMod (b*N+1) =>
      (∑ x ∈ S, ZMod.stdAddChar (r * (↑(b*x) : ZMod (b*N+1)))) *
      (∑ y ∈ S, ZMod.stdAddChar (r * (-(↑(a*y) : ZMod (b*N+1)))))
    (-(↑(C*N) : ℝ)) ≤ (∑ r ∈ univ.erase 0, F r).re

lemma ordered (abundant : H1) (corr : H2)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) (cop : a.Coprime b) :
    ∃ d > 0, ∀ k ∈ ({a*d, b*d} : Finset ℕ), ∃ t : ℕ,
      Nat.count Nat.Prime (30*t+24) = Nat.count Nat.Prime (30*t+7)+6 ∧
      k = Nat.count Nat.Prime (30*t+7)+2 := by
  obtain ⟨C, hc⟩ := corr a b ha hab cop
  obtain ⟨N, hn⟩ := abundant C
  let S := (Icc 5 N).filter fun k =>
    Nat.nth Nat.Prime (k+3) ≤ Nat.nth Nat.Prime (k-2) + 16
  have hs (x) (hx : x ∈ S) : 0 < x ∧ x ≤ N := by
    have h := mem_Icc.mp (mem_filter.mp hx).1
    omega
  obtain ⟨d, hd, hx, hy⟩ := dilate_pair a b N C ha hab.le cop S hs hn (hc N)
  refine ⟨d, hd, fun k hk => (span_iff k).mp ?_⟩
  have h : k ∈ S := by
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hx
    · exact hy
  exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a261541_R1.H1 := by
  intro abundant corr a b ha hb cop
  rcases lt_trichotomy a b with h|rfl|h
  · exact ordered abundant corr a b ha h cop
  · obtain rfl := (Nat.coprime_self _).mp cop
    refine ⟨5, by decide, fun k hk => ?_⟩
    simp at hk
    subst k
    exact ⟨0, by decide⟩
  · obtain ⟨d, hd, hs⟩ := ordered abundant corr b a hb h cop.symm
    refine ⟨d, hd, fun k hk => hs k ?_⟩
    simpa [or_comm] using hk

end OMA.R_oeis_a261541_R1_H1_R1
