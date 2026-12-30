import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1

open scoped Nat.Prime

-- Prime indices start at zero. The gap from index n to index n+k spans k steps.

-- This step covers every shift, including shifts much larger than the window.
def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → x ≤ 452 → 27 ≤ y → π (y+x) ≤ π y + π x

-- Only strict records for short runs remain. One earlier run of no greater
-- length eliminates n. A single split violating any of the three tests
-- eliminates the pair. The first test depends on k alone.
def H2 : Prop :=
  ∀ k n : ℕ, 87 ≤ k → k ≤ n →
    (∀ m : ℕ, 9 ≤ m → m < n → Nat.nth Nat.Prime (n+k) + Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m+k) + Nat.nth Nat.Prime n) →
    (∀ i : ℕ, 0 < i → i < k →
      Nat.nth Nat.Prime i + Nat.nth Nat.Prime (k-i) ≤ Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n+i) + Nat.nth Nat.Prime (k-i) < Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n+k) + Nat.nth Nat.Prime (k-i) < Nat.nth Nat.Prime (n+k-i) + Nat.nth Nat.Prime k) →
    Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (n+k) + 1

theorem count_iff (x k : ℕ) : π x ≤ k ↔ x+1 ≤ Nat.nth Nat.Prime k :=
  Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

private theorem before (k : ℕ) : π (Nat.nth Nat.Prime k - 1) = k := by
  rw [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem count452 : π 452 = 87 := by decide +kernel

private theorem gap (small : H1) (records : H2) (k n : ℕ)
    (hk : 1 ≤ k) (hn : 9 ≤ n) (hkn : k ≤ n) :
    Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (n+k) + 1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k prev =>
    by_cases low : k < 87
    · have hklo : k+2 ≤ Nat.nth Nat.Prime k := Nat.add_two_le_nth_prime k
      have hkhi : Nat.nth Nat.Prime k < 453 := by
        by_contra! notlt
        have := (count_iff 452 k).mpr notlt
        rw [count452] at this
        omega
      have hnlo := (count_iff 27 n).mp (by
        have : π 27 = 9 := by decide +kernel
        omega)
      have hb := small (Nat.nth Nat.Prime k - 1) (Nat.nth Nat.Prime n - 1) (by omega) (by omega) (by omega)
      rw [before, before, count_iff] at hb
      omega
    induction n using Nat.strong_induction_on with
    | h n earlier =>
      by_contra! bad
      apply (not_le_of_gt bad)
      apply records k n (by omega) hkn
      · intro m hm hmn
        have hm' : Nat.nth Nat.Prime m + Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (m+k) + 1 := by
          by_cases hmk : m < k
          · have := prev m hmk k (by omega) (by omega) (by omega)
            rw [Nat.add_comm k m] at this
            omega
          · exact earlier m hmn hm (by omega)
        omega
      · intro i hi hik
        have ha := prev i hik n hi hn (by omega)
        have hb := prev (k-i) (by omega) (n+i) (by omega) (by omega) (by omega)
        have hc := prev (k-i) (by omega) n (by omega) hn (by omega)
        rw [show n+i+(k-i) = n+k by omega] at hb
        rw [show n+(k-i) = n+k-i by omega] at hc
        exact ⟨by omega, by omega, by omega⟩

private theorem toCard (z : ℕ) : π z = ((Finset.Ioc 0 z).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H2 := by
  intro small records x y hx hxy
  have h9 : π 27 = 9 := by decide +kernel
  have hxm := Nat.monotone_primeCounting hx
  have hym := Nat.monotone_primeCounting hxy
  have h := gap small records (π x) (π y) (by omega) (by omega) hym
  have hx' := (count_iff x (π x)).mp le_rfl
  have hy' := (count_iff y (π y)).mp le_rfl
  have hs := (count_iff (y+x) (π y + π x)).mpr (by omega)
  rw [toCard (y+x), ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) (Nat.le_add_right y x),
    Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)),
    ← toCard y, toCard x] at hs
  omega

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1
