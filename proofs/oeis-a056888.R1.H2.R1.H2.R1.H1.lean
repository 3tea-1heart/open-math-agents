import OMAReductions.R_oeis_a056888_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
/-! Decimal support of powers of nine. The support criterion comes from @TheBeems.
It suffices to count low decimal places, so the recursion has a fixed depth. -/

namespace Nines

def supportSize (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).filter fun x => x != 0).length

def step (n : ℕ) : ℕ := if n % 10 = 0 then 0 else 1

theorem expose (n : ℕ) : supportSize n = step n + supportSize (n/10) := by
  by_cases h : n = 0
  · simp [h, step]
  unfold supportSize
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]
  by_cases hz : n % 10 = 0
  · simp [step, hz]
  · simp [step, hz, Nat.add_comm]

def low : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n => step n + low d (n/10)

theorem low_le (d n : ℕ) : low d n ≤ supportSize n := by
  induction d generalizing n with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [low, expose n]
    exact Nat.add_le_add_left (ih _) _

def check : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, k => decide (908 ≤ low 1050 (9^k)) && check len (k+1)

def rangeBound (a b : ℕ) : Prop :=
  ∀ k : ℕ, a ≤ k → k < b → 908 ≤ supportSize (9^k)

theorem valid (len a : ℕ) (h : check len a = true) : rangeBound a (a+len) := by
  induction len generalizing a with
  | zero => unfold rangeBound; intros; omega
  | succ len ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk ht
    rcases hk.eq_or_lt with rfl|hl
    · exact le_trans h.1 (low_le _ _)
    · exact ih _ h.2 k hl (by omega)

theorem join {a b c : ℕ} (h : rangeBound a b) (j : rangeBound b c) : rangeBound a c := by
  intro k hk hh
  rcases lt_or_ge k b with ht|ht
  · exact h k hk ht
  · exact j k ht hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1501 : rangeBound 1501 1526 := valid 25 1501 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1526 : rangeBound 1526 1551 := valid 25 1526 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1551 : rangeBound 1551 1576 := valid 25 1551 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1576 : rangeBound 1576 1601 := valid 25 1576 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1601 : rangeBound 1601 1626 := valid 25 1601 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1626 : rangeBound 1626 1651 := valid 25 1626 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1651 : rangeBound 1651 1676 := valid 25 1651 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1676 : rangeBound 1676 1701 := valid 25 1676 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1701 : rangeBound 1701 1726 := valid 25 1701 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1726 : rangeBound 1726 1751 := valid 25 1726 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1751 : rangeBound 1751 1776 := valid 25 1751 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1776 : rangeBound 1776 1801 := valid 25 1776 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1801 : rangeBound 1801 1826 := valid 25 1801 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1826 : rangeBound 1826 1851 := valid 25 1826 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1851 : rangeBound 1851 1876 := valid 25 1851 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1876 : rangeBound 1876 1901 := valid 25 1876 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1901 : rangeBound 1901 1926 := valid 25 1901 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1926 : rangeBound 1926 1951 := valid 25 1926 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1951 : rangeBound 1951 1976 := valid 25 1951 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b1976 : rangeBound 1976 2001 := valid 25 1976 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2001 : rangeBound 2001 2026 := valid 25 2001 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2026 : rangeBound 2026 2051 := valid 25 2026 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2051 : rangeBound 2051 2076 := valid 25 2051 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2076 : rangeBound 2076 2101 := valid 25 2076 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2101 : rangeBound 2101 2126 := valid 25 2101 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2126 : rangeBound 2126 2151 := valid 25 2126 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2151 : rangeBound 2151 2176 := valid 25 2151 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2176 : rangeBound 2176 2201 := valid 25 2176 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2201 : rangeBound 2201 2226 := valid 25 2201 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2226 : rangeBound 2226 2251 := valid 25 2226 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2251 : rangeBound 2251 2276 := valid 25 2251 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2276 : rangeBound 2276 2301 := valid 25 2276 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2301 : rangeBound 2301 2326 := valid 25 2301 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2326 : rangeBound 2326 2351 := valid 25 2326 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2351 : rangeBound 2351 2376 := valid 25 2351 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2376 : rangeBound 2376 2401 := valid 25 2376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2401 : rangeBound 2401 2426 := valid 25 2401 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2426 : rangeBound 2426 2451 := valid 25 2426 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2451 : rangeBound 2451 2476 := valid 25 2451 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2476 : rangeBound 2476 2501 := valid 25 2476 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2501 : rangeBound 2501 2526 := valid 25 2501 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2526 : rangeBound 2526 2551 := valid 25 2526 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2551 : rangeBound 2551 2576 := valid 25 2551 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2576 : rangeBound 2576 2601 := valid 25 2576 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2601 : rangeBound 2601 2626 := valid 25 2601 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2626 : rangeBound 2626 2651 := valid 25 2626 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2651 : rangeBound 2651 2676 := valid 25 2651 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2676 : rangeBound 2676 2701 := valid 25 2676 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2701 : rangeBound 2701 2726 := valid 25 2701 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2726 : rangeBound 2726 2751 := valid 25 2726 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2751 : rangeBound 2751 2776 := valid 25 2751 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2776 : rangeBound 2776 2801 := valid 25 2776 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2801 : rangeBound 2801 2826 := valid 25 2801 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2826 : rangeBound 2826 2851 := valid 25 2826 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2851 : rangeBound 2851 2876 := valid 25 2851 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2876 : rangeBound 2876 2901 := valid 25 2876 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2901 : rangeBound 2901 2926 := valid 25 2901 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2926 : rangeBound 2926 2951 := valid 25 2926 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2951 : rangeBound 2951 2976 := valid 25 2951 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem b2976 : rangeBound 2976 3001 := valid 25 2976 (by decide +kernel)

theorem verified : rangeBound 1501 3001 :=
  (join (join (join (join (join (join b1501 b1526) (join b1551 b1576)) (join (join b1601 b1626) (join b1651 b1676))) (join (join (join b1701 b1726) (join b1751 b1776)) (join (join b1801 b1826) (join b1851 b1876)))) (join (join (join (join b1901 b1926) (join b1951 b1976)) (join (join b2001 b2026) (join b2051 b2076))) (join (join (join b2101 b2126) (join b2151 b2176)) (join (join b2201 b2226) (join b2251 b2276))))) (join (join (join (join (join b2301 b2326) (join b2351 b2376)) (join (join b2401 b2426) (join b2451 b2476))) (join (join (join b2501 b2526) (join b2551 b2576)) (join (join b2601 b2626) (join b2651 b2676)))) (join (join (join (join b2701 b2726) (join b2751 b2776)) (join (join b2801 b2826) (join b2851 b2876))) (join (join b2901 b2926) (join b2951 b2976)))))

end Nines

theorem OMA.solution : OMA.R_oeis_a056888_R1_H2_R1_H2_R1.H1 := by
  intro k h h'
  exact lt_of_lt_of_le (by decide : 891 < 908) (Nines.verified k h (Nat.lt_succ_of_le h'))
