import OMAReductions.R_oeis_a304522_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a304522.R1.H2.R1.H1`

For `n = 1001`, both `0 = Nat.fib 0` and `8 = Nat.fib 6` yield distinct representations of `1001`
as a Fibonacci number plus a positive odd squarefree number (`1001 = 7 * 11 * 13` and
`993 = 3 * 331`), giving `2 ≤ a 1001`.
-/

namespace OMA.P_oeis_a304522_R1_H2_R1_H1

open OMA.S_oeis_a304522

private lemma squarefree_of_bound (n B : ℕ) (hn : 0 < n) (hB : n < B * B)
    (h : ∀ d : Fin B, 2 ≤ d.val → ¬ d.val * d.val ∣ n) : Squarefree n := by
  intro d hd
  by_contra hnu
  have hd2 : 2 ≤ d := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp at hd
      omega
    · have hd1 : d ≠ 1 := fun h1 => hnu (by rw [h1]; exact isUnit_one)
      omega
  have hle : d * d ≤ n := Nat.le_of_dvd hn hd
  have hlt : d < B := by nlinarith
  exact h ⟨d, hlt⟩ hd2 hd

private lemma mem_reps_zero : (0 : ℕ) ∈ reps 1001 := by
  refine ⟨⟨0, rfl⟩, by decide, ⟨500, by decide⟩, ?_⟩
  exact squarefree_of_bound 1001 32 (by decide) (by decide) (by decide)

private lemma mem_reps_eight : (8 : ℕ) ∈ reps 1001 := by
  refine ⟨⟨6, by decide⟩, by decide, ⟨496, by decide⟩, ?_⟩
  exact squarefree_of_bound (1001 - 8) 32 (by decide) (by decide) (by decide)

theorem two_le_a_1001 : 2 ≤ a 1001 := by
  have hfin : (reps 1001).Finite :=
    (Set.finite_lt_nat 1001).subset fun _ hf => hf.2.1
  have hsub : ({0, 8} : Set ℕ) ⊆ reps 1001 := by
    intro f hf
    rcases hf with rfl | rfl
    · exact mem_reps_zero
    · exact mem_reps_eight
  have hcard : ({0, 8} : Set ℕ).ncard ≤ (reps 1001).ncard :=
    Set.ncard_le_ncard hsub hfin
  have htwo : ({0, 8} : Set ℕ).ncard = 2 := by
    rw [Set.ncard_pair (by decide : (0 : ℕ) ≠ 8)]
  simpa [a, htwo] using hcard

end OMA.P_oeis_a304522_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a304522_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have h2 := OMA.P_oeis_a304522_R1_H2_R1_H1.two_le_a_1001
  exact ⟨by omega, fun h1 => by omega⟩
