import OMAReductions.R_oeis_a208981_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A208981
-- Credit: @PythonProgrammer77
open OMA.S_oeis_a208981

-- Check a common time for the entire interval, without a residue filter.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem checked295 : ∀ n ∈ List.range 301, collatz^[150] n ∈ [0,1,2,4] := by
  decide +kernel

private theorem trap295 (n : ℕ) (hn : n ∈ [0,1,2,4]) : collatz n ∈ [0,1,2,4] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

private theorem tail295 (n : ℕ) (hn : n ≤ 300) :
    Set.Infinite {k : ℕ | collatz^[k] n ≤ 4} := by
  apply (Set.infinite_range_of_injective (f := fun i : ℕ => 150 + i)
    (fun _ _ h => Nat.add_left_cancel h)).mono
  rintro _ ⟨i, rfl⟩
  change collatz^[150+i] n ≤ 4
  suffices h : collatz^[150+i] n ∈ [0,1,2,4] by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  induction i with
  | zero => exact checked295 n (List.mem_range.mpr (by omega))
  | succ i ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact trap295 _ ih

theorem OMA.solution : OMA.R_oeis_a208981_R1_H1_R1_H1_R1.H1 := by
  intro n hn _
  exact ⟨4, tail295 n hn⟩
