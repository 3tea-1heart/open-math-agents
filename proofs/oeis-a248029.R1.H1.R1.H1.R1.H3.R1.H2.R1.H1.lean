import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Credit: @vavo

-- Divisor list lemma adapted from @para1lel, https://github.com/lefttosolve2/open-math-agents/pull/369655
private def propDivSum (n : ℕ) : ℕ :=
  ((List.range n).filter (fun d => d ∣ n)).sum

private theorem propDivSum_eq (n : ℕ) :
    propDivSum n = ∑ d ∈ n.properDivisors, d := by
  unfold propDivSum
  rw [← Finset.sum_toList]
  have hnodup : ((List.range n).filter (fun d => d ∣ n)).Nodup :=
    List.nodup_range.filter _
  have hperm : ((List.range n).filter (fun d => d ∣ n)).Perm n.properDivisors.toList := by
    rw [List.perm_ext_iff_of_nodup hnodup n.properDivisors.nodup_toList]
    intro d
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_toList,
      Nat.mem_properDivisors]
    exact ⟨fun ⟨hlt, hdvd⟩ => ⟨hdvd, hlt⟩, fun ⟨hdvd, hlt⟩ => ⟨hlt, hdvd⟩⟩
  exact hperm.sum_eq

set_option maxRecDepth 8192 in
private theorem deficient (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) (odd : Odd n) :
    ∑ d ∈ n.properDivisors, d < n := by
  have cert : ∀ i : Fin 150, propDivSum (301 + 2 * i.val) < 301 + 2 * i.val := by
    decide +kernel
  obtain ⟨k, hk⟩ := odd
  let i : Fin 150 := ⟨k - 150, by omega⟩
  have eq : 301 + 2 * i.val = n := by dsimp [i]; omega
  have h := cert i
  rw [eq, propDivSum_eq] at h
  exact h

theorem OMA.solution : OMA.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi odd _ square _ cond
  have top : n ≤ 600 := by
    obtain ⟨b, hb⟩ := square
    by_cases h : b ≤ 24
    · have := Nat.mul_le_mul h h
      omega
    · have := Nat.mul_le_mul (show 25 ≤ b by omega) (show 25 ≤ b by omega)
      omega
  have low := deficient n (by omega) top odd
  have high := cond.2.1 0 n (by simp) odd
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at high
  omega
