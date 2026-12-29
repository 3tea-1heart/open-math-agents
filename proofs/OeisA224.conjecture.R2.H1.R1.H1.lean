import OMAReductions.R_OeisA224_conjecture_R2_H1_R1

-- Source: https://oeis.org/A000224
-- Credit: @PythonProgrammer77
open OeisA224 Finset

-- The representatives k and n-k have the same square modulo n.
private def sqCount (n : ℕ) :=
  ((range (n / 2 + 1)).image (fun k : ℕ => k ^ 2 % n)).card

private theorem shorten (n : ℕ) (hn : 2 ≤ n) : a n = sqCount n := by
  rw [a, if_neg (by omega)]
  unfold sqCount
  apply congrArg Finset.card
  apply Subset.antisymm
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have h := mem_range.mp hk
    by_cases hsmall : k ≤ n / 2
    · exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
    refine mem_image.mpr ⟨n-k, mem_range.mpr (by omega), ?_⟩
    have e : (n-k)^2 + (2*k)*n = k^2 + n*n := by
      have hn' : n = n-k + k := by omega
      conv => lhs; arg 2; arg 2; rw [hn']
      conv => rhs; rw [hn']
      ring
    simpa using congrArg (fun x => x % n) e
  · exact image_subset_image (range_mono (by omega))

-- Separate the checks into short intervals to bound the memory used by reduction.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem checkResidues (j : ℕ) (hj : j < 10) :
    ∀ n ∈ List.range' (30*j+1) 30, n % 2 = 1 → 2 ≤ n → ¬ n.Prime →
      ¬ sqCount n * (sqCount n - 1) ∣ n ^ 2 - 1 := by
  interval_cases j <;> decide +kernel

private theorem exclusion (n k : ℕ) (h : n ≤ 300) (hi : 2 ≤ n) (ho : Odd n)
    (hc : ¬ n.Prime) : n ^ 2 ≠ a n * (a n - 1) * k + 1 := by
  rw [shorten n hi]
  intro eq
  have hm : n ∈ List.range' (30 * ((n-1)/30) + 1) 30 :=
    List.mem_range'.mpr ⟨(n-1)%30, by omega, by omega⟩
  apply checkResidues ((n-1)/30) (by omega) n hm (Nat.odd_iff.mp ho) hi hc
  exact ⟨k, by rw [eq, Nat.add_sub_cancel]⟩

theorem OMA.solution : OMA.R_OeisA224_conjecture_R2_H1_R1.H1 := by
  intro n k h hi ho hc _ _ _ _
  exact exclusion n k h hi ho hc
