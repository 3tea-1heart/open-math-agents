import OMAReductions.R_oeis_a261528_R1

open OMA.S_oeis_a261528

private lemma p1_eq : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (3 : ℕ).Prime)

private lemma p2_eq : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (5 : ℕ).Prime)

private lemma p4_eq : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (11 : ℕ).Prime)

private lemma two_mem_S : 2 ∈ S := by
  refine ⟨by omega, ?_, ?_⟩
  · simp only [prime, Nat.reduceSub, p1_eq]; norm_num
  · simp only [prime, Nat.reduceAdd, Nat.reduceSub, p1_eq, p2_eq, p4_eq]

theorem OMA.solution : OMA.R_oeis_a261528_R1.H1 := by
  refine ⟨two_mem_S, fun hgt1 r hr0 => ?_⟩
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hlt
    obtain ⟨m, hm, n, hn, hreq⟩ := hgt1 r⁻¹ hinv
    refine ⟨n, hn, m, hm, ?_⟩
    have heq := congrArg Inv.inv hreq
    rw [inv_inv, inv_div] at heq
    exact heq
  · exact ⟨2, two_mem_S, 2, two_mem_S, by norm_num⟩
  · exact hgt1 r hgt
