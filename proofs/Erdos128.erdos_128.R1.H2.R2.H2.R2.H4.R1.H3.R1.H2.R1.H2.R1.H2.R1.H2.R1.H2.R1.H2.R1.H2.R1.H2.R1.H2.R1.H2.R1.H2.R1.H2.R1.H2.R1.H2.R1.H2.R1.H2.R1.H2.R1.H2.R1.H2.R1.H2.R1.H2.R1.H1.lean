import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Expand each neighborhood bound over the integers, then sum with degree weights. -/

open scoped BigOperators Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ d e M
  dsimp only
  intro hHand hpoint
  let n := Fintype.card V
  have hweighted (x : V) :
      (4*e+1+3*n*d x+2*d x^2+n)*d x≤(n^2+(4*M+2)*d x)*d x := by
    obtain ⟨hsmall, hM, hp⟩ := hpoint x
    change 2*d x<n at hsmall
    have hsub : d x≤n-1 := by omega
    have hn : 1≤n := by omega
    have hclear : 4*e+1+3*n*d x+2*d x^2+n≤n^2+(4*M+2)*d x := by
      change 4*e<4*d x*(M-d x)+(n-1-d x)*(n-2*d x) at hp
      have hb := Nat.succ_le_of_lt hp
      zify [hM, hsub, hn, hsmall.le] at hb ⊢
      linarith only [hb]
    exact Nat.mul_le_mul_right _ hclear
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hweighted x)
  calc
    _ = ∑ x : V, ((4*e+1+3*n*d x+2*d x^2+n)*d x) := by
      simp_rw [show ∀ x : V, (4*e+1+3*n*d x+2*d x^2+n)*d x =
          (4*e+1+n)*d x+3*n*d x^2+2*d x^3 from fun x => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hHand]
      ring
    _ ≤ ∑ x : V, ((n^2+(4*M+2)*d x)*d x) := hsum
    _ = _ := by
      simp_rw [show ∀ x : V, (n^2+(4*M+2)*d x)*d x =
        n^2*d x+(4*M+2)*d x^2 from fun x => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hHand]
      ring
