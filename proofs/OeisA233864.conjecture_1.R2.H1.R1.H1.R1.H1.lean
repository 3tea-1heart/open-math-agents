import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1_H1_R1

-- Credit: @GearoidDC
-- The boundary in @thread3d's split is the first index above @anywheredoor's
-- initial segment. Use the prime-predecessor criterion of @astrobiopunk in R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/409114a33b22fa9f8d7164c42fa5dc79fa1f7526/reductions/OeisA233864.conjecture_1.R2.lean

namespace SunBoundary

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A symmetric pair whose distance has prime predecessor supplies both
a partition and an actual term counted by Sun's sequence. -/
theorem from_distance (n m : ℕ) (hm : 2 ≤ m) (hlt : m < 2*n-1)
    (hr : (m-1).Prime) (hp : (2*n-1-m).Prime) (hq : (2*n-1+m).Prime) :
    0 < OeisA233864.a n ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 2*n-3 ∧ p + q = 2*(2*n-1) := by
  constructor
  · have sig : σ 1 (m-1) = m := by
      have h := sigma_one_apply_prime_pow (i := 1) hr
      simp [Finset.sum_range_succ] at h
      omega
    unfold OeisA233864.a
    rw [if_neg (by omega : n ≠ 0)]
    apply Finset.card_pos.mpr
    refine ⟨m, Finset.mem_filter.mpr ⟨?_, hlt, hp, hq⟩⟩
    exact Finset.mem_image.mpr ⟨m-1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, sig⟩
  · exact ⟨2*n-1-m, 2*n-1+m, hp, hq, by omega, by omega⟩

theorem boundary : 0 < OeisA233864.a 4892 ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 9781 ∧ p + q = 19566 := by
  exact from_distance 4892 104 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SunBoundary

theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst n
  exact SunBoundary.boundary.2
