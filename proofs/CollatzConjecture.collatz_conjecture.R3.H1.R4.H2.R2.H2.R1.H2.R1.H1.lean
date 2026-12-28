import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Transfer of Collatz reciprocal sums by an affine injection. -/
open CollatzConjecture Function Finset

-- Follow the map suggested in the reduction. Four halvings after the
-- first odd step bring the image to the first iterate of n.
private theorem transfer (n : ℕ) (h : n % 6 = 1)
    (bad : ¬ ∃ t : ℕ, collatzStep^[t] n = 1) :
    ¬ ∃ t : ℕ, collatzStep^[t] (16*n+5) = 1 := by
  have back (m : ℕ) (hm : 1 < m) (hbad : ¬ ∃ t : ℕ, collatzStep^[t] (collatzStep m) = 1) :
      ¬ ∃ t : ℕ, collatzStep^[t] m = 1 := by
    rintro ⟨_ | t,ht⟩
    · exact hm.ne' ht
    exact hbad ⟨t,by simpa only [iterate_succ_apply] using ht⟩
  have step (m : ℕ) (hm : 1 < m) (e : ¬ ∃ t : ℕ, collatzStep^[t] m = 1) :
      ¬ ∃ t : ℕ, collatzStep^[t] (2*m) = 1 := by
    apply back _ (by omega)
    simpa [collatzStep, Nat.even_iff] using e
  have s : ¬ ∃ t : ℕ, collatzStep^[t] (3*n+1) = 1 := by
    rintro ⟨t,ht⟩
    apply bad
    refine ⟨t+1,?_⟩
    have hn : ¬ Even n := by rw [Nat.even_iff]; omega
    simpa only [iterate_succ_apply, show collatzStep n = 3*n+1 by simp [collatzStep,hn]] using ht
  apply back _ (by omega)
  rw [show collatzStep (16*n+5) = 2*(2*(2*(2*(3*n+1)))) by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]
    ring]
  exact step _ (by omega) (step _ (by omega) (step _ (by omega) (step _ (by omega) s)))

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro Y
  let S := @Finset.filter ℕ (fun m => 13 ≤ m ∧ (m%6 = 1 ∨ m%6 = 3) ∧
    ¬ ∃ t : ℕ, collatzStep^[t] m = 1) (fun _ => Classical.propDecidable _) (range Y)
  let T := @Finset.filter ℕ (fun m => 13 ≤ m ∧ m%6 = 3 ∧
    ¬ ∃ t : ℕ, collatzStep^[t] m = 1) (fun _ => Classical.propDecidable _) (range (21*Y))
  have inS (m : ℕ) : m ∈ S ↔ m ∈ range Y ∧ 13 ≤ m ∧ (m%6 = 1 ∨ m%6 = 3) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] m = 1 := by simp only [S, mem_filter]
  have inT (m : ℕ) : m ∈ T ↔ m ∈ range (21*Y) ∧ 13 ≤ m ∧ m%6 = 3 ∧
      ¬ ∃ t : ℕ, collatzStep^[t] m = 1 := by simp only [T, mem_filter]
  let A := S.filter (fun m => m%6 = 1)
  let B := S.filter (fun m => ¬ m%6 = 1)
  let f := fun m : ℕ => 16*m+5
  let w := fun m : ℕ => (1:ℚ) / m
  have sub : A.image f ⊆ T := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,h⟩ := mem_filter.mp hm
    obtain ⟨hr,lo,_,bad⟩ := (inS m).mp hs
    have := mem_range.mp hr
    exact (inT _).mpr ⟨mem_range.mpr (by unfold f; omega),by unfold f; omega,
        by unfold f; omega,transfer m h bad⟩
  have other : B ⊆ T := by
    intro m hm
    obtain ⟨hs,h⟩ := mem_filter.mp hm
    obtain ⟨hr,lo,res,bad⟩ := (inS m).mp hs
    have := mem_range.mp hr
    exact (inT _).mpr ⟨mem_range.mpr (by omega),lo,res.resolve_left h,bad⟩
  have mono (D : Finset ℕ) (h : D ⊆ T) : ∑ m ∈ D, w m ≤ ∑ m ∈ T, w m := by
    apply sum_le_sum_of_subset_of_nonneg h
    intros
    unfold w
    positivity
  have est : ∑ m ∈ A, w m ≤ 21 * ∑ m ∈ T, w m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mono _ sub) (by norm_num : (0:ℚ) ≤ 21))
    rw [sum_image (by intro i _ j _ e; unfold f at e; omega),mul_sum]
    apply sum_le_sum
    intro m hm
    have lo := ((inS m).mp (mem_filter.mp hm).1).2.1
    have pos : 0 < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    simp only [w,f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc]
    rw [div_le_div_iff₀ pos (by positivity)]
    have : (13:ℚ) ≤ m := by exact_mod_cast lo
    linarith
  change ∑ m ∈ S, w m ≤ 22 * ∑ m ∈ T, w m
  have split : ∑ m ∈ A, w m + ∑ m ∈ B, w m = ∑ m ∈ S, w m :=
    sum_filter_add_sum_filter_not S (fun m => m%6 = 1) w
  linarith [mono B other]
