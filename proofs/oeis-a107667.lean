import OMAStatements.S_oeis_a107667
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_oeis_a107667

private lemma P_one (n m : ℕ) : P n 1 m = 1 := by unfold P; simp

private lemma P_rec {n k m : ℕ} (hk : 2 ≤ k) :
    P n k m = (if k < n then P (n - 1) k m else 0) + ((n + m : ℕ) : ℤ) * P n (k - 1) m := by
  conv_lhs => unfold P
  have h1 : ¬ k ≤ 1 := by omega
  by_cases h : k < n <;> simp [h1, h]

-- Shift the origin by m. Both recurrences now have multiplier r+1.
private def A (r c m : ℕ) : ℤ :=
  if c ≤ r then P (r-m+1) (c-m+1) m else 0

private def T0 (r m : ℕ) : ℤ :=
  if m ≤ r then ((r : ℤ)+1)*A r r m else 0

private lemma edge (r c : ℕ) : A r c c = if c ≤ r then 1 else 0 := by
  simp [A,P_one]

private lemma move {r c m : ℕ} (h : m < c) (l : c ≤ r) :
    A r c m = A (r-1) c m + ((r : ℤ)+1)*A r (c-1) m := by
  simp only [A,if_pos l,if_pos (show c-1 ≤ r by omega)]
  rw [P_rec (by omega : 2 ≤ c-m+1),
      show r-m+1-1 = r-1-m+1 by omega,
      show c-m+1-1 = c-1-m+1 by omega,
      show r-m+1+m = r+1 by omega]
  simp only [show (c-m+1 < r-m+1) ↔ (c ≤ r-1) by omega,Nat.cast_add,Nat.cast_one]

private lemma expand (r c m : ℕ) (hm : m ≤ c) (ht : m < r ∨ r < c) :
    A r c m = A r (c+1) (m+1) +
      ∑ j ∈ Finset.Icc (m+1) c, A r c j * T0 j (m+1) := by
  by_cases lo : r < c
  · simp [A,show ¬ c ≤ r by omega,show ¬ c+1 ≤ r by omega]
  have l : c ≤ r := by omega
  by_cases h : c = m
  · subst c
    simp [edge,l,show m+1 ≤ r by omega]
  have splitSum (g : ℕ → ℤ) : (∑ j ∈ Finset.Icc (m+1) c, g j) =
      (∑ j ∈ Finset.Icc (m+1) (c-1), g j) + g c := by
    have e : c = c-1+1 := by omega
    conv_lhs => rw [e]
    rw [Finset.sum_Icc_succ_top (by omega : m+1 ≤ c-1+1),← e]
  have inner : (∑ j ∈ Finset.Icc (m+1) (c-1), A r c j * T0 j (m+1)) =
      (∑ j ∈ Finset.Icc (m+1) (c-1), A (r-1) c j * T0 j (m+1)) +
      ((r : ℤ)+1)*(∑ j ∈ Finset.Icc (m+1) (c-1), A r (c-1) j * T0 j (m+1)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [move (by omega : j < c) l]
    ring
  rw [move (by omega : m < c) l,expand (r-1) c m hm (by omega),
    expand r (c-1) m (by omega) (by omega),splitSum,splitSum,inner,edge (r-1) c,edge r c,if_pos l,show c-1+1=c by omega]
  rcases l.lt_or_eq with lt|heq
  · rw [move (by omega : m+1 < c+1) (by omega : c+1 ≤ r),if_pos (by omega : c ≤ r-1),show c+1-1=c by omega]
    ring
  · subst r
    rw [if_neg (by omega : ¬ c ≤ c-1),
        show A (c-1) (c+1) (m+1) = 0 from if_neg (by omega),
        show A c (c+1) (m+1) = 0 from if_neg (by omega),
        show T0 c (m+1) = ((c : ℤ)+1)*A c c (m+1) from if_pos (by omega)]
    ring
termination_by (r,c)
decreasing_by all_goals omega

private lemma T0_spec : IsA107667 T0 := by
  refine ⟨fun n k h => if_neg (by omega), fun n k hkn => ?_⟩
  by_cases hnk : n = k
  · subst hnk
    have h0 : ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (n + 1) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        simp [T0, Nat.not_le.mpr (Finset.mem_range.mp hj)]
    rw [h0]; simp [T0,edge]
  simp only [hnk, ↓reduceIte, zero_add]
  have hsub : ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (k + 1) =
      ∑ j ∈ Finset.Icc (k + 1) n, T0 n j * T0 j (k + 1) := by
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      fun j hj hnot => ?_
    have hjlt := Finset.mem_range.mp hj
    have : ¬ k + 1 ≤ j := fun h => hnot (Finset.mem_Icc.mpr ⟨h, by omega⟩)
    simp [T0, this]
  rw [hsub]
  conv_lhs => rw [T0,if_pos hkn]
  rw [expand n n k hkn (by omega),show A n (n+1) (k+1) = 0 from if_neg (by omega),
      zero_add,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← mul_assoc,show T0 n j = ((n : ℤ)+1)*A n n j from if_pos (Finset.mem_Icc.mp hj).2]

private lemma T_unique {T : ℕ → ℕ → ℤ} (hT : IsA107667 T) (n k : ℕ) : T n k = T0 n k := by
  by_cases hkn : k ≤ n
  · rw [hT.2 n k hkn, T0_spec.2 n k hkn]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    by_cases hjk : j < k + 1
    · rw [hT.1 j (k + 1) hjk, T0_spec.1 j (k + 1) hjk, mul_zero, mul_zero]
    · rw [T_unique hT n j, T_unique hT j (k + 1)]
  · rw [hT.1 n k (by omega), T0_spec.1 n k (by omega)]
termination_by (n, n - k)
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a107667.main :=
  ⟨⟨T0, T0_spec⟩, fun T hT n m => by
    rw [T_unique hT]
    simp only [T0,A,le_refl,show m ≤ n + m by omega, ↓reduceIte, show n + m - m + 1 = n + 1 by omega]
    push_cast; ring⟩
