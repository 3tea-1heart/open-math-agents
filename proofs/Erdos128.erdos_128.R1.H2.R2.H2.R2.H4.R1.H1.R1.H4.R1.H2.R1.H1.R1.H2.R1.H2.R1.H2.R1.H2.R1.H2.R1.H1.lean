import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Group the quota sum by the two edge intersection sizes. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ edges B C hBC t k
  dsimp only
  let weight (r : ℕ) (k : ℤ) : ℕ → ℤ
    | 0 => r.descFactorial (min r 2)
    | 1 => k * max ((r : ℤ) - 1) 1
    | _+2 => k*(k-1)
  let hit (f : Sym2 V) (i j : ℕ) := #(f.toFinset ∩ B) = i ∧ #(f.toFinset ∩ C) = j
  let w (i j : ℕ) := weight #B k i * weight #C (t - k) j
  let term (f : Sym2 V) (i j : ℕ) := if hit f i j then w i j else 0
  have hTerm (f : Sym2 V) :
      w #(f.toFinset ∩ B) #(f.toFinset ∩ C) =
        term f 0 0 + term f 1 0 + term f 0 1 + term f 2 0 + term f 1 1 + term f 0 2 := by
    have hDisjoint : Disjoint (f.toFinset ∩ B) (f.toFinset ∩ C) :=
      hBC.mono inter_subset_right inter_subset_right
    have hTotal : #(f.toFinset ∩ B) + #(f.toFinset ∩ C) ≤ 2 := by
      rw [← card_union_of_disjoint hDisjoint, ← inter_union_distrib_left]
      refine (card_le_card inter_subset_left).trans ?_
      rw [Sym2.card_toFinset]
      split <;> decide
    generalize hi : #(f.toFinset ∩ B) = i at hTotal ⊢
    generalize hj : #(f.toFinset ∩ C) = j at hTotal ⊢
    have hi' : i ≤ 2 := by omega
    have hj' : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> (try omega) <;> simp [term, hit, hi, hj]
  have hSum (i j : ℕ) :
      (∑ f ∈ edges, term f i j) = (#(edges.filter fun f => hit f i j) : ℤ) * w i j := by
    change (∑ f ∈ edges, if hit f i j then w i j else 0) = _
    rw [← sum_filter (f := fun _ => w i j) (p := fun f => hit f i j), sum_const, nsmul_eq_mul]
  calc
    _ = ∑ f ∈ edges,
        (term f 0 0 + term f 1 0 + term f 0 1 + term f 2 0 + term f 1 1 + term f 0 2) :=
      sum_congr rfl fun f _ => hTerm f
    _ = _ := by
      simp only [sum_add_distrib, hSum, hit, w, weight]
      ring
