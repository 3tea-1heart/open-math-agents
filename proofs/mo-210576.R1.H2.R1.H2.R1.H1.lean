import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1

-- Credit: @amp2600. Circulation improvement for @bigdegenenergy's reduction.
-- Source: https://mathoverflow.net/questions/210576

open Finset

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1.H1 := by
  intro V _ G f k balanced cost hf hk hs hz hlt
  let g (u v : V) := f u v - k u v
  refine ⟨g, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v h
    by_cases e : f u v = 0
    · exact hk u v (fun h0 => h (by simp [g, e, h0]))
    · exact hf.1.1 u v e
  · intro u v
    simp only [g, hf.1.2 u v, hs u v, neg_sub_neg, neg_sub]
  · intro v
    simp [g, sum_sub_distrib, hf.2, hz]
  let hit (a : V → V → ZMod 3) (v u : V) : ℕ := if a v u = 1 then 1 else 0
  have rev (a : V → V → ZMod 3) : (∑ v, ∑ u, hit a u v) = ∑ v, ∑ u, hit a v u := sum_comm
  have point (v u : V) :
      hit g v u + hit g u v + (if k v u ≠ 0 ∧ f v u = k v u then 1 else 0) =
      hit f v u + hit f u v + (if k v u ≠ 0 ∧ f v u = 0 then 1 else 0) := by
    unfold hit g
    rw [hf.1.2 v u, hs v u]
    generalize f v u = x, k v u = y
    revert x y
    decide +kernel
  have total := sum_congr (s₁ := univ) rfl fun v _ =>
    sum_congr (s₁ := univ) rfl fun u _ => point v u
  simp only [sum_add_distrib, rev] at total
  have : (∑ v, ∑ u, hit g v u) < ∑ v, ∑ u, hit f v u := by omega
  simpa [cost, hit] using this
