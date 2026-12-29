import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-!
With `Pattern1` and `Triple 4 9 10` fixed, the 3-secant through points 3 and 9 has third marked
point 11 or 12, giving a balanced 2-way split (66 vs 72 unique 37-triple completions modulo
`{13, 14}` and `{17, 18}`).
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1
-- Credit: @ztian9959-cmd

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Finset
open scoped Classical

open private Model D Valid Layout Triple triangle Pattern1 from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
open private not_all_high from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M ∧ Triple M 4 9 10 ∧ Triple M 3 9 11

def H2 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M ∧ Triple M 4 9 10 ∧ Triple M 3 9 12

private lemma candidates : ∀ r : Fin 19, r ≠ 3 → r ≠ 9 →
    Disjoint (D r) (D 3) → Disjoint (D r) (D 9) → 10 ≤ r.val →
    r = 11 ∨ r = 12 := by decide

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  rintro h1 h2 ⟨M, valid, lay, pattern, t4910⟩
  obtain ⟨r, rp, rq, dp, dq, hit⟩ := triangle M valid lay.1 3 9 (by decide) (by decide)
  have hr := not_all_high lay.2 (by decide : (3 : Fin 19) ≠ 9) rp rq
    (by decide) (by decide) hit
  rcases candidates r rp rq dp dq hr with rfl | rfl
  · exact h1 ⟨M, valid, lay, pattern, t4910, hit⟩
  · exact h2 ⟨M, valid, lay, pattern, t4910, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1