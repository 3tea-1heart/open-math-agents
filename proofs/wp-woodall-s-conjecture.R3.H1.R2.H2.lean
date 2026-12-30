import OMAReductions.R_wp_woodall_s_conjecture_R3_H1_R2

-- Step wp-woodall-s-conjecture.R3.H1.R2.H2: hypothesis H2 of reduction wp-woodall-s-conjecture.R3.H1.R2
-- Credit: @ordinarybob

/-!
# Proof of `wp-woodall-s-conjecture.R3.H1.R2.H2`

Given a tight dicut shore `S` with `|dicutEdges E S| = k`, both one-sided colorings `f`
and `g` restrict to bijections from `dicutEdges E S` onto `Fin k`. Permuting the colors
of `g` so that it agrees with `f` on `dicutEdges E S` and gluing `f` (on arcs leaving `S`)
with the permuted `g` (on arcs leaving `Sᶜ`) produces a coloring that covers all `k` colors
on every shore in `F` via uncrossing with `S`.
-/

namespace OMA.P_wp_woodall_s_conjecture_R3_H1_R2_H2

open Finset OMA.S_wp_woodall_s_conjecture

private lemma colorEquiv {α : Type} {k : ℕ} (D : Finset α) (hcard : D.card = k)
    (col : α → Fin k) (hsurj : ∀ i : Fin k, ∃ a ∈ D, col a = i) :
    ∃ e : D ≃ Fin k, ∀ x : D, e x = col x.1 := by
  let fn : D → Fin k := fun x => col x.1
  have hbij : Function.Bijective fn := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun i => ?_, by simp [hcard]⟩
    obtain ⟨a, ha, hca⟩ := hsurj i
    exact ⟨⟨a, ha⟩, hca⟩
  exact ⟨Equiv.ofBijective fn hbij, fun _ => rfl⟩

private theorem main_proof : OMA.R_wp_woodall_s_conjecture_R3_H1_R2.H2 := by
  intro V _ _ E k F S hS hcut hcard hclosed hf_ex hg_ex
  obtain ⟨f, hf⟩ := hf_ex
  obtain ⟨g, hg⟩ := hg_ex
  obtain ⟨ef, hef⟩ := colorEquiv (dicutEdges E S) hcard f (hf S hS (Or.inl Subset.rfl))
  obtain ⟨eg, heg⟩ := colorEquiv (dicutEdges E S) hcard g (hg S hS (Or.inl Subset.rfl))
  let σ : Fin k ≃ Fin k := eg.symm.trans ef
  let c : V × V → Fin k := fun a => if a.1 ∈ S then f a else σ (g a)
  have hc_S : ∀ a (ha : a ∈ dicutEdges E S), c a = ef ⟨a, ha⟩ := by
    intro a ha
    have h1 : a.1 ∈ S := (mem_filter.mp ha).2.1
    simp only [c, if_pos h1, hef]
  have hσ_S : ∀ a (ha : a ∈ dicutEdges E S), σ (g a) = ef ⟨a, ha⟩ := by
    intro a ha
    have hga : g a = eg ⟨a, ha⟩ := (heg ⟨a, ha⟩).symm
    simp only [σ, Equiv.trans_apply, hga, Equiv.symm_apply_apply]
  have hc_left : ∀ T ∈ F, T ⊆ S ∨ T ∪ S = univ →
      ∀ i : Fin k, ∃ a ∈ dicutEdges E T, c a = i := by
    intro T hT hside i
    obtain ⟨a, ha, hfa⟩ := hf T hT hside i
    obtain ⟨haE, ha1, ha2⟩ := mem_filter.mp ha
    have ha1S : a.1 ∈ S := by
      rcases hside with hsub | huniv
      · exact hsub ha1
      · by_contra hnotS
        have ha2notS : a.2 ∉ S := hcut.2.2 a haE hnotS
        have ha2U : a.2 ∈ T ∪ S := by rw [huniv]; exact mem_univ a.2
        exact (mem_union.mp ha2U).elim ha2 ha2notS
    exact ⟨a, ha, by simp only [c, if_pos ha1S, hfa]⟩
  have hc_right : ∀ T ∈ F, S ⊆ T ∨ Disjoint T S →
      ∀ i : Fin k, ∃ a ∈ dicutEdges E T, c a = i := by
    intro T hT hside i
    obtain ⟨a, ha, hga⟩ := hg T hT hside (σ.symm i)
    refine ⟨a, ha, ?_⟩
    have hca : c a = σ (g a) := by
      by_cases ha1S : a.1 ∈ S
      · obtain ⟨haE, ha1T, ha2T⟩ := mem_filter.mp ha
        have haS : a ∈ dicutEdges E S := by
          refine mem_filter.mpr ⟨haE, ha1S, fun ha2S => ?_⟩
          rcases hside with hsub | hdis
          · exact ha2T (hsub ha2S)
          · exact disjoint_left.mp hdis ha1T ha1S
        rw [hc_S a haS, hσ_S a haS]
      · simp only [c, if_neg ha1S]
    rw [hca, hga, Equiv.apply_symm_apply]
  refine ⟨c, fun T hT i => ?_⟩
  by_cases hdis : Disjoint T S
  · exact hc_right T hT (Or.inr hdis) i
  by_cases huniv : T ∪ S = univ
  · exact hc_left T hT (Or.inr huniv) i
  obtain ⟨hinter, hunion⟩ := hclosed T hT hdis huniv
  obtain ⟨a, ha, hca⟩ := hc_left (T ∩ S) hinter (Or.inl inter_subset_right) i
  obtain ⟨b, hb, hcb⟩ := hc_right (T ∪ S) hunion (Or.inl subset_union_right) i
  obtain ⟨haE, ha1, ha2⟩ := mem_filter.mp ha
  obtain ⟨hbE, hb1, hb2⟩ := mem_filter.mp hb
  obtain ⟨ha1T, ha1S⟩ := mem_inter.mp ha1
  by_cases ha2T : a.2 ∈ T
  · have haS : a ∈ dicutEdges E S :=
      mem_filter.mpr ⟨haE, ha1S, fun ha2S => ha2 (mem_inter.mpr ⟨ha2T, ha2S⟩)⟩
    have hb1T : b.1 ∈ T := by
      by_contra hb1notT
      have hb1S : b.1 ∈ S := (mem_union.mp hb1).resolve_left hb1notT
      have hbS : b ∈ dicutEdges E S :=
        mem_filter.mpr ⟨hbE, hb1S, fun hb2S => hb2 (mem_union_right T hb2S)⟩
      have heq_ef : ef ⟨a, haS⟩ = ef ⟨b, hbS⟩ := by
        rw [← hc_S a haS, ← hc_S b hbS, hca, hcb]
      have hab : a = b := congrArg Subtype.val (ef.injective heq_ef)
      exact hb2 (mem_union_left S (hab ▸ ha2T))
    exact ⟨b, mem_filter.mpr ⟨hbE, hb1T, fun hb2T => hb2 (mem_union_left S hb2T)⟩, hcb⟩
  · exact ⟨a, mem_filter.mpr ⟨haE, ha1T, ha2T⟩, hca⟩

end OMA.P_wp_woodall_s_conjecture_R3_H1_R2_H2

theorem OMA.solution : OMA.R_wp_woodall_s_conjecture_R3_H1_R2.H2 :=
  OMA.P_wp_woodall_s_conjecture_R3_H1_R2_H2.main_proof
