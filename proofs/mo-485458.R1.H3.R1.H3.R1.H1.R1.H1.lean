import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory
open OMA.S_mo_485458
open scoped BigOperators

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H1_Data

abbrev Pattern (K : ℕ) := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)

abbrev Placement {K : ℕ} (F : Pattern K) (n : ℕ) := Fin F.1.val ↪ Fin n

def plantedCylinder {K n : ℕ} (F : Pattern K) (f : Placement F n) :
    Set (SimpleGraph (Fin n)) := Set.Ici (F.2.map f)

def failure (n d : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ¬ GenericallyUniversallyRigid G d}

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H1_Data

open MeasureTheory
open OMA.S_mo_485458 OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1

open OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H1_Data

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H1

private theorem rigid_comap {n d : ℕ} (e : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) (h : GenericallyUniversallyRigid G d) :
    GenericallyUniversallyRigid (G.comap e) d := by
  intro x hx D hD y hy u v
  let E := e.symm.prodCongr (Equiv.refl (Fin d))
  have hx' : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x (e.symm i.1) i.2) :=
    hx.comp E E.injective
  have hy' (a b : Fin n) (hab : G.Adj a b) :
      dist (x (e.symm a)) (x (e.symm b)) = dist (y (e.symm a)) (y (e.symm b)) := by
    apply hy
    simpa using hab
  simpa using h (x ∘ e.symm) hx' D hD (y ∘ e.symm) hy' (e u) (e v)

private theorem rigid_comap_iff {n d : ℕ} (e : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) :
    GenericallyUniversallyRigid (G.comap e) d ↔ GenericallyUniversallyRigid G d := by
  refine ⟨fun h => ?_, rigid_comap e G⟩
  have he := rigid_comap e.symm _ h
  rwa [SimpleGraph.comap_comap, e.self_comp_symm, SimpleGraph.comap_id] at he

private theorem comap_measurable {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Measurable (fun G : SimpleGraph (Fin n) => G.comap e) :=
  SimpleGraph.measurable_iff_adj.mpr fun u v =>
    (SimpleGraph.measurable_iff_adj.mp measurable_id) (e u) (e v)

private theorem measure_comap_invariant {n : ℕ} (e : Equiv.Perm (Fin n))
    (p : Set.Icc (0 : ℝ) 1) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    μ.map (fun G => G.comap e) = μ := by
  intro μ
  apply Measure.ext_of_singleton
  intro G
  rw [Measure.map_apply (comap_measurable e)
    (OMA.R_mo_485458_R1_H3_R1_H3_R1.measurable_graph _)]
  have hpre : (fun H : SimpleGraph (Fin n) => H.comap e) ⁻¹' {G} =
      {G.map e.toEmbedding} := by
    ext H
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← SimpleGraph.comap_symm, ← h, SimpleGraph.comap_comap]
      change H = H.comap (⇑e ∘ ⇑e.symm)
      rw [show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, SimpleGraph.comap_id]
    · rintro rfl
      exact SimpleGraph.comap_map_eq e.toEmbedding G
  change SimpleGraph.binomialRandom (Fin n) p _ = SimpleGraph.binomialRandom (Fin n) p _
  have hc : (G.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ e.toEmbedding.sym2Map.injective]
  rw [hpre, SimpleGraph.binomialRandom_singleton, SimpleGraph.binomialRandom_singleton, hc]

theorem placement_symmetry : H1 := by
  intro n d K p F f g
  let μ := SimpleGraph.binomialRandom (Fin n) p
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let T : SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun G => G.comap e
  have hm (S : Set (SimpleGraph (Fin n))) : μ.real (T ⁻¹' S) = μ.real S := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (comap_measurable e)
        (OMA.R_mo_485458_R1_H3_R1_H3_R1.measurable_graph S),
      measure_comap_invariant e p]
  have hC : T ⁻¹' plantedCylinder F f = plantedCylinder F g := by
    ext G
    change F.2.map f ≤ G.comap e ↔ F.2.map g ≤ G
    rw [SimpleGraph.map_le_iff_le_comap, SimpleGraph.map_le_iff_le_comap,
      SimpleGraph.comap_comap]
    rw [show (⇑e ∘ ⇑f) = ⇑g from funext he]
  have hA : T ⁻¹' failure n d = failure n d := by
    ext G
    change ¬ GenericallyUniversallyRigid (G.comap e) d ↔ ¬ GenericallyUniversallyRigid G d
    rw [rigid_comap_iff]
  have hPair := hm (plantedCylinder F f ∩ failure n d)
  rw [Set.preimage_inter, hC, hA] at hPair
  have hSingle := hm (plantedCylinder F f)
  rw [hC] at hSingle
  exact ⟨hSingle.symm, hPair.symm⟩

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H1.placement_symmetry
