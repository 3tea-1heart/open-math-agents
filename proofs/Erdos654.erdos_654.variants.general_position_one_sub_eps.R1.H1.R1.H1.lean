import OMAReductions.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H1_R1

-- Credit: @yi908478-oss
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287694
/-
This is the graph input H1 in @zxcipo753's reduction #287694 of the
general-position variant of Erdős 654. We use the triangle removal lemma
of Yaël Dillies and Bhavik Mehta in
Mathlib.Combinatorics.SimpleGraph.Triangle.Removal.

Each unordered triangle is covered by the family's ordered count. After
applying SimpleGraph.triangle_removal we keep both orientations of every
deleted edge so that all cyclic readings of a triangle are hit.
-/

namespace TriangleRemoval654

open Finset SimpleGraph Filter
open scoped Classical

/-- Forgetting the subtype labels maps the 3-cliques injectively into
the union of the families indexed by the ordered bases. -/
private lemma count_triangles {V : Type} [DecidableEq V] (A : Finset V)
    (R : V → V → Prop) (G : SimpleGraph A) [DecidableRel G.Adj]
    (hR : ∀ a b : A, G.Adj a b → R a.val b.val) :
    #(G.cliqueFinset 3) ≤
      ∑ p ∈ A.offDiag, #(A.filter fun c => R p.1 p.2 ∧ R p.2 c ∧ R c p.1) := by
  let thirds (p : V × V) := A.filter fun c => R p.1 p.2 ∧ R p.2 c ∧ R c p.1
  let pieces (p : V × V) := (thirds p).image fun c => ({p.1, p.2, c} : Finset V)
  let forget : Finset A → Finset V := Finset.image Subtype.val
  have hinj : Function.Injective forget := image_injective Subtype.val_injective
  calc
    _ ≤ #(A.offDiag.biUnion pieces) := by
      refine card_le_card_of_injOn forget ?_ hinj.injOn
      intro t ht
      obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
      have hne : a.val ≠ b.val := fun e => ab.ne (Subtype.ext e)
      refine mem_biUnion.mpr ⟨(a.val, b.val), mem_offDiag.mpr ⟨a.property, b.property, hne⟩, ?_⟩
      refine mem_image.mpr ⟨c.val, mem_filter.mpr
        ⟨c.property, hR a b ab, hR b c bc, hR c a ac.symm⟩, ?_⟩
      simp [forget]
    _ ≤ ∑ p ∈ A.offDiag, #(pieces p) := card_biUnion_le
    _ ≤ ∑ p ∈ A.offDiag, #(thirds p) := sum_le_sum fun _ _ => card_image_le

private def pairs {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) := univ.filter fun (x,y) => G.Adj x y

private lemma in_pairs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} : (x,y) ∈ pairs G ↔ G.Adj x y :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- Passing to ordered pairs doubles the number of removed edges. -/
private lemma count_removed {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) :
    (#(pairs G \ pairs H) : ℝ) = 2 * (#G.edgeFinset - #H.edgeFinset : ℝ) := by
  have hsub : pairs H ⊆ pairs G := by
    rintro ⟨x,y⟩ h
    exact in_pairs.mpr (hHG (in_pairs.mp h))
  have g : #(pairs G) = 2 * #G.edgeFinset := G.two_mul_card_edgeFinset.symm
  have h : #(pairs H) = 2 * #H.edgeFinset := H.two_mul_card_edgeFinset.symm
  rw [cast_card_sdiff hsub, g, h]
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_sub]

/-- Project the removed pairs back to the original labels. -/
private lemma transversal {V : Type} [DecidableEq V] (A : Finset V)
    (R : V → V → Prop) (G H : SimpleGraph A) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hR : ∀ a b : A, R a.val b.val → G.Adj a b) (hHG : H ≤ G) (hfree : H.CliqueFree 3) :
    ∃ D ⊆ A.offDiag, (#D : ℝ) ≤ 2 * (#G.edgeFinset - #H.edgeFinset : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, R a b → R b c → R c a →
        (a,b) ∈ D ∨ (b,c) ∈ D ∨ (c,a) ∈ D := by
  let forget : A × A → V × V := fun p => (p.1.val, p.2.val)
  let D := (pairs G \ pairs H).image forget
  have kept (x y : A) (h : R x.val y.val) (hd : (x.val,y.val) ∉ D) : H.Adj x y := by
    by_contra hn
    apply hd
    exact mem_image.mpr ⟨(x,y), mem_sdiff.mpr
      ⟨in_pairs.mpr (hR x y h), fun e => hn (in_pairs.mp e)⟩, rfl⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨x,y⟩, he, rfl⟩ := mem_image.mp hp
    have hxy : G.Adj x y := in_pairs.mp (mem_sdiff.mp he).1
    exact mem_offDiag.mpr ⟨x.property, y.property, fun e => hxy.ne (Subtype.ext e)⟩
  · rw [← count_removed hHG]
    exact Nat.cast_le.mpr card_image_le
  · intro a ha b hb c hc ab bc ca
    by_contra! miss
    let x : A := ⟨a,ha⟩
    let y : A := ⟨b,hb⟩
    let z : A := ⟨c,hc⟩
    exact hfree {x,y,z} (is3Clique_triple_iff.mpr
      ⟨kept x y ab miss.1, (kept z x ca miss.2.2).symm, kept y z bc miss.2.1⟩)

/-- The requested estimate works for arbitrary labels and every positive
cardinality. Halving the removal parameter pays for both orientations. -/
theorem solve (V : Type) [DecidableEq V] :
    ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset V, #A = n →
      ∀ R : V → V → Prop, (∀ a, ¬ R a a) → (∀ a b, R a b → R b a) →
        ((∑ p ∈ A.offDiag, #(A.filter fun c => R p.1 p.2 ∧ R p.2 c ∧ R c p.1) : ℕ) : ℝ)
          ≤ δ * (n : ℝ)^3 →
        ∃ D ⊆ A.offDiag, (#D : ℝ) ≤ η * (n : ℝ)^2 ∧
          ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, R a b → R b c → R c a →
            (a,b) ∈ D ∨ (b,c) ∈ D ∨ (c,a) ∈ D := by
  intro η hη
  have hbound := triangleRemovalBound_pos (half_pos hη)
  refine ⟨triangleRemovalBound (η/2)/2, half_pos hbound, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn A hA R hloop hsym few
  let G : SimpleGraph A := {
    Adj := fun x y => R x.val y.val
    symm := ⟨fun x y => hsym x.val y.val⟩
    loopless := ⟨fun x => hloop x.val⟩
  }
  have size : Fintype.card A = n := (Fintype.card_coe A).trans hA
  have sparse : (#(G.cliqueFinset 3) : ℝ) <
      triangleRemovalBound (η/2) * (Fintype.card A : ℝ)^3 := by
    rw [size]
    have card := count_triangles A R G (fun _ _ h => h)
    have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ((Nat.cast_le.mpr card).trans few).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hbound) (pow_pos pos 3))
  obtain ⟨H, hHG, dec, cost, free⟩ := SimpleGraph.triangle_removal sparse
  let _ : DecidableRel H.Adj := dec
  obtain ⟨D, sub, hD, hit⟩ := transversal A R G H (fun _ _ h => h) hHG free
  refine ⟨D, sub, ?_, hit⟩
  rw [size, Nat.cast_pow] at cost
  linarith only [hD, cost]

end TriangleRemoval654

theorem OMA.solution :
    OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H1_R1.H1 := by
  classical
  exact TriangleRemoval654.solve _
