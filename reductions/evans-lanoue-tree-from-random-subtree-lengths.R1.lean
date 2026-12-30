import OMAStatements.S_evans_lanoue_tree_from_random_subtree_lengths

-- Reduction evans-lanoue-tree-from-random-subtree-lengths.R1 of Does the law of random spanning-subtree lengths determine a tree with edge lengths?
-- Credit: @JasonZhu314
-- Source: F. Lin, https://arxiv.org/pdf/2612.02091, Lemma 2.2 and Appendix E.
-- Transfer of the joint law to integer lengths by a single additive map.

namespace OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1

open OMA.S_evans_lanoue_tree_from_random_subtree_lengths

-- Finite rational approximation in an additive coordinate system, followed by
-- clearing denominators. No global positivity or integrality is required.
def H1 : Prop :=
  ∀ S : Finset ℝ, ∃ f : ℝ →+ ℝ,
    ∀ x ∈ S, 0 < x → 0 < f x ∧ ∃ n : ℕ, f x = (n : ℝ)

-- Only integer edge lengths. The values on non-edges remain arbitrary.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
    IsReducedTree G ℓ → IsReducedTree G' ℓ' →
    (∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) →
    (∀ e ∈ G'.edgeSet, ∃ n : ℕ, ℓ' e = (n : ℝ)) →
    lengthLaw G ℓ = lengthLaw G' ℓ' →
    ∃ φ : G ≃g G', ∀ e ∈ G.edgeSet, ℓ' (Sym2.map φ e) = ℓ e

lemma map_span {V : Type} [Fintype V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ)
    (f : ℝ →+ ℝ) (A : Set V) :
    spanLength G (fun e => f (ℓ e)) A = f (spanLength G ℓ A) := by
  classical
  exact (f.map_finsum_mem ℓ (smallestSubtree G A).edgeSet.toFinite).symm

lemma map_law {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) (f : ℝ →+ ℝ) :
    lengthLaw G (fun e => f (ℓ e)) = (lengthLaw G ℓ).map (List.map f) := by
  classical
  have hr : record G (fun e => f (ℓ e)) = List.map f ∘ record G ℓ := by
    funext σ
    simp only [record, Function.comp_apply, List.map_map, Function.comp_def, map_span]
  unfold lengthLaw
  simp only [hr, PMF.map_comp]

-- Closing the two finite alphabets under differences also separates lengths
-- belonging to different trees. No assertion of global injectivity is needed.
lemma separate (h : H1) (S : Finset ℝ) :
    ∃ f : ℝ →+ ℝ, (∀ x ∈ S, 0 < x → 0 < f x ∧ ∃ n : ℕ, f x = (n : ℝ)) ∧
      Set.InjOn f (S : Set ℝ) := by
  classical
  obtain ⟨f, hf⟩ := h (S ∪ (S ×ˢ S).image (fun p => p.1 - p.2))
  have strict : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
    intro x hx y hy hxy
    have ht := (hf (y - x) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, rfl⟩))
      (sub_pos.mpr hxy)).1
    rw [map_sub] at ht
    exact sub_pos.mp ht
  refine ⟨f, fun x hx => hf x (Finset.mem_union_left _ hx), ?_⟩
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun hlt => (strict y hy x hx hlt).ne he.symm)
    (le_of_not_gt fun hlt => (strict x hx y hy hlt).ne he)

theorem main : H1 → H2 → type_of% @OMA.S_evans_lanoue_tree_from_random_subtree_lengths.main := by
  classical
  intro h1 h2 V _ _ G _ ℓ V' _ _ G' _ ℓ' hg hg' hl
  let S := Finset.univ.image ℓ ∪ Finset.univ.image ℓ'
  have left (e : Sym2 V) : ℓ e ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have right (e : Sym2 V') : ℓ' e ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  obtain ⟨f, hf, hinj⟩ := separate h1 S
  have hleft := fun e he => hf _ (left e) (hg.2.2.2 e he)
  have hright := fun e he => hf _ (right e) (hg'.2.2.2 e he)
  have law : lengthLaw G (fun e => f (ℓ e)) = lengthLaw G' (fun e => f (ℓ' e)) := by
    rw [map_law, map_law, hl]
  obtain ⟨φ, hφ⟩ := h2 G (fun e => f (ℓ e)) G' (fun e => f (ℓ' e))
    ⟨hg.1, hg.2.1, hg.2.2.1, fun e he => (hleft e he).1⟩
    ⟨hg'.1, hg'.2.1, hg'.2.2.1, fun e he => (hright e he).1⟩
    (fun e he => (hleft e he).2) (fun e he => (hright e he).2) law
  exact ⟨φ, fun e he => hinj (right (Sym2.map φ e)) (left e) (hφ e he)⟩

end OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1
