import OMAReductions.R_wp_woodall_s_conjecture_R3

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394765. Woodall's conjecture (1976).

namespace OMA.R_wp_woodall_s_conjecture_R3_H2_R1
open OMA.S_wp_woodall_s_conjecture Finset

/- A color class meeting every dicut is a dijoin. It suffices to color
families of incomparable dicuts that cannot be split along a small overlap.
A cut of size k is tight. If a tight cut on each side contains the overlap,
colors on that overlap must be distinct and we can still glue. -/
/-- All cuts in the family are tight. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    k % 2 ≠ 0 → 3 ≤ k →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ∀ F : Finset (Finset (V × V)),
    (∀ D ∈ F, ∃ S, IsDicutSet E S ∧ D = dicutEdges E S) →
    (∀ D ∈ F, ∀ T ∈ F, D ⊆ T → D = T) →
    (∀ A B : Finset (Finset (V × V)), A ⊂ F → B ⊂ F → A ∪ B = F →
      let I := A.biUnion id ∩ B.biUnion id
      2 ≤ I.card ∧ ¬ ((∃ D ∈ A, D.card = k ∧ I ⊆ D) ∧ (∃ T ∈ B, T.card = k ∧ I ⊆ T))) →
    (∀ D ∈ F, D.card = k) →
    ∃ f : V × V → Fin k, ∀ D ∈ F, ∀ i, ∃ a ∈ D, f a = i

/-- The family contains a cut with more than k arcs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    k % 2 ≠ 0 → 3 ≤ k →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ∀ F : Finset (Finset (V × V)),
    (∀ D ∈ F, ∃ S, IsDicutSet E S ∧ D = dicutEdges E S) →
    (∀ D ∈ F, ∀ T ∈ F, D ⊆ T → D = T) →
    (∀ A B : Finset (Finset (V × V)), A ⊂ F → B ⊂ F → A ∪ B = F →
      let I := A.biUnion id ∩ B.biUnion id
      2 ≤ I.card ∧ ¬ ((∃ D ∈ A, D.card = k ∧ I ⊆ D) ∧ (∃ T ∈ B, T.card = k ∧ I ⊆ T))) →
    (∃ D ∈ F, k < D.card) →
    ∃ f : V × V → Fin k, ∀ D ∈ F, ∀ i, ∃ a ∈ D, f a = i

variable {α : Type} {k : ℕ}

/-- On any part of a tight cut, a coloring using all k colors is injective. -/
lemma distinct_on_tight (f : α → Fin k) (I D : Finset α) (sub : I ⊆ D)
    (size : D.card = k) (all : ∀ i, ∃ a ∈ D, f a = i) :
    Function.Injective (fun a : I => f a.val) := by
  have onto : Function.Surjective (fun a : D => f a.val) := by
    intro i
    obtain ⟨a, ha, hi⟩ := all i
    exact ⟨⟨a, ha⟩, hi⟩
  have bij := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨onto, by simpa using size⟩
  intro a b hab
  have eq : (⟨a.val, sub a.property⟩ : D) = ⟨b.val, sub b.property⟩ := bij.1 hab
  exact Subtype.ext (congrArg (fun x : D => x.val) eq)

/-- The two families can even have cuts in common. A color permutation
only needs to identify the two colorings on the common arcs. -/
lemma glue [DecidableEq α] (A B : Finset (Finset α)) (f g : α → Fin k)
    (ha : ∀ D ∈ A, ∀ i, ∃ a ∈ D, f a = i)
    (hb : ∀ D ∈ B, ∀ i, ∃ a ∈ D, g a = i)
    (hf : Function.Injective (fun a : ↥(A.biUnion id ∩ B.biUnion id) => f a.val))
    (hg : Function.Injective (fun a : ↥(A.biUnion id ∩ B.biUnion id) => g a.val)) :
    ∃ h : α → Fin k, ∀ D ∈ A ∪ B, ∀ i, ∃ a ∈ D, h a = i := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair _ _ hg hf
  refine ⟨fun a => if a ∈ A.biUnion id then f a else p (g a), ?_⟩
  intro D hD i
  rcases mem_union.mp hD with h | h
  · obtain ⟨a, haD, he⟩ := ha D h i
    have mem : a ∈ A.biUnion id := mem_biUnion.mpr ⟨D, h, haD⟩
    exact ⟨a, haD, by simp only [if_pos mem, he]⟩
  · obtain ⟨a, haD, he⟩ := hb D h (p.symm i)
    have eq : p (g a) = i := by rw [he, Equiv.apply_symm_apply]
    refine ⟨a, haD, ?_⟩
    dsimp only
    split
    · next mem =>
        have both : a ∈ A.biUnion id ∩ B.biUnion id :=
          mem_inter.mpr ⟨mem, mem_biUnion.mpr ⟨D, h, haD⟩⟩
        exact (hp ⟨a, both⟩).symm.trans eq
    · exact eq

theorem main : H1 → H2 → OMA.R_wp_woodall_s_conjecture_R3.H2 := by
  classical
  intro tight slack V _ _ E k odd bound
  let cuts := univ.filter (IsDicutSet E)
  let family := cuts.image (dicutEdges E)
  let Good (F : Finset (Finset (V × V))) :=
    ∃ f : V × V → Fin k, ∀ D ∈ F, ∀ i, ∃ a ∈ D, f a = i
  have realCut (D) (hD : D ∈ family) : ∃ S, IsDicutSet E S ∧ D = dicutEdges E S := by
    obtain ⟨S, h, rfl⟩ := mem_image.mp hD
    exact ⟨S, (mem_filter.mp h).2, rfl⟩
  have ok : Good family := by
    by_contra fail
    -- Choose a smallest uncolorable family of actual dicut edge sets.
    let bad := family.powerset.filter fun F => ¬ Good F
    have init : family ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fail⟩
    obtain ⟨F, hF, least⟩ := exists_min_image bad card ⟨_, init⟩
    obtain ⟨sub, no⟩ := mem_filter.mp hF
    have subF := mem_powerset.mp sub
    have cut (D) (h : D ∈ F) := realCut D (subF h)
    have large (D) (h : D ∈ F) : k ≤ D.card := by
      obtain ⟨S, hs, rfl⟩ := cut D h
      exact bound S hs
    have smaller (A) (h : A ⊂ F) : Good A := by
      by_contra hn
      have m : A ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (h.1.trans subF), hn⟩
      exact (card_lt_card h).not_ge (least _ m)
    have hk : 3 ≤ k := by
      by_contra! h
      have one : k = 1 := by omega
      apply no
      refine ⟨fun _ => ⟨0, by omega⟩, fun D hD i => ?_⟩
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < D.card from by have := large D hD; omega)
      exact ⟨a, ha, Fin.ext (by have := i.isLt; change 0 = i.val; omega)⟩
    have anti : ∀ D ∈ F, ∀ T ∈ F, D ⊆ T → D = T := by
      intro D hd T ht incl
      by_contra ne
      obtain ⟨f, hf⟩ := smaller _ (erase_ssubset ht)
      apply no
      refine ⟨f, fun U hu i => ?_⟩
      by_cases eq : U = T
      · subst U
        obtain ⟨a, ha, he⟩ := hf D (mem_erase.mpr ⟨ne, hd⟩) i
        exact ⟨a, incl ha, he⟩
      · exact hf U (mem_erase.mpr ⟨eq, hu⟩) i
    have connected (A B : Finset (Finset (V × V))) (hA : A ⊂ F) (hB : B ⊂ F)
        (eq : A ∪ B = F) :
        let I := A.biUnion id ∩ B.biUnion id
        2 ≤ I.card ∧ ¬ ((∃ D ∈ A, D.card = k ∧ I ⊆ D) ∧ (∃ T ∈ B, T.card = k ∧ I ⊆ T)) := by
      intro I
      obtain ⟨f, hf⟩ := smaller _ hA
      obtain ⟨g, hg⟩ := smaller _ hB
      have clash (u : Function.Injective (fun a : I => f a.val))
          (v : Function.Injective (fun a : I => g a.val)) : False := by
        apply no
        rw [← eq]
        exact glue A B f g hf hg u v
      constructor
      · by_contra! h
        have tiny (r : V × V → Fin k) : Function.Injective (fun a : I => r a.val) :=
          fun a b _ => Subtype.ext (card_le_one_iff.mp (by omega : I.card ≤ 1) a.2 b.2)
        exact clash (tiny f) (tiny g)
      · rintro ⟨⟨D, hd, dk, sd⟩, ⟨T, ht, tk, st⟩⟩
        exact clash (distinct_on_tight f I D sd dk (hf D hd))
          (distinct_on_tight g I T st tk (hg T ht))
    apply no
    by_cases bigger : ∃ D ∈ F, k < D.card
    · exact slack V E k odd hk bound F cut anti connected bigger
    · push Not at bigger
      exact tight V E k odd hk bound F cut anti connected
        (fun D hD => le_antisymm (bigger D hD) (large D hD))
  obtain ⟨f, hf⟩ := ok
  refine ⟨fun i => E.filter fun a => f a = i, ?_, ?_⟩
  · intro i
    refine ⟨filter_subset _ _, fun S hS => ?_⟩
    have d : dicutEdges E S ∈ family :=
      mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := hf _ d i
    exact ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1, he⟩, ha⟩⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ hi hj =>
      ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

end OMA.R_wp_woodall_s_conjecture_R3_H2_R1
