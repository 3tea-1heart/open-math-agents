import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1

-- Proof ReconstructionConjecture.reconstruction_conjecture.R1.H1.R1.H2.R1.H1.R1.H2:
-- Kelly's lemma for k-cliques containing a vertex:
-- 1. Every k-clique of G lies in exactly n - k cards G - y, so
--    (n - k) * |cliqueFinset k G| = ∑_y |cliqueFinset k (G - y)|.
-- 2. Since G - y ≃g K - σ y and k < n, we obtain |cliqueFinset k G| = |cliqueFinset k K|.
-- 3. Subtracting |cliqueFinset k (G - x)| = |cliqueFinset k (K - σ x)| gives
--    |{s ∈ G.cliqueFinset k | x ∈ s}| = |{s ∈ K.cliqueFinset k | σ x ∈ s}|.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H2

open SimpleGraph Finset
open scoped Classical

private lemma card_cliques_induce_compl {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) :
    ((G.induce {x}ᶜ).cliqueFinset k).card + ((G.cliqueFinset k).filter fun s => x ∈ s).card =
    (G.cliqueFinset k).card := by
  have h1 : ((G.induce {x}ᶜ).cliqueFinset k).card =
      ((G.cliqueFinset k).filter fun s => x ∉ s).card := by
    refine card_bij (fun s _ => s.image Subtype.val) ?_ ?_ ?_
    · intro s hs
      have ⟨hcl, hcard⟩ := mem_cliqueFinset_iff.mp hs
      refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨b', hb', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hb)
        exact hcl ha' hb' (fun h => hab (congrArg Subtype.val h))
      · rw [card_image_of_injective _ Subtype.val_injective, hcard]
      · intro hx
        obtain ⟨a', _, heq⟩ := mem_image.mp hx
        exact a'.property heq
    · intro s1 _ s2 _ heq
      exact image_injective Subtype.val_injective heq
    · intro s hs
      obtain ⟨hscl, hxs⟩ := mem_filter.mp hs
      have ⟨hcl, hcard⟩ := mem_cliqueFinset_iff.mp hscl
      let t : Finset ↑({x}ᶜ : Set (Fin n)) := Finset.univ.filter fun a => a.val ∈ s
      have ht_img : t.image Subtype.val = s := by
        ext a
        simp only [mem_image, t, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨a', ha', rfl⟩; exact ha'
        · intro ha; exact ⟨⟨a, fun h => hxs (h ▸ ha)⟩, ha, rfl⟩
      refine ⟨t, mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ht_img⟩
      · intro a ha b hb hab
        have ha' : a.val ∈ s := (mem_filter.mp ha).2
        have hb' : b.val ∈ s := (mem_filter.mp hb).2
        exact hcl ha' hb' (fun h => hab (Subtype.ext h))
      · have := congrArg Finset.card ht_img
        rw [card_image_of_injective _ Subtype.val_injective] at this
        omega
  rw [h1, add_comm]
  exact card_filter_add_card_filter_not (s := G.cliqueFinset k) (p := fun s => x ∈ s)

private lemma sum_cliques_induce_compl {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (∑ x : Fin n, ((G.induce {x}ᶜ).cliqueFinset k).card) =
    (n - k) * (G.cliqueFinset k).card := by
  have hsum := sum_congr rfl fun x (_ : x ∈ Finset.univ) => card_cliques_induce_compl G x k
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hcont : (∑ x : Fin n, ((G.cliqueFinset k).filter fun s => x ∈ s).card) =
      k * (G.cliqueFinset k).card := by
    have hstep : ∀ x : Fin n,
        ((G.cliqueFinset k).filter fun s => x ∈ s).card =
          ∑ s ∈ G.cliqueFinset k, if x ∈ s then (1 : ℕ) else 0 := fun x => by
      simp [sum_boole]
    rw [sum_congr rfl fun x _ => hstep x, sum_comm]
    have hin : ∀ s ∈ G.cliqueFinset k,
        (∑ x : Fin n, if x ∈ s then (1 : ℕ) else 0) = k := by
      intro s hs
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hf : Finset.univ.filter (· ∈ s) = s := by ext x; simp
      rw [hf, (mem_cliqueFinset_iff.mp hs).2]
    rw [sum_congr rfl hin, sum_const, smul_eq_mul, mul_comm]
  rw [hcont] at hsum
  have hle : k * (G.cliqueFinset k).card ≤ n * (G.cliqueFinset k).card := by
    omega
  rw [Nat.sub_mul]
  omega

private lemma iso_cliques_eq {n : ℕ} {G K : SimpleGraph (Fin n)} {x y : Fin n}
    (f : G.induce {x}ᶜ ≃g K.induce {y}ᶜ) (k : ℕ) :
    ((G.induce {x}ᶜ).cliqueFinset k).card = ((K.induce {y}ᶜ).cliqueFinset k).card := by
  refine card_bij (fun s _ => s.image f) ?_ ?_ ?_
  · intro s hs
    have ⟨hcl, hcard⟩ := mem_cliqueFinset_iff.mp hs
    refine mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hb)
      exact f.map_rel_iff.mpr (hcl ha' hb' (fun h => hab (congrArg f h)))
    · rw [card_image_of_injective _ f.injective, hcard]
  · intro s1 _ s2 _ heq
    exact image_injective f.injective heq
  · intro s hs
    have ⟨hcl, hcard⟩ := mem_cliqueFinset_iff.mp hs
    refine ⟨s.image f.symm, mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hb)
      exact f.symm.map_rel_iff.mpr (hcl ha' hb' (fun h => hab (congrArg f.symm h)))
    · rw [card_image_of_injective _ f.symm.injective, hcard]
    · ext a
      simp only [mem_image]
      constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩; simpa using hc
      · intro ha; exact ⟨f.symm a, ⟨a, ha, rfl⟩, f.apply_symm_apply a⟩

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H2

open SimpleGraph Finset OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H2 in
open scoped Classical in
theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n G K σ hcards x k hkn
  have hsum_eq : (∑ y : Fin n, ((G.induce {y}ᶜ).cliqueFinset k).card) =
      ∑ y : Fin n, ((K.induce {y}ᶜ).cliqueFinset k).card := by
    rw [← Equiv.sum_comp σ (fun y => ((K.induce {y}ᶜ).cliqueFinset k).card)]
    refine sum_congr rfl fun y _ => ?_
    obtain ⟨f⟩ := hcards y
    exact iso_cliques_eq f k
  rw [sum_cliques_induce_compl G k, sum_cliques_induce_compl K k] at hsum_eq
  have htot : (G.cliqueFinset k).card = (K.cliqueFinset k).card :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - k) hsum_eq
  obtain ⟨f⟩ := hcards x
  have hcardx := iso_cliques_eq f k
  have h1 := card_cliques_induce_compl G x k
  have h2 := card_cliques_induce_compl K (σ x) k
  omega
