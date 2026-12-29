import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1

-- Proof ReconstructionConjecture.reconstruction_conjecture.R1.H1.R1.H2.R1.H1.R1.H1:
-- Kelly's lemma for edges and neighbor degree counts:
-- 1. Summing |E(G - x)| = |E(K - σ x)| gives (n - 2)|E(G)| = (n - 2)|E(K)|, so |E(G)| = |E(K)|.
-- 2. Hence G.degree x = |E(G)| - |E(G - x)| = |E(K)| - |E(K - σ x)| = K.degree (σ x).
-- 3. Comparing degree-d counts in the isomorphic cards G - x ≃g K - σ x gives
--    B G x d - B G x (d + 1) = B K (σ x) d - B K (σ x) (d + 1), whence B G x d = B K (σ x) d
--    by induction on d (with B G x 0 = 0 = B K (σ x) 0).
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H1

open SimpleGraph Finset
open scoped Classical

private lemma card_edges_induce_compl {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    (G.induce {x}ᶜ).edgeFinset.card + G.degree x = G.edgeFinset.card := by
  have h1 : (G.induce {x}ᶜ).edgeFinset.card = (G.edgeFinset.filter fun e => x ∉ e).card := by
    refine card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, Sym2.mem_iff, not_or] at he ⊢
        exact ⟨he, Ne.symm a.property, Ne.symm b.property⟩
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or] at he
        refine ⟨s(⟨a, Ne.symm he.2.1⟩, ⟨b, Ne.symm he.2.2⟩), ?_, by simp⟩
        simp only [mem_edgeFinset, mem_edgeSet]
        exact he.1
  have h2 : G.degree x = (G.edgeFinset.filter fun e => x ∈ e).card := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, true_or, and_true]
      exact (G.mem_neighborFinset x y).mp hy
    · intro y1 _ y2 _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at he
        rcases he.2 with h1 | h2
        · subst h1; exact ⟨b, (G.mem_neighborFinset x b).mpr he.1, rfl⟩
        · subst h2; exact ⟨a, (G.mem_neighborFinset x a).mpr he.1.symm, Sym2.eq_swap⟩
  rw [h1, h2, add_comm]
  exact card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => x ∈ e)

private lemma sum_edges_induce_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ x : Fin n, (G.induce {x}ᶜ).edgeFinset.card) + 2 * G.edgeFinset.card =
    n * G.edgeFinset.card := by
  have hsum := sum_congr rfl fun x (_ : x ∈ Finset.univ) => card_edges_induce_compl G x
  rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  exact hsum

private lemma iso_edges_eq {n : ℕ} {G K : SimpleGraph (Fin n)} {x y : Fin n}
    (f : G.induce {x}ᶜ ≃g K.induce {y}ᶜ) :
    (G.induce {x}ᶜ).edgeFinset.card = (K.induce {y}ᶜ).edgeFinset.card := by
  refine card_bij (fun e _ => e.map f) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at he ⊢
      exact f.map_rel_iff.mpr he
  · intro e1 _ e2 _ heq
    exact Sym2.map.injective f.injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet] at he
      refine ⟨s(f.symm a, f.symm b), ?_, by simp⟩
      simp only [mem_edgeFinset, mem_edgeSet]
      exact f.symm.map_rel_iff.mpr he

private lemma deg_induce_compl {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (y : ↑({x}ᶜ : Set (Fin n))) :
    (G.induce {x}ᶜ).degree y + (if G.Adj y.val x then 1 else 0) = G.degree y.val := by
  have h1 : (G.induce {x}ᶜ).degree y = (G.neighborFinset y.val |>.filter (· ≠ x)).card := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨(G.mem_neighborFinset y.val z.val).mpr ((G.induce {x}ᶜ).mem_neighborFinset y z |>.mp hz), z.property⟩
    · intro z1 _ z2 _ heq; exact Subtype.ext heq
    · intro z hz
      obtain ⟨hzn, hzx⟩ := mem_filter.mp hz
      exact ⟨⟨z, hzx⟩, ((G.induce {x}ᶜ).mem_neighborFinset y ⟨z, hzx⟩).mpr ((G.mem_neighborFinset y.val z).mp hzn), rfl⟩
  rw [h1, ← card_neighborFinset_eq_degree]
  by_cases hadj : G.Adj y.val x
  · rw [if_pos hadj]
    have hxmem : x ∈ G.neighborFinset y.val := (G.mem_neighborFinset y.val x).mpr hadj
    have hfilt : (G.neighborFinset y.val).filter (· ≠ x) = (G.neighborFinset y.val).erase x := by
      ext z; simp [mem_erase, and_comm]
    rw [hfilt, card_erase_add_one hxmem]
  · rw [if_neg hadj, add_zero]
    have hfilt : (G.neighborFinset y.val).filter (· ≠ x) = G.neighborFinset y.val := by
      ext z
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hz hzx; subst hzx
      exact hadj ((G.mem_neighborFinset y.val z).mp hz)
    rw [hfilt]

private lemma sum_compl_eq {n : ℕ} (x : Fin n) (f : Fin n → ℕ) (hfx : f x = 0) :
    (∑ y : ↑({x}ᶜ : Set (Fin n)), f y.val) = ∑ y : Fin n, f y := by
  refine (sum_bij (fun y _ => y.val) (fun y _ => mem_filter.mpr ⟨mem_univ _, y.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ⟨⟨y, (mem_filter.mp hy).2⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)).trans ?_
  exact sum_subset (filter_subset _ _) fun y _ hy => by
    have h : y = x := by simp at hy; exact hy
    rw [h, hfx]

private lemma card_deg_eq_in_card {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) :
    (∑ y : ↑({x}ᶜ : Set (Fin n)), if (G.induce {x}ᶜ).degree y = d then (1 : ℕ) else 0) +
      (∑ y : Fin n, if G.Adj y x ∧ G.degree y = d then (1 : ℕ) else 0) =
    (∑ y : Fin n, if G.Adj y x ∧ G.degree y = d + 1 then (1 : ℕ) else 0) +
      (∑ y : Fin n, if y ≠ x ∧ G.degree y = d then (1 : ℕ) else 0) := by
  have h1 : ∀ y : ↑({x}ᶜ : Set (Fin n)),
      (if (G.induce {x}ᶜ).degree y = d then (1 : ℕ) else 0) +
        (if G.Adj y.val x ∧ G.degree y.val = d then 1 else 0) =
      (if G.Adj y.val x ∧ G.degree y.val = d + 1 then 1 else 0) +
        (if y.val ≠ x ∧ G.degree y.val = d then 1 else 0) := by
    intro y
    have hdeg := deg_induce_compl G x y
    have hne : y.val ≠ x := y.property
    by_cases ha : G.Adj y.val x
    · rw [if_pos ha] at hdeg
      have he1 : (G.induce {x}ᶜ).degree y = d ↔ G.degree y.val = d + 1 := by omega
      simp [ha, hne, he1]
    · rw [if_neg ha, add_zero] at hdeg
      have he1 : (G.induce {x}ᶜ).degree y = d ↔ G.degree y.val = d := by omega
      simp [ha, hne, he1]
  have hsum := sum_congr rfl fun y (_ : y ∈ Finset.univ) => h1 y
  simp only [sum_add_distrib] at hsum
  rw [sum_compl_eq x (fun y => if G.Adj y x ∧ G.degree y = d then (1 : ℕ) else 0) (by simp),
      sum_compl_eq x (fun y => if G.Adj y x ∧ G.degree y = d + 1 then (1 : ℕ) else 0) (by simp),
      sum_compl_eq x (fun y => if y ≠ x ∧ G.degree y = d then (1 : ℕ) else 0) (by simp)] at hsum
  exact hsum

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H1

open SimpleGraph Finset OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn G K σ hcards
  have hsum_card : (∑ x : Fin n, (G.induce {x}ᶜ).edgeFinset.card) =
      ∑ x : Fin n, (K.induce {x}ᶜ).edgeFinset.card := by
    rw [← Equiv.sum_comp σ (fun y => (K.induce {y}ᶜ).edgeFinset.card)]
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨f⟩ := hcards x
    exact iso_edges_eq f
  have hGtot := sum_edges_induce_compl G
  have hKtot := sum_edges_induce_compl K
  have hEeq : G.edgeFinset.card = K.edgeFinset.card := by
    have : (n - 2) * G.edgeFinset.card = (n - 2) * K.edgeFinset.card := by
      rw [Nat.sub_mul, Nat.sub_mul]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 2) this
  have hdeg : ∀ x : Fin n, G.degree x = K.degree (σ x) := by
    intro x
    obtain ⟨f⟩ := hcards x
    have h1 := card_edges_induce_compl G x
    have h2 := card_edges_induce_compl K (σ x)
    have h3 := iso_edges_eq f
    omega
  refine fun x => ⟨hdeg x, ?_⟩
  have hcard_d : ∀ d : ℕ,
      (∑ y : Fin n, if y ≠ x ∧ G.degree y = d then (1 : ℕ) else 0) =
      ∑ y : Fin n, if y ≠ σ x ∧ K.degree y = d then 1 else 0 := by
    intro d
    rw [← Equiv.sum_comp σ (fun y => if y ≠ σ x ∧ K.degree y = d then (1 : ℕ) else 0)]
    refine sum_congr rfl fun y _ => ?_
    simp [σ.injective.eq_iff, hdeg y]
  have hcard_iso : ∀ d : ℕ,
      (∑ y : ↑({x}ᶜ : Set (Fin n)), if (G.induce {x}ᶜ).degree y = d then (1 : ℕ) else 0) =
      ∑ y : ↑({σ x}ᶜ : Set (Fin n)), if (K.induce {σ x}ᶜ).degree y = d then 1 else 0 := by
    intro d
    obtain ⟨f⟩ := hcards x
    rw [← Equiv.sum_comp f.toEquiv (fun y => if (K.induce {σ x}ᶜ).degree y = d then (1 : ℕ) else 0)]
    refine sum_congr rfl fun y _ => ?_
    have hd : (K.induce {σ x}ᶜ).degree (f y) = (G.induce {x}ᶜ).degree y := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine (card_bij (fun z _ => f z) ?_ (fun _ _ _ _ h => f.injective h) ?_).symm
      · intro z hz
        exact ((K.induce {σ x}ᶜ).mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr (((G.induce {x}ᶜ).mem_neighborFinset _ _).mp hz))
      · intro z hz
        refine ⟨f.symm z, ((G.induce {x}ᶜ).mem_neighborFinset _ _).mpr ?_, by simp⟩
        have h := f.symm.map_rel_iff.mpr (((K.induce {σ x}ᶜ).mem_neighborFinset _ _).mp hz)
        rwa [f.symm_apply_apply] at h
    simp [hd]
  intro d
  induction d with
  | zero =>
    have h0G : (∑ y : Fin n, if G.Adj y x ∧ G.degree y = 0 then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun y _ => if_neg fun ⟨ha, hd0⟩ => by
        have : 1 ≤ G.degree y := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset y x).mpr ha⟩
        omega
    have h0K : (∑ y : Fin n, if K.Adj y (σ x) ∧ K.degree y = 0 then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun y _ => if_neg fun ⟨ha, hd0⟩ => by
        have : 1 ≤ K.degree y := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨σ x, (K.mem_neighborFinset y (σ x)).mpr ha⟩
        omega
    rw [h0G, h0K]
  | succ d ih =>
    have hG := card_deg_eq_in_card G x d
    have hK := card_deg_eq_in_card K (σ x) d
    have h1 := hcard_iso d
    have h2 := hcard_d d
    omega
