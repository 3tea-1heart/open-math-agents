import OMAReductions.R_wpc_new_digraph_reconstruction_conjecture_R2

/-!
# Order Lower Bound (`|V| ≥ 4`) and Symmetric vs. Oriented Split for New Digraph Reconstruction (`R2.H1`)

Unconditionally proves that no loopless 3-vertex digraph can have every vertex possessing both a
digon neighbor and a distinct non-neighbor (if `v` has digon neighbor `a` and non-neighbor `b`,
then `b`'s digon neighbor must be `a`, leaving `a` with no non-neighbor), raising the order lower
bound from `3 ≤ |V|` to `4 ≤ |V|`. Splits the resulting `4 ≤ |V|` regime into:
- `H1`: symmetric digraphs (`∀ u v, D.Adj u v ↔ D.Adj v u`, undirected graph reconstruction);
- `H2`: non-symmetric digraphs (`∃ u v, D.Adj u v ∧ ¬ D.Adj v u`).
-/

namespace OMA.R_wpc_new_digraph_reconstruction_conjecture_R2_H1_R1

open Classical
open OMA.S_wpc_new_digraph_reconstruction_conjecture

private lemma four_le_card_of_digon_and_nonneighbor {V : Type} [Fintype V]
    (D : Digraph V) (hirr : ∀ v, ¬ D.Adj v v) (h3 : 3 ≤ Fintype.card V)
    (hboth : ∀ v, (∃ a, D.Adj a v ∧ D.Adj v a) ∧ (∃ b, b ≠ v ∧ ¬ D.Adj b v ∧ ¬ D.Adj v b)) :
    4 ≤ Fintype.card V := by
  by_contra hlt
  have hcard3 : Fintype.card V = 3 := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨⟨a, hav, hva⟩, ⟨b, hbv, hnbv, hnvb⟩⟩ := hboth v
  have hav_ne : a ≠ v := fun h => hirr v (h ▸ hav)
  have hab_ne : a ≠ b := fun h => hnvb (h ▸ hva)
  have h3sub : ({v, a, b} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hv_not : v ∉ ({a, b} : Finset V) := by
      simp [hav_ne.symm, hbv.symm]
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_pair hab_ne, hcard3]
  have hmem3 : ∀ x : V, x = v ∨ x = a ∨ x = b := by
    intro x
    have hx : x ∈ ({v, a, b} : Finset V) := by rw [h3sub]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  obtain ⟨⟨c, hcb, hbc⟩, _⟩ := hboth b
  have hca : c = a := by
    rcases hmem3 c with hcv | hca' | hcb'
    · exact absurd (hcv ▸ hbc) hnbv
    · exact hca'
    · exact absurd (hcb' ▸ hcb) (hirr b)
  have hab_adj : D.Adj a b := hca ▸ hcb
  obtain ⟨_, ⟨d, hda, _, hnad⟩⟩ := hboth a
  rcases hmem3 d with hdv | hda' | hdb
  · exact hnad (hdv ▸ hav)
  · exact hda hda'
  · exact hnad (hdb ▸ hab_adj)

/-- Symmetric digraphs (`∀ u v, D.Adj u v ↔ D.Adj v u`) on `4 ≤ |V|` vertices. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) → 4 ≤ Fintype.card V →
    (∀ u v, D.Adj u v ↔ D.Adj v u) →
    (∀ v, (∃ a, D.Adj a v ∧ D.Adj v a) ∧ (∃ b, b ≠ v ∧ ¬ D.Adj b v ∧ ¬ D.Adj v b)) →
    ∀ f : V ≃ W,
      (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
      Nonempty (D.Adj ≃r E.Adj)

/-- Non-symmetric digraphs (`∃ u v, D.Adj u v ∧ ¬ D.Adj v u`) on `4 ≤ |V|` vertices. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) → 4 ≤ Fintype.card V →
    (∃ u v, D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ v, (∃ a, D.Adj a v ∧ D.Adj v a) ∧ (∃ b, b ≠ v ∧ ¬ D.Adj b v ∧ ¬ D.Adj v b)) →
    ∀ f : V ≃ W,
      (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
      Nonempty (D.Adj ≃r E.Adj)

theorem main : H1 → H2 → OMA.R_wpc_new_digraph_reconstruction_conjecture_R2.H1 := by
  intro h1 h2 V W _ _ D E hirrD hirrE h3 hboth f hcards
  have h4 : 4 ≤ Fintype.card V := four_le_card_of_digon_and_nonneighbor D hirrD h3 hboth
  by_cases hsym : ∀ u v, D.Adj u v ↔ D.Adj v u
  · exact h1 V W D E hirrD hirrE h4 hsym hboth f hcards
  · have hasym : ∃ u v, D.Adj u v ∧ ¬ D.Adj v u := by
      by_contra hnone
      push Not at hnone
      exact hsym (fun u v => ⟨hnone u v, hnone v u⟩)
    exact h2 V W D E hirrD hirrE h4 hasym hboth f hcards

end OMA.R_wpc_new_digraph_reconstruction_conjecture_R2_H1_R1
