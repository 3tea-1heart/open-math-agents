import OMAReductions.R_opg_partitioning_edge_connectivity_R3

-- Credit: @qixingyiguan
/-! Pass to a smallest cut-feasible support. Each of its edges lies on a tight
cut. Only cut coloring remains, separated by the existence of an internal tight cut. -/
open OMA.S_opg_partitioning_edge_connectivity
open scoped Classical
namespace OMA.R_opg_partitioning_edge_connectivity_R3_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    let C := fun S : Set V => Finset.univ.filter fun e =>
      ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
    ∀ D : Finset E,
      (∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → a + b + 2 ≤ (D ∩ C S).card) →
      (∀ e ∈ D, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
        e ∈ C S ∧ (D ∩ C S).card = a + b + 2) →
      (∀ S : Set V, (D ∩ C S).card = a + b + 2 → S.Subsingleton ∨ Sᶜ.Subsingleton) →
      ∃ A : Finset E, A ⊆ D ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
        a ≤ (A ∩ C S).card ∧ b ≤ ((D \ A) ∩ C S).card

def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    let C := fun S : Set V => Finset.univ.filter fun e =>
      ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
    ∀ D : Finset E,
      (∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → a + b + 2 ≤ (D ∩ C S).card) →
      (∀ e ∈ D, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
        e ∈ C S ∧ (D ∩ C S).card = a + b + 2) →
      (∃ S : Set V, S.Nontrivial ∧ Sᶜ.Nontrivial ∧ (D ∩ C S).card = a + b + 2) →
      ∃ A : Finset E, A ⊆ D ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
        a ≤ (A ∩ C S).card ∧ b ≤ ((D \ A) ∩ C S).card

lemma bounds {V E : Type} [Fintype E] (ends : E → Sym2 V) (k : ℕ) (D : Finset E)
    (C : Set V → Finset E)
    (hc : ∀ S e, e ∈ C S ↔ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)) :
    EdgeConn k ends (D : Set E) ↔
    ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (D ∩ C S).card := by
  constructor
  · rintro h S ⟨x,hx⟩ ⟨y,hy⟩
    by_contra! hsmall
    apply hy
    have reach := h (D ∩ C S) hsmall x y
    clear hy
    induction reach with
    | refl => exact hx
    | @tail u v _ step ih =>
      obtain ⟨e,he,hout,heq⟩ := step
      by_contra hv
      exact hout (Finset.mem_inter.mpr ⟨he, (hc S e).mpr ⟨u,ih,v,hv,heq⟩⟩)
  · intro h F hf x y
    let S := {z | Relation.ReflTransGen
      (fun u v => ∃ e ∈ (D : Set E), e ∉ F ∧ ends e = s(u, v)) x z}
    by_contra hy
    have small := lt_of_lt_of_le hf (h S ⟨x, .refl⟩ ⟨y,hy⟩)
    obtain ⟨e, he, hF⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    obtain ⟨hD,hC⟩ := Finset.mem_inter.mp he
    obtain ⟨u,hu,v,hv,heq⟩ := (hc S e).mp hC
    exact hv (Relation.ReflTransGen.tail hu ⟨e,hD,hF,heq⟩)

lemma core {V E : Type} [Fintype E] (C : Set V → Finset E) (k : ℕ)
    (huniv : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      k ≤ ((Finset.univ : Finset E) ∩ C S).card) :
    ∃ D : Finset E,
      (∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (D ∩ C S).card) ∧
      (∀ e ∈ D, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
        e ∈ C S ∧ (D ∩ C S).card = k) := by
  let good := fun D : Finset E => ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (D ∩ C S).card
  let pool := Finset.univ.filter good
  obtain ⟨D,hD,hmin⟩ := Finset.exists_min_image pool Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,huniv⟩⟩
  have hd : good D := (Finset.mem_filter.mp hD).2
  refine ⟨D,hd,?_⟩
  intro e he
  have bad : ¬ good (D.erase e) := by
    intro h
    exact (Nat.not_le.mpr (Finset.card_erase_lt_of_mem he))
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  unfold good at bad
  push Not at bad
  obtain ⟨S,hs,ht,hlt⟩ := bad
  have low := hd S hs ht
  rw [Finset.erase_inter] at hlt
  have hm : e ∈ D ∩ C S := by
    by_contra h
    rw [Finset.erase_eq_of_notMem h] at hlt
    exact (not_lt_of_ge low) hlt
  rw [Finset.card_erase_of_mem hm] at hlt
  exact ⟨S,hs,ht,(Finset.mem_inter.mp hm).2, by omega⟩

theorem main : H1 → H2 → OMA.R_opg_partitioning_edge_connectivity_R3.H2 := by
  intro h1 h2 a b ha hab V E _ _ ends hv hn hconn
  let C := fun S : Set V => Finset.univ.filter fun e =>
    ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
  have hc (S : Set V) (e : E) : e ∈ C S ↔ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v) := by
    simp [C]
  have hu : EdgeConn (a + b + 2) ends (↑(Finset.univ : Finset E) : Set E) := by
    simpa using hconn
  obtain ⟨D, hD, tight⟩ := core C _ ((bounds ends _ _ C hc).mp hu)
  have col : ∃ A : Finset E, A ⊆ D ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      a ≤ (A ∩ C S).card ∧ b ≤ ((D \ A) ∩ C S).card := by
    by_cases h : ∃ S : Set V, S.Nontrivial ∧ Sᶜ.Nontrivial ∧ (D ∩ C S).card = a + b + 2
    · exact h2 a b ha hab V E ends hv hn D hD tight h
    apply h1 a b ha hab V E ends hv hn D hD tight
    intro S eq
    by_contra! bad
    exact h ⟨S, bad.1, bad.2, eq⟩
  obtain ⟨A,_,hA⟩ := col
  refine ⟨↑A, (bounds ends a A C hc).mpr (fun S hs ht => (hA S hs ht).1), ?_⟩
  have right := (bounds ends b (D \ A) C hc).mpr (fun S hs ht => (hA S hs ht).2)
  intro F hf x y
  have path := right F hf x y
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,hf',heq⟩ := step
    exact ih.tail ⟨e,(Finset.mem_sdiff.mp he).2,hf',heq⟩

end OMA.R_opg_partitioning_edge_connectivity_R3_H2_R1
