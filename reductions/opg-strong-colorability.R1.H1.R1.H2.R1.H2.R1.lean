import OMAReductions.R_opg_strong_colorability_R1_H1_R1_H2_R1

namespace OMA.R_opg_strong_colorability_R1_H1_R1_H2_R1_H2_R1
open SimpleGraph Finset

/-- A tight block forces every available neighbor slot to point outside. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → ∀ (part : V → V) (S : Finset V),
    (∀ x ∈ S, (S.filter fun y => part y = part x).card ≤ 2 * G.maxDegree) →
    (∀ x ∈ S, 2 * G.maxDegree + 1 ≤ (S.filter fun y => part y = part x).card +
      (S.filter fun y => G.Adj x y ∧ part y ≠ part x).card) →
    (∀ x ∈ S, G.maxDegree + 1 ≤ (S.filter fun y => part y = part x).card) →
    (∃ x ∈ S, (S.filter fun y => part y = part x).card = G.maxDegree + 1 ∧
      (S.filter fun y => G.Adj x y ∧ part y ≠ part x).card = G.maxDegree) →
    ∃ c : V → Fin (2 * G.maxDegree),
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ part x = part y → c x ≠ c y

/-- All nonempty blocks have at least two vertices beyond the degree bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → ∀ (part : V → V) (S : Finset V),
    (∀ x ∈ S, (S.filter fun y => part y = part x).card ≤ 2 * G.maxDegree) →
    (∀ x ∈ S, 2 * G.maxDegree + 1 ≤ (S.filter fun y => part y = part x).card +
      (S.filter fun y => G.Adj x y ∧ part y ≠ part x).card) →
    (∀ x ∈ S, G.maxDegree + 2 ≤ (S.filter fun y => part y = part x).card) →
    ∃ c : V → Fin (2 * G.maxDegree),
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ part x = part y → c x ≠ c y

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1_H1_R1_H2_R1.H2 := by
  intro tight slack V _ _ G _ _ deg _ _ _ part bound
  let r := 2 * G.maxDegree
  let Good (S : Finset V) (c : V → Fin r) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ part x = part y → c x ≠ c y
  have color : ∀ S : Finset V, ∃ c, Good S c := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      let F (x : V) := S.filter fun y => part y = part x
      let E (x : V) := S.filter fun y => G.Adj x y ∧ part y ≠ part x
      have upper : ∀ x ∈ S, (F x).card ≤ 2 * G.maxDegree := by
        intro x _
        apply le_trans _ (bound (part x))
        exact card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
      have ext (x) : (E x).card ≤ G.maxDegree := by
        have sub : E x ⊆ G.neighborFinset x := fun y hy =>
          (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
        exact (card_le_card sub).trans (G.degree_le_maxDegree x)
      by_cases dense : ∀ x ∈ S, 2 * G.maxDegree + 1 ≤ (F x).card + (E x).card
      · have lower : ∀ x ∈ S, G.maxDegree + 1 ≤ (F x).card := by
          intro x hx
          have := dense x hx
          have := ext x
          omega
        by_cases all : ∀ x ∈ S, G.maxDegree + 2 ≤ (F x).card
        · exact slack V G deg part S upper dense all
        push Not at all
        obtain ⟨x,hx,small⟩ := all
        have a := lower x hx
        have b := dense x hx
        have d := ext x
        have f : (F x).card = G.maxDegree + 1 := by omega
        have e : (E x).card = G.maxDegree := by omega
        exact tight V G deg part S upper dense lower ⟨x,hx,f,e⟩
      push Not at dense
      obtain ⟨x,hx,low⟩ := dense
      obtain ⟨c,hc⟩ := ih (S.erase x) (erase_ssubset hx)
      let ban := (F x).erase x ∪ E x
      have room : (ban.image c).card < r := by
        have h := (show (ban.image c).card ≤ ban.card from card_image_le).trans
          (card_union_le ((F x).erase x) (E x))
        have e := card_erase_add_one (show x ∈ F x from mem_filter.mpr ⟨hx,rfl⟩)
        dsimp only [r]
        omega
      obtain ⟨a,free⟩ : ∃ a : Fin r, a ∉ ban.image c := by
        by_contra! full
        have le := card_le_card (show univ ⊆ ban.image c from fun y _ => full y)
        rw [card_univ,Fintype.card_fin] at le
        omega
      have ok (y) (hy : y ∈ S) (ne : y ≠ x) (rel : G.Adj x y ∨ part x = part y) :
          a ≠ c y := by
        intro eq
        apply free
        refine mem_image.mpr ⟨y,mem_union.mpr ?_,eq.symm⟩
        by_cases same : part y = part x
        · exact .inl (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hy,same⟩⟩)
        exact .inr (mem_filter.mpr ⟨hy,rel.resolve_right (Ne.symm same),same⟩)
      refine ⟨fun u => if u = x then a else c u,?_⟩
      intro u hu v hv ne rel
      dsimp only
      by_cases ux : u = x
      · subst u
        rw [if_pos rfl,if_neg ne.symm]
        exact ok v hv ne.symm rel
      by_cases vx : v = x
      · subst v
        rw [if_neg ux,if_pos rfl]
        exact (ok u hu ux (rel.imp (fun h => h.symm) Eq.symm)).symm
      rw [if_neg ux,if_neg vx]
      exact hc u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) ne rel
  obtain ⟨c,h⟩ := color univ
  exact ⟨c,fun x y adj => h x (mem_univ _) y (mem_univ _) adj.ne (.inl adj),
    fun x y same ne => h x (mem_univ _) y (mem_univ _) ne (.inr same)⟩

end OMA.R_opg_strong_colorability_R1_H1_R1_H2_R1_H2_R1
