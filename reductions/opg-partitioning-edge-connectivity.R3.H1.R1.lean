import OMAReductions.R_opg_partitioning_edge_connectivity_R3

-- Credit: @qixingyiguan
/-! A parallel class of size > b takes care of every cut containing it
simultaneously. Only cuts avoiding all such classes need to be colored. -/

open OMA.S_opg_partitioning_edge_connectivity
open scoped Classical
namespace OMA.R_opg_partitioning_edge_connectivity_R3_H1_R1

/-- For b = 1 it suffices to hit cuts consisting of singleton classes in both colors. -/
def H1 : Prop :=
  let b : ℕ := 1
  ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) → EdgeConn (b + 3) ends Set.univ →
    let C := fun S : Set V => Finset.univ.filter fun e =>
      ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
    let P := fun z : Sym2 V => Finset.univ.filter fun e => ends e = z
    ∃ A : Finset E, ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (∀ z, P z ⊆ C S → (P z).card ≤ b) →
      1 ≤ (A ∩ C S).card ∧ b ≤ (Aᶜ ∩ C S).card

/-- For b ≥ 2 ignore every cut containing a class with more than b edges. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) → EdgeConn (b + 3) ends Set.univ →
    let C := fun S : Set V => Finset.univ.filter fun e =>
      ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
    let P := fun z : Sym2 V => Finset.univ.filter fun e => ends e = z
    ∃ A : Finset E, ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (∀ z, P z ⊆ C S → (P z).card ≤ b) →
      1 ≤ (A ∩ C S).card ∧ b ≤ (Aᶜ ∩ C S).card

-- Cut criterion, also proved in our sibling reduction #398512. No dependency on it.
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

lemma color_large {V E : Type} [Fintype E] (b : ℕ) (ends : E → Sym2 V)
    (P : Sym2 V → Finset E) (hp : ∀ z e, e ∈ P z ↔ ends e = z)
    (C : Set V → Finset E) (closed : ∀ S e, e ∈ C S → P (ends e) ⊆ C S)
    (A : Finset E)
    (small : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (∀ z, P z ⊆ C S → (P z).card ≤ b) →
      1 ≤ (A ∩ C S).card ∧ b ≤ (Aᶜ ∩ C S).card) :
    ∃ R : Finset E, ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      1 ≤ (R ∩ C S).card ∧ b ≤ (Rᶜ ∩ C S).card := by
  have pos (z) (h : b < (P z).card) : (P z).Nonempty :=
    Finset.card_pos.mp (by omega)
  let pick := fun z h => Classical.choose (pos z h)
  have mem (z h) : pick z h ∈ P z := Classical.choose_spec (pos z h)
  let R := Finset.univ.filter fun e =>
    if h : b < (P (ends e)).card then pick (ends e) h = e else e ∈ A
  have big (z) (h : b < (P z).card) (e) (he : e ∈ P z) :
      e ∈ R ↔ pick z h = e := by
    have eq := (hp z e).mp he
    subst z
    simp [R, h]
  refine ⟨R, ?_⟩
  intro S hs ht
  by_cases all : ∀ z, P z ⊆ C S → (P z).card ≤ b
  · have agree (e) (he : e ∈ C S) : e ∈ R ↔ e ∈ A := by
      have le := all (ends e) (closed S e he)
      simp [R, not_lt_of_ge le]
    obtain ⟨l,r⟩ := small S hs ht all
    constructor
    · refine le_trans l (Finset.card_le_card ?_)
      intro e he
      obtain ⟨a,c⟩ := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨(agree e c).mpr a,c⟩
    · refine le_trans r (Finset.card_le_card ?_)
      intro e he
      obtain ⟨a,c⟩ := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr
        (fun h => Finset.mem_compl.mp a ((agree e c).mp h)),c⟩
  · push Not at all
    obtain ⟨z, sub, h⟩ := all
    constructor
    · exact Finset.card_pos.mpr ⟨pick z h, Finset.mem_inter.mpr
        ⟨(big z h _ (mem z h)).mpr rfl, sub (mem z h)⟩⟩
    · have inc : (P z).erase (pick z h) ⊆ Rᶜ ∩ C S := by
        intro e he
        obtain ⟨ne, em⟩ := Finset.mem_erase.mp he
        exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr
          (fun red => ne ((big z h e em).mp red).symm), sub em⟩
      have le := Finset.card_le_card inc
      rw [Finset.card_erase_of_mem (mem z h)] at le
      omega

theorem main : H1 → H2 → OMA.R_opg_partitioning_edge_connectivity_R3.H1 := by
  intro one many b hb V E _ _ ends hv hn hg
  let C := fun S : Set V => Finset.univ.filter fun e =>
    ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
  let P := fun z : Sym2 V => Finset.univ.filter fun e => ends e = z
  have hc (S : Set V) (e : E) : e ∈ C S ↔ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v) := by
    simp [C]
  have hp (z e) : e ∈ P z ↔ ends e = z := by simp [P]
  have closed (S e) (h : e ∈ C S) : P (ends e) ⊆ C S := by
    intro f hf
    obtain ⟨u,hu,v,hw,eq⟩ := (hc S e).mp h
    exact (hc S f).mpr ⟨u,hu,v,hw,((hp _ _).mp hf).trans eq⟩
  obtain ⟨A, ha⟩ : ∃ A : Finset E, ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (∀ z, P z ⊆ C S → (P z).card ≤ b) →
      1 ≤ (A ∩ C S).card ∧ b ≤ (Aᶜ ∩ C S).card := by
    by_cases h : b = 1
    · subst b
      exact one V E ends hv hn hg
    · exact many b (by omega) V E ends hv hn hg
  obtain ⟨R,hr⟩ := color_large b ends P hp C closed A ha
  refine ⟨↑R, (bounds ends 1 R C hc).mpr (fun S hs ht => (hr S hs ht).1), ?_⟩
  rw [← Finset.coe_compl]
  exact (bounds ends b Rᶜ C hc).mpr (fun S hs ht => (hr S hs ht).2)

end OMA.R_opg_partitioning_edge_connectivity_R3_H1_R1
