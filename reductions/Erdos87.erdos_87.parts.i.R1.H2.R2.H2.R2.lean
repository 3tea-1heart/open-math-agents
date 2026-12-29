import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R2

/-!
# Critical graphs in Erdős 87(i)

Two classical obstructions to a small Ramsey number are the disjoint-clique
colouring and the first moment for a random colouring. We formalize both,
counting placements by a falling factorial and removing the multiplicity
from graph automorphisms. Compare the discussion
of critical graphs and these bounds at https://erdosproblemaday.com/report/87.
The remaining goals ask only for avoiding graphs at a single finite order.
-/

-- Reduction Erdos87.erdos_87.parts.i.R1.H2.R2.H2.R2 of step Erdos87.erdos_87.parts.i.R1.H2.R2.H2
-- Credit: @GTXFerrari

namespace OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2_H2_R2

open Filter SimpleGraph Finset OMA.R_Erdos87_erdos_87_parts_i_R1
open scoped Classical

/-- Connected complement. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ D : ℕ, 2 ≤ D → ∀ᶠ k : ℕ in atTop,
    let N := ⌊(1 - ε) ^ k * (diagonalRamsey k : ℝ)⌋₊
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) → G.Connected → Gᶜ.Connected →
      (∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable (k - 1)) →
      ¬ completeGraph (Fin (k - k/D)) ⊑ G →
      k + k/D < Fintype.card V →
      (k - 1) * (Fintype.card V - 1) < N →
      (∀ (W : Type) [Fintype W] (H : SimpleGraph W), H ⊑ G →
        2 ^ (Nat.card H.edgeSet) * Nat.card (H ≃g H) ≤ 2 * N.descFactorial (Fintype.card W)) →
      ∃ C : SimpleGraph (Fin N), ¬ G ⊑ C ∧ ¬ G ⊑ Cᶜ

/-- Disconnected complement, so the critical graph is a nontrivial join. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ D : ℕ, 2 ≤ D → ∀ᶠ k : ℕ in atTop,
    let N := ⌊(1 - ε) ^ k * (diagonalRamsey k : ℝ)⌋₊
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) → G.Connected → ¬ Gᶜ.Connected →
      (∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable (k - 1)) →
      ¬ completeGraph (Fin (k - k/D)) ⊑ G →
      k + k/D < Fintype.card V →
      (k - 1) * (Fintype.card V - 1) < N →
      (∀ (W : Type) [Fintype W] (H : SimpleGraph W), H ⊑ G →
        2 ^ (Nat.card H.edgeSet) * Nat.card (H ≃g H) ≤ 2 * N.descFactorial (Fintype.card W)) →
      ∃ C : SimpleGraph (Fin N), ¬ G ⊑ C ∧ ¬ G ⊑ Cᶜ

lemma not_fewer {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hc : G.chromaticNumber = (k : ℕ∞)) : ¬ G.Colorable (k-1) := by
  intro h
  have le := h.chromaticNumber_le
  rw [hc, Nat.cast_le] at le
  omega

/-- Choose a smallest subgraph which cannot use k−1 colours. -/
lemma critical_core {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hc : G.chromaticNumber = (k : ℕ∞)) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H ⊑ G ∧
      H.chromaticNumber = (k : ℕ∞) ∧
      ∀ S : Set W, S ≠ Set.univ → (H.induce S).Colorable (k-1) := by
  classical
  let P (n : ℕ) := ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    Fintype.card W = n ∧ H ⊑ G ∧ ¬ H.Colorable (k-1)
  have hex : ∃ n, P n :=
    ⟨_,V,inferInstance,G,rfl,IsContained.refl G,not_fewer hk hc⟩
  obtain ⟨W,f,H,card,cont,no⟩ := Nat.find_spec hex
  refine ⟨W,f,H,cont,?_,?_⟩
  · obtain ⟨e⟩ := cont
    have upper := Colorable.of_hom e.toHom (chromaticNumber_le_iff_colorable.mp hc.le)
    apply le_antisymm upper.chromaticNumber_le
    by_contra! h
    apply no
    rw [← chromaticNumber_le_iff_colorable, ← ENat.lt_natCast_add_one_iff]
    simpa only [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      using h
  · intro S hs
    obtain ⟨w,hw⟩ := show ∃ w, w ∉ S by simpa [Set.eq_univ_iff_forall] using hs
    by_contra hn
    have smaller : Fintype.card S < Nat.find hex :=
      (Fintype.card_subtype_lt (p := fun w => w ∈ S) hw).trans_eq card
    exact Nat.find_min hex smaller
      ⟨S,inferInstance,H.induce S,rfl,(Embedding.induce S).isContained.trans cont,hn⟩

/-- Two disconnected sides could reuse the very same palette. -/
lemma core_connected {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hc : G.chromaticNumber = (k : ℕ∞))
    (critical : ∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable (k-1)) :
    G.Connected := by
  classical
  rw [connected_iff]
  constructor
  · intro x y
    by_contra bad
    let S := {z | G.Reachable x z}
    have h₁ : S ≠ Set.univ := fun e => bad (Set.eq_univ_iff_forall.mp e y)
    have h₂ : Sᶜ ≠ Set.univ :=
      fun e => (Set.eq_univ_iff_forall.mp e x) (Reachable.refl _)
    obtain ⟨a⟩ := critical S h₁
    obtain ⟨b⟩ := critical Sᶜ h₂
    apply not_fewer hk hc
    refine ⟨Coloring.mk (fun v => if h : v ∈ S then a ⟨v,h⟩ else b ⟨v,h⟩) ?_⟩
    intro v w h
    by_cases hv : v ∈ S
    · have hw : w ∈ S := (show G.Reachable x v from hv).trans h.reachable
      rw [dif_pos hv, dif_pos hw]
      exact a.valid (show (G.induce S).Adj ⟨v,hv⟩ ⟨w,hw⟩ from h)
    · have hw : w ∉ S := fun hw => hv ((show G.Reachable x w from hw).trans h.symm.reachable)
      rw [dif_neg hv, dif_neg hw]
      exact b.valid (show (G.induce Sᶜ).Adj ⟨v,hv⟩ ⟨w,hw⟩ from h)
  · by_contra empty
    have : IsEmpty V := not_nonempty_iff.mp empty
    exact not_fewer hk hc ⟨Coloring.mk (fun v => isEmptyElim v) (by intro v; exact isEmptyElim v)⟩

lemma constant_on_connected {V A : Type} (G : SimpleGraph V) (con : G.Connected)
    (f : V → A) (step : ∀ u v, G.Adj u v → f u = f v) (x y : V) : f x = f y := by
  obtain ⟨walk⟩ := con.preconnected x y
  induction walk with
  | nil => rfl
  | cons h _ ih => exact (step _ _ h).trans ih

/-- The host consists of k−1 disjoint cliques of size at most |V|−1.
A connected copy stays in one clique. A complementary copy is colourable. -/
lemma packing {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hc : G.chromaticNumber = (k : ℕ∞)) (con : G.Connected) :
    (k-1) * (Fintype.card V - 1) < diagonalGraphRamsey G := by
  classical
  let R := diagonalGraphRamsey G
  by_contra! le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin R) ≤ Fintype.card (Fin (k-1) × Fin (Fintype.card V - 1))
      by simpa [Fintype.card_prod, R] using le)
  let C : SimpleGraph (Fin R) :=
    { Adj := fun i j => i ≠ j ∧ (e i).1 = (e j).1
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  rcases Nat.sInf_mem (ramsey_nonempty G) C with ha | hb
  · obtain ⟨c⟩ := ha
    have same := constant_on_connected G con (fun x => (e (c.toEmbedding x)).1)
      (fun _ _ h => (c.toHom.map_rel' h).2)
    have hi : Function.Injective (fun x => (e (c.toEmbedding x)).2) :=
      fun x y h => c.injective (e.injective (Prod.ext (same x y) h))
    have bound := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at bound
    have hp := Fintype.card_pos_iff.mpr con.nonempty
    omega
  · obtain ⟨c⟩ := hb
    apply not_fewer hk hc
    refine ⟨Coloring.mk (fun x => (e (c.toEmbedding x)).1) ?_⟩
    intro x y h eq
    obtain ⟨ne,notAdj⟩ := (C.compl_adj _ _).mp (c.toHom.map_rel' h)
    exact notAdj ⟨ne,eq⟩

lemma forced {V : Type} [Fintype V] (G : SimpleGraph V) {N : ℕ}
    (le : diagonalGraphRamsey G ≤ N) (C : SimpleGraph (Fin N)) : G ⊑ C ∨ G ⊑ Cᶜ := by
  let f := Fin.castLEEmb le
  let B := C.comap f
  rcases Nat.sInf_mem (ramsey_nonempty G) B with h | h
  · exact Or.inl (h.trans (Embedding.comap f C).isContained)
  · right
    apply h.trans
    refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
    intro x y a
    obtain ⟨ne,never⟩ := (B.compl_adj _ _).mp a
    exact (C.compl_adj _ _).mpr ⟨f.injective.ne ne,never⟩

/-- A union bound for two-colourings in which some e-set must be monochromatic. -/
lemma cover_bound {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Finset Ω)
    {e : ℕ} (size : ∀ f, (E f).card = e)
    (hit : ∀ S : Finset Ω, ∃ f, E f ⊆ S ∨ Disjoint (E f) S) :
    2^e ≤ 2 * Fintype.card ι := by
  classical
  let F (f : ι) := (univ \ E f).powerset
  let B (f : ι) := F f ∪ (F f).image (fun S => E f ∪ S)
  have cover : (univ : Finset Ω).powerset ⊆ univ.biUnion B := by
    intro S _
    obtain ⟨f,h⟩ := hit S
    refine mem_biUnion.mpr ⟨f,mem_univ _,mem_union.mpr ?_⟩
    rcases h with sub | dis
    · right
      refine mem_image.mpr ⟨S \ E f,mem_powerset.mpr ?_,union_sdiff_of_subset sub⟩
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    · left
      exact mem_powerset.mpr fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _,fun he => disjoint_left.mp dis he hx⟩
  have each (f : ι) : (B f).card * 2^e ≤ 2 * 2^(Fintype.card Ω) := by
    have b : (B f).card ≤ 2 * (F f).card := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    calc
      _ ≤ 2 * (F f).card * 2^e := Nat.mul_le_mul_right _ b
      _ = _ := by
        unfold F
        rw [card_powerset, mul_assoc, ← pow_add, ← size f,
          card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have h : 2^(Fintype.card Ω) ≤ ∑ f, (B f).card := by
    simpa only [card_powerset,card_univ] using (card_le_card cover).trans card_biUnion_le
  have hh := Nat.mul_le_mul_right (2^e) h
  rw [Finset.sum_mul] at hh
  have total := hh.trans (Finset.sum_le_sum fun f _ => each f)
  rw [sum_const,card_univ,smul_eq_mul] at total
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^Fintype.card Ω)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using total

/-- Repeated images do not enlarge the cover. Each image has at least one
full orbit of placements when the relabelling action is free. -/
lemma orbit_bound {Ω ι Γ : Type} [Fintype Ω] [Fintype ι] (E : ι → Finset Ω)
    {e : ℕ} (size : ∀ f, (E f).card = e)
    (act : ι → Γ → ι) (free : ∀ f, Function.Injective (act f))
    (fixed : ∀ f g, E (act f g) = E f)
    (hit : ∀ S : Finset Ω, ∃ f, E f ⊆ S ∨ Disjoint (E f) S) :
    2^e * Nat.card Γ ≤ 2 * Fintype.card ι := by
  classical
  let I := univ.image E
  have reps : ∀ t : I, ∃ f, E f = t.val := by
    intro t
    obtain ⟨f,_,hf⟩ := mem_image.mp t.property
    exact ⟨f,hf⟩
  choose r hr using reps
  have distinct : 2^e ≤ 2 * Fintype.card I := by
    apply cover_bound (fun t : I => t.val)
    · intro t
      rw [← hr t, size]
    · intro S
      obtain ⟨f,hf⟩ := hit S
      exact ⟨⟨E f,mem_image.mpr ⟨f,mem_univ _,rfl⟩⟩,hf⟩
  let lift (p : I × Γ) := act (r p.1) p.2
  have hi : Function.Injective lift := by
    rintro ⟨t,g⟩ ⟨u,h⟩ eq
    change act (r t) g = act (r u) h at eq
    have he : t = u := by
      apply Subtype.ext
      rw [← hr t, ← hr u, ← fixed (r t) g, eq, fixed]
    subst u
    rw [free (r t) eq]
  have bound := Nat.card_le_card_of_injective lift hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ι),
    Nat.card_eq_fintype_card (α := ↥I)] at bound
  calc
    _ ≤ 2 * Fintype.card I * Nat.card Γ := Nat.mul_le_mul_right _ distinct
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bound

/-- Count only injective maps from the pattern. Pairs on the diagonal are
irrelevant free bits and cancel out of the count. -/
lemma placements {V : Type} [Fintype V] (G : SimpleGraph V) {N : ℕ}
    (le : diagonalGraphRamsey G ≤ N) :
    2 ^ (Nat.card G.edgeSet) * Nat.card (G ≃g G) ≤ 2 * N.descFactorial (Fintype.card V) := by
  classical
  let E (f : V ↪ Fin N) := G.edgeFinset.image (Sym2.map f)
  have size (f) : (E f).card = Nat.card G.edgeSet := by
    unfold E
    rw [card_image_of_injective _ (Sym2.map.injective f.injective), edgeFinset_card,
      Nat.card_eq_fintype_card]
  rw [← Fintype.card_fin N, ← Fintype.card_embedding_eq]
  let act (f : V ↪ Fin N) (g : G ≃g G) := g.toEquiv.toEmbedding.trans f
  have free (f) : Function.Injective (act f) := by
    intro g h eq
    exact RelIso.ext fun v => f.injective (congrArg (fun a : V ↪ Fin N => a v) eq)
  have fixed (f g) : E (act f g) = E f := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [size,size])
    apply image_subset_iff.mpr
    intro z hz
    induction z using Sym2.inductionOn with
    | _ x y =>
      have a := (G.mem_edgeSet).mp (mem_edgeFinset.mp hz)
      have b := g.map_adj_iff.mpr a
      exact mem_image.mpr ⟨s(g x,g y),mem_edgeFinset.mpr (G.mem_edgeSet.mpr b),rfl⟩
  apply orbit_bound E size act free fixed
  intro S
  let C : SimpleGraph (Fin N) :=
    { Adj := fun i j => i ≠ j ∧ s(i,j) ∈ S
      symm := ⟨fun i j h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have mem {f : V ↪ Fin N} {t} (ht : t ∈ E f) :
      ∃ x y, G.Adj x y ∧ t = s(f x,f y) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    induction z using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,(G.mem_edgeSet).mp (mem_edgeFinset.mp hz),rfl⟩
  rcases forced G le C with ha | hb
  · obtain ⟨c⟩ := ha
    refine ⟨c.toEmbedding,Or.inl ?_⟩
    intro t ht
    obtain ⟨x,y,a,rfl⟩ := mem ht
    exact (c.toHom.map_rel' a).2
  · obtain ⟨c⟩ := hb
    refine ⟨c.toEmbedding,Or.inr (disjoint_left.mpr ?_)⟩
    intro t ht hs
    obtain ⟨x,y,a,rfl⟩ := mem ht
    obtain ⟨ne,hn⟩ := (C.compl_adj _ _).mp (c.toHom.map_rel' a)
    exact hn ⟨ne,hs⟩

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2.H2 := by
  intro a b ε he he' D hD
  filter_upwards [a ε he he' D hD,b ε he he' D hD,eventually_ge_atTop 2] with k left right hk
  intro V inst G chi noc _ _
  by_contra! bad
  let N := ⌊(1 - ε) ^ k * (diagonalRamsey k : ℝ)⌋₊
  obtain ⟨W,instW,H,cont,hc,crit⟩ := critical_core G hk chi
  have con := core_connected H hk hc crit
  have nc : ¬ completeGraph (Fin (k - k/D)) ⊑ H := fun x => noc (x.trans cont)
  have size : k + k/D < Fintype.card W := by
    by_contra! small
    apply nc
    apply OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2.singles H hc
    have := Nat.div_le_self k D
    omega
  have le : diagonalGraphRamsey H ≤ N :=
    (graphRamsey_mono cont).trans (Nat.le_floor bad)
  have kn := (packing H hk hc con).trans_le le
  have moment (U : Type) [Fintype U] (J : SimpleGraph U) (sub : J ⊑ H) :=
    placements J ((graphRamsey_mono sub).trans le)
  have avoid : ∃ C : SimpleGraph (Fin N), ¬ H ⊑ C ∧ ¬ H ⊑ Cᶜ := by
    by_cases h : Hᶜ.Connected
    · exact left W H hc con h crit nc size kn moment
    · exact right W H hc con h crit nc size kn moment
  obtain ⟨C,h,h'⟩ := avoid
  exact (forced H le C).elim h h'

end OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2_H2_R2
