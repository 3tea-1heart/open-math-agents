import OMAReductions.R_opg_switching_reconstruction_conjecture_R1

-- Reduction opg-switching-reconstruction-conjecture.R1.H2.R3 of step opg-switching-reconstruction-conjecture.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3

open OMA.S_opg_switching_reconstruction_conjecture
open Finset
open scoped Classical

/- Vertices are in one class C if their neighborhoods agree or are
complementary outside the pair. The positive side of a vertex has size d
including itself. S(v) is the orbit of v under permutations preserving
the switching class (allowing all switches across a cut).

For H1, count ordered pairs within a fixed class size and orbit with
weight +1 for agreement and -1 for opposition. Summing over the deck
multiplies this score by n-4. The card at a root of side size d changes
it by -4(2d-t-1). When this is nonzero a second possible root is forced
in that orbit. The side sizes then undergo the moves d ↦ t-d within a
class and d ↦ t+1-d between classes, with the latter potentially failing
at 2d=t+2. They reach every d strictly above t/2, in distinct classes.

The reduction uses the largest possible side, d=t, and relabels one
candidate by an isomorphism of its corresponding card. -/

/-- A collision forces every strict majority size in each switching symmetry orbit.
The two sides of a class consist of ordinary twins. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K H : SimpleGraph V)
    [DecidableRel K.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ x, Nonempty (switch K x ≃g switch H (σ x))) → ¬Nonempty (K ≃g H) →
    let P (x y : V) := ∀ z, z ≠ x → z ≠ y → (K.Adj x z ↔ K.Adj y z)
    let C (x : V) := @Finset.filter V (fun y => P x y ∨
      (x ≠ y ∧ ∀ z, z ≠ x → z ≠ y → (K.Adj x z ↔ ¬ K.Adj y z))) (fun _ => Classical.propDecidable _) univ
    let d (x : V) := (@Finset.filter V (P x) (fun _ => Classical.propDecidable _) univ).card
    let S (v : V) := @Finset.filter V (fun x =>
      ∃ e : V ≃ V, e v = x ∧ ∃ b : V → Prop, ∀ i j : V, i ≠ j →
        (K.Adj (e i) (e j) ↔ if (b i ↔ b j) then K.Adj i j else ¬ K.Adj i j)) (fun _ => Classical.propDecidable _) univ
    ∀ v : V, let t := (C v).card
      t * ((t+1)/2) ≤ ((S v).filter (fun y => (C y).card = t)).card ∧
        ∀ k ∈ Ioc (t/2) t, ∃ y ∈ S v, (C y).card = t ∧ d y = k

/-- The remaining case. Both graphs have every strict majority size in each orbit.
The two labelings agree after one switch each. One switch can be chosen at a
vertex whose entire class consists of ordinary twins, of maximum class size. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 16 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    (let full (K : SimpleGraph V) :=
      let P (x y : V) := ∀ z, z ≠ x → z ≠ y → (K.Adj x z ↔ K.Adj y z)
      let C (x : V) := @Finset.filter V (fun y => P x y ∨
        (x ≠ y ∧ ∀ z, z ≠ x → z ≠ y → (K.Adj x z ↔ ¬ K.Adj y z))) (fun _ => Classical.propDecidable _) univ
      let d (x : V) := (@Finset.filter V (P x) (fun _ => Classical.propDecidable _) univ).card
      let S (v : V) := @Finset.filter V (fun x =>
        ∃ e : V ≃ V, e v = x ∧ ∃ b : V → Prop, ∀ i j : V, i ≠ j →
          (K.Adj (e i) (e j) ↔ if (b i ↔ b j) then K.Adj i j else ¬ K.Adj i j)) (fun _ => Classical.propDecidable _) univ
      ∀ v : V, let t := (C v).card
        t * ((t+1)/2) ≤ ((S v).filter (fun y => (C y).card = t)).card ∧
          ∀ k ∈ Ioc (t/2) t, ∃ y ∈ S v, (C y).card = t ∧ d y = k
     full G ∧ full H) →
    (∃ σ : V ≃ V, ∀ x, Nonempty (switch G x ≃g switch H (σ x))) →
    (let P (x y : V) := ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)
     let C (x : V) := @Finset.filter V (fun y => P x y ∨
       (x ≠ y ∧ ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z))) (fun _ => Classical.propDecidable _) univ
     ∃ x y : V, x ≠ y ∧ switch G x = switch H y ∧
       (∀ z, (C z).card ≤ (C x).card) ∧ (@Finset.filter V (P x) (fun _ => Classical.propDecidable _) univ).card = (C x).card) →
    Nonempty (G ≃g H)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/opg-switching-reconstruction-conjecture.R2.H2.R1.lean#L22-L31 (via LTS Wiki)
theorem sw147 {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r x y : V) :
    (switch G r).Adj x y ↔ x ≠ y ∧ (if x = r ∨ y = r then ¬ G.Adj x y else G.Adj x y) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  by_cases h : x = r ∨ y = r
  · have hr : y = r ∨ x = r := h.symm
    simp [h, hr, G.adj_comm]
  · have hr : ¬ (y = r ∨ x = r) := fun hh => h hh.symm
    simp [h, hr, G.adj_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/opg-switching-reconstruction-conjecture.R2.H2.R1.lean#L97-L109 (via LTS Wiki)
theorem un147 {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {a b : V}
    (e : switch G a ≃g switch H b) (he : e a = b) : Nonempty (G ≃g H) := by
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro x y
  change H.Adj (e x) (e y) ↔ G.Adj x y
  by_cases hxy : x = y
  · subst y
    simp
  have h := e.map_rel_iff (a := x) (b := y)
  by_cases hmark : x = a ∨ y = a <;>
    simp [sw147, ← he, e.injective.eq_iff, e.injective.ne_iff, hxy, hmark] at h <;>
    tauto

theorem comap147 {W : Type} [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (f : W ≃ W) (w : W) :
    Nonempty (switch H w ≃g switch (H.comap f) (f.symm w)) := by
  refine ⟨⟨f.symm, ?_⟩⟩
  intro x y
  simp [sw147, f.symm.injective.eq_iff, f.symm.injective.ne_iff]

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1.H2 := by
  intro h1 h2 W _ _ G H _ _ hn h4 deck
  by_contra diff
  have hn' : 5 ≤ Fintype.card W := by omega
  let P (x y : W) := ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)
  let C (x : W) := @Finset.filter W (fun y => P x y ∨
    (x ≠ y ∧ ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z))) (fun _ => Classical.propDecidable _) univ
  have prof := h1 W G H hn' deck diff
  obtain ⟨σ,cards⟩ := deck
  have eW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, _, mv⟩ := exists_max_image univ (fun z => (C z).card) univ_nonempty
  have pv : 0 < (C v).card :=
    card_pos.mpr ⟨v,by unfold C; rw [@Finset.mem_filter]; exact ⟨mem_univ _,Or.inl (fun _ _ _ => Iff.rfl)⟩⟩
  have m : (C v).card ∈ Ioc ((C v).card/2) (C v).card := mem_Ioc.mpr ⟨by omega,le_rfl⟩
  obtain ⟨x,_,cx,dx⟩ := (prof v).2 (C v).card m
  have cx' : (C x).card = (C v).card := cx
  have dx' : (@Finset.filter W (P x) (fun _ => Classical.propDecidable _) univ).card = (C x).card := dx.trans cx'.symm
  obtain ⟨e⟩ := cards x
  let f := e.toEquiv
  let y := f.symm (σ x)
  have ey : e y = σ x := e.apply_symm_apply _
  have ny : x ≠ y := fun he => diff (un147 e ((congrArg e he).trans ey))
  let J := H.comap f
  let r : J ≃g H := SimpleGraph.Iso.comap f H
  have neq : ¬ Nonempty (G ≃g J) := fun h => diff ⟨h.some.trans r⟩
  let τ := σ.trans f.symm
  have more (w : W) : Nonempty (switch G w ≃g switch J (τ w)) :=
    ⟨(cards w).some.trans (comap147 H f (σ w)).some⟩
  have rev : ∃ ρ : W ≃ W, ∀ w, Nonempty (switch J w ≃g switch G (ρ w)) := by
    refine ⟨τ.symm,fun w => ?_⟩
    have d := more (τ.symm w)
    rw [τ.apply_symm_apply] at d
    exact ⟨d.some.symm⟩
  apply neq
  have rprof := h1 W J G hn' rev (fun d => neq ⟨d.some.symm⟩)
  apply h2 W G J hn h4 ⟨prof,rprof⟩ ⟨τ,more⟩
  · refine ⟨x,y,ny,?_,fun z => (mv z (mem_univ _)).trans cx'.symm.le,dx'⟩
    apply SimpleGraph.ext
    funext a b
    apply propext
    have E := e.map_rel_iff (a:=a) (b:=b)
    change (switch H (σ x)).Adj (f a) (f b) ↔ _ at E
    rw [← E, sw147, sw147]
    simp [J, y, Equiv.eq_symm_apply]

end OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
