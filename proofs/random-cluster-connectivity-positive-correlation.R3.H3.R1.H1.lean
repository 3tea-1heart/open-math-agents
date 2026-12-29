import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3_H3_R1
import Mathlib

namespace OMA.P_random_cluster_connectivity_positive_correlation_R3_H3_R1_H1

open Finset SimpleGraph
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

private lemma adj_spanningGraph {α : Type*} {A : Finset (Sym2 α)} {x y : α} :
    (spanningGraph A).Adj x y ↔ s(x, y) ∈ A ∧ x ≠ y := by
  simp [spanningGraph, SimpleGraph.fromEdgeSet_adj]

private lemma reachable_mono {α : Type*} {A B : Finset (Sym2 α)} (h : A ⊆ B) {x y : α}
    (hr : (spanningGraph A).Reachable x y) : (spanningGraph B).Reachable x y := by
  have hle : spanningGraph A ≤ spanningGraph B := by
    intro u v huv
    rw [adj_spanningGraph] at huv ⊢
    exact ⟨h huv.1, huv.2⟩
  exact hr.mono hle

private lemma reachable_insert_iff {α : Type*} [DecidableEq (Sym2 α)] (A : Finset (Sym2 α))
    {u v : α} (huv : u ≠ v) (x y : α) :
    (spanningGraph (insert s(u, v) A)).Reachable x y ↔
      (spanningGraph A).Reachable x y ∨
        ((spanningGraph A).Reachable x u ∧ (spanningGraph A).Reachable v y) ∨
        ((spanningGraph A).Reachable x v ∧ (spanningGraph A).Reachable u y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | @cons p q r hpq _ ih =>
      rw [adj_spanningGraph, mem_insert] at hpq
      rcases hpq.1 with heq | hmem
      · have hpair : (p = u ∧ q = v) ∨ (p = v ∧ q = u) := Sym2.eq_iff.mp heq
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h2⟩)
      · have hadj : (spanningGraph A).Adj p q := adj_spanningGraph.mpr ⟨hmem, hpq.2⟩
        have hpq' : (spanningGraph A).Reachable p q := hadj.reachable
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hpq'.trans h)
        · exact Or.inr (Or.inl ⟨hpq'.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hpq'.trans h1, h2⟩)
  · have hsub : A ⊆ insert s(u, v) A := subset_insert _ _
    have huv' : (spanningGraph (insert s(u, v) A)).Reachable u v :=
      (adj_spanningGraph.mpr ⟨mem_insert_self _ _, huv⟩).reachable
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachable_mono hsub h
    · exact (reachable_mono hsub h1).trans (huv'.trans (reachable_mono hsub h2))
    · exact (reachable_mono hsub h1).trans (huv'.symm.trans (reachable_mono hsub h2))

private lemma componentCount_insert_of_reachable {α : Type*} [Finite α] [DecidableEq (Sym2 α)]
    (A : Finset (Sym2 α)) {u v : α} (huv : u ≠ v) (h : (spanningGraph A).Reachable u v) :
    componentCount (insert s(u, v) A) = componentCount A := by
  have hiff : ∀ x y : α,
      (spanningGraph (insert s(u, v) A)).Reachable x y ↔ (spanningGraph A).Reachable x y := by
    intro x y
    rw [reachable_insert_iff A huv]
    constructor
    · rintro (hxy | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hxy
      · exact h1.trans (h.trans h2)
      · exact h1.trans (h.symm.trans h2)
    · exact Or.inl
  let f : (spanningGraph A).ConnectedComponent →
      (spanningGraph (insert s(u, v) A)).ConnectedComponent :=
    Quot.lift (fun x => (spanningGraph (insert s(u, v) A)).connectedComponentMk x)
      (fun _ _ hr => ConnectedComponent.eq.mpr ((hiff _ _).mpr hr))
  let g : (spanningGraph (insert s(u, v) A)).ConnectedComponent →
      (spanningGraph A).ConnectedComponent :=
    Quot.lift (fun x => (spanningGraph A).connectedComponentMk x)
      (fun _ _ hr => ConnectedComponent.eq.mpr ((hiff _ _).mp hr))
  have e : (spanningGraph (insert s(u, v) A)).ConnectedComponent ≃
      (spanningGraph A).ConnectedComponent :=
    { toFun := g
      invFun := f
      left_inv := fun c => Quot.inductionOn c fun _ => rfl
      right_inv := fun c => Quot.inductionOn c fun _ => rfl }
  exact Nat.card_congr e

private lemma componentCount_insert_of_not_reachable {α : Type*} [Finite α] [DecidableEq (Sym2 α)]
    (A : Finset (Sym2 α)) {u v : α} (huv : u ≠ v) (h : ¬ (spanningGraph A).Reachable u v) :
    componentCount (insert s(u, v) A) + 1 = componentCount A := by
  let cu := (spanningGraph A).connectedComponentMk u
  let cv := (spanningGraph A).connectedComponentMk v
  have hne : cu ≠ cv := fun heq => h (ConnectedComponent.eq.mp heq)
  let φ : (spanningGraph A).ConnectedComponent →
      (spanningGraph (insert s(u, v) A)).ConnectedComponent :=
    Quot.lift (fun x => (spanningGraph (insert s(u, v) A)).connectedComponentMk x)
      (fun _ _ hr => ConnectedComponent.eq.mpr (reachable_mono (subset_insert _ _) hr))
  have hφ_eq : ∀ c₁ c₂, φ c₁ = φ c₂ ↔ c₁ = c₂ ∨ (c₁ = cu ∧ c₂ = cv) ∨ (c₁ = cv ∧ c₂ = cu) := by
    intro c₁ c₂
    refine Quot.inductionOn c₁ fun x => Quot.inductionOn c₂ fun y => ?_
    change (spanningGraph (insert s(u, v) A)).connectedComponentMk x =
        (spanningGraph (insert s(u, v) A)).connectedComponentMk y ↔
      (spanningGraph A).connectedComponentMk x = (spanningGraph A).connectedComponentMk y ∨
      ((spanningGraph A).connectedComponentMk x = cu ∧
        (spanningGraph A).connectedComponentMk y = cv) ∨
      ((spanningGraph A).connectedComponentMk x = cv ∧
        (spanningGraph A).connectedComponentMk y = cu)
    rw [ConnectedComponent.eq, reachable_insert_iff A huv]
    simp only [cu, cv, ConnectedComponent.eq]
    constructor
    · rintro (hxy | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl hxy
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · rintro (hxy | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl hxy
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
  have hsurj : Function.Surjective (fun c : {c : (spanningGraph A).ConnectedComponent // c ≠ cv} =>
      φ c.1) := by
    intro d
    refine Quot.inductionOn d fun x => ?_
    by_cases hx : (spanningGraph A).connectedComponentMk x = cv
    · refine ⟨⟨cu, hne⟩, ?_⟩
      change φ cu = φ ((spanningGraph A).connectedComponentMk x)
      rw [hx, hφ_eq]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact ⟨⟨(spanningGraph A).connectedComponentMk x, hx⟩, rfl⟩
  have hinj : Function.Injective (fun c : {c : (spanningGraph A).ConnectedComponent // c ≠ cv} =>
      φ c.1) := by
    rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ heq
    apply Subtype.ext
    rcases (hφ_eq c₁ c₂).mp heq with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact False.elim (h₂ rfl)
    · exact False.elim (h₁ rfl)
  have e : {c : (spanningGraph A).ConnectedComponent // c ≠ cv} ≃
      (spanningGraph (insert s(u, v) A)).ConnectedComponent :=
    Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hcard := Nat.card_congr e
  have : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
  have hsub : Nat.card {c : (spanningGraph A).ConnectedComponent // c ≠ cv} + 1 =
      Nat.card (spanningGraph A).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card {c : (spanningGraph A).ConnectedComponent // c ≠ cv} =
        (Finset.univ.erase cv).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext c
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ cv), Finset.card_univ]
    have hpos : 0 < Fintype.card (spanningGraph A).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨cv⟩
    omega
  unfold componentCount
  omega

private noncomputable def mapInl {V : Type*} (U : Finset (Sym2 V)) : Finset (Sym2 (V ⊕ V)) :=
  U.image (Sym2.map Sum.inl)

private noncomputable def mapInr {V : Type*} (V' : Finset (Sym2 V)) : Finset (Sym2 (V ⊕ V)) :=
  V'.image (Sym2.map Sum.inr)

private noncomputable def baseEdges {V : Type*} (U V' : Finset (Sym2 V)) : Finset (Sym2 (V ⊕ V)) :=
  mapInl U ∪ mapInr V'

private lemma mem_mapInl_iff {V : Type*} {U : Finset (Sym2 V)} {e : Sym2 (V ⊕ V)} :
    e ∈ mapInl U ↔ ∃ e₀ ∈ U, Sym2.map Sum.inl e₀ = e := by
  simp [mapInl]

private lemma mem_mapInr_iff {V : Type*} {V' : Finset (Sym2 V)} {e : Sym2 (V ⊕ V)} :
    e ∈ mapInr V' ↔ ∃ e₀ ∈ V', Sym2.map Sum.inr e₀ = e := by
  simp [mapInr]

private lemma adj_baseEdges_inl_inl {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    (spanningGraph (baseEdges U V')).Adj (.inl x) (.inl y) ↔ (spanningGraph U).Adj x y := by
  rw [adj_spanningGraph, adj_spanningGraph, baseEdges, mem_union, mem_mapInl_iff, mem_mapInr_iff]
  constructor
  · rintro ⟨⟨e₀, he₀, hmap⟩ | ⟨e₀, _, hmap⟩, hne⟩
    · refine ⟨?_, fun hxy => hne (congrArg Sum.inl hxy)⟩
      have hinj : Function.Injective (Sym2.map (Sum.inl : V → V ⊕ V)) :=
        Sym2.map.injective Sum.inl_injective
      have : e₀ = s(x, y) := hinj (by simpa [Sym2.map_mk] using hmap)
      rwa [← this]
    · rcases e₀ with ⟨u, v⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rintro ⟨hmem, hne⟩
    exact ⟨Or.inl ⟨s(x, y), hmem, rfl⟩, fun h => hne (Sum.inl.inj h)⟩

private lemma adj_baseEdges_inr_inr {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    (spanningGraph (baseEdges U V')).Adj (.inr x) (.inr y) ↔ (spanningGraph V').Adj x y := by
  rw [adj_spanningGraph, adj_spanningGraph, baseEdges, mem_union, mem_mapInl_iff, mem_mapInr_iff]
  constructor
  · rintro ⟨⟨e₀, _, hmap⟩ | ⟨e₀, he₀, hmap⟩, hne⟩
    · rcases e₀ with ⟨u, v⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · refine ⟨?_, fun hxy => hne (congrArg Sum.inr hxy)⟩
      have hinj : Function.Injective (Sym2.map (Sum.inr : V → V ⊕ V)) :=
        Sym2.map.injective Sum.inr_injective
      have : e₀ = s(x, y) := hinj (by simpa [Sym2.map_mk] using hmap)
      rwa [← this]
  · rintro ⟨hmem, hne⟩
    exact ⟨Or.inr ⟨s(x, y), hmem, rfl⟩, fun h => hne (Sum.inr.inj h)⟩

private lemma not_adj_baseEdges_inl_inr {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    ¬ (spanningGraph (baseEdges U V')).Adj (.inl x) (.inr y) := by
  rw [adj_spanningGraph, baseEdges, mem_union, mem_mapInl_iff, mem_mapInr_iff]
  rintro ⟨⟨e₀, _, hmap⟩ | ⟨e₀, _, hmap⟩, _⟩ <;> rcases e₀ with ⟨u, v⟩ <;>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hmap <;>
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases h2
  · cases h1
  · cases h1
  · cases h2

private lemma reachable_baseEdges_not_cross {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    ¬ (spanningGraph (baseEdges U V')).Reachable (.inl x) (.inr y) := by
  rintro ⟨w⟩
  have hstay : ∀ {p q : V ⊕ V}, (spanningGraph (baseEdges U V')).Walk p q → p.isLeft → q.isLeft := by
    intro p q walk
    induction walk with
    | nil => exact id
    | @cons p' q' r' hpq _ ih =>
      intro hp
      cases p' with
      | inr _ => simp at hp
      | inl a =>
        cases q' with
        | inl b => exact ih rfl
        | inr b => exact False.elim (not_adj_baseEdges_inl_inr U V' a b hpq)
  have := hstay w rfl
  simp at this

private lemma reachable_baseEdges_not_cross_symm {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    ¬ (spanningGraph (baseEdges U V')).Reachable (.inr x) (.inl y) :=
  fun h => reachable_baseEdges_not_cross U V' y x h.symm

private lemma reachable_baseEdges_inl_inl {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    (spanningGraph (baseEdges U V')).Reachable (.inl x) (.inl y) ↔
      (spanningGraph U).Reachable x y := by
  constructor
  · rintro ⟨w⟩
    have haux : ∀ {p q : V ⊕ V}, (spanningGraph (baseEdges U V')).Walk p q →
        ∀ a b : V, p = .inl a → q = .inl b → (spanningGraph U).Reachable a b := by
      intro p q walk
      induction walk with
      | nil =>
        intro a b ha hb
        subst ha
        cases hb
        exact SimpleGraph.Reachable.rfl
      | @cons p' q' r' hpq _ ih =>
        intro a b ha hb
        subst ha
        cases q' with
        | inr z => exact False.elim (not_adj_baseEdges_inl_inr U V' a z hpq)
        | inl z =>
          exact ((adj_baseEdges_inl_inl U V' a z).mp hpq).reachable.trans (ih z b rfl hb)
    exact haux w x y rfl rfl
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons p q r hpq _ ih =>
      exact ((adj_baseEdges_inl_inl U V' p q).mpr hpq).reachable.trans ih

private lemma reachable_baseEdges_inr_inr {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    (spanningGraph (baseEdges U V')).Reachable (.inr x) (.inr y) ↔
      (spanningGraph V').Reachable x y := by
  constructor
  · rintro ⟨w⟩
    have haux : ∀ {p q : V ⊕ V}, (spanningGraph (baseEdges U V')).Walk p q →
        ∀ a b : V, p = .inr a → q = .inr b → (spanningGraph V').Reachable a b := by
      intro p q walk
      induction walk with
      | nil =>
        intro a b ha hb
        subst ha
        cases hb
        exact SimpleGraph.Reachable.rfl
      | @cons p' q' r' hpq _ ih =>
        intro a b ha hb
        subst ha
        cases q' with
        | inl z => exact False.elim (not_adj_baseEdges_inl_inr U V' z a hpq.symm)
        | inr z =>
          exact ((adj_baseEdges_inr_inr U V' a z).mp hpq).reachable.trans (ih z b rfl hb)
    exact haux w x y rfl rfl
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons p q r hpq _ ih =>
      exact ((adj_baseEdges_inr_inr U V' p q).mpr hpq).reachable.trans ih

private lemma componentCount_baseEdges {V : Type*} [Finite V] (U V' : Finset (Sym2 V)) :
    componentCount (baseEdges U V') = componentCount U + componentCount V' := by
  let toSum : (spanningGraph (baseEdges U V')).ConnectedComponent →
      (spanningGraph U).ConnectedComponent ⊕ (spanningGraph V').ConnectedComponent :=
    Quot.lift
      (fun x => match x with
        | .inl u => Sum.inl ((spanningGraph U).connectedComponentMk u)
        | .inr v => Sum.inr ((spanningGraph V').connectedComponentMk v))
      (fun x y hr => by
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            simp only [Sum.inl.injEq, ConnectedComponent.eq]
            exact (reachable_baseEdges_inl_inl U V' a b).mp hr
          | inr b => exact False.elim (reachable_baseEdges_not_cross U V' a b hr)
        | inr a =>
          cases y with
          | inl b => exact False.elim (reachable_baseEdges_not_cross U V' b a hr.symm)
          | inr b =>
            simp only [Sum.inr.injEq, ConnectedComponent.eq]
            exact (reachable_baseEdges_inr_inr U V' a b).mp hr)
  let fromSum : (spanningGraph U).ConnectedComponent ⊕ (spanningGraph V').ConnectedComponent →
      (spanningGraph (baseEdges U V')).ConnectedComponent :=
    Sum.elim
      (Quot.lift (fun u => (spanningGraph (baseEdges U V')).connectedComponentMk (.inl u))
        (fun a b hr => ConnectedComponent.eq.mpr ((reachable_baseEdges_inl_inl U V' a b).mpr hr)))
      (Quot.lift (fun v => (spanningGraph (baseEdges U V')).connectedComponentMk (.inr v))
        (fun a b hr => ConnectedComponent.eq.mpr ((reachable_baseEdges_inr_inr U V' a b).mpr hr)))
  have e : (spanningGraph (baseEdges U V')).ConnectedComponent ≃
      (spanningGraph U).ConnectedComponent ⊕ (spanningGraph V').ConnectedComponent :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun c => Quot.inductionOn c fun x => by cases x <;> rfl
      right_inv := fun s => by
        cases s with
        | inl c => exact Quot.inductionOn c fun _ => rfl
        | inr c => exact Quot.inductionOn c fun _ => rfl }
  unfold componentCount
  rw [Nat.card_congr e, Nat.card_sum]

private lemma card_baseEdges {V : Type*} (U V' : Finset (Sym2 V)) :
    (baseEdges U V').card = U.card + V'.card := by
  have hdisj : Disjoint (mapInl U) (mapInr V') := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨e₁, _, rfl⟩ := mem_mapInl_iff.mp h1
    obtain ⟨e₂, _, hmap⟩ := mem_mapInr_iff.mp h2
    rcases e₁ with ⟨a, b⟩
    rcases e₂ with ⟨c, d⟩
    simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
    rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  rw [baseEdges, card_union_of_disjoint hdisj, mapInl, mapInr,
    card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    card_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]

private lemma cross_not_mem_baseEdges {V : Type*} (U V' : Finset (Sym2 V)) (x y : V) :
    s(Sum.inl x, Sum.inr y) ∉ baseEdges U V' := by
  intro h
  exact not_adj_baseEdges_inl_inr U V' x y (adj_spanningGraph.mpr ⟨h, by simp⟩)

private noncomputable def cfgEdges {V : Type*} (c d : V) (U V' : Finset (Sym2 V)) (bc bd : Bool) :
    Finset (Sym2 (V ⊕ V)) :=
  let e0 := baseEdges U V'
  let e1 := if bc then insert s(.inl c, .inr c) e0 else e0
  if bd then insert s(.inl d, .inr d) e1 else e1

private lemma weight_const {α : Type*} [Finite α] (q t : ℝ) (A : Finset (Sym2 α)) :
    weight q (fun _ => q * t) A = q ^ componentCount A * (q * t) ^ A.card := by
  simp [weight]

private lemma pow_cancel_one (q t : ℝ) {k k1 k2 c1 c2 : ℕ} (hk : k + 1 = k1 + k2) :
    q ^ k * (q * t) ^ (c1 + c2 + 1) = (q ^ k1 * (q * t) ^ c1) * (q ^ k2 * (q * t) ^ c2) * t := by
  have hp : q ^ k * q = q ^ k1 * q ^ k2 := by rw [← pow_succ, hk, pow_add]
  rw [pow_add, pow_add, pow_one]
  calc q ^ k * ((q * t) ^ c1 * (q * t) ^ c2 * (q * t))
      = (q ^ k * q) * (q * t) ^ c1 * (q * t) ^ c2 * t := by ring
    _ = (q ^ k1 * q ^ k2) * (q * t) ^ c1 * (q * t) ^ c2 * t := by rw [hp]
    _ = (q ^ k1 * (q * t) ^ c1) * (q ^ k2 * (q * t) ^ c2) * t := by ring

private lemma pow_cancel_one_sq (q t : ℝ) {k k1 k2 c1 c2 : ℕ} (hk : k + 1 = k1 + k2) :
    q ^ k * (q * t) ^ (c1 + c2 + 2) =
      (q ^ k1 * (q * t) ^ c1) * (q ^ k2 * (q * t) ^ c2) * (q * t ^ 2) := by
  have hp : q ^ k * q = q ^ k1 * q ^ k2 := by rw [← pow_succ, hk, pow_add]
  rw [pow_add, pow_add]
  calc q ^ k * ((q * t) ^ c1 * (q * t) ^ c2 * (q * t) ^ 2)
      = (q ^ k * q) * (q * t) ^ c1 * (q * t) ^ c2 * (q * t ^ 2) := by ring
    _ = (q ^ k1 * q ^ k2) * (q * t) ^ c1 * (q * t) ^ c2 * (q * t ^ 2) := by rw [hp]
    _ = (q ^ k1 * (q * t) ^ c1) * (q ^ k2 * (q * t) ^ c2) * (q * t ^ 2) := by ring

private lemma pow_cancel_two_sq (q t : ℝ) {k k1 k2 c1 c2 : ℕ} (hk : k + 2 = k1 + k2) :
    q ^ k * (q * t) ^ (c1 + c2 + 2) =
      (q ^ k1 * (q * t) ^ c1) * (q ^ k2 * (q * t) ^ c2) * t ^ 2 := by
  have hp : q ^ k * q ^ 2 = q ^ k1 * q ^ k2 := by rw [← pow_add, hk, pow_add]
  rw [pow_add, pow_add]
  calc q ^ k * ((q * t) ^ c1 * (q * t) ^ c2 * (q * t) ^ 2)
      = (q ^ k * q ^ 2) * (q * t) ^ c1 * (q * t) ^ c2 * t ^ 2 := by ring
    _ = (q ^ k1 * q ^ k2) * (q * t) ^ c1 * (q * t) ^ c2 * t ^ 2 := by rw [hp]
    _ = (q ^ k1 * (q * t) ^ c1) * (q ^ k2 * (q * t) ^ c2) * t ^ 2 := by ring

private lemma weight_cfgEdges {V : Type*} [Finite V] (q t : ℝ) {c d : V} (hcd : c ≠ d)
    (U V' : Finset (Sym2 V)) (bc bd : Bool) :
    weight q (fun _ => q * t) (cfgEdges c d U V' bc bd) =
      weight q (fun _ => q * t) U * weight q (fun _ => q * t) V' *
        match bc, bd with
        | false, false => 1
        | true, false => t
        | false, true => t
        | true, true =>
          if connectivityEvent c d U ∧ connectivityEvent c d V' then q * t ^ 2 else t ^ 2 := by
  have hnotc : s(Sum.inl c, Sum.inr c) ∉ baseEdges U V' := cross_not_mem_baseEdges U V' c c
  have hnotd : s(Sum.inl d, Sum.inr d) ∉ baseEdges U V' := cross_not_mem_baseEdges U V' d d
  have hne_cd : s(Sum.inl d, Sum.inr d) ≠ s(Sum.inl c, Sum.inr c) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcd (Sum.inl.inj h1).symm
    · cases h1
  cases bc <;> cases bd
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, weight_const,
      componentCount_baseEdges, card_baseEdges, pow_add]
    ring
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte]
    have hcomp : componentCount (insert s(.inl d, .inr d) (baseEdges U V')) + 1 =
        componentCount U + componentCount V' := by
      rw [← componentCount_baseEdges U V']
      exact componentCount_insert_of_not_reachable _ (by simp)
        (reachable_baseEdges_not_cross U V' d d)
    have hcard : (insert s(.inl d, .inr d) (baseEdges U V')).card = U.card + V'.card + 1 := by
      rw [card_insert_of_notMem hnotd, card_baseEdges]
    rw [weight_const, weight_const, weight_const, hcard]
    exact pow_cancel_one q t hcomp
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte]
    have hcomp : componentCount (insert s(.inl c, .inr c) (baseEdges U V')) + 1 =
        componentCount U + componentCount V' := by
      rw [← componentCount_baseEdges U V']
      exact componentCount_insert_of_not_reachable _ (by simp)
        (reachable_baseEdges_not_cross U V' c c)
    have hcard : (insert s(.inl c, .inr c) (baseEdges U V')).card = U.card + V'.card + 1 := by
      rw [card_insert_of_notMem hnotc, card_baseEdges]
    rw [weight_const, weight_const, weight_const, hcard]
    exact pow_cancel_one q t hcomp
  · simp only [cfgEdges, ↓reduceIte]
    set E₁ := insert s(Sum.inl c, Sum.inr c) (baseEdges U V')
    have hcomp1 : componentCount E₁ + 1 = componentCount U + componentCount V' := by
      rw [← componentCount_baseEdges U V']
      exact componentCount_insert_of_not_reachable _ (by simp)
        (reachable_baseEdges_not_cross U V' c c)
    have hnotd1 : s(Sum.inl d, Sum.inr d) ∉ E₁ := by
      simp [E₁, hne_cd, hnotd]
    have hcard : (insert s(Sum.inl d, Sum.inr d) E₁).card = U.card + V'.card + 2 := by
      rw [card_insert_of_notMem hnotd1, card_insert_of_notMem hnotc, card_baseEdges]
    have hreach_d : (spanningGraph E₁).Reachable (.inl d) (.inr d) ↔
        connectivityEvent c d U ∧ connectivityEvent c d V' := by
      rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
      simp only [connectivityEvent, reachable_baseEdges_not_cross, false_or,
        reachable_baseEdges_inl_inl, reachable_baseEdges_inr_inr, false_and, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
    rw [weight_const, weight_const, weight_const, hcard]
    by_cases hY : connectivityEvent c d U ∧ connectivityEvent c d V'
    · rw [if_pos hY]
      have hcomp2 : componentCount (insert s(Sum.inl d, Sum.inr d) E₁) = componentCount E₁ :=
        componentCount_insert_of_reachable E₁ (by simp) (hreach_d.mpr hY)
      exact pow_cancel_one_sq q t (by omega)
    · rw [if_neg hY]
      have hcomp2 : componentCount (insert s(Sum.inl d, Sum.inr d) E₁) + 1 = componentCount E₁ :=
        componentCount_insert_of_not_reachable E₁ (by simp) (mt hreach_d.mp hY)
      exact pow_cancel_two_sq q t (by omega)

private def JEvent {V : Type*} (a b c d : V) (U : Finset (Sym2 V)) : Prop :=
  ¬ connectivityEvent c d U ∧ connectivityEvent c d (insert s(a, b) U)

private lemma JEvent_iff {V : Type*} {a b c d : V} (hab : a ≠ b) (U : Finset (Sym2 V)) :
    JEvent a b c d U ↔
      ¬ connectivityEvent a b U ∧
        ((connectivityEvent a c U ∧ connectivityEvent b d U) ∨
         (connectivityEvent a d U ∧ connectivityEvent b c U)) := by
  unfold JEvent connectivityEvent
  rw [reachable_insert_iff U hab]
  constructor
  · rintro ⟨hncd, hcd | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact False.elim (hncd hcd)
    · refine ⟨fun hab' => hncd (h1.trans (hab'.trans h2)), Or.inl ⟨h1.symm, h2⟩⟩
    · refine ⟨fun hab' => hncd (h1.trans (hab'.symm.trans h2)), Or.inr ⟨h2, h1.symm⟩⟩
  · rintro ⟨hnab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨fun hcd => hnab (h1.trans (hcd.trans h2.symm)), Or.inr (Or.inl ⟨h1.symm, h2⟩)⟩
    · exact ⟨fun hcd => hnab (h1.trans (hcd.symm.trans h2.symm)), Or.inr (Or.inr ⟨h2.symm, h1⟩)⟩

private lemma reach_cfgEdges_inl_inl {V : Type*} {a b c d : V} (hab : a ≠ b)
    (U V' : Finset (Sym2 V)) (bc bd : Bool) :
    connectivityEvent (Sum.inl a) (Sum.inl b) (cfgEdges c d U V' bc bd) ↔
      match bc, bd with
      | true, true => connectivityEvent a b U ∨ (JEvent a b c d U ∧ connectivityEvent c d V')
      | _, _ => connectivityEvent a b U := by
  cases bc <;> cases bd
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, connectivityEvent,
      reachable_baseEdges_inl_inl]
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, connectivityEvent]
    rw [reachable_insert_iff (u := Sum.inl d) (v := Sum.inr d) (baseEdges U V') (by simp)]
    simp [reachable_baseEdges_inl_inl, reachable_baseEdges_not_cross,
      reachable_baseEdges_not_cross_symm]
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, connectivityEvent]
    rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
    simp [reachable_baseEdges_inl_inl, reachable_baseEdges_not_cross,
      reachable_baseEdges_not_cross_symm]
  · simp only [cfgEdges, ↓reduceIte, connectivityEvent]
    set E₁ := insert s(Sum.inl c, Sum.inr c) (baseEdges U V')
    have hE1_ll (x y : V) : (spanningGraph E₁).Reachable (.inl x) (.inl y) ↔
        (spanningGraph U).Reachable x y := by
      rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
      simp [reachable_baseEdges_inl_inl, reachable_baseEdges_not_cross,
        reachable_baseEdges_not_cross_symm]
    have hE1_lr (x y : V) : (spanningGraph E₁).Reachable (.inl x) (.inr y) ↔
        (spanningGraph U).Reachable x c ∧ (spanningGraph V').Reachable c y := by
      rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
      simp [reachable_baseEdges_inl_inl, reachable_baseEdges_inr_inr,
        reachable_baseEdges_not_cross]
    have hE1_rl (x y : V) : (spanningGraph E₁).Reachable (.inr x) (.inl y) ↔
        (spanningGraph V').Reachable c x ∧ (spanningGraph U).Reachable y c := by
      rw [SimpleGraph.reachable_comm, hE1_lr, SimpleGraph.reachable_comm (u := c) (v := x)]
      tauto
    rw [reachable_insert_iff (u := Sum.inl d) (v := Sum.inr d) E₁ (by simp),
      hE1_ll, hE1_ll, hE1_ll, hE1_lr, hE1_rl, JEvent_iff hab]
    simp only [connectivityEvent]
    by_cases hX : (spanningGraph U).Reachable a b
    · simp [hX]
    · simp only [hX, false_or, not_false_eq_true, true_and]
      have sym1 : (spanningGraph U).Reachable b c ↔ (spanningGraph U).Reachable c b :=
        SimpleGraph.reachable_comm
      have sym2 : (spanningGraph U).Reachable b d ↔ (spanningGraph U).Reachable d b :=
        SimpleGraph.reachable_comm
      tauto

private lemma reach_cfgEdges_inr_inr {V : Type*} {a b c d : V} (hab : a ≠ b)
    (U V' : Finset (Sym2 V)) (bc bd : Bool) :
    connectivityEvent (Sum.inr a) (Sum.inr b) (cfgEdges c d U V' bc bd) ↔
      match bc, bd with
      | true, true => connectivityEvent a b V' ∨ (JEvent a b c d V' ∧ connectivityEvent c d U)
      | _, _ => connectivityEvent a b V' := by
  cases bc <;> cases bd
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, connectivityEvent,
      reachable_baseEdges_inr_inr]
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, connectivityEvent]
    rw [reachable_insert_iff (u := Sum.inl d) (v := Sum.inr d) (baseEdges U V') (by simp)]
    simp [reachable_baseEdges_inr_inr, reachable_baseEdges_not_cross,
      reachable_baseEdges_not_cross_symm]
  · simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, connectivityEvent]
    rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
    simp [reachable_baseEdges_inr_inr, reachable_baseEdges_not_cross,
      reachable_baseEdges_not_cross_symm]
  · simp only [cfgEdges, ↓reduceIte, connectivityEvent]
    set E₁ := insert s(Sum.inl c, Sum.inr c) (baseEdges U V')
    have hE1_rr (x y : V) : (spanningGraph E₁).Reachable (.inr x) (.inr y) ↔
        (spanningGraph V').Reachable x y := by
      rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
      simp [reachable_baseEdges_inr_inr, reachable_baseEdges_not_cross,
        reachable_baseEdges_not_cross_symm]
    have hE1_lr (x y : V) : (spanningGraph E₁).Reachable (.inl x) (.inr y) ↔
        (spanningGraph U).Reachable x c ∧ (spanningGraph V').Reachable c y := by
      rw [reachable_insert_iff (u := Sum.inl c) (v := Sum.inr c) (baseEdges U V') (by simp)]
      simp [reachable_baseEdges_inl_inl, reachable_baseEdges_inr_inr,
        reachable_baseEdges_not_cross]
    have hE1_rl (x y : V) : (spanningGraph E₁).Reachable (.inr x) (.inl y) ↔
        (spanningGraph V').Reachable c x ∧ (spanningGraph U).Reachable y c := by
      rw [SimpleGraph.reachable_comm, hE1_lr, SimpleGraph.reachable_comm (u := c) (v := x)]
      tauto
    rw [reachable_insert_iff (u := Sum.inl d) (v := Sum.inr d) E₁ (by simp),
      hE1_rr, hE1_rr, hE1_rr, hE1_rl, hE1_lr, JEvent_iff hab]
    simp only [connectivityEvent]
    by_cases hX : (spanningGraph V').Reachable a b
    · simp [hX]
    · simp only [hX, false_or, not_false_eq_true, true_and]
      have sym1 : (spanningGraph V').Reachable a c ↔ (spanningGraph V').Reachable c a :=
        SimpleGraph.reachable_comm
      have sym2 : (spanningGraph V').Reachable a d ↔ (spanningGraph V').Reachable d a :=
        SimpleGraph.reachable_comm
      have sym3 : (spanningGraph U).Reachable c d ↔ (spanningGraph U).Reachable d c :=
        SimpleGraph.reachable_comm
      tauto

private lemma insert_inl_cfgEdges {V : Type*} {inst : DecidableEq (Sym2 (V ⊕ V))} (a b c d : V)
    (U V' : Finset (Sym2 V)) (bc bd : Bool) :
    @insert _ _ (@Finset.instInsert _ inst) s(Sum.inl a, Sum.inl b) (cfgEdges c d U V' bc bd) =
      cfgEdges c d (insert s(a, b) U) V' bc bd := by
  ext e
  have hbase : e ∈ baseEdges (insert s(a, b) U) V' ↔
      e = s(Sum.inl a, Sum.inl b) ∨ e ∈ baseEdges U V' := by
    simp [baseEdges, mapInl, Finset.image_insert, Finset.insert_union, Sym2.map_mk]
  rw [@Finset.mem_insert _ inst]
  cases bc <;> cases bd <;>
    simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, mem_insert, hbase] <;> tauto

private lemma JEvent_cfgEdges {V : Type*} {a b c d : V} (hab : a ≠ b)
    (U V' : Finset (Sym2 V)) (bc bd : Bool) :
    JEvent (Sum.inl a) (Sum.inl b) (Sum.inr a) (Sum.inr b) (cfgEdges c d U V' bc bd) ↔
      bc = true ∧ bd = true ∧ JEvent a b c d U ∧ JEvent a b c d V' := by
  unfold JEvent
  rw [insert_inl_cfgEdges, reach_cfgEdges_inr_inr hab, reach_cfgEdges_inr_inr hab]
  cases bc <;> cases bd <;> simp only [Bool.false_eq_true, false_and, true_and]
  · tauto
  · tauto
  · tauto
  · have hdisj : JEvent a b c d V' → ¬ connectivityEvent a b V' := fun h =>
      ((JEvent_iff hab V').mp h).1
    unfold JEvent at hdisj ⊢
    tauto

private def mirrorGraph {V : Type*} (G : SimpleGraph V) (c d : V) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => G.Adj u v
    | .inl u, .inr v => u = v ∧ (u = c ∨ u = d)
    | .inr u, .inl v => u = v ∧ (u = c ∨ u = d)
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact (G.adj_comm u v).mp h
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact (G.adj_comm u v).mp h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.ne_of_adj h rfl
    · exact G.ne_of_adj h rfl⟩

private lemma mirrorGraph_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (c d : V) :
    (mirrorGraph G c d).edgeFinset =
      insert s(.inl d, .inr d) (insert s(.inl c, .inr c) (baseEdges G.edgeFinset G.edgeFinset)) := by
  ext e
  rcases e with ⟨x, y⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
    baseEdges, mem_union, mem_mapInl_iff, mem_mapInr_iff]
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      constructor
      · intro h
        exact Or.inr (Or.inr (Or.inl ⟨s(u, v), h, rfl⟩))
      · rintro (h | h | ⟨e₀, he₀, hmap⟩ | ⟨e₀, _, hmap⟩)
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
        · have : e₀ = s(u, v) := Sym2.map.injective Sum.inl_injective
            (by simpa [Sym2.map_mk] using hmap)
          rwa [this] at he₀
        · rcases e₀ with ⟨p, q⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    | inr v =>
      constructor
      · rintro ⟨rfl, rfl | rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (h | h | ⟨e₀, _, hmap⟩ | ⟨e₀, _, hmap⟩)
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact ⟨(Sum.inl.inj h1).trans (Sum.inr.inj h2).symm, Or.inr (Sum.inl.inj h1)⟩
          · cases h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact ⟨(Sum.inl.inj h1).trans (Sum.inr.inj h2).symm, Or.inl (Sum.inl.inj h1)⟩
          · cases h1
        · rcases e₀ with ⟨p, q⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
        · rcases e₀ with ⟨p, q⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
  | inr u =>
    cases y with
    | inl v =>
      constructor
      · rintro ⟨rfl, rfl | rfl⟩
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inl Sym2.eq_swap
      · rintro (h | h | ⟨e₀, _, hmap⟩ | ⟨e₀, _, hmap⟩)
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · cases h1
          · exact ⟨(Sum.inr.inj h1).trans (Sum.inl.inj h2).symm, Or.inr (Sum.inr.inj h1)⟩
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · cases h1
          · exact ⟨(Sum.inr.inj h1).trans (Sum.inl.inj h2).symm, Or.inl (Sum.inr.inj h1)⟩
        · rcases e₀ with ⟨p, q⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
        · rcases e₀ with ⟨p, q⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
    | inr v =>
      constructor
      · intro h
        exact Or.inr (Or.inr (Or.inr ⟨s(u, v), h, rfl⟩))
      · rintro (h | h | ⟨e₀, _, hmap⟩ | ⟨e₀, he₀, hmap⟩)
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
        · rcases e₀ with ⟨p, q⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · have : e₀ = s(u, v) := Sym2.map.injective Sum.inr_injective
            (by simpa [Sym2.map_mk] using hmap)
          rwa [this] at he₀

private lemma partitionSum_mirror {V : Type*} [Fintype V] (G : SimpleGraph V) (q t : ℝ)
    {c d : V} (hcd : c ≠ d) (event : Finset (Sym2 (V ⊕ V)) → Prop) :
    partitionSum (mirrorGraph G c d) q (fun _ => q * t) event =
      ∑ U ∈ G.edgeFinset.powerset, ∑ V' ∈ G.edgeFinset.powerset,
        ∑ bc : Bool, ∑ bd : Bool,
          if event (cfgEdges c d U V' bc bd) then
            weight q (fun _ => q * t) (cfgEdges c d U V' bc bd)
          else 0 := by
  unfold partitionSum
  rw [Finset.sum_filter]
  let P := G.edgeFinset.powerset
  let dom : Finset ((Finset (Sym2 V) × Finset (Sym2 V)) × (Bool × Bool)) :=
    (P ×ˢ P) ×ˢ (Finset.univ ×ˢ Finset.univ)
  have hsum_dom :
      ∑ x ∈ dom,
        (if event (cfgEdges c d x.1.1 x.1.2 x.2.1 x.2.2) then
          weight q (fun _ => q * t) (cfgEdges c d x.1.1 x.1.2 x.2.1 x.2.2) else 0) =
      ∑ U ∈ P, ∑ V' ∈ P, ∑ bc : Bool, ∑ bd : Bool,
        if event (cfgEdges c d U V' bc bd) then
          weight q (fun _ => q * t) (cfgEdges c d U V' bc bd)
        else 0 := by
    simp [dom, Finset.sum_product]
  rw [← hsum_dom]
  refine (Finset.sum_bij (fun x _ => cfgEdges c d x.1.1 x.1.2 x.2.1 x.2.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨U, V'⟩, ⟨bc, bd⟩⟩ hx
    simp only [dom, P, mem_product, mem_powerset, mem_univ, and_true] at hx
    rw [mem_powerset, mirrorGraph_edgeFinset]
    intro e he
    have hbase : baseEdges U V' ⊆ baseEdges G.edgeFinset G.edgeFinset := by
      apply union_subset_union
      · exact image_subset_image hx.1
      · exact image_subset_image hx.2
    cases bc <;> cases bd <;> simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte] at he
    · exact subset_insert _ _ (subset_insert _ _ (hbase he))
    · rcases mem_insert.mp he with rfl | he'
      · exact mem_insert_self _ _
      · exact subset_insert _ _ (subset_insert _ _ (hbase he'))
    · rcases mem_insert.mp he with rfl | he'
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact subset_insert _ _ (subset_insert _ _ (hbase he'))
    · rcases mem_insert.mp he with rfl | he'
      · exact mem_insert_self _ _
      · rcases mem_insert.mp he' with rfl | he''
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact subset_insert _ _ (subset_insert _ _ (hbase he''))
  · rintro ⟨⟨U₁, V₁⟩, ⟨bc₁, bd₁⟩⟩ _ ⟨⟨U₂, V₂⟩, ⟨bc₂, bd₂⟩⟩ _ heq
    have hne_cd : s(Sum.inl d, Sum.inr d) ≠ s(Sum.inl c, Sum.inr c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hcd (Sum.inl.inj h1).symm
      · cases h1
    have hmem_c : ∀ U V' bc bd, s(Sum.inl c, Sum.inr c) ∈ cfgEdges c d U V' bc bd ↔ bc = true := by
      intro U V' bc bd
      cases bc <;> cases bd <;>
        simp [cfgEdges, cross_not_mem_baseEdges, hne_cd.symm]
    have hmem_d : ∀ U V' bc bd, s(Sum.inl d, Sum.inr d) ∈ cfgEdges c d U V' bc bd ↔ bd = true := by
      intro U V' bc bd
      cases bc <;> cases bd <;>
        simp [cfgEdges, cross_not_mem_baseEdges, hne_cd]
    have hmem_inl : ∀ U V' bc bd e,
        Sym2.map Sum.inl e ∈ cfgEdges c d U V' bc bd ↔ e ∈ U := by
      intro U V' bc bd e
      have hnc : Sym2.map Sum.inl e ≠ s(Sum.inl c, Sum.inr c) := by
        rcases e with ⟨p, q⟩
        simp only [Sym2.map_mk, ne_eq, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [cases h2; cases h1]
      have hnd : Sym2.map Sum.inl e ≠ s(Sum.inl d, Sum.inr d) := by
        rcases e with ⟨p, q⟩
        simp only [Sym2.map_mk, ne_eq, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [cases h2; cases h1]
      have hnr : Sym2.map Sum.inl e ∉ mapInr V' := by
        intro h
        obtain ⟨e₀, _, hmap⟩ := mem_mapInr_iff.mp h
        rcases e with ⟨p, q⟩
        rcases e₀ with ⟨r, s⟩
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      have hbase : Sym2.map Sum.inl e ∈ baseEdges U V' ↔ e ∈ U := by
        rw [baseEdges, mem_union, or_iff_left hnr, mem_mapInl_iff]
        constructor
        · rintro ⟨e₀, he₀, hmap⟩
          rwa [← Sym2.map.injective Sum.inl_injective hmap]
        · intro he; exact ⟨e, he, rfl⟩
      cases bc <;> cases bd <;> simp [cfgEdges, hnc, hnd, hbase]
    have hmem_inr : ∀ U V' bc bd e,
        Sym2.map Sum.inr e ∈ cfgEdges c d U V' bc bd ↔ e ∈ V' := by
      intro U V' bc bd e
      have hnc : Sym2.map Sum.inr e ≠ s(Sum.inl c, Sum.inr c) := by
        rcases e with ⟨p, q⟩
        simp only [Sym2.map_mk, ne_eq, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [cases h1; cases h2]
      have hnd : Sym2.map Sum.inr e ≠ s(Sum.inl d, Sum.inr d) := by
        rcases e with ⟨p, q⟩
        simp only [Sym2.map_mk, ne_eq, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [cases h1; cases h2]
      have hnl : Sym2.map Sum.inr e ∉ mapInl U := by
        intro h
        obtain ⟨e₀, _, hmap⟩ := mem_mapInl_iff.mp h
        rcases e with ⟨p, q⟩
        rcases e₀ with ⟨r, s⟩
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      have hbase : Sym2.map Sum.inr e ∈ baseEdges U V' ↔ e ∈ V' := by
        rw [baseEdges, mem_union, or_iff_right hnl, mem_mapInr_iff]
        constructor
        · rintro ⟨e₀, he₀, hmap⟩
          rwa [← Sym2.map.injective Sum.inr_injective hmap]
        · intro he; exact ⟨e, he, rfl⟩
      cases bc <;> cases bd <;> simp [cfgEdges, hnc, hnd, hbase]
    have hbc : bc₁ = bc₂ := by
      have := hmem_c U₁ V₁ bc₁ bd₁
      rw [heq, hmem_c] at this
      cases bc₁ <;> cases bc₂ <;> simp_all
    have hbd : bd₁ = bd₂ := by
      have := hmem_d U₁ V₁ bc₁ bd₁
      rw [heq, hmem_d] at this
      cases bd₁ <;> cases bd₂ <;> simp_all
    have hU : U₁ = U₂ := by
      ext e
      have := hmem_inl U₁ V₁ bc₁ bd₁ e
      rw [heq, hmem_inl] at this
      exact this.symm
    have hV : V₁ = V₂ := by
      ext e
      have := hmem_inr U₁ V₁ bc₁ bd₁ e
      rw [heq, hmem_inr] at this
      exact this.symm
    subst hbc hbd hU hV
    rfl
  · intro E hE
    rw [mem_powerset, mirrorGraph_edgeFinset] at hE
    let U := G.edgeFinset.filter fun e => Sym2.map Sum.inl e ∈ E
    let V' := G.edgeFinset.filter fun e => Sym2.map Sum.inr e ∈ E
    let bc := decide (s(Sum.inl c, Sum.inr c) ∈ E)
    let bd := decide (s(Sum.inl d, Sum.inr d) ∈ E)
    refine ⟨((U, V'), (bc, bd)), ?_, ?_⟩
    · simp only [dom, P, mem_product, mem_powerset, mem_univ, and_true]
      exact ⟨filter_subset _ _, filter_subset _ _⟩
    · ext e
      constructor
      · intro he
        have hsub_base : baseEdges U V' ⊆ E := by
          intro x hx
          rcases mem_union.mp hx with h1 | h2
          · obtain ⟨e₀, he₀, rfl⟩ := mem_mapInl_iff.mp h1
            exact (mem_filter.mp he₀).2
          · obtain ⟨e₀, he₀, rfl⟩ := mem_mapInr_iff.mp h2
            exact (mem_filter.mp he₀).2
        cases hbc : bc <;> cases hbd : bd <;>
          simp only [cfgEdges, hbc, hbd, Bool.false_eq_true, ↓reduceIte] at he
        · exact hsub_base he
        · rcases mem_insert.mp he with rfl | he'
          · exact of_decide_eq_true hbd
          · exact hsub_base he'
        · rcases mem_insert.mp he with rfl | he'
          · exact of_decide_eq_true hbc
          · exact hsub_base he'
        · rcases mem_insert.mp he with rfl | he'
          · exact of_decide_eq_true hbd
          · rcases mem_insert.mp he' with rfl | he''
            · exact of_decide_eq_true hbc
            · exact hsub_base he''
      · intro he
        have heW := hE he
        rcases mem_insert.mp heW with rfl | he1
        · have hbd' : bd = true := decide_eq_true he
          cases bc <;> simp [cfgEdges, hbd']
        · rcases mem_insert.mp he1 with rfl | he2
          · have hbc' : bc = true := decide_eq_true he
            cases bd <;> simp [cfgEdges, hbc']
          · have hmem_base : e ∈ baseEdges U V' := by
              rcases mem_union.mp he2 with h1 | h2
              · obtain ⟨e₀, he₀, rfl⟩ := mem_mapInl_iff.mp h1
                exact mem_union_left _ (mem_mapInl_iff.mpr ⟨e₀, mem_filter.mpr ⟨he₀, he⟩, rfl⟩)
              · obtain ⟨e₀, he₀, rfl⟩ := mem_mapInr_iff.mp h2
                exact mem_union_right _ (mem_mapInr_iff.mpr ⟨e₀, mem_filter.mpr ⟨he₀, he⟩, rfl⟩)
            cases bc <;> cases bd <;>
              simp only [cfgEdges, Bool.false_eq_true, ↓reduceIte, mem_insert, hmem_base,
                or_true]
  · intro x _
    rfl

private lemma sum_prod_weight {V : Type*} [Fintype V] (G : SimpleGraph V) (q t : ℝ)
    (P₁ P₂ : Finset (Sym2 V) → Prop) {d : ∀ U V', Decidable (P₁ U ∧ P₂ V')} :
    (∑ U ∈ G.edgeFinset.powerset, ∑ V' ∈ G.edgeFinset.powerset,
        @ite _ (P₁ U ∧ P₂ V') (d U V')
          (weight q (fun _ => q * t) U * weight q (fun _ => q * t) V') 0) =
      partitionSum G q (fun _ => q * t) P₁ * partitionSum G q (fun _ => q * t) P₂ := by
  unfold partitionSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V' _ => ?_
  by_cases h1 : P₁ U <;> by_cases h2 : P₂ V' <;> simp [h1, h2]

theorem solution : OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1.H1 := by
  intro q t _ hq1 _
  dsimp only
  intro V fv G a b c d hab _ _ _ _ hcd
  refine ⟨mirrorGraph G c d, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩
  let w : Finset (Sym2 V) → ℝ := weight q (fun _ => q * t)
  let M := partitionSum G q (fun _ => q * t)
  let X := connectivityEvent a b
  let Y := connectivityEvent c d
  let J := JEvent a b c d
  let Z := M (fun _ => True)
  let P := M X
  let S := M Y
  let L := M (fun u => X u ∧ Y u)
  let Jm := M J
  let MW := partitionSum (mirrorGraph G c d) q (fun _ => q * t)
  let XW := connectivityEvent (Sum.inl a : V ⊕ V) (Sum.inl b : V ⊕ V)
  let YW := connectivityEvent (Sum.inr a : V ⊕ V) (Sum.inr b : V ⊕ V)
  let ZW := MW (fun _ => True)
  let PW := MW XW
  let SW := MW YW
  let LW := MW (fun u => XW u ∧ YW u)
  let JW := MW (JEvent (Sum.inl a : V ⊕ V) (Sum.inl b : V ⊕ V) (Sum.inr a : V ⊕ V) (Sum.inr b : V ⊕ V))
  have hZ_eq : ZW = (1 + t) ^ 2 * Z ^ 2 - (1 - q) * t ^ 2 * S ^ 2 := by
    have h1 := partitionSum_mirror G q t hcd (fun _ => True)
    change ZW = _ at h1
    rw [h1]
    trans (∑ U ∈ G.edgeFinset.powerset, ∑ V' ∈ G.edgeFinset.powerset,
      ((1 + t) ^ 2 * (if True ∧ True then w U * w V' else 0) -
        (1 - q) * t ^ 2 * (if Y U ∧ Y V' then w U * w V' else 0)))
    · refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V' _ => ?_
      simp only [↓reduceIte, Fintype.sum_bool, weight_cfgEdges q t hcd]
      by_cases hY : Y U ∧ Y V' <;> simp [hY, w, Y] <;> ring
    · simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [w]
      rw [sum_prod_weight G q t (fun _ => True) (fun _ => True), sum_prod_weight G q t Y Y]
      change (1 + t) ^ 2 * (Z * Z) - (1 - q) * t ^ 2 * (S * S) = _
      ring
  have hP_eq : PW = (1 + t) ^ 2 * P * Z - (1 - q) * t ^ 2 * L * S + t ^ 2 * Jm * S := by
    have h1 := partitionSum_mirror G q t hcd XW
    change PW = _ at h1
    rw [h1]
    have hinner (U V' : Finset (Sym2 V)) :
        (∑ bc : Bool, ∑ bd : Bool,
          if XW (cfgEdges c d U V' bc bd) then
            weight q (fun _ => q * t) (cfgEdges c d U V' bc bd) else 0) =
        (1 + t) ^ 2 * (if X U ∧ True then w U * w V' else 0) -
          (1 - q) * t ^ 2 * (if (X U ∧ Y U) ∧ Y V' then w U * w V' else 0) +
          t ^ 2 * (if J U ∧ Y V' then w U * w V' else 0) := by
      simp only [Fintype.sum_bool, XW, reach_cfgEdges_inl_inl hab, weight_cfgEdges q t hcd]
      have hJ_nX : J U → ¬ X U := fun h => ((JEvent_iff hab U).mp h).1
      have hJ_nY : J U → ¬ Y U := fun h => h.1
      by_cases hXU : X U <;> by_cases hYU : Y U <;> by_cases hJU : J U <;> by_cases hYV : Y V'
      all_goals
        try exact False.elim (hJ_nX hJU hXU)
        try exact False.elim (hJ_nY hJU hYU)
      all_goals
        simp [hXU, hYU, hJU, hYV, w, X, Y, J]
        try ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [w]
    rw [sum_prod_weight G q t X (fun _ => True),
      sum_prod_weight G q t (fun u => X u ∧ Y u) Y,
      sum_prod_weight G q t J Y]
    change (1 + t) ^ 2 * (P * Z) - (1 - q) * t ^ 2 * (L * S) + t ^ 2 * (Jm * S) = _
    ring
  have hS_eq : SW = (1 + t) ^ 2 * P * Z - (1 - q) * t ^ 2 * L * S + t ^ 2 * Jm * S := by
    have h1 := partitionSum_mirror G q t hcd YW
    change SW = _ at h1
    rw [h1]
    have hinner (U V' : Finset (Sym2 V)) :
        (∑ bc : Bool, ∑ bd : Bool,
          if YW (cfgEdges c d U V' bc bd) then
            weight q (fun _ => q * t) (cfgEdges c d U V' bc bd) else 0) =
        (1 + t) ^ 2 * (if True ∧ X V' then w U * w V' else 0) -
          (1 - q) * t ^ 2 * (if Y U ∧ (X V' ∧ Y V') then w U * w V' else 0) +
          t ^ 2 * (if Y U ∧ J V' then w U * w V' else 0) := by
      simp only [Fintype.sum_bool, YW, reach_cfgEdges_inr_inr hab, weight_cfgEdges q t hcd]
      have hJ_nX : J V' → ¬ X V' := fun h => ((JEvent_iff hab V').mp h).1
      have hJ_nY : J V' → ¬ Y V' := fun h => h.1
      by_cases hXV : X V' <;> by_cases hYV : Y V' <;> by_cases hJV : J V' <;> by_cases hYU : Y U
      all_goals
        try exact False.elim (hJ_nX hJV hXV)
        try exact False.elim (hJ_nY hJV hYV)
      all_goals
        simp [hXV, hYV, hJV, hYU, w, X, Y, J]
        try ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [w]
    rw [sum_prod_weight G q t (fun _ => True) X,
      sum_prod_weight G q t Y (fun u => X u ∧ Y u),
      sum_prod_weight G q t Y J]
    change (1 + t) ^ 2 * (Z * P) - (1 - q) * t ^ 2 * (S * L) + t ^ 2 * (S * Jm) = _
    ring
  have hL_eq : LW = (1 + t) ^ 2 * P ^ 2 - (1 - q) * t ^ 2 * L ^ 2 + 2 * t ^ 2 * Jm * L := by
    have h1 := partitionSum_mirror G q t hcd (fun u => XW u ∧ YW u)
    change LW = _ at h1
    rw [h1]
    trans (∑ U ∈ G.edgeFinset.powerset, ∑ V' ∈ G.edgeFinset.powerset,
      ((1 + t) ^ 2 * (if X U ∧ X V' then w U * w V' else 0) -
        (1 - q) * t ^ 2 * (if (X U ∧ Y U) ∧ (X V' ∧ Y V') then w U * w V' else 0) +
        t ^ 2 * (if J U ∧ (X V' ∧ Y V') then w U * w V' else 0) +
        t ^ 2 * (if (X U ∧ Y U) ∧ J V' then w U * w V' else 0)))
    · refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V' _ => ?_
      simp only [Fintype.sum_bool, XW, YW, reach_cfgEdges_inl_inl hab, reach_cfgEdges_inr_inr hab,
        weight_cfgEdges q t hcd]
      have hJU_nX : J U → ¬ X U := fun h => ((JEvent_iff hab U).mp h).1
      have hJU_nY : J U → ¬ Y U := fun h => h.1
      have hJV_nX : J V' → ¬ X V' := fun h => ((JEvent_iff hab V').mp h).1
      have hJV_nY : J V' → ¬ Y V' := fun h => h.1
      by_cases hXU : X U <;> by_cases hYU : Y U <;> by_cases hJU : J U <;>
        by_cases hXV : X V' <;> by_cases hYV : Y V' <;> by_cases hJV : J V'
      all_goals
        try exact False.elim (hJU_nX hJU hXU)
        try exact False.elim (hJU_nY hJU hYU)
        try exact False.elim (hJV_nX hJV hXV)
        try exact False.elim (hJV_nY hJV hYV)
      all_goals
        simp [hXU, hYU, hJU, hXV, hYV, hJV, w, X, Y, J]
        try ring
    · simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [w]
      rw [sum_prod_weight G q t X X,
        sum_prod_weight G q t (fun u => X u ∧ Y u) (fun u => X u ∧ Y u),
        sum_prod_weight G q t J (fun u => X u ∧ Y u),
        sum_prod_weight G q t (fun u => X u ∧ Y u) J]
      change (1 + t) ^ 2 * (P * P) - (1 - q) * t ^ 2 * (L * L) +
        t ^ 2 * (Jm * L) + t ^ 2 * (L * Jm) = _
      ring
  have hJ_eq : JW = t ^ 2 * Jm ^ 2 := by
    have h1 := partitionSum_mirror G q t hcd
      (JEvent (Sum.inl a) (Sum.inl b) (Sum.inr a) (Sum.inr b))
    change JW = _ at h1
    rw [h1]
    have hinner (U V' : Finset (Sym2 V)) :
        (∑ bc : Bool, ∑ bd : Bool,
          if JEvent (Sum.inl a) (Sum.inl b) (Sum.inr a) (Sum.inr b) (cfgEdges c d U V' bc bd) then
            weight q (fun _ => q * t) (cfgEdges c d U V' bc bd) else 0) =
        t ^ 2 * (if J U ∧ J V' then w U * w V' else 0) := by
      simp only [Fintype.sum_bool, JEvent_cfgEdges hab, weight_cfgEdges q t hcd]
      have hJU_nY : J U → ¬ Y U := fun h => h.1
      by_cases hJU : J U <;> by_cases hJV : J V'
      · have hnY : ¬ (Y U ∧ Y V') := fun h => hJU_nY hJU h.1
        simp [hJU, hJV, hnY, w, Y, J]
        try ring
      · simp [hJU, hJV, J]
      · simp [hJU, hJV, J]
      · simp [hJU, hJV, J]
    simp_rw [hinner, ← Finset.mul_sum]
    dsimp only [w]
    rw [sum_prod_weight G q t J J]
    change t ^ 2 * (Jm * Jm) = _
    ring
  refine ⟨?_, ?_, ?_⟩
  · change JW * ZW ≤ (1 + t) ^ 2 * t ^ 2 * (Jm * Z) ^ 2
    rw [hJ_eq, hZ_eq]
    have hnonneg : 0 ≤ (1 - q) * t ^ 4 * Jm ^ 2 * S ^ 2 := by
      have : 0 < 1 - q := sub_pos.mpr hq1
      positivity
    nlinarith
  · change JW * ZW + (1 - q) * (PW * SW - LW * ZW) =
      (1 + t) ^ 2 * t ^ 2 * (Jm * Z + (1 - q) * (P * S - L * Z)) ^ 2
    rw [hJ_eq, hZ_eq, hP_eq, hS_eq, hL_eq]
    ring
  · change PW = SW
    rw [hP_eq, hS_eq]

end OMA.P_random_cluster_connectivity_positive_correlation_R3_H3_R1_H1

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1.H1 :=
  OMA.P_random_cluster_connectivity_positive_correlation_R3_H3_R1_H1.solution
