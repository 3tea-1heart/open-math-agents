import OMAReductions.R_mo_105613_R2

-- Reduction mo-105613.R2.H1.R2 of step mo-105613.R2.H1
-- Credit: @MonMothma1ABY

/-!
# Poset reconstruction: disconnected orders and orders with a greatest or least element

The step asks to reconstruct a strict order without isolated points, whose comparability
graph is not complete multipartite, from its deck. This file proves two infinite
families outright, shows that being an ordinal sum is read from the deck, and splits the
rest along the series/prime case of modular decomposition.

* Disconnected orders (`disconnected_case`). Weak disconnectedness of an isolate-free
  relation can be read from the deck (lemmas from reductions/mo-105613.R1.H2.R1.lean by
  @Genovia35), and Kelly counting of connected tests then determines the relation. The
  counting part (`count_iso` to `determine`, `cut`) is the merged proof
  proofs/mo-105613.R1.H2.R1.H1.lean by @Cameron-Lyons with its definitions inlined, since
  a reduction declares no definitions besides its hypotheses.
  Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-105613.R1.H2.R1.H1.lean (via LTS Wiki)
* Orders with a greatest element (`top_general`), and dually a least element
  (`bottom_general`, by reversing all arcs), on either side. Every card but one keeps the
  greatest element, so `B` has one too (`greatest_of_deck`: two maximal elements of `B`
  would leave at least two cards without a greatest element). Call `c` a top-chain element
  when it is comparable to all others and its up-set is a chain, and let `k` be their
  number. This count is an isomorphism invariant (`tc_iso`); deleting a top-chain element
  leaves `k - 1` of them (`tc_card_delete`), deleting any other element leaves at least `k`
  (`tc_card_delete_not`). Comparing the two decks, the card matched with `A - t` deletes a
  top-chain element of `B`; all such cards are isomorphic to the deletion of the greatest
  element (`chain_iso`, by adjacent swaps `swap_iso`); the card isomorphism extends by
  `t ↦ s` (`extend_top`).
* Ordinal sums are recognized (`series_of_sameDeck`): without a greatest or least element
  every card of an ordinal sum is one; if `B` were not, its incomparability graph would be
  connected (`series_of_unreach`, `uniform_walk`: a vertex outside an incomparability
  component lies wholly above or below it), so some card of `B` would keep it connected.

Hypotheses left, both for weakly connected orders `A`, `B` with neither a greatest nor a
least element:

* `H1`: the series case, `A` and `B` both ordinal sums (some proper nonempty `S` lies
  wholly below its complement).
* `H2`: the prime case, neither `A` nor `B` an ordinal sum.

All posets on 5 to 8 points (63, 318, 2045, 16999) have pairwise distinct decks, so neither
hypothesis has a counterexample there; on 5, 6, 7 points the series case has 2, 17, 106
orders and the prime case 12, 104, 956.
-/

namespace OMA.R_mo_105613_R2_H1_R2

open OMA.S_mo_105613


variable {U V W X : Type} {F : U → U → Prop} {A : V → V → Prop} {B : W → W → Prop}
  {C : X → X → Prop}

theorem finiteEmb [Finite U] [Finite V] (F : U → U → Prop) (A : V → V → Prop) :
    Finite (F ↪r A) :=
  Finite.of_injective _ RelEmbedding.coe_fn_injective

theorem count_iso (F : U → U → Prop) (e : A ≃r B) :
    Nat.card (F ↪r A) = Nat.card (F ↪r B) := by
  apply Nat.card_congr
  exact {
    toFun := fun f => f.trans e.toRelEmbedding
    invFun := fun f => f.trans e.symm.toRelEmbedding
    left_inv := fun f => RelEmbedding.ext fun x => e.symm_apply_apply (f x)
    right_inv := fun f => RelEmbedding.ext fun x => e.apply_symm_apply (f x) }

theorem count_sub (F : U → U → Prop) (A : V → V → Prop) (P : V → Prop) :
    Nat.card (F ↪r Subrel A P) = Nat.card {f : F ↪r A // ∀ u, P (f u)} := by
  apply Nat.card_congr
  exact {
    toFun := fun f => ⟨f.trans (Subrel.relEmbedding A P), fun u => (f u).2⟩
    invFun := fun f => RelEmbedding.codRestrict {v | P v} f.1 f.2
    left_inv := fun _ => RelEmbedding.ext fun _ => rfl
    right_inv := fun _ => Subtype.ext (RelEmbedding.ext fun _ => rfl) }

theorem kelly [Finite U] [Fintype V] (F : U → U → Prop) (A : V → V → Prop) :
    ∑ v, Nat.card (F ↪r deleteVertex A v) =
      Nat.card (F ↪r A) * (Nat.card V - Nat.card U) := by
  classical
  haveI := finiteEmb F A
  let := Fintype.ofFinite (F ↪r A)
  have cards (f : F ↪r A) : Nat.card {v : V // v ∉ Set.range f} =
      Nat.card V - Nat.card U := by
    change (Set.range f)ᶜ.ncard = _
    rw [Set.ncard_compl, Set.ncard_range_of_injective f.injective]
  let e : (Σ v : V, {f : F ↪r A // ∀ u, f u ≠ v}) ≃
      (Σ f : F ↪r A, {v : V // v ∉ Set.range f}) :=
    { toFun := fun ⟨v, f, h⟩ => ⟨f, v, fun ⟨u, hu⟩ => h u hu⟩
      invFun := fun ⟨f, v, h⟩ => ⟨v, f, fun u hu => h ⟨u, hu⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at h
  refine Eq.trans (Finset.sum_congr rfl (fun v _ => count_sub F A (fun w => w ≠ v))) ?_
  rw [h]
  simp_rw [cards]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

theorem too_large [Finite V]
    (hA : ¬ (Nonempty V ∧ ∀ p : V → Prop, (∀ x y, A x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y))
    (hF : Nonempty U ∧ ∀ p : U → Prop, (∀ x y, F x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y)
    (h : Nat.card V ≤ Nat.card U) : Nat.card (F ↪r A) = 0 := by
  have : IsEmpty (F ↪r A) := by
    constructor
    intro e
    have onto := ((Nat.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, (Nat.card_le_card_of_injective e e.injective).antisymm h⟩).2
    apply hA
    refine ⟨hF.1.map e, ?_⟩
    intro p hp x y
    obtain ⟨u, rfl⟩ := onto x
    obtain ⟨v, rfl⟩ := onto y
    exact hF.2 (fun i => p (e i)) (fun i j hij => hp _ _ (e.map_rel_iff.mpr hij)) u v
  exact Nat.card_of_isEmpty

theorem agree_deck {n : ℕ} {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B)
    (ha : ¬ (Nonempty (Fin n) ∧ ∀ p : Fin n → Prop, (∀ x y, A x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y))
    (hb : ¬ (Nonempty (Fin n) ∧ ∀ p : Fin n → Prop, (∀ x y, B x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y)) :
    ∀ (U : Type) [Finite U] (F : U → U → Prop),
      (Nonempty U ∧ ∀ p : U → Prop, (∀ x y, F x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
      Nat.card (F ↪r A) = Nat.card (F ↪r B) := by
  intro U _ F hF
  by_cases h : Nat.card U < Nat.card (Fin n)
  · obtain ⟨σ, hσ⟩ := hd
    have eq : ∑ v, Nat.card (F ↪r deleteVertex A v) =
        ∑ v, Nat.card (F ↪r deleteVertex B v) := by
      apply Fintype.sum_equiv σ
      intro v
      obtain ⟨e, he⟩ := hσ v
      exact count_iso F (A:=deleteVertex A v) (B:=deleteVertex B (σ v))
        { toEquiv := e, map_rel_iff' := fun {x y} => (he x y).symm }
    rw [kelly, kelly] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h) eq
  · rw [too_large ha hF (le_of_not_gt h), too_large hb hF (le_of_not_gt h)]

theorem agree_embeds [Finite U] [Finite V]
    (agree : ∀ (T : Type) [Finite T] (D : T → T → Prop),
      (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
      Nat.card (D ↪r A) = Nat.card (D ↪r B))
    (conn : Nonempty U ∧ ∀ p : U → Prop, (∀ x y, F x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y)
    (e : F ↪r A) : Nonempty (F ↪r B) := by
  haveI := finiteEmb F A
  have h : 0 < Nat.card (F ↪r A) := Nat.card_pos_iff.mpr ⟨⟨e⟩, inferInstance⟩
  rw [agree U F conn] at h
  exact (Nat.card_pos_iff.mp h).1

theorem largest [Finite V] (a : V) : ∃ (X : Type) (_ : Finite X) (C : X → X → Prop),
    (Nonempty X ∧ ∀ p : X → Prop, (∀ x y, C x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) ∧
    Nonempty (C ↪r A) ∧
    (∀ (T : Type) [Finite T] (D : T → T → Prop),
      (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
      (D ↪r A) → Nat.card T ≤ Nat.card X) := by
  let S := {k : ℕ | ∃ (T : Type) (_ : Finite T) (D : T → T → Prop),
    (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) ∧
    Nonempty (D ↪r A) ∧ Nat.card T = k}
  have hs : S.Nonempty := by
    let D : Unit → Unit → Prop := fun _ _ => A a a
    have hc : Nonempty Unit ∧ ∀ p : Unit → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y :=
      ⟨inferInstance, fun p _ x y => by rw [Subsingleton.elim x y]⟩
    let e : D ↪r A := ⟨⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩, Iff.rfl⟩
    exact ⟨_, Unit, inferInstance, D, hc, ⟨e⟩, rfl⟩
  have bound : BddAbove S := by
    refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨T, _, D, _, ⟨e⟩, rfl⟩
    exact Nat.card_le_card_of_injective e e.injective
  obtain ⟨X, fin, C, hc, he, hcard⟩ := Nat.sSup_mem hs bound
  refine ⟨X, fin, C, hc, he, ?_⟩
  intro T ft D hd e
  rw [hcard]
  exact le_csSup bound ⟨T, ft, D, hd, ⟨e⟩, rfl⟩

theorem no_cross [Finite X]
    (hc : Nonempty X ∧ ∀ p : X → Prop, (∀ x y, C x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y)
    (mx : ∀ (T : Type) [Finite T] (D : T → T → Prop),
      (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
      (D ↪r A) → Nat.card T ≤ Nat.card X)
    (e : C ↪r A) (x : X) (y : V) (hy : y ∉ Set.range e) :
    ¬ A (e x) y ∧ ¬ A y (e x) := by
  suffices h : A (e x) y ∨ A y (e x) → False from
    ⟨fun t => h (.inl t), fun t => h (.inr t)⟩
  intro edge
  let f : Option X → V := fun u => Option.elim u y e
  have inj : Function.Injective f := by
    rintro (_ | u) (_ | v) h
    · rfl
    · exact (hy ⟨v, h.symm⟩).elim
    · exact (hy ⟨u, h⟩).elim
    · exact congrArg some (e.injective h)
  let D := fun u v : Option X => A (f u) (f v)
  have cd : Nonempty (Option X) ∧
      ∀ p : Option X → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y := by
    refine ⟨⟨none⟩, ?_⟩
    intro p hp
    have key (i : Option X) : p i ↔ p (some x) := by
      cases i with
      | none =>
        rcases edge with edge | edge
        · exact (hp (some x) none edge).symm
        · exact hp none (some x) edge
      | some j =>
        exact hc.2 (fun z => p (some z))
          (fun u v h => hp (some u) (some v) (e.map_rel_iff.mpr h)) j x
    exact fun i j => (key i).trans (key j).symm
  have h := mx (Option X) D cd ⟨⟨f, inj⟩, Iff.rfl⟩
  simp at h

theorem closed_max [Finite X]
    (hc : Nonempty X ∧ ∀ p : X → Prop, (∀ x y, C x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y)
    (mx : ∀ (T : Type) [Finite T] (D : T → T → Prop),
      (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
      (D ↪r A) → Nat.card T ≤ Nat.card X)
    (e : C ↪r A) : ∀ v w, A v w → (v ∈ Set.range e ↔ w ∈ Set.range e) := by
  intro v w hvw
  constructor
  · rintro ⟨x, rfl⟩
    exact by_contradiction fun h => (no_cross hc mx e x w h).1 hvw
  · rintro ⟨x, rfl⟩
    exact by_contradiction fun h => (no_cross hc mx e x v h).2 hvw

theorem split_count [Finite U] [Finite V] [Finite X]
    (hF : Nonempty U ∧ ∀ p : U → Prop, (∀ x y, F x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y)
    (e : C ↪r A) (cl : ∀ v w, A v w → (v ∈ Set.range e ↔ w ∈ Set.range e)) :
    Nat.card (F ↪r A) = Nat.card (F ↪r C) +
      Nat.card (F ↪r Subrel A (fun v => v ∉ Set.range e)) := by
  classical
  haveI := finiteEmb F A
  let P := fun f : F ↪r A => ∀ u, f u ∈ Set.range e
  let Q := fun f : F ↪r A => ∀ u, f u ∉ Set.range e
  obtain ⟨u⟩ := hF.1
  have cover (f : F ↪r A) : P f ∨ Q f := by
    have hp := hF.2 (fun i => f i ∈ Set.range e)
      (fun i j hij => cl _ _ (f.map_rel_iff.mpr hij))
    by_cases h : f u ∈ Set.range e
    · exact Or.inl fun i => (hp u i).mp h
    · exact Or.inr fun i hi => h ((hp i u).mp hi)
  have disj : Disjoint P Q := fun _ h₁ h₂ f hf => h₂ f hf u (h₁ f hf u)
  let r := RelEmbedding.codRestrict (Set.range e) e (fun x => ⟨x, rfl⟩)
  have surj : Function.Surjective r := by
    rintro ⟨v, x, rfl⟩
    exact ⟨x, rfl⟩
  have front : Nat.card (F ↪r C) = Nat.card {f // P f} := by
    rw [count_iso F (RelIso.ofSurjective r surj), count_sub]
  have back : Nat.card (F ↪r Subrel A (fun v => v ∉ Set.range e)) = Nat.card {f // Q f} :=
    count_sub F A (fun v => v ∉ Set.range e)
  rw [front, back, ← Nat.card_sum]
  exact Nat.card_congr ((Equiv.subtypeUnivEquiv cover).symm.trans (subtypeOrEquiv P Q disj))

theorem halves_exists (e : C ↪r A) : ∃ h : X ⊕ {v : V // v ∉ Set.range e} ≃ V,
    (∀ x, h (Sum.inl x) = e x) ∧ (∀ y, h (Sum.inr y) = y.val) := by
  classical
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun v => v ∈ Set.range e)), fun _ => rfl, fun _ => rfl⟩

theorem card_rest [Finite V] [Finite X] (e : C ↪r A) :
    Nat.card X + Nat.card {v : V // v ∉ Set.range e} = Nat.card V := by
  obtain ⟨h, -, -⟩ := halves_exists e
  rw [← Nat.card_sum]
  exact Nat.card_congr h

theorem glue (e : C ↪r A) (g : C ↪r B)
    (ce : ∀ v w, A v w → (v ∈ Set.range e ↔ w ∈ Set.range e))
    (cg : ∀ v w, B v w → (v ∈ Set.range g ↔ w ∈ Set.range g))
    (r : Isomorphic (Subrel A (fun v => v ∉ Set.range e))
      (Subrel B (fun v => v ∉ Set.range g))) : Isomorphic A B := by
  obtain ⟨i, hi⟩ := r
  obtain ⟨he, he1, he2⟩ := halves_exists e
  obtain ⟨hg, hg1, hg2⟩ := halves_exists g
  refine ⟨he.symm.trans ((Equiv.sumCongr (Equiv.refl X) i).trans hg), ?_⟩
  intro v w
  obtain ⟨x, rfl⟩ := he.surjective v
  obtain ⟨y, rfl⟩ := he.surjective w
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change A (he (Sum.inl x)) (he (Sum.inl y)) ↔ B (hg (Sum.inl x)) (hg (Sum.inl y))
      rw [he1, he1, hg1, hg1]
      exact e.map_rel_iff.trans g.map_rel_iff.symm
    | inr y =>
      change A (he (Sum.inl x)) (he (Sum.inr y)) ↔ B (hg (Sum.inl x)) (hg (Sum.inr (i y)))
      rw [he1, he2, hg1, hg2]
      exact ⟨fun h => (y.2 ((ce _ _ h).mp ⟨x, rfl⟩)).elim,
        fun h => ((i y).2 ((cg _ _ h).mp ⟨x, rfl⟩)).elim⟩
  | inr x =>
    cases y with
    | inl y =>
      change A (he (Sum.inr x)) (he (Sum.inl y)) ↔ B (hg (Sum.inr (i x))) (hg (Sum.inl y))
      rw [he1, he2, hg1, hg2]
      exact ⟨fun h => (x.2 ((ce _ _ h).mpr ⟨y, rfl⟩)).elim,
        fun h => ((i x).2 ((cg _ _ h).mpr ⟨y, rfl⟩)).elim⟩
    | inr y =>
      change A (he (Sum.inr x)) (he (Sum.inr y)) ↔ B (hg (Sum.inr (i x))) (hg (Sum.inr (i y)))
      rw [he2, he2, hg2, hg2]
      exact hi x y

theorem determine (n : ℕ) : ∀ {V W : Type} [Finite V] [Finite W]
    {A : V → V → Prop} {B : W → W → Prop},
    Nat.card V = n → Nat.card W = n →
    (∀ (U : Type) [Finite U] (F : U → U → Prop),
      (Nonempty U ∧ ∀ p : U → Prop, (∀ x y, F x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
      Nat.card (F ↪r A) = Nat.card (F ↪r B)) → Isomorphic A B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W _ _ A B hv hw h
    cases isEmpty_or_nonempty V with
    | inl empty =>
      have : IsEmpty W := Finite.card_eq_zero_iff.mp
        (hw.trans (hv.symm.trans Nat.card_of_isEmpty))
      exact ⟨Equiv.equivOfIsEmpty _ _, fun v => isEmptyElim v⟩
    | inr non =>
      obtain ⟨a⟩ := non
      obtain ⟨X, fin, C, hc, ⟨e⟩, mx⟩ := largest (A:=A) a
      have rev : ∀ (T : Type) [Finite T] (D : T → T → Prop),
          (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
          Nat.card (D ↪r B) = Nat.card (D ↪r A) := fun T _ D d => (h T D d).symm
      have mx' : ∀ (T : Type) [Finite T] (D : T → T → Prop),
          (Nonempty T ∧ ∀ p : T → Prop, (∀ x y, D x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) →
          (D ↪r B) → Nat.card T ≤ Nat.card X := by
        intro T _ D d f
        obtain ⟨f'⟩ := agree_embeds rev d f
        exact mx _ D d f'
      obtain ⟨g⟩ := agree_embeds h hc e
      have ce := closed_max hc mx e
      have cg := closed_max hc mx' g
      apply glue e g ce cg
      have cv := (card_rest e).trans hv
      have cw := (card_rest g).trans hw
      have pos : 0 < Nat.card X := Nat.card_pos_iff.mpr ⟨hc.1, fin⟩
      refine ih (Nat.card {v : V // v ∉ Set.range e}) (by omega) rfl (by omega) ?_
      intro U _ F hF
      have eq := h U F hF
      rw [split_count hF e ce, split_count hF g cg] at eq
      exact Nat.add_left_cancel eq

theorem cut {R : V → V → Prop} (h : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u) :
    ¬ (Nonempty V ∧ ∀ p : V → Prop, (∀ x y, R x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y) := by
  obtain ⟨S, ⟨x, hx⟩, ⟨y, hy⟩, sep⟩ := h
  intro hc
  apply hy
  refine (hc.2 (fun z => z ∈ S) ?_ x y).mp hx
  intro u v huv
  exact ⟨fun hu => by_contradiction fun hv => (sep u hu v hv).1 huv,
    fun hv => by_contradiction fun hu => (sep v hv u hu).2 huv⟩


theorem weaklyDisconnected_of_iso {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B)
    (hA : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) :
    ∃ S : Set W, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u := by
  obtain ⟨e, he⟩ := h
  obtain ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩ := hA
  refine ⟨{w | e.symm w ∈ S}, ⟨e s, by simpa using hs⟩, ⟨e t, by simpa using ht⟩, ?_⟩
  intro u hu w hw
  have h1 := he (e.symm u) (e.symm w)
  have h2 := he (e.symm w) (e.symm u)
  simp only [Equiv.apply_symm_apply] at h1 h2
  have h3 := hS _ hu _ hw
  exact ⟨fun h => h3.1 (h1.2 h), fun h => h3.2 (h2.2 h)⟩

theorem weaklyDisconnected_delete {V : Type} {A : V → V → Prop} (irr : ∀ v, ¬ A v v)
    (inc : ∀ v, ∃ w, A v w ∨ A w v)
    (hA : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) (v : V) :
    ∃ S : Set {x : V // x ≠ v}, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ w ∉ S, ¬ deleteVertex A v u w ∧ ¬ deleteVertex A v w u := by
  obtain ⟨S, hS1, hS2, hS⟩ := hA
  have key : ∀ T : Set V, T.Nonempty → (∀ u ∈ T, ∀ w, (A u w ∨ A w u) → w ∈ T) →
      ∃ x ∈ T, x ≠ v := by
    rintro T ⟨s, hs⟩ hT
    by_cases hsv : s = v
    · obtain ⟨w, hw⟩ := inc s
      refine ⟨w, hT s hs w hw, ?_⟩
      intro hwv
      rw [hwv, ← hsv] at hw
      exact hw.elim (irr s) (irr s)
    · exact ⟨s, hs, hsv⟩
  obtain ⟨x, hx, hxv⟩ := key S hS1 (fun u hu w h => by
    by_contra hw
    exact h.elim (hS u hu w hw).1 (hS u hu w hw).2)
  obtain ⟨y, hy, hyv⟩ := key Sᶜ hS2 (fun u hu w h => by
    intro hw
    exact h.elim (hS w hw u hu).2 (hS w hw u hu).1)
  refine ⟨{p | p.val ∈ S}, ⟨⟨x, hxv⟩, hx⟩, ⟨⟨y, hyv⟩, hy⟩, ?_⟩
  intro u hu w hw
  exact hS u.val hu w.val hw

theorem connected_of_not_weaklyDisconnected {V : Type} [Nonempty V] {R : V → V → Prop}
    (h : ¬ ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u) :
    (SimpleGraph.fromRel R).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, inferInstance⟩
  by_contra hne
  refine h ⟨{x | (SimpleGraph.fromRel R).Reachable u x},
    ⟨u, SimpleGraph.Reachable.refl u⟩, ⟨v, hne⟩, ?_⟩
  intro a ha b hb
  have hab : a ≠ b := by
    intro e
    subst e
    exact hb ha
  have step : R a b ∨ R b a → False := fun hr =>
    hb (SimpleGraph.Reachable.trans ha
      (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj R a b).2 ⟨hab, hr⟩)))
  exact ⟨fun h1 => step (Or.inl h1), fun h2 => step (Or.inr h2)⟩

theorem not_weaklyDisconnected_delete {V : Type} {R : V → V → Prop} {w : V}
    (hc : ((SimpleGraph.fromRel R).induce {w}ᶜ).Connected) :
    ¬ ∃ S : Set {x : V // x ≠ w}, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ x ∉ S, ¬ deleteVertex R w u x ∧ ¬ deleteVertex R w x u := by
  rintro ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩
  have key : ∀ a b : ({w}ᶜ : Set V), ((SimpleGraph.fromRel R).induce {w}ᶜ).Walk a b →
      (⟨a.1, a.2⟩ : {x : V // x ≠ w}) ∈ S → (⟨b.1, b.2⟩ : {x : V // x ≠ w}) ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v c hadj _ ih =>
      intro hu
      apply ih
      by_contra hv
      have h1 := hS _ hu _ hv
      have h2 : (SimpleGraph.fromRel R).Adj u.1 v.1 := hadj
      rw [SimpleGraph.fromRel_adj] at h2
      exact h2.2.elim h1.1 h1.2
  obtain ⟨p⟩ := hc.preconnected ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  exact ht (key _ _ p hs)

theorem iso_symm' {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm⟩

theorem deck_symm' {n : ℕ} {A B : Fin n → Fin n → Prop}
    (h : HaveSameDeck A B) : HaveSameDeck B A := by
  obtain ⟨f, cards⟩ := h
  refine ⟨f.symm, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := f.surjective v
  rw [f.symm_apply_apply]
  exact iso_symm' (cards u)

theorem weaklyDisconnected_of_sameDeck {n : ℕ} (hn : 2 ≤ n) {A B : Fin n → Fin n → Prop}
    (irr : ∀ v, ¬ A v v) (inc : ∀ v, ∃ w, A v w ∨ A w v) (hd : HaveSameDeck A B)
    (hA : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) :
    ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u := by
  by_contra hB
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨w, hw⟩ :=
    (connected_of_not_weaklyDisconnected hB).exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨f, cards⟩ := hd
  have hcard := cards (f.symm w)
  rw [f.apply_symm_apply] at hcard
  exact not_weaklyDisconnected_delete hw
    (weaklyDisconnected_of_iso hcard (weaklyDisconnected_delete irr inc hA _))

/-- Kelly: isolate-free weakly disconnected relations are reconstructible. -/
theorem disconnected_case {n : ℕ} (hn : 2 ≤ n) {A B : Fin n → Fin n → Prop}
    (irr : ∀ v, ¬ A v v) (inc : ∀ v, ∃ w, A v w ∨ A w v) (hd : HaveSameDeck A B)
    (hA : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) :
    Isomorphic A B :=
  determine n (Nat.card_fin n) (Nat.card_fin n)
    (agree_deck hd (cut hA) (cut (weaklyDisconnected_of_sameDeck hn irr inc hd hA)))

theorem greatest_iso {V W : Type} {P : V → V → Prop} {Q : W → W → Prop}
    (h : Isomorphic P Q) (hp : ∃ t, ∀ x, x ≠ t → P x t) : ∃ s, ∀ y, y ≠ s → Q y s := by
  obtain ⟨e, he⟩ := h
  obtain ⟨t, ht⟩ := hp
  refine ⟨e t, fun y hy => ?_⟩
  have hne : e.symm y ≠ t := fun h => hy (by rw [← h, Equiv.apply_symm_apply])
  have := (he (e.symm y) t).1 (ht _ hne)
  rwa [Equiv.apply_symm_apply] at this

theorem exists_maximal {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    (tr : ∀ x y z, R x y → R y z → R x z) (irr : ∀ x, ¬ R x x) (a : V) :
    ∃ m, (m = a ∨ R a m) ∧ ∀ x, ¬ R m x := by
  classical
  let S : Finset V := Finset.univ.filter (fun m => m = a ∨ R a m)
  have hS : S.Nonempty := ⟨a, by simp [S]⟩
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image
    (fun m => (Finset.univ.filter (fun y => R m y)).card) hS
  refine ⟨m, by simpa [S] using hm, fun x hx => ?_⟩
  have hxS : x ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rcases hm with rfl | ham
    · exact Or.inr hx
    · exact Or.inr (tr _ _ _ ham hx)
  have hle := hmin x hxS
  have hlt : (Finset.univ.filter (fun y => R x y)).card <
      (Finset.univ.filter (fun y => R m y)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [hx], by simp [irr x]⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact tr _ _ _ hx hy
  omega

theorem extend_top {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : V → V → Prop} {B : W → W → Prop} {t : V} {s : W}
    (hA : ∀ x, x ≠ t → A x t) (hA' : ∀ x, ¬ A t x)
    (hB : ∀ y, y ≠ s → B y s) (hB' : ∀ y, ¬ B s y)
    (h : Isomorphic (deleteVertex A t) (deleteVertex B s)) : Isomorphic A B := by
  obtain ⟨e, he⟩ := h
  refine ⟨(Equiv.optionSubtypeNe t).symm.trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe s)), ?_⟩
  intro u v
  obtain ⟨u', rfl⟩ := (Equiv.optionSubtypeNe t).surjective u
  obtain ⟨v', rfl⟩ := (Equiv.optionSubtypeNe t).surjective v
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.optionCongr_apply]
  cases u' with
  | none =>
    cases v' with
    | none => simp only [Option.map_none, Equiv.optionSubtypeNe_none]; exact ⟨fun h => (hA' _ h).elim, fun h => (hB' _ h).elim⟩
    | some v => simp only [Option.map_none, Option.map_some, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]; exact ⟨fun h => (hA' _ h).elim, fun h => (hB' _ h).elim⟩
  | some u =>
    cases v' with
    | none =>
      simp only [Option.map_none, Option.map_some, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
      exact ⟨fun _ => hB _ (e u).2, fun _ => hA _ u.2⟩
    | some v =>
      simp only [Option.map_some, Equiv.optionSubtypeNe_some]
      exact he u v

/-- A strict order on at least four points with a greatest element `t` such that
the card of `t` has no greatest element is determined by its deck. -/
theorem iso_symm_local {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm⟩

theorem iso_trans {U V W : Type} {P : U → U → Prop} {Q : V → V → Prop} {S : W → W → Prop}
    (h1 : Isomorphic P Q) (h2 : Isomorphic Q S) : Isomorphic P S := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  exact ⟨e.trans f, fun u v => (he u v).trans (hf (e u) (e v))⟩

theorem tc_map {V W : Type} {P : V → V → Prop} {Q : W → W → Prop} (e : V ≃ W)
    (he : ∀ u v, P u v ↔ Q (e u) (e v)) (c : V)
    (h : (∀ x, x ≠ c → P x c ∨ P c x) ∧ (∀ x y, P c x → P c y → x = y ∨ P x y ∨ P y x)) :
    (∀ x, x ≠ e c → Q x (e c) ∨ Q (e c) x) ∧
      (∀ x y, Q (e c) x → Q (e c) y → x = y ∨ Q x y ∨ Q y x) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun y hy => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hxc : x ≠ c := fun h => hy (congrArg e h)
    rcases h1 x hxc with h | h
    · exact Or.inl ((he x c).1 h)
    · exact Or.inr ((he c x).1 h)
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rcases h2 x y ((he c x).2 hx) ((he c y).2 hy) with h | h | h
    · exact Or.inl (congrArg e h)
    · exact Or.inr (Or.inl ((he x y).1 h))
    · exact Or.inr (Or.inr ((he y x).1 h))

theorem tc_iso {V W : Type} {P : V → V → Prop} {Q : W → W → Prop}
    (h : Isomorphic P Q) :
    {c | (∀ x, x ≠ c → P x c ∨ P c x) ∧ (∀ x y, P c x → P c y → x = y ∨ P x y ∨ P y x)}.ncard =
    {c | (∀ x, x ≠ c → Q x c ∨ Q c x) ∧
      (∀ x y, Q c x → Q c y → x = y ∨ Q x y ∨ Q y x)}.ncard := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ u v, Q u v ↔ P (e.symm u) (e.symm v) := by
    intro u v
    have := he (e.symm u) (e.symm v)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact tc_map e he c hc
  · intro hy
    exact ⟨e.symm y, tc_map e.symm he' y hy, e.apply_symm_apply y⟩

theorem tc_of_delete {V : Type} {R : V → V → Prop} {c : V}
    (hc : (∀ x, x ≠ c → R x c ∨ R c x) ∧ (∀ x y, R c x → R c y → x = y ∨ R x y ∨ R y x))
    (d : {x : V // x ≠ c})
    (hd : (∀ x, x ≠ d → deleteVertex R c x d ∨ deleteVertex R c d x) ∧
      (∀ x y, deleteVertex R c d x → deleteVertex R c d y →
        x = y ∨ deleteVertex R c x y ∨ deleteVertex R c y x)) :
    (∀ x, x ≠ d.val → R x d.val ∨ R d.val x) ∧
      (∀ x y, R d.val x → R d.val y → x = y ∨ R x y ∨ R y x) := by
  obtain ⟨h1, h2⟩ := hd
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
  · by_cases hxc : x = c
    · rw [hxc]
      rcases hc.1 d.val d.2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    · exact h1 ⟨x, hxc⟩ (fun h => hx (congrArg Subtype.val h))
  · by_cases hxc : x = c
    · by_cases hyc : y = c
      · exact Or.inl (hxc.trans hyc.symm)
      · rw [hxc]
        rcases hc.1 y hyc with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    · by_cases hyc : y = c
      · rw [hyc]
        rcases hc.1 x hxc with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases h2 ⟨x, hxc⟩ ⟨y, hyc⟩ hx hy with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem tc_delete {V : Type} {R : V → V → Prop} {c d : V} (hdc : d ≠ c)
    (hd : (∀ x, x ≠ d → R x d ∨ R d x) ∧ (∀ x y, R d x → R d y → x = y ∨ R x y ∨ R y x)) :
    (∀ x : {x : V // x ≠ c}, x ≠ ⟨d, hdc⟩ →
        deleteVertex R c x ⟨d, hdc⟩ ∨ deleteVertex R c ⟨d, hdc⟩ x) ∧
      (∀ x y : {x : V // x ≠ c}, deleteVertex R c ⟨d, hdc⟩ x → deleteVertex R c ⟨d, hdc⟩ y →
        x = y ∨ deleteVertex R c x y ∨ deleteVertex R c y x) := by
  refine ⟨fun x hx => hd.1 x.val (fun h => hx (Subtype.ext h)), fun x y hx hy => ?_⟩
  rcases hd.2 x.val y.val hx hy with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem ncard_sub_eq {V : Type} [Finite V] (p : V → Prop) (c : V) (hc : p c)
    (q : {x : V // x ≠ c} → Prop) (hq : ∀ d : {x // x ≠ c}, q d ↔ p d.val) :
    {d | q d}.ncard + 1 = {d | p d}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  have himg : Subtype.val '' {d | q d} = {d | p d} \ {c} := by
    ext d
    constructor
    · rintro ⟨d', hd', rfl⟩
      exact ⟨(hq d').1 hd', d'.2⟩
    · rintro ⟨hd, hdc⟩
      exact ⟨⟨d, hdc⟩, (hq ⟨d, hdc⟩).2 hd, rfl⟩
  rw [himg]
  exact Set.ncard_diff_singleton_add_one hc (Set.toFinite _)

theorem ncard_sub_le {V : Type} [Finite V] (p : V → Prop) (r : V) (hr : ¬ p r)
    (q : {x : V // x ≠ r} → Prop) (hq : ∀ d : {x // x ≠ r}, p d.val → q d) :
    {d | p d}.ncard ≤ {d | q d}.ncard := by
  rw [← Set.ncard_image_of_injective {d | q d} Subtype.val_injective]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro d hd
  have hdr : d ≠ r := fun h => hr (by rw [← h]; exact hd)
  exact ⟨⟨d, hdr⟩, hq ⟨d, hdr⟩ hd, rfl⟩

theorem tc_card_delete {V : Type} [Finite V] {R : V → V → Prop} {c : V}
    (hc : (∀ x, x ≠ c → R x c ∨ R c x) ∧ (∀ x y, R c x → R c y → x = y ∨ R x y ∨ R y x)) :
    {d : {x : V // x ≠ c} | (∀ x, x ≠ d → deleteVertex R c x d ∨ deleteVertex R c d x) ∧
      (∀ x y, deleteVertex R c d x → deleteVertex R c d y →
        x = y ∨ deleteVertex R c x y ∨ deleteVertex R c y x)}.ncard + 1 =
    {d | (∀ x, x ≠ d → R x d ∨ R d x) ∧
      (∀ x y, R d x → R d y → x = y ∨ R x y ∨ R y x)}.ncard :=
  ncard_sub_eq _ c hc _ (fun d => ⟨tc_of_delete hc d, fun h => tc_delete d.2 h⟩)

theorem tc_card_delete_not {V : Type} [Finite V] {R : V → V → Prop} {r : V}
    (hr : ¬ ((∀ x, x ≠ r → R x r ∨ R r x) ∧ (∀ x y, R r x → R r y → x = y ∨ R x y ∨ R y x))) :
    {d | (∀ x, x ≠ d → R x d ∨ R d x) ∧
      (∀ x y, R d x → R d y → x = y ∨ R x y ∨ R y x)}.ncard ≤
    {d : {x : V // x ≠ r} | (∀ x, x ≠ d → deleteVertex R r x d ∨ deleteVertex R r d x) ∧
      (∀ x y, deleteVertex R r d x → deleteVertex R r d y →
        x = y ∨ deleteVertex R r x y ∨ deleteVertex R r y x)}.ncard :=
  ncard_sub_le _ r hr _ (fun d h => tc_delete d.2 h)

theorem tc_greatest {V : Type} {R : V → V → Prop} (tr : ∀ x y z, R x y → R y z → R x z)
    (irr : ∀ x, ¬ R x x) {t : V} (ht : ∀ x, x ≠ t → R x t) :
    (∀ x, x ≠ t → R x t ∨ R t x) ∧ (∀ x y, R t x → R t y → x = y ∨ R x y ∨ R y x) := by
  refine ⟨fun x hx => Or.inl (ht x hx), fun x y hx _ => ?_⟩
  have hxt : x ≠ t := fun h => irr t (by rw [h] at hx; exact hx)
  exact absurd (tr _ _ _ hx (ht x hxt)) (irr t)

theorem exists_minimal_in {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    (tr : ∀ x y z, R x y → R y z → R x z) (irr : ∀ x, ¬ R x x) (S : Finset V)
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ z ∈ S, ¬ R z m := by
  classical
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image
    (fun m => (Finset.univ.filter (fun y => R y m)).card) hS
  refine ⟨m, hm, fun z hz hzm => ?_⟩
  have hle := hmin z hz
  have hlt : (Finset.univ.filter (fun y => R y z)).card <
      (Finset.univ.filter (fun y => R y m)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨z, by simp [hzm], by simp [irr z]⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact tr _ _ _ hy hzm
  omega

theorem swap_iso {V : Type} [DecidableEq V] {R : V → V → Prop}
    (tr : ∀ x y z, R x y → R y z → R x z) (irr : ∀ x, ¬ R x x) {c c' : V}
    (hc : ∀ x, x ≠ c → R x c ∨ R c x) (hc' : ∀ x, x ≠ c' → R x c' ∨ R c' x)
    (hcc : R c c') (hbtw : ∀ z, R c z → ¬ R z c') :
    Isomorphic (deleteVertex R c) (deleteVertex R c') := by
  have key : ∀ z, z ≠ c → z ≠ c' → (R z c ↔ R z c') ∧ (R c z ↔ R c' z) := by
    intro z hzc hzc'
    rcases hc z hzc with h | h
    · refine ⟨⟨fun _ => tr _ _ _ h hcc, fun _ => h⟩, ⟨fun h' => (irr _ (tr _ _ _ h h')).elim,
        fun h' => (irr _ (tr _ _ _ hcc (tr _ _ _ h' h))).elim⟩⟩
    · have hn : ¬ R z c' := hbtw z h
      have hcz : R c' z := (hc' z hzc').resolve_left hn
      refine ⟨⟨fun h' => (irr _ (tr _ _ _ h h')).elim, fun h' => (hn h').elim⟩,
        ⟨fun _ => hcz, fun _ => h⟩⟩
  refine ⟨(Equiv.swap c c').subtypeEquiv (fun x => ?_), fun u v => ?_⟩
  · rw [Ne, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  · show R u.val v.val ↔ R (Equiv.swap c c' u.val) (Equiv.swap c c' v.val)
    have hu := u.2
    have hv := v.2
    by_cases hu' : u.val = c'
    · by_cases hv' : v.val = c'
      · rw [hu', hv', Equiv.swap_apply_right]
        exact ⟨fun h => (irr _ h).elim, fun h => (irr _ h).elim⟩
      · rw [hu', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv hv']
        exact (key v.val hv hv').2.symm
    · by_cases hv' : v.val = c'
      · rw [hv', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hu hu']
        exact (key u.val hu hu').1.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hu hu', Equiv.swap_apply_of_ne_of_ne hv hv']

theorem chain_iso {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    (tr : ∀ x y z, R x y → R y z → R x z) (irr : ∀ x, ¬ R x x) {t : V}
    (ht : ∀ x, x ≠ t → R x t) :
    ∀ (m : ℕ) (c : V), {x | R c x}.ncard = m →
      (∀ x, x ≠ c → R x c ∨ R c x) → (∀ x y, R c x → R c y → x = y ∨ R x y ∨ R y x) →
      Isomorphic (deleteVertex R c) (deleteVertex R t) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c hm hc1 hc2
    by_cases hup : ∃ x, R c x
    · obtain ⟨a, ha⟩ := hup
      obtain ⟨c', hc'S, hmin⟩ := exists_minimal_in tr irr
        (Finset.univ.filter (fun x => R c x)) ⟨a, by simp [ha]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'S hmin
      have hc'1 : ∀ x, x ≠ c' → R x c' ∨ R c' x := by
        intro x hx
        by_cases hxc : x = c
        · rw [hxc]
          exact Or.inl hc'S
        · rcases hc1 x hxc with h | h
          · exact Or.inl (tr _ _ _ h hc'S)
          · rcases hc2 x c' h hc'S with h' | h' | h'
            · exact absurd h' hx
            · exact Or.inl h'
            · exact Or.inr h'
      have hc'2 : ∀ x y, R c' x → R c' y → x = y ∨ R x y ∨ R y x :=
        fun x y hx hy => hc2 x y (tr _ _ _ hc'S hx) (tr _ _ _ hc'S hy)
      have hlt : {x | R c' x}.ncard < m := by
        rw [← hm]
        have hsub : {x | R c' x} ⊆ {x | R c x} := fun x hx => tr _ _ _ hc'S hx
        exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).2 ⟨c', hc'S, irr c'⟩)
          (Set.toFinite _)
      exact iso_trans (swap_iso tr irr hc1 hc'1 hc'S hmin) (ih _ hlt c' rfl hc'1 hc'2)
    · push_neg at hup
      have hct : c = t := by
        by_contra h
        exact hup t (ht c h)
      subst hct
      exact ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem greatest_of_deck {n : ℕ} (hn : 4 ≤ n) {A B : Fin n → Fin n → Prop}
    (trB : ∀ x y z, B x y → B y z → B x z) (irrB : ∀ x, ¬ B x x)
    (hd : HaveSameDeck A B) (t : Fin n) (ht : ∀ x, x ≠ t → A x t) :
    ∃ s, ∀ y, y ≠ s → B y s := by
  obtain ⟨σ, hσ⟩ := hd
  have cardB : ∀ w, Isomorphic (deleteVertex A (σ.symm w)) (deleteVertex B w) := by
    intro w
    have h := hσ (σ.symm w)
    rwa [Equiv.apply_symm_apply] at h
  have only : ∀ v, (¬ ∃ c : {x : Fin n // x ≠ v}, ∀ y, y ≠ c → deleteVertex A v y c) →
      v = t := by
    intro v hv
    by_contra hvt
    exact hv ⟨⟨t, fun h => hvt h.symm⟩, fun y hy => ht y.val (fun h => hy (Subtype.ext h))⟩
  by_contra hno
  push_neg at hno
  obtain ⟨m1, -, max1⟩ := exists_maximal trB irrB (⟨0, by omega⟩ : Fin n)
  obtain ⟨x, hx1, hx2⟩ := hno m1
  obtain ⟨m2, hm2, max2⟩ := exists_maximal trB irrB x
  have h12 : m1 ≠ m2 := by
    rintro rfl
    rcases hm2 with rfl | h
    · exact hx1 rfl
    · exact hx2 h
  have lack : ∀ w, w ≠ m1 → w ≠ m2 →
      ¬ ∃ c : {x : Fin n // x ≠ w}, ∀ y, y ≠ c → deleteVertex B w y c := by
    rintro w hw1 hw2 ⟨c, hc⟩
    have e1 : m1 = c.val := by
      by_contra h
      exact max1 _ (hc ⟨m1, hw1.symm⟩ (fun h' => h (congrArg Subtype.val h')))
    have e2 : m2 = c.val := by
      by_contra h
      exact max2 _ (hc ⟨m2, hw2.symm⟩ (fun h' => h (congrArg Subtype.val h')))
    exact h12 (e1.trans e2.symm)
  have tA : ∀ w, w ≠ m1 → w ≠ m2 → σ.symm w = t := by
    intro w hw1 hw2
    apply only
    intro hc
    exact lack w hw1 hw2 (greatest_iso (cardB w) hc)
  obtain ⟨w1, w2, h1, h2, h3, h4, h5⟩ : ∃ w1 w2 : Fin n,
      w1 ≠ m1 ∧ w1 ≠ m2 ∧ w2 ≠ m1 ∧ w2 ≠ m2 ∧ w1 ≠ w2 := by
    have hc : 1 < (({m1, m2} : Finset (Fin n))ᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_two (a := m1) (b := m2)
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
    exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hab⟩
  exact h5 (σ.symm.injective ((tA w1 h1 h2).trans (tA w2 h3 h4).symm))

/-- A strict order on at least four points with a greatest element is determined by
its deck among strict orders. -/
theorem top_general {n : ℕ} (hn : 4 ≤ n) {A B : Fin n → Fin n → Prop}
    (trA : ∀ x y z, A x y → A y z → A x z) (irrA : ∀ x, ¬ A x x)
    (trB : ∀ x y z, B x y → B y z → B x z) (irrB : ∀ x, ¬ B x x)
    (hd : HaveSameDeck A B) (t : Fin n) (ht : ∀ x, x ≠ t → A x t) :
    Isomorphic A B := by
  obtain ⟨s, hs⟩ := greatest_of_deck hn trB irrB hd t ht
  obtain ⟨σ, hσ⟩ := hd
  have cardB : ∀ w, Isomorphic (deleteVertex A (σ.symm w)) (deleteVertex B w) := by
    intro w
    have h := hσ (σ.symm w)
    rwa [Equiv.apply_symm_apply] at h
  have tA := tc_greatest trA irrA ht
  have tB := tc_greatest trB irrB hs
  have eq_t := tc_card_delete tA
  have eq_s := tc_card_delete tB
  have iso_t := tc_iso (hσ t)
  have iso_s := tc_iso (cardB s)
  have hw : (∀ x, x ≠ σ t → B x (σ t) ∨ B (σ t) x) ∧
      (∀ x y, B (σ t) x → B (σ t) y → x = y ∨ B x y ∨ B y x) := by
    by_contra hw
    have le_w := tc_card_delete_not hw
    by_cases hv : (∀ x, x ≠ σ.symm s → A x (σ.symm s) ∨ A (σ.symm s) x) ∧
        (∀ x y, A (σ.symm s) x → A (σ.symm s) y → x = y ∨ A x y ∨ A y x)
    · have eq_v := tc_card_delete hv
      omega
    · have le_v := tc_card_delete_not hv
      omega
  have h1 : Isomorphic (deleteVertex B (σ t)) (deleteVertex B s) :=
    chain_iso trB irrB hs _ (σ t) rfl hw.1 hw.2
  refine extend_top ht ?_ hs ?_ (iso_trans (hσ t) h1)
  · intro x hx
    have hxt : x ≠ t := fun h => irrA t (by rw [h] at hx; exact hx)
    exact irrA t (trA _ _ _ hx (ht x hxt))
  · intro y hy
    have hys : y ≠ s := fun h => irrB s (by rw [h] at hy; exact hy)
    exact irrB s (trB _ _ _ hy (hs y hys))

theorem bottom_general {n : ℕ} (hn : 4 ≤ n) {A B : Fin n → Fin n → Prop}
    (trA : ∀ x y z, A x y → A y z → A x z) (irrA : ∀ x, ¬ A x x)
    (trB : ∀ x y z, B x y → B y z → B x z) (irrB : ∀ x, ¬ B x x)
    (hd : HaveSameDeck A B) (b : Fin n) (hb : ∀ x, x ≠ b → A b x) :
    Isomorphic A B := by
  have hd' : HaveSameDeck (fun x y => A y x) (fun x y => B y x) := by
    obtain ⟨σ, hσ⟩ := hd
    refine ⟨σ, fun v => ?_⟩
    obtain ⟨e, he⟩ := hσ v
    exact ⟨e, fun u w => he w u⟩
  obtain ⟨e, he⟩ := top_general hn (A := fun x y => A y x) (B := fun x y => B y x)
    (fun x y z h1 h2 => trA _ _ _ h2 h1) irrA (fun x y z h1 h2 => trB _ _ _ h2 h1) irrB
    hd' b hb
  exact ⟨e, fun u v => he v u⟩

theorem uniform_walk {V : Type} {R : V → V → Prop} (tr : ∀ x y z, R x y → R y z → R x z)
    (a w : V)
    (hw : ¬ (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a w) :
    ∀ x y, (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Walk x y →
      (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a x →
      (R w x → R w y) ∧ (R x w → R y w) := by
  intro x y p
  induction p with
  | nil => exact fun _ => ⟨id, id⟩
  | @cons x z y hadj _ ih =>
    intro hax
    have haz := hax.trans hadj.reachable
    have hxz : ¬ R x z ∧ ¬ R z x := by
      have h := (SimpleGraph.fromRel_adj _ x z).1 hadj
      rcases h.2 with h' | h'
      · exact h'
      · exact ⟨h'.2, h'.1⟩
    have hzw : z ≠ w := fun h => hw (by rw [← h]; exact haz)
    have hcomp : R w z ∨ R z w := by
      by_contra hc
      apply hw
      exact haz.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ z w).2
        ⟨hzw, Or.inl ⟨fun h => hc (Or.inr h), fun h => hc (Or.inl h)⟩⟩))
    have step : (R w x → R w z) ∧ (R x w → R z w) :=
      ⟨fun h => hcomp.resolve_right (fun h' => hxz.2 (tr _ _ _ h' h)),
        fun h => hcomp.resolve_left (fun h' => hxz.1 (tr _ _ _ h h'))⟩
    obtain ⟨i1, i2⟩ := ih haz
    exact ⟨fun h => i1 (step.1 h), fun h => i2 (step.2 h)⟩

theorem series_of_unreach {V : Type} {R : V → V → Prop}
    (tr : ∀ x y z, R x y → R y z → R x z) (irr : ∀ x, ¬ R x x) (a w0 : V)
    (h0 : ¬ (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a w0) :
    ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, R u w := by
  have refl : (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a a :=
    SimpleGraph.Reachable.refl a
  have dich : ∀ w, ¬ (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a w →
      (∀ k, (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a k → R w k) ∨
      (∀ k, (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a k → R k w) := by
    intro w hw
    have hwa : a ≠ w := fun h => hw (by rw [← h])
    have hcomp : R w a ∨ R a w := by
      by_contra hc
      exact hw (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ a w).2
        ⟨hwa, Or.inl ⟨fun h => hc (Or.inr h), fun h => hc (Or.inl h)⟩⟩))
    rcases hcomp with h | h
    · left
      intro k hk
      obtain ⟨p⟩ := hk
      exact (uniform_walk tr a w hw a k p refl).1 h
    · right
      intro k hk
      obtain ⟨p⟩ := hk
      exact (uniform_walk tr a w hw a k p refl).2 h
  by_cases hU : ∃ u, ¬ (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a u ∧
      ∀ k, (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a k → R k u
  · obtain ⟨u, hu1, hu2⟩ := hU
    refine ⟨{x | (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a x ∨
      ∀ k, (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a k → R x k},
      ⟨a, Or.inl refl⟩, ⟨u, ?_⟩, ?_⟩
    · rintro (h | h)
      · exact hu1 h
      · exact irr _ (tr _ _ _ (h a refl) (hu2 a refl))
    · intro s hs x hx
      simp only [Set.mem_setOf_eq, not_or] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have hxU := (dich x hx1).resolve_left hx2
      rcases hs with hs | hs
      · exact hxU s hs
      · exact tr _ _ _ (hs a refl) (hxU a refl)
  · push_neg at hU
    refine ⟨{x | ¬ (SimpleGraph.fromRel (fun x y => ¬ R x y ∧ ¬ R y x)).Reachable a x},
      ⟨w0, h0⟩, ⟨a, fun h => h refl⟩, ?_⟩
    intro s hs x hx
    simp only [Set.mem_setOf_eq, not_not] at hx
    rcases dich s hs with h | h
    · exact h x hx
    · obtain ⟨k, hk1, hk2⟩ := hU s hs
      exact absurd (h k hk1) hk2

theorem series_iso {V W : Type} {P : V → V → Prop} {Q : W → W → Prop} (h : Isomorphic P Q)
    (hP : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, P u w) :
    ∃ S : Set W, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, Q u w := by
  obtain ⟨e, he⟩ := h
  obtain ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩ := hP
  refine ⟨{w | e.symm w ∈ S}, ⟨e s, by simpa using hs⟩, ⟨e t, by simpa using ht⟩, ?_⟩
  intro u hu w hw
  have := (he (e.symm u) (e.symm w)).1 (hS _ hu _ hw)
  simpa using this

theorem series_delete {V : Type} {A : V → V → Prop}
    (nt : ∀ t, ∃ x, x ≠ t ∧ ¬ A x t) (nb : ∀ b, ∃ x, x ≠ b ∧ ¬ A b x)
    (hA : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, A u w) (v : V) :
    ∃ S : Set {x : V // x ≠ v}, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ w ∉ S, deleteVertex A v u w := by
  obtain ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩ := hA
  have h1 : ∃ x ∈ S, x ≠ v := by
    by_contra hc
    push_neg at hc
    obtain ⟨x, hxv, hx⟩ := nb v
    have hvS : v ∈ S := by rw [← hc s hs]; exact hs
    have hxS : x ∉ S := fun h => hxv (hc x h)
    exact hx (hS v hvS x hxS)
  have h2 : ∃ x ∉ S, x ≠ v := by
    by_contra hc
    push_neg at hc
    obtain ⟨x, hxv, hx⟩ := nt v
    have hvS : v ∉ S := by rw [← hc t ht]; exact ht
    have hxS : x ∈ S := by
      by_contra h
      exact hxv (hc x h)
    exact hx (hS x hxS v hvS)
  obtain ⟨x, hx, hxv⟩ := h1
  obtain ⟨y, hy, hyv⟩ := h2
  exact ⟨{p | p.val ∈ S}, ⟨⟨x, hxv⟩, hx⟩, ⟨⟨y, hyv⟩, hy⟩,
    fun u hu w hw => hS u.val hu w.val hw⟩

/-- Being an ordinal sum is read from the deck for orders without greatest or least
element. -/
theorem series_of_sameDeck {n : ℕ} (hn : 2 ≤ n) {A B : Fin n → Fin n → Prop}
    (trB : ∀ x y z, B x y → B y z → B x z) (irrB : ∀ x, ¬ B x x)
    (nt : ∀ t, ∃ x, x ≠ t ∧ ¬ A x t) (nb : ∀ b, ∃ x, x ≠ b ∧ ¬ A b x)
    (hd : HaveSameDeck A B)
    (hA : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, A u w) :
    ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, B u w := by
  by_contra hB
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hconn : (SimpleGraph.fromRel (fun x y => ¬ B x y ∧ ¬ B y x)).Connected := by
    refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, inferInstance⟩
    by_contra hne
    exact hB (series_of_unreach trB irrB u v hne)
  obtain ⟨w, hw⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨f, cards⟩ := hd
  have hcard := cards (f.symm w)
  rw [f.apply_symm_apply] at hcard
  obtain ⟨S, hS1, hS2, hS⟩ := series_iso hcard (series_delete nt nb hA _)
  exact not_weaklyDisconnected_delete hw ⟨S, hS1, hS2, fun u hu x hx =>
    ⟨fun h => h.1 (hS u hu x hx), fun h => h.2 (hS u hu x hx)⟩⟩

/-- Series case: weakly connected orders as in the step, neither with a greatest nor
with a least element, both ordinal sums (some proper nonempty `S` lies wholly below its
complement). -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ x y z, (¬ A x y ∧ ¬ A y x) ∧ (¬ A y z ∧ ¬ A z y) ∧ (A x z ∨ A z x)) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    (∀ t, ∃ x, x ≠ t ∧ ¬ A x t) → (∀ b, ∃ x, x ≠ b ∧ ¬ A b x) →
    (∀ t, ∃ x, x ≠ t ∧ ¬ B x t) → (∀ b, ∃ x, x ≠ b ∧ ¬ B b x) →
    (∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, A u w) →
    (∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, B u w) →
    HaveSameDeck A B → Isomorphic A B

/-- Prime case: weakly connected orders as in the step, neither with a greatest nor with
a least element, neither an ordinal sum. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ x y z, (¬ A x y ∧ ¬ A y x) ∧ (¬ A y z ∧ ¬ A z y) ∧ (A x z ∨ A z x)) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    (∀ t, ∃ x, x ≠ t ∧ ¬ A x t) → (∀ b, ∃ x, x ≠ b ∧ ¬ A b x) →
    (∀ t, ∃ x, x ≠ t ∧ ¬ B x t) → (∀ b, ∃ x, x ≠ b ∧ ¬ B b x) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, A u w) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, B u w) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R2.H1 := by
  intro h1 h2 n hn A B ha hb ta tb ia ib forb hd
  have irrA : ∀ v, ¬ A v v := fun v => ha.irrefl.irrefl v
  have irrB : ∀ v, ¬ B v v := fun v => hb.irrefl.irrefl v
  by_cases dA : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u
  · exact disconnected_case (by omega) irrA ia hd dA
  have dB : ¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u := fun dB =>
    dA (weaklyDisconnected_of_sameDeck (by omega) irrB ib (deck_symm' hd) dB)
  by_cases top : ∃ t, ∀ x, x ≠ t → A x t
  · obtain ⟨t, ht⟩ := top
    exact top_general (by omega) ta irrA tb irrB hd t ht
  by_cases bot : ∃ b, ∀ x, x ≠ b → A b x
  · obtain ⟨b, hb'⟩ := bot
    exact bottom_general (by omega) ta irrA tb irrB hd b hb'
  by_cases topB : ∃ s, ∀ x, x ≠ s → B x s
  · obtain ⟨s, hs⟩ := topB
    exact iso_symm' (top_general (by omega) tb irrB ta irrA (deck_symm' hd) s hs)
  by_cases botB : ∃ b, ∀ x, x ≠ b → B b x
  · obtain ⟨b, hb'⟩ := botB
    exact iso_symm' (bottom_general (by omega) tb irrB ta irrA (deck_symm' hd) b hb')
  have nt : ∀ t, ∃ x, x ≠ t ∧ ¬ A x t := by
    intro t
    by_contra hc
    push_neg at hc
    exact top ⟨t, hc⟩
  have nb : ∀ b, ∃ x, x ≠ b ∧ ¬ A b x := by
    intro b
    by_contra hc
    push_neg at hc
    exact bot ⟨b, hc⟩
  have ntB : ∀ t, ∃ x, x ≠ t ∧ ¬ B x t := by
    intro t
    by_contra hc
    push_neg at hc
    exact topB ⟨t, hc⟩
  have nbB : ∀ b, ∃ x, x ≠ b ∧ ¬ B b x := by
    intro b
    by_contra hc
    push_neg at hc
    exact botB ⟨b, hc⟩
  by_cases ser : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, A u w
  · exact h1 n hn A B ha hb ta tb ia ib forb dA dB nt nb ntB nbB ser
      (series_of_sameDeck (by omega) tb irrB nt nb hd ser) hd
  · have serB : ¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
        ∀ u ∈ S, ∀ w ∉ S, B u w := fun hBs =>
      ser (series_of_sameDeck (by omega) ta irrA ntB nbB (deck_symm' hd) hBs)
    exact h2 n hn A B ha hb ta tb ia ib forb dA dB nt nb ntB nbB ser serB hd

end OMA.R_mo_105613_R2_H1_R2
