import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H2

open OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1

private def canonRels {n : ℕ} (p : Fin n → Fin (n + 1)) (c : Fin n → Fin (n + 1) × Bool) :
    Set (FreeGroup (Fin (n + 1))) :=
  Set.range (fun i : Fin n =>
    FreeGroup.of (p i) * FreeGroup.mk [c i] * (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹)

section GraphLemmas

private def adjS {V E : Type} (p q : E → V) (S : Finset E) (x y : V) : Prop :=
  ∃ i ∈ S, p i = x ∧ q i = y

private def compSetoid {V E : Type} (p q : E → V) (S : Finset E) : Setoid V where
  r := Relation.EqvGen (adjS p q S)
  iseqv := Relation.EqvGen.is_equivalence _

private lemma card_le_card_quot_add_card {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (p q : E → V) (S : Finset E) :
    letI := Classical.decRel (compSetoid p q S).r
    Fintype.card V ≤ Fintype.card (Quotient (compSetoid p q S)) + S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.card_empty, add_zero]
    have hbij : Function.Bijective (Quotient.mk (compSetoid p q ∅)) := by
      refine ⟨fun a b hab => ?_, Quotient.exists_rep⟩
      have hrel : Relation.EqvGen (adjS p q ∅) a b := Quotient.exact hab
      clear hab
      induction hrel with
      | rel _ _ h => rcases h with ⟨i, hi, _⟩; exact absurd hi (Finset.notMem_empty i)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact le_of_eq (Fintype.card_of_bijective hbij)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    let Q₁ := Quotient (compSetoid p q S)
    let Q₂ := Quotient (compSetoid p q (insert i S))
    let f : Q₁ → Q₂ := Quotient.lift (Quotient.mk (compSetoid p q (insert i S))) (by
      intro a b hab
      apply Quotient.sound
      induction hab with
      | rel x y h =>
        rcases h with ⟨j, hj, h1, h2⟩
        exact .rel x y ⟨j, Finset.mem_insert_of_mem hj, h1, h2⟩
      | refl x => exact .refl x
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2)
    let b₀ : Q₁ := Quotient.mk (compSetoid p q S) (q i)
    let g : Q₁ → Option Q₂ := fun x => if x = b₀ then none else some (f x)
    have hg_inj : Function.Injective g := by
      intro x y hxy
      by_cases hx : x = b₀ <;> by_cases hy : y = b₀
      · rw [hx, hy]
      · simp [g, hx, hy] at hxy
      · simp [g, hx, hy] at hxy
      · simp only [g, hx, hy, ↓reduceIte, Option.some.injEq] at hxy
        refine Quotient.inductionOn₂ x y (fun u v huv hux huy => ?_) hxy hx hy
        have hrel : Relation.EqvGen (adjS p q (insert i S)) u v := Quotient.exact huv
        let C : V → Prop := fun z =>
          Relation.EqvGen (adjS p q S) z (p i) ∨ Relation.EqvGen (adjS p q S) z (q i)
        have hchar : ∀ a b, Relation.EqvGen (adjS p q (insert i S)) a b →
            Relation.EqvGen (adjS p q S) a b ∨ (C a ∧ C b) := by
          intro a b hab
          induction hab with
          | rel x y h =>
            rcases h with ⟨j, hj, rfl, rfl⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact Or.inr ⟨Or.inl (.refl _), Or.inr (.refl _)⟩
            · exact Or.inl (.rel _ _ ⟨j, hjS, rfl, rfl⟩)
          | refl x => exact Or.inl (.refl x)
          | symm x y _ ih =>
            rcases ih with h | ⟨h1, h2⟩
            · exact Or.inl (.symm _ _ h)
            · exact Or.inr ⟨h2, h1⟩
          | trans x y z _ _ ih1 ih2 =>
            rcases ih1 with h1 | ⟨h1a, h1b⟩
            · rcases ih2 with h2 | ⟨h2a, h2b⟩
              · exact Or.inl (.trans _ _ _ h1 h2)
              · refine Or.inr ⟨?_, h2b⟩
                rcases h2a with hy | hy
                · exact Or.inl (.trans _ _ _ h1 hy)
                · exact Or.inr (.trans _ _ _ h1 hy)
            · rcases ih2 with h2 | ⟨h2a, h2b⟩
              · refine Or.inr ⟨h1a, ?_⟩
                rcases h1b with hy | hy
                · exact Or.inl (.trans _ _ _ (.symm _ _ h2) hy)
                · exact Or.inr (.trans _ _ _ (.symm _ _ h2) hy)
              · exact Or.inr ⟨h1a, h2b⟩
        rcases hchar u v hrel with hS | ⟨huC, hvC⟩
        · exact Quotient.sound hS
        · have huP : Relation.EqvGen (adjS p q S) u (p i) := by
            rcases huC with h | h
            · exact h
            · exact absurd (Quotient.sound h) hux
          have hvP : Relation.EqvGen (adjS p q S) v (p i) := by
            rcases hvC with h | h
            · exact h
            · exact absurd (Quotient.sound h) huy
          exact Quotient.sound (.trans _ _ _ huP (.symm _ _ hvP))
    have hcardQ : Fintype.card Q₁ ≤ Fintype.card Q₂ + 1 := by
      have h := Fintype.card_le_of_injective g hg_inj
      simpa only [Fintype.card_option] using h
    have hih : Fintype.card V ≤ Fintype.card Q₁ + S.card := by
      convert ih
    have hres : Fintype.card V ≤ Fintype.card Q₂ + (S.card + 1) := by omega
    convert hres

private lemma ne_of_tree_edge {V E : Type} [Fintype V] [Fintype E]
    (p q : E → V) (r : V)
    (hcard : Fintype.card V = Fintype.card E + 1)
    (hconn : ∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v)
    (i₀ : E) : p i₀ ≠ q i₀ := by
  classical
  intro heq
  let S : Finset E := Finset.univ.erase i₀
  have hS_conn : ∀ v, Relation.EqvGen (adjS p q S) r v := by
    have hmap : ∀ x y, Relation.EqvGen (fun a b => ∃ i, p i = a ∧ q i = b) x y →
        Relation.EqvGen (adjS p q S) x y := by
      intro x y hxy
      induction hxy with
      | rel a b h =>
        rcases h with ⟨j, rfl, rfl⟩
        by_cases hj : j = i₀
        · subst hj; rw [heq]; exact .refl _
        · exact .rel _ _ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl, rfl⟩
      | refl a => exact .refl a
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    exact fun v => hmap r v (hconn v)
  have hQ_le : Fintype.card (Quotient (compSetoid p q S)) ≤ 1 := by
    have hsub : Subsingleton (Quotient (compSetoid p q S)) := by
      constructor
      intro a b
      refine Quotient.inductionOn₂ a b fun u v => ?_
      exact Quotient.sound (.trans _ _ _ (.symm _ _ (hS_conn u)) (hS_conn v))
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hle : Fintype.card V ≤ Fintype.card (Quotient (compSetoid p q S)) + S.card := by
    convert card_le_card_quot_add_card p q S
  have hScard : S.card + 1 = Fintype.card E := by
    have h := Finset.card_erase_add_one (Finset.mem_univ i₀)
    simpa only [S, Finset.card_univ] using h
  omega

private lemma exists_crossing_edge {V E : Type} (p q : E → V) (r : V)
    (hconn : ∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v)
    (A : Finset V) (hr : r ∈ A) (v₀ : V) (hv₀ : v₀ ∉ A) :
    ∃ i : E, (p i ∈ A ∧ q i ∉ A) ∨ (q i ∈ A ∧ p i ∉ A) := by
  by_contra hno
  push Not at hno
  have hstay : ∀ x y, Relation.EqvGen (fun a b => ∃ i, p i = a ∧ q i = b) x y → (x ∈ A ↔ y ∈ A) := by
    intro x y hxy
    induction hxy with
    | rel a b h =>
      rcases h with ⟨i, rfl, rfl⟩
      have hi := hno i
      tauto
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hv₀ ((hstay r v₀ (hconn v₀)).mp hr)

private lemma build_rooted_order {V E : Type} [Fintype V] [Fintype E]
    (p q : E → V) (r : V)
    (hcard : Fintype.card V = Fintype.card E + 1)
    (hconn : ∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v) :
    ∃ (ord : Fin (Fintype.card E + 1) ≃ V) (eOrd : Fin (Fintype.card E) ≃ E)
      (p' : Fin (Fintype.card E) → Fin (Fintype.card E + 1)) (dir : Fin (Fintype.card E) → Bool),
      (∀ i, p' i ≤ i.castSucc) ∧
      (∀ i, if dir i then p (eOrd i) = ord (p' i) ∧ q (eOrd i) = ord i.succ
            else p (eOrd i) = ord i.succ ∧ q (eOrd i) = ord (p' i)) := by
  classical
  let m := Fintype.card E
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ (verts : Fin (k + 1) ↪ V) (edges : Fin k ↪ E)
        (par : Fin k → Fin (k + 1)) (dir : Fin k → Bool),
        verts 0 = r ∧
        (∀ i : Fin k, par i ≤ i.castSucc) ∧
        (∀ i : Fin k,
          if dir i then p (edges i) = verts (par i) ∧ q (edges i) = verts i.succ
          else p (edges i) = verts i.succ ∧ q (edges i) = verts (par i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨fun _ => r, fun a b _ => by fin_cases a; fin_cases b; rfl⟩,
        ⟨Fin.elim0, fun a => Fin.elim0 a⟩, Fin.elim0, Fin.elim0, rfl,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨verts, edges, par, dir, h0, hpar, hedge⟩ := ih (Nat.le_of_succ_le hk)
      let A : Finset V := Finset.univ.image verts
      have hAcard : A.card = k + 1 := by
        rw [Finset.card_image_of_injective _ verts.injective, Finset.card_univ, Fintype.card_fin]
      have hlt : A.card < Fintype.card V := by omega
      have hnotuniv : A ≠ Finset.univ := by
        intro heq
        rw [heq, Finset.card_univ] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ A := by
        by_contra hall
        push Not at hall
        apply hnotuniv
        ext x
        simp [hall x]
      have hrA : r ∈ A := by
        rw [← h0]
        exact Finset.mem_image_of_mem verts (Finset.mem_univ 0)
      obtain ⟨eNew, heNew⟩ := exists_crossing_edge p q r hconn A hrA v₀ hv₀
      have heNew_fresh : ∀ j : Fin k, edges j ≠ eNew := by
        intro j hj
        have hjp : p (edges j) ∈ A := by
          have h := hedge j
          cases hdj : dir j <;> simp only [hdj, Bool.false_eq_true, ↓reduceIte] at h
          · rw [h.1]; exact Finset.mem_image_of_mem verts (Finset.mem_univ _)
          · rw [h.1]; exact Finset.mem_image_of_mem verts (Finset.mem_univ _)
        have hjq : q (edges j) ∈ A := by
          have h := hedge j
          cases hdj : dir j <;> simp only [hdj, Bool.false_eq_true, ↓reduceIte] at h
          · rw [h.2]; exact Finset.mem_image_of_mem verts (Finset.mem_univ _)
          · rw [h.2]; exact Finset.mem_image_of_mem verts (Finset.mem_univ _)
        rw [hj] at hjp hjq
        rcases heNew with ⟨_, hqnot⟩ | ⟨_, hpnot⟩
        · exact hqnot hjq
        · exact hpnot hjp
      -- Extract the parent index in Fin (k + 1), new vertex outside A, and orientation
      have hpack : ∃ (uIdx : Fin (k + 1)) (vNew : V) (bNew : Bool),
          vNew ∉ A ∧
          (if bNew then p eNew = verts uIdx ∧ q eNew = vNew
           else p eNew = vNew ∧ q eNew = verts uIdx) := by
        rcases heNew with ⟨hpA, hqnot⟩ | ⟨hqA, hpnot⟩
        · obtain ⟨uIdx, _, hu⟩ := Finset.mem_image.mp hpA
          exact ⟨uIdx, q eNew, true, hqnot, by simp [hu]⟩
        · obtain ⟨uIdx, _, hu⟩ := Finset.mem_image.mp hqA
          exact ⟨uIdx, p eNew, false, hpnot, by simp [hu]⟩
      obtain ⟨uIdx, vNew, bNew, hvNew_notA, hbNew⟩ := hpack
      let verts' : Fin (k + 2) → V := Fin.snoc verts vNew
      have hverts'_inj : Function.Injective verts' := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [verts', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exfalso
          exact hvNew_notA (hab ▸ Finset.mem_image_of_mem verts (Finset.mem_univ b'))
        · simp only [verts', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exfalso
          exact hvNew_notA (hab.symm ▸ Finset.mem_image_of_mem verts (Finset.mem_univ a'))
        · simp only [verts', Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (verts.injective hab)
      let edges' : Fin (k + 1) → E := Fin.snoc edges eNew
      have hedges'_inj : Function.Injective edges' := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [edges', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (heNew_fresh b')
        · simp only [edges', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab (heNew_fresh a')
        · simp only [edges', Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (edges.injective hab)
      let par' : Fin (k + 1) → Fin (k + 2) :=
        Fin.snoc (fun j => (par j).castSucc) uIdx.castSucc
      let dir' : Fin (k + 1) → Bool := Fin.snoc dir bNew
      refine ⟨⟨verts', hverts'_inj⟩, ⟨edges', hedges'_inj⟩, par', dir', ?_, ?_, ?_⟩
      · change verts' (0 : Fin (k + 1)).castSucc = r
        simp [verts', h0]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [par', Fin.snoc_last]
          exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last uIdx)
        · simp only [par', Fin.snoc_castSucc]
          exact Fin.castSucc_le_castSucc_iff.mpr (hpar j)
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.Embedding.coeFn_mk, edges', dir', par', verts',
            Fin.snoc_last, Fin.succ_last, Fin.snoc_castSucc]
          exact hbNew
        · simp only [Function.Embedding.coeFn_mk, edges', dir', par', verts',
            Fin.snoc_castSucc, Fin.succ_castSucc]
          exact hedge j
  obtain ⟨verts, edges, par, dir, _, hpar, hedge⟩ := hstep m le_rfl
  have hverts_bij : Function.Bijective verts :=
    (Fintype.bijective_iff_injective_and_card verts).mpr
      ⟨verts.injective, by rw [Fintype.card_fin]; exact hcard.symm⟩
  have hedges_bij : Function.Bijective edges :=
    (Fintype.bijective_iff_injective_and_card edges).mpr
      ⟨edges.injective, by rw [Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective verts hverts_bij, Equiv.ofBijective edges hedges_bij,
    par, dir, hpar, hedge⟩

end GraphLemmas

section GroupReduction

private def wRel {V E : Type} (p q : E → V) (w : E → List (V × Bool)) : Set (FreeGroup V) :=
  Set.range (fun i =>
    FreeGroup.of (p i) * FreeGroup.mk (w i) * (FreeGroup.mk (w i) * FreeGroup.of (q i))⁻¹)

private lemma mk_single_eq {V : Type} (c : V) (b : Bool) :
    FreeGroup.mk [(c, b)] = if b then FreeGroup.of c else (FreeGroup.of c)⁻¹ := by
  cases b <;> rfl

private lemma of_eq_of_degenerate {V E : Type} (p q : E → V) (w : E → List (V × Bool)) (i₀ : E)
    (hdeg : w i₀ = [] ∨ (∃ b, w i₀ = [(p i₀, b)]) ∨ (∃ b, w i₀ = [(q i₀, b)])) :
    PresentedGroup.of (rels := wRel p q w) (p i₀) =
      PresentedGroup.of (rels := wRel p q w) (q i₀) := by
  have hone : PresentedGroup.mk (wRel p q w)
      (FreeGroup.of (p i₀) * FreeGroup.mk (w i₀) *
        (FreeGroup.mk (w i₀) * FreeGroup.of (q i₀))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i₀, rfl⟩)
  have heq : PresentedGroup.of (rels := wRel p q w) (p i₀) *
      PresentedGroup.mk (wRel p q w) (FreeGroup.mk (w i₀)) =
      PresentedGroup.mk (wRel p q w) (FreeGroup.mk (w i₀)) *
      PresentedGroup.of (rels := wRel p q w) (q i₀) := by
    rw [map_mul, map_inv, map_mul, map_mul] at hone
    exact mul_inv_eq_one.mp hone
  rcases hdeg with h0 | ⟨b, hp⟩ | ⟨b, hq⟩
  · rw [h0] at heq
    have h1 : FreeGroup.mk ([] : List (V × Bool)) = 1 := rfl
    rw [h1, map_one, mul_one, one_mul] at heq
    exact heq
  · rw [hp, mk_single_eq] at heq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv] at heq
      change PresentedGroup.of (rels := wRel p q w) (p i₀) *
          (PresentedGroup.of (rels := wRel p q w) (p i₀))⁻¹ =
        (PresentedGroup.of (rels := wRel p q w) (p i₀))⁻¹ *
          PresentedGroup.of (rels := wRel p q w) (q i₀) at heq
      rw [mul_inv_cancel] at heq
      exact inv_mul_eq_one.mp heq.symm
    · simp only [↓reduceIte] at heq
      exact mul_left_cancel heq
  · rw [hq, mk_single_eq] at heq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv] at heq
      change PresentedGroup.of (rels := wRel p q w) (p i₀) *
          (PresentedGroup.of (rels := wRel p q w) (q i₀))⁻¹ =
        (PresentedGroup.of (rels := wRel p q w) (q i₀))⁻¹ *
          PresentedGroup.of (rels := wRel p q w) (q i₀) at heq
      rw [inv_mul_cancel] at heq
      exact mul_inv_eq_one.mp heq
    · simp only [↓reduceIte] at heq
      exact mul_right_cancel heq

private lemma map_word_lift {V W : Type} (f : V → W) (l : List (V × Bool)) :
    FreeGroup.lift (fun v => FreeGroup.of (f v)) (FreeGroup.mk l) =
      FreeGroup.mk (l.map (fun x => (f x.1, x.2))) := by
  induction l with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (V × Bool)) = 1 := rfl
    have h2 : FreeGroup.mk ([] : List (W × Bool)) = 1 := rfl
    simp only [List.map_nil, h1, h2, map_one]
  | cons a l ih =>
    rcases a with ⟨v, b⟩
    have hcons : FreeGroup.mk ((v, b) :: l) = FreeGroup.mk [(v, b)] * FreeGroup.mk l := rfl
    have hcons' : FreeGroup.mk ((f v, b) :: l.map (fun x => (f x.1, x.2))) =
        FreeGroup.mk [(f v, b)] * FreeGroup.mk (l.map (fun x => (f x.1, x.2))) := rfl
    rw [List.map_cons, hcons, hcons', map_mul, ih, mk_single_eq, mk_single_eq]
    cases b <;> simp

private lemma contract_step {V E : Type} [Fintype V] [Fintype E]
    (p q : E → V) (w : E → List (V × Bool)) (r : V)
    (hcard : Fintype.card V = Fintype.card E + 1)
    (hconn : ∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v)
    (hlen : ∀ i, (w i).length ≤ 1)
    (i₀ : E)
    (hdeg : w i₀ = [] ∨ (∃ b, w i₀ = [(p i₀, b)]) ∨ (∃ b, w i₀ = [(q i₀, b)])) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E')
      (p' q' : E' → V') (w' : E' → List (V' × Bool)) (r' : V'),
      Fintype.card E' < Fintype.card E ∧
      Fintype.card V' = Fintype.card E' + 1 ∧
      (∀ v, Relation.EqvGen (fun x y => ∃ i, p' i = x ∧ q' i = y) r' v) ∧
      (∀ i, (w' i).length ≤ 1) ∧
      ∃ φ : PresentedGroup (wRel p q w) →* PresentedGroup (wRel p' q' w'), Function.Injective φ := by
  classical
  have hpq : p i₀ ≠ q i₀ := ne_of_tree_edge p q r hcard hconn i₀
  let V' := {v : V // v ≠ q i₀}
  let E' := {i : E // i ≠ i₀}
  let f : V → V' := fun v => if hv : v = q i₀ then ⟨p i₀, hpq⟩ else ⟨v, hv⟩
  let p' : E' → V' := fun i => f (p i.1)
  let q' : E' → V' := fun i => f (q i.1)
  let w' : E' → List (V' × Bool) := fun i => (w i.1).map (fun x => (f x.1, x.2))
  have hf_pq : f (p i₀) = f (q i₀) := by
    simp only [f, hpq, ↓reduceDIte]
  have hcardV' : Fintype.card V' + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v = q i₀)
    have h2 : Fintype.card {v : V // v = q i₀} = 1 := Fintype.card_subtype_eq (q i₀)
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨q i₀⟩
    change Fintype.card {v : V // ¬ v = q i₀} + 1 = Fintype.card V
    omega
  have hcardE' : Fintype.card E' + 1 = Fintype.card E := by
    have h1 := Fintype.card_subtype_compl (fun i : E => i = i₀)
    have h2 : Fintype.card {i : E // i = i₀} = 1 := Fintype.card_subtype_eq i₀
    have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨i₀⟩
    change Fintype.card {i : E // ¬ i = i₀} + 1 = Fintype.card E
    omega
  have hconn' : ∀ v : V', Relation.EqvGen (fun x y => ∃ i : E', p' i = x ∧ q' i = y) (f r) v := by
    intro v
    have hmap : ∀ x y : V, Relation.EqvGen (fun a b => ∃ i : E, p i = a ∧ q i = b) x y →
        Relation.EqvGen (fun a b => ∃ i : E', p' i = a ∧ q' i = b) (f x) (f y) := by
      intro x y hxy
      induction hxy with
      | rel a b h =>
        rcases h with ⟨i, rfl, rfl⟩
        by_cases hi : i = i₀
        · subst hi; rw [hf_pq]; exact .refl _
        · exact .rel _ _ ⟨⟨i, hi⟩, rfl, rfl⟩
      | refl x => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    have hfv : f v.1 = v := by
      simp only [f, v.2, ↓reduceDIte]
      rfl
    rw [← hfv]
    exact hmap r v.1 (hconn v.1)
  have hrel_fwd : ∀ x ∈ wRel p q w,
      FreeGroup.lift (fun v => PresentedGroup.of (rels := wRel p' q' w') (f v)) x = 1 := by
    rintro x ⟨i, rfl⟩
    have hcomp : FreeGroup.lift (fun v => PresentedGroup.of (rels := wRel p' q' w') (f v)) =
        (PresentedGroup.mk (wRel p' q' w')).comp (FreeGroup.lift (fun v => FreeGroup.of (f v))) := by
      apply FreeGroup.ext_hom
      intro v
      simp [PresentedGroup.of]
    rw [hcomp, MonoidHom.comp_apply]
    by_cases hi : i = i₀
    · subst hi
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, map_word_lift]
      rcases hdeg with h0 | ⟨b, hp⟩ | ⟨b, hq⟩
      · have hnil : FreeGroup.mk ([] : List (V' × Bool)) = 1 := rfl
        rw [h0, List.map_nil, hnil, map_one, hf_pq]
        simp
      · simp only [hp, List.map_cons, List.map_nil, mk_single_eq, hf_pq]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, map_inv]
          rw [mul_inv_cancel, inv_mul_cancel, mul_inv_cancel]
        · simp only [↓reduceIte, mul_inv_cancel]
      · simp only [hq, List.map_cons, List.map_nil, mk_single_eq, hf_pq]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, map_inv]
          rw [mul_inv_cancel, inv_mul_cancel, mul_inv_cancel]
        · simp only [↓reduceIte, mul_inv_cancel]
    · have hrew : FreeGroup.lift (fun v => FreeGroup.of (f v))
          (FreeGroup.of (p i) * FreeGroup.mk (w i) *
            (FreeGroup.mk (w i) * FreeGroup.of (q i))⁻¹) =
          FreeGroup.of (p' ⟨i, hi⟩) * FreeGroup.mk (w' ⟨i, hi⟩) *
            (FreeGroup.mk (w' ⟨i, hi⟩) * FreeGroup.of (q' ⟨i, hi⟩))⁻¹ := by
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of, map_word_lift, p', q', w']
      rw [hrew]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨⟨i, hi⟩, rfl⟩)
  let φ : PresentedGroup (wRel p q w) →* PresentedGroup (wRel p' q' w') :=
    PresentedGroup.toGroup hrel_fwd
  have hof_eq : PresentedGroup.of (rels := wRel p q w) (p i₀) =
      PresentedGroup.of (rels := wRel p q w) (q i₀) :=
    of_eq_of_degenerate p q w i₀ hdeg
  have hof_f : ∀ v : V, PresentedGroup.of (rels := wRel p q w) (f v).1 =
      PresentedGroup.of (rels := wRel p q w) v := by
    intro v
    by_cases hv : v = q i₀
    · subst hv; simp only [f, ↓reduceDIte]; exact hof_eq
    · simp only [f, hv, ↓reduceDIte]
  have hrel_bwd : ∀ x ∈ wRel p' q' w',
      FreeGroup.lift (fun v : V' => PresentedGroup.of (rels := wRel p q w) v.1) x = 1 := by
    rintro x ⟨⟨i, hi⟩, rfl⟩
    have hword : FreeGroup.lift (fun v : V' => PresentedGroup.of (rels := wRel p q w) v.1)
        (FreeGroup.mk (w' ⟨i, hi⟩)) =
        PresentedGroup.mk (wRel p q w) (FreeGroup.mk (w i)) := by
      have hlist : ∀ l : List (V × Bool),
          FreeGroup.lift (fun v : V' => PresentedGroup.of (rels := wRel p q w) v.1)
            (FreeGroup.mk (l.map (fun x => (f x.1, x.2)))) =
          PresentedGroup.mk (wRel p q w) (FreeGroup.mk l) := by
        intro l
        induction l with
        | nil =>
          have h1 : FreeGroup.mk ([] : List (V' × Bool)) = 1 := rfl
          have h2 : FreeGroup.mk ([] : List (V × Bool)) = 1 := rfl
          change FreeGroup.lift (fun v : V' => PresentedGroup.of (rels := wRel p q w) v.1)
              (FreeGroup.mk []) =
            PresentedGroup.mk (wRel p q w) (FreeGroup.mk [])
          rw [h1, h2, map_one, map_one]
        | cons a l ihl =>
          rcases a with ⟨v, b⟩
          have h1 : FreeGroup.mk ((f v, b) :: l.map (fun x => (f x.1, x.2))) =
              FreeGroup.mk [(f v, b)] * FreeGroup.mk (l.map (fun x => (f x.1, x.2))) := rfl
          have h2 : FreeGroup.mk ((v, b) :: l) = FreeGroup.mk [(v, b)] * FreeGroup.mk l := rfl
          rw [List.map_cons, h1, h2, map_mul, map_mul, ihl, mk_single_eq, mk_single_eq]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, FreeGroup.lift_apply_of]
            change (PresentedGroup.of (rels := wRel p q w) (f v).1)⁻¹ * _ =
              (PresentedGroup.of (rels := wRel p q w) v)⁻¹ * _
            rw [hof_f v]
          · simp only [↓reduceIte, FreeGroup.lift_apply_of]
            change PresentedGroup.of (rels := wRel p q w) (f v).1 * _ =
              PresentedGroup.of (rels := wRel p q w) v * _
            rw [hof_f v]
      exact hlist (w i)
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, p', q', hof_f, hword]
    have hone : PresentedGroup.mk (wRel p q w)
        (FreeGroup.of (p i) * FreeGroup.mk (w i) *
          (FreeGroup.mk (w i) * FreeGroup.of (q i))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    simpa only [map_mul, map_inv, PresentedGroup.of] using hone
  let ψ : PresentedGroup (wRel p' q' w') →* PresentedGroup (wRel p q w) :=
    PresentedGroup.toGroup hrel_bwd
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H u =>
      change ψ (φ (PresentedGroup.mk (wRel p q w) u)) = PresentedGroup.mk (wRel p q w) u
      induction u using FreeGroup.induction_on with
      | C1 => simp
      | of v =>
        change ψ (φ (PresentedGroup.of v)) = PresentedGroup.of v
        rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, hof_f]
      | inv_of v =>
        change ψ (φ ((PresentedGroup.of v)⁻¹)) = (PresentedGroup.of v)⁻¹
        rw [map_inv, map_inv, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, hof_f]
      | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  exact ⟨V', E', inferInstance, inferInstance, p', q', w', f r,
    by omega, by omega, hconn', fun i => by simp [w', hlen i.1], φ, hleft.injective⟩

private lemma reduce_by_card : ∀ (m : ℕ) {V E : Type} [Fintype V] [Fintype E]
    (p q : E → V) (w : E → List (V × Bool)) (r : V),
    Fintype.card E = m →
    Fintype.card V = Fintype.card E + 1 →
    (∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v) →
    (∀ i, (w i).length ≤ 1) →
    (∃ φ : PresentedGroup (wRel p q w) →* FreeGroup (Fin 1), Function.Injective φ) ∨
    ∃ (n : ℕ) (p' : Fin n → Fin (n + 1)) (c : Fin n → Fin (n + 1) × Bool),
      2 ≤ n ∧
      (∀ i, p' i ≤ i.castSucc) ∧
      (∀ i, (c i).1 ≠ p' i ∧ (c i).1 ≠ i.succ) ∧
      ∃ φ : PresentedGroup (wRel p q w) →* PresentedGroup (canonRels p' c), Function.Injective φ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ p q w r hm hcard hconn hlen
    classical
    by_cases hm0 : m = 0
    · left
      have hcardV : Fintype.card V = 1 := by omega
      have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcardV)
      have hrel1 : ∀ x ∈ wRel p q w, FreeGroup.lift (fun _ : V => FreeGroup.of (0 : Fin 1)) x = 1 := by
        rintro x ⟨i, rfl⟩
        have hE0 : Fintype.card E = 0 := by omega
        exact Fin.elim0 ((Fintype.equivFinOfCardEq hE0) i)
      let φ : PresentedGroup (wRel p q w) →* FreeGroup (Fin 1) := PresentedGroup.toGroup hrel1
      let ψ : FreeGroup (Fin 1) →* PresentedGroup (wRel p q w) :=
        FreeGroup.lift (fun _ => PresentedGroup.of (rels := wRel p q w) r)
      have hleft : Function.LeftInverse ψ φ := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H u =>
          change ψ (φ (PresentedGroup.mk (wRel p q w) u)) = PresentedGroup.mk (wRel p q w) u
          induction u using FreeGroup.induction_on with
          | C1 => simp
          | of v =>
            change ψ (φ (PresentedGroup.of v)) = PresentedGroup.of v
            rw [PresentedGroup.toGroup.of]
            simp [ψ, Subsingleton.elim v r]
          | inv_of v =>
            change ψ (φ ((PresentedGroup.of v)⁻¹)) = (PresentedGroup.of v)⁻¹
            rw [map_inv, map_inv, PresentedGroup.toGroup.of]
            simp [ψ, Subsingleton.elim v r]
          | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
      exact ⟨φ, hleft.injective⟩
    · by_cases hdeg : ∃ i₀ : E, w i₀ = [] ∨ (∃ b, w i₀ = [(p i₀, b)]) ∨ (∃ b, w i₀ = [(q i₀, b)])
      · obtain ⟨i₀, hi₀⟩ := hdeg
        obtain ⟨V', E', _, _, p', q', w', r', hlt, hcard', hconn', hlen', φ₁, hφ₁⟩ :=
          contract_step p q w r hcard hconn hlen i₀ hi₀
        rcases ih (Fintype.card E') (by omega) p' q' w' r' rfl hcard' hconn' hlen' with
          ⟨φ₂, hφ₂⟩ | ⟨n, p'', c'', hn, hp'', hc'', φ₂, hφ₂⟩
        · exact Or.inl ⟨φ₂.comp φ₁, hφ₂.comp hφ₁⟩
        · exact Or.inr ⟨n, p'', c'', hn, hp'', hc'', φ₂.comp φ₁, hφ₂.comp hφ₁⟩
      · push Not at hdeg
        right
        -- Every edge has length 1 with conjugator avoiding both endpoints
        have hsingle : ∀ i : E, ∃ cb : V × Bool, w i = [cb] ∧ cb.1 ≠ p i ∧ cb.1 ≠ q i := by
          intro i
          have hdi := hdeg i
          have hli := hlen i
          cases hwi : w i with
          | nil => exact absurd hwi hdi.1
          | cons cb rest =>
            cases rest with
            | nil =>
              refine ⟨cb, rfl, ?_, ?_⟩
              · intro hp
                apply hdi.2.1 cb.2
                rw [hwi, ← hp]
              · intro hq
                apply hdi.2.2 cb.2
                rw [hwi, ← hq]
            | cons _ _ =>
              rw [hwi] at hli
              simp at hli
        choose cb hcb_eq hcb_ne_p hcb_ne_q using hsingle
        have hm2 : 2 ≤ Fintype.card E := by
          by_contra hlt2
          have hm1 : Fintype.card E = 1 := by omega
          have hV2 : Fintype.card V = 2 := by omega
          have i₀ : E := (Fintype.equivFinOfCardEq hm1).symm 0
          have hpq : p i₀ ≠ q i₀ := ne_of_tree_edge p q r hcard hconn i₀
          have hcov : ∀ v : V, v = p i₀ ∨ v = q i₀ := by
            intro v
            by_contra hne
            push Not at hne
            have h3 : ({v, p i₀, q i₀} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hpq]
              · simp [hne.1, hne.2]
            have hle : ({v, p i₀, q i₀} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            omega
          rcases hcov (cb i₀).1 with h | h
          · exact hcb_ne_p i₀ h
          · exact hcb_ne_q i₀ h
        obtain ⟨ord, eOrd, p', dir, hp', hedge⟩ := build_rooted_order p q r hcard hconn
        let n := Fintype.card E
        let c' : Fin n → Fin (n + 1) × Bool := fun i =>
          (ord.symm (cb (eOrd i)).1, if dir i then (cb (eOrd i)).2 else !(cb (eOrd i)).2)
        have hc' : ∀ i : Fin n, (c' i).1 ≠ p' i ∧ (c' i).1 ≠ i.succ := by
          intro i
          have h1 := hedge i
          have hne_p := hcb_ne_p (eOrd i)
          have hne_q := hcb_ne_q (eOrd i)
          cases hdi : dir i <;> simp only [hdi, Bool.false_eq_true, ↓reduceIte] at h1
          · refine ⟨fun h => hne_q ?_, fun h => hne_p ?_⟩
            · rw [h1.2]; exact (ord.symm_apply_eq).mp h
            · rw [h1.1]; exact (ord.symm_apply_eq).mp h
          · refine ⟨fun h => hne_p ?_, fun h => hne_q ?_⟩
            · rw [h1.1]; exact (ord.symm_apply_eq).mp h
            · rw [h1.2]; exact (ord.symm_apply_eq).mp h
        have hrel_fwd : ∀ x ∈ wRel p q w,
            FreeGroup.lift (fun v => PresentedGroup.of (rels := canonRels p' c') (ord.symm v)) x = 1 := by
          rintro x ⟨e, rfl⟩
          let i : Fin n := eOrd.symm e
          have he : eOrd i = e := eOrd.apply_symm_apply e
          have hone : PresentedGroup.mk (canonRels p' c')
              (FreeGroup.of (p' i) * FreeGroup.mk [c' i] *
                (FreeGroup.mk [c' i] * FreeGroup.of i.succ)⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
          have hcan : PresentedGroup.of (rels := canonRels p' c') (p' i) *
              PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [c' i]) =
              PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [c' i]) *
              PresentedGroup.of (rels := canonRels p' c') i.succ := by
            rw [map_mul, map_inv, map_mul, map_mul] at hone
            exact mul_inv_eq_one.mp hone
          have hwi : w e = [cb e] := hcb_eq e
          dsimp only
          rw [hwi, map_mul, map_inv, map_mul, map_mul, FreeGroup.lift_apply_of,
            FreeGroup.lift_apply_of, mk_single_eq]
          have h1 := hedge i
          rw [he] at h1
          cases hdi : dir i <;> simp only [hdi, Bool.false_eq_true, ↓reduceIte] at h1
          · -- dir i = false: p e = ord i.succ, q e = ord (p' i), c' i = (ord.symm (cb e).1, !(cb e).2)
            rw [h1.1, h1.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            have hcan' : PresentedGroup.of (rels := canonRels p' c') (p' i) *
                (PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)]))⁻¹ =
                (PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)]))⁻¹ *
                PresentedGroup.of (rels := canonRels p' c') i.succ := by
              have hci : FreeGroup.mk [c' i] = (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)])⁻¹ := by
                simp only [c', hdi, Bool.false_eq_true, ↓reduceIte, he, mk_single_eq]
                cases (cb e).2 <;> simp
              rw [hci, map_inv] at hcan
              exact hcan
            have hflip : PresentedGroup.of (rels := canonRels p' c') i.succ *
                PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)]) =
                PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)]) *
                PresentedGroup.of (rels := canonRels p' c') (p' i) := by
              let a := PresentedGroup.of (rels := canonRels p' c') (p' i)
              let b := PresentedGroup.of (rels := canonRels p' c') i.succ
              let u := PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)])
              change a * u⁻¹ = u⁻¹ * b at hcan'
              change b * u = u * a
              calc b * u = u * (u⁻¹ * b) * u := by rw [mul_inv_cancel_left]
                _ = u * (a * u⁻¹) * u := by rw [← hcan']
                _ = u * a := by rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
            have hlu : FreeGroup.lift (fun v => PresentedGroup.of (rels := canonRels p' c') (ord.symm v))
                (if (cb e).2 then FreeGroup.of (cb e).1 else (FreeGroup.of (cb e).1)⁻¹) =
                PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [(ord.symm (cb e).1, (cb e).2)]) := by
              rw [mk_single_eq]
              cases (cb e).2 <;> simp [PresentedGroup.of]
            rw [hlu]
            exact mul_inv_eq_one.mpr hflip
          · -- dir i = true: p e = ord (p' i), q e = ord i.succ, c' i = (ord.symm (cb e).1, (cb e).2)
            rw [h1.1, h1.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            have hlu : FreeGroup.lift (fun v => PresentedGroup.of (rels := canonRels p' c') (ord.symm v))
                (if (cb e).2 then FreeGroup.of (cb e).1 else (FreeGroup.of (cb e).1)⁻¹) =
                PresentedGroup.mk (canonRels p' c') (FreeGroup.mk [c' i]) := by
              simp only [c', hdi, ↓reduceIte, he, mk_single_eq]
              cases (cb e).2 <;> simp [PresentedGroup.of]
            rw [hlu]
            exact mul_inv_eq_one.mpr hcan
        let φ : PresentedGroup (wRel p q w) →* PresentedGroup (canonRels p' c') :=
          PresentedGroup.toGroup hrel_fwd
        have hrel_bwd : ∀ x ∈ canonRels p' c',
            FreeGroup.lift (fun k => PresentedGroup.of (rels := wRel p q w) (ord k)) x = 1 := by
          rintro x ⟨i, rfl⟩
          let e := eOrd i
          have hone : PresentedGroup.mk (wRel p q w)
              (FreeGroup.of (p e) * FreeGroup.mk (w e) *
                (FreeGroup.mk (w e) * FreeGroup.of (q e))⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨e, rfl⟩)
          have horig : PresentedGroup.of (rels := wRel p q w) (p e) *
              PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e]) =
              PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e]) *
              PresentedGroup.of (rels := wRel p q w) (q e) := by
            rw [hcb_eq e, map_mul, map_inv, map_mul, map_mul] at hone
            exact mul_inv_eq_one.mp hone
          have h1 := hedge i
          dsimp only
          rw [map_mul, map_inv, map_mul, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          cases hdi : dir i <;> simp only [hdi, Bool.false_eq_true, ↓reduceIte] at h1
          · rw [← h1.1, ← h1.2]
            have hlu : FreeGroup.lift (fun k => PresentedGroup.of (rels := wRel p q w) (ord k))
                (FreeGroup.mk [c' i]) =
                (PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e]))⁻¹ := by
              change FreeGroup.lift (fun k => PresentedGroup.of (rels := wRel p q w) (ord k))
                (FreeGroup.mk [(ord.symm (cb (eOrd i)).1, if dir i then (cb (eOrd i)).2 else !(cb (eOrd i)).2)]) =
                (PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb (eOrd i)]))⁻¹
              rcases cb (eOrd i) with ⟨cv, cb_b⟩
              simp only [hdi, Bool.false_eq_true, ↓reduceIte, mk_single_eq]
              cases cb_b <;> simp [PresentedGroup.of, FreeGroup.lift_apply_of]
            rw [hlu]
            have hflip : PresentedGroup.of (rels := wRel p q w) (q e) *
                (PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e]))⁻¹ =
                (PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e]))⁻¹ *
                PresentedGroup.of (rels := wRel p q w) (p e) := by
              let a := PresentedGroup.of (rels := wRel p q w) (p e)
              let b := PresentedGroup.of (rels := wRel p q w) (q e)
              let u := PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e])
              change a * u = u * b at horig
              change b * u⁻¹ = u⁻¹ * a
              calc b * u⁻¹ = u⁻¹ * (u * b) * u⁻¹ := by rw [inv_mul_cancel_left]
                _ = u⁻¹ * (a * u) * u⁻¹ := by rw [← horig]
                _ = u⁻¹ * a := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
            exact mul_inv_eq_one.mpr hflip
          · rw [← h1.1, ← h1.2]
            have hlu : FreeGroup.lift (fun k => PresentedGroup.of (rels := wRel p q w) (ord k))
                (FreeGroup.mk [c' i]) =
                PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb e]) := by
              change FreeGroup.lift (fun k => PresentedGroup.of (rels := wRel p q w) (ord k))
                (FreeGroup.mk [(ord.symm (cb (eOrd i)).1, if dir i then (cb (eOrd i)).2 else !(cb (eOrd i)).2)]) =
                PresentedGroup.mk (wRel p q w) (FreeGroup.mk [cb (eOrd i)])
              rcases cb (eOrd i) with ⟨cv, cb_b⟩
              simp only [hdi, ↓reduceIte, mk_single_eq]
              cases cb_b <;> simp [PresentedGroup.of, FreeGroup.lift_apply_of]
            rw [hlu]
            exact mul_inv_eq_one.mpr horig
        let ψ : PresentedGroup (canonRels p' c') →* PresentedGroup (wRel p q w) :=
          PresentedGroup.toGroup hrel_bwd
        have hleft : Function.LeftInverse ψ φ := by
          intro x
          induction x using QuotientGroup.induction_on with
          | H u =>
            change ψ (φ (PresentedGroup.mk (wRel p q w) u)) = PresentedGroup.mk (wRel p q w) u
            induction u using FreeGroup.induction_on with
            | C1 => simp
            | of v =>
              change ψ (φ (PresentedGroup.of v)) = PresentedGroup.of v
              rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, Equiv.apply_symm_apply]
            | inv_of v =>
              change ψ (φ ((PresentedGroup.of v)⁻¹)) = (PresentedGroup.of v)⁻¹
              rw [map_inv, map_inv, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of,
                Equiv.apply_symm_apply]
            | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
        exact ⟨n, p', c', hm2, hp', hc', φ, hleft.injective⟩

end GroupReduction

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V E _ _ p q w r hcard hconn hlen
  exact OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H2.reduce_by_card
    (Fintype.card E) p q w r rfl hcard hconn hlen
