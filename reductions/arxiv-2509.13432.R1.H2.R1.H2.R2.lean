import OMAReductions.R_arxiv_2509_13432_R1_H2_R1
import Mathlib

/-!
# Selecting factors by their action on alternating components

Reduction of arxiv-2509.13432.R1.H2.R1.H2. Credit: @MattGaiser (xb2).
Inspired by @TheBeems's layer certificates on PR #247233, MattGaiser's
u3 and e142 desk notes, and @hjamet's six-block example.
All permutations used upstairs must lie in the group of the *same* pair.

Use the labels of whole cycles of X = A⁻¹ B. In the periodic case we
only ask for separation within layers, with no prescribed rows. In one
layer we give two further sufficient tests, involving even permutations
on a quotient and independent translations in a system of fibres.
-/

namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2
open OMA.S_arxiv_2509_13432
open Finset Equiv Function
open scoped Classical

private theorem index_family {V I : Type} [Nonempty V]
    (G : Subgroup (Perm V)) (P : I → Perm V)
    (hP : ∀ i, P i ∈ G) (sharp : ∀ x y, ∃! i, P i x = y) :
    ∃ R : V → Perm V, (∀ i, R i ∈ G) ∧ (∀ x y, ∃! i, R i x = y) ∧
      ∀ g ∈ Set.range P, g ∈ Set.range R := by
  let x : V := Classical.choice inferInstance
  let e := Equiv.ofBijective (fun i => P i x) ((bijective_iff_existsUnique _).mpr (sharp x))
  refine ⟨fun i => P (e.symm i), fun i => hP _, ?_, ?_⟩
  · intro a b
    exact (((bijective_iff_existsUnique (fun i => P i a)).mpr (sharp a)).comp
      e.symm.bijective).existsUnique b
  · rintro _ ⟨i,rfl⟩
    exact ⟨e i, by simp⟩

/-- Columns act on the target, so the resulting rows use the inverse column.
Only the cycle label needs to be controlled. -/
private theorem finish_columns {V I C : Type} [Nonempty V]
    (A B : Perm V) (G : Subgroup (Perm V)) (hA : A ∈ G) (hB : B ∈ G)
    (m : ℕ) (hm : 2 ≤ m) (s : V → C)
    (step : ∀ (i : Fin m) x, s (((A⁻¹ * B) ^ i.val) x) = s x)
    (orbit : ∀ x y, s y = s x → ∃! i : Fin m, ((A⁻¹ * B) ^ i.val) x = y)
    (g : I → Perm V) (hg : ∀ i, g i ∈ G)
    (cov : ∀ y, Bijective (fun i => s (g i y)))
    (h0 : 1 ∈ Set.range g) (h1 : A⁻¹ ∈ Set.range g) :
    ∃ R : V → Perm V, (∀ i, R i ∈ G) ∧ (∀ x y, ∃! i, R i x = y) ∧
      (1 : Perm V) ∈ Set.range R ∧ A ∈ Set.range R ∧ B ∈ Set.range R := by
  let X := A⁻¹ * B
  let P : I × Fin m → Perm V := fun z => (g z.1)⁻¹ * X ^ z.2.val
  have mem (z) : P z ∈ G :=
    G.mul_mem (G.inv_mem (hg _)) (G.pow_mem (G.mul_mem (G.inv_mem hA) hB) _)
  have test (z : I × Fin m) (x y) : P z x = y ↔ (X ^ z.2.val) x = g z.1 y := by
    change (g z.1).symm _ = y ↔ _
    exact (g z.1).symm_apply_eq
  have sharp (x y : V) : ∃! z, P z x = y := by
    obtain ⟨i,hi,ui⟩ := (cov y).existsUnique (s x)
    obtain ⟨k,hk,uk⟩ := orbit x (g i y) hi
    refine ⟨(i,k), (test _ _ _).mpr hk, ?_⟩
    rintro ⟨j,l⟩ h
    have eq : (X ^ l.val) x = g j y := (test _ _ _).mp h
    have ji : j = i := ui j ((congrArg s eq.symm).trans (step l x))
    subst j
    exact Prod.ext rfl (uk l eq)
  obtain ⟨R,hR,hs,hr⟩ := index_family G P mem sharp
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  refine ⟨R,hR,hs,hr _ ⟨(a,⟨0,by omega⟩),?_⟩,hr _ ⟨(b,⟨0,by omega⟩),?_⟩,
    hr _ ⟨(b,⟨1,by omega⟩),?_⟩⟩ <;> simp [P,X,ha,hb]

/-- Normalize one column, then translate all columns around the layer cycle. -/
private theorem layered {V : Type} [Nonempty V] (A B : Perm V)
    (G : Subgroup (Perm V)) (hA : A ∈ G) (hB : B ∈ G)
    (d r m : ℕ) (hd : 2 ≤ d) (hr : 0 < r) (hm : 2 ≤ m)
    (s : V → ZMod d × Fin r)
    (move : ∀ x, (s (A x)).1 = (s x).1 + 1)
    (step : ∀ (i : Fin m) x, s (((A⁻¹ * B) ^ i.val) x) = s x)
    (orbit : ∀ x y, s y = s x → ∃! i : Fin m, ((A⁻¹ * B) ^ i.val) x = y)
    (g : Fin r → Perm V) (hg : ∀ i, g i ∈ G)
    (stay : ∀ i y, (s (g i y)).1 = (s y).1)
    (sep : ∀ y, Injective (fun i => (s (g i y)).2)) :
    ∃ R : V → Perm V, (∀ i, R i ∈ G) ∧ (∀ x y, ∃! i, R i x = y) ∧
      (1 : Perm V) ∈ Set.range R ∧ A ∈ Set.range R ∧ B ∈ Set.range R := by
  have : NeZero d := ⟨by omega⟩
  let a : Fin r := ⟨0,hr⟩
  let f : ZMod d × Fin r → Perm V :=
    fun z => g z.2 * (g a)⁻¹ * (A⁻¹) ^ z.1.val
  have shift (n : ℕ) (x : V) : (s (((A⁻¹) ^ n) x)).1 = (s x).1 - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, Nat.cast_succ]
      have e := move (A⁻¹ (((A⁻¹) ^ n) x))
      rw [show A (A⁻¹ (((A⁻¹)^n) x)) = ((A⁻¹)^n) x from A.apply_symm_apply _] at e
      rw [ih] at e
      linear_combination -e
  have fst (z : ZMod d × Fin r) (x : V) : (s (f z x)).1 = (s x).1 - z.1 := by
    have e (y : V) : (s ((g a)⁻¹ y)).1 = (s y).1 := by
      simpa using (stay a ((g a)⁻¹ y)).symm
    simp only [f, Perm.mul_apply, stay, e, shift, ZMod.natCast_zmod_val]
  refine finish_columns A B G hA hB m hm s step orbit f
    (fun z => G.mul_mem (G.mul_mem (hg _) (G.inv_mem (hg _))) (G.pow_mem (G.inv_mem hA) _))
    ?_ ⟨(0,a),by simp [f]⟩ ⟨(1,a),?_⟩
  · intro y
    apply Finite.injective_iff_bijective.mp
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    have h := congrArg Prod.fst e
    simp only [fst, sub_right_inj] at h
    subst k
    exact Prod.ext rfl (sep ((g a)⁻¹ (((A⁻¹)^i.val) y)) (congrArg Prod.snd e))
  · have : Fact (1 < d) := ⟨hd⟩
    simp [f, ZMod.val_one]

-- Uses: #247367 (zepedroc). The following four Hall coloring lemmas are
-- from opg-wide-partition-conjecture.R1.H3, via @TheBeems's R1.H2.R1.H2.R1.
-- https://github.com/lefttosolve2/open-math-agents/blob/a547d3b9738ea5aa1d2b48e46300352ff21a9e03/proofs/opg-wide-partition-conjecture.R1.H3.lean#L15-L132
private theorem card_filter_endpoints {E A : Type} [Fintype E] (f : E → A) (S : Finset A) :
    (univ.filter fun e => f e ∈ S).card = ∑ a ∈ S, (univ.filter fun e => f e = a).card := by
  classical
  exact (sum_card_fiberwise_eq_card_filter univ S f).symm

private theorem sum_degree {E A : Type} [Fintype E] [Fintype A] (f : E → A) :
    (∑ a, (univ.filter fun e => f e = a).card) = Fintype.card E := by
  classical
  rw [← card_filter_endpoints]
  simp

private theorem removed_degree {E A : Type} [Fintype E] (f : E → A)
    (Q : Finset E) (e : A → E) (he : ∀ a, f (e a) = a)
    (hQ : ∀ x, x ∈ Q ↔ ∃ a, e a = x) (a : A) :
    (univ.filter fun x : {x : E // x ∉ Q} => f x.val = a).card = (univ.filter fun e => f e = a).card - 1 := by
  classical
  have hEq : ((univ.filter fun x => f x = a).erase (e a) : Finset E) =
      univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [mem_erase, mem_filter, mem_univ, true_and, hQ, not_exists]
    constructor
    · rintro ⟨hne, ha⟩
      refine ⟨fun b hb => hne ?_, ha⟩
      have hab : b = a := (he b).symm.trans ((congrArg f hb).trans ha)
      subst b
      exact hb.symm
    · rintro ⟨hn, ha⟩
      exact ⟨fun h => hn a h.symm, ha⟩
  let S : Finset {x : E // x ∉ Q} := univ.filter fun x => f x.val = a
  have himage : S.image Subtype.val = univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [S, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, hy, ha, rfl⟩
      exact ⟨hy, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨x, hx, ha, rfl⟩
  change S.card = (univ.filter fun e => f e = a).card - 1
  have hm : e a ∈ (univ.filter fun x => f x = a) :=
    mem_filter.mpr ⟨mem_univ _, he a⟩
  rw [← card_image_of_injective S Subtype.val_injective, himage, ← hEq, card_erase_of_mem hm]

-- A regular bipartite multigraph has a perfect matching by Hall's theorem.
-- Removing one chosen edge per vertex reduces the common degree by one.
private theorem regularColor {E A B : Type} [Fintype E] [Fintype A] [Fintype B]
    (l : E → A) (r : E → B) (d : ℕ)
    (hl : ∀ a, (univ.filter fun e => l e = a).card = d) (hr : ∀ b, (univ.filter fun e => r e = b).card = d) :
    ∃ c : E → Fin d, Function.Injective (fun e => (l e, c e)) ∧
      Function.Injective (fun e => (r e, c e)) := by
  classical
  induction d generalizing E with
  | zero =>
    have hcard : Fintype.card E = 0 := by rw [← sum_degree l]; simp [hl]
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  | succ d ih =>
    let rel (a : A) (b : B) : Prop := ∃ e, l e = a ∧ r e = b
    have hHall (S : Finset A) :
        S.card ≤ (univ.filter fun b => ∃ a ∈ S, rel a b).card := by
      let N : Finset B := univ.filter fun b => ∃ a ∈ S, rel a b
      have hsub : (univ.filter fun e => l e ∈ S) ⊆ (univ.filter fun e => r e ∈ N) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and, N] at he ⊢
        exact ⟨l e, he, e, rfl, rfl⟩
      have hcards := card_le_card hsub
      rw [card_filter_endpoints l S, card_filter_endpoints r N] at hcards
      simp only [hl, hr, sum_const, smul_eq_mul] at hcards
      exact Nat.le_of_mul_le_mul_right hcards (by omega)
    obtain ⟨g, hg, heg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hHall
    have hL : Fintype.card E = Fintype.card A * (d + 1) := by
      rw [← sum_degree l]; simp [hl]
    have hR : Fintype.card E = Fintype.card B * (d + 1) := by
      rw [← sum_degree r]; simp [hr]
    have hAB : Fintype.card A = Fintype.card B :=
      Nat.eq_of_mul_eq_mul_right (by omega) (hL.symm.trans hR)
    have hgs := hg.surjective_of_finite (Fintype.equivOfCardEq hAB)
    let eqv := Equiv.ofBijective g ⟨hg, hgs⟩
    choose edge hleft hright using heg
    let Q : Finset E := univ.image edge
    have hQ (e : E) : e ∈ Q ↔ ∃ a, edge a = e := by simp [Q]
    let edge' (b : B) := edge (eqv.symm b)
    have hright' (b : B) : r (edge' b) = b := by
      exact (hright (eqv.symm b)).trans (eqv.apply_symm_apply b)
    have hQ' (e : E) : e ∈ Q ↔ ∃ b, edge' b = e := by
      rw [hQ]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨eqv a, by simp [edge']⟩
      · rintro ⟨b, hb⟩
        exact ⟨eqv.symm b, hb⟩
    obtain ⟨c, hcL, hcR⟩ := ih
      (fun e : {e : E // e ∉ Q} => l e.val) (fun e : {e : E // e ∉ Q} => r e.val)
      (fun a => by rw [removed_degree l Q edge hleft hQ, hl]; omega)
      (fun b => by rw [removed_degree r Q edge' hright' hQ', hr]; omega)
    let color (e : E) : Fin (d + 1) := if he : e ∈ Q then 0 else (c ⟨e, he⟩).succ
    have hinj {D : Type} (f : E → D) (ed : D → E)
        (hf : ∀ a, f (ed a) = a)
        (hmem : ∀ x, x ∈ Q ↔ ∃ a, ed a = x)
        (hc : Function.Injective (fun e : {e : E // e ∉ Q} => (f e.val, c e))) :
        Function.Injective (fun e => (f e, color e)) := by
      intro x y heq
      obtain ⟨hxy, hcol⟩ := Prod.mk.inj heq
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
      · obtain ⟨a, rfl⟩ := (hmem x).mp hx
        obtain ⟨b, rfl⟩ := (hmem y).mp hy
        simpa [hf] using congrArg ed (show a = b by simpa [hf] using hxy)
      · have hv := congrArg Fin.val hcol
        simp [color, hx, hy] at hv
      · simp [color, hx, hy] at hcol
      · have hcc : c ⟨x, hx⟩ = c ⟨y, hy⟩ := Fin.succ_injective _ (by simpa [color, hx, hy] using hcol)
        exact congrArg Subtype.val (hc (Prod.ext hxy hcc))
    exact ⟨color, hinj l edge hleft hQ hcL, hinj r edge' hright' hQ' hcR⟩


/-- Color-coordinates for both endpoints of a regular multigraph. -/
private theorem two_charts {E C : Type} [Fintype E] [Fintype C]
    (s t : E → C) (b : ℕ)
    (hs : ∀ i, Nat.card {x // s x = i} = b)
    (ht : ∀ i, Nat.card {x // t x = i} = b) :
    ∃ u v : E ≃ C × Fin b, (∀ x, (u x).1 = s x) ∧
      (∀ x, (v x).1 = t x) ∧ ∀ x, (u x).2 = (v x).2 := by
  have deg (f : E → C) (h : ∀ i, Nat.card {x // f x = i} = b) (i : C) :
      (univ.filter fun x => f x = i).card = b := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using h i
  obtain ⟨c,hu,hv⟩ := regularColor s t b (deg s hs) (deg t ht)
  have card : Fintype.card E = Fintype.card (C × Fin b) := by
    rw [← sum_degree s, Fintype.card_prod]
    simp [deg s hs]
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hu,card⟩),
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hv,card⟩),
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Complete a prescribed derangement and the identity by decomposing the
complement into perfect matchings. -/
private theorem rectangle {C : Type} [Fintype C] (p : Perm C) (hp : ∀ x, p x ≠ x) :
    ∃ f : Fin (Fintype.card C - 2) → Perm C, ∀ x,
      Bijective (Sum.elim (fun i : Bool => if i then p x else x) (fun i => f i x)) := by
  let d := Fintype.card C - 2
  let E := {z : C × C // z.2 ≠ z.1 ∧ z.2 ≠ p z.1}
  let l : E → C := fun z => z.val.1
  let r : E → C := fun z => z.val.2
  have cnt (x y : C) (h : y ≠ x) :
      Nat.card {z : C // z ≠ x ∧ z ≠ y} = d := by
    have he : (univ.filter fun z : C => z ≠ x ∧ z ≠ y) = univ \ ({x,y} : Finset C) := by
      ext; simp
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,he,card_sdiff_of_subset (subset_univ _)]
    simp [d, h.symm]
  have hl (x : C) : Nat.card {z // l z = x} = d := by
    let e : {z // l z = x} ≃ {y : C // y ≠ x ∧ y ≠ p x} :=
      { toFun := fun z => ⟨r z.val, ⟨fun h => z.val.property.1 (h.trans z.property.symm),
          fun h => z.val.property.2 (h.trans (congrArg p z.property.symm))⟩⟩
        invFun := fun y => ⟨⟨(x,y.val), y.property⟩,rfl⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (cnt _ _ (hp x))
  have hr (y : C) : Nat.card {z // r z = y} = d := by
    let e : {z // r z = y} ≃ {x : C // x ≠ y ∧ x ≠ p.symm y} :=
      { toFun := fun z => ⟨l z.val, fun h => z.val.property.1 (z.property.trans h.symm),
          fun h => z.val.property.2 (z.property.trans (p.eq_symm_apply.mp h).symm)⟩
        invFun := fun x => ⟨⟨(x.val,y),Ne.symm x.property.1,
          fun h => x.property.2 (p.eq_symm_apply.mpr h.symm)⟩,rfl⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl z.property.symm))
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (cnt _ _ (fun h => hp y (p.eq_symm_apply.mp h.symm)))
  obtain ⟨u,v,hu,hv,hc⟩ := two_charts l r d hl hr
  let f (i : Fin d) (x : C) := r (u.symm (x,i))
  have left (x i) : l (u.symm (x,i)) = x := by rw [← hu,u.apply_symm_apply]
  have inj (i : Fin d) : Injective (f i) := by
    intro x y h
    have e : u.symm (x,i) = u.symm (y,i) := by
      apply v.injective
      apply Prod.ext
      · rwa [hv,hv]
      · rw [← hc,← hc,u.apply_symm_apply,u.apply_symm_apply]
    simpa using congrArg Prod.fst (u.symm.injective e)
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i)), ?_⟩
  intro x
  have miss (i : Fin d) : f i x ≠ x ∧ f i x ≠ p x := by
    have h : f i x ≠ l (u.symm (x,i)) ∧ f i x ≠ p (l (u.symm (x,i))) :=
      (u.symm (x,i)).property
    rwa [left] at h
  have bound : 2 ≤ Fintype.card C := by
    have h := card_le_univ ({x,p x} : Finset C)
    simpa [Ne.symm (hp x)] using h
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp; omega⟩
  rintro (a|i) (b|j) h
  · cases a <;> cases b
    · rfl
    · exact (hp x h.symm).elim
    · exact (hp x h).elim
    · rfl
  · exact (show False by cases a; exact (miss j).1 h.symm; exact (miss j).2 h.symm).elim
  · exact (show False by cases b; exact (miss i).1 h; exact (miss i).2 h).elim
  · have e : u.symm (x,i) = u.symm (x,j) :=
      Subtype.ext (Prod.ext ((left _ _).trans (left _ _).symm) h)
    exact congrArg Sum.inr (congrArg Prod.snd (u.symm.injective e))

/-- Each extra column can be made even by changing two entries of one label. -/
private theorem even_lift {Y C : Type} [Fintype Y] [DecidableEq Y]
    (s : Y → C) (a b : Y) (hne : a ≠ b) (he : s a = s b) (p : Perm Y) :
    ∃ g ∈ alternatingGroup Y, ∀ x, s (g x) = s (p x) := by
  rcases Int.units_eq_one_or (Perm.sign p) with h|h
  · exact ⟨p,Perm.mem_alternatingGroup.mpr h,fun _ => rfl⟩
  refine ⟨swap a b * p, Perm.mem_alternatingGroup.mpr ?_, ?_⟩
  · simp [Perm.sign_mul, Perm.sign_swap hne, h]
  · intro x
    rw [Perm.mul_apply]
    by_cases hx : p x = a
    · simp [hx,he]
    by_cases hy : p x = b
    · simp [hy,he]
    rw [swap_apply_of_ne_of_ne hx hy]

/-- Orthogonal colors make both label maps into coordinate charts with
a common second coordinate. Complete the two rows independently per color.
Only the new rows use the alternating group. -/
private theorem balanced {Y C : Type} [Fintype Y] [Fintype C] [DecidableEq Y] [Nonempty Y]
    (s t : Y → C) (b : ℕ) (hb : 2 ≤ b)
    (hs : ∀ i, Nat.card {x // s x = i} = b)
    (ht : ∀ i, Nat.card {x // t x = i} = b) (diff : ∀ y, t y ≠ s y) :
    ∃ w : Fin (Fintype.card C - 2) → Perm Y, (∀ i, w i ∈ alternatingGroup Y) ∧
      ∀ y, Bijective (Sum.elim (fun i : Bool => if i then t y else s y)
        (fun i => s (w i y))) := by
  obtain ⟨u,v,hu,hv,hc⟩ := two_charts s t b hs ht
  let f (j : Fin b) (x : C) := t (u.symm (x,j))
  have inj (j) : Injective (f j) := by
    intro x y h
    have eq : u.symm (x,j) = u.symm (y,j) := by
      apply v.injective
      apply Prod.ext
      · rwa [hv,hv]
      · rw [← hc,← hc,u.apply_symm_apply,u.apply_symm_apply]
    exact congrArg Prod.fst (u.symm.injective eq)
  let p (j) := Equiv.ofBijective (f j) (Finite.injective_iff_bijective.mp (inj j))
  have hp (j x) : p j x ≠ x := by
    have h := diff (u.symm (x,j))
    rw [← hu,u.apply_symm_apply] at h
    exact h
  choose R hR using fun j => rectangle (p j) (hp j)
  let D := Fin (Fintype.card C - 2)
  let perm (i : D) : Perm (C × Fin b) :=
    { toFun := fun z => (R z.2 i z.1,z.2)
      invFun := fun z => ((R z.2 i).symm z.1,z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  let x : C := s (Classical.choice inferInstance)
  let a := u.symm (x,⟨0,by omega⟩)
  let b' := u.symm (x,⟨1,by omega⟩)
  have hne : a ≠ b' := fun h => by
    have hh := congrArg (fun z : C × Fin b => z.2.val) (u.symm.injective h)
    exact Nat.zero_ne_one hh
  have he : s a = s b' := by simp only [← hu, a, b', u.apply_symm_apply]
  choose w hw heq using fun i => even_lift s a b' hne he ((u.trans (perm i)).trans u.symm)
  refine ⟨w,hw,?_⟩
  intro y
  have h : p (u y).2 (u y).1 = t y := by
    change t (u.symm ((u y).1,(u y).2)) = _
    simp
  have col (i) : s (w i y) = R (u y).2 i (u y).1 := by
    rw [heq, ← hu, Equiv.trans_apply,Equiv.trans_apply,u.apply_symm_apply]
    rfl
  have hh := hR (u y).2 (u y).1
  rw [h] at hh
  simpa only [hu y,col] using hh

/-- The quotient need not support independent permutations inside its fibres.
In fact only the displayed two label maps and the lifts are used. -/
private theorem quotient_pack {V Y C : Type} [Nonempty V] [Fintype C] [Fintype Y]
    [DecidableEq Y] (G : Subgroup (Perm V)) (A : Perm V) (hA : A ∈ G)
    (q : V → Y) (s t : Y → C) (b : ℕ) (hb : 2 ≤ b)
    (hs : ∀ i, Nat.card {x // s x = i} = b)
    (ht : ∀ i, Nat.card {x // t x = i} = b) (diff : ∀ y, t y ≠ s y)
    (ha : ∀ x, t (q x) = s (q (A⁻¹ x)))
    (lift : ∀ p ∈ alternatingGroup Y, ∃ g ∈ G, ∀ x, q (g x) = p (q x)) :
    ∃ g : Bool ⊕ Fin (Fintype.card C - 2) → Perm V, (∀ i, g i ∈ G) ∧
      (∀ y, Bijective (fun i => s (q (g i y)))) ∧ 1 ∈ Set.range g ∧ A⁻¹ ∈ Set.range g := by
  have : Nonempty Y := Nonempty.map q inferInstance
  obtain ⟨w,hw,he⟩ := balanced s t b hb hs ht diff
  choose k hk heq using fun i => lift (w i) (hw i)
  let g := Sum.elim (fun i : Bool => if i then A⁻¹ else 1) k
  refine ⟨g, ?_, ?_, ⟨Sum.inl false,rfl⟩,⟨Sum.inl true,rfl⟩⟩
  · rintro (i|i)
    · cases i
      · exact G.one_mem
      · exact G.inv_mem hA
    · exact hk i
  · intro y
    have e : (fun i => s (q (g i y))) = Sum.elim
        (fun i : Bool => if i then t (q y) else s (q y)) (fun i => s (w i (q y))) := by
      funext i
      rcases i with (i|i)
      · cases i
        · rfl
        · exact (ha y).symm
      · exact congrArg s (heq i y)
    rw [e]
    exact he _

/-- A different mechanism for imprimitive groups. No disjointness or even
distinctness is required of the projections of the prescriptions. Each
cell can be completed separately, since all displacement vectors lift. -/
private theorem sheets {V C D : Type} [Nonempty V] [AddGroup D]
    (G : Subgroup (Perm V)) (e : V ≃ C × D)
    (T : C → Perm C) (z : C) (hz : T z = 1)
    (grid : ∀ c, Bijective (fun i => T i c))
    (lift : ∀ i (v : C → D), ∃ g ∈ G, ∀ x,
      e (g x) = (T i (e x).1,(e x).2 + v (e x).1))
    (P : Fin 3 → Perm V) (hP : ∀ j, P j ∈ G)
    (tag : Fin 3 → D) (hi : Injective tag)
    (π : Fin 3 → Perm C) (δ : Fin 3 → C → D)
    (act : ∀ j x, e (P j x) = (π j (e x).1,(e x).2 + δ j (e x).1))
    (sep : ∀ c, Injective (fun j => (π j c, δ j c))) :
    ∃ R : V → Perm V, (∀ i, R i ∈ G) ∧ (∀ x y, ∃! i, R i x = y) ∧
      ∀ j, P j ∈ Set.range R := by
  let select (d : D) : Fin 3 :=
    if h : ∃ j, tag j = d then Classical.choose h else 0
  have sel (j) : select (tag j) = j := by
    unfold select
    split
    · rename_i h
      exact hi (Classical.choose_spec h)
    · exact False.elim (by apply ‹¬ ∃ k, tag k = tag j›; exact ⟨j,rfl⟩)
  have extend (c b : C) : ∃ w : Perm D, ∀ j, π j c = b → w (tag j) = δ j c := by
    let S := {j : Fin 3 // π j c = b}
    have hj : Injective (fun j : S => δ j.val c) := by
      intro j k h
      exact Subtype.ext (sep c (Prod.ext (j.property.trans k.property.symm) h))
    obtain ⟨w,hw⟩ := Perm.exists_extending_pair (fun j : S => tag j.val)
      (fun j : S => δ j.val c) (hi.comp Subtype.val_injective) hj
    exact ⟨w, fun j h => hw ⟨j,h⟩⟩
  choose w hw using extend
  let dest (d : D) (i : C) (c : C) := T i (π (select d) c)
  let dis (d : D) (i : C) (c : C) := w c (dest d i c) d
  have row (d : D) (i : C) : ∃ g ∈ G, ∀ x, e (g x) =
      (dest d i (e x).1, (e x).2 + dis d i (e x).1) := by
    let j := select d
    let v (b : C) := -δ j ((π j).symm b) + dis d i ((π j).symm b)
    obtain ⟨g,hg,he⟩ := lift i v
    refine ⟨g * P j, G.mul_mem hg (hP j), ?_⟩
    intro x
    rw [Perm.mul_apply,he,act]
    simp [v, dest, j, add_assoc]
  choose g hg he using row
  have sharp (x y : V) : ∃! k : D × C, g k.1 k.2 x = y := by
    let c := (e x).1
    let b := (e y).1
    let d := (w c b).symm (-(e x).2 + (e y).2)
    obtain ⟨i,hit,uniq⟩ := (grid (π (select d) c)).existsUnique b
    change dest d i c = b at hit
    refine ⟨(d,i), ?_, ?_⟩
    · apply e.injective
      rw [he]
      apply Prod.ext
      · exact hit
      · change (e x).2 + w c (dest d i c) d = (e y).2
        rw [hit]
        simp [d]
    · rintro ⟨a,l⟩ h
      have eq := (he a l x).symm.trans (congrArg e h)
      have fst : dest a l c = b := congrArg Prod.fst eq
      have snd : (e x).2 + w c (dest a l c) a = (e y).2 := congrArg Prod.snd eq
      rw [fst] at snd
      have ad : a = d := (w c b).eq_symm_apply.mpr (by rw [← snd]; simp)
      subst a
      exact Prod.ext rfl (uniq l fst)
  obtain ⟨R,hR,hs,hr⟩ := index_family G (fun k : D × C => g k.1 k.2)
    (fun _ => hg _ _) sharp
  refine ⟨R,hR,hs,fun j => hr _ ⟨(tag j,z),?_⟩⟩
  change g (tag j) z = P j
  ext x
  apply e.injective
  rw [he,act]
  simp only [dis,dest,sel,hz,Perm.one_apply,hw _ _ _ rfl]

/-- The choices are made in one factor group. Only labels, never individual
destinations in a cycle, have to separate. The grading can be chosen afresh,
for example using the maximum period. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ m k : ℕ, 2 ≤ m ∧ 0 < k ∧ ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1) →
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ d r m : ℕ, 2 ≤ d ∧ 0 < r ∧ 2 ≤ m ∧
      ∃ s : Fin n → ZMod d × Fin r,
        (∀ x, (s (F 0 x)).1 = (s x).1 + 1) ∧
        (let X := (F 0)⁻¹ * F 1
         (∀ (i : Fin m) x, s ((X ^ i.val) x) = s x) ∧
         (∀ x y, s y = s x → ∃! i : Fin m, (X ^ i.val) x = y) ∧
         ∃ g : Fin r → Perm (Fin n),
           (∀ i, g i ∈ Subgroup.closure (Set.range F)) ∧
           (∀ i y, (s (g i y)).1 = (s y).1) ∧
           ∀ y, Injective (fun i => (s (g i y)).2))

/-- Without a cyclic grading, select a pair by one of three certificates.
The first uses separated orbit labels. The second only asks for a large
action on a quotient refining the labels. The last uses free translations
over an unrestricted sharp set downstairs, with at least three sheets. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1) →
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      (let G := Subgroup.closure (Set.range F)
       let X := (F 0)⁻¹ * F 1
       (∃ r m : ℕ, 2 ≤ m ∧ ∃ s : Fin n → Fin r,
         (∀ (i : Fin m) x, s ((X ^ i.val) x) = s x) ∧
         (∀ x y, s y = s x → ∃! i : Fin m, (X ^ i.val) x = y) ∧
         ((∃ g : Fin r → Perm (Fin n), (∀ i, g i ∈ G) ∧
            (∀ y, Injective (fun i => s (g i y))) ∧
            1 ∈ Set.range g ∧ (F 0)⁻¹ ∈ Set.range g) ∨
          (∃ a b : ℕ, 2 ≤ b ∧ ∃ q : Fin n → Fin a, Surjective q ∧
            ∃ u v : Fin a → Fin r,
              (∀ x, u (q x) = s x) ∧ (∀ x, v (q x) = s ((F 0)⁻¹ x)) ∧
              (∀ i, Nat.card {y // u y = i} = b) ∧ (∀ i, Nat.card {y // v y = i} = b) ∧
              (∀ y, v y ≠ u y) ∧
              ∃ K : Subgroup (Perm (Fin a)),
                (alternatingGroup (Fin a) ≤ K ∨
                  (MulAction.IsPreprimitive K (Fin a) ∧ ∃ p ∈ K, Perm.IsThreeCycle p)) ∧
                (∀ p ∈ K, ∃ g ∈ G, ∀ x, q (g x) = p (q x))))) ∨
       (∃ k h : ℕ, 3 ≤ h ∧ ∃ e : Fin n ≃ Fin k × ZMod h,
         ∃ T : Fin k → Perm (Fin k), (1 : Perm (Fin k)) ∈ Set.range T ∧
          (∀ c, Bijective (fun i => T i c)) ∧
          (∀ i (v : Fin k → ZMod h), ∃ g ∈ G, ∀ x,
            e (g x) = (T i (e x).1,(e x).2 + v (e x).1)) ∧
          ∃ (π : Fin 3 → Perm (Fin k)) (δ : Fin 3 → Fin k → ZMod h),
            ∀ j x, e ((![1,F 0,F 1] : Fin 3 → Perm (Fin n)) j x) =
              (π j (e x).1,(e x).2 + δ j (e x).1)))

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1.H2 := by
  intro period aperiod n hn E loop conn vt deg noShift asym unaligned
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have gen (F : Fin 2 → Perm (Fin n)) (i) : F i ∈ Subgroup.closure (Set.range F) :=
    Subgroup.subset_closure ⟨i,rfl⟩
  by_cases h : ∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1
  · obtain ⟨F,valid,cov,d,r,m,hd,hr,hm,s,move,step,orbit,g,hg,stay,sep⟩ :=
      period n hn E loop conn vt deg noShift asym unaligned h
    exact ⟨F,valid,cov,layered _ _ _ (gen F 0) (gen F 1) d r m hd hr hm s
      move step orbit g hg stay sep⟩
  obtain ⟨F,valid,cov,witness⟩ := aperiod n hn E loop conn vt deg asym unaligned h
  refine ⟨F,valid,cov,?_⟩
  let G := Subgroup.closure (Set.range F)
  rcases witness with ⟨r,m,hm,s,step,orbit,pack⟩ | ⟨k,h',hh,e,T,⟨z,hz⟩,grid,lift,π,δ,act⟩
  · rcases pack with ⟨g,hg,sep,h0,h1⟩ | ⟨a,b,hb,q,_,u,v,hu,hv,su,sv,diff,K,hK,lift⟩
    · exact finish_columns _ _ G (gen F 0) (gen F 1) m hm s step orbit g hg
        (fun y => Finite.injective_iff_bijective.mp (sep y)) h0 h1
    · have big : alternatingGroup (Fin a) ≤ K := by
        rcases hK with hK|⟨prim,p,hp,h3⟩
        · exact hK
        · exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem prim h3 hp
      obtain ⟨g,hg,sep,h0,h1⟩ := quotient_pack G (F 0) (gen F 0) q u v b hb su sv diff
        (fun x => (hv x).trans (hu _).symm) (fun p hp => lift p (big hp))
      exact finish_columns _ _ G (gen F 0) (gen F 1) m hm s step orbit g hg
        (fun y => by simpa only [hu] using sep y) h0 h1
  · let P : Fin 3 → Perm (Fin n) := ![1,F 0,F 1]
    have hP (j) : P j ∈ G := by
      fin_cases j
      · exact G.one_mem
      · exact gen F 0
      · exact gen F 1
    have hi (x) : Injective (fun j => P j x) := by
      have nv (i) : F i x ≠ x := fun eq => loop x (by simpa only [eq] using valid x i)
      have ne : F 0 x ≠ F 1 x := by
        intro eq
        obtain ⟨_,_,uniq⟩ := cov x _ (valid x 1)
        exact (by decide : (0 : Fin 2) ≠ 1) ((uniq 0 eq).trans (uniq 1 rfl).symm)
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact (nv 0 he.symm).elim
      · exact (nv 1 he.symm).elim
      · exact (nv 0 he).elim
      · rfl
      · exact (ne he).elim
      · exact (nv 1 he).elim
      · exact (ne he.symm).elim
      · rfl
    have sep (c) : Injective (fun j => (π j c,δ j c)) := by
      intro i j hij
      obtain ⟨a,b⟩ := Prod.mk.inj hij
      apply hi (e.symm (c,0))
      apply e.injective
      change e ((![1,F 0,F 1] : Fin 3 → Perm (Fin n)) i _) =
        e ((![1,F 0,F 1] : Fin 3 → Perm (Fin n)) j _)
      rw [act,act,e.apply_symm_apply]
      exact Prod.ext a (congrArg (fun z : ZMod h' => 0 + z) b)
    have : NeZero h' := ⟨by omega⟩
    let tag (j : Fin 3) : ZMod h' := j.val
    have ht : Injective tag := by
      intro i j he
      exact Fin.ext (by simpa [tag,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val < h' by omega),
         Nat.mod_eq_of_lt (show j.val < h' by omega)] using congrArg ZMod.val he)
    obtain ⟨R,hR,hs,inc⟩ := sheets G e T z hz grid lift P hP tag ht π δ act sep
    exact ⟨R,hR,hs,inc 0,inc 1,inc 2⟩

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2
