import OMAReductions.R_wp_ryser_s_conjecture_R1_H2_R1

/-!
An intersecting family gives one equivalence relation on its edges per part.
Refine the relations as far as possible while still covering every pair.
In each block, the pairs covered only in that coordinate then cross every
nontrivial cut. A block is specified by its coordinate and any one of
its rows. A cover by blocks lifts through all such refinements.

A greedy estimate for intersecting subfamilies bounds the number of rows
left after deleting any collection of blocks. It uses vertices of degree
at least four, then at least three, and finally covers edges in pairs.
Taking no blocks gives 3 times the number of rows at least 8r - 9.
-/

namespace OMA.R_wp_ryser_s_conjecture_R1_H2_R1_H1_R1

open Finset
open OMA.R_wp_ryser_s_conjecture_R1_H2_R1

private theorem high_degree {V : Type} [DecidableEq V] {r d : ℕ}
    (H : Finset (Finset V)) (size : ∀ e ∈ H, e.card = r)
    (meet : ∀ e ∈ H, ∀ f ∈ H, ¬ Disjoint e f)
    (many : d * r + 1 < H.card) :
    ∃ v : V, d + 2 ≤ (H.filter (v ∈ ·)).card := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < H.card by omega)
  by_contra! h
  have sub : H.erase e ⊆ e.biUnion (fun v => (H.erase e).filter (v ∈ ·)) := by
    intro f hf
    obtain ⟨v,hv,hvf⟩ := not_disjoint_iff.mp (meet e he f (mem_erase.mp hf).2)
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hf,hvf⟩⟩
  have bound : (H.erase e).card ≤ d * r := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _v ∈ e, d := by
        apply sum_le_sum
        intro v hv
        have he' : e ∈ H.filter (v ∈ ·) := mem_filter.mpr ⟨he,hv⟩
        have eq : (H.erase e).filter (v ∈ ·) = (H.filter (v ∈ ·)).erase e := by
          ext f
          simp only [mem_filter, mem_erase, and_assoc]
        rw [eq, card_erase_of_mem he']
        have := h v
        omega
      _ = d * r := by simp [size e he, Nat.mul_comm]
  have := card_erase_add_one he
  omega

private theorem greedy {V : Type} [DecidableEq V] {r : ℕ}
    (H : Finset (Finset V)) (size : ∀ e ∈ H, e.card = r)
    (meet : ∀ e ∈ H, ∀ f ∈ H, ¬ Disjoint e f) :
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      6 * T.card ≤ 2 * H.card + r + 4 ∧ 12 * T.card ≤ 3 * H.card + 4 * r + 9 := by
  classical
  induction H using Finset.strongInduction with
  | H H ih =>
    by_cases few : H.card ≤ r + 1
    · obtain ⟨T,ht,M,hM,hd,hb⟩ := pairCover H
        (fun e he => by
          obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (meet e he e he)
          exact ⟨x,hx⟩)
      have hm : M.card ≤ 1 := card_le_one.mpr fun e he f hf =>
        Classical.byContradiction fun h => meet e (hM he) f (hM hf) (hd e he f hf h)
      exact ⟨T,ht,by omega,by omega⟩
    have hv : ∃ v : V, 3 ≤ (H.filter (v ∈ ·)).card ∧
        (2*r + 1 < H.card → 4 ≤ (H.filter (v ∈ ·)).card) := by
      by_cases big : 2*r + 1 < H.card
      · obtain ⟨v,hv⟩ := high_degree (d := 2) H size meet big
        exact ⟨v,by omega,fun _ => hv⟩
      obtain ⟨v,hv⟩ := high_degree (d := 1) H size meet (by omega)
      exact ⟨v,hv,fun h => (big h).elim⟩
    obtain ⟨v,hv,hv'⟩ := hv
    let S := H.filter (v ∉ ·)
    have hs : S ⊆ H := filter_subset _ _
    have hc : (H.filter (v ∈ ·)).card + S.card = H.card :=
      card_filter_add_card_filter_not (fun e => v ∈ e)
    obtain ⟨T,ht,h₁,h₂⟩ := ih S (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs,fun h => by have := congrArg Finset.card h; omega⟩)
      (fun e he => size e (hs he)) (fun e he f hf => meet e (hs he) f (hs hf))
    have := card_insert_le v T
    refine ⟨insert v T, ?_, by omega, by omega⟩
    intro e he
    by_cases h : v ∈ e
    · exact ⟨v,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
    obtain ⟨w,hw⟩ := ht e (mem_filter.mpr ⟨he,h⟩)
    exact ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,mem_insert_of_mem (mem_inter.mp hw).2⟩⟩


variable {r : ℕ} {X : Type}

private theorem refine_cover [Fintype X] (A : Fin r → X → X → Prop) (ha : ((∀ i, Equivalence (A i)) ∧ ∀ x y, ∃ i, A i x y)) :
    ∃ R : Fin r → X → X → Prop, ((∀ i, Equivalence (R i)) ∧ ∀ x y, ∃ i, R i x y) ∧ (∀ (i : Fin r) (P : X → Prop), (∃ x y, R i x y ∧ P x ∧ ¬ P y) →
      ∃ x y, R i x y ∧ P x ∧ ¬ P y ∧ ∀ j, j ≠ i → ¬ R j x y) ∧
      ∀ i x y, R i x y → A i x y := by
  classical
  let pairs (R : Fin r → X → X → Prop) :=
    (univ : Finset (Fin r × X × X)).filter (fun t => R t.1 t.2.1 t.2.2)
  have paired (B : Fin r → X → X → Prop) (t : Fin r × X × X) :
      t ∈ pairs B ↔ B t.1 t.2.1 t.2.2 := by
    simp only [pairs, mem_filter, mem_univ, true_and]
  let good := (univ : Finset (Fin r → X → X → Prop)).filter
    (fun R => ((∀ i, Equivalence (R i)) ∧ ∀ x y, ∃ i, R i x y) ∧ ∀ i x y, R i x y → A i x y)
  have a : A ∈ good := mem_filter.mpr ⟨mem_univ _,ha,fun _ _ _ h => h⟩
  obtain ⟨R,hR,hmin⟩ := exists_min_image good (fun R => (pairs R).card) ⟨A,a⟩
  obtain ⟨hr,sub⟩ := (mem_filter.mp hR).2
  refine ⟨R,hr,?_,sub⟩
  rintro i P ⟨x,y,hxy,hx,hy⟩
  by_contra no
  let S := fun (j : Fin r) (u v : X) => R j u v ∧ (j = i → (P u ↔ P v))
  have other (u v : X) (h : R i u v) (hu : P u) (hv : ¬ P v) : ∃ j, S j u v := by
    by_contra bad
    apply no
    refine ⟨u,v,h,hu,hv,fun j hj h' => bad ⟨j,h',fun hji => ?_⟩⟩
    exact (hj hji).elim
  have hs : S ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,fun j u v h => sub j u v h.1⟩
    · intro j
      exact ⟨fun u => ⟨(hr.1 j).refl u,fun _ => Iff.rfl⟩,
        fun h => ⟨(hr.1 j).symm h.1,fun e => (h.2 e).symm⟩,
        fun h k => ⟨(hr.1 j).trans h.1 k.1,fun e => (h.2 e).trans (k.2 e)⟩⟩
    · intro u v
      obtain ⟨j,h⟩ := hr.2 u v
      by_cases e : j = i
      · subst j
        by_cases p : P u ↔ P v
        · exact ⟨i,h,fun _ => p⟩
        by_cases hu : P u
        · exact other u v h hu (fun hv => p (iff_of_true hu hv))
        have hv : P v := Classical.byContradiction fun hv => p (iff_of_false hu hv)
        obtain ⟨k,hk,hp⟩ := other v u ((hr.1 i).symm h) hv hu
        exact ⟨k,(hr.1 k).symm hk,fun e => (hp e).symm⟩
      exact ⟨j,h,fun hji => (e hji).elim⟩
  have strict : pairs S ⊂ pairs R := by
    refine ⟨fun t ht => (paired R t).mpr (((paired S t).mp ht).1), ?_⟩
    intro incl
    have h : (i,x,y) ∈ pairs R := mem_filter.mpr ⟨mem_univ _,hxy⟩
    have hS : S i x y := (paired S (i,x,y)).mp (incl h)
    exact hy ((hS.2 rfl).mp hx)
  exact (not_lt_of_ge (hmin S hs)) (card_lt_card strict)

/-- Linear case. Every two distinct rows agree exactly once. -/
def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (X : Type) [Fintype X] (R : Fin r → X → X → Prop),
    ((∀ i, Equivalence (R i)) ∧ ∀ x y, ∃ i, R i x y) →
    (∀ (C : Finset (Fin r × X)) (U : Finset X),
      (∀ x, x ∈ U ↔ ∀ p ∈ C, ¬ R p.1 p.2 x) →
      6 * r ≤ 6 * C.card + 2 * U.card + r + 4 ∧
      12 * r ≤ 12 * C.card + 3 * U.card + 4 * r + 9) →
    (∀ x y, x ≠ y → ∀ i j, R i x y → R j x y → i = j) →
    ∃ C : Finset (Fin r × X), C.card < r ∧ ∀ x, ∃ p ∈ C, R p.1 p.2 x

/-- Multiple agreements remain, but in each coordinate the exclusive
pairs connect every block. Distinct rows are separated by some coordinate. -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (X : Type) [Fintype X] (R : Fin r → X → X → Prop),
    ((∀ i, Equivalence (R i)) ∧ ∀ x y, ∃ i, R i x y) →
    (∀ (C : Finset (Fin r × X)) (U : Finset X),
      (∀ x, x ∈ U ↔ ∀ p ∈ C, ¬ R p.1 p.2 x) →
      6 * r ≤ 6 * C.card + 2 * U.card + r + 4 ∧
      12 * r ≤ 12 * C.card + 3 * U.card + 4 * r + 9) →
    (∀ (i : Fin r) (P : X → Prop), (∃ x y, R i x y ∧ P x ∧ ¬ P y) →
      ∃ x y, R i x y ∧ P x ∧ ¬ P y ∧ ∀ j, j ≠ i → ¬ R j x y) →
    (∀ x y, (∀ i, R i x y) → x = y) →
    (∃ x y, x ≠ y ∧ ∃ i j, R i x y ∧ R j x y ∧ i ≠ j) →
    ∃ C : Finset (Fin r × X), C.card < r ∧ ∀ x, ∃ p ∈ C, R p.1 p.2 x

theorem main : H1 → H2 → OMA.R_wp_ryser_s_conjecture_R1_H2_R1.H1 := by
  intro linear multiple r hr V _ _ part H hpart meet _
  classical
  have size (e) (he : e ∈ H) : e.card = r := by
    have bij : Function.Bijective (fun v : e => part v.val) := by
      constructor
      · intro v w eq
        obtain ⟨_,_,hu⟩ := hpart e he (part w.val)
        exact Subtype.ext ((hu _ ⟨v.property,eq⟩).trans (hu _ ⟨w.property,rfl⟩).symm)
      · intro i
        obtain ⟨v,hv,_⟩ := hpart e he i
        exact ⟨⟨v,hv.1⟩,hv.2⟩
    simpa using Fintype.card_congr (Equiv.ofBijective _ bij)
  choose pick hp using fun (i : Fin r) (x : H) => (hpart x.val x.property i).exists
  have identify (i : Fin r) (x : H) (v : V) (hv : v ∈ x.val) (hi : part v = i) :
      pick i x = v :=
    (hpart x.val x.property i).unique (hp i x) ⟨hv,hi⟩
  let A := fun (i : Fin r) (x y : H) => pick i x = pick i y
  have ha : ((∀ i, Equivalence (A i)) ∧ ∀ x y, ∃ i, A i x y) := by
    constructor
    · exact fun i => ⟨fun _ => rfl,fun h => Eq.symm h,fun h k => Eq.trans h k⟩
    · intro x y
      obtain ⟨v,hx,hy⟩ := not_disjoint_iff.mp (meet _ x.property _ y.property)
      exact ⟨part v,(identify _ x v hx rfl).trans (identify _ y v hy rfl).symm⟩
  obtain ⟨R,hR,ess,sub⟩ := refine_cover A ha
  have sep (x y : H) (eq : ∀ i, R i x y) : x = y := by
    apply Subtype.ext
    ext v
    have same : pick (part v) x = pick (part v) y := sub _ _ _ (eq (part v))
    constructor
    · intro hv
      rw [← identify _ x v hv rfl, same]
      exact (hp _ y).1
    · intro hv
      rw [← identify _ y v hv rfl, ← same]
      exact (hp _ x).1
  let liftBlock := fun p : Fin r × H => pick p.1 p.2
  have liftMem (p : Fin r × H) (x : H) (h : R p.1 p.2 x) : liftBlock p ∈ x.val := by
    have eq : liftBlock p = pick p.1 x := sub _ _ _ h
    rw [eq]
    exact (hp _ x).1
  by_contra no
  have dense : (∀ (C : Finset (Fin r × ↥H)) (U : Finset ↥H),
      (∀ x, x ∈ U ↔ ∀ p ∈ C, ¬ R p.1 p.2 x) →
      6 * r ≤ 6 * C.card + 2 * U.card + r + 4 ∧
      12 * r ≤ 12 * C.card + 3 * U.card + 4 * r + 9) := by
    intro C U hu
    let S := U.image (fun x : H => x.val)
    have hs : S ⊆ H := by
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact x.property
    have sc : S.card ≤ U.card := card_image_le
    obtain ⟨T,ht,h₁,h₂⟩ := greedy S (fun e he => size e (hs he))
      (fun e he f hf => meet e (hs he) f (hs hf))
    have large : r ≤ C.card + T.card := by
      by_contra! small
      apply no
      refine ⟨C.image liftBlock ∪ T,?_,?_⟩
      · intro e he
        let x : H := ⟨e,he⟩
        by_cases hx : x ∈ U
        · obtain ⟨v,hv⟩ := ht e (mem_image.mpr ⟨x,hx,rfl⟩)
          exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_right _ (mem_inter.mp hv).2⟩⟩
        have ex : ∃ p ∈ C, R p.1 p.2 x := by
          by_contra! bad
          exact hx ((hu x).mpr bad)
        obtain ⟨p,hp',hx'⟩ := ex
        exact ⟨liftBlock p,mem_inter.mpr ⟨liftMem p x hx',
          mem_union_left _ (mem_image_of_mem _ hp')⟩⟩
      · have hle : (C.image liftBlock ∪ T).card ≤ C.card + T.card :=
          (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
        omega
    constructor <;> omega
  have solved : ∃ C : Finset (Fin r × ↥H), C.card < r ∧ ∀ x, ∃ p ∈ C, R p.1 p.2 x := by
    by_cases lin : ∀ x y, x ≠ y → ∀ i j, R i x y → R j x y → i = j
    · exact linear r hr H R hR dense lin
    push Not at lin
    exact multiple r hr H R hR dense ess sep lin
  obtain ⟨C,small,cover⟩ := solved
  apply no
  refine ⟨C.image liftBlock, ?_, (card_image_le.trans (by omega : C.card ≤ r - 1))⟩
  intro e he
  obtain ⟨p,hp',hx⟩ := cover ⟨e,he⟩
  exact ⟨liftBlock p,mem_inter.mpr ⟨liftMem p ⟨e,he⟩ hx,mem_image_of_mem _ hp'⟩⟩

end OMA.R_wp_ryser_s_conjecture_R1_H2_R1_H1_R1
