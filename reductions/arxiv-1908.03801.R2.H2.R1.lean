import OMAReductions.R_arxiv_1908_03801_R2

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #395107.
-- Hanany, Meiri and Puder, arXiv:1908.03801, Conjecture 1.2 and Theorem 2.2.

namespace OMA.R_arxiv_1908_03801_R2_H2_R1
open scoped Classical

/-- Neither word is detected by a generating tuple in a finite abelian group. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → 1 ≤ r → ∀ u v : FreeGroup (Fin r),
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      (∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x u = g) ↔
      (∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x v = g)) →
    (∀ (A : Type) [CommGroup A] [Finite A] (x : Fin r → A),
      (FreeGroup.lift x).range = ⊤ → FreeGroup.lift x u = 1 ∧ FreeGroup.lift x v = 1) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ u = v

/-- The words have a common nonidentity value on generating tuples in a
finite abelian group. The tuples need not be the same. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → 1 ≤ r → ∀ u v : FreeGroup (Fin r),
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      (∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x u = g) ↔
      (∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x v = g)) →
    (∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (a : A), a ≠ 1 ∧
      (∃ x : Fin r → A, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x u = a) ∧
      (∃ x : Fin r → A, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x v = a)) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ u = v

/-- Count a lower set by partitioning it into exact fibers. -/
lemma sum_fibers {P X : Type} [PartialOrder P] [Finite X] (f : X → P)
    (t : P) [Fintype (Set.Iic t)] :
    Nat.card {x // f x ≤ t} = ∑ s : Set.Iic t, Nat.card {x // f x = s.val} := by
  let e : (Σ s : Set.Iic t, {x // f x = s.val}) ≃ {x // f x ≤ t} :=
    { toFun := fun ⟨s,x,h⟩ => ⟨x, h.symm ▸ (show s.val ≤ t from s.property)⟩
      invFun := fun x => ⟨⟨f x.val,x.property⟩,x.val,rfl⟩
      left_inv := by
        rintro ⟨⟨s,hs⟩,x,hx⟩
        change f x = s at hx
        subst s
        rfl
      right_inv := by intro x; rfl }
  exact (Nat.card_congr e.symm).trans Nat.card_sigma

/-- In a finite poset the lower-set counts determine the exact fibers.
No subtraction in a ring is needed. -/
private lemma exact_counts {P X Y : Type} [PartialOrder P] [Finite P] [Finite X] [Finite Y]
    (f : X → P) (g : Y → P)
    (h : ∀ t, Nat.card {x // f x ≤ t} = Nat.card {y // g y ≤ t}) (t : P) :
    Nat.card {x // f x = t} = Nat.card {y // g y = t} := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    let := Fintype.ofFinite (Set.Iic t)
    let top : Set.Iic t := ⟨t,le_rfl⟩
    let a (s : Set.Iic t) := Nat.card {x // f x = s.val}
    let b (s : Set.Iic t) := Nat.card {y // g y = s.val}
    have total : ∑ s, a s = ∑ s, b s :=
      (sum_fibers f t).symm.trans ((h t).trans (sum_fibers g t))
    have less : ∑ s ∈ Finset.univ.erase top, a s = ∑ s ∈ Finset.univ.erase top, b s := by
      refine Finset.sum_congr rfl fun s hs => ih s.val ?_
      exact lt_of_le_of_ne s.property fun e => (Finset.mem_erase.mp hs).1 (Subtype.ext e)
    rw [← Finset.sum_erase_add _ a (Finset.mem_univ top),
        ← Finset.sum_erase_add _ b (Finset.mem_univ top), less] at total
    exact Nat.add_left_cancel total

/-- A tuple in a subgroup is the same as a tuple in the ambient group
whose evaluation homomorphism has range in that subgroup. -/
private lemma restrict_count {r : ℕ} {G : Type} [Group G] (w : FreeGroup (Fin r))
    (H : Subgroup G) (g : G) (hg : g ∈ H) :
    Nat.card {x : {x : Fin r → G // FreeGroup.lift x w = g} //
        (FreeGroup.lift x.val).range ≤ H} =
    Nat.card {y : Fin r → H // FreeGroup.lift y w = ⟨g,hg⟩} := by
  let incl (y : Fin r → H) := fun i => (y i : G)
  have lift (y : Fin r → H) :
      FreeGroup.lift (incl y) = H.subtype.comp (FreeGroup.lift y) := by
    apply FreeGroup.ext_hom
    intro i
    simp [incl]
  let e : {y : Fin r → H // FreeGroup.lift y w = ⟨g,hg⟩} →
      {x : {x : Fin r → G // FreeGroup.lift x w = g} //
        (FreeGroup.lift x.val).range ≤ H} := fun y =>
    ⟨⟨incl y.val, by rw [lift, MonoidHom.comp_apply, y.property]; rfl⟩, by
      change (FreeGroup.lift (incl y.val)).range ≤ H
      rw [lift]
      rintro _ ⟨z,rfl⟩
      exact (FreeGroup.lift y.val z).property⟩
  have bij : Function.Bijective e := by
    constructor
    · intro u v eq
      exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z => z.val.val i) eq))
    · rintro ⟨⟨x,hx⟩,sub⟩
      change (FreeGroup.lift x).range ≤ H at sub
      let y : Fin r → H := fun i => ⟨x i, sub ⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩⟩
      have hy : FreeGroup.lift y w = ⟨g,hg⟩ := by
        apply Subtype.ext
        change H.subtype.comp (FreeGroup.lift y) w = g
        rw [← lift]
        exact hx
      exact ⟨⟨y,hy⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective e bij).symm

/-- Invert the range counts in the subgroup lattice. The original
equalities are used at every subgroup containing the specified value. -/
theorem generating_support {r : ℕ} {u v : FreeGroup (Fin r)}
    (counts : ∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x u = g} =
      Nat.card {x : Fin r → G // FreeGroup.lift x v = g})
    (G : Type) [Group G] [Finite G] (g : G) :
    (∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x u = g) ↔
    (∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x v = g) := by
  let F (w : FreeGroup (Fin r)) (x : {x : Fin r → G // FreeGroup.lift x w = g}) :=
    (FreeGroup.lift x.val).range
  have lower (H : Subgroup G) :
      Nat.card {x // F u x ≤ H} = Nat.card {y // F v y ≤ H} := by
    by_cases hg : g ∈ H
    · exact (restrict_count u H g hg).trans
        ((counts H ⟨g,hg⟩).trans (restrict_count v H g hg).symm)
    have empty (w : FreeGroup (Fin r)) : Nat.card {x // F w x ≤ H} = 0 := by
      let : IsEmpty {x // F w x ≤ H} :=
        ⟨fun z => hg (z.property ⟨w,z.val.property⟩)⟩
      simp
    rw [empty, empty]
  have pos (w : FreeGroup (Fin r)) :
      0 < Nat.card {x // F w x = ⊤} ↔
      ∃ x : Fin r → G, (FreeGroup.lift x).range = ⊤ ∧ FreeGroup.lift x w = g := by
    rw [Nat.card_pos_iff]
    exact ⟨fun ⟨⟨x⟩,_⟩ => ⟨x.val.val,x.property,x.val.property⟩,
      fun ⟨x,hx,he⟩ => ⟨⟨⟨⟨x,he⟩,hx⟩⟩,inferInstance⟩⟩
  rw [← pos u, ← pos v, exact_counts (F u) (F v) lower ⊤]

theorem main : H1 → H2 → OMA.R_arxiv_1908_03801_R2.H2 := by
  intro hidden detected r odd hr u v counts
  have same := generating_support counts
  by_cases h : ∀ (A : Type) [CommGroup A] [Finite A] (x : Fin r → A),
      (FreeGroup.lift x).range = ⊤ → FreeGroup.lift x u = 1
  · apply hidden r odd hr u v same
    intro A inst fin x hx
    obtain ⟨y,hy,e⟩ := (same A (FreeGroup.lift x v)).mpr ⟨x,hx,rfl⟩
    exact ⟨h A x hx,e.symm.trans (h A y hy)⟩
  · apply detected r odd hr u v same
    push Not at h
    obtain ⟨A,inst,fin,x,hx,ne⟩ := h
    exact ⟨A,inst,fin,_,ne,⟨x,hx,rfl⟩,(same A _).mp ⟨x,hx,rfl⟩⟩

end OMA.R_arxiv_1908_03801_R2_H2_R1
