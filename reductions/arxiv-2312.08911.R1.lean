import OMAStatements.S_arxiv_2312_08911

/-!
# Reduce arxiv-2312.08911 by lowering finitely generated groups to Type and splitting the three domino problems

Represents any finitely generated infinite group `G` as a quotient of `FreeGroup (Fin d)` in `Type`,
transports `Domino`, `SeededDomino`, `RecurrentDomino`, and `VirtuallyFree` across the group
isomorphism, and splits the three-way conjunction into the classical domino (`H1`), seeded domino
(`H2`), and recurrent domino (`H3`) characterizations of virtual freeness.
-/

namespace OMA.R_arxiv_2312_08911_R1

open OMA.S_arxiv_2312_08911

private theorem avoids_equiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {d : ℕ} (s : Fin d → G) (input : DominoInput d)
    (x : H → Fin input.1) :
    AvoidsForbidden s input (x ∘ e) ↔ AvoidsForbidden (e ∘ s) input x := by
  constructor
  · intro hx h i
    have := hx (e.symm h) i
    simpa [Function.comp, map_mul] using this
  · intro hx g i
    have := hx (e g) i
    simpa [Function.comp, map_mul] using this

private theorem domino_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {d : ℕ} (s : Fin d → G) :
    Domino s = Domino (e ∘ s) := by
  funext input
  apply propext
  simp only [Domino, not_iff_not]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e.symm, (avoids_equiv e s input (x ∘ e.symm)).mp ?_⟩
    have hcomp : (x ∘ e.symm) ∘ e = x := by funext g; simp
    simpa [hcomp] using hx
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ e, (avoids_equiv e s input x).mpr hx⟩

private theorem seededDomino_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {d : ℕ} (s : Fin d → G) :
    SeededDomino s = SeededDomino (e ∘ s) := by
  funext input
  apply propext
  simp only [SeededDomino]
  constructor
  · rintro ⟨x, hx, h1⟩
    refine ⟨x ∘ e.symm, (avoids_equiv e s input.1 (x ∘ e.symm)).mp ?_, by simpa [map_one] using h1⟩
    have hcomp : (x ∘ e.symm) ∘ e = x := by funext g; simp
    simpa [hcomp] using hx
  · rintro ⟨x, hx, h1⟩
    exact ⟨x ∘ e, (avoids_equiv e s input.1 x).mpr hx, by simpa [map_one] using h1⟩

private theorem recurrentDomino_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {d : ℕ} (s : Fin d → G) :
    RecurrentDomino s = RecurrentDomino (e ∘ s) := by
  funext input
  apply propext
  simp only [RecurrentDomino]
  constructor
  · rintro ⟨x, hx, hinf⟩
    refine ⟨x ∘ e.symm, (avoids_equiv e s input.1 (x ∘ e.symm)).mp ?_, ?_⟩
    · have hcomp : (x ∘ e.symm) ∘ e = x := by funext g; simp
      simpa [hcomp] using hx
    · have hset : {h : H | ((x ∘ e.symm) h).val = input.2} = e '' {g : G | (x g).val = input.2} := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
        constructor
        · intro hh; exact ⟨e.symm h, hh, e.apply_symm_apply h⟩
        · rintro ⟨g, hg, rfl⟩; simpa using hg
      rw [hset]
      exact hinf.image e.injective.injOn
  · rintro ⟨x, hx, hinf⟩
    refine ⟨x ∘ e, (avoids_equiv e s input.1 x).mpr hx, ?_⟩
    have hset : {g : G | ((x ∘ e) g).val = input.2} = e.symm '' {h : H | (x h).val = input.2} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
      constructor
      · intro hg; exact ⟨e g, hg, e.symm_apply_apply g⟩
      · rintro ⟨h, hh, rfl⟩; simpa using hh
    rw [hset]
    exact hinf.image e.symm.injective.injOn

private theorem isFreeGroup_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (h : IsFreeGroup A) : IsFreeGroup B := by
  let _ : IsFreeGroup A := h
  let mA : FreeGroup (IsFreeGroup.Generators A) ≃* A := IsFreeGroup.mulEquiv A
  let f : IsFreeGroup.Generators A → B := fun x => e (mA (FreeGroup.of x))
  have hf : Function.Injective f :=
    e.injective.comp (mA.injective.comp FreeGroup.of_injective)
  let eqGen : IsFreeGroup.Generators A ≃ Set.range f := Equiv.ofInjective f hf
  exact ⟨⟨Set.range f, ⟨FreeGroupBasis.ofRepr (((FreeGroup.freeGroupCongr eqGen.symm).trans (mA.trans e)).symm)⟩⟩⟩

private theorem virtuallyFree_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    VirtuallyFree G ↔ VirtuallyFree H := by
  constructor
  · rintro ⟨K, hfin, hfree⟩
    refine ⟨K.map e.toMonoidHom, ?_, ?_⟩
    · have hfi : K.index = (K.map e.toMonoidHom).index := (Subgroup.index_map_equiv K e).symm
      rw [Subgroup.finiteIndex_iff] at hfin ⊢
      omega
    · exact isFreeGroup_of_mulEquiv (K.equivMapOfInjective e.toMonoidHom e.injective) hfree
  · rintro ⟨K, hfin, hfree⟩
    refine ⟨K.map e.symm.toMonoidHom, ?_, ?_⟩
    · have hfi : K.index = (K.map e.symm.toMonoidHom).index := (Subgroup.index_map_equiv K e.symm).symm
      rw [Subgroup.finiteIndex_iff] at hfin ⊢
      omega
    · exact isFreeGroup_of_mulEquiv (K.equivMapOfInjective e.symm.toMonoidHom e.symm.injective) hfree

/-- Classical domino problem characterization of virtual freeness for finitely generated infinite groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (d : ℕ) (s : Fin d → G),
    Subgroup.closure (Set.range s) = ⊤ →
    (VirtuallyFree G ↔ ComputablePred (Domino s))

/-- Seeded domino problem characterization of virtual freeness for finitely generated infinite groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (d : ℕ) (s : Fin d → G),
    Subgroup.closure (Set.range s) = ⊤ →
    (VirtuallyFree G ↔ ComputablePred (SeededDomino s))

/-- Recurrent domino problem characterization of virtual freeness for finitely generated infinite groups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (d : ℕ) (s : Fin d → G),
    Subgroup.closure (Set.range s) = ⊤ →
    (VirtuallyFree G ↔ ComputablePred (RecurrentDomino s))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2312_08911.main := by
  intro h1 h2 h3 G _ _ d s hgen
  let φ : FreeGroup (Fin d) →* G := FreeGroup.lift s
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    apply le_antisymm le_top
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, by simp [φ]⟩
  let Q := FreeGroup (Fin d) ⧸ φ.ker
  let e : G ≃* Q := (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm
  have _instInf : Infinite Q := (Equiv.infinite_iff e.toEquiv).mp inferInstance
  have hgen' : Subgroup.closure (Set.range (e ∘ s)) = ⊤ := by
    have hr : Set.range (e ∘ s) = (e : G →* Q) '' Set.range s := by
      ext y; simp
    rw [hr, ← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective _ e.surjective
  have hv := virtuallyFree_iff e
  rw [hv, domino_eq e s, seededDomino_eq e s, recurrentDomino_eq e s]
  exact ⟨h1 Q d (e ∘ s) hgen',
         h2 Q d (e ∘ s) hgen',
         h3 Q d (e ∘ s) hgen'⟩

end OMA.R_arxiv_2312_08911_R1
