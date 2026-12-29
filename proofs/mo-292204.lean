import OMAStatements.S_mo_292204

section

open OMA.S_mo_292204 Topology

namespace OMA.P292204

/-- The projection to the coarse space. -/
def pr (A : Orb) (x : A.X) : A.Coarse := Quotient.mk (MulAction.orbitRel A.G A.X) x

lemma pr_open (A : Orb) : IsOpenQuotientMap (pr A) := MulAction.isOpenQuotientMap_quotientMk

lemma pr_eq (A : Orb) (x y : A.X) : pr A x = pr A y ↔ ∃ g : A.G, g • y = x :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

/-- The induced map of coarse spaces. -/
def desc {A B : Orb} (h : Map A B) : C(A.Coarse, B.Coarse) where
  toFun := Quotient.lift (fun x => pr B (h.f x)) (by
    rintro _ y ⟨g, rfl⟩
    exact (pr_eq B _ _).2 ⟨h.φ g, (h.equivariant g y).symm⟩)
  continuous_toFun := (pr_open A).isQuotientMap.continuous_iff.2 ((pr_open B).continuous.comp h.f.continuous)

lemma desc_pr {A B : Orb} (h : Map A B) (x : A.X) : desc h (pr A x) = pr B (h.f x) := rfl

lemma desc_homotopic {A B : Orb} {h k : Map A B} (H : EqHomotopic h k) :
    (desc h).Homotopic (desc k) := by
  obtain ⟨-, H, hH⟩ := H
  refine ⟨⟨⟨fun p => Quotient.lift (fun x => pr B (H (p.1, x))) ?_ p.2, ?_⟩, ?_, ?_⟩⟩
  · rintro _ y ⟨g, rfl⟩
    exact (pr_eq B _ _).2 ⟨h.φ g, (hH p.1 g y).symm⟩
  · exact (IsOpenQuotientMap.id.prodMap (pr_open A)).isQuotientMap.continuous_iff.2
      ((pr_open B).continuous.comp H.continuous)
  · rintro ⟨x⟩
    exact congrArg (pr B) (H.apply_zero x)
  · rintro ⟨x⟩
    exact congrArg (pr B) (H.apply_one x)

lemma coarse_strict {A B : Orb} {h : Map A B} (hh : h.IsStrictHE) :
    Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) := by
  obtain ⟨k, h1, h2⟩ := hh
  refine ⟨⟨desc h, desc k, ?_, ?_⟩⟩
  · convert desc_homotopic h1 using 1 <;> ext ⟨x⟩ <;> rfl
  · convert desc_homotopic h2 using 1 <;> ext ⟨x⟩ <;> rfl

lemma coarse_free {A B : Orb} {h : Map A B} (hh : h.IsFreeQuotient) :
    Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) := by
  obtain ⟨h1, h2, h3, -⟩ := hh
  refine ⟨((isHomeomorph_iff_isQuotientMap_injective.2 ⟨IsQuotientMap.of_comp (pr_open A).continuous
    (desc h).continuous ((pr_open B).isQuotientMap.comp h2), ?_⟩).homeomorph _).toHomotopyEquiv⟩
  rintro ⟨x⟩ ⟨y⟩ hxy
  obtain ⟨b, hb⟩ := (pr_eq B (h.f x) (h.f y)).1 hxy
  obtain ⟨g, rfl⟩ := h1 b
  rw [← h.equivariant] at hb
  obtain ⟨k, -, hk⟩ := (h3 _ _).1 hb
  exact (pr_eq A x y).2 ⟨k * g, by rw [mul_smul, hk]⟩

lemma iso_map {A B : Orb} (h : Map A B) (hi : ∀ (g : A.G) (x : A.X), g • x = x → h.φ g = 1 → g = 1)
    {P : Type} [Group P] (H : Isotropy A P) : Isotropy B P := by
  obtain ⟨i, hinj, x, hx⟩ := H
  refine ⟨h.φ.comp i, ?_, h.f x, fun p => (h.equivariant _ _).symm.trans (congrArg h.f (hx p))⟩
  rw [injective_iff_map_eq_one]
  intro p hp
  exact (injective_iff_map_eq_one i).1 hinj p (hi _ x (hx p) hp)

lemma strict_inj {A B : Orb} {h : Map A B} (hh : h.IsStrictHE) : Function.Bijective h.φ := by
  obtain ⟨k, ⟨h1, -⟩, ⟨h2, -⟩⟩ := hh
  exact Function.bijective_iff_has_inverse.2 ⟨k.φ, DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩

lemma iso_strict {A B : Orb} {h : Map A B} (hh : h.IsStrictHE) (P : Type) [Group P] :
    Isotropy A P ↔ Isotropy B P := by
  have hb := (strict_inj hh).1
  obtain ⟨k, h1, h2⟩ := hh
  have hk := (strict_inj (h := k) ⟨h, h2, h1⟩).1
  exact ⟨iso_map h fun g _ _ hg => (injective_iff_map_eq_one _).1 hb g hg,
    iso_map k fun g _ _ hg => (injective_iff_map_eq_one _).1 hk g hg⟩

lemma iso_free {A B : Orb} {h : Map A B} (hh : h.IsFreeQuotient) (P : Type) [Group P] :
    Isotropy A P ↔ Isotropy B P := by
  obtain ⟨h1, h2, h3, h4⟩ := hh
  refine ⟨iso_map h fun g x hx hg => h4 g hg x hx, ?_⟩
  rintro ⟨i, hinj, y, hy⟩
  obtain ⟨x, rfl⟩ := h2.surjective y
  have ex : ∀ p, ∃ g : A.G, h.φ g = i p ∧ g • x = x := by
    intro p
    obtain ⟨g, hg⟩ := h1 (i p)
    obtain ⟨k, hk, hkx⟩ := (h3 _ _).1 (show h.f (g • x) = h.f x by rw [h.equivariant, hg, hy])
    exact ⟨k * g, by rw [map_mul, MonoidHom.mem_ker.1 hk, one_mul, hg], by rw [mul_smul, hkx]⟩
  have un : ∀ a b : A.G, h.φ a = h.φ b → a • x = x → b • x = x → a = b := fun a b hab ha hb =>
    mul_inv_eq_one.1 (h4 _ (by simp [hab]) x (by rw [mul_smul, inv_smul_eq_iff.2 hb.symm, ha]))
  choose j hj hjx using ex
  exact ⟨MonoidHom.mk' j fun p q => un _ _ (by simp [hj]) (hjx _) (by rw [mul_smul, hjx, hjx]),
    fun p q hpq => hinj (by rw [← hj, ← hj]; exact congrArg h.φ hpq), x, hjx⟩

lemma strict_weak {A B : Orb} (h : Map A B) (hh : h.IsStrictHE) : h.IsWeakHE := by
  refine ⟨strict_inj hh, ?_⟩
  obtain ⟨k, ⟨-, H1, -⟩, ⟨-, H2, -⟩⟩ := hh
  exact ⟨k.f, ⟨H1⟩, ⟨H2⟩⟩

lemma strictEq_inv {A B : Orb} (h : StrictEq A B) :
    Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) ∧
      ∀ (P : Type) [Group P], Isotropy A P ↔ Isotropy B P := by
  induction h with
  | rel A B h =>
    obtain ⟨h, hh | hh⟩ := h
    · exact ⟨coarse_free hh, fun P _ => iso_free hh P⟩
    · exact ⟨coarse_strict hh, fun P _ => iso_strict hh P⟩
  | refl A => exact ⟨⟨ContinuousMap.HomotopyEquiv.refl _⟩, fun P _ => Iff.rfl⟩
  | symm A B _ ih => exact ⟨ih.1.map fun e => e.symm, fun P _ => (ih.2 P).symm⟩
  | trans A B D _ _ ih1 ih2 =>
    exact ⟨ih1.1.elim fun e => ih2.1.map e.trans, fun P _ => (ih1.2 P).trans (ih2.2 P)⟩

/-- The coarse space with the trivial group. -/
def coarseOrb (A : Orb) : Orb :=
  ⟨A.Coarse, Unit, inferInstance, inferInstance, inferInstance, ⟨fun _ => continuous_id⟩⟩

def toCoarse (A : Orb) : Map A (coarseOrb A) where
  f := ⟨pr A, (pr_open A).continuous⟩
  φ := 1
  equivariant := fun g _ => (pr_eq A _ _).2 ⟨g, rfl⟩

lemma toCoarse_free (A : Orb) (hA : ∀ (g : A.G) (x : A.X), g • x = x → g = 1) :
    (toCoarse A).IsFreeQuotient := by
  exact ⟨fun _ => ⟨1, rfl⟩, (pr_open A).isQuotientMap, fun x y => eq_comm.trans ((pr_eq A y x).trans
    ⟨fun ⟨g, hg⟩ => ⟨g, rfl, hg⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩), fun k _ => hA k⟩

/-! The free action of the group of order two on itself, with the indiscrete topology
(contractible, with closed orbits), and the point with the trivial action. -/

def orbE : Orb := ⟨ℤˣ, ℤˣ, ⊤, inferInstance, inferInstance, @ContinuousConstSMul.mk _ _ ⊤ _ fun _ => continuous_top⟩

def orbPt : Orb := ⟨Unit, ℤˣ, inferInstance, inferInstance, inferInstance, ⟨fun _ => continuous_id⟩⟩

def col : Map orbE orbPt := ⟨ContinuousMap.const _ (), MonoidHom.id ℤˣ, fun _ _ => rfl⟩

lemma col_weak : col.IsWeakHE :=
  ⟨Function.bijective_id, ⟨fun _ => (1 : ℤˣ), continuous_top⟩,
    @homotopic_of_indiscrete _ _ _ _ ⟨rfl⟩ _ _, ContinuousMap.Homotopic.refl _⟩

lemma E_free (u x : ℤˣ) (h : u * x = x) : u = 1 := mul_eq_right.1 h

end OMA.P292204

open OMA.P292204

theorem OMA.solution : type_of% @OMA.S_mo_292204.main := by
  refine ⟨?_, fun A B h => strictEq_inv h, ?_, ?_⟩
  · exact fun A B =>
      ⟨strict_weak, Relation.EqvGen.mono (fun A B ⟨h, hh⟩ => ⟨h, hh.imp_right (strict_weak h)⟩) A B⟩
  · intro A
    refine ⟨⟨fun hA => ?_, ?_⟩, fun hA => ?_⟩
    · exact ⟨coarseOrb A, inferInstanceAs (Subsingleton Unit),
        Relation.EqvGen.rel _ _ ⟨toCoarse A, Or.inl (toCoarse_free A hA)⟩⟩
    · rintro ⟨B, hB, h⟩ g x hg
      obtain ⟨i, hi, -⟩ := ((strictEq_inv h).2 _).1
        ⟨(MulAction.stabilizer A.G x).subtype, Subtype.val_injective, x, fun p => p.2⟩
      exact congrArg Subtype.val (hi (Subsingleton.elim (i ⟨g, hg⟩) (i 1)))
    · exact ⟨coarseOrb A, toCoarse A, inferInstanceAs (Subsingleton Unit), toCoarse_free A hA,
        ⟨Homeomorph.refl _⟩⟩
  · refine ⟨orbE, orbPt, col, col_weak,
      ⟨(inferInstance : @ContractibleSpace ℤˣ ⊤), inferInstanceAs (Finite ℤˣ), fun x => ?_⟩,
      ⟨inferInstanceAs (ContractibleSpace Unit), inferInstanceAs (Finite ℤˣ),
        fun x => isClosed_discrete (α := Unit) _⟩,
      Relation.EqvGen.rel _ _ ⟨col, Or.inr col_weak⟩, fun h => ?_⟩
    · convert isClosed_univ
      exact MulAction.orbit_eq_univ ℤˣ (α := ℤˣ) x
    · obtain ⟨i, hi, x, hx⟩ :=
        ((strictEq_inv h).2 ℤˣ).2 ⟨MonoidHom.id ℤˣ, Function.injective_id, (), fun _ => rfl⟩
      exact absurd (hi ((E_free (i (-1)) x (hx (-1))).trans i.map_one.symm)) (by decide)

end
