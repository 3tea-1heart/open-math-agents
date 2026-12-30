import OMAStatements.S_mo_343158_c2

open CategoryTheory OMA.S_mo_343158_c2

namespace OMA.P_mo_343158_c2

abbrev Q := QuaternionGroup 2
abbrev Z : Subgroup Q := Subgroup.center Q

/-- the pair (Q, Q/Z) -/
def A0 : TransPair where
  G := Q
  Y := Q ⧸ Z
  group := inferInstance
  finG := inferInstance
  finY := inferInstance
  nonempty := inferInstance
  act := inferInstance
  trans := inferInstance

theorem hom_ext {A B : TransPair} {f g : A ⟶ B}
    (h1 : TransPair.Hom.onGroup f = TransPair.Hom.onGroup g)
    (h2 : TransPair.Hom.onSet f = TransPair.Hom.onSet g) : f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  cases h1
  cases h2
  rfl

/-- right multiplication by `k` on `Q/Z` -/
def s (k : Q) : A0 ⟶ A0 :=
  TransPair.Hom.mk (A := A0) (B := A0) (MonoidHom.id Q) (fun y : Q ⧸ Z => y * (k : Q ⧸ Z)) (by
    intro g y
    change Q at g
    change Q ⧸ Z at y
    induction y using QuotientGroup.induction_on with
    | H y =>
      change (((g * y : Q) : Q ⧸ Z)) * (k : Q ⧸ Z) = ((g * (y * k) : Q) : Q ⧸ Z)
      rw [← QuotientGroup.mk_mul, mul_assoc])

theorem s_comp (k l : Q) : s k ≫ s l = s (k * l) := by
  apply hom_ext
  · rfl
  · funext y
    change Q ⧸ Z at y
    change y * (k : Q ⧸ Z) * (l : Q ⧸ Z) = y * ((k * l : Q) : Q ⧸ Z)
    rw [QuotientGroup.mk_mul, mul_assoc]

theorem s_one (k : Q) (hk : k ∈ Z) : s k = 𝟙 A0 := by
  apply hom_ext
  · rfl
  · funext y
    change Q ⧸ Z at y
    change y * (k : Q ⧸ Z) = y
    rw [(QuotientGroup.eq_one_iff k).2 hk, mul_one]

def sIso (k : Q) : A0 ≅ A0 where
  hom := s k
  inv := s k⁻¹
  hom_inv_id := by rw [s_comp, mul_inv_cancel]; exact s_one 1 (one_mem _)
  inv_hom_id := by rw [s_comp, inv_mul_cancel]; exact s_one 1 (one_mem _)

theorem sq_eq (x : Q) (h : x * x = 1) : x = 1 ∨ x = QuaternionGroup.a 2 := by
  revert x; decide

theorem mem_Z (x : Q) : x ∈ Z ↔ ∀ g : Q, g * x = x * g := Subgroup.mem_center_iff

theorem i_not : (QuaternionGroup.a 1 : Q) ∉ Z := by rw [mem_Z]; decide
theorem j_not : (QuaternionGroup.xa 0 : Q) ∉ Z := by rw [mem_Z]; decide
theorem ij_not : (QuaternionGroup.a 1 * QuaternionGroup.xa 0 : Q) ∉ Z := by rw [mem_Z]; decide
theorem ii_mem : (QuaternionGroup.a 1 * QuaternionGroup.a 1 : Q) ∈ Z := by rw [mem_Z]; decide
theorem jj_mem : (QuaternionGroup.xa 0 * QuaternionGroup.xa 0 : Q) ∈ Z := by rw [mem_Z]; decide

/-- a point of `Q/Z` fixed by right multiplication by `k` forces `k` central -/
theorem fix (k : Q) (y : A0.Y) (h : TransPair.Hom.onSet (s k) y = y) : k ∈ Z := by
  change Q ⧸ Z at y
  change y * (k : Q ⧸ Z) = y at h
  exact (QuotientGroup.eq_one_iff k).1 (mul_eq_left.1 h)

theorem key (X : TransPair) (hX : X.IsRegular) (q : X ⟶ A0) (E : Q → (X ⟶ X))
    (hq : ∀ k, E k ≫ q = q ≫ s k) (hc : ∀ k l, E k ≫ E l = E (k * l))
    (h1 : ∀ k ∈ Z, E k = 𝟙 X) : False := by
  obtain ⟨p⟩ := X.nonempty
  choose g hg using fun k => (hX p (TransPair.Hom.onSet (E k) p)).exists
  let φ : X.G →* Q := TransPair.Hom.onGroup q
  have hφ : ∀ k x, φ (TransPair.Hom.onGroup (E k) x) = φ x := fun k x =>
    DFunLike.congr_fun (congrArg TransPair.Hom.onGroup (hq k)) x
  have hπ : ∀ k x, TransPair.Hom.onSet q (TransPair.Hom.onSet (E k) x)
      = TransPair.Hom.onSet (s k) (TransPair.Hom.onSet q x) := fun k x =>
    congrFun (congrArg TransPair.Hom.onSet (hq k)) x
  have hcomp : ∀ k l, TransPair.Hom.onSet (E (k * l)) p
      = (TransPair.Hom.onGroup (E l) (g k) * g l) • p := by
    intro k l
    have h := congrFun (congrArg TransPair.Hom.onSet (hc k l)) p
    rw [← h]
    change TransPair.Hom.onSet (E l) (TransPair.Hom.onSet (E k) p) = _
    rw [← hg k, TransPair.Hom.map_smul, ← hg l, mul_smul]
  have hne : ∀ k, φ (g k) = 1 → k ∈ Z := by
    intro k hk
    apply fix k (TransPair.Hom.onSet q p)
    rw [← hπ, ← hg k, TransPair.Hom.map_smul]
    have hk' : TransPair.Hom.onGroup q (g k) = 1 := hk
    rw [hk', one_smul]
  have hsq : ∀ k, k ∉ Z → k * k ∈ Z → φ (g k) = QuaternionGroup.a 2 := by
    intro k hk hkk
    have h := hcomp k k
    rw [h1 _ hkk] at h
    have h2 : TransPair.Hom.onGroup (E k) (g k) * g k = 1 :=
      (hX p p).unique h.symm (one_smul _ _)
    have h3 := congrArg φ h2
    rw [map_mul, hφ, map_one] at h3
    exact (sq_eq _ h3).resolve_left fun h => hk (hne k h)
  have hi := hsq _ i_not ii_mem
  have hj := hsq _ j_not jj_mem
  apply ij_not
  apply hne
  have h4 := (hX p _).unique (hg (QuaternionGroup.a 1 * QuaternionGroup.xa 0)) (hcomp _ _).symm
  rw [h4, map_mul, hφ, hi, hj]
  decide

/-- no cover which is functorial for isomorphisms, even without any surjectivity -/
theorem noCore (F : Core TransPair ⥤ Arrow TransPair)
    (e : F ⋙ Arrow.rightFunc ≅ Core.inclusion TransPair)
    (h : ∀ A, (F.obj A).left.IsRegular) : False := by
  let c : Core TransPair := ⟨A0⟩
  let t : Q → (c ⟶ c) := fun k => CoreHom.mk (sIso k)
  have ht : ∀ k l, t k ≫ t l = t (k * l) := fun k l => by
    apply CoreHom.ext
    apply Iso.ext
    exact s_comp k l
  have ht1 : ∀ k ∈ Z, t k = 𝟙 c := fun k hk => by
    apply CoreHom.ext
    apply Iso.ext
    exact s_one k hk
  let r : (F.obj c).right ⟶ A0 := e.hom.app c
  refine key (F.obj c).left (h c) ((F.obj c).hom ≫ r) (fun k => (F.map (t k)).left)
    ?_ ?_ ?_
  · intro k
    have h1 : (F.map (t k)).left ≫ (F.obj c).hom = (F.obj c).hom ≫ (F.map (t k)).right :=
      Arrow.w (F.map (t k))
    have h2 : (F.map (t k)).right ≫ r = r ≫ s k := e.hom.naturality (t k)
    rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  · intro k l
    rw [← ht, F.map_comp]
    rfl
  · intro k hk
    change (F.map (t k)).left = _
    rw [ht1 k hk, F.map_id]
    rfl

end OMA.P_mo_343158_c2

theorem OMA.solution : type_of% @OMA.S_mo_343158_c2.main := by
  constructor
  · rintro ⟨F, ⟨e⟩, h⟩
    exact OMA.P_mo_343158_c2.noCore (Core.inclusion TransPair ⋙ F)
      (Functor.isoWhiskerLeft (Core.inclusion TransPair) e ≪≫ Functor.rightUnitor _)
      fun A => (h _).1
  · rintro ⟨F, ⟨e⟩, h⟩
    exact OMA.P_mo_343158_c2.noCore F e fun A => (h A).1
