import OMAStatements.S_mo_376294_c2

namespace OMA.P_mo_376294_c2

open CategoryTheory OMA.S_mo_376294_c2 Monoid

universe u

theorem xhom_ext {X Y : XMod.{u}} {a b : XMod.Hom X Y} (h1 : a.onL = b.onL)
    (h2 : a.onM = b.onM) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

theorem shom_ext {X Y : StableXMod.{u}} {a b : StableXMod.Hom X Y} (h1 : a.onL = b.onL)
    (h2 : a.onM = b.onM) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

/-- The free product of `L` and the free group on `M × M`. -/
abbrev Pre (X : XMod.{u}) : Type u := Coprod X.L (FreeGroup (X.M × X.M))

def pre (X : XMod.{u}) : Pre X →* X.M :=
  Coprod.lift X.f (FreeGroup.lift fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)

def gen (X : XMod.{u}) (m m' : X.M) : Pre X := Coprod.inr (FreeGroup.of (m, m'))

theorem pre_gen (X : XMod.{u}) (m m' : X.M) : pre X (gen X m m') = m * m' * m⁻¹ * m'⁻¹ := by
  simp [pre, gen]

theorem pre_inl (X : XMod.{u}) (l : X.L) : pre X (Coprod.inl l) = X.f l := by
  simp [pre]

/-- The relations, as pairs of elements to be identified. -/
inductive Rel (X : XMod.{u}) : Pre X → Pre X → Prop
  | comm (w w' : Pre X) : Rel X (gen X (pre X w) (pre X w')) (w * w' * w⁻¹ * w'⁻¹)
  | symm (m m' : X.M) : Rel X (gen X m' m) (gen X m m')⁻¹
  | mul (m m' m'' : X.M) : Rel X (gen X (m * m') m'')
      (gen X (m * m' * m⁻¹) (m * m'' * m⁻¹) * gen X m m'')
  | act (m : X.M) (l : X.L) : Rel X (gen X m (X.f l) * Coprod.inl l) (Coprod.inl (X.act m l))

abbrev Q (X : XMod.{u}) : Type u := (conGen (Rel X)).Quotient

def q (X : XMod.{u}) : Pre X →* Q X := (conGen (Rel X)).mk'

theorem q_surj (X : XMod.{u}) : Function.Surjective (q X) := Con.mk'_surjective

theorem q_rel {X : XMod.{u}} {a b : Pre X} (h : Rel X a b) : q X a = q X b :=
  (Con.eq _).2 (ConGen.Rel.of _ _ h)

def desc {X : XMod.{u}} {G : Type u} [Group G] (φ : Pre X →* G)
    (h : ∀ a b, Rel X a b → φ a = φ b) : Q X →* G :=
  Con.lift _ φ (Con.conGen_le.2 h)

theorem desc_q {X : XMod.{u}} {G : Type u} [Group G] (φ : Pre X →* G)
    (h : ∀ a b, Rel X a b → φ a = φ b) (w : Pre X) : desc φ h (q X w) = φ w := rfl

theorem pre_rel (X : XMod.{u}) (a b : Pre X) (h : Rel X a b) : pre X a = pre X b := by
  cases h with
  | comm w w' => simp [pre_gen]
  | symm m m' => simp only [pre_gen, map_inv]; group
  | mul m m' m'' => simp only [pre_gen, map_mul]; group
  | act m l => simp only [pre_gen, map_mul, pre_inl, X.f_act]; group

/-- The stabilisation of a crossed module. -/
def stab (X : XMod.{u}) : StableXMod.{u} where
  L := Q X
  M := X.M
  f := desc (pre X) (pre_rel X)
  br m m' := q X (gen X m m')
  f_br m m' := by rw [desc_q, pre_gen]
  br_f l l' := by
    obtain ⟨w, rfl⟩ := q_surj X l
    obtain ⟨w', rfl⟩ := q_surj X l'
    rw [desc_q, desc_q, q_rel (Rel.comm w w')]
    simp only [map_mul, map_inv]
  br_symm m m' := by rw [q_rel (Rel.symm m m'), map_inv]
  br_mul m m' m'' := by rw [q_rel (Rel.mul m m' m''), map_mul]

/-- The unit. -/
def unit (X : XMod.{u}) : X ⟶ forgetful.obj (stab X) where
  onL := (q X).comp Coprod.inl
  onM := MonoidHom.id _
  comm l := pre_inl X l
  map_act m l := by
    change q X (Coprod.inl (X.act m l))
      = q X (gen X m (pre X (Coprod.inl l))) * q X (Coprod.inl l)
    rw [← q_rel (Rel.act m l), map_mul, pre_inl]

section
variable {X : XMod.{u}} {Y : StableXMod.{u}} (a : X ⟶ forgetful.obj Y)

/-- The two components of `a`, with the types of `Y`. -/
def aL : X.L →* Y.L := a.onL
def aM : X.M →* Y.M := a.onM

theorem a_comm (l : X.L) : Y.f (aL a l) = aM a (X.f l) := a.comm l

theorem a_act (m : X.M) (l : X.L) :
    aL a (X.act m l) = Y.br (aM a m) (Y.f (aL a l)) * aL a l := a.map_act m l

def ext0 : Pre X →* Y.L :=
  Coprod.lift (aL a) (FreeGroup.lift fun p => Y.br (aM a p.1) (aM a p.2))

theorem ext0_gen (m m' : X.M) : ext0 a (gen X m m') = Y.br (aM a m) (aM a m') := by
  simp [ext0, gen]

theorem ext0_inl (l : X.L) : ext0 a (Coprod.inl l) = aL a l := by
  simp [ext0]

theorem ext0_f (w : Pre X) : Y.f (ext0 a w) = aM a (pre X w) := by
  have : Y.f.comp (ext0 a) = (aM a).comp (pre X) := by
    apply Coprod.hom_ext
    · ext l
      simp only [MonoidHom.comp_apply, ext0_inl, pre_inl, a_comm]
    · apply FreeGroup.ext_hom
      rintro ⟨m, m'⟩
      change Y.f (ext0 a (gen X m m')) = aM a (pre X (gen X m m'))
      rw [ext0_gen, pre_gen, Y.f_br]
      simp only [map_mul, map_inv]
  exact DFunLike.congr_fun this w

theorem ext0_rel (v w : Pre X) (h : Rel X v w) : ext0 a v = ext0 a w := by
  cases h with
  | comm w w' =>
    rw [ext0_gen, ← ext0_f, ← ext0_f, Y.br_f]
    simp only [map_mul, map_inv]
  | symm m m' => rw [map_inv, ext0_gen, ext0_gen, Y.br_symm]
  | mul m m' m'' =>
    simp only [map_mul, ext0_gen, map_inv]
    exact Y.br_mul _ _ _
  | act m l => rw [map_mul, ext0_gen, ext0_inl, ext0_inl, a_act, a_comm]

/-- The extension of `a` to the stabilisation. -/
def extend : stab X ⟶ Y where
  onL := desc (ext0 a) (ext0_rel a)
  onM := aM a
  comm l := by
    obtain ⟨w, rfl⟩ := q_surj X l
    exact ext0_f a w
  map_br m m' := ext0_gen a m m'

end

theorem extend_unit {X : XMod.{u}} {Y : StableXMod.{u}} (a : X ⟶ forgetful.obj Y) :
    unit X ≫ forgetful.map (extend a) = a := by
  apply xhom_ext
  · ext l
    exact ext0_inl a l
  · ext m
    rfl

theorem unit_extend {X : XMod.{u}} {Y : StableXMod.{u}} (b : stab X ⟶ Y) :
    extend (unit X ≫ forgetful.map b) = b := by
  apply shom_ext
  · ext l
    obtain ⟨w, rfl⟩ := q_surj X l
    change ext0 (unit X ≫ forgetful.map b) w = (b.onL.comp (q X)) w
    refine DFunLike.congr_fun ?_ w
    apply Coprod.hom_ext
    · ext l
      exact (ext0_inl (unit X ≫ forgetful.map b) l).trans rfl
    · apply FreeGroup.ext_hom
      rintro ⟨m, m'⟩
      exact (ext0_gen _ m m').trans (b.map_br m m').symm
  · ext m
    rfl

def homEquiv (X : XMod.{u}) (Y : StableXMod.{u}) :
    (stab X ⟶ Y) ≃ (X ⟶ forgetful.obj Y) where
  toFun b := unit X ≫ forgetful.map b
  invFun a := extend a
  left_inv b := unit_extend b
  right_inv a := extend_unit a

theorem homEquiv_nat (X : XMod.{u}) (Y Y' : StableXMod.{u}) (g : Y ⟶ Y') (h : stab X ⟶ Y) :
    homEquiv X Y' (h ≫ g) = homEquiv X Y h ≫ forgetful.map g := by
  simp [homEquiv]

end OMA.P_mo_376294_c2

open OMA.P_mo_376294_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_376294_c2.main :=
  ⟨CategoryTheory.Adjunction.leftAdjointOfEquiv homEquiv homEquiv_nat,
    ⟨CategoryTheory.Adjunction.adjunctionOfEquivLeft homEquiv homEquiv_nat⟩⟩
