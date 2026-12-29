import OMAStatements.S_mo_64972

/-!
# Disproof of OMA.S_mo_64972.main (MO 64972)

Counterexample: `g = sl₂(ℂ)` with entrywise complex conjugation `σ`, whose real form is
`g^σ = sl₂(ℝ)` of real rank `1`. The upper- and lower-triangular Borel subalgebras `p = b⁺`
and `p' = b⁻` are minimal `σ`-stable opposite parabolic subalgebras, and the `σ`-fixed Levi
subgroup `M_{Π₀}^σ = (N_G(b⁺) ∩ N_G(b⁻))^σ` contains `g₀ = exp(ad((iπ/2) H))`, which acts on
`(H, E, F)` as `(H, -E, -F)`. Every inner automorphism in `Int(sl₂(ℝ))` is conjugation by an
element of `SL₂(ℝ)`, whereas `g₀` is conjugation by `diag(-1, 1)` and cannot be realized by
any matrix `A ∈ SL₂(ℝ)` (as `A H = H A` forces `A = diag(a, d)` and `A E = -E A` forces
`d = -a`, giving `det A = -a² ≤ 0 ≠ 1`).
-/

namespace OMA.P_mo_64972

open OMA.S_mo_64972

/-- Explicit coordinate model of `sl₂(ℂ)` with basis `(H, E, F)`. -/
structure Sl2C where
  h : ℂ
  e : ℂ
  f : ℂ

namespace Sl2C

lemma mk_eq {x y : Sl2C} (hh : x.h = y.h) (he : x.e = y.e) (hf : x.f = y.f) : x = y := by
  cases x; cases y; congr

instance : Zero Sl2C := ⟨⟨0, 0, 0⟩⟩
instance : Add Sl2C := ⟨fun x y => ⟨x.h + y.h, x.e + y.e, x.f + y.f⟩⟩
instance : Neg Sl2C := ⟨fun x => ⟨-x.h, -x.e, -x.f⟩⟩
instance : Sub Sl2C := ⟨fun x y => ⟨x.h - y.h, x.e - y.e, x.f - y.f⟩⟩
instance : SMul ℂ Sl2C := ⟨fun c x => ⟨c * x.h, c * x.e, c * x.f⟩⟩

@[simp] lemma zero_h : (0 : Sl2C).h = 0 := rfl
@[simp] lemma zero_e : (0 : Sl2C).e = 0 := rfl
@[simp] lemma zero_f : (0 : Sl2C).f = 0 := rfl
@[simp] lemma add_h (x y : Sl2C) : (x + y).h = x.h + y.h := rfl
@[simp] lemma add_e (x y : Sl2C) : (x + y).e = x.e + y.e := rfl
@[simp] lemma add_f (x y : Sl2C) : (x + y).f = x.f + y.f := rfl
@[simp] lemma neg_h (x : Sl2C) : (-x).h = -x.h := rfl
@[simp] lemma neg_e (x : Sl2C) : (-x).e = -x.e := rfl
@[simp] lemma neg_f (x : Sl2C) : (-x).f = -x.f := rfl
@[simp] lemma sub_h (x y : Sl2C) : (x - y).h = x.h - y.h := rfl
@[simp] lemma sub_e (x y : Sl2C) : (x - y).e = x.e - y.e := rfl
@[simp] lemma sub_f (x y : Sl2C) : (x - y).f = x.f - y.f := rfl
@[simp] lemma smul_h (c : ℂ) (x : Sl2C) : (c • x).h = c * x.h := rfl
@[simp] lemma smul_e (c : ℂ) (x : Sl2C) : (c • x).e = c * x.e := rfl
@[simp] lemma smul_f (c : ℂ) (x : Sl2C) : (c • x).f = c * x.f := rfl

instance : AddCommGroup Sl2C where
  add_assoc a b c := by apply Sl2C.mk_eq <;> simp [add_assoc]
  zero_add a := by apply Sl2C.mk_eq <;> simp
  add_zero a := by apply Sl2C.mk_eq <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Sl2C.mk_eq <;> simp
  add_comm a b := by apply Sl2C.mk_eq <;> simp [add_comm]
  sub_eq_add_neg a b := by apply Sl2C.mk_eq <;> simp [sub_eq_add_neg]

instance : Module ℂ Sl2C where
  one_smul a := by apply Sl2C.mk_eq <;> simp
  mul_smul c d a := by apply Sl2C.mk_eq <;> simp [mul_assoc]
  smul_zero c := by apply Sl2C.mk_eq <;> simp
  smul_add c a b := by apply Sl2C.mk_eq <;> simp [mul_add]
  add_smul c d a := by apply Sl2C.mk_eq <;> simp [add_mul]
  zero_smul a := by apply Sl2C.mk_eq <;> simp

instance : Bracket Sl2C Sl2C :=
  ⟨fun x y => ⟨x.e * y.f - x.f * y.e, 2 * (x.h * y.e - x.e * y.h), 2 * (x.f * y.h - x.h * y.f)⟩⟩

@[simp] lemma lie_h (x y : Sl2C) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma lie_e (x y : Sl2C) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma lie_f (x y : Sl2C) : ⁅x, y⁆.f = 2 * (x.f * y.h - x.h * y.f) := rfl

instance : LieRing Sl2C where
  add_lie x y z := by apply Sl2C.mk_eq <;> simp <;> ring
  lie_add x y z := by apply Sl2C.mk_eq <;> simp <;> ring
  lie_self x := by apply Sl2C.mk_eq <;> simp <;> ring
  leibniz_lie x y z := by apply Sl2C.mk_eq <;> simp <;> ring

instance : LieAlgebra ℂ Sl2C where
  lie_smul c x y := by apply Sl2C.mk_eq <;> simp <;> ring

def H : Sl2C := ⟨1, 0, 0⟩
def E : Sl2C := ⟨0, 1, 0⟩
def F : Sl2C := ⟨0, 0, 1⟩

def equivFin3 : Sl2C ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.h, x.e, x.f]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by apply Sl2C.mk_eq <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℂ Sl2C :=
  Module.Finite.equiv equivFin3.symm

noncomputable def basis : Module.Basis (Fin 3) ℂ Sl2C :=
  Module.Basis.ofEquivFun equivFin3

lemma basis_zero : basis 0 = H := by
  apply Sl2C.mk_eq <;> simp [basis, equivFin3, H]

lemma basis_one : basis 1 = E := by
  apply Sl2C.mk_eq <;> simp [basis, equivFin3, E]

lemma basis_two : basis 2 = F := by
  apply Sl2C.mk_eq <;> simp [basis, equivFin3, F]

lemma H_ne_zero : H ≠ 0 := by
  intro h; have := congrArg Sl2C.h h; simp [H] at this

lemma ideal_eq_top_of_H_mem {I : LieIdeal ℂ Sl2C} (hH : H ∈ I) : I = ⊤ := by
  have hE : E ∈ I := by
    have h1 : ⁅E, H⁆ ∈ I := I.lie_mem hH
    have h2 : (-2⁻¹ : ℂ) • ⁅E, H⁆ ∈ I := I.smul_mem _ h1
    convert h2 using 1
    apply Sl2C.mk_eq <;> simp [H, E]
  have hF : F ∈ I := by
    have h1 : ⁅F, H⁆ ∈ I := I.lie_mem hH
    have h2 : (2⁻¹ : ℂ) • ⁅F, H⁆ ∈ I := I.smul_mem _ h1
    convert h2 using 1
    apply Sl2C.mk_eq <;> simp [H, F]
  rw [eq_top_iff]
  intro x _
  have hx : x = x.h • H + x.e • E + x.f • F := by apply Sl2C.mk_eq <;> simp [H, E, F]
  rw [hx]
  exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)

instance : LieAlgebra.IsSimple ℂ Sl2C where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext y
        simp only [LieSubmodule.mem_bot]
        exact ⟨fun hy => h y hy, fun hy => hy ▸ I.zero_mem⟩
      by_cases he : x.e ≠ 0
      · have h1 : ⁅F, x⁆ ∈ I := I.lie_mem hxI
        have h2 : ⁅F, ⁅F, x⁆⁆ ∈ I := I.lie_mem h1
        have hF : F ∈ I := by
          have h3 : (-2 * x.e)⁻¹ • ⁅F, ⁅F, x⁆⁆ ∈ I := I.smul_mem _ h2
          convert h3 using 1
          apply Sl2C.mk_eq <;> simp [F]
          field_simp
        have hH : H ∈ I := by
          have h3 : ⁅E, F⁆ ∈ I := I.lie_mem hF
          convert h3 using 1
          apply Sl2C.mk_eq <;> simp [H, E, F]
        exact ideal_eq_top_of_H_mem hH
      · push Not at he
        by_cases hf : x.f ≠ 0
        · have h1 : ⁅E, x⁆ ∈ I := I.lie_mem hxI
          have h2 : ⁅E, ⁅E, x⁆⁆ ∈ I := I.lie_mem h1
          have hE : E ∈ I := by
            have h3 : (-2 * x.f)⁻¹ • ⁅E, ⁅E, x⁆⁆ ∈ I := I.smul_mem _ h2
            convert h3 using 1
            apply Sl2C.mk_eq <;> simp [E]
            field_simp
          have hH : H ∈ I := by
            have h3 : ⁅F, E⁆ ∈ I := I.lie_mem hE
            have h4 : (-1 : ℂ) • ⁅F, E⁆ ∈ I := I.smul_mem _ h3
            convert h4 using 1
            apply Sl2C.mk_eq <;> simp [H, E, F]
          exact ideal_eq_top_of_H_mem hH
        · push Not at hf
          have hh : x.h ≠ 0 := by
            intro hh0
            exact hx0 (by apply Sl2C.mk_eq <;> assumption)
          have hH : H ∈ I := by
            have h3 : x.h⁻¹ • x ∈ I := I.smul_mem _ hxI
            convert h3 using 1
            apply Sl2C.mk_eq <;> simp [H, he, hf, hh]
          exact ideal_eq_top_of_H_mem hH
  non_abelian h := by
    have := h.trivial H E
    have h1 := congrArg Sl2C.e this
    simp [H, E] at h1

instance : LieAlgebra.IsSemisimple ℂ Sl2C := inferInstance

/-- Entrywise complex conjugation on `sl₂(ℂ)`. -/
def σ : Sl2C →ₗ⋆[ℂ] Sl2C where
  toFun x := ⟨starRingEnd ℂ x.h, starRingEnd ℂ x.e, starRingEnd ℂ x.f⟩
  map_add' x y := by apply Sl2C.mk_eq <;> simp
  map_smul' c x := by apply Sl2C.mk_eq <;> simp

lemma hσ : IsComplexConjugation σ := by
  constructor
  · intro x y; apply Sl2C.mk_eq <;> simp [σ, map_ofNat]
  · intro x; apply Sl2C.mk_eq <;> simp [σ]

/-- Upper-triangular Borel subalgebra `b⁺ = {(h, e, 0)}`. -/
def bPos : LieSubalgebra ℂ Sl2C where
  carrier := {x : Sl2C | x.f = 0}
  add_mem' {x y} hx hy := by
    have hx' : x.f = 0 := hx
    have hy' : y.f = 0 := hy
    change x.f + y.f = 0; rw [hx', hy', add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    have hx' : x.f = 0 := hx
    change c * x.f = 0; rw [hx', mul_zero]
  lie_mem' {x y} hx hy := by
    have hx' : x.f = 0 := hx
    have hy' : y.f = 0 := hy
    change 2 * (x.f * y.h - x.h * y.f) = 0; rw [hx', hy']; ring

/-- Lower-triangular Borel subalgebra `b⁻ = {(h, 0, f)}`. -/
def bNeg : LieSubalgebra ℂ Sl2C where
  carrier := {x : Sl2C | x.e = 0}
  add_mem' {x y} hx hy := by
    have hx' : x.e = 0 := hx
    have hy' : y.e = 0 := hy
    change x.e + y.e = 0; rw [hx', hy', add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    have hx' : x.e = 0 := hx
    change c * x.e = 0; rw [hx', mul_zero]
  lie_mem' {x y} hx hy := by
    have hx' : x.e = 0 := hx
    have hy' : y.e = 0 := hy
    change 2 * (x.h * y.e - x.e * y.h) = 0; rw [hx', hy']; ring

lemma not_isSolvable_top (b : LieSubalgebra ℂ Sl2C) (hb : b = ⊤) : ¬ LieAlgebra.IsSolvable b := by
  intro hsol
  obtain ⟨k, hk⟩ := hsol.solvable_int
  have htop : ∀ n : ℕ, LieAlgebra.derivedSeries ℤ b n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def, ih, eq_top_iff]
      intro ⟨x, hx⟩ _
      have hmem : ∀ z : Sl2C, z ∈ b := by rw [hb]; intro; trivial
      have h1 : (⟨x.h • H, hmem _⟩ : b) ∈ ⁅(⊤ : LieIdeal ℤ b), (⊤ : LieIdeal ℤ b)⁆ := by
        have : ⁅(⟨x.h • E, hmem _⟩ : b), ⟨F, hmem _⟩⁆ ∈
            ⁅(⊤ : LieIdeal ℤ b), (⊤ : LieIdeal ℤ b)⁆ :=
          LieSubmodule.lie_mem_lie (by trivial) (by trivial)
        convert this using 1; apply Subtype.ext; apply Sl2C.mk_eq <;> simp [H, E, F]
      have h2 : (⟨x.e • E, hmem _⟩ : b) ∈ ⁅(⊤ : LieIdeal ℤ b), (⊤ : LieIdeal ℤ b)⁆ := by
        have : ⁅(⟨H, hmem _⟩ : b), ⟨((2⁻¹ : ℂ) * x.e) • E, hmem _⟩⁆ ∈
            ⁅(⊤ : LieIdeal ℤ b), (⊤ : LieIdeal ℤ b)⁆ :=
          LieSubmodule.lie_mem_lie (by trivial) (by trivial)
        convert this using 1; apply Subtype.ext; apply Sl2C.mk_eq <;> simp [H, E] <;> ring
      have h3 : (⟨x.f • F, hmem _⟩ : b) ∈ ⁅(⊤ : LieIdeal ℤ b), (⊤ : LieIdeal ℤ b)⁆ := by
        have : ⁅(⟨H, hmem _⟩ : b), ⟨((-2⁻¹ : ℂ) * x.f) • F, hmem _⟩⁆ ∈
            ⁅(⊤ : LieIdeal ℤ b), (⊤ : LieIdeal ℤ b)⁆ :=
          LieSubmodule.lie_mem_lie (by trivial) (by trivial)
        convert this using 1; apply Subtype.ext; apply Sl2C.mk_eq <;> simp [H, F] <;> ring
      have hx' : (⟨x, hx⟩ : b) = ⟨x.h • H, hmem _⟩ + ⟨x.e • E, hmem _⟩ + ⟨x.f • F, hmem _⟩ := by
        apply Subtype.ext; apply Sl2C.mk_eq <;> simp [H, E, F]
      rw [hx']
      exact add_mem (add_mem h1 h2) h3
  rw [htop k] at hk
  have hH : (⟨H, by rw [hb]; trivial⟩ : b) ∈ (⊥ : LieIdeal ℤ b) := by
    rw [← hk]; trivial
  rw [LieSubmodule.mem_bot] at hH
  exact H_ne_zero (congrArg Subtype.val hH)

lemma isSolvable_bPos : LieAlgebra.IsSolvable bPos := by
  refine ⟨2, ?_⟩
  let I1 : LieIdeal ℤ bPos :=
    { carrier := {z : bPos | z.1.h = 0}
      add_mem' := fun {x y} hx hy => by
        have hx' : x.1.h = 0 := hx; have hy' : y.1.h = 0 := hy
        change x.1.h + y.1.h = 0; rw [hx', hy', add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx => by
        have hx' : x.1.h = 0 := hx
        change (c • x.1).h = 0
        induction c with
        | zero => simp
        | succ n ih => rw [add_zsmul, one_zsmul, add_h, ih, hx', add_zero]
        | pred n ih =>
          rw [sub_zsmul, one_zsmul]
          simp [hx']
          simpa using ih
      lie_mem := fun {x y} hy => by
        have hxf : x.1.f = 0 := x.2; have hyf : y.1.f = 0 := y.2
        change x.1.e * y.1.f - x.1.f * y.1.e = 0; rw [hxf, hyf]; ring }
  have h1 : LieAlgebra.derivedSeries ℤ bPos 1 ≤ I1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    have hxf : x.1.f = 0 := x.2; have hyf : y.1.f = 0 := y.2
    change x.1.e * y.1.f - x.1.f * y.1.e = 0; rw [hxf, hyf]; ring
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [LieSubmodule.mem_bot]
  have hxh : x.1.h = 0 := h1 hx
  have hyh : y.1.h = 0 := h1 hy
  have hxf : x.1.f = 0 := x.2
  have hyf : y.1.f = 0 := y.2
  apply Subtype.ext; apply Sl2C.mk_eq
  · change x.1.e * y.1.f - x.1.f * y.1.e = 0; rw [hxf, hyf]; ring
  · change 2 * (x.1.h * y.1.e - x.1.e * y.1.h) = 0; rw [hxh, hyh]; ring
  · change 2 * (x.1.f * y.1.h - x.1.h * y.1.f) = 0; rw [hxf, hyf]; ring

lemma isSolvable_bNeg : LieAlgebra.IsSolvable bNeg := by
  refine ⟨2, ?_⟩
  let I1 : LieIdeal ℤ bNeg :=
    { carrier := {z : bNeg | z.1.h = 0}
      add_mem' := fun {x y} hx hy => by
        have hx' : x.1.h = 0 := hx; have hy' : y.1.h = 0 := hy
        change x.1.h + y.1.h = 0; rw [hx', hy', add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx => by
        have hx' : x.1.h = 0 := hx
        change (c • x.1).h = 0
        induction c with
        | zero => simp
        | succ n ih => rw [add_zsmul, one_zsmul, add_h, ih, hx', add_zero]
        | pred n ih =>
          rw [sub_zsmul, one_zsmul]
          simp [hx']
          simpa using ih
      lie_mem := fun {x y} hy => by
        have hxe : x.1.e = 0 := x.2; have hye : y.1.e = 0 := y.2
        change x.1.e * y.1.f - x.1.f * y.1.e = 0; rw [hxe, hye]; ring }
  have h1 : LieAlgebra.derivedSeries ℤ bNeg 1 ≤ I1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    have hxe : x.1.e = 0 := x.2; have hye : y.1.e = 0 := y.2
    change x.1.e * y.1.f - x.1.f * y.1.e = 0; rw [hxe, hye]; ring
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [LieSubmodule.mem_bot]
  have hxh : x.1.h = 0 := h1 hx
  have hyh : y.1.h = 0 := h1 hy
  have hxe : x.1.e = 0 := x.2
  have hye : y.1.e = 0 := y.2
  apply Subtype.ext; apply Sl2C.mk_eq
  · change x.1.e * y.1.f - x.1.f * y.1.e = 0; rw [hxe, hye]; ring
  · change 2 * (x.1.h * y.1.e - x.1.e * y.1.h) = 0; rw [hxe, hye]; ring
  · change 2 * (x.1.f * y.1.h - x.1.h * y.1.f) = 0; rw [hxh, hyh]; ring

lemma isBorel_bPos : IsBorel bPos := by
  refine ⟨isSolvable_bPos, fun b' hsol hle => ?_⟩
  by_contra hne
  have ⟨x, hxb', hxp⟩ : ∃ x ∈ b', x ∉ bPos := by
    by_contra h; push Not at h
    exact hne (le_antisymm h hle)
  have hxf : x.f ≠ 0 := hxp
  have hH : H ∈ b' := hle (show H.f = 0 from rfl)
  have hE : E ∈ b' := hle (show E.f = 0 from rfl)
  have hF : F ∈ b' := by
    have h1 : (⟨x.h, x.e, 0⟩ : Sl2C) ∈ b' := hle (show (⟨x.h, x.e, 0⟩ : Sl2C).f = 0 from rfl)
    have h2 : x - ⟨x.h, x.e, 0⟩ ∈ b' := b'.sub_mem hxb' h1
    have h3 : x.f⁻¹ • (x - ⟨x.h, x.e, 0⟩) ∈ b' := b'.smul_mem _ h2
    convert h3 using 1
    apply Sl2C.mk_eq <;> simp [F, hxf]
  have htop : b' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = y.h • H + y.e • E + y.f • F := by apply Sl2C.mk_eq <;> simp [H, E, F]
    rw [hy]
    exact b'.add_mem (b'.add_mem (b'.smul_mem _ hH) (b'.smul_mem _ hE)) (b'.smul_mem _ hF)
  exact not_isSolvable_top b' htop hsol

lemma isBorel_bNeg : IsBorel bNeg := by
  refine ⟨isSolvable_bNeg, fun b' hsol hle => ?_⟩
  by_contra hne
  have ⟨x, hxb', hxp⟩ : ∃ x ∈ b', x ∉ bNeg := by
    by_contra h; push Not at h
    exact hne (le_antisymm h hle)
  have hxe : x.e ≠ 0 := hxp
  have hH : H ∈ b' := hle (show H.e = 0 from rfl)
  have hF : F ∈ b' := hle (show F.e = 0 from rfl)
  have hE : E ∈ b' := by
    have h1 : (⟨x.h, 0, x.f⟩ : Sl2C) ∈ b' := hle (show (⟨x.h, 0, x.f⟩ : Sl2C).e = 0 from rfl)
    have h2 : x - ⟨x.h, 0, x.f⟩ ∈ b' := b'.sub_mem hxb' h1
    have h3 : x.e⁻¹ • (x - ⟨x.h, 0, x.f⟩) ∈ b' := b'.smul_mem _ h2
    convert h3 using 1
    apply Sl2C.mk_eq <;> simp [E, hxe]
  have htop : b' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = y.h • H + y.e • E + y.f • F := by apply Sl2C.mk_eq <;> simp [H, E, F]
    rw [hy]
    exact b'.add_mem (b'.add_mem (b'.smul_mem _ hH) (b'.smul_mem _ hE)) (b'.smul_mem _ hF)
  exact not_isSolvable_top b' htop hsol

lemma isMinSigmaParabolic_bPos : IsMinSigmaParabolic σ bPos := by
  refine ⟨⟨bPos, isBorel_bPos, le_rfl⟩, ?_, ?_⟩
  · intro x hx; change starRingEnd ℂ x.f = 0; rw [hx, map_zero]
  · intro p' ⟨b₁, hb₁, hb₁p'⟩ _ hp'
    have h1 : bPos = b₁ := hb₁.2 bPos isSolvable_bPos (hb₁p'.trans hp')
    exact le_antisymm hp' (h1 ▸ hb₁p')

lemma isMinSigmaParabolic_bNeg : IsMinSigmaParabolic σ bNeg := by
  refine ⟨⟨bNeg, isBorel_bNeg, le_rfl⟩, ?_, ?_⟩
  · intro x hx; change starRingEnd ℂ x.e = 0; rw [hx, map_zero]
  · intro p' ⟨b₁, hb₁, hb₁p'⟩ _ hp'
    have h1 : bNeg = b₁ := hb₁.2 bNeg isSolvable_bNeg (hb₁p'.trans hp')
    exact le_antisymm hp' (h1 ▸ hb₁p')

lemma killingForm_H_H : killingForm ℂ Sl2C H H = 8 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ basis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  have h0 : LinearMap.toMatrix basis basis (LieAlgebra.ad ℂ Sl2C H ∘ₗ LieAlgebra.ad ℂ Sl2C H) 0 0 = 0 := by
    rw [LinearMap.toMatrix_apply, basis_zero]
    simp [basis, equivFin3, H]
  have h1 : LinearMap.toMatrix basis basis (LieAlgebra.ad ℂ Sl2C H ∘ₗ LieAlgebra.ad ℂ Sl2C H) 1 1 = 4 := by
    rw [LinearMap.toMatrix_apply, basis_one]
    simp [basis, equivFin3, H, E]
    norm_num
  have h2 : LinearMap.toMatrix basis basis (LieAlgebra.ad ℂ Sl2C H ∘ₗ LieAlgebra.ad ℂ Sl2C H) 2 2 = 4 := by
    rw [LinearMap.toMatrix_apply, basis_two]
    simp [basis, equivFin3, H, F]
    norm_num
  rw [h0, h1, h2]
  norm_num

lemma isOppositeParabolic_bPos_bNeg : IsOppositeParabolic bPos bNeg := by
  refine ⟨⟨bPos, isBorel_bPos, le_rfl⟩, ⟨bNeg, isBorel_bNeg, le_rfl⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨⟨x.h, x.e, 0⟩, show (⟨x.h, x.e, 0⟩ : Sl2C).f = 0 from rfl,
      ⟨0, 0, x.f⟩, show (⟨0, 0, x.f⟩ : Sl2C).e = 0 from rfl, ?_⟩
    apply Sl2C.mk_eq <;> simp
  · intro x hx hkill
    have hxf : x.f = 0 := hx.1
    have hxe : x.e = 0 := hx.2
    have hHmem : H ∈ bPos ⊓ bNeg := ⟨rfl, rfl⟩
    have hxH : x = x.h • H := by apply Sl2C.mk_eq <;> simp [H, hxe, hxf]
    have h0 := hkill H hHmem
    rw [hxH, map_smul, LinearMap.smul_apply, smul_eq_mul, killingForm_H_H] at h0
    have hxh : x.h = 0 := by
      have : (8 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_right this
    apply Sl2C.mk_eq <;> assumption

/-- Real basis elements of `RealForm σ hσ`. -/
def HR : RealForm σ hσ := ⟨H, by apply Sl2C.mk_eq <;> simp [σ, H]⟩
def ER : RealForm σ hσ := ⟨E, by apply Sl2C.mk_eq <;> simp [σ, E]⟩
def FR : RealForm σ hσ := ⟨F, by apply Sl2C.mk_eq <;> simp [σ, F]⟩

lemma real_part_eq {z : ℂ} (hz : starRingEnd ℂ z = z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · have := congrArg Complex.im hz
    simp only [Complex.conj_im] at this
    rw [Complex.ofReal_im]
    linarith

lemma decomp_realForm (x : RealForm σ hσ) :
    x = x.1.h.re • HR + x.1.e.re • ER + x.1.f.re • FR := by
  have hx : σ x.1 = x.1 := x.2
  have hh : (x.1.h.re : ℂ) = x.1.h := real_part_eq (congrArg Sl2C.h hx)
  have he : (x.1.e.re : ℂ) = x.1.e := real_part_eq (congrArg Sl2C.e hx)
  have hf : (x.1.f.re : ℂ) = x.1.f := real_part_eq (congrArg Sl2C.f hx)
  apply Subtype.ext
  apply Sl2C.mk_eq
  · change x.1.h = (x.1.h.re : ℂ) * 1 + (x.1.e.re : ℂ) * 0 + (x.1.f.re : ℂ) * 0
    simp [hh]
  · change x.1.e = (x.1.h.re : ℂ) * 0 + (x.1.e.re : ℂ) * 1 + (x.1.f.re : ℂ) * 0
    simp [he]
  · change x.1.f = (x.1.h.re : ℂ) * 0 + (x.1.e.re : ℂ) * 0 + (x.1.f.re : ℂ) * 1
    simp [hf]

lemma hasRealRankOne_realForm : HasRealRankOne (RealForm σ hσ) := by
  constructor
  · -- Exhibit `a = ℝ ∙ HR`
    let a : LieSubalgebra ℝ (RealForm σ hσ) :=
      { carrier := {x | x.1.e = 0 ∧ x.1.f = 0}
        add_mem' := fun {x y} hx hy =>
          ⟨by change x.1.e + y.1.e = 0; simp [hx.1, hy.1],
           by change x.1.f + y.1.f = 0; simp [hx.2, hy.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c {x} hx =>
          ⟨by change (c : ℂ) * x.1.e = 0; simp [hx.1],
           by change (c : ℂ) * x.1.f = 0; simp [hx.2]⟩
        lie_mem' := fun {x y} hx hy =>
          ⟨by change 2 * (x.1.h * y.1.e - x.1.e * y.1.h) = 0; simp [hx.1, hy.1],
           by change 2 * (x.1.f * y.1.h - x.1.h * y.1.f) = 0; simp [hx.2, hy.2]⟩ }
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨fun x y => ?_⟩
      apply Subtype.ext; apply Subtype.ext
      have hx1 : x.1.1.e = 0 := x.2.1
      have hx2 : x.1.1.f = 0 := x.2.2
      have hy1 : y.1.1.e = 0 := y.2.1
      have hy2 : y.1.1.f = 0 := y.2.2
      apply Sl2C.mk_eq
      · change x.1.1.e * y.1.1.f - x.1.1.f * y.1.1.e = 0; simp [hx1, hx2]
      · change 2 * (x.1.1.h * y.1.1.e - x.1.1.e * y.1.1.h) = 0; simp [hx1, hy1]
      · change 2 * (x.1.1.f * y.1.1.h - x.1.1.h * y.1.1.f) = 0; simp [hx2, hy2]
    · intro x hx
      have hxe : x.1.e = 0 := hx.1
      have hxf : x.1.f = 0 := hx.2
      have hxh : (x.1.h.re : ℂ) = x.1.h := real_part_eq (congrArg Sl2C.h x.2)
      set c : ℝ := x.1.h.re
      unfold IsRSplitElem
      rw [eq_top_iff]
      intro y _
      have hH_eig : HR ∈ Module.End.eigenspace (LieAlgebra.ad ℝ (RealForm σ hσ) x) 0 := by
        rw [Module.End.mem_eigenspace_iff]
        apply Subtype.ext; apply Sl2C.mk_eq
        · change x.1.e * 0 - x.1.f * 0 = (0 : ℂ) * 1; simp
        · change 2 * (x.1.h * 0 - x.1.e * 1) = (0 : ℂ) * 0; simp [hxe]
        · change 2 * (x.1.f * 1 - x.1.h * 0) = (0 : ℂ) * 0; simp [hxf]
      have hE_eig : ER ∈ Module.End.eigenspace (LieAlgebra.ad ℝ (RealForm σ hσ) x) (2 * c) := by
        rw [Module.End.mem_eigenspace_iff]
        apply Subtype.ext; apply Sl2C.mk_eq
        · change x.1.e * 0 - x.1.f * 1 = ((2 * c : ℝ) : ℂ) * 0; rw [hxf]; ring
        · change 2 * (x.1.h * 1 - x.1.e * 0) = ((2 * c : ℝ) : ℂ) * 1
          rw [hxe, ← hxh]; push_cast; ring
        · change 2 * (x.1.f * 0 - x.1.h * 0) = ((2 * c : ℝ) : ℂ) * 0; ring
      have hF_eig : FR ∈ Module.End.eigenspace (LieAlgebra.ad ℝ (RealForm σ hσ) x) (-2 * c) := by
        rw [Module.End.mem_eigenspace_iff]
        apply Subtype.ext; apply Sl2C.mk_eq
        · change x.1.e * 1 - x.1.f * 0 = ((-2 * c : ℝ) : ℂ) * 0; rw [hxe]; ring
        · change 2 * (x.1.h * 0 - x.1.e * 0) = ((-2 * c : ℝ) : ℂ) * 0; ring
        · change 2 * (x.1.f * 0 - x.1.h * 1) = ((-2 * c : ℝ) : ℂ) * 1
          rw [hxf, ← hxh]; push_cast; ring
      rw [decomp_realForm y]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 hH_eig)
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (2 * c) hE_eig)
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-2 * c) hF_eig)
    · -- finrank ℝ a = 1
      have ha_eq : a.toSubmodule = Submodule.span ℝ ({HR} : Set (RealForm σ hσ)) := by
        ext x
        rw [Submodule.mem_span_singleton]
        constructor
        · intro hx
          refine ⟨x.1.h.re, ?_⟩
          have hxh : (x.1.h.re : ℂ) = x.1.h := real_part_eq (congrArg Sl2C.h x.2)
          apply Subtype.ext; apply Sl2C.mk_eq
          · change (x.1.h.re : ℂ) * 1 = x.1.h; simp [hxh]
          · change (x.1.h.re : ℂ) * 0 = x.1.e; simp [hx.1]
          · change (x.1.h.re : ℂ) * 0 = x.1.f; simp [hx.2]
        · rintro ⟨r, rfl⟩
          exact ⟨by change (r : ℂ) * 0 = 0; simp, by change (r : ℂ) * 0 = 0; simp⟩
      have hHR0 : HR ≠ 0 := fun h => H_ne_zero (congrArg Subtype.val h)
      change Module.finrank ℝ a.toSubmodule = 1
      rw [ha_eq, finrank_span_singleton hHR0]
  · -- Every abelian subalgebra of `RealForm σ hσ` has finrank ≤ 1
    intro a ⟨hab, _⟩
    by_cases hbot : a.toSubmodule = ⊥
    · change Module.finrank ℝ a.toSubmodule ≤ 1
      rw [hbot, finrank_bot]; exact Nat.zero_le 1
    · obtain ⟨x, hxa, hx0⟩ : ∃ x ∈ a, x ≠ 0 := by
        by_contra h; push Not at h
        apply hbot; rw [eq_bot_iff]; intro y hy; exact h y hy
      have hle : a.toSubmodule ≤ Submodule.span ℝ ({x} : Set (RealForm σ hσ)) := by
        intro y hya
        rw [Submodule.mem_span_singleton]
        have hcomm : ⁅(⟨x, hxa⟩ : a), (⟨y, hya⟩ : a)⁆ = 0 := hab.trivial ⟨x, hxa⟩ ⟨y, hya⟩
        have hc1 : x.1.e * y.1.f - x.1.f * y.1.e = 0 :=
          congrArg (fun z : a => z.1.1.h) hcomm
        have hc2 : 2 * (x.1.h * y.1.e - x.1.e * y.1.h) = 0 :=
          congrArg (fun z : a => z.1.1.e) hcomm
        have hc3 : 2 * (x.1.f * y.1.h - x.1.h * y.1.f) = 0 :=
          congrArg (fun z : a => z.1.1.f) hcomm
        have hxh : (x.1.h.re : ℂ) = x.1.h := real_part_eq (congrArg Sl2C.h x.2)
        have hxe : (x.1.e.re : ℂ) = x.1.e := real_part_eq (congrArg Sl2C.e x.2)
        have hxf : (x.1.f.re : ℂ) = x.1.f := real_part_eq (congrArg Sl2C.f x.2)
        have hyh : (y.1.h.re : ℂ) = y.1.h := real_part_eq (congrArg Sl2C.h y.2)
        have hye : (y.1.e.re : ℂ) = y.1.e := real_part_eq (congrArg Sl2C.e y.2)
        have hyf : (y.1.f.re : ℂ) = y.1.f := real_part_eq (congrArg Sl2C.f y.2)
        by_cases h1 : x.1.h ≠ 0
        · refine ⟨y.1.h.re / x.1.h.re, ?_⟩
          have hr : ((y.1.h.re / x.1.h.re : ℝ) : ℂ) = y.1.h / x.1.h := by
            push_cast; rw [hyh, hxh]
          apply Subtype.ext; apply Sl2C.mk_eq
          · change ((y.1.h.re / x.1.h.re : ℝ) : ℂ) * x.1.h = y.1.h
            rw [hr, div_mul_cancel₀ _ h1]
          · change ((y.1.h.re / x.1.h.re : ℝ) : ℂ) * x.1.e = y.1.e
            rw [hr, div_mul_eq_mul_div, div_eq_iff h1]
            linear_combination -(1 / 2 : ℂ) * hc2
          · change ((y.1.h.re / x.1.h.re : ℝ) : ℂ) * x.1.f = y.1.f
            rw [hr, div_mul_eq_mul_div, div_eq_iff h1]
            linear_combination (1 / 2 : ℂ) * hc3
        · push Not at h1
          by_cases h2 : x.1.e ≠ 0
          · refine ⟨y.1.e.re / x.1.e.re, ?_⟩
            have hr : ((y.1.e.re / x.1.e.re : ℝ) : ℂ) = y.1.e / x.1.e := by
              push_cast; rw [hye, hxe]
            apply Subtype.ext; apply Sl2C.mk_eq
            · change ((y.1.e.re / x.1.e.re : ℝ) : ℂ) * x.1.h = y.1.h
              rw [h1, mul_zero]
              have : -2 * x.1.e * y.1.h = 0 := by linear_combination hc2 - 2 * y.1.e * h1
              have h2' : (-2 : ℂ) * x.1.e ≠ 0 := mul_ne_zero (by norm_num) h2
              exact ((mul_eq_zero.mp this).resolve_left h2').symm
            · change ((y.1.e.re / x.1.e.re : ℝ) : ℂ) * x.1.e = y.1.e
              rw [hr, div_mul_cancel₀ _ h2]
            · change ((y.1.e.re / x.1.e.re : ℝ) : ℂ) * x.1.f = y.1.f
              rw [hr, div_mul_eq_mul_div, div_eq_iff h2]
              linear_combination -hc1
          · push Not at h2
            have h3 : x.1.f ≠ 0 := by
              intro hf0; exact hx0 (Subtype.ext (by apply Sl2C.mk_eq <;> assumption))
            refine ⟨y.1.f.re / x.1.f.re, ?_⟩
            have hr : ((y.1.f.re / x.1.f.re : ℝ) : ℂ) = y.1.f / x.1.f := by
              push_cast; rw [hyf, hxf]
            apply Subtype.ext; apply Sl2C.mk_eq
            · change ((y.1.f.re / x.1.f.re : ℝ) : ℂ) * x.1.h = y.1.h
              rw [h1, mul_zero]
              have : 2 * x.1.f * y.1.h = 0 := by linear_combination hc3 + 2 * y.1.f * h1
              have h3' : (2 : ℂ) * x.1.f ≠ 0 := mul_ne_zero (by norm_num) h3
              exact ((mul_eq_zero.mp this).resolve_left h3').symm
            · change ((y.1.f.re / x.1.f.re : ℝ) : ℂ) * x.1.e = y.1.e
              rw [h2, mul_zero]
              have : -x.1.f * y.1.e = 0 := by linear_combination hc1 - y.1.f * h2
              have h3' : -x.1.f ≠ 0 := neg_ne_zero.mpr h3
              exact ((mul_eq_zero.mp this).resolve_left h3').symm
            · change ((y.1.f.re / x.1.f.re : ℝ) : ℂ) * x.1.f = y.1.f
              rw [hr, div_mul_cancel₀ _ h3]
      change Module.finrank ℝ a.toSubmodule ≤ 1
      calc Module.finrank ℝ a.toSubmodule
          ≤ Module.finrank ℝ (Submodule.span ℝ ({x} : Set (RealForm σ hσ))) :=
            Submodule.finrank_mono hle
        _ = 1 := finrank_span_singleton hx0

/-- General eigenvector formula for `expEnd`: if `T v = c • v`, then `expEnd T v = exp c • v`. -/
lemma expEnd_of_eigenvector {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (T : V →ₗ[𝕜] V) (v : V) (c : 𝕜) (hv : T v = c • v) :
    expEnd (𝕜 := 𝕜) T v = NormedSpace.exp c • v := by
  unfold expEnd
  set b := Module.finBasis 𝕜 V
  set e := b.equivFun
  set M : (Fin (Module.finrank 𝕜 V) → 𝕜) →L[𝕜] (Fin (Module.finrank 𝕜 V) → 𝕜) :=
    ((e.toLinearMap.comp T).comp e.symm.toLinearMap).toContinuousLinearMap
  have hM : M (e v) = c • e v := by
    change e (T (e.symm (e v))) = c • e v
    rw [e.symm_apply_apply, hv, map_smul]
  have hMpow : ∀ n : ℕ, (M ^ n) (e v) = c ^ n • e v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hM, smul_smul, ← pow_succ]
  have hsum : HasSum (fun n : ℕ => ((n.factorial : 𝕜)⁻¹ • (M ^ n)) (e v))
      ((NormedSpace.exp M) (e v)) := by
    have h1 := NormedSpace.expSeries_hasSum_exp (𝕂 := 𝕜) M
    have h2 := (ContinuousLinearMap.apply 𝕜 (Fin (Module.finrank 𝕜 V) → 𝕜) (e v)).hasSum h1
    exact h2.congr_fun fun n => by
      simp [NormedSpace.expSeries_apply_eq]
  have hsum' : HasSum (fun n : ℕ => ((n.factorial : 𝕜)⁻¹ • c ^ n) • e v)
      (NormedSpace.exp c • e v) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp c
    have h2 := (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (e v)).hasSum h1
    exact h2.congr_fun fun n => by
      simp [smul_eq_mul, div_eq_inv_mul]
  have hterm : (fun n : ℕ => ((n.factorial : 𝕜)⁻¹ • (M ^ n)) (e v)) =
      (fun n : ℕ => ((n.factorial : 𝕜)⁻¹ • c ^ n) • e v) := by
    funext n
    simp [hMpow n, smul_smul]
  rw [hterm] at hsum
  have heq : (NormedSpace.exp M) (e v) = NormedSpace.exp c • e v := hsum.unique hsum'
  change e.symm ((NormedSpace.exp M) (e v)) = NormedSpace.exp c • v
  rw [heq, map_smul, e.symm_apply_apply]

/-- The outer automorphism `g₀(h, e, f) = (h, -e, -f)` of `sl₂(ℂ)`. -/
def g0 : Sl2C ≃ₗ[ℂ] Sl2C where
  toFun x := ⟨x.h, -x.e, -x.f⟩
  invFun x := ⟨x.h, -x.e, -x.f⟩
  left_inv x := by apply Sl2C.mk_eq <;> simp
  right_inv x := by apply Sl2C.mk_eq <;> simp
  map_add' x y := by apply Sl2C.mk_eq <;> simp <;> ring
  map_smul' c x := by apply Sl2C.mk_eq <;> simp

lemma g0_comm_σ (x : Sl2C) : σ (g0 x) = g0 (σ x) := by
  apply Sl2C.mk_eq <;> simp [σ, g0]

lemma g0_mem_levi : g0 ∈ leviSubgroup bPos bNeg := by
  have hg0_inner : g0 ∈ innerAut ℂ Sl2C := by
    apply Subgroup.subset_closure
    refine ⟨fun x y => by apply Sl2C.mk_eq <;> simp [g0] <;> ring, ((Complex.I * Real.pi / 2) : ℂ) • H, ?_⟩
    set x0 : Sl2C := ((Complex.I * Real.pi / 2) : ℂ) • H
    have hH : expEnd (𝕜 := ℂ) (LieAlgebra.ad ℂ Sl2C x0) H = g0 H := by
      rw [expEnd_of_eigenvector _ H 0 (by apply Sl2C.mk_eq <;> simp [x0, H])]
      simp [NormedSpace.exp_zero, g0, H]
    have hE : expEnd (𝕜 := ℂ) (LieAlgebra.ad ℂ Sl2C x0) E = g0 E := by
      have heig : LieAlgebra.ad ℂ Sl2C x0 E = (Complex.I * Real.pi) • E := by
        apply Sl2C.mk_eq <;> simp [x0, H, E]
      rw [expEnd_of_eigenvector _ E (Complex.I * Real.pi) heig,
        Complex.exp_eq_exp_ℂ.symm, mul_comm Complex.I _, Complex.exp_pi_mul_I]
      apply Sl2C.mk_eq <;> simp [g0, E]
    have hF : expEnd (𝕜 := ℂ) (LieAlgebra.ad ℂ Sl2C x0) F = g0 F := by
      have heig : LieAlgebra.ad ℂ Sl2C x0 F = (-(Complex.I * Real.pi)) • F := by
        apply Sl2C.mk_eq <;> simp [x0, H, F]
      rw [expEnd_of_eigenvector _ F (-(Complex.I * Real.pi)) heig,
        Complex.exp_eq_exp_ℂ.symm, Complex.exp_neg, mul_comm Complex.I _, Complex.exp_pi_mul_I]
      apply Sl2C.mk_eq <;> simp [g0, F]
    intro y
    have hy : y = y.h • H + y.e • E + y.f • F := by apply Sl2C.mk_eq <;> simp [H, E, F]
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [map_add, map_smul, hH, hE, hF]
  refine ⟨⟨hg0_inner, ?_⟩, ⟨hg0_inner, ?_⟩⟩
  · intro x; change x.f = 0 ↔ -x.f = 0; simp
  · intro x; change x.e = 0 ↔ -x.e = 0; simp

/-- Embedding of `RealForm σ hσ` into `2 × 2` real traceless matrices. -/
def toMat (x : RealForm σ hσ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x.1.h.re, x.1.e.re; x.1.f.re, -x.1.h.re]

lemma toMat_add (x y : RealForm σ hσ) : toMat (x + y) = toMat x + toMat y := by
  have h1 : (x + y).1 = x.1 + y.1 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, h1] <;> ring

lemma toMat_smul (c : ℝ) (x : RealForm σ hσ) : toMat (c • x) = c • toMat x := by
  ext i j
  fin_cases i <;> fin_cases j
  · change ((c : ℂ) * x.1.h).re = c * x.1.h.re; exact Complex.re_ofReal_mul c x.1.h
  · change ((c : ℂ) * x.1.e).re = c * x.1.e.re; exact Complex.re_ofReal_mul c x.1.e
  · change ((c : ℂ) * x.1.f).re = c * x.1.f.re; exact Complex.re_ofReal_mul c x.1.f
  · change -((c : ℂ) * x.1.h).re = c * -x.1.h.re; rw [Complex.re_ofReal_mul]; ring

lemma toMat_lie (x y : RealForm σ hσ) :
    toMat ⁅x, y⁆ = toMat x * toMat y - toMat y * toMat x := by
  have hxh : (x.1.h.re : ℂ) = x.1.h := real_part_eq (congrArg Sl2C.h x.2)
  have hxe : (x.1.e.re : ℂ) = x.1.e := real_part_eq (congrArg Sl2C.e x.2)
  have hxf : (x.1.f.re : ℂ) = x.1.f := real_part_eq (congrArg Sl2C.f x.2)
  have hyh : (y.1.h.re : ℂ) = y.1.h := real_part_eq (congrArg Sl2C.h y.2)
  have hye : (y.1.e.re : ℂ) = y.1.e := real_part_eq (congrArg Sl2C.e y.2)
  have hyf : (y.1.f.re : ℂ) = y.1.f := real_part_eq (congrArg Sl2C.f y.2)
  have hlie_h : (⁅x, y⁆.1.h).re = x.1.e.re * y.1.f.re - x.1.f.re * y.1.e.re := by
    have : ⁅x, y⁆.1.h = ((x.1.e.re * y.1.f.re - x.1.f.re * y.1.e.re : ℝ) : ℂ) := by
      change x.1.e * y.1.f - x.1.f * y.1.e = _
      push_cast; rw [hxe, hyf, hxf, hye]
    rw [this, Complex.ofReal_re]
  have hlie_e : (⁅x, y⁆.1.e).re = 2 * (x.1.h.re * y.1.e.re - x.1.e.re * y.1.h.re) := by
    have : ⁅x, y⁆.1.e = ((2 * (x.1.h.re * y.1.e.re - x.1.e.re * y.1.h.re) : ℝ) : ℂ) := by
      change 2 * (x.1.h * y.1.e - x.1.e * y.1.h) = _
      push_cast; rw [hxh, hye, hxe, hyh]
    rw [this, Complex.ofReal_re]
  have hlie_f : (⁅x, y⁆.1.f).re = 2 * (x.1.f.re * y.1.h.re - x.1.h.re * y.1.f.re) := by
    have : ⁅x, y⁆.1.f = ((2 * (x.1.f.re * y.1.h.re - x.1.h.re * y.1.f.re) : ℝ) : ℂ) := by
      change 2 * (x.1.f * y.1.h - x.1.h * y.1.f) = _
      push_cast; rw [hxf, hyh, hxh, hyf]
    rw [this, Complex.ofReal_re]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.mul_apply, Fin.sum_univ_two, hlie_h, hlie_e, hlie_f] <;> ring

/-- Subgroup of `GL(sl₂(ℝ))` consisting of automorphisms induced by conjugation by `SL₂(ℝ)`. -/
def sl2ConjSubgroup : Subgroup (RealForm σ hσ ≃ₗ[ℝ] RealForm σ hσ) where
  carrier := {φ | ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.det = 1 ∧
    ∀ y : RealForm σ hσ, toMat (φ y) * A = A * toMat y}
  one_mem' := ⟨1, Matrix.det_one, fun y => by simp⟩
  mul_mem' := by
    rintro φ₁ φ₂ ⟨A₁, hdet₁, h₁⟩ ⟨A₂, hdet₂, h₂⟩
    refine ⟨A₁ * A₂, by rw [Matrix.det_mul, hdet₁, hdet₂, mul_one], fun y => ?_⟩
    change toMat (φ₁ (φ₂ y)) * (A₁ * A₂) = (A₁ * A₂) * toMat y
    rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc]
  inv_mem' := by
    rintro φ ⟨A, hdet, h⟩
    have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
    refine ⟨A⁻¹, by rw [Matrix.det_nonsing_inv, hdet, Ring.inverse_one], fun y => ?_⟩
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
    have hmul' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
    have hy := h (φ.symm y)
    simp only [LinearEquiv.apply_symm_apply] at hy
    calc toMat (φ.symm y) * A⁻¹
        = A⁻¹ * (A * toMat (φ.symm y)) * A⁻¹ := by
            rw [← Matrix.mul_assoc, hmul', Matrix.one_mul]
      _ = A⁻¹ * (toMat y * A) * A⁻¹ := by rw [← hy]
      _ = A⁻¹ * toMat y * (A * A⁻¹) := by simp [Matrix.mul_assoc]
      _ = A⁻¹ * toMat y := by rw [hmul, Matrix.mul_one]

/-- Cubic relation for `ad x` on `sl₂(ℝ)`: `(ad x)³ = 4d • (ad x)` where `d = h² + ef`. -/
lemma ad_cube (x : RealForm σ hσ) :
    let T := LieAlgebra.ad ℝ (RealForm σ hσ) x
    let d : ℝ := x.1.h.re ^ 2 + x.1.e.re * x.1.f.re
    T ^ 3 = (4 * d) • T := by
  intro T d
  ext y
  have htoMat_inj : Function.Injective toMat := by
    intro a b hab
    have h00 := congrFun (congrFun hab 0) 0
    have h01 := congrFun (congrFun hab 0) 1
    have h10 := congrFun (congrFun hab 1) 0
    simp only [toMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h01 h10
    rw [decomp_realForm a, decomp_realForm b, h00, h01, h10]
  apply htoMat_inj
  change toMat ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = toMat ((4 * d) • ⁅x, y⁆)
  rw [toMat_smul, toMat_lie, toMat_lie, toMat_lie]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, d, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit formula for `NormedSpace.exp M` when `M³ = 0`. -/
lemma exp_of_cube_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : A) (hM : M ^ 3 = 0) :
    NormedSpace.exp M = 1 + M + (2⁻¹ : ℝ) • M ^ 2 := by
  have hpow : ∀ n ≥ 3, M ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, hM, zero_mul]
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) M]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ, Nat.factorial]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [hpow n hn]

/-- Explicit formula for `NormedSpace.exp M` when `M³ = (2r)² • M` with `r > 0`. -/
lemma exp_of_cube_pos {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : A) (r : ℝ) (hr : 0 < r) (hM : M ^ 3 = (4 * r ^ 2) • M) :
    NormedSpace.exp M =
      1 + (Real.sinh (2 * r) / (2 * r)) • M +
        ((Real.cosh (2 * r) - 1) / (4 * r ^ 2)) • M ^ 2 := by
  have h2r : 2 * r ≠ 0 := by linarith
  have h4r : 4 * r ^ 2 ≠ 0 := by positivity
  have hpow : ∀ n ≥ 1, M ^ n =
      (((2 * r) ^ n - (-(2 * r)) ^ n) / (4 * r)) • M +
      (((2 * r) ^ n + (-(2 * r)) ^ n) / (8 * r ^ 2)) • M ^ 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero =>
      simp only [zero_add, pow_one]
      have h1 : (2 * r - -(2 * r)) / (4 * r) = 1 := by field_simp; ring
      have h2 : (2 * r + -(2 * r)) / (8 * r ^ 2) = 0 := by ring
      rw [h1, h2, one_smul, zero_smul, add_zero]
    | succ k ih =>
      have hk : k + 1 ≥ 1 := Nat.succ_pos k
      rw [pow_succ', ih hk, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
      have hM2 : M * M = M ^ 2 := (sq M).symm
      have hM3 : M * M ^ 2 = M ^ 3 := (pow_succ' M 2).symm
      rw [hM2, hM3, hM, smul_smul, add_comm]
      congr 1
      · congr 1; field_simp; ring
      · congr 1; field_simp; ring
  have hpos : HasSum (fun n : ℕ => (2 * r) ^ n / (n.factorial : ℝ)) (Real.exp (2 * r)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (2 * r)
  have hneg : HasSum (fun n : ℕ => (-(2 * r)) ^ n / (n.factorial : ℝ)) (Real.exp (-(2 * r))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(2 * r))
  have hsinh : HasSum (fun n : ℕ => ((2 * r) ^ n - (-(2 * r)) ^ n) / (n.factorial : ℝ) / (4 * r))
      (Real.sinh (2 * r) / (2 * r)) := by
    have h1 := (hpos.sub hneg).div_const (4 * r)
    have hval : (Real.exp (2 * r) - Real.exp (-(2 * r))) / (4 * r) =
        Real.sinh (2 * r) / (2 * r) := by rw [Real.sinh_eq]; field_simp; ring
    rw [hval] at h1
    exact h1.congr_fun fun n => by simp [sub_div]
  have hcosh : HasSum (fun n : ℕ => ((2 * r) ^ n + (-(2 * r)) ^ n) / (n.factorial : ℝ) / (8 * r ^ 2))
      (Real.cosh (2 * r) / (4 * r ^ 2)) := by
    have h1 := (hpos.add hneg).div_const (8 * r ^ 2)
    have hval : (Real.exp (2 * r) + Real.exp (-(2 * r))) / (8 * r ^ 2) =
        Real.cosh (2 * r) / (4 * r ^ 2) := by rw [Real.cosh_eq]; field_simp; ring
    rw [hval] at h1
    exact h1.congr_fun fun n => by simp [add_div]
  have hsumM := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) M).hasSum hsinh
  have hsumM2 := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (M ^ 2)).hasSum hcosh
  have hcomb := hsumM.add hsumM2
  have hdiff : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n -
      ((((2 * r) ^ n - (-(2 * r)) ^ n) / (n.factorial : ℝ) / (4 * r)) • M +
       (((2 * r) ^ n + (-(2 * r)) ^ n) / (n.factorial : ℝ) / (8 * r ^ 2)) • M ^ 2))
      (1 - (1 / (4 * r ^ 2)) • M ^ 2) := by
    have h0 : ∀ n ≠ 0, (n.factorial : ℝ)⁻¹ • M ^ n -
        ((((2 * r) ^ n - (-(2 * r)) ^ n) / (n.factorial : ℝ) / (4 * r)) • M +
         (((2 * r) ^ n + (-(2 * r)) ^ n) / (n.factorial : ℝ) / (8 * r ^ 2)) • M ^ 2) = 0 := by
      intro n hn
      rw [hpow n (Nat.pos_of_ne_zero hn), smul_add, smul_smul, smul_smul]
      have ha : (n.factorial : ℝ)⁻¹ * (((2 * r) ^ n - (-(2 * r)) ^ n) / (4 * r)) =
          ((2 * r) ^ n - (-(2 * r)) ^ n) / (n.factorial : ℝ) / (4 * r) := by ring
      have hb : (n.factorial : ℝ)⁻¹ * (((2 * r) ^ n + (-(2 * r)) ^ n) / (8 * r ^ 2)) =
          ((2 * r) ^ n + (-(2 * r)) ^ n) / (n.factorial : ℝ) / (8 * r ^ 2) := by ring
      rw [ha, hb, sub_self]
    have hs := hasSum_single (b := 0) (f := fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n -
      ((((2 * r) ^ n - (-(2 * r)) ^ n) / (n.factorial : ℝ) / (4 * r)) • M +
       (((2 * r) ^ n + (-(2 * r)) ^ n) / (n.factorial : ℝ) / (8 * r ^ 2)) • M ^ 2)) h0
    have hval : ((0 : ℕ).factorial : ℝ)⁻¹ • M ^ 0 -
        ((((2 * r) ^ 0 - (-(2 * r)) ^ 0) / ((0 : ℕ).factorial : ℝ) / (4 * r)) • M +
         (((2 * r) ^ 0 + (-(2 * r)) ^ 0) / ((0 : ℕ).factorial : ℝ) / (8 * r ^ 2)) • M ^ 2) =
        1 - (1 / (4 * r ^ 2)) • M ^ 2 := by
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, sub_self,
        zero_div, zero_smul, zero_add, div_one]
      congr 1; congr 1; field_simp; ring
    rwa [hval] at hs
  have hexp : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n)
      ((1 - (1 / (4 * r ^ 2)) • M ^ 2) +
       ((Real.sinh (2 * r) / (2 * r)) • M + (Real.cosh (2 * r) / (4 * r ^ 2)) • M ^ 2)) := by
    simpa [sub_add_cancel] using hdiff.add hcomb
  have hexp0 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n) (NormedSpace.exp M) := by
    exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) M).congr_fun fun n => by
      simp [NormedSpace.expSeries_apply_eq]
  rw [hexp0.unique hexp]
  have hsub : (Real.cosh (2 * r) - 1) / (4 * r ^ 2) =
      Real.cosh (2 * r) / (4 * r ^ 2) - 1 / (4 * r ^ 2) := by ring
  rw [hsub, sub_smul]
  abel

/-- Explicit formula for `NormedSpace.exp M` when `M³ = -(2r)² • M` with `r > 0`. -/
lemma exp_of_cube_neg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : A) (r : ℝ) (hr : 0 < r) (hM : M ^ 3 = (-(4 * r ^ 2)) • M) :
    NormedSpace.exp M =
      1 + (Real.sin (2 * r) / (2 * r)) • M +
        ((1 - Real.cos (2 * r)) / (4 * r ^ 2)) • M ^ 2 := by
  have h2r : 2 * r ≠ 0 := by linarith
  have h4r : 4 * r ^ 2 ≠ 0 := by positivity
  set z : ℂ := ((2 * r : ℝ) : ℂ) * Complex.I
  have hpow : ∀ n ≥ 1, M ^ n =
      ((z ^ n).im / (2 * r)) • M + (-((z ^ n).re) / (4 * r ^ 2)) • M ^ 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero =>
      simp only [zero_add, pow_one, z]
      have hre : (((2 * r : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      have him : (((2 * r : ℝ) : ℂ) * Complex.I).im = 2 * r := by simp
      rw [hre, him, div_self h2r, neg_zero, zero_div, one_smul, zero_smul, add_zero]
    | succ k ih =>
      have hk : k + 1 ≥ 1 := Nat.succ_pos k
      rw [pow_succ', ih hk, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
      have hM2 : M * M = M ^ 2 := (sq M).symm
      have hM3 : M * M ^ 2 = M ^ 3 := (pow_succ' M 2).symm
      rw [hM2, hM3, hM, smul_smul, add_comm]
      have hre : (z ^ (k + 1 + 1)).re = -(2 * r) * (z ^ (k + 1)).im := by
        rw [pow_succ, Complex.mul_re]; simp [z]; ring
      have him : (z ^ (k + 1 + 1)).im = (2 * r) * (z ^ (k + 1)).re := by
        rw [pow_succ, Complex.mul_im]; simp [z]; ring
      rw [hre, him]
      congr 1
      · congr 1; field_simp
      · congr 1; field_simp; ring
  have hcexp : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  have hsin : HasSum (fun n : ℕ => (z ^ n).im / (n.factorial : ℝ) / (2 * r))
      (Real.sin (2 * r) / (2 * r)) := by
    have h1 := (Complex.imCLM.hasSum hcexp).div_const (2 * r)
    have hval : (Complex.imCLM (Complex.exp z)) / (2 * r) = Real.sin (2 * r) / (2 * r) := by
      rw [Complex.imCLM_apply, show z = ((2 * r : ℝ) : ℂ) * Complex.I from rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hval] at h1
    exact h1.congr_fun fun n => by
      simp only [Complex.imCLM_apply]
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
  have hcos : HasSum (fun n : ℕ => -((z ^ n).re) / (n.factorial : ℝ) / (4 * r ^ 2))
      (-(Real.cos (2 * r)) / (4 * r ^ 2)) := by
    have h1 := ((Complex.reCLM.hasSum hcexp).neg).div_const (4 * r ^ 2)
    have hval : -(Complex.reCLM (Complex.exp z)) / (4 * r ^ 2) =
        -(Real.cos (2 * r)) / (4 * r ^ 2) := by
      rw [Complex.reCLM_apply, show z = ((2 * r : ℝ) : ℂ) * Complex.I from rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hval] at h1
    exact h1.congr_fun fun n => by
      simp only [Complex.reCLM_apply]
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, neg_div]
  have hsumM := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) M).hasSum hsin
  have hsumM2 := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (M ^ 2)).hasSum hcos
  have hcomb := hsumM.add hsumM2
  have hdiff : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n -
      (((z ^ n).im / (n.factorial : ℝ) / (2 * r)) • M +
       (-((z ^ n).re) / (n.factorial : ℝ) / (4 * r ^ 2)) • M ^ 2))
      (1 + (1 / (4 * r ^ 2)) • M ^ 2) := by
    have h0 : ∀ n ≠ 0, (n.factorial : ℝ)⁻¹ • M ^ n -
        (((z ^ n).im / (n.factorial : ℝ) / (2 * r)) • M +
         (-((z ^ n).re) / (n.factorial : ℝ) / (4 * r ^ 2)) • M ^ 2) = 0 := by
      intro n hn
      rw [hpow n (Nat.pos_of_ne_zero hn), smul_add, smul_smul, smul_smul]
      have ha : (n.factorial : ℝ)⁻¹ * ((z ^ n).im / (2 * r)) =
          (z ^ n).im / (n.factorial : ℝ) / (2 * r) := by ring
      have hb : (n.factorial : ℝ)⁻¹ * (-((z ^ n).re) / (4 * r ^ 2)) =
          -((z ^ n).re) / (n.factorial : ℝ) / (4 * r ^ 2) := by ring
      rw [ha, hb, sub_self]
    have hs := hasSum_single (b := 0) (f := fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n -
      (((z ^ n).im / (n.factorial : ℝ) / (2 * r)) • M +
       (-((z ^ n).re) / (n.factorial : ℝ) / (4 * r ^ 2)) • M ^ 2)) h0
    have hval : ((0 : ℕ).factorial : ℝ)⁻¹ • M ^ 0 -
        (((z ^ 0).im / ((0 : ℕ).factorial : ℝ) / (2 * r)) • M +
         (-((z ^ 0).re) / ((0 : ℕ).factorial : ℝ) / (4 * r ^ 2)) • M ^ 2) =
        1 + (1 / (4 * r ^ 2)) • M ^ 2 := by
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        Complex.one_im, Complex.one_re, zero_div, zero_smul, zero_add, div_one, neg_div, neg_smul,
        sub_neg_eq_add]
    rwa [hval] at hs
  have hexp : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n)
      ((1 + (1 / (4 * r ^ 2)) • M ^ 2) +
       ((Real.sin (2 * r) / (2 * r)) • M + (-(Real.cos (2 * r)) / (4 * r ^ 2)) • M ^ 2)) := by
    simpa [sub_add_cancel] using hdiff.add hcomb
  have hexp0 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n) (NormedSpace.exp M) := by
    exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) M).congr_fun fun n => by
      simp [NormedSpace.expSeries_apply_eq]
  rw [hexp0.unique hexp]
  have hsub : (1 - Real.cos (2 * r)) / (4 * r ^ 2) =
      1 / (4 * r ^ 2) + -(Real.cos (2 * r)) / (4 * r ^ 2) := by ring
  rw [hsub, add_smul]
  abel

/-- Every inner automorphism of `sl₂(ℝ)` lies in `sl2ConjSubgroup`. -/
lemma innerAut_le_sl2Conj : innerAut ℝ (RealForm σ hσ) ≤ sl2ConjSubgroup := by
  rw [innerAut, Subgroup.closure_le]
  rintro φ ⟨_, x, hφ⟩
  set T : RealForm σ hσ →ₗ[ℝ] RealForm σ hσ := LieAlgebra.ad ℝ (RealForm σ hσ) x
  set d : ℝ := x.1.h.re ^ 2 + x.1.e.re * x.1.f.re
  set b := Module.finBasis ℝ (RealForm σ hσ)
  set e := b.equivFun
  set M : (Fin (Module.finrank ℝ (RealForm σ hσ)) → ℝ) →L[ℝ]
      (Fin (Module.finrank ℝ (RealForm σ hσ)) → ℝ) :=
    ((e.toLinearMap.comp T).comp e.symm.toLinearMap).toContinuousLinearMap
  have hMpow : ∀ k : ℕ, ∀ y : RealForm σ hσ, e.symm ((M ^ k) (e y)) = (T ^ k) y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, pow_succ', Module.End.mul_apply]
      have : e.symm (M ((M ^ k) (e y))) = T (e.symm ((M ^ k) (e y))) := by
        change e.symm (e (T (e.symm ((M ^ k) (e y))))) = _
        rw [e.symm_apply_apply]
      rw [this, ih]
  have hM3 : M ^ 3 = (4 * d) • M := by
    ext v i
    have hT3 : T ^ 3 = (4 * d) • T := ad_cube x
    have h1 := congrArg (fun u => e u i) (hMpow 3 (e.symm v))
    have h2 := congrArg (fun u => e u i) (hMpow 1 (e.symm v))
    simp only [e.apply_symm_apply, pow_one] at h1 h2
    rw [h1, hT3, LinearMap.smul_apply, map_smul, Pi.smul_apply, ← h2]
    rfl
  have hX2 : toMat x * toMat x = d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, d, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hconj : ∀ (α β c s : ℝ),
      (∀ y, φ y = y + α • T y + β • (T ^ 2) y) →
      c ^ 2 - d * s ^ 2 = 1 →
      c * s = α →
      s ^ 2 = 2 * β →
      φ ∈ sl2ConjSubgroup := by
    intro α β c s hφ' hdet hα hβ
    set X := toMat x
    set A : Matrix (Fin 2) (Fin 2) ℝ := c • 1 + s • X
    set B : Matrix (Fin 2) (Fin 2) ℝ := c • 1 - s • X
    have hBA : B * A = 1 := by
      simp only [A, B, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hX2, smul_sub, smul_smul]
      have h1 : (c * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (c * s) • X -
          ((s * c) • X + (s * (s * d)) • 1) = (c ^ 2 - d * s ^ 2) • 1 := by
        rw [sub_smul, show c ^ 2 = c * c by ring, show d * s ^ 2 = s * (s * d) by ring,
          show s * c = c * s by ring]
        abel
      have h2 : (c * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (c * s) • X +
          ((s * c) • X - (s * (s * d)) • 1) = (c ^ 2 - d * s ^ 2) • 1 := by
        rw [sub_smul, show c ^ 2 = c * c by ring, show d * s ^ 2 = s * (s * d) by ring,
          show s * c = c * s by ring]
        abel
      rw [h2, hdet, one_smul]
    refine ⟨A, ?_, ?_⟩
    · simp only [A, X, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        toMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
      dsimp [d] at hdet
      linear_combination hdet
    · intro y
      set Y := toMat y
      have hTy : toMat (T y) = X * Y - Y * X := toMat_lie x y
      have hT2y : toMat ((T ^ 2) y) = (2 * d) • Y - (2 : ℝ) • (X * Y * X) := by
        have h1 : toMat ((T ^ 2) y) = X * (X * Y - Y * X) - (X * Y - Y * X) * X := by
          change toMat ⁅x, ⁅x, y⁆⁆ = _
          rw [toMat_lie, toMat_lie]
        rw [h1]
        simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hX2,
          Matrix.smul_mul, Matrix.one_mul]
        have h2 : Y * X * X = d • Y := by
          rw [Matrix.mul_assoc, hX2, Matrix.mul_smul, Matrix.mul_one]
        rw [h2, mul_smul, two_smul, two_smul]
        abel
      have hEq : toMat (φ y) = A * Y * B := by
        rw [hφ' y, toMat_add, toMat_add, toMat_smul, toMat_smul, hTy, hT2y]
        change Y + α • (X * Y - Y * X) + β • ((2 * d) • Y - (2 : ℝ) • (X * Y * X)) = A * Y * B
        simp only [A, B, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
        have h1 : (c * c) • Y + (c * s) • (X * Y) - ((s * c) • (Y * X) + (s * s) • (X * Y * X)) =
            (c ^ 2) • Y + (c * s) • (X * Y - Y * X) - (s ^ 2) • (X * Y * X) := by
          rw [smul_sub, show c ^ 2 = c * c by ring, show s ^ 2 = s * s by ring,
            show s * c = c * s by ring]
          abel
        have h1' : (c * c) • Y - (c * s) • (Y * X) + ((s * c) • (X * Y) - (s * s) • (X * Y * X)) =
            (c ^ 2) • Y + (c * s) • (X * Y - Y * X) - (s ^ 2) • (X * Y * X) := by
          rw [smul_sub, show c ^ 2 = c * c by ring, show s ^ 2 = s * s by ring,
            show s * c = c * s by ring]
          abel
        rw [h1, hα, hβ]
        have h2 : Y + (α • (X * Y) - α • (Y * X)) +
            ((β * (2 * d)) • Y - (β * 2) • (X * Y * X)) =
            (1 + 2 * β * d) • Y + α • (X * Y - Y * X) - (2 * β) • (X * Y * X) := by
          rw [add_smul, one_smul, smul_sub, show β * (2 * d) = 2 * β * d by ring,
            show β * 2 = 2 * β by ring]
          abel
        rw [h2]
        have hc2 : 1 + 2 * β * d = c ^ 2 := by rw [← hβ]; linarith
        rw [hc2]
      rw [hEq, Matrix.mul_assoc, hBA, Matrix.mul_one]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · -- d < 0
    set r : ℝ := Real.sqrt (-d)
    have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hd)
    have hr2 : r ^ 2 = -d := Real.sq_sqrt (le_of_lt (neg_pos.mpr hd))
    have hM3' : M ^ 3 = (-(4 * r ^ 2)) • M := by rw [hM3]; congr 1; linarith
    have hexp := exp_of_cube_neg M r hr hM3'
    refine hconj (Real.sin (2 * r) / (2 * r)) ((1 - Real.cos (2 * r)) / (4 * r ^ 2))
      (Real.cos r) (Real.sin r / r) ?_ ?_ ?_ ?_
    · intro y
      rw [hφ y]
      change e.symm ((NormedSpace.exp M) (e y)) = _
      rw [hexp]
      simp only [add_apply, smul_apply,
        one_apply_eq_self, map_add, map_smul, e.symm_apply_apply]
      rw [show e.symm (M (e y)) = T y by simpa using hMpow 1 y, hMpow 2 y]
    · have hsc := Real.sin_sq_add_cos_sq r
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp; nlinarith [hr2, hsc]
    · rw [Real.sin_two_mul]; have hr0 : r ≠ 0 := ne_of_gt hr; field_simp
    · rw [Real.cos_two_mul r]
      have hsc := Real.sin_sq_add_cos_sq r
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp; nlinarith [hsc]
  · -- d = 0
    have hM3' : M ^ 3 = 0 := by rw [hM3, hd, mul_zero, zero_smul]
    have hexp := exp_of_cube_zero M hM3'
    refine hconj 1 (2⁻¹) 1 1 ?_ ?_ ?_ ?_
    · intro y
      rw [hφ y]
      change e.symm ((NormedSpace.exp M) (e y)) = _
      rw [hexp]
      simp only [add_apply, smul_apply,
        one_apply_eq_self, map_add, map_smul, e.symm_apply_apply, one_smul]
      rw [show e.symm (M (e y)) = T y by simpa using hMpow 1 y, hMpow 2 y]
    · simp [hd]
    · norm_num
    · norm_num
  · -- d > 0
    set r : ℝ := Real.sqrt d
    have hr : 0 < r := Real.sqrt_pos.mpr hd
    have hr2 : r ^ 2 = d := Real.sq_sqrt (le_of_lt hd)
    have hM3' : M ^ 3 = (4 * r ^ 2) • M := by rw [hM3, hr2]
    have hexp := exp_of_cube_pos M r hr hM3'
    refine hconj (Real.sinh (2 * r) / (2 * r)) ((Real.cosh (2 * r) - 1) / (4 * r ^ 2))
      (Real.cosh r) (Real.sinh r / r) ?_ ?_ ?_ ?_
    · intro y
      rw [hφ y]
      change e.symm ((NormedSpace.exp M) (e y)) = _
      rw [hexp]
      simp only [add_apply, smul_apply,
        one_apply_eq_self, map_add, map_smul, e.symm_apply_apply]
      rw [show e.symm (M (e y)) = T y by simpa using hMpow 1 y, hMpow 2 y]
    · have hsc := Real.cosh_sq_sub_sinh_sq r
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp; nlinarith [hr2, hsc]
    · rw [Real.sinh_two_mul]; have hr0 : r ≠ 0 := ne_of_gt hr; field_simp
    · rw [Real.cosh_two_mul r]
      have hsc := Real.cosh_sq_sub_sinh_sq r
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp; nlinarith [hsc]

lemma restrictReal_g0_not_mem_innerAut :
    restrictReal σ hσ g0 g0_comm_σ ∉ innerAut ℝ (RealForm σ hσ) := by
  intro hmem
  obtain ⟨A, hdet, hA⟩ := innerAut_le_sl2Conj hmem
  have hgH : restrictReal σ hσ g0 g0_comm_σ HR = HR := by
    apply Subtype.ext; change g0 H = H; apply Sl2C.mk_eq <;> simp [g0, H]
  have hgE : restrictReal σ hσ g0 g0_comm_σ ER = -ER := by
    apply Subtype.ext; change g0 E = -E; apply Sl2C.mk_eq <;> simp [g0, E]
  have hH : toMat HR * A = A * toMat HR := by simpa [hgH] using hA HR
  have hE : toMat (-ER) * A = A * toMat ER := by simpa [hgE] using hA ER
  have h01 : A 0 1 = 0 := by
    have := congrFun (congrFun hH 0) 1
    simp [HR, H, toMat, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  have h10 : A 1 0 = 0 := by
    have := congrFun (congrFun hH 1) 0
    simp [HR, H, toMat, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  have hdiag : A 1 1 = -A 0 0 := by
    have hnegER : toMat (-ER) = -toMat ER := by
      simpa using toMat_smul (-1 : ℝ) ER
    rw [hnegER] at hE
    have := congrFun (congrFun hE 0) 1
    simp [ER, E, toMat, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  rw [Matrix.det_fin_two, h01, h10, hdiag] at hdet
  nlinarith [sq_nonneg (A 0 0)]

end Sl2C

end OMA.P_mo_64972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64972.main) := by
  intro ⟨h1, _⟩
  exact OMA.P_mo_64972.Sl2C.restrictReal_g0_not_mem_innerAut
    (h1 OMA.P_mo_64972.Sl2C OMA.P_mo_64972.Sl2C.σ OMA.P_mo_64972.Sl2C.hσ
      OMA.P_mo_64972.Sl2C.bPos OMA.P_mo_64972.Sl2C.bNeg
      OMA.P_mo_64972.Sl2C.isMinSigmaParabolic_bPos
      OMA.P_mo_64972.Sl2C.isMinSigmaParabolic_bNeg
      OMA.P_mo_64972.Sl2C.isOppositeParabolic_bPos_bNeg
      OMA.P_mo_64972.Sl2C.hasRealRankOne_realForm
      OMA.P_mo_64972.Sl2C.g0 OMA.P_mo_64972.Sl2C.g0_mem_levi
      OMA.P_mo_64972.Sl2C.g0_comm_σ)
