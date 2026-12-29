import Mathlib

/-!
# Span of parabolic inductions of discrete series representations

Source: https://mathoverflow.net/questions/386058 (David Hansen)

Let `G` be the group of `ℚ_p`-points of a `p`-adic reductive group, `R(G)` the Grothendieck group
of the category `Rep(G)` of finite-length admissible smooth complex representations of `G`, and
`S ⊂ Rep(G)` the set of parabolic inductions `ind_P^G σ` where `P = M U` is a standard parabolic
subgroup (`P = G` allowed) and `σ` is an irreducible (essentially) discrete series representation
of `M`. Property P3 asks whether `S` spans `R(G) ⊗ ℚ`.

We formalize the failure of property P3 for the explicit `p`-adic reductive group `G = SL₂(ℚ_p)`
for every prime `p`.

Formalization notes:
* `SL2 p` is `Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]` with its standard `p`-adic topology.
* Its standard parabolic subgroups are `G = SL₂(ℚ_p)` itself (Levi `G`, unipotent radical `{1}`)
  and the upper-triangular Borel subgroup `Borel p` (Levi `Torus p`, diagonal matrices).
* Since the center of `SL₂(ℚ_p)` is finite (`{±I}`), an irreducible smooth representation of
  `SL₂(ℚ_p)` is (essentially) discrete series iff all its smooth matrix coefficients are
  square-integrable with respect to Haar measure; since each matrix coefficient is right-invariant
  under some open compact subgroup `K ≤ SL₂(ℚ_p)` and `SL₂(ℚ_p)` is unimodular, this is equivalent
  to summability of `‖ℓ (ρ g v)‖ ^ 2` over `SL₂(ℚ_p) ⧸ K`.
* Since `Torus p ≃* ℚ_[p]ˣ` is abelian, every irreducible smooth representation of `Torus p` is
  essentially discrete series; normalized and unnormalized parabolic induction produce the same set
  of representations as `σ` ranges over all irreducible smooth representations of `Torus p`.
-/

namespace OMA.S_mo_386058

open Matrix

/-- The `p`-adic reductive group `SL₂(ℚ_p)`. -/
abbrev SL2 (p : ℕ) [Fact p.Prime] : Type :=
  SpecialLinearGroup (Fin 2) ℚ_[p]

/-- The standard upper-triangular Borel subgroup `B ≤ SL₂(ℚ_p)`. -/
def Borel (p : ℕ) [Fact p.Prime] : Subgroup (SL2 p) where
  carrier := {g : SL2 p | g.1 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change a.1 1 0 = 0 at ha
    change b.1 1 0 = 0 at hb
    change (a.1 * b.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a.1 1 0 = 0 at ha
    change (a⁻¹.1) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [ha]

/-- The standard diagonal maximal torus `T ≤ SL₂(ℚ_p)`. -/
def Torus (p : ℕ) [Fact p.Prime] : Subgroup (SL2 p) where
  carrier := {g : SL2 p | g.1 1 0 = 0 ∧ g.1 0 1 = 0}
  mul_mem' {a b} ha hb := by
    change a.1 1 0 = 0 ∧ a.1 0 1 = 0 at ha
    change b.1 1 0 = 0 ∧ b.1 0 1 = 0 at hb
    refine ⟨?_, ?_⟩
    · change (a.1 * b.1) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1]
    · change (a.1 * b.1) 0 1 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a.1 1 0 = 0 ∧ a.1 0 1 = 0 at ha
    refine ⟨?_, ?_⟩
    · change (a⁻¹.1) 1 0 = 0
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp [ha.1]
    · change (a⁻¹.1) 0 1 = 0
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp [ha.2]

/-- The Levi projection `B →* T` sending an upper-triangular matrix to its diagonal part. -/
noncomputable def projTorus {p : ℕ} [Fact p.Prime] : Borel p →* Torus p where
  toFun b :=
    ⟨⟨!![b.1.1 0 0, 0; 0, b.1.1 1 1], by
      have hdet := b.1.2
      rw [Matrix.det_fin_two] at hdet ⊢
      have hb : b.1.1 1 0 = 0 := b.2
      simpa [hb] using hdet⟩,
     ⟨by simp, by simp⟩⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    have ha : a.1.1 1 0 = 0 := a.2
    have hb : b.1.1 1 0 = 0 := b.2
    change (!![(a.1.1 * b.1.1) 0 0, 0; 0, (a.1.1 * b.1.1) 1 1]) i j =
      (!![a.1.1 0 0, 0; 0, a.1.1 1 1] * !![b.1.1 0 0, 0; 0, b.1.1 1 1]) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

/-- The subspace of `K`-fixed vectors in a complex representation `ρ`. -/
def fixedSubspace {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) : Submodule ℂ V where
  carrier := {v : V | ∀ k ∈ K, ρ k v = v}
  add_mem' {a b} ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha k hk := by simp [ha k hk]

/-- A representation of a topological group `G` is smooth if every vector has an open stabilizer. -/
def IsSmooth {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v : V, IsOpen {g : G | ρ g v = v}

/-- A representation of `G` is admissible if `V^K` is finite-dimensional for every open compact
subgroup `K ≤ G`. -/
def IsAdmissible {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
    FiniteDimensional ℂ (fixedSubspace ρ K)

/-- A finite-length admissible smooth complex representation of a topological group `G`. -/
structure SmoothRep (G : Type) [Group G] [TopologicalSpace G] where
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℂ V]
  ρ : Representation ℂ G V
  smooth : IsSmooth ρ
  admissible : IsAdmissible ρ
  finiteLength : IsFiniteLength (MonoidAlgebra ℂ G) ρ.asModule

instance {G : Type} [Group G] [TopologicalSpace G] (A : SmoothRep G) : AddCommGroup A.V :=
  A.addCommGroup

instance {G : Type} [Group G] [TopologicalSpace G] (A : SmoothRep G) : Module ℂ A.V :=
  A.module

/-- Isomorphism of representations in `SmoothRep G`. -/
def RepIso {G : Type} [Group G] [TopologicalSpace G] (A B : SmoothRep G) : Prop :=
  Nonempty (A.ρ.Equiv B.ρ)

/-- Short exact sequence `0 → A → B → C → 0` in `SmoothRep G`. -/
def IsShortExact {G : Type} [Group G] [TopologicalSpace G] (A B C : SmoothRep G) : Prop :=
  ∃ (f : A.V →ₗ[ℂ] B.V) (g : B.V →ₗ[ℂ] C.V),
    (∀ x v, f (A.ρ x v) = B.ρ x (f v)) ∧
    (∀ x v, g (B.ρ x v) = C.ρ x (g v)) ∧
    Function.Injective f ∧
    Function.Surjective g ∧
    LinearMap.range f = LinearMap.ker g

/-- The defining relations of the Grothendieck group `R(G)`. -/
def grothendieckRel (G : Type) [Group G] [TopologicalSpace G] :
    AddSubgroup (FreeAbelianGroup (SmoothRep G)) :=
  AddSubgroup.closure
    ({x | ∃ A B : SmoothRep G, RepIso A B ∧
        x = FreeAbelianGroup.of A - FreeAbelianGroup.of B} ∪
     {x | ∃ A B C : SmoothRep G, IsShortExact A B C ∧
        x = FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of C})

/-- The Grothendieck group `R(G)` of finite-length admissible smooth complex representations. -/
abbrev GrothendieckGroup (G : Type) [Group G] [TopologicalSpace G] : Type 1 :=
  FreeAbelianGroup (SmoothRep G) ⧸ grothendieckRel G

/-- The class `[A]` of a representation `A` in `R(G)`. -/
def classOf {G : Type} [Group G] [TopologicalSpace G] (A : SmoothRep G) : GrothendieckGroup G :=
  QuotientAddGroup.mk (FreeAbelianGroup.of A)

/-- Square-integrability of smooth matrix coefficients of a representation of `SL₂(ℚ_p)`.
Since `SL₂(ℚ_p)` is unimodular and `g ↦ ℓ (A.ρ g v)` is right-`K`-invariant for any open compact
subgroup `K` stabilizing `v`, square-integrability with respect to Haar measure is equivalent to
summability of `‖ℓ (A.ρ g v)‖ ^ 2` over `SL₂(ℚ_p) ⧸ K`. -/
def IsSquareIntegrable {p : ℕ} [Fact p.Prime] (A : SmoothRep (SL2 p)) : Prop :=
  ∀ (v : A.V) (ℓ : A.V →ₗ[ℂ] ℂ),
    (∃ K' : Subgroup (SL2 p), IsOpen (K' : Set (SL2 p)) ∧ ∀ k ∈ K', ∀ w, ℓ (A.ρ k w) = ℓ w) →
    ∀ (K : Subgroup (SL2 p)), IsOpen (K : Set (SL2 p)) → IsCompact (K : Set (SL2 p)) →
      (hv : ∀ k ∈ K, A.ρ k v = v) →
      Summable (fun x : SL2 p ⧸ K =>
        Quotient.liftOn' x (fun g => ‖ℓ (A.ρ g v)‖ ^ 2) (by
          intro g₁ g₂ h
          have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp h
          have h1 : A.ρ g₂ v = A.ρ g₁ v := by
            calc A.ρ g₂ v = A.ρ (g₁ * (g₁⁻¹ * g₂)) v := by simp
              _ = A.ρ g₁ (A.ρ (g₁⁻¹ * g₂) v) := by simp [map_mul]
              _ = A.ρ g₁ v := by rw [hv _ hmem]
          simp [h1]))

/-- The underlying vector space of the parabolic induction `ind_B^G σ` of a smooth representation
`σ` of `Torus p`. -/
def ParabolicIndSpace {p : ℕ} [Fact p.Prime] (σ : SmoothRep (Torus p)) :
    Submodule ℂ (SL2 p → σ.V) where
  carrier := {f : SL2 p → σ.V |
    (∃ K : Subgroup (SL2 p), IsOpen (K : Set (SL2 p)) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g) ∧
    ∀ (b : Borel p) (g : SL2 p), f (b.1 * g) = σ.ρ (projTorus b) (f g)}
  add_mem' {f₁ f₂} h₁ h₂ := by
    refine ⟨?_, fun b g => by simp [h₁.2 b g, h₂.2 b g]⟩
    rcases h₁.1 with ⟨K₁, hK₁, hf₁⟩
    rcases h₂.1 with ⟨K₂, hK₂, hf₂⟩
    exact ⟨K₁ ⊓ K₂, hK₁.inter hK₂, fun g k hk => by simp [hf₁ g k hk.1, hf₂ g k hk.2]⟩
  zero_mem' := ⟨⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩
  smul_mem' c {f} hf := by
    refine ⟨?_, fun b g => by simp [hf.2 b g]⟩
    rcases hf.1 with ⟨K, hK, hfK⟩
    exact ⟨K, hK, fun g k hk => by simp [hfK g k hk]⟩

/-- The parabolic induction representation `ind_B^G σ` of `SL₂(ℚ_p)` acting by right translation. -/
noncomputable def parabolicInd {p : ℕ} [Fact p.Prime] (σ : SmoothRep (Torus p)) :
    Representation ℂ (SL2 p) (ParabolicIndSpace σ) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun x => f.1 (x * g), by
          refine ⟨?_, fun b x => by
            have := f.2.2 b (x * g)
            simpa [mul_assoc] using this⟩
          rcases f.2.1 with ⟨K, hK, hfK⟩
          refine ⟨{
            carrier := {y : SL2 p | g⁻¹ * y * g ∈ K}
            mul_mem' := fun {y₁ y₂} hy₁ hy₂ => by
              have : g⁻¹ * (y₁ * y₂) * g = (g⁻¹ * y₁ * g) * (g⁻¹ * y₂ * g) := by group
              change g⁻¹ * (y₁ * y₂) * g ∈ K
              rw [this]
              exact K.mul_mem hy₁ hy₂
            one_mem' := by simp
            inv_mem' := fun {y} hy => by
              have : g⁻¹ * y⁻¹ * g = (g⁻¹ * y * g)⁻¹ := by group
              change g⁻¹ * y⁻¹ * g ∈ K
              rw [this]
              exact K.inv_mem hy
          }, ?_, ?_⟩
          · exact hK.preimage ((continuous_const.mul continuous_id).mul continuous_const)
          · intro x k hk
            change f.1 (x * k * g) = f.1 (x * g)
            have hmul : x * k * g = (x * g) * (g⁻¹ * k * g) := by group
            rw [hmul, hfK (x * g) (g⁻¹ * k * g) hk]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

/-- The set `S` of classes in `R(SL₂(ℚ_p)) ⊗ ℚ` arising from parabolic inductions of irreducible
(essentially) discrete series representations of standard Levi subgroups (`P = G` or `P = B`). -/
def ParabolicIndDiscreteSeriesSet (p : ℕ) [Fact p.Prime] :
    Set (TensorProduct ℤ ℚ (GrothendieckGroup (SL2 p))) :=
  {x | ∃ A : SmoothRep (SL2 p),
    x = (1 : ℚ) ⊗ₜ[ℤ] classOf A ∧
    ((IsSimpleModule (MonoidAlgebra ℂ (SL2 p)) A.ρ.asModule ∧ IsSquareIntegrable A) ∨
     ∃ σ : SmoothRep (Torus p),
       IsSimpleModule (MonoidAlgebra ℂ (Torus p)) σ.ρ.asModule ∧
       Nonempty (A.ρ.Equiv (parabolicInd σ)))}

/-- Property P3 fails for `G = SL₂(ℚ_p)` for every prime `p`: parabolic inductions of irreducible
(essentially) discrete series representations of standard Levi subgroups do not span
`R(SL₂(ℚ_p)) ⊗ ℚ`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Submodule.span ℚ (ParabolicIndDiscreteSeriesSet p) ≠ ⊤ := by
  sorry

end OMA.S_mo_386058
