-- corrects: mo-362373
import Mathlib

/-!
# Tensor product of central simple algebras and the Kronecker map on H¹(PGL)

Source: https://mathoverflow.net/questions/362373
Credit: @yhay81

Here `K/k` is taken to be a finite Galois extension with group `G = Gal(K/k)`, and `CSA_K(n)` is
the set of isomorphism classes of central simple `k`-algebras of degree `n` split by `K`. The
question: under the identification `CSA_K(n) = H¹(G, PGL_n(K))`, the tensor product
`CSA_K(m) × CSA_K(n) → CSA_K(mn)` gives a map
`H¹(G, PGL_m(K)) × H¹(G, PGL_n(K)) → H¹(G, PGL_{mn}(K))`. Why is it the map induced by the natural
map `GL_m(K) × GL_n(K) → GL_{mn}(K)`? The theorem states that it is this map. The source asks
nothing else.

The former edition stated only two rules for Kronecker products of matrices; neither the algebras
nor the cohomology sets occurred in it.

The comments under the question point out that the answer depends on how the identification is
made. Here it is made by the usual cocycle: choose a `K`-algebra isomorphism
`φ : M_n(K) ≃ K ⊗ A` and put `a_σ = φ⁻¹ ∘ σ(φ)`, where `σ(φ) = (σ ⊗ id) ∘ φ ∘ σ⁻¹`; this is an
automorphism of `M_n(K)`, that is, conjugation by an element of `PGL_n(K)`.

In `main`, `θ n` is the identification and `t m n` the tensor product on isomorphism classes; each
is determined by the property that follows it. That they exist, and that `θ n` is bijective for
`n > 0`, is part of the theorem. The last clause says that the one map which corresponds to `t m n`
under the bijections is `kronH1`. The degree `0` is excluded where bijectivity is used, since there
is no central simple algebra of degree `0`. The fields and the algebras are in one universe.
-/

open scoped TensorProduct MatrixGroups

namespace OMA.S_mo_362373_c2

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The action of `σ ∈ Gal(K/k)` on `PGL_n(K)`, induced by the entrywise action on `GL_n(K)`. -/
def galPGL (n : ℕ) (σ : K ≃ₐ[k] K) : PGL(n, K) →* PGL(n, K) :=
  QuotientGroup.map (Subgroup.center (GL (Fin n) K)) (Subgroup.center (GL (Fin n) K))
    (Matrix.GeneralLinearGroup.map (σ : K →+* K)) (by
      intro g hg
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
      obtain ⟨u, rfl⟩ := hg
      rw [Subgroup.mem_comap, Matrix.GeneralLinearGroup.map_scalar,
        Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨_, rfl⟩)

/-- One-cocycles of `Gal(K/k)` in `PGL_n(K)`: maps with `a (σ τ) = a σ * σ (a τ)`. -/
def Cocycle (n : ℕ) : Type u :=
  {a : (K ≃ₐ[k] K) → PGL(n, K) // ∀ σ τ, a (σ * τ) = a σ * galPGL k K n σ (a τ)}

/-- `a` and `b` are cohomologous: `b σ = c⁻¹ * a σ * σ c` for some `c ∈ PGL_n(K)`. -/
def Cohomologous (n : ℕ) (a b : Cocycle k K n) : Prop :=
  ∃ c : PGL(n, K), ∀ σ, b.1 σ = c⁻¹ * a.1 σ * galPGL k K n σ c

/-- The set `H¹(Gal(K/k), PGL_n(K))`. -/
def H1 (n : ℕ) : Type u := Quot (Cohomologous k K n)

/-- The natural map `GL_m(K) × GL_n(K) → GL_{mn}(K)`: the Kronecker product, with the index set
`Fin m × Fin n` identified with `Fin (m * n)`. -/
def kronGL (m n : ℕ) : GL (Fin m) K × GL (Fin n) K →* GL (Fin (m * n)) K :=
  (Units.map (Matrix.reindexAlgEquiv K K finProdFinEquiv).toMonoidHom).comp
    { toFun := fun p => Matrix.GeneralLinearGroup.kronecker p.1 p.2
      map_one' := Units.ext Matrix.one_kronecker_one
      map_mul' := fun p q => Units.ext (Matrix.mul_kronecker_mul p.1.1 q.1.1 p.2.1 q.2.1) }

/-- The map `PGL_m(K) × PGL_n(K) → PGL_{mn}(K)` induced by `kronGL`. -/
def kronPGLFun (m n : ℕ) : PGL(m, K) → PGL(n, K) → PGL(m * n, K) :=
  Quotient.map₂ (fun g h => kronGL K m n (g, h)) (by
    intro g g' hg h h' hh
    have hg := QuotientGroup.leftRel_apply.1 hg
    have hh := QuotientGroup.leftRel_apply.1 hh
    refine QuotientGroup.leftRel_apply.2 ?_
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at *
    obtain ⟨u, hu⟩ := hg
    obtain ⟨v, hv⟩ := hh
    refine ⟨u * v, ?_⟩
    rw [← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, ← hu, ← hv]
    ext i j
    obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
    by_cases h1 : i = j <;> by_cases h2 : i' = j' <;>
      simp [kronGL, Matrix.GeneralLinearGroup.kronecker, Matrix.scalar_apply, h1, h2])

/-- `kronPGLFun` as a group homomorphism. -/
def kronPGL (m n : ℕ) : PGL(m, K) × PGL(n, K) →* PGL(m * n, K) where
  toFun p := kronPGLFun K m n p.1 p.2
  map_one' := by
    change Matrix.ProjGenLinGroup.mk (kronGL K m n 1) = 1
    rw [map_one, map_one]
  map_mul' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩
    change kronPGLFun K m n (g * g') (h * h') = kronPGLFun K m n g h * kronPGLFun K m n g' h'
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    obtain ⟨h, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective h
    obtain ⟨g', rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g'
    obtain ⟨h', rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective h'
    rw [← map_mul, ← map_mul]
    exact (congrArg Matrix.ProjGenLinGroup.mk (map_mul (kronGL K m n) (g, h) (g', h'))).trans
      (map_mul Matrix.ProjGenLinGroup.mk _ _)

/-- The map induced by `kronPGL` on cocycles. -/
def kronCocycle (m n : ℕ) (a : Cocycle k K m) (b : Cocycle k K n) : Cocycle k K (m * n) :=
  ⟨fun σ => kronPGL K m n (a.1 σ, b.1 σ), by
    intro σ τ
    have h : ∀ g h, kronPGL K m n (galPGL k K m σ g, galPGL k K n σ h) =
        galPGL k K (m * n) σ (kronPGL K m n (g, h)) := by
      intro g h
      obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
      obtain ⟨h, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective h
      refine congrArg Matrix.ProjGenLinGroup.mk ?_
      ext i j
      simp [kronGL, Matrix.GeneralLinearGroup.kronecker]
    change kronPGL K m n (a.1 (σ * τ), b.1 (σ * τ)) = _
    rw [a.2 σ τ, b.2 σ τ, ← h, ← map_mul, Prod.mk_mul_mk]⟩

/-- The map `H¹(PGL_m(K)) × H¹(PGL_n(K)) → H¹(PGL_{mn}(K))` induced by
`GL_m(K) × GL_n(K) → GL_{mn}(K)`. -/
def kronH1 (m n : ℕ) : H1 k K m → H1 k K n → H1 k K (m * n) :=
  have key : ∀ a a' b b', Cohomologous k K m a a' → Cohomologous k K n b b' →
      Cohomologous k K (m * n) (kronCocycle k K m n a b) (kronCocycle k K m n a' b') := by
    rintro a a' b b' ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨kronPGL K m n (c, d), fun σ => ?_⟩
    have h : galPGL k K (m * n) σ (kronPGL K m n (c, d)) =
        kronPGL K m n (galPGL k K m σ c, galPGL k K n σ d) := by
      obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective c
      obtain ⟨d, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective d
      refine congrArg Matrix.ProjGenLinGroup.mk ?_
      ext i j
      simp [kronGL, Matrix.GeneralLinearGroup.kronecker]
    change kronPGL K m n (a'.1 σ, b'.1 σ) = _ * kronPGL K m n (a.1 σ, b.1 σ) * _
    rw [hc, hd, h, ← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk]
  have refl : ∀ (n : ℕ) (a : Cocycle k K n), Cohomologous k K n a a :=
    fun n a => ⟨1, fun σ => by simp⟩
  Quot.map₂ (kronCocycle k K m n) (fun a b b' h => key a a b b' (refl m a) h)
    (fun a a' b h => key a a' b b h (refl n b))

/-- Central simple `k`-algebras of degree `n` split by `K`. -/
def SplitCSA (n : ℕ) : Type (u + 1) :=
  {A : CSA.{u, u} k // Nonempty (K ⊗[k] A ≃ₐ[K] Matrix (Fin n) (Fin n) K)}

/-- The set `CSA_K(n)` of `k`-isomorphism classes of such algebras. -/
def CSAK (n : ℕ) : Type (u + 1) :=
  Quot fun A B : SplitCSA k K n => Nonempty (A.1 ≃ₐ[k] B.1)

/-- `a` is the cocycle of `A` for some isomorphism `φ : M_n(K) ≃ K ⊗ A`: for every `σ`, the
automorphism `φ⁻¹ ∘ (σ ⊗ id) ∘ φ ∘ σ⁻¹` of `M_n(K)` is conjugation by `a σ`. -/
def IsCocycleOf (n : ℕ) (A : SplitCSA k K n) (a : Cocycle k K n) : Prop :=
  ∃ φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A.1,
    ∀ σ : K ≃ₐ[k] K, ∃ g : GL (Fin n) K, a.1 σ = Matrix.ProjGenLinGroup.mk g ∧
      ∀ X : Matrix (Fin n) (Fin n) K,
        Algebra.TensorProduct.map (σ : K →ₐ[k] K) (AlgHom.id k A.1) (φ X) =
          φ (g.1 * X.map σ * g⁻¹.1)

theorem main : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K],
    ∃ (θ : ∀ n : ℕ, CSAK k K n → H1 k K n)
      (t : ∀ m n : ℕ, CSAK k K m → CSAK k K n → CSAK k K (m * n)),
      (∀ (n : ℕ) (A : SplitCSA k K n) (a : Cocycle k K n),
        θ n (Quot.mk _ A) = Quot.mk _ a ↔ IsCocycleOf k K n A a) ∧
      (∀ n : ℕ, 0 < n → Function.Bijective (θ n)) ∧
      (∀ (m n : ℕ) (A : SplitCSA k K m) (B : SplitCSA k K n) (C : SplitCSA k K (m * n)),
        t m n (Quot.mk _ A) (Quot.mk _ B) = Quot.mk _ C ↔ Nonempty (C.1 ≃ₐ[k] A.1 ⊗[k] B.1)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → ∀ f : H1 k K m → H1 k K n → H1 k K (m * n),
        (∀ x y, f (θ m x) (θ n y) = θ (m * n) (t m n x y)) ↔ f = kronH1 k K m n) := by
  sorry

end OMA.S_mo_362373_c2
