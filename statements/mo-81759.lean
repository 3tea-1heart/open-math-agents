import Mathlib

namespace OMA.S_mo_81759

open AlgebraicGeometry CategoryTheory

/-- 选作几何点的代数闭包。 -/
abbrev Ω := AlgebraicClosure ℚ

/-- 加法群层在 Spec ℚ 的几何点上的零次上同调，即在 Spec ℚ̄ 上的全局截面。 -/
noncomputable abbrev geometricH0 : CommRingCat :=
  Γ(Spec (.of Ω), ⊤)

/-- 由几何点的自同构诱导的截面拉回。 -/
noncomputable def pull (σ : Ω ≃ₐ[ℚ] Ω) : geometricH0 ⟶ geometricH0 :=
  (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)).appTop

/-- 正则函数构成 étale 层。其几何零次上同调等变同构于 ℚ̄。
每个中间域都由相应子群的不动截面给出。有限 Galois 子扩张给出正则表示，
任意有限组截面都包含在维数任意大的此类表示中。每条轨道有限，
但单条轨道中线性无关的共轭截面数没有统一上界。 -/
theorem main :
    Presheaf.IsSheaf Scheme.etaleTopology.{0} Scheme.Γ ∧
    ∃ e : geometricH0 ≃+* Ω,
      (∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : geometricH0), e (pull σ x) = σ (e x)) ∧
      (∀ (K : IntermediateField ℚ Ω) (x : geometricH0),
        e x ∈ K ↔ ∀ σ ∈ K.fixingSubgroup, pull σ x = x) ∧
      (∀ (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] [IsGalois ℚ L],
        ∃ b : Module.Basis (L ≃ₐ[ℚ] L) ℚ L,
          ∀ (σ : Ω ≃ₐ[ℚ] Ω) (τ : L ≃ₐ[ℚ] L),
            pull σ (e.symm (b τ : Ω)) = e.symm (b (σ.restrictNormal L * τ) : Ω)) ∧
      (∀ (s : Finset geometricH0) (n : ℕ),
        ∃ L : FiniteGaloisIntermediateField ℚ Ω,
          n < Module.finrank ℚ L ∧ ∀ x ∈ s, e x ∈ L.toIntermediateField) ∧
      (∀ x : geometricH0, (Set.range fun σ : Ω ≃ₐ[ℚ] Ω => pull σ x).Finite) ∧
      (∀ n : ℕ, ∃ (x : geometricH0) (g : Fin n → (Ω ≃ₐ[ℚ] Ω)),
        LinearIndependent ℚ (fun i => e (pull (g i) x))) := by sorry

end OMA.S_mo_81759
