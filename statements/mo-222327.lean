import Mathlib

namespace OMA.S_mo_222327

/-- 在非零子商 W/U 上，每个 T i 都按标量 χ i 作用。 -/
def Occurs {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    (T : ι → Module.End F V) (χ : ι → F) : Prop :=
  ∃ U W : Submodule F V, U < W ∧ ∀ i, ∀ v ∈ W, T i v - χ i • v ∈ U

/-- R 给出 KtK 中各个 rK 的一组无重复代表元。 -/
def IsReps {G : Type} [Group G] (K : Subgroup G) (t : G) (R : Finset G) : Prop :=
  (∀ r ∈ R, r ∈ DoubleCoset.doubleCoset t K K) ∧
  ∀ x ∈ DoubleCoset.doubleCoset t K K, ∃! r : G, r ∈ R ∧ r⁻¹ * x ∈ K

/-- 双陪集空间上的 Hecke 算子。先用 out 选取代表元。 -/
noncomputable def hecke (F : Type) [Field F] {G : Type} [Group G]
    (Γ K : Subgroup G) (R : Finset G) :
    Module.End F (DoubleCoset.Quotient (Γ : Set G) K → F) where
  toFun φ x := ∑ r ∈ R, φ (DoubleCoset.mk Γ K (x.out * r))
  map_add' φ ψ := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- g = 1 的代数归约。超奇异层采用有限双陪集模型，普通层采用
全空间 → 普通层 → 超奇异层的 Hecke 等变正合片段。 -/
theorem main :
    ∀ (F ι G : Type) [Field F] [Group G] (Γ K : Subgroup G)
      [Finite (DoubleCoset.Quotient (Γ : Set G) K)] (t : ι → G) (R : ι → Finset G),
      (∀ i, IsReps K (t i) (R i)) →
      let Tss := fun i => hecke F Γ K (R i)
      (∀ i j, Commute (Tss i) (Tss j)) →
      ∀ χ : ι → F,
      let forms := ∃ f : G → F, f ≠ 0 ∧
        (∀ g, ∀ γ ∈ Γ, ∀ k ∈ K, f (γ * g * k) = f g) ∧
        ∀ i (S : Finset G), IsReps K (t i) S →
          ∀ g, ∑ s ∈ S, f (g * s) = χ i * f g
      (Occurs Tss χ ↔ forms) ∧
      ∀ (A B : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        [AddCommGroup B] [Module F B]
        (Tfull : ι → Module.End F A) (Tord : ι → Module.End F B)
        (j : A →ₗ[F] B) (δ : B →ₗ[F] (DoubleCoset.Quotient (Γ : Set G) K → F)),
        Function.Exact j δ →
        (∀ i l, Commute (Tfull i) (Tfull l)) →
        (∀ i v, j (Tfull i v) = Tord i (j v)) →
        (∀ i v, δ (Tord i v) = Tss i (δ v)) →
        Occurs Tord χ →
        (∃ v : A, v ≠ 0 ∧ ∀ i, Tfull i v = χ i • v) ∨ forms := by sorry

end OMA.S_mo_222327
