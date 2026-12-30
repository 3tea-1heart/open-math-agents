import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- reductions/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.lean

/-!
# 混合特征下的 Cohen 正规化、分母清除和代数修改
Adapted from @Oceanswave, lefttosolve2/open-math-agents R1.H2.R1.H2.R1 (Apache-2.0).
-/
namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1
open IsLocalRing Module
open scoped Pointwise

private lemma balancedBigCM_of_localHom
    (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) [IsLocalHom φ]
    (hdim : ringKrullDim B = ringKrullDim A)
    (hmax : (maximalIdeal A).map φ = maximalIdeal B)
    (W : Type) [AddCommGroup W] [Module B W]
    (hW : maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs) :
    ∃ (W' : Type) (_ : AddCommGroup W') (_ : Module A W'), maximalIdeal A • (⊤ : Submodule A W') ≠ ⊤ ∧
      ∀ rs : List A,
        ((rs.length : WithBot ℕ∞) = ringKrullDim A ∧ (Ideal.ofList rs).radical = maximalIdeal A) →
        RingTheory.Sequence.IsRegular W' rs := by
  let _ : Module A W := Module.compHom W φ
  have hsmul_eq : ∀ (a : A) (w : W), a • w = φ a • w := fun _ _ => rfl
  have hmap_max : ∀ a ∈ maximalIdeal A, φ a ∈ maximalIdeal B := by
    intro a ha
    rw [← hmax]
    exact Ideal.mem_map_of_mem φ ha
  have hsmul_top : maximalIdeal A • (⊤ : Submodule A W) ≠ ⊤ := by
    intro htop
    apply hW.1
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ maximalIdeal A • (⊤ : Submodule A W) := by rw [htop]; trivial
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro a ha x _
      exact Submodule.smul_mem_smul (hmap_max a ha) trivial
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  have hreg : ∀ rs : List A, ((rs.length : WithBot ℕ∞) = ringKrullDim A ∧ (Ideal.ofList rs).radical = maximalIdeal A) → RingTheory.Sequence.IsRegular W rs := by
    intro rs hrs
    have hrs' : (((rs.map φ).length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList (rs.map φ)).radical = maximalIdeal B) := by
      refine ⟨?_, ?_⟩
      · simp [hrs.1, hdim]
      · apply le_antisymm
        · have hle : Ideal.ofList (rs.map φ) ≤ maximalIdeal B := by
            rw [← Ideal.map_ofList, Ideal.map_le_iff_le_comap]
            intro a ha
            exact hmap_max a (hrs.2 ▸ Ideal.le_radical ha)
          exact (Ideal.radical_mono hle).trans
            (IsLocalRing.maximalIdeal.isMaximal B).isPrime.radical.le
        · rw [← hmax, Ideal.map_le_iff_le_comap]
          intro a ha
          rw [← hrs.2, Ideal.mem_radical_iff] at ha
          obtain ⟨n, hn⟩ := ha
          rw [Ideal.mem_comap, Ideal.mem_radical_iff, ← Ideal.map_ofList]
          refine ⟨n, ?_⟩
          rw [← map_pow]
          exact Ideal.mem_map_of_mem φ hn
    have hreg' : RingTheory.Sequence.IsRegular W (rs.map φ) := hW.2 (rs.map φ) hrs'
    exact ((AddEquiv.refl W).isRegular_congr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun a _ w => hsmul_eq a w))).mpr hreg'
  exact ⟨W, inferInstance, inferInstance, ⟨hsmul_top, hreg⟩⟩

/-- Residue field perfection and Witt Cohen normalization in mixed characteristic. -/
def H1 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (p m : ℕ) [Fact p.Prime],
    1 ≤ m → CharZero B → CharP (ResidueField B) p →
    ringKrullDim B = ((m + 1 : ℕ) : WithBot ℕ∞) →
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsNoetherianRing R₁) (_ : IsLocalRing R₁)
      (_ : IsDomain R₁) (_ : IsAdicComplete (maximalIdeal R₁) R₁)
      (ψ : B →+* R₁) (_ : IsLocalHom ψ)
      (k : Type) (_ : Field k) (_ : CharP k p) (_ : PerfectRing k p)
      (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁),
      (maximalIdeal B).map ψ = maximalIdeal R₁ ∧
      ringKrullDim R₁ = ringKrullDim B ∧
      ((((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i))).length : WithBot ℕ∞) = ringKrullDim R₁ ∧ (Ideal.ofList ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i)))).radical = maximalIdeal R₁) ∧
      Function.Injective φ ∧ RingHom.Finite φ

/-- Andre's perfectoid conductor denominator clearing over `W(k)[[X_0, ..., X_{m-1}]]`. -/
def H2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (R₁ : Type) [CommRing R₁] [IsNoetherianRing R₁] [IsLocalRing R₁] [IsDomain R₁]
    [IsAdicComplete (maximalIdeal R₁) R₁]
    (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁),
    1 ≤ m → Function.Injective φ → RingHom.Finite φ →
    let A := MvPowerSeries (Fin m) (WittVector p k)
    ∃ (g : A) (B₀ : Type) (_ : CommRing B₀) (_ : Algebra A B₀),
      g ≠ 0 ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (B₀ ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B₀))) ∧
      RingTheory.Sequence.IsWeaklyRegular B₀
        (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B₀)) ∧
      IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) ∧
      ∀ r : ℕ, 1 ≤ r →
        let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
        ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
          π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A B₀ ((p : A) * g) ∧
          (∀ a : A, ψ₀ (φ a) = algebraMap B₀ L₀ (algebraMap A B₀ a)) ∧
          (∀ y : R₁, ∃ b : B₀, algebraMap B₀ L₀ b = algebraMap B₀ L₀ π_r * ψ₀ y)

/-- Mixed-characteristic modification non-collapse from conductor denominator clearing. -/
def H3 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (R₁ : Type) [CommRing R₁] [IsDomain R₁]
    (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁)
    (g : MvPowerSeries (Fin m) (WittVector p k))
    (B₀ : Type) [CommRing B₀] [Algebra (MvPowerSeries (Fin m) (WittVector p k)) B₀],
    let A := MvPowerSeries (Fin m) (WittVector p k)
    g ≠ 0 →
    (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B₀ ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B₀))) →
    RingTheory.Sequence.IsWeaklyRegular B₀
      (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B₀)) →
    IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) →
    (∀ r : ℕ, 1 ≤ r →
      let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
      ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
        π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A B₀ ((p : A) * g) ∧
        (∀ a : A, ψ₀ (φ a) = algebraMap B₀ L₀ (algebraMap A B₀ a)) ∧
        (∀ y : R₁, ∃ b : B₀, algebraMap B₀ L₀ b = algebraMap B₀ L₀ π_r * ψ₀ y)) →
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R₁ C),
      RingTheory.Sequence.IsRegular C
        ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i)))

theorem main : H1 → H2 → H3 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4.H3 := by
  intro h1 h2 h3 h4 B _ _ _ _ _ p m _ hm hczB hcharResB hdimB
  obtain ⟨R₁, _, _, _, _, _, ψ, _, k, _, _, _, φ, hmax, hdim, hsop, hφinj, hφfin⟩ :=
    h1 B p m hm hczB hcharResB hdimB
  obtain ⟨g, B₀, _, _, hg0, hff, hweak, hpg_reg, hclear⟩ :=
    h2 p m k R₁ φ hm hφinj hφfin
  obtain ⟨C, _, _, hreg⟩ :=
    h3 p m k R₁ φ g B₀ hg0 hff hweak hpg_reg hclear
  obtain ⟨W, _, _, hW⟩ :=
    h4 R₁ C ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i))) hsop hreg
  exact balancedBigCM_of_localHom B R₁ ψ hdim hmax W hW

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1
