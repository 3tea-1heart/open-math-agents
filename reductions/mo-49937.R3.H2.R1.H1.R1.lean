import OMAReductions.R_mo_49937_R3_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

-- Reduction of mo-49937.R3.H2.R1.H1
-- qtyan0721 with OpenAI Codex (GPT-6).
-- Separate the cubic obstruction from the local and dyadic calculations.
-- The modular value at i is proved in this file by the weight-six transformation.

namespace OMA.R_mo_49937_R3_H2_R1_H1_R1
open scoped Classical MatrixGroups
open WeierstrassCurve.Affine OMA.S_mo_49937
open UpperHalfPlane ModularGroup SlashInvariantForm ModularForm
  CongruenceSubgroup SlashInvariantFormClass ModularFormClass

/-- A uniform level-eight obstruction when the two-division cubic is irreducible. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (i : AlgebraicClosure ℚ), i^2 = -1 →
    (∀ q : ℚ, ¬ (let W := E.toAffine.baseChange (AlgebraicClosure ℚ)
      let x := algebraMap ℚ (AlgebraicClosure ℚ) q
      4*x^3 + W.b₂*x^2 + (2*W.b₄)*x + W.b₆ = 0)) →
    ∃ (r s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point),
      r i = i ∧ s i = i ∧ (8 : ℕ) • P = 0 ∧
      Point.map (W' := E.toAffine) (r*s).toAlgHom P ≠
        Point.map (W' := E.toAffine) (s*r).toAlgHom P

/-- Local denominator control for an abelian tower with a rational root. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (i : AlgebraicClosure ℚ), i^2 = -1 →
    (∃ q : ℚ, (let W := E.toAffine.baseChange (AlgebraicClosure ℚ)
      let x := algebraMap ℚ (AlgebraicClosure ℚ) q
      4*x^3 + W.b₂*x^2 + (2*W.b₄)*x + W.b₆ = 0)) →
    (∀ r s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, r i = i → s i = i →
      ∀ (n : ℕ) (P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point), (2^n : ℕ) • P = 0 →
        Point.map (W' := E.toAffine) (r*s).toAlgHom P =
        Point.map (W' := E.toAffine) (s*r).toAlgHom P) →
    ∃ (m : ℕ) (t : ℤ), (2 : ℚ)^m * E.j = (t : ℚ)

/-- Finite-level rigidity once the denominator is a power of two. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (i : AlgebraicClosure ℚ), i^2 = -1 →
    (∃ q : ℚ, (let W := E.toAffine.baseChange (AlgebraicClosure ℚ)
      let x := algebraMap ℚ (AlgebraicClosure ℚ) q
      4*x^3 + W.b₂*x^2 + (2*W.b₄)*x + W.b₆ = 0)) →
    (∃ (m : ℕ) (t : ℤ), (2 : ℚ)^m * E.j = (t : ℚ)) →
    (∀ r s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, r i = i → s i = i →
      ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point, (8 : ℕ) • P = 0 →
        Point.map (W' := E.toAffine) (r*s).toAlgHom P =
        Point.map (W' := E.toAffine) (s*r).toAlgHom P) →
    E.j = 1728 ∨ E.j = 287496

/-- The only additional singular modulus needed, in the normalization of HasCM. -/
def H4 : Prop :=
  ∃ z : UpperHalfPlane, (z : ℂ) = 2 * Complex.I ∧
    (ModularForm.E₄ z)^3 / ModularForm.discriminant z = 287496

theorem E6_at_I : E₆ UpperHalfPlane.I=0 := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) Γ(1) 6 :=
    Gamma_one_coe_eq_SL ▸
      (inferInstance : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) 𝒮ℒ 6)
  have e := slash_action_eqn_SL'' E₆ (mem_Gamma_one S) UpperHalfPlane.I
  have hs : S • UpperHalfPlane.I=UpperHalfPlane.I := by
    rw [UpperHalfPlane.ext_iff,modular_S_smul,UpperHalfPlane.coe_mk]
    change (-Complex.I)⁻¹ = Complex.I
    exact inv_eq_of_mul_eq_one_right (by rw [neg_mul,Complex.I_mul_I,neg_neg])
  have hp : (Complex.I : ℂ)^(6:ℤ) = -1 := by
    rw [show (6:ℤ)=((6:ℕ):ℤ) from rfl,zpow_natCast,
      show (6:ℕ)=2*3 from rfl,pow_mul,Complex.I_sq]
    norm_num
  rw [hs,ModularGroup.denom_S] at e
  change E₆ UpperHalfPlane.I = Complex.I^(6:ℤ)*E₆ UpperHalfPlane.I at e
  rw [hp] at e
  linear_combination e/2

theorem cube_at_I :
    E₄ UpperHalfPlane.I^3 = 1728 * ModularForm.discriminant UpperHalfPlane.I := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq,E6_at_I]
  ring

theorem j_at_I : E₄ UpperHalfPlane.I^3 /
    ModularForm.discriminant UpperHalfPlane.I = 1728 :=
  (div_eq_iff (ModularForm.discriminant_ne_zero _)).mpr cube_at_I

theorem cm1728 (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j=1728) :
    HasCM E := by
  refine ⟨UpperHalfPlane.I,1,0,1,by decide,?_,?_⟩
  · change ((1:ℤ):ℂ)*Complex.I^2+((0:ℤ):ℂ)*Complex.I+((1:ℤ):ℂ)=0
    norm_num [Complex.I_sq]
  · rw [j_at_I,hj]
    norm_num

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_49937_R3_H2_R1.H1 := by
  intro irr localStep rigid value E _ nonCM
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (n := 2) (by decide)
  by_cases root : ∃ q : ℚ, (let W := E.toAffine.baseChange (AlgebraicClosure ℚ)
      let x := algebraMap ℚ (AlgebraicClosure ℚ) q
      4*x^3 + W.b₂*x^2 + (2*W.b₄)*x + W.b₆ = 0)
  · by_contra hn
    have co (r s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hr : r i = i) (hs : s i = i)
        (n : ℕ) (P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point) (hp : (2^n : ℕ) • P = 0) :
        Point.map (W' := E.toAffine) (r*s).toAlgHom P =
        Point.map (W' := E.toAffine) (s*r).toAlgHom P :=
      Classical.byContradiction fun ne => hn ⟨i,r,s,hi,hr,hs,n,P,hp,ne⟩
    have dyadic := localStep E i hi root co
    rcases rigid E i hi root dyadic (fun r s hr hs => co r s hr hs 3) with hj | hj
    · exact nonCM (cm1728 E hj)
    obtain ⟨z,hz,hv⟩ := value
    apply nonCM
    refine ⟨z,1,0,4,by decide,?_,?_⟩
    · rw [hz,mul_pow,Complex.I_sq]
      norm_num
    · rw [hv,hj]
      norm_num
  · obtain ⟨r,s,P,hr,hs,hp,ne⟩ := irr E i hi (fun q hq => root ⟨q,hq⟩)
    exact ⟨i,r,s,hi,hr,hs,3,P,hp,ne⟩

end OMA.R_mo_49937_R3_H2_R1_H1_R1
