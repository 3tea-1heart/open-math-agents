import OMAReductions.R_mo_49937_R3
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.Adjugate

-- Reduction mo-49937.R3.H2.R1 of step mo-49937.R3.H2
-- Credit: @qtyan0721, developed with OpenAI Codex (GPT-6).
-- A finite noncommutativity witness replaces quantitative open image bounds.
-- The other two inputs are uniform in the curve and the representation respectively.
-- The selection argument is valid over every commutative ring.

namespace OMA.R_mo_49937_R3_H2_R1
open scoped Classical NumberField Pointwise
open AlgEquiv Matrix IntermediateField WeierstrassCurve.Affine
open OMA.S_mo_49937

/-- The arithmetic input. Only one point on one finite level is required. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∃ (i : AlgebraicClosure ℚ) (a b : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), i^2 = -1 ∧ a i = i ∧ b i = i ∧
      ∃ (n : ℕ) (P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point), (2^n:ℕ) • P = 0 ∧
        Point.map (W':=E.toAffine) (a*b).toAlgHom P ≠
        Point.map (W':=E.toAffine) (b*a).toAlgHom P

/-- A faithful model of the full 2-power action, with the scalar-square test. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[2], Continuous ρ ∧
      (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ n : ℕ, ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
        (2^n:ℕ) • P = 0 → Point.map (W':=E.toAffine) g.toAlgHom P = P) → ρ g = 1) ∧
      (∀ g h : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ρ g = ρ h → ∀ n : ℕ, ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
        (2^n:ℕ) • P = 0 → Point.map (W':=E.toAffine) g.toAlgHom P =
          Point.map (W':=E.toAffine) h.toAlgHom P) ∧
      ∀ (i : AlgebraicClosure ℚ) (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), i^2 = -1 → g i ≠ i →
        ∀ m : ℕ, (∀ n : ℕ, ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
          (2^n:ℕ) • P = 0 → Point.map (W':=E.toAffine) (g*g).toAlgHom P = -(m • P)) →
          (ρ g).trace = 0

/-- A small finite quotient for an arbitrary continuous integral representation. -/
def H3 : Prop :=
  ∀ (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (i : AlgebraicClosure ℚ) (c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Continuous ρ → i^2 = -1 → c i ≠ i → (ρ c).trace ≠ 0 →
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (_ : IsGalois ℚ L),
      Module.finrank ℚ L ≤ 24 ∧
      (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, g i = i → ρ g = 1 → restrictNormalHom L g = 1) ∧
      ∃ (j : 𝓞 L) (σ : L ≃ₐ[ℚ] L), j^2 = -1 ∧ σ • j = -j ∧
        ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, restrictNormalHom L g = σ → (ρ g).trace ≠ 0

section Two
variable {S : Type} [CommRing S]

theorem adj_neg (A : (Matrix (Fin 2) (Fin 2) S)) (h : A.trace = 0) : A.adjugate = -A := by
  rw [Matrix.trace_fin_two] at h
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h
  · linear_combination h

theorem adj_intertwine {A C : (Matrix (Fin 2) (Fin 2) S)} (hc : C.trace = 0) (ha : (C*A).trace = 0) :
    A.adjugate * C = C*A := by
  have e := adj_neg _ ha
  rw [adjugate_mul_distrib, adj_neg C hc, mul_neg, neg_inj] at e
  exact e

/-- Four vanishing traces force a commuting pair. -/
theorem four_traces {A B C : (Matrix (Fin 2) (Fin 2) S)} (hu : IsUnit C)
    (hc : C.trace = 0) (ha : (C*A).trace = 0) (hb : (C*B).trace = 0)
    (hab : (C*(A*B)).trace = 0) : A*B = B*A := by
  have e : (A*B).adjugate = (B*A).adjugate := by
    apply hu.mul_left_inj.mp
    rw [adj_intertwine hc hab,adjugate_mul_distrib,Matrix.mul_assoc,adj_intertwine hc hb,
      ← Matrix.mul_assoc A.adjugate,adj_intertwine hc ha,Matrix.mul_assoc]
  have h := congrArg Matrix.adjugate e
  simpa [adjugate_adjugate'] using h

variable {G : Type} [Group G] (ρ : G →* (Matrix (Fin 2) (Fin 2) S))

/-- A constructive list of four candidates once a noncommuting pair is given. -/
theorem hit {c a b : G} (h : ρ a * ρ b ≠ ρ b * ρ a) :
    (ρ c).trace ≠ 0 ∨ (ρ (c*a)).trace ≠ 0 ∨
    (ρ (c*b)).trace ≠ 0 ∨ (ρ (c*(a*b))).trace ≠ 0 := by
  simp only [map_mul]
  by_contra! he
  exact h (four_traces (Group.isUnit c |>.map ρ) he.1 he.2.1 he.2.2.1 he.2.2.2)

end Two

theorem mover {i : AlgebraicClosure ℚ} (hi : i^2 = -1) : ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, g i ≠ i := by
  have hG : IsGalois ℚ (AlgebraicClosure ℚ) := by
    have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
      convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
    exact IsAlgClosure.isGalois _ _
  by_contra! h
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) i).mpr h
  have hf : q^2 = -1 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [map_pow,hq,hi,map_neg,map_one]
  exact (not_lt_of_ge (sq_nonneg q)) (hf.trans_lt neg_one_lt_zero)

theorem main : H1 → H2 → H3 → OMA.R_mo_49937_R3.H2 := by
  intro hn ht hd E hE he
  obtain ⟨i,a,b,hi,ha,hb,n,P,hp,hne⟩ := hn E he
  obtain ⟨ρ,hc,hk,hf,hs⟩ := ht E
  have hpair : ρ a * ρ b ≠ ρ b * ρ a := by
    rw [← map_mul,← map_mul]
    exact fun e => hne (hf _ _ e n P hp)
  obtain ⟨d,hm⟩ := mover hi
  have hgood : ∃ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, c i ≠ i ∧ (ρ c).trace ≠ 0 := by
    rcases hit ρ (c:=d) hpair with h|h|h|h
    · exact ⟨d,hm,h⟩
    · exact ⟨d*a,by rw [AlgEquiv.mul_apply,ha]; exact hm,h⟩
    · exact ⟨d*b,by rw [AlgEquiv.mul_apply,hb]; exact hm,h⟩
    · exact ⟨d*(a*b),by rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hb,ha]; exact hm,h⟩
  obtain ⟨c,hci,htc⟩ := hgood
  obtain ⟨L,nL,hL,hl,hker,j,σ,hj,hσ,hlift⟩ := hd ρ i c hc hi hci htc
  refine ⟨i,L,nL,hL,hi,hl,fun g hgi hgt => hker g hgi (hk g hgt),j,σ,hj,hσ,?_⟩
  intro g u hu m heq
  have ht' := hlift _ hu
  rw [map_mul,Matrix.trace_mul_comm,← map_mul,← mul_assoc,mul_inv_cancel,one_mul] at ht'
  apply ht'
  apply hs i g hi _ m heq
  intro hfix
  let w : AlgebraicClosure ℚ := ((j:L):AlgebraicClosure ℚ)
  have hw : w^2 = -1 := by
    have e := congrArg (algebraMap (𝓞 L) (AlgebraicClosure ℚ)) hj
    rw [map_pow,map_neg,map_one] at e
    exact e
  have hminus : (u⁻¹*g*u) w = -w := by
    have hh := OMA.R_mo_49937_R3.restrict_smul L (u⁻¹*g*u) j
    rw [hu,hσ,map_neg] at hh
    exact congrArg Subtype.val hh.symm
  have hroot : (u w)^2 = i^2 := by rw [← map_pow,hw,hi,map_neg,map_one]
  have hgw : g (u w) = u w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot with h|h
    · rw [h,hfix]
    · rw [h,map_neg,hfix]
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hgw,← AlgEquiv.mul_apply,
    inv_mul_cancel,AlgEquiv.one_apply] at hminus
  have h0 : w = 0 := by
    apply (mul_eq_zero.mp (show 2*w = 0 by linear_combination hminus)).resolve_left
    exact two_ne_zero
  rw [h0] at hw
  norm_num at hw

end OMA.R_mo_49937_R3_H2_R1
