import OMAStatements.S_mo_422360
import Mathlib

namespace OMA_Helpers
open Polynomial

theorem finite_pow {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] (f : ZMod l →+* Ω)
    (p : (ZMod l)[X]) (hp : p.Monic) (μ : Ω) (h : (p.map f).IsRoot μ) :
    ∃ m : ℕ, 0 < m ∧ μ ^ (l ^ m) = μ := by
  letI : Algebra (ZMod l) Ω := f.toAlgebra
  have hi : IsIntegral (ZMod l) μ := ⟨p, hp, by
    rw [IsRoot.def, eval_map] at h
    exact h⟩
  haveI : FiniteDimensional (ZMod l) (IntermediateField.adjoin (ZMod l) {μ}) :=
    IntermediateField.adjoin.finiteDimensional hi
  haveI : Finite (IntermediateField.adjoin (ZMod l) {μ}) := Module.finite_of_finite (ZMod l)
  haveI := Fintype.ofFinite (IntermediateField.adjoin (ZMod l) {μ})
  refine ⟨Module.finrank (ZMod l) (IntermediateField.adjoin (ZMod l) {μ}),
    Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen (ZMod l) μ)
  rw [Module.card_eq_pow_finrank (K := ZMod l), ZMod.card] at h1
  have h2 := congrArg (algebraMap (IntermediateField.adjoin (ZMod l) {μ}) Ω) h1
  rwa [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen] at h2

theorem const {l : ℕ} [Fact l.Prime] (μ : LaurentSeries (ZMod l)) (m : ℕ) (hm : 0 < m)
    (h : μ ^ (l ^ m) = μ) :
    ∃ c : ZMod l, μ = algebraMap (ZMod l) (LaurentSeries (ZMod l)) c := by
  have hC : ∀ c : ZMod l, algebraMap (ZMod l) (LaurentSeries (ZMod l)) c = HahnSeries.C c := by
    intro c
    exact congrFun (congrArg DFunLike.coe
      (RingHom.ext_zmod (algebraMap (ZMod l) (LaurentSeries (ZMod l))) HahnSeries.C)) c
  haveI : CharP (LaurentSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (LaurentSeries (ZMod l))).injective l
  refine ⟨μ.coeff 0, ?_⟩
  rw [hC]
  set ν := μ - HahnSeries.C (μ.coeff 0) with hν
  have h1 : ν ^ (l ^ m) = ν := by
    rw [hν, sub_pow_char_pow, h, ← map_pow, ZMod.pow_card_pow]
  have h2 : ν.coeff 0 = 0 := by simp [hν, HahnSeries.C_apply]
  have h3 := congrArg HahnSeries.order h1
  rw [HahnSeries.order_pow] at h3
  have h4 : 1 < l ^ m := Nat.one_lt_pow hm.ne' (Fact.out : l.Prime).one_lt
  have h5 : ν.order = 0 := by
    rw [nsmul_eq_mul] at h3
    have h6 : (((l ^ m : ℕ) : ℤ) - 1) * ν.order = 0 := by linarith
    rcases mul_eq_zero.mp h6 with h7 | h7
    · omega
    · exact h7
  have h8 : ν = 0 := by
    by_contra hne
    apply HahnSeries.coeff_order_eq_zero.not.mpr hne
    rw [h5, h2]
  exact sub_eq_zero.mp h8

theorem part3 {l : ℕ} [Fact l.Prime] (p : (ZMod l)[X]) (hp : p.Monic)
    (μ : LaurentSeries (ZMod l))
    (h : (p.map (algebraMap (ZMod l) (LaurentSeries (ZMod l)))).IsRoot μ) :
    ∃ c : ZMod l, p.IsRoot c ∧ μ = algebraMap (ZMod l) (LaurentSeries (ZMod l)) c := by
  obtain ⟨m, hm, h1⟩ := finite_pow _ p hp μ h
  obtain ⟨c, rfl⟩ := const μ m hm h1
  exact ⟨c, (isRoot_map_iff (algebraMap (ZMod l) (LaurentSeries (ZMod l))).injective).mp h, rfl⟩

theorem noroot : ∀ c : ZMod 3, c ^ 2 - c + 2 ≠ 0 := by decide

end OMA_Helpers

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_422360.main := by
  have key : ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod l)),
      (OMA.S_mo_422360.extend A).charpoly =
        A.charpoly.map (algebraMap (ZMod l) (LaurentSeries (ZMod l))) := by
    intro l _ n A
    exact Matrix.charpoly_map A _
  have hE : OMA.S_mo_422360.frobE.charpoly = X ^ 2 - X + C 2 := by
    rw [Matrix.charpoly_fin_two]
    have h1 : OMA.S_mo_422360.frobE.trace = 1 := by decide
    have h2 : OMA.S_mo_422360.frobE.det = 2 := by decide
    rw [h1, h2]
    simp
  refine ⟨?_, hE, ?_, by decide⟩
  · intro l _ n A
    refine ⟨key l n A, ?_, ?_⟩
    · intro Ω _ _ μ h
      rw [key, Polynomial.map_map] at h
      exact OMA_Helpers.finite_pow _ _ A.charpoly_monic μ h
    · intro μ h
      rw [key] at h
      exact OMA_Helpers.part3 _ A.charpoly_monic μ h
  · intro μ h
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [key] at h
    obtain ⟨c, hc, -⟩ := OMA_Helpers.part3 _ (Matrix.charpoly_monic _) μ h
    rw [hE] at hc
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hc
    exact OMA_Helpers.noroot c hc
