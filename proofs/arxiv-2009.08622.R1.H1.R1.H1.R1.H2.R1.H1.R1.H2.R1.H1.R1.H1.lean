import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the finite places part of the valuation vector for the `d`-units of
`L = K[θ]/(g)`, `K = ℚ(T)`, `g = X³ + A X + B`, by the number of roots of `g` in `K`.
H1: no root (`L` is a cubic field, the integral closure `O` of `ℚ[T]` is a Dedekind domain;
use the valuations at the finitely many primes of `O` over `d`).
H2: one root (`L = K × L₂` with `L₂` a quadratic field).
H3: two or more roots (`L = K³` by evaluation at the three distinct roots; the valuations
are the valuations of `ℚ(T)` at the prime factors of `d` in each coordinate).
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- No root of `g` in `K`: the cubic field case. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ∀ d : ℚ[X], d ≠ 0 → ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u)

/-- One root of `g` in `K`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ d : ℚ[X], d ≠ 0 → ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u)

/-- Two or more roots of `g` in `K`: `L = K³`. -/
def H3 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    2 ≤ Multiset.card g.roots →
    ∀ d : ℚ[X], d ≠ 0 → ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u)

theorem main : H1 → H2 → H3 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 P hP g
  by_cases h0 : g.roots = 0
  · exact h1 P hP h0
  · by_cases hc : Multiset.card g.roots = 1
    · exact h2 P hP hc
    · have hpos : 0 < Multiset.card g.roots := Multiset.card_pos.mpr h0
      exact h3 P hP (show 2 ≤ Multiset.card g.roots by omega)

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

/-!
Finite places, cubic field case (`g` has no root in `K`, so `g` is irreducible and
`L = K[θ]/(g)` is a field).  The integral closure `O` of `ℚ[T]` in `L` is a Dedekind domain
with fraction field `L`.  The vector `ν` collects the `v`-adic valuations (`WithZero.log`) at
the finitely many primes `v` of `O` dividing `d`.  When `ν u = 0` and `dᵏ u` lies in `O`,
`u` has valuation at most one at every prime of `O`, so `u` lies in `O`.
-/

open Polynomial IsDedekindDomain

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem val_ded {L O : Type*} [Field L] [CommRing O] [IsDedekindDomain O] [Algebra O L]
    [IsFractionRing O L] [Algebra ℚ[X] L] [Algebra ℚ[X] O] [IsScalarTower ℚ[X] O L]
    (hO : ∀ x : L, IsIntegral ℚ[X] x → x ∈ (algebraMap O L).range)
    (hO' : ∀ x : O, IsIntegral ℚ[X] (algebraMap O L x))
    (d : ℚ[X]) (hd : algebraMap ℚ[X] O d ≠ 0) :
    ∃ n : ℕ, ∃ ν : L → (Fin n → ℤ),
      (∀ a b a' b' : L, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : L, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  classical
  set dO := algebraMap ℚ[X] O d with hdO
  have hdL : algebraMap ℚ[X] L d = algebraMap O L dO := IsScalarTower.algebraMap_apply _ _ _ d
  have hspan : Ideal.span {dO} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd
  have hS := Ideal.finite_factors hspan
  let ι := {w // w ∈ hS.toFinset}
  let e := Fintype.equivFin ι
  let f : L → ι → ℤ := fun x p => WithZero.log (p.1.valuation L x)
  refine ⟨Fintype.card ι, fun x j => f x (e.symm j), ?_, ?_⟩
  · intro a b a' b' ha hb _ _
    funext j
    simp only [f, map_mul, Pi.add_apply]
    apply WithZero.log_mul
    · rw [Ne, Valuation.zero_iff]
      exact left_ne_zero_of_mul_eq_one ha
    · rw [Ne, Valuation.zero_iff]
      exact left_ne_zero_of_mul_eq_one hb
  · rintro u v huv ⟨k, hk1, -⟩ h0
    have hx0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
    obtain ⟨y, hy⟩ := hO _ hk1
    suffices hmem : u ∈ (algebraMap O L).range by
      obtain ⟨z, hz⟩ := hmem
      rw [← hz]; exact hO' z
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    by_cases hw : w ∈ {w : HeightOneSpectrum O | w.asIdeal ∣ Ideal.span {dO}}
    · have h1 := congrFun h0 (e ⟨w, hS.mem_toFinset.2 hw⟩)
      simp only [Equiv.symm_apply_apply, Pi.zero_apply, f] at h1
      have hne : w.valuation L u ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact hx0
      rw [← WithZero.exp_log hne, h1, WithZero.exp_zero]
    · have hdw : dO ∉ w.asIdeal := by
        intro hm; apply hw
        show w.asIdeal ∣ Ideal.span {dO}
        rw [Ideal.dvd_span_singleton]; exact hm
      have hv1 : w.valuation L (algebraMap O L dO) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hdw
      have hle : w.valuation L (algebraMap O L y) ≤ 1 := w.valuation_le_one (K := L) y
      rw [hy, map_mul, map_pow, hdL, hv1, one_pow, one_mul] at hle
      exact hle

theorem gen (A B : RatFunc ℚ)
    (h0 : (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots = 0)
    (d : ℚ[X]) (hd : d ≠ 0) :
    let g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B
    ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  intro g
  have hg : g = X ^ 3 + C A * X + C B := rfl
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  have hmon : g.Monic := by rw [hg]; monicity!
  have hirr : Irreducible g := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    exact h0
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  letI : Field (AdjoinRoot g) := AdjoinRoot.instField
  haveI : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finite
  haveI : IsDedekindDomain (integralClosure ℚ[X] (AdjoinRoot g)) :=
    integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (AdjoinRoot g)
  haveI : IsFractionRing (integralClosure ℚ[X] (AdjoinRoot g)) (AdjoinRoot g) :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) (AdjoinRoot g)
  have hδ : algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ≠ 0 := by
    intro h
    apply hd
    have h' : algebraMap ℚ[X] (AdjoinRoot g) d = 0 := by
      have := congrArg (fun x : integralClosure ℚ[X] (AdjoinRoot g) => (x : AdjoinRoot g)) h
      simpa using this
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (AdjoinRoot g)] at h'
    have h'' : algebraMap ℚ[X] (RatFunc ℚ) d = 0 :=
      (map_eq_zero_iff (algebraMap (RatFunc ℚ) (AdjoinRoot g))
        (algebraMap (RatFunc ℚ) (AdjoinRoot g)).injective).mp h'
    exact (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h''
  exact val_ded (O := integralClosure ℚ[X] (AdjoinRoot g))
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun x => x.2) d hδ

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro P _ g h0 d hd
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.gen _ _ h0 d hd

end Child0

namespace Child1

-- Credit: @bigdegenenergy

/-!
Finite places, one root case.  Here `g = (X - r) q` with `q` an irreducible monic quadratic
and `q r ≠ 0`.  Evaluation at `r` and the map `θ ↦ root q` give two jointly injective algebra
maps `L → ℚ(T)` and `L → L₂ = K[θ]/(q)`, and `x` is integral over `ℚ[T]` when both images are.
On `ℚ(T)` and on the field `L₂` (whose integral closure of `ℚ[T]` is a Dedekind domain) the
vector of valuations at the primes over `d` is built by the generic lemma `val_ded`;
`comb` joins the two vectors with `Fin.append`.
-/

open Polynomial IsDedekindDomain

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem val_ded {L O : Type*} [Field L] [CommRing O] [IsDedekindDomain O] [Algebra O L]
    [IsFractionRing O L] [Algebra ℚ[X] L] [Algebra ℚ[X] O] [IsScalarTower ℚ[X] O L]
    (hO : ∀ x : L, IsIntegral ℚ[X] x → x ∈ (algebraMap O L).range)
    (hO' : ∀ x : O, IsIntegral ℚ[X] (algebraMap O L x))
    (d : ℚ[X]) (hd : algebraMap ℚ[X] O d ≠ 0) :
    ∃ n : ℕ, ∃ ν : L → (Fin n → ℤ),
      (∀ a b a' b' : L, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : L, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  classical
  set dO := algebraMap ℚ[X] O d with hdO
  have hdL : algebraMap ℚ[X] L d = algebraMap O L dO := IsScalarTower.algebraMap_apply _ _ _ d
  have hspan : Ideal.span {dO} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd
  have hS := Ideal.finite_factors hspan
  let ι := {w // w ∈ hS.toFinset}
  let e := Fintype.equivFin ι
  let f : L → ι → ℤ := fun x p => WithZero.log (p.1.valuation L x)
  refine ⟨Fintype.card ι, fun x j => f x (e.symm j), ?_, ?_⟩
  · intro a b a' b' ha hb _ _
    funext j
    simp only [f, map_mul, Pi.add_apply]
    apply WithZero.log_mul
    · rw [Ne, Valuation.zero_iff]
      exact left_ne_zero_of_mul_eq_one ha
    · rw [Ne, Valuation.zero_iff]
      exact left_ne_zero_of_mul_eq_one hb
  · rintro u v huv ⟨k, hk1, -⟩ h0
    have hx0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
    obtain ⟨y, hy⟩ := hO _ hk1
    suffices hmem : u ∈ (algebraMap O L).range by
      obtain ⟨z, hz⟩ := hmem
      rw [← hz]; exact hO' z
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    by_cases hw : w ∈ {w : HeightOneSpectrum O | w.asIdeal ∣ Ideal.span {dO}}
    · have h1 := congrFun h0 (e ⟨w, hS.mem_toFinset.2 hw⟩)
      simp only [Equiv.symm_apply_apply, Pi.zero_apply, f] at h1
      have hne : w.valuation L u ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact hx0
      rw [← WithZero.exp_log hne, h1, WithZero.exp_zero]
    · have hdw : dO ∉ w.asIdeal := by
        intro hm; apply hw
        show w.asIdeal ∣ Ideal.span {dO}
        rw [Ideal.dvd_span_singleton]; exact hm
      have hv1 : w.valuation L (algebraMap O L dO) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hdw
      have hle : w.valuation L (algebraMap O L y) ≤ 1 := w.valuation_le_one (K := L) y
      rw [hy, map_mul, map_pow, hdL, hv1, one_pow, one_mul] at hle
      exact hle

theorem val_K (d : ℚ[X]) (hd : d ≠ 0) :
    ∃ n : ℕ, ∃ ν : RatFunc ℚ → (Fin n → ℤ),
      (∀ a b a' b' : RatFunc ℚ, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : RatFunc ℚ, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) :=
  val_ded (O := ℚ[X]) (fun x hx => (IsIntegrallyClosed.isIntegral_iff (R := ℚ[X]) (K := RatFunc ℚ)).1 hx)
    (fun x => isIntegral_algebraMap) d hd

theorem mapdu {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ[X] A] [Algebra ℚ[X] B]
    (φ : A →ₐ[ℚ[X]] B) (d : ℚ[X]) (a a' : A)
    (h : ∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * a) ∧
      IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * a')) :
    ∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] B d ^ k * φ a) ∧
      IsIntegral ℚ[X] (algebraMap ℚ[X] B d ^ k * φ a') := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k, ?_, ?_⟩
  · have := h1.map φ
    rwa [map_mul, map_pow, AlgHom.commutes] at this
  · have := h2.map φ
    rwa [map_mul, map_pow, AlgHom.commutes] at this

theorem comb {A B₁ B₂ : Type*} [CommRing A] [CommRing B₁] [CommRing B₂]
    [Algebra ℚ[X] A] [Algebra ℚ[X] B₁] [Algebra ℚ[X] B₂]
    (φ₁ : A →ₐ[ℚ[X]] B₁) (φ₂ : A →ₐ[ℚ[X]] B₂)
    (hint : ∀ x, IsIntegral ℚ[X] (φ₁ x) → IsIntegral ℚ[X] (φ₂ x) → IsIntegral ℚ[X] x)
    (d : ℚ[X]) (h₁ : ∃ n : ℕ, ∃ ν : B₁ → (Fin n → ℤ),
      (∀ a b a' b' : B₁, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (B₁) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (B₁) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (B₁) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (B₁) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : B₁, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (B₁) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (B₁) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u)) (h₂ : ∃ n : ℕ, ∃ ν : B₂ → (Fin n → ℤ),
      (∀ a b a' b' : B₂, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (B₂) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (B₂) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (B₂) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (B₂) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : B₂, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (B₂) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (B₂) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u)) : ∃ n : ℕ, ∃ ν : A → (Fin n → ℤ),
      (∀ a b a' b' : A, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (A) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (A) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (A) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (A) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : A, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (A) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (A) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  obtain ⟨n₁, ν₁, hadd₁, hker₁⟩ := h₁
  obtain ⟨n₂, ν₂, hadd₂, hker₂⟩ := h₂
  refine ⟨n₁ + n₂, fun x => Fin.append (ν₁ (φ₁ x)) (ν₂ (φ₂ x)), ?_, ?_⟩
  · intro a b a' b' ha hb hka hkb
    have ha1 : φ₁ a * φ₁ a' = 1 := by rw [← map_mul, ha, map_one]
    have hb1 : φ₁ b * φ₁ b' = 1 := by rw [← map_mul, hb, map_one]
    have ha2 : φ₂ a * φ₂ a' = 1 := by rw [← map_mul, ha, map_one]
    have hb2 : φ₂ b * φ₂ b' = 1 := by rw [← map_mul, hb, map_one]
    have e1 := hadd₁ _ _ _ _ ha1 hb1 (mapdu φ₁ d a a' hka) (mapdu φ₁ d b b' hkb)
    have e2 := hadd₂ _ _ _ _ ha2 hb2 (mapdu φ₂ d a a' hka) (mapdu φ₂ d b b' hkb)
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.add_apply, map_mul, e1]
    · simp only [Fin.append_right, Pi.add_apply, map_mul, e2]
  · intro u v huv hk h0
    have h01 : ν₁ (φ₁ u) = 0 := funext fun j => by
      have := congrFun h0 (Fin.castAdd n₂ j)
      simpa only [Fin.append_left, Pi.zero_apply] using this
    have h02 : ν₂ (φ₂ u) = 0 := funext fun j => by
      have := congrFun h0 (Fin.natAdd n₁ j)
      simpa only [Fin.append_right, Pi.zero_apply] using this
    have hu1 : φ₁ u * φ₁ v = 1 := by rw [← map_mul, huv, map_one]
    have hu2 : φ₂ u * φ₂ v = 1 := by rw [← map_mul, huv, map_one]
    exact hint u (hker₁ _ _ hu1 (mapdu φ₁ d u v hk) h01) (hker₂ _ _ hu2 (mapdu φ₂ d u v hk) h02)

theorem val_quad (q : (RatFunc ℚ)[X]) (hq : Irreducible q) (hqm : q.Monic)
    (d : ℚ[X]) (hd : d ≠ 0) : ∃ n : ℕ, ∃ ν : AdjoinRoot q → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot q, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot q) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot q) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot q) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot q) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot q, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot q) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot q) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  haveI : Fact (Irreducible q) := ⟨hq⟩
  letI : Field (AdjoinRoot q) := AdjoinRoot.instField
  haveI : FiniteDimensional (RatFunc ℚ) (AdjoinRoot q) :=
    (AdjoinRoot.powerBasis hqm.ne_zero).finite
  haveI : IsDedekindDomain (integralClosure ℚ[X] (AdjoinRoot q)) :=
    integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (AdjoinRoot q)
  haveI : IsFractionRing (integralClosure ℚ[X] (AdjoinRoot q)) (AdjoinRoot q) :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) (AdjoinRoot q)
  have hδ : algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot q)) d ≠ 0 := by
    intro h
    apply hd
    have h' : algebraMap ℚ[X] (AdjoinRoot q) d = 0 := by
      have := congrArg (fun x : integralClosure ℚ[X] (AdjoinRoot q) => (x : AdjoinRoot q)) h
      simpa using this
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (AdjoinRoot q)] at h'
    have h'' : algebraMap ℚ[X] (RatFunc ℚ) d = 0 :=
      (map_eq_zero_iff (algebraMap (RatFunc ℚ) (AdjoinRoot q))
        (algebraMap (RatFunc ℚ) (AdjoinRoot q)).injective).mp h'
    exact (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h''
  exact val_ded (O := integralClosure ℚ[X] (AdjoinRoot q))
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun x => x.2) d hδ

theorem one_root (A B : RatFunc ℚ)
    (hc : Multiset.card (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots = 1) :
    ∃ r : RatFunc ℚ, ∃ q : (RatFunc ℚ)[X], (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]) =
      (X - C r) * q ∧ q.Monic ∧ Irreducible q ∧ q.eval r ≠ 0 := by
  set g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B with hg
  have hmon : g.Monic := by rw [hg]; monicity!
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  obtain ⟨r, hr⟩ := Multiset.card_eq_one.1 hc
  have hroot : g.IsRoot r := by
    have : r ∈ g.roots := by rw [hr]; exact Multiset.mem_singleton_self r
    exact (mem_roots hmon.ne_zero).1 this
  set q := g /ₘ (X - C r) with hqdef
  have hfac : (X - C r) * q = g := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hqm : q.Monic := (monic_X_sub_C r).of_mul_monic_left (by rw [hfac]; exact hmon)
  have hqdeg : q.natDegree = 2 := by
    have := congrArg natDegree hfac
    rw [(monic_X_sub_C r).natDegree_mul hqm, natDegree_X_sub_C, hdeg] at this
    omega
  have hqr : q.roots = 0 := by
    have := congrArg Multiset.card (congrArg roots hfac)
    rw [roots_mul (by rw [hfac]; exact hmon.ne_zero), roots_X_sub_C, Multiset.card_add,
      Multiset.card_singleton, hc] at this
    exact Multiset.card_eq_zero.1 (by omega)
  have hirr : Irreducible q := by
    rw [hqm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    exact hqr
  refine ⟨r, q, hfac.symm, hqm, hirr, ?_⟩
  intro h
  have : r ∈ q.roots := (mem_roots hqm.ne_zero).2 h
  rw [hqr] at this
  exact Multiset.notMem_zero r this

theorem evals2 (g : (RatFunc ℚ)[X]) (r : RatFunc ℚ) (q : (RatFunc ℚ)[X])
    (hg : g = (X - C r) * q) (hqm : q.Monic) (hqr : q.eval r ≠ 0) :
    ∃ φ₁ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ, ∃ φ₂ : AdjoinRoot g →ₐ[ℚ[X]] AdjoinRoot q,
      ∀ x, IsIntegral ℚ[X] (φ₁ x) → IsIntegral ℚ[X] (φ₂ x) → IsIntegral ℚ[X] x := by
  have hev1 : g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (RatFunc ℚ) :
      RatFunc ℚ →+* RatFunc ℚ)) r = 0 := by
    rw [hg, eval₂_mul]; simp
  have hev2 : g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (AdjoinRoot q) :
      RatFunc ℚ →+* AdjoinRoot q)) (AdjoinRoot.root q) = 0 := by
    rw [hg, eval₂_mul]
    have : q.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (AdjoinRoot q) :
      RatFunc ℚ →+* AdjoinRoot q)) (AdjoinRoot.root q) = 0 := AdjoinRoot.eval₂_root q
    rw [this, mul_zero]
  let φ₁ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ := AdjoinRoot.liftAlgHom g _ r hev1
  let φ₂ : AdjoinRoot g →ₐ[ℚ[X]] AdjoinRoot q :=
    AdjoinRoot.liftAlgHom g _ (AdjoinRoot.root q) hev2
  have hm₁ : ∀ p, φ₁ (AdjoinRoot.mk g p) = p.eval r := by
    intro p; simp only [φ₁, AdjoinRoot.liftAlgHom_mk]; rfl
  have hm₂ : ∀ p, φ₂ (AdjoinRoot.mk g p) = AdjoinRoot.mk q p := by
    intro p; simp only [φ₂, AdjoinRoot.liftAlgHom_mk]
    exact (AdjoinRoot.aeval_eq p)
  have hcop : IsCoprime (X - C r) q := by
    rw [(irreducible_X_sub_C r).coprime_iff_not_dvd, dvd_iff_isRoot]
    exact hqr
  have hinjA : ∀ w : AdjoinRoot g, φ₁ w = 0 → φ₂ w = 0 → w = 0 := by
    intro w
    induction w using AdjoinRoot.induction_on with
    | ih p =>
      intro e1 e2
      rw [hm₁] at e1
      rw [hm₂, AdjoinRoot.mk_eq_zero] at e2
      have d1 : (X - C r) ∣ p := dvd_iff_isRoot.2 e1
      rw [AdjoinRoot.mk_eq_zero, hg]
      exact hcop.mul_dvd d1 e2
  refine ⟨φ₁, φ₂, ?_⟩
  intro x ⟨p₁, hp₁, q₁⟩ ⟨p₂, hp₂, q₂⟩
  rw [← aeval_def] at q₁ q₂
  refine ⟨p₁ * p₂, hp₁.mul hp₂, ?_⟩
  rw [← aeval_def]
  apply hinjA
  · rw [← Polynomial.aeval_algHom_apply, map_mul, q₁, zero_mul]
  · rw [← Polynomial.aeval_algHom_apply, map_mul, q₂, mul_zero]

theorem gen (A B : RatFunc ℚ)
    (hc : Multiset.card (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots = 1)
    (d : ℚ[X]) (hd : d ≠ 0) :
    let g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B
    ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  intro g
  obtain ⟨r, q, hfac, hqm, hirr, hqr⟩ := one_root A B hc
  obtain ⟨φ₁, φ₂, hint⟩ := evals2 g r q hfac hqm hqr
  exact comb φ₁ φ₂ hint d (val_K d hd) (val_quad q hirr hqm d hd)

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro P _ g hc d hd
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.gen _ _ hc d hd

end Child1

namespace Child2

-- Credit: @bigdegenenergy

/-!
Finite places, full two-torsion case.  Here `g = (X - r1)(X - r2)(X - r3)` with distinct roots
(from the discriminant).  Evaluation at the three roots gives three jointly injective algebra
maps `L → ℚ(T)`, and `x` is integral over `ℚ[T]` when its three images are.  The vector `ν`
collects the `v`-adic valuations (`WithZero.log`) of the three images at the finitely many
primes `v` of `ℚ[T]` that divide `d`.  When `ν u = 0` and `dᵏ u` is integral, each image of
`u` has valuation at most one at every prime, so it lies in `ℚ[T]`.
-/

open Polynomial IsDedekindDomain

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

theorem val_core {A : Type*} [CommRing A] [Algebra ℚ[X] A]
    (ψ : Fin 3 → (A →ₐ[ℚ[X]] RatFunc ℚ))
    (hint : ∀ x, (∀ i, IsIntegral ℚ[X] (ψ i x)) → IsIntegral ℚ[X] x) (d : ℚ[X]) (hd : d ≠ 0) :
    ∃ n : ℕ, ∃ ν : A → (Fin n → ℤ),
      (∀ a b a' b' : A, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : A, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  classical
  have hspan : Ideal.span {d} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd
  have hS := Ideal.finite_factors hspan
  let ι := Fin 3 × {w // w ∈ hS.toFinset}
  let e := Fintype.equivFin ι
  let f : A → ι → ℤ := fun x p => WithZero.log (p.2.1.valuation (RatFunc ℚ) (ψ p.1 x))
  refine ⟨Fintype.card ι, fun x j => f x (e.symm j), ?_, ?_⟩
  · intro a b a' b' ha hb _ _
    funext j
    simp only [f, map_mul, Pi.add_apply]
    apply WithZero.log_mul
    · rw [Ne, Valuation.zero_iff]
      intro h0
      have := congrArg (ψ (e.symm j).1) ha
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    · rw [Ne, Valuation.zero_iff]
      intro h0
      have := congrArg (ψ (e.symm j).1) hb
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
  · rintro u v huv ⟨k, hk1, -⟩ h0
    apply hint
    intro i
    have hx0 : ψ i u ≠ 0 := by
      intro h0
      have := congrArg (ψ i) huv
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    have hdk : IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * ψ i u) := by
      have := hk1.map (ψ i)
      rwa [map_mul, map_pow, AlgHom.commutes] at this
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℚ[X]) (K := RatFunc ℚ)).1 hdk
    suffices hmem : ψ i u ∈ (algebraMap ℚ[X] (RatFunc ℚ)).range by
      obtain ⟨z, hz⟩ := hmem
      rw [← hz]; exact isIntegral_algebraMap
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    by_cases hw : w ∈ {w : HeightOneSpectrum ℚ[X] | w.asIdeal ∣ Ideal.span {d}}
    · have h1 := congrFun h0 (e ⟨i, ⟨w, hS.mem_toFinset.2 hw⟩⟩)
      simp only [Equiv.symm_apply_apply, Pi.zero_apply, f] at h1
      have hne : w.valuation (RatFunc ℚ) (ψ i u) ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact hx0
      rw [← WithZero.exp_log hne, h1, WithZero.exp_zero]
    · have hdw : d ∉ w.asIdeal := by
        intro hm; apply hw
        show w.asIdeal ∣ Ideal.span {d}
        rw [Ideal.dvd_span_singleton]; exact hm
      have hv1 : w.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) d) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hdw
      have hle : w.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) y) ≤ 1 :=
        w.valuation_le_one (K := RatFunc ℚ) y
      rw [hy, map_mul, map_pow, hv1, one_pow, one_mul] at hle
      exact hle

theorem evals (g : (RatFunc ℚ)[X]) (r₁ r₂ r₃ : RatFunc ℚ)
    (hg : g = (X - C r₁) * (X - C r₂) * (X - C r₃))
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    ∃ ψ : Fin 3 → (AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ),
      ∀ x, (∀ i, IsIntegral ℚ[X] (ψ i x)) → IsIntegral ℚ[X] x := by
  have hev : ∀ r, r = r₁ ∨ r = r₂ ∨ r = r₃ →
      g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (RatFunc ℚ) :
        RatFunc ℚ →+* RatFunc ℚ)) r = 0 := by
    intro r hr
    rw [hg, eval₂_mul, eval₂_mul]
    rcases hr with rfl | rfl | rfl <;> simp
  let ψ₁ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ :=
    AdjoinRoot.liftAlgHom g _ r₁ (hev r₁ (Or.inl rfl))
  let ψ₂ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ :=
    AdjoinRoot.liftAlgHom g _ r₂ (hev r₂ (Or.inr (Or.inl rfl)))
  let ψ₃ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ :=
    AdjoinRoot.liftAlgHom g _ r₃ (hev r₃ (Or.inr (Or.inr rfl)))
  have hm₁ : ∀ p, ψ₁ (AdjoinRoot.mk g p) = p.eval r₁ := by
    intro p; simp only [ψ₁, AdjoinRoot.liftAlgHom_mk]; rfl
  have hm₂ : ∀ p, ψ₂ (AdjoinRoot.mk g p) = p.eval r₂ := by
    intro p; simp only [ψ₂, AdjoinRoot.liftAlgHom_mk]; rfl
  have hm₃ : ∀ p, ψ₃ (AdjoinRoot.mk g p) = p.eval r₃ := by
    intro p; simp only [ψ₃, AdjoinRoot.liftAlgHom_mk]; rfl
  have ho₁ : ∀ r, ψ₁ (AdjoinRoot.of g r) = r := by
    intro r; simp only [ψ₁, AdjoinRoot.liftAlgHom_of]; rfl
  have ho₂ : ∀ r, ψ₂ (AdjoinRoot.of g r) = r := by
    intro r; simp only [ψ₂, AdjoinRoot.liftAlgHom_of]; rfl
  have ho₃ : ∀ r, ψ₃ (AdjoinRoot.of g r) = r := by
    intro r; simp only [ψ₃, AdjoinRoot.liftAlgHom_of]; rfl
  have c12 : IsCoprime (X - C r₁) (X - C r₂) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h12).isUnit
  have c13 : IsCoprime (X - C r₁) (X - C r₃) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h13).isUnit
  have c23 : IsCoprime (X - C r₂) (X - C r₃) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h23).isUnit
  have hinjA : ∀ w : AdjoinRoot g, ψ₁ w = 0 → ψ₂ w = 0 → ψ₃ w = 0 → w = 0 := by
    intro w
    induction w using AdjoinRoot.induction_on with
    | ih p =>
      intro e1 e2 e3
      rw [hm₁] at e1
      rw [hm₂] at e2
      rw [hm₃] at e3
      have d1 : (X - C r₁) ∣ p := dvd_iff_isRoot.2 e1
      have d2 : (X - C r₂) ∣ p := dvd_iff_isRoot.2 e2
      have d3 : (X - C r₃) ∣ p := dvd_iff_isRoot.2 e3
      rw [AdjoinRoot.mk_eq_zero, hg]
      exact IsCoprime.mul_dvd (IsCoprime.mul_left c13 c23) (IsCoprime.mul_dvd c12 d1 d2) d3
  have hint : ∀ x : AdjoinRoot g, IsIntegral ℚ[X] (ψ₁ x) → IsIntegral ℚ[X] (ψ₂ x) →
      IsIntegral ℚ[X] (ψ₃ x) → IsIntegral ℚ[X] x := by
    intro x ⟨p₁, hp₁, q₁⟩ ⟨p₂, hp₂, q₂⟩ ⟨p₃, hp₃, q₃⟩
    rw [← aeval_def] at q₁ q₂ q₃
    refine ⟨p₁ * p₂ * p₃, (hp₁.mul hp₂).mul hp₃, ?_⟩
    rw [← aeval_def]
    apply hinjA
    · rw [← Polynomial.aeval_algHom_apply, map_mul, map_mul, q₁, zero_mul, zero_mul]
    · rw [← Polynomial.aeval_algHom_apply, map_mul, map_mul, q₂, mul_zero, zero_mul]
    · rw [← Polynomial.aeval_algHom_apply, map_mul, q₃, mul_zero]
  exact ⟨![ψ₁, ψ₂, ψ₃], fun x h => hint x (h 0) (h 1) (h 2)⟩

theorem three_roots (A B : RatFunc ℚ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hc : 2 ≤ Multiset.card (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots) :
    ∃ r₁ r₂ r₃ : RatFunc ℚ, (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]) =
      (X - C r₁) * (X - C r₂) * (X - C r₃) ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  set g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B with hg
  have hmon : g.Monic := by rw [hg]; monicity!
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  obtain ⟨q, hq, hcd, hqr⟩ := exists_prod_multiset_X_sub_C_mul g
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hmon.ne_zero hq.symm
  have hqd : q.natDegree = 0 := by
    by_contra hne
    have h1 : q.natDegree = 1 := by omega
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
      (by rw [degree_eq_natDegree hq0, h1]; rfl : q.degree = 1)
    have : x ∈ q.roots := (mem_roots hq0).2 hx
    rw [hqr] at this
    exact Multiset.notMem_zero x this
  have hcard : Multiset.card g.roots = 3 := by omega
  have hprod : (g.roots.map fun a => X - C a).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
  obtain ⟨r₁, r₂, r₃, hr⟩ := Multiset.card_eq_three.1 hcard
  have hfac : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [← hprod, hr]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    ring
  have q0 := congrArg (eval 0) hfac
  have q1 := congrArg (eval 1) hfac
  have q2 := congrArg (eval (-1)) hfac
  simp only [hg, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub] at q0 q1 q2
  have hB : B = -(r₁ * r₂ * r₃) := by linear_combination q0
  have he1 : r₃ = -r₁ - r₂ := by linear_combination (q1 + q2) / 2 - q0
  have hA : A = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by linear_combination (q1 - q2) / 2
  have key : 4 * A ^ 3 + 27 * B ^ 2 = -((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
    rw [hA, hB, he1]; ring
  refine ⟨r₁, r₂, r₃, hfac, ?_, ?_, ?_⟩
  · intro h; apply hD; rw [key, h]; ring
  · intro h; apply hD; rw [key, h]; ring
  · intro h; apply hD; rw [key, h]; ring


end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3 in
theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro P hP g hcard d hd
  have hΔ : (OMA.S_arxiv_2009_08622.genericCurve P).Δ =
      -16 * (4 * (OMA.S_arxiv_2009_08622.genericCurve P).a₄ ^ 3 +
        27 * (OMA.S_arxiv_2009_08622.genericCurve P).a₆ ^ 2) := by
    have e1 : (OMA.S_arxiv_2009_08622.genericCurve P).a₁ = 0 := rfl
    have e2 : (OMA.S_arxiv_2009_08622.genericCurve P).a₂ = 0 := rfl
    have e3 : (OMA.S_arxiv_2009_08622.genericCurve P).a₃ = 0 := rfl
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, e1, e2, e3]
    ring
  have hD : 4 * (OMA.S_arxiv_2009_08622.genericCurve P).a₄ ^ 3 +
      27 * (OMA.S_arxiv_2009_08622.genericCurve P).a₆ ^ 2 ≠ 0 := by
    intro h0; apply hP; rw [hΔ, h0, mul_zero]
  obtain ⟨r₁, r₂, r₃, hfac, h12, h13, h23⟩ := three_roots _ _ hD hcard
  obtain ⟨ψ, hψ⟩ := evals g r₁ r₂ r₃ hfac h12 h13 h23
  exact val_core ψ hψ d hd

end Child2

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.main Child0.result Child1.result Child2.result
