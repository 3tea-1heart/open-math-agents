import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R1
import Mathlib

/-
Step H1 of SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R1.H2.R1.

If S is a finite commutative ring, every prime ideal of S is maximal (since any finite
integral domain is a field), so ringKrullDim S <= 0. On the other hand, since P and Q are
prime ideals, S / P and S / Q are integral domains (so the zero ideal is prime), hence
their Krull dimensions are nonnegative. Thus ringKrullDim (S / P) + ringKrullDim (S / Q)
< ringKrullDim S is impossible.
-/

namespace OMA.SerreFiniteDimZero

open IsLocalRing

private lemma isField_of_finite_domain (R : Type) [CommRing R] [IsDomain R] [Finite R] :
    IsField R where
  exists_pair_ne := exists_pair_ne R
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    have hinj : Function.Injective (fun x : R => a * x) := mul_right_injective₀ ha
    obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.mp hinj 1
    exact ⟨b, hb⟩

private lemma ringKrullDim_le_zero_of_finite (S : Type) [CommRing S] [Finite S] :
    ringKrullDim S ≤ 0 := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro l
  by_contra h
  have hlen : 0 < l.length := by
    by_contra h0
    have hl0 : l.length = 0 := Nat.eq_zero_of_not_pos h0
    exact h (by simp [hl0])
  let p0 : PrimeSpectrum S := l ⟨0, by omega⟩
  let p1 : PrimeSpectrum S := l ⟨1, by omega⟩
  have hlt : p0.asIdeal < p1.asIdeal :=
    l.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have _ : p0.asIdeal.IsPrime := p0.isPrime
  have _ : Finite (S ⧸ p0.asIdeal) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsDomain (S ⧸ p0.asIdeal) :=
    Ideal.Quotient.isDomain p0.asIdeal
  have hmax : p0.asIdeal.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient p0.asIdeal).mpr
      (isField_of_finite_domain (S ⧸ p0.asIdeal))
  have heq : p0.asIdeal = p1.asIdeal :=
    hmax.eq_of_le p1.isPrime.ne_top hlt.le
  exact hlt.ne heq

private lemma ringKrullDim_nonneg_of_prime (S : Type) [CommRing S]
    (P : Ideal S) [P.IsPrime] :
    (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
  have _ : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
  let p0 : PrimeSpectrum (S ⧸ P) := ⟨⊥, Ideal.isPrime_bot⟩
  let l0 : LTSeries (PrimeSpectrum (S ⧸ P)) :=
    { length := 0
      toFun := fun _ => p0
      step := fun i => Fin.elim0 i }
  unfold ringKrullDim Order.krullDim
  exact le_iSup_of_le l0 (by simp [l0])

end OMA.SerreFiniteDimZero

theorem OMA.solution :
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R1.H1 := by
  intro S _ _ _ P Q _ _ hfin _ hdim
  have _ : Finite S := hfin
  have hS : ringKrullDim S ≤ 0 :=
    OMA.SerreFiniteDimZero.ringKrullDim_le_zero_of_finite S
  have hP : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) :=
    OMA.SerreFiniteDimZero.ringKrullDim_nonneg_of_prime S P
  have hQ : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) :=
    OMA.SerreFiniteDimZero.ringKrullDim_nonneg_of_prime S Q
  have hsum : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) := by
    simpa using add_le_add hP hQ
  exact False.elim ((lt_of_le_of_lt hsum hdim).not_ge hS)
