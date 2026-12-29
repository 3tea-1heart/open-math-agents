import Mathlib

namespace OMA.S_mo_512296

open CategoryTheory CategoryTheory.Limits

/-- Gaitsgory–Raskin §3.2.8 中闭点处代数二分的普通模范畴版本。
对投射的底环模，限制标量的本质像由一个开闭子集上的幂等元刻画。
当底环的谱连通时，一个非零模的存在就排除了零分量。 -/
theorem main :
    ∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A] [Module.Projective R A],
      let U := ModuleCat.restrictScalars.{0} (algebraMap R A)
      U.Full →
        (∃ e : R, IsIdempotentElem e ∧
          IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) ∧
          (∀ M : ModuleCat.{0} R, U.essImage M ↔ ∀ m : M, e • m = m) ∧
          (∀ p : PrimeSpectrum R, U.essImage (ModuleCat.of R (R ⧸ p.asIdeal)) ↔
            p ∈ PrimeSpectrum.basicOpen e)) ∧
        (PreconnectedSpace (PrimeSpectrum R) →
          (Subsingleton A ∧ ∀ N : ModuleCat.{0} A, IsZero N) ∨
          (Function.Bijective (algebraMap R A) ∧ U.IsEquivalence)) := by sorry

end OMA.S_mo_512296
