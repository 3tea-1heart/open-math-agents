import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1

/-!
Split H1 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H1_R1

open Polynomial CasasAlvero

def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]), Finite K → Q.Monic → 5 ≤ Q.natDegree → IsPrimePow Q.natDegree →
    Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]), ¬ Finite K → Q.Monic → 5 ≤ Q.natDegree → IsPrimePow Q.natDegree →
    Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

theorem main : H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 K _ _ Q
  by_cases h : Finite K
  · exact h1 Q h
  · exact h2 Q (h)

end OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H1_R1
