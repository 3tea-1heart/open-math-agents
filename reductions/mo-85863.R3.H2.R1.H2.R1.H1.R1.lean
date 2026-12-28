import OMAReductions.R_mo_85863_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_85863_R3_H2_R1_H2_R1_H1_R1
open Polynomial Finset OMA.S_mo_85863

def H1 : Prop :=
  ∀ d s i : ℕ, (2*i < s^2+2*(d+1) ∨ s^2+2*d*s ≤ i+2*d) →
    0 ≤ (∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
        qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
        (qbinom (d+m) m * qPoch m)).coeff i

def H2 : Prop :=
  ∀ d s i : ℕ, 13*s ≤ d → 0 ≤ (∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
        qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
        (qbinom (d+m) m * qPoch m)).coeff i

-- The ambient excess is bounded by the layer order. Both coefficient
-- ranges outside the possible negative contributions have been removed.
def H3 : Prop :=
  ∀ d s i : ℕ, s+3 ≤ 2*d → d < 13*s →
    s^2+2*(d+1) ≤ 2*i → i+2*d < s^2+2*d*s →
    0 ≤ (∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
        qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
        (qbinom (d+m) m * qPoch m)).coeff i

theorem main : H1 → H2 → H3 → OMA.R_mo_85863_R3_H2_R1_H2_R1.H1 := by
  intro edge wide middle N s i hs
  have hd : s+3 ≤ 2*(N-s) := by omega
  by_cases h : 2*i < s^2+2*(N-s+1) ∨ s^2+2*(N-s)*s ≤ i+2*(N-s)
  · exact edge _ _ _ h
  by_cases h' : 13*s ≤ N-s
  · exact wide _ _ _ h'
  exact middle _ _ _ hd (by omega) (by omega) (by omega)

end OMA.R_mo_85863_R3_H2_R1_H2_R1_H1_R1
