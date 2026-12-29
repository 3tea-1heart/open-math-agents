import OMAReductions.R_opg_p_vs_bpp_R2

/-!
Split H4 by q.natDegree ≤ 3 vs 3 < q.natDegree.
-/

namespace OMA.R_opg_p_vs_bpp_R2_H4_R1

open Computability

def H1 : Prop :=
  ∀ (q : Polynomial ℕ) (T : ℕ → Bool), q.natDegree ≤ 3 → Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T) →
    ∃ (ℓ : Polynomial ℕ) (G : ℕ → ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G) ∧
      ∀ z : ℕ,
        2 * 2 ^ q.eval (encodeNat z).length ≤
            3 * ((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => T (Nat.pair z r) = true).card →
          ∃ j < ℓ.eval (encodeNat z).length, T (Nat.pair z (G (Nat.pair z j))) = true

def H2 : Prop :=
  ∀ (q : Polynomial ℕ) (T : ℕ → Bool), 3 < q.natDegree → Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T) →
    ∃ (ℓ : Polynomial ℕ) (G : ℕ → ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G) ∧
      ∀ z : ℕ,
        2 * 2 ^ q.eval (encodeNat z).length ≤
            3 * ((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => T (Nat.pair z r) = true).card →
          ∃ j < ℓ.eval (encodeNat z).length, T (Nat.pair z (G (Nat.pair z j))) = true

theorem main : H1 → H2 → OMA.R_opg_p_vs_bpp_R2.H4 := by
  intro h1 h2 q T
  by_cases h : q.natDegree ≤ 3
  · exact h1 q T h
  · exact h2 q T (Nat.lt_of_not_ge h)

end OMA.R_opg_p_vs_bpp_R2_H4_R1
