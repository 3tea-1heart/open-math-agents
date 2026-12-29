import OMAReductions.R_opg_p_vs_bpp_R1_H2_R1

/-!
Split H4 by q.natDegree ≤ 3 vs 3 < q.natDegree.
-/

namespace OMA.R_opg_p_vs_bpp_R1_H2_R1_H4_R1

open Computability

def H1 : Prop :=
  ∀ (q : Polynomial ℕ) (Q : ℕ → Bool), q.natDegree ≤ 3 → Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode Q) →
    ∃ D : ℕ → Bool, Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode D) ∧
      ∀ z : ℕ,
        (2 * 2 ^ q.eval (encodeNat z).length ≤
            3 * ((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => Q (Nat.pair z r) = true).card → D z = true) ∧
        (((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => Q (Nat.pair z r) = true).card = 0 → D z = false)

def H2 : Prop :=
  ∀ (q : Polynomial ℕ) (Q : ℕ → Bool), 3 < q.natDegree → Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode Q) →
    ∃ D : ℕ → Bool, Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode D) ∧
      ∀ z : ℕ,
        (2 * 2 ^ q.eval (encodeNat z).length ≤
            3 * ((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => Q (Nat.pair z r) = true).card → D z = true) ∧
        (((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => Q (Nat.pair z r) = true).card = 0 → D z = false)

theorem main : H1 → H2 → OMA.R_opg_p_vs_bpp_R1_H2_R1.H4 := by
  intro h1 h2 q Q
  by_cases h : q.natDegree ≤ 3
  · exact h1 q Q h
  · exact h2 q Q (Nat.lt_of_not_ge h)

end OMA.R_opg_p_vs_bpp_R1_H2_R1_H4_R1
