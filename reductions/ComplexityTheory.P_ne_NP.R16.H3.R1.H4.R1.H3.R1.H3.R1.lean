import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1

/-!
# Complement closure of `E`: `NE ≠ coNE` implies `NE ⊄ E`

This reduction reduces the open separation `NE ⊄ E`
(`OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1.H3`) to the stronger separation
`NE ≠ coNE` (`H1`) together with the deterministic-to-nondeterministic inclusion `E ⊆ NE` (`H2`),
proving directly inside `main` that `E = DTIME(2^{O(n)})` is closed under complement (`E = coE`).

* **`H1` (`NE ≠ coNE`)**: there exists a language `L ∈ NE` (polynomial-time verifier with
  certificates of length at most `2 ^ (c * |x| + c)`) whose complement `Lᶜ` is not in `NE`.
* **`H2` (`E ⊆ NE`)**: every decision problem decided by a deterministic multi-stack Turing
  machine (`Turing.TM2ComputableInTime`) in linear-exponential time `2 ^ (k * n + k)` admits
  a polynomial-time verifier with certificates of length at most `2 ^ (c * |x| + c)`.

## Proof of `main`

Given `L ∈ NE` with `Lᶜ ∉ NE` from `H1`, assume for contradiction that `L ∈ E` via a `FinTM2`
machine `m` running in time `m.time n ≤ 2 ^ (k * n + k)`. Because `BitstringEncoding Bool`
encodes `b : Bool` as `[b]`, composing `m.outputAlphabet` with the Boolean negation equivalence
`Bool.not : Bool ≃ Bool` yields a `TM2ComputableInTime` decider for `Lᶜ` with the exact same
machine `m.tm` and exact same time bound `m.time`. Hence `Lᶜ ∈ E`. Applying `H2` (`E ⊆ NE`)
places `Lᶜ ∈ NE`, contradicting `H1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- `NE ≠ coNE`: some language in linear-exponential nondeterministic time `NTIME(2^{O(n)})`
(polynomial-time verifier, certificates of length at most `2 ^ (c * |x| + c)`) has a
complement that is not in `NE`. -/
def H1 : Prop :=
  ∃ (L : DecisionProblem) (c : ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (c * x.length + c) ∧ R (x, w) = true) ∧
    Lᶜ ∉ {M : DecisionProblem | ∃ (c' : ℕ) (R' : List Bool × List Bool → Bool),
      IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (c' * x.length + c') ∧ R' (x, w) = true}

/-- Deterministic linear-exponential time is contained in nondeterministic linear-exponential
time (`E ⊆ NE`): every decision problem decided by a multi-stack Turing machine in time at most
`2 ^ (k * n + k)` admits a polynomial-time verifier with certificates of length at most
`2 ^ (c * |x| + c)`. -/
def H2 : Prop :=
  ∀ (L : DecisionProblem) (k : ℕ)
    (m : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
    (∀ n : ℕ, m.time n ≤ 2 ^ (k * n + k)) →
    ∃ (c : ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (c * x.length + c) ∧ R (x, w) = true

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1.H3 := by
  rintro ⟨L, c, R, hR, hL, hnot⟩ hESubNE
  refine ⟨L, c, R, hR, hL, ?_⟩
  rintro ⟨k, m, htime⟩
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let m' : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode Lᶜ :=
    { tm := m.tm
      inputAlphabet := m.inputAlphabet
      outputAlphabet := m.outputAlphabet.trans eNot
      time := m.time
      outputsFun := fun x => by
        have h := m.outputsFun x
        have hout :
            List.map (m.outputAlphabet.trans eNot).invFun
              ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (Lᶜ x)) =
            List.map m.outputAlphabet.invFun
              ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (L x)) := by
          change [(m.outputAlphabet.trans eNot).invFun (!L x)] = [m.outputAlphabet.invFun (L x)]
          simp [eNot]
        rw [hout]
        exact h }
  exact hnot (hESubNE Lᶜ k m' htime)

end OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1
