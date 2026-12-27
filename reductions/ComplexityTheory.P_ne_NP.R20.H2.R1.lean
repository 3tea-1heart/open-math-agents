import OMAReductions.R_ComplexityTheory_P_ne_NP_R20

/-!
# Complement-symmetry projection for `NAE-3-SAT` (`R20.H2`)

This reduction instantiates the abstract projected-witness separation
`OMA.R_ComplexityTheory_P_ne_NP_R20.H2` with Schaefer's canonical `NP`-complete language
**Not-All-Equal 3-SAT (`NAE-3-SAT`)** together with its canonical complement-symmetry quotient
projection `π : List Bool → List Bool`:
```
π []         = []
π (true :: r)  = false :: r.map Bool.not
π (false :: r) = false :: r
```
Because every `NAE-3-SAT` clause `(ℓ₁, ℓ₂, ℓ₃)` holds on an assignment `w` iff not all three
literals take the same truth value, flipping every bit of `w` preserves satisfaction of every
in-bounds clause. Thus `π` is a length-preserving (`(π w).length ≤ w.length`), idempotent
polynomial-time projection onto the canonical half-space `{w | w.headD false = false}` under
which the `NAE-3-SAT` verifier `Q` is strictly invariant (`Q (x, π w) = Q (x, w)`).

## Encoding of a `NAE-3-SAT` instance

An instance `x : List Bool` is parsed as `undelimit x = some (nBits, rest)` together with
`bitDecode rest = some cs` for `cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))`:
* `n := nBits.length` is the number of Boolean variables in unary (so `n ≤ x.length ≤ x.length ^ 1 + 1`).
* Each clause `c = ((s₁, v₁), (s₂, v₂), (s₃, v₃))` specifies three literals `(sign, varIndex)` with
  `v₁, v₂, v₃ < n`.
* `x` belongs to `NAE-3-SAT` iff there exists an assignment `w : List Bool` of length `n`
  such that for every clause `c ∈ cs`, the three literal truth values are not all equal.

## Hypotheses

* **`H1`** (provable TM2 closure): the complement-symmetry quotient projection `π` is
  polynomial-time computable (`IsPolyTime π`).
* **`H2`** (provable TM2 closure): the `NAE-3-SAT` verifier `Q (x, w)` is polynomial-time
  computable (`IsPolyTime Q`).
* **`H3`** (open core, `NAE-3-SAT ∉ P`): no polynomial-time algorithm decides `NAE-3-SAT`.

## Proof of `main`

Using `evalLit_map_not` and `nae_not_inv`, we prove directly that `Q (x, π w) = Q (x, w)` for
all `x, w : List Bool`, and combine `(π w).length ≤ w.length` with `d := 1` and
`undelimit_fst_length_le` (`nBits.length ≤ x.length ≤ x.length ^ 1 + 1`) to inhabit
`OMA.R_ComplexityTheory_P_ne_NP_R20.H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1

open ComplexityTheory BitstringEncoding

/-- The complement-symmetry quotient projection `π` (mapping any truth assignment with leading
bit `true` to its bitwise complement, and leaving other assignments unchanged) is
polynomial-time computable. -/
def H1 : Prop :=
  IsPolyTime (fun w : List Bool =>
    match w with
    | [] => []
    | true :: r => false :: r.map Bool.not
    | false :: r => false :: r)

/-- The `NAE-3-SAT` verifier is polynomial-time computable: it parses the unary variable count
`n = nBits.length` and clause list `cs` from `x`, checks `w.length = n`, verifies that all
clause variable indices lie below `n`, and verifies that no clause has all three literals
equal under `w`. -/
def H2 : Prop :=
  IsPolyTime (fun xw : List Bool × List Bool =>
    match undelimit xw.1 with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        decide (xw.2.length = n) &&
          cs.all (fun c =>
            decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n) &&
              let b1 := (xw.2[c.1.2]?.getD false) == c.1.1
              let b2 := (xw.2[c.2.1.2]?.getD false) == c.2.1.1
              let b3 := (xw.2[c.2.2.2]?.getD false) == c.2.2.1
              !(b1 == b2 && b2 == b3)))

/-- `NAE-3-SAT ∉ P`: no polynomial-time algorithm decides Not-All-Equal 3-SAT. -/
def H3 : Prop :=
  ¬ IsPolyTime (fun x : List Bool =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (∃ w : List Bool, w.length = n ∧
          ∀ c ∈ cs,
            c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n ∧
              let b1 := (w[c.1.2]?.getD false) == c.1.1
              let b2 := (w[c.2.1.2]?.getD false) == c.2.1.1
              let b3 := (w[c.2.2.2]?.getD false) == c.2.2.1
              (!(b1 == b2 && b2 == b3)) = true)
          (Classical.propDecidable _))

theorem undelimit_fst_length_le :
    ∀ (x nBits rest : List Bool), undelimit x = some (nBits, rest) → nBits.length ≤ x.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: xs, nBits, rest, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.zero_le _
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: xs, nBits, rest, h => by
    simp only [undelimit] at h
    cases hu : undelimit xs with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨a, r⟩
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := undelimit_fst_length_le xs a r hu
      simp only [List.length_cons]
      omega

theorem nae_not_inv (b1 b2 b3 : Bool) :
    (!(((!b1) == (!b2)) && ((!b2) == (!b3)))) = !(b1 == b2 && b2 == b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem evalLit_map_not (w : List Bool) (s : Bool) (v : ℕ) (hv : v < w.length) :
    ((w.map Bool.not)[v]?.getD false == s) = !(w[v]?.getD false == s) := by
  have hv' : v < (w.map Bool.not).length := by simpa using hv
  rw [List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hv', List.getElem_map]
  simp only [Option.getD_some]
  cases w[v] <;> cases s <;> rfl

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R20.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  refine ⟨1, _, _, _, h1, ?_, h2, ?_, h3⟩
  · intro w
    cases w with
    | nil => simp
    | cons b r => cases b <;> simp
  · intro x
    cases hu : undelimit x with
    | none => simp [hu]
    | some p =>
      rcases p with ⟨nBits, rest⟩
      cases hd : (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => simp [hu, hd]
      | some cs =>
        have hlen : nBits.length ≤ x.length ^ 1 + 1 := by
          have h := undelimit_fst_length_le x nBits rest hu
          simp only [pow_one]
          omega
        have hproj : ∀ w : List Bool,
            (let pw := match w with
              | [] => []
              | true :: r => false :: r.map Bool.not
              | false :: r => false :: r
            decide (pw.length = nBits.length) &&
              cs.all (fun c =>
                decide (c.1.2 < nBits.length) && decide (c.2.1.2 < nBits.length) &&
                  decide (c.2.2.2 < nBits.length) &&
                  let b1 := (pw[c.1.2]?.getD false) == c.1.1
                  let b2 := (pw[c.2.1.2]?.getD false) == c.2.1.1
                  let b3 := (pw[c.2.2.2]?.getD false) == c.2.2.1
                  !(b1 == b2 && b2 == b3))) =
            (decide (w.length = nBits.length) &&
              cs.all (fun c =>
                decide (c.1.2 < nBits.length) && decide (c.2.1.2 < nBits.length) &&
                  decide (c.2.2.2 < nBits.length) &&
                  let b1 := (w[c.1.2]?.getD false) == c.1.1
                  let b2 := (w[c.2.1.2]?.getD false) == c.2.1.1
                  let b3 := (w[c.2.2.2]?.getD false) == c.2.2.1
                  !(b1 == b2 && b2 == b3))) := by
          intro w
          cases w with
          | nil => rfl
          | cons b r =>
            cases b with
            | false => rfl
            | true =>
              dsimp only
              have hmap : false :: r.map Bool.not = (true :: r).map Bool.not := rfl
              rw [hmap, List.length_map]
              by_cases hw : (true :: r).length = nBits.length
              · simp only [hw, decide_true, Bool.true_and]
                congr 1
                funext c
                by_cases h1c : c.1.2 < nBits.length
                · by_cases h2c : c.2.1.2 < nBits.length
                  · by_cases h3c : c.2.2.2 < nBits.length
                    · simp only [h1c, h2c, h3c, decide_true, Bool.true_and]
                      rw [evalLit_map_not (true :: r) c.1.1 c.1.2 (hw.symm ▸ h1c),
                          evalLit_map_not (true :: r) c.2.1.1 c.2.1.2 (hw.symm ▸ h2c),
                          evalLit_map_not (true :: r) c.2.2.1 c.2.2.2 (hw.symm ▸ h3c)]
                      exact nae_not_inv _ _ _
                    · simp [h1c, h2c, h3c]
                  · simp [h1c, h2c]
                · simp [h1c]
              · simp only [hw, decide_false, Bool.false_and]
        simp only [hu, hd, decide_eq_true_eq]
        constructor
        · rintro ⟨w, hw, hall⟩
          refine ⟨w, hw ▸ hlen, ?_⟩
          rw [hproj w]
          simp only [hw, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          intro c hc
          obtain ⟨hc1, hc2, hc3, hnae⟩ := hall c hc
          exact ⟨⟨⟨hc1, hc2⟩, hc3⟩, hnae⟩
        · rintro ⟨w, _, hver⟩
          rw [hproj w] at hver
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hver
          rcases hver with ⟨hw, hall⟩
          refine ⟨w, hw, fun c hc => ?_⟩
          obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hnae⟩ := hall c hc
          exact ⟨hc1, hc2, hc3, hnae⟩

end OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1
