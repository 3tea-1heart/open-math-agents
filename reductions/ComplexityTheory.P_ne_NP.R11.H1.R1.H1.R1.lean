import OMAReductions.R_ComplexityTheory_P_ne_NP_R11_H1_R1

/-!
# Succinct 3-SAT reduction for `NEXP ≠ coNEXP`

This reduction eliminates the abstract existential quantifier over languages `L ∈ NEXP` from
`OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1.H1` (`NEXP ≠ coNEXP`) by instantiating `L` with
Papadimitriou–Yannakakis's canonical `NEXP`-complete language **Succinct 3-SAT**.

## Encoding of a Succinct 3-SAT instance

An instance `x : List Bool` is parsed as `undelimit x = some (nBits, rest)` together with
`bitDecode rest = some gs` for `gs : List (ℕ × ℕ)`:
* `n := nBits.length` is the clause/variable address bit-width in unary, so `n ≤ x.length` and
  an assignment `w : List Bool` of length `2 ^ n` satisfies `w.length ≤ 2 ^ x.length`.
* `gs : List (ℕ × ℕ)` is a straight-line NAND circuit over `n` input wires: starting from the
  `n`-bit little-endian binary representation `(List.range n).map i.testBit` of clause index
  `i < 2 ^ n`, each gate `(a, b) ∈ gs` appends `!(ws[a]?.getD false && ws[b]?.getD false)` to
  the wire table `ws`.
* Reversing the final wire table `out := wires.reverse` exposes the last `3 * (n + 1)` wires as
  three `(n + 1)`-bit literals: for each slice `s`, `s.headD false` is the target truth value
  (sign) and `(s.tail.take n).foldl (fun j b => 2 * j + cond b 1 0) 0` is the big-endian `n`-bit
  variable index `< 2 ^ n`.
* `x` belongs to `Succinct 3-SAT` iff there exists an assignment `w : List Bool` of length
  `2 ^ n` satisfying at least one of the three literals for every clause index `i < 2 ^ n`.

## Hypotheses

* **`H1`** (true, Turing-machine closure): the Succinct 3-SAT verifier `succVer (x, w)` is
  polynomial-time computable (`IsPolyTime`). Because `succVer` loops only over
  `List.range w.length` (after checking `w.length = 2 ^ n`), its running time is polynomial in
  `|(x, w)|` even on malformed witness lengths.
* **`H2`** (open core): the complement of `Succinct 3-SAT` is not in `NEXP`. Since
  `Succinct 3-SAT` is `NEXP`-complete under polynomial-time many-one reductions, `H2` is
  equivalent to `NEXP ≠ coNEXP`.

## Proof of `main`

Using `undelimit_fst_length_le : undelimit x = some (nBits, rest) → nBits.length ≤ x.length`,
any witness `w` with `w.length = 2 ^ nBits.length` automatically obeys
`w.length ≤ 2 ^ x.length = 2 ^ Polynomial.X.eval x.length`, and `List.all_eq_true` on
`List.range w.length` identifies the computable verifier `succVer (x, w)` with the semantic
`∀ i < 2 ^ n` clause condition. Combining `H1` and `H2` with `p := Polynomial.X` yields
`OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1.H1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1

open ComplexityTheory BitstringEncoding

/-- The Succinct 3-SAT verifier is polynomial-time computable in `|(x, w)|`: it parses the unary
bit-width `n = nBits.length` and NAND gate list `gs : List (ℕ × ℕ)` from `x`, checks
`w.length = 2 ^ n`, and verifies that every clause index `i ∈ List.range w.length` produces at
least one literal satisfied by `w`. -/
def H1 : Prop :=
  IsPolyTime (fun xw : List Bool × List Bool =>
    match undelimit xw.1 with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => false
      | some gs =>
        let n := nBits.length
        decide (xw.2.length = 2 ^ n) &&
          (List.range xw.2.length).all (fun i =>
            let wires := gs.foldl
              (fun (ws : List Bool) (g : ℕ × ℕ) =>
                ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)])
              ((List.range n).map i.testBit)
            let out := wires.reverse
            let lit := fun (s : List Bool) =>
              (xw.2[(s.tail.take n).foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false) ==
                s.headD false
            lit out || lit (out.drop (n + 1)) || lit ((out.drop (n + 1)).drop (n + 1))))

/-- The complement of Succinct 3-SAT is not in `NEXP` (the canonical `coNEXP`-complete core of
`NEXP ≠ coNEXP`). -/
def H2 : Prop :=
  let succ3SAT : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => false
      | some gs =>
        let n := nBits.length
        @decide (∃ w : List Bool, w.length = 2 ^ n ∧
          ∀ i < 2 ^ n,
            let wires := gs.foldl
              (fun (ws : List Bool) (g : ℕ × ℕ) =>
                ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)])
              ((List.range n).map i.testBit)
            let out := wires.reverse
            let lit := fun (s : List Bool) =>
              (w[(s.tail.take n).foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false) ==
                s.headD false
            (lit out || lit (out.drop (n + 1)) || lit ((out.drop (n + 1)).drop (n + 1))) = true)
          (Classical.propDecidable _)
  succ3SATᶜ ∉ {M : DecisionProblem | ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
    IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p'.eval x.length ∧ R' (x, w) = true}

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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h2
  refine ⟨_, Polynomial.X, _, h1, ?_, h2⟩
  intro x
  cases hu : undelimit x with
  | none =>
    simp [hu]
  | some p =>
    rcases p with ⟨nBits, rest⟩
    cases hd : (bitDecode rest : Option (List (ℕ × ℕ))) with
    | none =>
      simp [hu, hd]
    | some gs =>
      have hlen : nBits.length ≤ x.length := undelimit_fst_length_le x nBits rest hu
      have hpow : 2 ^ nBits.length ≤ 2 ^ x.length :=
        Nat.pow_le_pow_right (by decide) hlen
      simp only [hu, hd, Polynomial.eval_X, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true,
        List.mem_range]
      constructor
      · rintro ⟨w, hw, hall⟩
        refine ⟨w, hw ▸ hpow, hw, ?_⟩
        intro i hi
        exact hall i (hw ▸ hi)
      · rintro ⟨w, _, hw, hall⟩
        refine ⟨w, hw, ?_⟩
        intro i hi
        exact hall i (hw.symm ▸ hi)

end OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1
