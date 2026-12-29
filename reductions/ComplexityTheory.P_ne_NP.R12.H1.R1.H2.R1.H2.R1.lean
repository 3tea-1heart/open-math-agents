import OMAReductions.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1

-- Credit: @Zauberio

/-!
# `UEOPL ∉ FP` implies `EOPL ∉ FP` (`CLS ⊄ FP`) (`R12.H1.R1.H2.R1.H2`)

This reduction formalizes the fundamental inclusion `UEOPL ⊆ EOPL = CLS` of Fearnley–Gordon–Mehta–
Savani (STOC 2019 / JACM 2020, *Unique End of Potential Line*), reducing the `CLS`-complete search
problem `End-of-Potential-Line` (`EOPL`, `OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1.H2`) to
the `UEOPL`-complete search problem `Unique End-of-Potential-Line` (`UEOPL`), which captures Unique
Sink Orientations (USO) of cubes, Simple Stochastic Games, and P-Matrix LCP.

## Construction

An instance `x : List Bool` of `UEOPL` uses the identical `(n, cS, cP, cV)` NAND-circuit encoding
as `EOPL` (`S, P, V : {0,1}^n → {0,1}^n` for `n ≥ 1`). A `2n`-bit witness `w = u ++ v` (`|u| = |v| = n`)
is a valid `UEOPL` solution iff either:

1. **Standard `EOPL` solution (`u`)**: `u = 0^n` is not a strict `→_V`-source, or `u ≠ 0^n` is a
   `→_V`-endpoint (`outV u != incV u`) or a potential-monotonicity violation
   (`out u ∧ val (V (S u)) ≤ val (V u)`).
2. **Two-source violation (`u, v`)**: `u ≠ v` are two distinct `→_V`-sources
   (`outV u ∧ ¬ incV u ∧ outV v ∧ ¬ incV v`), refuting uniqueness of the line.
3. **Potential-overlap violation (`u, v`)**: `u ≠ v`, `u →_V S u`, `v` is active
   (`outV v ∨ incV v`), and `val (V u) ≤ val (V v) < val (V (S u))`, refuting that all active
   vertices lie on a single strictly potential-increasing line.

Given any polynomial-time `EOPL` solver `f`, doubling its output `g x := f x ++ f x` produces a
valid `UEOPL` solution on every instance (satisfying Clause 1 whenever `f x` solves `EOPL`, and
remaining empty on malformed/`n = 0` instances). Contrapositively, `UEOPL ∉ FP` (`H2`) implies
`EOPL ∉ FP`.

## Hypotheses

* **`H1`** (provable TM2 closure): doubling the output of any polynomial-time function
  (`fun x => f x ++ f x`) preserves `IsPolyTime`.
* **`H2`** (open core, `UEOPL ∉ FP`): no polynomial-time algorithm solves
  `Unique End-of-Potential-Line` on all `(n, S, P, V)` NAND-circuit instances.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1_H2_R1

open ComplexityTheory

/-- Doubling the output of any polynomial-time function (`x ↦ f x ++ f x`) preserves
polynomial-time computability. -/
def H1 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun x : List Bool => f x ++ f x)

/-- `UEOPL ∉ FP` (Fearnley–Gordon–Mehta–Savani 2020): no polynomial-time algorithm solves
`Unique End-of-Potential-Line` on all `(n, S, P, V)` NAND-circuit instances. -/
def H2 : Prop :=
  let un : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let ns : ℕ → List Bool → Option (List ℕ × List Bool) := Nat.rec (fun bs => some ([], bs))
    (fun _ p bs => do let (a, bs) ← un bs; let (as, bs) ← p bs; some (a :: as, bs))
  let gs : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) := Nat.rec (fun bs => some ([], bs))
    (fun _ p bs => do let (a, bs) ← un bs; let (b, bs) ← un bs; let (l, bs) ← p bs; some ((a, b) :: l, bs))
  let ci := fun (n : ℕ) (bs : List Bool) => do
    let (k, bs) ← un bs; let (l, bs) ← gs k bs; let (os, bs) ← ns n bs; some ((l, os), bs)
  let ev := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (ws[·]?.getD false)
  let val := List.foldr (fun (b : Bool) a => b.toNat + 2 * a) 0
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← un xw.1; let (cS, bs) ← ci n bs; let (cP, bs) ← ci n bs
             let (cV, _) ← ci n bs; some (n, cS, cP, cV) with
    | none => xw.2.isEmpty
    | some (n, cS, cP, cV) => if n = 0 then xw.2.isEmpty else
      let S := ev cS; let P := ev cP; let V := ev cV; let z := List.replicate n false
      let o := fun a => decide (S a ≠ a) && decide (P (S a) = a)
      let i := fun a => decide (P a ≠ a) && decide (S (P a) = a)
      let oV := fun a => o a && decide (val (V a) < val (V (S a)))
      let iV := fun a => i a && decide (val (V (P a)) < val (V a))
      let u := xw.2.take n; let v := xw.2.drop n
      decide (xw.2.length = 2 * n) &&
        ((if u = z then !(oV z && !iV z)
          else (oV u != iV u) || (o u && decide (val (V (S u)) ≤ val (V u)))) ||
         (decide (u ≠ v) && oV u && ((!iV u && oV v && !iV v) ||
           ((oV v || iV v) && decide (val (V u) ≤ val (V v)) && decide (val (V v) < val (V (S u)))))))
  ∀ g : List Bool → List Bool, IsPolyTime g → ∃ x, R (x, g x) = false

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1.H2 := by
  intro hDup hUEOPL f hf
  obtain ⟨x, hx⟩ := hUEOPL (fun y => f y ++ f y) (hDup f hf)
  refine ⟨x, ?_⟩
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  dsimp only at hx ⊢
  cases hp : (do let (n, bs) ← unary x; let (cS, bs) ← circ n bs; let (cP, bs) ← circ n bs
                 let (cV, _) ← circ n bs; some (n, cS, cP, cV)) with
  | none =>
    rw [hp] at hx
    dsimp only at hx ⊢
    cases hfx : f x with
    | nil => simp [hfx] at hx
    | cons _ _ => rfl
  | some q =>
    rcases q with ⟨n, cS, cP, cV⟩
    rw [hp] at hx
    dsimp only at hx ⊢
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte] at hx ⊢
      cases hfx : f x with
      | nil => simp [hfx] at hx
      | cons _ _ => rfl
    · simp only [hn0, ↓reduceIte] at hx ⊢
      refine Bool.eq_false_iff.mpr fun hTrue => ?_
      have hT := hTrue
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
      rcases hT with ⟨hLen, hBody⟩
      have hLen2 : (f x ++ f x).length = 2 * n := by
        rw [List.length_append, hLen]; omega
      have hTake : (f x ++ f x).take n = f x := List.take_left' hLen
      rw [hTake] at hx
      simp only [hLen2, decide_true, Bool.true_and, hBody, Bool.true_or] at hx
      cases hx

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1_H2_R1
