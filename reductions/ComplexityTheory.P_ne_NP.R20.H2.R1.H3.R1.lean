import OMAReductions.R_ComplexityTheory_P_ne_NP_R20_H2_R1

/-!
# Schaefer's reduction: `3-SAT ≤_p NAE-3-SAT` (`R20.H2.R1.H3`)

This reduction reduces `OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1.H3` (`NAE-3-SAT ∉ P`) to
Cook–Levin's canonical `NP`-complete problem **`3-SAT ∉ P`** via Schaefer's classic 2-clause
splitting reduction (Schaefer 1978, *The complexity of satisfiability problems*).

## Construction

Given a valid `3-SAT` instance `(nBits, cs)` with `n := nBits.length` variables and
`m := cs.length` clauses (all variable indices `< n`), we construct a `NAE-3-SAT` instance on
`n + 1 + m` variables (`nBits' := nBits ++ [false] ++ cs.map (fun _ => false)`):
* variables `0 .. n - 1` correspond to the original `3-SAT` variables,
* variable `n` is a single global anchor variable `z`,
* variable `n + 1 + j` (`0 ≤ j < m`) is a fresh auxiliary variable `y_j` for the `j`-th clause.

Folding left over `cs` with an incrementing counter starting at `n + 1`, each `3-SAT` clause
`(ℓ₁, ℓ₂, ℓ₃)` is replaced by the two `NAE-3-SAT` clauses
`(ℓ₁, ℓ₂, (true, y_j))` and `((false, y_j), ℓ₃, (true, z))`.

## Proof of `main`

* **`3-SAT → NAE-3-SAT`**: Given a satisfying assignment `w` of length `n`, set `z = false`
  and `y_j = !(b₁ || b₂)` for each clause `j` with literal truth values `(b₁, b₂, b₃)`. For all
  7 satisfying truth triples (`b₁ || b₂ || b₃ = true`), both `(b₁, b₂, !(b₁ || b₂))` and
  `(!(!(b₁ || b₂)), b₃, false)` are not-all-equal.
* **`NAE-3-SAT → 3-SAT`**: Given a `NAE-3-SAT` assignment `w'` of length `n + 1 + m`, let
  `z := w'[n]` and set `w[v] := w'[v] != z` (flipping every variable when `z = true` so the
  anchor becomes `false`). By complement invariance of `NAE`, every clause `(ℓ₁, ℓ₂, ℓ₃)` has
  at least one literal evaluating to `true` under `w`.

## Hypotheses

* **`H1`** (provable TM2 closure): precomposing any polynomial-time decider `D` with Schaefer's
  `3-SAT ≤_p NAE-3-SAT` map `f` yields a polynomial-time decider `fun x => D (f x)`.
* **`H2`** (open core, `3-SAT ∉ P`): no polynomial-time algorithm decides `3-SAT`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- Precomposing any polynomial-time decider with Schaefer's `3-SAT ≤_p NAE-3-SAT` reduction
preserves polynomial-time computability. -/
def H1 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool =>
      D (match undelimit x with
        | none => []
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
          | none => []
          | some cs =>
            let n := nBits.length
            if cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)) then
              let nBits' := nBits ++ (false :: cs.map (fun _ => false))
              let cs' : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
                (cs.foldl
                  (fun (acc : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
                       (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
                    (acc.1 + 1,
                      acc.2 ++ [(c.1, c.2.1, (true, acc.1)), ((false, acc.1), c.2.2, (true, n))]))
                  (n + 1, [])).2
              delimit nBits' ++ bitEncode cs'
            else []))

/-- `3-SAT ∉ P`: no polynomial-time algorithm decides `3-SAT`. -/
def H2 : Prop :=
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
              (b1 || b2 || b3) = true)
          (Classical.propDecidable _))

theorem schaefer_fwd (b1 b2 b3 : Bool) (h : (b1 || b2 || b3) = true) :
    let y := !(b1 || b2)
    (!(b1 == b2 && b2 == y)) = true ∧ (!((!y) == b3 && b3 == false)) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

theorem schaefer_bwd (b1 b2 b3 y z : Bool)
    (h1 : (!(b1 == b2 && b2 == y)) = true)
    (h2 : (!((!y) == b3 && b3 == z)) = true) :
    ((b1 != z) || (b2 != z) || (b3 != z)) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases y <;> cases z <;> simp_all

theorem foldl_split_mem (n : ℕ)
    (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (k : ℕ) (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let res := cs.foldl
      (fun (a : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
           (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
        (a.1 + 1, a.2 ++ [(c.1, c.2.1, (true, a.1)), ((false, a.1), c.2.2, (true, n))]))
      (k, acc)
    res.1 = k + cs.length ∧
    ∀ cl, cl ∈ res.2 ↔
      cl ∈ acc ∨ ∃ (j : ℕ) (hj : j < cs.length),
        cl = (cs[j].1, cs[j].2.1, (true, k + j)) ∨
        cl = ((false, k + j), cs[j].2.2, (true, n)) := by
  induction cs generalizing k acc with
  | nil =>
    simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hih := ih (k + 1) (acc ++ [(c.1, c.2.1, (true, k)), ((false, k), c.2.2, (true, n))])
    constructor
    · have h1 := hih.1; omega
    · intro cl
      rw [hih.2]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((hacc | hleft | hright) | ⟨j, hj, hcl⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨0, Nat.zero_lt_succ _, Or.inl (by simpa using hleft)⟩
        · exact Or.inr ⟨0, Nat.zero_lt_succ _, Or.inr (by simpa using hright)⟩
        · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
          have hk : k + 1 + j = k + (j + 1) := by omega
          simpa [hk] using hcl
      · rintro (hacc | ⟨j, hj, hcl⟩)
        · exact Or.inl (Or.inl hacc)
        · cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero] at hcl
            rcases hcl with hleft | hright
            · exact Or.inl (Or.inr (Or.inl hleft))
            · exact Or.inl (Or.inr (Or.inr hright))
          | succ j =>
            refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
            have hk : k + 1 + j = k + (j + 1) := by omega
            simpa [hk] using hcl

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1.H3 := by
  classical
  intro h1 h2 hNaeP
  unfold H1 at h1
  unfold H2 at h2
  apply h2
  have hComp := h1 _ hNaeP
  convert hComp using 1
  funext x
  cases hu : undelimit x with
  | none =>
    simp [undelimit]
  | some p =>
    rcases p with ⟨nBits, rest⟩
    cases hd : (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
    | none =>
      simp [hd, undelimit]
    | some cs =>
      by_cases hvalid :
          cs.all (fun c => decide (c.1.2 < nBits.length) &&
            decide (c.2.1.2 < nBits.length) && decide (c.2.2.2 < nBits.length)) = true
      · have hbounds : ∀ c ∈ cs, c.1.2 < nBits.length ∧ c.2.1.2 < nBits.length ∧
            c.2.2.2 < nBits.length := by
          intro c hc
          have h := List.all_eq_true.mp hvalid c hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        have hlen' : (nBits ++ (false :: cs.map (fun _ => false))).length =
            nBits.length + 1 + cs.length := by
          simp; omega
        let cs' := (cs.foldl
          (fun (a : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
               (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
            (a.1 + 1, a.2 ++ [(c.1, c.2.1, (true, a.1)), ((false, a.1), c.2.2, (true, nBits.length))]))
          (nBits.length + 1, [])).2
        have hmem := (foldl_split_mem nBits.length cs (nBits.length + 1) []).2
        simp only [List.not_mem_nil, false_or] at hmem
        simp only [hd, hvalid, ↓reduceIte, undelimit_delimit, bitDecode_bitEncode]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨w, hw, hall⟩
          let ys : List Bool := cs.map (fun c =>
            !(((w[c.1.2]?.getD false) == c.1.1) || ((w[c.2.1.2]?.getD false) == c.2.1.1)))
          let w' : List Bool := w ++ (false :: ys)
          have hw' : w'.length = (nBits ++ (false :: cs.map (fun _ => false))).length := by
            simp [w', ys, hw]
          refine ⟨w', hw', fun cl hcl => ?_⟩
          obtain ⟨j, hj, hclEq⟩ := (hmem cl).mp hcl
          have hcjMem : cs[j] ∈ cs := List.getElem_mem hj
          obtain ⟨hb1, hb2, hb3, hsat⟩ := hall cs[j] hcjMem
          have hGetOrig : ∀ v < nBits.length, w'[v]?.getD false = w[v]?.getD false := by
            intro v hv
            have hvw : v < w.length := hw.symm ▸ hv
            rw [show w'[v]? = w[v]? from List.getElem?_append_left hvw]
          have hGetZ : w'[nBits.length]?.getD false = false := by
            have hge : w.length ≤ nBits.length := by omega
            rw [show w'[nBits.length]? = (false :: ys)[nBits.length - w.length]? from
              List.getElem?_append_right hge]
            have hsub : nBits.length - w.length = 0 := by omega
            rw [hsub]
            rfl
          have hGetY : w'[nBits.length + 1 + j]?.getD false =
              !(((w[cs[j].1.2]?.getD false) == cs[j].1.1) ||
                ((w[cs[j].2.1.2]?.getD false) == cs[j].2.1.1)) := by
            have hge : w.length ≤ nBits.length + 1 + j := by omega
            rw [show w'[nBits.length + 1 + j]? = (false :: ys)[nBits.length + 1 + j - w.length]? from
              List.getElem?_append_right hge]
            have hsub : nBits.length + 1 + j - w.length = j + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
            have hjy : j < ys.length := by simpa [ys] using hj
            rw [List.getElem?_eq_getElem hjy, Option.getD_some]
            simp [ys]
          have hsf := schaefer_fwd _ _ _ hsat
          rcases hclEq with rfl | rfl
          · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
            dsimp only
            rw [hGetOrig _ hb1, hGetOrig _ hb2, hGetY]
            simpa only [beq_true] using hsf.1
          · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
            dsimp only
            rw [hGetY, hGetOrig _ hb3, hGetZ]
            simpa only [beq_false, beq_true] using hsf.2
        · rintro ⟨w', hw', hall'⟩
          let z : Bool := w'[nBits.length]?.getD false
          let w : List Bool := (w'.take nBits.length).map (fun b => b != z)
          have hw : w.length = nBits.length := by
            simp only [w, List.length_map, List.length_take, hw', hlen']
            omega
          refine ⟨w, hw, fun c hc => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨hb1, hb2, hb3⟩ := hbounds cs[j] hc
          have hcl1 : (cs[j].1, cs[j].2.1, (true, nBits.length + 1 + j)) ∈ cs' :=
            (hmem _).mpr ⟨j, hj, Or.inl rfl⟩
          have hcl2 : ((false, nBits.length + 1 + j), cs[j].2.2, (true, nBits.length)) ∈ cs' :=
            (hmem _).mpr ⟨j, hj, Or.inr rfl⟩
          have h1 := (hall' _ hcl1).2.2.2
          have h2 := (hall' _ hcl2).2.2.2
          dsimp only at h1 h2
          simp only [beq_true, beq_false] at h1 h2
          have hLitEq : ∀ (v : ℕ) (s : Bool), v < nBits.length →
              ((w[v]?.getD false) == s) = (((w'[v]?.getD false) == s) != z) := by
            intro v s hv
            have hvw : v < w.length := hw.symm ▸ hv
            have hvw' : v < w'.length := by omega
            rw [List.getElem?_eq_getElem hvw, List.getElem?_eq_getElem hvw']
            simp only [Option.getD_some, w, List.getElem_map, List.getElem_take]
            cases w'[v] <;> cases s <;> cases z <;> rfl
          refine ⟨hb1, hb2, hb3, ?_⟩
          rw [hLitEq _ _ hb1, hLitEq _ _ hb2, hLitEq _ _ hb3]
          exact schaefer_bwd _ _ _ (w'[nBits.length + 1 + j]?.getD false) z h1 h2
      · have hfalse : cs.all (fun c => decide (c.1.2 < nBits.length) &&
            decide (c.2.1.2 < nBits.length) && decide (c.2.2.2 < nBits.length)) = false :=
          Bool.eq_false_iff.mpr hvalid
        simp only [hd, hfalse, Bool.false_eq_true, ↓reduceIte, undelimit]
        rw [decide_eq_false_iff_not]
        rintro ⟨w, _, hall⟩
        apply hvalid
        rw [List.all_eq_true]
        intro c hc
        obtain ⟨hb1, hb2, hb3, _⟩ := hall c hc
        simp [hb1, hb2, hb3]

end OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1
