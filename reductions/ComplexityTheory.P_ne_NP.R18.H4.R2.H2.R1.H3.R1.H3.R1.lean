import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1

/-!
# Karp's Reduction (1972): `3-Coloring ≤_p 3-SAT` (`R18.H4.R2.H2.R1.H3.R1.H3`)

This reduction formalizes the classical Karp polynomial-time many-one reduction from Graph
`3-Coloring` to unary-encoded `3-SAT` (`OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1.H3`).

## Construction

A `3-Coloring` instance `x : List Bool` encodes `(nBits, rest)` via `undelimit x`, where
`n := nBits.length ≥ 1` is the vertex count in unary and `bitDecode rest : Option (List (ℕ × ℕ))`
is the edge list `es` (all endpoints `< n`).

Given a valid instance `(n, es)`, we emit a unary-encoded `3-SAT` formula on `3 * n` Boolean
variables (variable `3 * v + c` representing "vertex `v` receives color `c ∈ {0, 1, 2}`") with
`n + 3 * es.length` clauses:
* **Vertex clauses** (`n` clauses): for each `v < n`,
  `((true, 3 * v), (true, 3 * v + 1), (true, 3 * v + 2))`, ensuring vertex `v` gets at least one
  color.
* **Edge clauses** (`3 * es.length` clauses): for each edge `(u, v) ∈ es` and each color
  `c ∈ {0, 1, 2}`, `((false, 3 * u + c), (false, 3 * v + c), (false, 3 * v + c))`, forbidding
  `u` and `v` from sharing color `c`.

## Proof of `main`

* **`3-Coloring → 3-SAT`**: Given a proper 3-coloring `col : Fin n → Fin 3`, set
  `y[3 * v + c] := decide ((col v).val = c)`. Every vertex clause is satisfied by `col v`, and
  every edge clause `(u, v)` for color `c` is satisfied because `col u ≠ col v`.
* **`3-SAT → 3-Coloring`**: Given a satisfying assignment `y` of length `3 * n`, assign each
  vertex `v < n` its first true color `c ∈ {0, 1, 2}` (guaranteed to exist by the vertex clause
  for `v`). Any edge `(u, v)` with `col u = col v = c` would have both `y[3 * u + c] = true` and
  `y[3 * v + c] = true`, falsifying the edge clause for `((u, v), c)`.

## Hypotheses

* **`H1`** (provable TM2 closure): precomposing any polynomial-time decider `D` with the
  `3-Coloring ≤_p 3-SAT` compiler yields a polynomial-time decider.
* **`H2`** (open core, `3-Coloring ∉ P`): no polynomial-time algorithm decides Graph `3-Coloring`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- Precomposing any polynomial-time decider with the `3-Coloring ≤_p 3-SAT` compiler preserves
polynomial-time computability. -/
def H1 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool =>
      D (match undelimit x with
        | none => []
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (ℕ × ℕ))) with
          | none => []
          | some es =>
            let n := nBits.length
            if decide (0 < n) && es.all (fun e => decide (e.1 < n) && decide (e.2 < n)) then
              let encU : ℕ → List Bool := fun k => List.replicate k true ++ [false]
              let encC : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) → List Bool := fun c =>
                (c.1.1 :: encU c.1.2) ++ (c.2.1.1 :: encU c.2.1.2) ++ (c.2.2.1 :: encU c.2.2.2)
              let vCs := (List.range n).map (fun v =>
                ((true, 3 * v), (true, 3 * v + 1), (true, 3 * v + 2)))
              let eCs := es.flatMap (fun e =>
                [((false, 3 * e.1), (false, 3 * e.2), (false, 3 * e.2)),
                 ((false, 3 * e.1 + 1), (false, 3 * e.2 + 1), (false, 3 * e.2 + 1)),
                 ((false, 3 * e.1 + 2), (false, 3 * e.2 + 2), (false, 3 * e.2 + 2))])
              encU (3 * n) ++ encU (n + 3 * es.length) ++ (vCs ++ eCs).flatMap encC
            else []))

/-- `3-Coloring ∉ P`: no polynomial-time algorithm decides whether a graph with `n ≥ 1` vertices
admits a proper 3-coloring. -/
def H2 : Prop :=
  ¬ IsPolyTime (fun x : List Bool =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => false
      | some es =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
          ∃ col : Fin n → Fin 3, ∀ e ∈ es,
            ∀ (h1 : e.1 < n) (h2 : e.2 < n), col ⟨e.1, h1⟩ ≠ col ⟨e.2, h2⟩)
          (Classical.propDecidable _))

theorem unary_cons_encU (k : ℕ) (tail : List Bool) :
    (List.rec (motive := fun _ => Option (ℕ × List Bool)) none
      (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
      (List.replicate k true ++ false :: tail)) =
    some (k, tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, cond_true, Option.map_eq_some_iff]
    exact ⟨(k, tail), ih, rfl⟩

theorem clauses_encC_append
    (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (tail : List Bool) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
      match bs with
      | [] => none
      | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
    let clauses : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
      Nat.rec (fun bs => some ([], bs))
        (fun _ prev bs => do
          let (l1, bs) ← lit bs; let (l2, bs) ← lit bs; let (l3, bs) ← lit bs
          let (cs, bs) ← prev bs; some ((l1, l2, l3) :: cs, bs))
    let encU : ℕ → List Bool := fun k => List.replicate k true ++ [false]
    let encC : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) → List Bool := fun c =>
      (c.1.1 :: encU c.1.2) ++ (c.2.1.1 :: encU c.2.1.2) ++ (c.2.2.1 :: encU c.2.2.2)
    clauses cs.length (cs.flatMap encC ++ tail) = some (cs, tail) := by
  induction cs generalizing tail with
  | nil => rfl
  | cons c rest ih =>
    dsimp only
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [unary_cons_encU c.1.2]
    dsimp only [Option.map_some, Bind.bind, Option.bind]
    rw [unary_cons_encU c.2.1.2]
    dsimp only [Option.map_some, Bind.bind, Option.bind]
    rw [unary_cons_encU c.2.2.2]
    dsimp only [Option.map_some, Bind.bind, Option.bind]
    have hih := ih tail
    dsimp only at hih
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hih
    exact congrArg (fun o => o.bind fun p => some (c :: p.1, p.2)) hih

theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 L hL hLP
  unfold H1 at h1
  unfold H2 at h2
  apply h2
  have hEmpty : L [] = false :=
    Bool.eq_false_iff.mpr fun h => (hL []).mp h
  have hComp := h1 L hLP
  convert hComp using 1
  funext x
  cases hu : undelimit x with
  | none =>
    simp [hEmpty]
  | some p =>
    rcases p with ⟨nBits, rest⟩
    cases hd : (bitDecode rest : Option (List (ℕ × ℕ))) with
    | none =>
      simp [hd, hEmpty]
    | some es =>
      by_cases hvalid :
          (decide (0 < nBits.length) &&
            es.all (fun e => decide (e.1 < nBits.length) && decide (e.2 < nBits.length))) = true
      · have hval' := hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
        rcases hval' with ⟨hnPos, hbounds'⟩
        simp only [hd, hvalid, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        let encU : ℕ → List Bool := fun k => List.replicate k true ++ [false]
        let encC : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) → List Bool := fun c =>
          (c.1.1 :: encU c.1.2) ++ (c.2.1.1 :: encU c.2.1.2) ++ (c.2.2.1 :: encU c.2.2.2)
        let vCs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
          (List.range nBits.length).map (fun v =>
            ((true, 3 * v), (true, 3 * v + 1), (true, 3 * v + 2)))
        let eCs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
          es.flatMap (fun e =>
            [((false, 3 * e.1), (false, 3 * e.2), (false, 3 * e.2)),
             ((false, 3 * e.1 + 1), (false, 3 * e.2 + 1), (false, 3 * e.2 + 1)),
             ((false, 3 * e.1 + 2), (false, 3 * e.2 + 2), (false, 3 * e.2 + 2))])
        have hlenCs : (vCs ++ eCs).length = nBits.length + 3 * es.length := by
          have heLen : ∀ l : List (ℕ × ℕ),
              (l.flatMap (fun e =>
                [((false, 3 * e.1), (false, 3 * e.2), (false, 3 * e.2)),
                 ((false, 3 * e.1 + 1), (false, 3 * e.2 + 1), (false, 3 * e.2 + 1)),
                 ((false, 3 * e.1 + 2), (false, 3 * e.2 + 2), (false, 3 * e.2 + 2))])).length =
              3 * l.length := by
            intro l
            induction l with
            | nil => simp
            | cons e r ih =>
              rw [List.flatMap_cons, List.length_append, ih]
              simp
              omega
          simp [vCs, eCs, heLen es]
        have hparse :
            (let unary : List Bool → Option (ℕ × List Bool) :=
              List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
            let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
              match bs with | [] => none | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
            let clauses : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
              Nat.rec (fun bs => some ([], bs))
                (fun _ prev bs => do
                  let (l1, bs) ← lit bs; let (l2, bs) ← lit bs; let (l3, bs) ← lit bs
                  let (cs, bs) ← prev bs; some ((l1, l2, l3) :: cs, bs))
            do let (n, bs) ← unary (encU (3 * nBits.length) ++ encU (nBits.length + 3 * es.length) ++ (vCs ++ eCs).flatMap encC)
               let (m, bs) ← unary bs
               let (cs, _) ← clauses m bs
               some (n, cs)) = some (3 * nBits.length, vCs ++ eCs) := by
          dsimp only [encU]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [unary_cons_encU (3 * nBits.length)]
          dsimp only [Bind.bind, Option.bind]
          rw [unary_cons_encU (nBits.length + 3 * es.length)]
          dsimp only [Bind.bind, Option.bind]
          rw [← hlenCs]
          have hcl := clauses_encC_append (vCs ++ eCs) []
          dsimp only at hcl
          rw [List.append_nil] at hcl
          exact congrArg (fun o => o.bind fun p => some (3 * nBits.length, p.1)) hcl
        have hL' : L (encU (3 * nBits.length) ++ encU (nBits.length + 3 * es.length) ++ (vCs ++ eCs).flatMap encC) = true ↔
            (3 * nBits.length ≠ 0 ∧
              (∀ c ∈ vCs ++ eCs, c.1.2 < 3 * nBits.length ∧ c.2.1.2 < 3 * nBits.length ∧ c.2.2.2 < 3 * nBits.length) ∧
              ∃ y : List Bool, y.length = 3 * nBits.length ∧
                ∀ c ∈ vCs ++ eCs,
                  ((y[c.1.2]?.getD false == c.1.1) ||
                   (y[c.2.1.2]?.getD false == c.2.1.1) ||
                   (y[c.2.2.2]?.getD false == c.2.2.1)) = true) := by
          rw [hL]
          exact iff_of_eq (congrArg (fun o => match o with
            | none => False
            | some (n, cs) =>
              n ≠ 0 ∧
              (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
              ∃ y : List Bool, y.length = n ∧
                ∀ c ∈ cs,
                  ((y[c.1.2]?.getD false == c.1.1) ||
                   (y[c.2.1.2]?.getD false == c.2.1.1) ||
                   (y[c.2.2.2]?.getD false == c.2.2.1)) = true) hparse)
        rw [hL']
        have hInBounds : ∀ c ∈ vCs ++ eCs,
            c.1.2 < 3 * nBits.length ∧ c.2.1.2 < 3 * nBits.length ∧ c.2.2.2 < 3 * nBits.length := by
          intro c hc
          rw [List.mem_append] at hc
          rcases hc with hv | he
          · simp only [vCs, List.mem_map, List.mem_range] at hv
            rcases hv with ⟨v, hv, rfl⟩
            dsimp only; omega
          · simp only [eCs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with ⟨e, he, rfl | rfl | rfl⟩
            all_goals
              have hb := hbounds' e he
              dsimp only; omega
        constructor
        · rintro ⟨_, _, col, hcol⟩
          refine ⟨by omega, hInBounds, ?_⟩
          let y : List Bool := (List.range (3 * nBits.length)).map (fun i =>
            if hi : i / 3 < nBits.length then decide ((col ⟨i / 3, hi⟩).val = i % 3) else false)
          have hyLen : y.length = 3 * nBits.length := by simp [y]
          have hyGet : ∀ (v : ℕ) (hv : v < nBits.length) (k : ℕ), k < 3 →
              y[3 * v + k]?.getD false = decide ((col ⟨v, hv⟩).val = k) := by
            intro v hv k hk
            have hidx : 3 * v + k < y.length := by omega
            rw [List.getElem?_eq_getElem hidx, Option.getD_some]
            simp only [y, List.getElem_map, List.getElem_range]
            have hdiv : (3 * v + k) / 3 = v := by omega
            have hmod : (3 * v + k) % 3 = k := by omega
            simp [hdiv, hmod, hv]
          refine ⟨y, hyLen, fun c hc => ?_⟩
          rw [List.mem_append] at hc
          rcases hc with hv | he
          · simp only [vCs, List.mem_map, List.mem_range] at hv
            rcases hv with ⟨v, hv, rfl⟩
            dsimp only
            have h0 := hyGet v hv 0 (by omega)
            have h1 := hyGet v hv 1 (by omega)
            have h2 := hyGet v hv 2 (by omega)
            have hlt : (col ⟨v, hv⟩).val < 3 := (col ⟨v, hv⟩).isLt
            simp only [Nat.add_zero] at h0
            rw [h0, h1, h2]
            have hcase : (col ⟨v, hv⟩).val = 0 ∨ (col ⟨v, hv⟩).val = 1 ∨ (col ⟨v, hv⟩).val = 2 := by omega
            rcases hcase with h | h | h <;> simp [h]
          · simp only [eCs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with ⟨e, he, rfl | rfl | rfl⟩
            · obtain ⟨he1, he2⟩ := hbounds' e he
              have hne : (col ⟨e.1, he1⟩).val ≠ (col ⟨e.2, he2⟩).val :=
                fun h => hcol e he he1 he2 (Fin.ext h)
              have hu0 := hyGet e.1 he1 0 (by omega)
              have hv0 := hyGet e.2 he2 0 (by omega)
              simp only [Nat.add_zero] at hu0 hv0
              dsimp only
              rw [hu0, hv0]
              by_cases h0 : (col ⟨e.1, he1⟩).val = 0
              · have h0' : (col ⟨e.2, he2⟩).val ≠ 0 := by omega
                simp [h0, h0']
              · simp [h0]
            · obtain ⟨he1, he2⟩ := hbounds' e he
              have hne : (col ⟨e.1, he1⟩).val ≠ (col ⟨e.2, he2⟩).val :=
                fun h => hcol e he he1 he2 (Fin.ext h)
              dsimp only
              rw [hyGet e.1 he1 1 (by omega), hyGet e.2 he2 1 (by omega)]
              by_cases h1 : (col ⟨e.1, he1⟩).val = 1
              · have h1' : (col ⟨e.2, he2⟩).val ≠ 1 := by omega
                simp [h1, h1']
              · simp [h1]
            · obtain ⟨he1, he2⟩ := hbounds' e he
              have hne : (col ⟨e.1, he1⟩).val ≠ (col ⟨e.2, he2⟩).val :=
                fun h => hcol e he he1 he2 (Fin.ext h)
              dsimp only
              rw [hyGet e.1 he1 2 (by omega), hyGet e.2 he2 2 (by omega)]
              by_cases h2 : (col ⟨e.1, he1⟩).val = 2
              · have h2' : (col ⟨e.2, he2⟩).val ≠ 2 := by omega
                simp [h2, h2']
              · simp [h2]
        · rintro ⟨_, _, y, _, hsat⟩
          refine ⟨hnPos, hbounds', ?_⟩
          let col : Fin nBits.length → Fin 3 := fun v =>
            if y[3 * v.val]?.getD false then ⟨0, by omega⟩
            else if y[3 * v.val + 1]?.getD false then ⟨1, by omega⟩
            else ⟨2, by omega⟩
          have hTrue : ∀ v : Fin nBits.length, y[3 * v.val + (col v).val]?.getD false = true := by
            intro v
            have hvc : ((true, 3 * v.val), (true, 3 * v.val + 1), (true, 3 * v.val + 2)) ∈ vCs ++ eCs :=
              List.mem_append_left _ (List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, rfl⟩)
            have hs := hsat _ hvc
            dsimp only at hs
            simp only [beq_true, Bool.or_eq_true] at hs
            dsimp only [col]
            by_cases h0 : y[3 * v.val]?.getD false = true
            · simp [h0]
            · by_cases h1 : y[3 * v.val + 1]?.getD false = true
              · simp [h0, h1]
              · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
                rcases hs with (h0' | h1') | h2'
                · exact absurd h0' h0
                · exact absurd h1' h1
                · exact h2'
          refine ⟨col, fun e he he1 he2 heq => ?_⟩
          have ht1 := hTrue ⟨e.1, he1⟩
          have ht2 := hTrue ⟨e.2, he2⟩
          rw [heq] at ht1
          have hlt : (col ⟨e.2, he2⟩).val < 3 := (col ⟨e.2, he2⟩).isLt
          have hcase : (col ⟨e.2, he2⟩).val = 0 ∨ (col ⟨e.2, he2⟩).val = 1 ∨ (col ⟨e.2, he2⟩).val = 2 := by omega
          rcases hcase with hc0 | hc1 | hc2
          · rw [hc0, Nat.add_zero] at ht1 ht2
            have hec : ((false, 3 * e.1), (false, 3 * e.2), (false, 3 * e.2)) ∈ vCs ++ eCs :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
            have hs := hsat _ hec
            dsimp only at hs
            rw [ht1, ht2] at hs
            simp at hs
          · rw [hc1] at ht1 ht2
            have hec : ((false, 3 * e.1 + 1), (false, 3 * e.2 + 1), (false, 3 * e.2 + 1)) ∈ vCs ++ eCs :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
            have hs := hsat _ hec
            dsimp only at hs
            rw [ht1, ht2] at hs
            simp at hs
          · rw [hc2] at ht1 ht2
            have hec : ((false, 3 * e.1 + 2), (false, 3 * e.2 + 2), (false, 3 * e.2 + 2)) ∈ vCs ++ eCs :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
            have hs := hsat _ hec
            dsimp only at hs
            rw [ht1, ht2] at hs
            simp at hs
      · have hfalse : (decide (0 < nBits.length) &&
            es.all (fun e => decide (e.1 < nBits.length) && decide (e.2 < nBits.length))) = false :=
          Bool.eq_false_iff.mpr hvalid
        simp only [hd, hfalse, Bool.false_eq_true, ↓reduceIte, hEmpty]
        rw [decide_eq_false_iff_not]
        rintro ⟨hnPos, hbounds, _⟩
        apply hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hnPos, fun e he => ?_⟩
        obtain ⟨h1, h2⟩ := hbounds e he
        simp [h1, h2]

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1
