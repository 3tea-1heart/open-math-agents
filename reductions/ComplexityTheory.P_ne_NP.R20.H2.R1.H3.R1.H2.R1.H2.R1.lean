import OMAReductions.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1

-- Credit: @Zauberio

/-!
# Lovász–Garey–Johnson Reduction (1973/1979): `Hypergraph 2-Coloring ≤_p CNF-SAT` (`R20.H2.R1.H3.R1.H2.R1.H2`)

This reduction formalizes the classical polynomial-time many-one reduction from **Hypergraph
2-Colorability** (Erdős's Property B / **Set Splitting**, `[SP4]` in Garey–Johnson 1979; Lovász
1973) to general arbitrary-width `CNF-SAT`
(`OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1.H2`).

## Construction

An instance `x : List Bool` encodes `(nBits, rest)` via `undelimit x`, where `n := nBits.length ≥ 1`
is the vertex count in unary and `bitDecode rest : Option (List (List ℕ))` is the hyperedge list
`es` (all vertices `< n`).

For each hyperedge `e ∈ es`, we emit two arbitrary-width CNF clauses on the same `n` variables:
* `e.map (fun v => (true, v))`: at least one vertex in `e` receives color `true`;
* `e.map (fun v => (false, v))`: at least one vertex in `e` receives color `false`.

A truth assignment `w : List Bool` of length `n` satisfies both clauses for every `e ∈ es` if and
only if `col v := w[v.val]?.getD false` is a proper 2-coloring of the hypergraph (no hyperedge is
monochromatic).

## Hypotheses

* **`H1`** (provable TM2 closure): precomposing any polynomial-time decider `D` with the
  `Hypergraph 2-Coloring ≤_p CNF-SAT` compiler preserves `IsPolyTime`.
* **`H2`** (open core, `Hypergraph 2-Coloring ∉ P`): no polynomial-time algorithm decides whether a
  hypergraph admits a proper 2-coloring (Property B / Set Splitting).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding

/-- Precomposing any polynomial-time decider with the `Hypergraph 2-Coloring ≤_p CNF-SAT` compiler
preserves polynomial-time computability. -/
def H1 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool =>
      D (match undelimit x with
        | none => []
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (List ℕ))) with
          | none => []
          | some es =>
            let n := nBits.length
            if decide (0 < n) && es.all (fun e => e.all (fun v => decide (v < n))) then
              let cs : List (List (Bool × ℕ)) :=
                es.flatMap (fun e => [e.map (fun v => (true, v)), e.map (fun v => (false, v))])
              delimit nBits ++ bitEncode cs
            else []))

/-- `Hypergraph 2-Coloring ∉ P` (Property B / Set Splitting): no polynomial-time algorithm decides
whether a hypergraph with `n ≥ 1` vertices admits a 2-coloring with no monochromatic hyperedge. -/
def H2 : Prop :=
  ¬ IsPolyTime (fun x : List Bool =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (List ℕ))) with
      | none => false
      | some es =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ e ∈ es, ∀ v ∈ e, v < n) ∧
          ∃ col : Fin n → Bool, ∀ e ∈ es,
            (∃ v ∈ e, ∃ hv : v < n, col ⟨v, hv⟩ = true) ∧
            (∃ v ∈ e, ∃ hv : v < n, col ⟨v, hv⟩ = false))
          (Classical.propDecidable _))

theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1.H2 := by
  intro hComp hH2C hCNF
  unfold H1 at hComp
  unfold H2 at hH2C
  apply hH2C
  have hRun := hComp _ hCNF
  convert hRun using 1
  funext x
  cases hu : undelimit x with
  | none =>
    simp [undelimit]
  | some p =>
    rcases p with ⟨nBits, rest⟩
    dsimp only
    cases hd : (bitDecode rest : Option (List (List ℕ))) with
    | none =>
      simp [undelimit]
    | some es =>
      dsimp only
      by_cases hvalid :
          (decide (0 < nBits.length) && es.all (fun e => e.all (fun v => decide (v < nBits.length)))) = true
      · have hval' := hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
        rcases hval' with ⟨hnPos, hbounds⟩
        simp only [hvalid, ↓reduceIte]
        rw [undelimit_delimit]
        dsimp only
        rw [bitDecode_bitEncode]
        dsimp only
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨_, _, col, hcol⟩
          let w : List Bool := List.ofFn col
          have hwLen : w.length = nBits.length := by simp [w]
          have hwGet : ∀ (v : ℕ) (hv : v < nBits.length), w[v]?.getD false = col ⟨v, hv⟩ := by
            intro v hv
            have hidx : v < w.length := by omega
            rw [List.getElem?_eq_getElem hidx, Option.getD_some]
            simp [w]
          refine ⟨w, hwLen, fun cl hcl => ?_⟩
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with ⟨e, he, rfl | rfl⟩
          · refine ⟨fun l hl => ?_, ?_⟩
            · simp only [List.mem_map] at hl
              rcases hl with ⟨v, hv, rfl⟩
              exact hbounds e he v hv
            · obtain ⟨⟨v, hv, hvLt, hvTrue⟩, _⟩ := hcol e he
              refine ⟨(true, v), List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
              dsimp only
              rw [hwGet v hvLt, hvTrue]
              rfl
          · refine ⟨fun l hl => ?_, ?_⟩
            · simp only [List.mem_map] at hl
              rcases hl with ⟨v, hv, rfl⟩
              exact hbounds e he v hv
            · obtain ⟨_, ⟨v, hv, hvLt, hvFalse⟩⟩ := hcol e he
              refine ⟨(false, v), List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
              dsimp only
              rw [hwGet v hvLt, hvFalse]
              rfl
        · rintro ⟨w, _, hsat⟩
          refine ⟨hnPos, hbounds, ?_⟩
          let col : Fin nBits.length → Bool := fun v => w[v.val]?.getD false
          refine ⟨col, fun e he => ⟨?_, ?_⟩⟩
          · have hm : e.map (fun v => (true, v)) ∈
                es.flatMap (fun e => [e.map (fun v => (true, v)), e.map (fun v => (false, v))]) :=
              List.mem_flatMap.mpr ⟨e, he, by simp⟩
            obtain ⟨_, ⟨l, hl, hlSat⟩⟩ := hsat _ hm
            simp only [List.mem_map] at hl
            rcases hl with ⟨v, hv, rfl⟩
            exact ⟨v, hv, hbounds e he v hv, by simpa [col] using hlSat⟩
          · have hm : e.map (fun v => (false, v)) ∈
                es.flatMap (fun e => [e.map (fun v => (true, v)), e.map (fun v => (false, v))]) :=
              List.mem_flatMap.mpr ⟨e, he, by simp⟩
            obtain ⟨_, ⟨l, hl, hlSat⟩⟩ := hsat _ hm
            simp only [List.mem_map] at hl
            rcases hl with ⟨v, hv, rfl⟩
            exact ⟨v, hv, hbounds e he v hv, by simpa [col] using hlSat⟩
      · have hfalse :
            (decide (0 < nBits.length) && es.all (fun e => e.all (fun v => decide (v < nBits.length)))) = false :=
          Bool.eq_false_iff.mpr hvalid
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, undelimit]
        rw [decide_eq_false_iff_not]
        rintro ⟨hnPos, hbounds, _⟩
        apply hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨hnPos, hbounds⟩

end OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1
