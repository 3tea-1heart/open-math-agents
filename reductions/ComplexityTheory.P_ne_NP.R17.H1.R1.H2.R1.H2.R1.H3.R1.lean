import OMAReductions.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1

-- Credit: @Zauberio

/-!
# Downward Closure of Optimal Proof Systems (`OPT`): `NAE-3-UNSAT ≤_p 3-NonColorability` (`R17...H2.R1.H3`)

By Köbler–Messner–Torán (2003, Prop. 2.2, *Optimal proof systems imply complete sets for promise
classes*), the existence of an optimal propositional proof system (`OPT`) is closed downward under
polynomial-time many-one reductions (`≤_p`): if `L₁ ≤_p L₂` via a polynomial-time computable
function `f : List Bool → List Bool` and `L₁` is nonempty (witnessed by `x₀ ∈ L₁`), then any
optimal proof system `Q₂` for `L₂` induces an optimal proof system `Q₁` for `L₁`.

We instantiate this principle with Stockmeyer's (1973) / Lovász's (1973) reduction from
`NAE-3-UNSAT` (the coNP-complete language of 3-CNF formulas admitting no Not-All-Equal truth
assignment) to Graph `3-NonColorability` (`OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1.H3`),
witnessed by the non-NAE-satisfiable 1-variable formula `x₀ = (1, [((true, 0), (true, 0), (true, 0))])`:

* **`Q₁` for `nae3Unsat`**: on delimited input `delimit x ++ π`, output `x` if `Q₂ π = f x`, else
  output `x₀`.
* **Simulation**: given any proof system `Q₁'` for `nae3Unsat`, form the hybrid proof system `Q₂'`
  for `non3Col` sending `[] ↦ f x₀`, `false :: π ↦ f (Q₁' π)`, and `true :: π ↦ Q₂ π`. Optimality
  of `Q₂` simulates `Q₂'` with polynomial overhead `p`, and polynomial length-boundedness `q` of
  `Q₁'` yields proofs `delimit (Q₁' π) ++ π₂` for `Q₁` of length at most
  `2 * q(|π|) + 1 + p(|π| + 1)`.

## Hypotheses

* **`H1`** (provable): Stockmeyer's `NAE-3-SAT ≤_p 3-Coloring` compiler `f` is polynomial-time
  computable (`IsPolyTime f`).
* **`H2`** (provable): polynomial-time closure of the Köbler–Messner–Torán constructions `Q₁` and
  `Q₂'` plus polynomial output-length bound for any `IsPolyTime Q₁'`.
* **`H3`** (open core, `OPT` for `NAE-3-UNSAT`): the coNP-complete language `NAE-3-UNSAT` has no
  optimal propositional proof system.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- Stockmeyer's `NAE-3-SAT ≤_p 3-Coloring` compiler is computable in polynomial time. -/
def H1 : Prop :=
  IsPolyTime (fun x : List Bool =>
    match undelimit x with
    | none => []
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => []
      | some cs =>
        let n := nBits.length
        if decide (0 < n) && cs.all (fun c =>
            decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)) then
          let csF := cs.map (fun _ => false)
          let vBits := false :: (nBits ++ nBits) ++ ((csF ++ csF) ++ csF)
          let vEdges := (List.range n).foldl (fun (acc : List (ℕ × ℕ)) i =>
            acc ++ [(0, 2 * i + 1), (0, 2 * i + 2), (2 * i + 1, 2 * i + 2)]) []
          let litV : Bool × ℕ → ℕ := fun l => if l.1 then 2 * l.2 + 1 else 2 * l.2 + 2
          let cEdges := (cs.foldl (fun (st : ℕ × List (ℕ × ℕ)) (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
            (st.1 + 3, st.2 ++ [(st.1, st.1 + 1), (st.1 + 1, st.1 + 2), (st.1, st.1 + 2),
              (st.1, litV c.1), (st.1 + 1, litV c.2.1), (st.1 + 2, litV c.2.2)]))
            (2 * n + 1, [])).2
          delimit vBits ++ bitEncode (vEdges ++ cEdges)
        else [])

/-- Polynomial-time closure and output-length bound for the Köbler–Messner–Torán downward closure
of optimal proof systems under polynomial-time many-one reductions. -/
def H2 : Prop :=
  ∀ (f Q₂ Q₁' : List Bool → List Bool) (x₀ : List Bool),
    IsPolyTime f → IsPolyTime Q₂ → IsPolyTime Q₁' →
    IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => x₀
      | some (x, π) => if decide (Q₂ π = f x) then x else x₀) ∧
    IsPolyTime (fun u : List Bool =>
      match u with
      | [] => f x₀
      | false :: π => f (Q₁' π)
      | true :: π => Q₂ π) ∧
    ∃ q : Polynomial ℕ, ∀ π : List Bool, (Q₁' π).length ≤ q.eval π.length

/-- Krajíček–Pudlák `OPT` for `NAE-3-UNSAT`: the coNP-complete language of 3-CNF formulas admitting
no Not-All-Equal truth assignment has no optimal propositional proof system. -/
def H3 : Prop :=
  let nae3Unsat : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
          ¬ ∃ a : Fin n → Bool, ∀ c ∈ cs,
            ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
              let b1 := a ⟨c.1.2, h1⟩ == c.1.1
              let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
              let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
              ¬(b1 = b2 ∧ b2 = b3))
          (Classical.propDecidable _)
  let sys := fun Q : List Bool → List Bool =>
    IsPolyTime Q ∧ ∀ y, nae3Unsat y = true ↔ ∃ π, Q π = y
  ¬ ∃ Q, sys Q ∧ ∀ Q', sys Q' →
    ∃ p : Polynomial ℕ, ∀ π : List Bool, ∃ π' : List Bool, π'.length ≤ p.eval π.length ∧ Q π' = Q' π

theorem vFold_mem (xs : List ℕ) (acc : List (ℕ × ℕ)) :
    let r := xs.foldl (fun (a : List (ℕ × ℕ)) i =>
      a ++ [(0, 2 * i + 1), (0, 2 * i + 2), (2 * i + 1, 2 * i + 2)]) acc
    ∀ e, e ∈ r ↔ e ∈ acc ∨ ∃ i ∈ xs,
      e = (0, 2 * i + 1) ∨ e = (0, 2 * i + 2) ∨ e = (2 * i + 1, 2 * i + 2) := by
  induction xs generalizing acc with
  | nil => dsimp only; intro e; simp
  | cons i rest ih =>
    dsimp only
    intro e
    rw [List.foldl_cons]
    have hih := ih (acc ++ [(0, 2 * i + 1), (0, 2 * i + 2), (2 * i + 1, 2 * i + 2)]) e
    rw [hih]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((ha | hcur) | ⟨k, hk, hke⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨i, Or.inl rfl, hcur⟩
      · exact Or.inr ⟨k, Or.inr hk, hke⟩
    · rintro (ha | ⟨k, rfl | hk, hke⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hke)
      · exact Or.inr ⟨k, hk, hke⟩

theorem cFold_mem (litV : Bool × ℕ → ℕ)
    (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (base : ℕ) (acc : List (ℕ × ℕ)) :
    let r := (cs.foldl (fun (st : ℕ × List (ℕ × ℕ)) c =>
      (st.1 + 3, st.2 ++ [(st.1, st.1 + 1), (st.1 + 1, st.1 + 2), (st.1, st.1 + 2),
        (st.1, litV c.1), (st.1 + 1, litV c.2.1), (st.1 + 2, litV c.2.2)]))
      (base, acc)).2
    ∀ e, e ∈ r ↔ e ∈ acc ∨ ∃ (j : ℕ) (hj : j < cs.length),
      let b := base + 3 * j
      let c := cs[j]
      e = (b, b + 1) ∨ e = (b + 1, b + 2) ∨ e = (b, b + 2) ∨
      e = (b, litV c.1) ∨ e = (b + 1, litV c.2.1) ∨ e = (b + 2, litV c.2.2) := by
  induction cs generalizing base acc with
  | nil => dsimp only; intro e; simp
  | cons c rest ih =>
    dsimp only
    intro e
    rw [List.foldl_cons]
    have hih := ih (base + 3) (acc ++ [(base, base + 1), (base + 1, base + 2), (base, base + 2),
      (base, litV c.1), (base + 1, litV c.2.1), (base + 2, litV c.2.2)]) e
    dsimp only at hih
    rw [hih]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((ha | hcur) | ⟨k, hk, hke⟩)
      · exact Or.inl ha
      · refine Or.inr ⟨0, by simp, ?_⟩
        simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using hcur
      · refine Or.inr ⟨k + 1, by simp [hk], ?_⟩
        have hb : base + 3 * (k + 1) = base + 3 + 3 * k := by omega
        simpa only [hb, List.getElem_cons_succ] using hke
    · rintro (ha | ⟨j, hj, hje⟩)
      · exact Or.inl (Or.inl ha)
      · cases j with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hje
          exact Or.inl (Or.inr hje)
        | succ k =>
          have hk : k < rest.length := by simpa using hj
          have hb : base + 3 * (k + 1) = base + 3 + 3 * k := by omega
          simp only [hb, List.getElem_cons_succ] at hje
          exact Or.inr ⟨k, hk, hje⟩

theorem main : H1 → H2 → H3 →
    OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 hOpt1 hOpt2
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at hOpt1
  let non3Col : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => false
      | some es =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
          ¬ ∃ col : Fin n → Fin 3, ∀ e ∈ es,
            ∀ (h1 : e.1 < n) (h2 : e.2 < n), col ⟨e.1, h1⟩ ≠ col ⟨e.2, h2⟩)
          (Classical.propDecidable _)
  let nae3Unsat : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
          ¬ ∃ a : Fin n → Bool, ∀ c ∈ cs,
            ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
              let b1 := a ⟨c.1.2, h1⟩ == c.1.1
              let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
              let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
              ¬(b1 = b2 ∧ b2 = b3))
          (Classical.propDecidable _)
  let f : List Bool → List Bool := fun x =>
    match undelimit x with
    | none => []
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => []
      | some cs =>
        let n := nBits.length
        if decide (0 < n) && cs.all (fun c =>
            decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)) then
          let csF := cs.map (fun _ => false)
          let vBits := false :: (nBits ++ nBits) ++ ((csF ++ csF) ++ csF)
          let vEdges := (List.range n).foldl (fun (acc : List (ℕ × ℕ)) i =>
            acc ++ [(0, 2 * i + 1), (0, 2 * i + 2), (2 * i + 1, 2 * i + 2)]) []
          let litV : Bool × ℕ → ℕ := fun l => if l.1 then 2 * l.2 + 1 else 2 * l.2 + 2
          let cEdges := (cs.foldl (fun (st : ℕ × List (ℕ × ℕ)) (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
            (st.1 + 3, st.2 ++ [(st.1, st.1 + 1), (st.1 + 1, st.1 + 2), (st.1, st.1 + 2),
              (st.1, litV c.1), (st.1 + 1, litV c.2.1), (st.1 + 2, litV c.2.2)]))
            (2 * n + 1, [])).2
          delimit vBits ++ bitEncode (vEdges ++ cEdges)
        else []
  let c₀ : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
    [((true, 0), (true, 0), (true, 0))]
  let x₀ : List Bool := delimit [false] ++ bitEncode c₀
  have hx₀ : nae3Unsat x₀ = true := by
    dsimp only [nae3Unsat, x₀]
    rw [undelimit_delimit]
    dsimp only
    rw [bitDecode_bitEncode]
    dsimp only
    simp only [decide_eq_true_eq]
    refine ⟨by simp, ?_, ?_⟩
    · intro c hc
      simp only [c₀, List.mem_singleton] at hc
      subst hc
      simp
    · rintro ⟨a, ha⟩
      have hbad := ha ((true, 0), (true, 0), (true, 0)) (by simp [c₀]) (by simp) (by simp) (by simp)
      exact hbad ⟨rfl, rfl⟩
  have hfCorr : ∀ x : List Bool, nae3Unsat x = true ↔ non3Col (f x) = true := by
    intro x
    dsimp only [nae3Unsat, non3Col, f]
    cases hu : undelimit x with
    | none =>
      simp [undelimit]
    | some p =>
      rcases p with ⟨nBits, rest⟩
      dsimp only
      cases hd : (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none =>
        simp [undelimit]
      | some cs =>
        dsimp only
        by_cases hvalid :
            (decide (0 < nBits.length) && cs.all (fun c =>
              decide (c.1.2 < nBits.length) && decide (c.2.1.2 < nBits.length) &&
              decide (c.2.2.2 < nBits.length))) = true
        · have hval' := hvalid
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
          rcases hval' with ⟨hnPos, hbounds'⟩
          have hbounds : ∀ c ∈ cs,
              c.1.2 < nBits.length ∧ c.2.1.2 < nBits.length ∧ c.2.2.2 < nBits.length := by
            intro c hc
            have hb := hbounds' c hc
            exact ⟨hb.1.1, hb.1.2, hb.2⟩
          simp only [hvalid, ↓reduceIte]
          rw [undelimit_delimit]
          dsimp only
          rw [bitDecode_bitEncode]
          dsimp only
          let n := nBits.length
          let csF := cs.map (fun _ => false)
          let vBits := false :: (nBits ++ nBits) ++ ((csF ++ csF) ++ csF)
          let vEdges := (List.range n).foldl (fun (acc : List (ℕ × ℕ)) i =>
            acc ++ [(0, 2 * i + 1), (0, 2 * i + 2), (2 * i + 1, 2 * i + 2)]) []
          let litV : Bool × ℕ → ℕ := fun l => if l.1 then 2 * l.2 + 1 else 2 * l.2 + 2
          let cEdges := (cs.foldl (fun (st : ℕ × List (ℕ × ℕ)) (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
            (st.1 + 3, st.2 ++ [(st.1, st.1 + 1), (st.1 + 1, st.1 + 2), (st.1, st.1 + 2),
              (st.1, litV c.1), (st.1 + 1, litV c.2.1), (st.1 + 2, litV c.2.2)]))
            (2 * n + 1, [])).2
          have hVLen : vBits.length = 2 * n + 1 + 3 * cs.length := by
            simp only [vBits, csF, List.length_cons, List.length_append, List.length_map, n]
            omega
          have hLitLt : ∀ l : Bool × ℕ, l.2 < n → litV l < 2 * n + 1 := by
            intro l hl
            dsimp only [litV]
            cases l.1 <;> simp <;> omega
          have hEdgesLt : ∀ e ∈ vEdges ++ cEdges, e.1 < vBits.length ∧ e.2 < vBits.length := by
            intro e he
            rw [List.mem_append] at he
            rcases he with hv | hc
            · have hm := (vFold_mem (List.range n) [] e).mp hv
              simp only [List.not_mem_nil, false_or, List.mem_range] at hm
              rcases hm with ⟨i, hi, rfl | rfl | rfl⟩ <;> dsimp only <;> omega
            · have hm := (cFold_mem litV cs (2 * n + 1) [] e).mp hc
              simp only [List.not_mem_nil, false_or] at hm
              rcases hm with ⟨j, hj, hje⟩
              have hcb := hbounds cs[j] (List.getElem_mem hj)
              have hl1 := hLitLt cs[j].1 hcb.1
              have hl2 := hLitLt cs[j].2.1 hcb.2.1
              have hl3 := hLitLt cs[j].2.2 hcb.2.2
              rcases hje with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
          have hSatEquiv :
              (∃ a : Fin n → Bool, ∀ c ∈ cs,
                ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
                  let b1 := a ⟨c.1.2, h1⟩ == c.1.1
                  let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
                  let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
                  ¬(b1 = b2 ∧ b2 = b3)) ↔
              (∃ col : Fin vBits.length → Fin 3, ∀ e ∈ vEdges ++ cEdges,
                ∀ (h1 : e.1 < vBits.length) (h2 : e.2 < vBits.length),
                  col ⟨e.1, h1⟩ ≠ col ⟨e.2, h2⟩) := by
            constructor
            · rintro ⟨a, ha⟩
              let col : Fin (2 * n + 1 + 3 * cs.length) → Fin 3 := fun v =>
                if h0 : v.val = 0 then ⟨0, by omega⟩
                else if hlit : v.val < 2 * n + 1 then
                  let i := (v.val - 1) / 2
                  have hi : i < n := by omega
                  if (v.val - 1) % 2 = 0 then
                    if a ⟨i, hi⟩ then ⟨1, by omega⟩ else ⟨2, by omega⟩
                  else
                    if a ⟨i, hi⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
                else
                  let j := (v.val - (2 * n + 1)) / 3
                  have hj : j < cs.length := by omega
                  let c := cs[j]
                  have hcb := hbounds c (List.getElem_mem hj)
                  let b1 := a ⟨c.1.2, hcb.1⟩ == c.1.1
                  let b2 := a ⟨c.2.1.2, hcb.2.1⟩ == c.2.1.1
                  let b3 := a ⟨c.2.2.2, hcb.2.2⟩ == c.2.2.1
                  let r := (v.val - (2 * n + 1)) % 3
                  if b1 ≠ b2 then
                    if r = 0 then (if b1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
                    else if r = 1 then (if b2 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
                    else ⟨0, by omega⟩
                  else
                    if r = 0 then (if b1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
                    else if r = 1 then ⟨0, by omega⟩
                    else (if b3 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
              have hColZero : col ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
                simp [col]
              have hColPos : ∀ (i : ℕ) (hi : i < n) (h : 2 * i + 1 < 2 * n + 1 + 3 * cs.length),
                  col ⟨2 * i + 1, h⟩ = if a ⟨i, hi⟩ then ⟨1, by omega⟩ else ⟨2, by omega⟩ := by
                intro i hi h
                have hne : 2 * i + 1 ≠ 0 := by omega
                have hlt : 2 * i + 1 < 2 * n + 1 := by omega
                have hmod : (2 * i + 1 - 1) % 2 = 0 := by omega
                have hfin : (⟨(2 * i + 1 - 1) / 2, by omega⟩ : Fin n) = ⟨i, hi⟩ :=
                  Fin.ext (by dsimp; omega)
                simp only [col, hne, ↓reduceDIte, hlt, hmod, ↓reduceIte, hfin]
              have hColNeg : ∀ (i : ℕ) (hi : i < n) (h : 2 * i + 2 < 2 * n + 1 + 3 * cs.length),
                  col ⟨2 * i + 2, h⟩ = if a ⟨i, hi⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
                intro i hi h
                have hne : 2 * i + 2 ≠ 0 := by omega
                have hlt : 2 * i + 2 < 2 * n + 1 := by omega
                have hmod : (2 * i + 2 - 1) % 2 ≠ 0 := by omega
                have hfin : (⟨(2 * i + 2 - 1) / 2, by omega⟩ : Fin n) = ⟨i, hi⟩ :=
                  Fin.ext (by dsimp; omega)
                simp only [col, hne, ↓reduceDIte, hlt, hmod, ↓reduceIte, hfin]
              have hColLit : ∀ (l : Bool × ℕ) (hl : l.2 < n) (h : litV l < 2 * n + 1 + 3 * cs.length),
                  col ⟨litV l, h⟩ = if (a ⟨l.2, hl⟩ == l.1) then ⟨1, by omega⟩ else ⟨2, by omega⟩ := by
                intro ⟨s, i⟩ hl h
                cases s with
                | true =>
                  have h1 := hColPos i hl (by simpa [litV] using h)
                  simpa [litV] using h1
                | false =>
                  have h2 := hColNeg i hl (by simpa [litV] using h)
                  cases ha' : a ⟨i, hl⟩ <;> simpa [litV, ha'] using h2
              have hColClause : ∀ (j : ℕ) (hj : j < cs.length) (r : ℕ) (hr : r < 3)
                  (h : 2 * n + 1 + 3 * j + r < 2 * n + 1 + 3 * cs.length),
                  let c := cs[j]
                  let hcb := hbounds c (List.getElem_mem hj)
                  let b1 := a ⟨c.1.2, hcb.1⟩ == c.1.1
                  let b2 := a ⟨c.2.1.2, hcb.2.1⟩ == c.2.1.1
                  let b3 := a ⟨c.2.2.2, hcb.2.2⟩ == c.2.2.1
                  col ⟨2 * n + 1 + 3 * j + r, h⟩ =
                    if b1 ≠ b2 then
                      if r = 0 then (if b1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
                      else if r = 1 then (if b2 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
                      else ⟨0, by omega⟩
                    else
                      if r = 0 then (if b1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
                      else if r = 1 then ⟨0, by omega⟩
                      else (if b3 then ⟨2, by omega⟩ else ⟨1, by omega⟩) := by
                intro j hj r hr h
                have hne : 2 * n + 1 + 3 * j + r ≠ 0 := by omega
                have hge : ¬ (2 * n + 1 + 3 * j + r < 2 * n + 1) := by omega
                have hdiv : (2 * n + 1 + 3 * j + r - (2 * n + 1)) / 3 = j := by omega
                have hmod : (2 * n + 1 + 3 * j + r - (2 * n + 1)) % 3 = r := by omega
                dsimp only [col]
                simp only [hne, hge, ↓reduceDIte, hdiv, hmod]
              refine ⟨fun v => col ⟨v.val, by rw [← hVLen]; exact v.isLt⟩, fun e he h1 h2 => ?_⟩
              have h1' : e.1 < 2 * n + 1 + 3 * cs.length := by rw [← hVLen]; exact h1
              have h2' : e.2 < 2 * n + 1 + 3 * cs.length := by rw [← hVLen]; exact h2
              change col ⟨e.1, h1'⟩ ≠ col ⟨e.2, h2'⟩
              rw [List.mem_append] at he
              rcases he with hv | hc
              · have hm := (vFold_mem (List.range n) [] e).mp hv
                simp only [List.not_mem_nil, false_or, List.mem_range] at hm
                rcases hm with ⟨i, hi, rfl | rfl | rfl⟩
                · rw [hColZero, hColPos i hi h2']
                  cases a ⟨i, hi⟩ <;> simp
                · rw [hColZero, hColNeg i hi h2']
                  cases a ⟨i, hi⟩ <;> simp
                · rw [hColPos i hi h1', hColNeg i hi h2']
                  cases a ⟨i, hi⟩ <;> simp
              · have hm := (cFold_mem litV cs (2 * n + 1) [] e).mp hc
                simp only [List.not_mem_nil, false_or] at hm
                rcases hm with ⟨j, hj, hje⟩
                have hcb := hbounds cs[j] (List.getElem_mem hj)
                have hnae := ha cs[j] (List.getElem_mem hj) hcb.1 hcb.2.1 hcb.2.2
                have hc0 := hColClause j hj 0 (by omega) (by omega)
                have hc1 := hColClause j hj 1 (by omega) (by omega)
                have hc2 := hColClause j hj 2 (by omega) (by omega)
                simp only [Nat.add_zero] at hc0
                dsimp only at hc0 hc1 hc2
                rcases hje with rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hc0, hc1]
                  cases h1v : (a ⟨cs[j].1.2, hcb.1⟩ == cs[j].1.1) <;>
                    cases h2v : (a ⟨cs[j].2.1.2, hcb.2.1⟩ == cs[j].2.1.1) <;>
                    cases h3v : (a ⟨cs[j].2.2.2, hcb.2.2⟩ == cs[j].2.2.1) <;>
                    (simp only [h1v, h2v, h3v] at hnae ⊢; simp at hnae ⊢)
                · rw [hc1, hc2]
                  cases h1v : (a ⟨cs[j].1.2, hcb.1⟩ == cs[j].1.1) <;>
                    cases h2v : (a ⟨cs[j].2.1.2, hcb.2.1⟩ == cs[j].2.1.1) <;>
                    cases h3v : (a ⟨cs[j].2.2.2, hcb.2.2⟩ == cs[j].2.2.1) <;>
                    (simp only [h1v, h2v, h3v] at hnae ⊢; simp at hnae ⊢)
                · rw [hc0, hc2]
                  cases h1v : (a ⟨cs[j].1.2, hcb.1⟩ == cs[j].1.1) <;>
                    cases h2v : (a ⟨cs[j].2.1.2, hcb.2.1⟩ == cs[j].2.1.1) <;>
                    cases h3v : (a ⟨cs[j].2.2.2, hcb.2.2⟩ == cs[j].2.2.1) <;>
                    (simp only [h1v, h2v, h3v] at hnae ⊢; simp at hnae ⊢)
                · rw [hc0, hColLit cs[j].1 hcb.1 h2']
                  cases h1v : (a ⟨cs[j].1.2, hcb.1⟩ == cs[j].1.1) <;>
                    cases h2v : (a ⟨cs[j].2.1.2, hcb.2.1⟩ == cs[j].2.1.1) <;>
                    cases h3v : (a ⟨cs[j].2.2.2, hcb.2.2⟩ == cs[j].2.2.1) <;>
                    (simp only [h1v, h2v, h3v] at hnae ⊢; simp at hnae ⊢)
                · rw [hc1, hColLit cs[j].2.1 hcb.2.1 h2']
                  cases h1v : (a ⟨cs[j].1.2, hcb.1⟩ == cs[j].1.1) <;>
                    cases h2v : (a ⟨cs[j].2.1.2, hcb.2.1⟩ == cs[j].2.1.1) <;>
                    cases h3v : (a ⟨cs[j].2.2.2, hcb.2.2⟩ == cs[j].2.2.1) <;>
                    (simp only [h1v, h2v, h3v] at hnae ⊢; simp at hnae ⊢)
                · rw [hc2, hColLit cs[j].2.2 hcb.2.2 h2']
                  cases h1v : (a ⟨cs[j].1.2, hcb.1⟩ == cs[j].1.1) <;>
                    cases h2v : (a ⟨cs[j].2.1.2, hcb.2.1⟩ == cs[j].2.1.1) <;>
                    cases h3v : (a ⟨cs[j].2.2.2, hcb.2.2⟩ == cs[j].2.2.1) <;>
                    (simp only [h1v, h2v, h3v] at hnae ⊢; simp at hnae ⊢)
            · rintro ⟨col0, hcol0⟩
              let col : Fin (2 * n + 1 + 3 * cs.length) → Fin 3 := fun v =>
                col0 ⟨v.val, by rw [hVLen]; exact v.isLt⟩
              have hcol : ∀ e ∈ vEdges ++ cEdges,
                  ∀ (h1 : e.1 < 2 * n + 1 + 3 * cs.length) (h2 : e.2 < 2 * n + 1 + 3 * cs.length),
                    col ⟨e.1, h1⟩ ≠ col ⟨e.2, h2⟩ :=
                fun e he h1 h2 => hcol0 e he (by rw [hVLen]; exact h1) (by rw [hVLen]; exact h2)
              let cB : Fin 3 := col ⟨0, by omega⟩
              let cT : Fin 3 := ⟨(cB.val + 1) % 3, by omega⟩
              have hcTB : cT.val ≠ cB.val := by
                have := cB.isLt; dsimp only [cT]; omega
              let a : Fin n → Bool := fun i => decide (col ⟨2 * i.val + 1, by omega⟩ = cT)
              have hVarTri : ∀ (i : ℕ) (hi : i < n),
                  col ⟨0, by omega⟩ ≠ col ⟨2 * i + 1, by omega⟩ ∧
                  col ⟨0, by omega⟩ ≠ col ⟨2 * i + 2, by omega⟩ ∧
                  col ⟨2 * i + 1, by omega⟩ ≠ col ⟨2 * i + 2, by omega⟩ := by
                intro i hi
                have hm := fun e h => List.mem_append_left cEdges
                  ((vFold_mem (List.range n) [] e).mpr (Or.inr ⟨i, List.mem_range.mpr hi, h⟩))
                exact ⟨hcol _ (hm _ (Or.inl rfl)) (by omega) (by omega),
                       hcol _ (hm _ (Or.inr (Or.inl rfl))) (by omega) (by omega),
                       hcol _ (hm _ (Or.inr (Or.inr rfl))) (by omega) (by omega)⟩
              have hLitColor : ∀ (l : Bool × ℕ) (hl : l.2 < n) (h : litV l < 2 * n + 1 + 3 * cs.length),
                  (col ⟨litV l, h⟩).val ≠ cB.val ∧
                  ((a ⟨l.2, hl⟩ == l.1) = true ↔ col ⟨litV l, h⟩ = cT) := by
                intro ⟨s, i⟩ hl h
                obtain ⟨h01, h02, h12⟩ := hVarTri i hl
                have hv01 : (col ⟨2 * i + 1, by omega⟩).val ≠ cB.val := fun he => h01 (Fin.ext he.symm)
                have hv02 : (col ⟨2 * i + 2, by omega⟩).val ≠ cB.val := fun he => h02 (Fin.ext he.symm)
                have hv12 : (col ⟨2 * i + 1, by omega⟩).val ≠ (col ⟨2 * i + 2, by omega⟩).val :=
                  fun he => h12 (Fin.ext he)
                have l1 := (col ⟨2 * i + 1, by omega⟩).isLt
                have l2 := (col ⟨2 * i + 2, by omega⟩).isLt
                have lB := cB.isLt
                have lT := cT.isLt
                cases s with
                | true =>
                  refine ⟨by simpa [litV] using hv01, ?_⟩
                  simp [a, litV]
                | false =>
                  have hlitEq : (⟨litV (false, i), h⟩ : Fin (2 * n + 1 + 3 * cs.length)) =
                      ⟨2 * i + 2, by omega⟩ := Fin.ext (by simp [litV])
                  rw [hlitEq]
                  refine ⟨hv02, ?_⟩
                  simp only [a, beq_false, Bool.not_eq_true', decide_eq_false_iff_not]
                  constructor
                  · intro hne
                    apply Fin.ext
                    have hne' : (col ⟨2 * i + 1, by omega⟩).val ≠ cT.val := fun he => hne (Fin.ext he)
                    omega
                  · intro heq h1
                    have heq' : (col ⟨2 * i + 2, by omega⟩).val = cT.val := congrArg Fin.val heq
                    have h1' : (col ⟨2 * i + 1, by omega⟩).val = cT.val := congrArg Fin.val h1
                    omega
              refine ⟨a, fun c hc h1 h2 h3 hAllEq => ?_⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
              let b := 2 * n + 1 + 3 * j
              have hlt1 : litV cs[j].1 < 2 * n + 1 + 3 * cs.length := by
                have := hLitLt cs[j].1 h1; omega
              have hlt2 : litV cs[j].2.1 < 2 * n + 1 + 3 * cs.length := by
                have := hLitLt cs[j].2.1 h2; omega
              have hlt3 : litV cs[j].2.2 < 2 * n + 1 + 3 * cs.length := by
                have := hLitLt cs[j].2.2 h3; omega
              have hcm : ∀ e, (e = (b, b + 1) ∨ e = (b + 1, b + 2) ∨ e = (b, b + 2) ∨
                  e = (b, litV cs[j].1) ∨ e = (b + 1, litV cs[j].2.1) ∨ e = (b + 2, litV cs[j].2.2)) →
                  e ∈ vEdges ++ cEdges := fun e h =>
                List.mem_append_right vEdges ((cFold_mem litV cs (2 * n + 1) [] e).mpr (Or.inr ⟨j, hj, h⟩))
              have he01 : col ⟨b, by omega⟩ ≠ col ⟨b + 1, by omega⟩ :=
                hcol (b, b + 1) (hcm _ (Or.inl rfl)) (by omega) (by omega)
              have he12 : col ⟨b + 1, by omega⟩ ≠ col ⟨b + 2, by omega⟩ :=
                hcol (b + 1, b + 2) (hcm _ (Or.inr (Or.inl rfl))) (by omega) (by omega)
              have he02 : col ⟨b, by omega⟩ ≠ col ⟨b + 2, by omega⟩ :=
                hcol (b, b + 2) (hcm _ (Or.inr (Or.inr (Or.inl rfl)))) (by omega) (by omega)
              have hl1 : col ⟨b, by omega⟩ ≠ col ⟨litV cs[j].1, hlt1⟩ :=
                hcol (b, litV cs[j].1) (hcm _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by omega) hlt1
              have hl2 : col ⟨b + 1, by omega⟩ ≠ col ⟨litV cs[j].2.1, hlt2⟩ :=
                hcol (b + 1, litV cs[j].2.1) (hcm _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by omega) hlt2
              have hl3 : col ⟨b + 2, by omega⟩ ≠ col ⟨litV cs[j].2.2, hlt3⟩ :=
                hcol (b + 2, litV cs[j].2.2) (hcm _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (by omega) hlt3
              obtain ⟨hnb1, hiff1⟩ := hLitColor cs[j].1 h1 hlt1
              obtain ⟨hnb2, hiff2⟩ := hLitColor cs[j].2.1 h2 hlt2
              obtain ⟨hnb3, hiff3⟩ := hLitColor cs[j].2.2 h3 hlt3
              have hL12 : (col ⟨litV cs[j].1, hlt1⟩).val = (col ⟨litV cs[j].2.1, hlt2⟩).val := by
                have := (col ⟨litV cs[j].1, hlt1⟩).isLt
                have := (col ⟨litV cs[j].2.1, hlt2⟩).isLt
                have := cB.isLt; have := cT.isLt
                by_cases hbt : (a ⟨cs[j].1.2, h1⟩ == cs[j].1.1) = true
                · have h1t := hiff1.mp hbt
                  have h2t := hiff2.mp (hAllEq.1 ▸ hbt)
                  rw [h1t, h2t]
                · have h1f : (col ⟨litV cs[j].1, hlt1⟩).val ≠ cT.val :=
                    fun he => hbt (hiff1.mpr (Fin.ext he))
                  have h2f : (col ⟨litV cs[j].2.1, hlt2⟩).val ≠ cT.val :=
                    fun he => hbt (hAllEq.1.symm ▸ hiff2.mpr (Fin.ext he))
                  omega
              have hL23 : (col ⟨litV cs[j].2.1, hlt2⟩).val = (col ⟨litV cs[j].2.2, hlt3⟩).val := by
                have := (col ⟨litV cs[j].2.1, hlt2⟩).isLt
                have := (col ⟨litV cs[j].2.2, hlt3⟩).isLt
                have := cB.isLt; have := cT.isLt
                by_cases hbt : (a ⟨cs[j].2.1.2, h2⟩ == cs[j].2.1.1) = true
                · have h2t := hiff2.mp hbt
                  have h3t := hiff3.mp (hAllEq.2 ▸ hbt)
                  rw [h2t, h3t]
                · have h2f : (col ⟨litV cs[j].2.1, hlt2⟩).val ≠ cT.val :=
                    fun he => hbt (hiff2.mpr (Fin.ext he))
                  have h3f : (col ⟨litV cs[j].2.2, hlt3⟩).val ≠ cT.val :=
                    fun he => hbt (hAllEq.2.symm ▸ hiff3.mpr (Fin.ext he))
                  omega
              have hv01 : (col ⟨b, by omega⟩).val ≠ (col ⟨b + 1, by omega⟩).val := fun h => he01 (Fin.ext h)
              have hv12 : (col ⟨b + 1, by omega⟩).val ≠ (col ⟨b + 2, by omega⟩).val := fun h => he12 (Fin.ext h)
              have hv02 : (col ⟨b, by omega⟩).val ≠ (col ⟨b + 2, by omega⟩).val := fun h => he02 (Fin.ext h)
              have hvl1 : (col ⟨b, by omega⟩).val ≠ (col ⟨litV cs[j].1, hlt1⟩).val := fun h => hl1 (Fin.ext h)
              have hvl2 : (col ⟨b + 1, by omega⟩).val ≠ (col ⟨litV cs[j].2.1, hlt2⟩).val := fun h => hl2 (Fin.ext h)
              have hvl3 : (col ⟨b + 2, by omega⟩).val ≠ (col ⟨litV cs[j].2.2, hlt3⟩).val := fun h => hl3 (Fin.ext h)
              have := (col ⟨b, by omega⟩).isLt
              have := (col ⟨b + 1, by omega⟩).isLt
              have := (col ⟨b + 2, by omega⟩).isLt
              have := (col ⟨litV cs[j].1, hlt1⟩).isLt
              omega
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨_, _, hUnsat⟩
            exact ⟨by rw [hVLen]; omega, hEdgesLt, fun hCol => hUnsat (hSatEquiv.mpr hCol)⟩
          · rintro ⟨_, _, hNoCol⟩
            exact ⟨hnPos, hbounds, fun hSat => hNoCol (hSatEquiv.mp hSat)⟩
        · have hfalse : (decide (0 < nBits.length) && cs.all (fun c =>
              decide (c.1.2 < nBits.length) && decide (c.2.1.2 < nBits.length) &&
              decide (c.2.2.2 < nBits.length))) = false :=
            Bool.eq_false_iff.mpr hvalid
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, undelimit, Bool.false_eq_true, iff_false]
          simp only [decide_eq_true_eq]
          rintro ⟨hnPos, hbounds, _⟩
          apply hvalid
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨hnPos, fun c hc => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hbounds c hc
          simp [h1, h2, h3]
  rcases hOpt2 with ⟨Q₂, ⟨hQ₂P, hQ₂L⟩, hQ₂Opt⟩
  apply hOpt1
  let Q₁ : List Bool → List Bool := fun z =>
    match undelimit z with
    | none => x₀
    | some (x, π) => if decide (Q₂ π = f x) then x else x₀
  have hQ₁P : IsPolyTime Q₁ := (h2 f Q₂ Q₂ x₀ h1 hQ₂P hQ₂P).1
  have hQ₁L : ∀ x : List Bool, nae3Unsat x = true ↔ ∃ z : List Bool, Q₁ z = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨π, hπ⟩ := (hQ₂L (f x)).mp ((hfCorr x).mp hx)
      refine ⟨delimit x ++ π, ?_⟩
      dsimp only [Q₁]
      rw [undelimit_delimit]
      simp [hπ]
    · rintro ⟨z, hz⟩
      dsimp only [Q₁] at hz
      cases hu : undelimit z with
      | none =>
        rw [hu] at hz
        rw [← hz]
        exact hx₀
      | some p =>
        rcases p with ⟨x', π⟩
        rw [hu] at hz
        dsimp only at hz
        by_cases heq : Q₂ π = f x'
        · simp only [heq, decide_true, ↓reduceIte] at hz
          subst hz
          exact (hfCorr x').mpr ((hQ₂L (f x')).mpr ⟨π, heq⟩)
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at hz
          rw [← hz]
          exact hx₀
  refine ⟨Q₁, ⟨hQ₁P, hQ₁L⟩, ?_⟩
  rintro Q₁' ⟨hQ₁'P, hQ₁'L⟩
  obtain ⟨_, hQ₂'P, q, hq⟩ := h2 f Q₂ Q₁' x₀ h1 hQ₂P hQ₁'P
  let Q₂' : List Bool → List Bool := fun u =>
    match u with
    | [] => f x₀
    | false :: π => f (Q₁' π)
    | true :: π => Q₂ π
  have hQ₂'L : ∀ y : List Bool, non3Col y = true ↔ ∃ u : List Bool, Q₂' u = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨π, hπ⟩ := (hQ₂L y).mp hy
      exact ⟨true :: π, hπ⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil =>
        dsimp only [Q₂'] at hu
        rw [← hu]
        exact (hfCorr x₀).mp hx₀
      | cons b π =>
        cases b with
        | false =>
          dsimp only [Q₂'] at hu
          rw [← hu]
          exact (hfCorr (Q₁' π)).mp ((hQ₁'L (Q₁' π)).mpr ⟨π, rfl⟩)
        | true =>
          dsimp only [Q₂'] at hu
          rw [← hu]
          exact (hQ₂L (Q₂ π)).mpr ⟨π, rfl⟩
  obtain ⟨p, hp⟩ := hQ₂Opt Q₂' ⟨hQ₂'P, hQ₂'L⟩
  refine ⟨Polynomial.C 2 * q + Polynomial.C 1 + p.comp (Polynomial.X + Polynomial.C 1), fun π => ?_⟩
  obtain ⟨π₂, hπ₂Len, hπ₂Eq⟩ := hp (false :: π)
  dsimp only [Q₂'] at hπ₂Eq
  refine ⟨delimit (Q₁' π) ++ π₂, ?_, ?_⟩
  · simp only [List.length_append, length_delimit, List.length_cons,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X] at hπ₂Len ⊢
    have hqπ := hq π
    omega
  · dsimp only [Q₁]
    rw [undelimit_delimit]
    simp [hπ₂Eq]

end OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1
