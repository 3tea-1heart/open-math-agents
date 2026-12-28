import OMAReductions.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1

-- Credit: @Zauberio

/-!
# Downward Closure of Optimal Proof Systems (`OPT`): `3-NonColorability ≤_p 3-UNSAT` (`R17.H1.R1.H2.R1.H2`)

By Köbler–Messner–Torán (2003, Prop. 2.2, *Optimal proof systems imply complete sets for promise
classes*), the existence of an optimal propositional proof system (`OPT`) is closed downward under
polynomial-time many-one reductions (`≤_p`): if `L₁ ≤_p L₂` via a polynomial-time computable
function `f : List Bool → List Bool` and `L₁` is nonempty (witnessed by `x₀ ∈ L₁`), then any
optimal proof system `Q₂` for `L₂` induces an optimal proof system `Q₁` for `L₁`.

We instantiate this principle with Karp's (1972) reduction from Graph `3-NonColorability`
(`non3Col`) to unary-encoded `3-UNSAT` (`unsat3`, `OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1.H2`),
witnessed by the non-3-colorable complete graph `K₄`:

* **`Q₁` for `non3Col`**: on delimited input `delimit x ++ π`, output `x` if `Q₂ π = f x`, else
  output `K₄`.
* **Simulation**: given any proof system `Q₁'` for `non3Col`, form the hybrid proof system `Q₂'`
  for `unsat3` sending `[] ↦ f K₄`, `false :: π ↦ f (Q₁' π)`, and `true :: π ↦ Q₂ π`. Optimality
  of `Q₂` simulates `Q₂'` with polynomial overhead `p`, and polynomial length-boundedness `q` of
  `Q₁'` yields proofs `delimit (Q₁' π) ++ π₂` for `Q₁` of length at most
  `2 * q(|π|) + 1 + p(|π| + 1)`.

## Hypotheses

* **`H1`** (provable): Karp's `3-NonColorability ≤_p 3-UNSAT` compiler `f` is polynomial-time
  computable (`IsPolyTime f`).
* **`H2`** (provable): polynomial-time closure of the Köbler–Messner–Torán constructions `Q₁` and
  `Q₂'` plus polynomial output-length bound for any `IsPolyTime Q₁'`.
* **`H3`** (open core, `OPT` for `3-NonColorability`): Graph `3-NonColorability` has no optimal
  propositional proof system.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding

/-- Karp's `3-NonColorability ≤_p 3-UNSAT` compiler is computable in polynomial time. -/
def H1 : Prop :=
  IsPolyTime (fun x : List Bool =>
    match undelimit x with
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
          let eCs := es.flatMap (fun e : ℕ × ℕ =>
            [((false, 3 * e.1), (false, 3 * e.2), (false, 3 * e.2)),
             ((false, 3 * e.1 + 1), (false, 3 * e.2 + 1), (false, 3 * e.2 + 1)),
             ((false, 3 * e.1 + 2), (false, 3 * e.2 + 2), (false, 3 * e.2 + 2))])
          encU (n + 3 * es.length) ++ (vCs ++ eCs).flatMap encC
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

/-- Krajíček–Pudlák `OPT` for Graph `3-NonColorability`: the coNP-complete language of graphs
admitting no proper 3-coloring has no optimal propositional proof system. -/
def H3 : Prop :=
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
  let sys := fun Q : List Bool → List Bool =>
    IsPolyTime Q ∧ ∀ y, non3Col y = true ↔ ∃ π, Q π = y
  ¬ ∃ Q, sys Q ∧ ∀ Q', sys Q' →
    ∃ p : Polynomial ℕ, ∀ π : List Bool, ∃ π' : List Bool, π'.length ≤ p.eval π.length ∧ Q π' = Q' π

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

theorem clauses_eval_encC (a : List Bool)
    (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (acc : Bool) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
      match bs with
      | [] => none
      | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
    let clauses : List Bool → ℕ → List Bool → Bool → Bool := fun a =>
      Nat.rec (fun bs acc => if bs.isEmpty then acc else true)
        (fun _ ih bs acc =>
          match lit bs with
          | none => true
          | some (l1, r1) =>
            match lit r1 with
            | none => true
            | some (l2, r2) =>
              match lit r2 with
              | none => true
              | some (l3, r3) =>
                let ok := (a[l1.2]?.getD false == l1.1) ||
                          (a[l2.2]?.getD false == l2.1) ||
                          (a[l3.2]?.getD false == l3.1)
                ih r3 (acc && ok))
    let encU : ℕ → List Bool := fun k => List.replicate k true ++ [false]
    let encC : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) → List Bool := fun c =>
      (c.1.1 :: encU c.1.2) ++ (c.2.1.1 :: encU c.2.1.2) ++ (c.2.2.1 :: encU c.2.2.2)
    clauses a cs.length (cs.flatMap encC) acc =
      (acc && cs.all (fun c =>
        (a[c.1.2]?.getD false == c.1.1) ||
        (a[c.2.1.2]?.getD false == c.2.1.1) ||
        (a[c.2.2.2]?.getD false == c.2.2.1))) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    dsimp only
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [unary_cons_encU c.1.2]
    dsimp only [Option.map_some]
    rw [unary_cons_encU c.2.1.2]
    dsimp only [Option.map_some]
    rw [unary_cons_encU c.2.2.2]
    dsimp only [Option.map_some]
    have hih := ih (acc &&
      ((a[c.1.2]?.getD false == c.1.1) ||
       (a[c.2.1.2]?.getD false == c.2.1.1) ||
       (a[c.2.2.2]?.getD false == c.2.2.1)))
    dsimp only at hih
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hih
    rw [hih, List.all_cons, Bool.and_assoc]

theorem main : H1 → H2 → H3 →
    OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 hOpt2
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with
    | [] => none
    | s :: r => (unary r).map (fun p => ((s, p.1), p.2))
  let clauses : List Bool → ℕ → List Bool → Bool → Bool := fun a =>
    Nat.rec (fun bs acc => if bs.isEmpty then acc else true)
      (fun _ ih bs acc =>
        match lit bs with
        | none => true
        | some (l1, r1) =>
          match lit r1 with
          | none => true
          | some (l2, r2) =>
            match lit r2 with
            | none => true
            | some (l3, r3) =>
              let ok := (a[l1.2]?.getD false == l1.1) ||
                        (a[l2.2]?.getD false == l2.1) ||
                        (a[l3.2]?.getD false == l3.1)
              ih r3 (acc && ok))
  let ver : List Bool × List Bool → Bool := fun ua =>
    match unary ua.1 with
    | none => true
    | some (m, r) => clauses ua.2 m r true
  let unsat3 : DecisionProblem := fun u =>
    @decide (∀ a : List Bool, ver (u, a) = false) (Classical.propDecidable _)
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
  let f : List Bool → List Bool := fun x =>
    match undelimit x with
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
          let eCs := es.flatMap (fun e : ℕ × ℕ =>
            [((false, 3 * e.1), (false, 3 * e.2), (false, 3 * e.2)),
             ((false, 3 * e.1 + 1), (false, 3 * e.2 + 1), (false, 3 * e.2 + 1)),
             ((false, 3 * e.1 + 2), (false, 3 * e.2 + 2), (false, 3 * e.2 + 2))])
          encU (n + 3 * es.length) ++ (vCs ++ eCs).flatMap encC
        else []
  have hUnsatNil : unsat3 [] = false := by
    simp only [unsat3, decide_eq_false_iff_not]
    intro h
    have h0 := h []
    simp [ver, unary] at h0
  have hfCorr : ∀ x : List Bool, non3Col x = true ↔ unsat3 (f x) = true := by
    intro x
    dsimp only [non3Col, f]
    cases hu : undelimit x with
    | none => simp [hUnsatNil]
    | some p =>
      rcases p with ⟨nBits, rest⟩
      dsimp only
      cases hd : (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => simp [hUnsatNil]
      | some es =>
        by_cases hvalid :
            (decide (0 < nBits.length) &&
              es.all (fun e => decide (e.1 < nBits.length) && decide (e.2 < nBits.length))) = true
        · have hval' := hvalid
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
          rcases hval' with ⟨hnPos, hbounds'⟩
          simp only [hvalid, ↓reduceIte]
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
          have hVer : ∀ a : List Bool,
              ver (encU (nBits.length + 3 * es.length) ++ (vCs ++ eCs).flatMap encC, a) =
                (vCs ++ eCs).all (fun c =>
                  (a[c.1.2]?.getD false == c.1.1) ||
                  (a[c.2.1.2]?.getD false == c.2.1.1) ||
                  (a[c.2.2.2]?.getD false == c.2.2.1)) := by
            intro a
            dsimp only [ver, unary, encU]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [unary_cons_encU (nBits.length + 3 * es.length)]
            dsimp only [clauses, lit, unary]
            rw [← hlenCs]
            have hc := clauses_eval_encC a (vCs ++ eCs) true
            dsimp only at hc
            simpa only [Bool.true_and] using hc
          have hSatEquiv :
              (∃ col : Fin nBits.length → Fin 3, ∀ e ∈ es,
                ∀ (h1 : e.1 < nBits.length) (h2 : e.2 < nBits.length),
                  col ⟨e.1, h1⟩ ≠ col ⟨e.2, h2⟩) ↔
              (∃ a : List Bool, ∀ c ∈ vCs ++ eCs,
                ((a[c.1.2]?.getD false == c.1.1) ||
                 (a[c.2.1.2]?.getD false == c.2.1.1) ||
                 (a[c.2.2.2]?.getD false == c.2.2.1)) = true) := by
            constructor
            · rintro ⟨col, hcol⟩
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
              refine ⟨y, fun c hc => ?_⟩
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
            · rintro ⟨a, hsat⟩
              let col : Fin nBits.length → Fin 3 := fun v =>
                if a[3 * v.val]?.getD false then ⟨0, by omega⟩
                else if a[3 * v.val + 1]?.getD false then ⟨1, by omega⟩
                else ⟨2, by omega⟩
              have hTrue : ∀ v : Fin nBits.length, a[3 * v.val + (col v).val]?.getD false = true := by
                intro v
                have hvc : ((true, 3 * v.val), (true, 3 * v.val + 1), (true, 3 * v.val + 2)) ∈ vCs ++ eCs :=
                  List.mem_append_left _ (List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, rfl⟩)
                have hs := hsat _ hvc
                dsimp only at hs
                simp only [beq_true, Bool.or_eq_true] at hs
                dsimp only [col]
                by_cases h0 : a[3 * v.val]?.getD false = true
                · simp [h0]
                · by_cases h1 : a[3 * v.val + 1]?.getD false = true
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
          dsimp only [unsat3]
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨_, _, hNoCol⟩ a
            rw [hVer a]
            exact Bool.eq_false_iff.mpr fun hall =>
              hNoCol (hSatEquiv.mpr ⟨a, List.all_eq_true.mp hall⟩)
          · intro hAllFalse
            refine ⟨hnPos, hbounds', fun hCol => ?_⟩
            obtain ⟨a, ha⟩ := hSatEquiv.mp hCol
            have hf0 := hAllFalse a
            rw [hVer a, List.all_eq_true.mpr ha] at hf0
            cases hf0
        · have hfalse : (decide (0 < nBits.length) &&
              es.all (fun e => decide (e.1 < nBits.length) && decide (e.2 < nBits.length))) = false :=
            Bool.eq_false_iff.mpr hvalid
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hUnsatNil, decide_eq_true_eq]
          constructor
          · rintro ⟨hnPos, hbounds, _⟩
            exfalso
            apply hvalid
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            refine ⟨hnPos, fun e he => ?_⟩
            obtain ⟨h1, h2⟩ := hbounds e he
            simp [h1, h2]
          · intro h; cases h
  let k4Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let x₀ : List Bool := delimit [false, false, false, false] ++ bitEncode k4Edges
  have hx₀ : non3Col x₀ = true := by
    dsimp only [non3Col, x₀]
    rw [undelimit_delimit]
    dsimp only
    rw [bitDecode_bitEncode]
    simp only [List.length_cons, List.length_nil, decide_eq_true_eq]
    refine ⟨by omega, ?_, ?_⟩
    · intro e he
      simp only [k4Edges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨col, hcol⟩
      have h01 : (col 0).val ≠ (col 1).val := fun h =>
        hcol (0, 1) (by simp [k4Edges]) (by omega) (by omega) (Fin.ext h)
      have h02 : (col 0).val ≠ (col 2).val := fun h =>
        hcol (0, 2) (by simp [k4Edges]) (by omega) (by omega) (Fin.ext h)
      have h03 : (col 0).val ≠ (col 3).val := fun h =>
        hcol (0, 3) (by simp [k4Edges]) (by omega) (by omega) (Fin.ext h)
      have h12 : (col 1).val ≠ (col 2).val := fun h =>
        hcol (1, 2) (by simp [k4Edges]) (by omega) (by omega) (Fin.ext h)
      have h13 : (col 1).val ≠ (col 3).val := fun h =>
        hcol (1, 3) (by simp [k4Edges]) (by omega) (by omega) (Fin.ext h)
      have h23 : (col 2).val ≠ (col 3).val := fun h =>
        hcol (2, 3) (by simp [k4Edges]) (by omega) (by omega) (Fin.ext h)
      have l0 := (col 0).isLt
      have l1 := (col 1).isLt
      have l2 := (col 2).isLt
      have l3 := (col 3).isLt
      omega
  rcases hOpt2 with ⟨Q₂, ⟨hQ₂P, hQ₂L⟩, hQ₂Opt⟩
  apply h3
  let Q₁ : List Bool → List Bool := fun z =>
    match undelimit z with
    | none => x₀
    | some (x, π) => if decide (Q₂ π = f x) then x else x₀
  have hQ₁P : IsPolyTime Q₁ := (h2 f Q₂ Q₂ x₀ h1 hQ₂P hQ₂P).1
  have hQ₁L : ∀ x : List Bool, non3Col x = true ↔ ∃ z : List Bool, Q₁ z = x := by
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
  have hQ₂'L : ∀ y : List Bool, unsat3 y = true ↔ ∃ u : List Bool, Q₂' u = y := by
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

end OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1
