import OMAReductions.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1

/-!
# Cook–Karp Reduction (1971/1972): General `CNF-SAT ≤_p 3-SAT` (`R20.H2.R1.H3.R1.H2`)

This reduction formalizes the classical Cook–Karp polynomial-time many-one reduction from general
`CNF-SAT` (arbitrary-length clauses, including empty, unit, binary, and `k`-literal clauses) to
`3-SAT` (`OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1.H2`) via a uniform Tseitin prefix-OR
chain.

## Construction

Given a valid `CNF-SAT` instance `(nBits, cs)` with `n := nBits.length` variables and clauses
`cs : List (List (Bool × ℕ))` (every literal index `< n`), we allocate:
* variable `n`: a single global `false`-anchor forced to `false` by the unit 3-clause
  `((false, n), (false, n), (false, n))`,
* one fresh auxiliary variable `y` per literal occurrence across `cs` (total `1 + ∑ |cl|` fresh
  variables, encoded in `nBits'`).

For every clause `cl = [ℓ₀, …, ℓ_{r-1}]` (for any `r ≥ 0`), we fold left starting from
`cur = n` (forced to `false`): at each literal `ℓ_j` we allocate a fresh variable `y_j`, emit the
3-clause `((false, y_j), (true, cur), ℓ_j)` enforcing `y_j → (cur ∨ ℓ_j)`, and update `cur := y_j`.
At the end of `cl` we emit the unit 3-clause `((true, cur), (true, cur), (true, cur))` enforcing
that the final prefix-OR variable is `true`.

## Proof of `main`

* **`CNF-SAT → 3-SAT`**: Given a satisfying assignment `w` of length `n`, set `w'[n] = false` and
  set each auxiliary variable `y_j` to the running disjunction of literals seen so far in its
  clause under `w`. Every implication clause is a tautology under `w'`, and every end clause holds
  because `w` satisfies `cl`.
* **`3-SAT → CNF-SAT`**: Given a satisfying assignment `w'` of length `n'`, the anchor clause
  forces `w'[n] = false`, and an induction along each clause's prefix-OR chain shows that if the
  chain starts at `false` and ends at `true`, some literal `ℓ ∈ cl` must evaluate to `true` under
  `w := w'.take n`.

## Hypotheses

* **`H1`** (provable TM2 closure): precomposing any polynomial-time decider `D` with the uniform
  Tseitin `CNF-SAT ≤_p 3-SAT` compiler yields a polynomial-time decider.
* **`H2`** (open core, `CNF-SAT ∉ P`): no polynomial-time algorithm decides general `CNF-SAT`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1

open ComplexityTheory BitstringEncoding

/-- Precomposing any polynomial-time decider with the uniform Tseitin `CNF-SAT ≤_p 3-SAT` compiler
preserves polynomial-time computability. -/
def H1 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool =>
      D (match undelimit x with
        | none => []
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (List (Bool × ℕ)))) with
          | none => []
          | some cs =>
            let n := nBits.length
            if cs.all (fun cl => cl.all (fun l => decide (l.2 < n))) then
              let nBits' := cs.foldl (fun acc cl => acc ++ cl.map (fun _ => false)) (nBits ++ [false])
              let cs' : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
                (cs.foldl
                  (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (cl : List (Bool × ℕ)) =>
                    let r := cl.foldl
                      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
                        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
                      ((n, st.1), st.2)
                    (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]))
                  (n + 1, [((false, n), (false, n), (false, n))])).2
              delimit nBits' ++ bitEncode cs'
            else []))

/-- General `CNF-SAT ∉ P`: no polynomial-time algorithm decides satisfiability of arbitrary-width
CNF formulas. -/
def H2 : Prop :=
  ¬ IsPolyTime (fun x : List Bool =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (List (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (∃ w : List Bool, w.length = n ∧
          ∀ cl ∈ cs,
            (∀ l ∈ cl, l.2 < n) ∧
            ∃ l ∈ cl, ((w[l.2]?.getD false) == l.1) = true)
          (Classical.propDecidable _))

theorem inner_subset (cl : List (Bool × ℕ)) (cur k : ℕ)
    (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let r := cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((cur, k), acc)
    r.1.2 = k + cl.length ∧
    (∀ c ∈ acc, c ∈ r.2) := by
  induction cl generalizing cur k acc with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hih := ih k (k + 1) (acc ++ [((false, k), (true, cur), l)])
    dsimp only at hih
    refine ⟨by omega, fun c hc => hih.2 c (List.mem_append_left _ hc)⟩

theorem outer_subset (n : ℕ) (cs : List (List (Bool × ℕ))) (k : ℕ)
    (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let res := cs.foldl
      (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (cl : List (Bool × ℕ)) =>
        let r := cl.foldl
          (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
            ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
          ((n, st.1), st.2)
        (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]))
      (k, acc)
    ∀ c ∈ acc, c ∈ res.2 := by
  induction cs generalizing k acc with
  | nil => dsimp only [List.foldl_nil]; intro c hc; exact hc
  | cons cl rest ih =>
    simp only [List.foldl_cons]
    set r := cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((n, k), acc)
    have hsub := (inner_subset cl n k acc).2
    intro c hc
    exact ih r.1.2 (r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]) c
      (List.mem_append_left _ (hsub c hc))

theorem inner_bwd (cl : List (Bool × ℕ)) (cur k : ℕ)
    (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (w' : List Bool)
    (hcur : w'[cur]?.getD false = false)
    (hsat : ∀ c ∈ (cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((cur, k), acc)).2,
      (((w'[c.1.2]?.getD false) == c.1.1) ||
       ((w'[c.2.1.2]?.getD false) == c.2.1.1) ||
       ((w'[c.2.2.2]?.getD false) == c.2.2.1)) = true)
    (hend : w'[(cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((cur, k), acc)).1.1]?.getD false = true) :
    ∃ l ∈ cl, ((w'[l.2]?.getD false) == l.1) = true := by
  induction cl generalizing cur k acc with
  | nil =>
    simp only [List.foldl_nil] at hend
    rw [hcur] at hend
    cases hend
  | cons l rest ih =>
    simp only [List.foldl_cons] at hsat hend
    have hmem : ((false, k), (true, cur), l) ∈
        (rest.foldl
          (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
            ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
          ((k, k + 1), acc ++ [((false, k), (true, cur), l)])).2 :=
      (inner_subset rest k (k + 1) _).2 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hc := hsat _ hmem
    dsimp only at hc
    rw [hcur] at hc
    by_cases hl : ((w'[l.2]?.getD false) == l.1) = true
    · exact ⟨l, List.mem_cons_self, hl⟩
    · have hlf : ((w'[l.2]?.getD false) == l.1) = false := Bool.eq_false_iff.mpr hl
      rw [hlf] at hc
      have hk : w'[k]?.getD false = false := by
        cases hw : w'[k]?.getD false <;> simp [hw] at hc ⊢
      obtain ⟨l', hl'm, hl's⟩ := ih k (k + 1) _ hk hsat hend
      exact ⟨l', List.mem_cons_of_mem _ hl'm, hl's⟩

theorem outer_bwd (n : ℕ) (cs : List (List (Bool × ℕ))) (k : ℕ)
    (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (w' : List Bool)
    (hn : w'[n]?.getD false = false)
    (hsat : ∀ c ∈ (cs.foldl
      (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (cl : List (Bool × ℕ)) =>
        let r := cl.foldl
          (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
            ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
          ((n, st.1), st.2)
        (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]))
      (k, acc)).2,
      (((w'[c.1.2]?.getD false) == c.1.1) ||
       ((w'[c.2.1.2]?.getD false) == c.2.1.1) ||
       ((w'[c.2.2.2]?.getD false) == c.2.2.1)) = true) :
    ∀ cl ∈ cs, ∃ l ∈ cl, ((w'[l.2]?.getD false) == l.1) = true := by
  induction cs generalizing k acc with
  | nil => intro cl hcl; cases hcl
  | cons cl rest ih =>
    simp only [List.foldl_cons] at hsat
    set r := cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((n, k), acc)
    have hsub := outer_subset n rest r.1.2 (r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))])
    intro cl' hcl'
    rcases List.mem_cons.mp hcl' with rfl | hrest
    · have hendMem : ((true, r.1.1), (true, r.1.1), (true, r.1.1)) ∈
          (rest.foldl
            (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (cl : List (Bool × ℕ)) =>
              let r := cl.foldl
                (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
                  ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
                ((n, st.1), st.2)
              (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]))
            (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))])).2 :=
        hsub _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hendC := hsat _ hendMem
      dsimp only at hendC
      have hend : w'[r.1.1]?.getD false = true := by
        cases hw : w'[r.1.1]?.getD false <;> simp [hw] at hendC ⊢
      have hsatR : ∀ c ∈ r.2,
          (((w'[c.1.2]?.getD false) == c.1.1) ||
           ((w'[c.2.1.2]?.getD false) == c.2.1.1) ||
           ((w'[c.2.2.2]?.getD false) == c.2.2.1)) = true :=
        fun c hc => hsat c (hsub c (List.mem_append_left _ hc))
      exact inner_bwd cl' n k acc w' hn hsatR hend
    · exact ih r.1.2 _ hsat cl' hrest

theorem evalClBits_append (w : List Bool) (cl : List (Bool × ℕ)) (prev : Bool) (bits : List Bool) :
    let ev0 := cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (prev, [])
    cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (prev, bits) = (ev0.1, bits ++ ev0.2) := by
  induction cl generalizing prev bits with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons, List.nil_append]
    set b := prev || ((w[l.2]?.getD false) == l.1)
    have h1 := ih b (bits ++ [b])
    have h2 := ih b [b]
    dsimp only at h1 h2
    rw [h1, h2]
    simp [List.append_assoc]

theorem evalClBits_len (w : List Bool) (cl : List (Bool × ℕ)) (prev : Bool) (bits : List Bool) :
    (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (prev, bits)).2.length = bits.length + cl.length := by
  induction cl generalizing prev bits with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp; omega

theorem evalClBits_true (w : List Bool) (cl : List (Bool × ℕ)) (prev : Bool) (bits : List Bool) :
    (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (prev, bits)).1 = true ↔
      prev = true ∨ ∃ l ∈ cl, ((w[l.2]?.getD false) == l.1) = true := by
  induction cl generalizing prev bits with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

theorem nBits'_length (cs : List (List (Bool × ℕ))) (init : List Bool) :
    (cs.foldl (fun acc cl => acc ++ cl.map (fun _ => false)) init).length =
      init.length + (cs.map List.length).sum := by
  induction cs generalizing init with
  | nil => simp
  | cons cl rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    simp; omega

theorem outerBits_append (w : List Bool) (cs : List (List (Bool × ℕ))) (init : List Bool) :
    cs.foldl (fun acc cl => acc ++ (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])).2) init =
    init ++ cs.foldl (fun acc cl => acc ++ (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])).2) [] := by
  induction cs generalizing init with
  | nil => simp
  | cons cl rest ih =>
    simp only [List.foldl_cons, List.nil_append]
    set ev := (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])).2
    rw [ih (init ++ ev), ih ev, List.append_assoc]

theorem outerBits_length (w : List Bool) (cs : List (List (Bool × ℕ))) (init : List Bool) :
    (cs.foldl (fun acc cl => acc ++ (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])).2) init).length =
      init.length + (cs.map List.length).sum := by
  induction cs generalizing init with
  | nil => simp
  | cons cl rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, List.length_append, evalClBits_len]
    simp; omega

theorem inner_fwd (n : ℕ) (w : List Bool) (cl : List (Bool × ℕ))
    (cur : ℕ) (pref suff : List Bool)
    (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (hnLe : n ≤ pref.length)
    (hcurLt : cur < pref.length)
    (hPrefW : ∀ v < n, pref[v]?.getD false = w[v]?.getD false)
    (hclBounds : ∀ l ∈ cl, l.2 < n) :
    let ev := cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (pref[cur]?.getD false, [])
    let w' := pref ++ ev.2 ++ suff
    let r := cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((cur, pref.length), acc)
    r.1.1 < pref.length + cl.length ∧
    r.1.2 = pref.length + cl.length ∧
    w'[r.1.1]?.getD false = ev.1 ∧
    (∀ c ∈ r.2, c ∈ acc ∨
      (c.1.2 < w'.length ∧ c.2.1.2 < w'.length ∧ c.2.2.2 < w'.length ∧
        (((w'[c.1.2]?.getD false) == c.1.1) ||
         ((w'[c.2.1.2]?.getD false) == c.2.1.1) ||
         ((w'[c.2.2.2]?.getD false) == c.2.2.1)) = true)) := by
  induction cl generalizing cur pref acc with
  | nil =>
    simp only [List.foldl_nil, List.append_nil, List.length_nil, Nat.add_zero]
    refine ⟨hcurLt, trivial, ?_, fun c hc => Or.inl hc⟩
    rw [List.getElem?_append_left hcurLt]
  | cons l rest ih =>
    dsimp only [List.foldl_cons, List.length_cons]
    set b := (pref[cur]?.getD false) || ((w[l.2]?.getD false) == l.1)
    have hlLt : l.2 < n := hclBounds l List.mem_cons_self
    have hRestB : ∀ l' ∈ rest, l'.2 < n := fun l' h => hclBounds l' (List.mem_cons_of_mem _ h)
    have hPref'Len : (pref ++ [b]).length = pref.length + 1 := by simp
    have hPref'At : (pref ++ [b])[pref.length]?.getD false = b := by
      rw [List.getElem?_append_right (le_refl pref.length)]
      simp
    have hPref'W : ∀ v < n, (pref ++ [b])[v]?.getD false = w[v]?.getD false := by
      intro v hv
      have hvw : v < pref.length := by omega
      rw [List.getElem?_append_left hvw]
      exact hPrefW v hv
    have hevApp := evalClBits_append w rest b [b]
    dsimp only at hevApp
    have hih := ih pref.length (pref ++ [b]) (acc ++ [((false, pref.length), (true, cur), l)])
      (by omega) (by omega) hPref'W hRestB
    dsimp only at hih
    rw [hPref'At, hPref'Len] at hih
    have hwEq : pref ++
        (rest.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
          let b := st.1 || ((w[l.2]?.getD false) == l.1)
          (b, st.2 ++ [b])) (b, [b])).2 ++ suff =
        (pref ++ [b]) ++
        (rest.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
          let b := st.1 || ((w[l.2]?.getD false) == l.1)
          (b, st.2 ++ [b])) (b, [])).2 ++ suff := by
      rw [hevApp]
      simp [List.append_assoc]
    have hev1 : (rest.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
          let b := st.1 || ((w[l.2]?.getD false) == l.1)
          (b, st.2 ++ [b])) (b, [b])).1 =
        (rest.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
          let b := st.1 || ((w[l.2]?.getD false) == l.1)
          (b, st.2 ++ [b])) (b, [])).1 := by
      rw [hevApp]
    simp only [List.nil_append]
    rw [hwEq, hev1]
    refine ⟨by omega, by omega, hih.2.2.1, fun c hc => ?_⟩
    rcases hih.2.2.2 c hc with hacc | hnew
    · rcases List.mem_append.mp hacc with hold | hsing
      · exact Or.inl hold
      · rw [List.mem_singleton] at hsing
        subst hsing
        right
        set w' := (pref ++ [b]) ++
          (rest.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
            let b := st.1 || ((w[l.2]?.getD false) == l.1)
            (b, st.2 ++ [b])) (b, [])).2 ++ suff
        have hw'Len : pref.length + 1 ≤ w'.length := by
          simp only [w', List.length_append, List.length_singleton]
          omega
        have hw'Split : w' = (pref ++ [b]) ++
            ((rest.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
              let b := st.1 || ((w[l.2]?.getD false) == l.1)
              (b, st.2 ++ [b])) (b, [])).2 ++ suff) := by
          simp only [w', List.append_assoc]
        have hGetK : w'[pref.length]?.getD false = b := by
          have hlt : pref.length < (pref ++ [b]).length := by simp
          rw [hw'Split, List.getElem?_append_left hlt]
          exact hPref'At
        have hGetCur : w'[cur]?.getD false = pref[cur]?.getD false := by
          have hlt : cur < (pref ++ [b]).length := by simp; omega
          rw [hw'Split, List.getElem?_append_left hlt, List.getElem?_append_left hcurLt]
        have hGetL : w'[l.2]?.getD false = w[l.2]?.getD false := by
          have hlt : l.2 < (pref ++ [b]).length := by simp; omega
          rw [hw'Split, List.getElem?_append_left hlt]
          exact hPref'W l.2 hlLt
        refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
        dsimp only
        rw [hGetK, hGetCur, hGetL]
        dsimp only [b]
        cases pref[cur]?.getD false <;> cases ((w[l.2]?.getD false) == l.1) <;> rfl
    · exact Or.inr hnew

theorem outer_fwd (n : ℕ) (w : List Bool) (cs : List (List (Bool × ℕ)))
    (pref : List Bool) (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (hnLt : n < pref.length)
    (hPrefN : pref[n]?.getD false = false)
    (hPrefW : ∀ v < n, pref[v]?.getD false = w[v]?.getD false)
    (hSat : ∀ cl ∈ cs, (∀ l ∈ cl, l.2 < n) ∧ ∃ l ∈ cl, ((w[l.2]?.getD false) == l.1) = true) :
    let w' := cs.foldl (fun acc cl => acc ++ (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])).2) pref
    let res := cs.foldl
      (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (cl : List (Bool × ℕ)) =>
        let r := cl.foldl
          (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
            ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
          ((n, st.1), st.2)
        (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]))
      (pref.length, acc)
    ∀ c ∈ res.2, c ∈ acc ∨
      (c.1.2 < w'.length ∧ c.2.1.2 < w'.length ∧ c.2.2.2 < w'.length ∧
        (((w'[c.1.2]?.getD false) == c.1.1) ||
         ((w'[c.2.1.2]?.getD false) == c.2.1.1) ||
         ((w'[c.2.2.2]?.getD false) == c.2.2.1)) = true) := by
  induction cs generalizing pref acc with
  | nil =>
    dsimp only [List.foldl_nil]
    intro c hc; exact Or.inl hc
  | cons cl rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hclB, hclSat⟩ := hSat cl List.mem_cons_self
    have hRestSat : ∀ cl' ∈ rest, (∀ l ∈ cl', l.2 < n) ∧
        ∃ l ∈ cl', ((w[l.2]?.getD false) == l.1) = true :=
      fun cl' h => hSat cl' (List.mem_cons_of_mem _ h)
    set ev := cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])
    set suff := rest.foldl (fun acc cl => acc ++ (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
      let b := st.1 || ((w[l.2]?.getD false) == l.1)
      (b, st.2 ++ [b])) (false, [])).2) []
    set r := cl.foldl
      (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
        ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
      ((n, pref.length), acc)
    have hIn := inner_fwd n w cl n pref suff acc (by omega) hnLt hPrefW hclB
    dsimp only at hIn
    rw [hPrefN] at hIn
    have hevLen : ev.2.length = cl.length := by
      have h := evalClBits_len w cl false []
      simpa [ev] using h
    have hPref'Len : (pref ++ ev.2).length = pref.length + cl.length := by
      rw [List.length_append, hevLen]
    have hPref'N : (pref ++ ev.2)[n]?.getD false = false := by
      rw [List.getElem?_append_left hnLt]
      exact hPrefN
    have hPref'W : ∀ v < n, (pref ++ ev.2)[v]?.getD false = w[v]?.getD false := by
      intro v hv
      rw [List.getElem?_append_left (by omega)]
      exact hPrefW v hv
    have hOutApp := outerBits_append w rest (pref ++ ev.2)
    have hih := ih (pref ++ ev.2) (r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))])
      (by omega) hPref'N hPref'W hRestSat
    dsimp only at hih
    have hr12 : r.1.2 = (pref ++ ev.2).length := by
      rw [hPref'Len]
      exact hIn.2.1
    rw [← hr12] at hih
    intro c hc
    rcases hih c hc with hmid | htail
    · rcases List.mem_append.mp hmid with hinC | hendC
      · rw [hOutApp]
        exact hIn.2.2.2 c hinC
      · rw [List.mem_singleton] at hendC
        subst hendC
        right
        rw [hOutApp]
        have hevTrue : ev.1 = true := (evalClBits_true w cl false []).mpr (Or.inr hclSat)
        have hEndVal : (pref ++ ev.2 ++ suff)[r.1.1]?.getD false = true := by
          rw [hIn.2.2.1, hevTrue]
        have hr11Lt : r.1.1 < pref.length + cl.length := hIn.1
        have hW'Len : pref.length + cl.length ≤ (pref ++ ev.2 ++ suff).length := by
          simp only [List.length_append, hevLen]
          omega
        have hLt : r.1.1 < (pref ++ ev.2 ++ suff).length := by omega
        change r.1.1 < (pref ++ ev.2 ++ suff).length ∧
          r.1.1 < (pref ++ ev.2 ++ suff).length ∧
          r.1.1 < (pref ++ ev.2 ++ suff).length ∧ _
        refine ⟨hLt, hLt, hLt, ?_⟩
        dsimp only
        rw [hEndVal]
        rfl
    · exact Or.inr htail

theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3SATP
  unfold H1 at h1
  unfold H2 at h2
  apply h2
  have hComp := h1 _ h3SATP
  convert hComp using 1
  funext x
  cases hu : undelimit x with
  | none =>
    simp [undelimit]
  | some p =>
    rcases p with ⟨nBits, rest⟩
    cases hd : (bitDecode rest : Option (List (List (Bool × ℕ)))) with
    | none =>
      simp [hd, undelimit]
    | some cs =>
      by_cases hvalid : cs.all (fun cl => cl.all (fun l => decide (l.2 < nBits.length))) = true
      · have hbounds : ∀ cl ∈ cs, ∀ l ∈ cl, l.2 < nBits.length := by
          intro cl hcl l hl
          have h1 := List.all_eq_true.mp hvalid cl hcl
          have h2 := List.all_eq_true.mp h1 l hl
          exact decide_eq_true_eq.mp h2
        simp only [hd, hvalid, ↓reduceIte, undelimit_delimit, bitDecode_bitEncode]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨w, hw, hall⟩
          let w' : List Bool := cs.foldl
            (fun acc cl => acc ++ (cl.foldl (fun (st : Bool × List Bool) (l : Bool × ℕ) =>
              let b := st.1 || ((w[l.2]?.getD false) == l.1)
              (b, st.2 ++ [b])) (false, [])).2)
            (w ++ [false])
          have hw'Len : w'.length =
              (cs.foldl (fun acc cl => acc ++ cl.map (fun _ => false)) (nBits ++ [false])).length := by
            dsimp only [w']
            rw [outerBits_length, nBits'_length]
            simp [hw]
          refine ⟨w', hw'Len, fun c hc => ?_⟩
          have hPrefLen : (w ++ [false]).length = nBits.length + 1 := by simp [hw]
          have hPrefN : (w ++ [false])[nBits.length]?.getD false = false := by
            rw [List.getElem?_append_right (by omega)]
            have hsub : nBits.length - w.length = 0 := by omega
            rw [hsub]; rfl
          have hPrefW : ∀ v < nBits.length, (w ++ [false])[v]?.getD false = w[v]?.getD false := by
            intro v hv
            rw [List.getElem?_append_left (by omega)]
          have hOut := outer_fwd nBits.length w cs (w ++ [false])
            [((false, nBits.length), (false, nBits.length), (false, nBits.length))]
            (by omega) hPrefN hPrefW hall
          dsimp only at hOut
          rw [hPrefLen] at hOut
          rcases hOut c hc with hinit | hnew
          · rw [List.mem_singleton] at hinit
            subst hinit
            have hw'Ge : nBits.length + 1 ≤ w'.length := by
              rw [hw'Len, nBits'_length]
              simp
            have hGetN : w'[nBits.length]?.getD false = false := by
              have hApp := outerBits_append w cs (w ++ [false])
              dsimp only [w']
              rw [hApp, List.getElem?_append_left (by omega)]
              exact hPrefN
            refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
            dsimp only
            rw [hGetN]
            rfl
          · rcases hnew with ⟨h1, h2, h3, hs⟩
            exact ⟨hw'Len ▸ h1, hw'Len ▸ h2, hw'Len ▸ h3, hs⟩
        · rintro ⟨w', hw', hsat'⟩
          have hw'Ge : nBits.length + 1 ≤ w'.length := by
            rw [hw', nBits'_length]
            simp
          let w : List Bool := w'.take nBits.length
          have hwLen : w.length = nBits.length := by
            simp only [w, List.length_take]
            omega
          have hInitMem : ((false, nBits.length), (false, nBits.length), (false, nBits.length)) ∈
              (cs.foldl
                (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (cl : List (Bool × ℕ)) =>
                  let r := cl.foldl
                    (fun (a : (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (l : Bool × ℕ) =>
                      ((a.1.2, a.1.2 + 1), a.2 ++ [((false, a.1.2), (true, a.1.1), l)]))
                    ((nBits.length, st.1), st.2)
                  (r.1.2, r.2 ++ [((true, r.1.1), (true, r.1.1), (true, r.1.1))]))
                (nBits.length + 1, [((false, nBits.length), (false, nBits.length), (false, nBits.length))])).2 :=
            outer_subset nBits.length cs (nBits.length + 1) _ _ (List.mem_singleton.mpr rfl)
          have hInitSat := (hsat' _ hInitMem).2.2.2
          dsimp only at hInitSat
          have hNFalse : w'[nBits.length]?.getD false = false := by
            cases hwn : w'[nBits.length]?.getD false <;> simp [hwn] at hInitSat ⊢
          have hBwd := outer_bwd nBits.length cs (nBits.length + 1) _ w' hNFalse
            (fun c hc => (hsat' c hc).2.2.2)
          refine ⟨w, hwLen, fun cl hcl => ⟨hbounds cl hcl, ?_⟩⟩
          obtain ⟨l, hlMem, hlSat⟩ := hBwd cl hcl
          have hlLt : l.2 < nBits.length := hbounds cl hcl l hlMem
          have hGetEq : w[l.2]?.getD false = w'[l.2]?.getD false := by
            have hw1 : l.2 < w.length := by omega
            have hw2 : l.2 < w'.length := by omega
            rw [List.getElem?_eq_getElem hw1, List.getElem?_eq_getElem hw2]
            simp [w]
          exact ⟨l, hlMem, by rw [hGetEq]; exact hlSat⟩
      · have hfalse : cs.all (fun cl => cl.all (fun l => decide (l.2 < nBits.length))) = false :=
          Bool.eq_false_iff.mpr hvalid
        simp only [hd, hfalse, Bool.false_eq_true, ↓reduceIte, undelimit]
        rw [decide_eq_false_iff_not]
        rintro ⟨w, _, hall⟩
        apply hvalid
        rw [List.all_eq_true]
        intro cl hcl
        rw [List.all_eq_true]
        intro l hl
        exact decide_eq_true_eq.mpr ((hall cl hcl).1 l hl)

end OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1
