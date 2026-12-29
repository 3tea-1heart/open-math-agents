import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1

-- Credit: @Zauberio

/-!
# Schaefer's Reduction: `Positive 1-in-3-SAT ≤_p NAE-3-SAT` (`R18...H2.R1.H2`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1.H2` (`NAE-3-SAT ∉ P`)
to `Positive 1-in-3-SAT ∉ P` (Schaefer's 1978 Dichotomy Theorem; Garey–Johnson `[LO4]`), the
monotone NP-complete problem asking whether a list of positive 3-clauses `(u, v, w)` over `n ≥ 1`
variables admits a truth assignment making *exactly one* variable in every clause `true`.

## Gadget Construction

Given a valid `Positive 1-in-3-SAT` instance `(n, cs)` with `0 < n` and all variable indices `< n`,
we build a `NAE-3-SAT` instance on `n + 1 + cs.length` variables:

* Original variables `0, ..., n - 1`;
* A single global reference variable `z = n` (w.l.o.g. assigned `false`, since `NAE-3-SAT` is
  invariant under global bit-complementation `a ↦ !a`);
* One fresh splitting variable `t_j = n + 1 + j` per clause `c_j = (u, v, w)`.

Each clause `c_j = (u, v, w)` emits 5 `NAE-3-SAT` clauses:
1. `NAE(u, v, t_j)` and `NAE(¬t_j, w, z)` — enforcing `u ∨ v ∨ w` (at least one `true`, since
   `u = v = w = false` with `z = false` forces `t_j = true` then `¬t_j = false`, contradiction);
2. `NAE(¬u, ¬v, z)`, `NAE(¬u, ¬w, z)`, `NAE(¬v, ¬w, z)` — enforcing pairwise mutual exclusion
   `¬(u ∧ v) ∧ ¬(u ∧ w) ∧ ¬(v ∧ w)` (at most one `true`).

Forward completeness assigns `A(i) = a(i)` (`i < n`), `A(z) = false`, and `A(t_j) = a(w)`;
soundness normalizes any NAE assignment `A` by `a(i) := (A(i) != A(z))`.

## Hypotheses

* **`H1`** (provable): precomposing any polynomial-time decider `D` with the `Positive 1-in-3-SAT
  ≤_p NAE-3-SAT` compiler preserves `ComplexityTheory.IsPolyTime`.
* **`H2`** (open core, `Positive 1-in-3-SAT ∉ P`): no polynomial-time algorithm decides whether a
  positive 3-CNF formula with `n ≥ 1` variables admits a 1-in-3 truth assignment.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding

/-- Precomposing any polynomial-time decider `D` with Schaefer's `Positive 1-in-3-SAT ≤_p NAE-3-SAT`
compiler preserves `ComplexityTheory.IsPolyTime`. -/
def H1 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool =>
      D (match undelimit x with
        | none => []
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (ℕ × ℕ × ℕ))) with
          | none => []
          | some cs =>
            let n := nBits.length
            if decide (0 < n) && cs.all (fun c =>
                decide (c.1 < n) && decide (c.2.1 < n) && decide (c.2.2 < n)) then
              let vBits := false :: nBits ++ cs.map (fun _ => false)
              let outCs := (cs.foldl
                (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (c : ℕ × ℕ × ℕ) =>
                  (st.1 + 1, st.2 ++
                    [((true, c.1), (true, c.2.1), (true, st.1)),
                     ((false, st.1), (true, c.2.2), (true, n)),
                     ((false, c.1), (false, c.2.1), (true, n)),
                     ((false, c.1), (false, c.2.2), (true, n)),
                     ((false, c.2.1), (false, c.2.2), (true, n))]))
                (n + 1, [])).2
              delimit vBits ++ bitEncode outCs
            else []))

/-- `Positive 1-in-3-SAT ∉ P`: no polynomial-time algorithm decides whether a list of positive
3-clauses over `n ≥ 1` variables admits a truth assignment making exactly one literal `true` in
every clause. -/
def H2 : Prop :=
  ¬ IsPolyTime (fun x : List Bool =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ × ℕ))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ c ∈ cs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n) ∧
          ∃ a : Fin n → Bool, ∀ c ∈ cs,
            ∀ (h1 : c.1 < n) (h2 : c.2.1 < n) (h3 : c.2.2 < n),
              let b1 := a ⟨c.1, h1⟩
              let b2 := a ⟨c.2.1, h2⟩
              let b3 := a ⟨c.2.2, h3⟩
              (b1 = true ∧ b2 = false ∧ b3 = false) ∨
              (b1 = false ∧ b2 = true ∧ b3 = false) ∨
              (b1 = false ∧ b2 = false ∧ b3 = true))
          (Classical.propDecidable _))

theorem outFold_mem (n : ℕ) (cs : List (ℕ × ℕ × ℕ)) (base : ℕ)
    (acc : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let r := (cs.foldl
      (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (c : ℕ × ℕ × ℕ) =>
        (st.1 + 1, st.2 ++
          [((true, c.1), (true, c.2.1), (true, st.1)),
           ((false, st.1), (true, c.2.2), (true, n)),
           ((false, c.1), (false, c.2.1), (true, n)),
           ((false, c.1), (false, c.2.2), (true, n)),
           ((false, c.2.1), (false, c.2.2), (true, n))]))
      (base, acc)).2
    ∀ cl, cl ∈ r ↔ cl ∈ acc ∨ ∃ (j : ℕ) (hj : j < cs.length),
      let t := base + j
      let c := cs[j]
      cl = ((true, c.1), (true, c.2.1), (true, t)) ∨
      cl = ((false, t), (true, c.2.2), (true, n)) ∨
      cl = ((false, c.1), (false, c.2.1), (true, n)) ∨
      cl = ((false, c.1), (false, c.2.2), (true, n)) ∨
      cl = ((false, c.2.1), (false, c.2.2), (true, n)) := by
  induction cs generalizing base acc with
  | nil => dsimp only; intro cl; simp
  | cons c rest ih =>
    dsimp only
    intro cl
    rw [List.foldl_cons]
    have hih := ih (base + 1) (acc ++
      [((true, c.1), (true, c.2.1), (true, base)),
       ((false, base), (true, c.2.2), (true, n)),
       ((false, c.1), (false, c.2.1), (true, n)),
       ((false, c.1), (false, c.2.2), (true, n)),
       ((false, c.2.1), (false, c.2.2), (true, n))]) cl
    dsimp only at hih
    rw [hih]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((ha | hcur) | ⟨k, hk, hke⟩)
      · exact Or.inl ha
      · refine Or.inr ⟨0, by simp, ?_⟩
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hcur
      · refine Or.inr ⟨k + 1, by simp [hk], ?_⟩
        have hb : base + (k + 1) = base + 1 + k := by omega
        simpa only [hb, List.getElem_cons_succ] using hke
    · rintro (ha | ⟨j, hj, hje⟩)
      · exact Or.inl (Or.inl ha)
      · cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero] at hje
          exact Or.inl (Or.inr hje)
        | succ k =>
          have hk : k < rest.length := by simpa using hj
          have hb : base + (k + 1) = base + 1 + k := by omega
          simp only [hb, List.getElem_cons_succ] at hje
          exact Or.inr ⟨k, hk, hje⟩

theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hComp h1in3 hNAE
  unfold H1 at hComp
  unfold H2 at h1in3
  apply h1in3
  have hRun := hComp _ hNAE
  convert hRun using 1
  funext x
  cases hu : undelimit x with
  | none =>
    simp [undelimit]
  | some p =>
    rcases p with ⟨nBits, rest⟩
    dsimp only
    cases hd : (bitDecode rest : Option (List (ℕ × ℕ × ℕ))) with
    | none =>
      simp [undelimit]
    | some cs =>
      dsimp only
      by_cases hvalid :
          (decide (0 < nBits.length) && cs.all (fun c =>
            decide (c.1 < nBits.length) && decide (c.2.1 < nBits.length) &&
            decide (c.2.2 < nBits.length))) = true
      · have hval' := hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
        rcases hval' with ⟨hnPos, hbounds'⟩
        have hbounds : ∀ c ∈ cs,
            c.1 < nBits.length ∧ c.2.1 < nBits.length ∧ c.2.2 < nBits.length := by
          intro c hc
          have hb := hbounds' c hc
          exact ⟨hb.1.1, hb.1.2, hb.2⟩
        simp only [hvalid, ↓reduceIte]
        rw [undelimit_delimit]
        dsimp only
        rw [bitDecode_bitEncode]
        dsimp only
        let n := nBits.length
        let vBits := false :: nBits ++ cs.map (fun _ => false)
        let outCs := (cs.foldl
          (fun (st : ℕ × List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (c : ℕ × ℕ × ℕ) =>
            (st.1 + 1, st.2 ++
              [((true, c.1), (true, c.2.1), (true, st.1)),
               ((false, st.1), (true, c.2.2), (true, n)),
               ((false, c.1), (false, c.2.1), (true, n)),
               ((false, c.1), (false, c.2.2), (true, n)),
               ((false, c.2.1), (false, c.2.2), (true, n))]))
          (n + 1, [])).2
        have hVLen : vBits.length = n + 1 + cs.length := by
          simp only [vBits, List.length_cons, List.length_append, List.length_map, n]
        have hOutBounds : ∀ cl ∈ outCs,
            cl.1.2 < vBits.length ∧ cl.2.1.2 < vBits.length ∧ cl.2.2.2 < vBits.length := by
          intro cl hcl
          have hm := (outFold_mem n cs (n + 1) [] cl).mp hcl
          simp only [List.not_mem_nil, false_or] at hm
          rcases hm with ⟨j, hj, hje⟩
          have hcb := hbounds cs[j] (List.getElem_mem hj)
          rcases hje with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨_, _, a, ha⟩
          refine ⟨by rw [hVLen]; omega, hOutBounds, ?_⟩
          let A : Fin (n + 1 + cs.length) → Bool := fun v =>
            if hv : v.val < n then a ⟨v.val, hv⟩
            else if hz : v.val = n then false
            else
              let j := v.val - (n + 1)
              have hj : j < cs.length := by omega
              have hcb := hbounds cs[j] (List.getElem_mem hj)
              a ⟨cs[j].2.2, hcb.2.2⟩
          have hA_var : ∀ (i : ℕ) (hi : i < n) (h : i < n + 1 + cs.length),
              A ⟨i, h⟩ = a ⟨i, hi⟩ := by
            intro i hi h
            simp only [A, hi, ↓reduceDIte]
          have hA_z : ∀ (h : n < n + 1 + cs.length), A ⟨n, h⟩ = false := by
            intro h
            have hne : ¬ (n < n) := by omega
            simp only [A, hne, ↓reduceDIte]
          have hA_t : ∀ (j : ℕ) (hj : j < cs.length) (h : n + 1 + j < n + 1 + cs.length),
              A ⟨n + 1 + j, h⟩ = a ⟨cs[j].2.2, (hbounds cs[j] (List.getElem_mem hj)).2.2⟩ := by
            intro j hj h
            have h1 : ¬ (n + 1 + j < n) := by omega
            have h2 : n + 1 + j ≠ n := by omega
            have hsub : n + 1 + j - (n + 1) = j := by omega
            dsimp only [A]
            simp only [h1, h2, ↓reduceDIte, hsub]
          refine ⟨fun v => A ⟨v.val, by rw [← hVLen]; exact v.isLt⟩, fun cl hcl h1 h2 h3 => ?_⟩
          have h1' : cl.1.2 < n + 1 + cs.length := by rw [← hVLen]; exact h1
          have h2' : cl.2.1.2 < n + 1 + cs.length := by rw [← hVLen]; exact h2
          have h3' : cl.2.2.2 < n + 1 + cs.length := by rw [← hVLen]; exact h3
          change ¬ ((A ⟨cl.1.2, h1'⟩ == cl.1.1) = (A ⟨cl.2.1.2, h2'⟩ == cl.2.1.1) ∧
                    (A ⟨cl.2.1.2, h2'⟩ == cl.2.1.1) = (A ⟨cl.2.2.2, h3'⟩ == cl.2.2.1))
          have hm := (outFold_mem n cs (n + 1) [] cl).mp hcl
          simp only [List.not_mem_nil, false_or] at hm
          rcases hm with ⟨j, hj, hje⟩
          have hcb := hbounds cs[j] (List.getElem_mem hj)
          have hsat := ha cs[j] (List.getElem_mem hj) hcb.1 hcb.2.1 hcb.2.2
          rcases hje with rfl | rfl | rfl | rfl | rfl
          · dsimp only
            rw [hA_var cs[j].1 hcb.1 h1', hA_var cs[j].2.1 hcb.2.1 h2', hA_t j hj h3']
            rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
              (simp only [hb1, hb2, hb3]; decide)
          · dsimp only
            rw [hA_t j hj h1', hA_var cs[j].2.2 hcb.2.2 h2', hA_z h3']
            rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
              (simp only [hb1, hb2, hb3]; decide)
          · dsimp only
            rw [hA_var cs[j].1 hcb.1 h1', hA_var cs[j].2.1 hcb.2.1 h2', hA_z h3']
            rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
              (simp only [hb1, hb2, hb3]; decide)
          · dsimp only
            rw [hA_var cs[j].1 hcb.1 h1', hA_var cs[j].2.2 hcb.2.2 h2', hA_z h3']
            rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
              (simp only [hb1, hb2, hb3]; decide)
          · dsimp only
            rw [hA_var cs[j].2.1 hcb.2.1 h1', hA_var cs[j].2.2 hcb.2.2 h2', hA_z h3']
            rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
              (simp only [hb1, hb2, hb3]; decide)
        · rintro ⟨_, _, A0, hA0⟩
          refine ⟨hnPos, hbounds, ?_⟩
          let A : Fin (n + 1 + cs.length) → Bool := fun v =>
            A0 ⟨v.val, by rw [hVLen]; exact v.isLt⟩
          have hA : ∀ cl ∈ outCs,
              ∀ (h1 : cl.1.2 < n + 1 + cs.length) (h2 : cl.2.1.2 < n + 1 + cs.length)
                (h3 : cl.2.2.2 < n + 1 + cs.length),
                ¬ ((A ⟨cl.1.2, h1⟩ == cl.1.1) = (A ⟨cl.2.1.2, h2⟩ == cl.2.1.1) ∧
                   (A ⟨cl.2.1.2, h2⟩ == cl.2.1.1) = (A ⟨cl.2.2.2, h3⟩ == cl.2.2.1)) :=
            fun cl hcl h1 h2 h3 =>
              hA0 cl hcl (by rw [hVLen]; exact h1) (by rw [hVLen]; exact h2) (by rw [hVLen]; exact h3)
          let zVal : Bool := A ⟨n, by omega⟩
          let a : Fin n → Bool := fun i => (A ⟨i.val, by omega⟩ != zVal)
          refine ⟨a, fun c hc h1 h2 h3 => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          have hcm : ∀ cl,
              (cl = ((true, cs[j].1), (true, cs[j].2.1), (true, n + 1 + j)) ∨
               cl = ((false, n + 1 + j), (true, cs[j].2.2), (true, n)) ∨
               cl = ((false, cs[j].1), (false, cs[j].2.1), (true, n)) ∨
               cl = ((false, cs[j].1), (false, cs[j].2.2), (true, n)) ∨
               cl = ((false, cs[j].2.1), (false, cs[j].2.2), (true, n))) →
              cl ∈ outCs :=
            fun cl h => (outFold_mem n cs (n + 1) [] cl).mpr (Or.inr ⟨j, hj, h⟩)
          have hc1 := hA _ (hcm _ (Or.inl rfl)) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          have hc2 := hA _ (hcm _ (Or.inr (Or.inl rfl))) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          have hc3 := hA _ (hcm _ (Or.inr (Or.inr (Or.inl rfl)))) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          have hc4 := hA _ (hcm _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          have hc5 := hA _ (hcm _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          dsimp only [a, zVal] at hc1 hc2 hc3 hc4 hc5 ⊢
          have hBool : ∀ au av aw az atv : Bool,
              ¬((au == true) = (av == true) ∧ (av == true) = (atv == true)) →
              ¬((atv == false) = (aw == true) ∧ (aw == true) = (az == true)) →
              ¬((au == false) = (av == false) ∧ (av == false) = (az == true)) →
              ¬((au == false) = (aw == false) ∧ (aw == false) = (az == true)) →
              ¬((av == false) = (aw == false) ∧ (aw == false) = (az == true)) →
              ((au != az) = true ∧ (av != az) = false ∧ (aw != az) = false) ∨
              ((au != az) = false ∧ (av != az) = true ∧ (aw != az) = false) ∨
              ((au != az) = false ∧ (av != az) = false ∧ (aw != az) = true) := by
            decide
          exact hBool (A ⟨cs[j].1, by omega⟩) (A ⟨cs[j].2.1, by omega⟩) (A ⟨cs[j].2.2, by omega⟩)
            (A ⟨n, by omega⟩) (A ⟨n + 1 + j, by omega⟩) hc1 hc2 hc3 hc4 hc5
      · have hfalse : (decide (0 < nBits.length) && cs.all (fun c =>
            decide (c.1 < nBits.length) && decide (c.2.1 < nBits.length) &&
            decide (c.2.2 < nBits.length))) = false :=
          Bool.eq_false_iff.mpr hvalid
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, undelimit]
        rw [decide_eq_false_iff_not]
        rintro ⟨hnPos, hbounds, _⟩
        apply hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hnPos, fun c hc => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hbounds c hc
        simp [h1, h2, h3]

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
