import OMAReductions.R_tau_conjecture_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Subtraction-free dual-rail compilation of straight-line programs

Proves `OMA.R_tau_conjecture_R1_H2_R1.H1`: every valid straight-line program `p` using
`+`, `-`, `*` compiles into a subtraction-free valid program `q` of length at most
`6 * p.length + 2` representing each wire `f` (with optional sign flip on `x`) as a
difference `g - h` of two wires of `q`.
-/

namespace TauConjectureR1H2R1H1

open Polynomial OMA.S_tau_conjecture

private lemma run_append_single (p : List Instr) (ins : Instr) :
    run (p ++ [ins]) = run p ++ [ins.eval (run p)] := by
  simp [run, List.foldl_append]

private lemma length_run (p : List Instr) : (run p).length = p.length + 2 := by
  induction p using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton p ins ih =>
    rw [run_append_single, List.length_append, List.length_append]
    simp [ih]

private lemma getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma getD_mem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem l i d hi]
  exact List.getElem_mem hi

private lemma getD_append_left {α : Type*} (l r : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  rw [getD_eq_getElem (l ++ r) i d (by rw [List.length_append]; omega),
      getD_eq_getElem l i d hi, List.getElem_append_left hi]

private lemma getD_append_single_self {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [getD_eq_getElem (l ++ [x]) l.length d (by simp), List.getElem_append_right (le_refl _)]
  simp

private lemma valid_append_single {q : List Instr} {ins : Instr}
    (hq : Valid q) (hi : ins.i < q.length + 2) (hj : ins.j < q.length + 2) :
    Valid (q ++ [ins]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < q.length
  · rw [List.getElem_append_left hlt]
    exact hq k hlt
  · have hk_eq : k = q.length := by omega
    subst hk_eq
    rw [List.getElem_append_right (le_refl _)]
    simpa using And.intro hi hj

private lemma valid_prefix_and_last {p : List Instr} {ins : Instr}
    (hp : Valid (p ++ [ins])) :
    Valid p ∧ ins.i < p.length + 2 ∧ ins.j < p.length + 2 := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have h := hp k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at h
  · have h := hp p.length (by simp)
    rw [List.getElem_append_right (le_refl _)] at h
    simpa using h.1
  · have h := hp p.length (by simp)
    rw [List.getElem_append_right (le_refl _)] at h
    simpa using h.2

private lemma compile_aux (flip : Bool) :
    ∀ p : List Instr, Valid p →
      ∃ (q : List Instr) (pos neg : ℕ → ℕ),
        Valid q ∧ (∀ a ∈ q, a.op ≠ .sub) ∧ q.length ≤ 6 * p.length + 2 ∧
        ∀ r < p.length + 2,
          pos r < q.length + 2 ∧ neg r < q.length + 2 ∧
          ∀ x : ℤ,
            eval x ((run q).getD (pos r) 0) - eval x ((run q).getD (neg r) 0) =
              eval (if flip then -x else x) ((run p).getD r 0) := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro _
    let q0 : List Instr := [⟨.add, 0, 0⟩, ⟨.add, 1, 0⟩]
    refine ⟨q0,
      fun r => if r = 0 then 2 else if flip then 0 else 3,
      fun r => if r = 0 then 0 else if flip then 3 else 0,
      ?_, ?_, ?_, ?_⟩
    · intro k hk
      simp only [q0, List.length_cons, List.length_nil] at hk
      rcases k with _ | _ | k
      · simp [q0]
      · simp [q0]
      · omega
    · intro a ha
      simp only [q0, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    · simp [q0]
    · intro r hr
      simp only [List.length_nil, zero_add] at hr
      have hrun_q0 : run q0 = [1, X, 1 + 1, X + 1] := by
        simp [q0, run, Instr.eval, List.getD]
      have hrun_nil : run [] = [1, X] := rfl
      rcases r with _ | _ | r
      · refine ⟨by simp [q0], by simp [q0], fun x => ?_⟩
        rw [hrun_q0, hrun_nil]
        simp [List.getD]
      · cases flip <;> refine ⟨by simp [q0], by simp [q0], fun x => ?_⟩ <;>
        · rw [hrun_q0, hrun_nil]
          simp [List.getD]
      · omega
  | append_singleton p ins ih =>
    intro hp_all
    obtain ⟨hp, hi_lt, hj_lt⟩ := valid_prefix_and_last hp_all
    obtain ⟨q, pos, neg, hq, hmono, hlen, hrep⟩ := ih hp
    obtain ⟨hpi, hni, heqi⟩ := hrep ins.i hi_lt
    obtain ⟨hpj, hnj, heqj⟩ := hrep ins.j hj_lt
    set L := q.length with hL_def
    have hrun_q_len : (run q).length = L + 2 := length_run q
    have hrun_p_len : (run p).length = p.length + 2 := length_run p
    let a := pos ins.i
    let b := neg ins.i
    let c := pos ins.j
    let d := neg ins.j
    cases hop : ins.op with
    | add =>
      let ins1 : Instr := ⟨.add, a, c⟩
      let ins2 : Instr := ⟨.add, b, d⟩
      let q1 := q ++ [ins1]
      let q2 := q1 ++ [ins2]
      have hq1_len : q1.length = L + 1 := by simp [q1, L]
      have hq2_len : q2.length = L + 2 := by simp [q2, hq1_len]
      have hq1_val : Valid q1 := valid_append_single hq hpi hpj
      have hq2_val : Valid q2 := valid_append_single hq1_val
        (by dsimp only [ins2, b]; rw [hq1_len]; omega)
        (by dsimp only [ins2, d]; rw [hq1_len]; omega)
      have hrun_q1 : run q1 = run q ++ [ins1.eval (run q)] := run_append_single q ins1
      have hrun_q2 : run q2 = run q1 ++ [ins2.eval (run q1)] := run_append_single q1 ins2
      have hget_q1_old : ∀ idx < L + 2, (run q1).getD idx 0 = (run q).getD idx 0 := by
        intro idx hidx
        rw [hrun_q1, getD_append_left (run q) _ idx 0 (by rw [hrun_q_len]; exact hidx)]
      have hget_q2_old : ∀ idx < L + 2, (run q2).getD idx 0 = (run q).getD idx 0 := by
        intro idx hidx
        rw [hrun_q2, getD_append_left (run q1) _ idx 0 (by rw [length_run, hq1_len]; omega)]
        exact hget_q1_old idx hidx
      have hval1 : (run q2).getD (L + 2) 0 = (run q).getD a 0 + (run q).getD c 0 := by
        rw [hrun_q2, getD_append_left (run q1) _ (L + 2) 0 (by rw [length_run, hq1_len]; omega),
            hrun_q1, ← hrun_q_len, getD_append_single_self]
        rfl
      have hval2 : (run q2).getD (L + 3) 0 = (run q).getD b 0 + (run q).getD d 0 := by
        rw [hrun_q2, show L + 3 = (run q1).length by rw [length_run, hq1_len], getD_append_single_self]
        simp only [Instr.eval, ins2]
        rw [hget_q1_old b hni, hget_q1_old d hnj]
      refine ⟨q2,
        fun r => if r = p.length + 2 then L + 2 else pos r,
        fun r => if r = p.length + 2 then L + 3 else neg r,
        hq2_val, ?_, ?_, ?_⟩
      · intro u hu
        simp only [q2, q1, List.mem_append, List.mem_singleton] at hu
        rcases hu with (hu | rfl) | rfl
        · exact hmono u hu
        · simp [ins1]
        · simp [ins2]
      · rw [hq2_len, List.length_append, List.length_singleton]; omega
      · intro r hr
        rw [List.length_append, List.length_singleton] at hr
        by_cases hlast : r = p.length + 2
        · subst hlast
          refine ⟨by rw [hq2_len]; simp, by rw [hq2_len]; simp, fun x => ?_⟩
          simp only [↓reduceIte, hval1, hval2, eval_add]
          rw [run_append_single, ← hrun_p_len, getD_append_single_self]
          simp only [Instr.eval, hop, eval_add]
          have h1 := heqi x
          have h2 := heqj x
          dsimp only [a, b, c, d]
          omega
        · have hr' : r < p.length + 2 := by omega
          obtain ⟨hpr, hnr, heqr⟩ := hrep r hr'
          refine ⟨by rw [hq2_len]; simp [hlast]; omega,
                  by rw [hq2_len]; simp [hlast]; omega, fun x => ?_⟩
          simp only [if_neg hlast]
          rw [hget_q2_old (pos r) hpr, hget_q2_old (neg r) hnr,
              run_append_single, getD_append_left (run p) _ r 0 (by rw [hrun_p_len]; exact hr')]
          exact heqr x
    | sub =>
      let ins1 : Instr := ⟨.add, a, d⟩
      let ins2 : Instr := ⟨.add, b, c⟩
      let q1 := q ++ [ins1]
      let q2 := q1 ++ [ins2]
      have hq1_len : q1.length = L + 1 := by simp [q1, L]
      have hq2_len : q2.length = L + 2 := by simp [q2, hq1_len]
      have hq1_val : Valid q1 := valid_append_single hq hpi hnj
      have hq2_val : Valid q2 := valid_append_single hq1_val
        (by dsimp only [ins2, b]; rw [hq1_len]; omega)
        (by dsimp only [ins2, c]; rw [hq1_len]; omega)
      have hrun_q1 : run q1 = run q ++ [ins1.eval (run q)] := run_append_single q ins1
      have hrun_q2 : run q2 = run q1 ++ [ins2.eval (run q1)] := run_append_single q1 ins2
      have hget_q1_old : ∀ idx < L + 2, (run q1).getD idx 0 = (run q).getD idx 0 := by
        intro idx hidx
        rw [hrun_q1, getD_append_left (run q) _ idx 0 (by rw [hrun_q_len]; exact hidx)]
      have hget_q2_old : ∀ idx < L + 2, (run q2).getD idx 0 = (run q).getD idx 0 := by
        intro idx hidx
        rw [hrun_q2, getD_append_left (run q1) _ idx 0 (by rw [length_run, hq1_len]; omega)]
        exact hget_q1_old idx hidx
      have hval1 : (run q2).getD (L + 2) 0 = (run q).getD a 0 + (run q).getD d 0 := by
        rw [hrun_q2, getD_append_left (run q1) _ (L + 2) 0 (by rw [length_run, hq1_len]; omega),
            hrun_q1, ← hrun_q_len, getD_append_single_self]
        rfl
      have hval2 : (run q2).getD (L + 3) 0 = (run q).getD b 0 + (run q).getD c 0 := by
        rw [hrun_q2, show L + 3 = (run q1).length by rw [length_run, hq1_len], getD_append_single_self]
        simp only [Instr.eval, ins2]
        rw [hget_q1_old b hni, hget_q1_old c hpj]
      refine ⟨q2,
        fun r => if r = p.length + 2 then L + 2 else pos r,
        fun r => if r = p.length + 2 then L + 3 else neg r,
        hq2_val, ?_, ?_, ?_⟩
      · intro u hu
        simp only [q2, q1, List.mem_append, List.mem_singleton] at hu
        rcases hu with (hu | rfl) | rfl
        · exact hmono u hu
        · simp [ins1]
        · simp [ins2]
      · rw [hq2_len, List.length_append, List.length_singleton]; omega
      · intro r hr
        rw [List.length_append, List.length_singleton] at hr
        by_cases hlast : r = p.length + 2
        · subst hlast
          refine ⟨by rw [hq2_len]; simp, by rw [hq2_len]; simp, fun x => ?_⟩
          simp only [↓reduceIte, hval1, hval2, eval_add]
          rw [run_append_single, ← hrun_p_len, getD_append_single_self]
          simp only [Instr.eval, hop, eval_sub]
          have h1 := heqi x
          have h2 := heqj x
          dsimp only [a, b, c, d]
          omega
        · have hr' : r < p.length + 2 := by omega
          obtain ⟨hpr, hnr, heqr⟩ := hrep r hr'
          refine ⟨by rw [hq2_len]; simp [hlast]; omega,
                  by rw [hq2_len]; simp [hlast]; omega, fun x => ?_⟩
          simp only [if_neg hlast]
          rw [hget_q2_old (pos r) hpr, hget_q2_old (neg r) hnr,
              run_append_single, getD_append_left (run p) _ r 0 (by rw [hrun_p_len]; exact hr')]
          exact heqr x
    | mul =>
      let ins1 : Instr := ⟨.mul, a, c⟩
      let ins2 : Instr := ⟨.mul, b, d⟩
      let ins3 : Instr := ⟨.add, L + 2, L + 3⟩
      let ins4 : Instr := ⟨.mul, a, d⟩
      let ins5 : Instr := ⟨.mul, b, c⟩
      let ins6 : Instr := ⟨.add, L + 5, L + 6⟩
      let q1 := q ++ [ins1]
      let q2 := q1 ++ [ins2]
      let q3 := q2 ++ [ins3]
      let q4 := q3 ++ [ins4]
      let q5 := q4 ++ [ins5]
      let q6 := q5 ++ [ins6]
      have hq1_len : q1.length = L + 1 := by simp [q1, L]
      have hq2_len : q2.length = L + 2 := by simp [q2, hq1_len]
      have hq3_len : q3.length = L + 3 := by simp [q3, hq2_len]
      have hq4_len : q4.length = L + 4 := by simp [q4, hq3_len]
      have hq5_len : q5.length = L + 5 := by simp [q5, hq4_len]
      have hq6_len : q6.length = L + 6 := by simp [q6, hq5_len]
      have hq1_val : Valid q1 := valid_append_single hq hpi hpj
      have hq2_val : Valid q2 := valid_append_single hq1_val
        (by dsimp only [ins2, b]; rw [hq1_len]; omega)
        (by dsimp only [ins2, d]; rw [hq1_len]; omega)
      have hq3_val : Valid q3 := valid_append_single hq2_val
        (by dsimp only [ins3]; rw [hq2_len]; omega)
        (by dsimp only [ins3]; rw [hq2_len]; omega)
      have hq4_val : Valid q4 := valid_append_single hq3_val
        (by dsimp only [ins4, a]; rw [hq3_len]; omega)
        (by dsimp only [ins4, d]; rw [hq3_len]; omega)
      have hq5_val : Valid q5 := valid_append_single hq4_val
        (by dsimp only [ins5, b]; rw [hq4_len]; omega)
        (by dsimp only [ins5, c]; rw [hq4_len]; omega)
      have hq6_val : Valid q6 := valid_append_single hq5_val
        (by dsimp only [ins6]; rw [hq5_len]; omega)
        (by dsimp only [ins6]; rw [hq5_len]; omega)
      have hrun_q1 : run q1 = run q ++ [ins1.eval (run q)] := run_append_single q ins1
      have hrun_q2 : run q2 = run q1 ++ [ins2.eval (run q1)] := run_append_single q1 ins2
      have hrun_q3 : run q3 = run q2 ++ [ins3.eval (run q2)] := run_append_single q2 ins3
      have hrun_q4 : run q4 = run q3 ++ [ins4.eval (run q3)] := run_append_single q3 ins4
      have hrun_q5 : run q5 = run q4 ++ [ins5.eval (run q4)] := run_append_single q4 ins5
      have hrun_q6 : run q6 = run q5 ++ [ins6.eval (run q5)] := run_append_single q5 ins6
      have hg1 : ∀ idx < L + 2, (run q1).getD idx 0 = (run q).getD idx 0 := fun idx h => by
        rw [hrun_q1, getD_append_left (run q) _ idx 0 (by rw [hrun_q_len]; exact h)]
      have hg2 : ∀ idx < L + 3, (run q2).getD idx 0 = (run q1).getD idx 0 := fun idx h => by
        rw [hrun_q2, getD_append_left (run q1) _ idx 0 (by rw [length_run, hq1_len]; exact h)]
      have hg3 : ∀ idx < L + 4, (run q3).getD idx 0 = (run q2).getD idx 0 := fun idx h => by
        rw [hrun_q3, getD_append_left (run q2) _ idx 0 (by rw [length_run, hq2_len]; exact h)]
      have hg4 : ∀ idx < L + 5, (run q4).getD idx 0 = (run q3).getD idx 0 := fun idx h => by
        rw [hrun_q4, getD_append_left (run q3) _ idx 0 (by rw [length_run, hq3_len]; exact h)]
      have hg5 : ∀ idx < L + 6, (run q5).getD idx 0 = (run q4).getD idx 0 := fun idx h => by
        rw [hrun_q5, getD_append_left (run q4) _ idx 0 (by rw [length_run, hq4_len]; exact h)]
      have hg6 : ∀ idx < L + 7, (run q6).getD idx 0 = (run q5).getD idx 0 := fun idx h => by
        rw [hrun_q6, getD_append_left (run q5) _ idx 0 (by rw [length_run, hq5_len]; exact h)]
      have hget_q6_old : ∀ idx < L + 2, (run q6).getD idx 0 = (run q).getD idx 0 := fun idx h => by
        rw [hg6 idx (by omega), hg5 idx (by omega), hg4 idx (by omega),
            hg3 idx (by omega), hg2 idx (by omega), hg1 idx h]
      have hv1 : (run q1).getD (L + 2) 0 = (run q).getD a 0 * (run q).getD c 0 := by
        rw [hrun_q1, ← hrun_q_len, getD_append_single_self]; rfl
      have hv2 : (run q2).getD (L + 3) 0 = (run q).getD b 0 * (run q).getD d 0 := by
        rw [hrun_q2, show L + 3 = (run q1).length by rw [length_run, hq1_len], getD_append_single_self]
        simp only [Instr.eval, ins2]
        rw [hg1 b hni, hg1 d hnj]
      have hv3 : (run q3).getD (L + 4) 0 =
          (run q).getD a 0 * (run q).getD c 0 + (run q).getD b 0 * (run q).getD d 0 := by
        rw [hrun_q3, show L + 4 = (run q2).length by rw [length_run, hq2_len], getD_append_single_self]
        simp only [Instr.eval, ins3]
        rw [hg2 (L + 2) (by omega), hv1, hv2]
      have hv4 : (run q4).getD (L + 5) 0 = (run q).getD a 0 * (run q).getD d 0 := by
        rw [hrun_q4, show L + 5 = (run q3).length by rw [length_run, hq3_len], getD_append_single_self]
        simp only [Instr.eval, ins4]
        rw [hg3 a (by omega), hg2 a (by omega), hg1 a hpi,
            hg3 d (by omega), hg2 d (by omega), hg1 d hnj]
      have hv5 : (run q5).getD (L + 6) 0 = (run q).getD b 0 * (run q).getD c 0 := by
        rw [hrun_q5, show L + 6 = (run q4).length by rw [length_run, hq4_len], getD_append_single_self]
        simp only [Instr.eval, ins5]
        rw [hg4 b (by omega), hg3 b (by omega), hg2 b (by omega), hg1 b hni,
            hg4 c (by omega), hg3 c (by omega), hg2 c (by omega), hg1 c hpj]
      have hv6 : (run q6).getD (L + 7) 0 =
          (run q).getD a 0 * (run q).getD d 0 + (run q).getD b 0 * (run q).getD c 0 := by
        rw [hrun_q6, show L + 7 = (run q5).length by rw [length_run, hq5_len], getD_append_single_self]
        simp only [Instr.eval, ins6]
        rw [hg5 (L + 5) (by omega), hv4, hv5]
      have hv3_6 : (run q6).getD (L + 4) 0 =
          (run q).getD a 0 * (run q).getD c 0 + (run q).getD b 0 * (run q).getD d 0 := by
        rw [hg6 (L + 4) (by omega), hg5 (L + 4) (by omega), hg4 (L + 4) (by omega), hv3]
      refine ⟨q6,
        fun r => if r = p.length + 2 then L + 4 else pos r,
        fun r => if r = p.length + 2 then L + 7 else neg r,
        hq6_val, ?_, ?_, ?_⟩
      · intro u hu
        simp only [q6, q5, q4, q3, q2, q1, List.mem_append, List.mem_singleton] at hu
        rcases hu with (((((hu | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
        · exact hmono u hu
        · simp [ins1]
        · simp [ins2]
        · simp [ins3]
        · simp [ins4]
        · simp [ins5]
        · simp [ins6]
      · rw [hq6_len, List.length_append, List.length_singleton]; omega
      · intro r hr
        rw [List.length_append, List.length_singleton] at hr
        by_cases hlast : r = p.length + 2
        · subst hlast
          refine ⟨by rw [hq6_len]; simp, by rw [hq6_len]; simp, fun x => ?_⟩
          simp only [↓reduceIte, hv3_6, hv6, eval_add, eval_mul]
          rw [run_append_single, ← hrun_p_len, getD_append_single_self]
          simp only [Instr.eval, hop, eval_mul]
          have h1 := heqi x
          have h2 := heqj x
          dsimp only [a, b, c, d]
          rw [← h1, ← h2]
          set x1 := eval x ((run q).getD a 0)
          set y1 := eval x ((run q).getD b 0)
          set x2 := eval x ((run q).getD c 0)
          set y2 := eval x ((run q).getD d 0)
          rw [sub_mul, mul_sub, mul_sub]
          omega
        · have hr' : r < p.length + 2 := by omega
          obtain ⟨hpr, hnr, heqr⟩ := hrep r hr'
          refine ⟨by rw [hq6_len]; simp [hlast]; omega,
                  by rw [hq6_len]; simp [hlast]; omega, fun x => ?_⟩
          simp only [if_neg hlast]
          rw [hget_q6_old (pos r) hpr, hget_q6_old (neg r) hnr,
              run_append_single, getD_append_left (run p) _ r 0 (by rw [hrun_p_len]; exact hr')]
          exact heqr x

end TauConjectureR1H2R1H1

theorem OMA.solution : OMA.R_tau_conjecture_R1_H2_R1.H1 := by
  intro p hp flip
  obtain ⟨q, pos, neg, hq, hmono, hlen, hrep⟩ := TauConjectureR1H2R1H1.compile_aux flip p hp
  refine ⟨q, hq, hmono, hlen, ?_⟩
  intro f hf
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hf
  have hr' : r < p.length + 2 := by
    rwa [TauConjectureR1H2R1H1.length_run] at hr
  obtain ⟨hpr, hnr, heq⟩ := hrep r hr'
  refine ⟨(OMA.S_tau_conjecture.run q).getD (pos r) 0,
    TauConjectureR1H2R1H1.getD_mem_of_lt _ _ 0 (by rw [TauConjectureR1H2R1H1.length_run]; exact hpr),
    (OMA.S_tau_conjecture.run q).getD (neg r) 0,
    TauConjectureR1H2R1H1.getD_mem_of_lt _ _ 0 (by rw [TauConjectureR1H2R1H1.length_run]; exact hnr),
    fun x => ?_⟩
  simpa only [TauConjectureR1H2R1H1.getD_eq_getElem _ _ 0 hr] using heq x
