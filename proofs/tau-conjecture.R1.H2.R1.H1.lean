import OMAReductions.R_tau_conjecture_R1_H2_R1

-- Credit: @ordinarybob

open Polynomial OMA.S_tau_conjecture

private lemma run_append (p q : List Instr) :
    run (p ++ q) = q.foldl (fun vals ins => vals ++ [ins.eval vals]) (run p) := by
  simp [run, List.foldl_append]

private lemma run_length (p : List Instr) : (run p).length = p.length + 2 := by
  induction p using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton p ins ih =>
    rw [run_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      ih, List.length_append, List.length_singleton]

private lemma foldl_extends (extra : List Instr) (vals : List ℤ[X]) :
    ∃ tail : List ℤ[X],
      extra.foldl (fun vs ins => vs ++ [ins.eval vs]) vals = vals ++ tail := by
  induction extra using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton extra ins ih =>
    obtain ⟨tail, ht⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ht, List.append_assoc]
    exact ⟨tail ++ [ins.eval (vals ++ tail)], rfl⟩

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {k : ℕ} (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD, hk]

private lemma getD_run_append (p extra : List Instr) {k : ℕ} (hk : k < p.length + 2) :
    (run (p ++ extra)).getD k 0 = (run p).getD k 0 := by
  obtain ⟨tail, ht⟩ := foldl_extends extra (run p)
  rw [run_append, ht]
  have hlen : k < (run p).length := by rw [run_length]; exact hk
  rw [getD_eq_getElem_of_lt _ _ (by rw [List.length_append]; omega),
    getD_eq_getElem_of_lt _ _ hlen, List.getElem_append_left hlen]

private lemma mem_run_of_getD {p : List Instr} {k : ℕ} (hk : k < p.length + 2) :
    (run p).getD k 0 ∈ run p := by
  have hlen : k < (run p).length := by rw [run_length]; exact hk
  rw [getD_eq_getElem_of_lt _ _ hlen]
  exact List.getElem_mem hlen

private lemma valid_append_step {q : List Instr} (hq : Valid q) (ins : Instr)
    (hi : ins.i < q.length + 2) (hj : ins.j < q.length + 2) :
    Valid (q ++ [ins]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < q.length
  · have := hq k hlt
    rw [List.getElem_append_left hlt]
    exact this
  · have hk_eq : k = q.length := by omega
    subst hk_eq
    simp [hi, hj]

private lemma run_append_singleton (q : List Instr) (ins : Instr) :
    run (q ++ [ins]) = run q ++ [ins.eval (run q)] := by
  rw [run_append, List.foldl_cons, List.foldl_nil]

private lemma getD_run_last (q : List Instr) (ins : Instr) :
    (run (q ++ [ins])).getD (q.length + 2) 0 = ins.eval (run q) := by
  rw [run_append_singleton]
  have hlen : (run q).length = q.length + 2 := run_length q
  have hlt : q.length + 2 < (run q ++ [ins.eval (run q)]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [getD_eq_getElem_of_lt _ _ hlt, List.getElem_append_right (by omega)]
  simp [hlen]

private lemma getD_run_old (q : List Instr) (ins : Instr) {k : ℕ} (hk : k < q.length + 2) :
    (run (q ++ [ins])).getD k 0 = (run q).getD k 0 :=
  getD_run_append q [ins] hk

private lemma nosub_append_singleton {q : List Instr} (hn : ∀ a ∈ q, a.op ≠ .sub)
    {ins : Instr} (hi : ins.op ≠ .sub) :
    ∀ a ∈ q ++ [ins], a.op ≠ .sub := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hn a h
  · rw [List.mem_singleton.mp h]; exact hi

theorem OMA.solution : OMA.R_tau_conjecture_R1_H2_R1.H1 := by
  intro p hp flip
  suffices h : ∃ (q : List Instr) (pos neg : ℕ → ℕ),
      Valid q ∧
      (∀ a ∈ q, a.op ≠ .sub) ∧
      q.length ≤ 6 * p.length + 2 ∧
      (∀ k < p.length + 2, pos k < q.length + 2 ∧ neg k < q.length + 2) ∧
      (∀ k < p.length + 2, ∀ x : ℤ,
        eval x ((run q).getD (pos k) 0) - eval x ((run q).getD (neg k) 0) =
          eval (if flip then -x else x) ((run p).getD k 0)) by
    obtain ⟨q, pos, neg, hqv, hqns, hqlen, hbounds, heval⟩ := h
    refine ⟨q, hqv, hqns, hqlen, fun f hf => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    have hk' : k < p.length + 2 := by rw [← run_length p]; exact hk
    obtain ⟨hpk, hnk⟩ := hbounds k hk'
    refine ⟨(run q).getD (pos k) 0, mem_run_of_getD hpk,
      (run q).getD (neg k) 0, mem_run_of_getD hnk, fun x => ?_⟩
    have := heval k hk' x
    rwa [getD_eq_getElem_of_lt _ _ hk] at this
  induction p using List.reverseRecOn with
  | nil =>
    -- q = [1+1, X+1]: indices 0=1, 1=X, 2=2, 3=X+1
    let q : List Instr := [⟨.add, 0, 0⟩, ⟨.add, 1, 0⟩]
    let pos : ℕ → ℕ := fun k => if k = 0 then 2 else if flip then 0 else 3
    let neg : ℕ → ℕ := fun k => if k = 0 then 0 else if flip then 3 else 0
    have hq_val : Valid q := by
      intro k hk
      have hkc : k = 0 ∨ k = 1 := by simp [q] at hk; omega
      rcases hkc with rfl | rfl <;> simp [q]
    have hq_ns : ∀ a ∈ q, a.op ≠ .sub := by
      intro a ha
      simp [q] at ha
      rcases ha with rfl | rfl <;> decide
    have hq_run : run q = [1, X, 1 + 1, X + 1] := by
      simp [q, run, Instr.eval]
    refine ⟨q, pos, neg, hq_val, hq_ns, by simp [q], ?_, ?_⟩
    · intro k hk
      have hkc : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hkc with rfl | rfl <;> cases flip <;> simp [pos, neg, q]
    · intro k hk x
      have hkc : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hkc with rfl | rfl <;> cases flip <;> simp [pos, neg, run, q, Instr.eval]
  | append_singleton p ins ih =>
    obtain ⟨q, pos, neg, hqv, hqns, hqlen, hbounds, heval⟩ := ih (by
      intro k hk
      have := hp k (by simp; omega)
      rwa [List.getElem_append_left hk] at this)
    have hins_idx : ins.i < p.length + 2 ∧ ins.j < p.length + 2 := by
      have := hp p.length (by simp)
      simpa using this
    obtain ⟨hpi, hni⟩ := hbounds ins.i hins_idx.1
    obtain ⟨hpj, hnj⟩ := hbounds ins.j hins_idx.2
    let L := q.length
    have hstep_val : ∀ k < (p ++ [ins]).length + 2, ∀ x : ℤ,
        eval (if flip then -x else x) ((run (p ++ [ins])).getD k 0) =
          if k < p.length + 2 then eval (if flip then -x else x) ((run p).getD k 0)
          else eval (if flip then -x else x) (ins.eval (run p)) := by
      intro k hk x
      by_cases hlt : k < p.length + 2
      · simp only [hlt, ↓reduceIte, getD_run_old p ins hlt]
      · have hk_eq : k = p.length + 2 := by simp at hk; omega
        rw [hk_eq, getD_run_last p ins]
        simp
    cases hop : ins.op with
    | add =>
      let i1 : Instr := ⟨.add, pos ins.i, pos ins.j⟩
      let i2 : Instr := ⟨.add, neg ins.i, neg ins.j⟩
      let q' := (q ++ [i1]) ++ [i2]
      let pos' : ℕ → ℕ := fun k => if k < p.length + 2 then pos k else L + 2
      let neg' : ℕ → ℕ := fun k => if k < p.length + 2 then neg k else L + 3
      have hv1 : Valid (q ++ [i1]) := valid_append_step hqv i1 hpi hpj
      have hv2 : Valid q' := valid_append_step hv1 i2 (by simp [i2]; omega) (by simp [i2]; omega)
      have hns2 : ∀ a ∈ q', a.op ≠ .sub :=
        nosub_append_singleton (nosub_append_singleton hqns (by simp [i1])) (by simp [i2])
      have hq'_len : q'.length = L + 2 := by simp [q', L]
      refine ⟨q', pos', neg', hv2, hns2, by simp [hq'_len]; omega, ?_, ?_⟩
      · intro k hk
        by_cases hlt : k < p.length + 2
        · obtain ⟨h1, h2⟩ := hbounds k hlt
          simp [pos', neg', hlt, hq'_len]; omega
        · simp [pos', neg', hlt, hq'_len]
      · intro k hk x
        rw [hstep_val k hk x]
        by_cases hlt : k < p.length + 2
        · simp only [pos', neg', hlt, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hbounds k hlt
          rw [show q' = q ++ [i1, i2] by simp [q'], getD_run_append q [i1, i2] h1,
            getD_run_append q [i1, i2] h2]
          exact heval k hlt x
        · simp only [pos', neg', hlt, ↓reduceIte]
          have hg1 : (run q').getD (L + 2) 0 =
              (run q).getD (pos ins.i) 0 + (run q).getD (pos ins.j) 0 := by
            rw [show q' = (q ++ [i1]) ++ [i2] from rfl,
              getD_run_old (q ++ [i1]) i2 (by simp [L]),
              show L + 2 = q.length + 2 from rfl, getD_run_last q i1]
            rfl
          have hg2 : (run q').getD (L + 3) 0 =
              (run q).getD (neg ins.i) 0 + (run q).getD (neg ins.j) 0 := by
            rw [show q' = (q ++ [i1]) ++ [i2] from rfl,
              show L + 3 = (q ++ [i1]).length + 2 by simp [L], getD_run_last (q ++ [i1]) i2]
            change (run (q ++ [i1])).getD (neg ins.i) 0 + (run (q ++ [i1])).getD (neg ins.j) 0 = _
            rw [getD_run_old q i1 hni, getD_run_old q i1 hnj]
          rw [hg1, hg2]
          simp only [Instr.eval, hop, eval_add]
          linarith [heval ins.i hins_idx.1 x, heval ins.j hins_idx.2 x]
    | sub =>
      let i1 : Instr := ⟨.add, pos ins.i, neg ins.j⟩
      let i2 : Instr := ⟨.add, neg ins.i, pos ins.j⟩
      let q' := (q ++ [i1]) ++ [i2]
      let pos' : ℕ → ℕ := fun k => if k < p.length + 2 then pos k else L + 2
      let neg' : ℕ → ℕ := fun k => if k < p.length + 2 then neg k else L + 3
      have hv1 : Valid (q ++ [i1]) := valid_append_step hqv i1 hpi hnj
      have hv2 : Valid q' := valid_append_step hv1 i2 (by simp [i2]; omega) (by simp [i2]; omega)
      have hns2 : ∀ a ∈ q', a.op ≠ .sub :=
        nosub_append_singleton (nosub_append_singleton hqns (by simp [i1])) (by simp [i2])
      have hq'_len : q'.length = L + 2 := by simp [q', L]
      refine ⟨q', pos', neg', hv2, hns2, by simp [hq'_len]; omega, ?_, ?_⟩
      · intro k hk
        by_cases hlt : k < p.length + 2
        · obtain ⟨h1, h2⟩ := hbounds k hlt
          simp [pos', neg', hlt, hq'_len]; omega
        · simp [pos', neg', hlt, hq'_len]
      · intro k hk x
        rw [hstep_val k hk x]
        by_cases hlt : k < p.length + 2
        · simp only [pos', neg', hlt, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hbounds k hlt
          rw [show q' = q ++ [i1, i2] by simp [q'], getD_run_append q [i1, i2] h1,
            getD_run_append q [i1, i2] h2]
          exact heval k hlt x
        · simp only [pos', neg', hlt, ↓reduceIte]
          have hg1 : (run q').getD (L + 2) 0 =
              (run q).getD (pos ins.i) 0 + (run q).getD (neg ins.j) 0 := by
            rw [show q' = (q ++ [i1]) ++ [i2] from rfl,
              getD_run_old (q ++ [i1]) i2 (by simp [L]),
              show L + 2 = q.length + 2 from rfl, getD_run_last q i1]
            rfl
          have hg2 : (run q').getD (L + 3) 0 =
              (run q).getD (neg ins.i) 0 + (run q).getD (pos ins.j) 0 := by
            rw [show q' = (q ++ [i1]) ++ [i2] from rfl,
              show L + 3 = (q ++ [i1]).length + 2 by simp [L], getD_run_last (q ++ [i1]) i2]
            change (run (q ++ [i1])).getD (neg ins.i) 0 + (run (q ++ [i1])).getD (pos ins.j) 0 = _
            rw [getD_run_old q i1 hni, getD_run_old q i1 hpj]
          rw [hg1, hg2]
          simp only [Instr.eval, hop, eval_add, eval_sub]
          linarith [heval ins.i hins_idx.1 x, heval ins.j hins_idx.2 x]
    | mul =>
      let i1 : Instr := ⟨.mul, pos ins.i, pos ins.j⟩ -- idx L + 2
      let i2 : Instr := ⟨.mul, neg ins.i, neg ins.j⟩ -- idx L + 3
      let i3 : Instr := ⟨.add, L + 2, L + 3⟩         -- idx L + 4 (pos)
      let i4 : Instr := ⟨.mul, pos ins.i, neg ins.j⟩ -- idx L + 5
      let i5 : Instr := ⟨.mul, neg ins.i, pos ins.j⟩ -- idx L + 6
      let i6 : Instr := ⟨.add, L + 5, L + 6⟩         -- idx L + 7 (neg)
      let q1 := q ++ [i1]
      let q2 := q1 ++ [i2]
      let q3 := q2 ++ [i3]
      let q4 := q3 ++ [i4]
      let q5 := q4 ++ [i5]
      let q' := q5 ++ [i6]
      let pos' : ℕ → ℕ := fun k => if k < p.length + 2 then pos k else L + 4
      let neg' : ℕ → ℕ := fun k => if k < p.length + 2 then neg k else L + 7
      have hv1 : Valid q1 := valid_append_step hqv i1 hpi hpj
      have hv2 : Valid q2 := valid_append_step hv1 i2 (by simp [q1, i2]; omega) (by simp [q1, i2]; omega)
      have hv3 : Valid q3 := valid_append_step hv2 i3 (by simp [q2, q1, i3, L]) (by simp [q2, q1, i3, L])
      have hv4 : Valid q4 := valid_append_step hv3 i4 (by simp [q3, q2, q1, i4]; omega) (by simp [q3, q2, q1, i4]; omega)
      have hv5 : Valid q5 := valid_append_step hv4 i5 (by simp [q4, q3, q2, q1, i5]; omega) (by simp [q4, q3, q2, q1, i5]; omega)
      have hv6 : Valid q' := valid_append_step hv5 i6 (by simp [q5, q4, q3, q2, q1, i6, L]) (by simp [q5, q4, q3, q2, q1, i6, L])
      have hns6 : ∀ a ∈ q', a.op ≠ .sub :=
        nosub_append_singleton
          (nosub_append_singleton
            (nosub_append_singleton
              (nosub_append_singleton
                (nosub_append_singleton
                  (nosub_append_singleton hqns (by simp [i1]))
                  (by simp [i2]))
                (by simp [i3]))
              (by simp [i4]))
            (by simp [i5]))
          (by simp [i6])
      have hq'_len : q'.length = L + 6 := by simp [q', q5, q4, q3, q2, q1, L]
      refine ⟨q', pos', neg', hv6, hns6, by simp [hq'_len]; omega, ?_, ?_⟩
      · intro k hk
        by_cases hlt : k < p.length + 2
        · obtain ⟨h1, h2⟩ := hbounds k hlt
          simp [pos', neg', hlt, hq'_len]; omega
        · simp [pos', neg', hlt, hq'_len]
      · intro k hk x
        rw [hstep_val k hk x]
        by_cases hlt : k < p.length + 2
        · simp only [pos', neg', hlt, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hbounds k hlt
          rw [show q' = q ++ [i1, i2, i3, i4, i5, i6] by simp [q', q5, q4, q3, q2, q1],
            getD_run_append q [i1, i2, i3, i4, i5, i6] h1,
            getD_run_append q [i1, i2, i3, i4, i5, i6] h2]
          exact heval k hlt x
        · simp only [pos', neg', hlt, ↓reduceIte]
          have hgi1 : (run q1).getD (L + 2) 0 =
              (run q).getD (pos ins.i) 0 * (run q).getD (pos ins.j) 0 := by
            rw [show L + 2 = q.length + 2 from rfl, getD_run_last q i1]; rfl
          have hgi2 : (run q2).getD (L + 3) 0 =
              (run q).getD (neg ins.i) 0 * (run q).getD (neg ins.j) 0 := by
            rw [show L + 3 = q1.length + 2 by simp [q1, L], getD_run_last q1 i2]
            change (run q1).getD (neg ins.i) 0 * (run q1).getD (neg ins.j) 0 = _
            rw [getD_run_old q i1 hni, getD_run_old q i1 hnj]
          have hgi3 : (run q3).getD (L + 4) 0 =
              (run q).getD (pos ins.i) 0 * (run q).getD (pos ins.j) 0 +
              (run q).getD (neg ins.i) 0 * (run q).getD (neg ins.j) 0 := by
            rw [show L + 4 = q2.length + 2 by simp [q2, q1, L], getD_run_last q2 i3]
            change (run q2).getD (L + 2) 0 + (run q2).getD (L + 3) 0 = _
            rw [show q2 = q1 ++ [i2] from rfl, getD_run_old q1 i2 (by simp [q1, L]), hgi1, hgi2]
          have hgi4 : (run q4).getD (L + 5) 0 =
              (run q).getD (pos ins.i) 0 * (run q).getD (neg ins.j) 0 := by
            rw [show L + 5 = q3.length + 2 by simp [q3, q2, q1, L], getD_run_last q3 i4]
            change (run q3).getD (pos ins.i) 0 * (run q3).getD (neg ins.j) 0 = _
            rw [show q3 = q ++ [i1, i2, i3] by simp [q3, q2, q1],
              getD_run_append q [i1, i2, i3] hpi, getD_run_append q [i1, i2, i3] hnj]
          have hgi5 : (run q5).getD (L + 6) 0 =
              (run q).getD (neg ins.i) 0 * (run q).getD (pos ins.j) 0 := by
            rw [show L + 6 = q4.length + 2 by simp [q4, q3, q2, q1, L], getD_run_last q4 i5]
            change (run q4).getD (neg ins.i) 0 * (run q4).getD (pos ins.j) 0 = _
            rw [show q4 = q ++ [i1, i2, i3, i4] by simp [q4, q3, q2, q1],
              getD_run_append q [i1, i2, i3, i4] hni, getD_run_append q [i1, i2, i3, i4] hpj]
          have hgi6 : (run q').getD (L + 7) 0 =
              (run q).getD (pos ins.i) 0 * (run q).getD (neg ins.j) 0 +
              (run q).getD (neg ins.i) 0 * (run q).getD (pos ins.j) 0 := by
            rw [show L + 7 = q5.length + 2 by simp [q5, q4, q3, q2, q1, L], getD_run_last q5 i6]
            change (run q5).getD (L + 5) 0 + (run q5).getD (L + 6) 0 = _
            rw [show q5 = q4 ++ [i5] from rfl, getD_run_old q4 i5 (by simp [q4, q3, q2, q1, L]), hgi4, hgi5]
          have hpos_final : (run q').getD (L + 4) 0 =
              (run q).getD (pos ins.i) 0 * (run q).getD (pos ins.j) 0 +
              (run q).getD (neg ins.i) 0 * (run q).getD (neg ins.j) 0 := by
            rw [show q' = q3 ++ [i4, i5, i6] by simp [q', q5, q4],
              getD_run_append q3 [i4, i5, i6] (by simp [q3, q2, q1, L]), hgi3]
          rw [hpos_final, hgi6]
          simp only [Instr.eval, hop, eval_add, eval_mul]
          have hi_eq := heval ins.i hins_idx.1 x
          have hj_eq := heval ins.j hins_idx.2 x
          rw [← hi_eq, ← hj_eq]
          ring
