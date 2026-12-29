import OMAReductions.R_tau_conjecture_R1

-- Credit: @iKzN
open Polynomial OMA.S_tau_conjecture

private lemma run_step (p : List Instr) (a : Instr) :
    run (p ++ [a]) = run p ++ [a.eval (run p)] := by
  simp [run, List.foldl_append]

private lemma run_size (p : List Instr) : (run p).length = p.length + 2 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p a ih =>
    rw [run_step, List.length_append, List.length_append, ih]
    simp

private lemma valid_step {p : List Instr} (hp : Valid p) (a : Instr)
    (hi : a.i < (run p).length) (hj : a.j < (run p).length) : Valid (p ++ [a]) := by
  rw [run_size] at hi hj
  intro k hk
  by_cases h : k < p.length
  · rw [List.getElem_append_left h]
    exact hp k h
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    have e : k = p.length := by omega
    subst k
    rw [List.getElem_append_right le_rfl]
    simpa using And.intro hi hj

/-- Starting with any valid program, compute one more polynomial while
retaining all old values. This avoids renumbering a second program. -/
private def Build (f : ℤ[X]) : Prop :=
  ∀ p : List Instr, Valid p → ∃ q : List Instr, Valid q ∧
    (∀ g ∈ run p, g ∈ run q) ∧ f ∈ run q

private lemma initial {f : ℤ[X]} (hf : f ∈ ([1, X] : List ℤ[X])) : Build f := by
  intro p hp
  refine ⟨p, hp, fun _ h => h, ?_⟩
  clear hp
  induction p using List.reverseRecOn with
  | nil => exact hf
  | append_singleton p a ih =>
    rw [run_step]
    exact List.mem_append_left _ ih

private lemma combine {f g : ℤ[X]} (hf : Build f) (hg : Build g) (op : Op) :
    Build (match op with
      | .add => f + g
      | .sub => f - g
      | .mul => f * g) := by
  intro p hp
  obtain ⟨q, hq, keep₁, h₁⟩ := hf p hp
  obtain ⟨r, hr, keep₂, h₂⟩ := hg q hq
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem (keep₂ _ h₁)
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem h₂
  let a : Instr := ⟨op, i, j⟩
  refine ⟨r ++ [a], valid_step hr a hi hj, ?_⟩
  rw [run_step]
  refine ⟨fun u hu => List.mem_append_left _ (keep₂ _ (keep₁ u hu)), ?_⟩
  apply List.mem_append_right
  cases op <;> simp [a, Instr.eval, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, ei, ej]

private lemma attainable (f : ℤ[X]) : ∃ p : List Instr, p.length = tau f ∧ Computes p f := by
  have one : Build 1 := initial (by simp)
  have build : Build f := by
    induction f using Polynomial.induction_on with
    | C a =>
      induction a using Int.induction_on with
      | zero => simpa using combine one one .sub
      | succ i ih =>
        rw [map_add, map_one]
        exact combine ih one .add
      | pred i ih =>
        rw [map_sub, map_one]
        exact combine ih one .sub
    | add f g hf hg => exact combine hf hg .add
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc]
      exact combine ih (initial (by simp : X ∈ ([1, X] : List ℤ[X]))) .mul
  obtain ⟨p, hp, _, hf⟩ := build [] (by simp [Valid])
  exact Nat.sInf_mem (s := {n | ∃ q : List Instr, q.length = n ∧ Computes q f})
    ⟨p.length, p, rfl, hp, hf⟩

/-- Only multiplication gates can increase the largest degree so far. -/
private lemma degree_bound (p : List Instr) :
    ∀ f ∈ run p, f.natDegree ≤ 2 ^ p.countP (fun a => decide (a.op = .mul)) := by
  induction p using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton p a ih =>
    let m := p.countP (fun b => decide (b.op = .mul))
    have get (i : ℕ) : ((run p).getD i 0).natDegree ≤ 2 ^ m := by
      rw [List.getD_eq_getElem?_getD]
      by_cases h : i < (run p).length
      · rw [List.getElem?_eq_getElem h]
        exact ih _ (List.getElem_mem h)
      · rw [List.getElem?_eq_none (le_of_not_gt h)]
        simp
    rw [run_step, List.countP_append]
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact (ih f h).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    · obtain rfl := List.mem_singleton.mp h
      rcases a with ⟨op, i, j⟩
      cases op with
      | add =>
        simpa [Instr.eval, m] using
          (natDegree_add_le _ _).trans (max_le (get i) (get j))
      | sub =>
        simpa [Instr.eval, m] using
          (natDegree_sub_le _ _).trans (max_le (get i) (get j))
      | mul =>
        simpa [Instr.eval, m, pow_succ, mul_two] using
          natDegree_mul_le.trans (Nat.add_le_add (get i) (get j))

theorem OMA.solution : OMA.R_tau_conjecture_R1.H1 := by
  refine ⟨attainable, fun f _ => ?_⟩
  obtain ⟨p, hp, _, hf⟩ := attainable f
  rw [← hp]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans
    ((degree_bound p f hf).trans (Nat.pow_le_pow_right (by decide) (List.countP_le_length))))
