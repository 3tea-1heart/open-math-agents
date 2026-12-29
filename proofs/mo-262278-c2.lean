import OMAStatements.S_mo_262278_c2

namespace OMA.P_mo_262278_c2
open OMA.S_mo_262278_c2

lemma symm {α β : ℕ → ℕ} (h : IsSolution α β) : IsSolution β α :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma step {α β : ℕ → ℕ} (h : IsSolution α β) (m : ℕ) :
    α (m + 1) = α 1 + α^[β 1] m := by
  have := h.2.2.1 1 1 m
  simpa [add_comm] using this

/-- `β 1 = 0`. -/
lemma case0 {α β : ℕ → ℕ} (h : IsSolution α β) (hb : β 1 = 0) :
    ((∀ n, α n = n - 1) ∧ (∀ n, β n = n - 1)) ∨
    (∃ c : ℕ, (∀ n, α n = if n = 0 then 0 else n + c) ∧ (∀ n, β n = 0)) := by
  have ha : ∀ m, α (m + 1) = α 1 + m := fun m => by simpa [hb] using step h m
  have hβ : ∀ m, β (m + 1) = β^[α 1] m := fun m => by simpa [hb] using step (symm h) m
  rcases Nat.eq_zero_or_pos (α 1) with h0 | h0
  · left
    constructor
    · rintro (_ | n)
      · exact h.1
      · rw [ha, h0]; omega
    · rintro (_ | n)
      · exact h.2.1
      · rw [hβ, h0]; rfl
  · right
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h0
    refine ⟨c, ?_, ?_⟩
    · rintro (_ | n)
      · simp [h.1]
      · rw [ha, hc]; simp; omega
    · intro n
      induction n with
      | zero => exact h.2.1
      | succ n ih =>
        rw [hβ, hc, Nat.add_comm, Function.iterate_succ_apply, ih]
        exact Function.iterate_fixed h.2.1 c

/-- `β 1 = 1`. -/
lemma case1 {α β : ℕ → ℕ} (h : IsSolution α β) (hb : β 1 = 1) :
    ∃ p : ℕ, (∀ n, α n = p * n) ∧ (∀ n, β n = n) := by
  have ha : ∀ m, α (m + 1) = α 1 + α m := fun m => by simpa [hb] using step h m
  have hβ : ∀ m, β (m + 1) = 1 + β^[α 1] m := fun m => by simpa [hb] using step (symm h) m
  refine ⟨α 1, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp [h.1]
    | succ n ih => rw [ha, ih]; ring
  · intro n
    induction n with
    | zero => exact h.2.1
    | succ n ih => rw [hβ, Function.iterate_fixed ih, Nat.add_comm]

/-- No solution has `α 1 ≥ 2` and `β 1 ≥ 2`. -/
lemma case2 {α β : ℕ → ℕ} (h : IsSolution α β) (ha : 2 ≤ α 1) (hb : 2 ≤ β 1) : False := by
  have hs := step h
  have low : ∀ k n, 1 ≤ n → min n k + 1 ≤ α n := by
    intro k
    induction k with
    | zero =>
      rintro (_ | n) hn
      · omega
      · have := hs n; omega
    | succ k ih =>
      have it : ∀ m, 1 ≤ m → ∀ j, min m k ≤ α^[j] m ∧ 1 ≤ α^[j] m := by
        intro m hm j
        induction j with
        | zero => simp; omega
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          have := ih _ ihj.2
          omega
      rintro (_ | n) hn
      · omega
      · have h1 := hs n
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; omega
        · have := (it n h0 (β 1)).1
          omega
  have gt : ∀ n, 1 ≤ n → n + 1 ≤ α n := fun n hn => by simpa using low n n hn
  have itg : ∀ m, 1 ≤ m → ∀ j, m + j ≤ α^[j] m := by
    intro m hm j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Function.iterate_succ_apply']
      have := gt (α^[j] m) (by omega)
      omega
  have key : ∀ v n, 2 ≤ n → α n = v → False := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro n hn hv
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨b, hb'⟩ : ∃ b, β 1 = b + 1 := ⟨β 1 - 1, by omega⟩
      have h1 := hs m
      rw [hb', Function.iterate_succ_apply'] at h1
      have h2 := itg m (by omega) b
      exact ih (α (α^[b] m)) (by omega) (α^[b] m) (by omega) rfl
  exact key _ 2 le_rfl rfl

lemma iter_id {α : ℕ → ℕ} (h : ∀ n, α n = n) (k m : ℕ) : α^[k] m = m :=
  Function.iterate_fixed (h m) k

lemma iter_mul {α : ℕ → ℕ} {p : ℕ} (h : ∀ n, α n = p * n) (k m : ℕ) : α^[k] m = p ^ k * m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]; ring

lemma iter_pred {α : ℕ → ℕ} (h : ∀ n, α n = n - 1) (k m : ℕ) : α^[k] m = m - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]; omega

lemma iter_shift {α : ℕ → ℕ} {c : ℕ} (h : ∀ n, α n = if n = 0 then 0 else n + c) (k m : ℕ) :
    α^[k] m = if m = 0 then 0 else m + k * c := by
  induction k with
  | zero => by_cases hm : m = 0 <;> simp [hm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]; ring

lemma iter_zero {α : ℕ → ℕ} (h : ∀ n, α n = 0) (k m : ℕ) : α^[k] m = if k = 0 then m else 0 := by
  cases k with
  | zero => simp
  | succ k => rw [Function.iterate_succ_apply', h]; simp

lemma sol1 {α β : ℕ → ℕ} {p : ℕ} (ha : ∀ n, α n = n) (hb : ∀ n, β n = p * n) :
    IsSolution α β := by
  refine ⟨ha 0, by simp [hb], fun n m m' => ?_, fun m n n' => ?_⟩
  · simp only [iter_id ha]
  · simp only [iter_id ha, iter_mul hb]; ring

lemma sol3 {α β : ℕ → ℕ} (ha : ∀ n, α n = n - 1) (hb : ∀ n, β n = n - 1) :
    IsSolution α β := by
  refine ⟨ha 0, hb 0, fun n m m' => ?_, fun m n n' => ?_⟩
  · simp only [iter_pred ha, iter_pred hb]; omega
  · simp only [iter_pred ha, iter_pred hb]; omega

lemma sol4 {α β : ℕ → ℕ} {c : ℕ} (ha : ∀ n, α n = if n = 0 then 0 else n + c)
    (hb : ∀ n, β n = 0) : IsSolution α β := by
  refine ⟨by simp [ha], hb 0, fun n m m' => ?_, fun m n n' => ?_⟩
  · rw [iter_zero hb]
    simp only [iter_shift ha]
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hm' : m' = 0 <;> simp [hm, hm']; ring
  · simp only [iter_zero hb, iter_shift ha]
    by_cases hm : m = 0 <;> simp [hm]

end OMA.P_mo_262278_c2

open OMA.S_mo_262278_c2 OMA.P_mo_262278_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_262278_c2.main := by
  intro α β
  constructor
  · intro h
    rcases Nat.lt_or_ge (β 1) 2 with hb | hb
    · rcases Nat.lt_or_ge (β 1) 1 with hb' | hb'
      · rcases case0 h (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inl (case1 h (by omega)))
    · rcases Nat.lt_or_ge (α 1) 2 with ha | ha
      · rcases Nat.lt_or_ge (α 1) 1 with ha' | ha'
        · rcases case0 (symm h) (by omega) with h' | ⟨c, h1, h2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨h'.2, h'.1⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h2, h1⟩)))
        · obtain ⟨p, h1, h2⟩ := case1 (symm h) (by omega)
          exact Or.inl ⟨p, h2, h1⟩
      · exact (case2 h ha hb).elim
  · rintro (⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩)
    · exact sol1 h1 h2
    · exact symm (sol1 h2 h1)
    · exact sol3 h1 h2
    · exact sol4 h1 h2
    · exact symm (sol4 h2 h1)
