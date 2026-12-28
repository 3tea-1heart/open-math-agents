import OMAStatements.S_oeis_a240825

abbrev K := 3521820862352063737651940256726584056118675
abbrev T := 60*K + 892043907990318009413751191264813064208627

-- Fuelled evaluation of the sequence for (2K, K); 9^50 means unknown and absorbs every sum below 9^50.
-- The kernel caches the repeated calls, so no table of values is needed.
def c : ℕ → ℕ → ℕ
  | n+1, i+1 => if i < 2*K then i+1 else c n (i+1 - c n (i+1-K)) + c n (i+1 - c n (i+1-2*K))
  | _, _ => 9^50

-- The term at T is at least T+K, so the index needed for the term at T+K is not positive.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a240825.main) := fun h => by
  obtain ⟨f, p, q⟩ := (h (2*K) K (by decide) (by decide)).2 (.inl rfl)
  have H n : ∀ i < 9^50, 0 < i ∧ c n i = f i ∨ 9^50 ≤ c n i := by
    induction n with
    | zero => simp [c]
    | succ n H =>
      rintro (_|i) l
      · simp [c]
      have u j (_ : j < 9^50) (_ : f j < i+1) :
          c n (i+1 - c n j) = f (i+1 - f j) ∨ 9^50 ≤ c n (i+1 - c n j) := by
        clear p q
        grind
      have := p (i+1)
      have := q (i+1)
      have := u (i+1-K)
      have := u (i+1-2*K)
      rw [c]
      split <;> omega
  have := q (T+K)
  have := H 60 T
  have : T+K ≤ c 60 T ∧ c 60 T < 9^50 := by decide +kernel
  grind
