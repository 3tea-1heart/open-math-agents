import OMAStatements.S_mo_332928

theorem OMA.solution : type_of% @OMA.S_mo_332928.main := by
  intro n A B c
  have hadd : ∀ (k : Nat) (f g : Fin k → Int) (a b : Int),
      Fin.foldl k (fun acc i => acc + (f i + g i)) (a + b) =
      Fin.foldl k (fun acc i => acc + f i) a + Fin.foldl k (fun acc i => acc + g i) b := by
    intro k
    induction k with
    | zero =>
      intro f g a b
      simp [Fin.foldl_zero]
    | succ k ih =>
      intro f g a b
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) a b]
      omega
  have hmul : ∀ (k : Nat) (f : Fin k → Int) (a : Int),
      Fin.foldl k (fun acc i => acc + c * f i) (c * a) =
      c * Fin.foldl k (fun acc i => acc + f i) a := by
    intro k
    induction k with
    | zero =>
      intro f a
      simp [Fin.foldl_zero]
    | succ k ih =>
      intro f a
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      rw [ih (fun i => f i.castSucc) a, Int.mul_add]
  refine ⟨?_, ?_⟩
  · simpa [OMA.S_mo_332928.tr] using
      hadd n (fun i => A i i) (fun i => B i i) 0 0
  · have h := hmul n (fun i => A i i) 0
    simp only [Int.mul_zero] at h
    exact h
