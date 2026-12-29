import OMAStatements.S_mo_194571

private theorem binom_gt (n k : Nat) (h : k > n) : OMA.S_mo_194571.binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      unfold OMA.S_mo_194571.binom
      rw [ih k (by omega), ih (k + 1) (by omega)]

private theorem altBinomSum_eq (n m : Nat) :
    OMA.S_mo_194571.altBinomSum (n + 1) m =
      if m % 2 = 0 then (OMA.S_mo_194571.binom n m : Int)
      else -(OMA.S_mo_194571.binom n m : Int) := by
  induction m with
  | zero =>
    simp [OMA.S_mo_194571.altBinomSum, OMA.S_mo_194571.binom]
  | succ m ih =>
    change OMA.S_mo_194571.altBinomSum (n + 1) m +
        (if (m + 1) % 2 = 0 then (OMA.S_mo_194571.binom (n + 1) (m + 1) : Int)
         else -(OMA.S_mo_194571.binom (n + 1) (m + 1) : Int)) = _
    rw [ih]
    have hpas : OMA.S_mo_194571.binom (n + 1) (m + 1) =
        OMA.S_mo_194571.binom n m + OMA.S_mo_194571.binom n (m + 1) := rfl
    rw [hpas]
    by_cases hm : m % 2 = 0
    · have hm1 : ¬((m + 1) % 2 = 0) := by omega
      simp [hm, hm1]
      omega
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_194571.main := by
  refine ⟨by decide, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [altBinomSum_eq n (n + 1)]
    have hz : OMA.S_mo_194571.binom n (n + 1) = 0 := binom_gt n (n + 1) (by omega)
    simp [hz]
