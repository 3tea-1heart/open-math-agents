import OMAStatements.S_mo_299053

open OMA.S_mo_299053

theorem OMA.solution : type_of% @OMA.S_mo_299053.main := by
  constructor
  · intro P le htrans A B C hAB hBC a ha
    obtain ⟨b, hb, hab⟩ := hAB a ha
    obtain ⟨c, hc, hbc⟩ := hBC b hb
    exact ⟨c, hc, htrans a b c hab hbc⟩
  · intro f hf a _
    have hge : ∀ n, n ≤ f n := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h := hf k (k + 1) (Nat.lt_succ_self k)
        omega
    exact ⟨f a, ⟨a, rfl⟩, hge a⟩
