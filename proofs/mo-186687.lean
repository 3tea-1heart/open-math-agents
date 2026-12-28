import OMAStatements.S_mo_186687

theorem OMA.solution : type_of% @OMA.S_mo_186687.main := by
  intro p a m x hm hgcd
  have hdiv : ∀ d : Nat, 0 < d → Nat.gcd p d = 1 → d ∣ p ^ a * m → d ∣ m := by
    intro d _ hgd hd
    have hcop : Nat.Coprime d (p ^ a) := by
      have : Nat.Coprime d p := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        exact hgd
      exact this.pow_right a
    exact hcop.dvd_of_dvd_mul_left hd
  refine ⟨⟨?_, ?_⟩, hdiv⟩
  · intro hall
    exact hall m hm hgcd (Nat.dvd_mul_left m (p ^ a))
  · intro hmx d hd hgd hdm
    exact Nat.dvd_trans (hdiv d hd hgd hdm) hmx
