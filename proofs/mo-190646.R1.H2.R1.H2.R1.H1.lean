import OMAReductions.R_mo_190646_R1_H2_R1_H2_R1


private lemma lam_telescope {n : ℕ} (hn : 6 ≤ n) (lam : Fin n → ℕ)
    (hsep : ∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) :
    ∀ k : ℕ, (hk : k < n) → lam ⟨k, hk⟩ + 2 * k ≤ lam ⟨0, by omega⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have hk0 : k < n := by omega
    have ih := lam_telescope hn lam hsep k hk0
    have hstep := hsep ⟨k, hk0⟩ ⟨k + 1, hk⟩ rfl
    omega

theorem OMA.solution : OMA.R_mo_190646_R1_H2_R1_H2_R1.H1 := by
  intro n hn lam hsep
  have htel : ∀ r : Fin n, lam r + 2 * r.val ≤ lam ⟨0, by omega⟩ :=
    fun r => lam_telescope hn lam hsep r.val r.isLt
  have hlast := lam_telescope hn lam hsep (n - 1) (by omega)
  exact ⟨htel, by omega, by omega⟩
