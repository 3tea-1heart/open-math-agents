import OMAReductions.R_every_real_k_below_random_R1

-- Proof of OMA.R_every_real_k_below_random_R1.H1
-- A random sequence y bounds any sequence x of bounded excess K(x|n) <= n + C with constant c + C.

theorem OMA.solution : OMA.R_every_real_k_below_random_R1.H1 := by
  intro U _ ⟨y, c, hy⟩ x ⟨C, hx⟩
  refine ⟨y, ⟨c, hy⟩, c + C, ?_⟩
  intro n
  have h1 := hx n
  have h2 := hy n
  calc
    OMA.S_every_real_k_below_random.K U (OMA.S_every_real_k_below_random.initSeg x n)
        ≤ (n : ℕ∞) + (C : ℕ∞) := h1
    _ ≤ (OMA.S_every_real_k_below_random.K U (OMA.S_every_real_k_below_random.initSeg y n) + (c : ℕ∞)) + (C : ℕ∞) :=
        add_le_add h2 le_rfl
    _ = OMA.S_every_real_k_below_random.K U (OMA.S_every_real_k_below_random.initSeg y n) + ((c + C : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, add_assoc]
