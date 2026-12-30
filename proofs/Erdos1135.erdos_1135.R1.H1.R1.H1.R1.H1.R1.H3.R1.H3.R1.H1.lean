import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1
-- Credit: @yidakra
-- Every n with 1 < n and n ≤ 301 drops below itself within 100 steps of the map; the kernel checks each n.
-- The residue hypotheses of the step are not used.

namespace OMA.CZ

def go (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => Nat.blt (f x) n || go f n k (f x)

lemma go_sound (f : ℕ → ℕ) (n : ℕ) : ∀ k x, go f n k x = true → ∃ t, f^[t] x < n := by
  intro k
  induction k with
  | zero => intro x h; simp [go] at h
  | succ k ih =>
    intro x h
    simp only [go, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨1, h⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, ht⟩

lemma T : ((List.range 302).all fun n => Nat.ble n 1 || go CollatzConjecture.collatzStep n 100 n) = true := by
  decide +kernel

end OMA.CZ

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro n h1 h2
  intros
  have h := List.all_eq_true.1 OMA.CZ.T n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with h | h
  · omega
  · exact OMA.CZ.go_sound _ _ _ _ h
