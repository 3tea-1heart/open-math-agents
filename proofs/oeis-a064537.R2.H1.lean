import OMAReductions.R_oeis_a064537_R2

-- Credit: @longvvy
-- Source: https://oeis.org/A064537
-- Nested-interval proof by @czm111111, replacing the series proof in #305598.
-- Both endpoints propagate as exact iterates of multiplication by 5/3.
-- Positivity excludes this because every power of 3 would divide an endpoint.

theorem OMA.solution : OMA.R_oeis_a064537_R2.H1 := by
  intro n hn
  let H (y : ℕ) := (5 * y + 2) / 3
  let y (i : ℕ) := H^[i] n
  have step (i : ℕ) : 3 * (y (i+1) : ℝ) = 5 * y i + ↑(y i % 3) := by
    norm_cast
    unfold y
    rw [Function.iterate_succ_apply']
    unfold H
    omega
  have rem (i : ℕ) : (↑(y i % 3) : ℝ) ≤ 2 := by norm_cast; omega
  let p (i : ℕ) := (5/3 : ℝ)^i
  have pos (i : ℕ) : 0 < p i := by unfold p; positivity
  have next (i : ℕ) : p (i+1) = p i * (5/3) := pow_succ _ _
  let L (i : ℕ) := (y i : ℝ) / p i
  let U (i : ℕ) := ((y i : ℝ) + 1) / p i
  have lo : Monotone L := by
    apply monotone_nat_of_le_succ
    intro i
    apply (div_le_div_iff₀ (pos i) (pos (i+1))).2
    rw [next]
    nlinarith only [congrArg (· * p i) (step i),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (y i % 3)) (pos i).le]
  have hi : Antitone U := by
    apply antitone_nat_of_succ_le
    intro i
    apply (div_le_div_iff₀ (pos (i+1)) (pos i)).2
    rw [next]
    nlinarith only [congrArg (· * p i) (step i), mul_le_mul_of_nonneg_right (rem i) (pos i).le]
  have sep (i j : ℕ) : L i ≤ U j := by
    refine (lo (le_max_left i j)).trans (le_trans ?_ (hi (le_max_right i j)))
    exact div_le_div_of_nonneg_right (by simp) (pos _).le
  let α := ⨆ i, L i
  have bound (i : ℕ) : y i ≤ α * p i ∧ α * p i ≤ y i + (1:ℝ) := by
    refine ⟨(div_le_iff₀ (pos i)).mp (le_ciSup (f := L) ?_ i), (le_div_iff₀ (pos i)).mp ?_⟩
    · exact ⟨U 0, by rintro _ ⟨j,rfl⟩; exact sep j 0⟩
    · exact ciSup_le (f := L) (fun j => sep j i)
  have apos : 0 < α := by
    have h := (bound 0).1
    simp [p, y] at h
    exact lt_of_lt_of_le (by exact_mod_cast hn) h
  have interior (i c : ℕ) (hc : c = 0 ∨ c = 1) : α * p i ≠ y i + (c : ℝ) := by
    have dvd (k j : ℕ) (he : α * p j = y j + (c : ℝ)) : 3^k ∣ y j + c := by
      induction k generalizing j with
      | zero => simp
      | succ k ih =>
        have es : α * p (j+1) = y (j+1) + (c : ℝ) := by
          have hs := bound (j+1)
          rw [next] at hs ⊢
          rcases hc with rfl | rfl <;> norm_num at he ⊢ <;>
            linarith [step j, rem j, Nat.cast_nonneg (α := ℝ) (y j % 3)]
        have eq : 5 * (y j + c) = 3 * (y (j+1) + c) := by
          rw [next] at es
          have eqR : (5:ℝ) * (y j + (c:ℝ)) = 3 * (y (j+1) + (c:ℝ)) := by linarith
          exact_mod_cast eqR
        apply ((show Nat.Coprime 3 5 by decide).pow_left (k+1)).dvd_of_dvd_mul_left
        rw [eq, pow_succ']
        exact Nat.mul_dvd_mul_left _ (ih (j+1) es)
    intro e
    have hp : 0 < y i + c := by
      exact_mod_cast (show (0:ℝ) < y i + (c:ℝ) by rw [← e]; exact mul_pos apos (pos i))
    exact (Nat.lt_pow_self (by decide : 1 < 3)).not_ge
      (Nat.le_of_dvd hp (dvd (y i + c) i e))
  refine ⟨α, apos, ?_⟩
  intro j
  have s := bound (j+1)
  have a := interior (j+1) 0 (Or.inl rfl)
  have b := interior (j+1) 1 (Or.inr rfl)
  rw [next] at s a b
  norm_num at a b
  change (↑(y j % 3) : ℝ) / 5 < α * p j - y j ∧
    α * p j - y j < (↑(y j % 3) : ℝ) / 5 + 3 / 5
  constructor
  · linarith only [step j, s.1.lt_of_ne (Ne.symm a)]
  · linarith only [step j, s.2.lt_of_ne b]
