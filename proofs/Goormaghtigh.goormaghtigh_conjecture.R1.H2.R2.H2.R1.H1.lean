import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2_H2_R1

-- Step Goormaghtigh.goormaghtigh_conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Goormaghtigh.goormaghtigh_conjecture.R1.H2.R2.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ x y n : ℕ, x ≤ 300 → 4 ≤ y → Even y → y < x → 6 ≤ n → Even n → y ∣ x * (x + 1) →     x ^ 2 + x + 1 = Goormaghtigh.repunit y n →     x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191

-- No x ≤ 300 has x^2+x+1 equal to one of the repunits that fit below 300^2+300+1.
set_option maxRecDepth 100000 in
lemma goor_aux : ∀ x : ℕ, x < 301 →
    x ^ 2 + x + 1 ≠ 1365 ∧ x ^ 2 + x + 1 ≠ 21845 ∧ x ^ 2 + x + 1 ≠ 9331 ∧
      x ^ 2 + x + 1 ≠ 37449 := by
  decide

theorem OMA.solution :
    OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro x y n hx hy hye _ hn hne _ h
  exfalso
  -- the top term of the repunit is below the sum
  have key : y ^ (n - 1) ≤ Goormaghtigh.repunit y n := by
    unfold Goormaghtigh.repunit
    exact Finset.single_le_sum (f := fun i => y ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hb : x ^ 2 + x + 1 ≤ 90301 := by nlinarith
  have hp : y ^ (n - 1) ≤ 90301 := by omega
  have hy9 : y ≤ 9 := by
    by_contra hc
    have h1 : 10 ^ (n - 1) ≤ y ^ (n - 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : 10 ^ 5 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn9 : n ≤ 9 := by
    by_contra hc
    have h1 : 4 ^ (n - 1) ≤ y ^ (n - 1) := Nat.pow_le_pow_left hy _
    have h2 : 4 ^ 9 ≤ 4 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ha := goor_aux x (by omega)
  interval_cases y <;> interval_cases n <;>
    first
    | exact absurd hye (by decide)
    | exact absurd hne (by decide)
    | (simp [Goormaghtigh.repunit, Finset.sum_range_succ] at h
       generalize x ^ 2 = t at h ha hb
       omega)
