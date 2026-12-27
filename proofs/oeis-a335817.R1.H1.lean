import OMAReductions.R_oeis_a335817_R1

open OMA.S_oeis_a335817

private lemma step_val {m e q : ℕ} (h : m = 2 ^ e * q) (hq : ¬ 2 ∣ q) (hq0 : q ≠ 0) :
    m / 2 ^ padicValNat 2 m = q := by
  haveI : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  rw [h, padicValNat.mul (pow_ne_zero e (by norm_num)) hq0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq, add_zero,
    Nat.mul_div_right q (Nat.pos_of_ne_zero (pow_ne_zero e (by norm_num)))]

private lemma A_vals : A 1 = 1 ∧ A 2 = 3 ∧ A 4 = 7 ∧ A 6 = 9 ∧ A 13 = 5 := by
  have a1 : A 1 = 1 := rfl
  have a2 : A 2 = 3 := by rw [A, a1]; exact step_val (e := 0) (by norm_num) (by norm_num) (by norm_num)
  have a3 : A 3 = 3 := by rw [A, a2]; exact step_val (e := 1) (by norm_num) (by norm_num) (by norm_num)
  have a4 : A 4 = 7 := by rw [A, a3]; exact step_val (e := 0) (by norm_num) (by norm_num) (by norm_num)
  have a5 : A 5 = 3 := by rw [A, a4]; exact step_val (e := 2) (by norm_num) (by norm_num) (by norm_num)
  have a6 : A 6 = 9 := by rw [A, a5]; exact step_val (e := 0) (by norm_num) (by norm_num) (by norm_num)
  have a7 : A 7 = 1 := by rw [A, a6]; exact step_val (e := 4) (by norm_num) (by norm_num) (by norm_num)
  have a8 : A 8 = 9 := by rw [A, a7]; exact step_val (e := 0) (by norm_num) (by norm_num) (by norm_num)
  have a9 : A 9 = 9 := by rw [A, a8]; exact step_val (e := 1) (by norm_num) (by norm_num) (by norm_num)
  have a10 : A 10 = 19 := by rw [A, a9]; exact step_val (e := 0) (by norm_num) (by norm_num) (by norm_num)
  have a11 : A 11 = 15 := by rw [A, a10]; exact step_val (e := 1) (by norm_num) (by norm_num) (by norm_num)
  have a12 : A 12 = 27 := by rw [A, a11]; exact step_val (e := 0) (by norm_num) (by norm_num) (by norm_num)
  have a13 : A 13 = 5 := by rw [A, a12]; exact step_val (e := 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨a1, a2, a4, a6, a13⟩

theorem OMA.solution : OMA.R_oeis_a335817_R1.H1 := by
  obtain ⟨a1, a2, a4, a6, a13⟩ := A_vals
  intro m hodd hle
  rcases hodd with ⟨k, rfl⟩
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by omega, a1⟩
  · exact ⟨2, by omega, a2⟩
  · exact ⟨13, by omega, a13⟩
  · exact ⟨4, by omega, a4⟩
  · exact ⟨6, by omega, a6⟩
