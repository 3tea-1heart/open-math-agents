import OMAReductions.R_CollatzConjecture_collatz_conjecture_R18_H2_R1_H2_R1

-- Proof CollatzConjecture.collatz_conjecture.R18.H2.R1.H2.R1.H1:
-- Every n ∈ (302, 604] with n % 32 ∈ {27, 31} (19 values) has an explicit
-- stopping-time witness k with collatzStep^[k] n < n, verified via chunked stepN
-- (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open CollatzConjecture

private def stepN : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, k + 1 => stepN (collatzStep n) k

private lemma stepN_eq (n k : ℕ) : stepN n k = collatzStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [stepN, Function.iterate_succ_apply, ih]

private lemma stepN_add (n a b : ℕ) :
    stepN n (a + b) = stepN (stepN n a) b := by
  induction a generalizing n with
  | zero => simp [stepN]
  | succ a ih => rw [Nat.succ_add, stepN, stepN, ih]

private lemma wit_315 : ∃ k : ℕ, collatzStep^[k] 315 < 315 := by
  have h : stepN 315 11 = 200 := by decide
  exact ⟨11, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_319 : ∃ k : ℕ, collatzStep^[k] 319 < 319 := by
  have hs0 : stepN 319 20 = 3077 := by decide
  have hs1 : stepN 3077 14 = 244 := by decide
  have htot : stepN 319 34 = 244 := by
    rw [show (34 : ℕ) = 20 + 14 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨34, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_347 : ∃ k : ℕ, collatzStep^[k] 347 < 347 := by
  have h : stepN 347 16 = 248 := by decide
  exact ⟨16, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_351 : ∃ k : ℕ, collatzStep^[k] 351 < 351 := by
  have h : stepN 351 13 = 334 := by decide
  exact ⟨13, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_379 : ∃ k : ℕ, collatzStep^[k] 379 < 379 := by
  have h : stepN 379 13 = 361 := by decide
  exact ⟨13, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_383 : ∃ k : ℕ, collatzStep^[k] 383 < 383 := by
  have h : stepN 383 19 = 205 := by decide
  exact ⟨19, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_411 : ∃ k : ℕ, collatzStep^[k] 411 < 411 := by
  have hs0 : stepN 411 20 = 661 := by decide
  have hs1 : stepN 661 4 = 248 := by decide
  have htot : stepN 411 24 = 248 := by
    rw [show (24 : ℕ) = 20 + 4 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨24, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_415 : ∃ k : ℕ, collatzStep^[k] 415 < 415 := by
  have hs0 : stepN 415 20 = 4000 := by decide
  have hs1 : stepN 4000 4 = 250 := by decide
  have htot : stepN 415 24 = 250 := by
    rw [show (24 : ℕ) = 20 + 4 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨24, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_443 : ∃ k : ℕ, collatzStep^[k] 443 < 443 := by
  have h : stepN 443 11 = 281 := by decide
  exact ⟨11, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_447 : ∃ k : ℕ, collatzStep^[k] 447 < 447 := by
  have hs0 : stepN 447 20 = 4306 := by decide
  have hs1 : stepN 4306 20 = 1151 := by decide
  have hs2 : stepN 1151 20 = 11072 := by decide
  have hs3 : stepN 11072 5 = 346 := by decide
  have htot : stepN 447 65 = 346 := by
    rw [show (65 : ℕ) = 20 + 45 by norm_num, stepN_add, hs0]
    rw [show (45 : ℕ) = 20 + 25 by norm_num, stepN_add, hs1]
    rw [show (25 : ℕ) = 20 + 5 by norm_num, stepN_add, hs2]
    rw [hs3]
  exact ⟨65, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_475 : ∃ k : ℕ, collatzStep^[k] 475 < 475 := by
  have h : stepN 475 13 = 452 := by decide
  exact ⟨13, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_479 : ∃ k : ℕ, collatzStep^[k] 479 < 479 := by
  have hs0 : stepN 479 20 = 4616 := by decide
  have hs1 : stepN 4616 6 = 433 := by decide
  have htot : stepN 479 26 = 433 := by
    rw [show (26 : ℕ) = 20 + 6 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨26, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_507 : ∃ k : ℕ, collatzStep^[k] 507 < 507 := by
  have h : stepN 507 16 = 362 := by decide
  exact ⟨16, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_511 : ∃ k : ℕ, collatzStep^[k] 511 < 511 := by
  have hs0 : stepN 511 20 = 29524 := by decide
  have hs1 : stepN 29524 9 = 346 := by decide
  have htot : stepN 511 29 = 346 := by
    rw [show (29 : ℕ) = 20 + 9 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨29, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_539 : ∃ k : ℕ, collatzStep^[k] 539 < 539 := by
  have hs0 : stepN 539 20 = 866 := by decide
  have hs1 : stepN 866 1 = 433 := by decide
  have htot : stepN 539 21 = 433 := by
    rw [show (21 : ℕ) = 20 + 1 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨21, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_543 : ∃ k : ℕ, collatzStep^[k] 543 < 543 := by
  have hs0 : stepN 543 20 = 872 := by decide
  have hs1 : stepN 872 1 = 436 := by decide
  have htot : stepN 543 21 = 436 := by
    rw [show (21 : ℕ) = 20 + 1 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨21, by rw [← stepN_eq, htot]; norm_num⟩
private lemma wit_571 : ∃ k : ℕ, collatzStep^[k] 571 < 571 := by
  have h : stepN 571 11 = 362 := by decide
  exact ⟨11, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_575 : ∃ k : ℕ, collatzStep^[k] 575 < 575 := by
  have h : stepN 575 16 = 410 := by decide
  exact ⟨16, by rw [← stepN_eq, h]; norm_num⟩
private lemma wit_603 : ∃ k : ℕ, collatzStep^[k] 603 < 603 := by
  have hs0 : stepN 603 20 = 5812 := by decide
  have hs1 : stepN 5812 6 = 545 := by decide
  have htot : stepN 603 26 = 545 := by
    rw [show (26 : ℕ) = 20 + 6 by norm_num, stepN_add, hs0]
    rw [hs1]
  exact ⟨26, by rw [← stepN_eq, htot]; norm_num⟩

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  if h0 : n = 315 then
    rw [h0]; exact wit_315
  else
  if h1 : n = 319 then
    rw [h1]; exact wit_319
  else
  if h2 : n = 347 then
    rw [h2]; exact wit_347
  else
  if h3 : n = 351 then
    rw [h3]; exact wit_351
  else
  if h4 : n = 379 then
    rw [h4]; exact wit_379
  else
  if h5 : n = 383 then
    rw [h5]; exact wit_383
  else
  if h6 : n = 411 then
    rw [h6]; exact wit_411
  else
  if h7 : n = 415 then
    rw [h7]; exact wit_415
  else
  if h8 : n = 443 then
    rw [h8]; exact wit_443
  else
  if h9 : n = 447 then
    rw [h9]; exact wit_447
  else
  if h10 : n = 475 then
    rw [h10]; exact wit_475
  else
  if h11 : n = 479 then
    rw [h11]; exact wit_479
  else
  if h12 : n = 507 then
    rw [h12]; exact wit_507
  else
  if h13 : n = 511 then
    rw [h13]; exact wit_511
  else
  if h14 : n = 539 then
    rw [h14]; exact wit_539
  else
  if h15 : n = 543 then
    rw [h15]; exact wit_543
  else
  if h16 : n = 571 then
    rw [h16]; exact wit_571
  else
  if h17 : n = 575 then
    rw [h17]; exact wit_575
  else
  have hn : n = 603 := by omega
  rw [hn]; exact wit_603
