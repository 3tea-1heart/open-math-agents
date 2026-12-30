import OMAReductions.R_oeis_a217621_R2_H2_R1

open OMA.S_oeis_a217621 (f)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_notPrime (m d : ℕ) (hd : d ∣ m)
    (h1 : 1 < d) (h2 : d < m) : ¬ m.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

-- Little-endian binary exponents. This avoids reducing a huge unary power.
private def a217_exp : List Bool → ℕ
  | [] => 0
  | bit :: bs => a217_exp bs * 2 + (if bit then 1 else 0)

private def a217_two : List Bool → ℕ
  | [] => 1
  | bit :: bs => (a217_two bs) ^ 2 * (if bit then 2 else 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_two_eq (bs : List Bool) :
    a217_two bs = 2 ^ a217_exp bs := by
  induction bs with
  | nil => rfl
  | cons bit bs ih =>
      cases bit <;> simp [a217_two, a217_exp, ih, pow_add, pow_mul]

-- Case analysis forces the intermediate Nat instead of carrying a long
-- nested unevaluated computation into the next half of the recurrence.
private def a217_bind (a : ℕ) (g : ℕ → ℕ) : ℕ :=
  match a with
  | 0 => g 0
  | k + 1 => g (k + 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_bind_eq (a : ℕ) (g : ℕ → ℕ) :
    a217_bind a g = g a := by
  cases a <;> rfl

open LucasLehmer.norm_num_ext

private def a217_step (b q a : ℕ) : ℕ :=
  a217_bind (a ^ 2 + (q - 2)) (fun x =>
    ((x >>> b) + (x &&& q)) % q)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_step_eq (p a : ℕ) :
    a217_step p (2 ^ p - 1) a =
      (a ^ 2 + (2 ^ p - 1 - 2)) % (2 ^ p - 1) := by
  simp only [a217_step, a217_bind_eq, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]
  exact (modEq_mersenne p (a ^ 2 + (2 ^ p - 1 - 2))).symm

private def a217_pow (b q : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a217_step b q a
  | k + 1, a => a217_bind (a217_pow b q k a) (a217_pow b q k)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_pow_eq (p k n : ℕ) :
    a217_pow p (2 ^ p - 1) k (sModNat (2 ^ p - 1) n) =
      sModNat (2 ^ p - 1) (n + 2 ^ k) := by
  induction k generalizing n with
  | zero =>
      simp only [a217_pow, pow_zero, a217_step_eq, sModNat]
  | succ k ih =>
      simp only [a217_pow, a217_bind_eq, ih, pow_succ, Nat.mul_two, Nat.add_assoc]

private def a217_bits (b q : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | k :: ks, a => a217_bind (a217_pow b q k a) (a217_bits b q ks)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_bits_eq (p : ℕ) (ks : List ℕ) (n : ℕ) :
    a217_bits p (2 ^ p - 1) ks (sModNat (2 ^ p - 1) n) =
      sModNat (2 ^ p - 1) (n + (ks.map (fun k => 2 ^ k)).sum) := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih =>
      simp only [a217_bits, a217_bind_eq, List.map_cons, List.sum_cons,
        a217_pow_eq, ih, Nat.add_assoc]

private def a217_residue (p b : ℕ) (ks : List ℕ) : ℕ :=
  a217_bind b (fun B =>
    a217_bind (B - 1) (fun Q => a217_bits p Q ks (4 % Q)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_ll_nonprime (p b : ℕ) (hpow : b = 2 ^ p)
    (hp : 3 ≤ p) (hb : Nat.blt 1 p = true) (ks : List ℕ)
    (hs : (ks.map (fun k => 2 ^ k)).sum = p - 2)
    (hc : Nat.ble 1 (a217_residue p b ks) = true) :
    ¬ Nat.Prime (2 ^ p - 1) := by
  intro h
  have hp2 : 2 ≤ p := by omega
  have hcalc : a217_bits p (2 ^ p - 1) ks (4 % (2 ^ p - 1)) =
      sModNat (2 ^ p - 1) (p - 2) := by
    simpa only [sModNat, Nat.zero_add, hs] using (a217_bits_eq p ks 0)
  simp only [a217_residue, a217_bind_eq, hpow, hcalc] at hc
  rw [Nat.ble_eq] at hc
  have ht : LucasLehmer.LucasLehmerTest p :=
    lucas_lehmer_necessity p hp h
  rw [LucasLehmer.LucasLehmerTest,
    LucasLehmer.residue_eq_zero_iff_sMod_eq_zero p hp2,
    ← sModNat_eq_sMod p _ hp2] at ht
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_factor_nonprime (p b d : ℕ) (hb : b = 2 ^ p)
    (hd : d ∣ b - 1) (h1 : 1 < d) (h2 : d < b - 1) :
    ¬ Nat.Prime (2 ^ p - 1) := by
  rw [← hb]
  exact a217_notPrime (b - 1) d hd h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_case_yes (k p : ℕ) (hf : f (3 * k) = p)
    (hn : ¬ Nat.Prime (2 ^ p - 1)) : ¬ Nat.Prime (2 ^ f (3 * k) - 1) := by
  rw [hf]
  exact hn

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_case_no (k p : ℕ) (hf : f (3 * k) = p)
    (hn : ¬ p.Prime) (hp : (f (3 * k)).Prime) :
    ¬ Nat.Prime (2 ^ f (3 * k) - 1) := by
  rw [hf] at hp
  exact False.elim (hn hp)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_bits_append (b q : ℕ) (xs ys : List ℕ) (a : ℕ) :
    a217_bits b q (xs ++ ys) a =
      a217_bits b q ys (a217_bits b q xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.cons_append, a217_bits, a217_bind_eq, ih]

private def a217_run (e b : ℕ) (ks : List ℕ) (a : ℕ) : ℕ :=
  a217_bind b (fun B => a217_bind (B - 1) (fun Q =>
    a217_bind a (a217_bits e Q ks)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000 in
private theorem a217_run_eq (e b : ℕ) (ks : List ℕ) (a : ℕ) :
    a217_run e b ks a = a217_bits e (b - 1) ks a := by
  simp only [a217_run, a217_bind_eq]


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m43 : ¬ Nat.Prime (2 ^ 43 - 1) := by
  have he : a217_exp [true, true, false, true, false, true] = 43 := by decide
  have hb : a217_two [true, true, false, true, false, true] = 2 ^ 43 := by
    exact (a217_two_eq [true, true, false, true, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 43 (a217_two [true, true, false, true, false, true]) 431 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m331 : ¬ Nat.Prime (2 ^ 331 - 1) := by
  have he : a217_exp [true, true, false, true, false, false, true, false, true] = 331 := by decide
  have hb : a217_two [true, true, false, true, false, false, true, false, true] = 2 ^ 331 := by
    exact (a217_two_eq [true, true, false, true, false, false, true, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 331 (a217_two [true, true, false, true, false, false, true, false, true]) 16937389168607 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m2311 : ¬ Nat.Prime (2 ^ 2311 - 1) := by
  have he : a217_exp [true, true, true, false, false, false, false, false, true, false, false, true] = 2311 := by decide
  have hb : a217_two [true, true, true, false, false, false, false, false, true, false, false, true] = 2 ^ 2311 := by
    exact (a217_two_eq [true, true, true, false, false, false, false, false, true, false, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 2311 (a217_two [true, true, true, false, false, false, false, false, true, false, false, true]) 77567729423209 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m3931 : ¬ Nat.Prime (2 ^ 3931 - 1) := by
  have he : a217_exp [true, true, false, true, true, false, true, false, true, true, true, true] = 3931 := by decide
  have hb : a217_two [true, true, false, true, true, false, true, false, true, true, true, true] = 2 ^ 3931 := by
    exact (a217_two_eq [true, true, false, true, true, false, true, false, true, true, true, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 3931 (a217_two [true, true, false, true, true, false, true, false, true, true, true, true]) 2618047 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m7351 : ¬ Nat.Prime (2 ^ 7351 - 1) := by
  have he : a217_exp [true, true, true, false, true, true, false, true, false, false, true, true, true] = 7351 := by decide
  have hb : a217_two [true, true, true, false, true, true, false, true, false, false, true, true, true] = 2 ^ 7351 := by
    exact (a217_two_eq [true, true, true, false, true, true, false, true, false, false, true, true, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 7351 (a217_two [true, true, true, false, true, true, false, true, false, false, true, true, true]) 68395426428631245237167716855062743466651615583157434009 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m8971 : ¬ Nat.Prime (2 ^ 8971 - 1) := by
  have he : a217_exp [true, true, false, true, false, false, false, false, true, true, false, false, false, true] = 8971 := by decide
  have hb : a217_two [true, true, false, true, false, false, false, false, true, true, false, false, false, true] = 2 ^ 8971 := by
    exact (a217_two_eq [true, true, false, true, false, false, false, false, true, true, false, false, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 8971 (a217_two [true, true, false, true, false, false, false, false, true, true, false, false, false, true]) 59568301217 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m18043 : ¬ Nat.Prime (2 ^ 18043 - 1) := by
  have he : a217_exp [true, true, false, true, true, true, true, false, false, true, true, false, false, false, true] = 18043 := by decide
  have hb : a217_two [true, true, false, true, true, true, true, false, false, true, true, false, false, false, true] = 2 ^ 18043 := by
    exact (a217_two_eq [true, true, false, true, true, true, true, false, false, true, true, false, false, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 18043 (a217_two [true, true, false, true, true, true, true, false, false, true, true, false, false, false, true]) 4330321 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m19231 : ¬ Nat.Prime (2 ^ 19231 - 1) := by
  have he : a217_exp [true, true, true, true, true, false, false, false, true, true, false, true, false, false, true] = 19231 := by decide
  have hb : a217_two [true, true, true, true, true, false, false, false, true, true, false, true, false, false, true] = 2 ^ 19231 := by
    exact (a217_two_eq [true, true, true, true, true, false, false, false, true, true, false, true, false, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 19231 (a217_two [true, true, true, true, true, false, false, false, true, true, false, true, false, false, true]) 874034145138805336001 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m23011 : ¬ Nat.Prime (2 ^ 23011 - 1) := by
  have he : a217_exp [true, true, false, false, false, true, true, true, true, false, false, true, true, false, true] = 23011 := by decide
  have hb : a217_two [true, true, false, false, false, true, true, true, true, false, false, true, true, false, true] = 2 ^ 23011 := by
    exact (a217_two_eq [true, true, false, false, false, true, true, true, true, false, false, true, true, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 23011 (a217_two [true, true, false, false, false, true, true, true, true, false, false, true, true, false, true]) 240890791567 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m31543 : ¬ Nat.Prime (2 ^ 31543 - 1) := by
  have he : a217_exp [true, true, true, false, true, true, false, false, true, true, false, true, true, true, true] = 31543 := by decide
  have hb : a217_two [true, true, true, false, true, true, false, false, true, true, false, true, true, true, true] = 2 ^ 31543 := by
    exact (a217_two_eq [true, true, true, false, true, true, false, false, true, true, false, true, true, true, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 31543 (a217_two [true, true, true, false, true, true, false, false, true, true, false, true, true, true, true]) 477687193 hb
    (by decide) (by decide) (by decide)

private def a217_b33091 : ℕ := a217_two [true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_b_eq33091 : a217_b33091 = 2 ^ 33091 := by
  have he : a217_exp [true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true] = 33091 := by decide
  exact (a217_two_eq [true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true]).trans (congrArg (fun x : ℕ => 2 ^ x) he)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_start33091 : 4 % (a217_b33091 - 1) = 4 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z33091_0 : {v : ℕ // a217_run 33091 a217_b33091 [13] 4 = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz33091_0 : a217_bits 33091 (a217_b33091 - 1) [13] 4 = z33091_0.val :=
  (a217_run_eq _ _ _ _).symm.trans z33091_0.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z33091_1 : {v : ℕ // a217_run 33091 a217_b33091 [13] z33091_0.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz33091_1 : a217_bits 33091 (a217_b33091 - 1) [13] z33091_0.val = z33091_1.val :=
  (a217_run_eq _ _ _ _).symm.trans z33091_1.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z33091_2 : {v : ℕ // a217_run 33091 a217_b33091 [13] z33091_1.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz33091_2 : a217_bits 33091 (a217_b33091 - 1) [13] z33091_1.val = z33091_2.val :=
  (a217_run_eq _ _ _ _).symm.trans z33091_2.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z33091_3 : {v : ℕ // a217_run 33091 a217_b33091 [13] z33091_2.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz33091_3 : a217_bits 33091 (a217_b33091 - 1) [13] z33091_2.val = z33091_3.val :=
  (a217_run_eq _ _ _ _).symm.trans z33091_3.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_end33091 : Nat.ble 1 (a217_bits 33091 (a217_b33091 - 1) [0, 6, 8] z33091_3.val) = true := by
  rw [← a217_run_eq 33091 a217_b33091 [0, 6, 8] z33091_3.val]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m33091 : ¬ Nat.Prime (2 ^ 33091 - 1) := by
  apply a217_ll_nonprime 33091 a217_b33091 a217_b_eq33091 (by decide) (by decide) ([13] ++ [13] ++ [13] ++ [13] ++ [0, 6, 8])
  · decide
  · simpa only [a217_residue, a217_bind_eq, a217_bits_append, a217_start33091, hz33091_0, hz33091_1, hz33091_2, hz33091_3] using a217_end33091


private def a217_b37951 : ℕ := a217_two [true, true, true, true, true, true, false, false, false, false, true, false, true, false, false, true]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_b_eq37951 : a217_b37951 = 2 ^ 37951 := by
  have he : a217_exp [true, true, true, true, true, true, false, false, false, false, true, false, true, false, false, true] = 37951 := by decide
  exact (a217_two_eq [true, true, true, true, true, true, false, false, false, false, true, false, true, false, false, true]).trans (congrArg (fun x : ℕ => 2 ^ x) he)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_start37951 : 4 % (a217_b37951 - 1) = 4 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z37951_0 : {v : ℕ // a217_run 37951 a217_b37951 [13] 4 = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz37951_0 : a217_bits 37951 (a217_b37951 - 1) [13] 4 = z37951_0.val :=
  (a217_run_eq _ _ _ _).symm.trans z37951_0.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z37951_1 : {v : ℕ // a217_run 37951 a217_b37951 [13] z37951_0.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz37951_1 : a217_bits 37951 (a217_b37951 - 1) [13] z37951_0.val = z37951_1.val :=
  (a217_run_eq _ _ _ _).symm.trans z37951_1.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z37951_2 : {v : ℕ // a217_run 37951 a217_b37951 [13] z37951_1.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz37951_2 : a217_bits 37951 (a217_b37951 - 1) [13] z37951_1.val = z37951_2.val :=
  (a217_run_eq _ _ _ _).symm.trans z37951_2.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z37951_3 : {v : ℕ // a217_run 37951 a217_b37951 [13] z37951_2.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz37951_3 : a217_bits 37951 (a217_b37951 - 1) [13] z37951_2.val = z37951_3.val :=
  (a217_run_eq _ _ _ _).symm.trans z37951_3.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_end37951 : Nat.ble 1 (a217_bits 37951 (a217_b37951 - 1) [0, 2, 3, 4, 5, 10, 12] z37951_3.val) = true := by
  rw [← a217_run_eq 37951 a217_b37951 [0, 2, 3, 4, 5, 10, 12] z37951_3.val]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m37951 : ¬ Nat.Prime (2 ^ 37951 - 1) := by
  apply a217_ll_nonprime 37951 a217_b37951 a217_b_eq37951 (by decide) (by decide) ([13] ++ [13] ++ [13] ++ [13] ++ [0, 2, 3, 4, 5, 10, 12])
  · decide
  · simpa only [a217_residue, a217_bind_eq, a217_bits_append, a217_start37951, hz37951_0, hz37951_1, hz37951_2, hz37951_3] using a217_end37951



set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m46771 : ¬ Nat.Prime (2 ^ 46771 - 1) := by
  have he : a217_exp [true, true, false, false, true, true, false, true, false, true, true, false, true, true, false, true] = 46771 := by decide
  have hb : a217_two [true, true, false, false, true, true, false, true, false, true, true, false, true, true, false, true] = 2 ^ 46771 := by
    exact (a217_two_eq [true, true, false, false, true, true, false, true, false, true, true, false, true, true, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 46771 (a217_two [true, true, false, false, true, true, false, true, false, true, true, false, true, true, false, true]) 15868558423 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m50551 : ¬ Nat.Prime (2 ^ 50551 - 1) := by
  have he : a217_exp [true, true, true, false, true, true, true, false, true, false, true, false, false, false, true, true] = 50551 := by decide
  have hb : a217_two [true, true, true, false, true, true, true, false, true, false, true, false, false, false, true, true] = 2 ^ 50551 := by
    exact (a217_two_eq [true, true, true, false, true, true, true, false, true, false, true, false, false, false, true, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 50551 (a217_two [true, true, true, false, true, true, true, false, true, false, true, false, false, false, true, true]) 195194958147990198019456211145724078969 hb
    (by decide) (by decide) (by decide)

private def a217_b58543 : ℕ := a217_two [true, true, true, true, false, true, false, true, false, false, true, false, false, true, true, true]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_b_eq58543 : a217_b58543 = 2 ^ 58543 := by
  have he : a217_exp [true, true, true, true, false, true, false, true, false, false, true, false, false, true, true, true] = 58543 := by decide
  exact (a217_two_eq [true, true, true, true, false, true, false, true, false, false, true, false, false, true, true, true]).trans (congrArg (fun x : ℕ => 2 ^ x) he)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_start58543 : 4 % (a217_b58543 - 1) = 4 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_0 : {v : ℕ // a217_run 58543 a217_b58543 [13] 4 = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_0 : a217_bits 58543 (a217_b58543 - 1) [13] 4 = z58543_0.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_0.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_1 : {v : ℕ // a217_run 58543 a217_b58543 [13] z58543_0.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_1 : a217_bits 58543 (a217_b58543 - 1) [13] z58543_0.val = z58543_1.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_1.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_2 : {v : ℕ // a217_run 58543 a217_b58543 [13] z58543_1.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_2 : a217_bits 58543 (a217_b58543 - 1) [13] z58543_1.val = z58543_2.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_2.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_3 : {v : ℕ // a217_run 58543 a217_b58543 [13] z58543_2.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_3 : a217_bits 58543 (a217_b58543 - 1) [13] z58543_2.val = z58543_3.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_3.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_4 : {v : ℕ // a217_run 58543 a217_b58543 [13] z58543_3.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_4 : a217_bits 58543 (a217_b58543 - 1) [13] z58543_3.val = z58543_4.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_4.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_5 : {v : ℕ // a217_run 58543 a217_b58543 [13] z58543_4.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_5 : a217_bits 58543 (a217_b58543 - 1) [13] z58543_4.val = z58543_5.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_5.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z58543_6 : {v : ℕ // a217_run 58543 a217_b58543 [13] z58543_5.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz58543_6 : a217_bits 58543 (a217_b58543 - 1) [13] z58543_5.val = z58543_6.val :=
  (a217_run_eq _ _ _ _).symm.trans z58543_6.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_end58543 : Nat.ble 1 (a217_bits 58543 (a217_b58543 - 1) [0, 2, 3, 5, 7, 10] z58543_6.val) = true := by
  rw [← a217_run_eq 58543 a217_b58543 [0, 2, 3, 5, 7, 10] z58543_6.val]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m58543 : ¬ Nat.Prime (2 ^ 58543 - 1) := by
  apply a217_ll_nonprime 58543 a217_b58543 a217_b_eq58543 (by decide) (by decide) ([13] ++ [13] ++ [13] ++ [13] ++ [13] ++ [13] ++ [13] ++ [0, 2, 3, 5, 7, 10])
  · decide
  · simpa only [a217_residue, a217_bind_eq, a217_bits_append, a217_start58543, hz58543_0, hz58543_1, hz58543_2, hz58543_3, hz58543_4, hz58543_5, hz58543_6] using a217_end58543



set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m60631 : ¬ Nat.Prime (2 ^ 60631 - 1) := by
  have he : a217_exp [true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true] = 60631 := by decide
  have hb : a217_two [true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true] = 2 ^ 60631 := by
    exact (a217_two_eq [true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 60631 (a217_two [true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true]) 606311 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m81043 : ¬ Nat.Prime (2 ^ 81043 - 1) := by
  have he : a217_exp [true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, false, true] = 81043 := by decide
  have hb : a217_two [true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, false, true] = 2 ^ 81043 := by
    exact (a217_two_eq [true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 81043 (a217_two [true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, false, true]) 2755463 hb
    (by decide) (by decide) (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m133711 : ¬ Nat.Prime (2 ^ 133711 - 1) := by
  have he : a217_exp [true, true, true, true, false, false, true, false, false, true, false, true, false, false, false, false, false, true] = 133711 := by decide
  have hb : a217_two [true, true, true, true, false, false, true, false, false, true, false, true, false, false, false, false, false, true] = 2 ^ 133711 := by
    exact (a217_two_eq [true, true, true, true, false, false, true, false, false, true, false, true, false, false, false, false, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 133711 (a217_two [true, true, true, true, false, false, true, false, false, true, false, true, false, false, false, false, false, true]) 11766569 hb
    (by decide) (by decide) (by decide)

private def a217_b149731 : ℕ := a217_two [true, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_b_eq149731 : a217_b149731 = 2 ^ 149731 := by
  have he : a217_exp [true, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true] = 149731 := by decide
  exact (a217_two_eq [true, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true]).trans (congrArg (fun x : ℕ => 2 ^ x) he)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_start149731 : 4 % (a217_b149731 - 1) = 4 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_0 : {v : ℕ // a217_run 149731 a217_b149731 [11] 4 = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_0 : a217_bits 149731 (a217_b149731 - 1) [11] 4 = z149731_0.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_0.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_1 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_0.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_1 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_0.val = z149731_1.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_1.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_2 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_1.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_2 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_1.val = z149731_2.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_2.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_3 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_2.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_3 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_2.val = z149731_3.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_3.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_4 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_3.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_4 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_3.val = z149731_4.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_4.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_5 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_4.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_5 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_4.val = z149731_5.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_5.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_6 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_5.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_6 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_5.val = z149731_6.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_6.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_7 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_6.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_7 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_6.val = z149731_7.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_7.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_8 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_7.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_8 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_7.val = z149731_8.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_8.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_9 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_8.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_9 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_8.val = z149731_9.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_9.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_10 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_9.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_10 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_9.val = z149731_10.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_10.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_11 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_10.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_11 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_10.val = z149731_11.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_11.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_12 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_11.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_12 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_11.val = z149731_12.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_12.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_13 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_12.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_13 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_12.val = z149731_13.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_13.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_14 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_13.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_14 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_13.val = z149731_14.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_14.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_15 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_14.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_15 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_14.val = z149731_15.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_15.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_16 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_15.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_16 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_15.val = z149731_16.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_16.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_17 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_16.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_17 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_16.val = z149731_17.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_17.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_18 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_17.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_18 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_17.val = z149731_18.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_18.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_19 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_18.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_19 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_18.val = z149731_19.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_19.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_20 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_19.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_20 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_19.val = z149731_20.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_20.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_21 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_20.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_21 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_20.val = z149731_21.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_21.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_22 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_21.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_22 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_21.val = z149731_22.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_22.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_23 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_22.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_23 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_22.val = z149731_23.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_23.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_24 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_23.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_24 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_23.val = z149731_24.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_24.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_25 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_24.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_25 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_24.val = z149731_25.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_25.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_26 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_25.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_26 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_25.val = z149731_26.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_26.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_27 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_26.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_27 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_26.val = z149731_27.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_27.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_28 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_27.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_28 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_27.val = z149731_28.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_28.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_29 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_28.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_29 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_28.val = z149731_29.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_29.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_30 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_29.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_30 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_29.val = z149731_30.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_30.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_31 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_30.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_31 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_30.val = z149731_31.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_31.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_32 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_31.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_32 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_31.val = z149731_32.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_32.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_33 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_32.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_33 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_32.val = z149731_33.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_33.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_34 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_33.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_34 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_33.val = z149731_34.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_34.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_35 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_34.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_35 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_34.val = z149731_35.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_35.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_36 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_35.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_36 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_35.val = z149731_36.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_36.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_37 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_36.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_37 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_36.val = z149731_37.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_37.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_38 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_37.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_38 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_37.val = z149731_38.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_38.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_39 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_38.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_39 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_38.val = z149731_39.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_39.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_40 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_39.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_40 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_39.val = z149731_40.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_40.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_41 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_40.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_41 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_40.val = z149731_41.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_41.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_42 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_41.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_42 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_41.val = z149731_42.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_42.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_43 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_42.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_43 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_42.val = z149731_43.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_43.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_44 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_43.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_44 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_43.val = z149731_44.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_44.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_45 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_44.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_45 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_44.val = z149731_45.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_45.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_46 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_45.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_46 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_45.val = z149731_46.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_46.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_47 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_46.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_47 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_46.val = z149731_47.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_47.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_48 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_47.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_48 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_47.val = z149731_48.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_48.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_49 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_48.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_49 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_48.val = z149731_49.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_49.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_50 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_49.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_50 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_49.val = z149731_50.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_50.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_51 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_50.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_51 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_50.val = z149731_51.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_51.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_52 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_51.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_52 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_51.val = z149731_52.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_52.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_53 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_52.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_53 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_52.val = z149731_53.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_53.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_54 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_53.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_54 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_53.val = z149731_54.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_54.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_55 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_54.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_55 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_54.val = z149731_55.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_55.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_56 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_55.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_56 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_55.val = z149731_56.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_56.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_57 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_56.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_57 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_56.val = z149731_57.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_57.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_58 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_57.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_58 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_57.val = z149731_58.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_58.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_59 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_58.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_59 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_58.val = z149731_59.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_59.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_60 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_59.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_60 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_59.val = z149731_60.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_60.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_61 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_60.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_61 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_60.val = z149731_61.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_61.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_62 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_61.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_62 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_61.val = z149731_62.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_62.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_63 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_62.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_63 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_62.val = z149731_63.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_63.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_64 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_63.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_64 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_63.val = z149731_64.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_64.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_65 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_64.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_65 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_64.val = z149731_65.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_65.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_66 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_65.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_66 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_65.val = z149731_66.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_66.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_67 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_66.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_67 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_66.val = z149731_67.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_67.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_68 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_67.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_68 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_67.val = z149731_68.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_68.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_69 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_68.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_69 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_68.val = z149731_69.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_69.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_70 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_69.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_70 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_69.val = z149731_70.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_70.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_71 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_70.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_71 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_70.val = z149731_71.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_71.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z149731_72 : {v : ℕ // a217_run 149731 a217_b149731 [11] z149731_71.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz149731_72 : a217_bits 149731 (a217_b149731 - 1) [11] z149731_71.val = z149731_72.val :=
  (a217_run_eq _ _ _ _).symm.trans z149731_72.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_end149731 : Nat.ble 1 (a217_bits 149731 (a217_b149731 - 1) [0, 5, 6, 7] z149731_72.val) = true := by
  rw [← a217_run_eq 149731 a217_b149731 [0, 5, 6, 7] z149731_72.val]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m149731 : ¬ Nat.Prime (2 ^ 149731 - 1) := by
  apply a217_ll_nonprime 149731 a217_b149731 a217_b_eq149731 (by decide) (by decide) ([11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [0, 5, 6, 7])
  · decide
  · simpa only [a217_residue, a217_bind_eq, a217_bits_append, a217_start149731, hz149731_0, hz149731_1, hz149731_2, hz149731_3, hz149731_4, hz149731_5, hz149731_6, hz149731_7, hz149731_8, hz149731_9, hz149731_10, hz149731_11, hz149731_12, hz149731_13, hz149731_14, hz149731_15, hz149731_16, hz149731_17, hz149731_18, hz149731_19, hz149731_20, hz149731_21, hz149731_22, hz149731_23, hz149731_24, hz149731_25, hz149731_26, hz149731_27, hz149731_28, hz149731_29, hz149731_30, hz149731_31, hz149731_32, hz149731_33, hz149731_34, hz149731_35, hz149731_36, hz149731_37, hz149731_38, hz149731_39, hz149731_40, hz149731_41, hz149731_42, hz149731_43, hz149731_44, hz149731_45, hz149731_46, hz149731_47, hz149731_48, hz149731_49, hz149731_50, hz149731_51, hz149731_52, hz149731_53, hz149731_54, hz149731_55, hz149731_56, hz149731_57, hz149731_58, hz149731_59, hz149731_60, hz149731_61, hz149731_62, hz149731_63, hz149731_64, hz149731_65, hz149731_66, hz149731_67, hz149731_68, hz149731_69, hz149731_70, hz149731_71, hz149731_72] using a217_end149731


private def a217_b173671 : ℕ := a217_two [true, true, true, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_b_eq173671 : a217_b173671 = 2 ^ 173671 := by
  have he : a217_exp [true, true, true, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true] = 173671 := by decide
  exact (a217_two_eq [true, true, true, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true]).trans (congrArg (fun x : ℕ => 2 ^ x) he)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_start173671 : 4 % (a217_b173671 - 1) = 4 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_0 : {v : ℕ // a217_run 173671 a217_b173671 [11] 4 = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_0 : a217_bits 173671 (a217_b173671 - 1) [11] 4 = z173671_0.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_0.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_1 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_0.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_1 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_0.val = z173671_1.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_1.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_2 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_1.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_2 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_1.val = z173671_2.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_2.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_3 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_2.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_3 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_2.val = z173671_3.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_3.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_4 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_3.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_4 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_3.val = z173671_4.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_4.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_5 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_4.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_5 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_4.val = z173671_5.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_5.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_6 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_5.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_6 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_5.val = z173671_6.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_6.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_7 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_6.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_7 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_6.val = z173671_7.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_7.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_8 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_7.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_8 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_7.val = z173671_8.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_8.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_9 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_8.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_9 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_8.val = z173671_9.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_9.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_10 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_9.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_10 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_9.val = z173671_10.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_10.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_11 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_10.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_11 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_10.val = z173671_11.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_11.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_12 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_11.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_12 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_11.val = z173671_12.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_12.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_13 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_12.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_13 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_12.val = z173671_13.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_13.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_14 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_13.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_14 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_13.val = z173671_14.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_14.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_15 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_14.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_15 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_14.val = z173671_15.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_15.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_16 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_15.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_16 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_15.val = z173671_16.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_16.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_17 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_16.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_17 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_16.val = z173671_17.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_17.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_18 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_17.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_18 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_17.val = z173671_18.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_18.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_19 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_18.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_19 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_18.val = z173671_19.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_19.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_20 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_19.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_20 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_19.val = z173671_20.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_20.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_21 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_20.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_21 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_20.val = z173671_21.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_21.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_22 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_21.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_22 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_21.val = z173671_22.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_22.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_23 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_22.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_23 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_22.val = z173671_23.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_23.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_24 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_23.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_24 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_23.val = z173671_24.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_24.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_25 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_24.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_25 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_24.val = z173671_25.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_25.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_26 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_25.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_26 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_25.val = z173671_26.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_26.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_27 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_26.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_27 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_26.val = z173671_27.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_27.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_28 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_27.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_28 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_27.val = z173671_28.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_28.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_29 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_28.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_29 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_28.val = z173671_29.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_29.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_30 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_29.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_30 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_29.val = z173671_30.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_30.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_31 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_30.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_31 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_30.val = z173671_31.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_31.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_32 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_31.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_32 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_31.val = z173671_32.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_32.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_33 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_32.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_33 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_32.val = z173671_33.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_33.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_34 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_33.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_34 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_33.val = z173671_34.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_34.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_35 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_34.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_35 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_34.val = z173671_35.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_35.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_36 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_35.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_36 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_35.val = z173671_36.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_36.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_37 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_36.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_37 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_36.val = z173671_37.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_37.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_38 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_37.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_38 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_37.val = z173671_38.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_38.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_39 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_38.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_39 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_38.val = z173671_39.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_39.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_40 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_39.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_40 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_39.val = z173671_40.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_40.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_41 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_40.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_41 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_40.val = z173671_41.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_41.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_42 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_41.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_42 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_41.val = z173671_42.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_42.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_43 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_42.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_43 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_42.val = z173671_43.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_43.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_44 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_43.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_44 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_43.val = z173671_44.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_44.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_45 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_44.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_45 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_44.val = z173671_45.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_45.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_46 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_45.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_46 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_45.val = z173671_46.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_46.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_47 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_46.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_47 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_46.val = z173671_47.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_47.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_48 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_47.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_48 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_47.val = z173671_48.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_48.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_49 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_48.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_49 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_48.val = z173671_49.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_49.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_50 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_49.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_50 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_49.val = z173671_50.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_50.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_51 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_50.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_51 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_50.val = z173671_51.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_51.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_52 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_51.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_52 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_51.val = z173671_52.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_52.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_53 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_52.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_53 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_52.val = z173671_53.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_53.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_54 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_53.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_54 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_53.val = z173671_54.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_54.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_55 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_54.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_55 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_54.val = z173671_55.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_55.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_56 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_55.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_56 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_55.val = z173671_56.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_56.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_57 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_56.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_57 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_56.val = z173671_57.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_57.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_58 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_57.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_58 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_57.val = z173671_58.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_58.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_59 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_58.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_59 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_58.val = z173671_59.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_59.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_60 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_59.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_60 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_59.val = z173671_60.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_60.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_61 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_60.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_61 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_60.val = z173671_61.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_61.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_62 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_61.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_62 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_61.val = z173671_62.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_62.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_63 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_62.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_63 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_62.val = z173671_63.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_63.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_64 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_63.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_64 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_63.val = z173671_64.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_64.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_65 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_64.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_65 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_64.val = z173671_65.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_65.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_66 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_65.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_66 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_65.val = z173671_66.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_66.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_67 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_66.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_67 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_66.val = z173671_67.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_67.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_68 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_67.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_68 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_67.val = z173671_68.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_68.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_69 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_68.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_69 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_68.val = z173671_69.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_69.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_70 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_69.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_70 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_69.val = z173671_70.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_70.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_71 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_70.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_71 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_70.val = z173671_71.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_71.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_72 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_71.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_72 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_71.val = z173671_72.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_72.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_73 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_72.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_73 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_72.val = z173671_73.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_73.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_74 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_73.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_74 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_73.val = z173671_74.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_74.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_75 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_74.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_75 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_74.val = z173671_75.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_75.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_76 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_75.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_76 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_75.val = z173671_76.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_76.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_77 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_76.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_77 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_76.val = z173671_77.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_77.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_78 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_77.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_78 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_77.val = z173671_78.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_78.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_79 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_78.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_79 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_78.val = z173671_79.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_79.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_80 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_79.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_80 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_79.val = z173671_80.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_80.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_81 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_80.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_81 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_80.val = z173671_81.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_81.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_82 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_81.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_82 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_81.val = z173671_82.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_82.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private def z173671_83 : {v : ℕ // a217_run 173671 a217_b173671 [11] z173671_82.val = v} := by
  refine' ⟨_, ?pr⟩
  case pr => conv => lhs; whnf
private theorem hz173671_83 : a217_bits 173671 (a217_b173671 - 1) [11] z173671_82.val = z173671_83.val :=
  (a217_run_eq _ _ _ _).symm.trans z173671_83.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_end173671 : Nat.ble 1 (a217_bits 173671 (a217_b173671 - 1) [0, 2, 5, 6, 9, 10] z173671_83.val) = true := by
  rw [← a217_run_eq 173671 a217_b173671 [0, 2, 5, 6, 9, 10] z173671_83.val]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m173671 : ¬ Nat.Prime (2 ^ 173671 - 1) := by
  apply a217_ll_nonprime 173671 a217_b173671 a217_b_eq173671 (by decide) (by decide) ([11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [11] ++ [0, 2, 5, 6, 9, 10])
  · decide
  · simpa only [a217_residue, a217_bind_eq, a217_bits_append, a217_start173671, hz173671_0, hz173671_1, hz173671_2, hz173671_3, hz173671_4, hz173671_5, hz173671_6, hz173671_7, hz173671_8, hz173671_9, hz173671_10, hz173671_11, hz173671_12, hz173671_13, hz173671_14, hz173671_15, hz173671_16, hz173671_17, hz173671_18, hz173671_19, hz173671_20, hz173671_21, hz173671_22, hz173671_23, hz173671_24, hz173671_25, hz173671_26, hz173671_27, hz173671_28, hz173671_29, hz173671_30, hz173671_31, hz173671_32, hz173671_33, hz173671_34, hz173671_35, hz173671_36, hz173671_37, hz173671_38, hz173671_39, hz173671_40, hz173671_41, hz173671_42, hz173671_43, hz173671_44, hz173671_45, hz173671_46, hz173671_47, hz173671_48, hz173671_49, hz173671_50, hz173671_51, hz173671_52, hz173671_53, hz173671_54, hz173671_55, hz173671_56, hz173671_57, hz173671_58, hz173671_59, hz173671_60, hz173671_61, hz173671_62, hz173671_63, hz173671_64, hz173671_65, hz173671_66, hz173671_67, hz173671_68, hz173671_69, hz173671_70, hz173671_71, hz173671_72, hz173671_73, hz173671_74, hz173671_75, hz173671_76, hz173671_77, hz173671_78, hz173671_79, hz173671_80, hz173671_81, hz173671_82, hz173671_83] using a217_end173671



set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_m188143 : ¬ Nat.Prime (2 ^ 188143 - 1) := by
  have he : a217_exp [true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, true, false, true] = 188143 := by decide
  have hb : a217_two [true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, true, false, true] = 2 ^ 188143 := by
    exact (a217_two_eq [true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, true, false, true]).trans (congrArg (fun e : ℕ => 2 ^ e) he)
  exact a217_factor_nonprime 188143 (a217_two [true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, true, false, true]) 70864969036530512033 hb
    (by decide) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem a217_all (k : ℕ) (hk : k ≤ 100)
    (hp : (f (3 * k)).Prime) : ¬ (2 ^ f (3 * k) - 1).Prime := by
  interval_cases k
  · exact a217_case_yes 0 43 (by decide) a217_m43
  · exact a217_case_yes 1 331 (by decide) a217_m331
  · exact a217_case_no 2 655 (by decide)
      (a217_notPrime 655 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 3 1015 (by decide)
      (a217_notPrime 1015 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 4 1411 (by decide)
      (a217_notPrime 1411 17 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 5 1843 (by decide)
      (a217_notPrime 1843 19 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 6 2311 (by decide) a217_m2311
  · exact a217_case_no 7 2815 (by decide)
      (a217_notPrime 2815 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 8 3355 (by decide)
      (a217_notPrime 3355 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 9 3931 (by decide) a217_m3931
  · exact a217_case_no 10 4543 (by decide)
      (a217_notPrime 4543 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 11 5191 (by decide)
      (a217_notPrime 5191 29 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 12 5875 (by decide)
      (a217_notPrime 5875 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 13 6595 (by decide)
      (a217_notPrime 6595 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 14 7351 (by decide) a217_m7351
  · exact a217_case_no 15 8143 (by decide)
      (a217_notPrime 8143 17 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 16 8971 (by decide) a217_m8971
  · exact a217_case_no 17 9835 (by decide)
      (a217_notPrime 9835 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 18 10735 (by decide)
      (a217_notPrime 10735 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 19 11671 (by decide)
      (a217_notPrime 11671 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 20 12643 (by decide)
      (a217_notPrime 12643 47 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 21 13651 (by decide)
      (a217_notPrime 13651 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 22 14695 (by decide)
      (a217_notPrime 14695 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 23 15775 (by decide)
      (a217_notPrime 15775 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 24 16891 (by decide)
      (a217_notPrime 16891 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 25 18043 (by decide) a217_m18043
  · exact a217_case_yes 26 19231 (by decide) a217_m19231
  · exact a217_case_no 27 20455 (by decide)
      (a217_notPrime 20455 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 28 21715 (by decide)
      (a217_notPrime 21715 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 29 23011 (by decide) a217_m23011
  · exact a217_case_no 30 24343 (by decide)
      (a217_notPrime 24343 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 31 25711 (by decide)
      (a217_notPrime 25711 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 32 27115 (by decide)
      (a217_notPrime 27115 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 33 28555 (by decide)
      (a217_notPrime 28555 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 34 30031 (by decide)
      (a217_notPrime 30031 59 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 35 31543 (by decide) a217_m31543
  · exact a217_case_yes 36 33091 (by decide) a217_m33091
  · exact a217_case_no 37 34675 (by decide)
      (a217_notPrime 34675 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 38 36295 (by decide)
      (a217_notPrime 36295 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 39 37951 (by decide) a217_m37951
  · exact a217_case_no 40 39643 (by decide)
      (a217_notPrime 39643 29 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 41 41371 (by decide)
      (a217_notPrime 41371 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 42 43135 (by decide)
      (a217_notPrime 43135 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 43 44935 (by decide)
      (a217_notPrime 44935 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 44 46771 (by decide) a217_m46771
  · exact a217_case_no 45 48643 (by decide)
      (a217_notPrime 48643 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 46 50551 (by decide) a217_m50551
  · exact a217_case_no 47 52495 (by decide)
      (a217_notPrime 52495 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 48 54475 (by decide)
      (a217_notPrime 54475 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 49 56491 (by decide)
      (a217_notPrime 56491 17 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 50 58543 (by decide) a217_m58543
  · exact a217_case_yes 51 60631 (by decide) a217_m60631
  · exact a217_case_no 52 62755 (by decide)
      (a217_notPrime 62755 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 53 64915 (by decide)
      (a217_notPrime 64915 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 54 67111 (by decide)
      (a217_notPrime 67111 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 55 69343 (by decide)
      (a217_notPrime 69343 17 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 56 71611 (by decide)
      (a217_notPrime 71611 19 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 57 73915 (by decide)
      (a217_notPrime 73915 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 58 76255 (by decide)
      (a217_notPrime 76255 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 59 78631 (by decide)
      (a217_notPrime 78631 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 60 81043 (by decide) a217_m81043
  · exact a217_case_no 61 83491 (by decide)
      (a217_notPrime 83491 29 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 62 85975 (by decide)
      (a217_notPrime 85975 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 63 88495 (by decide)
      (a217_notPrime 88495 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 64 91051 (by decide)
      (a217_notPrime 91051 83 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 65 93643 (by decide)
      (a217_notPrime 93643 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 66 96271 (by decide)
      (a217_notPrime 96271 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 67 98935 (by decide)
      (a217_notPrime 98935 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 68 101635 (by decide)
      (a217_notPrime 101635 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 69 104371 (by decide)
      (a217_notPrime 104371 29 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 70 107143 (by decide)
      (a217_notPrime 107143 307 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 71 109951 (by decide)
      (a217_notPrime 109951 43 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 72 112795 (by decide)
      (a217_notPrime 112795 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 73 115675 (by decide)
      (a217_notPrime 115675 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 74 118591 (by decide)
      (a217_notPrime 118591 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 75 121543 (by decide)
      (a217_notPrime 121543 19 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 76 124531 (by decide)
      (a217_notPrime 124531 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 77 127555 (by decide)
      (a217_notPrime 127555 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 78 130615 (by decide)
      (a217_notPrime 130615 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 79 133711 (by decide) a217_m133711
  · exact a217_case_no 80 136843 (by decide)
      (a217_notPrime 136843 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 81 140011 (by decide)
      (a217_notPrime 140011 19 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 82 143215 (by decide)
      (a217_notPrime 143215 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 83 146455 (by decide)
      (a217_notPrime 146455 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 84 149731 (by decide) a217_m149731
  · exact a217_case_no 85 153043 (by decide)
      (a217_notPrime 153043 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 86 156391 (by decide)
      (a217_notPrime 156391 43 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 87 159775 (by decide)
      (a217_notPrime 159775 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 88 163195 (by decide)
      (a217_notPrime 163195 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 89 166651 (by decide)
      (a217_notPrime 166651 17 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 90 170143 (by decide)
      (a217_notPrime 170143 29 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 91 173671 (by decide) a217_m173671
  · exact a217_case_no 92 177235 (by decide)
      (a217_notPrime 177235 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 93 180835 (by decide)
      (a217_notPrime 180835 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 94 184471 (by decide)
      (a217_notPrime 184471 7 (by decide) (by decide) (by decide)) hp
  · exact a217_case_yes 95 188143 (by decide) a217_m188143
  · exact a217_case_no 96 191851 (by decide)
      (a217_notPrime 191851 11 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 97 195595 (by decide)
      (a217_notPrime 195595 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 98 199375 (by decide)
      (a217_notPrime 199375 5 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 99 203191 (by decide)
      (a217_notPrime 203191 61 (by decide) (by decide) (by decide)) hp
  · exact a217_case_no 100 207043 (by decide)
      (a217_notPrime 207043 17 (by decide) (by decide) (by decide)) hp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a217621_R2_H2_R1.H1 := by
  change ∀ n : ℕ, n ≤ 300 → n % 3 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime
  intro n hn hm hp
  have he : 3 * (n / 3) = n := by omega
  have hprime : (f (3 * (n / 3))).Prime := by rw [he]; exact hp
  simpa only [he] using a217_all (n / 3) (by omega) hprime
