import OMAReductions.R_mse_158293_R3_H1_R1

/-!
# Exact finite quadratic shadow moment on parity-weighted dyadic blocks

Step `mse-158293.R3.H1.R1.H1`: hypothesis `H1` of reduction `mse-158293.R3.H1.R1`
(credit: `@czm111111` for the parent reduction).

Let `D n r := (2 / 3) ^ n * (f^[n] r + 1) - (r + 1)`.
Since `f (r + 4 * k) = f r + 6 * k`, induction yields `f^[n] (r + 2 ^ (n + 1) * k) = f^[n] r + 2 * 3 ^ n * k`,
so `D n` is periodic with period `2 ^ (n + 1)`. Splitting `range (2 ^ (n + 2))` into the four
residue classes `4 * k + a` (`a ∈ {0, 1, 2, 3}`), reindexing each class modulo `2 ^ n` via the
bijection `k ↦ (3 * k + c) % 2 ^ n`, and cancelling the `± 1 / 3` cross terms identically on odd
residues yields `S (n + 1) = (8 / 9) * S n + (2 / 9) * 2 ^ n`, whence
`B n = S n / (3 * 2 ^ n) = (1 - (4 / 9) ^ n) / 15`.
-/

open Finset OMA.S_mse_158293

private lemma f_add_four_mul (r k : ℕ) : f (r + 4 * k) = f r + 6 * k := by
  unfold f
  have hmod : (r + 4 * k) % 4 = r % 4 := by omega
  have hdiv : (r + 4 * k) / 4 = r / 4 + k := by omega
  rw [hmod, hdiv]
  split_ifs <;> omega

private lemma f_4k0 (k : ℕ) : f (4 * k) = 6 * k + 1 := by
  unfold f; split_ifs <;> omega

private lemma f_4k1 (k : ℕ) : f (4 * k + 1) = 6 * k + 2 := by
  unfold f; split_ifs <;> omega

private lemma f_4k2 (k : ℕ) : f (4 * k + 2) = 6 * k + 3 := by
  unfold f; split_ifs <;> omega

private lemma f_4k3 (k : ℕ) : f (4 * k + 3) = 6 * k + 5 := by
  unfold f; split_ifs <;> omega

private lemma f_iter_add_shift (n r k : ℕ) :
    f^[n] (r + 2 ^ (n + 1) * k) = f^[n] r + 2 * 3 ^ n * k := by
  induction n generalizing r k with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : r + 2 ^ (n + 1 + 1) * k = r + 4 * (2 ^ n * k) := by ring
    rw [h1, f_add_four_mul]
    have h2 : f r + 6 * (2 ^ n * k) = f r + 2 ^ (n + 1) * (3 * k) := by ring
    rw [h2, ih]
    ring

private noncomputable def D (n r : ℕ) : ℝ :=
  (2 / 3 : ℝ) ^ n * ((f^[n] r : ℝ) + 1) - ((r : ℝ) + 1)

private lemma D_add_shift (n r k : ℕ) : D n (r + 2 ^ (n + 1) * k) = D n r := by
  unfold D
  rw [f_iter_add_shift]
  push_cast
  have hpow : (2 / 3 : ℝ) ^ n * (2 * (3 : ℝ) ^ n) = (2 : ℝ) ^ (n + 1) := by
    have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [div_pow, pow_succ]
    field_simp [h3]
  linear_combination (k : ℝ) * hpow

private lemma D_two_mul_mod (n t : ℕ) : D n (2 * t) = D n (2 * (t % 2 ^ n)) := by
  have h : 2 * t = 2 * (t % 2 ^ n) + 2 ^ (n + 1) * (t / 2 ^ n) := by
    have hdm := (Nat.mod_add_div t (2 ^ n)).symm
    calc 2 * t = 2 * (t % 2 ^ n + 2 ^ n * (t / 2 ^ n)) := by rw [← hdm]
      _ = 2 * (t % 2 ^ n) + 2 ^ (n + 1) * (t / 2 ^ n) := by rw [pow_succ']; ring
  rw [h, D_add_shift]

private lemma D_two_mul_succ_mod (n t : ℕ) :
    D n (2 * t + 1) = D n (2 * (t % 2 ^ n) + 1) := by
  have h : 2 * t + 1 = (2 * (t % 2 ^ n) + 1) + 2 ^ (n + 1) * (t / 2 ^ n) := by
    have hdm := (Nat.mod_add_div t (2 ^ n)).symm
    calc 2 * t + 1 = 2 * (t % 2 ^ n + 2 ^ n * (t / 2 ^ n)) + 1 := by rw [← hdm]
      _ = (2 * (t % 2 ^ n) + 1) + 2 ^ (n + 1) * (t / 2 ^ n) := by rw [pow_succ']; ring
  rw [h, D_add_shift]

private lemma D_succ (n r : ℕ) :
    D (n + 1) r = (2 / 3 : ℝ) * D n (f r) + ((2 / 3 : ℝ) * ((f r : ℝ) + 1) - ((r : ℝ) + 1)) := by
  unfold D
  rw [Function.iterate_succ_apply, pow_succ']
  ring

private lemma D_succ_4k0 (n k : ℕ) :
    D (n + 1) (4 * k) = (2 / 3 : ℝ) * D n (2 * (3 * k) + 1) + 1 / 3 := by
  rw [D_succ, f_4k0]
  have h : 6 * k + 1 = 2 * (3 * k) + 1 := by omega
  rw [h]
  push_cast
  ring

private lemma D_succ_4k1 (n k : ℕ) :
    D (n + 1) (4 * k + 1) = (2 / 3 : ℝ) * D n (2 * (3 * k + 1)) := by
  rw [D_succ, f_4k1]
  have h : 6 * k + 2 = 2 * (3 * k + 1) := by omega
  rw [h]
  push_cast
  ring

private lemma D_succ_4k2 (n k : ℕ) :
    D (n + 1) (4 * k + 2) = (2 / 3 : ℝ) * D n (2 * (3 * k + 1) + 1) - 1 / 3 := by
  rw [D_succ, f_4k2]
  have h : 6 * k + 3 = 2 * (3 * k + 1) + 1 := by omega
  rw [h]
  push_cast
  ring

private lemma D_succ_4k3 (n k : ℕ) :
    D (n + 1) (4 * k + 3) = (2 / 3 : ℝ) * D n (2 * (3 * k + 2) + 1) := by
  rw [D_succ, f_4k3]
  have h : 6 * k + 5 = 2 * (3 * k + 2) + 1 := by omega
  rw [h]
  push_cast
  ring

private lemma sum_range_two_mul (m : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ range (2 * m), g r = ∑ k ∈ range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

private lemma sum_range_four_mul (m : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ range (4 * m), g r =
      ∑ k ∈ range m, (g (4 * k) + g (4 * k + 1) + g (4 * k + 2) + g (4 * k + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

private lemma sum_range_three_mul_add_mod (n c : ℕ) (φ : ℕ → ℝ) :
    ∑ k ∈ range (2 ^ n), φ ((3 * k + c) % 2 ^ n) = ∑ j ∈ range (2 ^ n), φ j := by
  let g : ℕ → ℕ := fun k => (3 * k + c) % 2 ^ n
  have hpos : 0 < 2 ^ n := by positivity
  have hinj : Set.InjOn g (range (2 ^ n)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_coe, mem_range] at hk₁ hk₂
    have hmod : 3 * k₁ + c ≡ 3 * k₂ + c [MOD 2 ^ n] := heq
    have hmul : 3 * k₁ ≡ 3 * k₂ [MOD 2 ^ n] := Nat.ModEq.add_right_cancel' c hmod
    have hcop : Nat.Coprime (2 ^ n) 3 := (by decide : Nat.Coprime 2 3).pow_left n
    have hk : k₁ ≡ k₂ [MOD 2 ^ n] := Nat.ModEq.cancel_left_of_coprime hcop hmul
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hk
  have hsub : (range (2 ^ n)).image g ⊆ range (2 ^ n) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hpos)
  have himg : (range (2 ^ n)).image g = range (2 ^ n) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

private noncomputable def S (n : ℕ) : ℝ :=
  ∑ r ∈ range (2 ^ (n + 1)), (if Odd r then (2 : ℝ) else 1) * (D n r) ^ 2

private lemma S_zero : S 0 = 0 := by
  unfold S D
  simp

private lemma S_eq_two_mul (n : ℕ) :
    S n = ∑ j ∈ range (2 ^ n), ((D n (2 * j)) ^ 2 + 2 * (D n (2 * j + 1)) ^ 2) := by
  unfold S
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul]
  refine sum_congr rfl fun j _ => ?_
  have hev : ¬ Odd (2 * j) := by rw [Nat.not_odd_iff_even]; exact ⟨j, by omega⟩
  have hodd : Odd (2 * j + 1) := ⟨j, by omega⟩
  simp [hev, hodd]

private lemma S_succ (n : ℕ) : S (n + 1) = (8 / 9 : ℝ) * S n + (2 / 9 : ℝ) * (2 : ℝ) ^ n := by
  conv_lhs => unfold S
  rw [show 2 ^ (n + 1 + 1) = 4 * 2 ^ n by ring, sum_range_four_mul]
  have hrew :
      ∑ k ∈ range (2 ^ n),
        ((if Odd (4 * k) then (2 : ℝ) else 1) * (D (n + 1) (4 * k)) ^ 2 +
         (if Odd (4 * k + 1) then (2 : ℝ) else 1) * (D (n + 1) (4 * k + 1)) ^ 2 +
         (if Odd (4 * k + 2) then (2 : ℝ) else 1) * (D (n + 1) (4 * k + 2)) ^ 2 +
         (if Odd (4 * k + 3) then (2 : ℝ) else 1) * (D (n + 1) (4 * k + 3)) ^ 2)
      =
      (∑ k ∈ range (2 ^ n), ((2 / 3 : ℝ) * D n (2 * ((3 * k + 0) % 2 ^ n) + 1) + 1 / 3) ^ 2) +
      (∑ k ∈ range (2 ^ n), 2 * ((2 / 3 : ℝ) * D n (2 * ((3 * k + 1) % 2 ^ n))) ^ 2) +
      (∑ k ∈ range (2 ^ n), ((2 / 3 : ℝ) * D n (2 * ((3 * k + 1) % 2 ^ n) + 1) - 1 / 3) ^ 2) +
      (∑ k ∈ range (2 ^ n), 2 * ((2 / 3 : ℝ) * D n (2 * ((3 * k + 2) % 2 ^ n) + 1)) ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h0 : ¬ Odd (4 * k) := by rw [Nat.not_odd_iff_even]; exact ⟨2 * k, by omega⟩
    have h1 : Odd (4 * k + 1) := ⟨2 * k, by omega⟩
    have h2 : ¬ Odd (4 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨2 * k + 1, by omega⟩
    have h3 : Odd (4 * k + 3) := ⟨2 * k + 1, by omega⟩
    simp only [h0, h1, h2, h3, ite_true, ite_false, one_mul, add_zero]
    rw [D_succ_4k0, D_succ_4k1, D_succ_4k2, D_succ_4k3,
      D_two_mul_succ_mod n (3 * k),
      D_two_mul_mod n (3 * k + 1),
      D_two_mul_succ_mod n (3 * k + 1),
      D_two_mul_succ_mod n (3 * k + 2)]
  rw [hrew]
  rw [sum_range_three_mul_add_mod n 0 (fun j => ((2 / 3 : ℝ) * D n (2 * j + 1) + 1 / 3) ^ 2),
      sum_range_three_mul_add_mod n 1 (fun j => 2 * ((2 / 3 : ℝ) * D n (2 * j)) ^ 2),
      sum_range_three_mul_add_mod n 1 (fun j => ((2 / 3 : ℝ) * D n (2 * j + 1) - 1 / 3) ^ 2),
      sum_range_three_mul_add_mod n 2 (fun j => 2 * ((2 / 3 : ℝ) * D n (2 * j + 1)) ^ 2)]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have halg :
      ∑ j ∈ range (2 ^ n),
        (((2 / 3 : ℝ) * D n (2 * j + 1) + 1 / 3) ^ 2 +
         2 * ((2 / 3 : ℝ) * D n (2 * j)) ^ 2 +
         ((2 / 3 : ℝ) * D n (2 * j + 1) - 1 / 3) ^ 2 +
         2 * ((2 / 3 : ℝ) * D n (2 * j + 1)) ^ 2)
      =
      ∑ j ∈ range (2 ^ n),
        ((8 / 9 : ℝ) * ((D n (2 * j)) ^ 2 + 2 * (D n (2 * j + 1)) ^ 2) + (2 / 9 : ℝ)) := by
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [halg, sum_add_distrib, ← mul_sum, ← S_eq_two_mul, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

private lemma S_eq (n : ℕ) : S n = 3 * (2 : ℝ) ^ n * ((1 - (4 / 9 : ℝ) ^ n) / 15) := by
  induction n with
  | zero =>
    rw [S_zero]
    norm_num
  | succ n ih =>
    rw [S_succ, ih, pow_succ, pow_succ]
    ring

theorem OMA.solution : OMA.R_mse_158293_R3_H1_R1.H1 := by
  intro n
  change S n / (3 * (2 : ℝ) ^ n) = (1 - (4 / 9 : ℝ) ^ n) / 15
  rw [S_eq]
  have hne : (3 * (2 : ℝ) ^ n) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hne
