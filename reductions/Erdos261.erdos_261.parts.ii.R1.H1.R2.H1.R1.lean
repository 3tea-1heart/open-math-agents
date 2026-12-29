import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1_H1_R2

/-
# Modular-orbit reformulation and post-Borwein–Loring reduction

Every finite run of the modular doubling orbit
`r 0 = n`, `r (i + 1) = (2 * r i) % (n + 1 + i)` produces an explicit binary
choice vector `b : ℕ → Bool` with
`2 ^ k * n = (∑ i ∈ Finset.range k, if b i then 2 ^ i * (n + k - i) else 0) + r k`.
Thus hitting `r k ≤ 1` suffices for `OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2.H1`.

For every `n ≥ 6`, let `q ≥ 2` be the unique index with
`2 ^ (q + 1) ≤ n + q + 2` and `n + q + 3 < 2 ^ (q + 2)`, and put
`s = n + q + 2 - 2 ^ (q + 1) ∈ [0, 2 ^ (q + 1) - 2]`.
The first `q` moves are forced takes reaching `r q = s`.
* `s = 0` (Borwein–Loring) and `s = 1` (Borwein–Loring + 1) terminate at `q`.
* For `s ≥ 2`, move `q + 1` is a forced skip to `r (q + 1) = 2 * s`.
* At move `q + 2` (modulus `2 ^ (q + 1) + s`):
  - `3 * s = 2 ^ (q + 1)` is impossible mod `3`;
  - `3 * s = 2 ^ (q + 1) + 1` terminates with `r (q + 2) = 1`;
  - `3 * s < 2 ^ (q + 1)` skips to `r (q + 2) = 4 * s` (branch `H1`, excluding the
    length-4 terminal family `13 * s ∈ {3 * 2 ^ (q + 1) + 4, 3 * 2 ^ (q + 1) + 5}`);
  - `2 ^ (q + 1) + 2 ≤ 3 * s` takes to `r (q + 2) = 3 * s - 2 ^ (q + 1)` (branch `H2`,
    excluding the length-3 and length-4 terminal families for patterns `011`, `0101`, `0111`).
All `q = 2` starts (`n = 6, 7, 8, 9, 10`) are discharged directly via take/skip runs.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2_H1_R1

/-- Every modular doubling orbit yields an explicit subset sum with error `r k`. -/
private theorem cover_of_orbit (a k : ℕ) (r : ℕ → ℕ)
    (hr : r 0 ≤ a)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (a + 1 + i)) :
    ∃ b : ℕ → Bool,
      2 ^ k * r 0 = (∑ i ∈ Finset.range k, if b i then 2 ^ i * (a + k - i) else 0) + r k := by
  induction k generalizing a r with
  | zero =>
    exact ⟨fun _ => false, by simp⟩
  | succ k ih =>
    have hst : r 1 = (2 * r 0) % (a + 1) := by
      simpa only [Nat.add_zero] using hstep 0
    have hr1 : r 1 ≤ a + 1 := by
      rw [hst]
      exact (Nat.mod_lt (2 * r 0) (by omega)).le
    have hstep1 : ∀ i : ℕ, r (i + 1 + 1) = (2 * r (i + 1)) % (a + 1 + 1 + i) := fun i => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hstep (i + 1)
    obtain ⟨b', hb'⟩ := ih (a + 1) (fun j => r (j + 1)) hr1 hstep1
    change 2 ^ k * r 1 =
      (∑ i ∈ Finset.range k, if b' i then 2 ^ i * (a + 1 + k - i) else 0) + r (k + 1) at hb'
    by_cases htake : a + 1 ≤ 2 * r 0
    · let b : ℕ → Bool := fun i => if i < k then b' i else true
      refine ⟨b, ?_⟩
      have hsum :
          (∑ i ∈ Finset.range k, if b i then 2 ^ i * (a + (k + 1) - i) else 0) =
          ∑ i ∈ Finset.range k, if b' i then 2 ^ i * (a + 1 + k - i) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hsub : a + (k + 1) - i = a + 1 + k - i := by omega
        simp [b, hik, hsub]
      have htop : (if b k then 2 ^ k * (a + (k + 1) - k) else 0) = 2 ^ k * (a + 1) := by
        simp [b]
        omega
      have hr1_eq : r 1 = 2 * r 0 - (a + 1) := by
        rw [hst, Nat.mod_eq_sub_mod htake, Nat.mod_eq_of_lt (by omega)]
      rw [Finset.sum_range_succ, hsum, htop, pow_succ, mul_assoc]
      have hmul : 2 ^ k * (2 * r 0) = 2 ^ k * r 1 + 2 ^ k * (a + 1) := by
        rw [← Nat.mul_add, show r 1 + (a + 1) = 2 * r 0 by omega]
      omega
    · let b : ℕ → Bool := fun i => if i < k then b' i else false
      refine ⟨b, ?_⟩
      have hsum :
          (∑ i ∈ Finset.range k, if b i then 2 ^ i * (a + (k + 1) - i) else 0) =
          ∑ i ∈ Finset.range k, if b' i then 2 ^ i * (a + 1 + k - i) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hsub : a + (k + 1) - i = a + 1 + k - i := by omega
        simp [b, hik, hsub]
      have htop : (if b k then 2 ^ k * (a + (k + 1) - k) else 0) = 0 := by
        simp [b]
      have hr1_eq : r 1 = 2 * r 0 := by
        rw [hst, Nat.mod_eq_of_lt (by omega)]
      rw [Finset.sum_range_succ, hsum, htop, pow_succ, mul_assoc, ← hr1_eq]
      omega

private lemma two_pow_mul_lower (g t : ℕ) (hg : 0 < g) :
    2 * g + 2 * t ≤ 2 ^ (t + 1) * g := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hnext : (2 : ℕ) ^ (t + 1 + 1) * g = 2 * (2 ^ (t + 1) * g) := by
      rw [pow_succ]
      ring
    change 2 * g + 2 * (t + 1) ≤ 2 ^ (t + 1 + 1) * g
    rw [hnext]
    omega

private lemma two_pow_mod_three (m : ℕ) : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

private lemma mod_eq_of_eq_add {x m e : ℕ} (hx : x = m + e) (he : e < m) : x % m = e := by
  rw [hx, Nat.mod_eq_sub_mod (Nat.le_add_right m e), show m + e - m = e by omega,
      Nat.mod_eq_of_lt he]

private lemma orbit_shift_step (a d : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (a + 1 + i)) :
    ∀ i : ℕ, r (d + (i + 1)) = (2 * r (d + i)) % (a + d + 1 + i) := by
  intro i
  rw [show d + (i + 1) = d + i + 1 by omega, hstep,
      show a + 1 + (d + i) = a + d + 1 + i by omega]

private lemma orbit_eq_rec (a x : ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = x) (hf : ∀ i : ℕ, f (i + 1) = (2 * f i) % (a + 1 + i)) (k : ℕ) :
    f k = Nat.rec x (fun i y => (2 * y) % (a + 1 + i)) k := by
  induction k with
  | zero => exact hf0
  | succ k ih => rw [hf k, ih]

/-- A terminal gap bound forces a contiguous run of `k` takes. -/
private lemma take_run (a k : ℕ) (r : ℕ → ℕ) (g : ℕ)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (a + 1 + i))
    (hgap : r 0 + g = a + 2) (hg : 2 ≤ g)
    (hbound : 2 ^ k * g ≤ a + 2 + k) :
    r k + 2 ^ k * g = a + 2 + k := by
  induction k generalizing a r g with
  | zero => simpa using hgap
  | succ k ih =>
    have hlow := two_pow_mul_lower g k (by omega)
    change 2 ^ (k + 1) * g ≤ a + 2 + (k + 1) at hbound
    have hge : a + 1 ≤ 2 * r 0 := by omega
    have hlt : 2 * r 0 - (a + 1) < a + 1 := by omega
    have h1 : r 1 = 2 * r 0 - (a + 1) := by
      rw [hstep 0, Nat.add_zero, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    have hscale : 2 ^ k * (2 * g) = 2 ^ (k + 1) * g := by
      rw [pow_succ]
      ring
    have hnextGap : r 1 + 2 * g = (a + 1) + 2 := by omega
    have hnextBound : 2 ^ k * (2 * g) ≤ (a + 1) + 2 + k := by
      rw [hscale]
      omega
    have h := ih (a + 1) (fun j => r (j + 1)) (2 * g)
      (fun j => by rw [hstep (j + 1), show a + 1 + (j + 1) = a + 1 + 1 + j by omega])
      hnextGap (by omega) hnextBound
    change r (k + 1) + 2 ^ k * (2 * g) = (a + 1) + 2 + k at h
    rw [hscale] at h
    change r (k + 1) + 2 ^ (k + 1) * g = a + 2 + (k + 1)
    omega

/-- A terminal upper bound forces a contiguous run of `k` skips. -/
private lemma skip_run (a k : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (a + 1 + i))
    (hbound : 2 ^ k * r 0 < a + k) : r k = 2 ^ k * r 0 := by
  induction k generalizing a r with
  | zero => simp
  | succ k ih =>
    have hlt : 2 * r 0 < a + 1 := by
      by_cases h0 : r 0 = 0
      · rw [h0]; omega
      · have hlow := two_pow_mul_lower (r 0) k (by omega)
        change 2 ^ (k + 1) * r 0 < a + (k + 1) at hbound
        omega
    have h1 : r 1 = 2 * r 0 := by
      rw [hstep 0, Nat.add_zero, Nat.mod_eq_of_lt hlt]
    have hscale : 2 ^ k * (2 * r 0) = 2 ^ (k + 1) * r 0 := by
      rw [pow_succ]
      ring
    have hnext : 2 ^ k * (2 * r 0) < (a + 1) + k := by
      rw [hscale]
      omega
    have h := ih (a + 1) (fun j => r (j + 1))
      (fun j => by rw [hstep (j + 1), show a + 1 + (j + 1) = a + 1 + 1 + j by omega])
      (by change 2 ^ k * r 1 < (a + 1) + k; rw [h1]; exact hnext)
    change r (k + 1) = 2 ^ k * r 1 at h
    rw [h, h1, pow_succ]
    ring

private lemma take_run_to (a : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ j : ℕ, r (j + 1) = (2 * r j) % (a + 1 + j))
    (i k m x y g : ℕ) (hm : i + k = m)
    (hi : r i = x) (hgap : x + g = a + i + 2) (hg : 2 ≤ g)
    (hbound : 2 ^ k * g ≤ a + i + 2 + k) (hy : y + 2 ^ k * g = a + i + 2 + k) :
    r m = y := by
  rw [← hm]
  have h := take_run (a + i) k (fun j => r (i + j)) g
    (orbit_shift_step a i r hstep)
    (by rw [Nat.add_zero, hi]; exact hgap)
    hg hbound
  change r (i + k) + 2 ^ k * g = a + i + 2 + k at h
  omega

private lemma skip_run_to (a : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ j : ℕ, r (j + 1) = (2 * r j) % (a + 1 + j))
    (i k m x y : ℕ) (hm : i + k = m)
    (hi : r i = x) (hbound : 2 ^ k * x < a + i + k) (hy : 2 ^ k * x = y) :
    r m = y := by
  rw [← hm]
  have h := skip_run (a + i) k (fun j => r (i + j))
    (orbit_shift_step a i r hstep)
    (by rw [Nat.add_zero, hi]; exact hbound)
  change r (i + k) = 2 ^ k * r (i + 0) at h
  rw [Nat.add_zero, hi] at h
  omega

/-- Every `n ≥ 6` sits inside a unique Borwein–Loring block `[2^(q+1) - q - 2, 2^(q+2) - q - 4]`. -/
private lemma exists_prefix : ∀ n : ℕ, 6 ≤ n →
    ∃ q : ℕ, 2 ≤ q ∧ 2 ^ (q + 1) ≤ n + q + 2 ∧ n + q + 3 < 2 ^ (q + 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  | succ n _ ih =>
    obtain ⟨q, hq, hlo, hhi⟩ := ih
    by_cases hstay : n + 1 + q + 3 < 2 ^ (q + 2)
    · exact ⟨q, hq, by omega, hstay⟩
    · refine ⟨q + 1, by omega, by rw [show q + 1 + 1 = q + 2 by omega]; omega, ?_⟩
      have hpow : 2 ^ (q + 1 + 2) = 2 * 2 ^ (q + 2) := by
        rw [show q + 1 + 2 = (q + 2) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      omega

private theorem hit_n6 (r : ℕ → ℕ) (hr0 : r 0 = 6)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (6 + 1 + i)) :
    ∃ k : ℕ, r k ≤ 1 := by
  have h1 := take_run_to 6 r hstep 0 2 2 6 2 2 (by norm_num) hr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := skip_run_to 6 r hstep 2 2 4 2 8 (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 := take_run_to 6 r hstep 4 1 5 8 5 4 (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := skip_run_to 6 r hstep 5 1 6 5 10 (by norm_num) h3 (by norm_num) (by norm_num)
  have h5 := take_run_to 6 r hstep 6 2 8 10 0 4 (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨8, by rw [h5]; norm_num⟩

private theorem hit_n8 (r : ℕ → ℕ) (hr0 : r 0 = 8)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (8 + 1 + i)) :
    ∃ k : ℕ, r k ≤ 1 := by
  have h1 := take_run_to 8 r hstep 0 2 2 8 4 2 (by norm_num) hr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := skip_run_to 8 r hstep 2 1 3 4 8 (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 := take_run_to 8 r hstep 3 1 4 8 4 5 (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := skip_run_to 8 r hstep 4 1 5 4 8 (by norm_num) h3 (by norm_num) (by norm_num)
  have h5 := take_run_to 8 r hstep 5 1 6 8 2 7 (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := skip_run_to 8 r hstep 6 3 9 2 16 (by norm_num) h5 (by norm_num) (by norm_num)
  have h7 := take_run_to 8 r hstep 9 2 11 16 9 3 (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := skip_run_to 8 r hstep 11 1 12 9 18 (by norm_num) h7 (by norm_num) (by norm_num)
  have h9 := take_run_to 8 r hstep 12 2 14 18 8 4 (by norm_num) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := skip_run_to 8 r hstep 14 1 15 8 16 (by norm_num) h9 (by norm_num) (by norm_num)
  have h11 := take_run_to 8 r hstep 15 1 16 16 8 9 (by norm_num) h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := skip_run_to 8 r hstep 16 1 17 8 16 (by norm_num) h11 (by norm_num) (by norm_num)
  have h13 := take_run_to 8 r hstep 17 1 18 16 6 11 (by norm_num) h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 := skip_run_to 8 r hstep 18 2 20 6 24 (by norm_num) h13 (by norm_num) (by norm_num)
  have h15 := take_run_to 8 r hstep 20 2 22 24 8 6 (by norm_num) h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 := skip_run_to 8 r hstep 22 1 23 8 16 (by norm_num) h15 (by norm_num) (by norm_num)
  have h17 := take_run_to 8 r hstep 23 1 24 16 0 17 (by norm_num) h16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨24, by rw [h17]; norm_num⟩

private theorem hit_n9 (r : ℕ → ℕ) (hr0 : r 0 = 9)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (9 + 1 + i)) :
    ∃ k : ℕ, r k ≤ 1 := by
  have h1 := take_run_to 9 r hstep 0 2 2 9 5 2 (by norm_num) hr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := skip_run_to 9 r hstep 2 1 3 5 10 (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 := take_run_to 9 r hstep 3 2 5 10 0 4 (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨5, by rw [h3]; norm_num⟩

private theorem hit_n10 (r : ℕ → ℕ) (hr0 : r 0 = 10)
    (hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (10 + 1 + i)) :
    ∃ k : ℕ, r k ≤ 1 := by
  have h1 := take_run_to 10 r hstep 0 2 2 10 6 2 (by norm_num) hr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := skip_run_to 10 r hstep 2 1 3 6 12 (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 := take_run_to 10 r hstep 3 2 5 12 5 3 (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := skip_run_to 10 r hstep 5 1 6 5 10 (by norm_num) h3 (by norm_num) (by norm_num)
  have h5 := take_run_to 10 r hstep 6 1 7 10 3 8 (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := skip_run_to 10 r hstep 7 2 9 3 12 (by norm_num) h5 (by norm_num) (by norm_num)
  have h7 := take_run_to 10 r hstep 9 1 10 12 4 9 (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := skip_run_to 10 r hstep 10 2 12 4 16 (by norm_num) h7 (by norm_num) (by norm_num)
  have h9 := take_run_to 10 r hstep 12 1 13 16 9 8 (by norm_num) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := skip_run_to 10 r hstep 13 1 14 9 18 (by norm_num) h9 (by norm_num) (by norm_num)
  have h11 := take_run_to 10 r hstep 14 1 15 18 11 8 (by norm_num) h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := skip_run_to 10 r hstep 15 1 16 11 22 (by norm_num) h11 (by norm_num) (by norm_num)
  have h13 := take_run_to 10 r hstep 16 2 18 22 6 6 (by norm_num) h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 := skip_run_to 10 r hstep 18 2 20 6 24 (by norm_num) h13 (by norm_num) (by norm_num)
  have h15 := take_run_to 10 r hstep 20 2 22 24 2 8 (by norm_num) h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 := skip_run_to 10 r hstep 22 4 26 2 32 (by norm_num) h15 (by norm_num) (by norm_num)
  have h17 := take_run_to 10 r hstep 26 2 28 32 16 6 (by norm_num) h16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 := skip_run_to 10 r hstep 28 1 29 16 32 (by norm_num) h17 (by norm_num) (by norm_num)
  have h19 := take_run_to 10 r hstep 29 2 31 32 7 9 (by norm_num) h18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 := skip_run_to 10 r hstep 31 2 33 7 28 (by norm_num) h19 (by norm_num) (by norm_num)
  have h21 := take_run_to 10 r hstep 33 1 34 28 12 17 (by norm_num) h20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 := skip_run_to 10 r hstep 34 1 35 12 24 (by norm_num) h21 (by norm_num) (by norm_num)
  have h23 := take_run_to 10 r hstep 35 1 36 24 2 23 (by norm_num) h22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 := skip_run_to 10 r hstep 36 4 40 2 32 (by norm_num) h23 (by norm_num) (by norm_num)
  have h25 := take_run_to 10 r hstep 40 1 41 32 13 20 (by norm_num) h24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 := skip_run_to 10 r hstep 41 2 43 13 52 (by norm_num) h25 (by norm_num) (by norm_num)
  have h27 := take_run_to 10 r hstep 43 4 47 52 11 3 (by norm_num) h26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 := skip_run_to 10 r hstep 47 2 49 11 44 (by norm_num) h27 (by norm_num) (by norm_num)
  have h29 := take_run_to 10 r hstep 49 1 50 44 28 17 (by norm_num) h28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 := skip_run_to 10 r hstep 50 1 51 28 56 (by norm_num) h29 (by norm_num) (by norm_num)
  have h31 := take_run_to 10 r hstep 51 3 54 56 10 7 (by norm_num) h30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 := skip_run_to 10 r hstep 54 2 56 10 40 (by norm_num) h31 (by norm_num) (by norm_num)
  have h33 := take_run_to 10 r hstep 56 1 57 40 13 28 (by norm_num) h32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h34 := skip_run_to 10 r hstep 57 2 59 13 52 (by norm_num) h33 (by norm_num) (by norm_num)
  have h35 := take_run_to 10 r hstep 59 1 60 52 34 19 (by norm_num) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := skip_run_to 10 r hstep 60 1 61 34 68 (by norm_num) h35 (by norm_num) (by norm_num)
  have h37 := take_run_to 10 r hstep 61 3 64 68 36 5 (by norm_num) h36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := skip_run_to 10 r hstep 64 1 65 36 72 (by norm_num) h37 (by norm_num) (by norm_num)
  have h39 := take_run_to 10 r hstep 65 4 69 72 1 5 (by norm_num) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨69, by rw [h39]⟩

/-- Post-prefix modular orbit in the double-skip branch `3 * s < 2 ^ (q + 1)` for `q ≥ 3`,
excluding the length-4 terminal family `13 * s ∈ {3 * 2 ^ (q + 1) + 4, 3 * 2 ^ (q + 1) + 5}`. -/
def H1 : Prop :=
  ∀ q s : ℕ, 3 ≤ q → 2 ≤ s → 3 * s < 2 ^ (q + 1) →
    13 * s ≠ 3 * 2 ^ (q + 1) + 4 →
    13 * s ≠ 3 * 2 ^ (q + 1) + 5 →
    let a := 2 ^ (q + 1) + s
    let r : ℕ → ℕ := Nat.rec (4 * s) (fun i x => (2 * x) % (a + 1 + i))
    ∃ k : ℕ, r k ≤ 1

/-- Post-prefix modular orbit in the skip-then-take branch `2 ^ (q + 1) + 2 ≤ 3 * s` for `q ≥ 3`,
excluding the length-3 and length-4 terminal families for patterns `011`, `0101`, and `0111`. -/
def H2 : Prop :=
  ∀ q s : ℕ, 3 ≤ q → 2 ^ (q + 1) + 2 ≤ 3 * s → s ≤ 2 ^ (q + 1) - 2 →
    5 * s ≠ 3 * 2 ^ (q + 1) + 1 →
    5 * s ≠ 3 * 2 ^ (q + 1) + 2 →
    11 * s ≠ 5 * 2 ^ (q + 1) + 2 →
    11 * s ≠ 5 * 2 ^ (q + 1) + 3 →
    9 * s ≠ 7 * 2 ^ (q + 1) + 4 →
    9 * s ≠ 7 * 2 ^ (q + 1) + 5 →
    let a := 2 ^ (q + 1) + s
    let r : ℕ → ℕ := Nat.rec (3 * s - 2 ^ (q + 1)) (fun i x => (2 * x) % (a + 1 + i))
    ∃ k : ℕ, r k ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2.H1 := by
  intro h1 h2 n hn
  let r : ℕ → ℕ := Nat.rec n (fun i x => (2 * x) % (n + 1 + i))
  have hr0 : r 0 = n := rfl
  have hstep : ∀ i : ℕ, r (i + 1) = (2 * r i) % (n + 1 + i) := fun _ => rfl
  have hfinish : (∃ k : ℕ, r k ≤ 1) →
      ∃ (k : ℕ) (b : ℕ → Bool) (e : ℕ), e ≤ 1 ∧
        2 ^ k * n = (∑ i ∈ Finset.range k, if b i then 2 ^ i * (n + k - i) else 0) + e := by
    rintro ⟨k, hk⟩
    obtain ⟨b, hb⟩ := cover_of_orbit n k r le_rfl hstep
    exact ⟨k, b, r k, hk, hb⟩
  apply hfinish
  obtain ⟨q, hq2, hlo, hhi⟩ := exists_prefix n hn
  set P : ℕ := 2 ^ (q + 1) with hP
  have hP2 : 2 * P = 2 ^ (q + 2) := by
    rw [hP, show q + 2 = (q + 1) + 1 by omega, pow_succ]
    ring
  have hP8 : 8 ≤ P := by
    have : 2 ^ 3 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [hP] using this
  let s : ℕ := n + q + 2 - P
  have hs_eq : n + q + 2 = P + s := by omega
  have hs_hi : s ≤ P - 2 := by omega
  have hqpow : 2 ^ q * 2 = P := by
    rw [hP, pow_succ]
  have htake : r q = s := by
    have h := take_run n q r 2 hstep (by rw [hr0]) le_rfl (by rw [hqpow]; omega)
    rw [hqpow] at h
    omega
  by_cases hs1 : s ≤ 1
  · exact ⟨q, by omega⟩
  have hs2 : 2 ≤ s := by omega
  have hq1 : r (q + 1) = 2 * s := by
    rw [hstep q, htake, Nat.mod_eq_of_lt (by omega)]
  have h3ne : 3 * s ≠ P := by
    have hm := two_pow_mod_three (q + 1)
    rw [← hP] at hm
    rcases hm with hm | hm <;> omega
  by_cases h01 : 3 * s = P + 1
  · refine ⟨q + 2, ?_⟩
    rw [show q + 2 = (q + 1) + 1 by omega, hstep (q + 1), hq1]
    have hmod : n + 1 + (q + 1) = P + s := by omega
    rw [hmod, mod_eq_of_eq_add (e := 1) (by omega) (by omega)]
  by_cases hqeq2 : q = 2
  · have hPeq : P = 8 := by
      rw [hP, hqeq2]
      norm_num
    have hnb : n ≤ 10 := by omega
    interval_cases n
    · exact hit_n6 r hr0 hstep
    · omega
    · exact hit_n8 r hr0 hstep
    · exact hit_n9 r hr0 hstep
    · exact hit_n10 r hr0 hstep
  have hq3 : 3 ≤ q := by omega
  have hP16 : 16 ≤ P := by
    have : 2 ^ 4 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [hP] using this
  let a : ℕ := P + s
  have ha_eq : n + (q + 2) = a := by omega
  have hshift_step : ∀ i : ℕ, r (q + 2 + (i + 1)) = (2 * r (q + 2 + i)) % (a + 1 + i) := by
    intro i
    rw [← ha_eq]
    exact orbit_shift_step n (q + 2) r hstep i
  have hs0 : r (q + 2 + 1) = (2 * r (q + 2)) % (a + 1) := hshift_step 0
  have hs1' : r (q + 2 + 2) = (2 * r (q + 2 + 1)) % (a + 2) := hshift_step 1
  by_cases hlt : 3 * s < P
  · have hq2r : r (q + 2) = 4 * s := by
      rw [show q + 2 = (q + 1) + 1 by omega, hstep (q + 1), hq1,
          show n + 1 + (q + 1) = a by omega, Nat.mod_eq_of_lt (by omega)]
      ring
    by_cases h13a : 13 * s = 3 * P + 4
    · have h1_1 : r (q + 2 + 1) = 7 * s - P - 1 := by
        rw [hs0, hq2r, mod_eq_of_eq_add (e := 7 * s - P - 1) (by omega) (by omega)]
      have h1_2 : r (q + 2 + 2) = 0 := by
        rw [hs1', h1_1, mod_eq_of_eq_add (e := 0) (by omega) (by omega)]
      exact ⟨q + 2 + 2, by omega⟩
    by_cases h13b : 13 * s = 3 * P + 5
    · have h1_1 : r (q + 2 + 1) = 7 * s - P - 1 := by
        rw [hs0, hq2r, mod_eq_of_eq_add (e := 7 * s - P - 1) (by omega) (by omega)]
      have h1_2 : r (q + 2 + 2) = 1 := by
        rw [hs1', h1_1, mod_eq_of_eq_add (e := 1) (by omega) (by omega)]
      exact ⟨q + 2 + 2, by omega⟩
    obtain ⟨k, hk⟩ := h1 q s hq3 hs2 hlt h13a h13b
    refine ⟨q + 2 + k, ?_⟩
    rw [show r (q + 2 + k) = Nat.rec (4 * s) (fun i y => (2 * y) % (a + 1 + i)) k from
          orbit_eq_rec a (4 * s) (fun i => r (q + 2 + i)) hq2r hshift_step k]
    exact hk
  · have hge : P + 2 ≤ 3 * s := by omega
    have hq2r : r (q + 2) = 3 * s - P := by
      rw [show q + 2 = (q + 1) + 1 by omega, hstep (q + 1), hq1,
          show n + 1 + (q + 1) = a by omega,
          mod_eq_of_eq_add (e := 3 * s - P) (by omega) (by omega)]
    by_cases h5a : 5 * s = 3 * P + 1
    · have h2_1 : r (q + 2 + 1) = 0 := by
        rw [hs0, hq2r, mod_eq_of_eq_add (e := 0) (by omega) (by omega)]
      exact ⟨q + 2 + 1, by omega⟩
    by_cases h5b : 5 * s = 3 * P + 2
    · have h2_1 : r (q + 2 + 1) = 1 := by
        rw [hs0, hq2r, mod_eq_of_eq_add (e := 1) (by omega) (by omega)]
      exact ⟨q + 2 + 1, by omega⟩
    by_cases h11a : 11 * s = 5 * P + 2
    · have h2_1 : r (q + 2 + 1) = 6 * s - 2 * P := by
        rw [hs0, hq2r, Nat.mod_eq_of_lt (by omega)]
        omega
      have h2_2 : r (q + 2 + 2) = 0 := by
        rw [hs1', h2_1, mod_eq_of_eq_add (e := 0) (by omega) (by omega)]
      exact ⟨q + 2 + 2, by omega⟩
    by_cases h11b : 11 * s = 5 * P + 3
    · have h2_1 : r (q + 2 + 1) = 6 * s - 2 * P := by
        rw [hs0, hq2r, Nat.mod_eq_of_lt (by omega)]
        omega
      have h2_2 : r (q + 2 + 2) = 1 := by
        rw [hs1', h2_1, mod_eq_of_eq_add (e := 1) (by omega) (by omega)]
      exact ⟨q + 2 + 2, by omega⟩
    by_cases h9a : 9 * s = 7 * P + 4
    · have h2_1 : r (q + 2 + 1) = 5 * s - 3 * P - 1 := by
        rw [hs0, hq2r, mod_eq_of_eq_add (e := 5 * s - 3 * P - 1) (by omega) (by omega)]
      have h2_2 : r (q + 2 + 2) = 0 := by
        rw [hs1', h2_1, mod_eq_of_eq_add (e := 0) (by omega) (by omega)]
      exact ⟨q + 2 + 2, by omega⟩
    by_cases h9b : 9 * s = 7 * P + 5
    · have h2_1 : r (q + 2 + 1) = 5 * s - 3 * P - 1 := by
        rw [hs0, hq2r, mod_eq_of_eq_add (e := 5 * s - 3 * P - 1) (by omega) (by omega)]
      have h2_2 : r (q + 2 + 2) = 1 := by
        rw [hs1', h2_1, mod_eq_of_eq_add (e := 1) (by omega) (by omega)]
      exact ⟨q + 2 + 2, by omega⟩
    obtain ⟨k, hk⟩ := h2 q s hq3 hge hs_hi h5a h5b h11a h11b h9a h9b
    refine ⟨q + 2 + k, ?_⟩
    rw [show r (q + 2 + k) = Nat.rec (3 * s - P) (fun i y => (2 * y) % (a + 1 + i)) k from
          orbit_eq_rec a (3 * s - P) (fun i => r (q + 2 + i)) hq2r hshift_step k]
    exact hk

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2_H1_R1
