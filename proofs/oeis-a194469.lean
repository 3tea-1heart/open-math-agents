import OMAStatements.S_oeis_a194469

namespace OMA.P_oeis_a194469

open OMA.S_oeis_a194469

lemma fract_half (u : ℝ) : Int.fract (1 / 2 + u) - Int.fract u = (-1) ^ ⌊2 * u⌋ / 2 := by
  have h := Int.floor_le (2 * u)
  have h' := Int.lt_floor_add_one (2 * u)
  obtain ⟨q, e | e⟩ := Int.even_or_odd' ⌊2 * u⌋ <;> rw [e] at h h' ⊢ <;> push_cast at h h' <;>
    have e1 : ⌊u⌋ = q := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  · have e2 : ⌊1 / 2 + u⌋ = q := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [Int.fract, Int.fract, e1, e2, (even_two_mul q).neg_one_zpow]
    ring
  · have e2 : ⌊1 / 2 + u⌋ = q + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, Int.fract, e1, e2, (odd_two_mul_add_one q).neg_one_zpow]
    push_cast; ring

-- the alternating sum is nonnegative: with c j = ⌊j / x⌋ and d j = ⌊j x / 4⌋ one has S (c J) = S (d J) for even J
lemma core (a : ℕ) (x : ℝ) (hx : Irrational x) (h0 : 0 < x) (h1 : x < 1) (hz : x⁻¹ = a + x / 4)
    (n : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ⌊(k : ℝ) * x⌋ := by
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Ioc 0 n, (-1 : ℝ) ^ ⌊(k : ℝ) * x⌋
  let c : ℕ → ℕ := fun j => ⌊(j : ℝ) / x⌋₊
  let d : ℕ → ℕ := fun j => ⌊(j : ℝ) * x / 4⌋₊
  have lt_c (j k : ℕ) : c j < k ↔ (j : ℝ) < k * x :=
    (Nat.floor_lt (by positivity)).trans (div_lt_iff₀ h0)
  have le_c (j k : ℕ) : k ≤ c j ↔ (k : ℝ) * x ≤ j :=
    (Nat.le_floor_iff (by positivity)).trans (le_div_iff₀ h0)
  have ne (k j : ℕ) (hk : k ≠ 0) : (k : ℝ) * x ≠ j := (hx.natCast_mul hk).ne_nat j
  have block (j m n : ℕ) (hm : c j ≤ m) (hmn : m ≤ n) (hn : n ≤ c (j + 1)) :
      S n = S m + (n - m) * (-1) ^ j := by
    have e : ∀ k ∈ Finset.Ioc m n, (-1 : ℝ) ^ ⌊(k : ℝ) * x⌋ = (-1) ^ j := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have h2 := (lt_c j k).1 (by omega)
      have h3 := ((le_c (j + 1) k).1 (by omega)).lt_of_ne (ne k _ (by omega))
      push_cast at h3
      have : ⌊(k : ℝ) * x⌋ = j :=
        Int.floor_eq_iff.2 ⟨by exact_mod_cast h2.le, by exact_mod_cast h3⟩
      rw [this, zpow_natCast]
    simp only [S]
    rw [← Finset.sum_Ioc_consecutive _ m.zero_le hmn, Finset.sum_congr rfl e]
    simp [hmn]
  have hc (j : ℕ) : c j = d j + j * a := by
    simp only [c, d]
    rw [← Nat.floor_add_natCast (by positivity)]
    congr 1
    rw [div_eq_mul_inv, hz]; push_cast; ring
  have key (J : ℕ) : S (c J) = S (d J) + a * (1 - (-1) ^ J) / 2 := by
    induction J with
    | zero => simp [c, d]
    | succ J ih =>
      have h2 : d J ≤ d (J + 1) := Nat.floor_mono (by gcongr; simp)
      have h3 : d (J + 1) ≤ d J + 1 := by
        simp only [d]
        rw [← Nat.floor_add_one (by positivity)]
        exact Nat.floor_mono (by push_cast; linarith)
      have hs : S (d (J + 1)) = S (d J) + (d (J + 1) - d J) * (-1) ^ J := by
        rcases (by omega : d (J + 1) = d J ∨ d (J + 1) = d J + 1) with h | h
        · simp [h]
        have h4 : ((d J + 1 : ℕ) : ℝ) ≤ (J + 1 : ℕ) * x / 4 := h ▸ Nat.floor_le (by positivity)
        have h5 : (J : ℝ) * x / 4 < d J + 1 := Nat.lt_floor_add_one _
        have h6 : ((4 * (d J + 1) : ℕ) : ℝ) < (J + 1 : ℕ) * x :=
          lt_of_le_of_ne (by push_cast at h4 ⊢; linarith) (ne _ _ J.succ_ne_zero).symm
        have e : 4 * ((d J : ℝ) + 1) / x = (d J + 1) * x + 4 * a * (d J + 1) := by
          rw [div_eq_mul_inv, hz]; ring
        have h7 : (J : ℝ) < 4 * (d J + 1) / x := (lt_div_iff₀ h0).2 (by linarith)
        have h8 : 4 * ((d J : ℝ) + 1) / x < J + 1 :=
          (div_lt_iff₀ h0).2 (by push_cast at h6; linarith)
        have h9 : ⌊((d J + 1 : ℕ) : ℝ) * x⌋ = J - 4 * a * (d J + 1) :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        simp only [S]
        rw [h, Finset.sum_Ioc_succ_top (Nat.zero_le _), h9]
        norm_num [zpow_sub₀, zpow_mul]
      have hb := block J (c J) (c (J + 1)) le_rfl (Nat.floor_mono (by gcongr; simp)) le_rfl
      rw [hb, ih, hs, hc, hc, pow_succ]; push_cast; ring
  show 0 ≤ S n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [S]
    have h2 : ⌊(n : ℝ) * x⌋₊ < n :=
      (Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_right (Nat.cast_pos.2 hn) h1)
    have h3 : c ⌊(n : ℝ) * x⌋₊ < n :=
      (lt_c _ _).2 ((Nat.floor_le (by positivity)).lt_of_ne (ne n _ hn.ne').symm)
    have h4 : n ≤ c (⌊(n : ℝ) * x⌋₊ + 1) :=
      (le_c _ _).2 (by exact_mod_cast (Nat.lt_floor_add_one _).le)
    generalize ⌊(n : ℝ) * x⌋₊ = M at h2 h3 h4
    have h5 : (c M : ℝ) ≤ n := by exact_mod_cast h3.le
    have h6 : (n : ℝ) ≤ c (M + 1) := by exact_mod_cast h4
    rcases M.even_or_odd with he | ho
    · have := block M (c M) n le_rfl h3.le h4
      rw [he.neg_one_pow] at this
      linarith [ih _ h3]
    · have := block M n (c (M + 1)) h3.le h4 le_rfl
      rw [ho.neg_one_pow, key, ho.add_one.neg_one_pow] at this
      have hd : d (M + 1) < M + 1 :=
        (Nat.floor_lt (by positivity)).2 (by push_cast; nlinarith [M.cast_nonneg (α := ℝ)])
      linarith [ih _ (hd.trans_le h2)]

lemma curbed (a : ℕ) (ha : 1 ≤ a) :
    ¬ IsSquare (a ^ 2 + 1) ∧ CurbedBy (Real.sqrt (a ^ 2 + 1 : ℕ)) (1 / 2) := by
  have h : ¬ IsSquare (a ^ 2 + 1) := fun ⟨r, hr⟩ =>
    Nat.not_exists_sq' (m := a) (Nat.lt_succ_self _) (by nlinarith) ⟨r, (sq r).trans hr.symm⟩
  refine ⟨h, fun n _ => ?_⟩
  have hi := irrational_sqrt_natCast_iff.2 h
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (a ^ 2 + 1))
  have h2 : (a : ℝ) < Real.sqrt (a ^ 2 + 1 : ℕ) := Real.lt_sqrt_of_sq_lt (by push_cast; linarith)
  generalize Real.sqrt (a ^ 2 + 1 : ℕ) = r at hi hs h2 ⊢
  push_cast at hs
  have hz : 2 * (r - a) * (a + 2 * (r - a) / 4) = 1 := by linear_combination hs
  have h3 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have := core a (2 * (r - a)) ((hi.sub_natCast a).natCast_mul two_ne_zero) (by linarith)
    (by nlinarith) (inv_eq_of_mul_eq_one_right hz) n
  have e (k : ℕ) : Int.fract (1 / 2 + k * r) - Int.fract (k * r) =
      (-1) ^ ⌊(k : ℝ) * (2 * (r - a))⌋ / 2 := by
    rw [fract_half, show 2 * (k * r) = k * (2 * (r - a)) + (2 * (k * a) : ℤ) by push_cast; ring,
      Int.floor_add_intCast, zpow_add₀ (by norm_num), (even_two_mul _).neg_one_zpow, mul_one]
  simp only [s, e, ← Finset.sum_div]
  exact div_nonneg this two_pos.le

lemma notcurbed (r : ℝ) (n : ℤ) (h2 : n + 1 / 2 ≤ r) (h3 : r < n + 1) : ¬ CurbedBy r (1 / 2) := by
  intro h
  have h1 := h 1 le_rfl
  have e : ⌊2 * r⌋ = 2 * n + 1 :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [s, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, fract_half, e,
    (odd_two_mul_add_one _).neg_one_zpow] at h1
  norm_num at h1

end OMA.P_oeis_a194469

theorem OMA.solution : type_of% @OMA.S_oeis_a194469.main := by
  constructor
  · exact Set.infinite_of_injective_forall_mem (f := fun a : ℕ => (a + 1) ^ 2 + 1)
      (fun x y h => by simpa using h) fun a => OMA.P_oeis_a194469.curbed _ a.succ_pos
  · exact Set.infinite_of_injective_forall_mem (f := fun t : ℕ => t ^ 2 + 3 * t + 3)
      (fun x y h => by nlinarith) fun t => OMA.P_oeis_a194469.notcurbed _ (t + 1)
        (Real.le_sqrt_of_sq_le (by push_cast; nlinarith))
        ((Real.sqrt_lt' (by positivity)).2 (by push_cast; nlinarith))
