import OMAStatements.S_oeis_a286044

open OMA.S_oeis_a286044

private lemma tm_bit (n : ℕ) : tm n = 0 ∨ tm n = 1 := by unfold tm; omega

private lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  rcases eq_or_ne n 0 with rfl | h
  · rfl
  · unfold tm; rw [show 2 * n = 0 + 2 * n by omega, Nat.digits_add 2 (by decide) 0 n (by decide) (.inr h)]; simp

private lemma tm_odd (n : ℕ) : tm (2 * n + 1) = 1 - tm n := by
  unfold tm; rw [show 2 * n + 1 = 1 + 2 * n by omega, Nat.digits_add 2 (by decide) 1 n (by decide) (.inl (by decide)), List.sum_cons]; omega

private def ch (m : ℕ) : Bool := decide (tm m ≠ tm (m - 1))

private lemma ch_odd (m : ℕ) : ch (2 * m + 1) = true := by
  unfold ch; rw [show 2 * m + 1 - 1 = 2 * m by omega, tm_odd, tm_even]
  rcases tm_bit m with h | h <;> simp [h]

private lemma ch_even {m : ℕ} (hm : 0 < m) : ch (2 * m) = !ch m := by
  unfold ch; rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, tm_even, tm_odd]
  rcases tm_bit m with h | h <;> rcases tm_bit (m - 1) with h' | h' <;> simp [h, h']

private lemma even_nch {m : ℕ} (h : ch m = false) : m % 2 = 0 := by
  by_contra he
  rw [show m = 2 * (m / 2) + 1 by omega, ch_odd] at h; contradiction

private def cnt : ℕ → ℕ
  | 0 => 0
  | m + 1 => cnt m + if ch (m + 1) then 1 else 0

private lemma cnt_odd (m : ℕ) : cnt (2 * m + 1) = cnt (2 * m) + 1 := by rw [cnt, ch_odd]; rfl

private lemma cnt_bal (m : ℕ) : cnt m + cnt (m / 2) = m := by
  have hE : ∀ k, cnt (2 * k) + cnt k = 2 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := cnt_odd k
      have h1 : cnt (2 * (k + 1)) = cnt (2 * k + 1) + if !ch (k + 1) then 1 else 0 := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, cnt, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, ch_even (by omega)]
      have h2 : cnt (k + 1) = cnt k + if ch (k + 1) then 1 else 0 := rfl
      cases h : ch (k + 1) <;> simp [h] at h1 h2 <;> omega
  have := hE (m / 2)
  by_cases h : m % 2 = 0
  · rwa [show 2 * (m / 2) = m by omega] at this
  · have := cnt_odd (m / 2); rw [show 2 * (m / 2) + 1 = m by omega] at this; omega

private lemma cnt_q (m : ℕ) : cnt (m / 4) + (m + 1) / 2 = cnt m := by
  have := cnt_bal m; have := cnt_bal (m / 2); rw [show m / 2 / 2 = m / 4 by omega] at this; omega

private def v : ℕ → ℕ
  | 0 => 0
  | n + 1 => if ch (v n + 1) then v n + 1 else v n + 2

private lemma v_bnd (n : ℕ) : n + 1 ≤ v (n + 1) ∧ v (n + 1) ≤ 2 * n + 1 := by
  induction n with
  | zero => decide
  | succ _ ih => rw [v]; split <;> omega

private lemma v_ch (n : ℕ) : ch (v (n + 1)) = true := by
  rw [v]; cases h : ch (v n + 1)
  · have := even_nch h; simp [show v n + 2 = 2 * ((v n + 1) / 2) + 1 by omega, ch_odd]
  · simp [h]

private lemma cnt_v (n : ℕ) : cnt (v n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := v_ch n; rw [v] at hn ⊢; cases h : ch (v n + 1)
    · simp only [h, Bool.false_eq_true, if_false] at hn ⊢
      simp [cnt, h, hn, ih]
    · simp [h, cnt, ih]

private lemma nxt (m : ℕ) : v (cnt m + 1) = if ch (m + 1) then m + 1 else m + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases h : ch (m + 1)
    · have := even_nch h
      have hn : ch (m + 1 + 1) = true := by rw [show m + 1 + 1 = 2 * ((m + 1) / 2) + 1 by omega, ch_odd]
      rw [show cnt (m + 1) = cnt m by simp [cnt, h], ih]; simp [h, hn, show m + 2 = m + 1 + 1 by omega]
    · rw [show cnt (m + 1) = cnt m + 1 by simp [cnt, h], v, ih]; simp [h]

private lemma nxt_h (m : ℕ) : v (cnt m + 1) / 2 = (m + 1) / 2 := by
  rw [nxt]; cases h : ch (m + 1)
  · have := even_nch h; simp; omega
  · simp

private lemma v_nh (n : ℕ) : v (n + 1) / 2 = (v n + 1) / 2 := by simpa [cnt_v] using nxt_h (v n)

private def modl (n : ℕ) : ℕ := cnt (v (n + 1) / 2)

private lemma modl_bnd (n : ℕ) (hn : 1 ≤ n) : 1 ≤ modl n ∧ modl n ≤ n := by
  have ⟨_, _⟩ := v_bnd n
  have := cnt_bal (v (n + 1) / 2)
  have hp : ∀ m, 1 ≤ m → 1 ≤ cnt m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => simp [cnt]; omega
  have := hp (v (n + 1) / 2) (by omega); unfold modl; omega

private lemma modl_c (n : ℕ) : modl (modl n) = cnt (v (n + 2) / 4) := by
  unfold modl; rw [nxt_h]
  have hnh := v_nh (n + 1); rw [show n + 1 + 1 = n + 2 by omega] at hnh; congr 1
  by_cases h : v (n + 1) % 2 = 0
  · have := (v_bnd n).1
    have he : ch (2 * (v (n + 1) / 2)) = true := by rw [show 2 * (v (n + 1) / 2) = v (n + 1) by omega]; exact v_ch n
    rw [ch_even (by omega)] at he
    have := even_nch (by simpa using he); omega
  · omega

private lemma b_eq (n : ℕ) (hn : 1 ≤ n) : b n = modl n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> (rw [b.eq_def, if_pos (by decide)]; decide)
    · obtain ⟨hp1, hb1⟩ := modl_bnd (n - 1) (by omega)
      obtain ⟨hp2, hb2⟩ := modl_bnd (n - 2) (by omega)
      rw [b.eq_def, if_neg h, ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        min_eq_left hb1, min_eq_left hb2, ih _ (by omega) hp1, ih _ (by omega) hp2, modl_c, modl_c,
        show n - 1 + 2 = n + 1 by omega, show n - 2 + 2 = n by omega]
      have := cnt_q (v (n + 1)); have := cnt_q (v n); have := cnt_bal (v (n + 1))
      rw [cnt_v] at *; have := v_nh n; unfold modl; omega

private def sl (j len : ℕ) : List ℕ := (List.range len).map fun k => tm (j + k)
private lemma sl_s (j len : ℕ) : sl j (len + 1) = tm j :: sl (j + 1) len := by
  simp [sl, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

private def ctr (x : ℕ) (w : List ℕ) : List ℕ := 0 :: ((if x = 0 then [1] else []) ++ w)
private def mk (r : ℕ) : ℕ := if v r % 2 = 0 then 1 else 0

private lemma ch_p (j : ℕ) : ch (2 * j + 2) = decide (tm j = tm (j + 1)) := by
  rw [show 2 * j + 2 = 2 * (j + 1) by omega, ch_even (by omega)]
  unfold ch; rw [show j + 1 - 1 = j by omega]
  rcases tm_bit j with h | h <;> rcases tm_bit (j + 1) with h' | h' <;> simp [h, h']

private lemma mk1 (j : ℕ) : mk (cnt (2 * j) + 1) = 0 := by rw [mk, nxt, ch_odd]; simp

private lemma ctr_at (j m e k : ℕ) (hk : k ≤ m) :
    (rep011 (ctr (tm j) (sl (2 * j + 2) (2 * m + e)))).getD k 0 = mk (cnt (2 * j) + k + 1) := by
  induction m generalizing j k with
  | zero =>
    have : k = 0 := by omega
    subst k; rw [Nat.add_zero, mk1]
    change (rep011 (0 :: _)).getD 0 0 = 0
    generalize ((if tm j = 0 then [1] else []) ++ sl (2 * j + 2) (2 * 0 + e)) = w
    rcases w with _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _⟩⟩ <;> rfl
  | succ m ih =>
    have hstep : rep011 (ctr (tm j) (sl (2 * j + 2) (2 * (m + 1) + e))) =
        (if tm j = tm (j + 1) then [0, 1] else [0]) ++ rep011 (ctr (tm (j + 1)) (sl (2 * (j + 1) + 2) (2 * m + e))) := by
      rw [show 2 * (m + 1) + e = (2 * m + e) + 2 by omega, sl_s, sl_s,
        show 2 * j + 2 = 2 * (j + 1) by omega, tm_even, tm_odd,
        show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by omega]
      change rep011 (ctr (tm j) ([tm (j + 1), 1 - tm (j + 1)] ++ _)) = _
      rcases tm_bit j with h1 | h1 <;> rcases tm_bit (j + 1) with h2 | h2 <;> simp [h1, h2, ctr, rep011, sl]
    have hcp : cnt (2 * (j + 1)) = cnt (2 * j) + if tm j = tm (j + 1) then 2 else 1 := by
      have : cnt (2 * j + 2) = cnt (2 * j + 1) + if ch (2 * j + 2) then 1 else 0 := rfl
      rw [ch_p, cnt_odd] at this; rw [show 2 * (j + 1) = 2 * j + 2 by omega, this]
      by_cases he : tm j = tm (j + 1) <;> simp [he, Nat.add_assoc]
    rw [hstep]; cases k with
    | zero => rw [Nat.add_zero, mk1]; by_cases h : tm j = tm (j + 1) <;> simp [h]
    | succ k =>
      have htail : ∀ k' ≤ m, (rep011 (ctr (tm (j + 1)) (sl (2 * (j + 1) + 2) (2 * m + e)))).getD k' 0 =
          mk (cnt (2 * j) + (if tm j = tm (j + 1) then k' + 2 else k' + 1) + 1) := fun k' hk' => by
        rw [ih (j + 1) k' hk', hcp]; congr 1; split_ifs <;> omega
      by_cases h : tm j = tm (j + 1)
      · cases k with
        | zero =>
          rw [show cnt (2 * j) + (0 + 1) + 1 = cnt (2 * j) + 1 + 1 by omega, mk, v,
            show v (cnt (2 * j) + 1) = 2 * j + 1 by rw [nxt, ch_odd]; rfl, ch_p]
          simp [h, show (2 * j + 1 + 1) % 2 = 0 by omega]
        | succ k => simpa [h] using htail k (by omega)
      · simpa [h] using htail k (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a286044.main := by
  intro n hn
  have ha : a n = mk n := by
    rw [a, show tmWord (3 * n + 3) = sl 0 (3 * n + 3) by simp [tmWord, sl],
      show 3 * n + 3 = (2 * (n - 1) + (n + 3)) + 2 by omega, sl_s, sl_s]
    change (rep011 (ctr (tm 0) (sl (2 * 0 + 2) (2 * (n - 1) + (n + 3))))).getD (n - 1) 0 = mk n
    rw [ctr_at 0 (n - 1) (n + 3) (n - 1) le_rfl]; congr 1; change 0 + (n - 1) + 1 = n; omega
  have hbc : ∀ k, 1 ≤ k → b (b k) = cnt (v (k + 2) / 4) := fun k hk => by
    rw [b_eq k hk, b_eq _ (modl_bnd k hk).1, modl_c]
  rw [ha, hbc _ (by omega), hbc _ (by omega), show n - 2 + 2 = n by omega, show n - 3 + 2 = n - 1 by omega]
  have := cnt_q (v n); have := cnt_q (v (n - 1)); rw [cnt_v] at *
  have := v_nh (n - 1); rw [show n - 1 + 1 = n by omega] at this
  unfold mk; by_cases h : v n % 2 = 0 <;> simp [h] <;> omega
