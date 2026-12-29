import OMAStatements.S_mo_215062_c2

namespace OMA.P_mo_215062_c2
open Finset OMA.S_mo_215062_c2 Filter Topology

/-- indicator: `j` is missing in `x` -/
noncomputable def I {T S k : ℕ} (j : Fin T) (x : Fin k → Finset (Fin T ⊕ Fin S)) : ℝ :=
  if ∃ t, Sum.inl j ∈ x t then 0 else 1

noncomputable def r (T S N i : ℕ) : ℝ := ((T + S - i).choose N : ℝ) / ((T + S).choose N : ℝ)

noncomputable def q (T S N : ℕ) : ℝ := ((T : ℝ) + S - N) / ((T : ℝ) + S)

lemma card_draws (T S N k : ℕ) : ((draws T S N k).card : ℝ) = ((T + S).choose N : ℝ) ^ k := by
  simp [draws]

lemma sum_prod_I (T S N k : ℕ) (A : Finset (Fin T)) :
    ∑ x ∈ draws T S N k, ∏ j ∈ A, I j x = ((T + S - A.card).choose N : ℝ) ^ k := by
  classical
  have h1 : ∀ x : Fin k → Finset (Fin T ⊕ Fin S),
      ∏ j ∈ A, I j x = if ∀ j ∈ A, ∀ t, Sum.inl j ∉ x t then 1 else 0 := by
    intro x
    split_ifs with hx
    · apply prod_eq_one
      intro j hj
      have := hx j hj
      simp [I, this]
    · push Not at hx
      obtain ⟨j, hj, t, ht⟩ := hx
      apply prod_eq_zero hj
      simp only [I]
      rw [if_pos ⟨t, ht⟩]
  simp_rw [h1]
  rw [← sum_filter]
  have h2 : (draws T S N k).filter (fun x => ∀ j ∈ A, ∀ t, Sum.inl j ∉ x t)
      = Fintype.piFinset fun _ => powersetCard N ((A.map ⟨Sum.inl, Sum.inl_injective⟩)ᶜ) := by
    ext x
    simp only [draws, mem_filter, Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨h3, h4⟩ t
      refine ⟨?_, h3 t⟩
      intro y hy
      simp only [mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      rintro j hj rfl
      exact h4 j hj t hy
    · intro h
      refine ⟨fun t => (h t).2, ?_⟩
      intro j hj t ht
      have := (h t).1 ht
      simp only [mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and] at this
      exact this j hj rfl
  rw [h2]
  simp [card_compl]

lemma choose_pos' {T S N : ℕ} (h : N ≤ T + S) : (0 : ℝ) < ((T + S).choose N : ℝ) := by
  exact_mod_cast Nat.choose_pos h

lemma avg_prod_I {T S N : ℕ} (_h : N ≤ T + S) (k : ℕ) (A : Finset (Fin T)) :
    (∑ x ∈ draws T S N k, ∏ j ∈ A, I j x) / (draws T S N k).card = r T S N A.card ^ k := by
  rw [sum_prod_I, card_draws, r, div_pow]

lemma pAll_eq (T S N k : ℕ) :
    pAll T S N k = (∑ x ∈ draws T S N k, ∏ j : Fin T, (1 - I j x)) / (draws T S N k).card := by
  classical
  unfold pAll
  congr 1
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro x _
  split_ifs with h
  · symm
    apply prod_eq_one
    intro j _
    simp only [I]
    rw [if_pos (h j)]
    simp
  · push Not at h
    obtain ⟨j, hj⟩ := h
    symm
    apply prod_eq_zero (mem_univ j)
    simp [I, hj]

lemma pAll_sum {T S N : ℕ} (h : N ≤ T + S) (k : ℕ) :
    pAll T S N k = ∑ i ∈ range (T + 1), (-1 : ℝ) ^ i * (T.choose i : ℝ) * r T S N i ^ k := by
  classical
  rw [pAll_eq]
  have h1 : ∀ x : Fin k → Finset (Fin T ⊕ Fin S), ∏ j : Fin T, (1 - I j x)
      = ∑ A ∈ (univ : Finset (Fin T)).powerset, (-1 : ℝ) ^ A.card * ∏ j ∈ A, I j x := by
    intro x
    have := Finset.prod_add (fun j : Fin T => - I j x) (fun _ => (1 : ℝ)) univ
    simp only [prod_const_one, mul_one] at this
    rw [show (∏ j : Fin T, (1 - I j x)) = ∏ j : Fin T, (- I j x + 1) from
      prod_congr rfl (fun j _ => by ring), this]
    apply sum_congr rfl
    intro A _
    rw [prod_neg]
  simp_rw [h1]
  rw [sum_comm, sum_div]
  have h2 : ∀ A ∈ (univ : Finset (Fin T)).powerset,
      (∑ x ∈ draws T S N k, (-1 : ℝ) ^ A.card * ∏ j ∈ A, I j x) / (draws T S N k).card
        = (-1 : ℝ) ^ A.card * r T S N A.card ^ k := by
    intro A _
    rw [← mul_sum, mul_div_assoc, avg_prod_I h]
  rw [sum_congr rfl h2, sum_powerset_apply_card (fun i => (-1 : ℝ) ^ i * r T S N i ^ k)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma part1 (T S N k : ℕ) (h : N ≤ T + S) :
      pAll T S N k =
        (∑ i ∈ range (T + 1), (-1 : ℝ) ^ i * (T.choose i : ℝ) * ((T - i + S).choose N : ℝ) ^ k) /
          ((T + S).choose N : ℝ) ^ k := by
  rw [pAll_sum h, sum_div]
  apply sum_congr rfl
  intro i hi
  have : T - i + S = T + S - i := by
    have := mem_range.1 hi
    omega
  rw [this, r, div_pow, mul_div_assoc]

lemma r_one {T S N : ℕ} (h : N ≤ T + S) (h0 : 0 < T + S) : r T S N 1 = q T S N := by
  have h1 := Nat.choose_mul_succ_eq (T + S - 1) N
  have h2 : T + S - 1 + 1 = T + S := by omega
  rw [h2] at h1
  have h3 : ((T + S - 1).choose N : ℝ) * ((T : ℝ) + S) = (T + S).choose N * ((T : ℝ) + S - N) := by
    have : (((T + S - 1).choose N * (T + S) : ℕ) : ℝ) = (((T + S).choose N * (T + S - N) : ℕ) : ℝ) := by
      rw [h1]
    push_cast [Nat.cast_sub h] at this
    exact this
  have h4 := choose_pos' h
  have h5 : (0 : ℝ) < (T : ℝ) + S := by exact_mod_cast h0
  rw [r, q, div_eq_div_iff h4.ne' h5.ne', h3]
  ring

lemma pOne_eq {T S N : ℕ} (h : N ≤ T + S) (k : ℕ) (j : Fin T) :
    pOne T S N k j = 1 - q T S N ^ k := by
  classical
  have h0 : 0 < T + S := by have := j.2; omega
  have h1 := avg_prod_I h k ({j} : Finset (Fin T))
  rw [card_singleton, r_one h h0] at h1
  rw [← h1]
  have h2 : (0 : ℝ) < (draws T S N k).card := by
    rw [card_draws]; exact pow_pos (choose_pos' h) k
  rw [eq_sub_iff_add_eq, pOne, ← add_div, div_eq_one_iff_eq h2.ne', card_filter]
  push_cast
  rw [← sum_add_distrib]
  rw [show ((draws T S N k).card : ℝ) = ∑ x ∈ draws T S N k, (1 : ℝ) by simp]
  apply sum_congr rfl
  intro x _
  simp only [prod_singleton, I]
  split_ifs <;> simp

lemma union_bound {T S N : ℕ} (h : N ≤ T + S) (h0 : 0 < T + S) (k : ℕ) :
    1 - T * q T S N ^ k ≤ pAll T S N k := by
  classical
  have h2 : (0 : ℝ) < (draws T S N k).card := by
    rw [card_draws]; exact pow_pos (choose_pos' h) k
  rw [pAll_eq, le_div_iff₀ h2]
  have h3 : ∀ j : Fin T, ∑ x ∈ draws T S N k, I j x = q T S N ^ k * (draws T S N k).card := by
    intro j
    have h1 := avg_prod_I h k ({j} : Finset (Fin T))
    rw [card_singleton, r_one h h0, div_eq_iff h2.ne'] at h1
    simpa using h1
  have h4 : ∑ x ∈ draws T S N k, (1 - ∑ j : Fin T, I j x)
      = (1 - T * q T S N ^ k) * (draws T S N k).card := by
    rw [sum_sub_distrib, sum_comm, sum_congr rfl (fun j _ => h3 j)]
    simp
    ring
  rw [← h4]
  apply sum_le_sum
  intro x _
  by_cases hx : ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t
  · simp [I, hx]
  · have : ∏ j : Fin T, (1 - I j x) ≥ 0 := by
      apply prod_nonneg
      intro j _
      simp only [I]; split_ifs <;> norm_num
    push Not at hx
    obtain ⟨j, hj⟩ := hx
    have h5 : I j x ≤ ∑ j : Fin T, I j x :=
      single_le_sum (f := fun j => I j x) (fun i _ => by simp only [I]; split_ifs <;> norm_num) (mem_univ j)
    have h6 : I j x = 1 := by simp [I, hj]
    linarith

/-- Second moment bound. -/
lemma chebyshev {T S N : ℕ} (h : N ≤ T + S) (h0 : 0 < T + S) (k : ℕ)
    (hr : r T S N 2 ≤ q T S N ^ 2) (hr0 : 0 ≤ r T S N 2) (hl : 0 < T * q T S N ^ k) :
    pAll T S N k ≤ 1 / (T * q T S N ^ k) := by
  classical
  have h2 : (0 : ℝ) < (draws T S N k).card := by
    rw [card_draws]; exact pow_pos (choose_pos' h) k
  set M : ℝ := ((draws T S N k).card : ℝ) with hM
  set Q : ℝ := q T S N ^ k with hQ
  have h3 : ∀ j : Fin T, ∑ x ∈ draws T S N k, I j x = Q * M := by
    intro j
    have h1 := avg_prod_I h k ({j} : Finset (Fin T))
    rw [card_singleton, r_one h h0, div_eq_iff h2.ne'] at h1
    simpa using h1
  have h4 : ∀ i j : Fin T, ∑ x ∈ draws T S N k, I i x * I j x ≤
      (if i = j then Q * M else 0) + Q ^ 2 * M := by
    intro i j
    split_ifs with hij
    · subst hij
      have : ∀ x ∈ draws T S N k, I i x * I i x = I i x := by
        intro x _
        simp only [I]; split_ifs <;> simp
      rw [sum_congr rfl this, h3]
      have : 0 ≤ Q ^ 2 * M := by positivity
      linarith
    · have h1 := avg_prod_I h k ({i, j} : Finset (Fin T))
      rw [card_pair hij, div_eq_iff h2.ne'] at h1
      simp only [prod_pair hij] at h1
      rw [h1, zero_add]
      apply mul_le_mul_of_nonneg_right _ h2.le
      calc r T S N 2 ^ k ≤ (q T S N ^ 2) ^ k := pow_le_pow_left₀ hr0 hr k
        _ = Q ^ 2 := by rw [hQ, ← pow_mul, ← pow_mul, mul_comm]
  set L : ℝ := T * Q with hL
  have h5 : ∑ x ∈ draws T S N k, (∑ j : Fin T, I j x - L) ^ 2 ≤ L * M := by
    have e : ∀ x ∈ draws T S N k, (∑ j : Fin T, I j x - L) ^ 2
        = ∑ i : Fin T, ∑ j : Fin T, I i x * I j x - 2 * L * ∑ j : Fin T, I j x + L ^ 2 := by
      intro x _
      rw [← sum_mul_sum]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have e1 : ∑ x ∈ draws T S N k, ∑ j : Fin T, I j x = L * M := by
      rw [sum_comm, sum_congr rfl (fun j _ => h3 j)]
      simp [hL]; ring
    have e2 : ∑ x ∈ draws T S N k, ∑ i : Fin T, ∑ j : Fin T, I i x * I j x ≤ L * M + L ^ 2 * M := by
      rw [sum_comm]
      calc ∑ i : Fin T, ∑ x ∈ draws T S N k, ∑ j : Fin T, I i x * I j x
          ≤ ∑ i : Fin T, ∑ j : Fin T, ((if i = j then Q * M else 0) + Q ^ 2 * M) := by
            apply sum_le_sum
            intro i _
            rw [sum_comm]
            exact sum_le_sum fun j _ => h4 i j
        _ = L * M + L ^ 2 * M := by
            simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [hL]; ring
    rw [e1]
    have e3 : ∑ x ∈ draws T S N k, L ^ 2 = L ^ 2 * M := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [e3]
    nlinarith
  have h6 : pAll T S N k * M * L ^ 2 ≤ ∑ x ∈ draws T S N k, (∑ j : Fin T, I j x - L) ^ 2 := by
    rw [pAll_eq, ← hM, div_mul_cancel₀ _ h2.ne', sum_mul]
    apply sum_le_sum
    intro x _
    by_cases hx : ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t
    · simp [I, hx]
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      rw [prod_eq_zero (mem_univ j) (by simp [I, hj]), zero_mul]
      positivity
  have h7 : (pAll T S N k * L) * (M * L) ≤ 1 * (M * L) := by nlinarith
  rw [le_div_iff₀ hl]
  exact le_of_mul_le_mul_right h7 (by positivity)


lemma r_nonneg (T S N i : ℕ) : 0 ≤ r T S N i := by unfold r; positivity

lemma q_nonneg {T S N : ℕ} (h : N ≤ T + S) : 0 ≤ q T S N := by
  have : (N : ℝ) ≤ (T : ℝ) + S := by exact_mod_cast h
  unfold q
  apply div_nonneg <;> [linarith; positivity]

lemma q_pos {T S N : ℕ} (h : N < T + S) : 0 < q T S N := by
  have : (N : ℝ) < (T : ℝ) + S := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ N := N.cast_nonneg
  unfold q
  apply div_pos <;> linarith

lemma r_succ (T S N i : ℕ) (hi : i < T + S) :
    r T S N (i + 1) = r T S N i * (((T + S - i - N : ℕ) : ℝ) / ((T : ℝ) + S - i)) := by
  have h1 := Nat.choose_mul_succ_eq (T + S - (i + 1)) N
  have h2 : T + S - (i + 1) + 1 = T + S - i := by omega
  rw [h2] at h1
  have h3 : (((T + S - (i + 1)).choose N * (T + S - i) : ℕ) : ℝ)
      = (((T + S - i).choose N * (T + S - i - N) : ℕ) : ℝ) := by rw [h1]
  have hi' : (i : ℝ) < (T : ℝ) + S := by exact_mod_cast hi
  have h4 : ((T + S - i : ℕ) : ℝ) = (T : ℝ) + S - i := by
    rw [Nat.cast_sub hi.le]; push_cast; ring
  rw [Nat.cast_mul, Nat.cast_mul, h4] at h3
  have h5 : (T : ℝ) + S - i ≠ 0 := by linarith
  unfold r
  rw [div_mul_div_comm, ← h3, mul_div_mul_right _ _ h5]

lemma r_zero {T S N : ℕ} (h : N ≤ T + S) : r T S N 0 = 1 := by
  unfold r
  exact div_self (choose_pos' h).ne'

lemma r_le {T S N : ℕ} (h : N ≤ T + S) (i : ℕ) (hi : i ≤ T + S) : r T S N i ≤ q T S N ^ i := by
  induction i with
  | zero => simp [r_zero h]
  | succ i ih =>
    have hi' : i < T + S := hi
    rw [r_succ T S N i hi', pow_succ]
    apply mul_le_mul (ih hi'.le) _ _ (pow_nonneg (q_nonneg h) i)
    · have a1 : (i : ℝ) < (T : ℝ) + S := by exact_mod_cast hi'
      have a2 : (N : ℝ) ≤ (T : ℝ) + S := by exact_mod_cast h
      have a3 : (0 : ℝ) ≤ N := N.cast_nonneg
      have a4 : (0 : ℝ) ≤ i := i.cast_nonneg
      unfold q
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      by_cases h6 : N + i ≤ T + S
      · have : ((T + S - i - N : ℕ) : ℝ) = (T : ℝ) + S - i - N := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]
        nlinarith [mul_nonneg a3 a4]
      · have : T + S - i - N = 0 := by omega
        rw [this]
        simp only [Nat.cast_zero, zero_mul]
        apply mul_nonneg <;> linarith
    · have a1 : (i : ℝ) < (T : ℝ) + S := by exact_mod_cast hi'
      apply div_nonneg (by positivity) (by linarith)

lemma le_r {T S N : ℕ} (n : ℕ) (h1 : 2 * n + N ≤ T + S) (h0 : 0 < T + S) (hN : N < T + S)
    (hx : 2 * n * (N : ℝ) / (((T : ℝ) + S - N) * (T + S)) ≤ 1) (h2 : 2 * n ≤ T + S)
    (i : ℕ) (hi : i ≤ n) :
    q T S N ^ i * (1 - 2 * n * (N : ℝ) / (((T : ℝ) + S - N) * (T + S))) ^ i ≤ r T S N i := by
  have hN' : N ≤ T + S := hN.le
  set x := 2 * n * (N : ℝ) / (((T : ℝ) + S - N) * (T + S)) with hxd
  induction i with
  | zero => simp [r_zero hN']
  | succ i ih =>
    have hi' : i < T + S := by omega
    rw [r_succ T S N i hi', pow_succ, pow_succ, mul_mul_mul_comm]
    apply mul_le_mul (ih (by omega)) _ (mul_nonneg (q_nonneg hN') (by linarith)) (r_nonneg _ _ _ _)
    have a1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have a2 : (N : ℝ) < (T : ℝ) + S := by exact_mod_cast hN
    have a3 : (0 : ℝ) ≤ N := N.cast_nonneg
    have a4 : (0 : ℝ) ≤ i := i.cast_nonneg
    have a5 : 2 * (n : ℝ) ≤ (T : ℝ) + S := by exact_mod_cast h2
    have : ((T + S - i - N : ℕ) : ℝ) = (T : ℝ) + S - i - N := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    have e : q T S N * (1 - x) = ((T : ℝ) + S - N) / (T + S) - 2 * n * N / ((T + S) * (T + S)) := by
      rw [hxd, q]
      have : (T : ℝ) + S - N ≠ 0 := by linarith
      have : (T : ℝ) + S ≠ 0 := by linarith
      field_simp
    have e2 : ((T : ℝ) + S - i - N) / ((T : ℝ) + S - i)
        = ((T : ℝ) + S - N) / (T + S) - i * N / ((T + S) * (T + S - i)) := by
      have : (T : ℝ) + S - i ≠ 0 := by linarith
      have : (T : ℝ) + S ≠ 0 := by linarith
      field_simp
      ring
    rw [e, e2]
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by apply mul_pos <;> linarith) (by apply mul_pos <;> linarith)]
    have b1 : (i : ℝ) * (T + S) ≤ 2 * n * (T + S - i) := by nlinarith
    have b2 : 0 ≤ (N : ℝ) * (T + S) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left b1 b2]

lemma term_nonneg {T S N : ℕ} (h : N ≤ T + S) (k i : ℕ) :
    (T.choose i : ℝ) * r T S N i ^ k ≤ (T * q T S N ^ k) ^ i / i.factorial := by
  by_cases hi : i ≤ T
  · have h1 := r_le h i (by omega)
    calc (T.choose i : ℝ) * r T S N i ^ k ≤ ((T : ℝ) ^ i / i.factorial) * (q T S N ^ i) ^ k := by
          apply mul_le_mul (Nat.choose_le_pow_div i T) (pow_le_pow_left₀ (r_nonneg _ _ _ _) h1 k)
            (pow_nonneg (r_nonneg _ _ _ _) k) (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i k]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    have := q_nonneg h
    simp only [Nat.cast_zero, zero_mul]
    positivity

lemma term_upper {T S N : ℕ} (k n : ℕ) (h1 : 2 * n + N ≤ T + S) (hT : n < T) (hn : 1 ≤ n)
    (h2 : 2 * n ≤ T + S) :
    (T * q T S N ^ k) ^ n / n.factorial - (T.choose n : ℝ) * r T S N n ^ k ≤
      (T * q T S N ^ k) ^ n * ((n : ℝ) ^ 2 / T +
        2 * n ^ 2 * (k * (N / (T + S)) / ((T : ℝ) + S - N))) := by
  have hN : N < T + S := by omega
  have h0 : 0 < T + S := by omega
  have hq := q_pos hN
  have a2 : (N : ℝ) < (T : ℝ) + S := by exact_mod_cast hN
  have a3 : (0 : ℝ) ≤ N := N.cast_nonneg
  have a6 : 2 * (n : ℝ) + N ≤ (T : ℝ) + S := by exact_mod_cast h1
  have a7 : (n : ℝ) < T := by exact_mod_cast hT
  have a8 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 2 * n * (N : ℝ) / (((T : ℝ) + S - N) * (T + S)) ≤ 1 := by
    rw [div_le_one (by apply mul_pos <;> linarith)]
    apply mul_le_mul <;> linarith
  have hr := le_r n h1 h0 hN hx h2 n le_rfl
  set x := 2 * n * (N : ℝ) / (((T : ℝ) + S - N) * (T + S)) with hxd
  have hx0 : 0 ≤ x := by
    rw [hxd]; apply div_nonneg (by positivity); apply mul_nonneg <;> linarith
  have c1 : q T S N ^ (n * k) * (1 - (n * k : ℕ) * x) ≤ r T S N n ^ k := by
    calc q T S N ^ (n * k) * (1 - (n * k : ℕ) * x)
        ≤ q T S N ^ (n * k) * (1 - x) ^ (n * k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) (n * k)
          calc 1 - ((n * k : ℕ) : ℝ) * x = 1 + ((n * k : ℕ) : ℝ) * -x := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = (q T S N ^ n * (1 - x) ^ n) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by have : 0 ≤ 1 - x := by linarith
                                    positivity) hr k
  have hT0 : (0 : ℝ) < T := by linarith
  have c2 : (T : ℝ) ^ n / n.factorial * (1 - (n : ℝ) ^ 2 / T) ≤ T.choose n := by
    refine le_trans ?_ (Nat.pow_le_choose n T)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((n : ℝ) / T) by
      have : (n : ℝ) / T ≤ 1 := (div_le_one hT0).2 a7.le
      linarith) n
    calc (T : ℝ) ^ n * (1 - (n : ℝ) ^ 2 / T) = (T : ℝ) ^ n * (1 + n * -((n : ℝ) / T)) := by ring
      _ ≤ (T : ℝ) ^ n * (1 + -((n : ℝ) / T)) ^ n := by gcongr
      _ = ((T : ℝ) - n) ^ n := by rw [← mul_pow]; congr 1; field_simp; ring
      _ ≤ ((T + 1 - n : ℕ) : ℝ) ^ n := by
        apply pow_le_pow_left₀ (by linarith)
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
  set u := (n : ℝ) ^ 2 / T with hu
  have hu0 : 0 ≤ u := by positivity
  set v := ((n * k : ℕ) : ℝ) * x with hv
  have hv0 : 0 ≤ v := by positivity
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  set P := (T : ℝ) ^ n / n.factorial with hP
  have hP0 : 0 < P := by positivity
  set Q := q T S N ^ (n * k) with hQ
  have hQ0 : 0 < Q := by positivity
  have hR0 : 0 ≤ r T S N n ^ k := pow_nonneg (r_nonneg _ _ _ _) k
  have hle : r T S N n ^ k ≤ Q := by
    rw [hQ, pow_mul]; exact pow_le_pow_left₀ (r_nonneg _ _ _ _) (r_le hN.le n (by omega)) k
  have d1 : P * Q * (1 - u - v) ≤ (T.choose n : ℝ) * r T S N n ^ k := by
    have e1 : P * (1 - u) * r T S N n ^ k ≤ (T.choose n : ℝ) * r T S N n ^ k :=
      mul_le_mul_of_nonneg_right c2 hR0
    have e2 : P * (Q * (1 - v)) ≤ P * r T S N n ^ k := mul_le_mul_of_nonneg_left c1 hP0.le
    have e3 : P * u * r T S N n ^ k ≤ P * u * Q := mul_le_mul_of_nonneg_left hle (by positivity)
    nlinarith
  have d2 : (T * q T S N ^ k) ^ n = (P * n.factorial) * Q := by
    rw [hP, div_mul_cancel₀ _ (by positivity), mul_pow, hQ, ← pow_mul, mul_comm k n]
  have d3 : 2 * (n : ℝ) ^ 2 * (k * (N / (T + S)) / ((T : ℝ) + S - N)) = v := by
    rw [hv, hxd]; push_cast
    have : (T : ℝ) + S - N ≠ 0 := by linarith
    have : (T : ℝ) + S ≠ 0 := by linarith
    field_simp
  rw [d3, d2]
  have d4 : P * n.factorial * Q / n.factorial = P * Q := by
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [d4]
  have d5 : P * Q * (u + v) ≤ P * n.factorial * Q * (u + v) := by
    have : 0 ≤ P * Q * (u + v) := by positivity
    nlinarith
  nlinarith

/-- `rate` and `q`. -/
lemma rate_eq {T S N : ℕ} : rate T S N = - Real.log (q T S N) := by
  rw [rate, q, ← Real.log_inv, inv_div]

lemma frac_le_rate {T S N : ℕ} (h : N < T + S) : (N : ℝ) / (T + S) ≤ rate T S N := by
  have h1 := Real.log_le_sub_one_of_pos (q_pos h)
  have a2 : (N : ℝ) < (T : ℝ) + S := by exact_mod_cast h
  have a3 : (0 : ℝ) ≤ N := N.cast_nonneg
  have : q T S N = 1 - N / (T + S) := by
    unfold q
    have : (T : ℝ) + S ≠ 0 := by linarith
    field_simp
  rw [rate_eq]; linarith

lemma rate_le {T S N : ℕ} (h : N < T + S) : rate T S N ≤ (N : ℝ) / (T + S - N) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (q_pos h)
  have a2 : (N : ℝ) < (T : ℝ) + S := by exact_mod_cast h
  have a3 : (0 : ℝ) ≤ N := N.cast_nonneg
  have : (q T S N)⁻¹ = 1 + N / (T + S - N) := by
    unfold q
    have : (T : ℝ) + S - N ≠ 0 := by linarith
    rw [inv_div]
    field_simp
    ring
  rw [rate_eq]; linarith

lemma rate_pos {T S N : ℕ} (h : N < T + S) (hN : 1 ≤ N) : 0 < rate T S N := by
  refine lt_of_lt_of_le ?_ (frac_le_rate h)
  have a3 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have a2 : (N : ℝ) < (T : ℝ) + S := by exact_mod_cast h
  apply div_pos <;> linarith

/-- the key estimate, showing that the trials are not too many -/
lemma key {T S N k : ℕ} (h : N < T + S) (hN : 1 ≤ N) (hT : 1 ≤ T) (Λ : ℝ)
    (hΛ : T * q T S N ^ k ≤ Λ) :
    (T * q T S N ^ k) * (k * (N / (T + S))) ≤ Λ * (1 + Real.log ((T : ℝ) + S - N)) + 1 := by
  have hq := q_pos h
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have a3 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have a2 : (N : ℝ) + 1 ≤ (T : ℝ) + S := by exact_mod_cast h
  have a4 : (0 : ℝ) ≤ S := S.cast_nonneg
  set l := T * q T S N ^ k with hl
  have hl0 : 0 < l := by positivity
  set u := (N : ℝ) / (T + S) with hu
  have hu0 : 0 < u := by apply div_pos <;> linarith
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by linarith)]; linarith
  have hur : u ≤ rate T S N := frac_le_rate h
  have hs : 0 ≤ Real.log ((T : ℝ) + S - N) := Real.log_nonneg (by linarith)
  set L := rate T S N with hL
  have hL0 : 0 < L := rate_pos h hN
  have b1 : Real.log l = Real.log T - k * L := by
    rw [hl, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL, rate_eq]; ring
  have b2 : Real.log T ≤ L + Real.log ((T : ℝ) + S - N) := by
    rw [hL, rate_eq, q, Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_log (by linarith) (show (T : ℝ) ≤ T + S by linarith)
    linarith
  have b3 : 1 - l⁻¹ ≤ Real.log l := Real.one_sub_inv_le_log_of_pos hl0
  have b4 : l * (k * L) ≤ l * (L + Real.log ((T : ℝ) + S - N)) + 1 := by
    have : l * (1 - l⁻¹) ≤ l * Real.log l := mul_le_mul_of_nonneg_left b3 hl0.le
    have e : l * (1 - l⁻¹) = l - 1 := by field_simp
    have : k * L = Real.log T - Real.log l := by linarith
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left b2 hl0.le]
  have b5 : l * (k * u) * L ≤ (l * (1 + Real.log ((T : ℝ) + S - N)) + 1) * L := by
    have c1 : l * (k * u) * L = u * (l * (k * L)) := by ring
    rw [c1]
    calc u * (l * (k * L)) ≤ u * (l * (L + Real.log ((T : ℝ) + S - N)) + 1) := by gcongr
      _ = l * u * L + u * (l * Real.log ((T : ℝ) + S - N) + 1) := by ring
      _ ≤ l * 1 * L + L * (l * Real.log ((T : ℝ) + S - N) + 1) := by gcongr
      _ = _ := by ring
  have b6 := le_of_mul_le_mul_right b5 hL0
  refine b6.trans ?_
  gcongr


lemma hasSum_diff {T S N : ℕ} (h : N ≤ T + S) (k : ℕ) (l : ℝ) :
    HasSum (fun i : ℕ => (-1 : ℝ) ^ i * ((T.choose i : ℝ) * r T S N i ^ k - l ^ i / i.factorial))
      (pAll T S N k - Real.exp (-l)) := by
  have h1 : HasSum (fun i : ℕ => (-1 : ℝ) ^ i * ((T.choose i : ℝ) * r T S N i ^ k))
      (pAll T S N k) := by
    rw [pAll_sum h]
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun i : ℕ => (-1 : ℝ) ^ i * ((T.choose i : ℝ) * r T S N i ^ k))
      (s := range (T + 1)) (by
        intro i hi
        have : T < i := by simpa using hi
        simp [Nat.choose_eq_zero_of_lt this])
    simpa [mul_assoc] using this
  have h2 : HasSum (fun i : ℕ => (-1 : ℝ) ^ i * (l ^ i / i.factorial)) (Real.exp (-l)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (-l)
    rw [← Real.exp_eq_exp_ℝ] at this
    have e : (fun i : ℕ => (-1 : ℝ) ^ i * (l ^ i / i.factorial)) =
        fun i : ℕ => (-l) ^ i / i.factorial := by
      funext i
      rw [neg_pow]; ring
    rw [e]
    exact this
  simpa [mul_sub] using h1.sub h2

lemma lim (T S N k : ℕ → ℕ) (Λ : ℝ) (hT : ∀ n, n ≤ T n) (hN : ∀ n, 1 ≤ N n)
    (hs : ∀ n, N n + n ≤ T n + S n)
    (hl : ∀ n, T n * q (T n) (S n) (N n) ^ k n ≤ Λ) :
    Tendsto (fun n => pAll (T n) (S n) (N n) (k n) -
      Real.exp (-(T n * q (T n) (S n) (N n) ^ k n))) atTop (𝓝 0) := by
  have hNle : ∀ n, N n ≤ T n + S n := fun n => by have := hs n; omega
  have hl0 : ∀ n, 0 ≤ T n * q (T n) (S n) (N n) ^ k n := fun n => by
    have := q_nonneg (hNle n); positivity
  have hΛ : 0 ≤ Λ := (hl0 0).trans (hl 0)
  have e : (fun n => pAll (T n) (S n) (N n) (k n) -
      Real.exp (-(T n * q (T n) (S n) (N n) ^ k n))) =
      fun n => ∑' i : ℕ, (-1 : ℝ) ^ i * (((T n).choose i : ℝ) * r (T n) (S n) (N n) i ^ k n -
        (T n * q (T n) (S n) (N n) ^ k n) ^ i / i.factorial) := by
    funext n
    exact (hasSum_diff (hNle n) (k n) _).tsum_eq.symm
  rw [e]
  have habs : ∀ n i : ℕ, ‖(-1 : ℝ) ^ i * (((T n).choose i : ℝ) * r (T n) (S n) (N n) i ^ k n -
        (T n * q (T n) (S n) (N n) ^ k n) ^ i / i.factorial)‖ =
        (T n * q (T n) (S n) (N n) ^ k n) ^ i / i.factorial -
          ((T n).choose i : ℝ) * r (T n) (S n) (N n) i ^ k n := by
    intro n i
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (term_nonneg (hNle n) (k n) i))]
  have key0 : Tendsto (fun n => ∑' i : ℕ, (-1 : ℝ) ^ i * (((T n).choose i : ℝ) *
      r (T n) (S n) (N n) i ^ k n - (T n * q (T n) (S n) (N n) ^ k n) ^ i / i.factorial)) atTop
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => Λ ^ i / i.factorial)
      (Real.summable_pow_div_factorial Λ) ?_ ?_
    · intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · apply tendsto_const_nhds.congr
        intro n
        simp [r_zero (hNle n)]
      · set s : ℕ → ℝ := fun n => (T n : ℝ) + S n - N n with hsd
        have hsn : ∀ n : ℕ, (n : ℝ) ≤ s n := by
          intro n
          have : (N n : ℝ) + n ≤ T n + S n := by exact_mod_cast hs n
          simp only [hsd]; linarith
        have hsT : Tendsto s atTop atTop := tendsto_atTop_mono hsn tendsto_natCast_atTop_atTop
        have hTT : Tendsto (fun n => (T n : ℝ)) atTop atTop :=
          tendsto_atTop_mono (fun n => by exact_mod_cast hT n) tendsto_natCast_atTop_atTop
        have l1 : Tendsto (fun n => Real.log (s n) / s n) atTop (𝓝 0) := by
          have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
          exact this.comp hsT
        have l2 : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsT
        have l3 : Tendsto (fun n => (T n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hTT
        have l4 : Tendsto (fun n => Λ ^ i * (i : ℝ) ^ 2 * (T n : ℝ)⁻¹ + 2 * (i : ℝ) ^ 2 * Λ ^ (i - 1)
            * ((Λ + 1) * (s n)⁻¹ + Λ * (Real.log (s n) / s n))) atTop (𝓝 0) := by
          have := (l3.const_mul (Λ ^ i * (i : ℝ) ^ 2)).add (((l2.const_mul (Λ + 1)).add
            (l1.const_mul Λ)).const_mul (2 * (i : ℝ) ^ 2 * Λ ^ (i - 1)))
          simpa using this
        apply squeeze_zero_norm' _ l4
        filter_upwards [eventually_ge_atTop (2 * i + 1)] with n hn
        rw [habs]
        have g1 := hs n
        have g2 := hT n
        have hNlt : N n < T n + S n := by omega
        refine (term_upper (k n) i (by omega) (by omega) hi (by omega)).trans ?_
        have hk := key hNlt (hN n) (by omega) Λ (hl n)
        set l := T n * q (T n) (S n) (N n) ^ k n with hld
        have hl0' : 0 ≤ l := hl0 n
        have hll : l ≤ Λ := hl n
        have hs0 : 0 < s n := lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega)) (hsn n)
        have hT0 : (0 : ℝ) < T n := by exact_mod_cast (show 0 < T n by omega)
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have m1 : l ^ (j + 1) * (((j + 1 : ℕ) : ℝ) ^ 2 / T n) ≤
            Λ ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 * (T n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, ← mul_assoc]
          gcongr
        have m2 : l ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℝ) ^ 2 *
            (k n * (N n / (T n + S n)) / ((T n : ℝ) + S n - N n))) ≤
            2 * ((j + 1 : ℕ) : ℝ) ^ 2 * Λ ^ j * ((Λ + 1) * (s n)⁻¹ + Λ * (Real.log (s n) / s n)) := by
          have e1 : l ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℝ) ^ 2 *
            (k n * (N n / (T n + S n)) / ((T n : ℝ) + S n - N n))) =
            2 * ((j + 1 : ℕ) : ℝ) ^ 2 * l ^ j * (l * (k n * (N n / (T n + S n))) * (s n)⁻¹) := by
            simp only [hsd]; rw [pow_succ]; ring
          have e2 : (Λ + 1) * (s n)⁻¹ + Λ * (Real.log (s n) / s n) =
              (Λ * (1 + Real.log (s n)) + 1) * (s n)⁻¹ := by ring
          have pos : 0 ≤ l * (k n * ((N n : ℝ) / (T n + S n))) := by positivity
          rw [e1, e2]
          have hk' : l * (k n * ((N n : ℝ) / (T n + S n))) ≤ Λ * (1 + Real.log (s n)) + 1 := hk
          gcongr
        rw [mul_add]
        exact add_le_add m1 m2
    · filter_upwards with n i
      rw [habs]
      have h1 : 0 ≤ ((T n).choose i : ℝ) * r (T n) (S n) (N n) i ^ k n := by
        have := r_nonneg (T n) (S n) (N n) i
        positivity
      have h2 : (T n * q (T n) (S n) (N n) ^ k n) ^ i / i.factorial ≤ Λ ^ i / i.factorial := by
        have := hl0 n
        have := hl n
        gcongr
      linarith
  simpa using key0

/-- The Poisson limit, uniform version. -/
lemma poisson (Λ δ : ℝ) (hδ : 0 < δ) : ∃ T₀ : ℕ, ∀ T S N k : ℕ, T₀ ≤ T → 1 ≤ N → N + T₀ ≤ T + S →
    T * q T S N ^ k ≤ Λ → |pAll T S N k - Real.exp (-(T * q T S N ^ k))| < δ := by
  by_contra hcon
  push Not at hcon
  choose T S N k h1 h2 h3 h4 h5 using hcon
  have := lim T S N k Λ h1 h2 h3 h4
  rw [Metric.tendsto_atTop] at this
  obtain ⟨n, hn⟩ := this δ hδ
  have h6 := hn n le_rfl
  rw [Real.dist_eq, sub_zero] at h6
  exact absurd h6 (not_lt.2 (h5 n))

lemma exp_a {c : ℝ} (hc : 1 < c) : 0 < Real.log (c / (c - 1)) ∧
    Real.exp (-Real.log (c / (c - 1))) = 1 - 1 / c := by
  have h0 : 0 < c - 1 := by linarith
  constructor
  · apply Real.log_pos
    rw [lt_div_iff₀ h0]; linarith
  · rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp

lemma log_l {T S N : ℕ} (h : N < T + S) (hT : 1 ≤ T) (k : ℕ) :
    T * q T S N ^ k = Real.exp (Real.log T - k * rate T S N) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.exp_sub, Real.exp_log hT', rate_eq, mul_neg, Real.exp_neg, ← Real.log_pow,
    Real.exp_log (pow_pos (q_pos h) k)]
  field_simp

lemma part2 (c : ℝ) (hc : 1 < c) (ε : ℝ) (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T S N : ℕ,
      T₀ ≤ T → 1 ≤ N → N + T₀ ≤ T + S →
        ∃ K : ℕ, IsLeast {k : ℕ | 1 - 1 / c ≤ pAll T S N k} K ∧
          ⌈(Real.log T - Real.log (Real.log (c / (c - 1))) - ε) / rate T S N⌉₊ ≤ K ∧
          K ≤ ⌈(Real.log T - Real.log (Real.log (c / (c - 1))) + ε) / rate T S N⌉₊ := by
  classical
  obtain ⟨ha, hea⟩ := exp_a hc
  set a := Real.log (c / (c - 1)) with had
  have hp : 0 < 1 - 1 / c := by rw [← hea]; exact Real.exp_pos _
  have hlo : a * Real.exp (-ε) < a := by
    have : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    nlinarith
  have hhi : a < a * Real.exp ε := by
    have : 1 < Real.exp ε := by rw [Real.one_lt_exp_iff]; linarith
    nlinarith
  set δ := min (Real.exp (-(a * Real.exp (-ε))) - Real.exp (-a))
    (Real.exp (-a) - Real.exp (-(a * Real.exp ε))) with hδd
  have hδ : 0 < δ := by
    apply lt_min
    · rw [sub_pos, Real.exp_lt_exp]; linarith
    · rw [sub_pos, Real.exp_lt_exp]; linarith
  have hδ1 : δ ≤ Real.exp (-(a * Real.exp (-ε))) - Real.exp (-a) := min_le_left _ _
  have hδ2 : δ ≤ Real.exp (-a) - Real.exp (-(a * Real.exp ε)) := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := poisson (max a (1 / (1 - 1 / c))) δ hδ
  refine ⟨T₀ + 2, ?_⟩
  intro T S N hT hN hs
  have hNlt : N < T + S := by omega
  have hL := rate_pos hNlt hN
  set L := rate T S N with hLd
  set k' := ⌈(Real.log T - Real.log a + ε) / L⌉₊ with hk'
  have hmem : 1 - 1 / c ≤ pAll T S N k' := by
    have h1 : (Real.log T - Real.log a + ε) / L ≤ k' := Nat.le_ceil _
    rw [div_le_iff₀ hL] at h1
    have h2 : T * q T S N ^ k' ≤ a * Real.exp (-ε) := by
      rw [log_l hNlt (by omega)]
      have e : a * Real.exp (-ε) = Real.exp (Real.log a + -ε) := by
        rw [Real.exp_add, Real.exp_log ha]
      rw [e, Real.exp_le_exp]
      linarith
    have h3 := hT₀ T S N k' (by omega) hN (by omega) ((h2.trans hlo.le).trans (le_max_left _ _))
    have h4 := (abs_lt.1 h3).1
    have h5 : Real.exp (-(a * Real.exp (-ε))) ≤ Real.exp (-(T * q T S N ^ k')) := by
      rw [Real.exp_le_exp]; linarith
    linarith
  have hex : ∃ k, 1 - 1 / c ≤ pAll T S N k := ⟨k', hmem⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩, ?_,
    Nat.find_min' hex hmem⟩
  have hK := Nat.find_spec hex
  set K := Nat.find hex
  rw [Nat.ceil_le]
  by_contra hlt
  push Not at hlt
  rw [lt_div_iff₀ hL] at hlt
  have h2 : a * Real.exp ε < T * q T S N ^ K := by
    rw [log_l hNlt (by omega)]
    have e : a * Real.exp ε = Real.exp (Real.log a + ε) := by
      rw [Real.exp_add, Real.exp_log ha]
    rw [e, Real.exp_lt_exp]
    linarith
  by_cases hb : T * q T S N ^ K ≤ max a (1 / (1 - 1 / c))
  · have h3 := hT₀ T S N K (by omega) hN (by omega) hb
    have h4 := (abs_lt.1 h3).2
    have h5 : Real.exp (-(T * q T S N ^ K)) ≤ Real.exp (-(a * Real.exp ε)) := by
      rw [Real.exp_le_exp]; linarith
    linarith
  · push Not at hb
    have h6 : 1 / (1 - 1 / c) < T * q T S N ^ K := lt_of_le_of_lt (le_max_right _ _) hb
    have h7 : 0 < T * q T S N ^ K := lt_trans (by positivity) h6
    have h8 := chebyshev hNlt.le (by omega) K (r_le hNlt.le 2 (by omega)) (r_nonneg _ _ _ _) h7
    have h9 : 1 / (T * q T S N ^ K) < 1 - 1 / c := by
      rw [div_lt_comm₀ h7 hp]; exact h6
    linarith

lemma part2c (c : ℝ) (hc : 1 < c) (D : ℕ) : ∃ T₀ : ℕ, ∀ T S N : ℕ,
      T₀ ≤ T → N ≤ T + S → T + S ≤ N + D → 1 - 1 / c ≤ pAll T S N 2 := by
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (c * D ^ 2)
  refine ⟨T₀ + 1, ?_⟩
  intro T S N hT hN hD
  refine le_trans ?_ (union_bound hN (by omega) 2)
  have h1 : (T₀ : ℝ) + 1 ≤ T := by exact_mod_cast hT
  have h2 : (N : ℝ) ≤ T + S := by exact_mod_cast hN
  have h3 : (T : ℝ) + S ≤ N + D := by exact_mod_cast hD
  have h4 : (0 : ℝ) ≤ S := S.cast_nonneg
  have h5 : (0 : ℝ) ≤ T₀ := T₀.cast_nonneg
  have hT1 : (0 : ℝ) < T := by linarith
  have h6 : q T S N ≤ D / T := by
    unfold q
    apply div_le_div₀ <;> linarith [D.cast_nonneg (α := ℝ)]
  have h7 : T * q T S N ^ 2 ≤ 1 / c := by
    calc (T : ℝ) * q T S N ^ 2 ≤ (T : ℝ) * ((D : ℝ) / T) ^ 2 := by
          have := q_nonneg hN
          gcongr
      _ = (D : ℝ) ^ 2 / T := by field_simp
      _ ≤ 1 / c := by
          rw [div_le_div_iff₀ hT1 (by linarith)]
          linarith
  linarith

lemma part2b (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (hc : 1 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T S : ℕ, T₀ ≤ T →
      ∃ K : ℕ, IsLeast {k : ℕ | 1 - 1 / c ≤ pAll T S N k} K ∧
        |(K : ℝ) - ((T : ℝ) + S) / N * (Real.log T - Real.log (Real.log (c / (c - 1))))| ≤
          ε * (((T : ℝ) + S) / N) := by
  obtain ⟨T₁, h1⟩ := part2 c hc (ε / 2) (by linarith)
  set b := Real.log (Real.log (c / (c - 1))) with hb
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have t1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have t3 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have t4 : Tendsto (fun n : ℕ => Real.log n / n + (1 + |b|) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using t2.add (t3.const_mul (1 + |b|))
  have e1 := t1.eventually_ge_atTop (|b| + ε)
  have e2 := t4.eventually_lt_const (show (0 : ℝ) < ε / 2 / N by positivity)
  obtain ⟨T₂, h2⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨T₁ + T₂ + N + 1, ?_⟩
  intro T S hT
  obtain ⟨K, hK, hK1, hK2⟩ := h1 T S N (by omega) hN (by omega)
  refine ⟨K, hK, ?_⟩
  obtain ⟨g1, g2⟩ := h2 T (by omega)
  have hNlt : N < T + S := by omega
  have hL := rate_pos hNlt hN
  have hL1 := frac_le_rate hNlt
  have hL2 := rate_le hNlt
  set L := rate T S N with hLd
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hS0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have hNT : (N : ℝ) < T := by exact_mod_cast (show N < T by omega)
  have hb1 := neg_abs_le b
  have hb2 := le_abs_self b
  set X := Real.log T - b with hX
  have hX0 : ε ≤ X := by linarith
  set w := ((T : ℝ) + S) / N with hw
  have hw0 : 0 < w := by positivity
  -- 1 / L between w - 1 and w
  have i1 : 1 / L ≤ w := by
    rw [div_le_iff₀ hL, hw]
    calc (1 : ℝ) = ((T : ℝ) + S) / N * (N / (T + S)) := by field_simp
      _ ≤ _ := by gcongr
  have i2 : w - 1 ≤ 1 / L := by
    rw [le_div_iff₀ hL]
    have : w - 1 = ((T : ℝ) + S - N) / N := by rw [hw]; field_simp
    rw [this]
    have h3 : 0 < (T : ℝ) + S - N := by linarith
    calc ((T : ℝ) + S - N) / N * L ≤ ((T : ℝ) + S - N) / N * (N / (T + S - N)) := by gcongr
      _ = 1 := by field_simp
  have i3 : X + 1 ≤ ε / 2 * w := by
    have : Real.log T / T + (1 + |b|) * (T : ℝ)⁻¹ = (Real.log T + 1 + |b|) / T := by
      field_simp; ring
    rw [this, div_lt_div_iff₀ hT0 (by linarith)] at g2
    have : X + 1 ≤ (ε / 2 * T) / N := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    refine this.trans ?_
    rw [hw, mul_div_assoc]
    gcongr
    linarith
  have j1 : (X - ε / 2) / L ≤ K := Nat.ceil_le.1 hK1
  have j2 : (K : ℝ) ≤ (X + ε / 2) / L + 1 := by
    have : 0 ≤ (X + ε / 2) / L := by apply div_nonneg _ hL.le; linarith
    have h4 := (Nat.ceil_lt_add_one this).le
    exact le_trans (by exact_mod_cast hK2) h4
  rw [div_eq_mul_one_div] at j1 j2
  have j3 : (X - ε / 2) * (w - 1) ≤ (X - ε / 2) * (1 / L) :=
    mul_le_mul_of_nonneg_left i2 (by linarith)
  have j4 : (X + ε / 2) * (1 / L) ≤ (X + ε / 2) * w := mul_le_mul_of_nonneg_left i1 (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

lemma part3 (T S N : ℕ) (hN : 1 ≤ N) (h : N < T + S) (j : Fin T) (c : ℝ) (hc : 1 < c) :
      IsLeast {k : ℕ | 1 - 1 / c ≤ pOne T S N k j} ⌈Real.log c / rate T S N⌉₊ := by
  have hL := rate_pos h hN
  have hc0 : 0 < c := by linarith
  have key : ∀ k : ℕ, 1 - 1 / c ≤ pOne T S N k j ↔ Real.log c / rate T S N ≤ k := by
    intro k
    rw [pOne_eq h.le, sub_le_sub_iff_left, div_le_iff₀ hL]
    have hq := pow_pos (q_pos h) k
    rw [← Real.log_le_log_iff hq (by positivity), Real.log_pow, one_div, Real.log_inv, rate_eq]
    constructor <;> intro h <;> linarith
  constructor
  · exact (key _).2 (Nat.le_ceil _)
  · intro k hk
    exact Nat.ceil_le.2 ((key k).1 hk)

end OMA.P_mo_215062_c2

theorem OMA.solution : type_of% @OMA.S_mo_215062_c2.main :=
  ⟨fun T S N k _ _ h => OMA.P_mo_215062_c2.part1 T S N k h,
    OMA.P_mo_215062_c2.part2, OMA.P_mo_215062_c2.part2c, OMA.P_mo_215062_c2.part2b,
    OMA.P_mo_215062_c2.part3⟩
