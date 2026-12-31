import OMAStatements.S_mo_242304_c2

namespace OMA.P_mo_242304_c2

/-- Elementary exponential domination: for any `k : ℕ`, eventually `n ^ k + n + 4 ≤ 2 ^ n`. -/
lemma exists_pow_lt_two_pow (k : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n ^ k + n + 4 ≤ 2 ^ n := by
  have h1 : ∀ d : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (n : ℝ) ^ d < (2 : ℝ) ^ n := by
    intro d
    have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ d / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
      exact h
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    refine ⟨M, fun n hn => ?_⟩
    have hlt := hM n hn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rwa [div_lt_one hpos] at hlt
  obtain ⟨M1, hM1⟩ := h1 (k + 2)
  refine ⟨max M1 6, fun n hn => ?_⟩
  have hnM : M1 ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : (n : ℝ) ^ (k + 2) < (2 : ℝ) ^ n := hM1 n hnM
  have hnat : n ^ (k + 2) < 2 ^ n := by exact_mod_cast hlt
  have hbound : n ^ k + n + 4 ≤ n ^ (k + 2) := by
    have hpow : n ^ (k + 2) = n ^ k * n * n := by rw [pow_succ, pow_succ]
    rw [hpow]
    by_cases hk0 : k = 0
    · subst hk0; simp; nlinarith
    · have hnk : n ≤ n ^ k := Nat.le_self_pow hk0 n
      calc n ^ k + n + 4 ≤ n ^ k + n ^ k + n ^ k := by omega
        _ = n ^ k * 3 := by ring
        _ ≤ n ^ k * (n * n) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = n ^ k * n * n := by ring
  exact hbound.trans hnat.le

/-- Given `n_x + 1 ≤ n_y + 1` and `n_y + 2 ≤ 2 ^ (n_x + 1)`, build an `(n_x + 1) × (n_y + 1)`
Boolean matrix with distinct rows, distinct columns, and nonzero last row and last column. -/
lemma exists_matrix (n_x n_y : ℕ) (hlo : n_x + 1 ≤ n_y) (hhi : n_y + 2 ≤ 2 ^ (n_x + 1)) :
    ∃ M : Fin (n_x + 1) → Fin (n_y + 1) → Bool,
      Function.Injective M ∧
      Function.Injective (fun j i => M i j) ∧
      (∃ j, M (Fin.last n_x) j = true) ∧
      (∃ i, M i (Fin.last n_y) = true) := by
  let S_sing : Finset (Finset (Fin (n_x + 1))) := Finset.univ.image (fun i : Fin (n_x + 1) => {i})
  let S_big : Finset (Finset (Fin (n_x + 1))) := Finset.univ.filter (fun A : Finset (Fin (n_x + 1)) => 2 ≤ A.card)
  have hS_sing_card : S_sing.card = n_x + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h), Finset.card_fin]
  have hS_small : (Finset.univ.filter (fun A : Finset (Fin (n_x + 1)) => A.card < 2)).card = n_x + 2 := by
    have heq : Finset.univ.filter (fun A : Finset (Fin (n_x + 1)) => A.card < 2) = insert ∅ S_sing := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_sing, Finset.mem_image]
      constructor
      · intro hlt
        interval_cases h : A.card
        · exact Or.inl (Finset.card_eq_zero.mp h)
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
          exact Or.inr ⟨a, rfl⟩
      · rintro (rfl | ⟨a, rfl⟩) <;> simp
    rw [heq, Finset.card_insert_of_notMem]
    · rw [hS_sing_card]
    · simp only [S_sing, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a ha
      exact (Finset.singleton_ne_empty a) ha
  have hS_big_card : n_y - n_x ≤ S_big.card := by
    have htot : S_big.card + (Finset.univ.filter (fun A : Finset (Fin (n_x + 1)) => A.card < 2)).card =
        2 ^ (n_x + 1) := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin (n_x + 1)))))
        (p := fun A => 2 ≤ A.card)
      have heq : Finset.univ.filter (fun A : Finset (Fin (n_x + 1)) => ¬ 2 ≤ A.card) =
          Finset.univ.filter (fun A : Finset (Fin (n_x + 1)) => A.card < 2) := by
        ext A; simp [not_le]
      rw [heq] at hsplit
      rw [hsplit, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    omega
  -- Choose an injection from Fin (n_y - n_x) into S_big
  let e_big : Fin (n_y - n_x) ↪ S_big :=
    (Fin.castLEOrderEmb hS_big_card).toEmbedding.trans S_big.equivFin.symm.toEmbedding
  -- Define column subsets: singletons for j ≤ n_x, distinct sets of size ≥ 2 for j > n_x
  let col : Fin (n_y + 1) → Finset (Fin (n_x + 1)) := fun j =>
    if hj : j.val < n_x + 1 then {⟨j.val, hj⟩}
    else (e_big ⟨j.val - (n_x + 1), by omega⟩).val
  have hcol_inj : Function.Injective col := by
    intro j1 j2 h
    by_cases h1 : j1.val < n_x + 1 <;> by_cases h2 : j2.val < n_x + 1
    · simp only [col, h1, h2, dite_true] at h
      have hs := Finset.singleton_injective h
      exact Fin.ext (Fin.mk.inj hs)
    · simp only [col, h1, h2, dite_true, dite_false] at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_singleton] at hcard
      have hbig : 2 ≤ (e_big ⟨j2.val - (n_x + 1), by omega⟩).val.card :=
        (Finset.mem_filter.mp (e_big _).property).2
      omega
    · simp only [col, h1, h2, dite_true, dite_false] at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_singleton] at hcard
      have hbig : 2 ≤ (e_big ⟨j1.val - (n_x + 1), by omega⟩).val.card :=
        (Finset.mem_filter.mp (e_big _).property).2
      omega
    · simp only [col, h1, h2, dite_false] at h
      have heq := e_big.injective (Subtype.ext h)
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
  let M : Fin (n_x + 1) → Fin (n_y + 1) → Bool := fun i j => decide (i ∈ col j)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of rows: column i separates row i from all other rows
    intro i1 i2 h
    by_contra hne
    have hval := congrFun h ⟨i1.val, by omega⟩
    simp only [M, col, i1.isLt, dite_true, Finset.mem_singleton, decide_eq_decide] at hval
    have : i2 = i1 := hval.mp trivial
    exact hne this.symm
  · -- Injectivity of columns: follows from injectivity of col
    intro j1 j2 h
    apply hcol_inj
    ext i
    have hval := congrFun h i
    simp only [M, decide_eq_decide] at hval
    exact hval
  · -- Last row is nonzero: column n_x has true at row n_x
    refine ⟨⟨n_x, by omega⟩, ?_⟩
    simp [M, col, Fin.last]
  · -- Last column is nonzero: col (Fin.last n_y) has size ≥ 2
    have hnot : ¬ (Fin.last n_y).val < n_x + 1 := by simp [Fin.last]; omega
    have hbig : 2 ≤ (col (Fin.last n_y)).card := by
      simp only [col, hnot, dite_false]
      exact (Finset.mem_filter.mp (e_big _).property).2
    have hne : (col (Fin.last n_y)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [M, hi]⟩

end OMA.P_mo_242304_c2

theorem OMA.solution : type_of% @OMA.S_mo_242304_c2.main := by
  rintro ⟨c, hc, N, hN⟩
  let k : ℕ := Nat.ceil c
  have hck : c ≤ (k : ℝ) := Nat.le_ceil c
  obtain ⟨M, hM⟩ := OMA.P_mo_242304_c2.exists_pow_lt_two_pow k
  let n_x : ℕ := max (max N 2) M
  have hnx_N : N ≤ n_x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnx_2 : 2 ≤ n_x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnx_M : M ≤ n_x := le_max_right _ _
  have hnx_1R : (1 : ℝ) ≤ (n_x : ℝ) := by exact_mod_cast (by omega : 1 ≤ n_x)
  let n_y : ℕ := max (max N (n_x + 1)) (Nat.floor ((n_x : ℝ) ^ c) + 1)
  have hny_N : N ≤ n_y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hny_lo : n_x + 1 ≤ n_y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hny_gt : (n_x : ℝ) ^ c < (n_y : ℝ) := by
    have hf : (n_x : ℝ) ^ c < (Nat.floor ((n_x : ℝ) ^ c) + 1 : ℝ) := Nat.lt_floor_add_one _
    have hle : ((Nat.floor ((n_x : ℝ) ^ c) + 1 : ℕ) : ℝ) ≤ (n_y : ℝ) := by
      exact_mod_cast le_max_right (max N (n_x + 1)) (Nat.floor ((n_x : ℝ) ^ c) + 1)
    push_cast at hle
    exact lt_of_lt_of_le hf hle
  have hpow_le : (n_x : ℝ) ^ c ≤ (n_x : ℝ) ^ k := by
    calc (n_x : ℝ) ^ c ≤ (n_x : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hnx_1R hck
      _ = (n_x : ℝ) ^ k := Real.rpow_natCast _ _
  have hfl_le : Nat.floor ((n_x : ℝ) ^ c) ≤ n_x ^ k :=
    Nat.floor_le_of_le (by exact_mod_cast hpow_le)
  have hny_hi : n_y + 2 ≤ 2 ^ (n_x + 1) := by
    have hdom := hM n_x hnx_M
    have hny_bound : n_y ≤ n_x ^ k + n_x + 1 := by
      have h1 : N ≤ n_x := hnx_N
      have h2 : Nat.floor ((n_x : ℝ) ^ c) + 1 ≤ n_x ^ k + 1 := by omega
      omega
    have hpow2 : 2 ^ (n_x + 1) = 2 * 2 ^ n_x := by rw [pow_succ]; ring
    omega
  exact hN n_x n_y hnx_N hny_N hny_gt (OMA.P_mo_242304_c2.exists_matrix n_x n_y hny_lo hny_hi)
