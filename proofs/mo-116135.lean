import OMAStatements.S_mo_116135

open OMA.S_mo_116135

private lemma mem_squareRoots (b n : ℤ) :
    b ∈ squareRoots n ↔ b ^ 2 = n := by
  by_cases hs : Int.sqrt n ^ 2 = n
  · simp only [squareRoots, if_pos hs, Finset.mem_insert, Finset.mem_singleton]
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hs]
  · simp only [squareRoots, if_neg hs, Finset.notMem_empty, false_iff]
    intro hb
    apply hs
    rw [sq]
    exact (Int.exists_mul_self n).mp ⟨b, by rwa [← sq]⟩

-- 两个坐标的分母分别为 d²、d³ 时，曲线方程可在整数环内检验。
private lemma clearDenominators (a b k : ℤ) (d : ℕ) (hd : 0 < d) :
    ((b : ℚ) / (d : ℚ) ^ 3) ^ 2 = ((a : ℚ) / (d : ℚ) ^ 2) ^ 3 + (k : ℚ) ↔
      b ^ 2 = a ^ 3 + k * (d : ℤ) ^ 6 := by
  have h : (d : ℚ) ^ 6 ≠ 0 := by positivity
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  change (b : ℚ) ^ 2 / (d : ℚ) ^ 6 = (a : ℚ) ^ 3 / (d : ℚ) ^ 6 + (k : ℚ) ↔ _
  rw [div_add' _ _ _ h, div_left_inj' h]
  norm_cast

theorem OMA.solution : type_of% @OMA.S_mo_116135.main := by
  intro k H mods x y
  simp only [search, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
    Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image, mem_squareRoots,
    Prod.mk.injEq, max_le_iff]
  constructor
  · rintro ⟨d, ⟨hd0, hdH⟩, a, ⟨⟨i, hi, hi'⟩, hc, _⟩, b, hb, rfl, rfl⟩
    have hd := Nat.pos_of_ne_zero hd0
    refine ⟨(clearDenominators a b k d hd).mpr hb, ?_⟩
    -- 互素性保证 a/d² 已经约分，因此枚举区间正好给出高度界。
    let q := Rat.mk' a (d ^ 2) (by positivity) (hc.pow_right 2)
    have hq : (a : ℚ) / (d : ℚ) ^ 2 = q := by
      rw [← Nat.cast_pow]
      exact q.num_div_den
    rw [hq]
    change a.natAbs ≤ H ∧ d ^ 2 ≤ H
    exact ⟨by omega, Nat.le_sqrt'.mp hdH⟩
  · rintro ⟨heq, ha, hdH⟩
    -- 整数平移不改变既约分母。由 den(y)² = den(x)³ 提取同一个 d。
    have hden := congrArg Rat.den heq
    rw [Rat.add_intCast_den, Rat.den_pow, Rat.den_pow] at hden
    obtain ⟨d, hy, hx⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
      (by decide : Nat.Coprime 2 3) hden
    have hd : 0 < d := by
      by_contra! h
      exact x.den_ne_zero (by simp [hx, Nat.eq_zero_of_le_zero h])
    have hcop := x.reduced
    rw [hx, Nat.coprime_pow_right_iff (by decide : 0 < 2)] at hcop
    have hX := x.num_div_den
    have hY := y.num_div_den
    rw [hx, Nat.cast_pow] at hX
    rw [hy, Nat.cast_pow] at hY
    have hb := (clearDenominators x.num y.num k d hd).mp (by rwa [hX, hY])
    refine ⟨d, ⟨hd.ne', Nat.le_sqrt'.mpr (hx ▸ hdH)⟩, x.num,
      ⟨⟨(x.num + H).toNat, by omega, by omega⟩, hcop, ?_⟩, y.num, hb, hX, hY⟩
    intro m _
    refine ⟨(y.num : ZMod (m : ℕ)), Finset.mem_univ _, ?_⟩
    have hmod := congrArg (fun z : ℤ => (z : ZMod (m : ℕ))) hb
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hmod
