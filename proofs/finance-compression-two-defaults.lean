import OMAStatements.S_finance_compression_two_defaults

open OMA.S_finance_compression_two_defaults

variable {n : ℕ}

private theorem outflow_sub (A B : Amounts n) (i : Fin n) :
    outflow (A - B) i = outflow A i - outflow B i := by
  simp only [outflow, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem inflow_sub (A B : Amounts n) (i : Fin n) :
    inflow (A - B) i = inflow A i - inflow B i := by
  simp only [inflow, Pi.sub_apply, Finset.sum_sub_distrib]

-- 压缩保持净负债，故未付金额的列和给出清算前后资金缺口的变化。
private theorem gap_eq (M : Market n) (R P Y : Amounts n) (i : Fin n)
    (hnet : outflow R i - inflow R i = outflow M.face i - inflow M.face i)
    (hy : R - P = Y) :
    gap M Y i = outflow R i - ((M.e i : ℝ) + inflow P i) := by
  rw [gap, ← hy, inflow_sub, ← hnet]
  ring

private theorem budget_iff (M : Market n) (R P Y : Amounts n) (i : Fin n)
    (hy : R - P = Y)
    (hg : gap M Y i = outflow R i - ((M.e i : ℝ) + inflow P i)) :
    outflow P i = (M.α i : ℝ) * M.e i + (M.β i : ℝ) * inflow P i ↔
    outflow Y i = (1 - (M.β i : ℝ)) * outflow R i +
      (M.β i : ℝ) * gap M Y i + ((M.β i : ℝ) - M.α i) * M.e i := by
  rw [hg, ← hy, outflow_sub]
  constructor <;> intro h <;> linear_combination -h

-- 从严格违约和折损因子的上界推出至少有一笔债务未能付清。
private theorem paid_lt (M : Market n) (R P : Amounts n) (i : Fin n)
    (hp : ∀ j k, 0 ≤ P j k ∧ P j k ≤ R j k)
    (hd : (M.e i : ℝ) + inflow P i < outflow R i)
    (hb : outflow P i = (M.α i : ℝ) * M.e i + (M.β i : ℝ) * inflow P i) :
    outflow P i < outflow R i := by
  have he : 0 ≤ (M.e i : ℝ) := by exact_mod_cast M.endowed i
  have ha : (M.α i : ℝ) ≤ 1 := by exact_mod_cast (M.alpha_mem i).2
  have hβ : (M.β i : ℝ) ≤ 1 := by exact_mod_cast (M.beta_mem i).2
  have hi : 0 ≤ inflow P i := Finset.sum_nonneg fun j _ => (hp j i).1
  rw [hb]
  exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left he ha)
    (mul_le_of_le_one_left hi hβ)) hd

-- 取未足额获付者中优先级最靠前的 k。其剩余债权严格为正，可以安全地做除法。
private theorem first_shortfall (r : Fin n → Fin n) (a p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ a j)
    (hs : (∑ j, p j) < ∑ j, a j)
    (ho : ∀ j k, r j < r k → p j = a j ∨ p k = 0)
    (he : ∀ j k, r j = r k → p j * a k = p k * a j) :
    ∃ (c : Fin n) (q : Set.Icc (0 : ℝ) 1),
      (∀ j, r j < c → a j - p j = 0) ∧
      (∀ j, c < r j → a j - p j = a j) ∧
      (∀ j, r j = c → a j - p j = q.val * a j) := by
  obtain ⟨t, ht, hlt⟩ := Finset.exists_lt_of_sum_lt hs
  obtain ⟨k, hk, hmin⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun j => p j < a j)) r
      ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
  have hshort := (Finset.mem_filter.mp hk).2
  have hpos : 0 < a k := lt_of_le_of_lt (hp k).1 hshort
  have hq : (a k - p k) / a k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hp k).2) hpos.le,
      (div_le_one hpos).mpr (sub_le_self _ (hp k).1)⟩
  refine ⟨r k, ⟨_, hq⟩, ?_, ?_, ?_⟩
  · intro j hj
    refine sub_eq_zero.mpr (le_antisymm (le_of_not_gt ?_) (hp j).2)
    intro h
    exact (not_le_of_gt hj) (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro j hj
    rw [(ho k j hj).resolve_left hshort.ne, sub_zero]
  · intro j hj
    change a j - p j = (a k - p k) / a k * a j
    rw [div_mul_eq_mul_div₀, eq_div_iff hpos.ne']
    linear_combination -(he j k hj)

-- 反向恢复逐对优先级和比例规则。分界组只有一名原始债权人时，
-- 同级的其他列均为零，因而无需额外的比例变量。
private theorem recover_priority (M : Market n) (R Y : Amounts n) (i c : Fin n)
    (hb : ∀ j, 0 ≤ Y i j ∧ Y i j ≤ R i j ∧ R i j ≤ M.face i j)
    (before : ∀ j, M.rank i j < c → Y i j = 0)
    (after : ∀ j, c < M.rank i j → Y i j = R i j)
    (middle : Tied M i c → ∃ q : ℝ, ∀ j, M.rank i j = c → Y i j = q * R i j) :
    (∀ j k, M.rank i j < M.rank i k → (R - Y) i j = R i j ∨ (R - Y) i k = 0) ∧
    (∀ j k, M.rank i j = M.rank i k →
      (R - Y) i j * R i k = (R - Y) i k * R i j) := by
  have vanish (j : Fin n) (hj : ¬ 0 < M.face i j) : R i j = 0 ∧ Y i j = 0 := by
    obtain ⟨hy, hyr, hr⟩ := hb j
    have hz := hr.trans (le_of_not_gt hj)
    exact ⟨le_antisymm hz (hy.trans hyr), le_antisymm (hyr.trans hz) hy⟩
  simp only [Pi.sub_apply]
  constructor
  · intro j k hjk
    by_cases hj : M.rank i j < c
    · left
      rw [before j hj, sub_zero]
    · right
      rw [after k (lt_of_le_of_lt (le_of_not_gt hj) hjk), sub_self]
  · intro j k hjk
    rcases lt_trichotomy (M.rank i j) c with hj | hj | hj
    · rw [before j hj, before k (hjk ▸ hj), sub_zero, sub_zero, mul_comm]
    · have hk : M.rank i k = c := hjk.symm.trans hj
      by_cases hne : j = k
      · subst k
        rfl
      by_cases h₁ : 0 < M.face i j
      · by_cases h₂ : 0 < M.face i k
        · obtain ⟨q, hq⟩ := middle ⟨j, k, hne, h₁, h₂, hj, hk⟩
          rw [hq j hj, hq k hk]
          ring
        · obtain ⟨hr, hy⟩ := vanish k h₂
          simp [hr, hy]
      · obtain ⟨hr, hy⟩ := vanish j h₁
        simp [hr, hy]
    · rw [after j hj, after k (hjk ▸ hj), sub_self, sub_self, zero_mul, zero_mul]

theorem OMA.solution : type_of% @OMA.S_finance_compression_two_defaults.main := by
  intro n M
  constructor
  · rintro ⟨D, hD, C, P, hc, hbal, hclear⟩
    let R := M.face - C
    change Clears M D R P at hclear
    obtain ⟨hp, hsol, hdef⟩ := hclear
    have hnet (i : Fin n) :
        outflow R i - inflow R i = outflow M.face i - inflow M.face i := by
      unfold R
      rw [outflow_sub, inflow_sub, hbal i]
      ring
    have pivots : ∀ i : D, ∃ (c : Fin n) (q : Set.Icc (0 : ℝ) 1),
        (∀ j, M.rank i.val j < c → (R - P) i.val j = 0) ∧
        (∀ j, c < M.rank i.val j → (R - P) i.val j = R i.val j) ∧
        (∀ j, M.rank i.val j = c → (R - P) i.val j = q.val * R i.val j) := by
      intro i
      obtain ⟨hd, hb, ho, he⟩ := hdef i.val i.property
      exact first_shortfall (M.rank i.val) (R i.val) (P i.val) (hp i.val)
        (paid_lt M R P i.val hp hd hb) ho he
    choose cut q hq using pivots
    refine ⟨D, hD, cut, fun i => q i.val, R, R - P, ?_, hnet, ?_, ?_, ?_⟩
    · intro i j
      exact ⟨sub_nonneg.mpr (hp i j).2, sub_le_self _ (hp i j).1,
        sub_le_self _ (hc i j).1⟩
    · intro i hi
      obtain ⟨hs, hf⟩ := hsol i hi
      refine ⟨?_, fun j => sub_eq_zero.mpr (hf j).symm⟩
      rw [gap_eq M R P (R - P) i (hnet i) rfl]
      exact sub_nonpos.mpr hs
    · intro i
      obtain ⟨hd, hb, _⟩ := hdef i.val i.property
      have hg := gap_eq M R P (R - P) i.val (hnet i.val) rfl
      refine ⟨?_, (budget_iff M R P (R - P) i.val rfl hg).mp hb, (hq i).1, (hq i).2.1⟩
      rw [hg]
      exact sub_pos.mpr hd
    · intro i
      exact (hq i.val).2.2
  · rintro ⟨D, hD, cut, rate, R, Y, hbox, hnet, hsol, hdef, htied⟩
    refine ⟨D, hD, M.face - R, R - Y, ?_, ?_, ?_⟩
    · intro i j
      obtain ⟨hy, hyr, hr⟩ := hbox i j
      exact ⟨sub_nonneg.mpr hr, sub_le_self _ (hy.trans hyr)⟩
    · intro i
      rw [outflow_sub, inflow_sub]
      linarith only [hnet i]
    · rw [sub_sub_cancel]
      have hy : R - (R - Y) = Y := sub_sub_cancel _ _
      have hg (i : Fin n) := gap_eq M R (R - Y) Y i (hnet i) hy
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        exact ⟨sub_nonneg.mpr (hbox i j).2.1, sub_le_self _ (hbox i j).1⟩
      · intro i hi
        obtain ⟨hs, hf⟩ := hsol i hi
        rw [hg i] at hs
        refine ⟨sub_nonpos.mp hs, ?_⟩
        intro j
        change R i j - Y i j = R i j
        rw [hf j, sub_zero]
      · intro i hi
        let d : D := ⟨i, hi⟩
        obtain ⟨hd, hb, hfirst, hlast⟩ := hdef d
        have hpos : 0 < gap M Y i := hd
        rw [hg i] at hpos
        refine ⟨sub_pos.mp hpos, (budget_iff M R (R - Y) Y i hy (hg i)).mpr hb, ?_⟩
        apply recover_priority M R Y i (cut d) (hbox i) hfirst hlast
        intro ht
        exact ⟨(rate ⟨d, ht⟩).val, htied ⟨d, ht⟩⟩
