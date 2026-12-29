import OMAStatements.S_generalized_monodromy_conjecture_ideals

open OMA.S_generalized_monodromy_conjecture_ideals Polynomial

-- 若每一项的阶都严格大于 k，则有限和的阶也严格大于 k。
private lemma sum_order_gt {α : Type} (T : Finset α) (f : α → ℂ → ℂ) (s : ℂ)
    (k : WithTop ℤ) (hk : k < 0) (hm : ∀ a, MeromorphicAt (f a) s)
    (h : ∀ a ∈ T, k < meromorphicOrderAt (f a) s) :
    k < meromorphicOrderAt (∑ a ∈ T, f a) s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact hk.trans_le (show AnalyticAt ℂ (0 : ℂ → ℂ) s from
      analyticAt_const).meromorphicOrderAt_nonneg
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    apply lt_of_lt_of_le _ (meromorphicOrderAt_add (hm a)
      (MeromorphicAt.sum (s := T) (G := f) (fun i _ => hm i)))
    exact lt_min (h a (Finset.mem_insert_self a T))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

-- 在候选极点处，线性分母恰有一重零点。
private lemma inv_order (m n : ℕ) (hn : 0 < n) (s : ℂ) :
    meromorphicOrderAt (fun t : ℂ => (m : ℂ) + (n : ℂ) * t)⁻¹ s =
      (↑(-(if s = -(m : ℂ) / n then (1 : ℤ) else 0)) : WithTop ℤ) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : s = -(m : ℂ) / n ↔ (m : ℂ) + (n : ℂ) * s = 0 := by
    rw [eq_div_iff hn', mul_comm s, add_comm, eq_neg_iff_add_eq_zero]
  rw [meromorphicOrderAt_inv]
  by_cases hs : s = -(m : ℂ) / n
  · have hlin : (fun t : ℂ => (m : ℂ) + (n : ℂ) * t) =
        (fun _ : ℂ => (n : ℂ)) * (· - s) := by
      funext t
      simp only [Pi.mul_apply]
      linear_combination he.mp hs
    rw [if_pos hs, hlin, meromorphicOrderAt_mul_of_ne_zero analyticAt_const hn',
      meromorphicOrderAt_id_sub_const]
    simp
  · have ha : AnalyticAt ℂ (fun t : ℂ => (m : ℂ) + (n : ℂ) * t) s := by fun_prop
    rw [if_neg hs, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (mt he.mpr hs)]
    simp

private lemma pole_stratum {r : ℕ} (N ν : Fin r → ℕ) (χ : Finset (Fin r) → ℤ)
    (hN : ∀ j, 0 < N j) (s : ℂ) (hp : meromorphicOrderAt (topologicalZeta N ν χ) s < 0) :
    ∃ (J : Finset (Fin r)) (i : Fin r), χ J ≠ 0 ∧ i ∈ J ∧
      s = -(ν i : ℂ) / (N i : ℂ) ∧
      (↑(-((J.filter fun j => s = -(ν j : ℂ) / (N j : ℂ)).card : ℤ)) : WithTop ℤ) ≤
        meromorphicOrderAt (topologicalZeta N ν χ) s := by
  let g := fun j : Fin r => (fun t : ℂ => (ν j : ℂ) + (N j : ℂ) * t)⁻¹
  let f := fun J : Finset (Fin r) => (fun _ : ℂ => (χ J : ℂ)) * ∏ j ∈ J, g j
  have hg (j) : MeromorphicAt (g j) s := by
    apply MeromorphicAt.inv
    exact (show AnalyticAt ℂ (fun t : ℂ => (ν j : ℂ) + (N j : ℂ) * t) s by
      fun_prop).meromorphicAt
  have hf (J) : MeromorphicAt (f J) s :=
    (MeromorphicAt.const _ s).mul (MeromorphicAt.prod fun j _ => hg j)
  obtain ⟨J, hJ⟩ : ∃ J, meromorphicOrderAt (f J) s ≤
      meromorphicOrderAt (topologicalZeta N ν χ) s := by
    by_contra! h
    exact (lt_irrefl _) (sum_order_gt Finset.univ f s _ hp hf fun a _ => h a)
  have hc : χ J ≠ 0 := by
    intro hz
    have hzero : f J = 0 := by
      funext t
      simp [f, hz]
    rw [hzero] at hJ
    exact (not_lt_of_ge (show AnalyticAt ℂ (0 : ℂ → ℂ) s from
      analyticAt_const).meromorphicOrderAt_nonneg) (hJ.trans_lt hp)
  have hc' : (χ J : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have horder : meromorphicOrderAt (f J) s =
      (↑(-((J.filter fun j => s = -(ν j : ℂ) / (N j : ℂ)).card : ℤ)) : WithTop ℤ) := by
    unfold f
    rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hc',
      meromorphicOrderAt_prod (f := g) (fun j _ => hg j),
      Finset.natCast_card_filter, ← Finset.sum_neg_distrib, WithTop.coe_sum]
    exact Finset.sum_congr rfl fun j _ => inv_order (ν j) (N j) (hN j) s
  rw [horder] at hJ
  have hn : (J.filter fun j => s = -(ν j : ℂ) / (N j : ℂ)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero,
      neg_zero, WithTop.coe_zero] at hJ
    exact hp.not_ge hJ
  obtain ⟨i, hi⟩ := hn
  exact ⟨J, i, hc, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, hJ⟩

-- 复指数给出精确的整除判据。特征零保证 X^m - 1 的根均为单根。
private lemma single_multiplicity (u d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (s : ℂ) (hs : s = -(u : ℂ) / d) :
    rootMultiplicity (Complex.exp (2 * Real.pi * Complex.I * s)) (X ^ m - 1 : ℂ[X]) =
      if d ∣ u * m then 1 else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I * s)
  have hroot : IsRoot (X ^ m - 1 : ℂ[X]) z ↔ d ∣ u * m := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    unfold z
    rw [← Complex.exp_nat_mul, hs]
    have he : (m : ℂ) * (2 * Real.pi * Complex.I * (-(u : ℂ) / d)) =
        -(2 * Real.pi * Complex.I * (↑(u * m) : ℂ) / d) := by
      push_cast
      ring
    rw [he, Complex.exp_neg, inv_eq_one, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hd.ne']
  have hsep : (X ^ m - 1 : ℂ[X]).Separable := by
    simpa only [map_one] using
      separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
  have hn : (X ^ m - 1 : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero hm 1
  by_cases h : d ∣ u * m
  · rw [if_pos h]
    exact le_antisymm (rootMultiplicity_le_one_of_separable hsep z)
      ((rootMultiplicity_pos hn).mpr (hroot.mpr h))
  · rw [if_neg h]
    exact rootMultiplicity_eq_zero (mt hroot.mp h)

private lemma product_ne {r : ℕ} {N : Fin r → ℕ} (hN : ∀ j, 0 < N j) (a : Fin r → ℕ) :
    factorProduct N a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_pow_sub_C_ne_zero (hN j) 1)

private lemma product_multiplicity {r : ℕ} {N : Fin r → ℕ} (hN : ∀ j, 0 < N j)
    (a : Fin r → ℕ) (u d : ℕ) (hd : 0 < d) (s : ℂ) (hs : s = -(u : ℂ) / d) :
    (rootMultiplicity (Complex.exp (2 * Real.pi * Complex.I * s)) (factorProduct N a) : ℤ) =
      ∑ j, if d ∣ u * N j then (a j : ℤ) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I * s)
  have hne := product_ne hN a
  unfold factorProduct at hne ⊢
  rw [← count_roots, roots_prod _ _ hne, Multiset.count_bind]
  change (↑(∑ j, Multiset.count z (((X ^ N j - 1 : ℂ[X]) ^ a j).roots)) : ℤ) = _
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [roots_pow, Multiset.count_nsmul, count_roots]
  unfold z
  rw [single_multiplicity u d (N j) hd (hN j) s hs]
  split <;> simp

theorem OMA.solution : type_of% @OMA.S_generalized_monodromy_conjecture_ideals.main := by
  intro r N ν χ hN s hp
  obtain ⟨J, i, hc, hi, hs, ho⟩ := pole_stratum N ν χ hN s hp
  refine ⟨J, i, hc, hi, hs, ho, ?_⟩
  intro b p q A B h z c
  have hA : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hB : B.charpoly ≠ 0 := B.charpoly_monic.ne_zero
  have he := congrArg (fun P : ℂ[X] => (rootMultiplicity z P : ℤ)) h
  dsimp only [z] at he
  rw [rootMultiplicity_mul (mul_ne_zero hA (product_ne hN _)),
      rootMultiplicity_mul (mul_ne_zero hB (product_ne hN _)),
      Nat.cast_add, Nat.cast_add,
      product_multiplicity hN _ (ν i) (N i) (hN i) s hs,
      product_multiplicity hN _ (ν i) (N i) (hN i) s hs] at he
  have hd : (rootMultiplicity z A.charpoly : ℤ) - (rootMultiplicity z B.charpoly : ℤ) = c := by
    calc
      _ = (∑ j, if N i ∣ ν i * N j then ((b j).toNat : ℤ) else 0) -
          (∑ j, if N i ∣ ν i * N j then ((-b j).toNat : ℤ) else 0) := by
            unfold z
            omega
      _ = c := by
        unfold c
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split <;> omega
  refine ⟨hd, ?_, ?_⟩
  · intro hpos
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← rootMultiplicity_pos hA]
    omega
  · intro hneg
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← rootMultiplicity_pos hB]
    omega
