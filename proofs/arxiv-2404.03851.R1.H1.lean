-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2404_03851_R1

section

open OMA.S_arxiv_2404_03851 PowerSeries Finset

theorem OMA.solution : OMA.R_arxiv_2404_03851_R1.H1 := by
  intro n k d _ hd hk
  refine Eq.trans (Nat.cast_eq_zero.2 (Nat.card_eq_zero.2 (.inl ⟨fun ⟨f, hf, h⟩ => ?_⟩))) ?_
  · suffices ∀ c i, (f c i).val = 0 by simp [this] at hf; omega
    intro c i
    have := c.isLt
    obtain ⟨r, hr⟩ : ∃ r, r = 2 * c.val + (i.val + 1) % 2 := ⟨_, rfl⟩
    have key := h (fun s => ((i.val + 1 + (s.val - r) + (r - s.val) : ℕ) : ℤ))
      (fun s => by omega) (fun s t _ => (abs_eq zero_le_one).2 (by omega))
    simp [hk] at key
    have := key ⟨r, by omega⟩
    simp [entry, show r / 2 = c.val by omega] at this
    split_ifs at this <;> omega
  simp only [productSide, height, hk, ite_self, sum_const_zero, mul_zero, zero_add]
  generalize hm : 2 * n + 1 = m
  let g : Fin n → Fin n → ℚ⟦X⟧ := fun a b => theta d
    (if a = b then n - a.val else if a < b then b.val - a.val else n - a.val + (n - b.val)) m
  have hC : (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·),
      theta d (n - i.val - (n - j.val)) m * theta d (n - i.val + (n - j.val)) m) =
      ∏ i, ∏ j ∈ {i}ᶜ, g i j := by
    rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag]
    refine prod_congr rfl fun i _ => prod_congr (filter_lt_eq_Ioi ..) fun j hj => ?_
    rw [mem_Ioi] at hj
    simp only [g, if_neg hj.ne, if_neg hj.ne', if_pos hj, if_neg hj.not_gt]
    congr 2 <;> omega
  let e : Fin n × Fin n → Fin n × Fin n := fun p =>
    (⟨if p.1 ≤ p.2 then n - 1 - p.1.val else if n ≤ p.1.val + p.2.val then n - 1 - p.2.val
        else p.2.val, by split_ifs <;> omega⟩,
      ⟨if p.1 = p.2 then n - 1 - p.1.val else if p.1 < p.2 then p.2.val - p.1.val - 1
        else if n ≤ p.1.val + p.2.val then 2 * n - 1 - p.1.val - p.2.val
        else p.1.val + p.2.val, by split_ifs <;> omega⟩)
  have he : e.Injective := fun p q h => by
    simp only [e, Prod.ext_iff, Fin.ext_iff, Fin.le_def, Fin.lt_def] at h ⊢
    split_ifs at h <;> omega
  have hpT : pochhammer d m m * ∏ r : Fin n, theta d (r.val + 1) m =
      ∏ a ∈ range m, pochhammer d (a + 1) m := by
    rw [congrArg range (show m = n + n + 1 by omega), prod_range_succ, prod_range_add,
      show n + n + 1 = m by omega, mul_comm,
      ← prod_range_reflect (fun x => pochhammer d (n + x + 1) m), ← prod_mul_distrib,
      Fin.prod_univ_eq_prod_range (fun r => theta d (r + 1) m)]
    congr 1
    refine prod_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [theta, show n + (n - 1 - r) + 1 = m - (r + 1) by omega]
  have hb : ∀ N, ∏ j ∈ range N, ∏ a ∈ range m, (1 - (X : ℚ⟦X⟧) ^ (m * j + a + 1)) =
      ∏ t ∈ range (m * N), (1 - X ^ (t + 1)) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [prod_range_succ, ih, mul_add_one, prod_range_add]
  have hall : ∏ a ∈ range m, pochhammer d (a + 1) m =
      ∏ t ∈ range (m * (d + 1)), (1 - (X : ℚ⟦X⟧) ^ (t + 1)) := by
    rw [← hb, prod_comm]
    exact prod_congr rfl fun a _ => prod_congr rfl fun j _ => by ring_nf
  rw [mul_assoc, hC, ← prod_mul_distrib, prod_congr rfl fun i _ =>
      show theta d (n - i.val) m * ∏ j ∈ {i}ᶜ, g i j = ∏ j, g i j by
        rw [Fintype.prod_eq_mul_prod_compl i]; simp [g],
    ← Fintype.prod_prod_type', Fintype.prod_bijective e (Finite.injective_iff_bijective.1 he) _
      (fun q => theta d (q.2.val + 1) m) ?_, Fintype.prod_prod_type]
  simp only [Fin.prod_const]
  rw [← mul_pow, mul_right_comm, hpT, hall, ← prod_range_mul_prod_Ico _
      (Nat.le_mul_of_pos_left (d + 1) (by omega : 0 < m)),
    show ∏ j ∈ range (d + 1), (1 - (X : ℚ⟦X⟧) ^ (j + 1)) = pochhammer d 1 1 by
      simp [pochhammer, add_comm],
    mul_right_comm, mul_invOfUnit _ 1 (by simp [pochhammer]), one_mul, ← Fin.prod_const,
    prod_sigma', ← one_mul (∏ _ ∈ _, _), coeff_mul_prod_one_sub_of_lt_order, coeff_one,
    if_neg (by omega)]
  · intro x hx
    rw [mem_sigma, mem_Ico] at hx
    rw [order_X_pow, Nat.cast_lt]
    omega
  intro p
  simp only [g, e, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first
    | (congr 1; omega)
    | (rw [theta, theta, mul_comm]; congr 2 <;> omega)

end
