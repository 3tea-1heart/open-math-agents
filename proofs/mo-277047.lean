import OMAStatements.S_mo_277047
import Mathlib

theorem Ysum (L m c : ℕ) (hm : m ≤ L) :
    ∑ i : Fin L, (if i.val < m then c else 0) = m * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then c else 0) L, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have : (Finset.range L).filter (fun i => i < m) = Finset.range m := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem OMA.solution : type_of% @OMA.S_mo_277047.main := by
  intro p n hp m hm
  have hppos : ∀ k, 0 < p ^ k := fun k => pow_pos hp.pos k
  have hr : OMA.S_mo_277047.r p n + 1 = (OMA.S_mo_277047.vectors p n).card := by
    unfold OMA.S_mo_277047.r
    apply Finset.card_erase_add_one
    simp [OMA.S_mo_277047.vectors, OMA.S_mo_277047.wt]
  rw [hr]
  constructor
  · have hcard : (∏ i : Fin m, (n / m / p ^ (i.val + 1) + 1)) =
        (Finset.univ : Finset (∀ i : Fin m, Fin (n / m / p ^ (i.val + 1) + 1))).card := by
      simp [Fintype.card_pi]
    rw [hcard]
    apply Finset.card_le_card_of_injOn (fun b => fun j : Fin (Nat.log p n) =>
      if h : j.val < m then (⟨(b ⟨j.val, h⟩).val, by
        have : (b ⟨j.val, h⟩).val < n / m / p ^ (j.val + 1) + 1 := (b ⟨j.val, h⟩).isLt
        have := Nat.div_le_self (n / m) (p ^ (j.val + 1))
        have := Nat.div_le_self n m
        omega⟩ : Fin (n + 1)) else 0)
    · intro b _
      simp only [OMA.S_mo_277047.vectors, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, Finset.mem_filter]
      unfold OMA.S_mo_277047.wt
      calc _ ≤ ∑ i : Fin (Nat.log p n), (if i.val < m then n / m else 0) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases h : i.val < m
            · simp only [dif_pos h, if_pos h]
              exact (Nat.le_div_iff_mul_le (hppos _)).1 (Nat.lt_succ_iff.1 (b _).isLt)
            · simp [dif_neg h, if_neg h]
        _ = m * (n / m) := Ysum _ _ _ hm
        _ ≤ n := Nat.mul_div_le n m
    · intro b1 _ b2 _ h
      funext i
      have := congrFun h ⟨i.val, by omega⟩
      simp only [dif_pos i.isLt, Fin.mk.injEq] at this
      exact Fin.ext this
  · have hcard : (∏ i : Fin (Nat.log p n), (n / p ^ (i.val + 1) + 1)) =
        (Finset.univ : Finset (∀ i : Fin (Nat.log p n), Fin (n / p ^ (i.val + 1) + 1))).card := by
      simp [Fintype.card_pi]
    rw [hcard]
    have bd : ∀ a ∈ OMA.S_mo_277047.vectors p n, ∀ i, (a i).val ≤ n / p ^ (i.val + 1) := by
      intro a ha i
      simp only [OMA.S_mo_277047.vectors, Finset.mem_filter] at ha
      rw [Nat.le_div_iff_mul_le (hppos _)]
      refine le_trans ?_ ha.2
      unfold OMA.S_mo_277047.wt
      exact Finset.single_le_sum (f := fun j => (a j).val * p ^ (j.val + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply Finset.card_le_card_of_injOn (fun a => fun i =>
      (⟨min (a i).val (n / p ^ (i.val + 1)), by omega⟩ : Fin (n / p ^ (i.val + 1) + 1)))
    · intro a _; simp
    · intro a1 h1 a2 h2 h
      funext i
      have := congrFun h i
      simp only [Fin.mk.injEq] at this
      rw [min_eq_left (bd a1 h1 i), min_eq_left (bd a2 h2 i)] at this
      exact Fin.ext this
