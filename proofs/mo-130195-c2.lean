import OMAStatements.S_mo_130195_c2

namespace OMA.P_mo_130195_c2
open OMA.S_mo_130195_c2 Finset

def a (k N : ℕ) : ℕ := ∏ i ∈ range k, (N + i).factorial

lemma a_pos (k N : ℕ) : 0 < a k N := Finset.prod_pos fun _ _ => Nat.factorial_pos _

lemma barnesG_pos (n : ℕ) : 0 < barnesG n := Finset.prod_pos fun _ _ => Nat.factorial_pos _

lemma barnesG_ratio (k N : ℕ) : barnesG (k + N + 1) = barnesG (N + 1) * a k N := by
  simp only [barnesG, a, Nat.add_sub_cancel]
  rw [Nat.add_comm k N, Finset.prod_range_add]

lemma a_two (k N : ℕ) :
    a (k + 2) N = (∏ i ∈ range k, (N + 2 + i).factorial) * (N + 1).factorial * N.factorial := by
  unfold a
  rw [Finset.prod_range_succ', Finset.prod_range_succ']
  simp only [Nat.add_zero, Nat.zero_add]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1; omega

lemma a_step (k N : ℕ) : (N + 1) * (N + 2) * a (k + 2) N ≤ a (k + 2) (N + 1) := by
  rw [a_two, a_two]
  have h1 : (∏ i ∈ range k, (N + 2 + i).factorial) ≤ ∏ i ∈ range k, (N + 1 + 2 + i).factorial :=
    Finset.prod_le_prod' fun i _ => Nat.factorial_le (by omega)
  calc (N + 1) * (N + 2) * ((∏ i ∈ range k, (N + 2 + i).factorial) * (N + 1).factorial * N.factorial)
      = (∏ i ∈ range k, (N + 2 + i).factorial) * (N + 1 + 1).factorial * (N + 1).factorial := by
        rw [Nat.factorial_succ (N + 1), Nat.factorial_succ N]; ring
    _ ≤ _ := by gcongr

/-- An alternating sum of a nonnegative decreasing sequence lies between 0 and its first term. -/
lemma alt (M : ℕ) : ∀ t : ℕ → ℚ, Antitone t → (∀ m, 0 ≤ t m) →
    0 ≤ ∑ m ∈ range M, (-1 : ℚ) ^ m * t m ∧ ∑ m ∈ range M, (-1 : ℚ) ^ m * t m ≤ t 0 := by
  induction M with
  | zero => intro t _ h; simpa using h 0
  | succ M ih =>
    intro t ht h
    have := ih (fun m => t (m + 1)) (fun i j hij => ht (by omega)) (fun m => h _)
    have h01 : t (0 + 1) ≤ t 0 := ht (by omega)
    have e : ∑ m ∈ range (M + 1), (-1 : ℚ) ^ m * t m
        = t 0 - ∑ m ∈ range M, (-1 : ℚ) ^ m * t (m + 1) := by
      rw [Finset.sum_range_succ', sub_eq_neg_add, ← Finset.sum_neg_distrib]
      simp [pow_succ]
    rw [e]
    constructor <;> linarith [this.1, this.2]

lemma alt_lower (M : ℕ) (t : ℕ → ℚ) (ht : Antitone t) (h : ∀ m, 0 ≤ t m) :
    t 0 - t 1 ≤ ∑ m ∈ range (M + 1), (-1 : ℚ) ^ m * t m := by
  have := (alt M (fun m => t (m + 1)) (fun i j hij => ht (by omega)) (fun m => h _)).2
  have e : ∑ m ∈ range (M + 1), (-1 : ℚ) ^ m * t m
      = t 0 - ∑ m ∈ range M, (-1 : ℚ) ^ m * t (m + 1) := by
    rw [Finset.sum_range_succ', sub_eq_neg_add, ← Finset.sum_neg_distrib]
    simp [pow_succ]
  rw [e]
  simp only [Nat.zero_add] at this
  linarith

lemma term_step (k K n m : ℕ) (hn : K ≤ n) (hm : m < K) :
    (n - m + 1) * (K.choose (m + 1) * a (k + 2) (n - (m + 1))) ≤ K.choose m * a (k + 2) (n - m) := by
  obtain ⟨N, hN⟩ : ∃ N, n - m = N + 1 := ⟨n - m - 1, by omega⟩
  have hN' : n - (m + 1) = N := by omega
  rw [hN, hN']
  have h1 := Nat.choose_succ_right_eq K m
  have h2 : K.choose (m + 1) ≤ K.choose m * (N + 1) := by
    calc K.choose (m + 1) ≤ K.choose (m + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = K.choose m * (K - m) := h1
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc (N + 1 + 1) * (K.choose (m + 1) * a (k + 2) N)
      ≤ (N + 1 + 1) * (K.choose m * (N + 1) * a (k + 2) N) := by gcongr
    _ = K.choose m * ((N + 1) * (N + 2) * a (k + 2) N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (a_step k N)

lemma term_antitone (k K n : ℕ) (hn : K ≤ n) :
    Antitone fun m => ((K.choose m * a (k + 2) (n - m) : ℕ) : ℚ) := by
  refine antitone_nat_of_succ_le fun m => ?_
  norm_cast
  rcases lt_or_ge m K with hm | hm
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans (term_step k K n m hn hm)
  · rw [Nat.choose_eq_zero_of_lt (by omega : K < m + 1)]; simp

lemma a_big (k n : ℕ) (hn : (k + 2) ^ 2 - 1 ≤ n) :
    (n + 1) * (barnesG (k + 2 + 1) * ((k + 2) ^ 2).factorial) < a (k + 2) n := by
  have h3 : 3 ≤ n := by
    have : 2 ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hG : barnesG (k + 2 + 1) = ∏ i ∈ range k, (2 + i).factorial := by
    have := a_two k 0
    simp only [Nat.zero_add, Nat.factorial, Nat.mul_one] at this
    rw [← this]
    simp [barnesG, a]
  have h1 : (∏ i ∈ range k, (2 + i).factorial) ≤ ∏ i ∈ range k, (n + 2 + i).factorial :=
    Finset.prod_le_prod' fun i _ => Nat.factorial_le (by omega)
  have h2 : ((k + 2) ^ 2).factorial ≤ (n + 1).factorial := Nat.factorial_le (by omega)
  have h4 : n + 1 < n.factorial := by
    clear hn h1 h2
    induction n, h3 using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [Nat.factorial_succ]; nlinarith
  have hp : 0 < ∏ i ∈ range k, (n + 2 + i).factorial :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  rw [a_two, hG]
  calc (n + 1) * ((∏ i ∈ range k, (2 + i).factorial) * ((k + 2) ^ 2).factorial)
      ≤ (n + 1) * ((∏ i ∈ range k, (n + 2 + i).factorial) * (n + 1).factorial) := by gcongr
    _ < n.factorial * ((∏ i ∈ range k, (n + 2 + i).factorial) * (n + 1).factorial) :=
        Nat.mul_lt_mul_of_pos_right h4 (Nat.mul_pos hp (Nat.factorial_pos _))
    _ = _ := by ring

lemma lhs_eq (k n : ℕ) (hk : 1 ≤ k) (hn : k ^ 2 - 1 ≤ n) :
    lhs k n = (∑ m ∈ range (k ^ 2 - 1 + 1), (-1 : ℚ) ^ m * (((k ^ 2 - 1).choose m * a k (n - m) : ℕ) : ℚ))
      / ((barnesG (k + 1) * (k ^ 2).factorial : ℕ) : ℚ) := by
  have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  unfold lhs
  rw [Nat.sub_add_cancel h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have e : k + n - m + 1 = k + (n - m) + 1 := by omega
  rw [e, barnesG_ratio]
  have p1 : (barnesG (n - m + 1) : ℚ) ≠ 0 := by exact_mod_cast (barnesG_pos _).ne'
  have p2 : (barnesG (k + 1) : ℚ) ≠ 0 := by exact_mod_cast (barnesG_pos _).ne'
  have p3 : ((k ^ 2).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

lemma rhs_le (k n : ℕ) (hk : 1 ≤ k) : rhs k n ≤ n := by
  have : (1 : ℚ) ≤ k := by exact_mod_cast hk
  unfold rhs
  split_ifs <;> nlinarith

lemma lhs_gt (k n : ℕ) (hn : (k + 2) ^ 2 - 1 ≤ n) : (n : ℚ) < lhs (k + 2) n := by
  have hK : 0 < (k + 2) ^ 2 - 1 := by
    have : 2 ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rw [lhs_eq (k + 2) n (by omega) hn]
  have hD : 0 < barnesG (k + 2 + 1) * ((k + 2) ^ 2).factorial :=
    Nat.mul_pos (barnesG_pos _) (Nat.factorial_pos _)
  have hb := a_big k n hn
  have hs := term_step k _ n 0 hn hK
  have hl := alt_lower ((k + 2) ^ 2 - 1) _ (term_antitone k _ n hn) (fun m => Nat.cast_nonneg _)
  rw [lt_div_iff₀ (by exact_mod_cast hD)]
  refine lt_of_lt_of_le ?_ hl
  simp only [Nat.sub_zero, Nat.zero_add, Nat.choose_zero_right, Nat.one_mul] at hs ⊢
  generalize ((k + 2) ^ 2 - 1).choose 1 * a (k + 2) (n - 1) = u at hs ⊢
  generalize barnesG (k + 2 + 1) * ((k + 2) ^ 2).factorial = D at hD hb ⊢
  generalize a (k + 2) n = A at hs hb ⊢
  have hs' : ((n : ℚ) + 1) * u ≤ A := by exact_mod_cast hs
  have hb' : ((n : ℚ) + 1) * D < A := by exact_mod_cast hb
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hn1 : (0 : ℚ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have key : 0 < ((n : ℚ) + 1) * ((A : ℚ) - u - n * D) := by nlinarith
  have := (mul_pos_iff_of_pos_left (by linarith : (0 : ℚ) < (n : ℚ) + 1)).1 key
  linarith

lemma lhs_one (n : ℕ) : lhs 1 n = n.factorial := by
  rw [lhs_eq 1 n le_rfl (by simp)]
  simp [a, barnesG]

end OMA.P_mo_130195_c2

open OMA.S_mo_130195_c2 OMA.P_mo_130195_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_130195_c2.main := by
  intro k n hk hn h
  obtain rfl | hk2 := hk.eq_or_lt
  · rw [lhs_one] at h
    have h1 : (n : ℚ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    simp [rhs] at h
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have := lhs_gt j n hn
    have := rhs_le (j + 2) n hk
    linarith
