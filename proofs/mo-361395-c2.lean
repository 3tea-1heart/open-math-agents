import OMAStatements.S_mo_361395_c2

namespace OMA.P_mo_361395_c2

open OMA.S_mo_361395_c2

/-- Symmetric chains of the box, encoded by the map `K` that sends a vector to the bottom element
of its chain. -/
lemma chains (d : ℕ) : ∀ k : ℕ, ∃ K : (Fin k → ℕ) → (Fin k → ℕ),
    (∀ x, (∀ i, x i ≤ d) → ∑ i, K x i ≤ ∑ i, x i ∧ ∑ i, x i + ∑ i, K x i ≤ k * d) ∧
    (∀ x y, (∀ i, x i ≤ d) → (∀ i, y i ≤ d) → K x = K y → x ≤ y ∨ y ≤ x) ∧
    (∀ x, (∀ i, x i ≤ d) → ∀ r, ∑ i, K x i ≤ r → r + ∑ i, K x i ≤ k * d →
      ∃ y, (∀ i, y i ≤ d) ∧ K y = K x ∧ ∑ i, y i = r) := by
  intro k
  induction k with
  | zero =>
    refine ⟨id, ?_, ?_, ?_⟩
    · intro x _; simp
    · intro x y _ _ _; left; intro i; exact i.elim0
    · intro x hx r _ h2
      refine ⟨x, hx, rfl, ?_⟩
      simp at h2 ⊢
      omega
  | succ k ih =>
    obtain ⟨K, h1, h2, h3⟩ := ih
    have key : ∀ x y : Fin k → ℕ, (∀ i, x i ≤ d) → (∀ i, y i ≤ d) → K x = K y →
        ∑ i, x i ≤ ∑ i, y i → x ≤ y := by
      intro x y hx hy hK hs
      rcases h2 x y hx hy hK with h | h
      · exact h
      · have e : ∑ i, y i = ∑ i, x i := le_antisymm (Finset.sum_le_sum fun i _ => h i) hs
        have := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).1 e
        intro i
        exact (this i (Finset.mem_univ i)).ge
    refine ⟨fun x => Fin.cons (min (x 0) (k * d - ∑ i, K (Fin.tail x) i - ∑ i, Fin.tail x i))
      (K (Fin.tail x)), ?_, ?_, ?_⟩
    · intro x hx
      have ht : ∀ i, Fin.tail x i ≤ d := fun i => hx _
      have := h1 _ ht
      have h0 := hx 0
      have e : ∑ i, x i = x 0 + ∑ i, Fin.tail x i := Fin.sum_univ_succ x
      rw [Fin.sum_cons, e, Nat.succ_mul]
      omega
    · intro x y hx hy hK
      have hx' : ∀ i, Fin.tail x i ≤ d := fun i => hx _
      have hy' : ∀ i, Fin.tail y i ≤ d := fun i => hy _
      obtain ⟨hm, ht⟩ := Fin.cons_inj.1 hK
      have a1 := h1 _ hx'
      have a2 := h1 _ hy'
      have lift : ∀ u v : Fin (k + 1) → ℕ, u 0 ≤ v 0 → Fin.tail u ≤ Fin.tail v → u ≤ v := by
        intro u v h0 h i
        refine Fin.cases h0 (fun j => h j) i
      rw [ht] at hm a1
      rcases le_total (∑ i, Fin.tail x i) (∑ i, Fin.tail y i) with hs | hs
      · have hle := key _ _ hx' hy' ht hs
        rcases le_or_gt (x 0) (y 0) with h0 | h0
        · exact Or.inl (lift _ _ h0 hle)
        · right
          exact lift _ _ h0.le (key _ _ hy' hx' ht.symm (by omega))
      · have hle := key _ _ hy' hx' ht.symm hs
        rcases le_or_gt (y 0) (x 0) with h0 | h0
        · exact Or.inr (lift _ _ h0 hle)
        · left
          exact lift _ _ h0.le (key _ _ hx' hy' ht (by omega))
    · intro x hx r
      have hx' : ∀ i, Fin.tail x i ≤ d := fun i => hx _
      have a1 := h1 _ hx'
      have h0 := hx 0
      simp only [Fin.sum_cons, Nat.succ_mul]
      generalize ht : min (x 0) (k * d - ∑ i, K (Fin.tail x) i - ∑ i, Fin.tail x i) = t
      intro r1 r2
      have fin : ∀ j s, j ≤ d → ∑ i, K (Fin.tail x) i ≤ s → s + ∑ i, K (Fin.tail x) i ≤ k * d →
          min j (k * d - ∑ i, K (Fin.tail x) i - s) = t → j + s = r →
          ∃ y : Fin (k + 1) → ℕ, (∀ i, y i ≤ d) ∧
            (Fin.cons (min (y 0) (k * d - ∑ i, K (Fin.tail y) i - ∑ i, Fin.tail y i))
              (K (Fin.tail y)) : Fin (k + 1) → ℕ) = Fin.cons t (K (Fin.tail x)) ∧
            ∑ i, y i = r := by
        intro j s hj b1 b2 b3 b4
        obtain ⟨y, hy, hyK, hys⟩ := h3 _ hx' s b1 b2
        refine ⟨Fin.cons j y, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hj (fun l => ?_) i
          simpa using hy l
        · simp only [Fin.cons_zero, Fin.tail_cons, hyK, hys, b3]
        · rw [Fin.sum_cons, hys, b4]
      by_cases hr : r + ∑ i, K (Fin.tail x) i ≤ k * d
      · exact fin t (r - t) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact fin (r + ∑ i, K (Fin.tail x) i + t - k * d) (k * d - ∑ i, K (Fin.tail x) i - t)
          (by omega) (by omega) (by omega) (by omega) (by omega)

lemma box_finite (k d : ℕ) : {x : Fin k → ℕ | ∀ i, x i ≤ d}.Finite := by
  have : {x : Fin k → ℕ | ∀ i, x i ≤ d} = Set.Iic (fun _ => d) := by
    ext x; simp [Pi.le_def]
  rw [this]
  exact Set.finite_Iic _

lemma upper (k d : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (c : ℕ) : count a d c ≤ mid k d := by
  obtain ⟨K, h1, h2, h3⟩ := chains d k
  have ex : ∀ x : Fin k → ℕ, ∃ y : Fin k → ℕ, (∀ i, x i ≤ d) →
      (∀ i, y i ≤ d) ∧ K y = K x ∧ ∑ i, y i = k * d / 2 := by
    intro x
    by_cases hx : ∀ i, x i ≤ d
    · have := h1 x hx
      obtain ⟨y, hy⟩ := h3 x hx (k * d / 2) (by omega) (by omega)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose f hf using ex
  have anti : ∀ x y : Fin k → ℕ, x ≤ y → ∑ i, a i * x i = ∑ i, a i * y i → x = y := by
    intro x y hxy e
    have := (Finset.sum_eq_sum_iff_of_le (fun i _ => Nat.mul_le_mul_left (a i) (hxy i))).1 e
    funext i
    exact Nat.eq_of_mul_eq_mul_left (ha i) (this i (Finset.mem_univ i))
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((box_finite k d).subset fun x hx => hx.1)
  · intro x hx
    exact ⟨(hf x hx.1).1, (hf x hx.1).2.2⟩
  · intro x hx y hy hxy
    have e : K x = K y := by rw [← (hf x hx.1).2.1, ← (hf y hy.1).2.1, hxy]
    rcases h2 x y hx.1 hy.1 e with h | h
    · exact anti x y h (hx.2.trans hy.2.symm)
    · exact (anti y x h (hy.2.trans hx.2.symm)).symm

lemma sum_lt (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (x : Fin k → ℕ) (hx : ∀ i, x i ≤ d) :
    ∑ i, 2 ^ i.val * x i < d * 2 ^ k := by
  have h1 : ∑ i : Fin k, 2 ^ i.val * x i ≤ ∑ i : Fin k, 2 ^ i.val * d :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hx i)
  have h2 : ∑ i : Fin k, 2 ^ i.val * d = (∑ i ∈ Finset.range k, 2 ^ i) * d := by
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) k]
  have h3 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := Nat.mul_lt_mul_of_pos_right (h3 k) hd
  rw [mul_comm d]
  omega

lemma average (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (C : ℝ)
    (h : ∀ c : ℕ, (count (fun i : Fin k => d * 2 ^ (i.val + 1)) d c : ℝ) ≤ C * 2 ^ k) :
    ((d : ℝ) + 1) ^ k ≤ d * 2 ^ k * (C * 2 ^ k) := by
  classical
  let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  have hB : ∀ x, x ∈ B ↔ ∀ i, x i ≤ d := by
    intro x
    simp only [B, Fintype.mem_piFinset, Finset.mem_range]
    exact forall_congr' fun i => by omega
  have hc : B.card = (d + 1) ^ k := by simp [B]
  have hf := Finset.card_eq_sum_card_fiberwise (s := B) (t := Finset.range (d * 2 ^ k))
    (f := fun x => ∑ i, 2 ^ i.val * x i)
    (fun x hx => by
      simpa using sum_lt d hd k x ((hB x).1 hx))
  have hle : ∀ s ∈ Finset.range (d * 2 ^ k),
      ((B.filter fun x => ∑ i, 2 ^ i.val * x i = s).card : ℝ) ≤ C * 2 ^ k := by
    intro s _
    refine le_trans (le_of_eq ?_) (h (2 * d * s))
    rw [← Set.ncard_coe_finset, count]
    congr 2
    ext x
    have e : ∑ i : Fin k, (d * 2 ^ (i.val + 1)) * x i = 2 * d * ∑ i : Fin k, 2 ^ i.val * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hB, e]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.eq_of_mul_eq_mul_left (by omega) h2⟩
  have h5 : ((d : ℝ) + 1) ^ k = (B.card : ℝ) := by rw [hc]; push_cast; rfl
  rw [h5, hf]
  push_cast
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  simp

lemma lower (d : ℕ) (hd : 4 ≤ d) (C : ℝ) : ∃ k c : ℕ,
    C * 2 ^ k < (count (fun i : Fin k => d * 2 ^ (i.val + 1)) d c : ℝ) := by
  by_contra H
  push Not at H
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have key : ∀ k : ℕ, (((d : ℝ) + 1) / 4) ^ k ≤ d * C := by
    intro k
    have h := average d (by omega) k C (H k)
    rw [div_pow, div_le_iff₀ (by positivity)]
    have e : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [e]
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d * C)
    (by rw [lt_div_iff₀ (by norm_num)]; linarith : (1 : ℝ) < ((d : ℝ) + 1) / 4)
  exact absurd (key n) (not_le.2 hn)

end OMA.P_mo_361395_c2

theorem OMA.solution : type_of% @OMA.S_mo_361395_c2.main := by
  refine ⟨OMA.P_mo_361395_c2.upper, ?_, OMA.P_mo_361395_c2.lower⟩
  intro k d hd
  refine ⟨fun _ => 1, fun i => ⟨le_rfl, Nat.succ_le_of_lt (by positivity)⟩, k * d / 2, ?_⟩
  simp [OMA.S_mo_361395_c2.count, OMA.S_mo_361395_c2.mid]
