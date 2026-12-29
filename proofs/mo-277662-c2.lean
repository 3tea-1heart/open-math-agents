import OMAStatements.S_mo_277662_c2

namespace OMA.P_mo_277662_c2
open OMA.S_mo_277662_c2 Filter Topology

lemma loss_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (n k : ℕ) : 0 ≤ lossProb p n k := by
  have : 0 ≤ 1 - p := by linarith
  unfold lossProb; positivity

lemma loss_zero {p : ℝ} {n k : ℕ} (h : n < k) : lossProb p n k = 0 := by
  simp [lossProb, Nat.choose_eq_zero_of_lt h]

lemma moment (p : ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), lossProb p n k * (k.choose m : ℝ) = (n.choose m : ℝ) * p ^ m := by
  rcases lt_or_ge n m with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp only [Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) h)]
    simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show m + r + 1 = m + (r + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range m), zero_add]
    · have key : ∀ j ∈ Finset.range (r + 1), lossProb p (m + r) (m + j) * ((m + j).choose m : ℝ)
          = ((m + r).choose m : ℝ) * p ^ m * (p ^ j * (1 - p) ^ (r - j) * (r.choose j : ℝ)) := by
        intro j hj
        have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have := Nat.choose_mul (n := m + r) (k := m + j) (s := m) (by omega)
        rw [show m + r - m = r by omega, show m + j - m = j by omega] at this
        have h2 : ((m + r).choose (m + j) : ℝ) * ((m + j).choose m : ℝ)
          = ((m + r).choose m : ℝ) * (r.choose j : ℝ) := by exact_mod_cast this
        unfold lossProb
        rw [show m + r - (m + j) = r - j by omega, pow_add]
        linear_combination (p ^ m * p ^ j * (1 - p) ^ (r - j)) * h2
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← add_pow]
      simp
    · intro k hk
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
      simp

lemma moment' (p : ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), lossProb p n k * ((n - k).choose m : ℝ)
      = (n.choose m : ℝ) * (1 - p) ^ m := by
  rw [← moment (1 - p) n m, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  unfold lossProb
  rw [Nat.choose_symm hk', show n - (n - k) = k by omega]
  ring

lemma loss_sum (p : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), lossProb p n k = 1 := by
  simpa using moment p n 0

lemma loss_le_one {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (n k : ℕ) : lossProb p n k ≤ 1 := by
  rcases lt_or_ge n k with h | h
  · rw [loss_zero h]; norm_num
  · rw [← loss_sum p n]
    exact Finset.single_le_sum (fun i _ => loss_nonneg h0 h1 n i) (Finset.mem_range.mpr (by omega))

/-- Newton inversion for `ln n!`. -/
lemma newton (n : ℕ) : Real.log (n.factorial : ℝ)
    = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * coeff m := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun k : ℕ => Real.log (k.factorial : ℝ)) n 0
  simp only [zero_add, smul_eq_mul, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro m _
  rw [fwdDiff_iter_eq_sum_shift, nsmul_eq_mul]
  congr 1
  unfold coeff
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- extension of the range of summation -/
lemma extend (f : ℕ → ℝ) {n N : ℕ} (h : n ≤ N) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * f m
      = ∑ m ∈ Finset.range (N + 1), (n.choose m : ℝ) * f m := by
  apply Finset.sum_subset
  · intro x; simp only [Finset.mem_range]; omega
  · intro x _ hx
    rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hx; omega)]; simp

lemma newt (f : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), lossProb p n k *
      (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * f m)
      = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (p ^ m * f m) := by
  have : ∀ k ∈ Finset.range (n + 1), lossProb p n k *
      (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * f m)
      = ∑ m ∈ Finset.range (n + 1), lossProb p n k * (k.choose m : ℝ) * f m := by
    intro k hk
    rw [extend f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_mul, moment]; ring

lemma newt' (f : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), lossProb p n k *
      (∑ m ∈ Finset.range (n - k + 1), ((n - k).choose m : ℝ) * f m)
      = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * ((1 - p) ^ m * f m) := by
  have : ∀ k ∈ Finset.range (n + 1), lossProb p n k *
      (∑ m ∈ Finset.range (n - k + 1), ((n - k).choose m : ℝ) * f m)
      = ∑ m ∈ Finset.range (n + 1), lossProb p n k * ((n - k).choose m : ℝ) * f m := by
    intro k hk
    rw [extend f (Nat.sub_le n k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_mul, moment']; ring

/-- entropy of one turn -/
noncomputable def hh (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), lossProb p n k * Real.log (lossProb p n k)

lemma log_loss {p : ℝ} (h0 : 0 < p) {n k : ℕ} (hk : k ≤ n) :
    lossProb p n k * Real.log (lossProb p n k) = lossProb p n k * Real.log (n.factorial : ℝ)
      - lossProb p n k * Real.log (k.factorial : ℝ)
      - lossProb p n k * Real.log ((n - k).factorial : ℝ)
      + lossProb p n k * k * Real.log p + lossProb p n k * ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
  by_cases hz : lossProb p n k = 0
  · simp [hz]
  · have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hq : (1 - p) ^ (n - k) ≠ 0 := by
      intro h; apply hz; unfold lossProb; rw [h, mul_zero]
    have hp : p ^ k ≠ 0 := by positivity
    have e : Real.log (lossProb p n k) = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
        - Real.log ((n - k).factorial : ℝ) + k * Real.log p
        + ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
      unfold lossProb
      rw [Real.log_mul (mul_ne_zero hc hp) hq, Real.log_mul hc hp, Real.log_pow, Real.log_pow]
      have : (n.factorial : ℝ) = (n.choose k : ℝ) * k.factorial * (n - k).factorial := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul hc (by positivity)]
      ring
    rw [e]; ring

lemma hh_eq {p : ℝ} (h0 : 0 < p) (n : ℕ) :
    hh p n = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (coeff m * (1 - p ^ m - (1 - p) ^ m))
      + n * (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  unfold hh
  rw [Finset.sum_congr rfl fun k hk => log_loss h0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [loss_sum]
  have a1 := newt coeff p n
  have a2 := newt' coeff p n
  simp only [← newton] at a1 a2
  have b1 := moment p n 1
  have b2 := moment' p n 1
  simp only [Nat.choose_one_right, pow_one] at b1 b2
  rw [a1, a2, b1, b2, newton n, one_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have : ∀ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * coeff m
      - (n.choose m : ℝ) * (p ^ m * coeff m) - (n.choose m : ℝ) * ((1 - p) ^ m * coeff m)
      = (n.choose m : ℝ) * (coeff m * (1 - p ^ m - (1 - p) ^ m)) := fun m _ => by ring
  rw [Finset.sum_congr rfl this]; ring

/-- the closed form; `x m` is `(1-p)^(m T)`, or `0` for infinite time -/
noncomputable def FF (p : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  N * (1 - x 1) * (Real.log p + (1 - p) / p * Real.log (1 - p)) +
        ∑ m ∈ Finset.Icc 2 N, (N.choose m : ℝ) * coeff m *
          ((1 - p ^ m - (1 - p) ^ m) * (1 - x m) / (1 - (1 - p) ^ m))

noncomputable def dd (p : ℝ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  coeff m * ((1 - p ^ m - (1 - p) ^ m) * (1 - x m) / (1 - (1 - p) ^ m))
    + if m = 1 then (1 - x 1) * (Real.log p + (1 - p) / p * Real.log (1 - p)) else 0

lemma FF_eq (p : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    FF p x N = ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * dd p x m := by
  have c0 : coeff 0 = 0 := by simp [coeff]
  have c1 : coeff 1 = 0 := by simp [coeff, Finset.sum_range_succ]
  unfold FF dd
  simp only [mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 N)]
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · intro y; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    · intro y hy hy'
      have : y = 0 ∨ y = 1 := by
        simp only [Finset.mem_Icc, Finset.mem_range] at hy hy'; omega
      rcases this with rfl | rfl <;> simp [c0, c1]
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    rcases N with _ | N
    · simp
    · rw [if_pos (by omega)]; simp; ring

/-- the closed form satisfies the chain rule -/
lemma FF_step {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (x y : ℕ → ℝ)
    (hxy : ∀ m, y m = (1 - p) ^ m * x m) (n : ℕ) :
    FF p y n = hh p n + ∑ k ∈ Finset.range (n + 1), lossProb p n k * FF p x (n - k) := by
  simp only [FF_eq]
  rw [newt', hh_eq h0]
  have hn : (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p))
      = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (if m = 1 then (p * Real.log p + (1 - p) * Real.log (1 - p)) else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    rcases n with _ | n
    · simp
    · rw [if_pos (by omega)]; simp
  rw [hn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have c0 : coeff 0 = 0 := by simp [coeff]
  have c1 : coeff 1 = 0 := by simp [coeff, Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dd, c0]
  · by_cases h : m = 1
    · subst h
      simp only [dd, c1, hxy, if_true, pow_one, zero_mul, zero_add]
      field_simp
      ring
    · have hq : (1 - p) ^ m < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      have hq' : 1 - (1 - p) ^ m ≠ 0 := by linarith
      simp only [dd, hxy, if_neg h, add_zero]
      field_simp
      ring

lemma sum_step {β : Type} (g : ℕ × β → ℝ) (n : ℕ) (s : ℕ → ℝ)
    (h : ∀ k, HasSum (fun y => g (k, y)) (s k)) (hz : ∀ k, n < k → ∀ y, g (k, y) = 0) :
    HasSum g (∑ k ∈ Finset.range (n + 1), s k) := by
  have : g = fun x => ∑ k ∈ Finset.range (n + 1), if x.1 = k then g x else 0 := by
    funext ⟨a, y⟩
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h'
    · rfl
    · exact hz a (by omega) y
  rw [this]
  apply hasSum_sum
  intro k _
  have hi : Function.Injective (fun y : β => (k, y)) := fun a b h => (Prod.mk.inj h).2
  rw [← hi.hasSum_iff]
  · simpa [Function.comp_def] using h k
  · rintro ⟨a, y⟩ hx
    apply if_neg
    rintro rfl
    exact hx ⟨y, rfl⟩

/-- one turn followed by the rest -/
lemma chain {α β : Type} (c : ℕ × β → α) (hc : Function.Bijective c) (p : ℝ) (n : ℕ)
    (P : α → ℝ) (Q : ℕ → β → ℝ) (hP : ∀ a y, P (c (a, y)) = lossProb p n a * Q (n - a) y)
    (M e : ℕ → ℝ) (hM : ∀ k, HasSum (Q k) (M k))
    (he : ∀ k, HasSum (fun y => Q k y * Real.log (Q k y)) (e k)) :
    HasSum P (∑ k ∈ Finset.range (n + 1), lossProb p n k * M (n - k)) ∧
    HasSum (fun y => P y * Real.log (P y))
      (∑ k ∈ Finset.range (n + 1), (lossProb p n k * Real.log (lossProb p n k) * M (n - k)
        + lossProb p n k * e (n - k))) := by
  constructor
  · rw [← (Equiv.ofBijective c hc).hasSum_iff]
    apply sum_step
    · intro k
      simpa [Function.comp_def, hP] using (hM (n - k)).mul_left (lossProb p n k)
    · intro k hk y
      simp [hP, loss_zero hk]
  · rw [← (Equiv.ofBijective c hc).hasSum_iff]
    apply sum_step
    · intro k
      have := ((hM (n - k)).mul_left (lossProb p n k * Real.log (lossProb p n k))).add
        ((he (n - k)).mul_left (lossProb p n k))
      refine this.congr_fun ?_
      intro y
      simp only [Function.comp_def, Equiv.ofBijective_apply, hP]
      by_cases h1 : lossProb p n k = 0
      · simp [h1]
      by_cases h2 : Q (n - k) y = 0
      · simp [h2]
      rw [Real.log_mul h1 h2]; ring
    · intro k hk y
      simp [hP, loss_zero hk]

/-! ### Finite time -/

lemma fin_Iio {T : ℕ} (f : Fin (T + 1) → ℕ) (t : Fin T) :
    ∑ s ∈ Finset.Iio t.succ, f s = f 0 + ∑ s ∈ Finset.Iio t, f s.succ := by
  have e1 : Finset.Iio t.succ = Finset.univ.filter (· < t.succ) := by ext; simp
  have e2 : Finset.Iio t = Finset.univ.filter (· < t) := by ext; simp
  rw [e1, e2, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp

lemma fin_cons {T : ℕ} (N : ℕ) (p : ℝ) (a : ℕ) (k : Fin T → ℕ) :
    pathProb N p (Fin.cons a k : Fin (T + 1) → ℕ) = lossProb p N a * pathProb (N - a) p k := by
  unfold pathProb
  rw [tprod_fintype, tprod_fintype, Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  unfold remaining
  rw [fin_Iio]
  simp [Nat.sub_sub]

lemma fin_cons_bij (T : ℕ) : Function.Bijective
    (fun x : ℕ × (Fin T → ℕ) => (Fin.cons x.1 x.2 : Fin (T + 1) → ℕ)) := by
  constructor
  · rintro ⟨a, k⟩ ⟨b, l⟩ h
    have := Fin.cons_inj.mp h
    exact Prod.ext this.1 this.2
  · intro k
    exact ⟨(k 0, Fin.tail k), Fin.cons_self_tail k⟩

lemma fin_main {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (T : ℕ) : ∀ N : ℕ,
    HasSum (fun k : Fin T → ℕ => pathProb N p k) 1 ∧
    HasSum (fun k : Fin T → ℕ => pathProb N p k * Real.log (pathProb N p k))
      (FF p (fun m => (1 - p) ^ (m * T)) N) := by
  induction T with
  | zero =>
    intro N
    have e : ∀ k : Fin 0 → ℕ, pathProb N p k = 1 := by
      intro k; unfold pathProb; rw [tprod_fintype]; simp
    simp only [e]
    constructor
    · simp
    · simp [FF]
  | succ T ih =>
    intro N
    have := chain _ (fin_cons_bij T) p N (fun k => pathProb N p k) (fun n k => pathProb n p k)
      (fun a k => fin_cons N p a k) (fun _ => 1) _ (fun k => (ih k).1) (fun k => (ih k).2)
    constructor
    · simpa [loss_sum] using this.1
    · rw [FF_step h0 h1 (fun m => (1 - p) ^ (m * T)) (fun m => (1 - p) ^ (m * (T + 1)))
        (fun m => by ring) N]
      simpa [Finset.sum_add_distrib, hh] using this.2

/-! ### Infinite time -/

lemma mult (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : Multipliable f := by
  refine ⟨⨅ s : Finset ℕ, ∏ i ∈ s, f i, ?_⟩
  have ha : Antitone fun s : Finset ℕ => ∏ i ∈ s, f i := by
    intro s t hst
    show ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i
    rw [← Finset.prod_sdiff hst]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => h0 i)
      (Finset.prod_le_one (fun i _ => h0 i) fun i _ => h1 i)
  have := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun i _ => h0 i⟩
  simpa [HasProd] using this

def consN (x : ℕ × (ℕ → ℕ)) : ℕ → ℕ
  | 0 => x.1
  | t + 1 => x.2 t

lemma consN_bij : Function.Bijective consN := by
  constructor
  · rintro ⟨a, k⟩ ⟨b, l⟩ h
    have e1 : a = b := congrFun h 0
    have e2 : k = l := funext fun t => congrFun h (t + 1)
    rw [e1, e2]
  · intro k
    refine ⟨(k 0, fun t => k (t + 1)), ?_⟩
    funext t; cases t <;> rfl

lemma nat_cons {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) (a : ℕ) (k : ℕ → ℕ) :
    pathProb N p (consN (a, k)) = lossProb p N a * pathProb (N - a) p k := by
  have e : ∀ t : ℕ, lossProb p (remaining N (consN (a, k)) (t + 1)) (consN (a, k) (t + 1))
      = lossProb p (remaining (N - a) k t) (k t) := by
    intro t
    have : ∑ s ∈ Finset.Iio (t + 1), consN (a, k) s = a + ∑ s ∈ Finset.Iio t, k s := by
      rw [Nat.Iio_eq_range, Finset.sum_range_succ', add_comm, Nat.Iio_eq_range]; rfl
    unfold remaining
    rw [this, Nat.sub_sub]; rfl
  unfold pathProb
  rw [tprod_eq_zero_mul']
  · simp only [e]
    rfl
  · exact mult _ (fun _ => loss_nonneg h0 h1 _ _) (fun _ => loss_le_one h0 h1 _ _)

lemma nat_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) (k : ℕ → ℕ) : 0 ≤ pathProb N p k :=
  ge_of_tendsto' (mult (fun t => lossProb p (remaining N k t) (k t))
    (fun _ => loss_nonneg h0 h1 _ _) (fun _ => loss_le_one h0 h1 _ _)).hasProd.tendsto_prod_nat
    fun _ => Finset.prod_nonneg fun _ _ => loss_nonneg h0 h1 _ _

lemma nat_le_one {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) (k : ℕ → ℕ) : pathProb N p k ≤ 1 :=
  le_of_tendsto' (mult (fun t => lossProb p (remaining N k t) (k t))
    (fun _ => loss_nonneg h0 h1 _ _) (fun _ => loss_le_one h0 h1 _ _)).hasProd.tendsto_prod_nat
    fun _ => Finset.prod_le_one (fun _ _ => loss_nonneg h0 h1 _ _) fun _ _ => loss_le_one h0 h1 _ _

lemma restr {p : ℝ} (N : ℕ) (k : ℕ → ℕ) (T : ℕ) :
    pathProb N p (fun t : Fin T => k t)
      = ∏ t ∈ Finset.range T, lossProb p (remaining N k t) (k t) := by
  unfold pathProb
  rw [tprod_fintype, Finset.prod_range]
  apply Finset.prod_congr rfl
  intro t _
  unfold remaining
  rw [← Fin.map_valEmbedding_Iio, Finset.sum_map]
  rfl

lemma restr_tendsto {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) (k : ℕ → ℕ) :
    Tendsto (fun T : ℕ => pathProb N p (fun t : Fin T => k t)) atTop (𝓝 (pathProb N p k)) := by
  simp only [restr]
  exact (mult (fun t => lossProb p (remaining N k t) (k t))
    (fun _ => loss_nonneg h0 h1 _ _) (fun _ => loss_le_one h0 h1 _ _)).hasProd.tendsto_prod_nat

lemma ev_inj (s : Finset (ℕ → ℕ)) : ∀ᶠ T : ℕ in atTop,
    Set.InjOn (fun (k : ℕ → ℕ) (t : Fin T) => k t) s := by
  have : ∀ᶠ T : ℕ in atTop, ∀ k ∈ s, ∀ l ∈ s, (∀ t : Fin T, k t = l t) → k = l := by
    rw [Filter.eventually_all_finset]
    intro k _
    rw [Filter.eventually_all_finset]
    intro l _
    by_cases h : k = l
    · exact Eventually.of_forall fun _ _ => h
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
      filter_upwards [eventually_gt_atTop t] with T hT hh
      exact absurd (hh ⟨t, hT⟩) ht
  filter_upwards [this] with T hT k hk l hl h
  exact hT k hk l hl fun t => congrFun h t

/-- Transfer of a uniform bound from finite times to infinite time. -/
lemma transfer {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hpos : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ φ x) (B : ℝ) (S : ℕ → ℝ) (hB : ∀ T, S T ≤ B)
    (hS : ∀ T : ℕ, HasSum (fun k : Fin T → ℕ => φ (pathProb N p k)) (S T)) :
    Summable (fun k : ℕ → ℕ => φ (pathProb N p k)) := by
  refine summable_of_sum_le (c := B) (fun k => hpos _ (nat_nonneg h0 h1 N k) (nat_le_one h0 h1 N k)) ?_
  intro s
  have ht : Tendsto (fun T : ℕ => ∑ k ∈ s, φ (pathProb N p (fun t : Fin T => k t))) atTop
      (𝓝 (∑ k ∈ s, φ (pathProb N p k))) :=
    tendsto_finsetSum _ fun k _ => (hφ.tendsto _).comp (restr_tendsto h0 h1 N k)
  refine le_of_tendsto ht ?_
  filter_upwards [ev_inj s] with T hT
  classical
  rw [← Finset.sum_image (f := fun k : Fin T → ℕ => φ (pathProb N p k))
    (g := fun (k : ℕ → ℕ) (t : Fin T) => k t) hT]
  refine (sum_le_hasSum _ (fun k _ => ?_) (hS T)).trans (hB T)
  have hk : ∀ t : Fin T, lossProb p (remaining N k t) (k t) ≤ 1 := fun _ => loss_le_one h0 h1 _ _
  apply hpos
  · unfold pathProb; rw [tprod_fintype]; exact Finset.prod_nonneg fun _ _ => loss_nonneg h0 h1 _ _
  · unfold pathProb; rw [tprod_fintype]
    exact Finset.prod_le_one (fun _ _ => loss_nonneg h0 h1 _ _) fun t _ => hk t

lemma FF_bound {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) :
    ∃ B, ∀ T : ℕ, -FF p (fun m => (1 - p) ^ (m * T)) N ≤ B := by
  have hx : ∀ m T : ℕ, |1 - (1 - p) ^ (m * T)| ≤ 1 := by
    intro m T
    have a : 0 ≤ (1 - p) ^ (m * T) := pow_nonneg (by linarith) _
    have b : (1 - p) ^ (m * T) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith
  refine ⟨|(N : ℝ) * (Real.log p + (1 - p) / p * Real.log (1 - p))| +
    ∑ m ∈ Finset.Icc 2 N, |(N.choose m : ℝ) * coeff m *
          ((1 - p ^ m - (1 - p) ^ m) / (1 - (1 - p) ^ m))|, fun T => ?_⟩
  refine (neg_le_abs _).trans ?_
  unfold FF
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ => ?_)))
  · rw [show (N : ℝ) * (1 - (1 - p) ^ (1 * T)) * (Real.log p + (1 - p) / p * Real.log (1 - p))
      = (1 - (1 - p) ^ (1 * T)) * (N * (Real.log p + (1 - p) / p * Real.log (1 - p))) by ring,
      abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx _ _)
  · rw [show (N.choose m : ℝ) * coeff m *
          ((1 - p ^ m - (1 - p) ^ m) * (1 - (1 - p) ^ (m * T)) / (1 - (1 - p) ^ m))
      = (1 - (1 - p) ^ (m * T)) * ((N.choose m : ℝ) * coeff m *
          ((1 - p ^ m - (1 - p) ^ m) / (1 - (1 - p) ^ m))) by ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx _ _)

lemma zero_path {p : ℝ} (k : ℕ → ℕ) (hk : k ≠ 0) : pathProb 0 p k = 0 := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hk
  have : lossProb p (remaining 0 k t) (k t) = 0 :=
    loss_zero (by simpa [remaining] using Nat.pos_of_ne_zero ht)
  exact tprod_of_exists_eq_zero ⟨t, this⟩

lemma zero_path' {p : ℝ} : pathProb 0 p (0 : ℕ → ℕ) = 1 := by
  simp [pathProb, remaining, lossProb]

lemma uniq {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (h A B : ℕ → ℝ) (hz : A 0 = B 0)
    (hA : ∀ n, A n = h n + ∑ k ∈ Finset.range (n + 1), lossProb p n k * A (n - k))
    (hB : ∀ n, B n = h n + ∑ k ∈ Finset.range (n + 1), lossProb p n k * B (n - k)) (n : ℕ) :
    A n = B n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hz
    have a := hA n
    have b := hB n
    rw [Finset.sum_range_succ'] at a b
    rw [Finset.sum_congr rfl fun k hk => by
      rw [ih (n - (k + 1)) (by simp only [Finset.mem_range] at hk; omega)]] at a
    have e : lossProb p n 0 = (1 - p) ^ n := by simp [lossProb]
    have hq : (1 - p) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    rw [e, Nat.sub_zero] at a b
    have : (1 - (1 - p) ^ n) * (A n - B n) = 0 := by linear_combination a - b
    rcases mul_eq_zero.mp this with h | h <;> linarith

lemma nat_main {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) :
    HasSum (fun k : ℕ → ℕ => pathProb N p k * Real.log (pathProb N p k)) (FF p (fun _ => 0) N) := by
  have s1 : ∀ n, Summable (fun k : ℕ → ℕ => pathProb n p k) := fun n =>
    transfer h0 h1 n (fun x => x) continuous_id (fun x h _ => h) 1 (fun _ => 1) (fun _ => le_rfl)
      (fun T => (fin_main h0 h1 T n).1)
  have s2 : ∀ n, Summable (fun k : ℕ → ℕ => pathProb n p k * Real.log (pathProb n p k)) := by
    intro n
    obtain ⟨B, hB⟩ := FF_bound h0 h1 n
    have := transfer h0 h1 n (fun x => -(x * Real.log x)) Real.continuous_mul_log.neg
      (fun x h h' => by have := Real.mul_log_nonpos h h'; linarith) B _ hB
      (fun T => (fin_main h0 h1 T n).2.neg)
    simpa using this.neg
  have c := fun n => chain consN consN_bij p n (fun k => pathProb n p k) (fun n k => pathProb n p k)
      (fun a k => nat_cons h0 h1 n a k) _ _ (fun k => (s1 k).hasSum) (fun k => (s2 k).hasSum)
  have m1 : ∀ n, ∑' k : ℕ → ℕ, pathProb n p k = 1 := by
    refine uniq h0 h1 (fun _ => 0) (fun n => ∑' k : ℕ → ℕ, pathProb n p k) (fun _ => 1) ?_ ?_ ?_
    · rw [tsum_eq_single 0 fun k hk => zero_path k hk, zero_path']
    · intro n; simpa using (c n).1.tsum_eq
    · intro n; simp [loss_sum]
  have m2 := uniq h0 h1 (hh p)
    (fun n => ∑' k : ℕ → ℕ, pathProb n p k * Real.log (pathProb n p k)) (FF p (fun _ => 0)) ?_ ?_ ?_ N
  · rw [← m2]; exact (s2 N).hasSum
  · rw [tsum_eq_single 0 fun k hk => by rw [zero_path k hk, zero_mul], zero_path']
    simp [FF]
  · intro n
    have := (c n).2.tsum_eq
    simp only [m1, mul_one, Finset.sum_add_distrib] at this
    exact this
  · intro n
    exact FF_step h0 h1 _ _ (fun m => by simp) n

end OMA.P_mo_277662_c2

theorem OMA.solution : type_of% @OMA.S_mo_277662_c2.main := by
  intro N p h0 h1
  refine ⟨fun T => ?_, ?_⟩
  · have := (OMA.P_mo_277662_c2.fin_main h0 h1 T N).2
    unfold OMA.S_mo_277662_c2.IsEntropy
    simpa only [OMA.P_mo_277662_c2.FF, one_mul] using this
  · have := OMA.P_mo_277662_c2.nat_main h0 h1 N
    unfold OMA.S_mo_277662_c2.IsEntropy
    simpa only [OMA.P_mo_277662_c2.FF, sub_zero, mul_one] using this
