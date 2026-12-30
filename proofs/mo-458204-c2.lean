import OMAStatements.S_mo_458204_c2

/- Own argument: the `m = 2` bounds applied to the `k`-th powers; monotonicity in `k` by comparing
the sums of `1 - (x_i / T) ^ k` and `1 - (x_i / T) ^ (k + 1)` at the `k`-th bound `T`. -/

open Finset
namespace OMA.P_mo_458204_c2

/-- root form, upper -/
noncomputable def ur (n : ℕ) (S S2 : ℝ) : ℝ := (S + √(((n : ℝ) - 1) * (n * S2 - S ^ 2))) / n
noncomputable def lr (n : ℕ) (S S2 : ℝ) : ℝ := (S + √((n * S2 - S ^ 2) / ((n : ℝ) - 1))) / n

lemma cs {n : ℕ} (f : Fin n → ℝ) : (∑ i, f i) ^ 2 ≤ n * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := f)
  simpa using this

lemma sumV {n : ℕ} (f : Fin n → ℝ) (A : ℝ) : ∑ i, (A - f i) = n * A - ∑ i, f i := by
  simp [sum_sub_distrib]

lemma sumR {n : ℕ} (f : Fin n → ℝ) (A : ℝ) :
    ∑ i, (A - f i) ^ 2 = n * A ^ 2 - 2 * A * ∑ i, f i + ∑ i, f i ^ 2 := by
  have : ∀ i, (A - f i) ^ 2 = A ^ 2 - 2 * A * f i + f i ^ 2 := fun i => by ring
  simp [this, sum_add_distrib, sum_sub_distrib, mul_sum]

section
variable {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (A : ℝ)
include hn

lemma ncast : (2 : ℝ) ≤ n := by exact_mod_cast hn

omit hn in
lemma ur_id : (n : ℝ) * ((∑ i, (A - f i)) ^ 2 - ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2)
    = (n * A - ∑ i, f i) ^ 2 - ((n : ℝ) - 1) * (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) := by
  rw [sumV, sumR]; ring

omit hn in
lemma lr_id : (n : ℝ) * ((∑ i, (A - f i)) ^ 2 - ∑ i, (A - f i) ^ 2)
    = ((n : ℝ) - 1) * (n * A - ∑ i, f i) ^ 2 - (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) := by
  rw [sumV, sumR]; ring

lemma ur_eq (h : A = ur n (∑ i, f i) (∑ i, f i ^ 2)) :
    0 ≤ ∑ i, (A - f i) ∧ (∑ i, (A - f i)) ^ 2 = ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2 := by
  have h2 := ncast hn
  have hc := cs f
  have hid := ur_id f A
  have hD : 0 ≤ ((n : ℝ) - 1) * (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have e : n * A - ∑ i, f i = √(((n : ℝ) - 1) * (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2)) := by
    rw [h, ur]; field_simp; ring
  constructor
  · rw [sumV, e]; exact Real.sqrt_nonneg _
  · rw [e, Real.sq_sqrt hD, sub_self] at hid
    have := (mul_eq_zero.1 hid).resolve_left (by positivity)
    linarith

lemma lr_eq (h : A = lr n (∑ i, f i) (∑ i, f i ^ 2)) :
    0 ≤ ∑ i, (A - f i) ∧ (∑ i, (A - f i)) ^ 2 = ∑ i, (A - f i) ^ 2 := by
  have h2 := ncast hn
  have hc := cs f
  have hid := lr_id f A
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hD : 0 ≤ (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) / ((n : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have e : n * A - ∑ i, f i = √((n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) / ((n : ℝ) - 1)) := by
    rw [h, lr]; field_simp; ring
  constructor
  · rw [sumV, e]; exact Real.sqrt_nonneg _
  · rw [e, Real.sq_sqrt hD, mul_div_cancel₀ _ hn1.ne', sub_self] at hid
    have := (mul_eq_zero.1 hid).resolve_left (by positivity)
    linarith

lemma le_ur (h : (∑ i, (A - f i)) ^ 2 ≤ ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2) :
    A ≤ ur n (∑ i, f i) (∑ i, f i ^ 2) := by
  have h2 := ncast hn
  have hid := ur_id f A
  have : n * A - ∑ i, f i ≤ √(((n : ℝ) - 1) * (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    have : (n : ℝ) * ((∑ i, (A - f i)) ^ 2 - ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  rw [ur, le_div_iff₀ (by positivity)]; linarith

lemma ur_lt (h0 : 0 < ∑ i, (A - f i))
    (h : ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2 < (∑ i, (A - f i)) ^ 2) :
    ur n (∑ i, f i) (∑ i, f i ^ 2) < A := by
  have h2 := ncast hn
  have hid := ur_id f A
  rw [sumV] at h0
  have : √(((n : ℝ) - 1) * (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2)) < n * A - ∑ i, f i := by
    rw [Real.sqrt_lt' h0]
    have : 0 < (n : ℝ) * ((∑ i, (A - f i)) ^ 2 - ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2) :=
      mul_pos (by positivity) (by linarith)
    linarith
  rw [ur, div_lt_iff₀ (by positivity)]; linarith

lemma lr_le_iff : lr n (∑ i, f i) (∑ i, f i ^ 2) ≤ A ↔
    0 ≤ ∑ i, (A - f i) ∧ ∑ i, (A - f i) ^ 2 ≤ (∑ i, (A - f i)) ^ 2 := by
  have h2 := ncast hn
  have hid := lr_id f A
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have e1 : lr n (∑ i, f i) (∑ i, f i ^ 2) ≤ A ↔
      √((n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) / ((n : ℝ) - 1)) ≤ n * A - ∑ i, f i := by
    rw [lr, div_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
  rw [e1, Real.sqrt_le_iff, div_le_iff₀ hn1, ← sumV]
  refine and_congr_right fun _ => ?_
  rw [← sumV] at hid
  have hp : (0 : ℝ) < n := by positivity
  constructor
  · intro h
    have : 0 ≤ (n : ℝ) * ((∑ i, (A - f i)) ^ 2 - ∑ i, (A - f i) ^ 2) := by rw [hid]; linarith
    have := nonneg_of_mul_nonneg_right this hp
    linarith
  · intro h
    have : 0 ≤ (n : ℝ) * ((∑ i, (A - f i)) ^ 2 - ∑ i, (A - f i) ^ 2) :=
      mul_nonneg hp.le (by linarith)
    linarith

end

lemma lr_of_eq {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (A : ℝ) (h0 : 0 ≤ ∑ i, (A - f i))
    (h : (∑ i, (A - f i)) ^ 2 = ∑ i, (A - f i) ^ 2) : lr n (∑ i, f i) (∑ i, f i ^ 2) = A := by
  have h2 := ncast hn
  have hid := lr_id f A
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  rw [h, sub_self, mul_zero] at hid
  rw [sumV] at h0
  have e : (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) / ((n : ℝ) - 1) = (n * A - ∑ i, f i) ^ 2 := by
    rw [div_eq_iff hn1.ne']; linarith
  rw [lr, e, Real.sqrt_sq h0, div_eq_iff (by positivity)]; ring

lemma ur_of_eq {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (A : ℝ) (h0 : 0 ≤ ∑ i, (A - f i))
    (h : (∑ i, (A - f i)) ^ 2 = ((n : ℝ) - 1) * ∑ i, (A - f i) ^ 2) :
    ur n (∑ i, f i) (∑ i, f i ^ 2) = A := by
  have h2 := ncast hn
  have hid := ur_id f A
  rw [h, sub_self, mul_zero] at hid
  rw [sumV] at h0
  have e : ((n : ℝ) - 1) * (n * (∑ i, f i ^ 2) - (∑ i, f i) ^ 2) = (n * A - ∑ i, f i) ^ 2 := by
    linarith
  rw [ur, e, Real.sqrt_sq h0, div_eq_iff (by positivity)]; ring

/-- nonnegative reals whose squared sum is the sum of squares: at most one is nonzero -/
lemma one_nonzero {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (i₀ : Fin n)
    (h : (∑ i, v i) ^ 2 = ∑ i, v i ^ 2) : ∃ i, ∀ j, j ≠ i → v j = 0 := by
  by_cases hall : ∀ i, v i = 0
  · exact ⟨i₀, fun j _ => hall j⟩
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hip : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm hi)
  refine ⟨i, fun j hj => ?_⟩
  have e1 := sum_erase_add univ v (mem_univ i)
  have e2 := sum_erase_add univ (fun i => v i ^ 2) (mem_univ i)
  have hR : 0 ≤ ∑ j ∈ univ.erase i, v j := sum_nonneg fun j _ => hv j
  have h3 : ∑ j ∈ univ.erase i, v j ^ 2 ≤ (∑ j ∈ univ.erase i, v j) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun j _ => hv j
  have h4 : ∑ j ∈ univ.erase i, v j = 0 := by
    rw [← e1, ← e2] at h
    have : v i * ∑ j ∈ univ.erase i, v j ≤ 0 := by nlinarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this hip) hR
  exact (sum_eq_zero_iff_of_nonneg fun j _ => hv j).1 h4 j (by simp [hj])

lemma sum_const_off {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (i₀ : Fin n) (h0 : v i₀ = 0) {c : ℝ}
    (h : ∀ j, j ≠ i₀ → v j = c) : ∑ i, v i = ((n : ℝ) - 1) * c := by
  rw [← sum_erase_add univ v (mem_univ i₀), h0, add_zero,
    sum_congr rfl fun j hj => h j (ne_of_mem_erase hj), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one]

/-- equality in Cauchy-Schwarz away from one zero entry: the other entries agree -/
lemma others_eq {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (i₀ : Fin n) (h0 : v i₀ = 0)
    (h : (∑ i, v i) ^ 2 = ((n : ℝ) - 1) * ∑ i, v i ^ 2) : ∃ c, ∀ j, j ≠ i₀ → v j = c := by
  have h2 := ncast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  refine ⟨(∑ i, v i) / ((n : ℝ) - 1), fun j hj => ?_⟩
  set c := (∑ i, v i) / ((n : ℝ) - 1) with hc
  have hS : ∑ i, v i = ((n : ℝ) - 1) * c := by rw [hc]; field_simp
  have hQ : ∑ i, v i ^ 2 = ((n : ℝ) - 1) * c ^ 2 := by
    rw [hS] at h
    apply mul_left_cancel₀ hn1.ne'
    rw [← h]; ring
  have ht := sumR v c
  rw [hS, hQ] at ht
  have e2 := sum_erase_add univ (fun i => (c - v i) ^ 2) (mem_univ i₀)
  have h4 : ∑ i ∈ univ.erase i₀, (c - v i) ^ 2 = 0 := by
    rw [ht, h0] at e2; linarith
  have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 j (by simp [hj])
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  linarith

/-- pair inequality -/
lemma pair_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) (ha : a < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < (1 - a ^ (k + 1)) * (1 - b ^ k) - (1 - b ^ (k + 1)) * (1 - a ^ k) := by
  have ga : 1 - a ^ k = (1 - a) * ∑ j ∈ range k, a ^ j := (mul_neg_geom_sum a k).symm
  have gb : 1 - b ^ k = (1 - b) * ∑ j ∈ range k, b ^ j := (mul_neg_geom_sum b k).symm
  have e : (1 - a ^ (k + 1)) * (1 - b ^ k) - (1 - b ^ (k + 1)) * (1 - a ^ k)
      = (1 - a) * (1 - b) * ∑ j ∈ range k, (a ^ k * b ^ j - b ^ k * a ^ j) := by
    have : (1 - a ^ (k + 1)) * (1 - b ^ k) - (1 - b ^ (k + 1)) * (1 - a ^ k)
      = a ^ k * (1 - a) * (1 - b ^ k) - b ^ k * (1 - b) * (1 - a ^ k) := by ring
    rw [this, ga, gb, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  rw [e]
  have h0 : 0 < a := hb.trans hab
  refine mul_pos (mul_pos (by linarith) (by linarith)) (sum_pos ?_ (by simp; omega))
  intro j hj
  have hj := mem_range.1 hj
  obtain ⟨d, rfl⟩ : ∃ d, k = j + (d + 1) := ⟨k - j - 1, by omega⟩
  have : b ^ (d + 1) < a ^ (d + 1) := pow_lt_pow_left₀ hab hb.le (by omega)
  have e2 : a ^ (j + (d + 1)) * b ^ j - b ^ (j + (d + 1)) * a ^ j
    = (a ^ j * b ^ j) * (a ^ (d + 1) - b ^ (d + 1)) := by ring
  rw [e2]
  exact mul_pos (by positivity) (by linarith)

lemma pair_pos' {a b : ℝ} (h0a : 0 < a) (hb : 0 < b) (ha : a < 1) (hb1 : b < 1) (hab : a ≠ b)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < ((1 - a ^ (k + 1)) * (1 - b ^ k) - (1 - b ^ (k + 1)) * (1 - a ^ k))
      * ((1 - b ^ k) - (1 - a ^ k)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := pair_pos h0a h hb1 hk
    have h2 : a ^ k < b ^ k := pow_lt_pow_left₀ h h0a.le (by omega)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have h1 := pair_pos hb h ha hk
    have h2 : b ^ k < a ^ k := pow_lt_pow_left₀ h hb.le (by omega)
    exact mul_pos (by linarith) (by linarith)

lemma dbl {n : ℕ} (w v u : Fin n → ℝ) :
    ∑ i, ∑ j, (v i * w j - v j * w i) * (u j - u i)
      = 2 * ((∑ i, v i) * (∑ i, w i * u i) - (∑ i, w i) * (∑ i, v i * u i)) := by
  have h : ∀ i j, (v i * w j - v j * w i) * (u j - u i)
      = v i * (w j * u j) - (v i * u i) * w j - (v j * u j) * w i + v j * (w i * u i) := by
    intro i j; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

lemma core1 {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (h0 : ∀ i, 0 < y i) (h1 : ∀ i, y i < 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hW : (∑ i, (1 - y i ^ k)) ^ 2 = ((n : ℝ) - 1) * ∑ i, (1 - y i ^ k) ^ 2) :
    ((n : ℝ) - 1) * ∑ i, (1 - y i ^ (k + 1)) ^ 2 < (∑ i, (1 - y i ^ (k + 1))) ^ 2 := by
  have h2 := ncast hn
  have hw : ∀ i, 0 < 1 - y i ^ k := fun i => by
    have := pow_lt_one₀ (h0 i).le (h1 i) (n := k) (by omega); linarith
  have hw' : ∀ i, 0 < 1 - y i ^ (k + 1) := fun i => by
    have := pow_lt_one₀ (h0 i).le (h1 i) (n := k + 1) (by omega); linarith
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have Wp : 0 < ∑ i, (1 - y i ^ k) := sum_pos (fun i _ => hw i) hne
  have Wp' : 0 < ∑ i, (1 - y i ^ (k + 1)) := sum_pos (fun i _ => hw' i) hne
  have Qp : 0 < ∑ i, (1 - y i ^ k) ^ 2 := sum_pos (fun i _ => pow_pos (hw i) 2) hne
  have hex : ∃ i j, y i ≠ y j := by
    by_contra hcon
    push Not at hcon
    let z : Fin n := ⟨0, by omega⟩
    have e : ∀ i, y i = y z := fun i => hcon i z
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hW
    have := pow_pos (hw z) 2
    nlinarith [mul_pos (show (0 : ℝ) < n by positivity) this]
  have t1 : ∀ i j, 0 ≤ ((1 - y i ^ (k + 1)) * (1 - y j ^ k) - (1 - y j ^ (k + 1)) * (1 - y i ^ k))
      * ((1 - y j ^ k) - (1 - y i ^ k)) := fun i j => by
    by_cases h : y i = y j
    · simp [h]
    · exact (pair_pos' (h0 i) (h0 j) (h1 i) (h1 j) h hk).le
  have t2 : ∀ i j, 0 ≤ ((1 - y i ^ (k + 1)) * (1 - y j ^ k) - (1 - y j ^ (k + 1)) * (1 - y i ^ k))
      * ((1 - y j ^ (k + 1)) - (1 - y i ^ (k + 1))) := fun i j => by
    rcases lt_trichotomy (y i) (y j) with h | h | h
    · have h3 := pair_pos (h0 i) h (h1 j) hk
      have h4 : y i ^ (k + 1) < y j ^ (k + 1) := pow_lt_pow_left₀ h (h0 i).le (by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp [h]
    · have h3 := pair_pos (h0 j) h (h1 i) hk
      have h4 : y j ^ (k + 1) < y i ^ (k + 1) := pow_lt_pow_left₀ h (h0 j).le (by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have D1 := dbl (fun i => 1 - y i ^ k) (fun i => 1 - y i ^ (k + 1)) (fun i => 1 - y i ^ k)
  have D2 := dbl (fun i => 1 - y i ^ k) (fun i => 1 - y i ^ (k + 1)) (fun i => 1 - y i ^ (k + 1))
  have P1 : 0 < ∑ i, ∑ j, ((1 - y i ^ (k + 1)) * (1 - y j ^ k)
      - (1 - y j ^ (k + 1)) * (1 - y i ^ k)) * ((1 - y j ^ k) - (1 - y i ^ k)) := by
    obtain ⟨i, j, hij⟩ := hex
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => t1 i j) ⟨i, mem_univ _, ?_⟩
    exact sum_pos' (fun j _ => t1 i j)
      ⟨j, mem_univ _, pair_pos' (h0 i) (h0 j) (h1 i) (h1 j) hij hk⟩
  have P2 : 0 ≤ ∑ i, ∑ j, ((1 - y i ^ (k + 1)) * (1 - y j ^ k)
      - (1 - y j ^ (k + 1)) * (1 - y i ^ k)) * ((1 - y j ^ (k + 1)) - (1 - y i ^ (k + 1))) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => t2 i j
  rw [D1] at P1
  rw [D2] at P2
  have c1 : ∑ i, (1 - y i ^ k) * (1 - y i ^ k) = ∑ i, (1 - y i ^ k) ^ 2 :=
    sum_congr rfl fun i _ => by ring
  have c2 : ∑ i, (1 - y i ^ (k + 1)) * (1 - y i ^ (k + 1)) = ∑ i, (1 - y i ^ (k + 1)) ^ 2 :=
    sum_congr rfl fun i _ => by ring
  have c3 : ∑ i, (1 - y i ^ (k + 1)) * (1 - y i ^ k) = ∑ i, (1 - y i ^ k) * (1 - y i ^ (k + 1)) :=
    sum_congr rfl fun i _ => by ring
  rw [c1, c3] at P1
  rw [c2] at P2
  generalize ∑ i, (1 - y i ^ k) * (1 - y i ^ (k + 1)) = P at *
  generalize ∑ i, (1 - y i ^ k) ^ 2 = Q at *
  generalize ∑ i, (1 - y i ^ (k + 1)) ^ 2 = Q' at *
  generalize ∑ i, (1 - y i ^ k) = W at *
  generalize ∑ i, (1 - y i ^ (k + 1)) = W' at *
  have a1 : 0 < W' * (W' * Q - W * P) := mul_pos Wp' (by linarith)
  have a2 : 0 ≤ W * (W' * P - W * Q') := mul_nonneg Wp.le (by linarith)
  have a3 : 0 < Q * (W' ^ 2 - ((n : ℝ) - 1) * Q') := by
    have : Q * (W' ^ 2 - ((n : ℝ) - 1) * Q')
      = W' * (W' * Q - W * P) + W * (W' * P - W * Q') + (W ^ 2 - ((n : ℝ) - 1) * Q) * Q' := by ring
    rw [this, hW, sub_self, zero_mul]; linarith
  have := pos_of_mul_pos_right a3 Qp.le
  linarith

lemma amgm {y : ℝ} (hy : 0 < y) (h1 : y ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    k * (1 - y ^ (k + 1)) - (k + 1) * (1 - y ^ k) < 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have : 0 < (1 - y) ^ 2 := by
      have : 1 - y ≠ 0 := fun h => h1 (by linarith)
      positivity
    norm_num; nlinarith
  | succ k hk ih =>
    have e : 0 ≤ (1 - y) * (1 - y ^ (k + 1)) := by
      rcases le_total y 1 with h | h
      · have := pow_le_one₀ hy.le h (n := k + 1)
        exact mul_nonneg (by linarith) (by linarith)
      · have := one_le_pow₀ h (n := k + 1)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have := mul_neg_of_pos_of_neg hy ih
    push_cast
    have e3 : ((k : ℝ) + 1) * (1 - y ^ (k + 1 + 1)) - (k + 1 + 1) * (1 - y ^ (k + 1))
      = y * (k * (1 - y ^ (k + 1)) - (k + 1) * (1 - y ^ k)) - (1 - y) * (1 - y ^ (k + 1)) := by
      ring
    rw [e3]; linarith

lemma core2 {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (h0 : ∀ i, 0 < y i) {k : ℕ} (hk : 1 ≤ k)
    (hW0 : 0 ≤ ∑ i, (1 - y i ^ k))
    (hW : (∑ i, (1 - y i ^ k)) ^ 2 = ∑ i, (1 - y i ^ k) ^ 2)
    (hV0 : 0 ≤ ∑ i, (1 - y i ^ (k + 1)))
    (hV : ∑ i, (1 - y i ^ (k + 1)) ^ 2 ≤ (∑ i, (1 - y i ^ (k + 1))) ^ 2) :
    (∀ i, y i ≤ 1) ∧ ∃ i, y i = 1 := by
  have key : ∀ i, 1 - y i ^ k = 0 → y i = 1 := fun i h =>
    (pow_eq_one_iff_of_nonneg (h0 i).le (show k ≠ 0 by omega)).1 (by linarith)
  rcases hW0.eq_or_lt with hz | hp
  · rw [← hz] at hW
    have : ∑ i, (1 - y i ^ k) ^ 2 = 0 := by rw [← hW]; norm_num
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at this
    have h : ∀ i, y i = 1 := fun i => key i (by simpa using this i (mem_univ _))
    exact ⟨fun i => (h i).le, ⟨0, by omega⟩, h _⟩
  · have hkp : (0 : ℝ) < k := by exact_mod_cast hk
    set W := ∑ i, (1 - y i ^ k) with hWd
    have wle : ∀ i, 1 - y i ^ k ≤ W := fun i => by
      apply le_of_sq_le_sq _ hW0
      rw [hW]
      exact single_le_sum (f := fun i => (1 - y i ^ k) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
    have hP : ∑ i, (1 - y i ^ k) * (1 - y i ^ (k + 1)) ≤ W * ∑ i, (1 - y i ^ (k + 1)) := by
      apply le_of_sq_le_sq _ (mul_nonneg hW0 hV0)
      refine (sum_mul_sq_le_sq_mul_sq univ (fun i => 1 - y i ^ k) (fun i => 1 - y i ^ (k + 1))).trans ?_
      rw [mul_pow, hW]
      exact mul_le_mul_of_nonneg_left hV (sum_nonneg fun i _ => sq_nonneg _)
    have hneg : ∀ i, (W - (1 - y i ^ k)) * (k * (1 - y i ^ (k + 1)) - (k + 1) * (1 - y i ^ k)) ≤ 0 := by
      intro i
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith [wle i]) ?_
      by_cases h : y i = 1
      · simp [h]
      · exact (amgm (h0 i) h hk).le
    have hsum : ∑ i, (W - (1 - y i ^ k)) * (k * (1 - y i ^ (k + 1)) - (k + 1) * (1 - y i ^ k))
        = k * (W * ∑ i, (1 - y i ^ (k + 1)) - ∑ i, (1 - y i ^ k) * (1 - y i ^ (k + 1))) := by
      have : ∀ i, (W - (1 - y i ^ k)) * (k * (1 - y i ^ (k + 1)) - (k + 1) * (1 - y i ^ k))
        = k * W * (1 - y i ^ (k + 1)) - k * ((1 - y i ^ k) * (1 - y i ^ (k + 1)))
          - (k + 1) * W * (1 - y i ^ k) + (k + 1) * (1 - y i ^ k) ^ 2 := fun i => by ring
      rw [sum_congr rfl fun i _ => this i]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        ← mul_sum, ← hW, ← hWd]
      ring
    have hz : ∑ i, (W - (1 - y i ^ k)) * (k * (1 - y i ^ (k + 1)) - (k + 1) * (1 - y i ^ k)) = 0 := by
      apply le_antisymm (sum_nonpos fun i _ => hneg i)
      rw [hsum]; exact mul_nonneg hkp.le (by linarith)
    rw [sum_eq_zero_iff_of_nonpos (fun i _ => hneg i)] at hz
    have hall : ¬ ∀ i, y i = 1 := fun h => by
      have : W = 0 := by rw [hWd]; simp [h]
      linarith
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hwi : 1 - y i ^ k = W := by
      rcases mul_eq_zero.1 (hz i (mem_univ _)) with h | h
      · linarith
      · exact absurd h (amgm (h0 i) hi hk).ne
    have hrest : ∀ j, j ≠ i → y j = 1 := by
      intro j hj
      apply key
      have h3 := sum_erase_add univ (fun i => (1 - y i ^ k) ^ 2) (mem_univ i)
      rw [← hW, hwi] at h3
      have h4 : ∑ j ∈ univ.erase i, (1 - y j ^ k) ^ 2 = 0 := by linarith
      rw [sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h4
      simpa using h4 j (by simp [hj])
    have hi1 : y i < 1 := by
      by_contra h
      have := one_le_pow₀ (not_lt.1 h) (n := k)
      linarith
    constructor
    · intro j
      by_cases h : j = i
      · rw [h]; exact hi1.le
      · exact (hrest j h).le
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hrest j hj⟩

open OMA.S_mo_458204_c2 Filter
open scoped Topology

lemma psum_two {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : psum x (2 * k) = ∑ i, (x i ^ k) ^ 2 :=
  sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]

lemma upper_eq {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    upper n (psum x) k = (ur n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2)) ^ (1 / (k : ℝ)) := by
  rw [upper, psum_two]; rfl

lemma lower_eq {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    lower n (psum x) k = (lr n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2)) ^ (1 / (k : ℝ)) := by
  rw [lower, psum_two]; rfl

lemma root_pow {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) : (a ^ (1 / (k : ℝ))) ^ k = a := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow ha (by omega)

lemma scale1 {n : ℕ} (x : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ∑ i, (T ^ k - x i ^ k) = T ^ k * ∑ i, (1 - (x i / T) ^ k) := by
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [div_pow]; field_simp

lemma scale2 {n : ℕ} (x : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ∑ i, (T ^ k - x i ^ k) ^ 2 = (T ^ k) ^ 2 * ∑ i, (1 - (x i / T) ^ k) ^ 2 := by
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [div_pow]; field_simp

section
variable {n : ℕ} {x : Fin n → ℝ} {M : ℝ} (hn : 2 ≤ n) (hx : ∀ i, 0 < x i)
include hn hx

lemma S_pos (k : ℕ) : 0 < ∑ i, x i ^ k :=
  sum_pos (fun i _ => pow_pos (hx i) k) ⟨⟨0, by omega⟩, mem_univ _⟩

lemma S_div_le_ur (k : ℕ) : (∑ i, x i ^ k) / n ≤ ur n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2) := by
  unfold ur; gcongr; linarith [Real.sqrt_nonneg (((n : ℝ) - 1) * (n * (∑ i, (x i ^ k) ^ 2) - (∑ i, x i ^ k) ^ 2))]

lemma S_div_le_lr (k : ℕ) : (∑ i, x i ^ k) / n ≤ lr n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2) := by
  unfold lr; gcongr; linarith [Real.sqrt_nonneg ((n * (∑ i, (x i ^ k) ^ 2) - (∑ i, x i ^ k) ^ 2) / ((n : ℝ) - 1))]

lemma Sd_pos (k : ℕ) : 0 < (∑ i, x i ^ k) / n :=
  div_pos (S_pos hn hx k) (by have := ncast hn; linarith)

lemma ur_pos (k : ℕ) : 0 < ur n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2) :=
  (Sd_pos hn hx k).trans_le (S_div_le_ur hn hx k)

lemma lr_pos (k : ℕ) : 0 < lr n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2) :=
  (Sd_pos hn hx k).trans_le (S_div_le_lr hn hx k)

lemma upper_pos (k : ℕ) : 0 < upper n (psum x) k := by
  rw [upper_eq]; exact Real.rpow_pos_of_pos (ur_pos hn hx k) _

lemma lower_pos (k : ℕ) : 0 < lower n (psum x) k := by
  rw [lower_eq]; exact Real.rpow_pos_of_pos (lr_pos hn hx k) _

lemma upper_pow {k : ℕ} (hk : 1 ≤ k) :
    upper n (psum x) k ^ k = ur n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2) := by
  rw [upper_eq, root_pow (ur_pos hn hx k).le hk]

lemma lower_pow {k : ℕ} (hk : 1 ≤ k) :
    lower n (psum x) k ^ k = lr n (∑ i, x i ^ k) (∑ i, (x i ^ k) ^ 2) := by
  rw [lower_eq, root_pow (lr_pos hn hx k).le hk]

variable (hM : ∀ i, x i ≤ M) (i₀ : Fin n) (hi₀ : x i₀ = M)
include hM hi₀

lemma lower_le {k : ℕ} (hk : 1 ≤ k) : lower n (psum x) k ≤ M := by
  have M0 : 0 < M := hi₀ ▸ hx i₀
  rw [← pow_le_pow_iff_left₀ (lower_pos hn hx k).le M0.le (show k ≠ 0 by omega), lower_pow hn hx hk,
    lr_le_iff hn (fun i => x i ^ k)]
  have h : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ M ^ k - x i ^ k := fun i _ =>
    sub_nonneg.2 (pow_le_pow_left₀ (hx i).le (hM i) k)
  exact ⟨sum_nonneg h, sum_sq_le_sq_sum_of_nonneg h⟩

lemma le_upper {k : ℕ} (hk : 1 ≤ k) : M ≤ upper n (psum x) k := by
  have M0 : 0 < M := hi₀ ▸ hx i₀
  rw [← pow_le_pow_iff_left₀ M0.le (upper_pos hn hx k).le (show k ≠ 0 by omega), upper_pow hn hx hk]
  apply le_ur hn (fun i => x i ^ k)
  have h0 : M ^ k - x i₀ ^ k = 0 := by rw [hi₀, sub_self]
  have e1 := sum_erase_add univ (fun i => M ^ k - x i ^ k) (mem_univ i₀)
  have e2 := sum_erase_add univ (fun i => (M ^ k - x i ^ k) ^ 2) (mem_univ i₀)
  rw [h0] at e1 e2
  rw [← e1, ← e2]
  have := sq_sum_le_card_mul_sum_sq (s := univ.erase i₀) (f := fun i => M ^ k - x i ^ k)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)] at this
  simpa using this

lemma upper_step {k : ℕ} (hk : 1 ≤ k) :
    upper n (psum x) (k + 1) < upper n (psum x) k ∨ upper n (psum x) k = M := by
  rcases (le_upper hn hx hM i₀ hi₀ hk).eq_or_lt with h | h
  · exact Or.inr h.symm
  left
  have hT := upper_pos hn hx k
  have hp := upper_pow hn hx hk
  set T := upper n (psum x) k
  have hy0 : ∀ i, 0 < x i / T := fun i => div_pos (hx i) hT
  have hy1 : ∀ i, x i / T < 1 := fun i => (div_lt_one hT).2 ((hM i).trans_lt h)
  have e := (ur_eq hn (fun i => x i ^ k) (T ^ k) hp).2
  rw [scale1 x hT, scale2 x hT, mul_pow, mul_left_comm] at e
  have c := core1 hn _ hy0 hy1 hk (mul_left_cancel₀ (by positivity) e)
  rw [← pow_lt_pow_iff_left₀ (upper_pos hn hx (k + 1)).le hT.le (show k + 1 ≠ 0 by omega),
    upper_pow hn hx (by omega)]
  apply ur_lt hn (fun i => x i ^ (k + 1))
  · exact sum_pos (fun i _ => sub_pos.2 (pow_lt_pow_left₀ ((hM i).trans_lt h) (hx i).le (by omega)))
      ⟨i₀, mem_univ _⟩
  · rw [scale1 x hT, scale2 x hT, mul_pow, mul_left_comm]
    exact mul_lt_mul_of_pos_left c (by positivity)

lemma lower_step {k : ℕ} (hk : 1 ≤ k) :
    lower n (psum x) k < lower n (psum x) (k + 1) ∨ lower n (psum x) k = M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply h2
  have hT := lower_pos hn hx k
  have hp := lower_pow hn hx hk
  rw [← pow_le_pow_iff_left₀ (lower_pos hn hx (k + 1)).le hT.le (show k + 1 ≠ 0 by omega),
    lower_pow hn hx (by omega), lr_le_iff hn (fun i => x i ^ (k + 1))] at h1
  set T := lower n (psum x) k
  have hy0 : ∀ i, 0 < x i / T := fun i => div_pos (hx i) hT
  have e := lr_eq hn (fun i => x i ^ k) (T ^ k) hp
  rw [scale1 x hT, scale2 x hT, mul_pow] at e
  rw [scale1 x hT, scale2 x hT, mul_pow] at h1
  obtain ⟨c1, i, c2⟩ := core2 hn _ hy0 hk (nonneg_of_mul_nonneg_right e.1 (by positivity))
    (mul_left_cancel₀ (by positivity) e.2) (nonneg_of_mul_nonneg_right h1.1 (by positivity))
    (le_of_mul_le_mul_left h1.2 (by positivity))
  apply le_antisymm
  · rw [← (div_eq_one_iff_eq hT.ne').1 c2]; exact hM i
  · rw [← hi₀]; exact (div_le_one hT).1 (c1 i₀)

lemma lower_stay {k : ℕ} (hk : 1 ≤ k) (h : lower n (psum x) k = M) :
    lower n (psum x) (k + 1) = M := by
  have M0 : 0 < M := hi₀ ▸ hx i₀
  have hp := lower_pow hn hx hk
  rw [h] at hp
  have e := (lr_eq hn (fun i => x i ^ k) (M ^ k) hp).2
  have hv : ∀ i, 0 ≤ M ^ k - x i ^ k := fun i =>
    sub_nonneg.2 (pow_le_pow_left₀ (hx i).le (hM i) k)
  obtain ⟨i, hi⟩ := one_nonzero (fun i => M ^ k - x i ^ k) hv i₀ e
  have hxj : ∀ j, j ≠ i → x j = M := fun j hj =>
    (pow_left_inj₀ (hx j).le M0.le (show k ≠ 0 by omega)).1 (by linarith [hi j hj])
  rw [← pow_left_inj₀ (lower_pos hn hx (k + 1)).le M0.le (show k + 1 ≠ 0 by omega),
    lower_pow hn hx (by omega)]
  apply lr_of_eq hn (fun i => x i ^ (k + 1))
  · exact sum_nonneg fun i _ => sub_nonneg.2 (pow_le_pow_left₀ (hx i).le (hM i) _)
  · rw [Fintype.sum_eq_single i fun j hj => by simp [hxj j hj],
      Fintype.sum_eq_single i fun j hj => by simp [hxj j hj]]

lemma upper_stay {k : ℕ} (hk : 1 ≤ k) (h : upper n (psum x) k = M) :
    upper n (psum x) (k + 1) = M := by
  have M0 : 0 < M := hi₀ ▸ hx i₀
  have hp := upper_pow hn hx hk
  rw [h] at hp
  have e := (ur_eq hn (fun i => x i ^ k) (M ^ k) hp).2
  obtain ⟨c, hc⟩ := others_eq hn (fun i => M ^ k - x i ^ k) i₀ (by simp [hi₀]) e
  have hxj : ∃ y, ∀ j, j ≠ i₀ → x j = y := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨l, hl⟩ := exists_ne i₀
    exact ⟨x l, fun j hj => (pow_left_inj₀ (hx j).le (hx l).le (show k ≠ 0 by omega)).1
      (by linarith [hc j hj, hc l hl])⟩
  obtain ⟨y, hy⟩ := hxj
  rw [← pow_left_inj₀ (upper_pos hn hx (k + 1)).le M0.le (show k + 1 ≠ 0 by omega),
    upper_pow hn hx (by omega)]
  apply ur_of_eq hn (fun i => x i ^ (k + 1))
  · exact sum_nonneg fun i _ => sub_nonneg.2 (pow_le_pow_left₀ (hx i).le (hM i) _)
  · have s1 : ∑ i, (M ^ (k + 1) - x i ^ (k + 1)) = ((n : ℝ) - 1) * (M ^ (k + 1) - y ^ (k + 1)) :=
      sum_const_off hn _ i₀ (by simp [hi₀]) fun j hj => by rw [hy j hj]
    have s2 : ∑ i, (M ^ (k + 1) - x i ^ (k + 1)) ^ 2
        = ((n : ℝ) - 1) * (M ^ (k + 1) - y ^ (k + 1)) ^ 2 :=
      sum_const_off hn _ i₀ (by simp [hi₀]) fun j hj => by rw [hy j hj]
    rw [s1, s2]; ring

lemma root_mul {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    (M ^ k * c) ^ (1 / (k : ℝ)) = M * c ^ (1 / (k : ℝ)) := by
  have M0 : 0 < M := hi₀ ▸ hx i₀
  rw [Real.mul_rpow (by positivity) hc, one_div, Real.pow_rpow_inv_natCast M0.le (by omega)]

lemma lower_ge {k : ℕ} (hk : 1 ≤ k) : M * (1 / (n : ℝ)) ^ (1 / (k : ℝ)) ≤ lower n (psum x) k := by
  have M0 : 0 < M := hi₀ ▸ hx i₀
  rw [← root_mul hn hx hM i₀ hi₀ (by positivity) hk, lower_eq]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  refine le_trans ?_ (S_div_le_lr hn hx k)
  rw [mul_one_div, ← hi₀]
  gcongr
  exact single_le_sum (f := fun i => x i ^ k) (fun i _ => (pow_pos (hx i) k).le) (mem_univ i₀)

lemma upper_le {k : ℕ} (hk : 1 ≤ k) : upper n (psum x) k ≤ M * (n : ℝ) ^ (1 / (k : ℝ)) := by
  have h2 := ncast hn
  have n0 : (0 : ℝ) < n := by linarith
  rw [← root_mul hn hx hM i₀ hi₀ (by positivity) hk, upper_eq]
  apply Real.rpow_le_rpow (ur_pos hn hx k).le _ (by positivity)
  have hS := S_pos hn hx k
  have hSM : ∑ i, x i ^ k ≤ M ^ k * n := by
    have := sum_le_card_nsmul univ (fun i => x i ^ k) (M ^ k)
      (fun i _ => pow_le_pow_left₀ (hx i).le (hM i) k)
    simpa [mul_comm] using this
  refine le_trans ?_ hSM
  have hsq : ∑ i, (x i ^ k) ^ 2 ≤ (∑ i, x i ^ k) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun i _ => (pow_pos (hx i) k).le
  rw [ur, div_le_iff₀ n0]
  have : √(((n : ℝ) - 1) * (n * (∑ i, (x i ^ k) ^ 2) - (∑ i, x i ^ k) ^ 2))
      ≤ ((n : ℝ) - 1) * ∑ i, x i ^ k := by
    apply Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) hS.le, ?_⟩
    have a : (n * (∑ i, (x i ^ k) ^ 2) - (∑ i, x i ^ k) ^ 2)
      ≤ ((n : ℝ) - 1) * (∑ i, x i ^ k) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq n0.le
      linarith
    calc _ ≤ ((n : ℝ) - 1) * (((n : ℝ) - 1) * (∑ i, x i ^ k) ^ 2) :=
          mul_le_mul_of_nonneg_left a (by linarith)
      _ = _ := by ring
  linarith

end

lemma root_tendsto (M : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => M * c ^ (1 / (k : ℝ))) atTop (𝓝 M) := by
  have h : Tendsto (fun k : ℕ => c ^ (1 / (k : ℝ))) atTop (𝓝 (c ^ (0 : ℝ))) :=
    tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
  simpa using h.const_mul M

end OMA.P_mo_458204_c2

open OMA.P_mo_458204_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_458204_c2.main := by
  intro n x M hn hx hMg
  obtain ⟨⟨i₀, hi₀⟩, hub⟩ := hMg
  have hM : ∀ i, x i ≤ M := fun i => hub ⟨i, rfl⟩
  have n0 : (0 : ℝ) < n := by have := ncast hn; linarith
  refine ⟨fun k hk => ⟨lower_le hn hx hM i₀ hi₀ hk, le_upper hn hx hM i₀ hi₀ hk⟩,
    fun k hk => (lower_step hn hx hM i₀ hi₀ hk).imp_right
      fun h => ⟨h, lower_stay hn hx hM i₀ hi₀ hk h⟩,
    fun k hk => (upper_step hn hx hM i₀ hi₀ hk).imp_right
      fun h => ⟨h, upper_stay hn hx hM i₀ hi₀ hk h⟩, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (root_tendsto M (one_div_pos.2 n0))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk using lower_ge hn hx hM i₀ hi₀ hk
    · filter_upwards [eventually_ge_atTop 1] with k hk using lower_le hn hx hM i₀ hi₀ hk
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (root_tendsto M n0) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk using le_upper hn hx hM i₀ hi₀ hk
    · filter_upwards [eventually_ge_atTop 1] with k hk using upper_le hn hx hM i₀ hi₀ hk
