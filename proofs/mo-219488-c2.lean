import OMAStatements.S_mo_219488_c2

namespace OMA.P_mo_219488_c2

open OMA.S_mo_219488_c2 MeasureTheory
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n]

lemma entry (B : Matrix n n ℝ) (hB : ∀ i j, B i j = B j i) (i j : n) :
    (⁅B, J n⁆ : Matrix n n ℝ) i j = (∑ k, B i k) - ∑ k, B j k := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [J, Matrix.of_apply, mul_one, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hB k j

lemma normsq (M : Matrix n n ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma key (B : Matrix n n ℝ) (hB : ∀ i j, B i j = B j i) :
    ‖(⁅B, J n⁆ : Matrix n n ℝ)‖ ^ 2 = E (fun x y => x * y) B := by
  rw [normsq]
  simp only [entry B hB, E]
  have h1 : ∀ i, ∑ k, ∑ l, B i k * B i l = (∑ k, B i k) * ∑ k, B i k := fun i => by
    rw [Finset.sum_mul_sum]
  have h2 : ∀ i j, ∑ k, ∑ l, B i k * B j l = (∑ k, B i k) * ∑ k, B j k := fun i j => by
    rw [Finset.sum_mul_sum]
  simp only [h1, h2]
  generalize (fun i => ∑ k, B i k) = r
  have : ∀ r : n → ℝ, ∑ i, ∑ j, (r i - r j) ^ 2 =
      2 * (Fintype.card n : ℝ) * ∑ i, r i * r i - 2 * ∑ i, ∑ j, r i * r j := by
    intro r
    have h : ∀ i j, (r i - r j) ^ 2 = r i * r i + r j * r j - 2 * (r i * r j) := fun i j => by ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  exact this _

/-- integrable with given value -/
def HI (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IntervalIntegrable f volume (-1) 1 ∧ ∫ b in (-1 : ℝ)..1, f b = v

lemma HI.sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {v : ι → ℝ} (h : ∀ i, HI (f i) (v i)) :
    HI (fun b => ∑ i, f i b) (∑ i, v i) := by
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.sum Finset.univ (f := f) fun i _ => (h i).1
    have e : (fun b => ∑ i, f i b) = ∑ i, f i := by ext b; simp
    rw [e]; exact this
  · rw [intervalIntegral.integral_finsetSum fun i _ => (h i).1]
    exact Finset.sum_congr rfl fun i _ => (h i).2

lemma HI.mul {f : ℝ → ℝ} {v : ℝ} (c : ℝ) (h : HI f v) : HI (fun b => c * f b) (c * v) :=
  ⟨h.1.const_mul c, by rw [intervalIntegral.integral_const_mul, h.2]⟩

lemma HI.sub {f g : ℝ → ℝ} {v w : ℝ} (h : HI f v) (h' : HI g w) :
    HI (fun b => f b - g b) (v - w) :=
  ⟨h.1.sub h'.1, by rw [intervalIntegral.integral_sub h.1 h'.1, h.2, h'.2]⟩

lemma HI_ind (c m : ℝ) (h1 : -1 ≤ m) (h2 : m ≤ 1) :
    HI (fun b => if b < m then c else 0) (c * (1 + m)) := by
  have e : (fun b : ℝ => if b < m then c else 0) = (Set.Iio m).indicator fun _ => c := by
    ext b; simp [Set.indicator]
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun b : ℝ => if b < m then c else 0) volume x y := by
    intro x y
    rw [e, intervalIntegrable_iff]
    exact (intervalIntegrable_iff.1 intervalIntegrable_const).indicator measurableSet_Iio
  refine ⟨hi _ _, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) m) (hi m 1)]
  have a1 : ∫ b in (-1 : ℝ)..m, (if b < m then c else 0) = ∫ b in (-1 : ℝ)..m, c := by
    apply intervalIntegral.integral_congr_ae
    have : ∀ᵐ b : ℝ, b ≠ m := by simp [ae_iff]
    filter_upwards [this] with b hb hb'
    rw [Set.uIoc_of_le h1] at hb'
    rw [if_pos (lt_of_le_of_ne hb'.2 hb)]
  have a2 : ∫ b in m..1, (if b < m then c else 0) = ∫ b in m..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [Set.uIcc_of_le h2] at hb
    simp [not_lt.2 hb.1]
  rw [a1, a2]
  simp
  ring

lemma part1 (A : Matrix n n ℝ) (hA : ∀ i j, A i j = A j i) (h : ∀ i j, |A i j| ≤ 1) :
    HI (fun b : ℝ => ‖⁅threshold b A, J n⁆‖ ^ 2) (E (fun x y => x * y * (1 + min x y)) A) := by
  have hs : ∀ b i j, threshold b A i j = threshold b A j i := fun b i j => by
    simp only [threshold, Matrix.map_apply, hA i j]
  have h0 : ∀ i k j l, HI (fun b => threshold b A i k * threshold b A j l)
      (A i k * A j l * (1 + min (A i k) (A j l))) := by
    intro i k j l
    have h1 := abs_le.1 (h i k)
    have h2 := abs_le.1 (h j l)
    convert HI_ind (A i k * A j l) (min (A i k) (A j l)) (le_min h1.1 h2.1)
      ((min_le_left _ _).trans h1.2) using 2 with b
    simp only [threshold, Matrix.map_apply, lt_min_iff]
    split_ifs <;> simp_all
  simp only [key _ (hs _), E]
  exact ((HI.sum fun i => HI.sum fun k => HI.sum fun l => h0 i k i l).mul _).sub
    ((HI.sum fun i => HI.sum fun j => HI.sum fun k => HI.sum fun l => h0 i k j l).mul _)

lemma part2 (A : Matrix n n ℝ) (hA : ∀ i j, A i j = A j i) (h : ∀ i j, |A i j| < 1) :
    HasSum (fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2)
      (E (fun x y => x * y / (1 - x * y)) A) := by
  have hs : ∀ p i j, hadamardPow A p i j = hadamardPow A p j i := fun p i j => by
    simp only [hadamardPow, Matrix.map_apply, hA i j]
  have h0 : ∀ i k j l, HasSum (fun p : ℕ => hadamardPow A (p + 1) i k * hadamardPow A (p + 1) j l)
      (A i k * A j l / (1 - A i k * A j l)) := by
    intro i k j l
    have : |A i k * A j l| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (h i k) (h j l).le
    have := (hasSum_geometric_of_abs_lt_one this).mul_left (A i k * A j l)
    rw [div_eq_mul_inv]
    have e : (fun p : ℕ => hadamardPow A (p + 1) i k * hadamardPow A (p + 1) j l) =
        fun p => A i k * A j l * (A i k * A j l) ^ p := by
      funext p
      show A i k ^ (p + 1) * A j l ^ (p + 1) = _
      ring
    rw [e]
    exact this
  have e := fun p : ℕ => key _ (hs (p + 1))
  simp only [e, E]
  exact ((hasSum_sum fun i _ => hasSum_sum fun k _ => hasSum_sum fun l _ => h0 i k i l).mul_left
    _).sub ((hasSum_sum fun i _ => hasSum_sum fun j _ => hasSum_sum fun k _ =>
      hasSum_sum fun l _ => h0 i k j l).mul_left _)

variable [DecidableEq n]

lemma offdiag (A : Matrix n n ℝ) (hp : A.PosDef) (hA : ∀ i j, A i j = A j i)
    (h : ∀ i j, |A i j| ≤ 1) (i j : n) (hij : i ≠ j) : |A i j| < 1 := by
  have q : ∀ t : ℝ, t ^ 2 = 1 → 0 < A i i + 2 * t * A i j + A j j := by
    intro t ht
    have hx : (Pi.single i 1 + Pi.single j t : n → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [hij] at this
    have := hp.dotProduct_mulVec_pos hx
    simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hA j i] at this
    have e : t * (t * A j j) = A j j := by rw [← mul_assoc, ← sq, ht, one_mul]
    linarith [mul_add t (A i j) (t * A j j)]
  have a := q 1 (by norm_num)
  have b := q (-1) (by norm_num)
  have c := (abs_le.1 (h i i)).2
  have d := (abs_le.1 (h j j)).2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

lemma part3 (A : Matrix n n ℝ) (hd : ∀ i, A i i = 1) (p : ℕ) :
    (⁅hadamardPow A (p + 1), J n⁆ : Matrix n n ℝ) = ⁅hadamardPow (A - 1) (p + 1), J n⁆ := by
  have : hadamardPow A (p + 1) = hadamardPow (A - 1) (p + 1) + 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hadamardPow, hd]
    · simp [hadamardPow, hij]
  rw [this, Ring.lie_def, Ring.lie_def, add_mul, mul_add, one_mul, mul_one]
  abel

lemma part4 (A : Matrix n n ℝ) (hA : ∀ i j, A i j = A j i) (ho : ∀ i j, i ≠ j → |A i j| < 1)
    (hpos : ∀ i, 0 < A i i) (i j : n) (hi : A i i = 1) (hj : A j j < 1) :
    ¬ Summable fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2 := by
  intro hs
  have t0 := hs.tendsto_atTop_zero
  have lim : ∀ x : ℝ, |x| < 1 → Filter.Tendsto (fun p : ℕ => x ^ (p + 1)) Filter.atTop (nhds 0) :=
    fun x hx => (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx).comp (Filter.tendsto_add_atTop_nat 1)
  have t1 : Filter.Tendsto (fun p : ℕ => ∑ k, A i k ^ (p + 1)) Filter.atTop
      (nhds (∑ k, if k = i then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simpa [hk] using lim _ (ho i k (Ne.symm hk))
  have t2 : Filter.Tendsto (fun p : ℕ => ∑ k, A j k ^ (p + 1)) Filter.atTop
      (nhds (∑ _k : n, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun k _ => lim _ ?_
    by_cases hk : k = j
    · subst hk; rw [abs_of_pos (hpos k)]; exact hj
    · exact ho j k (Ne.symm hk)
  have t3 := (t1.sub t2).pow 2
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero] at t3
  have := le_of_tendsto_of_tendsto' t3 t0 fun p => by
    have hsy : ∀ a b, hadamardPow A (p + 1) a b = hadamardPow A (p + 1) b a := fun a b => by
      simp only [hadamardPow, Matrix.map_apply, hA a b]
    have e := entry _ hsy i j
    simp only [hadamardPow, Matrix.map_apply] at e
    rw [← e, normsq]
    exact (Finset.single_le_sum (f := fun b => (⁅hadamardPow A (p + 1), J n⁆ : Matrix n n ℝ) i b ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun a => ∑ b, (⁅hadamardPow A (p + 1), J n⁆ : Matrix n n ℝ) a b ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  norm_num at this

end OMA.P_mo_219488_c2

open OMA.P_mo_219488_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_219488_c2.main := by
  intro n _ _ A hp h
  have hA : ∀ i j, A i j = A j i := fun i j => by
    have := hp.isHermitian.apply j i
    simpa using this
  have hpos : ∀ i, 0 < A i i := fun i => hp.diag_pos
  have ho := offdiag A hp hA h
  refine ⟨part1 A hA h, fun hd => part2 A hA fun i j => ?_, fun hd => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [abs_of_pos (hpos i)]; exact hd i
    · exact ho i j hij
  · simp only [part3 A hd]
    refine part2 (A - 1) (fun i j => ?_) fun i j => ?_
    · simp [hA i j, Matrix.one_apply, eq_comm]
    · by_cases hij : i = j
      · subst hij; simp [hd]
      · simpa [hij] using ho i j hij
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact part4 A hA ho hpos i j hi hj
