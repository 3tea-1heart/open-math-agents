import OMAStatements.S_mo_280031_c2

namespace OMA.P_mo_280031_c2

open OMA.S_mo_280031_c2 Finset

/-- The polar form. -/
def pol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, A i j * (x i * y j + y i * x j)

lemma quad_comb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y z : Fin n → ℤ) (s t : ℤ)
    (h : ∀ i, z i = s * x i + t * y i) :
    quad A z = s ^ 2 * quad A x + s * t * pol A x y + t ^ 2 * quad A y := by
  unfold quad pol
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h i, h j]; simp only [Int.cast_id]; ring

lemma pol_comb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y z : Fin n → ℤ) (s t : ℤ)
    (h : ∀ i, z i = s * x i + t * y i) :
    pol A x z = 2 * s * quad A x + t * pol A x y := by
  unfold quad pol
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h i, h j]; simp only [Int.cast_id]; ring

lemma quad_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (r : ℤ)
    (h : ∀ i, |x i| ≤ r) : |quad A x| ≤ (∑ k, ∑ l, |A k l|) * r ^ 2 := by
  unfold quad
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [Int.cast_id, mul_assoc, abs_mul, abs_mul]
  have hi := h i
  have hj := h j
  have : |x i| * |x j| ≤ r * r := mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)
  nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg (A i j))]

lemma pol_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (M r : ℤ)
    (hx : ∀ i, |x i| ≤ M) (hy : ∀ i, |y i| ≤ r) :
    |pol A x y| ≤ (∑ k, ∑ l, |A k l|) * (2 * M * r) := by
  unfold pol
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |x i| * |y j| ≤ M * r :=
    mul_le_mul (hx i) (hy j) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
  have h2 : |x j| * |y i| ≤ M * r :=
    mul_le_mul (hx j) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx j))
  nlinarith

/-- Simultaneous approximation with a common denominator, by the pigeonhole principle. -/
lemma approx {n : ℕ} (a : Fin n → ℤ) (i0 : Fin n) (M r : ℕ) (hM : 0 < M) (hr : r < M)
    (ha : a i0 = M) (hc : M ^ (n - 1) < M * (r + 1) ^ (n - 1)) :
    ∃ (D : ℤ) (b e : Fin n → ℤ), D ≠ 0 ∧ |D| < M ∧ b i0 = D ∧ (∀ i, |e i| ≤ r) ∧
      ∀ i, (M : ℤ) * b i = D * a i + 1 * e i := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let f : Fin M × ({j // j ≠ i0} → Fin (r + 1)) → ({j // j ≠ i0} → ZMod M) :=
    fun q j => (((q.1 : ℕ) * a j + (q.2 j : ℕ) : ℤ) : ZMod M)
  have hcard : Fintype.card ({j // j ≠ i0} → ZMod M) <
      Fintype.card (Fin M × ({j // j ≠ i0} → Fin (r + 1))) := by
    have : Fintype.card {j // j ≠ i0} = n - 1 := by
      simp [Fintype.card_subtype_compl]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, this]
    exact hc
  obtain ⟨⟨q, k⟩, ⟨q', k'⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hdvd : ∀ j : {j // j ≠ i0}, (M : ℤ) ∣
      ((q : ℕ) - (q' : ℕ) : ℤ) * a j + ((k j : ℕ) - (k' j : ℕ) : ℤ) := by
    intro j
    have h := congrFun heq j
    simp only [f] at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨-c, by linear_combination -hc⟩
  have hq := q.2
  have hq' := q'.2
  have hD : ((q : ℕ) - (q' : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hne
    have h1 : q = q' := Fin.ext (by omega)
    refine Prod.ext h1 (funext fun j => Fin.ext ?_)
    have h2 := hdvd j
    rw [h0, zero_mul, zero_add] at h2
    have h3 := (k j).2
    have h4 := (k' j).2
    have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
    simp only
    omega
  choose c hc' using hdvd
  refine ⟨(q : ℕ) - (q' : ℕ), fun i => if h : i = i0 then (q : ℕ) - (q' : ℕ) else c ⟨i, h⟩,
    fun i => if h : i = i0 then 0 else ((k ⟨i, h⟩ : ℕ) - (k' ⟨i, h⟩ : ℕ)), hD, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> omega
  · simp
  · intro i
    by_cases h : i = i0
    · simp [h]
    · simp only [h, dite_false]
      have h3 := (k ⟨i, h⟩).2
      have h4 := (k' ⟨i, h⟩).2
      rw [abs_le]; constructor <;> omega
  · intro i
    by_cases h : i = i0
    · subst h; simp [ha]; ring
    · simp only [h, dite_false]
      have := hc' ⟨i, h⟩
      simp only at this
      linarith

/-- One descent step. -/
lemma descent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ) (i0 : Fin n) (M : ℕ)
    (hM : 0 < M) (ha : a i0 = M) (hle : ∀ i, |a i| ≤ M) (hz : quad A a = 0)
    (hF : 1 ≤ ∑ k, ∑ l, |A k l|)
    (hbig : (3 * ∑ k, ∑ l, |A k l|) ^ (n - 1) < (M : ℤ) ^ 2) :
    ∃ y : Fin n → ℤ, y ≠ 0 ∧ quad A y = 0 ∧ ∀ i, |y i| < M := by
  obtain ⟨F, hFe⟩ : ∃ F : ℕ, (∑ k, ∑ l, |A k l|) = F := Int.eq_ofNat_of_zero_le (by omega)
  have hQb := quad_bound A
  have hPb := pol_bound A
  rw [hFe] at hF hbig hQb hPb
  have hF' : 1 ≤ F := by exact_mod_cast hF
  have hbig' : (3 * F) ^ (n - 1) < M ^ 2 := by exact_mod_cast hbig
  -- the size of the pigeonhole boxes
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℕ, 3 * F * r ^ 2 < M ^ 2 ∧ M ^ 2 ≤ 3 * F * (r + 1) ^ 2 := by
    have hex : ∃ r : ℕ, M ^ 2 ≤ 3 * F * (r + 1) ^ 2 := ⟨M, by nlinarith⟩
    classical
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; positivity
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      exact lt_of_not_ge this
  have hrM : r < M := by
    by_contra h
    push Not at h
    have : M ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have hcount : M ^ (n - 1) < M * (r + 1) ^ (n - 1) := by
    have h1 : (M ^ 2) ^ (n - 1) ≤ (3 * F * (r + 1) ^ 2) ^ (n - 1) := Nat.pow_le_pow_left hr2 _
    rw [mul_pow] at h1
    have h2 : (M ^ (n - 1)) ^ 2 < (M * (r + 1) ^ (n - 1)) ^ 2 := by
      calc (M ^ (n - 1)) ^ 2 = (M ^ 2) ^ (n - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (3 * F) ^ (n - 1) * ((r + 1) ^ 2) ^ (n - 1) := h1
        _ < M ^ 2 * ((r + 1) ^ 2) ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hbig' (by positivity)
        _ = (M * (r + 1) ^ (n - 1)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  obtain ⟨D, b, e, hD0, hDM, hb0, he, hbe⟩ := approx a i0 M r hM hrM ha hcount
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hrMz : (r : ℤ) < M := by exact_mod_cast hrM
  have hbM : ∀ i, |b i| < M := by
    intro i
    have h1 : (M : ℤ) * |b i| ≤ |D| * M + r := by
      calc (M : ℤ) * |b i| = |(M : ℤ) * b i| := by rw [abs_mul, abs_of_pos hMz]
        _ = |D * a i + e i| := by rw [hbe, one_mul]
        _ ≤ |D * a i| + |e i| := abs_add_le _ _
        _ ≤ |D| * M + r := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _)) (he i)
    by_contra h
    push Not at h
    have h2 : |D| + 1 ≤ |b i| := by omega
    nlinarith
  have hbne : b ≠ 0 := by
    intro h
    apply hD0
    rw [← hb0, h]; rfl
  by_cases hQ : quad A b = 0
  · exact ⟨b, hbne, hQ, hbM⟩
  -- the reflected vector
  have hy : ∀ i, (fun i => quad A b * a i + (-pol A a b) * b i) i
      = quad A b * a i + (-pol A a b) * b i := fun i => rfl
  refine ⟨fun i => quad A b * a i + (-pol A a b) * b i, ?_, ?_, ?_⟩
  · intro h
    have h1 := pol_comb A a b _ _ _ hy
    have h2 : pol A a (fun i => quad A b * a i + (-pol A a b) * b i) = 0 := by
      rw [h]; simp [pol]
    rw [h2, hz] at h1
    have h3 : pol A a b = 0 := by
      have : pol A a b * pol A a b = 0 := by linarith
      exact mul_self_eq_zero.mp this
    have h4 := congrFun h i0
    simp only [h3, ha, Pi.zero_apply, neg_zero, zero_mul, add_zero] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact hQ h5
    · omega
  · rw [quad_comb A a b _ _ _ hy, hz]; ring
  · intro i
    have h1 := quad_comb A a e _ D 1 hbe
    have h2 := pol_comb A a e _ D 1 hbe
    have h3 := quad_comb A b 0 (fun i => (M : ℤ) * b i) M 0 (by intro i; simp)
    have h4 := pol_comb A a b (fun i => (M : ℤ) * b i) 0 M (by intro i; simp)
    rw [hz] at h1 h2
    have h5 : (M : ℤ) ^ 2 * quad A b = D * pol A a e + quad A e := by linarith
    have h6 : (M : ℤ) * pol A a b = pol A a e := by linarith
    have h7 : (M : ℤ) ^ 2 * (quad A b * a i + (-pol A a b) * b i)
        = quad A e * a i - pol A a e * e i := by
      linear_combination a i * h5 - (M : ℤ) * b i * h6 - pol A a e * hbe i
    have h8 := hQb e r he
    have h9 := hPb a e M r hle he
    have h10 : |quad A e * a i - pol A a e * e i| ≤ F * r ^ 2 * M + F * (2 * M * r) * r := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul h8 (hle i) (abs_nonneg _) (by positivity))
        (mul_le_mul h9 (he i) (abs_nonneg _) (by positivity))
    have h11 : (3 : ℤ) * F * r ^ 2 < M ^ 2 := by exact_mod_cast hr1
    have h12 : (M : ℤ) ^ 2 * |quad A b * a i + (-pol A a b) * b i| < M ^ 2 * M := by
      calc (M : ℤ) ^ 2 * |quad A b * a i + (-pol A a b) * b i|
          = |(M : ℤ) ^ 2 * (quad A b * a i + (-pol A a b) * b i)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (M : ℤ) ^ 2)]
        _ ≤ F * r ^ 2 * M + F * (2 * M * r) * r := by rw [h7]; exact h10
        _ = (3 * F * r ^ 2) * M := by ring
        _ < M ^ 2 * M := mul_lt_mul_of_pos_right h11 hMz
    exact lt_of_mul_lt_mul_left h12 (by positivity)

lemma quad_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    quad A (fun i => - x i) = quad A x := by
  simp [quad]

lemma bounded_of_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0)
    (h : HasZero A ℤ) : HasBoundedZero A := by
  classical
  let P : ℕ → Prop := fun M => ∃ x : Fin n → ℤ, x ≠ 0 ∧ quad A x = 0 ∧ ∀ i, |x i| ≤ M
  have hex : ∃ M, P M := by
    obtain ⟨x, hx, hq⟩ := h
    refine ⟨∑ i, (x i).natAbs, x, hx, hq, fun i => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨x, hx, hq, hle⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ P m := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = M at hle hmin
  have hnostep : ¬ ∃ y : Fin n → ℤ, y ≠ 0 ∧ quad A y = 0 ∧ ∀ i, |y i| < M := by
    rintro ⟨y, hy, hqy, hly⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h0 := hly j
    have h1 := abs_nonneg (y j)
    refine hmin (M - 1) (by omega) ⟨y, hy, hqy, fun i => ?_⟩
    have := hly i
    omega
  have hM : 0 < M := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have h0 := hle j
    have h1 : 0 < |x j| := abs_pos.mpr hj
    omega
  obtain ⟨i0, hi0⟩ : ∃ i, |x i| = M := by
    by_contra hcon
    push Not at hcon
    exact hnostep ⟨x, hx, hq, fun i => lt_of_le_of_ne (hle i) (hcon i)⟩
  refine ⟨x, hx, hq, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  have hbig : (3 * ∑ k, ∑ l, |A k l|) ^ (n - 1) < (M : ℤ) ^ 2 := by
    refine hlt.trans_le ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hF : 1 ≤ ∑ k, ∑ l, |A k l| := by
    have hnn : 0 ≤ ∑ k, ∑ l, |A k l| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    rcases hnn.lt_or_eq with h | h
    · omega
    · exfalso
      apply hA
      have h1 : ∀ l, A i0 l = 0 := by
        intro l
        have h2 := (sum_eq_zero_iff_of_nonneg
          (fun k _ => sum_nonneg fun l _ => abs_nonneg (A k l))).mp h.symm i0 (mem_univ _)
        have h3 := (sum_eq_zero_iff_of_nonneg (fun l _ => abs_nonneg (A i0 l))).mp h2 l (mem_univ _)
        exact abs_eq_zero.mp h3
      exact Matrix.det_eq_zero_of_row_eq_zero i0 h1
  apply hnostep
  rcases abs_choice (x i0) with h | h
  · exact descent A x i0 M hM (h ▸ hi0) hle hq hF hbig
  · refine descent A (fun i => - x i) i0 M hM (h ▸ hi0) (fun i => ?_) ?_ hF hbig
    · rw [abs_neg]; exact hle i
    · rw [quad_neg]; exact hq

/-- Siegel's lemma for one equation. -/
lemma linear {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (ha : a ≠ 0) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∑ i, a i * x i = 0 ∧ ∀ i, |x i| ^ (n - 1) ≤ ∑ j, |a j| := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (∑ j, |a j|) = T :=
    Int.eq_ofNat_of_zero_le (sum_nonneg fun _ _ => abs_nonneg _)
  have hT1 : 1 ≤ T := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    have h1 : 0 < |a j| := abs_pos.mpr hj
    have h2 := single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    omega
  obtain ⟨X, hX1, hX2⟩ : ∃ X : ℕ, X ^ (n - 1) ≤ T ∧ T < (X + 1) ^ (n - 1) := by
    have hex : ∃ X : ℕ, T < (X + 1) ^ (n - 1) :=
      ⟨T, (Nat.lt_succ_self T).trans_le (Nat.le_self_pow (by omega) _)⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, zero_pow (by omega)]; omega
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      exact not_lt.mp this
  let f : (Fin n → Fin (X + 1)) → ℤ := fun x => ∑ i, a i * ((x i : ℕ) : ℤ)
  let lo : ℤ := ∑ i, min (a i) 0 * X
  let hi : ℤ := ∑ i, max (a i) 0 * X
  have hhl : hi - lo = T * X := by
    change (∑ i, max (a i) 0 * (X : ℤ)) - ∑ i, min (a i) 0 * (X : ℤ) = T * X
    rw [← sum_sub_distrib, ← hT, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_mul, max_sub_min_eq_abs, zero_sub, abs_neg]
  have hmaps : ∀ x ∈ (univ : Finset (Fin n → Fin (X + 1))), f x ∈ Icc lo hi := by
    intro x _
    rw [mem_Icc]
    constructor
    · refine sum_le_sum fun i _ => ?_
      have h1 : ((x i : ℕ) : ℤ) ≤ X := by have := (x i).2; omega
      have h2 : (0 : ℤ) ≤ ((x i : ℕ) : ℤ) := by omega
      rcases le_total (a i) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · refine sum_le_sum fun i _ => ?_
      have h1 : ((x i : ℕ) : ℤ) ≤ X := by have := (x i).2; omega
      have h2 : (0 : ℤ) ≤ ((x i : ℕ) : ℤ) := by omega
      rcases le_total (a i) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  have hcard : (Icc lo hi).card < (univ : Finset (Fin n → Fin (X + 1))).card := by
    rw [Int.card_Icc, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : hi + 1 - lo = ((T * X + 1 : ℕ) : ℤ) := by push_cast; linarith
    rw [h1, Int.toNat_natCast]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hX2
    rw [pow_succ]
    nlinarith
  obtain ⟨x, -, y, -, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun i => ((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ), ?_, ?_, fun i => ?_⟩
  · intro h
    apply hne
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply] at this
    exact Fin.ext (by omega)
  · simp only [f] at heq
    simp only [mul_sub, sum_sub_distrib]
    linarith
  · rw [hT]
    have h1 := (x i).2
    have h2 := (y i).2
    have h3 : |((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ)| ≤ X := by rw [abs_le]; constructor <;> omega
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 _).trans ?_
    exact_mod_cast hX1

end OMA.P_mo_280031_c2

open OMA.S_mo_280031_c2 OMA.P_mo_280031_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_280031_c2.main := by
  refine ⟨fun n A hA => ?_, fun n a hn ha => ⟨?_, fun h => linear h a ha⟩⟩
  · have key : HasBoundedZero A ↔ HasZero A ℤ :=
      ⟨fun ⟨x, h1, h2, _⟩ => ⟨x, h1, h2⟩, bounded_of_zero A hA⟩
    exact ⟨key, fun HM => key.trans (HM n A hA)⟩
  · rintro ⟨x, hx, h0, -⟩
    by_contra hlt
    obtain rfl : n = 1 := by omega
    rw [Fin.sum_univ_one] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    · exact hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
