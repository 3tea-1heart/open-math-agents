import OMAReductions.R_mo_210824_R1

open Polynomial Filter OMA.S_mo_210824 OMA.R_mo_210824_R1

namespace PolynomialRadical

private def R (x : ℕ) := x.primeFactors.prod id

private theorem R_mul (a b : ℕ) : R (a * b) ∣ R a * R b := by
  unfold R
  rw [← Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul]
  exact dvd_mul_left _ _

private theorem R_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : R a ∣ R b :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb)

-- 取 ε = 1/k 并清除分数指数。
private theorem primitive (h : H1) (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → a.Coprime b →
      c ^ k ≤ M * R (a * b * c) ^ (k + 1) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨K, hK, hb⟩ := h (1 / k) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (K ^ k)
  refine ⟨M, ?_⟩
  intro a b c ha hb' hc hs hg
  have hi : (c : ℝ) ≤ K * (R (a * b * c) : ℝ) ^ (1 + 1 / (k : ℝ)) :=
    hb a b c ha hb' hc hs hg
  have ht := pow_le_pow_left₀ (by positivity) hi k
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (1 + 1 / (k : ℝ)) * ↑k = ↑(k + 1 : ℕ) by push_cast; field_simp,
    Real.rpow_natCast] at ht
  exact_mod_cast ht.trans (mul_le_mul_of_nonneg_right hM.le (by positivity))

-- 三个非零整数相加时，绝对值最大的一个等于另两个绝对值之和。
private theorem signs (h : H1) (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      (a + b = c ∨ a + c = b ∨ b + c = a) → a.Coprime b →
      a ^ k ≤ M * R (a * b * c) ^ (k + 1) := by
  obtain ⟨M, hM⟩ := primitive h k hk
  refine ⟨M, ?_⟩
  intro a b c ha hb hc he hp
  rcases he with he | he | he
  · exact (Nat.pow_le_pow_left (show a ≤ c by omega) k).trans (hM a b c ha hb hc he hp)
  · have hp' : a.Coprime c := Nat.coprime_self_add_right.mp (he.symm ▸ hp : a.Coprime (a + c))
    rw [mul_right_comm a b c]
    exact (Nat.pow_le_pow_left (show a ≤ b by omega) k).trans (hM a c b ha hc hb he hp')
  · have hp' : b.Coprime c := Nat.coprime_self_add_right.mp (he.symm ▸ hp.symm : b.Coprime (b + c))
    rw [show a * b * c = b * c * a by ring]
    exact hM b c a hb hc ha he hp'

-- 公因子可由余项 b 全部吸收。
private theorem integral (h : H1) (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      (x + y = z ∨ x + z = y ∨ y + z = x) →
      x ^ k ≤ M * (R x * y * R z) ^ (k + 1) := by
  obtain ⟨M, hM⟩ := signs h k hk
  refine ⟨M, ?_⟩
  intro x y z hx hy hz he
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have gx : g ∣ x := Nat.gcd_dvd_left x y
  have gy : g ∣ y := Nat.gcd_dvd_right x y
  have gz : g ∣ z := by
    rcases he with h' | h' | h'
    · rw [← h']; exact dvd_add gx gy
    · exact (Nat.dvd_add_right gx).mp (h'.symm ▸ gy : g ∣ x + z)
    · exact (Nat.dvd_add_right gy).mp (h'.symm ▸ gx : g ∣ y + z)
  let a := x / g
  let b := y / g
  let c := z / g
  have ax : g * a = x := Nat.mul_div_cancel' gx
  have by' : g * b = y := Nat.mul_div_cancel' gy
  have cz : g * c = z := Nat.mul_div_cancel' gz
  have ha : 0 < a := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at ax; omega
  have hb : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at by'; omega
  have hc : 0 < c := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at cz; omega
  have habc : a + b = c ∨ a + c = b ∨ b + c = a := by
    rw [← ax, ← by', ← cz, ← mul_add, ← mul_add, ← mul_add] at he
    simpa only [mul_right_inj' hg.ne'] using he
  have bound := hM a b c ha hb hc habc (Nat.coprime_div_gcd_div_gcd hg)
  have hrad : R (a * b * c) ≤ R x * b * R z := by
    have dx := R_dvd (show a ∣ x from ⟨g, ax.symm.trans (mul_comm _ _)⟩) hx.ne'
    have dz := R_dvd (show c ∣ z from ⟨g, cz.symm.trans (mul_comm _ _)⟩) hz.ne'
    have hp (n : ℕ) : 0 < R n := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (hp x) hb) (hp z))
    exact (R_mul _ _).trans (mul_dvd_mul ((R_mul _ _).trans
      (mul_dvd_mul dx (Nat.prod_primeFactors_dvd b))) dz)
  calc
    x ^ k = g ^ k * a ^ k := by rw [← mul_pow, ax]
    _ ≤ g ^ (k + 1) * (M * (R x * b * R z) ^ (k + 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hg (by omega))
        (bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad _)))
    _ = M * (R x * y * R z) ^ (k + 1) := by rw [← by', mul_pow, mul_pow]; ring

private theorem linear_coeff (a b : ℤ) (d i : ℕ) (hi : i ≤ d) :
    ((C a * X + C b) ^ d).coeff i = a ^ i * b ^ (d-i) * (d.choose i : ℤ) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_X_pow, hji.symm]
  · simp [Finset.mem_range, Nat.lt_succ_of_le hi]

-- 选择 L 的斜率和截距使 L^d 与 Df 的最高两项相同。可分性排除余项恒为零。
private theorem decompose (f : ℤ[X]) (hd : 2 ≤ f.natDegree) (hs : DistinctRoots f) :
    ∃ (d : ℕ) (D : ℤ) (L B : ℤ[X]), 2 ≤ d ∧ D ≠ 0 ∧ L.natDegree = 1 ∧
      B ≠ 0 ∧ B.natDegree + 2 ≤ d ∧ L ^ d - B = C D * f := by
  let d := f.natDegree
  let a := (d : ℤ) * f.leadingCoeff
  let b := f.coeff (d - 1)
  let L := C a * X + C b
  let D := (d : ℤ) * a ^ (d - 1)
  let B := L ^ d - C D * f
  have hd' : 2 ≤ d := hd
  have hf : f ≠ 0 := fun e => by simp [e] at hd
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have ha : a ≠ 0 := mul_ne_zero hd0 (leadingCoeff_ne_zero.mpr hf)
  have hL : L.natDegree = 1 := natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩
  have hD : D ≠ 0 := mul_ne_zero hd0 (pow_ne_zero _ ha)
  refine ⟨d, D, L, B, hd', hD, hL, ?_, ?_, sub_sub_cancel _ _⟩
  · intro e
    have he : L ^ d = C D * f := sub_eq_zero.mp e
    have hsq : Squarefree ((L.map (Int.castRingHom ℂ)) ^ d) := by
      rw [← Polynomial.map_pow, he, Polynomial.map_mul, map_C]
      have hu : IsUnit (C ((Int.castRingHom ℂ) D) : ℂ[X]) :=
        (isUnit_iff_ne_zero.mpr (show (Int.castRingHom ℂ) D ≠ 0 by simpa using hD)).map C
      exact (Separable.unit_mul hu hs).squarefree
    have hn : (L.map (Int.castRingHom ℂ)).natDegree = 1 := by
      rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective), hL]
    have := hsq.eq_zero_or_one_of_pow_of_not_isUnit
      (not_isUnit_of_natDegree_pos _ (by omega))
    omega
  · have hdeg : B.natDegree ≤ d := (natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_pow, hL, mul_one]) (natDegree_C_mul_le D f))
    have htop : B.coeff d = 0 := by
      dsimp only [B, L]
      rw [coeff_sub, linear_coeff a b d d le_rfl, coeff_C_mul, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, mul_one, mul_one, sub_eq_zero]
      change a ^ d = (d : ℤ) * a ^ (d - 1) * f.leadingCoeff
      calc
        a ^ d = a ^ (d - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = _ := by dsimp only [a]; ring
    have hnext : B.coeff (d - 1) = 0 := by
      dsimp only [B, L]
      rw [coeff_sub, linear_coeff a b d (d - 1) (by omega), coeff_C_mul,
        Nat.choose_symm (show 1 ≤ d by omega), show d - (d - 1) = 1 by omega,
        Nat.choose_one_right, pow_one]
      dsimp only [D, b]
      ring
    have := natDegree_le_pred (natDegree_le_pred hdeg htop) hnext
    omega

-- 对单个取值应用整数版 abc，线性幂的根基只需计入一次。
private theorem values (h : H1) (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ (d : ℕ) (l b D v : ℤ), 2 ≤ d → l ≠ 0 → b ≠ 0 → D ≠ 0 → v ≠ 0 →
      l ^ d - b = D * v →
      (l.natAbs ^ d) ^ k ≤ M * (l.natAbs * b.natAbs * D.natAbs) ^ (k+1) * rad v ^ (k+1) := by
  obtain ⟨M, hM⟩ := integral h k hk
  refine ⟨M, ?_⟩
  intro d l b D v hd hl hb hD hv he
  have hDv := mul_ne_zero hD hv
  have hsign : (l ^ d).natAbs + b.natAbs = (D * v).natAbs ∨
      (l ^ d).natAbs + (D * v).natAbs = b.natAbs ∨
      b.natAbs + (D * v).natAbs = (l ^ d).natAbs := by omega
  have ht := hM _ _ _ (Int.natAbs_pos.mpr (pow_ne_zero _ hl)) (Int.natAbs_pos.mpr hb)
    (Int.natAbs_pos.mpr hDv) hsign
  rw [Int.natAbs_pow, Int.natAbs_mul] at ht
  have h₁ : R (l.natAbs ^ d) ≤ l.natAbs := by
    unfold R
    rw [Nat.primeFactors_pow _ (by omega)]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hl) (Nat.prod_primeFactors_dvd _)
  have h₂ : R (D.natAbs * v.natAbs) ≤ D.natAbs * rad v := by
    have hr : 0 < rad v := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hD) hr)
      ((R_mul _ _).trans (mul_dvd_mul (Nat.prod_primeFactors_dvd _) (dvd_refl _)))
  rw [mul_assoc M, ← mul_pow, mul_assoc (l.natAbs * b.natAbs)]
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂) _))

-- 取 k=d+1，此时左端次数 d(d+1) 比右端不含根基的部分至少大二。
private theorem power_bound (h : H1) (f : ℤ[X]) (d : ℕ) (D : ℤ) (L B : ℤ[X])
    (hd : 2 ≤ d) (hD : D ≠ 0) (hL : L.natDegree = 1)
    (hB : B ≠ 0) (hb : B.natDegree + 2 ≤ d) (he : L ^ d - B = C D * f) :
    ∀ᶠ n : ℤ in cofinite, f.eval n ≠ 0 → n.natAbs ≤ rad (f.eval n) ^ (d+2) := by
  obtain ⟨M, hM⟩ := values h (d+1) (by omega)
  let P := (L ^ d) ^ (d+1)
  let Q := C (M : ℤ) * (L * B * C D) ^ (d+2) * X
  have hdeg : Q.natDegree < P.natDegree := by
    have hbase : (L * B * C D).natDegree + 1 ≤ d := by
      have h₁ := natDegree_mul_le (p := L * B) (q := C D)
      have h₂ := natDegree_mul_le (p := L) (q := B)
      rw [natDegree_C] at h₁
      omega
    dsimp only [Q, P]
    apply lt_of_le_of_lt natDegree_mul_le
    apply lt_of_le_of_lt (Nat.add_le_add_right (natDegree_C_mul_le _ _) _)
    rw [natDegree_X, natDegree_pow, natDegree_pow, natDegree_pow, hL, mul_one]
    nlinarith [Nat.mul_le_mul_left (d + 2) hbase]
  have hdeg' : Q.degree < P.degree := lt_of_not_ge fun e =>
    (not_le_of_gt hdeg) (natDegree_le_natDegree e)
  have ev : ∀ᶠ n : ℤ in cofinite, |Q.eval n| < |P.eval n| := by
    rw [eventually_cofinite]
    simpa only [not_lt] using finite_abs_eval_le_of_degree_lt hdeg'
  have hL' : L ≠ 0 := by intro e; simp [e] at hL
  filter_upwards [ev, eventually_cofinite_not_isRoot hB, eventually_cofinite_not_isRoot hL']
    with n hn hnB hnL
  intro hf
  have he' := congrArg (eval n) he
  simp only [eval_sub, eval_pow, eval_mul, eval_C] at he'
  have bound := hM d (L.eval n) (B.eval n) D (f.eval n) hd hnL hnB hD hf he'
  have hj : (Q.eval n).natAbs < (P.eval n).natAbs := by
    exact_mod_cast (show ((Q.eval n).natAbs : ℤ) < ((P.eval n).natAbs : ℤ) by
      simpa only [Int.natCast_natAbs] using hn)
  simp only [P, Q, eval_mul, eval_C, eval_X, eval_pow, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast] at hj
  exact le_of_not_gt (fun e => (not_lt_of_ge
    ((Nat.mul_le_mul_left _ e.le) : M * ((L.eval n).natAbs * (B.eval n).natAbs * D.natAbs) ^
      (d+2) * rad (f.eval n) ^ (d+2) ≤ _)) (hj.trans_le bound))

private theorem log_bound (k : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, Real.exp ((logStar 2 x) ^ 2) ^ k ≤ x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
    (inv_pos.mpr hk')
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually h,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
      with x hx hl h₁ h₂
  change 1 ≤ Real.log (Real.log x) at h₂
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (Real.log x))), abs_of_nonneg (zero_le_one.trans h₁)] at hl
  rw [logStar, logStar, logStar, max_eq_right h₁, max_eq_right h₂, ← Real.exp_nat_mul,
    ← Real.le_log_iff_exp_le hx]
  exact (le_inv_mul_iff₀ hk').mp hl

private theorem combine (h : H1) (f : ℤ[X]) (d : ℕ) (D : ℤ) (L B : ℤ[X])
    (hd : 2 ≤ d) (hD : D ≠ 0) (hL : L.natDegree = 1)
    (hB : B ≠ 0) (hb : B.natDegree + 2 ≤ d) (he : L ^ d - B = C D * f) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → f.eval n ≠ 0 →
      Real.exp ((logStar 2 n.natAbs) ^ 2) ≤ (rad (f.eval n) : ℝ) := by
  have hfin := eventually_cofinite.mp (power_bound h f d D L B hd hD hL hB hb he)
  obtain ⟨A, hA⟩ := (hfin.image Int.natAbs).bddAbove
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (log_bound (d+2) (by omega)))
  refine ⟨max (A+1) T, ?_⟩
  intro n hn hf
  have hp : f.eval n ≠ 0 → n.natAbs ≤ rad (f.eval n) ^ (d+2) := by
    by_contra bad
    have : n.natAbs ≤ A := hA (Set.mem_image_of_mem Int.natAbs bad)
    omega
  apply le_of_pow_le_pow_left₀ (show d + 2 ≠ 0 by omega) (by positivity)
  exact (hT n.natAbs (by omega)).trans (by exact_mod_cast hp hf)

end PolynomialRadical

open PolynomialRadical in
theorem OMA.solution : OMA.R_mo_210824_R1.H2 := by
  intro h f hf
  have general (hd : 2 ≤ f.natDegree) (hs : DistinctRoots f) :
      ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → f.eval n ≠ 0 →
        Real.exp ((logStar 2 n.natAbs) ^ 2) ≤ (rad (f.eval n) : ℝ) := by
    obtain ⟨d, D, L, B, hd', hD, hL, hB, hb, he⟩ := decompose f hd hs
    exact combine h f d D L B hd' hD hL hB hb he
  rcases hf with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨a, b, c, ha, hc, e⟩
  · exact general hd hs
  · exact general (by omega) hs
  · subst f
    refine combine h _ 3 1 (C a * X + C b) (C (-c)) (by decide) one_ne_zero
      (natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩) (by rw [Ne, C_eq_zero]; exact neg_ne_zero.mpr hc) (by simp) ?_
    simp
