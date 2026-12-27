import OMAReductions.R_wp_marshall_hall_s_conjecture_R2
import Mathlib

/-!
# Proof of `wp-marshall-hall-s-conjecture.R2.H2`

Given the abc conjecture, for `x ≥ 1` and `0 < |y^2 - x^3| < x^3`, set `A = x^3`, `B = y^2`,
`K = |y^2 - x^3|`, and `g = gcd(A, B)`. Dividing `{min A B, K, max A B}` by `g` yields a
pairwise coprime positive triple summing to `max A B / g`. Its radical divides
`rad(x * |y|) * (K / g) ≤ x * |y| * (K / g) ≤ 2 * x^(5/2) * (K / g)`.
Applying abc at `δ = min (ε / 3) (1 / 10)` yields `K > c * x^(1/2 - ε)`.
Cases `x ≤ 0` and `|y^2 - x^3| ≥ x^3` hold trivially with `c ≤ 1/2`.
-/

private lemma rad_dvd_le {u v : ℕ} (hv : 0 < v) (h : u ∣ v) :
    (∏ p ∈ u.primeFactors, p) ≤ ∏ p ∈ v.primeFactors, p :=
  Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono h hv.ne') fun _ hp _ =>
    (Nat.prime_of_mem_primeFactors hp).one_le

private lemma rad_le_self {u : ℕ} (hu : 0 < u) :
    (∏ p ∈ u.primeFactors, p) ≤ u :=
  Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)

private lemma rad_mul_le (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (∏ p ∈ (u * v).primeFactors, p) ≤ (∏ p ∈ u.primeFactors, p) * (∏ p ∈ v.primeFactors, p) := by
  have hsub : (u * v).primeFactors ⊆ u.primeFactors ∪ v.primeFactors := by
    rw [Nat.primeFactors_mul hu.ne' hv.ne']
  calc (∏ p ∈ (u * v).primeFactors, p)
      ≤ ∏ p ∈ u.primeFactors ∪ v.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun _ hp _ => by
          rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.prime_of_mem_primeFactors h).one_le
    _ ≤ (∏ p ∈ u.primeFactors ∪ v.primeFactors, p) * (∏ p ∈ u.primeFactors ∩ v.primeFactors, p) :=
        Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
    _ = (∏ p ∈ u.primeFactors, p) * (∏ p ∈ v.primeFactors, p) :=
        Finset.prod_union_inter (s₁ := u.primeFactors) (s₂ := v.primeFactors) (f := id)

private lemma rad_pow_eq (u n : ℕ) (hn : 0 < n) :
    (u ^ n).primeFactors = u.primeFactors :=
  Nat.primeFactors_pow u hn.ne'

private lemma pairwise_coprime_triple {a b c : ℕ} (hab : a.Coprime b) (hsum : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime c := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hac
  · exact hab.symm
  · exact (hxy rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (hxy rfl).elim

theorem OMA.solution : OMA.R_wp_marshall_hall_s_conjecture_R2.H2 := by
  intro habc ε hε
  let δ : ℝ := min (ε / 3) (1 / 10)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / 10 := min_le_right _ _
  obtain ⟨K0, hK0⟩ := habc δ hδ
  let C : ℝ := max K0 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ := min (1 / 2) ((4 * C) ^ (-(1 / (1 + δ))))
  have hc_pos : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_C : c ≤ (4 * C) ^ (-(1 / (1 + δ))) := min_le_right _ _
  refine ⟨c, hc_pos, fun x y hne => ?_⟩
  have hdiff_pos : (0 : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    apply abs_pos.mpr
    intro heq
    apply hne
    exact_mod_cast sub_eq_zero.mp heq
  -- Handle x = 0
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : (0 : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 := by
      by_cases hexp : (1 : ℝ) / 2 - ε = 0
      · rw [hexp, Real.rpow_zero]
      · rw [Real.zero_rpow hexp]; norm_num
    have hy1 : (1 : ℤ) ≤ y ^ 2 := by
      have : y ≠ 0 := by intro hy; subst hy; exact hne rfl
      have hpos : 0 < y ^ 2 := sq_pos_of_ne_zero this
      omega
    have hyR : (1 : ℝ) ≤ |(y : ℝ) ^ 2 - (0 : ℝ) ^ 3| := by
      have : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast hy1
      simp only [zero_pow (by decide : 3 ≠ 0), sub_zero]
      rw [abs_of_nonneg (sq_nonneg _)]; exact this
    simp only [Int.cast_zero]
    calc c * |(0 : ℝ)| ^ ((1 : ℝ) / 2 - ε)
        = c * (0 : ℝ) ^ ((1 : ℝ) / 2 - ε) := by rw [abs_zero]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left h0 hc_pos.le
      _ = c := mul_one c
      _ ≤ 1 / 2 := hc_le_half
      _ < 1 := by norm_num
      _ ≤ |(y : ℝ) ^ 2 - (0 : ℝ) ^ 3| := hyR
  -- Now |x| ≥ 1
  have hxabs_ge1 : (1 : ℝ) ≤ |(x : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx0
  -- Handle x < 0
  by_cases hxn : x < 0
  · have hpos : |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| ≥ |(x : ℝ)| := by
      have hxr : (x : ℝ) < 0 := by exact_mod_cast hxn
      have h1 : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ -(x : ℝ) ^ 3 := by
        have : (x : ℝ) ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hxr
        linarith
      rw [show (y : ℝ) ^ 2 - (x : ℝ) ^ 3 = (y : ℝ) ^ 2 + (-(x : ℝ) ^ 3) by ring,
          abs_of_nonneg (by linarith), abs_of_neg hxr]
      have hge1 : 1 ≤ -(x : ℝ) := by linarith [hxabs_ge1, abs_of_neg hxr]
      have hsq1 : 1 ≤ (x : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hpow_le : |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ |(x : ℝ)| := by
      calc |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε)
          ≤ |(x : ℝ)| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxabs_ge1 (by linarith)
        _ = |(x : ℝ)| := Real.rpow_one _
    calc c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε)
        ≤ (1 / 2) * |(x : ℝ)| := by nlinarith [Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hxabs_ge1) ((1 : ℝ) / 2 - ε)]
      _ < |(x : ℝ)| := by linarith
      _ ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := hpos
  -- Now x ≥ 1
  have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hxn) (Ne.symm hx0)
  let xn : ℕ := x.toNat
  let yn : ℕ := y.natAbs
  have hxn_eq : (xn : ℤ) = x := Int.toNat_of_nonneg hxpos.le
  have hxn_pos : 0 < xn := by omega
  have hxnR : (xn : ℝ) = |(x : ℝ)| := by
    have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
    rw [abs_of_pos hxr]; exact_mod_cast hxn_eq
  let A : ℕ := xn ^ 3
  let B : ℕ := yn ^ 2
  let K : ℕ := ((y ^ 2 - x ^ 3).natAbs)
  have hA_pos : 0 < A := pow_pos hxn_pos 3
  have hK_pos : 0 < K := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hKR : (K : ℝ) = |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    have : (K : ℝ) = |(((y ^ 2 - x ^ 3 : ℤ) : ℝ))| := by simp [K, Int.cast_abs]
    simpa using this
  -- Handle K ≥ A (= x^3)
  by_cases hKA : A ≤ K
  · have hAR : (xn : ℝ) ^ 3 ≤ (K : ℝ) := by exact_mod_cast hKA
    have hpow_le : (xn : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (xn : ℝ) ^ 3 := by
      calc (xn : ℝ) ^ ((1 : ℝ) / 2 - ε)
          ≤ (xn : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by rw [hxnR]; exact hxabs_ge1) (by linarith)
        _ = (xn : ℝ) ^ 3 := by exact_mod_cast Real.rpow_natCast (xn : ℝ) 3
    rw [← hxnR, ← hKR]
    have hxp : (0 : ℝ) < (xn : ℝ) ^ 3 := by positivity
    calc c * (xn : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ (1 / 2) * (xn : ℝ) ^ 3 := by nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < xn) ((1 : ℝ) / 2 - ε)]
      _ < (xn : ℝ) ^ 3 := by linarith
      _ ≤ (K : ℝ) := hAR
  -- Now 0 < K < A, so B > 0 and B < 2 * A
  have hK_lt_A : K < A := not_le.mp hKA
  have hB_eq : (B : ℤ) = y ^ 2 := by simp [B, yn, sq_abs]
  have hA_eq : (A : ℤ) = x ^ 3 := by simp [A, hxn_eq]
  have hK_eq_diff : (K : ℤ) = |(B : ℤ) - (A : ℤ)| := by simp [K, hA_eq, hB_eq]
  have hB_pos : 0 < B := by omega
  have hyn_pos : 0 < yn := Nat.pos_of_ne_zero fun h => by simp [B, h] at hB_pos
  have hB_lt : B < 2 * A := by omega
  -- Apply abc to {min A B, K, max A B} / gcd(A, B)
  let g : ℕ := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have hgK : g ∣ K := by
    have hd : (g : ℤ) ∣ (B : ℤ) - (A : ℤ) :=
      Int.dvd_sub (Int.natCast_dvd_natCast.mpr hgB) (Int.natCast_dvd_natCast.mpr hgA)
    have hKeq : K = ((B : ℤ) - (A : ℤ)).natAbs := by simp [K, hA_eq, hB_eq]
    rw [hKeq]
    exact Int.natCast_dvd.mp hd
  let a : ℕ := min A B / g
  let b : ℕ := K / g
  let c' : ℕ := max A B / g
  have hsum_raw : min A B + K = max A B := by omega
  have hsum : a + b = c' := by
    have h1 := Nat.mul_div_cancel' (show g ∣ min A B by
      by_cases h : A ≤ B <;> simp [min_def, h, hgA, hgB])
    have h2 := Nat.mul_div_cancel' hgK
    have h3 := Nat.mul_div_cancel' (show g ∣ max A B by
      by_cases h : A ≤ B <;> simp [max_def, h, hgA, hgB])
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [Nat.mul_add, h1, h2, h3, hsum_raw]
  have ha_pos : 0 < a := by
    apply Nat.div_pos (Nat.le_of_dvd (lt_min hA_pos hB_pos) (by by_cases h : A ≤ B <;> simp [min_def, h, hgA, hgB])) hg_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hK_pos hgK) hg_pos
  have hc'_pos : 0 < c' := by omega
  have hab_cop : a.Coprime b := by
    have hcopAB : (A / g).Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_from : ∀ {x y z : ℕ}, x.Coprime z → x + y = z → x.Coprime y := by
      intro x y z hxz hs
      rw [Nat.coprime_iff_gcd_eq_one] at hxz ⊢
      refine Nat.eq_one_of_dvd_one ?_
      have hd1 : x.gcd y ∣ x := Nat.gcd_dvd_left x y
      have hd2 : x.gcd y ∣ z := hs ▸ dvd_add hd1 (Nat.gcd_dvd_right x y)
      exact hxz ▸ Nat.dvd_gcd hd1 hd2
    by_cases h : A ≤ B
    · have hae : a = A / g := by simp [a, h]
      have hce : c' = B / g := by simp [c', h]
      have hs : A / g + b = B / g := by rwa [hae, hce] at hsum
      rw [hae]
      exact @hcop_from (A / g) b (B / g) hcopAB hs
    · have hae : a = B / g := by simp [a, min_eq_right (le_of_not_ge h)]
      have hce : c' = A / g := by simp [c', max_eq_left (le_of_not_ge h)]
      have hs : B / g + b = A / g := by rwa [hae, hce] at hsum
      rw [hae]
      exact @hcop_from (B / g) b (A / g) hcopAB.symm hs
  have hpair := pairwise_coprime_triple hab_cop hsum
  have habc_lt := hK0 a b c' ha_pos hb_pos hc'_pos hpair hsum
  -- Radical bound: rad(a * b * c') ≤ xn * yn * b
  have hrad_bound : (∏ p ∈ (a * b * c').primeFactors, p) ≤ xn * yn * b := by
    have hdiv_ac : a * c' ∣ A * B := by
      have hm : min A B * max A B = A * B := by by_cases h : A ≤ B <;> simp [min_def, max_def, h, mul_comm]
      have h1 : a * c' ∣ min A B * max A B :=
        mul_dvd_mul (Nat.div_dvd_of_dvd (by by_cases h : A ≤ B <;> simp [min_def, h, hgA, hgB]))
                    (Nat.div_dvd_of_dvd (by by_cases h : A ≤ B <;> simp [max_def, h, hgA, hgB]))
      rwa [hm] at h1
    have hrad_ac : (∏ p ∈ (a * c').primeFactors, p) ≤ xn * yn := by
      calc (∏ p ∈ (a * c').primeFactors, p)
          ≤ ∏ p ∈ (A * B).primeFactors, p := rad_dvd_le (mul_pos hA_pos hB_pos) hdiv_ac
        _ ≤ (∏ p ∈ A.primeFactors, p) * (∏ p ∈ B.primeFactors, p) := rad_mul_le A B hA_pos hB_pos
        _ = (∏ p ∈ xn.primeFactors, p) * (∏ p ∈ yn.primeFactors, p) := by
            rw [show A = xn ^ 3 from rfl, show B = yn ^ 2 from rfl,
                rad_pow_eq xn 3 (by decide), rad_pow_eq yn 2 (by decide)]
        _ ≤ xn * yn := Nat.mul_le_mul (rad_le_self hxn_pos) (rad_le_self hyn_pos)
    calc (∏ p ∈ (a * b * c').primeFactors, p)
        = ∏ p ∈ ((a * c') * b).primeFactors, p := by ring_nf
      _ ≤ (∏ p ∈ (a * c').primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
          rad_mul_le (a * c') b (mul_pos ha_pos hc'_pos) hb_pos
      _ ≤ (xn * yn) * b := Nat.mul_le_mul hrad_ac (rad_le_self hb_pos)
  -- yn ≤ 2 * xn^(3/2)
  have hynR : (yn : ℝ) ≤ 2 * (xn : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsq : (yn : ℝ) ^ 2 ≤ (2 * (xn : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have h1 : (yn : ℝ) ^ 2 ≤ 2 * (xn : ℝ) ^ 3 := by exact_mod_cast hB_lt.le
      rw [mul_pow, ← Real.rpow_natCast ((xn : ℝ) ^ ((3 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ xn)]
      norm_num
      linarith [h1, (by positivity : (0 : ℝ) ≤ (xn : ℝ) ^ 3)]
    nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < xn) ((3 : ℝ) / 2)]
  -- Main inequality chain
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hgR_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hK_div : (b : ℝ) = (K : ℝ) / (g : ℝ) := by
    have : (g : ℝ) * (b : ℝ) = (K : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgK
    field_simp [hgR_pos.ne']; linarith
  have hc'_ge : (xn : ℝ) ^ 3 / (g : ℝ) ≤ (c' : ℝ) := by
    have h1 : (g : ℝ) * (c' : ℝ) = (max A B : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (show g ∣ max A B by by_cases h : A ≤ B <;> simp [max_def, h, hgA, hgB])
    have h2 : (xn : ℝ) ^ 3 ≤ (max A B : ℝ) := by exact_mod_cast le_max_left A B
    rw [div_le_iff₀ hgR_pos]; linarith
  have hradR : ((∏ p ∈ (a * b * c').primeFactors, p : ℕ) : ℝ) ≤
      2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ) / (g : ℝ) := by
    calc ((∏ p ∈ (a * b * c').primeFactors, p : ℕ) : ℝ)
        ≤ (xn : ℝ) * (yn : ℝ) * (b : ℝ) := by exact_mod_cast hrad_bound
      _ ≤ (xn : ℝ) * (2 * (xn : ℝ) ^ ((3 : ℝ) / 2)) * ((K : ℝ) / (g : ℝ)) := by
          rw [hK_div]; gcongr
      _ = 2 * ((xn : ℝ) ^ (1 : ℝ) * (xn : ℝ) ^ ((3 : ℝ) / 2)) * (K : ℝ) / (g : ℝ) := by
          rw [Real.rpow_one]; ring
      _ = 2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ) / (g : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < xn)]; norm_num
  have hstep : (xn : ℝ) ^ 3 / (g : ℝ) <
      C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ) / (g : ℝ)) ^ (1 + δ) := by
    calc (xn : ℝ) ^ 3 / (g : ℝ) ≤ (c' : ℝ) := hc'_ge
      _ < K0 * ((∏ p ∈ (a * b * c').primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := habc_lt
      _ ≤ C * ((∏ p ∈ (a * b * c').primeFactors, p : ℕ) : ℝ) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ) / (g : ℝ)) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hradR (by positivity)) hC_pos.le
  have hg_drop : (g : ℝ) ^ (1 + δ) ≥ (g : ℝ) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (g : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hgR_ge1 (by linarith)
  have hstep2 : (xn : ℝ) ^ 3 <
      C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) := by
    rw [Real.div_rpow (by positivity) hgR_pos.le] at hstep
    have hmul : (xn : ℝ) ^ 3 <
        C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) * ((g : ℝ) / (g : ℝ) ^ (1 + δ)) := by
      have hdiv_lt := (div_lt_iff₀ hgR_pos).mp hstep
      have heq : C * ((2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) / (g : ℝ) ^ (1 + δ)) * (g : ℝ) =
          C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) * ((g : ℝ) / (g : ℝ) ^ (1 + δ)) := by ring
      linarith [hdiv_lt, heq]
    have hfrac : (g : ℝ) / (g : ℝ) ^ (1 + δ) ≤ 1 := (div_le_one (by positivity)).mpr hg_drop
    have hnn : 0 ≤ C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) := by positivity
    calc (xn : ℝ) ^ 3
        < C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) * ((g : ℝ) / (g : ℝ) ^ (1 + δ)) := hmul
      _ ≤ C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) * 1 :=
          mul_le_mul_of_nonneg_left hfrac hnn
      _ = C * (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) := mul_one _
  have h2_le4 : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hbase : (xn : ℝ) ^ ((1 : ℝ) / 2 - 5 * δ / 2) < (4 * C) * (K : ℝ) ^ (1 + δ) := by
    have hsplit : (2 * (xn : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) =
        (2 : ℝ) ^ (1 + δ) * (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ)) * (K : ℝ) ^ (1 + δ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ xn)]
    rw [hsplit] at hstep2
    have h2C : C * (2 : ℝ) ^ (1 + δ) ≤ 4 * C := by nlinarith [h2_le4, hC_pos]
    have hpow_pos : (0 : ℝ) < (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ)) := by positivity
    have hdiv : (xn : ℝ) ^ (3 : ℝ) / (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ)) < (4 * C) * (K : ℝ) ^ (1 + δ) := by
      rw [div_lt_iff₀ hpow_pos]
      have hx3 : (xn : ℝ) ^ (3 : ℝ) = (xn : ℝ) ^ 3 := by simp [Real.rpow_natCast]
      rw [hx3]
      have hpowK : (0 : ℝ) < (K : ℝ) ^ (1 + δ) := by positivity
      calc (xn : ℝ) ^ 3
          < C * ((2 : ℝ) ^ (1 + δ) * (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ)) * (K : ℝ) ^ (1 + δ)) := hstep2
        _ = (C * (2 : ℝ) ^ (1 + δ)) * ((K : ℝ) ^ (1 + δ) * (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ))) := by ring
        _ ≤ (4 * C) * ((K : ℝ) ^ (1 + δ) * (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ))) :=
            mul_le_mul_of_nonneg_right h2C (mul_pos hpowK hpow_pos).le
        _ = (4 * C) * (K : ℝ) ^ (1 + δ) * (xn : ℝ) ^ (((5 : ℝ) / 2) * (1 + δ)) := by ring
    rw [← Real.rpow_sub (by positivity : (0 : ℝ) < xn)] at hdiv
    rwa [show (3 : ℝ) - ((5 : ℝ) / 2) * (1 + δ) = (1 : ℝ) / 2 - 5 * δ / 2 by ring] at hdiv
  -- Raise to 1 / (1 + δ)
  have hexp_ge : (1 : ℝ) / 2 - ε ≤ ((1 : ℝ) / 2 - 5 * δ / 2) / (1 + δ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ)]
    nlinarith
  have hfinal : (xn : ℝ) ^ ((1 : ℝ) / 2 - ε) < (4 * C) ^ (1 / (1 + δ)) * (K : ℝ) := by
    calc (xn : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ (xn : ℝ) ^ (((1 : ℝ) / 2 - 5 * δ / 2) / (1 + δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by rw [hxnR]; exact hxabs_ge1) hexp_ge
      _ = ((xn : ℝ) ^ ((1 : ℝ) / 2 - 5 * δ / 2)) ^ (1 / (1 + δ)) := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ xn), mul_one_div]
      _ < ((4 * C) * (K : ℝ) ^ (1 + δ)) ^ (1 / (1 + δ)) :=
          Real.rpow_lt_rpow (by positivity) hbase (by positivity)
      _ = (4 * C) ^ (1 / (1 + δ)) * (K : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ K),
              mul_one_div_cancel (by positivity : (1 + δ) ≠ 0), Real.rpow_one]
  rw [← hxnR, ← hKR]
  have hcancel : c * (4 * C) ^ (1 / (1 + δ)) ≤ 1 := by
    calc c * (4 * C) ^ (1 / (1 + δ))
        ≤ (4 * C) ^ (-(1 / (1 + δ))) * (4 * C) ^ (1 / (1 + δ)) :=
          mul_le_mul_of_nonneg_right hc_le_C (by positivity)
      _ = (4 * C) ^ (0 : ℝ) := by rw [← Real.rpow_add (by positivity), neg_add_cancel]
      _ = 1 := Real.rpow_zero _
  calc c * (xn : ℝ) ^ ((1 : ℝ) / 2 - ε)
      < c * ((4 * C) ^ (1 / (1 + δ)) * (K : ℝ)) := mul_lt_mul_of_pos_left hfinal hc_pos
    _ = (c * (4 * C) ^ (1 / (1 + δ))) * (K : ℝ) := by ring
    _ ≤ 1 * (K : ℝ) := mul_le_mul_of_nonneg_right hcancel (Nat.cast_nonneg K)
    _ = (K : ℝ) := one_mul _
