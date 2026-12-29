import OMAStatements.S_mo_433468

open OMA.S_mo_433468 Matrix Finset Real intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_433468.main := by
  refine (fun p1 => ⟨p1, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩) ?_
  · intro p q hp hq x y hxy ν r g
    have hp' : (0 : ℝ) < p := by positivity
    have hq' : (0 : ℝ) < q := by positivity
    have ds {n} (z : Fin n → ℝ) : dot z z = normSq z := by simp [dot, normSq, sq]
    let t := normSq x / p
    have hX : normSq x = p * t := by simp only [t]; field_simp
    have hY : normSq y = q * t := by have := hxy.1; simp only [t]; field_simp; linarith
    have ht : 0 < t := by nlinarith [hxy.2]
    have hg2 : g ^ 2 = p * q * (p + q) * t := by
      dsimp [g, lawsonDen]; rw [sq_sqrt (by rw [hX, hY]; positivity), hX, hY]; ring
    have hr2 : r ^ 2 = (p + q) * t := by
      dsimp [r]; rw [sq_sqrt (by rw [hX, hY]; positivity), hX, hY]; ring
    have hg : 0 < g := by dsimp [g, lawsonDen]; rw [hX, hY]; positivity
    have hr : 0 < r := by dsimp [r]; rw [hX, hY]; positivity
    have hgr : g = √(p * q) * r := by
      rw [← sqrt_sq hg.le, ← sqrt_sq hr.le, ← sqrt_mul (by positivity), hg2, hr2]; congr 1; ring
    have hdiv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : g = √(a * b) * r) : b / g = √(b / a) / r := by
      rw [div_eq_div_iff hg.ne' hr.ne', h, ← mul_assoc, ← sqrt_mul (by positivity)]
      congr 1; rw [show b / a * (a * b) = b ^ 2 by field_simp, sqrt_sq hb.le]
    have hns {n} (c : ℝ) (z : Fin n → ℝ) : normSq (fun i => c * z i) = c ^ 2 * normSq z := by
      simp [normSq, mul_sum, mul_pow]
    have dsm {n} (c : ℝ) (z u : Fin n → ℝ) : dot (fun i => c * z i) u = c * dot z u := by
      simp [dot, mul_sum, mul_assoc]
    have htg {u w} (h : isTangentLawson x u y w) : dot y w = q * dot x u / p := by
      unfold isTangentLawson at h; field_simp; linarith
    have hν1 : ν.1 = fun i => q / g * x i := by ext i; simp [ν, lawsonNormal, g]; ring
    have hν2 : ν.2 = fun i => -p / g * y i := by ext i; simp [ν, lawsonNormal, g]; ring
    have hn1 : normSq ν.1 = q / (p + q) := by rw [hν1, hns, hX, div_pow, hg2]; field_simp
    have hn2 : normSq ν.2 = p / (p + q) := by rw [hν2, hns, hY, div_pow, hg2]; field_simp
    have hn : normSq ν.1 + normSq ν.2 = 1 := by rw [hn1, hn2]; field_simp; ring
    have hD u w (h : isTangentLawson x u y w) : lawsonDNormal x u y w =
        (fun i => q / g * u i + -(q / g * (dot x u / (p * t))) * x i,
         fun j => -p / g * w j + p / g * (dot x u / (p * t)) * y j) := by
      have hk : ((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) / g ^ 3 = 1 / g * (dot x u / (p * t)) := by
        rw [show g ^ 3 = g ^ 2 * g by ring, hg2, htg h]; field_simp; ring
      refine Prod.ext ?_ ?_ <;> (ext; dsimp [lawsonDNormal]; rw [show lawsonDen x y = g from rfl, hk]; ring)
    refine ⟨hn, hgr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (∑ i : Fin (p + 1), (q / g - q ^ 3 / g ^ 3 * x i ^ 2)) +
          ∑ j : Fin (q + 1), (-p / g + p ^ 3 / g ^ 3 * y j ^ 2) = 0 := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
        change _ - _ * normSq x + (_ + _ * normSq y) = 0
        rw [hX, hY, show g ^ 3 = g ^ 2 * g by ring, hg2]; simp; field_simp; ring
      convert this using 2 <;> refine sum_congr rfl fun i _ => ?_ <;>
        (simp [lawsonDNormal, dot, g, Pi.single_apply]; ring)
    · rw [hD x y (by simp [isTangentLawson, ds, hX, hY]; ring), ds, hX]
      refine Prod.ext ?_ ?_ <;> (ext; simp; field_simp; ring)
    · intro u hu
      rw [hD u 0 (by simp [isTangentLawson, hu]; simp [dot]), hu, hdiv p q hp' hq' hgr]
      refine Prod.ext ?_ ?_ <;> (ext; simp)
    · intro w hw
      rw [hD 0 w (by simp [isTangentLawson, hw]; simp [dot]), show dot x 0 = 0 by simp [dot],
        neg_div, hdiv q p hq' hp' (by rw [mul_comm (q : ℝ)]; exact hgr)]
      refine Prod.ext ?_ ?_ <;> (ext; simp; try ring)
    · intro u w h
      have dlin {n} (c a b : ℝ) (z u : Fin n → ℝ) :
          dot (fun i => c * z i) (fun i => a * u i + b * z i) = c * a * dot z u + c * b * normSq z := by
        simp only [normSq, dot, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [hD u w h, hν1, hν2, dlin, dlin, hX, hY, htg h]; field_simp; ring
    · intro e he
      have hen k : dot ν.1 (e k).1 + dot ν.2 (e k).2 = 0 := by
        rw [hν1, hν2, dsm, dsm, htg (he.1 k)]; field_simp; ring
      let M : Matrix (Fin (p + q + 1) ⊕ Unit) (Fin (p + 1) ⊕ Fin (q + 1)) ℝ :=
        of (Sum.elim (fun k => Sum.elim (e k).1 (e k).2) (fun _ => Sum.elim ν.1 ν.2))
      have h1 : M * Mᵀ = 1 := by
        ext (k | _) (l | _)
        · simpa [M, mul_apply, one_apply, dot] using he.2 k l
        · simpa [M, mul_apply, one_apply, dot, mul_comm] using hen k
        · simpa [M, mul_apply, one_apply, dot] using hen l
        · simpa [M, mul_apply, one_apply, normSq, sq] using hn
      have h2 : Mᵀ * M = 1 := (mul_eq_one_comm_of_card_eq _ _ _ (by simp; omega)).mp h1
      have h3 a b : ∑ k, (dot (e k).1 a + dot (e k).2 b) ^ 2 =
          normSq a + normSq b - (dot ν.1 a + dot ν.2 b) ^ 2 := by
        let v := Sum.elim a b
        have h : M.mulVec v ⬝ᵥ M.mulVec v = v ⬝ᵥ v := by
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
        simp only [v, dotProduct, mulVec, Fintype.sum_sum_type, M, of_apply, Sum.elim_inl,
          Sum.elim_inr, univ_unique, sum_singleton] at h
        simp only [dot, normSq, sq]; linarith
      have s1 : ∑ k, normSq (e k).1 = p + 1 - q / (p + q) := by
        rw [← hn1]; simp only [normSq]; rw [sum_comm]
        simp [show ∀ i, ∑ k, (e k).1 i ^ 2 = 1 - ν.1 i ^ 2 from fun i => by
          simpa [dot, normSq, Pi.single_apply] using h3 (Pi.single i 1) 0]
      have s2 : ∑ k, normSq (e k).2 = q + 1 - p / (p + q) := by
        rw [← hn2]; simp only [normSq]; rw [sum_comm]
        simp [show ∀ i, ∑ k, (e k).2 i ^ 2 = 1 - ν.2 i ^ 2 from fun i => by
          simpa [dot, normSq, Pi.single_apply] using h3 0 (Pi.single i 1)]
      have s3 := h3 x y
      rw [show dot ν.1 x + dot ν.2 y = 0 by rw [hν1, hν2, dsm, dsm, ds, ds, hX, hY]; ring, hX, hY] at s3
      have ncomb {n} (A B : ℝ) (u z : Fin n → ℝ) :
          normSq (fun i => A * u i + B * z i) = A ^ 2 * normSq u + 2 * A * B * dot z u + B ^ 2 * normSq z := by
        simp only [normSq, dot, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      have dc {n} (u v : Fin n → ℝ) : dot u v = dot v u := by simp [dot, mul_comm]
      trans ∑ k, (q ^ 2 / g ^ 2 * normSq (e k).1 + p ^ 2 / g ^ 2 * normSq (e k).2 -
        p * q / ((p + q) * t) / g ^ 2 * (dot (e k).1 x + dot (e k).2 y) ^ 2)
      · refine sum_congr rfl fun k _ => ?_
        rw [hD _ _ (he.1 k), ncomb, ncomb, dc (e k).1, dc (e k).2, htg (he.1 k), hX, hY]
        field_simp; ring
      · simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, s1, s2, s3, hr2, hg2]
        field_simp; ring
  · intro p q hp hq; constructor <;> intro h
    · by_contra hc
      nlinarith [show (p : ℝ) + q ≤ 5 by exact_mod_cast (by omega : p + q ≤ 5),
        show (2 : ℝ) ≤ p + q by exact_mod_cast (by omega : 2 ≤ p + q)]
    · nlinarith [show (6 : ℝ) ≤ p + q by exact_mod_cast h]
  · intro m hm a b φ ha hab hφ h0 h1
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    let F r := 2 * (((n + 1 : ℕ) : ℝ) * r ^ n * φ r ^ 2 + r ^ (n + 1) * (2 * φ r * deriv φ r))
    have hc := hφ.continuous; have hd := hφ.continuous_deriv le_rfl
    have hF : Continuous F := by fun_prop
    have hI : ∫ r in a..b, F r = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun r => 2 * (r ^ (n + 1) * φ r ^ 2))
        (fun r _ => (((hasDerivAt_pow (n + 1) r).mul ((hφ.differentiable (by norm_num) r).hasDerivAt.pow 2)).const_mul 2).congr_deriv (by simp [F]))
        (hF.intervalIntegrable _ _)]; simp [h0, h1]
    have hle : ∫ r in a..b, (-F r) ≤
        ∫ r in a..b, ((deriv φ r) ^ 2 - ((n + 2 : ℕ) : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ (n + 2) := by
      refine integral_mono_on hab.le (hF.neg.intervalIntegrable _ _) (ContinuousOn.intervalIntegrable ?_) ?_
      · rw [Set.uIcc_of_le hab.le]
        have : ∀ r ∈ Set.Icc a b, r ^ 2 ≠ 0 := fun r hr => pow_ne_zero _ (ha.trans_le hr.1).ne'
        fun_prop (disch := assumption)
      · intro r hr
        have hr0 : 0 < r := ha.trans_le hr.1
        have hn : (0 : ℝ) ≤ (n : ℝ) - 4 := by
          linarith [show (4 : ℝ) ≤ n by exact_mod_cast (by omega : 4 ≤ n)]
        have hsq : 0 ≤ r ^ n * ((r * deriv φ r + 2 * φ r) ^ 2 + (n - 4) * φ r ^ 2) := by positivity
        have : ((deriv φ r) ^ 2 - ((n + 2 : ℕ) : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ (n + 2) + F r
            = r ^ n * ((r * deriv φ r + 2 * φ r) ^ 2 + (n - 4) * φ r ^ 2) := by
          simp only [F]; push_cast; field_simp; ring
        linarith
    rw [integral_neg, hI] at hle; simpa using hle
  · intro x y h
    obtain ⟨h1, -, h3, -, -, -, -, h8⟩ := p1 3 3 (by norm_num) (by norm_num) x y h
    exact ⟨by simpa using h1, by simpa using h3, fun e he => (h8 e he).trans (by norm_num)⟩
  · exact Set.infinite_of_injective_forall_mem (f := fun z : ℝ => (0, 0, z))
      (fun _ _ h => by simpa using h) (fun _ => by simp)
  · intro r z hr L
    have H (c : ℝ) (k : ℤ) (hk : (k : ℝ) ^ 2 + 5 * k + 6 = 0) :
        deriv (fun s => deriv (fun t => c * t ^ k) s) r +
        6 / r * deriv (fun t => c * t ^ k) r + 6 / r ^ 2 * (c * r ^ k) = 0 := by
      rw [show (fun s => deriv (fun t : ℝ => c * t ^ k) s) = fun s => (c * k) * s ^ (k - 1) by ext s; simp; ring]
      simp [zpow_sub₀ hr.ne']; field_simp; linear_combination c * r ^ k * hk
    exact ⟨by simpa [L] using H 1 (-2) (by norm_num), by simpa [L] using H 1 (-3) (by norm_num),
      by simpa [L] using H z (-2) (by norm_num), by simpa [L] using H z (-3) (by norm_num)⟩
  · intro r u ur uz urr urz uzz hr
    let W ε := √(1 + (ε * ur) ^ 2 + (ε * uz) ^ 2)
    let s ε := r ^ 2 - (ε * u) ^ 2
    have hW : Continuous W := by simp only [W]; fun_prop
    have hs : Continuous s := by simp only [s]; fun_prop
    have hW0 ε : W ε ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    let F ε := 6 * s ε ^ 2 * (r * ur - ε * u * (ε * ur ^ 2 + ε * uz ^ 2)) / W ε +
      s ε ^ 3 * ((urr + uzz) * W ε ^ 2 - ε ^ 2 * (ur ^ 2 * urr + 2 * ur * uz * urz + uz ^ 2 * uzz)) / W ε ^ 3 +
      6 * s ε ^ 2 * u * W ε
    have hF : Continuous F := by
      simp only [F]; fun_prop (disch := intro ε; first | exact hW0 ε | exact pow_ne_zero _ (hW0 ε))
    have hE : (fun ε => cylEL r (ε * u) (ε * ur) (ε * uz) (ε * urr) (ε * urz) (ε * uzz)) = fun ε => ε * F ε := by
      ext ε; simp only [cylEL, F]; change _ / W ε + _ * (_ * W ε ^ 2 - _) / W ε ^ 3 + _ * W ε = _; ring
    rw [hE, show r ^ 6 * (urr + 6 / r * ur + uzz + 6 / r ^ 2 * u) = F 0 by simp [F, W, s]; field_simp; ring,
      hasDerivAt_iff_tendsto_slope_zero]
    exact ((hF.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : ε ≠ 0) => by simp [smul_eq_mul]; field_simp)
