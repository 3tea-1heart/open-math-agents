import OMAStatements.S_mo_141322_c2

namespace OMA.P_mo_141322_c2
open OMA.S_mo_141322_c2 Real Set

abbrev Eig (n : ℕ) (a x : ℝ) : Prop := Module.End.HasEigenvalue (Matrix.toLin' (A n a)) x

lemma eig1 (n : ℕ) (a c : ℝ) (u : ℕ → ℝ) (hn : 2 ≤ n) (h0 : u 0 = 0) (h1 : u 1 ≠ 0)
    (hr : ∀ m, u (m + 2) = 2 * c * u (m + 1) - u m)
    (hb : a ^ 2 * u (n + 1) = (1 - a ^ 2) * u (n - 1)) : Eig n a (2 * a ^ 2 * c) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  let v : ℕ → ℝ := fun i => if i = 0 then a * u (N + 2) else u (N + 2 - i)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun i : Fin (N + 2) => v i)
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    have key : (Matrix.toLin' (A (N + 2) a)) (fun i : Fin (N + 2) => v i) i
        = ∑ j ∈ Finset.range (N + 2),
          ((if (i : ℕ) + 1 = j then (if (i : ℕ) = 0 then a else a ^ 2) * v j else 0)
          + (if j + 1 = (i : ℕ) then (if j = 0 then a else a ^ 2) * v j else 0)) := by
      rw [Finset.sum_range, Matrix.toLin'_apply]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A, Matrix.of_apply]
      split_ifs <;> first | omega | simp
    rw [key, Finset.sum_add_distrib, Finset.sum_ite_eq]
    obtain ⟨i, hi⟩ := i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hrN := hr (N + 1)
    simp only [show N + 1 + 2 = N + 2 + 1 by omega, show N + 1 + 1 = N + 2 by omega] at hrN
    simp only [show N + 2 - 1 = N + 1 by omega] at hb
    rcases i with _ | i
    · simp [v]
      rw [hrN] at hb
      linear_combination (-a) * hb
    · have h2 : ∑ j ∈ Finset.range (N + 2),
          (if j + 1 = i + 1 then (if j = 0 then a else a ^ 2) * v j else 0)
          = (if i = 0 then a else a ^ 2) * v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; rw [if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      rw [h2]
      have h3 : (if i = 0 then a else a ^ 2) * v i = a ^ 2 * u (N + 2 - i) := by
        simp only [v]
        split_ifs with h
        · subst h; simp; ring
        · rfl
      rw [h3]
      obtain ⟨M, hM⟩ : ∃ M, N = i + M := ⟨N - i, by omega⟩
      have e1 : N + 2 - i = M + 2 := by omega
      have e2 : v (i + 1) = u (M + 1) := by
        simp only [v]; rw [if_neg (by omega)]; congr 1; omega
      have e3 : (if i + 1 + 1 ∈ Finset.range (N + 2) then
          (if i + 1 = 0 then a else a ^ 2) * v (i + 1 + 1) else 0) = a ^ 2 * u M := by
        rw [if_neg (by omega : ¬ (i + 1 = 0))]
        split_ifs with h
        · simp only [v]; rw [if_neg (by omega)]; congr 2; omega
        · have : M = 0 := by
            rw [Finset.mem_range] at h; omega
          rw [this, h0, mul_zero]
      rw [e3, e1, e2, hr M]; ring
  · intro h
    have := congrFun h ⟨N + 1, by omega⟩
    simp [v] at this
    exact h1 this

lemma eig2 (n : ℕ) (a c : ℝ) (u : ℕ → ℝ) (hn : 2 ≤ n) (h0 : u 0 = 0) (h1 : u 1 ≠ 0)
    (hr : ∀ m, u (m + 2) = 2 * c * u (m + 1) - u m)
    (hb : a ^ 2 * u (n + 1) = (1 - a ^ 2) * u (n - 1)) :
    Eig n a (2 * a ^ 2 * c) ∧ Eig n a (-(2 * a ^ 2 * c)) := by
  refine ⟨eig1 n a c u hn h0 h1 hr hb, ?_⟩
  have := eig1 n a (-c) (fun m => (-1) ^ m * u m) hn (by simp [h0]) (by simpa using h1)
    (fun m => by simp only [hr m]; ring) (by
      obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hb ⊢
      linear_combination (-1) ^ N * hb)
  convert this using 1; ring

lemma eigTrig (n : ℕ) (a φ : ℝ) (hn : 2 ≤ n) (hs : sin φ ≠ 0) (h : TrigEq n a φ) :
    Eig n a (2 * a ^ 2 * cos φ) ∧ Eig n a (-(2 * a ^ 2 * cos φ)) := by
  refine eig2 n a (cos φ) (fun m => sin (m * φ)) hn (by simp) (by simpa using hs) ?_ ?_
  · intro m
    have e1 : ((m + 2 : ℕ) : ℝ) * φ = ((m + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
    have e2 : (m : ℝ) * φ = ((m + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
    simp only [e1, e2, sin_add, sin_sub]; ring
  · simp only [TrigEq] at h
    rw [Nat.cast_sub (by omega)]; push_cast; exact h

lemma eigHyp (n : ℕ) (a t : ℝ) (hn : 2 ≤ n) (hs : 0 < t) (h : HypEq n a t) :
    Eig n a (2 * a ^ 2 * cosh t) ∧ Eig n a (-(2 * a ^ 2 * cosh t)) := by
  refine eig2 n a (cosh t) (fun m => sinh (m * t)) hn (by simp)
    (by simpa using hs.ne') ?_ ?_
  · intro m
    have e1 : ((m + 2 : ℕ) : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
    have e2 : (m : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
    simp only [e1, e2, sinh_add, sinh_sub]; ring
  · simp only [HypEq] at h
    rw [Nat.cast_sub (by omega)]; push_cast; exact h

lemma eigOne (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (h : 2 * n * a ^ 2 = (n : ℝ) - 1) :
    Eig n a (2 * a ^ 2) ∧ Eig n a (-(2 * a ^ 2)) := by
  have := eig2 n a 1 (fun m => m) hn (by simp) (by simp) (fun m => by push_cast; ring) (by
    rw [Nat.cast_sub (by omega)]; push_cast; linear_combination h)
  simpa using this

lemma count (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (lam : ℕ → ℝ) (hl : StrictAntiOn lam (Icc 1 n))
    (he : ∀ k ∈ Icc 1 n, Eig n a (lam k)) :
    {x : ℝ | Eig n a x} = lam '' Icc 1 n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : (A n a).charpoly ≠ 0 := (A n a).charpoly_monic.ne_zero
  have hroot : ∀ x, Eig n a x ↔ x ∈ (A n a).charpoly.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Eig,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  have hsub : (Finset.Icc 1 n).image lam ⊆ (A n a).charpoly.roots.toFinset := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact (hroot _).1 (he k (by simpa using hk))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn (by simpa using hl.injOn)]
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    rw [Matrix.charpoly_natDegree_eq_dim]; simp)
  ext x
  rw [mem_ofPred_eq, hroot, ← heq]
  simp

lemma F_grid (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (k : ℕ) :
    a ^ 2 * sin ((n + 1) * (k * π / n)) - (1 - a ^ 2) * sin ((n - 1) * (k * π / n))
      = (-1) ^ k * sin (k * π / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e1 : ((n : ℝ) + 1) * (k * π / n) = k * π / n + k * π := by field_simp; ring
  have e2 : ((n : ℝ) - 1) * (k * π / n) = k * π - k * π / n := by field_simp
  rw [e1, e2, sin_add_nat_mul_pi, sin_nat_mul_pi_sub]; ring

lemma grid_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : 0 < sin (k * π / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hn0]
  have : (k : ℝ) < n := by exact_mod_cast hkn
  nlinarith [pi_pos]

/-- the intermediate value theorem in the shape used below -/
lemma ivt (f : ℝ → ℝ) (hf : Continuous f) (p q : ℝ) (hpq : p < q) (h : f p * f q < 0) :
    ∃ x ∈ Ioo p q, f x = 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hpq.le hf.continuousOn ⟨h2, h1⟩
  · exact intermediate_value_Ioo hpq.le hf.continuousOn ⟨h1, h2⟩

lemma exMid (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 < k) (hkn : k < n) :
    ∃ θ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n), TrigEq n a θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, hx, hf⟩ := ivt
    (fun θ => a ^ 2 * sin ((n + 1) * θ) - (1 - a ^ 2) * sin ((n - 1) * θ)) (by fun_prop)
    ((j : ℕ) * π / n) ((j + 1 : ℕ) * π / n)
    (by gcongr; simp) (by
      simp only [F_grid n a hn]
      have h1 := grid_pos n j (by omega) (by omega)
      have h2 := grid_pos n (j + 1) (by omega) (by omega)
      have h3 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
      have := mul_pos h1 h2
      calc _ = -((-1 : ℝ) ^ j * (-1) ^ j) * (sin (j * π / n) * sin ((j + 1 : ℕ) * π / n)) := by
            ring
        _ < 0 := by rw [h3]; linarith)
  refine ⟨x, ?_, by simp only [TrigEq]; linarith⟩
  simpa using hx

/-- a function that vanishes at `0` with positive derivative is positive somewhere close -/
lemma near (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d 0) (h0 : f 0 = 0) (hd : 0 < d) (b : ℝ)
    (hb : 0 < b) : ∃ x ∈ Ioo 0 b, 0 < f x := by
  have h := hf.tendsto_slope_zero_right
  have h2 := h.eventually (lt_mem_nhds hd)
  have h3 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨x, hx, hxb⟩ := (h2.and h3).exists
  refine ⟨x, hxb, ?_⟩
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hx
  exact (mul_pos_iff_of_pos_left (inv_pos.2 hxb.1)).1 hx

lemma exTop1 (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (h : (n : ℝ) - 1 < 2 * n * a ^ 2) :
    ∃ θ ∈ Ioo 0 (π / n), TrigEq n a θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : HasDerivAt (fun θ : ℝ => a ^ 2 * sin ((n + 1) * θ) - (1 - a ^ 2) * sin ((n - 1) * θ))
      (2 * n * a ^ 2 - (n - 1)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).const_mul (a ^ 2)
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) - 1)).sin).const_mul (1 - a ^ 2)
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    simp only [id, mul_zero, sin_zero, cos_zero, sinh_zero, cosh_zero]; ring
  obtain ⟨x, hx, hpos⟩ := near _ _ hd (by simp) (by linarith) (π / n) (by positivity)
  obtain ⟨y, hy, hf⟩ := ivt (by fun_prop) x (π / n) hx.2 (f := fun θ : ℝ =>
    a ^ 2 * sin ((n + 1) * θ) - (1 - a ^ 2) * sin ((n - 1) * θ)) (by
      have h1 := F_grid n a hn 1
      have h2 := grid_pos n 1 le_rfl (by omega)
      simp only [Nat.cast_one, one_mul, pow_one] at h1 h2
      simp only [h1]
      nlinarith [mul_pos hpos h2])
  exact ⟨y, ⟨hx.1.trans hy.1, hy.2⟩, by simp only [TrigEq]; linarith⟩

lemma exTop3 (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : a ≠ 0) (h : 2 * n * a ^ 2 < (n : ℝ) - 1) :
    ∃ t, 0 < t ∧ HypEq n a t := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha2 : 0 < a ^ 2 := by positivity
  have hd : HasDerivAt (fun θ : ℝ => (1 - a ^ 2) * sinh ((n - 1) * θ) - a ^ 2 * sinh ((n + 1) * θ))
      ((n - 1) - 2 * n * a ^ 2) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sinh).const_mul (a ^ 2)
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) - 1)).sinh).const_mul (1 - a ^ 2)
    refine HasDerivAt.congr_deriv (h2.sub h1) ?_
    simp only [id, mul_zero, sin_zero, cos_zero, sinh_zero, cosh_zero]; ring
  have hb : 0 < 1 / a ^ 2 := by positivity
  obtain ⟨x, hx, hpos⟩ := near _ _ hd (by simp) (by linarith) (1 / a ^ 2) hb
  obtain ⟨y, hy, hf⟩ := ivt (by fun_prop) x (1 / a ^ 2) hx.2 (f := fun θ : ℝ =>
    (1 - a ^ 2) * sinh ((n - 1) * θ) - a ^ 2 * sinh ((n + 1) * θ)) (by
      apply mul_neg_of_pos_of_neg hpos
      set t := 1 / a ^ 2 with ht
      have e : ((n : ℝ) + 1) * t = (n - 1) * t + 2 * t := by ring
      have hc : t + 1 / 2 ≤ cosh (2 * t) := by
        rw [cosh_eq]
        have := add_one_le_exp (2 * t)
        have := exp_pos (-(2 * t))
        linarith
      have hs1 : 0 < sinh ((n - 1) * t) := sinh_pos_iff.2 (mul_pos (by linarith) hb)
      have hs2 : 0 < sinh (2 * t) := sinh_pos_iff.2 (by linarith)
      have hc1 := cosh_pos ((n - 1) * t)
      have hat : a ^ 2 * t = 1 := by rw [ht]; field_simp
      have h5 : 1 ≤ a ^ 2 * cosh (2 * t) := by nlinarith
      simp only [e, sinh_add]
      have h6 : 0 < a ^ 2 * (cosh ((n - 1) * t) * sinh (2 * t)) := by positivity
      nlinarith [mul_nonneg hs1.le (sub_nonneg.2 h5), mul_pos ha2 hs1])
  exact ⟨y, hx.1.trans hy.1, by simp only [HypEq]; linarith⟩

/-- the largest eigenvalue -/
lemma top (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : a ≠ 0) :
    ∃ L, 2 * a ^ 2 * cos (π / n) < L ∧ Eig n a L ∧ Eig n a (-L) ∧
      ((n : ℝ) - 1 < 2 * n * a ^ 2 → ∃ θ ∈ Ioo 0 (π / n), TrigEq n a θ ∧
        L = 2 * a ^ 2 * cos θ) ∧
      (2 * n * a ^ 2 = (n : ℝ) - 1 → L = 2 * a ^ 2) ∧
      (2 * n * a ^ 2 < (n : ℝ) - 1 → ∃ t, 0 < t ∧ HypEq n a t ∧ L = 2 * a ^ 2 * cosh t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha2 : 0 < 2 * a ^ 2 := by positivity
  have hpn : 0 < π / n := by positivity
  have hpn1 : π / n < π := by
    rw [div_lt_iff₀ hn0]; nlinarith [pi_pos]
  have hc1 : cos (π / n) < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hpn1.le hpn
    simpa using this
  rcases lt_trichotomy ((n : ℝ) - 1) (2 * n * a ^ 2) with h | h | h
  · obtain ⟨θ, hθ, he⟩ := exTop1 n a hn h
    have hs := (sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans hpn1)).ne'
    refine ⟨_, ?_, (eigTrig n a θ hn hs he).1, (eigTrig n a θ hn hs he).2,
      fun _ => ⟨θ, hθ, he, rfl⟩, fun h' => by linarith, fun h' => by linarith⟩
    exact mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi hθ.1.le hpn1.le hθ.2) ha2
  · refine ⟨_, ?_, (eigOne n a hn h.symm).1, (eigOne n a hn h.symm).2, fun h' => by linarith,
      fun _ => rfl, fun h' => by linarith⟩
    nlinarith
  · obtain ⟨t, ht, he⟩ := exTop3 n a hn ha h
    refine ⟨_, ?_, (eigHyp n a t hn ht he).1, (eigHyp n a t hn ht he).2, fun h' => by linarith,
      fun h' => by linarith, fun _ => ⟨t, ht, he, rfl⟩⟩
    have := one_lt_cosh.2 ht.ne'
    exact mul_lt_mul_of_pos_left (by linarith) ha2

end OMA.P_mo_141322_c2
namespace OMA.P_mo_141322_c2
open OMA.S_mo_141322_c2 Real Set

theorem mainProof (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : a ≠ 0) :
    ∃ lam : ℕ → ℝ,
      StrictAntiOn lam (Set.Icc 1 n) ∧
      {x : ℝ | Module.End.HasEigenvalue (Matrix.toLin' (A n a)) x} = lam '' Set.Icc 1 n ∧
      (∀ k : ℕ, 1 < k → k < n → IsTrigValue n a k (lam k)) ∧
      lam n = -lam 1 ∧
      ((n : ℝ) - 1 < 2 * n * a ^ 2 → IsTrigValue n a 1 (lam 1)) ∧
      (2 * n * a ^ 2 = (n : ℝ) - 1 → lam 1 = 2 * a ^ 2) ∧
      (2 * n * a ^ 2 < (n : ℝ) - 1 →
        ∃ t : ℝ, 0 < t ∧ (∀ s : ℝ, 0 < s → (HypEq n a s ↔ s = t)) ∧
          lam 1 = 2 * a ^ 2 * Real.cosh t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha2 : 0 < 2 * a ^ 2 := by positivity
  obtain ⟨L, hL, hE1, hE2, hc1, hc2, hc3⟩ := top n a hn ha
  have hex : ∀ k : ℕ, ∃ θ : ℝ, (1 < k ∧ k < n) →
      θ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n) ∧ TrigEq n a θ := by
    intro k
    by_cases h : 1 < k ∧ k < n
    · obtain ⟨θ, h1, h2⟩ := exMid n a hn k h.1 h.2
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose θ hθ using hex
  let g : ℕ → ℝ := fun k => 2 * a ^ 2 * cos (k * π / n)
  have arg_mem : ∀ k : ℕ, k ≤ n → (k : ℝ) * π / n ∈ Icc 0 π := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0]
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith [pi_pos]
  have hg : ∀ i j : ℕ, i ≤ j → j ≤ n → g j ≤ g i := by
    intro i j hij hj
    refine mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi (arg_mem i (hij.trans hj)).1
      (arg_mem j hj).2 ?_) ha2.le
    gcongr
  have cell : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n),
      φ ∈ Ioo 0 π ∧ g k < 2 * a ^ 2 * cos φ ∧ 2 * a ^ 2 * cos φ < g (k - 1) := by
    intro k hk hkn φ hφ
    have h1 := arg_mem k hkn
    have h2 := arg_mem (k - 1) (by omega)
    have e : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hk]; ring
    refine ⟨⟨?_, hφ.2.trans_le h1.2⟩, ?_, ?_⟩
    · rw [e] at h2; exact h2.1.trans_lt hφ.1
    · refine mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi ?_ h1.2 hφ.2) ha2
      rw [e] at h2; exact h2.1.trans hφ.1.le
    · refine mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi h2.1
        (hφ.2.le.trans h1.2) ?_) ha2
      rw [e]; exact hφ.1
  let lam : ℕ → ℝ := fun k => if k = 1 then L else if k = n then -L else 2 * a ^ 2 * cos (θ k)
  have l1 : lam 1 = L := by simp [lam]
  have ln : lam n = -L := by simp [lam, show n ≠ 1 by omega]
  have lk : ∀ k, 1 < k → k < n → lam k = 2 * a ^ 2 * cos (θ k) := by
    intro k h1 h2; simp [lam, show k ≠ 1 by omega, show k ≠ n by omega]
  have g1 : g 1 < L := by simpa [g] using hL
  have gn : -L < g (n - 1) := by
    have : g (n - 1) = -g 1 := by
      simp only [g]
      have : ((n - 1 : ℕ) : ℝ) * π / n = π - ((1 : ℕ) : ℝ) * π / n := by
        rw [Nat.cast_sub (by omega)]; field_simp
      rw [this, cos_pi_sub]; ring
    rw [this]; linarith
  have H1 : ∀ j, 1 ≤ j → j < n → g j < lam j := by
    intro j h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · rw [l1]; exact g1
    · rw [lk j h1 h2]; exact (cell j h1.le h2.le _ (hθ j ⟨h1, h2⟩).1).2.1
  have H2 : ∀ j, 1 < j → j ≤ n → lam j < g (j - 1) := by
    intro j h1 h2
    rcases h2.eq_or_lt with rfl | h2
    · rw [ln]; exact gn
    · rw [lk j h1 h2]; exact (cell j h1.le h2.le _ (hθ j ⟨h1, h2⟩).1).2.2
  have hanti : StrictAntiOn lam (Icc 1 n) := by
    intro i hi j hj hij
    calc lam j < g (j - 1) := H2 j (hi.1.trans_lt hij) hj.2
      _ ≤ g i := hg i (j - 1) (by omega) (by have := hj.2; omega)
      _ < lam i := H1 i hi.1 (hij.trans_le hj.2)
  have heig : ∀ k ∈ Icc 1 n, Eig n a (lam k) := by
    intro k hk
    rcases hk.1.eq_or_lt with h | h1
    · rw [← h, l1]; exact hE1
    rcases hk.2.eq_or_lt with h | h2
    · rw [h, ln]; exact hE2
    rw [lk k h1 h2]
    have h3 := hθ k ⟨h1, h2⟩
    have h4 := (cell k h1.le h2.le _ h3.1).1
    exact (eigTrig n a _ hn (sin_pos_of_pos_of_lt_pi h4.1 h4.2).ne' h3.2).1
  have hset := count n a hn lam hanti heig
  have huniq : ∀ k, 1 ≤ k → k < n → ∀ φ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n),
      TrigEq n a φ → 2 * a ^ 2 * cos φ = lam k := by
    intro k h1 h2 φ hφ he
    obtain ⟨h4, h5, h6⟩ := cell k h1 h2.le φ hφ
    have : 2 * a ^ 2 * cos φ ∈ lam '' Icc 1 n := by
      rw [← hset]
      exact (eigTrig n a _ hn (sin_pos_of_pos_of_lt_pi h4.1 h4.2).ne' he).1
    obtain ⟨j, hj, hje⟩ := this
    rcases lt_trichotomy j k with h | h | h
    · have := H1 j hj.1 (h.trans h2)
      have := hg j (k - 1) (by omega) (by omega)
      linarith
    · rw [← hje, h]
    · have := H2 j (h1.trans_lt h) hj.2
      have := hg k (j - 1) (by omega) (by have := hj.2; omega)
      linarith
  have htv : ∀ k, 1 ≤ k → k < n → ∀ ψ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n),
      TrigEq n a ψ → IsTrigValue n a k (lam k) := by
    intro k h1 h2 ψ hψ he
    refine ⟨ψ, hψ, fun φ hφ => ⟨fun h => ?_, fun h => h ▸ he⟩, (huniq k h1 h2 ψ hψ he).symm⟩
    have h7 := (huniq k h1 h2 φ hφ h).trans (huniq k h1 h2 ψ hψ he).symm
    have h8 := (cell k h1 h2.le φ hφ).1
    have h9 := (cell k h1 h2.le ψ hψ).1
    exact injOn_cos ⟨h8.1.le, h8.2.le⟩ ⟨h9.1.le, h9.2.le⟩ (mul_left_cancel₀ ha2.ne' h7)
  refine ⟨lam, hanti, hset, fun k h1 h2 => ?_, by rw [ln, l1], fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · exact htv k h1.le h2 _ (hθ k ⟨h1, h2⟩).1 (hθ k ⟨h1, h2⟩).2
  · obtain ⟨ψ, hψ, he, -⟩ := hc1 h
    exact htv 1 le_rfl (by omega) ψ (by simpa using hψ) he
  · rw [l1]; exact hc2 h
  · obtain ⟨t, ht, he, hLt⟩ := hc3 h
    refine ⟨t, ht, fun s hs => ⟨fun h' => ?_, fun h' => h' ▸ he⟩, by rw [l1, hLt]⟩
    have : 2 * a ^ 2 * cosh s ∈ lam '' Icc 1 n := by
      rw [← hset]; exact (eigHyp n a s hn hs h').1
    obtain ⟨j, hj, hje⟩ := this
    rcases hj.1.eq_or_lt with h1 | h1
    · rw [← h1, l1, hLt] at hje
      have := mul_left_cancel₀ ha2.ne' hje
      exact (cosh_strictMonoOn.injOn (mem_Ici.2 ht.le) (mem_Ici.2 hs.le) this).symm
    · have h2 := H2 j h1 hj.2
      have h3 : g (j - 1) ≤ 2 * a ^ 2 := by
        simp only [g]; nlinarith [cos_le_one (((j - 1 : ℕ) : ℝ) * π / n)]
      have h4 := one_lt_cosh.2 hs.ne'
      nlinarith

end OMA.P_mo_141322_c2

theorem OMA.solution : type_of% @OMA.S_mo_141322_c2.main := by
  intro n a hn ha
  exact OMA.P_mo_141322_c2.mainProof n a hn ha
