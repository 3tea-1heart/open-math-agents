import OMAStatements.S_mo_394858_c2

namespace OMA.P_mo_394858_c2
open OMA.S_mo_394858_c2

/-- The forms `q` and `q a_i - p_i`. -/
noncomputable def forms {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  Fin.cons (Fin.cons 1 0) (fun i => Fin.cons (a i : ℂ) (-Pi.single i 1))

lemma forms_indep {n : ℕ} (a : Fin n → ℝ) : LinearIndependent ℂ (forms a) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hs : ∀ j : Fin n, g j.succ = 0 := by
    intro j
    have h := congrFun hg j.succ
    simp [forms, Fin.sum_univ_succ, Finset.sum_apply, Pi.single_apply] at h
    exact h
  have h0 : g 0 = 0 := by
    have h := congrFun hg 0
    simp [forms, Fin.sum_univ_succ, Finset.sum_apply, hs] at h
    exact h
  intro i
  refine Fin.cases h0 hs i

lemma forms_alg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, IsAlgebraic ℚ (a i)) (i j : Fin (n + 1)) :
    IsAlgebraic ℚ (forms a i j) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [forms] using isAlgebraic_one
    · simpa [forms] using isAlgebraic_zero
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [forms] using (ha i).algebraMap (A := ℂ)
    · by_cases h : j = i
      · subst h
        simpa [forms] using (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
      · simpa [forms, Pi.single_apply, h] using isAlgebraic_zero

lemma forms_prod {n : ℕ} (a : Fin n → ℝ) (q : ℕ) (p : Fin n → ℤ) :
    ‖∏ i, ∑ j, forms a i j * (((Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) j : ℤ) : ℂ)‖
      = q * ∏ i, |q * a i - p i| := by
  have h : ∀ i : Fin n, (a i : ℂ) * q - p i = ((q * a i - p i : ℝ) : ℂ) := by
    intro i; push_cast; ring
  rw [Fin.prod_univ_succ, norm_mul, norm_prod]
  congr 1
  · simp [forms, Fin.sum_univ_succ]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h i]
    simp [forms, Fin.sum_univ_succ, Pi.single_apply, sub_eq_add_neg]

/-- On a proper rational subspace, `q` is bounded. -/
lemma bound_of_subspace {n : ℕ} (a : Fin n → ℝ)
    (hind : LinearIndependent ℚ (Fin.cons 1 a : Fin (n + 1) → ℝ))
    (T : Submodule ℚ (Fin (n + 1) → ℚ)) (hT : T ≠ ⊤) :
    ∃ B : ℝ, ∀ (q : ℕ) (p : Fin n → ℤ), (∀ i, |q * a i - p i| ≤ 1) →
      (fun j => (((Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) j : ℤ) : ℚ)) ∈ T → (q : ℝ) ≤ B := by
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top T (lt_top_iff_ne_top.2 hT)
  set c : Fin (n + 1) → ℚ := fun i => f (Pi.single i 1) with hc
  have hfc : ∀ x, f x = ∑ i, x i * c i := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, hc]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  set θ : ℝ := c 0 + ∑ i : Fin n, (c i.succ : ℝ) * a i with hθ
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [Fintype.linearIndependent_iff] at hind
    have hz := hind c (by
      rw [Fin.sum_univ_succ]
      simpa [Rat.smul_def] using h)
    apply hf0
    ext i
    simpa [hc] using hz i
  refine ⟨(∑ i : Fin n, |(c i.succ : ℝ)|) / |θ|, fun q p hp hmem => ?_⟩
  have h0 := hf hmem
  rw [LinearMap.mem_ker, hfc, Fin.sum_univ_succ] at h0
  simp only [Fin.cons_zero, Fin.cons_succ] at h0
  have h1 : (q : ℝ) * c 0 + ∑ i : Fin n, (p i : ℝ) * c i.succ = 0 := by exact_mod_cast h0
  have h2 : (q : ℝ) * θ = ∑ i : Fin n, (c i.succ : ℝ) * (q * a i - p i) := by
    have : ∑ i : Fin n, (c i.succ : ℝ) * (q * a i - p i)
        = q * ∑ i : Fin n, (c i.succ : ℝ) * a i - ∑ i : Fin n, (p i : ℝ) * c i.succ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hθ]; linarith
  rw [le_div_iff₀ (abs_pos.2 hθ0)]
  calc (q : ℝ) * |θ| = |(q : ℝ) * θ| := by rw [abs_mul, Nat.abs_cast]
    _ ≤ ∑ i : Fin n, |(c i.succ : ℝ) * (q * a i - p i)| := by
        rw [h2]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hp i)

end OMA.P_mo_394858_c2

open OMA.S_mo_394858_c2 OMA.P_mo_394858_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_394858_c2.main := by
  intro hS n hn a halg hind ε hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the basic estimate for `q a_i - p_i`
  have key : ∀ (q : ℕ) (p : Fin n → ℤ), 0 < q →
      (∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)) →
      ∀ i, |q * a i - p i| ≤ (q : ℝ) ^ (-(1 / (n : ℝ) + ε)) := by
    intro q p hq h i
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have e : (q : ℝ) * a i - p i = q * (a i - p i / q) := by field_simp
    rw [e, abs_mul, Nat.abs_cast]
    calc (q : ℝ) * |a i - p i / q| ≤ q * (1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)) := by
          gcongr; exact h i
      _ = _ := by
          rw [one_div, ← Real.rpow_neg hq'.le]
          nth_rewrite 1 [← Real.rpow_one (q : ℝ)]
          rw [← Real.rpow_add hq']
          congr 1; ring
  have key1 : ∀ (q : ℕ) (p : Fin n → ℤ), 0 < q →
      (∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)) →
      ∀ i, |q * a i - p i| ≤ 1 := by
    intro q p hq h i
    refine (key q p hq h i).trans (Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_)
    · exact_mod_cast hq
    · have : 0 < 1 / (n : ℝ) := by positivity
      linarith
  -- a common bound for the `a i`
  set A : ℝ := ∑ i, |a i| with hA
  have hAi : ∀ i, |a i| ≤ A := fun i =>
    Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hpb : ∀ (q : ℕ) (p : Fin n → ℤ), 0 < q → (∀ i, |q * a i - p i| ≤ 1) →
      ∀ i, |(p i : ℝ)| ≤ (A + 1) * q := by
    intro q p hq h i
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : |(p i : ℝ)| ≤ |q * a i| + |q * a i - p i| := by
      have := abs_sub (q * a i) (q * a i - p i)
      simpa using this
    have h2 : |q * a i| ≤ q * A := by
      rw [abs_mul, Nat.abs_cast]; gcongr; exact hAi i
    nlinarith [h i]
  -- `q` is bounded over all solutions
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ (q : ℕ) (p : Fin n → ℤ), 0 < q →
      (∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)) →
      (q : ℝ) ≤ B := by
    set δ : ℝ := n * ε / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨S, hSf, hStop, hSx⟩ :=
      hS (n + 1) (by omega) (forms a) (forms_indep a) (forms_alg a halg) δ hδ0
    choose! b hb using fun T (hT : T ∈ S) => bound_of_subspace a hind T (hStop T hT)
    obtain ⟨M, hM⟩ := (hSf.image b).bddAbove
    refine ⟨max M (A + 1), fun q p hq h => ?_⟩
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    set x : Fin (n + 1) → ℤ := Fin.cons (q : ℤ) p with hx
    have hx0 : x ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [hx] at this
      omega
    have hxn : ‖x‖ ≤ (A + 1) * q := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [hx, Fin.cons_zero, Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast]
        nlinarith
      · simp only [hx, Fin.cons_succ, Int.norm_eq_abs]
        exact hpb q p hq (key1 q p hq h) i
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hlt : ‖∏ i, ∑ j, forms a i j * (x j : ℂ)‖ < ‖x‖ ^ (-δ) := by
      rw [hx, forms_prod, ← hx]
      calc (q : ℝ) * ∏ i, |q * a i - p i|
          ≤ q * ∏ _i : Fin n, (q : ℝ) ^ (-(1 / (n : ℝ) + ε)) := by
            gcongr with i; exact key q p hq h i
        _ = (q : ℝ) ^ (-(2 * δ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul hq'.le]
            nth_rewrite 1 [← Real.rpow_one (q : ℝ)]
            rw [← Real.rpow_add hq']
            congr 1; rw [hδ]; field_simp; ring
        _ = ((q : ℝ) * q) ^ (-δ) := by
            rw [Real.mul_rpow hq'.le hq'.le, ← Real.rpow_add hq']; congr 1; ring
        _ < ((A + 1) * q) ^ (-δ) := by
            apply Real.rpow_lt_rpow_of_neg (by positivity) _ (by linarith)
            gcongr
        _ ≤ ‖x‖ ^ (-δ) := Real.rpow_le_rpow_of_nonpos hxpos hxn (by linarith)
    obtain ⟨T, hT, hxT⟩ := hSx x hx0 hlt
    have h1 := hb T hT q p (key1 q p hq h) hxT
    have h2 := hM (Set.mem_image_of_mem b hT)
    linarith
  -- finitely many `(q, p)`
  set K : ℤ := ⌈(A + 1) * B⌉ with hK
  refine (((Set.finite_Iic ⌊B⌋₊).prod (Set.finite_Icc (fun _ : Fin n => -K) (fun _ => K))).image
    (fun y : ℕ × (Fin n → ℤ) => fun i => (y.2 i : ℚ) / (y.1 : ℚ))).subset ?_
  rintro r ⟨q, p, hq, hr, h⟩
  have hqB := hB q p hq h
  have hp : ∀ i, |p i| ≤ K := by
    intro i
    have h1 := hpb q p hq (key1 q p hq h) i
    have h2 : |(p i : ℝ)| ≤ (K : ℝ) := by
      refine h1.trans (le_trans ?_ (Int.le_ceil _))
      gcongr
    exact_mod_cast h2
  refine ⟨(q, p), ⟨Nat.le_floor hqB, fun i => (abs_le.1 (hp i)).1, fun i => (abs_le.1 (hp i)).2⟩, ?_⟩
  funext i
  exact (hr i).symm
