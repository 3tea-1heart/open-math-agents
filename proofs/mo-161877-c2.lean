import OMAStatements.S_mo_161877_c2

namespace OMA.P_mo_161877_c2

open OMA.S_mo_161877_c2
open scoped InnerProductSpace
open Real

/-- point of the plane `c + span (u, v)` -/
noncomputable def pt (c u v : E3) (a b : ℝ) : E3 := c + a • u + b • v

lemma inner_pt (w c u v : E3) (a b : ℝ) :
    ⟪w, pt c u v a b⟫_ℝ = ⟪w, c⟫_ℝ + a * ⟪w, u⟫_ℝ + b * ⟪w, v⟫_ℝ := by
  simp [pt, inner_add_right, inner_smul_right]

lemma cos_odd_le (n : ℕ) (hn : 0 < n) (p : ℤ) :
    cos ((2 * p - 1) * π / n) ≤ cos (π / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨q, s, hp, hs0, hsn⟩ : ∃ q s : ℤ, p = n * q + s ∧ 0 ≤ s ∧ s < n :=
    ⟨p / n, p % n, (Int.mul_ediv_add_emod p n).symm, Int.emod_nonneg _ hnz.ne',
      Int.emod_lt_of_pos _ hnz⟩
  have h1 : (2 * (p : ℝ) - 1) * π / n = (2 * (s : ℝ) - 1) * π / n + q * (2 * π) := by
    rw [hp]; push_cast; field_simp; ring
  rw [h1, cos_add_int_mul_two_pi]
  have hpi := pi_pos
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]
    have : (2 * ((0 : ℤ) : ℝ) - 1) * π / n = -(π / n) := by push_cast; ring
    rw [this, cos_neg]
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h0
    have hs2 : (s : ℝ) + 1 ≤ n := by exact_mod_cast hsn
    have hlow : π / n ≤ (2 * (s : ℝ) - 1) * π / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      nlinarith
    have hup : (2 * (s : ℝ) - 1) * π / n ≤ 2 * π - π / n := by
      have : 2 * π - π / n = (2 * n - 1) * π / n := by field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hn'.le
      nlinarith
    have hpos : 0 ≤ π / n := by positivity
    rcases le_total ((2 * (s : ℝ) - 1) * π / n) π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi hpos h hlow
    · rw [← cos_two_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi hpos (by linarith) (by linarith)

section geo

variable {n : ℕ} {m c u v : E3} {h r : ℝ}

lemma vertex_mem (hn : 0 < n) (t : ℕ) :
    pt c u v (r * cos (2 * π * t / n)) (r * sin (2 * π * t / n)) ∈ regularPolygon n c u v r := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply subset_convexHull
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ?_⟩
  have h1 : 2 * π * (t : ℝ) / n = 2 * π * ((t % n : ℕ) : ℝ) / n + ((t / n : ℕ) : ℝ) * (2 * π) := by
    have : (t : ℝ) = n * ((t / n : ℕ) : ℝ) + ((t % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod t n).symm
    conv_lhs => rw [this]
    field_simp
    ring
  rw [h1, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  rfl

lemma normal_orth (hn : 3 ≤ n) (hr : 0 < r)
    (hP : regularPolygon n c u v r ⊆ {x | ⟪m, x⟫_ℝ = h}) : ⟪m, u⟫_ℝ = 0 ∧ ⟪m, v⟫_ℝ = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := pi_pos
  have key : ∀ t : ℕ, ⟪m, c⟫_ℝ + r * cos (2 * π * t / n) * ⟪m, u⟫_ℝ
      + r * sin (2 * π * t / n) * ⟪m, v⟫_ℝ = h := by
    intro t
    have := hP (vertex_mem (c := c) (u := u) (v := v) (r := r) (by omega : 0 < n) t)
    rw [← inner_pt]; exact this
  have h0 := key 0
  have h1 := key 1
  have h2 := key (n - 1)
  have e2 : 2 * π * ((n - 1 : ℕ) : ℝ) / n = 2 * π - 2 * π / n := by
    rw [Nat.cast_sub (by omega)]; field_simp; simp
  rw [e2, cos_two_pi_sub, sin_two_pi_sub] at h2
  simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_div, cos_zero, sin_zero] at h0 h1
  have hθ0 : 0 < 2 * π / n := by positivity
  have hθ1 : 2 * π / n < π := by rw [div_lt_iff₀ hn']; nlinarith
  have hs : 0 < sin (2 * π / n) := sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hc : cos (2 * π / n) < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ1.le hθ0
    simpa using this
  constructor
  · have : r * (1 - cos (2 * π / n)) * ⟪m, u⟫_ℝ = 0 := by linarith
    have h3 : r * (1 - cos (2 * π / n)) ≠ 0 := (mul_pos hr (by linarith)).ne'
    simpa [h3] using this
  · have : r * sin (2 * π / n) * ⟪m, v⟫_ℝ = 0 := by linarith
    have h3 : r * sin (2 * π / n) ≠ 0 := (mul_pos hr hs).ne'
    simpa [h3] using this

/-- the angle of the outer normal of edge `k` -/
noncomputable def ang (n k : ℕ) : ℝ := (2 * k + 1) * π / n

lemma support (huv : Orthonormal ℝ ![u, v]) (hn : 0 < n) (hr : 0 < r) (k : ℕ) {x : E3}
    (hx : x ∈ regularPolygon n c u v r) :
    ⟪cos (ang n k) • u + sin (ang n k) • v, x⟫_ℝ
      ≤ ⟪cos (ang n k) • u + sin (ang n k) • v, c⟫_ℝ + r * cos (π / n) := by
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]; have := huv.1 0; simp at this; simp [this]
  have hvv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]; have := huv.1 1; simp at this; simp [this]
  have huv0 : ⟪u, v⟫_ℝ = 0 := by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hvu0 : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv0
  set e := cos (ang n k) • u + sin (ang n k) • v with he
  have hsub : regularPolygon n c u v r ⊆ {y | ⟪e, y⟫_ℝ ≤ ⟪e, c⟫_ℝ + r * cos (π / n)} := by
    apply convexHull_min
    · rintro _ ⟨j, rfl⟩
      have h1 := inner_pt e c u v (r * cos (2 * π * (j : ℕ) / n)) (r * sin (2 * π * (j : ℕ) / n))
      have h2 : ⟪e, u⟫_ℝ = cos (ang n k) := by
        simp only [he, inner_add_left, real_inner_smul_left, huu, hvu0]; ring
      have h3 : ⟪e, v⟫_ℝ = sin (ang n k) := by
        simp only [he, inner_add_left, real_inner_smul_left, hvv, huv0]; ring
      have h4 := cos_odd_le n hn ((j : ℕ) - (k : ℤ))
      have h5 : (2 * ((((j : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) * π / n
          = 2 * π * (j : ℕ) / n - ang n k := by
        unfold ang; push_cast; ring
      rw [h5, cos_sub] at h4
      show ⟪e, pt c u v (r * cos (2 * π * (j : ℕ) / n)) (r * sin (2 * π * (j : ℕ) / n))⟫_ℝ ≤ _
      rw [h1, h2, h3]
      linarith [mul_le_mul_of_nonneg_left h4 hr.le]
    · exact convex_halfSpace_le (innerₛₗ ℝ e).isLinear _
  exact hsub hx

/-- Every edge lies on a face. -/
lemma facet (hn : 3 ≤ n) (hr : 0 < r) (huv : Orthonormal ℝ ![u, v])
    (hP : dodecahedron ∩ {x | ⟪m, x⟫_ℝ = h} = regularPolygon n c u v r) (k : ℕ) :
    ∃ (i : Fin 6) (s b : ℝ), (s = 1 ∨ s = -1) ∧ 0 < b ∧
      s * ⟪axis i, u⟫_ℝ = b * cos (ang n k) ∧ s * ⟪axis i, v⟫_ℝ = b * sin (ang n k) ∧
      s * ⟪axis i, c⟫_ℝ + r * cos (π / n) * b = 1 := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := pi_pos
  obtain ⟨hmu, hmv⟩ := normal_orth hn hr (hP ▸ Set.inter_subset_right)
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]; have := huv.1 0; simp at this; simp [this]
  have hvv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]; have := huv.1 1; simp at this; simp [this]
  have huv0 : ⟪u, v⟫_ℝ = 0 := by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hvu0 : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv0
  set C := cos (ang n k) with hC
  set S := sin (ang n k) with hS
  have hCS : C ^ 2 + S ^ 2 = 1 := by rw [hC, hS]; exact cos_sq_add_sin_sq _
  set ρ := r * cos (π / n) with hρ
  -- vertices
  have hy0 := vertex_mem (c := c) (u := u) (v := v) (r := r) hn0 k
  have hy1 := vertex_mem (c := c) (u := u) (v := v) (r := r) hn0 (k + 1)
  have a0 : 2 * π * (k : ℝ) / n = ang n k - π / n := by unfold ang; ring
  have a1 : 2 * π * ((k + 1 : ℕ) : ℝ) / n = ang n k + π / n := by unfold ang; push_cast; ring
  rw [a0, cos_sub, sin_sub, ← hC, ← hS] at hy0
  rw [a1, cos_add, sin_add, ← hC, ← hS] at hy1
  have hm : ⟪m, c⟫_ℝ = h := by
    have : _ ∈ dodecahedron ∩ {x | ⟪m, x⟫_ℝ = h} := hP ▸ hy0
    have := this.2
    simp only [Set.mem_ofPred_eq, inner_pt, hmu, hmv] at this
    linarith
  have hD : ∀ x ∈ regularPolygon n c u v r, ∀ i, |⟪axis i, x⟫_ℝ| ≤ 1 := by
    intro x hx; rw [← hP] at hx; exact hx.1
  have hσ : 0 < sin (π / n) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn']; nlinarith
  by_contra hcon
  push Not at hcon
  -- each half-space contains points slightly beyond the midpoint
  have ev : ∀ (i : Fin 6) (s : ℝ), (s = 1 ∨ s = -1) → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      s * ⟪axis i, pt c u v ((ρ + ε) * C) ((ρ + ε) * S)⟫_ℝ ≤ 1 := by
    intro i s hs
    have h0 : s * ⟪axis i, pt c u v (r * (C * cos (π / n) + S * sin (π / n)))
        (r * (S * cos (π / n) - C * sin (π / n)))⟫_ℝ ≤ 1 := by
      have := abs_le.1 (hD _ hy0 i)
      rcases hs with rfl | rfl <;> linarith
    have h1 : s * ⟪axis i, pt c u v (r * (C * cos (π / n) - S * sin (π / n)))
        (r * (S * cos (π / n) + C * sin (π / n)))⟫_ℝ ≤ 1 := by
      have := abs_le.1 (hD _ hy1 i)
      rcases hs with rfl | rfl <;> linarith
    simp only [inner_pt] at h0 h1 ⊢
    set P := ⟪axis i, u⟫_ℝ with hPdef
    set Q := ⟪axis i, v⟫_ℝ with hQdef
    set K := ⟪axis i, c⟫_ℝ with hKdef
    have hsum : s * K + ρ * (s * (P * C + Q * S)) ≤ 1 := by
      rw [hρ]; linarith
    rcases hsum.lt_or_eq with hlt | heq
    · have hcont : Continuous fun ε : ℝ => s * (K + (ρ + ε) * C * P + (ρ + ε) * S * Q) := by
        fun_prop
      have : ∀ᶠ ε in nhds (0 : ℝ), s * (K + (ρ + ε) * C * P + (ρ + ε) * S * Q) < 1 := by
        apply hcont.continuousAt.eventually_lt continuousAt_const
        simp only [add_zero]; linarith
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
    · have hdiff : r * sin (π / n) * (s * (Q * C - P * S)) = 0 := by
        rw [hρ] at heq
        linarith
      have hrs : r * sin (π / n) ≠ 0 := (mul_pos hr hσ).ne'
      have hd : s * (Q * C - P * S) = 0 := by simpa [hrs] using hdiff
      have hb : ¬ 0 < s * (P * C + Q * S) := by
        intro hb
        refine hcon i s _ hs hb ?_ ?_ ?_
        · linear_combination (-(s * P)) * hCS - S * hd
        · linear_combination (-(s * Q)) * hCS + C * hd
        · linear_combination heq
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      linarith [mul_nonneg hε'.le (not_lt.1 hb |> neg_nonneg.2)]
  have ev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6,
      |⟪axis i, pt c u v ((ρ + ε) * C) ((ρ + ε) * S)⟫_ℝ| ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [ev i 1 (Or.inl rfl), ev i (-1) (Or.inr rfl)] with ε h1 h2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨ε, h1, h2⟩ := (ev2.and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := h2
  have hmem : pt c u v ((ρ + ε) * C) ((ρ + ε) * S) ∈ regularPolygon n c u v r := by
    rw [← hP]
    refine ⟨h1, ?_⟩
    simp only [Set.mem_ofPred_eq, inner_pt, hmu, hmv, hm]; ring
  have := support huv hn0 hr k hmem
  rw [inner_pt, ← hC, ← hS, ← hρ] at this
  have e1 : ⟪C • u + S • v, u⟫_ℝ = C := by
    simp only [inner_add_left, real_inner_smul_left, huu, hvu0]; ring
  have e2 : ⟪C • u + S • v, v⟫_ℝ = S := by
    simp only [inner_add_left, real_inner_smul_left, hvv, huv0]; ring
  rw [e1, e2] at this
  have h3 : (ρ + ε) * C * C + (ρ + ε) * S * S = ρ + ε := by
    linear_combination (ρ + ε) * hCS
  linarith

end geo

lemma axis_inner_self (i : Fin 6) : ⟪axis i, axis i⟫_ℝ = goldenRatio + 2 := by
  have := goldenRatio_sq
  rw [real_inner_self_eq_norm_sq]
  fin_cases i <;> simp [axis, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> linarith

lemma axis_inner_ne {i j : Fin 6} (hij : i ≠ j) : ⟪axis i, axis j⟫_ℝ ^ 2 = goldenRatio ^ 2 := by
  have := goldenRatio_sq
  have h2 : (1 - goldenRatio ^ 2) ^ 2 = goldenRatio ^ 2 := by
    rw [show 1 - goldenRatio ^ 2 = -goldenRatio by linarith]; ring
  have h3 : (1 + -goldenRatio ^ 2) ^ 2 = goldenRatio ^ 2 := by
    rw [show 1 + -goldenRatio ^ 2 = -goldenRatio by linarith]; ring
  have h4 : (-goldenRatio ^ 2 + 1) ^ 2 = goldenRatio ^ 2 := by
    rw [show -goldenRatio ^ 2 + 1 = -goldenRatio by linarith]; ring
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [axis, PiLp.inner_apply, Fin.sum_univ_three]; done)
    | (simp [axis, PiLp.inner_apply, Fin.sum_univ_three]; nlinarith)

/-- Coordinates in the frame `u, v, m/|m|`. -/
lemma parseval {m u v : E3} (hm : m ≠ 0) (huv : Orthonormal ℝ ![u, v])
    (hmu : ⟪m, u⟫_ℝ = 0) (hmv : ⟪m, v⟫_ℝ = 0) :
    ∃ w : E3, ∀ x y : E3, ⟪x, y⟫_ℝ =
      ⟪x, u⟫_ℝ * ⟪y, u⟫_ℝ + ⟪x, v⟫_ℝ * ⟪y, v⟫_ℝ + ⟪x, w⟫_ℝ * ⟪y, w⟫_ℝ := by
  have hu : ‖u‖ = 1 := by simpa using huv.1 0
  have hv : ‖v‖ = 1 := by simpa using huv.1 1
  have huv0 : ⟪u, v⟫_ℝ = 0 := by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hvu0 : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv0
  have hum : ⟪u, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact hmu
  have hvm : ⟪v, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact hmv
  have hmn : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  set w : E3 := ‖m‖⁻¹ • m with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hmn]
  have ho : Orthonormal ℝ ![u, v, w] := by
    constructor
    · intro i; fin_cases i <;> simp [hu, hv, hw1]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp [hw, inner_smul_left, inner_smul_right, huv0, hvu0, hum, hvm, hmu, hmv]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  let B := (basisOfOrthonormalOfCardEqFinrank ho hcard).toOrthonormalBasis (by simpa using ho)
  have hB : ∀ i, B i = ![u, v, w] i := by intro i; simp [B]
  refine ⟨w, fun x y => ?_⟩
  rw [← B.sum_inner_mul_inner x y, Fin.sum_univ_three]
  simp only [hB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [real_inner_comm y u, real_inner_comm y v, real_inner_comm y w]

/-- two good classes at 45 degrees -/
lemma alg45 {φ q b x t₁ t₂ t₃ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) (hq : q ^ 2 = 1 / 2)
    (hq0 : 0 < q) (hb : 0 < b) (hx : 0 < x) (h1 : b ^ 2 + t₁ ^ 2 = φ + 2)
    (h2 : b ^ 2 + t₂ ^ 2 = φ + 2) (h3 : x ^ 2 + t₃ ^ 2 = φ + 2)
    (h13 : (t₁ * t₃) ^ 2 = φ ^ 2) (h23 : (b * x * q + t₂ * t₃) ^ 2 = φ ^ 2) : False := by
  have ht : t₂ ^ 2 = t₁ ^ 2 := by linarith
  have h4 : (t₂ * t₃) ^ 2 = φ ^ 2 := by rw [mul_pow, ht, ← mul_pow]; exact h13
  have hX : 0 < b * x * q := by positivity
  have h5 : (b * x * q) * (b * x * q + 2 * (t₂ * t₃)) = 0 := by linarith
  have h6 : b * x * q = -2 * (t₂ * t₃) := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h hX.ne'
    · linarith
  have h7 : b ^ 2 * x ^ 2 = 8 * φ ^ 2 := by
    have : (b * x * q) ^ 2 = 4 * φ ^ 2 := by rw [h6, mul_pow, h4]; norm_num
    have h8 : b ^ 2 * x ^ 2 * q ^ 2 = 4 * φ ^ 2 := by rw [← this]; ring
    rw [hq] at h8; linarith
  have hb2 : b ^ 2 ≤ φ + 2 := by nlinarith
  have hx2 : x ^ 2 ≤ φ + 2 := by nlinarith
  have : b ^ 2 * x ^ 2 ≤ (φ + 2) * (φ + 2) :=
    mul_le_mul hb2 hx2 (by positivity) (by positivity)
  nlinarith

lemma alg_aux {φ q b x t t₃ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) (hq : q ^ 2 = 1 / 2)
    (hq0 : 0 < q) (hb : 0 < b) (hx : 0 < x) (hb2 : b ^ 2 = 2) (ht : t ^ 2 = φ)
    (h3 : x ^ 2 + t₃ ^ 2 = φ + 2)
    (h13 : (b * x * q + t * t₃) ^ 2 = φ ^ 2) (h23 : (b * x * q - t * t₃) ^ 2 = φ ^ 2) :
    False := by
  have hX : 0 < b * x * q := by positivity
  have h5 : (b * x * q) * (t * t₃) = 0 := by linarith
  have h6 : t * t₃ = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h hX.ne'
    · exact h
  have h7 : φ * t₃ ^ 2 = 0 := by rw [← ht, ← mul_pow, h6]; ring
  have h8 : t₃ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h7 with h | h
    · exact absurd h hφ0.ne'
    · exact h
  rw [h6, add_zero] at h13
  have h9 : b ^ 2 * x ^ 2 * q ^ 2 = φ ^ 2 := by rw [← h13]; ring
  rw [hb2, hq] at h9
  linarith

/-- two good classes at 90 degrees -/
lemma alg90 {φ q b x y t₁ t₂ t₃ t₄ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) (hq : q ^ 2 = 1 / 2)
    (hq0 : 0 < q) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (h1 : b ^ 2 + t₁ ^ 2 = φ + 2)
    (h2 : b ^ 2 + t₂ ^ 2 = φ + 2) (h3 : x ^ 2 + t₃ ^ 2 = φ + 2) (h4 : y ^ 2 + t₄ ^ 2 = φ + 2)
    (h12 : (t₁ * t₂) ^ 2 = φ ^ 2)
    (h13 : (b * x * q + t₁ * t₃) ^ 2 = φ ^ 2) (h23 : (b * x * q + t₂ * t₃) ^ 2 = φ ^ 2)
    (h14 : (-(b * y * q) + t₁ * t₄) ^ 2 = φ ^ 2) (h24 : (b * y * q + t₂ * t₄) ^ 2 = φ ^ 2) :
    False := by
  have ht : t₂ ^ 2 = t₁ ^ 2 := by linarith
  have h5 : (t₁ ^ 2) ^ 2 = φ ^ 2 := by rw [← h12, mul_pow, ht]; ring
  have h6 : t₁ ^ 2 = φ := (sq_eq_sq₀ (by positivity) hφ0.le).1 h5
  have hb2 : b ^ 2 = 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h | h
  · subst h
    exact alg_aux hφ hφ0 hq hq0 hb hy hb2 h6 h4 h24 (by rw [← h14]; ring)
  · subst h
    exact alg_aux hφ hφ0 hq hq0 hb hx hb2 h6 h3 h13 (by rw [← h23]; ring)

end OMA.P_mo_161877_c2

open OMA.S_mo_161877_c2 OMA.P_mo_161877_c2 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_161877_c2.main := by
  rintro n hn ⟨m, h, c, u, v, r, hm, hr, huv, hP⟩
  have hn3 : 3 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi := Real.pi_pos
  obtain ⟨hmu, hmv⟩ := normal_orth hn3 hr (hP ▸ Set.inter_subset_right)
  obtain ⟨w, hw⟩ := parseval hm huv hmu hmv
  choose i s b hs hb hu hv hc using facet hn3 hr huv hP
  -- two edges on faces with the same axis
  have same : ∀ k l : ℕ, i k = i l → ∃ z : ℤ, 2 * ((k : ℤ) - l) = z * n := by
    intro k l hkl
    have hsin : Real.sin (ang n k - ang n l) = 0 := by
      have e : (b k * b l) * Real.sin (ang n k - ang n l) = 0 := by
        rw [Real.sin_sub]
        have h1 := hu k; have h2 := hv k; have h3 := hu l; have h4 := hv l
        rw [hkl] at h1 h2
        calc _ = (b k * Real.sin (ang n k)) * (b l * Real.cos (ang n l))
              - (b k * Real.cos (ang n k)) * (b l * Real.sin (ang n l)) := by ring
          _ = 0 := by rw [← h1, ← h2, ← h3, ← h4]; ring
      exact (mul_eq_zero.1 e).resolve_left (mul_pos (hb k) (hb l)).ne'
    obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 hsin
    refine ⟨z, ?_⟩
    have : (2 * ((k : ℝ) - l)) = z * n := by
      unfold ang at hz
      field_simp at hz
      nlinarith
    exact_mod_cast this
  have hpig : n = 8 := by
    by_contra hne
    obtain ⟨k, l, hkl, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin n => i k)
      (by simp; omega)
    obtain ⟨z, hz⟩ := same k l hi
    have hk := k.2; have hl := l.2
    have hkl' : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
    have z1 : z < 2 := by by_contra hh; push Not at hh; nlinarith
    have z2 : -2 < z := by by_contra hh; push Not at hh; nlinarith
    obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    all_goals omega
  subst hpig
  -- good edges
  set ρ := r * Real.cos (Real.pi / (8 : ℕ)) with hρ
  have hgood : ∀ k : ℕ, i k = i (k + 4) →
      ⟪axis (i k), c⟫_ℝ = 0 ∧ ⟪axis (i (k + 4)), c⟫_ℝ = 0 := by
    intro k hk
    have ha : ang 8 (k + 4) = ang 8 k + Real.pi := by unfold ang; push_cast; ring
    have h1 := hu k; have h2 := hv k; have h3 := hu (k + 4); have h4 := hv (k + 4)
    have h5 := hc k; have h6 := hc (k + 4)
    rw [ha, Real.cos_add_pi] at h3
    rw [ha, Real.sin_add_pi] at h4
    rw [← hk] at h3 h4 h6 ⊢
    have hcs := Real.cos_sq_add_sin_sq (ang 8 k)
    have b1 := hb k; have b2 := hb (k + 4)
    have hbb : s k * s (k + 4) = -1 ∧ b k = b (k + 4) := by
      have e1 : (s k * b (k + 4) + s (k + 4) * b k) * Real.cos (ang 8 k) = 0 := by
        linear_combination (-s (k + 4)) * h1 + s k * h3
      have e2 : (s k * b (k + 4) + s (k + 4) * b k) * Real.sin (ang 8 k) = 0 := by
        linear_combination (-s (k + 4)) * h2 + s k * h4
      have e3 : s k * b (k + 4) + s (k + 4) * b k = 0 := by
        linear_combination (-(s k * b (k + 4) + s (k + 4) * b k)) * hcs
          + Real.cos (ang 8 k) * e1 + Real.sin (ang 8 k) * e2
      rcases hs k with h | h <;> rcases hs (k + 4) with h' | h' <;> rw [h, h'] at e3 ⊢ <;>
        constructor <;> first | (norm_num; done) | linarith
    have : ⟪axis (i k), c⟫_ℝ = 0 := by
      rw [← hbb.2] at h6
      have hs2 : s (k + 4) = - s k := by
        rcases hs k with h | h <;> rcases hs (k + 4) with h' | h' <;> rw [h, h'] at hbb ⊢ <;>
          first | (norm_num; done) | (exfalso; have := hbb.1; norm_num at this)
      rw [hs2] at h6
      have : s k * ⟪axis (i k), c⟫_ℝ = 0 := by linarith
      rcases hs k with h | h <;> rw [h] at this <;> linarith
    exact ⟨this, this⟩
  have hbeq : ∀ k l : ℕ, ⟪axis (i k), c⟫_ℝ = 0 → ⟪axis (i l), c⟫_ℝ = 0 → b k = b l := by
    intro k l h1 h2
    have h3 := hc k; have h4 := hc l
    rw [h1, mul_zero, zero_add] at h3
    rw [h2, mul_zero, zero_add] at h4
    have hρ0 : ρ ≠ 0 := by rintro h0; rw [h0] at h3; norm_num at h3
    exact mul_left_cancel₀ hρ0 (h3.trans h4.symm)
  -- inner products in coordinates
  set t : ℕ → ℝ := fun k => s k * ⟪axis (i k), w⟫_ℝ with ht
  have hs2 : ∀ k, s k ^ 2 = 1 := by
    intro k; rcases hs k with h | h <;> rw [h] <;> norm_num
  have hip : ∀ k l : ℕ, s k * s l * ⟪axis (i k), axis (i l)⟫_ℝ
      = b k * b l * Real.cos (ang 8 l - ang 8 k) + t k * t l := by
    intro k l
    rw [hw, Real.cos_sub]
    calc _ = (s k * ⟪axis (i k), u⟫_ℝ) * (s l * ⟪axis (i l), u⟫_ℝ)
          + (s k * ⟪axis (i k), v⟫_ℝ) * (s l * ⟪axis (i l), v⟫_ℝ) + t k * t l := by
          simp only [ht]; ring
      _ = _ := by rw [hu, hu, hv, hv]; ring
  have hself : ∀ k, b k ^ 2 + t k ^ 2 = Real.goldenRatio + 2 := by
    intro k
    have := hip k k
    rw [axis_inner_self, sub_self, Real.cos_zero] at this
    have h2 := hs2 k
    nlinarith
  have hoff : ∀ k l : ℕ, (∃ d : ℕ, l = k + d ∧ 0 < d ∧ d < 4) →
      (b k * b l * Real.cos (ang 8 l - ang 8 k) + t k * t l) ^ 2 = Real.goldenRatio ^ 2 := by
    rintro k l ⟨d, rfl, hd0, hd4⟩
    have hne : i k ≠ i (k + d) := by
      intro h
      obtain ⟨z, hz⟩ := same _ _ h
      push_cast at hz
      omega
    rw [← hip, mul_pow, mul_pow, hs2, hs2, axis_inner_ne hne]; ring
  set q := Real.sqrt 2 / 2 with hq
  have hq2 : q ^ 2 = 1 / 2 := by
    rw [hq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hq0 : 0 < q := by positivity
  have c1 : ∀ k, Real.cos (ang 8 (k + 1) - ang 8 k) = q := by
    intro k
    rw [hq, ← Real.cos_pi_div_four]; congr 1; unfold ang; push_cast; ring
  have c2 : ∀ k, Real.cos (ang 8 (k + 2) - ang 8 k) = 0 := by
    intro k
    rw [← Real.cos_pi_div_two]; congr 1; unfold ang; push_cast; ring
  have c3 : ∀ k, Real.cos (ang 8 (k + 3) - ang 8 k) = -q := by
    intro k
    rw [hq, ← Real.cos_pi_div_four, ← Real.cos_pi_sub]; congr 1; unfold ang; push_cast; ring
  have o1 : ∀ k, (b k * b (k + 1) * q + t k * t (k + 1)) ^ 2 = Real.goldenRatio ^ 2 := by
    intro k; rw [← c1 k]; exact hoff _ _ ⟨1, rfl, by norm_num, by norm_num⟩
  have o2 : ∀ k, (t k * t (k + 2)) ^ 2 = Real.goldenRatio ^ 2 := by
    intro k; rw [← hoff k (k + 2) ⟨2, rfl, by norm_num, by norm_num⟩, c2]; ring
  have o3 : ∀ k, (-(b k * b (k + 3) * q) + t k * t (k + 3)) ^ 2 = Real.goldenRatio ^ 2 := by
    intro k; rw [← hoff k (k + 3) ⟨3, rfl, by norm_num, by norm_num⟩, c3]; ring
  have hφ := Real.goldenRatio_sq
  have hφ0 := Real.goldenRatio_pos
  -- the two contradictions
  have no1 : ∀ k, ⟪axis (i k), c⟫_ℝ = 0 → ⟪axis (i (k + 1)), c⟫_ℝ = 0 → False := by
    intro k h1 h2
    have e := hbeq _ _ h1 h2
    have o := o1 (k + 1)
    have s2 := hself (k + 1)
    rw [← e] at o s2
    exact alg45 hφ hφ0 hq2 hq0 (hb k) (hb (k + 2)) (hself k) s2 (hself (k + 2)) (o2 k) o
  have no2 : ∀ k, ⟪axis (i k), c⟫_ℝ = 0 → ⟪axis (i (k + 2)), c⟫_ℝ = 0 → False := by
    intro k h1 h2
    have e := hbeq _ _ h1 h2
    have o := o1 (k + 1)
    have o' := o1 (k + 2)
    have s2 := hself (k + 2)
    simp only [add_assoc, Nat.reduceAdd] at o o'
    rw [← e] at o o' s2
    exact alg90 hφ hφ0 hq2 hq0 (hb k) (hb (k + 1)) (hb (k + 3)) (hself k) s2 (hself (k + 1))
      (hself (k + 3)) (o2 k) (o1 k) (by rw [← o]; ring) (o3 k) o'
  -- pigeonhole: two good classes
  have two : ∃ k l : ℕ, k < l ∧ l < 4 ∧ i k = i (k + 4) ∧ i l = i (l + 4) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g, hg4, hg⟩ : ∃ g : ℕ, g < 4 ∧ ∀ k, k < 4 → k ≠ g → i k ≠ i (k + 4) := by
      by_cases hex : ∃ g, g < 4 ∧ i g = i (g + 4)
      · obtain ⟨g, hg4, hg⟩ := hex
        refine ⟨g, hg4, fun k hk hkg he => ?_⟩
        rcases lt_or_gt_of_ne hkg with h | h
        · exact hcon k g h hg4 he hg
        · exact hcon g k h hk hg he
      · push Not at hex
        exact ⟨0, by norm_num, fun k hk _ => hex k hk⟩
    have hinj : Function.Injective
        (fun j : Fin 7 => i (if (j : ℕ) < g + 4 then (j : ℕ) else j + 1)) := by
      intro a a' haa
      obtain ⟨z, hz⟩ := same _ _ haa
      have ha := a.2; have ha' := a'.2
      by_contra hne
      have hne' : (a : ℕ) ≠ a' := fun h => hne (Fin.ext h)
      dsimp only at haa
      generalize hA : (if (a : ℕ) < g + 4 then (a : ℕ) else a + 1) = A at haa hz
      generalize hA' : (if (a' : ℕ) < g + 4 then (a' : ℕ) else a' + 1) = A' at haa hz
      have hd : A' = A + 4 ∨ A = A' + 4 := by split_ifs at hA hA' <;> omega
      rcases hd with h | h
      · subst h
        exact hg A (by split_ifs at hA hA' <;> omega) (by split_ifs at hA hA' <;> omega) haa
      · subst h
        exact hg A' (by split_ifs at hA hA' <;> omega) (by split_ifs at hA hA' <;> omega) haa.symm
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  obtain ⟨k, l, hkl, hl, hk1, hl1⟩ := two
  have g1 := hgood k hk1
  have g2 := hgood l hl1
  obtain h | h | h : l = k + 1 ∨ l = k + 2 ∨ k + 4 = l + 1 := by omega
  · subst h; exact no1 k g1.1 g2.1
  · subst h; exact no2 k g1.1 g2.1
  · exact no1 l g2.1 (h ▸ g1.2)
