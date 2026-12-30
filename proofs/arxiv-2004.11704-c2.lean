import OMAStatements.S_arxiv_2004_11704_c2

/-!
Outline. `activator` gives, for one large frequency, a perturbation of the constant speed supported in
a short interval `[a, b]` and an explicit solution `sin (γ l t) * exp Φ` that grows on it; `params`
chooses the size and the interval. `exists_seq` places such perturbations on disjoint intervals that
shrink to `0`. `component` solves each equation from its own interval and bounds the energy at time `0`
from above and at later times from below. `summation` turns this into the two statements about domains.
-/

namespace OMA.P_arxiv_2004_11704_c2

open Filter Topology Set OMA.S_arxiv_2004_11704_c2

set_option maxHeartbeats 1000000 in
/-- parameters -/
lemma params (D δ γ R : ℝ) (N : ℕ) (hD : 0 < D) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ L w s : ℝ, K0 ≤ L → K0 ≤ w → 0 < s → K0 * L ≤ w * s →
      ∃ (O : ℝ) (m M : ℕ), 0 < O ∧ 1 ≤ m ∧ m ≤ M ∧ O ≤ m ∧ D * O ≤ δ * m ∧ D * O ≤ w ∧
        D * O * (Real.pi * M) ≤ w ^ 2 * Real.exp s ∧ Real.pi * M ≤ γ * Real.exp (L / 2) ∧
        Real.log R + N * L ≤ 2 * O * (3 / 8 * Real.log (M / m) - 1) := by
  set η : ℝ := 1 / (D + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hDη : D * η ≤ 1 := by rw [hη, mul_one_div, div_le_one (by positivity)]; linarith
  set κ : ℝ := 1 + 1 / δ with hκ
  have hκ1 : 1 ≤ κ := by have : 0 < 1 / δ := by positivity
                         linarith
  have hκδ : 1 ≤ δ * κ := by rw [hκ, mul_add, mul_one_div_cancel hδ.ne']; linarith
  set K : ℝ := 4 / 3 * (2 + (N + R) / η) with hK
  have hK0 : 0 < K := by positivity
  have hKη : 3 / 4 * η * K = 2 * η + N + R := by rw [hK]; field_simp; ring
  refine ⟨1 + 4 * K + 512 * κ / γ + 16 * κ * Real.exp K + (K + 16 * κ), by positivity, ?_⟩
  intro L w s hL hw hs hws
  set K0 : ℝ := 1 + 4 * K + 512 * κ / γ + 16 * κ * Real.exp K + (K + 16 * κ) with hK0'
  have p1 : 0 < 512 * κ / γ := by positivity
  have p2 : 0 < 16 * κ * Real.exp K := by positivity
  have p3 : 0 < κ := by linarith
  have k1 : 1 ≤ K0 := by linarith
  have k2 : 4 * K ≤ K0 := by linarith
  have k3 : 512 * κ / γ ≤ K0 := by linarith
  have k4 : 16 * κ * Real.exp K ≤ K0 := by linarith
  have k5 : K + 16 * κ ≤ K0 := by linarith
  clear_value K0
  have hL0 : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  set y := min w L with hy
  have hyK : K0 ≤ y := le_min hw hL
  have hy0 : 0 < y := by linarith
  have hyw : y ≤ w := min_le_left _ _
  have hyL : y ≤ L := min_le_right _ _
  set X := Real.exp (K * L / y) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hm1 : κ * y ≤ (⌈κ * y⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈κ * y⌉₊ : ℝ) < κ * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil _
  have hq2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by positivity)
  set m := ⌈κ * y⌉₊
  set q := ⌈X⌉₊
  clear_value m q X y η κ K
  have hyκ : y ≤ κ * y := by nlinarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hm0 : 1 ≤ m := by exact_mod_cast hmpos
  have hq0 : 1 ≤ q := by exact_mod_cast hqpos
  have hm3 : (m : ℝ) ≤ 2 * (κ * y) := by linarith
  have hq3 : (q : ℝ) ≤ 2 * X := by linarith
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hM : Real.pi * ((m * q : ℕ) : ℝ) ≤ 16 * κ * y * X := by
    push_cast
    calc Real.pi * (m * q) ≤ 4 * (2 * (κ * y) * (2 * X)) := by gcongr
      _ = 16 * κ * y * X := by ring
  refine ⟨η * y, m, m * q, by positivity, hm0, Nat.le_mul_of_pos_right _ hq0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have t1 : η * y ≤ 1 * y := by gcongr
    linarith
  · calc D * (η * y) = D * η * y := by ring
      _ ≤ 1 * y := by gcongr
      _ ≤ δ * κ * y := by gcongr
      _ = δ * (κ * y) := by ring
      _ ≤ _ := by gcongr
  · calc D * (η * y) = D * η * y := by ring
      _ ≤ 1 * y := by gcongr
      _ ≤ w := by linarith
  · have h1 : D * (η * y) * (Real.pi * ((m * q : ℕ) : ℝ)) ≤ 16 * κ * y ^ 2 * X := by
      calc D * (η * y) * (Real.pi * ((m * q : ℕ) : ℝ)) = D * η * y * (Real.pi * ((m * q : ℕ) : ℝ)) := by ring
        _ ≤ 1 * y * (16 * κ * y * X) := by gcongr
        _ = _ := by ring
    refine h1.trans ?_
    rcases le_total w L with h | h
    · have e : y = w := hy.trans (min_eq_left h)
      have hLw : 1 ≤ L / w := by rwa [one_le_div hw0]
      have hs1 : K0 * (L / w) ≤ s := by
        rw [← mul_div_assoc, div_le_iff₀ hw0]; linarith
      have h2 : 16 * κ * X ≤ Real.exp s := by
        have h3 : 16 * κ ≤ Real.exp (16 * κ) := by linarith [Real.add_one_le_exp (16 * κ)]
        calc 16 * κ * X ≤ Real.exp (16 * κ) * X := by gcongr
          _ = Real.exp (16 * κ + K * L / y) := by rw [Real.exp_add, ← hX]
          _ ≤ Real.exp s := by
            apply Real.exp_le_exp.2
            rw [e, mul_div_assoc]
            have t1 : (K + 16 * κ) * (L / w) ≤ K0 * (L / w) := by gcongr
            have t2 : 16 * κ * 1 ≤ 16 * κ * (L / w) := by gcongr
            have t3 : (K + 16 * κ) * (L / w) = K * (L / w) + 16 * κ * (L / w) := by ring
            linarith
      calc 16 * κ * y ^ 2 * X = w ^ 2 * (16 * κ * X) := by rw [e]; ring
        _ ≤ _ := by gcongr
    · have e : y = L := hy.trans (min_eq_right h)
      have e2 : X = Real.exp K := by rw [hX, e, mul_div_assoc, div_self hL0.ne', mul_one]
      have hse : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
      calc 16 * κ * y ^ 2 * X = 16 * κ * Real.exp K * L ^ 2 := by rw [e, e2]; ring
        _ ≤ K0 * L ^ 2 := by gcongr
        _ = (K0 * L) * L := by ring
        _ ≤ (w * s) * w := by gcongr
        _ = w ^ 2 * s := by ring
        _ ≤ _ := by gcongr
  · refine hM.trans ?_
    have h1 : X ≤ Real.exp (L / 4) := by
      rw [hX]
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hy0]
      have t1 : 4 * K * L ≤ y * L := by gcongr; linarith
      linarith
    have h2 : (L / 4) ^ 2 / 2 ≤ Real.exp (L / 4) := by
      have := Real.quadratic_le_exp_of_nonneg (x := L / 4) (by positivity)
      nlinarith
    have h3 : 512 * κ ≤ L * γ := by rw [← div_le_iff₀ hγ]; linarith
    have h4 : 16 * κ * L ≤ γ * Real.exp (L / 4) := by
      calc 16 * κ * L = 512 * κ * L / 32 := by ring
        _ ≤ L * γ * L / 32 := by gcongr
        _ = γ * ((L / 4) ^ 2 / 2) := by ring
        _ ≤ _ := by gcongr
    calc 16 * κ * y * X ≤ 16 * κ * L * Real.exp (L / 4) := by gcongr
      _ ≤ γ * Real.exp (L / 4) * Real.exp (L / 4) := by gcongr
      _ = γ * Real.exp (L / 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  · have e : (((m * q : ℕ) : ℝ) / m) = q := by push_cast; field_simp
    rw [e]
    have h1 : K * L / y ≤ Real.log q := by
      rw [Real.le_log_iff_exp_le hqpos, ← hX]; exact hq1
    have h2 : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR]
    have h3 : 2 * (η * y) * (3 / 8 * (K * L / y) - 1) ≤ 2 * (η * y) * (3 / 8 * Real.log q - 1) := by
      gcongr
    refine le_trans ?_ h3
    have h4 : 2 * (η * y) * (3 / 8 * (K * L / y) - 1) = 3 / 4 * η * K * L - 2 * η * y := by
      field_simp; ring
    rw [h4, hKη]
    have : η * y ≤ η * L := by gcongr
    have : R * 1 ≤ R * L := by gcongr; linarith
    have t : (2 * η + N + R) * L = 2 * (η * L) + N * L + R * L := by ring
    linarith

lemma gron {α β K : ℝ} {E E' : ℝ → ℝ} (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc α β, HasDerivWithinAt E (E' t) (Icc α β) t)
    (hE : ∀ t ∈ Icc α β, 0 ≤ E t)
    (hb : ∀ t ∈ Ioo α β, |E' t| ≤ K * E t) {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β) :
    E t ≤ Real.exp (K * (β - α)) * E s := by
  have key : ∀ σ : ℝ, ∀ x ∈ Icc α β,
      HasDerivWithinAt (fun x => E x * Real.exp (σ * x))
        (E' x * Real.exp (σ * x) + E x * (Real.exp (σ * x) * σ)) (Icc α β) x := by
    intro σ x hx
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (σ * x)) (Real.exp (σ * x) * σ) x := by
      have := ((hasDerivAt_id x).const_mul σ).exp
      simpa using this
    exact (h x hx).mul h2.hasDerivWithinAt
  have cont : ∀ σ : ℝ, ContinuousOn (fun x => E x * Real.exp (σ * x)) (Icc α β) :=
    fun σ x hx => (key σ x hx).continuousWithinAt
  have hsub : ∀ σ : ℝ, ∀ x ∈ interior (Icc α β),
      HasDerivWithinAt (fun x => E x * Real.exp (σ * x))
        (E' x * Real.exp (σ * x) + E x * (Real.exp (σ * x) * σ)) (interior (Icc α β)) x :=
    fun σ x hx => (key σ x (interior_subset hx)).mono interior_subset
  have m1 : MonotoneOn (fun x => E x * Real.exp (K * x)) (Icc α β) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (cont K) (hsub K)
    intro x hx
    have := abs_le.1 (hb x (by rwa [interior_Icc] at hx))
    have e := Real.exp_pos (K * x)
    nlinarith
  have m2 : AntitoneOn (fun x => E x * Real.exp (-K * x)) (Icc α β) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (cont (-K)) (hsub (-K))
    intro x hx
    have := abs_le.1 (hb x (by rwa [interior_Icc] at hx))
    have e := Real.exp_pos (-K * x)
    nlinarith
  have hEs := hE s hs
  rcases le_total s t with hst | hst
  · have := m2 hs ht hst
    simp only at this
    have h3 : E t ≤ E s * Real.exp (-K * s) * Real.exp (K * t) := by
      calc E t = E t * Real.exp (-K * t) * Real.exp (K * t) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := by gcongr
    rw [mul_assoc, ← Real.exp_add, mul_comm] at h3
    refine h3.trans ?_
    gcongr
    nlinarith [hs.1, ht.2]
  · have := m1 ht hs hst
    simp only at this
    have h3 : E t ≤ E s * Real.exp (K * s) * Real.exp (-K * t) := by
      calc E t = E t * Real.exp (K * t) * Real.exp (-K * t) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := by gcongr
    rw [mul_assoc, ← Real.exp_add, mul_comm] at h3
    refine h3.trans ?_
    gcongr
    nlinarith [hs.2, ht.1]

lemma clamp_lip (M : ℝ) : LipschitzWith 1 (fun x : ℝ => max (-M) (min M x)) := by
  have := (LipschitzWith.id (α := ℝ)).const_min M
  exact this.const_max (-M)

lemma clamp_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |max (-M) (min M x)| ≤ |x| := by
  rcases le_total M x with h | h <;> rcases le_total (-M) (min M x) with h' | h' <;>
    simp_all [abs_le, le_abs] <;> grind

lemma clamp_abs' {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |max (-M) (min M x)| ≤ M := by
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_eq {M : ℝ} {x : ℝ} (h : |x| ≤ M) : max (-M) (min M x) = x := by
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma linear_ode {T Q : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 T))
    (hQ : ∀ t ∈ Icc 0 T, |q t| ≤ Q) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 T) (x0 y0 : ℝ) :
    ∃ u v : ℝ → ℝ, u t0 = x0 ∧ v t0 = y0 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (v t) (Icc 0 T) t ∧ HasDerivWithinAt v (-(q t * u t)) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht0.1.trans ht0.2
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ t0 ht0)
  set B : ℝ := Real.exp ((1 + Q) * (T - 0)) * (x0 ^ 2 + y0 ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set M : ℝ := 1 + B with hM
  have hM0 : 0 ≤ M := by positivity
  set cl : ℝ → ℝ := fun x => max (-M) (min M x) with hcl
  have hclL : LipschitzWith 1 cl := clamp_lip M
  set f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (cl p.2, -(q t * cl p.1)) with hf
  obtain ⟨Lc, hLc⟩ : ∃ r : NNReal, (r : ℝ) = (1 + Q) * M := ⟨⟨(1 + Q) * M, by positivity⟩, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ r : NNReal, (r : ℝ) = T := ⟨⟨T, hT⟩, rfl⟩
  have hPL : IsPicardLindelof f (⟨t0, ht0⟩ : Icc 0 T) (x0, y0)
      (Lc * T') 0 Lc (max 1 ⟨Q, hQ0⟩) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.prodMk
      · apply LipschitzWith.of_dist_le_mul
        intro a b
        have h1 := hclL.dist_le_mul a.2 b.2
        have h2 : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
        simp only [NNReal.coe_one, one_mul] at h1 ⊢
        exact h1.trans h2
      · apply LipschitzWith.of_dist_le_mul
        intro a b
        have h1 := hclL.dist_le_mul a.1 b.1
        have h2 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
        rw [Real.dist_eq] at h1 ⊢
        have e : -(q t * cl a.1) - -(q t * cl b.1) = -(q t * (cl a.1 - cl b.1)) := by ring
        rw [e, abs_neg, abs_mul]
        have h3 := hQ t ht
        simp only [NNReal.coe_one, one_mul] at h1
        show _ ≤ Q * _
        gcongr
        linarith
    · intro x _
      apply ContinuousOn.prodMk continuousOn_const
      exact (hq.mul continuousOn_const).neg
    · intro t ht x _
      have h1 := clamp_abs' hM0 x.1
      have h2 := clamp_abs' hM0 x.2
      have h3 := hQ t ht
      rw [hLc]
      show max ‖_‖ ‖_‖ ≤ (1 + Q) * M
      apply max_le
      · rw [Real.norm_eq_abs]; nlinarith
      · rw [Real.norm_eq_abs, abs_neg, abs_mul]
        calc |q t| * |cl x.1| ≤ Q * M := by gcongr
          _ ≤ _ := by nlinarith
    · rw [NNReal.coe_mul, NNReal.coe_zero, sub_zero, sub_zero, hT']
      apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
      apply max_le
      · show T - t0 ≤ T
        linarith [ht0.1]
      · exact ht0.2
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => (α t).1) (cl (α t).2) (Icc 0 T) t := by
    intro t ht
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht)
    exact this
  have hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => (α t).2) (-(q t * cl (α t).1)) (Icc 0 T) t := by
    intro t ht
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht)
    exact this
  have hα0' : α t0 = (x0, y0) := hα0
  have hbound : ∀ t ∈ Icc 0 T, (α t).1 ^ 2 + (α t).2 ^ 2 ≤ B := by
    intro t ht
    have := gron (E := fun t => (α t).1 ^ 2 + (α t).2 ^ 2)
      (E' := fun t => 2 * (α t).1 * cl (α t).2 + 2 * (α t).2 * (-(q t * cl (α t).1)))
      (α := 0) (β := T) (K := 1 + Q) (by positivity) ?_ ?_ ?_ ht0 ht
    · simp only [hα0'] at this
      exact this
    · intro t ht
      have := ((hu t ht).fun_pow 2).fun_add ((hv t ht).fun_pow 2)
      refine this.congr_deriv ?_
      norm_num
    · intro t _; positivity
    · intro t ht'
      have ht := Ioo_subset_Icc_self ht'
      have a1 := clamp_abs hM0 (α t).1
      have a2 := clamp_abs hM0 (α t).2
      have a3 := hQ t ht
      calc |2 * (α t).1 * cl (α t).2 + 2 * (α t).2 * (-(q t * cl (α t).1))|
          ≤ |2 * (α t).1 * cl (α t).2| + |2 * (α t).2 * (-(q t * cl (α t).1))| := abs_add_le _ _
        _ = 2 * |(α t).1| * |cl (α t).2| + 2 * |(α t).2| * (|q t| * |cl (α t).1|) := by
            simp [abs_mul]
        _ ≤ 2 * |(α t).1| * |(α t).2| + 2 * |(α t).2| * (Q * |(α t).1|) := by gcongr
        _ = (1 + Q) * (2 * |(α t).1| * |(α t).2|) := by ring
        _ ≤ (1 + Q) * (|(α t).1| ^ 2 + |(α t).2| ^ 2) := by
            gcongr; exact two_mul_le_add_sq _ _
        _ = _ := by simp
  have hle : ∀ x : ℝ, x ^ 2 ≤ B → cl x = x := by
    intro x hx
    apply clamp_eq
    rw [hM]
    nlinarith [sq_abs x, abs_nonneg x]
  refine ⟨fun t => (α t).1, fun t => (α t).2, by simp [hα0'], by simp [hα0'], fun t ht => ⟨?_, ?_⟩⟩
  · have := hu t ht
    rwa [hle _ (by nlinarith [hbound t ht, sq_nonneg (α t).1])] at this
  · have := hv t ht
    rwa [hle _ (by nlinarith [hbound t ht, sq_nonneg (α t).2])] at this

lemma glue {f f' : ℝ → ℝ} {A B : ℝ}
    (hd : ∀ z ∈ Icc A B, HasDerivAt f (f' z) z) (h1 : f A = 0) (h2 : f B = 0)
    (h3 : f' A = 0) (h4 : f' B = 0) (z : ℝ) :
    HasDerivAt ((Icc A B).indicator f) ((Icc A B).indicator f' z) z := by
  by_cases hz : z ∈ Icc A B
  · rw [indicator_of_mem hz]
    have key : f z = 0 → f' z = 0 → HasDerivAt ((Icc A B).indicator f) (f' z) z := by
      intro e1 e2
      have h := hd z hz
      rw [hasDerivAt_iff_isLittleO] at h ⊢
      rw [indicator_of_mem hz]
      have h5 : ∀ x, ‖(Icc A B).indicator f x - f z - (x - z) • f' z‖
          ≤ ‖f x - f z - (x - z) • f' z‖ := by
        intro x
        rw [e1, e2]
        simp only [sub_zero, smul_zero]
        exact norm_indicator_le_norm_self _ _
      exact (Asymptotics.isBigO_of_le _ h5).trans_isLittleO h
    rcases eq_or_lt_of_le hz.1 with h | h
    · subst h; exact key h1 h3
    rcases eq_or_lt_of_le hz.2 with h' | h'
    · subst h'; exact key h2 h4
    · refine (hd z hz).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      rw [indicator_of_mem (Ioo_subset_Icc_self hx)]
  · rw [indicator_of_notMem hz]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx
    rw [indicator_of_notMem hx]

noncomputable def q0 (O z : ℝ) : ℝ :=
  O * (6 * Real.cos z * Real.sin z ^ 3) / z + (O ^ 2 * Real.sin z ^ 8 - O * Real.sin z ^ 4) / z ^ 2
noncomputable def q1 (O z : ℝ) : ℝ :=
  O * (18 * Real.cos z ^ 2 * Real.sin z ^ 2 - 6 * Real.sin z ^ 4) / z
  - O * (6 * Real.cos z * Real.sin z ^ 3) / z ^ 2
  + (O ^ 2 * (8 * Real.sin z ^ 7 * Real.cos z) - O * (4 * Real.sin z ^ 3 * Real.cos z)) / z ^ 2
  - 2 * (O ^ 2 * Real.sin z ^ 8 - O * Real.sin z ^ 4) / z ^ 3
noncomputable def q2 (O z : ℝ) : ℝ :=
  O * (36 * Real.cos z ^ 3 * Real.sin z - 60 * Real.cos z * Real.sin z ^ 3) / z
  - 2 * O * (18 * Real.cos z ^ 2 * Real.sin z ^ 2 - 6 * Real.sin z ^ 4) / z ^ 2
  + 2 * O * (6 * Real.cos z * Real.sin z ^ 3) / z ^ 3
  + (O ^ 2 * (56 * Real.sin z ^ 6 * Real.cos z ^ 2 - 8 * Real.sin z ^ 8)
      - O * (12 * Real.sin z ^ 2 * Real.cos z ^ 2 - 4 * Real.sin z ^ 4)) / z ^ 2
  - 4 * (O ^ 2 * (8 * Real.sin z ^ 7 * Real.cos z) - O * (4 * Real.sin z ^ 3 * Real.cos z)) / z ^ 3
  + 6 * (O ^ 2 * Real.sin z ^ 8 - O * Real.sin z ^ 4) / z ^ 4

lemma hq0 (O z : ℝ) (hz : z ≠ 0) : HasDerivAt (q0 O) (q1 O z) z := by
  have hs := Real.hasDerivAt_sin z
  have hc := Real.hasDerivAt_cos z
  have hi := hasDerivAt_id z
  have h := ((((hc.const_mul 6).fun_mul (hs.fun_pow 3)).const_mul O).fun_div hi hz).fun_add
    ((((hs.fun_pow 8).const_mul (O ^ 2)).fun_sub ((hs.fun_pow 4).const_mul O)).fun_div
      (hi.fun_pow 2) (pow_ne_zero 2 hz))
  refine h.congr_deriv ?_
  unfold q1
  simp only [id]
  norm_num
  field_simp
  ring

lemma hq1 (O z : ℝ) (hz : z ≠ 0) : HasDerivAt (q1 O) (q2 O z) z := by
  have hs := Real.hasDerivAt_sin z
  have hc := Real.hasDerivAt_cos z
  have hi := hasDerivAt_id z
  have g1 := (((((hc.fun_pow 2).const_mul 18).fun_mul (hs.fun_pow 2)).fun_sub
    ((hs.fun_pow 4).const_mul 6)).const_mul O).fun_div hi hz
  have g2 := (((hc.const_mul 6).fun_mul (hs.fun_pow 3)).const_mul O).fun_div
    (hi.fun_pow 2) (pow_ne_zero 2 hz)
  have g3 := (((((hs.fun_pow 7).const_mul 8).fun_mul hc).const_mul (O ^ 2)).fun_sub
    ((((hs.fun_pow 3).const_mul 4).fun_mul hc).const_mul O)).fun_div
      (hi.fun_pow 2) (pow_ne_zero 2 hz)
  have g4 := ((((hs.fun_pow 8).const_mul (O ^ 2)).fun_sub ((hs.fun_pow 4).const_mul O)).const_mul 2).fun_div
      (hi.fun_pow 3) (pow_ne_zero 3 hz)
  have h := ((g1.fun_sub g2).fun_add g3).fun_sub g4
  refine h.congr_deriv ?_
  unfold q2
  simp only [id]
  norm_num
  field_simp
  ring

lemma hq2 (O : ℝ) {A B : ℝ} (hA : 0 < A) : ContinuousOn (q2 O) (Icc A B) := by
  intro z hz
  have hz0 : z ≠ 0 := (hA.trans_le hz.1).ne'
  apply ContinuousAt.continuousWithinAt
  unfold q2
  fun_prop (disch := positivity)

lemma ab1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
lemma ap1 {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) : |a ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha

lemma bq {O z : ℝ} (hO : 0 < O) (hz : 1 ≤ z) (hOz : O ≤ z) :
    |q0 O z| ≤ 300 * (O / z) ∧ z * |q1 O z| ≤ 300 * O ∧ z ^ 2 * |q2 O z| ≤ 300 * O * z := by
  have hz0 : 0 < z := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = O / z := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / z := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : |r| ≤ 1 := by rw [abs_of_pos hr0, hr, div_le_one hz0]; exact hOz
  have hi0 : 0 < i := by rw [hi]; positivity
  have hi1 : |i| ≤ 1 := by rw [abs_of_pos hi0, hi, div_le_one hz0]; exact hz
  have hs := Real.abs_sin_le_one z
  have hc := Real.abs_cos_le_one z
  have e0 : q0 O z = r * (6 * (Real.cos z * Real.sin z ^ 3) + r * Real.sin z ^ 8 - i * Real.sin z ^ 4) := by
    unfold q0; rw [hr, hi]; field_simp; ring
  have e1 : z * q1 O z = O * (18 * (Real.cos z ^ 2 * Real.sin z ^ 2) - 6 * Real.sin z ^ 4
      - 6 * (i * (Real.cos z * Real.sin z ^ 3)) + 8 * (r * (Real.sin z ^ 7 * Real.cos z))
      - 4 * (i * (Real.sin z ^ 3 * Real.cos z)) - 2 * (i * (r * Real.sin z ^ 8))
      + 2 * (i ^ 2 * Real.sin z ^ 4)) := by
    unfold q1; rw [hr, hi]; field_simp; ring
  have e2 : z ^ 2 * q2 O z = O * z * (36 * (Real.cos z ^ 3 * Real.sin z) - 60 * (Real.cos z * Real.sin z ^ 3)
      - 36 * (i * (Real.cos z ^ 2 * Real.sin z ^ 2)) + 12 * (i * Real.sin z ^ 4)
      + 12 * (i ^ 2 * (Real.cos z * Real.sin z ^ 3)) + 56 * (r * (Real.sin z ^ 6 * Real.cos z ^ 2))
      - 8 * (r * Real.sin z ^ 8) - 12 * (i * (Real.sin z ^ 2 * Real.cos z ^ 2)) + 4 * (i * Real.sin z ^ 4)
      - 32 * (i * (r * (Real.sin z ^ 7 * Real.cos z))) + 16 * (i ^ 2 * (Real.sin z ^ 3 * Real.cos z))
      + 6 * (i ^ 2 * (r * Real.sin z ^ 8)) - 6 * (i ^ 3 * Real.sin z ^ 4)) := by
    unfold q2; rw [hr, hi]; field_simp; ring
  have az : ∀ x, z * |x| = |z * x| := fun x => by rw [abs_mul, abs_of_pos hz0]
  have az2 : ∀ x, z ^ 2 * |x| = |z ^ 2 * x| := fun x => by rw [abs_mul, abs_of_pos (by positivity : 0 < z ^ 2)]
  generalize Real.sin z = s at *
  generalize Real.cos z = c at *
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, ← hr, abs_mul, abs_of_pos hr0, mul_comm]
    gcongr
    have b1 := abs_le.1 (ab1 hc (ap1 hs 3))
    have b2 := abs_le.1 (ab1 hr1 (ap1 hs 8))
    have b3 := abs_le.1 (ab1 hi1 (ap1 hs 4))
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  · rw [az, e1, abs_mul, abs_of_pos hO, mul_comm]
    gcongr
    have b1 := abs_le.1 (ab1 (ap1 hc 2) (ap1 hs 2))
    have b2 := abs_le.1 (ap1 hs 4)
    have b3 := abs_le.1 (ab1 hi1 (ab1 hc (ap1 hs 3)))
    have b4 := abs_le.1 (ab1 hr1 (ab1 (ap1 hs 7) hc))
    have b5 := abs_le.1 (ab1 hi1 (ab1 (ap1 hs 3) hc))
    have b6 := abs_le.1 (ab1 hi1 (ab1 hr1 (ap1 hs 8)))
    have b7 := abs_le.1 (ab1 (ap1 hi1 2) (ap1 hs 4))
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2]
  · rw [az2, e2, abs_mul, abs_of_pos (by positivity : 0 < O * z), mul_assoc 300 O z, mul_comm 300]
    gcongr
    have b1 := abs_le.1 (ab1 (ap1 hc 3) hs)
    have b2 := abs_le.1 (ab1 hc (ap1 hs 3))
    have b3 := abs_le.1 (ab1 hi1 (ab1 (ap1 hc 2) (ap1 hs 2)))
    have b4 := abs_le.1 (ab1 hi1 (ap1 hs 4))
    have b5 := abs_le.1 (ab1 (ap1 hi1 2) (ab1 hc (ap1 hs 3)))
    have b6 := abs_le.1 (ab1 hr1 (ab1 (ap1 hs 6) (ap1 hc 2)))
    have b7 := abs_le.1 (ab1 hr1 (ap1 hs 8))
    have b8 := abs_le.1 (ab1 hi1 (ab1 (ap1 hs 2) (ap1 hc 2)))
    have b9 := abs_le.1 (ab1 hi1 (ab1 hr1 (ab1 (ap1 hs 7) hc)))
    have b10 := abs_le.1 (ab1 (ap1 hi1 2) (ab1 (ap1 hs 3) hc))
    have b11 := abs_le.1 (ab1 (ap1 hi1 2) (ab1 hr1 (ap1 hs 8)))
    have b12 := abs_le.1 (ab1 (ap1 hi1 3) (ap1 hs 4))
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2]

lemma growH {O A : ℝ} (hO : 0 < O) {Φ : ℝ → ℝ} {B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (hsA : Real.sin A = 0) (hsB : Real.sin B = 0)
    (hΦ : ∀ z ∈ Icc A B, HasDerivAt Φ (O * (Real.sin z ^ 4 / z)) z) :
    Φ A + O * (3 / 8 * Real.log (B / A) - 1) ≤ Φ B := by
  have hd : ∀ z ∈ Icc A B, HasDerivAt
      (fun z => Φ z - O * (3 / 8 * Real.log z - (Real.sin z * Real.cos z * (3 + 2 * Real.sin z ^ 2) / 8) / z + 1 / z))
      (O * ((1 - (Real.sin z * Real.cos z * (3 + 2 * Real.sin z ^ 2) / 8)) / z ^ 2)
        - O * (3 / 8 / z * 0)) z := by
    intro z hz
    have hz0 : z ≠ 0 := by have := hz.1; intro h; linarith
    have hs := Real.hasDerivAt_sin z
    have hc := Real.hasDerivAt_cos z
    have hi := hasDerivAt_id z
    have h1 := (Real.hasDerivAt_log hz0).const_mul (3 / 8)
    have h2 := (((hs.fun_mul hc).fun_mul (((hs.fun_pow 2).const_mul 2).const_add 3)).div_const 8).fun_div hi hz0
    have h3 := (hasDerivAt_const z (1 : ℝ)).fun_div hi hz0
    have h := (hΦ z hz).fun_sub (((h1.fun_sub h2).fun_add h3).const_mul O)
    refine h.congr_deriv ?_
    have e : Real.cos z ^ 2 = 1 - Real.sin z ^ 2 := by linarith [Real.sin_sq_add_cos_sq z]
    simp only [id]
    norm_num
    field_simp
    ring_nf
    simp only [e]
    ring
  have mono : MonotoneOn
      (fun z => Φ z - O * (3 / 8 * Real.log z - (Real.sin z * Real.cos z * (3 + 2 * Real.sin z ^ 2) / 8) / z + 1 / z)) (Icc A B) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    have hz1 := (interior_subset hz).1
    have b1 := abs_le.1 (Real.abs_sin_le_one z)
    have b2 := abs_le.1 (Real.abs_cos_le_one z)
    have b3 : |Real.sin z * Real.cos z| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one z) (abs_nonneg _) (Real.abs_cos_le_one z)
    have b4 : Real.sin z ^ 2 ≤ 1 := Real.sin_sq_le_one z
    have b5 : Real.sin z * Real.cos z * (3 + 2 * Real.sin z ^ 2) ≤ 1 * (3 + 2 * 1) := by
      have : 0 ≤ Real.sin z ^ 2 := sq_nonneg _
      gcongr
      exact (abs_le.1 b3).2
    have : 0 ≤ (1 - (Real.sin z * Real.cos z * (3 + 2 * Real.sin z ^ 2) / 8)) / z ^ 2 := by
      apply div_nonneg _ (sq_nonneg _)
      linarith
    rw [mul_zero, mul_zero, sub_zero]
    positivity
  have h := mono (left_mem_Icc.2 hAB) (right_mem_Icc.2 hAB) hAB
  simp only [hsA, hsB] at h
  have hB0 : 0 < 1 / B := by have : 0 < B := by linarith
                             positivity
  have hA1 : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; exact hA
  rw [Real.log_div (by linarith) (by linarith)]
  have h6 : O * (1 / A) ≤ O * 1 := by gcongr
  have h7 : 0 ≤ O * (1 / B) := by positivity
  ring_nf at h h6 h7 ⊢
  linarith

lemma activator0 {O : ℝ} {m M : ℕ} (hO : 0 < O) (hm : 1 ≤ m) (hmM : m ≤ M) (hOm : O ≤ m) :
    ∃ p p1 p2 w w1 : ℝ → ℝ,
      (∀ t, HasDerivAt p (p1 t) t) ∧ (∀ t, HasDerivAt p1 (p2 t) t) ∧ Continuous p2 ∧
      (∀ t ∉ Icc (Real.pi * m) (Real.pi * M), p t = 0 ∧ p1 t = 0 ∧ p2 t = 0) ∧
      (∀ t, |p t| ≤ 300 * (O / m)) ∧
      (∀ t ∈ Icc (Real.pi * m) (Real.pi * M), t * |p1 t| ≤ 300 * O) ∧
      (∀ t ∈ Icc (Real.pi * m) (Real.pi * M), t ^ 2 * |p2 t| ≤ 300 * O * (Real.pi * M)) ∧
      (∀ t ∈ Icc (Real.pi * m) (Real.pi * M), HasDerivAt w (w1 t) t ∧
        HasDerivAt w1 (-((1 - p t) * w t)) t) ∧
      w (Real.pi * m) = 0 ∧ w1 (Real.pi * m) ^ 2 = 1 ∧
      Real.exp (2 * O * (3 / 8 * Real.log (M / m) - 1)) ≤ w1 (Real.pi * M) ^ 2 := by
  have hpi := Real.pi_gt_three
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  have hmA : (m : ℝ) ≤ Real.pi * m := by nlinarith
  have hsA : Real.sin (Real.pi * m) = 0 := by rw [mul_comm]; exact Real.sin_nat_mul_pi m
  have hsB : Real.sin (Real.pi * M) = 0 := by rw [mul_comm]; exact Real.sin_nat_mul_pi M
  have hAB : Real.pi * m ≤ Real.pi * M := by gcongr
  have hcA : Real.cos (Real.pi * m) ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq (Real.pi * m); rw [hsA] at this; linarith
  have hcB : Real.cos (Real.pi * M) ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq (Real.pi * M); rw [hsB] at this; linarith
  have hlog : Real.log (Real.pi * M / (Real.pi * m)) = Real.log (M / m) := by
    rw [mul_div_mul_left _ _ Real.pi_ne_zero]
  have hOA : O ≤ Real.pi * m := hOm.trans hmA
  have hOmA : O / (Real.pi * m) ≤ O / m := by gcongr
  have hA : 1 ≤ Real.pi * m := hm'.trans hmA
  have z0 : ∀ z, Real.sin z = 0 → q0 O z = 0 ∧ q1 O z = 0 ∧ q2 O z = 0 := by
    intro z hz; simp [q0, q1, q2, hz]
  generalize Real.pi * m = A at *
  generalize Real.pi * M = B at *
  have hne : ∀ z ∈ Icc A B, z ≠ 0 := fun z hz h => by have := hz.1; linarith
  have hcont : Continuous (fun s : ℝ => Real.sin s ^ 4 / max s 1) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    have : 1 ≤ max x 1 := le_max_right _ _
    intro h; linarith
  obtain ⟨Φ, hΦ0, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ A = 0 ∧ ∀ z ∈ Icc A B, HasDerivAt Φ (O * (Real.sin z ^ 4 / z)) z := by
    refine ⟨fun z => O * ∫ s in A..z, Real.sin s ^ 4 / max s 1, by simp, fun z hz => ?_⟩
    have := (hcont.integral_hasStrictDerivAt A z).hasDerivAt.const_mul O
    rwa [max_eq_left (hA.trans hz.1)] at this
  have hgrow := growH hO hA hAB hsA hsB hΦ
  refine ⟨(Icc A B).indicator (q0 O), (Icc A B).indicator (q1 O), (Icc A B).indicator (q2 O),
    fun z => Real.sin z * Real.exp (Φ z),
    fun z => (Real.cos z + Real.sin z * (O * (Real.sin z ^ 4 / z))) * Real.exp (Φ z),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact glue (fun z hz => hq0 O z (hne z hz)) (z0 A hsA).1 (z0 B hsB).1 (z0 A hsA).2.1 (z0 B hsB).2.1
  · exact glue (fun z hz => hq1 O z (hne z hz)) (z0 A hsA).2.1 (z0 B hsB).2.1 (z0 A hsA).2.2 (z0 B hsB).2.2
  · apply continuous_indicator
    · intro z hz
      rw [frontier_Icc hAB] at hz
      rcases hz with h | h
      · rw [h]; exact (z0 A hsA).2.2
      · rw [h]; exact (z0 B hsB).2.2
    · rw [closure_Icc]; exact hq2 O (by linarith)
  · intro t ht; simp [indicator_of_notMem ht]
  · intro t
    by_cases ht : t ∈ Icc A B
    · rw [indicator_of_mem ht]
      refine (bq hO (hA.trans ht.1) (hOA.trans ht.1)).1.trans ?_
      have : O / t ≤ O / A := by have := ht.1; gcongr
      linarith
    · rw [indicator_of_notMem ht, abs_zero]; positivity
  · intro t ht
    rw [indicator_of_mem ht]
    exact (bq hO (hA.trans ht.1) (hOA.trans ht.1)).2.1
  · intro t ht
    rw [indicator_of_mem ht]
    refine (bq hO (hA.trans ht.1) (hOA.trans ht.1)).2.2.trans ?_
    have := ht.2
    gcongr
  · intro z hz
    have hz0 := hne z hz
    have hs := Real.hasDerivAt_sin z
    have hc := Real.hasDerivAt_cos z
    have hi := hasDerivAt_id z
    have he := (hΦ z hz).exp
    rw [indicator_of_mem hz]
    constructor
    · refine (hs.fun_mul he).congr_deriv ?_
      ring
    · have h1 := (hc.fun_add (hs.fun_mul (((hs.fun_pow 4).fun_div hi hz0).const_mul O))).fun_mul he
      refine h1.congr_deriv ?_
      unfold q0
      simp only [id]
      norm_num
      field_simp
      ring
  · simp [hsA]
  · simp [hsA, hΦ0, hcA]
  · simp only [hsB, zero_mul, add_zero]
    rw [mul_pow, hcB, one_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    rw [hΦ0, hlog] at hgrow
    push_cast
    linarith

lemma activator {γ l O : ℝ} {m M : ℕ} (hγ : 0 < γ) (hl : 0 < l) (hO : 0 < O) (hm : 1 ≤ m)
    (hmM : m ≤ M) (hOm : O ≤ m) {a b : ℝ} (ha : a = Real.pi * m / (γ * l))
    (hb : b = Real.pi * M / (γ * l)) :
    ∃ p p1 p2 w w1 : ℝ → ℝ,
      (∀ t, HasDerivAt p (p1 t) t) ∧ (∀ t, HasDerivAt p1 (p2 t) t) ∧ Continuous p2 ∧
      (∀ t ∉ Icc a b, p t = 0 ∧ p1 t = 0 ∧ p2 t = 0) ∧
      (∀ t, |p t| ≤ γ ^ 2 * 300 * O / m) ∧
      (∀ t ∈ Icc a b, t * |p1 t| ≤ γ ^ 2 * 300 * O) ∧
      (∀ t ∈ Icc a b, t ^ 2 * |p2 t| ≤ γ ^ 2 * 300 * O * (Real.pi * M)) ∧
      (∀ t ∈ Icc a b, HasDerivAt w (w1 t) t ∧
        HasDerivAt w1 (-(l ^ 2 * (γ ^ 2 - p t) * w t)) t) ∧
      w a = 0 ∧ w1 a ^ 2 = 1 ∧
      Real.exp (2 * O * (3 / 8 * Real.log (M / m) - 1)) ≤ w1 b ^ 2 := by
  obtain ⟨p, p1, p2, w, w1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    activator0 hO hm hmM hOm
  have hg : 0 < γ * l := by positivity
  have hmem : ∀ t, t ∈ Icc a b ↔ γ * l * t ∈ Icc (Real.pi * m) (Real.pi * M) := by
    intro t
    rw [ha, hb, mem_Icc, mem_Icc, div_le_iff₀ hg, le_div_iff₀ hg, mul_comm t]
  have ea : γ * l * a = Real.pi * m := by rw [ha]; field_simp
  have eb : γ * l * b = Real.pi * M := by rw [hb]; field_simp
  have hlin : ∀ t : ℝ, HasDerivAt (fun t => γ * l * t) (γ * l) t := by
    intro t; simpa using (hasDerivAt_id t).const_mul (γ * l)
  refine ⟨fun t => γ ^ 2 * p (γ * l * t), fun t => γ ^ 2 * (p1 (γ * l * t) * (γ * l)),
    fun t => γ ^ 2 * (p2 (γ * l * t) * (γ * l) * (γ * l)), fun t => w (γ * l * t) / (γ * l),
    fun t => w1 (γ * l * t), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ((h1 _).comp t (hlin t)).const_mul _
  · intro t
    exact (((h2 _).comp t (hlin t)).mul_const (γ * l)).const_mul _
  · fun_prop
  · intro t ht
    rw [hmem] at ht
    obtain ⟨e1, e2, e3⟩ := h4 _ ht
    simp [e1, e2, e3]
  · intro t
    rw [abs_mul, abs_of_pos (by positivity : 0 < γ ^ 2)]
    calc γ ^ 2 * |p (γ * l * t)| ≤ γ ^ 2 * (300 * (O / m)) := by gcongr; exact h5 _
      _ = _ := by ring
  · intro t ht
    rw [hmem] at ht
    calc t * |γ ^ 2 * (p1 (γ * l * t) * (γ * l))| = γ ^ 2 * (γ * l * t * |p1 (γ * l * t)|) := by
          rw [abs_mul, abs_mul, abs_of_pos hg, abs_of_pos (by positivity : 0 < γ ^ 2)]; ring
      _ ≤ γ ^ 2 * (300 * O) := mul_le_mul_of_nonneg_left (h6 _ ht) (by positivity)
      _ = _ := by ring
  · intro t ht
    rw [hmem] at ht
    calc t ^ 2 * |γ ^ 2 * (p2 (γ * l * t) * (γ * l) * (γ * l))|
          = γ ^ 2 * ((γ * l * t) ^ 2 * |p2 (γ * l * t)|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hg, abs_of_pos (by positivity : 0 < γ ^ 2)]; ring
      _ ≤ γ ^ 2 * (300 * O * (Real.pi * M)) := mul_le_mul_of_nonneg_left (h7 _ ht) (by positivity)
      _ = _ := by ring
  · intro t ht
    rw [hmem] at ht
    obtain ⟨e1, e2⟩ := h8 _ ht
    constructor
    · refine ((e1.comp t (hlin t)).div_const (γ * l)).congr_deriv ?_
      field_simp
    · refine (e2.comp t (hlin t)).congr_deriv ?_
      field_simp
  · simp only [ea, h9, zero_div]
  · simp only [ea, h10]
  · simp only [eb]; exact h11

lemma stage {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ) {ω ψ : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioc 0 T, 0 < ω t ∧ 0 < ψ t)
    (hω : AntitoneOn ω (Ioc 0 T)) (hψ : AntitoneOn ψ (Ioc 0 T))
    (h1 : Tendsto ω (𝓝[>] 0) atTop)
    (h2 : Tendsto (fun t => ω t * ψ t / |Real.log t|) (𝓝[>] 0) atTop)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (N : ℕ) :
    ∃ l0 : ℝ, ∀ l : ℝ, l0 ≤ l → ∃ (a b : ℝ) (p p1 p2 w w1 : ℝ → ℝ),
      0 < a ∧ a ≤ b ∧ b < δ ∧ b ≤ T ∧
      (∀ t, HasDerivAt p (p1 t) t) ∧ (∀ t, HasDerivAt p1 (p2 t) t) ∧ Continuous p2 ∧
      (∀ t ∉ Icc a b, p t = 0 ∧ p1 t = 0 ∧ p2 t = 0) ∧
      (∀ t, |p t| ≤ δ) ∧
      (∀ t ∈ Icc a b, |p1 t| ≤ ω t / t) ∧
      (∀ t ∈ Icc a b, |p2 t| ≤ ω t ^ 2 * Real.exp (ψ t) / t ^ 2) ∧
      (∀ t ∈ Icc a b, HasDerivAt w (w1 t) t ∧
        HasDerivAt w1 (-(l ^ 2 * (γ ^ 2 - p t) * w t)) t) ∧
      w a = 0 ∧ w1 a ^ 2 = 1 ∧ R * l ^ N ≤ w1 b ^ 2 := by
  obtain ⟨K0, hK0, hpar⟩ := params (γ ^ 2 * 300) δ γ R N (by positivity) hδ hγ hR
  have hτ : Tendsto (fun l : ℝ => Real.exp (-(Real.log l / 2))) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · apply Real.tendsto_exp_atBot.comp
      apply tendsto_neg_atTop_atBot.comp
      exact Real.tendsto_log_atTop.atTop_div_const (by norm_num)
    · exact Eventually.of_forall fun l => Real.exp_pos _
  have ev : ∀ᶠ l : ℝ in atTop, 0 < l ∧ K0 ≤ Real.log l ∧ K0 ≤ ω (Real.exp (-(Real.log l / 2))) ∧
      2 * K0 ≤ ω (Real.exp (-(Real.log l / 2))) * ψ (Real.exp (-(Real.log l / 2)))
        / |Real.log (Real.exp (-(Real.log l / 2)))| ∧
      Real.exp (-(Real.log l / 2)) < δ ∧ Real.exp (-(Real.log l / 2)) < T := by
    refine (eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.eventually_ge_atTop K0).and
      ((hτ.eventually (h1.eventually_ge_atTop K0)).and
      ((hτ.eventually (h2.eventually_ge_atTop (2 * K0))).and
      ((hτ.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hδ))).and
        (hτ.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hT)))))))
  obtain ⟨l0, hl0⟩ := eventually_atTop.1 ev
  refine ⟨l0, fun l hl => ?_⟩
  obtain ⟨hlpos, hL, hw, hws, hτδ, hτT⟩ := hl0 l hl
  set L := Real.log l with hLdef
  set τ := Real.exp (-(L / 2)) with hτdef
  have hτ0 : 0 < τ := Real.exp_pos _
  have hL0 : 0 < L := by linarith
  have hτmem : τ ∈ Ioc 0 T := ⟨hτ0, hτT.le⟩
  have hs := (hpos τ hτmem).2
  have hws' : K0 * L ≤ ω τ * ψ τ := by
    rw [hτdef, Real.log_exp, abs_neg, abs_of_pos (by positivity), ← hτdef,
      le_div_iff₀ (by positivity)] at hws
    linarith
  obtain ⟨O, m, M, hO, hm, hmM, hOm, q1, q2, q3, q4, q5⟩ := hpar L (ω τ) (ψ τ) hL hw hs hws'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  have hpi := Real.pi_pos
  obtain ⟨p, p1, p2, w, w1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ :=
    activator hγ hlpos hO hm hmM hOm rfl rfl
  have hel : l = Real.exp L := by rw [hLdef, Real.exp_log hlpos]
  have hbτ : Real.pi * M / (γ * l) ≤ τ := by
    rw [div_le_iff₀ (by positivity)]
    refine q4.trans (le_of_eq ?_)
    calc γ * Real.exp (L / 2) = γ * (Real.exp (-(L / 2)) * Real.exp L) := by
          rw [← Real.exp_add]; ring_nf
      _ = τ * (γ * l) := by rw [← hel]; ring
  have ha0 : 0 < Real.pi * m / (γ * l) := by positivity
  have hab : Real.pi * m / (γ * l) ≤ Real.pi * M / (γ * l) := by gcongr
  have hmono : ∀ t ∈ Icc (Real.pi * m / (γ * l)) (Real.pi * M / (γ * l)), 0 < t ∧ ω τ ≤ ω t ∧ ψ τ ≤ ψ t := by
    intro t ht
    have t0 := ha0.trans_le ht.1
    have t1 := ht.2.trans hbτ
    have tm : t ∈ Ioc 0 T := ⟨t0, t1.trans hτT.le⟩
    exact ⟨t0, hω tm hτmem t1, hψ tm hτmem t1⟩
  refine ⟨_, _, p, p1, p2, w, w1, ha0, hab, hbτ.trans_lt hτδ, hbτ.trans hτT.le, e1, e2, e3, e4,
    ?_, ?_, ?_, e8, e9, e10, ?_⟩
  · intro t
    refine (e5 t).trans ?_
    rw [div_le_iff₀ hm0]; exact q1
  · intro t ht
    obtain ⟨t0, i1, _⟩ := hmono t ht
    rw [le_div_iff₀ t0, mul_comm]
    exact (e6 t ht).trans (q2.trans i1)
  · intro t ht
    obtain ⟨t0, i1, i2⟩ := hmono t ht
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (e7 t ht).trans (q3.trans ?_)
    have : 0 < ω τ := by linarith
    gcongr
  · refine le_trans (le_of_eq ?_) ((Real.exp_le_exp.2 q5).trans e11)
    rw [Real.exp_add, Real.exp_log hR, Real.exp_nat_mul, ← hel]

/-- one stage of the construction -/
structure St where
  n : ℕ
  a : ℝ
  b : ℝ
  p : ℝ → ℝ
  p1 : ℝ → ℝ
  p2 : ℝ → ℝ
  w : ℝ → ℝ
  w1 : ℝ → ℝ

structure Stage (lam : ℕ → ℝ) (T γ μ₁ μ₂ : ℝ) (ω ψ : ℝ → ℝ) (k : ℕ) (s s' : St) : Prop where
  lt : lam s.n < lam s'.n
  ge : (k : ℝ) + 2 ≤ lam s'.n
  a0 : 0 < s'.a
  ab : s'.a ≤ s'.b
  ba : s'.b < s.a
  bk : s'.b < 1 / ((k : ℝ) + 1)
  bT : s'.b ≤ T
  d1 : ∀ t, HasDerivAt s'.p (s'.p1 t) t
  d2 : ∀ t, HasDerivAt s'.p1 (s'.p2 t) t
  cont : Continuous s'.p2
  off : ∀ t ∉ Icc s'.a s'.b, s'.p t = 0 ∧ s'.p1 t = 0 ∧ s'.p2 t = 0
  bd : ∀ t, |s'.p t| ≤ (μ₂ - μ₁) / 2
  bd' : ∀ t, |s'.p t| ≤ 1 / Real.sqrt (lam s.n)
  b1 : ∀ t ∈ Icc s'.a s'.b, |s'.p1 t| ≤ ω t / t
  b2 : ∀ t ∈ Icc s'.a s'.b, |s'.p2 t| ≤ ω t ^ 2 * Real.exp (ψ t) / t ^ 2
  ode : ∀ t ∈ Icc s'.a s'.b, HasDerivAt s'.w (s'.w1 t) t ∧
        HasDerivAt s'.w1 (-(lam s'.n * (γ ^ 2 - s'.p t) * s'.w t)) t
  wa : s'.w s'.a = 0
  w1a : s'.w1 s'.a ^ 2 = 1
  grow : Real.exp (ω s.a / s.a / μ₁ * T) * max 1 μ₂ * lam s'.n ^ (3 * k) ≤ s'.w1 s'.b ^ 2

lemma exists_seq {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hunb : ¬ BddAbove (range lam))
    {T γ μ₁ μ₂ : ℝ} (hT : 0 < T) (hγ : 0 < γ) (hμ : μ₁ < μ₂) {ω ψ : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioc 0 T, 0 < ω t ∧ 0 < ψ t)
    (hω : AntitoneOn ω (Ioc 0 T)) (hψ : AntitoneOn ψ (Ioc 0 T))
    (h1 : Tendsto ω (𝓝[>] 0) atTop)
    (h2 : Tendsto (fun t => ω t * ψ t / |Real.log t|) (𝓝[>] 0) atTop) :
    ∃ f : ℕ → St, (f 0).a = T ∧ ∀ k, Stage lam T γ μ₁ μ₂ ω ψ k (f k) (f (k + 1)) := by
  have step : ∀ (k : ℕ) (s : {s : St // 0 < s.a}), ∃ s' : {s : St // 0 < s.a},
      Stage lam T γ μ₁ μ₂ ω ψ k s.1 s'.1 := by
    rintro k ⟨s, hs⟩
    have hls := Real.sqrt_pos.2 (hlam s.n)
    set δ := min (min s.a (1 / ((k : ℝ) + 1))) (min ((μ₂ - μ₁) / 2) (1 / Real.sqrt (lam s.n))) with hδ
    have hδ0 : 0 < δ := by
      refine lt_min (lt_min hs (by positivity)) (lt_min (by linarith) (by positivity))
    obtain ⟨l0, hl0⟩ := stage hT hγ hpos hω hψ h1 h2 hδ0
      (R := Real.exp (ω s.a / s.a / μ₁ * T) * max 1 μ₂) (by positivity) (2 * (3 * k))
    obtain ⟨n, hn⟩ : ∃ n, max (lam s.n) (max (k + 2) (l0 ^ 2)) < lam n := by
      by_contra hcon
      push Not at hcon
      exact hunb ⟨_, by rintro _ ⟨n, rfl⟩; exact hcon n⟩
    have hn1 := (le_max_left _ _).trans_lt hn
    have hn2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
    have hn3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
    have hl : l0 ≤ Real.sqrt (lam n) := Real.le_sqrt_of_sq_le hn3.le
    have hsq : Real.sqrt (lam n) ^ 2 = lam n := Real.sq_sqrt (hlam n).le
    obtain ⟨a, b, p, p1, p2, w, w1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
      hl0 _ hl
    rw [hsq] at e12
    rw [pow_mul, hsq] at e15
    have hd1 : δ ≤ s.a := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : δ ≤ 1 / ((k : ℝ) + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hd3 : δ ≤ (μ₂ - μ₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd4 : δ ≤ 1 / Real.sqrt (lam s.n) := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨⟨⟨n, a, b, p, p1, p2, w, w1⟩, e1⟩, ⟨hn1, hn2.le, e1, e2, e3.trans_le hd1, e3.trans_le hd2, e4,
      e5, e6, e7, e8, fun t => (e9 t).trans hd3, fun t => (e9 t).trans hd4, e10, e11, e12, e13, e14, e15⟩⟩
  choose next hnext using step
  let g : ℕ → {s : St // 0 < s.a} := fun k =>
    Nat.rec ⟨⟨0, T, T, 0, 0, 0, 0, 0⟩, hT⟩ (fun k s => next k s) k
  exact ⟨fun k => (g k).1, rfl, fun k => hnext k (g k)⟩

lemma sq_deriv {u u' : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt u (u' t) s t) :
    HasDerivWithinAt (fun t => u t ^ 2) (2 * u t * u' t) s t := by
  refine (h.fun_pow 2).congr_deriv ?_
  norm_num

lemma component {T γ μ₁ μ₂ Λ a b D X : ℝ} {c c1 w w1 : ℝ → ℝ} (hΛ : 0 < Λ) (hγ : 0 < γ)
    (hμ : 0 < μ₁) (hc : ContinuousOn c (Icc 0 T)) (hcb : ∀ t ∈ Icc 0 T, μ₁ ≤ c t ∧ c t ≤ μ₂)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T) (hc1 : ∀ t, 0 < t → HasDerivAt c (c1 t) t)
    (hsm : ∀ t ∈ Ioo 0 a, |γ ^ 2 - c t| ≤ 1 / Real.sqrt Λ) (hD : ∀ t ∈ Ioo b T, |c1 t| ≤ D)
    (hD0 : 0 ≤ D)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w1 t) t ∧ HasDerivAt w1 (-(Λ * c t * w t)) t)
    (hwa : w a = 0) (hw1 : w1 a ^ 2 = 1)
    (hgr : Real.exp (D / μ₁ * T) * max 1 μ₂ * X ≤ w1 b ^ 2) :
    ∃ u v : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t ∧
        HasDerivWithinAt v (-(Λ * c t * u t)) (Icc 0 T) t) ∧
      v 0 ^ 2 + γ ^ 2 * Λ * u 0 ^ 2 ≤ Real.exp (T / γ) ∧
      ∀ t ∈ Icc b T, X ≤ v t ^ 2 + Λ * u t ^ 2 := by
  have hT : 0 ≤ T := by linarith
  have haT : a ∈ Icc 0 T := ⟨ha.le, hab.trans hbT⟩
  have hbT' : b ∈ Icc 0 T := ⟨by linarith, hbT⟩
  have hqb : ∀ t ∈ Icc 0 T, |Λ * c t| ≤ Λ * μ₂ := by
    intro t ht
    have h := hcb t ht
    rw [abs_of_pos (mul_pos hΛ (by linarith))]
    exact mul_le_mul_of_nonneg_left h.2 hΛ.le
  obtain ⟨u, v, hu0, hv0, huv⟩ := linear_ode (q := fun t => Λ * c t) (continuousOn_const.mul hc) hqb haT 0 (w1 a)
  have hμ₂ : 0 < μ₂ := by have := hcb a haT; linarith
  refine ⟨u, v, huv, ?_, ?_⟩
  · have hsub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc le_rfl haT.2
    have h := gron (α := 0) (β := a) (K := 1 / γ) (E := fun t => v t ^ 2 + γ ^ 2 * Λ * u t ^ 2)
      (E' := fun t => 2 * v t * (-(Λ * c t * u t)) + γ ^ 2 * Λ * (2 * u t * v t)) (by positivity)
      (fun t ht => ((sq_deriv (u' := fun t => -(Λ * c t * u t)) ((huv t (hsub ht)).2.mono hsub)).fun_add
        ((sq_deriv (u' := v) ((huv t (hsub ht)).1.mono hsub)).const_mul _)))
      (fun t _ => by positivity) ?_ (right_mem_Icc.2 ha.le) (left_mem_Icc.2 ha.le)
    · simp only [hu0, hv0, hw1] at h
      refine h.trans ?_
      rw [show (1 : ℝ) + γ ^ 2 * Λ * 0 ^ 2 = 1 by ring, mul_one]
      apply Real.exp_le_exp.2
      rw [sub_zero, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right haT.2 hγ.le
    · intro t ht
      have h1 := hsm t ht
      have hs := Real.sqrt_pos.2 hΛ
      have hs2 : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ.le
      have e : 2 * v t * (-(Λ * c t * u t)) + γ ^ 2 * Λ * (2 * u t * v t)
          = 2 * Λ * (γ ^ 2 - c t) * (u t * v t) := by ring
      rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Λ), abs_mul (u t)]
      calc 2 * Λ * |γ ^ 2 - c t| * (|u t| * |v t|)
          ≤ 2 * Λ * (1 / Real.sqrt Λ) * (|u t| * |v t|) := by gcongr
        _ = 1 / γ * (2 * (γ * Real.sqrt Λ * |u t|) * |v t|) := by
            field_simp
            rw [sq, hs2]
        _ ≤ 1 / γ * ((γ * Real.sqrt Λ * |u t|) ^ 2 + |v t| ^ 2) := by
            gcongr; exact two_mul_le_add_sq _ _
        _ = 1 / γ * (v t ^ 2 + γ ^ 2 * Λ * u t ^ 2) := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hΛ.le]; ring
  · -- agreement with `w` on `[a, b]`
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.le hbT
    have hdu : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => u t - w t) (v t - w1 t) (Icc a b) t :=
      fun t ht => ((huv t (hsub ht)).1.mono hsub).fun_sub (hw t ht).1.hasDerivWithinAt
    have hdv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => v t - w1 t)
        (-(Λ * c t * u t) - -(Λ * c t * w t)) (Icc a b) t :=
      fun t ht => ((huv t (hsub ht)).2.mono hsub).fun_sub (hw t ht).2.hasDerivWithinAt
    have h := gron (α := a) (β := b) (K := 1 + Λ * μ₂)
      (E := fun t => (u t - w t) ^ 2 + (v t - w1 t) ^ 2)
      (E' := fun t => 2 * (u t - w t) * (v t - w1 t)
        + 2 * (v t - w1 t) * (-(Λ * c t * u t) - -(Λ * c t * w t))) (by positivity)
      (fun t ht => ((sq_deriv (u' := fun t => v t - w1 t) (hdu t ht)).fun_add
        (sq_deriv (u' := fun t => -(Λ * c t * u t) - -(Λ * c t * w t)) (hdv t ht))))
      (fun t _ => by positivity) ?_ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    · simp only [hu0, hv0, hwa, sub_self] at h
      have hvb : v b = w1 b := by
        have : (v b - w1 b) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u b - w b)]
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
        linarith
      have hub : u b = w b := by
        have : (u b - w b) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v b - w1 b)]
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
        linarith
      intro t ht
      have hsub2 : Icc b T ⊆ Icc 0 T := Icc_subset_Icc hbT'.1 le_rfl
      have hb0 : 0 < b := by linarith
      have h' := gron (α := b) (β := T) (K := D / μ₁) (E := fun t => v t ^ 2 + Λ * (c t * u t ^ 2))
        (E' := fun t => 2 * v t * (-(Λ * c t * u t)) + Λ * (c1 t * u t ^ 2 + c t * (2 * u t * v t)))
        (by positivity)
        (fun t ht => ((sq_deriv (u' := fun t => -(Λ * c t * u t)) ((huv t (hsub2 ht)).2.mono hsub2)).fun_add
          (((hc1 t (hb0.trans_le ht.1)).hasDerivWithinAt.fun_mul
            (sq_deriv (u' := v) ((huv t (hsub2 ht)).1.mono hsub2))).const_mul _)))
        (fun t ht => by have := (hcb t (hsub2 ht)).1; have : 0 < c t := by linarith
                        positivity) ?_ ht (left_mem_Icc.2 hbT)
      · have hcT := hcb t (hsub2 ht)
        have hcbb := hcb b hbT'
        have hct : 0 < c t := by linarith
        have hcbp : 0 < c b := by linarith
        have g1 : w1 b ^ 2 ≤ v b ^ 2 + Λ * (c b * u b ^ 2) := by
          rw [hvb]; have : 0 ≤ Λ * (c b * u b ^ 2) := by positivity
          linarith
        have g2 : v t ^ 2 + Λ * (c t * u t ^ 2) ≤ max 1 μ₂ * (v t ^ 2 + Λ * u t ^ 2) := by
          have : 1 * v t ^ 2 ≤ max 1 μ₂ * v t ^ 2 := by gcongr; exact le_max_left _ _
          have : Λ * (c t * u t ^ 2) ≤ Λ * (max 1 μ₂ * u t ^ 2) := by
            gcongr; exact hcT.2.trans (le_max_right _ _)
          linarith
        have g3 : Real.exp (D / μ₁ * (T - b)) ≤ Real.exp (D / μ₁ * T) := by
          apply Real.exp_le_exp.2; gcongr; linarith
        have g4 : Real.exp (D / μ₁ * T) * max 1 μ₂ * X
            ≤ Real.exp (D / μ₁ * T) * max 1 μ₂ * (v t ^ 2 + Λ * u t ^ 2) := by
          calc _ ≤ w1 b ^ 2 := hgr
            _ ≤ _ := g1
            _ ≤ Real.exp (D / μ₁ * (T - b)) * (v t ^ 2 + Λ * (c t * u t ^ 2)) := h'
            _ ≤ Real.exp (D / μ₁ * T) * (max 1 μ₂ * (v t ^ 2 + Λ * u t ^ 2)) := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left g4 (by positivity)
      · intro t ht
        have hh := hcb t (hsub2 (Ioo_subset_Icc_self ht))
        have hct : 0 < c t := by linarith
        have e : 2 * v t * (-(Λ * c t * u t)) + Λ * (c1 t * u t ^ 2 + c t * (2 * u t * v t))
          = c1 t * (Λ * u t ^ 2) := by ring
        rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Λ * u t ^ 2)]
        calc |c1 t| * (Λ * u t ^ 2) ≤ D * (Λ * u t ^ 2) := by gcongr; exact hD t ht
          _ = D / μ₁ * (Λ * (μ₁ * u t ^ 2)) := by field_simp
          _ ≤ D / μ₁ * (v t ^ 2 + Λ * (c t * u t ^ 2)) := by
            gcongr
            have : Λ * (μ₁ * u t ^ 2) ≤ Λ * (c t * u t ^ 2) := by gcongr; exact hh.1
            have := sq_nonneg (v t)
            linarith
    · intro t ht
      have h1 := hqb t (hsub (Ioo_subset_Icc_self ht))
      have e : 2 * (u t - w t) * (v t - w1 t) + 2 * (v t - w1 t) * (-(Λ * c t * u t) - -(Λ * c t * w t))
        = (1 - Λ * c t) * (2 * (u t - w t) * (v t - w1 t)) := by ring
      rw [e, abs_mul]
      have h2 : |1 - Λ * c t| ≤ 1 + Λ * μ₂ := by
        calc |1 - Λ * c t| ≤ |1| + |Λ * c t| := abs_sub _ _
          _ ≤ _ := by rw [abs_one]; linarith
      have h3 : |2 * (u t - w t) * (v t - w1 t)| ≤ (u t - w t) ^ 2 + (v t - w1 t) ^ 2 := by
        rw [abs_le]; constructor
        · nlinarith [sq_nonneg ((u t - w t) + (v t - w1 t))]
        · nlinarith [sq_nonneg ((u t - w t) - (v t - w1 t))]
      exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)

lemma rp {x β : ℝ} (hx : 0 < x) (y : ℝ) : (x ^ (β + 1 / 2) * y) ^ 2 = x ^ (2 * β) * (x * y ^ 2) := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show (β + 1 / 2) * ((2 : ℕ) : ℝ) = 2 * β + 1 by push_cast; ring, Real.rpow_add hx, Real.rpow_one]
  ring
lemma rp' {x β : ℝ} (hx : 0 < x) (y : ℝ) : (x ^ β * y) ^ 2 = x ^ (2 * β) * y ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show β * ((2 : ℕ) : ℝ) = 2 * β by push_cast; ring]

lemma summation {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) {κ : ℕ → ℕ} (hκ : Function.Injective κ)
    (hge : ∀ k : ℕ, (k : ℝ) + 2 ≤ lam (κ k)) {T γ C : ℝ} (hγ : 0 < γ) {uu vv : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, b k < 1 / ((k : ℝ) + 1))
    (h0 : ∀ k, vv k 0 ^ 2 + γ ^ 2 * lam (κ k) * uu k 0 ^ 2 ≤ C)
    (h1 : ∀ k, ∀ t ∈ Icc (b k) T, lam (κ k) ^ (3 * k) ≤ vv k t ^ 2 + lam (κ k) * uu k t ^ 2)
    {U V : ℕ → ℝ → ℝ} (hU : ∀ k, U (κ k) = fun t => (lam (κ k) ^ k)⁻¹ * uu k t)
    (hV : ∀ k, V (κ k) = fun t => (lam (κ k) ^ k)⁻¹ * vv k t)
    (hU0 : ∀ n ∉ range κ, U n = 0) (hV0 : ∀ n ∉ range κ, V n = 0) :
    (∀ β : ℝ, InDomain lam β (fun n => U n 0) (fun n => V n 0)) ∧
    (∀ β : ℝ, ∀ t ∈ Ioc 0 T, ¬ InDomain lam β (fun n => U n t) (fun n => V n t)) := by
  have hge2 : ∀ k, 2 ≤ lam (κ k) := fun k => by
    have := hge k; have : (0 : ℝ) ≤ k := by positivity
    linarith
  constructor
  · intro β
    have key : ∀ (D : ℝ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) → (∀ k, g k ≤ D) → Summable
        (fun k => lam (κ k) ^ (2 * β) * (((lam (κ k) ^ k)⁻¹) ^ 2 * g k)) := by
      intro D g hg hgD
      have hD : 0 ≤ D := (hg 0).trans (hgD 0)
      have hs : Summable (fun k : ℕ => D * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left D
      refine Summable.of_norm_bounded_eventually_nat hs ?_
      filter_upwards [eventually_ge_atTop ⌈2 * β⌉₊] with k hk
      have hx := hlam (κ k)
      have hx2 := hge2 k
      have hk' : 2 * β ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have hgk := hg k
      rw [Real.norm_of_nonneg (by positivity)]
      have a1 : lam (κ k) ^ (2 * β) ≤ lam (κ k) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hk'
      calc lam (κ k) ^ (2 * β) * (((lam (κ k) ^ k)⁻¹) ^ 2 * g k)
          ≤ lam (κ k) ^ k * (((lam (κ k) ^ k)⁻¹) ^ 2 * D) := by gcongr; exact hgD k
        _ = D * (1 / lam (κ k)) ^ k := by
            rw [div_pow, one_pow]; field_simp
        _ ≤ D * (1 / 2) ^ k := by gcongr
    constructor
    · rw [← hκ.summable_iff]
      · refine (key (C / γ ^ 2) (fun k => lam (κ k) * uu k 0 ^ 2)
          (fun k => by have := hlam (κ k); positivity) ?_).congr ?_
        · intro k
          rw [le_div_iff₀ (by positivity)]
          have := h0 k
          nlinarith [sq_nonneg (vv k 0)]
        · intro k
          simp only [Function.comp, rp (hlam _), hU]
          ring
      · intro n hn; simp [hU0 n hn]
    · rw [← hκ.summable_iff]
      · refine (key C (fun k => vv k 0 ^ 2) (fun k => by positivity) ?_).congr ?_
        · intro k
          have := h0 k
          have : 0 ≤ γ ^ 2 * lam (κ k) * uu k 0 ^ 2 := by have := hlam (κ k); positivity
          linarith
        · intro k
          simp only [Function.comp, rp' (hlam _), hV]
          ring
      · intro n hn; simp [hV0 n hn]
  · rintro β t ht ⟨s1, s2⟩
    have l := ((s1.add s2).comp_injective hκ).tendsto_atTop_zero
    have ev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ ((fun n => (lam n ^ (β + 1 / 2) * U n t) ^ 2
        + (lam n ^ β * V n t) ^ 2) ∘ κ) k := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht.1
      filter_upwards [eventually_ge_atTop N, eventually_ge_atTop ⌈-(2 * β)⌉₊] with k hk1 hk2
      have hx := hlam (κ k)
      have hx2 := hge2 k
      have hbt : b k ≤ t := by
        have : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        linarith [hb k]
      have hk' : -(2 * β) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk2)
      simp only [Function.comp, rp (hlam _), rp' (hlam _), hU, hV]
      have a1 : 1 ≤ lam (κ k) ^ (2 * β) * lam (κ k) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]
        exact Real.one_le_rpow (by linarith) (by linarith)
      calc (1 : ℝ) ≤ lam (κ k) ^ (2 * β) * lam (κ k) ^ k := a1
        _ = lam (κ k) ^ (2 * β) * (((lam (κ k) ^ k)⁻¹) ^ 2 * lam (κ k) ^ (3 * k)) := by
            rw [show 3 * k = k + (k + k) by ring, pow_add, pow_add]; field_simp
        _ ≤ lam (κ k) ^ (2 * β) * (((lam (κ k) ^ k)⁻¹) ^ 2 * (vv k t ^ 2 + lam (κ k) * uu k t ^ 2)) := by
            gcongr; exact h1 k t ⟨hbt, ht.2⟩
        _ = _ := by ring
    have := ge_of_tendsto l ev
    linarith

lemma cd2 {c c1 c2 : ℝ → ℝ} (h1 : ∀ t, 0 < t → HasDerivAt c (c1 t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt c1 (c2 t) t) (h3 : ContinuousOn c2 (Ioi 0)) :
    ContDiffOn ℝ 2 c (Ioi 0) ∧ (∀ t, 0 < t → deriv c t = c1 t) ∧
      (∀ t, 0 < t → deriv (deriv c) t = c2 t) := by
  have e1 : ∀ t, 0 < t → deriv c t = c1 t := fun t ht => (h1 t ht).deriv
  have e2 : ∀ t, 0 < t → HasDerivAt (deriv c) (c2 t) t := by
    intro t ht
    refine (h2 t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx using e1 x hx
  refine ⟨?_, e1, fun t ht => (e2 t ht).deriv⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht => (e2 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact h3.congr fun t ht => (e2 t ht).deriv


end OMA.P_arxiv_2004_11704_c2

open Filter Topology Set OMA.S_arxiv_2004_11704_c2 OMA.P_arxiv_2004_11704_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_11704_c2.main := by
  intro lam hlam hunb T μ₁ μ₂ hT hμ₁ hμ ω ψ hpos hω hψ h1 h2
  obtain ⟨γ, hγ, hγ2⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ^ 2 = (μ₁ + μ₂) / 2 :=
    ⟨Real.sqrt ((μ₁ + μ₂) / 2), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨f, hf0, hf⟩ := exists_seq hlam hunb hT hγ hμ hpos hω hψ h1 h2
  have hA : ∀ k, 0 < (f k).a := by
    intro k; cases k with
    | zero => rw [hf0]; exact hT
    | succ k => exact (hf k).a0
  have anti : StrictAnti (fun k => (f k).a) :=
    strictAnti_nat_of_succ_lt fun k => (hf k).ab.trans_lt (hf k).ba
  have hAT : ∀ k, (f k).a ≤ T := fun k => by rw [← hf0]; exact anti.antitone (Nat.zero_le k)
  have lmono : StrictMono (fun k => lam (f k).n) := strictMono_nat_of_lt_succ fun k => (hf k).lt
  -- supports
  have hlt : ∀ {j k t}, t ∈ Icc (f (j + 1)).a (f (j + 1)).b → t < (f (k + 1)).a → k < j := by
    intro j k t hj hk
    by_contra hcon
    push Not at hcon
    have := anti.antitone (Nat.succ_le_succ hcon)
    simp only [Nat.succ_eq_add_one] at this
    linarith [hj.1]
  have hlt2 : ∀ {j k t}, t ∈ Icc (f (j + 1)).a (f (j + 1)).b → (f k).a ≤ t → j < k := by
    intro j k t hj hk
    by_contra hcon
    push Not at hcon
    have : (f j).a ≤ (f k).a := anti.antitone hcon
    linarith [hj.2, (hf j).ba]
  have disj : ∀ {j k t}, t ∈ Icc (f (j + 1)).a (f (j + 1)).b → t ∈ Icc (f (k + 1)).a (f (k + 1)).b →
      j = k := by
    intro j k t hj hk
    have a1 := hlt2 hj hk.1
    have a2 := hlt2 hk hj.1
    omega
  have sone : ∀ {k t} (g : ℕ → ℝ), t ∈ Icc (f (k + 1)).a (f (k + 1)).b →
      (∀ j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → g j = 0) → ∑' j, g j = g k := by
    intro k t g hk hg
    refine tsum_eq_single k fun j hj => hg j fun hj' => hj (disj hj' hk)
  have szero : ∀ {t} (g : ℕ → ℝ), (∀ k, t ∉ Icc (f (k + 1)).a (f (k + 1)).b) →
      (∀ j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → g j = 0) → ∑' j, g j = 0 := by
    intro t g hk hg
    have : g = fun _ => 0 := funext fun j => hg j (hk j)
    rw [this, tsum_zero]
  have sfin : ∀ {N t} (g : ℕ → ℝ), (f N).a ≤ t →
      (∀ j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → g j = 0) → ∑' j, g j = ∑ j ∈ Finset.range N, g j := by
    intro N t g hN hg
    refine tsum_eq_sum fun j hj => hg j fun hj' => hj (Finset.mem_range.2 (hlt2 hj' hN))
  have sbd : ∀ {t B} (g : ℕ → ℝ), 0 ≤ B →
      (∀ j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → g j = 0) →
      (∀ j, t ∈ Icc (f (j + 1)).a (f (j + 1)).b → |g j| ≤ B) → |∑' j, g j| ≤ B := by
    intro t B g hB hg hb
    by_cases h : ∃ k, t ∈ Icc (f (k + 1)).a (f (k + 1)).b
    · obtain ⟨k, hk⟩ := h
      rw [sone g hk hg]; exact hb k hk
    · push Not at h
      rw [szero g h hg, abs_zero]; exact hB
  have ex : ∀ t, 0 < t → ∃ N, (f N).a < t := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
    exact ⟨N + 1, (hf N).ab.trans_lt ((hf N).bk.trans hN)⟩
  have z0 : ∀ t j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → (f (j + 1)).p t = 0 := fun t j h => ((hf j).off t h).1
  have z1 : ∀ t j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → (f (j + 1)).p1 t = 0 := fun t j h => ((hf j).off t h).2.1
  have z2 : ∀ t j, t ∉ Icc (f (j + 1)).a (f (j + 1)).b → (f (j + 1)).p2 t = 0 := fun t j h => ((hf j).off t h).2.2
  set P : ℝ → ℝ := fun t => ∑' j, (f (j + 1)).p t with hP
  set P1 : ℝ → ℝ := fun t => ∑' j, (f (j + 1)).p1 t with hP1
  set P2 : ℝ → ℝ := fun t => ∑' j, (f (j + 1)).p2 t with hP2
  have dP : ∀ t, 0 < t → HasDerivAt P (P1 t) t := by
    intro t ht
    obtain ⟨N, hN⟩ := ex t ht
    rw [hP1]
    simp only [sfin _ hN.le (z1 t)]
    refine (HasDerivAt.fun_sum (u := Finset.range N) fun j _ => (hf j).d1 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hN] with x hx using sfin _ (le_of_lt hx) (z0 x)
  have dP1 : ∀ t, 0 < t → HasDerivAt P1 (P2 t) t := by
    intro t ht
    obtain ⟨N, hN⟩ := ex t ht
    rw [hP2]
    simp only [sfin _ hN.le (z2 t)]
    refine (HasDerivAt.fun_sum (u := Finset.range N) fun j _ => (hf j).d2 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hN] with x hx using sfin _ (le_of_lt hx) (z1 x)
  have cP2 : ContinuousOn P2 (Ioi 0) := by
    intro t ht
    obtain ⟨N, hN⟩ := ex t ht
    apply ContinuousAt.continuousWithinAt
    have : Continuous fun x => ∑ j ∈ Finset.range N, (f (j + 1)).p2 x :=
      continuous_finsetSum _ fun j _ => (hf j).cont
    refine this.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hN] with x hx using (sfin _ (le_of_lt hx) (z2 x)).symm
  have small : ∀ K t, t < (f (K + 1)).a → |P t| ≤ 1 / Real.sqrt (lam (f (K + 1)).n) := by
    intro K t ht
    refine sbd _ (by positivity) (z0 t) fun j hj => ((hf j).bd' t).trans ?_
    have hKj := hlt hj ht
    have := lmono.monotone (Nat.succ_le_of_lt hKj)
    simp only [Nat.succ_eq_add_one] at this
    have h0 := Real.sqrt_pos.2 (hlam (f (K + 1)).n)
    gcongr
  have P0 : P 0 = 0 := szero _ (fun k hk => by linarith [hk.1, (hf k).a0]) (z0 0)
  have cont0 : ContinuousAt P 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε ^ 2)
    refine ⟨(f (N + 1)).a, (hf N).a0, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, P0, sub_zero]
    refine (small N x (lt_of_abs_lt hx)).trans_lt ?_
    have hl := hlam (f (N + 1)).n
    have h0 := Real.sqrt_pos.2 hl
    rw [div_lt_iff₀ h0]
    have hge := (hf N).ge
    rw [div_lt_iff₀ (by positivity)] at hN
    have : 1 < ε ^ 2 * lam (f (N + 1)).n := by
      have : ε ^ 2 * ((N : ℝ) + 1) ≤ ε ^ 2 * lam (f (N + 1)).n := by gcongr; linarith
      linarith
    have h3 : (1 : ℝ) ^ 2 < (ε * Real.sqrt (lam (f (N + 1)).n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hl.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
  set c : ℝ → ℝ := fun t => γ ^ 2 - P t with hc
  have dc : ∀ t, 0 < t → HasDerivAt c (-P1 t) t := fun t ht => (dP t ht).const_sub _
  have dc1 : ∀ t, 0 < t → HasDerivAt (fun t => -P1 t) (-P2 t) t := fun t ht => (dP1 t ht).fun_neg
  obtain ⟨s1, s2, s3⟩ := cd2 dc dc1 cP2.neg
  have ccont : ContinuousOn c (Icc 0 T) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact continuousAt_const.sub cont0
    · exact (dc t h).continuousAt
  have cbd : ∀ t ∈ Icc 0 T, μ₁ ≤ c t ∧ c t ≤ μ₂ := by
    intro t _
    have := abs_le.1 (sbd (t := t) (fun j => (f (j + 1)).p t) (by linarith : 0 ≤ (μ₂ - μ₁) / 2) (z0 t)
      fun j _ => (hf j).bd t)
    simp only [hc, hγ2, hP]
    constructor <;> linarith [this.1, this.2]
  refine ⟨c, ⟨ccont, s1, cbd, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [s2 t ht.1, abs_neg]
    have := (hpos t ht).1
    have := ht.1
    exact sbd _ (by positivity) (z1 t) fun j hj => (hf j).b1 t hj
  · intro t ht
    rw [s3 t ht.1, abs_neg]
    have := (hpos t ht).1
    have := ht.1
    exact sbd _ (by positivity) (z2 t) fun j hj => (hf j).b2 t hj
  -- components
  have comp : ∀ k, ∃ u v : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t ∧
        HasDerivWithinAt v (-(lam (f (k + 1)).n * c t * u t)) (Icc 0 T) t) ∧
      v 0 ^ 2 + γ ^ 2 * lam (f (k + 1)).n * u 0 ^ 2 ≤ Real.exp (T / γ) ∧
      ∀ t ∈ Icc (f (k + 1)).b T, lam (f (k + 1)).n ^ (3 * k) ≤ v t ^ 2 + lam (f (k + 1)).n * u t ^ 2 := by
    intro k
    have hak : (f k).a ∈ Ioc 0 T := ⟨hA k, hAT k⟩
    have hωk := (hpos _ hak).1
    have hAk := hA k
    refine component (hlam _) hγ hμ₁ ccont cbd (hf k).a0 (hf k).ab (hf k).bT dc ?_ (D := ω (f k).a / (f k).a) ?_
      (by positivity) (w := (f (k + 1)).w) (w1 := (f (k + 1)).w1) ?_ (hf k).wa (hf k).w1a (hf k).grow
    · intro t ht
      have := small k t ht.2
      simpa [hc] using this
    · intro t ht
      rw [abs_neg]
      refine sbd _ (by positivity) (z1 t) fun j hj => ?_
      have htk : (f k).a ≤ t := by
        have hjk : j < k := by
          have h1 : j ≠ k := by rintro rfl; linarith [hj.2, ht.1]
          have h2 : j < k + 1 := hlt2 hj ((hf k).ab.trans ht.1.le)
          omega
        exact (anti.antitone (Nat.succ_le_of_lt hjk)).trans hj.1
      have ht0 : 0 < t := hAk.trans_le htk
      refine ((hf j).b1 t hj).trans ?_
      have : ω t ≤ ω (f k).a := hω hak ⟨ht0, ht.2.le⟩ htk
      gcongr
    · intro t ht
      have := (hf k).ode t ht
      have e : P t = (f (k + 1)).p t := sone _ ht (z0 t)
      simp only [hc, e]
      exact this
  choose uu vv huv h0 hgrow using comp
  set κ : ℕ → ℕ := fun k => (f (k + 1)).n with hκdef
  have hκ : Function.Injective κ := by
    intro j k hjk
    have : lam (f (j + 1)).n = lam (f (k + 1)).n := congrArg lam hjk
    exact Nat.succ_injective (lmono.injective this)
  set U : ℕ → ℝ → ℝ := Function.extend κ (fun k t => (lam (κ k) ^ k)⁻¹ * uu k t) 0 with hUdef
  set V : ℕ → ℝ → ℝ := Function.extend κ (fun k t => (lam (κ k) ^ k)⁻¹ * vv k t) 0 with hVdef
  have hU : ∀ k, U (κ k) = fun t => (lam (κ k) ^ k)⁻¹ * uu k t := fun k => hκ.extend_apply _ _ k
  have hV : ∀ k, V (κ k) = fun t => (lam (κ k) ^ k)⁻¹ * vv k t := fun k => hκ.extend_apply _ _ k
  have hU0 : ∀ n ∉ range κ, U n = 0 := fun n hn => Function.extend_apply' _ _ _ hn
  have hV0 : ∀ n ∉ range κ, V n = 0 := fun n hn => Function.extend_apply' _ _ _ hn
  refine ⟨U, V, ?_, summation hlam hκ (fun k => (hf k).ge) hγ (fun k => (hf k).bk) h0 hgrow hU hV hU0 hV0⟩
  intro n t ht
  by_cases hn : n ∈ range κ
  · obtain ⟨k, rfl⟩ := hn
    rw [hU, hV]
    obtain ⟨g1, g2⟩ := huv k t ht
    refine ⟨g1.const_mul _, (g2.const_mul _).congr_deriv ?_⟩
    simp only [hκdef]
    ring
  · rw [hU0 n hn, hV0 n hn]
    constructor
    · exact hasDerivWithinAt_const t _ (0 : ℝ)
    · exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv (by simp)
