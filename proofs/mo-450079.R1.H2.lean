import OMAReductions.R_mo_450079_R1

private lemma key {lam mu : ℝ} {t d : ℤ} (hsum : lam + mu = t) (hprod : lam * mu = d) (a b : ℤ)
    (hx : |(a : ℝ) + b * lam| < 1 / 2) (hy : |(a : ℝ) + b * mu| < 1 / 2) :
    (a : ℝ) + b * lam = 0 ∧ (a : ℝ) + b * mu = 0 := by
  have int0 : ∀ z : ℤ, |(z : ℝ)| < 1 → z = 0 := fun z h => Int.abs_lt_one_iff.1 (mod_cast h)
  have hs : (a + b * lam) + (a + b * mu) = ((2 * a + b * t : ℤ) : ℝ) := by
    push_cast; linear_combination (b : ℝ) * hsum
  have hp : (a + b * lam) * (a + b * mu) = ((a * a + a * b * t + b * b * d : ℤ) : ℝ) := by
    push_cast; linear_combination (a : ℝ) * b * hsum + (b : ℝ) * b * hprod
  rw [int0 (2 * a + b * t) (by rw [← hs]; exact (abs_add_le _ _).trans_lt (by linarith)), Int.cast_zero] at hs
  rw [int0 (a * a + a * b * t + b * b * d) (by rw [← hp, abs_mul]; nlinarith [abs_nonneg ((a : ℝ) + b * lam), abs_nonneg ((a : ℝ) + b * mu)]), Int.cast_zero] at hp
  have h0 : (a : ℝ) + b * lam = 0 := mul_self_eq_zero.1 (by linear_combination (a + b * lam) * hs - hp)
  exact ⟨h0, by linarith⟩

theorem OMA.solution : OMA.R_mo_450079_R1.H2 := by
  intro lam mu t d hsum hprod A B hA1 hA2 hB1 hB2
  let f (r : ℝ) (h : r * r = (-d : ℤ) • (1 : ℝ) + t • r) :=
    (QuadraticAlgebra.lift ⟨r, h⟩).toRingHom
  let u := f lam (by simp; linear_combination lam * hsum - hprod)
  let v := f mu (by simp; linear_combination mu * hsum - hprod)
  let F : Matrix.SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-d) t) →*
      OMA.S_mo_450079.SL2 × OMA.S_mo_450079.SL2 :=
    (Matrix.SpecialLinearGroup.map u).prod (Matrix.SpecialLinearGroup.map v)
  have hle : Subgroup.closure {A, B} ≤ F.range := by
    refine (Subgroup.closure_le _).2 (Set.pair_subset
      ⟨.transvection zero_ne_one .omega, ?_⟩ ⟨.transvection one_ne_zero 1, ?_⟩) <;>
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [F, u, v, f, hA1, hA2, hB1, hB2, Matrix.SpecialLinearGroup.transvection_coe,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have k (z) (hx : |u z| < 1 / 2) (hy : |v z| < 1 / 2) : u z = 0 ∧ v z = 0 := by
    simp [u, v, f, -one_div] at hx hy ⊢
    exact key hsum hprod _ _ hx hy
  let φ (h : Subgroup.closure {A, B}) : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
    (h.1.1.1, h.1.2.1)
  have hφ : Continuous φ :=
    (continuous_induced_dom.prodMap continuous_induced_dom).comp continuous_subtype_val
  refine discreteTopology_iff_singleton_mem_nhds.2 fun g => ?_
  filter_upwards [hφ.continuousAt (Metric.ball_mem_nhds (φ g) one_half_pos)] with h hh
  obtain ⟨M, hM⟩ := hle h.2
  obtain ⟨N, hN⟩ := hle g.2
  simp only [φ, ← hM, ← hN, Set.mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hh
  have e := fun i j => k (M i j - N i j)
    (by rw [map_sub]; exact (dist_pi_lt_iff one_half_pos).1 ((dist_pi_lt_iff one_half_pos).1 hh.1 i) j)
    (by rw [map_sub]; exact (dist_pi_lt_iff one_half_pos).1 ((dist_pi_lt_iff one_half_pos).1 hh.2 i) j)
  simp only [map_sub, sub_eq_zero] at e
  refine Subtype.ext ?_
  rw [← hM, ← hN]
  exact Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => (e i j).1)
    (Matrix.SpecialLinearGroup.ext _ _ fun i j => (e i j).2)
