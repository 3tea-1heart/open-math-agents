import OMAReductions.R_mo_32785_R1_H2_R1

-- Proof of mo-32785.R1.H2.R1.H3
-- Take any nonprincipal ultrafilter U <= atTop on Nat. Since |f (x n)| <= C * ||f||
-- lies in a compact interval, f (x n) has a unique limit L f along U. This defines
-- a bounded linear functional on StrongDual Real E matching every eventually constant value.

open Filter Topology

theorem OMA.solution : OMA.R_mo_32785_R1_H2_R1.H3 := by
  intro E _ _ _ x C hC
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg (x 0)) (hC 0)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hex : ∀ f : StrongDual ℝ E, ∃ l ∈ Set.Icc (-(C * ‖f‖)) (C * ‖f‖),
      Tendsto (fun n => f (x n)) U (𝓝 l) := by
    intro f
    have hmem : ∀ n : ℕ, f (x n) ∈ Set.Icc (-(C * ‖f‖)) (C * ‖f‖) := by
      intro n
      have hbd : |f (x n)| ≤ C * ‖f‖ := by
        calc
          |f (x n)| = ‖f (x n)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f‖ * ‖x n‖ := f.le_opNorm (x n)
          _ ≤ ‖f‖ * C := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg f)
          _ = C * ‖f‖ := mul_comm _ _
      exact abs_le.mp hbd
    exact isCompact_Icc.ultrafilter_le_nhds (U.map (fun n => f (x n)))
      (by
        rw [Filter.le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact Filter.univ_mem' hmem)
  let L : StrongDual ℝ E → ℝ := fun f => Classical.choose (hex f)
  have hL_mem : ∀ f, L f ∈ Set.Icc (-(C * ‖f‖)) (C * ‖f‖) := fun f => (Classical.choose_spec (hex f)).1
  have hL_lim : ∀ f, Tendsto (fun n => f (x n)) U (𝓝 (L f)) := fun f => (Classical.choose_spec (hex f)).2
  let lin : StrongDual ℝ E →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g =>
        tendsto_nhds_unique (hL_lim (f + g)) ((hL_lim f).add (hL_lim g))
      map_smul' := fun r f => by
        change L (r • f) = r * L f
        exact tendsto_nhds_unique (hL_lim (r • f)) ((hL_lim f).const_mul r) }
  let psi : StrongDual ℝ (StrongDual ℝ E) :=
    lin.mkContinuous C fun f => by
      change |L f| ≤ C * ‖f‖
      exact abs_le.mpr (hL_mem f)
  refine ⟨psi, fun f a ha => ?_⟩
  have hev : ∀ᶠ n in (U : Filter ℕ), f (x n) = a := hU ha
  have hconst : Tendsto (fun n => f (x n)) U (𝓝 a) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique (hL_lim f) hconst
