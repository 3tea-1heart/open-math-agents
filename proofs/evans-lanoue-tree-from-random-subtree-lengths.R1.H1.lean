import OMAReductions.R_evans_lanoue_tree_from_random_subtree_lengths_R1
import Mathlib

-- Credit: @JasonZhu314
-- Source: F. Lin, https://arxiv.org/pdf/2612.02091, Lemma 2.2 and Appendix E.

open Finset

private lemma mul_rat_eq_nat_of_den_dvd {q : ℚ} {D : ℕ} (hq : 0 < q) (hdvd : q.den ∣ D) :
    ∃ n : ℕ, (D : ℚ) * q = (n : ℚ) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  refine ⟨q.num.toNat * k, ?_⟩
  have hnum_cast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
  calc
    ((q.den * k : ℕ) : ℚ) * q
        = (q.den : ℚ) * (k : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Nat.cast_mul, Rat.num_div_den]
    _ = (q.num : ℚ) * (k : ℚ) := by field_simp [hden_ne]
    _ = (q.num.toNat : ℚ) * (k : ℚ) := by rw [hnum_cast]
    _ = ((q.num.toNat * k : ℕ) : ℚ) := by rw [Nat.cast_mul]

set_option maxHeartbeats 2000000 in
theorem exists_addMonoidHom_pos_nat_on_finset :
    ∀ S : Finset ℝ, ∃ f : ℝ →+ ℝ, ∀ x ∈ S, 0 < x → 0 < f x ∧ ∃ n : ℕ, f x = (n : ℝ) := by
  intro S
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let b := Module.finBasis ℚ V
  have hrepr : ∀ v : V, (v : ℝ) = ∑ i, (b.repr v i : ℝ) * (b i : ℝ) := by
    intro v
    calc
      (v : ℝ) = ((∑ i, b.repr v i • b i : V) : ℝ) :=
        congrArg (fun w : V => (w : ℝ)) (b.sum_repr v).symm
      _ = _ := by
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Rat.smul_def]
  let Spos : Finset ℝ := S.filter (fun x => 0 < x)
  let bound : ℝ → ℝ := fun x =>
    if hx : x ∈ V then x / (1 + ∑ i, |(b.repr ⟨x, hx⟩ i : ℝ)|) else 1
  let T : Finset ℝ := Spos.image bound
  let ε : ℝ := if hT : T.Nonempty then T.min' hT else 1
  have hbound_pos : ∀ x ∈ Spos, 0 < bound x := by
    intro x hx
    have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
    have hxV : x ∈ V := Submodule.subset_span (Finset.mem_filter.mp hx).1
    simp only [bound, dif_pos hxV]
    have hdenom_pos : 0 < 1 + ∑ i, |(b.repr ⟨x, hxV⟩ i : ℝ)| := by
      have hs : 0 ≤ ∑ i, |(b.repr ⟨x, hxV⟩ i : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    exact div_pos hxpos hdenom_pos
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hT
    · obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
      rw [← hEq]
      exact hbound_pos x hx
    · exact zero_lt_one
  have hε_le : ∀ x ∈ Spos, ε ≤ bound x := by
    intro x hx
    have hmem : bound x ∈ T := Finset.mem_image_of_mem bound hx
    have hT : T.Nonempty := ⟨bound x, hmem⟩
    dsimp [ε]
    rw [dif_pos hT]
    exact Finset.min'_le T (bound x) hmem
  have happrox_exists : ∀ i, ∃ q : ℚ, |(q : ℝ) - (b i : ℝ)| < ε := by
    intro i
    obtain ⟨q, hlt1, hlt2⟩ := exists_rat_btwn (show (b i : ℝ) - ε < (b i : ℝ) + ε by linarith)
    refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith
  choose q hq using happrox_exists
  let g : V →ₗ[ℚ] ℚ := b.constr ℚ q
  have hg_apply : ∀ v : V, g v = ∑ i, b.repr v i * q i := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    simp [g, map_sum, map_smul, b.constr_basis]
  have hg_pos : ∀ x ∈ Spos, ∀ hxV : x ∈ V, 0 < g ⟨x, hxV⟩ := by
    intro x hx hxV
    let v : V := ⟨x, hxV⟩
    have hdiff : |(g v : ℝ) - x| < x := by
      have hgv_real : (g v : ℝ) = ∑ i, (b.repr v i : ℝ) * (q i : ℝ) := by
        rw [hg_apply v]
        push_cast
        rfl
      have h1 : (g v : ℝ) - x = ∑ i, (b.repr v i : ℝ) * ((q i : ℝ) - (b i : ℝ)) := by
        rw [hgv_real, show x = (v : ℝ) from rfl, hrepr v, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have h2 : |(g v : ℝ) - x| ≤ (∑ i, |(b.repr v i : ℝ)|) * ε := by
        rw [h1, Finset.sum_mul]
        calc
          |∑ i, (b.repr v i : ℝ) * ((q i : ℝ) - (b i : ℝ))|
              ≤ ∑ i, |(b.repr v i : ℝ) * ((q i : ℝ) - (b i : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |(b.repr v i : ℝ)| * |(q i : ℝ) - (b i : ℝ)| := by
                refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
          _ ≤ ∑ i, |(b.repr v i : ℝ)| * ε := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                exact mul_le_mul_of_nonneg_left (hq i).le (abs_nonneg _)
      have h3 : (∑ i, |(b.repr v i : ℝ)|) * ε < (1 + ∑ i, |(b.repr v i : ℝ)|) * ε := by
        nlinarith
      have h4 : (1 + ∑ i, |(b.repr v i : ℝ)|) * ε ≤ x := by
        have hle := hε_le x hx
        simp only [bound, dif_pos hxV] at hle
        have hdenom_pos : 0 < 1 + ∑ i, |(b.repr v i : ℝ)| := by
          have hs : 0 ≤ ∑ i, |(b.repr v i : ℝ)| :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith
        have hh := (le_div_iff₀ hdenom_pos).mp hle
        exact (mul_comm _ _).le.trans hh
      linarith
    have hreal_pos : 0 < (g v : ℝ) := by
      have := (abs_sub_lt_iff.mp hdiff).2
      linarith
    exact Rat.cast_pos.mp hreal_pos
  let D : ℕ := ∏ x ∈ Spos, if hx : x ∈ V then (g ⟨x, hx⟩).den else 1
  have hD_pos : 0 < D := by
    refine Finset.prod_pos (fun x _ => ?_)
    split_ifs
    · exact Rat.den_pos _
    · exact zero_lt_one
  let h : V →ₗ[ℚ] ℚ := (D : ℚ) • g
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let proj : ℝ →ₗ[ℚ] V := V.linearProjOfIsCompl W hVW
  let F : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp (h.comp proj)
  refine ⟨F.toAddMonoidHom, ?_⟩
  intro x hxS hxpos
  have hxV : x ∈ V := Submodule.subset_span hxS
  have hxSpos : x ∈ Spos := Finset.mem_filter.mpr ⟨hxS, hxpos⟩
  have hproj : proj x = ⟨x, hxV⟩ :=
    Submodule.linearProjOfIsCompl_apply_left hVW ⟨x, hxV⟩
  have hFx : F.toAddMonoidHom x = ((h ⟨x, hxV⟩ : ℚ) : ℝ) := by
    change (h (proj x) : ℝ) = (h ⟨x, hxV⟩ : ℝ)
    rw [hproj]
  have hg_x_pos : 0 < g ⟨x, hxV⟩ := hg_pos x hxSpos hxV
  have hh_x_pos : 0 < h ⟨x, hxV⟩ := by
    change 0 < (D : ℚ) * g ⟨x, hxV⟩
    exact mul_pos (Nat.cast_pos.mpr hD_pos) hg_x_pos
  have hdvd : (g ⟨x, hxV⟩).den ∣ D := by
    have hmem := Finset.dvd_prod_of_mem
      (fun y => if hy : y ∈ V then (g ⟨y, hy⟩).den else 1) hxSpos
    simpa [dif_pos hxV] using hmem
  rw [hFx]
  refine ⟨Rat.cast_pos.mpr hh_x_pos, ?_⟩
  obtain ⟨n, hn⟩ := mul_rat_eq_nat_of_den_dvd hg_x_pos hdvd
  refine ⟨n, ?_⟩
  change (((D : ℚ) * g ⟨x, hxV⟩ : ℚ) : ℝ) = (n : ℝ)
  rw [hn, Rat.cast_natCast]

theorem OMA.solution : OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1.H1 :=
  exists_addMonoidHom_pos_nat_on_finset
