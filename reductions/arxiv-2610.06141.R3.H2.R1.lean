import OMAReductions.R_arxiv_2610_06141_R3
import Mathlib

-- Reduction arxiv-2610.06141.R3.H2.R1
-- Credit: @xterLeVrai
-- Credit: @zxcipo753 for R3, including diagonal dominance and passage to the infimum (#279793).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/279793
-- Source: https://arxiv.org/abs/2610.06141

/-!
A weighted test for the rows of a projection. For each nonnegative vector of
prices the assignment of columns may be different. Separation yields one
fractional assignment good for all rows at once. Signing each column by
its selected matrix entries gives large projected diagonals.
Below 6/5 we need only two thirds of the operator norm: normalizing these
images forces a packing, contradicting the hypothesis of the parent step.
Above that threshold the diagonal-dominance argument from R3 applies.
-/

namespace OMA.R_arxiv_2610_06141_R3_H2_R1

open Finset OMA.S_arxiv_2610_06141
open OMA.R_arxiv_2610_06141_R3 hiding H1 H2

/-- Finite minimax for column allocation. No sign condition on the entries is needed. -/
theorem transport {n N : ℕ} (A : Fin n → Fin N → ℝ) (c : ℝ)
    (test : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∃ f : Fin N → Fin n,
      c * (∑ i, t i) ≤ ∑ j, t (f j) * A (f j) j) :
    ∃ W : Fin n → Fin N → ℝ, (∀ i j, 0 ≤ W i j) ∧ (∀ j, ∑ i, W i j = 1) ∧
      ∀ i, c ≤ ∑ j, W i j * A i j := by
  classical
  let g (f : Fin N → Fin n) (i : Fin n) := ∑ j : Fin N, if i = f j then A i j else 0
  let u : Fin n → ℝ := fun _ => c
  let C := convexHull ℝ (Set.range g)
  have hit : ¬ Disjoint C (Set.Ici u) := by
    intro dis
    obtain ⟨L,a,b,hL,hab,hu⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ (Set.range g)) ((Set.finite_range g).isCompact_convexHull ℝ)
      (convex_Ici u) isClosed_Ici dis
    let t := fun i : Fin n => L (Pi.single i (1 : ℝ))
    have lb := hu u Set.self_mem_Ici
    have pos (i : Fin n) : 0 ≤ t i := by
      by_contra! neg
      let r := (L u - b) / (-t i)
      have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have mem : u + r • Pi.single i (1:ℝ) ∈ Set.Ici u := by
        intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp [hr]
      have hl := hu _ mem
      rw [map_add, map_smul, smul_eq_mul] at hl
      have eq : r * (-t i) = L u - b := div_mul_cancel₀ _ (by linarith)
      change b < L u + r * t i at hl
      linarith
    have rep (x : Fin n → ℝ) : L x = ∑ i, t i * x i := by
      calc
        _ = L (∑ i, x i • Pi.single i (1:ℝ)) := congrArg L (pi_eq_sum_single x)
        _ = _ := by simp [map_sum, t, mul_comm]
    obtain ⟨f,hf⟩ := test t pos
    have h1 := hL (g f) (subset_convexHull ℝ _ (Set.mem_range_self f))
    rw [rep (g f)] at h1
    simp only [g, mul_sum, mul_ite, mul_zero] at h1
    rw [sum_comm] at h1
    simp only [sum_ite_eq', mem_univ, if_true] at h1
    rw [rep u] at lb
    simp only [u, ← sum_mul] at lb
    linarith
  obtain ⟨x,hx,hux⟩ := Set.not_disjoint_iff.mp hit
  let D : Set (Fin n → ℝ) := {y | ∃ W : Fin n → Fin N → ℝ,
    (∀ i j, 0 ≤ W i j) ∧ (∀ j, ∑ i, W i j = 1) ∧ ∀ i, y i = ∑ j, W i j * A i j}
  have sub : Set.range g ⊆ D := by
    rintro _ ⟨f,rfl⟩
    refine ⟨fun i j => if i = f j then 1 else 0, ?_, ?_, ?_⟩
    · intro i j
      change 0 ≤ if i = f j then (1:ℝ) else 0
      split_ifs <;> norm_num
    · intro j; simp
    · intro i; simp [g,ite_mul]
  have cv : Convex ℝ D := by
    rintro y ⟨U,hU,sU,eU⟩ z ⟨W,hW,sW,eW⟩ a b ha hb hab
    refine ⟨fun i j => a*U i j + b*W i j, ?_, ?_, ?_⟩
    · exact fun i j => add_nonneg (mul_nonneg ha (hU i j)) (mul_nonneg hb (hW i j))
    · intro j; rw [sum_add_distrib, ← mul_sum, ← mul_sum, sU, sW, mul_one, mul_one, hab]
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eU, eW, mul_sum, add_mul,
        sum_add_distrib, mul_assoc]
  obtain ⟨W,hw,hs,he⟩ := convexHull_min sub cv hx
  exact ⟨W,hw,hs,fun i => (hux i).trans_eq (he i)⟩

/-- Lower-norm regime: the threshold is a fixed fraction of the norm. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), 4 ≤ Module.finrank ℝ V →
    ∀ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P (v : Fin N → ℝ) = v) →
      ‖P‖ < (6/5 : ℝ) →
      ∃ k : Fin (Module.finrank ℝ V) → Fin N,
      ∀ t : Fin (Module.finrank ℝ V) → ℝ, (∀ i, 0 ≤ t i) →
      ∃ f : Fin N → Fin (Module.finrank ℝ V),
        (2 * ‖P‖ / 3) * (∑ i, t i) ≤
          ∑ j, t (f j) * |(P (Pi.single j (1:ℝ)) : Fin N → ℝ) (k (f j))|

/-- Higher-norm regime: the threshold decreases to 2/3. -/
def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), 4 ≤ Module.finrank ℝ V →
    ∀ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P (v : Fin N → ℝ) = v) →
      (6/5 : ℝ) ≤ ‖P‖ → ‖P‖ < (4/3 : ℝ) →
      ∃ k : Fin (Module.finrank ℝ V) → Fin N,
      ∀ t : Fin (Module.finrank ℝ V) → ℝ, (∀ i, 0 ≤ t i) →
      ∃ f : Fin N → Fin (Module.finrank ℝ V),
        (2 - ‖P‖) * (∑ i, t i) ≤
          ∑ j, t (f j) * |(P (Pi.single j (1:ℝ)) : Fin N → ℝ) (k (f j))|

theorem estimate {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (hV : V ≠ ⊥) (hn : 4 ≤ Module.finrank ℝ V)
    (no : ¬ ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1)
    (low : H1) (high : H2)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v)
    (hr : ‖P‖ < (4/3 : ℝ)) :
    distanceToSupSpace V ≤ ‖P‖ / (4 - 3 * ‖P‖) := by
  classical
  have : Nonempty (Fin N) := nonempty_fin_of_ne_bot hV
  set n : ℕ := Module.finrank ℝ V
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let c := if ‖P‖ < (6/5 : ℝ) then 2 * ‖P‖ / 3 else 2 - ‖P‖
  have sel : ∃ k : Fin n → Fin N, ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      ∃ f : Fin N → Fin n, c * (∑ i, t i) ≤
        ∑ j, t (f j) * |(P (Pi.single j (1:ℝ)) : Fin N → ℝ) (k (f j))| := by
    dsimp only [c]
    split_ifs with h
    · exact low N V hn P hP h
    · exact high N V hn P hP (le_of_not_gt h) hr
  obtain ⟨k,test⟩ := sel
  let B (i : Fin n) (j : Fin N) := (P (Pi.single j (1:ℝ)) : Fin N → ℝ) (k i)
  obtain ⟨W,hW_nonneg,hcol,hw⟩ := transport (fun i j => |B i j|) c test
  have hW_col (j : Fin N) : ∑ i, W i j ≤ 1 := (hcol j).le
  let σ (i : Fin n) (j : Fin N) : ℝ := if 0 ≤ B i j then 1 else -1
  have hσ_abs (i : Fin n) (j : Fin N) : |σ i j| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  let w : Fin n → (Fin N → ℝ) := fun i j => W i j * σ i j
  let q : Fin n → V := fun i => P (w i)
  have diag (i : Fin n) : c ≤ (q i : Fin N → ℝ) (k i) := by
    change c ≤ (P (w i) : Fin N → ℝ) (k i)
    rw [proj_apply_coord]
    refine (hw i).trans_eq (sum_congr rfl fun j _ => ?_)
    change W i j * |B i j| = W i j * σ i j * B i j
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have mass (j : Fin N) : ∑ i, |(q i : Fin N → ℝ) j| ≤ ‖P‖ := by
    let p (l : Fin N) := (P (Pi.single l (1:ℝ)) : Fin N → ℝ) j
    refine le_trans (b := ∑ i, ∑ l, W i l * |p l|) ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      dsimp only [q]
      rw [proj_apply_coord]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun l _ => ?_)
      simp only [w,p,abs_mul,abs_of_nonneg (hW_nonneg i l),hσ_abs,mul_one]
    · rw [sum_comm]
      simp only [← sum_mul,hcol,one_mul]
      exact sum_abs_proj_row_le P j
  have hq_diag : ∀ i : Fin n, 2 - ‖P‖ ≤ ((q i : Fin N → ℝ) (k i)) := by
    by_cases h : ‖P‖ < (6/5:ℝ)
    · exfalso
      apply no
      have hp : 1 ≤ ‖P‖ := one_le_proj_norm hV P hP
      have hnorm (i : Fin n) : 2 * ‖P‖ / 3 ≤ ‖q i‖ := by
        have a := diag i
        rw [show c = 2 * ‖P‖ / 3 by simp [c,h]] at a
        exact a.trans ((le_abs_self _).trans (pi_coord_abs_le_norm _ _))
      have hpos (i : Fin n) : 0 < ‖q i‖ := by linarith [hnorm i]
      let v : Fin n → V := fun i => ‖q i‖⁻¹ • q i
      have hv_norm (i : Fin n) : ‖v i‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hpos i)), inv_mul_cancel₀ (hpos i).ne']
      refine ⟨v,hv_norm,fun j => ?_⟩
      have total : (2 * ‖P‖ / 3) * ∑ i, |(v i : Fin N → ℝ) j| ≤ ‖P‖ := by
        rw [mul_sum]
        refine le_trans (sum_le_sum fun i _ => ?_) (mass j)
        refine (mul_le_mul_of_nonneg_right (hnorm i) (abs_nonneg _)).trans_eq ?_
        change ‖q i‖ * |‖q i‖⁻¹ * (q i : Fin N → ℝ) j| = _
        rw [abs_mul,abs_of_pos (inv_pos.mpr (hpos i)),← mul_assoc,mul_inv_cancel₀ (hpos i).ne',one_mul]
      have hsmall : ∑ i, |(v i : Fin N → ℝ) j| ≤ (3/2:ℝ) := by
        apply le_of_mul_le_mul_left _ (show 0 < 2 * ‖P‖ / 3 by linarith)
        linarith
      let S : Finset (Fin n) := Finset.univ.filter (fun i => (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|)
      have hsum_eq : (∑ i : Fin n, max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)) =
          ∑ i ∈ S, (2 * |((v i : Fin N → ℝ) j)| - 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n => (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|)]
        have h1 : ∑ i ∈ S, max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1) =
            ∑ i ∈ S, (2 * |((v i : Fin N → ℝ) j)| - 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hgt : (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)| := (Finset.mem_filter.mp hi).2
          exact max_eq_right (by linarith)
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|),
            max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hle : |((v i : Fin N → ℝ) j)| ≤ 1 / 2 := not_lt.mp (Finset.mem_filter.mp hi).2
          exact max_eq_left (by linarith)
        change (∑ i ∈ S, max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|),
              max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)) = _
        rw [h1, h2, add_zero]
      rw [hsum_eq]
      by_cases hcard0 : S.card = 0
      · rw [Finset.card_eq_zero.mp hcard0]; norm_num
      · by_cases hcard1 : S.card = 1
        · obtain ⟨i₀, hS1⟩ := Finset.card_eq_one.mp hcard1
          rw [hS1, Finset.sum_singleton]
          have hj : |((v i₀ : Fin N → ℝ) j)| ≤ 1 :=
            (pi_coord_abs_le_norm (v i₀ : Fin N → ℝ) j).trans (hv_norm i₀).le
          linarith
        · have hcard2 : (2 : ℝ) ≤ (S.card : ℝ) := by
            have : 2 ≤ S.card := by omega
            exact_mod_cast this
          have sub : ∑ i ∈ S, |(v i : Fin N → ℝ) j| ≤ (3/2:ℝ) :=
            (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans hsmall
          rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
          linarith
    · simpa only [c,h,if_false] using diag
  have hq_off : ∀ i : Fin n,
      ∑ l ∈ Finset.univ.erase i, |((q l : Fin N → ℝ) (k i))| ≤ 2 * ‖P‖ - 2 := by
    intro i
    have he := mass (k i)
    rw [← add_sum_erase _ _ (mem_univ i)] at he
    linarith [hq_diag i, le_abs_self ((q i : Fin N → ℝ) (k i))]
  -- From here the diagonal-dominance argument is due to @zxcipo753, #279793.
  -- Define the linear map `S : (Fin n → ℝ) →ₗ[ℝ] V`, `a ↦ ∑ i, a i • q i`.
  let S_lin : (Fin n → ℝ) →ₗ[ℝ] V :=
    { toFun := fun a => ∑ i : Fin n, a i • q i
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hS_upper : ∀ a : Fin n → ℝ, ‖S_lin a‖ ≤ ‖P‖ * ‖a‖ := fun a => by
    let z : Fin N → ℝ := ∑ i : Fin n, a i • w i
    have hPz : P z = S_lin a := by
      dsimp [z, S_lin, q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul P (a i) (w i)
    have hz_norm : ‖z‖ ≤ ‖a‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg a)]
      intro j
      rw [Real.norm_eq_abs]
      have hzj : z j = ∑ i : Fin n, a i * (W i j * σ i j) := by
        simp [z, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hzj]
      calc
        |∑ i : Fin n, a i * (W i j * σ i j)|
            ≤ ∑ i : Fin n, |a i * (W i j * σ i j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |a i| * W i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hW_nonneg i j), hσ_abs i j, mul_one]
        _ ≤ ∑ i : Fin n, ‖a‖ * W i j := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (pi_coord_abs_le_norm a i) (hW_nonneg i j)
        _ = ‖a‖ * ∑ i : Fin n, W i j := by rw [← Finset.mul_sum]
        _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (hW_col j) (norm_nonneg a)
        _ = ‖a‖ := mul_one _
    rw [← hPz]
    calc
      ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ ‖P‖ * ‖a‖ := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg P)
  have hS_lower : ∀ a : Fin n → ℝ, (4 - 3 * ‖P‖) * ‖a‖ ≤ ‖S_lin a‖ := fun a => by
    obtain ⟨i₀, hi₀⟩ := exists_coord_abs_eq_norm a
    have hcoord : ((S_lin a : V) : Fin N → ℝ) (k i₀) =
        a i₀ * ((q i₀ : Fin N → ℝ) (k i₀)) +
        ∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀)) := by
      simp only [S_lin, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hdiag_ge : (2 - ‖P‖) * ‖a‖ ≤ |a i₀ * ((q i₀ : Fin N → ℝ) (k i₀))| := by
      rw [abs_mul, hi₀]
      have hpos_q : 0 ≤ ((q i₀ : Fin N → ℝ) (k i₀)) := by linarith [hq_diag i₀]
      rw [abs_of_nonneg hpos_q]
      nlinarith [hq_diag i₀, norm_nonneg a]
    have hoff_le : |∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀))| ≤
        (2 * ‖P‖ - 2) * ‖a‖ := by
      calc
        |∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀))|
            ≤ ∑ l ∈ Finset.univ.erase i₀, |a l * ((q l : Fin N → ℝ) (k i₀))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ Finset.univ.erase i₀, |a l| * |((q l : Fin N → ℝ) (k i₀))| := by
          refine Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ l ∈ Finset.univ.erase i₀, ‖a‖ * |((q l : Fin N → ℝ) (k i₀))| := by
          refine Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (pi_coord_abs_le_norm a l) (abs_nonneg _)
        _ = ‖a‖ * ∑ l ∈ Finset.univ.erase i₀, |((q l : Fin N → ℝ) (k i₀))| := by
          rw [← Finset.mul_sum]
        _ ≤ ‖a‖ * (2 * ‖P‖ - 2) := mul_le_mul_of_nonneg_left (hq_off i₀) (norm_nonneg a)
        _ = (2 * ‖P‖ - 2) * ‖a‖ := mul_comm _ _
    have htri : |a i₀ * ((q i₀ : Fin N → ℝ) (k i₀))| -
        |∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀))| ≤
        |((S_lin a : V) : Fin N → ℝ) (k i₀)| := by
      rw [hcoord]
      have := abs_sub_abs_le_abs_add (a i₀ * ((q i₀ : Fin N → ℝ) (k i₀)))
        (∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀)))
      linarith
    have hnorm_ge : |((S_lin a : V) : Fin N → ℝ) (k i₀)| ≤ ‖S_lin a‖ :=
      pi_coord_abs_le_norm (S_lin a : Fin N → ℝ) (k i₀)
    linarith
  have hden_pos : 0 < 4 - 3 * ‖P‖ := by linarith
  have hS_inj : Function.Injective S_lin := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 := hS_lower a
    rw [ha, norm_zero] at h0
    have ha0 : ‖a‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp ha0
  have hfin : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_fin_fun]
  have hS_surj : Function.Surjective S_lin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hS_inj
  let S_eq : (Fin n → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective S_lin ⟨hS_inj, hS_surj⟩
  let S_ceq : (Fin n → ℝ) ≃L[ℝ] V :=
    { toLinearEquiv := S_eq
      continuous_toFun := S_eq.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := S_eq.symm.toLinearMap.continuous_of_finiteDimensional }
  let T : V ≃L[ℝ] (Fin n → ℝ) := S_ceq.symm
  have hT_symm_le : ‖T.symm.toContinuousLinearMap‖ ≤ ‖P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P)
    intro a
    exact hS_upper a
  have hT_le : ‖T.toContinuousLinearMap‖ ≤ (4 - 3 * ‖P‖)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hden_pos.le)
    intro u
    have hlow := hS_lower (T u)
    have hST : S_lin (T u) = u := S_ceq.apply_symm_apply u
    rw [hST] at hlow
    have hmul : (4 - 3 * ‖P‖) * ‖T u‖ ≤ (4 - 3 * ‖P‖) * ((4 - 3 * ‖P‖)⁻¹ * ‖u‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]
      exact hlow
    exact le_of_mul_le_mul_left hmul hden_pos
  have hdist_mem : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ∈
      {r : ℝ | ∃ T' : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
        ‖T'.toContinuousLinearMap‖ * ‖T'.symm.toContinuousLinearMap‖ = r} :=
    ⟨T, rfl⟩
  have hcs : distanceToSupSpace V ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ :=
    csInf_le (distSet_bddBelow V) hdist_mem
  have hprod : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
      ‖P‖ / (4 - 3 * ‖P‖) := by
    calc
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖
          ≤ (4 - 3 * ‖P‖)⁻¹ * ‖P‖ :=
            mul_le_mul hT_le hT_symm_le (ContinuousLinearMap.opNorm_nonneg _)
              (inv_nonneg.mpr hden_pos.le)
      _ = ‖P‖ / (4 - 3 * ‖P‖) := by rw [div_eq_inv_mul]
  exact hcs.trans hprod

theorem main : H1 → H2 → OMA.R_arxiv_2610_06141_R3.H2 := by
  intro low high N V hn no _ lam hlam
  have hV : V ≠ ⊥ := by
    intro e; rw [e,finrank_bot] at hn; omega
  set D := distanceToSupSpace V
  have hlam1 : (1 : ℝ) ≤ lam := one_le_projectionConstant hV
  have hden_lam : 0 < 4 - 3 * lam := by linarith
  by_contra hlt
  push Not at hlt
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < lam / (4 - 3 * lam) := div_pos (by linarith) hden_lam
    linarith
  have h13D_pos : 0 < 1 + 3 * D := by linarith
  have hlam_lt : lam < 4 * D / (1 + 3 * D) := by
    rw [lt_div_iff₀ h13D_pos]
    have hmul : lam < D * (4 - 3 * lam) := (div_lt_iff₀ hden_lam).mp hlt
    linarith
  have hbound_lt : 4 * D / (1 + 3 * D) < 4 / 3 := by
    rw [div_lt_div_iff₀ h13D_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  obtain ⟨r, ⟨P, hP, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt (projSet_nonempty V) hlam_lt
  have hP_lt : ‖P‖ < 4 / 3 := hr_lt.trans hbound_lt
  have hD_le := estimate hV hn no low high P hP hP_lt
  have hden_P : 0 < 4 - 3 * ‖P‖ := by linarith
  have hP_gt : ‖P‖ / (4 - 3 * ‖P‖) < D := by
    rw [div_lt_iff₀ hden_P]
    have hr_mul : ‖P‖ * (1 + 3 * D) < 4 * D := (lt_div_iff₀ h13D_pos).mp hr_lt
    linarith
  linarith

end OMA.R_arxiv_2610_06141_R3_H2_R1
