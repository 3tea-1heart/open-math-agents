import OMAReductions.R_mo_162776_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_162776_R1_H1_R1_H2

open OMA.S_mo_162776 OMA.R_mo_162776_R1_H1_R1 Filter Set
open scoped Topology BigOperators

private lemma finiteSum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, (n : ℝ) ≤ a n)
    (f : ℕ → E → F) {r : ℕ} (hf : ∀ n, ContDiff ℝ r (f n))
    (hz : ∀ n x, ‖x‖ ≤ a n → f n x = 0) :
    ContDiff ℝ r (fun x => ∑ᶠ n, f n x) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
  have hs : ContDiff ℝ r (fun y => ∑ n ∈ Finset.range N, f n y) :=
    ContDiff.sum (fun n _ => hf n)
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_norm.continuousAt : ContinuousAt (fun y : E => ‖y‖) x)
    (Iio_mem_nhds (lt_add_one ‖x‖))] with y hy
  change ‖y‖ < ‖x‖ + 1 at hy
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra! hnot
  have hle : N ≤ n := by simpa using hnot
  exact hn (hz n y (by linarith [ha n, (show (N : ℝ) ≤ n by exact_mod_cast hle)]))

private lemma assemble : H2 := by
  classical
  intro d r v ε hv hε a b q f ha0 hb hgap hqc hz hs hfc hfr hfi hfo hin
  have haStep (n : ℕ) : a n + 2 ≤ a (n + 1) := by linarith [hb n, hgap n]
  have haMono : Monotone a := monotone_nat_of_le_succ (fun n => by linarith [haStep n])
  have hab : ∀ {i j}, i < j → b i + 1 ≤ a j :=
    fun {i j} hij => (hgap i).trans (haMono (Nat.succ_le_of_lt hij))
  have ha : ∀ n : ℕ, (n : ℝ) ≤ a n := by
    intro n
    induction n with
    | zero => simpa using ha0
    | succ n ih => push_cast; linarith [haStep n]
  let Q : Space d → Space d := fun x => ∑ᶠ n, (q n) x
  let V : Space d → ℝ := fun x => ∑ᶠ n, (f n) x
  have hQ : ContDiff ℝ r Q := finiteSum a ha _ (fun n => hqc n)
    (fun n x hx => hz n x (Or.inl (by linarith)))
  have hV : ContDiff ℝ 1 V :=
    finiteSum a ha _ (fun n => hfc n) (fun n => hfi n)
  have hQband (n : ℕ) {x : Space d} (hx₁ : a n < ‖x‖) (hx₂ : ‖x‖ < b n) :
      Q =ᶠ[𝓝 x] (q n) := by
    filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds hx₁),
      continuous_norm.continuousAt (Iio_mem_nhds hx₂)] with y hy₁ hy₂
    change a n < ‖y‖ at hy₁
    change ‖y‖ < b n at hy₂
    apply finsum_eq_single _ n
    intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · exact hz j y (Or.inr (by linarith [hab h]))
    · exact hz j y (Or.inl (by linarith [hab h]))
  have hQzero {x : Space d}
      (hx : ¬ ∃ n, a n < ‖x‖ ∧ ‖x‖ < b n) :
      Q =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt (Ioo_mem_nhds
      (show ‖x‖ - 1 / 4 < ‖x‖ by linarith) (show ‖x‖ < ‖x‖ + 1 / 4 by linarith))]
      with y hy
    change ‖x‖ - 1 / 4 < ‖y‖ ∧ ‖y‖ < ‖x‖ + 1 / 4 at hy
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    apply hz n
    by_cases h : a n < ‖x‖
    · right
      have h' : b n ≤ ‖x‖ := le_of_not_gt (fun h' => hx ⟨n, h, h'⟩)
      linarith
    · left
      have h' := le_of_not_gt h
      linarith
  have hVcut {x : Space d} {N : ℕ} (hx : ‖x‖ ≤ a N) :
      V x = ∑ j ∈ Finset.range N, (f j) x := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra! hnot
    have hle : N ≤ j := by simpa using hnot
    exact hj (hfi j x (hx.trans (haMono hle)))
  have hVlower {x : Space d} {N : ℕ} (hx : b N ≤ ‖x‖) : (N : ℝ) + 1 ≤ V x := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max ‖x‖ (N + 1 : ℕ) )
    have hNM : N + 1 ≤ M := by
      exact_mod_cast ((le_max_right _ _).trans hM.le : ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ))
    rw [hVcut ((le_max_left _ _).trans (hM.le.trans (ha M)))]
    calc
      (N : ℝ) + 1 = ∑ j ∈ Finset.range (N + 1), (f j) x := by
        have he : ∀ j ∈ Finset.range (N + 1), (f j) x = 1 := by
          intro j hj
          apply hfo j
          have hj' := Finset.mem_range.mp hj
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj') with rfl | hjN
          · exact hx
          · linarith [hab hjN, hb N]
        rw [Finset.sum_congr rfl he]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
        (fun j _ _ => (hfr j x).1)
  have hVband (n : ℕ) {x : Space d} (hx₁ : a n < ‖x‖) (hx₂ : ‖x‖ < b n) :
      V =ᶠ[𝓝 x] (fun y => (n : ℝ) + (f n) y) := by
    filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds hx₁),
      continuous_norm.continuousAt (Iio_mem_nhds hx₂)] with y hy₁ hy₂
    change a n < ‖y‖ at hy₁
    change ‖y‖ < b n at hy₂
    rw [hVcut (N := n + 1) (by linarith [hgap n]), Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro j hj
      exact hfo j y (by linarith [hab (Finset.mem_range.mp hj)])
  refine ⟨v + Q, hv.add hQ, ?_, V, hV, ?_, ?_⟩
  · intro k hk x
    rw [iteratedFDeriv_add_apply (hv.contDiffAt.of_le (by exact_mod_cast hk))
      (hQ.contDiffAt.of_le (by exact_mod_cast hk)), add_sub_cancel_left]
    by_cases hx : ∃ n, a n < ‖x‖ ∧ ‖x‖ < b n
    · obtain ⟨n, hn₁, hn₂⟩ := hx
      rw [((hQband n hn₁ hn₂).iteratedFDeriv ℝ k).eq_of_nhds]
      exact hs n k hk x
    · rw [((hQzero hx).iteratedFDeriv ℝ k).eq_of_nhds]
      simpa using hε x
  · apply tendsto_atTop.2
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    filter_upwards [(tendsto_norm_cocompact_atTop (E := Space d)).eventually_ge_atTop
      (b n)] with x hx
    linarith [hVlower hx]
  · intro n x hx
    have hxa : a n < ‖x‖ := by
      by_contra! hle
      have hsum : (∑ j ∈ Finset.range n, (f j) x) ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => (hfr j x).2)
          _ = _ := by simp
      linarith [hVcut hle]
    have hxb : ‖x‖ < b n := by
      by_contra! hle
      linarith [hVlower hle]
    have heq := hVband n hxa hxb
    have hh : (f n) x = 1 / 2 := by linarith [heq.eq_of_nhds]
    have hd := heq.fderiv_eq (𝕜 := ℝ)
    have hraw : fderiv ℝ (fun y => (n : ℝ) + (f n) y) x = fderiv ℝ (f n) x := by
      exact (((hfc n).differentiable (by simp) x).hasFDerivAt.const_add _).fderiv
    rw [hd, hraw]
    change fderiv ℝ (f n) x (v x + Q x) < 0
    rw [(hQband n hxa hxb).eq_of_nhds]
    exact hin n x hh

end OMA.P_mo_162776_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_162776_R1_H1_R1.H2 :=
  OMA.P_mo_162776_R1_H1_R1_H2.assemble
