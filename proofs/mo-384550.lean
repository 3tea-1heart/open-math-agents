import OMAStatements.S_mo_384550
import Mathlib
open MeasureTheory OMA.S_mo_384550
open scoped ENNReal
namespace Transfer
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
lemma symm (μ ν : Measure E) : W1 μ ν = W1 ν μ := by
  unfold W1
  congr 1
  funext f
  rw [abs_sub_comm]
lemma triangle (μ ν ρ : Measure E) : W1 μ ρ ≤ W1 μ ν + W1 ν ρ := by
  apply iSup_le
  intro f
  calc
    ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ρ)| ≤
        ENNReal.ofReal (|(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)| +
          |(∫ x, f.val x ∂ν) - (∫ x, f.val x ∂ρ)|) :=
      ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (le_iSup (fun f : {f : E → ℝ // LipschitzWith 1 f} =>
      ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)|) f)
      (le_iSup (fun f : {f : E → ℝ // LipschitzWith 1 f} =>
      ENNReal.ofReal |(∫ x, f.val x ∂ν) - (∫ x, f.val x ∂ρ)|) f)
lemma transfer (μ ν α β : Measure E) (a b : ℝ≥0∞)
    (ha : W1 μ α ≤ a) (hb : W1 ν β ≤ b) :
    W1 μ ν ≤ W1 α β + (a + b) := by
  have hb' : W1 β ν ≤ b := by rw [symm]; exact hb
  calc
    W1 μ ν ≤ W1 μ α + (W1 α β + W1 β ν) :=
      (triangle μ α ν).trans (add_le_add le_rfl (triangle α β ν))
    _ ≤ a + (W1 α β + b) := add_le_add ha (add_le_add le_rfl hb')
    _ = W1 α β + (a + b) := by ac_rfl
end Transfer

theorem OMA.solution : type_of% @OMA.S_mo_384550.main := by
  intro E Ω _ _ _ _ _ _ P _ μ ν x₀ hμ hν n m hn hm X Y hX hY a b
  apply le_trans (measure_mono (show
    {ω | W1 μ.toMeasure ν.toMeasure >
                W1 (empirical (X ω)) (empirical (Y ω)) + (a + b) ∨
             W1 (empirical (X ω)) (empirical (Y ω)) >
                W1 μ.toMeasure ν.toMeasure + (a + b)} ⊆
    {ω | W1 μ.toMeasure (empirical (X ω)) > a} ∪
    {ω | W1 ν.toMeasure (empirical (Y ω)) > b} from ?_))
    (measure_union_le _ _)
  intro ω hω
  change a < W1 μ.toMeasure (empirical (X ω)) ∨
    b < W1 ν.toMeasure (empirical (Y ω))
  by_contra h
  push_neg at h
  have ha : W1 μ.toMeasure (empirical (X ω)) ≤ a := h.1
  have hb : W1 ν.toMeasure (empirical (Y ω)) ≤ b := h.2
  rcases hω with hω | hω
  · exact (not_lt_of_ge (Transfer.transfer _ _ _ _ a b ha hb)) hω
  · have ha' : W1 (empirical (X ω)) μ.toMeasure ≤ a := by
      rw [Transfer.symm]; exact ha
    have hb' : W1 (empirical (Y ω)) ν.toMeasure ≤ b := by
      rw [Transfer.symm]; exact hb
    exact (not_lt_of_ge (Transfer.transfer _ _ _ _ a b ha' hb')) hω
