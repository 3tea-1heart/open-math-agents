import OMAReductions.R_mo_308823_R1
import Mathlib

-- Reduction mo-308823.R1.H1.R1 of step mo-308823.R1.H1
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/308823

/-!
Separate growth at infinity from the local choices on a fixed cube.
A scale is constant on each eventual unit box. Normalize at that scale,
clipping the finitely many possible outliers to the cube. For the cover
of the cube one only needs a sequence of integer precisions per point.
-/

namespace OMA.R_mo_308823_R1_H1_R1
open Set

/-- A common envelope on each class modulo bounded differences.
One can try the absolute value of a class representative plus i+1. -/
def H1 : Prop :=
  ∃ b : (ℕ → ℝ) → ℕ → ℝ, (∀ y i, 0 < b y i) ∧
    (∀ y, ∃ N, ∀ i ≥ N, |y i| ≤ b y i) ∧
    ∀ y z, (∃ N, ∀ i ≥ N, |z i - y i| < 1) → b z = b y

/-- The bounded problem, with reciprocal integer mesh and no topology
in the data. Both the points and the labels lie in the closed cube. -/
def H2 : Prop :=
  let Q := {x : ℕ → ℝ | ∀ i, |x i| ≤ 1}
  ∀ k : (ℕ → ℝ) → ℕ → ℕ, ∃ A : (ℕ → ℝ) → Set (ℕ → ℝ),
    (∀ y ∈ Q, (A y).Nonempty ∧ (A y).Countable ∧ A y ⊆ Q) ∧
    (∀ y ∈ Q, ∀ a ∈ A y, ∃ N, ∀ i ≥ N, |y i - a i| < 1 / ((k a i : ℝ) + 1)) ∧
    ∀ y ∈ Q, ∀ a ∈ A y, ∃ r : ℕ → ℕ, ∀ z ∈ Q,
      (∃ N, ∀ i ≥ N, |z i - y i| < 1 / ((r i : ℝ) + 1)) → a ∈ A z

private lemma mesh (s a : ℝ) (U : Set ℝ) (ho : IsOpen U) (ha : s * a ∈ U) :
    ∃ k : ℕ, ∀ t : ℝ, |t - a| < 1 / ((k : ℝ) + 1) → s * t ∈ U := by
  have h : IsOpen ((fun t : ℝ => s * t) ⁻¹' U) := ho.preimage (by fun_prop)
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp h a ha
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact ⟨k, fun t ht => hs (show t ∈ Metric.ball a ε by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_trans ht hk)⟩

theorem main : H1 → H2 → OMA.R_mo_308823_R1.H1 := by
  classical
  rintro ⟨b, pos, major, same⟩ cube U hU
  let E (s a : ℕ → ℝ) : ℕ → ℝ := fun i => s i * a i
  have pick (s a : ℕ → ℝ) (i : ℕ) :
      ∃ k : ℕ, ∀ t : ℝ, |t - a i| < 1 / ((k : ℝ) + 1) → s i * t ∈ U (E s a) i :=
    mesh (s i) (a i) _ (hU (E s a) i).1 (hU (E s a) i).2
  choose k hk using pick
  choose A size cover persist using fun s => cube (k s)
  let clip (s t : ℝ) := max (-1) (min 1 (t / s))
  let C (s x : ℕ → ℝ) : ℕ → ℝ := fun i => clip (s i) (x i)
  have hC (s x : ℕ → ℝ) : ∀ i, |C s x i| ≤ 1 := by
    intro i
    exact abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  refine ⟨fun y => E (b y) '' A (b y) (C (b y) y), ?_, ?_, ?_⟩
  · intro y
    obtain ⟨hne, hc, _⟩ := size (b y) _ (hC (b y) y)
    exact ⟨hne.image _, hc.image _⟩
  · rintro y _ ⟨a, ha, rfl⟩
    obtain ⟨M, hM⟩ := major y
    obtain ⟨N, hN⟩ := cover (b y) _ (hC (b y) y) a ha
    refine ⟨max M N, fun i hi => ?_⟩
    have hp := pos y i
    have h := abs_le.mp (hM i (le_trans (le_max_left ..) hi))
    have hc : b y i * C (b y) y i = y i := by
      have hu : y i / b y i ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using h.2)
      have hl : -1 ≤ y i / b y i := (le_div_iff₀ hp).mpr (by simpa using h.1)
      simp only [C, clip, min_eq_right hu, max_eq_right hl]
      exact mul_div_cancel₀ _ hp.ne'
    exact hc ▸ hk (b y) a i _ (hN i (le_trans (le_max_right ..) hi))
  · rintro y _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr⟩ := persist (b y) _ (hC (b y) y) a ha
    let V (i : ℕ) := {t : ℝ | |t - y i| < 1} ∩
      {t : ℝ | |clip (b y i) t - C (b y) y i| < 1 / ((r i : ℝ) + 1)}
    refine ⟨V, fun i => ⟨?_, ?_⟩, ?_⟩
    · have c : Continuous (clip (b y i)) := by unfold clip; fun_prop
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt ((c.sub continuous_const).abs) continuous_const)
    · change |y i - y i| < 1 ∧ |clip (b y i) (y i) - clip (b y i) (y i)| < _
      simp only [sub_self, abs_zero]
      exact ⟨zero_lt_one, by positivity⟩
    · rintro z ⟨N, hN⟩
      have hz := same y z ⟨N, fun i hi => (hN i hi).1⟩
      change E (b y) a ∈ E (b z) '' A (b z) (C (b z) z)
      rw [hz]
      exact ⟨a, hr _ (hC (b y) z) ⟨N, fun i hi => (hN i hi).2⟩, rfl⟩

end OMA.R_mo_308823_R1_H1_R1
