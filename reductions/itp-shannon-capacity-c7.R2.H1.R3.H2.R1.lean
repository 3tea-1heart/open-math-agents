import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R3
import Mathlib

/-!
# Simultaneous line degrees in two copies of a seven-cycle code

For pairs of words use the six parallel classes x - a y = z, a nonzero.
Repeatedly discard an entire line containing few surviving pairs. A label
can be discarded only once in its parallel class. Thus a large code square
leaves a subset in which every pair has many companions in all six
directions simultaneously. The subset need not be a Cartesian product.

The first step, proved below, counts the cost for arbitrary finite maps.
The second is the open extremal estimate on the surviving configurations.
The two projections may be different codes. We impose no balance condition.
-/

namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R3_H2_R1

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped Classical

/-- Peeling bound for simultaneous lower bounds on all fibre sizes. -/
def H1 : Prop :=
  ∀ (X I Z : Type) [Fintype I] [Fintype Z] [DecidableEq Z] (f : I → X → Z)
    (t : ℝ) (S : Finset X),
    t ≥ 0 → ∃ T ⊆ S,
      (S.card : ℝ) ≤ T.card + Fintype.card I * (Fintype.card Z : ℝ) * t ∧
      ∀ p ∈ T, ∀ i, t ≤ ((T.filter fun q => f i q = f i p).card : ℝ)

/-- The extremal problem concerns sets with large minimum line degrees.
The thresholds on line size and total size may be chosen separately. -/
def H2 : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < lovaszThetaOddCycle 7 ∧ 0 < b ∧
    7 * b < (lovaszThetaOddCycle 7)^2 ∧
    ∀ d : ℕ, 0 < d →
    ∀ T : Finset ((Fin d → Fin 7) × (Fin d → Fin 7)),
      (strongPow (cycleGraph 7) d).IsIndepSet (↑(T.image Prod.fst) : Set _) →
      (strongPow (cycleGraph 7) d).IsIndepSet (↑(T.image Prod.snd) : Set _) →
      (∀ p ∈ T, ∀ u : Fin 7, u ≠ 0 →
        b^d ≤ ((T.filter fun q => (fun i => q.1 i - u * q.2 i) =
          (fun i => p.1 i - u * p.2 i)).card : ℝ)) →
      (T.card : ℝ) ≤ (a^2)^d

theorem peel : H1 := by
  classical
  intro X I Z _ _ _ f t S ht
  let labels (A : Finset X) := (univ : Finset (I × Z)).filter fun e =>
    ∃ p ∈ A, f e.1 p = e.2
  suffices ∀ A : Finset X, ∃ T ⊆ A,
      (A.card : ℝ) ≤ T.card + (labels A).card * t ∧
      ∀ p ∈ T, ∀ i, t ≤ ((T.filter fun q => f i q = f i p).card : ℝ) by
    obtain ⟨T, hT, hcost, hdeg⟩ := this S
    refine ⟨T, hT, hcost.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ ht) _), hdeg⟩
    exact_mod_cast (show (labels S).card ≤ Fintype.card I * Fintype.card Z by
      simpa using card_le_univ (labels S))
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases good : ∀ p ∈ A, ∀ i, t ≤ ((A.filter fun q => f i q = f i p).card : ℝ)
    · exact ⟨A, Subset.rfl, le_add_of_nonneg_right (by positivity), good⟩
    push Not at good
    obtain ⟨p, hp, i, thin⟩ := good
    let B := A.filter fun q => ¬ f i q = f i p
    have sub : B ⊆ A := filter_subset _ _
    have miss : p ∉ B := fun h => (mem_filter.mp h).2 rfl
    obtain ⟨T, hT, cost, deg⟩ := ih B ⟨sub, fun h => miss (h hp)⟩
    have fewer : (labels B).card < (labels A).card := by
      apply card_lt_card
      constructor
      · intro e he
        obtain ⟨hu, q, hq, eq⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hu, q, sub hq, eq⟩
      · intro h
        have used : (i, f i p) ∈ labels A := mem_filter.mpr ⟨mem_univ _, p, hp, rfl⟩
        obtain ⟨_, q, hq, eq⟩ := mem_filter.mp (h used)
        exact (mem_filter.mp hq).2 eq
    have gap : ((labels B).card : ℝ) + 1 ≤ (labels A).card := by exact_mod_cast fewer
    have parts : ((A.filter fun q => f i q = f i p).card : ℝ) + B.card = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A) (fun q => f i q = f i p)
    refine ⟨T, hT.trans sub, ?_, deg⟩
    linarith [mul_le_mul_of_nonneg_right gap ht]

/-- The peeled part is charged to at most seven copies of the word space.
Only the six nonzero directions are actually used. -/
theorem square_bound (h : H1) {d : ℕ} (C : Finset (Fin d → Fin 7))
    (ind : (strongPow (cycleGraph 7) d).IsIndepSet (C : Set _))
    (b : ℝ) (hb : 0 < b) :
    ∃ T : Finset ((Fin d → Fin 7) × (Fin d → Fin 7)),
      (strongPow (cycleGraph 7) d).IsIndepSet (↑(T.image Prod.fst) : Set _) ∧
      (strongPow (cycleGraph 7) d).IsIndepSet (↑(T.image Prod.snd) : Set _) ∧
      (∀ p ∈ T, ∀ u : Fin 7, u ≠ 0 →
        b^d ≤ ((T.filter fun q => (fun i => q.1 i - u * q.2 i) =
          (fun i => p.1 i - u * p.2 i)).card : ℝ)) ∧
      (C.card : ℝ)^2 ≤ T.card + 7 * (7*b)^d := by
  classical
  let f (u : {u : Fin 7 // u ≠ 0}) (p : (Fin d → Fin 7) × (Fin d → Fin 7)) :=
    fun i => p.1 i - u.val * p.2 i
  obtain ⟨T, sub, cost, deg⟩ := h _ _ _ f (b^d) (C ×ˢ C) (by positivity)
  refine ⟨T, ind.mono ?_, ind.mono ?_, fun p hp u hu => deg p hp ⟨u, hu⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (sub hp)).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (sub hp)).2
  · have dirs : Fintype.card {u : Fin 7 // u ≠ 0} = 6 := by decide
    rw [card_product, dirs, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at cost
    push_cast at cost
    rw [mul_pow]
    nlinarith [show 0 ≤ (7:ℝ)^d * b^d by positivity]

/-- Absorb a fixed multiplicative loss by taking a long enough word. -/
theorem absorb {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ N : ℕ, ∀ d ≥ N, 8 * r^d ≤ s^d := by
  have gt : 1 < s / r := (one_lt_div hr).mpr hrs
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (8 : ℝ) gt
  refine ⟨N, fun d hd => ?_⟩
  have h := hN.le.trans (pow_le_pow_right₀ gt.le hd)
  rw [div_pow] at h
  exact (le_div_iff₀ (pow_pos hr d)).mp h

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R3.H2 := by
  intro h hcore
  apply OMA.R_itp_shannon_capacity_c7_R2_H1_R3.equivalent.mpr
  obtain ⟨a, b, ha, haθ, hb, hbθ, bound⟩ := hcore
  let r := max (a^2) (7*b)
  have hr : 0 < r := lt_max_of_lt_left (by positivity)
  have hθ : r < (lovaszThetaOddCycle 7)^2 :=
    max_lt (pow_lt_pow_left₀ haθ ha.le (by decide)) hbθ
  obtain ⟨c, hc, hcθ⟩ := exists_between ((Real.sqrt_lt' (ha.trans haθ)).mpr hθ)
  have cp := (Real.sqrt_pos.2 hr).trans hc
  obtain ⟨N, hN⟩ := absorb hr ((Real.sqrt_lt' cp).mp hc)
  refine ⟨c, cp, hcθ, ?_⟩
  intro J
  let j := max J (N+1)
  refine ⟨j, le_max_left _ _, ?_⟩
  intro C ind _
  let d := 7 * j.factorial
  have hd : N < d := by
    have hj : N+1 ≤ j := le_max_right _ _
    have hjf := Nat.self_le_factorial j
    unfold d
    omega
  obtain ⟨T, left, right, thick, cost⟩ := square_bound h C ind b hb
  have small := bound d (by omega) T left right thick
  have one : (a^2)^d ≤ r^d := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have two : (7*b)^d ≤ r^d := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (pow_nonneg cp.le d) (by decide : 2 ≠ 0)).mp
  calc
    (C.card : ℝ)^2 ≤ 8 * r^d := by linarith only [cost, small, one, two]
    _ ≤ (c^2)^d := hN d hd.le
    _ = (c^d)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end OMA.R_itp_shannon_capacity_c7_R2_H1_R3_H2_R1
