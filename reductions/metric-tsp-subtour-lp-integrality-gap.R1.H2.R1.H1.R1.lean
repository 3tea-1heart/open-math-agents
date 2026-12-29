import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1

-- Reduction metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H1.R1
-- Credit: @iKzN

namespace OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H1_R1
open Finset OMA.S_metric_tsp_subtour_lp_integrality_gap

open scoped Matrix

/-- A finite family of integer columns has no strictly positive real test
functional exactly when at most dimension plus one columns have a
positive integer dependence. The Gram matrix fixes all coefficients
from the selected columns, leaving only a finite search. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Set (ι → ℤ)), A.Finite →
    ((∀ c : ι → ℝ, ∃ z ∈ A, (∑ e, c e * (z e : ℝ)) ≤ 0) ↔
      ∃ (k : ℕ) (z : Fin k → ι → ℤ),
        0 < k ∧ k ≤ Fintype.card ι + 1 ∧ (∀ i, z i ∈ A) ∧
        let M : Matrix (Option ι) (Fin k) ℤ :=
          Matrix.of fun e j => Option.elim e 1 (fun i => z j i)
        let G := M.transpose * M
        let w := G.det • (G.adjugate *ᵥ (fun _ => (1 : ℤ)))
        (∀ i, 0 < w i) ∧ ∀ e, ∑ i, w i * z i e = 0)

/-- Integer certificate for a quartic graph. In each row take three copies
of a Hamiltonian cycle, then add a formal detour at every vertex. Its
two legs contribute +1 each and its base contributes -1. The detours
are signed vectors, with no adjacency requirement in the cycle. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ m : Sym2 (Fin n) → ℕ, (∀ e, m e ≤ 2) → (∀ e ∉ completeEdges n, m e = 0) →
    (∀ v : Fin n, ∑ e ∈ cut n {v}, m e = 4) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 ≤ ∑ e ∈ cut n S, m e) →
    let unit (u v : Fin n) (e : Sym2 (Fin n)) : ℤ := if e = s(u,v) then 1 else 0
    let row (T : Finset (Sym2 (Fin n))) (p q : Fin n → Fin n) (e : Sym2 (Fin n)) : ℤ :=
      (if e ∈ T then 3 else 0) - 2 * (m e : ℤ) +
      ∑ v, (unit (p v) v e + unit v (q v) e - unit (p v) (q v) e)
    let A : Set (Sym2 (Fin n) → ℤ) := {z | ∃ (T : Finset (Sym2 (Fin n))) (p q : Fin n → Fin n),
      (∃ (a : Fin n) (t : (⊤ : SimpleGraph (Fin n)).Walk a a),
        t.IsHamiltonianCycle ∧ T = t.edges.toFinset) ∧
      (∀ v, p v ≠ v ∧ v ≠ q v ∧ p v ≠ q v) ∧ z = row T p q}
    ∃ (k : ℕ) (z : Fin k → Sym2 (Fin n) → ℤ),
      0 < k ∧ k ≤ Fintype.card (Sym2 (Fin n)) + 1 ∧
      (∀ i, z i ∈ A) ∧
      let M : Matrix (Option (Sym2 (Fin n))) (Fin k) ℤ :=
        Matrix.of fun e j => Option.elim e 1 (fun i => z j i)
      let G := M.transpose * M
      let w := G.det • (G.adjugate *ᵥ (fun _ => (1 : ℤ)))
      (∀ i, 0 < w i) ∧ ∀ e, ∑ i, w i * z i e = 0

variable {n : ℕ}

lemma score (m : Sym2 (Fin n) → ℕ) (c : Sym2 (Fin n) → ℝ)
    (T : Finset (Sym2 (Fin n))) (p q : Fin n → Fin n) :
    let unit (u v : Fin n) (e : Sym2 (Fin n)) : ℤ := if e = s(u,v) then 1 else 0
    let z (e : Sym2 (Fin n)) : ℤ :=
      (if e ∈ T then 3 else 0) - 2 * (m e : ℤ) +
      ∑ v, (unit (p v) v e + unit v (q v) e - unit (p v) (q v) e)
    (∑ e, c e * (z e : ℝ)) =
      3 * (∑ e ∈ T, c e) - 2 * (∑ e, c e * (m e : ℝ)) +
        ∑ v, (c s(p v,v) + c s(v,q v) - c s(p v,q v)) := by
  intro unit z
  have one (u v : Fin n) : ∑ e, c e * (unit u v e : ℝ) = c s(u,v) := by
    simp [unit]
  unfold z
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Int.cast_ofNat, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  congr 1
  · have eq : ∑ e, c e * (↑(if e ∈ T then (3 : ℤ) else 0) : ℝ) = 3 * ∑ e ∈ T, c e := by
      simp only [apply_ite Int.cast, Int.cast_ofNat, Int.cast_zero, mul_ite, mul_zero,
        sum_ite_mem, univ_inter, ← sum_mul]
      ring
    rw [eq]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp_rw [mul_sum]
    simp_rw [sum_comm (s := (univ : Finset (Sym2 (Fin n)))) (t := (univ : Finset (Fin n))), one]

theorem main : H1 → H2 → OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1.H1 := by
  intro dual cert n hn c hc m upper off deg cuts
  let unit (u v : Fin n) (e : Sym2 (Fin n)) : ℤ := if e = s(u,v) then 1 else 0
  let row (T : Finset (Sym2 (Fin n))) (p q : Fin n → Fin n) (e : Sym2 (Fin n)) : ℤ :=
    (if e ∈ T then 3 else 0) - 2 * (m e : ℤ) +
    ∑ v, (unit (p v) v e + unit v (q v) e - unit (p v) (q v) e)
  let A : Set (Sym2 (Fin n) → ℤ) := {z | ∃ (T : Finset (Sym2 (Fin n))) (p q : Fin n → Fin n),
    (∃ (a : Fin n) (t : (⊤ : SimpleGraph (Fin n)).Walk a a),
      t.IsHamiltonianCycle ∧ T = t.edges.toFinset) ∧
    (∀ v, p v ≠ v ∧ v ≠ q v ∧ p v ≠ q v) ∧ z = row T p q}
  have finite : A.Finite := by
    let f (a : Finset (Sym2 (Fin n)) × (Fin n → Fin n) × (Fin n → Fin n)) :=
      row a.1 a.2.1 a.2.2
    apply (Set.finite_range f).subset
    rintro z ⟨T,p,q,_,_,rfl⟩
    exact ⟨(T,p,q), rfl⟩
  obtain ⟨z,hz,hcost⟩ := (dual _ A finite).mpr (cert n hn m upper off deg cuts) c
  obtain ⟨T,p,q,tour,legs,rfl⟩ := hz
  have floor := hc.1.2.2.2 T tour
  have extra : 0 ≤ ∑ v, (c s(p v,v) + c s(v,q v) - c s(p v,q v)) := by
    apply sum_nonneg
    intro v _
    obtain ⟨l,r,h⟩ := legs v
    exact sub_nonneg.mpr (hc.1.1.2 _ _ _ l r h)
  have cost : (∑ e ∈ completeEdges n, c e * (m e : ℝ)) = ∑ e, c e * (m e : ℝ) := by
    apply sum_subset (subset_univ _)
    intro e _ he
    simp [off e he]
  rw [cost]
  have h := score m c T p q
  change (∑ e, c e * (row T p q e : ℝ)) = _ at h
  linarith only [floor,extra,hcost,h]

end OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H1_R1
