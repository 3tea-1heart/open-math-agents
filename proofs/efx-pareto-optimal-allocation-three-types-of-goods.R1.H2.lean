import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Assign the individual goods injectively, then maximize total utility over
complete allocations with at most one item per person. A weak improvement
cannot empty an occupied bundle, so conservation of goods forces every
bundle size to stay unchanged. Thus a strict Pareto improvement would
contradict the same maximum.
-/

open Finset OMA.S_efx_pareto_optimal_allocation_three_types_of_goods

private lemma one_item {c : Fin 3} {z : Fin 3 → ℕ} (hz : (∑ d, z d) ≤ 1)
    (hc : 1 ≤ z c) (w : Fin 3 → ℝ) :
    (∑ d, w d * (z d : ℝ)) = w c := by
  have h := add_sum_erase univ z (mem_univ c)
  have he : z c = 1 := by omega
  rw [sum_eq_single c]
  · simp [he]
  · intro d _ hdc
    have hd := single_le_sum (f := z) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hdc, mem_univ d⟩)
    have : z d = 0 := by omega
    simp [this]
  · simp

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1.H2 := by
  classical
  intro n _ m _ hcount v hv
  let A := Fin n → Fin 3 → ℕ
  let valid : Set A := {x | IsCompleteAllocation m x ∧ ∀ i, (∑ c, x i c) ≤ 1}
  have exists_alloc : valid.Nonempty := by
    let Item := Σ c : Fin 3, Fin (m c)
    have hcard : Fintype.card Item ≤ Fintype.card (Fin n) := by
      simpa [Item, Fintype.card_sigma] using hcount
    obtain ⟨assign⟩ := Function.Embedding.nonempty_of_card_le hcard
    let x : A := fun i c => ∑ u : Fin (m c), if assign ⟨c,u⟩ = i then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · intro c
      unfold x
      rw [sum_comm]
      simp
    · intro i
      change (∑ c, ∑ u : Fin (m c), if assign ⟨c,u⟩ = i then 1 else 0) ≤ 1
      rw [← Fintype.sum_sigma (fun u : Item => if assign u = i then (1:ℕ) else 0)]
      by_cases h : ∃ u, assign u = i
      · obtain ⟨u, rfl⟩ := h
        simp [assign.injective.eq_iff]
      · push Not at h
        simp [h]
  have finite : valid.Finite := by
    apply (Set.finite_Iic (fun (_ : Fin n) (_ : Fin 3) => (1:ℕ))).subset
    intro x hx i c
    exact (single_le_sum (f := x i) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (hx.2 i)
  let score : A → ℝ := fun x => ∑ i, bundleValue v i (x i)
  obtain ⟨x,hx,maximal⟩ := finite.toFinset.exists_max_image score
    (by simpa using exists_alloc)
  simp only [Set.Finite.mem_toFinset] at hx maximal
  refine ⟨x,hx.1,?_,?_⟩
  · intro i j c hc
    have h : bundleValue v i (x j) = v i c := one_item (hx.2 j) hc (v i)
    rw [h, sub_self]
    exact sum_nonneg fun d _ => mul_nonneg (hv i d).le (Nat.cast_nonneg _)
  · rintro ⟨y,hy,weak,j,strict⟩
    have counts (i : Fin n) : (∑ c, x i c) ≤ ∑ c, y i c := by
      by_contra! h
      have hi := hx.2 i
      have hy0 (c : Fin 3) : y i c = 0 := by
        have hc := single_le_sum (f := y i) (fun _ _ => Nat.zero_le _) (mem_univ c)
        omega
      have hgood : ∃ c, 1 ≤ x i c := by
        by_contra! hn
        have hz (c) : x i c = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hn c))
        simp [hz] at h
      obtain ⟨c,hc⟩ := hgood
      have hxi : bundleValue v i (x i) = v i c := one_item hi hc (v i)
      have hyi : bundleValue v i (y i) = 0 := by simp [bundleValue, hy0]
      exact (hv i c).not_ge (by rw [← hxi, ← hyi]; exact weak i)
    have hy' : y ∈ valid := by
      refine ⟨hy, fun i => ?_⟩
      by_contra! h
      have lt : (∑ t, ∑ c, x t c) < ∑ t, ∑ c, y t c :=
        sum_lt_sum (fun t _ => counts t) ⟨i, mem_univ i, lt_of_le_of_lt (hx.2 i) h⟩
      have eq : (∑ t, ∑ c, x t c) = ∑ t, ∑ c, y t c := by
        rw [sum_comm, sum_comm (f := fun t c => y t c)]
        exact sum_congr rfl fun c _ => (hx.1 c).trans (hy c).symm
      exact lt.ne eq
    have gain : score x < score y :=
      sum_lt_sum (fun i _ => weak i) ⟨j,mem_univ j,strict⟩
    exact gain.not_ge (maximal y hy')
