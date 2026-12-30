import OMAStatements.S_mo_425670_c2

namespace OMA.P_mo_425670_c2

open OMA.S_mo_425670_c2

lemma placement_inl {k m : ℕ} (i : Fin k ↪o Fin (k + m)) (j : Fin k) :
    placement i (Sum.inl j) = i j := by
  unfold placement
  rw [finSumEquivOfFinset_inl]
  exact (congrFun (Finset.orderEmbOfFin_unique _ (f := i) (fun x => by simp) i.strictMono) j).symm

lemma placement_inr {k m : ℕ} (i : Fin k ↪o Fin (k + m)) (f : Fin m → Fin (k + m))
    (hf : StrictMono f) (h : ∀ r j, i j ≠ f r) (r : Fin m) :
    placement i (Sum.inr r) = f r := by
  unfold placement
  rw [finSumEquivOfFinset_inr]
  exact (congrFun (Finset.orderEmbOfFin_unique _ (f := f) (fun x => by simp [h]) hf) r).symm

lemma mem_chart {k m : ℕ} (i : Fin k ↪o Fin (k + m)) (A : Matrix (Fin m) (Fin k) ℝ)
    (v : Fin (k + m) → ℝ) :
    v ∈ chart i A ↔ ∀ r, v (placement i (Sum.inr r)) = ∑ j, A r j * v (i j) := by
  unfold chart
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ r
    have h1 : ∀ j, (((Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).submatrix
        (placement i).symm id).mulVecLin x) (i j) = x j := by
      intro j
      rw [← placement_inl i j]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp only [h1]
    simp [Matrix.mulVec, dotProduct]
  · intro h
    refine ⟨fun j => v (i j), ?_⟩
    funext r
    obtain ⟨s, rfl⟩ := (placement i).surjective r
    rcases s with j | r
    · conv_rhs => rw [placement_inl]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · rw [h r]
      simp [Matrix.mulVec, dotProduct]

lemma chart_injective {k m : ℕ} (i : Fin k ↪o Fin (k + m)) :
    Function.Injective (chart (m := m) i) := by
  intro B B' h
  ext r j
  let v : Fin (k + m) → ℝ := fun x =>
    Sum.elim (fun c => if c = j then (1 : ℝ) else 0) (fun r => B r j) ((placement i).symm x)
  have hl : ∀ c, v (i c) = if c = j then (1 : ℝ) else 0 := by
    intro c
    rw [← placement_inl i c]
    simp [v]
  have hr : ∀ r, v (placement i (Sum.inr r)) = B r j := by
    intro r
    simp [v]
  have hv : v ∈ chart i B := by
    rw [mem_chart]
    intro r
    simp [hl, hr]
  rw [h, mem_chart] at hv
  have := hv r
  simpa [hl, hr] using this

lemma mem_first {k m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ)
    (v : Fin (k + 1 + (m + 1)) → ℝ) :
    v ∈ chart (firstIdx k m) A ↔
      ∀ r, v (Fin.natAdd (k + 1) r) = ∑ j, A r j * v (firstIdx k m j) := by
  rw [mem_chart]
  have h := placement_inr (firstIdx k m) (Fin.natAdd (k + 1)) (Fin.strictMono_natAdd _) (by
    intro r j h
    have := congrArg Fin.val h
    change j.val = k + 1 + r.val at this
    omega)
  simp only [h]

/-- The rows outside `2, …, k + 1`. -/
def rest (k m : ℕ) : Fin (m + 1) → Fin (k + 1 + (m + 1)) :=
  Fin.cons ⟨0, by omega⟩ (fun r : Fin m => Fin.natAdd (k + 1) r.succ)

lemma mem_second {k m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ)
    (v : Fin (k + 1 + (m + 1)) → ℝ) :
    v ∈ chart (secondIdx k m) A ↔
      ∀ r, v (rest k m r) = ∑ j, A r j * v (secondIdx k m j) := by
  rw [mem_chart]
  have h := placement_inr (secondIdx k m) (rest k m) (by
    intro a b hab
    rw [Fin.lt_def] at hab ⊢
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp [rest] at hab ⊢ <;> omega) (by
    intro r j h
    have := congrArg Fin.val h
    induction r using Fin.cases with
    | zero =>
      change j.val + 1 = 0 at this
      omega
    | succ r =>
      change j.val + 1 = k + 1 + (r.val + 1) at this
      omega)
  simp only [h]

lemma first_zero (k m : ℕ) : firstIdx k m 0 = rest k m 0 := rfl

lemma first_succ (k m : ℕ) (j : Fin k) :
    firstIdx k m j.succ = secondIdx k m j.castSucc := rfl

lemma second_last (k m : ℕ) : secondIdx k m (Fin.last k) = Fin.natAdd (k + 1) 0 := rfl

lemma rest_succ (k m : ℕ) (r : Fin m) : rest k m r.succ = Fin.natAdd (k + 1) r.succ := rfl

lemma chart_transition {k m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ) (h : A 0 0 ≠ 0) :
    chart (secondIdx k m) (transition A) = chart (firstIdx k m) A := by
  ext v
  rw [mem_first, mem_second, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.sum_univ_castSucc (f := fun j => transition A _ j * _),
    Fin.sum_univ_succ (f := fun j => A _ j * _), first_zero, first_succ, second_last, rest_succ]
  generalize v (rest k m 0) = x
  generalize v (Fin.natAdd (k + 1) 0) = y
  have e0 : ∑ j : Fin k, transition A 0 j.castSucc * v (secondIdx k m j.castSucc)
      = -(∑ j : Fin k, A 0 j.succ * v (secondIdx k m j.castSucc)) / A 0 0 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [transition]
    ring
  have e1 : ∀ r : Fin m, ∑ j : Fin k, transition A r.succ j.castSucc * v (secondIdx k m j.castSucc)
      = (∑ j : Fin k, A r.succ j.succ * v (secondIdx k m j.castSucc))
        - A r.succ 0 / A 0 0 * ∑ j : Fin k, A 0 j.succ * v (secondIdx k m j.castSucc) := by
    intro r
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [transition]
    ring
  have t0 : transition A 0 (Fin.last k) = 1 / A 0 0 := by simp [transition]
  have t1 : ∀ r : Fin m, transition A r.succ (Fin.last k) = A r.succ 0 / A 0 0 := by
    intro r; simp [transition]
  simp only [e0, e1, t0, t1]
  generalize ∑ j : Fin k, A 0 j.succ * v (secondIdx k m j.castSucc) = s
  have key : x = -s / A 0 0 + 1 / A 0 0 * y ↔ y = A 0 0 * x + s := by
    constructor
    · intro hx
      rw [hx]
      field_simp
      ring
    · intro hy
      rw [hy]
      field_simp
      ring
  rw [key]
  refine and_congr_right fun hy => forall_congr' fun r => ?_
  have : ∀ t : ℝ, t - A r.succ 0 / A 0 0 * s + A r.succ 0 / A 0 0 * y = A r.succ 0 * x + t := by
    intro t
    rw [hy]
    field_simp
    ring
  rw [this]

lemma not_mem {k m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ) (h : A 0 0 = 0) :
    chart (secondIdx k m) B ≠ chart (firstIdx k m) A := by
  intro hB
  let v : Fin (k + 1 + (m + 1)) → ℝ := Fin.append
    (Fin.cons 1 fun _ => 0) (fun r => A r 0)
  have v0 : v (rest k m 0) = 1 := by
    have : rest k m 0 = Fin.castAdd (m + 1) 0 := rfl
    simp [v, this]
  have v1 : ∀ j : Fin k, v (secondIdx k m j.castSucc) = 0 := by
    intro j
    have : secondIdx k m j.castSucc = Fin.castAdd (m + 1) j.succ := rfl
    simp [v, this]
  have v2 : ∀ r, v (Fin.natAdd (k + 1) r) = A r 0 := by
    intro r
    simp [v]
  have hv : v ∈ chart (firstIdx k m) A := by
    rw [mem_first]
    intro r
    rw [Fin.sum_univ_succ]
    simp [first_zero, first_succ, v0, v1, v2]
  rw [← hB, mem_second] at hv
  have := hv 0
  rw [Fin.sum_univ_castSucc] at this
  simp [second_last, v0, v1, v2, h] at this

end OMA.P_mo_425670_c2

open OMA.S_mo_425670_c2 OMA.P_mo_425670_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_425670_c2.main := by
  intro k m A
  refine ⟨⟨?_, fun h => ⟨transition A, chart_transition A h⟩⟩, fun h B => ?_⟩
  · rintro ⟨B, hB⟩ h
    exact not_mem A B h hB
  · rw [← chart_transition A h]
    exact (chart_injective _).eq_iff
