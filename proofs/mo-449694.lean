import OMAStatements.S_mo_449694
import Mathlib

-- Problem: mo-449694
-- Upstream: https://mathoverflow.net/questions/449694
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449694

open OMA.S_mo_449694

private theorem path_telescopes {S : Type*} (f : S → ℝ) (l : List (S × S))
    (x y : S) (h : IsPath x y l) : (l.map fun e => f e.1 - f e.2).sum = f x - f y := by
  induction l generalizing x with
  | nil => cases h; simp
  | cons e l ih =>
    obtain ⟨rfl, hp⟩ := h
    simp [ih _ hp]

private theorem canonical_bound (S : Type) (π : S → ENNReal) (c : S × S → ENNReal)
    (γ : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal)
    (hγ : ∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤)
    (hC : ∀ e, weightedCongestion π γ w e ≤ C * w e * c e)
    (f : S → ℝ) : varianceSum π f ≤ C * dirichletSum c f := by
  classical
  let D (e : S × S) := ENNReal.ofReal ((f e.1 - f e.2) ^ 2)
  unfold varianceSum dirichletSum
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  calc
    _ ≤ ∑' p : S × S, ∑' e, (if e ∈ γ p.1 p.2 then π p.1 * π p.2 * pathWeight w (γ p.1 p.2)
        else 0) * (D e / w e) := ENNReal.tsum_le_tsum fun p => by
      have hn := (hγ p.1 p.2).2
      have key : D p ≤ pathWeight w (γ p.1 p.2) * ∑ e ∈ (γ p.1 p.2).toFinset, D e / w e := by
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [pathWeight, ← List.sum_toFinset w hn, ENNReal.toReal_mul,
          ENNReal.toReal_sum fun e _ => (hw e).2,
          ENNReal.toReal_sum fun e _ => ENNReal.div_ne_top ENNReal.ofReal_ne_top (hw e).1.ne']
        simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _)]
        rw [← path_telescopes f _ _ _ (hγ p.1 p.2).1, ← List.sum_toFinset _ hn]
        exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => ENNReal.toReal_nonneg)
          (fun _ _ => by positivity) fun e _ =>
            (mul_div_cancel₀ _ (ENNReal.toReal_pos (hw e).1.ne' (hw e).2).ne').ge
      refine (mul_le_mul_right key _).trans_eq ?_
      rw [tsum_eq_sum (s := (γ p.1 p.2).toFinset) (by simp +contextual), ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he => by simp [List.mem_toFinset.1 he]
    _ ≤ C * _ := by
      rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun e => ?_
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_prod']
      refine (mul_le_mul_left (hC e) _).trans_eq ?_
      rw [mul_right_comm C, mul_assoc, ENNReal.mul_div_cancel (hw e).1.ne' (hw e).2, mul_assoc]

private theorem range_path (f : ℕ → ℕ) (n : ℕ) :
    IsPath (f 0) (f n) ((List.range n).map fun i => (f i, f (i + 1))) := by
  induction n generalizing f with
  | zero => exact rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact ⟨rfl, ih fun i => f (i + 1)⟩

private theorem geodesic_path (x y : ℕ) :
    IsPath x y (natGeodesic x y) ∧ (natGeodesic x y).Nodup := by
  unfold natGeodesic
  split_ifs <;> refine ⟨?_, List.nodup_range.map_on fun i hi j hj e => by simp at hi hj e; omega⟩
  · simpa [Nat.add_sub_of_le, Nat.add_assoc, *] using range_path (x + ·) (y - x)
  · simpa [Nat.sub_sub_self (by omega : y ≤ x), Nat.sub_add_eq] using range_path (x - ·) (x - y)

private theorem geodesic_mem {x y u v : ℕ} (h : (u, v) ∈ natGeodesic x y) :
    (v = u + 1 ∧ x ≤ u ∧ u < y) ∨ (u = v + 1 ∧ y ≤ v ∧ v < x) := by
  unfold natGeodesic at h
  split_ifs at h <;> simp at h <;> obtain ⟨i, hi, rfl, rfl⟩ := h <;> omega

private theorem geodesic_weight (x y : ℕ) :
    pathWeight mm1Weight (natGeodesic x y) ≤ 2 ^ max x y := by
  have h := Nat.geomSum_lt le_rfl (s := (natGeodesic x y).toFinset.image fun e => min e.1 e.2)
    (n := max x y) fun k hk => by
      simp at hk
      obtain ⟨u, v, h, rfl⟩ := hk
      have := geodesic_mem h
      omega
  rw [Finset.sum_image] at h
  · rw [pathWeight, ← List.sum_toFinset _ (geodesic_path x y).2]
    unfold mm1Weight
    exact_mod_cast h.le
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hb e
    have := geodesic_mem (List.mem_toFinset.1 ha)
    have := geodesic_mem (List.mem_toFinset.1 hb)
    simp at e ⊢
    omega

private theorem quarter_mul_two : (1 / 4 : ENNReal) * 2 = 2⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; norm_num

private theorem pi_total : (∑' n : ℕ, mm1Pi n) = 1 := by
  norm_num [mm1Pi, ENNReal.tsum_mul_left, ← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sub_of_le]

private theorem tail_le (k : ℕ) (F : ℕ → ℕ → ENNReal)
    (h : ∀ x y, F x y ≤ mm1Pi x * if k < y then mm1Pi y * 2 ^ y else 0) :
    ∑' x, ∑' y, F x y ≤ 3 / 4 * 2⁻¹ ^ k := by
  refine (ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum (h x)).trans_eq ?_
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pi_total, one_mul]
  rw [← (add_left_injective (k + 1)).tsum_eq fun n hn => ⟨n - (k + 1), by simp at hn ⊢; omega⟩]
  have (i : ℕ) : k < i + (k + 1) := by omega
  have e (i : ℕ) : i + (k + 1) = k + (i + 1) := by omega
  simp only [this, if_true, mm1Pi, mul_assoc, ← mul_pow, quarter_mul_two]
  simp only [e, pow_add _ k, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
    ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    mul_one]

private theorem weighted_edge (u v : ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight (u, v) ≤
      (3 / 4 : ENNReal) * mm1Weight (u, v) * mm1Cond (u, v) := by
  by_cases huv : v = u + 1 ∨ u = v + 1
  swap
  · have (x y : ℕ) : (u, v) ∉ natGeodesic x y := fun h => by
      have := geodesic_mem h
      omega
    simp [weightedCongestion, this]
  have hR : mm1Weight (u, v) * mm1Cond (u, v) = 2⁻¹ ^ min u v := by
    rw [← quarter_mul_two, mul_pow, mul_comm]
    congr 1
    unfold mm1Cond
    split_ifs <;> congr 1 <;> omega
  rw [mul_assoc, hR]
  unfold weightedCongestion
  rcases huv with rfl | rfl
  on_goal 2 => rw [ENNReal.tsum_comm]
  all_goals
    refine tail_le _ _ fun x y => ?_
    split_ifs with h hk hk <;> try exact bot_le
    all_goals have := geodesic_mem h
    on_goal 2 => exact absurd this (by omega)
    have hxy : x ≤ y := by omega
    rw [← mul_assoc]
    refine (mul_le_mul_right (geodesic_weight _ _) _).trans_eq ?_
    simp [max_eq_left hxy, max_eq_right hxy, mul_comm]

private theorem unweighted_unbounded (C : ENNReal) (hC : C ≠ ⊤) :
    ∃ k : ℕ, C * mm1Cond (k, k + 1) <
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1) := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt
    (show mm1Pi 0 * (3 / 4 * (1 / 4)) ≠ 0 by simp [mm1Pi]) hC
  have hmem : (k, k + 1) ∈ natGeodesic 0 (k + 1) := by simp [natGeodesic]
  refine ⟨k, ?_⟩
  calc
    C * mm1Cond (k, k + 1) = (1 / 4) ^ k * C := by simp [mm1Cond, mul_comm]
    _ < (1 / 4) ^ k * (k * (mm1Pi 0 * (3 / 4 * (1 / 4)))) :=
      ENNReal.mul_lt_mul_right (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top (by simp)) hk
    _ = mm1Pi 0 * mm1Pi (k + 1) * k := by simp only [mm1Pi]; ring
    _ ≤ _ := by
      refine le_trans ?_ (ENNReal.le_tsum 0)
      refine le_trans ?_ (ENNReal.le_tsum (k + 1))
      rw [if_pos hmem]
      gcongr
      simp [pathWeight, natGeodesic, Function.comp_def]

end OMA.Aux_mo_449694

theorem OMA.solution : type_of% @OMA.S_mo_449694.main := by
  open OMA.S_mo_449694 OMA.Aux_mo_449694 in
  have hc (e : ℕ × ℕ) := weighted_edge e.1 e.2
  exact ⟨canonical_bound, ⟨pi_total, fun u v => by
      unfold mm1Cond; split_ifs <;> first | rfl | omega⟩, unweighted_unbounded, hc,
    canonical_bound _ _ _ _ _ _ geodesic_path
      (fun _ => ⟨ENNReal.pow_pos (by simp) _, ENNReal.pow_ne_top (by simp)⟩) hc⟩
