import OMAStatements.S_mo_71234_c2

namespace OMA.P_mo_71234_c2

open scoped BigOperators Topology
open Filter

private lemma fallingFact_succ (r : ℝ) (m : ℕ) :
    OMA.S_mo_71234_c2.fallingFact r (m + 1) =
      OMA.S_mo_71234_c2.fallingFact r m * (r - (m : ℝ)) := by
  simp [OMA.S_mo_71234_c2.fallingFact, Finset.prod_range_succ]

private lemma fallingFact_succ' (r : ℝ) (m : ℕ) :
    OMA.S_mo_71234_c2.fallingFact r (m + 1) =
      r * OMA.S_mo_71234_c2.fallingFact (r - 1) m := by
  induction m with
  | zero => simp [OMA.S_mo_71234_c2.fallingFact]
  | succ m ih =>
    rw [fallingFact_succ, ih, fallingFact_succ, mul_assoc]
    congr 2
    push_cast
    ring

private lemma hasDerivAt_one_add_rpow (r x : ℝ) (hx : 0 < 1 + x) :
    HasDerivAt (fun z : ℝ => (1 + z) ^ r) (r * (1 + x) ^ (r - 1)) x := by
  have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
  have h2 := h1.rpow_const (p := r) (Or.inl hx.ne')
  simpa using h2

private lemma iteratedDeriv_one_add_rpow (m : ℕ) :
    ∀ (r x : ℝ), 0 < 1 + x →
      iteratedDeriv m (fun z : ℝ => (1 + z) ^ r) x =
        OMA.S_mo_71234_c2.fallingFact r m * (1 + x) ^ (r - (m : ℝ)) := by
  induction m with
  | zero =>
    intro r x _
    simp [OMA.S_mo_71234_c2.fallingFact]
  | succ m ih =>
    intro r x hx
    rw [iteratedDeriv_succ']
    have hev : (deriv (fun z : ℝ => (1 + z) ^ r)) =ᶠ[𝓝 x]
        (fun z : ℝ => r * (1 + z) ^ (r - 1)) := by
      have hopen : IsOpen {z : ℝ | 0 < 1 + z} := isOpen_lt continuous_const (continuous_const.add continuous_id)
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact (hasDerivAt_one_add_rpow r z hz).deriv
    rw [hev.iteratedDeriv_eq m]
    rw [iteratedDeriv_const_mul_field]
    rw [ih (r - 1) x hx, ← mul_assoc, ← fallingFact_succ']
    congr 2
    push_cast
    ring

private lemma part1 (n m : ℕ) (α x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * OMA.S_mo_71234_c2.fallingFact (α * (k : ℝ)) m * x ^ k =
      iteratedDeriv m (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) 0 := by
  have heq : (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) =ᶠ[𝓝 (0 : ℝ)]
      (fun z : ℝ => ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : ℝ) * x ^ k) * (1 + z) ^ (α * (k : ℝ))) := by
    have hopen : IsOpen {z : ℝ | 0 < 1 + z} := isOpen_lt continuous_const (continuous_const.add continuous_id)
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 + 0)] with z hz
    rw [add_comm 1 (x * (1 + z) ^ α), add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_pow, ← Real.rpow_natCast ((1 + z) ^ α) k,
        ← Real.rpow_mul hz.le]
    ring
  rw [heq.iteratedDeriv_eq m]
  have hsmooth : ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℝ m (fun z : ℝ => ((Nat.choose n k : ℝ) * x ^ k) * (1 + z) ^ (α * (k : ℝ))) 0 := by
    intro k _
    refine contDiffAt_const.mul ?_
    exact ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by norm_num : (1 : ℝ) + 0 ≠ 0))
  rw [iteratedDeriv_fun_sum hsmooth]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_one_add_rpow m (α * (k : ℝ)) 0 (by norm_num)]
  simp only [add_zero, Real.one_rpow, mul_one]
  ring

private lemma hasDerivAt_exp_term (r x : ℝ) (k : ℕ) (t : ℝ) (ht : 0 < 1 + x * (Real.exp t - 1)) :
    HasDerivAt
      (fun s : ℝ => (x * Real.exp s) ^ k * (1 + x * (Real.exp s - 1)) ^ (r - (k : ℝ)))
      ((k : ℝ) * (x * Real.exp t) ^ k * (1 + x * (Real.exp t - 1)) ^ (r - (k : ℝ)) +
        (r - (k : ℝ)) * (x * Real.exp t) ^ (k + 1) * (1 + x * (Real.exp t - 1)) ^ (r - ((k + 1 : ℕ) : ℝ)))
      t := by
  have h1 : HasDerivAt (fun s : ℝ => x * Real.exp s) (x * Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_mul x
  have h1p : HasDerivAt (fun s : ℝ => (x * Real.exp s) ^ k)
      ((k : ℝ) * (x * Real.exp t) ^ k) t := by
    cases k with
    | zero => simp [hasDerivAt_const]
    | succ j =>
      have hp : HasDerivAt (fun s : ℝ => (x * Real.exp s) ^ (j + 1)) _ t := h1.pow (j + 1)
      refine hp.congr_deriv ?_
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + x * (Real.exp s - 1)) (x * Real.exp t) t := by
    exact (((Real.hasDerivAt_exp t).sub_const 1).const_mul x).const_add (1 : ℝ)
  have h2p : HasDerivAt (fun s : ℝ => (1 + x * (Real.exp s - 1)) ^ (r - (k : ℝ)))
      ((r - (k : ℝ)) * (1 + x * (Real.exp t - 1)) ^ (r - ((k + 1 : ℕ) : ℝ)) * (x * Real.exp t)) t := by
    have hr := h2.rpow_const (p := r - (k : ℝ)) (Or.inl ht.ne')
    refine hr.congr_deriv ?_
    have hsub : r - (k : ℝ) - 1 = r - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub]
    ring
  have hprod : HasDerivAt
      (fun s : ℝ => (x * Real.exp s) ^ k * (1 + x * (Real.exp s - 1)) ^ (r - (k : ℝ)))
      ((k : ℝ) * (x * Real.exp t) ^ k * (1 + x * (Real.exp t - 1)) ^ (r - (k : ℝ)) +
        (x * Real.exp t) ^ k * ((r - (k : ℝ)) * (1 + x * (Real.exp t - 1)) ^ (r - ((k + 1 : ℕ) : ℝ)) * (x * Real.exp t)))
      t := h1p.mul h2p
  refine hprod.congr_deriv ?_
  rw [pow_succ]
  ring

private lemma iteratedDeriv_exp_rpow (n : ℕ) (r x : ℝ) :
    ∀ t : ℝ, 0 < 1 + x * (Real.exp t - 1) →
      iteratedDeriv n (fun s : ℝ => (1 + x * (Real.exp s - 1)) ^ r) t =
        ∑ k ∈ Finset.range (n + 1),
          OMA.S_mo_71234_c2.fallingFact r k * (Nat.stirlingSecond n k : ℝ) *
            (x * Real.exp t) ^ k * (1 + x * (Real.exp t - 1)) ^ (r - (k : ℝ)) := by
  induction n with
  | zero =>
    intro t _
    simp [OMA.S_mo_71234_c2.fallingFact]
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {s : ℝ | 0 < 1 + x * (Real.exp s - 1)} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (Real.continuous_exp.sub continuous_const)))
    have hev : iteratedDeriv n (fun s : ℝ => (1 + x * (Real.exp s - 1)) ^ r) =ᶠ[𝓝 t]
        (fun s : ℝ => ∑ k ∈ Finset.range (n + 1),
          OMA.S_mo_71234_c2.fallingFact r k * (Nat.stirlingSecond n k : ℝ) *
            ((x * Real.exp s) ^ k * (1 + x * (Real.exp s - 1)) ^ (r - (k : ℝ)))) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      rw [ih s hs]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hev.deriv_eq]
    have hsum_deriv : HasDerivAt
        (fun s : ℝ => ∑ k ∈ Finset.range (n + 1),
          OMA.S_mo_71234_c2.fallingFact r k * (Nat.stirlingSecond n k : ℝ) *
            ((x * Real.exp s) ^ k * (1 + x * (Real.exp s - 1)) ^ (r - (k : ℝ))))
        (∑ k ∈ Finset.range (n + 1),
          OMA.S_mo_71234_c2.fallingFact r k * (Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * (x * Real.exp t) ^ k * (1 + x * (Real.exp t - 1)) ^ (r - (k : ℝ)) +
             (r - (k : ℝ)) * (x * Real.exp t) ^ (k + 1) * (1 + x * (Real.exp t - 1)) ^ (r - ((k + 1 : ℕ) : ℝ))))
        t := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hasDerivAt_exp_term r x k t ht).const_mul _
    rw [hsum_deriv.deriv]
    -- Split the sum into diagonal part + shifted part and combine using Nat.stirlingSecond_succ_succ
    set A : ℕ → ℝ := fun k =>
      OMA.S_mo_71234_c2.fallingFact r k * (x * Real.exp t) ^ k * (1 + x * (Real.exp t - 1)) ^ (r - (k : ℝ))
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          OMA.S_mo_71234_c2.fallingFact r k * (Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * (x * Real.exp t) ^ k * (1 + x * (Real.exp t - 1)) ^ (r - (k : ℝ)) +
             (r - (k : ℝ)) * (x * Real.exp t) ^ (k + 1) * (1 + x * (Real.exp t - 1)) ^ (r - ((k + 1 : ℕ) : ℝ)))) =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) * (Nat.stirlingSecond n k : ℝ)) * A k) +
        (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * A (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A, fallingFact_succ]
      ring
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range (n + 1), ((k : ℝ) * (Nat.stirlingSecond n k : ℝ)) * A k =
        ∑ k ∈ Finset.range (n + 2), ((k : ℝ) * (Nat.stirlingSecond n k : ℝ)) * A k := by
      symm
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (by omega : n < n + 1)]
      simp
    have h2 : ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * A (k + 1) =
        ∑ k ∈ Finset.range (n + 2), (if k = 0 then (0 : ℝ) else (Nat.stirlingSecond n (k - 1) : ℝ)) * A k := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero =>
      simp [Nat.stirlingSecond_succ_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, A]
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      ring

private lemma part2 (n : ℕ) (l : ℤ) (α x : ℝ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        OMA.S_mo_71234_c2.fallingFact (α * (l : ℝ)) k * (Nat.stirlingSecond n k : ℝ) * x ^ k =
      iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ (α * (l : ℝ))) 0 := by
  rw [iteratedDeriv_exp_rpow n (α * (l : ℝ)) x 0 (by simp)]
  simp only [Real.exp_zero, mul_one, sub_self, mul_zero, add_zero, Real.one_rpow]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : Nat.stirlingSecond n 0 = 0 := by
    cases n with
    | zero => omega
    | succ m => exact Nat.stirlingSecond_succ_zero m
  rw [h0]
  simp

theorem main : type_of% @OMA.S_mo_71234_c2.main := by
  refine ⟨fun n m α x _ _ => part1 n m α x, fun n l α x hn _ _ => part2 n l α x hn⟩

end OMA.P_mo_71234_c2

theorem OMA.solution : type_of% @OMA.S_mo_71234_c2.main :=
  OMA.P_mo_71234_c2.main
