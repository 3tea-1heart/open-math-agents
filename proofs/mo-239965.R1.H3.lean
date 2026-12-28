import OMAReductions.R_mo_239965_R1

/-! Agent: codex
Model: gpt-6
-/

open Finset OMA.S_mo_239965 OMA.R_mo_239965_R1 in
theorem OMA.solution : OMA.R_mo_239965_R1.H3 := by
  intro R _ r c B x y
  obtain ⟨f, hf⟩ : ∃ f : R →+* B.carrier, B.algebraMap = f :=
    ⟨⟨⟨⟨_, B.map_one⟩, B.map_mul⟩, B.map_zero, B.map_add⟩, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → B.carrier, ∀ k : Fin (r+1), f (c k) = a k :=
    ⟨fun k => f (c (Fin.ofNat _ k)), by simp⟩
  have sq : ∀ (z : B.carrier) m (hm : m < r+1), finSum (fun j : Fin (m+1) =>
      B.algebraMap (c ⟨m-j, by omega⟩) * z^j.val) = ∑ j ∈ range (m+1), a (m-j) * z^j := by
    intros
    simp only [sum_fin, hf, ha, sum_range]
  have key : ∀ x y : B.carrier, relDiagClass c B x y =
      ∑ i ∈ range r, ∑ j ∈ range (r-i), a (r-1-(i+j)) * x^i * y^j := by
    intro x y
    simp only [relDiagClass, relDiagCoeff, sum_fin, hf, apply_ite f, ha, map_zero,
      dite_eq_ite, ite_mul, zero_mul]
    rw [sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => if i.val+j ≤ r-1 then
      a (r-1-(i+j)) * x^i.val * y^j else 0), ← sum_filter]
    congr 1
    ext
    simp
    omega
  have anti : ∀ x y : B.carrier, relDiagClass c B x y =
      ∑ m ∈ range r, a (r-1-m) * ∑ i ∈ range (m+1), x^i * y^(m+1-1-i) := by
    intro x y
    simp only [key, ← sum_range_diag_flip, mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel' (mem_range_succ_iff.mp hi), mul_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [key, sum_fin, sum_range]
    refine sum_congr rfl fun i _ => ?_
    have := i.2
    rw [quotChernClass, sq _ (r-1-i) (by omega), mul_sum, show r-1-i.val+1 = r-i by omega]
    exact sum_congr rfl fun j _ => by rw [Nat.sub_sub (r-1)]; ring
  · simp (disch := omega) only [anti, evalChernPoly, sq]
    rw [sum_range_succ', sum_range_succ', mul_sum]
    simp only [pow_zero, add_sub_add_right_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sub, ← geom_sum₂_mul, show r-(m+1) = r-1-m by omega]
    ring
  · rw [anti, ← sum_range_reflect]
    simp only [chernPolyDeriv, sum_fin, hf, map_mul, map_natCast, ha]
    rw [sum_range]
    refine sum_congr rfl fun k _ => ?_
    have := k.2
    rw [geom_sum₂_self, Nat.add_sub_cancel, show r-1-(r-1-k.val) = k by omega,
      show r-1-k.val+1 = r-k by omega]
    ring
