import OMAStatements.S_mo_180305

section

open OMA.S_mo_180305 CliffordAlgebra Module

namespace OMA.S_mo_180305.H

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ι_sq (v : V) (hv : ‖v‖ = 1) : ι (qf V) v * ι (qf V) v = 1 := by
  rw [ι_sq_scalar, show qf V v = 1 by simp [qf, hv], map_one]

variable [FiniteDimensional ℝ V]

-- An even element commuting with all vectors is a scalar: remove the basis vectors one at a time.
theorem scalar (y : CliffordAlgebra (qf V)) (hy : involute y = y)
    (hc : ∀ x, y * ι (qf V) x = ι (qf V) x * y) : y ∈ (⊥ : Subalgebra ℝ _) := by
  let e := stdOrthonormalBasis ℝ V
  let B (t : Finset (Fin (finrank ℝ V))) := Algebra.adjoin ℝ ((fun i => ι (qf V) (e i)) '' t)
  have hg : ∀ t : Finset _, ∀ j ∈ t, ι (qf V) (e j) ∈ B t := fun t j hj =>
    Algebra.subset_adjoin ⟨j, hj, rfl⟩
  have key : ∀ t, y ∈ B t → y ∈ (⊥ : Subalgebra ℝ _) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [B]
    | insert i t hi ih =>
      intro h
      have ha := ι_sq _ (e.orthonormal.1 i)
      have anti : ∀ b ∈ B t, involute b ∈ B t ∧
          ι (qf V) (e i) * b = involute b * ι (qf V) (e i) := by
        intro b hb
        induction hb using Algebra.adjoin_induction with
        | mem b hb =>
          obtain ⟨j, hj, rfl⟩ := hb
          refine ⟨by simpa using neg_mem (hg t j hj), ?_⟩
          rw [involute_ι, neg_mul, ι_mul_ι_comm, show QuadraticMap.polar (qf V) (e i) (e j) = 0 by
            simp [qf, LinearMap.BilinMap.polar_toQuadraticMap, real_inner_comm (e i),
              e.inner_eq_zero (ne_of_mem_of_not_mem hj hi).symm], map_zero, zero_sub]
        | algebraMap r => simp [Algebra.commutes]
        | add _ _ _ _ h1 h2 => simp [add_mem h1.1 h2.1, mul_add, add_mul, h1.2, h2.2]
        | mul _ _ _ _ h1 h2 =>
          refine ⟨by simpa using mul_mem h1.1 h2.1, ?_⟩
          rw [map_mul, ← mul_assoc, h1.2, mul_assoc, h2.2, mul_assoc]
      let S := (B t).toSubmodule
      let M := S ⊔ S.map (LinearMap.mulRight ℝ (ι (qf V) (e i)))
      have dec : ∀ z ∈ B (insert i t), ∀ m ∈ M, z * m ∈ M := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem z hz =>
          intro m hm
          obtain ⟨b, hb, _, ⟨c, hc', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hm
          obtain ⟨j, hj, rfl⟩ := hz
          rw [mul_add, LinearMap.mulRight_apply, ← mul_assoc _ c]
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [(anti b hb).2, (anti c hc').2, mul_assoc (involute c), ha, mul_one, add_comm]
            exact add_mem (Submodule.mem_sup_left (anti c hc').1)
              (Submodule.mem_sup_right ⟨_, (anti b hb).1, rfl⟩)
          · exact add_mem (Submodule.mem_sup_left ((B t).mul_mem (hg t j hj) hb))
              (Submodule.mem_sup_right ⟨_, (B t).mul_mem (hg t j hj) hc', rfl⟩)
        | algebraMap r => intro m hm; rw [← Algebra.smul_def]; exact M.smul_mem r hm
        | add _ _ _ _ h1 h2 => intro m hm; rw [add_mul]; exact add_mem (h1 m hm) (h2 m hm)
        | mul _ _ _ _ h1 h2 => intro m hm; rw [mul_assoc]; exact h1 _ (h2 m hm)
      have := dec y h 1 (Submodule.mem_sup_left (one_mem (B t)))
      rw [mul_one] at this
      obtain ⟨b, hb, _, ⟨c, hc', rfl⟩, hyd⟩ := Submodule.mem_sup.mp this
      have h1 : ι (qf V) (e i) * y = involute b * ι (qf V) (e i) + involute c := by
        rw [← hyd, LinearMap.mulRight_apply, mul_add, ← mul_assoc, (anti b hb).2, (anti c hc').2,
          mul_assoc, ha, mul_one]
      have h2 : y * ι (qf V) (e i) = involute b * ι (qf V) (e i) + -involute c := by
        rw [← hy, ← hyd]; simp [mul_assoc, ha, add_mul]
      rw [hc, h1] at h2
      have h0 := (smul_eq_zero.mp ((two_smul ℝ _).trans
        (add_eq_zero_iff_eq_neg.mpr (add_left_cancel h2)))).resolve_left two_ne_zero
      rw [(map_eq_zero_iff _ involute_involutive.injective).mp h0, map_zero, add_zero] at hyd
      exact ih (hyd ▸ hb)
  have : Set.range (ι (qf V)) ⊆ B Finset.univ := by
    rintro _ ⟨x, rfl⟩
    rw [← e.sum_repr' x, map_sum]
    exact sum_mem fun i _ => by
      rw [map_smul]; exact Subalgebra.smul_mem _ (hg _ i (Finset.mem_univ i)) _
  exact key _ (Algebra.adjoin_le this (by simp))

-- A product of reflections is realized, up to sign, by conjugation with a product of unit vectors.
theorem build (l0 : List V) : ∃ l : List V, (∀ v ∈ l, ‖v‖ = 1) ∧
    ∃ s, (l.map (ι (qf V))).prod = s ∧
    LinearMap.det (l0.map fun v => (ℝ ∙ v)ᗮ.reflection).prod.toLinearEquiv.toLinearMap
      = (-1) ^ l.length ∧ s * reverse s = 1 ∧ reverse s * s = 1 ∧
    ∀ x, s * ι (qf V) x * reverse s =
      (-1 : ℝ) ^ l.length • ι (qf V) ((l0.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x) := by
  induction l0 with
  | nil => exact ⟨[], by simp, 1, by simp, LinearMap.det_id, by simp, by simp, by simp⟩
  | cons v l0 ih =>
    obtain ⟨l, hl, s, hs, hd, h1, h2, hx⟩ := ih
    by_cases hv : v = 0
    · have : (ℝ ∙ v)ᗮ.reflection = 1 := by
        ext x; exact (Submodule.reflection_eq_self_iff x).mpr (by simp [hv])
      exact ⟨l, hl, s, hs, by simpa [this] using ⟨hd, h1, h2, hx⟩⟩
    · have hw : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
      refine ⟨(‖v‖⁻¹ • v : V) :: l, by simpa [hw] using hl, ι (qf V) (‖v‖⁻¹ • v) * s, by simp [hs], ?_⟩
      have hr : LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap = -1 := by
        refine (Submodule.det_reflection _).trans ?_
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', reverse.map_mul,
        reverse_ι]
      refine ⟨(LinearMap.det_comp _ _).trans (by rw [hr, hd]), ?_, ?_, fun x => ?_⟩
      · rw [mul_assoc, ← mul_assoc s, h1, one_mul, ι_sq _ hw]
      · rw [mul_assoc, ← mul_assoc (ι _ _), ι_sq _ hw, one_mul, h2]
      · have : ∀ a b : CliffordAlgebra (qf V), a * s * b * (reverse s * a) =
            a * (s * b * reverse s) * a := by simp [mul_assoc]
        rw [this, hx, mul_smul_comm, smul_mul_assoc, ι_mul_ι_mul_ι, neg_one_mul, neg_smul,
          ← smul_neg, ← map_neg]
        congr 3
        change _ = -(ℝ ∙ v)ᗮ.reflection _
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        simp [qf, LinearMap.BilinMap.polar_toQuadraticMap, real_inner_comm v]
        have := norm_ne_zero_iff.mpr hv
        match_scalars <;> field_simp <;> ring

end OMA.S_mo_180305.H

open OMA.S_mo_180305.H

theorem OMA.solution : type_of% @OMA.S_mo_180305.main := by
  intro V _ _ _ hV u hev hu1 _ ⟨φ, hdet, hφ⟩
  obtain ⟨l0, -, rfl⟩ := φ.reflections_generate_dim
  obtain ⟨l, hl, s, hs, hd, h1, h2, hx⟩ := build l0
  have hlen : Even l.length :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp (hd.symm.trans hdet)
  simp only [hlen.neg_one_pow, one_smul] at hx
  have hz : involute (reverse s) = reverse s := by
    rw [← hs, reverse_prod_map_ι, ← List.map_reverse, involute_prod_map_ι]
    simp [hlen.neg_one_pow]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp <| scalar (reverse s * u)
    (by rw [map_mul, hz, involute_eq_of_mem_even hev]) fun x => by
    have : reverse s * u * ι (qf V) x = reverse s * (u * ι (qf V) x * reverse u) * u := by
      simp only [mul_assoc, hu1, mul_one]
    rw [this, hφ, ← hx]
    simp only [← mul_assoc, h2, one_mul]
  have hu : u = s * algebraMap ℝ _ c := by rw [hc, ← mul_assoc, h1, one_mul]
  have hcc : c * c = 1 := by
    apply (algebraMap ℝ (CliffordAlgebra (qf V))).injective
    rw [map_mul, map_one, ← hu1]
    conv_rhs => rw [hu, reverse.map_mul, reverse.commutes]
    simp only [mul_assoc, ← mul_assoc (reverse s), h2, one_mul]
  have he := (stdOrthonormalBasis ℝ V).orthonormal.1 ⟨0, hV⟩
  set e := stdOrthonormalBasis ℝ V ⟨0, hV⟩
  have hc1 : ‖c‖ = 1 := by rcases mul_self_eq_one_iff.mp hcc with h | h <;> simp [h]
  refine ⟨l ++ [e, c • e], by simpa [Nat.even_add] using hlen, ?_, ?_⟩
  · simpa [or_imp, forall_and, norm_smul, hc1, he] using hl
  · simp [hs, ι_sq e he, ← Algebra.algebraMap_eq_smul_one, ← hu]

end
