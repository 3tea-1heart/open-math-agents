import OMAStatements.S_arxiv_1910_07390

open OMA.S_arxiv_1910_07390 ContinuousLinearMap
open scoped InnerProductSpace

/-- Lax-Milgram: the solution operator is the adjoint of the inverse of T. -/
lemma lm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] V) {α : ℝ} (hα : 0 < α)
    (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪T v, v⟫_ℂ‖) : ∃ U : V →L[ℂ] V, ∀ g u, (∀ v, ⟪T v, u⟫_ℂ = ⟪v, g⟫_ℂ) ↔ u = U g := by
  obtain ⟨⟨T, S, a, b⟩, rfl⟩ := isUnit_of_forall_le_norm_inner_map T (c := ⟨α, hα.le⟩) hα fun x => by
    rw [mul_comm]; exact h x
  refine ⟨adjoint S, fun g u => ⟨fun h => ext_inner_left ℂ fun v => ?_, ?_⟩⟩
  · rw [adjoint_inner_right, ← h]
    exact congr(⟪$a.symm v, u⟫_ℂ)
  · rintro rfl v
    rw [adjoint_inner_right]
    exact congr(⟪$b v, g⟫_ℂ)

/-- The Galerkin projection onto the kernel of A. -/
lemma gal {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] V) {α : ℝ} (hα : 0 < α)
    (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪T v, v⟫_ℂ‖) (A : V →L[ℂ] V) :
    ∃ R : V →L[ℂ] V, ∀ v x, (A x = 0 ∧ ∀ w, A w = 0 → ⟪T w, x⟫_ℂ = ⟪T w, v⟫_ℂ) ↔ x = R v := by
  let p := A.ker.orthogonalProjectionOnto
  have hp (x) (y : A.ker) : ⟪p x, y⟫_ℂ = ⟪x, y⟫_ℂ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y x
  have hq (x) (y : A.ker) : ⟪y, p x⟫_ℂ = ⟪(y : V), x⟫_ℂ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y x
  obtain ⟨U, hU⟩ := lm (p ∘L T ∘L A.ker.subtypeL) hα fun v => (h v).trans_eq congr(‖$((hp _ _).symm)‖)
  refine ⟨A.ker.subtypeL ∘L U ∘L p ∘L adjoint T, fun v x => ?_⟩
  have k (x : A.ker) := hU (p (adjoint T v)) x
  simp [hp, hq, adjoint_inner_right] at k
  exact ⟨fun h => congr(Subtype.val $((k x h.1).1 h.2)), by rintro rfl; exact ⟨(U _).2, (k _ (U _).2).2 rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07390.main := by
  refine ⟨fun V _ _ _ B α P hα hB hP => ?_, fun V L Q T _ _ _ _ _ _ _ _ P f ι F dF nF C H hC hH hf hW w hw => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : V →L[ℂ] V, ∀ v u, B v u = ⟪T v, u⟫_ℂ :=
      ⟨InnerProductSpace.continuousLinearMapOfBilin B, by simp⟩
    have bd v r (hr : 0 ≤ r) (h : ‖B v v‖ ≤ r * ‖v‖) : ‖v‖ ≤ r / α := by
      rw [le_div_iff₀ hα]
      by_contra!
      nlinarith [hB v, norm_nonneg v]
    simp only [hT] at hB
    refine ⟨fun f => ?_, ?_, ?_, fun f u G G' r hu hG hG' h0 hr => ?_⟩
    · obtain ⟨g, hg⟩ := (InnerProductSpace.toDual ℂ V).surjective ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp f)
      obtain ⟨U, hU⟩ := lm T hα hB
      have k v : f v = ⟪v, g⟫_ℂ := by
        rw [← inner_conj_symm, ← InnerProductSpace.toDual_apply_apply, hg]; simp
      simp only [IsSolution, hT, k, hU, existsUnique_eq]
    · obtain ⟨R, hR⟩ := gal T hα hB P
      simp only [IsCorrector, hT, hR, ← ContinuousLinearMap.ext_iff, existsUnique_eq]
    · obtain ⟨R, hR⟩ := gal (adjoint T) hα (fun v => by rw [adjoint_inner_left, norm_inner_symm]; exact hB v) P
      simp only [adjoint_inner_left, ← inner_conj_symm _ (T _), (starRingEnd ℂ).injective.eq_iff] at hR
      simp only [IsAdjointCorrector, hT, hR, ← ContinuousLinearMap.ext_iff, existsUnique_eq]
    have e (G : V →L[ℂ] V) (hG : ∀ v, P (G v) = 0) v : P (v - (P v - G (P v))) = 0 := by simp [hP, hG]
    have d := e G fun v => (hG v).1
    have hf := bd _ r h0 (by
      convert hr _ (d u) using 2
      rw [← hu, map_sub (B _) u, map_sub (B _), (hG _).2 _ (d u), sub_self, sub_zero])
    have hx x : IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x ↔ x = P u - G (P u) := by
      have k v : B (P v - G' (P v)) (P u - G (P u)) = f (P v - G' (P v)) := by
        have := (hG' (P v)).2 _ (d u)
        rw [← hu]
        simp only [map_sub, sub_apply] at *
        linear_combination this
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a, rfl⟩, h⟩
        have j v : B v (P a - G (P a) - (P u - G (P u))) = 0 := by
          have i := e G' (fun v => (hG' v).1) v
          have s := (hG (P a)).2 _ i
          have t := (hG (P u)).2 _ i
          have l := (h _ ⟨v, rfl⟩).trans (k v).symm
          simp only [map_sub, sub_apply] at *
          linear_combination l - s + t
        exact sub_eq_zero.1 (norm_le_zero_iff.1 ((bd _ 0 le_rfl (by simp [j _])).trans_eq (zero_div _)))
      · rintro rfl
        exact ⟨⟨u, rfl⟩, by rintro _ ⟨v, rfl⟩; exact k v⟩
    refine ⟨by simp only [hx, existsUnique_eq], fun x h => (hx x).1 h ▸ ⟨by simp [hP, (hG _).1], hf⟩, fun M ε hM hε => ?_⟩
    obtain ⟨R, hR⟩ := gal T hα hB (1 - P + M ∘L P)
    have m x : x ∈ MultiscaleSpace P M ↔ (1 - P + M ∘L P) x = 0 :=
      ⟨by rintro ⟨v, rfl⟩; simp [hP, hM], fun h => ⟨x, by rw [← sub_eq_zero, ← h]; simp; abel⟩⟩
    refine ⟨by simp only [IsDiscreteSolution, m, ← hu _, hT, hR, existsUnique_eq], ?_⟩
    rintro _ ⟨⟨a, rfl⟩, h⟩
    have q : ‖u - (P u - M (P u))‖ ≤ r / α + ε * ‖P u‖ := by
      grw [← hf, ← hε, ← norm_add_le]
      apply le_of_eq
      congr 1
      abel
    have o := h _ ⟨u - a, rfl⟩
    rw [← hu] at o
    refine (bd _ (‖B‖ * (r / α + ε * ‖P u‖)) (mul_nonneg B.opNorm_nonneg ((norm_nonneg _).trans q)) ?_).trans_eq (by ring)
    grw [← q, ← B.le_opNorm₂]
    apply le_of_eq
    congr 1
    simp only [map_sub, sub_apply] at *
    linear_combination -o
  · obtain ⟨z, g, θ, t, h1, h2, h3, h4, h5⟩ := hW w hw
    rw [hf, h1, inner_add_left, h2]
    grw [norm_add_le, norm_add_le, norm_neg, norm_inner_le_norm, norm_inner_le_norm, norm_inner_le_norm, h3, h4, h5]
    apply le_of_eq
    ring
