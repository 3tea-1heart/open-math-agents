import OMAStatements.S_mo_373844

/-!
# Multipliers for Kyle Treleaven's Lipschitz-constrained optimization problem

For finitely many convex constraints we separate the point `(b, 0, v)`, where
`v` is the primal value, from the open convex set of strict perturbations in
`range A × (Fin m → ℝ) × ℝ`. Since this set is closed under increasing the
last two coordinates, the inequality weights are nonnegative; Slater's
condition makes the cost weight positive; and the equality multiplier is
extended from `range A` to `Y`. For actual Lipschitz functions the least
admissible slope is attained and convex, so the Lipschitz bound is a single
convex constraint. The integral assertion is the special case of signed
measure data, and the endpoint example is direct.
-/

section
open OMA.S_mo_373844 Set

theorem system_dual {E Y : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {m : ℕ} (A : E →ₗ[ℝ] Y) (F : E → ℝ)
    (G : Fin m → E → ℝ) (hF : ConvexOn ℝ univ F) (hG : ∀ i, ConvexOn ℝ univ (G i)) (b : Y)
    (hstrict : ∃ x, A x = b ∧ ∀ i, G i x < 0)
    (hb : BddBelow (F '' {x | A x = b ∧ ∀ i, G i x ≤ 0})) :
    ∃ (l : Y →ₗ[ℝ] ℝ) (weights : (Fin m → ℝ) →ₗ[ℝ] ℝ), (∀ t, 0 ≤ t → 0 ≤ weights t) ∧
      IsGLB (range (fun x => F x + weights (fun i => G i x) + l (A x - b)))
        (sInf (F '' {x | A x = b ∧ ∀ i, G i x ≤ 0})) := by
  obtain ⟨x₀, rfl, hg₀⟩ := hstrict
  have h₀ : F x₀ ∈ F '' {x | A x = A x₀ ∧ ∀ i, G i x ≤ 0} :=
    ⟨x₀, ⟨rfl, fun i => (hg₀ i).le⟩, rfl⟩
  have hv := isGLB_csInf ⟨_, h₀⟩ hb
  generalize sInf (F '' {x | A x = A x₀ ∧ ∀ i, G i x ≤ 0}) = v at hv ⊢
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hAR (y) : A.rangeRestrict (R y) = y := LinearMap.congr_fun hR y
  let S : Set (A.range × (Fin m → ℝ) × ℝ) :=
    {z | ∃ x, A.rangeRestrict x = z.1 ∧ (∀ i, G i x < z.2.1 i) ∧ F x < z.2.2}
  have hS : Convex ℝ S := by
    rintro p ⟨x, hx, hgx, hfx⟩ q ⟨y, hy, hgy, hfy⟩ a c ha hc hac
    have key {H : E → ℝ} (hH : ConvexOn ℝ univ H) {s t : ℝ} (h : H x < s) (h' : H y < t) :
        H (a • x + c • y) < a * s + c * t :=
      (hH.convex_strict_epigraph (x := (x, s)) ⟨trivial, h⟩ (y := (y, t)) ⟨trivial, h'⟩
        ha hc hac).2
    exact ⟨a • x + c • y, by simp [hx, hy], fun i => key (hG i) (hgx i) (hgy i), key hF hfx hfy⟩
  have hS' : IsOpen S := by
    have cont (x) {H : E → ℝ} (hH : ConvexOn ℝ univ H) : Continuous
        fun z : A.range × (Fin m → ℝ) × ℝ => H (x + R (z.1 - A.rangeRestrict x)) :=
      (continuousOn_univ.1 (((hH.translate_right x).comp_linearMap R).continuousOn
        isOpen_univ)).comp (by fun_prop)
    have e : S = ⋃ x, {z | (∀ i, G i (x + R (z.1 - A.rangeRestrict x)) < z.2.1 i) ∧
        F (x + R (z.1 - A.rangeRestrict x)) < z.2.2} := by
      ext z
      rw [mem_iUnion]
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x, by simpa [hx] using h⟩
      · rintro ⟨x, h⟩
        exact ⟨_, by simp [hAR], h⟩
    rw [e]
    refine isOpen_iUnion fun x => ?_
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (cont x (hG i)) (by fun_prop)).inter
      (isOpen_lt (cont x hF) (by fun_prop))
  obtain ⟨D, hD⟩ := geometric_hahn_banach_point_open hS hS' (x := (A.rangeRestrict x₀, 0, v)) (by
    rintro ⟨x, hx, hg, hf⟩
    exact not_lt_of_ge (hv.1 ⟨x, ⟨congrArg Subtype.val hx, fun i => (hg i).le⟩, rfl⟩) hf)
  let k := D (0, 0, 1)
  let l := D.toLinearMap ∘ₗ LinearMap.inl ℝ A.range ((Fin m → ℝ) × ℝ)
  let w := D.toLinearMap ∘ₗ LinearMap.inr ℝ A.range _ ∘ₗ LinearMap.inl ℝ (Fin m → ℝ) ℝ
  have split (y t s) : D (y, t, s) - D (A.rangeRestrict x₀, 0, v)
      = l (y - A.rangeRestrict x₀) + w t + (s - v) * k := by
    show _ = D (_, 0, 0) + D (0, t, 0) + (s - v) • D (0, 0, 1)
    rw [← map_smul, ← map_sub, ← map_add, ← map_add]
    simp
  have key (x t s) (ht : ∀ i, G i x ≤ t i) (hs : F x ≤ s) :
      0 ≤ l (A.rangeRestrict x - A.rangeRestrict x₀) + w t + (s - v) * k := by
    rw [← split, sub_nonneg]
    have := map_mem_closure (f := fun e : ℝ => D (A.rangeRestrict x, t + e • 1, s + e))
      (s := Ioi 0) (t := Ici (D (A.rangeRestrict x₀, 0, v))) (x := 0) (by fun_prop) (by simp)
      fun e (he : 0 < e) => (hD _ ⟨x, rfl, fun i => by simp; linarith [ht i], by linarith⟩).le
    simpa using this
  have hk : 0 < k := by
    have h := sub_pos.2 (hD (A.rangeRestrict x₀, 0, F x₀ + 1) ⟨x₀, rfl, hg₀, lt_add_one _⟩)
    rw [split, sub_self, map_zero, map_zero, zero_add, zero_add] at h
    exact pos_of_mul_pos_right h (by linarith [hv.1 h₀])
  have pos (t) (ht : 0 ≤ t) : 0 ≤ w t := by
    by_contra! hn
    have h₁ := key x₀ _ _ (fun _ => le_rfl) le_rfl
    rw [sub_self, map_zero] at h₁
    have h₂ := key x₀ ((fun i => G i x₀) + ((-w (fun i => G i x₀) - (F x₀ - v) * k - 1) / w t) • t)
      _ (fun i => le_add_of_nonneg_right
        (mul_nonneg (div_nonneg_of_nonpos (by linarith) hn.le) (ht i))) le_rfl
    rw [sub_self, map_zero, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at h₂
    linarith
  obtain ⟨L, hL⟩ := (k⁻¹ • l).exists_extend
  have rel (x) : L (A x - A x₀) = k⁻¹ * l (A.rangeRestrict x - A.rangeRestrict x₀) :=
    LinearMap.congr_fun hL (A.rangeRestrict x - A.rangeRestrict x₀)
  refine ⟨L, k⁻¹ • w, fun t ht => mul_nonneg (inv_nonneg.2 hk.le) (pos t ht), ?_,
    fun z hz => hv.2 ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h := key x _ _ (fun _ => le_rfl) le_rfl
    show v ≤ F x + k⁻¹ * w (fun i => G i x) + L (A x - A x₀)
    rw [rel]
    field_simp
    linarith
  · rintro _ ⟨x, ⟨hx, hg⟩, rfl⟩
    have h : z ≤ F x + k⁻¹ * w (fun i => G i x) + L (A x - A x₀) := hz (mem_range_self x)
    rw [hx, sub_self, map_zero, add_zero] at h
    have hp := pos (-fun i => G i x) (fun i => neg_nonneg.2 (hg i))
    rw [map_neg, neg_nonneg] at hp
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hk.le) hp]

variable {X : Type*} [MetricSpace X]

theorem bound_lip (f : lipSpace X) : slopeBound f.1 (lip f) := by
  have c : IsClosed {r | slopeBound f.1 r} := by
    simp only [slopeBound, ofPred_and, ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_mul_const _))
  exact c.csInf_mem f.2 ⟨0, fun _ h => h.1⟩

theorem lip_le_iff (f : lipSpace X) (r : ℝ) : lip f ≤ r ↔ slopeBound f.1 r :=
  ⟨fun h => ⟨(bound_lip f).1.trans h, fun x y => ((bound_lip f).2 x y).trans (by gcongr)⟩,
    fun h => csInf_le ⟨0, fun _ h => h.1⟩ h⟩

theorem lip_convex : ConvexOn ℝ univ (lip (X := X)) :=
  ⟨convex_univ, fun f _ g _ a b ha hb _ => (lip_le_iff _ _).2
    ⟨add_nonneg (mul_nonneg ha (bound_lip f).1) (mul_nonneg hb (bound_lip g).1), fun x y => by
      have h := abs_le.1 ((bound_lip f).2 x y)
      have k := abs_le.1 ((bound_lip g).2 x y)
      change |a * f.1 x + b * g.1 x - (a * f.1 y + b * g.1 y)| ≤ (a * lip f + b * lip g) * dist x y
      exact abs_le.2
        ⟨by nlinarith [mul_le_mul_of_nonneg_left h.1 ha, mul_le_mul_of_nonneg_left k.1 hb],
          by nlinarith [mul_le_mul_of_nonneg_left h.2 ha, mul_le_mul_of_nonneg_left k.2 hb]⟩⟩⟩

theorem lip_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : lipSpace X → ℝ) (hF : ConvexOn ℝ univ F) (A : lipSpace X →ₗ[ℝ] Y) (b : Y) (K : ℝ)
    (hstrict : ∃ f : lipSpace X, A f = b ∧ ∃ r < K, slopeBound f.1 r)
    (hb : BddBelow (F '' {f | A f = b ∧ slopeBound f.1 K})) :
    ∃ (η : ℝ) (l : Y →ₗ[ℝ] ℝ), 0 ≤ η ∧
      IsGLB (range (fun f => F f + η * (lip f - K) + l (A f - b)))
        (sInf (F '' {f | A f = b ∧ slopeBound f.1 K})) := by
  obtain ⟨f, hf, r, hr, hlr⟩ := hstrict
  obtain ⟨l, w, hw, h⟩ := system_dual A F (fun (_ : Fin 1) x => lip x - K) hF
    (fun _ => lip_convex.sub (concaveOn_const K convex_univ)) b
    ⟨f, hf, fun _ => sub_neg.2 (((lip_le_iff f r).2 hlr).trans_lt hr)⟩
    (by simpa [lip_le_iff] using hb)
  have s (g : lipSpace X) : w (fun _ => lip g - K) = w 1 * (lip g - K) := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1
    ext
    simp
  exact ⟨w 1, l, hw 1 zero_le_one, by simpa [s, lip_le_iff] using h⟩

theorem OMA.solution : type_of% @OMA.S_mo_373844.main := by
  exact ⟨fun _ _ _ _ _ _ _ _ => system_dual, fun _ _ _ _ _ _ => lip_dual,
    fun _ _ _ _ _ _ c d _ _ μ ν _ _ =>
      lip_dual _ ((integralForm c - integralForm d).convexOn convex_univ) (moments μ ν),
    ⟨⟨(↑), continuous_subtype_val⟩, rfl, rfl, zero_le_one,
      fun _ _ => by simp [Subtype.dist_eq, Real.dist_eq]⟩,
    fun f h₀ h₁ r h => by simpa [h₀, h₁, Subtype.dist_eq, Real.dist_eq] using h.2 1 0⟩

end
