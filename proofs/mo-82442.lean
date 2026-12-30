import OMAStatements.S_mo_82442

/-!
A continuous metric-valued function on a long ray is eventually constant, by
continuity at suprema of increasing sequences. Sampling a countable dense set
of parameters gives one cutoff `a` for the whole cylinder. Smoothly approximate
the slice at `a` by `h`; shrink the residual `f - h` radially by half the
tolerance, so that it vanishes beyond `a`. Approximate the result on a σ-compact
open submanifold and extend by zero. The initial rays defeat paracompactness.
-/

section

open Set Filter Function TopologicalSpace

/-- Each oscillation bound holds on a tail, or else a monotone sequence of
witnesses violates continuity at its supremum. -/
theorem constant_tail {L Y : Type*} [ConditionallyCompleteLinearOrder L] [TopologicalSpace L]
    [OrderTopology L] [Nonempty L] [MetricSpace Y] (bounded : ∀ s : ℕ → L, BddAbove (range s))
    {f : L → Y} (hf : Continuous f) : ∃ a, ∀ b, a ≤ b → f b = f a := by
  have tails (n : ℕ) : ∃ a, ∀ b, a ≤ b → dist (f a) (f b) < 1 / (n + 1) := by
    by_contra! bad
    choose step hstep hdist using bad
    let s : ℕ → L := Nat.rec (Classical.arbitrary L) fun _ => step
    have h := hf.continuousAt.tendsto.comp
      (tendsto_atTop_ciSup (f := s) (monotone_nat_of_le_succ fun _ => hstep _) (bounded s))
    have := ge_of_tendsto' (h.dist (h.comp (tendsto_add_atTop_nat 1))) fun _ => hdist _
    rw [dist_self] at this
    exact this.not_gt (by positivity)
  choose a ha using tails
  obtain ⟨t, ht⟩ := bounded a
  refine ⟨t, fun b hb => eq_of_forall_dist_le fun e he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos he)
  linarith [ha n b ((ht ⟨n, rfl⟩).trans hb), ha n t (ht ⟨n, rfl⟩),
    dist_triangle_left (f b) (f t) (f (a n))]

theorem OMA.solution : type_of% @OMA.S_mo_82442.main := by
  intro L P F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ J _ _ _ _ _ _ _ _ _ bounded initial f ε hf hε he
  let y := Classical.arbitrary P
  refine ⟨fun _ => ?_, fun _ => ?_, ?_⟩
  · obtain ⟨v, -, hv, hloc, hsub⟩ := precise_refinement (X := L × P) (fun a => Prod.fst ⁻¹' Iio a)
      (fun _ => isOpen_Iio.preimage continuous_fst) (iUnion_eq_univ_iff.2 fun z => exists_gt z.1)
    choose step hs using fun x => iUnion_eq_univ_iff.1 hv (x, y)
    let s : ℕ → L := Nat.rec (Classical.arbitrary L) fun _ => step
    have hm : StrictMono s := strictMono_nat_of_lt_succ fun _ => hsub _ (hs _)
    exact infinite_range_of_injective (hm.injective.comp (add_left_injective 1))
      ((hloc.finite_nonempty_inter_compact ((tendsto_atTop_ciSup hm.monotone (bounded s)).prodMk_nhds
        (tendsto_const_nhds (x := y))).isCompact_insert_range).subset
        (range_subset_iff.2 fun n => ⟨_, hs _, Or.inr ⟨n, rfl⟩⟩))
  · obtain ⟨t, ht⟩ := bounded (Prod.fst ∘ denseSeq (L × P))
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ((Prod.fst_surjective (α := L) (β := P)).denseRange.comp
      (denseRange_denseSeq _) continuous_fst).exists_gt t
    exact hn.not_ge (ht ⟨n, rfl⟩)
  let := metrizableSpaceMetric (ℕ → F × ℝ)
  obtain ⟨a, ha⟩ := constant_tail bounded
    (f := fun x n => (f (x, denseSeq P n), ε (x, denseSeq P n))) (by fun_prop)
  have tail x (hx : a ≤ x) : (fun y => (f (x, y), ε (x, y))) = fun y => (f (a, y), ε (a, y)) :=
    (denseRange_denseSeq P).equalizer (by fun_prop) (by fun_prop) (ha x hx)
  obtain ⟨h, hh, -⟩ := (show Continuous fun y => f (a, y) by fun_prop).exists_contMDiff_approx J ⊤
    (show Continuous fun y => ε (a, y) / 2 by fun_prop) fun _ => half_pos (he _)
  let w (z : L × P) := f z - h z.2
  let r (z : L × P) := (ε z / 2 / max ‖w z‖ (ε z / 2)) • w z
  let v (z : L × P) := w z - r z
  have hv : Continuous v := by
    have := h.contMDiff.continuous
    have (z : L × P) : max ‖f z - h z.2‖ (ε z / 2) ≠ 0 := (lt_max_of_lt_right (half_pos (he z))).ne'
    unfold v r w
    fun_prop (disch := assumption)
  have vz x (hx : a ≤ x) y : v (x, y) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 (congrFun (tail x hx) y)
    have : ‖w (x, y)‖ ≤ ε (x, y) / 2 := by
      simp only [w, h₁, h₂, ← dist_eq_norm']
      exact (hh y).le
    simp [v, r, max_eq_right this, (he _).ne']
  obtain ⟨t, hat⟩ := exists_gt a
  have : SigmaCompactSpace (Iio t) := isSigmaCompact_iff_sigmaCompactSpace.1 (initial t)
  let j : Iio t × P → L × P := Prod.map Subtype.val id
  let U : Opens (L × P) :=
    ⟨range j, (isOpen_Iio.isOpenMap_subtype_val.prodMap IsOpenMap.id).isOpen_range⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1
    (isSigmaCompact_range (show Continuous j from continuous_subtype_val.prodMap continuous_id))
  have hU (z : L × P) (hz : z.1 ≤ a) : z ∈ U := ⟨(⟨z.1, hz.trans_lt hat⟩, z.2), rfl⟩
  obtain ⟨u, hu, hus⟩ := (hv.comp continuous_subtype_val).exists_contMDiff_approx (I.prod J) ⊤
    (show Continuous fun z : U => ε z / 2 by fun_prop) fun _ => half_pos (he _)
  let g := Function.extend Subtype.val u (0 : L × P → F)
  have hgu (z : U) : g z = u z := Subtype.val_injective.extend_apply _ _ _
  have supp : support v ⊆ {z | z.1 < a} := fun z hz => not_le.1 fun h' => hz (vz _ h' _)
  have hg : support g ⊆ support v := support_extend_zero_subset.trans (image_subset_iff.2 hus)
  refine ⟨fun z => g z + h z.2, h, a, ?_, h.contMDiff, fun z => ?_, fun x hx y => ?_⟩
  · refine (contMDiff_of_tsupport fun z hz => ?_).add (h.contMDiff.comp contMDiff_snd)
    have hzU := hU z (closure_lt_subset_le continuous_fst continuous_const
      (closure_mono (hg.trans supp) hz))
    exact (contMDiffAt_subtype_iff (x := ⟨z, hzU⟩)).1 ((funext hgu).symm ▸ u.contMDiff.contMDiffAt)
  · have : ‖r z‖ ≤ ε z / 2 := by
      have := half_pos (he z)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (lt_max_of_lt_right this)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) this.le
    have hgv : dist (g z) (v z) < ε z / 2 := by
      by_cases hz : z ∈ U
      · exact hgu ⟨z, hz⟩ ▸ hu ⟨z, hz⟩
      · have h0 : z ∉ support v := fun h' => hz (hU z (supp h').le)
        rw [notMem_support.1 h0, notMem_support.1 (mt (@hg z) h0), dist_self]
        exact half_pos (he z)
    have := dist_triangle (g z) (v z) (w z)
    rw [dist_self_sub_left] at this
    rw [dist_eq_norm, ← sub_sub_eq_add_sub, ← dist_eq_norm]
    linarith
  · exact add_eq_right.2 (notMem_support.1 fun h' => not_le.2 (supp (hg h')) hx)

end
