import OMAStatements.S_mo_327090
section
open OMA.S_mo_327090 Set Filter Metric Real Topology

theorem ro_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hz : 0 ∉ U) (x : E) :
    x ∈ approaching U ↔ ∀ r ∈ Ioc (0:ℝ) 1, r • x ∈ U := by
  refine ⟨fun h r hr => ?_, fun h => ⟨by simpa using h 1, ?_⟩⟩
  · have p : 0 < ‖x‖ := norm_pos_iff.2 fun e => hz (e ▸ h.1)
    obtain ⟨_,⟨t,rfl,g⟩,hd⟩ := Metric.mem_closure_iff.1 h.2 _ (mul_pos hr.1 p)
    simp [radial,norm_smul,p,← lt_log_iff_exp_lt hr.1] at hd
    simpa [radial,exp_log hr.1] using g (-log r) (mem_uIcc_of_le (by linarith [log_nonpos hr.1.le hr.2]) (by linarith))
  · apply mem_closure_of_tendsto (f := (radial · x)) (by simpa [radial] using tendsto_exp_neg_atTop_nhds_zero.smul_const x)
    filter_upwards [eventually_ge_atTop 0] with t ht using ⟨t,rfl,fun s hs => h _ ⟨exp_pos _,by simpa using (uIcc_of_le ht ▸ hs).1⟩⟩

theorem ro_small (q : ℕ → ℝ) (n : ℕ) : 0 < factor q n ∧ factor q n < 1 :=
  ⟨by unfold factor; positivity, (div_lt_one (by positivity)).2 ((pow_lt_one₀ (by norm_num) (by norm_num) n.succ_ne_zero).trans_le (by simp))⟩

theorem ro_shrink (q : ℕ → ℝ) : Tendsto (obstacle q) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)))
  rw [obstacle,norm_smul,norm_of_nonneg (ro_small q n).1.le,factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  gcongr
  simp [line,Prod.norm_def]

theorem OMA.solution : type_of% @OMA.S_mo_327090.main :=
  by
  have R : realization := fun q => by
    have C := (countable_range (obstacle q)).insert 0
    have s := ro_small q
    have k (a r : ℝ) (hr : r ≠ 0) : r • line a ∈ domain q ↔ ∀ n, factor q n = r → q n ≠ a := by
      simp +contextual [domain,obstacle,line,Prod.ext_iff,hr]
    refine ⟨(ro_shrink q).isCompact_insert_range.isClosed.isOpen_compl,C.isPathConnected_compl_of_one_lt_rank (by simp; exact_mod_cast one_lt_two),⟨C.dense_compl ℝ 0,fun h => interior_subset h (mem_insert _ _)⟩,ro_shrink q,fun a => ?_,?_⟩
    · simpa using (k a 1 one_ne_zero).2 fun n e => absurd e (s n).2.ne
    · ext a
      rw [mem_preimage,ro_scale (U := domain q) fun h => h (mem_insert _ _)]
      exact ⟨fun H ⟨n,e⟩ => (k a _ (s n).1.ne').1 (H _ ⟨(s n).1,(s n).2.le⟩) n rfl e,fun H r hr => (k a r hr.1.ne').2 fun n _ e => H ⟨n,e⟩⟩
  refine ⟨?_,?_,?_,R,?_⟩
  · intro X _ U p D φ ou od hc
    convert ou.isGδ.inter (.iInter_of_isOpen fun n : ℕ => isOpen_iUnion fun t => (hc t).isOpen_inter_preimage (od t) (isOpen_ball (x := p) (ε := 1/(n+1)))) using 1
    ext x
    simp [mem_closure_iff_nhds_basis nhds_basis_ball_inv_nat_succ,orbitImage]
  · intro A hA
    obtain ⟨O,hO,rfl⟩ := hA.eq_iInter_nat
    let V : Set Space := ⋃ N, {z | factor 0 N < z.1} ∩ ⋂ n : Fin N, {z | z.1 ≠ factor 0 n ∨ z.2.2 ≠ 0 ∨ z.2.1/factor 0 n ∈ O n}
    have op : IsOpen V := isOpen_iUnion fun N => (isOpen_Ioi.preimage continuous_fst).inter (isOpen_iInter_of_finite fun n => (isOpen_ne.preimage continuous_fst).union ((isOpen_ne.preimage continuous_snd.snd).union ((hO _).preimage (continuous_snd.fst.div_const _))))
    have sm (x : ℝ) (hx : 0 < x) : ∃ N, factor 0 N < x := by
      simpa [obstacle,line] using ((ro_shrink 0).fst_nhds.eventually_lt_const hx).exists
    have free (z : Space) (hx : 0 < z.1) (hz : z.2.2 ≠ 0) : z ∈ V := by
      obtain ⟨N,hN⟩ := sm _ hx
      exact mem_iUnion.2 ⟨N,hN,mem_iInter.2 fun _ => .inr (.inl hz)⟩
    have front (z : Space) (hx : 1 ≤ z.1) : z ∈ V :=
      mem_iUnion.2 ⟨0,(ro_small 0 0).2.trans_le hx,mem_iInter.2 fun n => n.elim0⟩
    have pos (z) (hz : z ∈ V) : 0 < z.1 := by
      obtain ⟨N,h,-⟩ := mem_iUnion.1 hz
      exact (ro_small 0 N).1.trans h
    have out : (0:Space) ∉ V := fun h => (pos _ h).false
    refine ⟨V,op,?_,?_,fun a => front _ le_rfl,?_⟩
    · refine ⟨(2,0,0),front _ one_le_two,fun x hx => ?_⟩
      obtain ⟨s,hs,sx⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 ≤ x.2.2*s :=
        if h : x.2.2 = 0 then ⟨1,one_ne_zero,by simp [h]⟩ else ⟨_,h,mul_self_nonneg _⟩
      refine (JoinedIn.of_segment_subset (y := x+(1,0,s)) ?_).trans (JoinedIn.of_segment_subset ?_).symm
      · rintro _ ⟨c,d,hc,hd,h,rfl⟩
        have := pos x hx
        apply front
        simp
        nlinarith
      · rw [segment_eq_image',add_sub_cancel_left]
        rintro _ ⟨t,⟨ht,-⟩,rfl⟩
        obtain rfl|ht := ht.eq_or_lt
        · simpa using hx
        refine free _ (add_pos (pos x hx) (by simpa)) fun h => ?_
        simp at h
        nlinarith [mul_pos ht (mul_self_pos.2 hs),congrArg (·*s) h]
    · rw [frontier,op.interior_eq]
      refine ⟨closure_mono ?_ ((ro_scale out (1,0,1)).2 fun r hr => free _ (by simpa using hr.1) (by simpa using hr.1.ne')).2,out⟩
      rintro _ ⟨t,rfl,h⟩
      exact h t right_mem_uIcc
    · ext a
      rw [mem_preimage,ro_scale out,mem_iInter]
      refine ⟨fun H n => ?_,fun H r hr => ?_⟩
      · have p := ro_small 0 n
        obtain ⟨N,h1,h2⟩ := mem_iUnion.1 (H _ ⟨p.1,p.2.le⟩)
        simpa [sectionLine,p.1.ne'] using mem_iInter.1 h2 ⟨n,by simpa [sectionLine,factor,inv_lt_inv₀,pow_lt_pow_iff_right₀] using h1⟩
      · obtain ⟨N,hN⟩ := sm _ hr.1
        refine mem_iUnion.2 ⟨N,by simpa [sectionLine] using hN,mem_iInter.2 fun n => ?_⟩
        simp [sectionLine,or_iff_not_imp_left]
        rintro rfl
        simpa [(ro_small 0 n).1.ne'] using H n
  · intro E _ _
    have d (x : E) (t : ℝ) : HasDerivAt (fun s => radial s x) (-radial t x) t := by
      simpa [radial] using (hasDerivAt_neg t).exp.smul_const x
    refine ⟨analyticOnNhd_id.neg,d,fun u a b _ h du => ?_,fun U hz => ⟨ro_scale hz,fun op => ?_,fun op c cl => ?_⟩⟩
    · have e (t : ℝ) := (d (u a) (t-a)).comp_sub_const t a
      exact ODE_solution_unique (v := fun _ y => -y) (fun _ => LipschitzWith.id.neg) h du (HasDerivAt.continuousOn fun t _ => e t) (fun t _ => (e t).hasDerivWithinAt) (by simp [radial])
    · convert IsGδ.iInter_of_isOpen fun n : ℕ => (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := 1/(n+1:ℝ)) (b := 1)) op).preimage (ContinuousMap.curry ⟨fun z : E × ℝ => z.2 • z.1,by fun_prop⟩).continuous
      ext x
      rw [ro_scale hz,mem_iInter]
      refine ⟨fun h n r hr => h r ⟨lt_of_lt_of_le (by positivity) hr.1,hr.2⟩,fun h r hr => ?_⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr.1
      exact h n ⟨hn.le,hr.2⟩
    · exact Set.ext fun x => ⟨And.left,fun hx => (ro_scale hz x).2 fun r hr => by
        simpa using interior_subset (c.add_smul_sub_mem_interior' cl (by rwa [op.interior_eq]) hr)⟩
  · obtain ⟨e,he⟩ := exists_surjective_nat ℚ
    have eq := (R (Rat.cast ∘ e)).2.2.2.2.2
    rw [he.range_comp] at eq
    refine ⟨_,eq,fun a b ab => ?_⟩
    rw [eq]
    rintro ⟨k,S,cv,hS⟩
    have fin := finite_iUnion fun i => Set.Subsingleton.finite (s := S i) fun x hx y hy => by
      by_contra h
      obtain ⟨r,h1,h2⟩ := exists_rat_btwn (min_lt_max.2 h)
      exact (hS.ge (mem_iUnion_of_mem i ((cv i).ordConnected.uIcc_subset hx hy ⟨h1.le,h2.le⟩))).2 ⟨r,rfl⟩
    rw [← hS] at fin
    exact Ioo_infinite ab (fin.subset ((dense_irrational.open_subset_closure_inter isOpen_Ioo).trans fin.isClosed.closure_eq.le))

end
