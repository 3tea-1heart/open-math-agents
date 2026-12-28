import OMAReductions.R_arxiv_2208_09939_R1

/-!
# Step H1 of reduction R1 of arxiv-2208.09939: dimensions `n ≤ 1`

Credit: @bigdegenenergy

For `n = 0` the space is a point and `H = univ` works. For `n = 1` we work in the
coordinate `t = x 0`. The derivative `φ'` of `φ t = f (t • e₁)` does not vanish on
either punctured side of `t₀`, so by Darboux `φ` is strictly monotone on each side.
Then `ψ = |φ - φ t₀|` is strictly decreasing to the left and strictly increasing to
the right. The IVT gives `a < t₀ < b` with `ψ a = ψ b = ε`, and `H = {x | x 0 ∈ [a, b]}`.
This is a compact convex body, hence a topological ball.
-/

namespace OMA.H1Proof_arxiv_2208_09939

open Set OMA.S_arxiv_2208_09939
open scoped ContDiff

lemma hlm {n : ℕ} {S : Set (Coordinates n)} {x : Coordinates n} {model : Set (Coordinates n)}
    (O : Set (Coordinates n)) (hO : IsOpen O) (hx : x ∈ O) (σ : ℝ) (hσ : σ ≠ 0)
    (h : ∀ y ∈ O, y ∈ S ↔ σ • (y - x) ∈ model) : HasLocalModel S x model := by
  let e := (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero σ hσ)
  refine ⟨e.toOpenPartialHomeomorph.restrOpen O hO, ⟨trivial, hx⟩, by simp [e], ?_, ?_,
    fun y hy => h y hy.2⟩
  · exact (show ContDiff ℝ ∞ fun y => σ • (y - x) by fun_prop).contDiffOn
  · exact (show ContDiff ℝ ∞ fun u => σ⁻¹ • u + x by fun_prop).contDiffOn

lemma hext1 (y z : Coordinates 1) (h : y 0 = z 0) : y = z :=
  PiLp.ext fun i => Subsingleton.elim i 0 ▸ h

lemma hproj1 : Continuous (fun y : Coordinates 1 => y 0) := by fun_prop

lemma key1d (φ φ' : ℝ → ℝ) (t₀ δ : ℝ) (hδ : 0 < δ)
    (hd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt φ (φ' t) t)
    (hne : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → φ' t ≠ 0) :
    ∃ a b ε : ℝ, t₀ - δ < a ∧ a < t₀ ∧ t₀ < b ∧ b < t₀ + δ ∧ 0 < ε ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        (|φ t - φ t₀| ≤ ε ↔ t ∈ Icc a b) ∧ (|φ t - φ t₀| < ε ↔ t ∈ Ioo a b) := by
  have hc : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have side : ∀ p q, Icc p q ⊆ Icc (t₀ - δ) (t₀ + δ) → t₀ ∉ Ioo p q →
      StrictMonoOn φ (Icc p q) ∨ StrictAntiOn φ (Icc p q) := fun p q hs h0 => by
    have hd' : ∀ t ∈ interior (Icc p q), HasDerivWithinAt φ (φ' t) (interior (Icc p q)) t :=
      fun t ht => (hd t (hs (interior_subset ht))).hasDerivWithinAt
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc p q).interior hd'
      (m := 0) (fun t ht => hne t (hs (interior_subset ht)) fun e => h0 (e ▸ interior_Icc.subset ht))
      with h | h
    · exact .inr (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc p q) (hc.mono hs) hd' h)
    · exact .inl (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p q) (hc.mono hs) hd' h)
  set ψ : ℝ → ℝ := fun t => |φ t - φ t₀|
  have hψc : ContinuousOn ψ (Icc (t₀ - δ) (t₀ + δ)) := (hc.sub continuousOn_const).abs
  have hψ0 : ψ t₀ = 0 := by simp [ψ]
  have hψL : StrictAntiOn ψ (Icc (t₀ - δ) t₀) := fun s hs t ht hst => by
    have h0 : t₀ ∈ Icc (t₀ - δ) t₀ := right_mem_Icc.2 (by linarith)
    refine sq_lt_sq.1 ?_
    rcases side (t₀ - δ) t₀ (Icc_subset_Icc le_rfl (by linarith)) fun h => h.2.false with h | h
    · nlinarith [h hs ht hst, h.monotoneOn ht h0 ht.2]
    · nlinarith [h hs ht hst, h.antitoneOn ht h0 ht.2]
  have hψR : StrictMonoOn ψ (Icc t₀ (t₀ + δ)) := fun s hs t ht hst => by
    have h0 : t₀ ∈ Icc t₀ (t₀ + δ) := left_mem_Icc.2 (by linarith)
    refine sq_lt_sq.1 ?_
    rcases side t₀ (t₀ + δ) (Icc_subset_Icc (by linarith) le_rfl) fun h => h.1.false with h | h
    · nlinarith [h hs ht hst, h.monotoneOn h0 hs hs.1]
    · nlinarith [h hs ht hst, h.antitoneOn h0 hs hs.1]
  have hpL : 0 < ψ (t₀ - δ / 2) :=
    hψ0 ▸ hψL ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith)) (by linarith)
  have hpR : 0 < ψ (t₀ + δ / 2) :=
    hψ0 ▸ hψR (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩ (by linarith)
  set ε := min (ψ (t₀ - δ / 2)) (ψ (t₀ + δ / 2))
  have hεpos : 0 < ε := lt_min hpL hpR
  obtain ⟨a, ha, hψa⟩ : ε ∈ ψ '' Icc (t₀ - δ / 2) t₀ :=
    intermediate_value_Icc' (by linarith) (hψc.mono (Icc_subset_Icc (by linarith) (by linarith)))
      ⟨hψ0.trans_le hεpos.le, min_le_left _ _⟩
  obtain ⟨b, hb, hψb⟩ : ε ∈ ψ '' Icc t₀ (t₀ + δ / 2) :=
    intermediate_value_Icc (by linarith) (hψc.mono (Icc_subset_Icc (by linarith) (by linarith)))
      ⟨hψ0.trans_le hεpos.le, min_le_right _ _⟩
  have ha' : a < t₀ := ha.2.lt_of_ne fun h => hεpos.ne (by rw [← hψa, h, hψ0])
  have hb' : t₀ < b := hb.1.lt_of_ne fun h => hεpos.ne (by rw [← hψb, ← h, hψ0])
  have haL : a ∈ Icc (t₀ - δ) t₀ := ⟨by linarith [ha.1], ha.2⟩
  have hbR : b ∈ Icc t₀ (t₀ + δ) := ⟨hb.1, by linarith [hb.2]⟩
  refine ⟨a, b, ε, by linarith [ha.1], ha', hb', by linarith [hb.2], hεpos, fun t ht => ?_⟩
  change (ψ t ≤ ε ↔ _) ∧ (ψ t < ε ↔ _)
  rcases le_total t t₀ with htt | htt
  · have htL : t ∈ Icc (t₀ - δ) t₀ := ⟨ht.1, htt⟩
    rw [← hψa, hψL.le_iff_ge htL haL, hψL.lt_iff_gt htL haL]
    exact ⟨⟨fun h => ⟨h, by linarith⟩, And.left⟩, fun h => ⟨h, by linarith⟩, And.left⟩
  · have htR : t ∈ Icc t₀ (t₀ + δ) := ⟨htt, ht.2⟩
    rw [← hψb, hψR.le_iff_le htR hbR, hψR.lt_iff_lt htR hbR]
    exact ⟨⟨fun h => ⟨by linarith, h⟩, And.right⟩, fun h => ⟨by linarith, h⟩, And.right⟩

lemma corners1 (a b : ℝ) (hab : a < b) :
    HasSmoothCorners {x : Coordinates 1 | x 0 ∈ Icc a b} := fun x hx => by
  rcases hx.1.eq_or_lt with h1 | h1
  · refine ⟨{0}, hlm {y | y 0 < b} (isOpen_lt hproj1 continuous_const) (h1 ▸ hab : x 0 < b) 1 one_ne_zero
      fun y (hy : y 0 < b) => ?_⟩
    simp [← h1, hy.le]
  rcases hx.2.eq_or_lt with h2 | h2
  · refine ⟨{0}, hlm {y | a < y 0} (isOpen_lt continuous_const hproj1) (h2 ▸ hab : a < x 0) (-1) (by simp)
      fun y (hy : a < y 0) => ?_⟩
    simp [h2, hy.le]
  · refine ⟨∅, hlm {y | a < y 0 ∧ y 0 < b} ((isOpen_lt continuous_const hproj1).inter
      (isOpen_lt hproj1 continuous_const)) ⟨h1, h2⟩ 1 one_ne_zero fun y hy => ?_⟩
    simp [hy.1.le, hy.2.le]

lemma face1 (S : Set (Coordinates 1)) (hS : S.Finite) : IsSmoothFace S := fun x hx => by
  refine ⟨0, ∅, by simp, by simp, hlm (S \ {x})ᶜ hS.sdiff.isClosed.isOpen_compl (by simp) 1
    one_ne_zero fun y hy => ?_⟩
  have hy' : y ∈ S → y = x := fun h => not_not.1 fun e => hy ⟨h, e⟩
  simp [sub_eq_zero]
  exact ⟨fun h => hy' h ▸ rfl, fun h => hext1 y x h ▸ hx⟩

lemma case0 (U : Set (Coordinates 0)) (f : Coordinates 0 → ℝ) (x₀ : Coordinates 0)
    (hx₀ : x₀ ∈ U) : ∃ H, IsCylindricalBall U f x₀ H := by
  have hsub : ∀ y : Coordinates 0, y = x₀ := fun y => Subsingleton.elim _ _
  have hU : U = univ := eq_univ_of_forall fun y => hsub y ▸ hx₀
  refine ⟨univ, subsingleton_univ.isCompact, by simp, hU.ge,
    ⟨.setCongr (eq_univ_of_forall fun y => by simp [Subsingleton.elim y 0]).symm⟩,
    fun x _ => ⟨∅, hlm univ isOpen_univ trivial 1 one_ne_zero (by simp)⟩,
    1, one_pos, fun _ => 0, fun y _ => ⟨hU ▸ trivial, by rw [hsub y]; constructor <;> linarith⟩,
    ?_, ?_, ⟨fun _ => 1, fun _ _ => contDiffOn_const, fun _ _ => Matrix.PosDef.one,
      fun x _ v => by simp [Subsingleton.elim v 0]⟩, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  all_goals exact fun y hy => absurd hy.2 (by simp [hsub y, eq_sub_iff_add_eq])

lemma case1 (U : Set (Coordinates 1)) (f : Coordinates 1 → ℝ) (x₀ : Coordinates 1)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hiso : ∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) : ∃ H, IsCylindricalBall U f x₀ H := by
  let e1 : Coordinates 1 := EuclideanSpace.single 0 1
  have hdecomp : ∀ y : Coordinates 1, y = (y 0) • e1 := fun y => hext1 _ _ (by simp [e1])
  have hι0 : ∀ t : ℝ, (t • e1) 0 = t := fun t => by simp [e1]
  have hι : Continuous fun t : ℝ => t • e1 := by fun_prop
  let φ : ℝ → ℝ := fun t => f (t • e1)
  have hfx : ∀ y : Coordinates 1, f y = φ (y 0) := fun y => congrArg f (hdecomp y)
  set t₀ := x₀ 0
  obtain ⟨δ, hδ, hIcc⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hU.preimage hι).mem_nhds (show x₀ 0 • e1 ∈ U by rwa [← hdecomp x₀]))
  rw [Real.closedBall_eq_Icc] at hIcc
  have hderiv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt φ (fderiv ℝ f (t • e1) e1) t := fun t ht => by
    simpa [Function.comp_def] using ((hf.contDiffAt (hU.mem_nhds (hIcc ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const e1)
  obtain ⟨a, b, ε, ha1, ha2, hb1, hb2, hε, hkey⟩ := key1d φ _ t₀ δ hδ hderiv fun t ht htne h => by
    refine hiso _ (hIcc ht) (fun heq => htne (by simpa [hι0] using congrArg (· 0) heq)) ?_
    ext v
    rw [hdecomp v]
    simp [h]
  have hab : a < b := ha2.trans hb1
  have hfx₀ : f x₀ = φ t₀ := hfx x₀
  let H : Set (Coordinates 1) := {x | x 0 ∈ Icc a b}
  have hxδ : ∀ x ∈ H, x 0 ∈ Icc (t₀ - δ) (t₀ + δ) := fun x hx => Icc_subset_Icc ha1.le hb2.le hx
  have hinU : ∀ x : Coordinates 1, x 0 ∈ Icc (t₀ - δ) (t₀ + δ) → x ∈ U := fun x hx => by
    rw [hdecomp x]; exact hIcc hx
  have hlevel : ∀ x : Coordinates 1, x 0 ∈ Icc (t₀ - δ) (t₀ + δ) →
      (f x ∈ Icc (f x₀ - ε) (f x₀ + ε) ↔ x 0 ∈ Icc a b) := fun x hx => by
    rw [← (hkey _ hx).1, ← hfx x, ← hfx₀, abs_sub_comm, mem_Icc_iff_abs_le]
  have hface : ∀ c : ℝ, |c - φ t₀| = ε → IsSmoothFace (H ∩ f ⁻¹' {c}) := fun c hc => by
    refine face1 _ (((toFinite {a, b}).image fun t : ℝ => t • e1).subset ?_)
    rintro y ⟨hy, rfl : f y = c⟩
    refine ⟨y 0, not_not.1 fun hcon => ?_, (hdecomp y).symm⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hcon
    exact ((hkey _ (hxδ y hy)).2.2 ⟨hy.1.lt_of_ne' hcon.1, hy.2.lt_of_ne hcon.2⟩).ne (hfx y ▸ hc)
  have hcpt : IsCompact H := (isCompact_Icc.image hι).of_isClosed_subset
    (isClosed_Icc.preimage hproj1) fun y hy => ⟨_, hy, (hdecomp y).symm⟩
  have hint : x₀ ∈ interior H := interior_maximal (preimage_mono Ioo_subset_Icc_self)
    (isOpen_Ioo.preimage hproj1) ⟨ha2, hb1⟩
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (s := H)
    ((convex_Icc a b).linear_preimage (EuclideanSpace.projₗ (0 : Fin 1))) ⟨_, hint⟩ hcpt.isBounded
  rw [hcpt.isClosed.closure_eq] at hg
  refine ⟨H, hcpt, hint, fun x hx => hinU x (hxδ x hx), ⟨(g.image H).trans (.setCongr hg)⟩,
    corners1 a b hab, ε, hε, fun x => (fderiv ℝ f x e1) • e1,
    fun x hx => ⟨hinU x (hxδ x hx), (hlevel x (hxδ x hx)).2 hx⟩,
    hface _ (by simp [hfx₀, hε.le]), hface _ (by simp [hfx₀, hε.le]),
    ⟨fun _ => 1, fun _ _ => contDiffOn_const, fun _ _ => Matrix.PosDef.one, fun x _ v => ?_⟩, ?_⟩
  · conv_lhs => rw [hdecomp v, map_smul]
    simp [e1, mul_comm]
  · rintro γ s t - hmaps hder ⟨r₀, hr₀, hγ₀ : γ r₀ 0 ∈ Icc a b⟩ r hr
    by_contra hout
    obtain ⟨_, ⟨r', hr', rfl⟩, hu, hv⟩ := isPreconnected_Icc.image _
      (hproj1.comp_continuousOn fun r hr => (hder r hr).continuousWithinAt)
      (Ioo (t₀ - δ) (t₀ + δ)) (Icc a b)ᶜ isOpen_Ioo isClosed_Icc.isOpen_compl
      (fun z _ => (em (z ∈ Icc a b)).imp (Icc_subset_Ioo ha1 hb2 ·) id)
      ⟨_, mem_image_of_mem _ hr₀, Icc_subset_Ioo ha1 hb2 hγ₀⟩ ⟨_, mem_image_of_mem _ hr, hout⟩
    exact hv ((hlevel _ (Ioo_subset_Icc_self hu)).1 (hmaps hr').2)

end OMA.H1Proof_arxiv_2208_09939

theorem OMA.solution : OMA.R_arxiv_2208_09939_R1.H1 := by
  intro n hn U f x₀ hU hx₀ hf _ hiso
  interval_cases n
  · exact OMA.H1Proof_arxiv_2208_09939.case0 U f x₀ hx₀
  · exact OMA.H1Proof_arxiv_2208_09939.case1 U f x₀ hU hx₀ hf hiso
