import OMAReductions.R_mo_323537_R2_H2_R1

-- Credit: @bigdegenenergy

/-!
Reduction of `mo-323537.R2.H2.R1.H2` to a pure topological group splitting theorem

* `H1` performs properization via the chain metric and constructs the isometry group `Γ`
  with the pointwise convergence topology, proving local compactness, sigma-compactness,
  second-countability, transitivity, compactness of the point stabilizer `K`, and a
  shrinking sequence of compact, symmetric, conjugation-invariant subsets `C n` whose
  generated subgroups are dense modulo `K`. This step is proved completely in
  `mo-323537.R2.H2.R1.H2.R1.H1.lean`.
* `H2` is the remaining pure topological group structure step (Gleason-Yamabe and
  Freudenthal-Weil splitting): producing a continuous homomorphism from `ℝⁿ × M`
  (with `M` compact T2) covering `Γ` modulo `K` with compact preimage of `K`.
  `H2` is strictly easier than the target because all metric geometry, properization,
  Arzela-Ascoli compactness of the isometry group, Baire-category openness of the orbit
  map, and uniform action reconstruction are eliminated.
-/

noncomputable section

namespace OMA.R_mo_323537_R2_H2_R1_H2_R1

private theorem open_orbit_map {Y : Type} [MetricSpace Y] [ProperSpace Y]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (Φ : G →* (Y ≃ᵢ Y)) (o : Y)
    (hcont : Continuous (fun g => Φ g o))
    (hsurj : Function.Surjective (fun g => Φ g o)) :
    IsOpenQuotientMap (fun g => Φ g o) := by
  refine ⟨hsurj, hcont, ?_⟩
  let orb : G → Y := fun g => Φ g o
  have horb_mul (g h : G) : orb (g * h) = Φ g (orb h) := by
    change Φ (g * h) o = Φ g (Φ h o)
    rw [map_mul, IsometryEquiv.mul_apply]
  have hnhds1 : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → orb '' U ∈ nhds o := by
    intro U hU h1U
    have hinv_mul : Continuous (fun p : G × G => p.1⁻¹ * p.2) :=
      continuous_fst.inv.mul continuous_snd
    have hmem : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' U ∈ nhds ((1 : G), (1 : G)) := by
      apply (hU.preimage hinv_mul).mem_nhds
      simpa using h1U
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨V₁, hV₁, V₂, hV₂, hVsub⟩ := hmem
    obtain ⟨W, hWcomp, hWnhds, hWsub⟩ :=
      exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV₁ hV₂))
    have hcov_one : ∀ k : ℕ, ∃ t : Finset G,
        compactCovering G k ⊆ ⋃ g ∈ t, (fun x => g * x) '' W := by
      intro k
      have hcpt : IsCompact (compactCovering G k) := isCompact_compactCovering G k
      have hopen : ∀ g : G, IsOpen ((fun x => g * x) '' interior W) := fun g =>
        (Homeomorph.mulLeft g).isOpenMap _ isOpen_interior
      have hcover : compactCovering G k ⊆ ⋃ g : G, (fun x => g * x) '' interior W := by
        intro x _
        refine Set.mem_iUnion.mpr ⟨x, 1, hWnhds, by simp⟩
      obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover _ hopen hcover
      refine ⟨t, ht.trans (Set.iUnion₂_mono fun g _ => Set.image_mono interior_subset)⟩
    choose t ht using hcov_one
    have hcount_set : (⋃ k : ℕ, (t k : Set G)).Countable :=
      Set.countable_iUnion fun k => (t k).countable_toSet
    let S : Set G := ⋃ k : ℕ, (t k : Set G)
    have hScov : (⋃ g : S, orb '' ((fun x => (g : G) * x) '' W)) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := hsurj y
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ k, compactCovering G k by
        rw [iUnion_compactCovering]; exact Set.mem_univ x)
      have hx' := ht k hk
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨g, hgt, w, hw, rfl⟩ := hx'
      exact ⟨⟨g, Set.mem_iUnion.mpr ⟨k, hgt⟩⟩, g * w, ⟨w, hw, rfl⟩, rfl⟩
    have : Countable S := hcount_set.to_subtype
    have : Nonempty Y := ⟨o⟩
    have hclosed : ∀ g : S, IsClosed (orb '' ((fun x => (g : G) * x) '' W)) := fun g =>
      ((hWcomp.image (continuous_const_mul (g : G))).image hcont).isClosed
    obtain ⟨g, hgint⟩ := nonempty_interior_of_iUnion_of_closed hclosed hScov
    have himg_eq : orb '' ((fun x => (g : G) * x) '' W) = (Φ g) '' (orb '' W) := by
      ext y
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨orb w, ⟨w, hw, rfl⟩, (horb_mul g w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨(g : G) * w, ⟨w, hw, rfl⟩, horb_mul g w⟩
    rw [himg_eq] at hgint
    obtain ⟨y₁, hy₁⟩ := hgint
    have hy₂ : (Φ g).symm y₁ ∈ interior (orb '' W) := by
      have hhe := (Φ g).toHomeomorph.image_interior (orb '' W)
      change y₁ ∈ interior ((Φ g).toHomeomorph '' (orb '' W)) at hy₁
      rw [← hhe] at hy₁
      obtain ⟨z, hz, rfl⟩ := hy₁
      simpa using hz
    have hy₂_mem : (Φ g).symm y₁ ∈ orb '' W := interior_subset hy₂
    obtain ⟨w, hw, hw_eq⟩ := hy₂_mem
    have hopen_img : IsOpen ((Φ w⁻¹) '' interior (orb '' W)) :=
      (Φ w⁻¹).toHomeomorph.isOpenMap _ isOpen_interior
    have ho_mem : o ∈ (Φ w⁻¹) '' interior (orb '' W) := by
      refine ⟨(Φ g).symm y₁, hy₂, ?_⟩
      rw [← hw_eq]
      change Φ w⁻¹ (Φ w o) = o
      rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hsub_U : (Φ w⁻¹) '' interior (orb '' W) ⊆ orb '' U := by
      rintro y ⟨z, hz, rfl⟩
      obtain ⟨w', hw', rfl⟩ := interior_subset hz
      refine ⟨w⁻¹ * w', ?_, horb_mul w⁻¹ w'⟩
      have hwV : w ∈ V₁ := (interior_subset (hWsub hw)).1
      have hw'V : w' ∈ V₂ := (interior_subset (hWsub hw')).2
      exact hVsub (Set.mk_mem_prod hwV hw'V)
    exact Filter.mem_of_superset (hopen_img.mem_nhds ho_mem) hsub_U
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨g₀, hg₀, rfl⟩
  let U' : Set G := (fun x => g₀ * x) ⁻¹' U
  have hU'open : IsOpen U' := hU.preimage (continuous_const_mul g₀)
  have h1U' : (1 : G) ∈ U' := by simpa [U'] using hg₀
  have hnh := hnhds1 U' hU'open h1U'
  have hmap : (Φ g₀) '' (orb '' U') ⊆ orb '' U := by
    rintro y ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨g₀ * w, hw, horb_mul g₀ w⟩
  have hmem_nhds : (Φ g₀) '' (orb '' U') ∈ nhds (orb g₀) := by
    have h1 := (Φ g₀).toHomeomorph.isOpenMap.image_mem_nhds hnh
    simpa [orb] using h1
  exact Filter.mem_of_superset hmem_nhds hmap

private theorem build_action_on_proper {Y : Type} [MetricSpace Y] [ProperSpace Y]
    (n : ℕ) (M : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [CompactSpace M]
    (Φ : (Multiplicative (EuclideanSpace ℝ (Fin n)) × M) →* (Y ≃ᵢ Y))
    (o : Y)
    (horbit : IsOpenQuotientMap (fun g => Φ g o))
    (hstab : IsCompact {g | Φ g o = o}) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (a : E × Y → Y) (p : Y → E) (C : Set Y),
      UniformContinuous a ∧ UniformContinuous p ∧ IsCompact C ∧
      (∀ y : Y, a (0, y) = y) ∧
      (∀ (u v : E) (y : Y), a (u, a (v, y)) = a (u + v, y)) ∧
      (∀ (v : E) (y : Y), p (a (v, y)) = v + p y) ∧
      (∀ y : Y, ∃ (v : E) (z : Y), z ∈ C ∧ a (v, z) = y) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let G := Multiplicative E × M
  let pr : G → E := fun g => g.1.toAdd
  have hpr : Continuous pr := continuous_fst
  have hpr_mul (g h : G) : pr (g * h) = pr g + pr h := rfl
  have hpr_inv (g : G) : pr g⁻¹ = -pr g := rfl
  have hkill (g : G) (hg : Φ g o = o) : pr g = 0 := by
    have hbound := (hstab.image hpr).isBounded
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbound
    have hfixed (m : ℕ) : Φ (g ^ m) o = o := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, map_mul, IsometryEquiv.mul_apply, hg, ih]
    by_contra hn
    have hpos : 0 < ‖pr g‖ := norm_pos_iff.mpr hn
    obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖pr g‖)
    have hb : pr (g ^ m) ∈ Metric.closedBall (0 : E) R := hR ⟨g ^ m, hfixed m, rfl⟩
    have hpow (k : ℕ) : pr (g ^ k) = k • pr g := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, hpr_mul, ih, succ_nsmul]
    have hb' : ‖m • pr g‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hpow] using hb
    rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul] at hb'
    exact (not_lt_of_ge hb') ((div_lt_iff₀ hpos).mp hm)
  have hsame (g h : G) (heq : Φ g o = Φ h o) : pr g = pr h := by
    have hf : Φ (h⁻¹ * g) o = o := by
      rw [map_mul, IsometryEquiv.mul_apply, heq, map_inv, IsometryEquiv.inv_apply_self]
    have hh := hkill (h⁻¹ * g) hf
    rw [hpr_mul, hpr_inv, neg_add_eq_zero] at hh
    exact hh.symm
  let q : Y → E := fun y => pr (Classical.choose (horbit.surjective y))
  have hq (g : G) : q (Φ g o) = pr g :=
    hsame _ _ (Classical.choose_spec (horbit.surjective (Φ g o)))
  have hact (g : G) (y : Y) : q (Φ g y) = pr g + q y := by
    obtain ⟨h, rfl⟩ := horbit.surjective y
    rw [← IsometryEquiv.mul_apply, ← map_mul, hq, hpr_mul, hq]
  have hqc : Continuous q :=
    horbit.continuous_comp_iff.mp ((show (q ∘ fun g => Φ g o) = pr from funext hq).symm ▸ hpr)
  have hqu : UniformContinuous q := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp (hqc.continuousAt (x := o)) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    obtain ⟨g, rfl⟩ := horbit.surjective x
    let z := (Φ g)⁻¹ y
    have hz : Φ g z = y := IsometryEquiv.apply_inv_self (Φ g) y
    have hdist : dist z o < δ := by
      rw [← (Φ g).isometry.dist_eq, hz, dist_comm]
      exact hxy
    have hε' := hc hdist
    rw [← hz, hact g o, hact g z, dist_add_left, dist_comm]
    exact hε'
  let s : E → Y ≃ᵢ Y := fun v => Φ (Multiplicative.ofAdd v, 1)
  let a : E × Y → Y := fun p => s p.1 p.2
  have ha0 (y : Y) : a (0, y) = y := by
    change Φ (1 : G) y = y
    simp
  have haa (u v : E) (y : Y) : a (u, a (v, y)) = a (u + v, y) := by
    change Φ (Multiplicative.ofAdd u, 1) (Φ (Multiplicative.ofAdd v, 1) y) =
      Φ (Multiplicative.ofAdd (u + v), 1) y
    rw [← IsometryEquiv.mul_apply, ← map_mul]
    have hprod : ((Multiplicative.ofAdd u, (1 : M)) * (Multiplicative.ofAdd v, (1 : M))) =
        (Multiplicative.ofAdd (u + v), (1 : M)) := Prod.ext rfl (mul_one 1)
    rw [hprod]
  have hap (v : E) (y : Y) : q (a (v, y)) = v + q y :=
    hact (Multiplicative.ofAdd v, 1) y
  have hau : UniformContinuous a := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε hε
    have hscont : Continuous (fun u : E => s u o) :=
      horbit.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ, hδ, hmove⟩ := Metric.continuousAt_iff.mp
      (hscont.continuousAt (x := 0)) (ε / 2) (by positivity)
    refine ⟨min δ (ε / 2), lt_min hδ (by positivity), ?_⟩
    intro p₁ p₂ hp
    rw [Prod.dist_eq, max_lt_iff] at hp
    have h1 : dist p₁.1 p₂.1 < δ := hp.1.trans_le (min_le_left _ _)
    have h2 : dist p₁.2 p₂.2 < ε / 2 := hp.2.trans_le (min_le_right _ _)
    have hstep1 : dist (s p₁.1 p₁.2) (s p₁.1 p₂.2) < ε / 2 := by
      rw [(s p₁.1).isometry.dist_eq]
      exact h2
    have hdiff : dist (p₂.1 - p₁.1) 0 < δ := by
      rw [dist_zero_right, ← dist_eq_norm, dist_comm]
      exact h1
    have hmo : dist (s (p₂.1 - p₁.1) o) o < ε / 2 := by
      have hm := hmove hdiff
      have hso : s 0 o = o := ha0 o
      rwa [hso] at hm
    have hstep2 : dist (s p₁.1 p₂.2) (s p₂.1 p₂.2) < ε / 2 := by
      have hinv : (s p₁.1).symm * s p₂.1 = s (p₂.1 - p₁.1) := by
        change (s p₁.1)⁻¹ * s p₂.1 = s (p₂.1 - p₁.1)
        unfold s
        rw [← map_inv, ← map_mul]
        congr 1
        apply Prod.ext
        · change -p₁.1 + p₂.1 = p₂.1 - p₁.1
          abel
        · simp
      rw [← (s p₁.1).symm.isometry.dist_eq, IsometryEquiv.symm_apply_apply]
      change dist p₂.2 (((s p₁.1).symm * s p₂.1) p₂.2) < ε / 2
      rw [hinv]
      obtain ⟨g, hg⟩ := horbit.surjective p₂.2
      rw [← hg]
      have hcomm : s (p₂.1 - p₁.1) * Φ g = Φ g * s (p₂.1 - p₁.1) := by
        unfold s
        rw [← map_mul, ← map_mul]
        congr 1
        apply Prod.ext
        · exact mul_comm _ _
        · simp
      rw [← IsometryEquiv.mul_apply, hcomm, IsometryEquiv.mul_apply, (Φ g).isometry.dist_eq, dist_comm]
      exact hmo
    exact (dist_triangle (s p₁.1 p₁.2) (s p₁.1 p₂.2) (s p₂.1 p₂.2)).trans_lt (by linarith)
  have hC : IsCompact {y : Y | q y = 0} := by
    have he : {y : Y | q y = 0} = Set.range (fun c : M => Φ (1, c) o) := by
      ext y
      constructor
      · intro hy
        obtain ⟨g, rfl⟩ := horbit.surjective y
        change q (Φ g o) = 0 at hy
        rw [hq] at hy
        have hg : g.1 = 1 := hy
        exact ⟨g.2, by rw [← hg]⟩
      · rintro ⟨c, rfl⟩
        exact hq (1, c)
    rw [he]
    exact isCompact_range (horbit.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨E, inferInstance, inferInstance, a, q, {y | q y = 0}, hau, hqu, hC, ha0, haa, hap, ?_⟩
  intro y
  refine ⟨q y, a (-q y, y), ?_, ?_⟩
  · change q (a (-q y, y)) = 0
    rw [hap, neg_add_cancel]
  · rw [haa, add_neg_cancel, ha0]

/-- Properization and van Dantzig-van der Waerden isometry-group reduction. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X],
    Nonempty X →
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ)
      (_ : IsTopologicalGroup Γ) (_ : T2Space Γ) (_ : LocallyCompactSpace Γ)
      (_ : SigmaCompactSpace Γ) (_ : SecondCountableTopology Γ)
      (φ : Γ →* (Y ≃ᵢ Y)) (o : Y) (C : ℕ → Set Γ),
      Nonempty (X ≃ᵤ Y) ∧
      Continuous (fun g => φ g o) ∧
      Function.Surjective (fun g => φ g o) ∧
      IsCompact {g : Γ | φ g o = o} ∧
      (∀ n, IsCompact (C n)) ∧
      (∀ n, ∀ g ∈ C n, g⁻¹ ∈ C n) ∧
      (∀ n, ∀ g : Γ, ∀ h ∈ C n, g * h * g⁻¹ ∈ C n) ∧
      (∀ n, C (n + 1) ⊆ C n) ∧
      (⋂ n, C n = {1}) ∧
      (∀ n, ∀ g : Γ, ∃ h ∈ closure (Subgroup.closure (C n) : Set Γ),
        ∃ k : Γ, φ k o = o ∧ g = h * k)

/-- Pure topological group splitting: strictly easier than the target because all
metric geometry, properization, Arzela-Ascoli compactness of the isometry group,
and uniform action reconstruction are eliminated. -/
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [LocallyCompactSpace Γ] [SigmaCompactSpace Γ]
    [SecondCountableTopology Γ] (K : Subgroup Γ),
    IsCompact (K : Set Γ) →
    ∀ (C : ℕ → Set Γ),
      (∀ n, IsCompact (C n)) →
      (∀ n, ∀ g ∈ C n, g⁻¹ ∈ C n) →
      (∀ n, ∀ g : Γ, ∀ h ∈ C n, g * h * g⁻¹ ∈ C n) →
      (∀ n, C (n + 1) ⊆ C n) →
      (⋂ n, C n = {1}) →
      (∀ n, ∀ g : Γ, ∃ h ∈ closure (Subgroup.closure (C n) : Set Γ),
        ∃ k ∈ K, g = h * k) →
      ∃ (n : ℕ) (M : Type) (_ : Group M) (_ : TopologicalSpace M)
        (_ : IsTopologicalGroup M) (_ : T2Space M) (_ : CompactSpace M)
        (ψ : (Multiplicative (EuclideanSpace ℝ (Fin n)) × M) →* Γ),
        Continuous ψ ∧
        (∀ g : Γ, ∃ z, ∃ k ∈ K, g = ψ z * k) ∧
        IsCompact {z | ψ z ∈ K}

theorem main : H1 → H2 → OMA.R_mo_323537_R2_H2_R1.H2 := by
  intro h1 h2 X _ _ _ hX _ htrans
  obtain ⟨Y, iMY, iPY, Γ, iGΓ, iTΓ, iTGΓ, iT2Γ, iLCΓ, iSCΓ, i2CΓ, φ, o, C,
    ⟨e⟩, hcont, hsurj, hstab, hCcpt, hCsym, hCnorm, hCdec, hCinter, hCdense⟩ := h1 X hX htrans
  letI : MetricSpace Y := iMY
  have : ProperSpace Y := iPY
  letI : Group Γ := iGΓ
  letI : TopologicalSpace Γ := iTΓ
  have : IsTopologicalGroup Γ := iTGΓ
  have : T2Space Γ := iT2Γ
  have : LocallyCompactSpace Γ := iLCΓ
  have : SigmaCompactSpace Γ := iSCΓ
  have : SecondCountableTopology Γ := i2CΓ
  let K : Subgroup Γ :=
    { carrier := {g : Γ | φ g o = o}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change φ (a * b) o = o
        rw [map_mul, IsometryEquiv.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        change φ a⁻¹ o = o
        have h := congrArg (fun x => (φ a)⁻¹ x) ha
        simpa [map_inv] using h.symm }
  obtain ⟨n, M, iGM, iTM, iTGM, iT2M, iCM, ψ, hψcont, hψcov, hψstab⟩ :=
    h2 Γ K hstab C hCcpt hCsym hCnorm hCdec hCinter hCdense
  letI : Group M := iGM
  letI : TopologicalSpace M := iTM
  have : IsTopologicalGroup M := iTGM
  have : T2Space M := iT2M
  have : CompactSpace M := iCM
  let Φ : (Multiplicative (EuclideanSpace ℝ (Fin n)) × M) →* (Y ≃ᵢ Y) := φ.comp ψ
  have hΦcont : Continuous (fun z => Φ z o) := hcont.comp hψcont
  have hΦsurj : Function.Surjective (fun z => Φ z o) := by
    intro y
    obtain ⟨g, rfl⟩ := hsurj y
    obtain ⟨z, k, hk, rfl⟩ := hψcov g
    refine ⟨z, ?_⟩
    change φ (ψ z) o = φ (ψ z * k) o
    rw [map_mul, IsometryEquiv.mul_apply, hk]
  have hΦopen : IsOpenQuotientMap (fun z => Φ z o) :=
    open_orbit_map Φ o hΦcont hΦsurj
  obtain ⟨E, iNE, iSE, aY, pY, CY, haY, hpY, hCY, haY0, haYa, haYp, hYcov⟩ :=
    build_action_on_proper n M Φ o hΦopen hψstab
  letI : NormedAddCommGroup E := iNE
  letI : NormedSpace ℝ E := iSE
  let aX : E × X → X := fun p => e.symm (aY (p.1, e p.2))
  let pX : X → E := fun x => pY (e x)
  let CX : Set X := e.symm '' CY
  refine ⟨E, iNE, iSE, aX, pX, CX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.symm.uniformContinuous.comp
      (haY.comp (uniformContinuous_fst.prodMk (e.uniformContinuous.comp uniformContinuous_snd)))
  · exact hpY.comp e.uniformContinuous
  · exact hCY.image e.symm.continuous
  · intro x
    change e.symm (aY (0, e x)) = x
    rw [haY0, e.symm_apply_apply]
  · intro u v x
    change e.symm (aY (u, e (e.symm (aY (v, e x))))) = e.symm (aY (u + v, e x))
    rw [e.apply_symm_apply, haYa]
  · intro v x
    change pY (e (e.symm (aY (v, e x)))) = v + pY (e x)
    rw [e.apply_symm_apply, haYp]
  · intro x
    obtain ⟨v, y, hy, hvy⟩ := hYcov (e x)
    refine ⟨v, e.symm y, ⟨y, hy, rfl⟩, ?_⟩
    change e.symm (aY (v, e (e.symm y))) = x
    rw [e.apply_symm_apply, hvy, e.symm_apply_apply]

end OMA.R_mo_323537_R2_H2_R1_H2_R1
