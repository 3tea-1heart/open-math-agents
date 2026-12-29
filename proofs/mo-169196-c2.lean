import OMAStatements.S_mo_169196_c2

namespace OMA.P_mo_169196_c2

open OMA.S_mo_169196_c2

section Avg

variable {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]

/-- Sum over the cosets of `K` in `U`. -/
noncomputable def T (U K : Subgroup G) [Fintype (U ⧸ K.subgroupOf U)] (v : V) : V :=
  ∑ q : U ⧸ K.subgroupOf U, ((q.out : U) : G) • v

lemma T_smul_sub (U K : Subgroup G) [Fintype (U ⧸ K.subgroupOf U)] (O : AddSubgroup V)
    (hO : ∀ g : G, ∀ x ∈ O, g • x ∈ O) (v : V) (hv : ∀ k ∈ K, k • v - v ∈ O) (u : G)
    (hu : u ∈ U) : u • T U K v - T U K v ∈ O := by
  have h1 : T U K v = ∑ q : U ⧸ K.subgroupOf U,
      ((((⟨u, hu⟩ : U) • q).out : U) : G) • v :=
    (Equiv.sum_comp (MulAction.toPerm (⟨u, hu⟩ : U))
      (fun q : U ⧸ K.subgroupOf U => ((q.out : U) : G) • v)).symm
  have h2 : u • T U K v = ∑ q : U ⧸ K.subgroupOf U, u • ((q.out : U) : G) • v := by
    rw [T, Finset.smul_sum]
  rw [h2, h1, ← Finset.sum_sub_distrib]
  refine sum_mem fun q _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf U) ((⟨u, hu⟩ : U) * q.out)
  have h3 : ((⟨u, hu⟩ : U) • q) = (((⟨u, hu⟩ : U) * q.out : U) : U ⧸ K.subgroupOf U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [h3, hk]
  have hkK : ((k : U) : G) ∈ K := Subgroup.mem_subgroupOf.1 k.2
  have := hO (u * ((q.out : U) : G)) _ (hv _ hkK)
  have h4 := O.neg_mem this
  simpa [smul_sub, mul_smul] using h4

lemma T_sub (U K : Subgroup G) [Fintype (U ⧸ K.subgroupOf U)] (O : AddSubgroup V)
    (v : V) (hv : ∀ u ∈ U, u • v - v ∈ O) :
    T U K v - (K.relIndex U) • v ∈ O := by
  have : (K.relIndex U) • v = ∑ _q : U ⧸ K.subgroupOf U, v := by
    simp [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  rw [this, T, ← Finset.sum_sub_distrib]
  exact sum_mem fun q _ => hv _ q.out.2

lemma T_right (U K : Subgroup G) [K.Normal] [Fintype (U ⧸ K.subgroupOf U)]
    (v : V) (hv : ∀ k ∈ K, k • v = v) (u : G) (hu : u ∈ U) : T U K (u • v) = T U K v := by
  have h1 : T U K v = ∑ q : U ⧸ K.subgroupOf U,
      (((q * ((⟨u, hu⟩ : U) : U ⧸ K.subgroupOf U)).out : U) : G) • v :=
    (Equiv.sum_comp (Equiv.mulRight ((⟨u, hu⟩ : U) : U ⧸ K.subgroupOf U))
      (fun q : U ⧸ K.subgroupOf U => ((q.out : U) : G) • v)).symm
  rw [h1, T]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf U) (q.out * (⟨u, hu⟩ : U))
  have h3 : q * ((⟨u, hu⟩ : U) : U ⧸ K.subgroupOf U) =
      ((q.out * (⟨u, hu⟩ : U) : U) : U ⧸ K.subgroupOf U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hkK : ((k : U) : G) ∈ K := Subgroup.mem_subgroupOf.1 k.2
  rw [h3, hk]
  simp [mul_smul, hv _ hkK]

/-- Fixed points of `U`. -/
def Fix (V : Type*) [AddCommGroup V] [DistribMulAction G V] (U : Subgroup G) : AddSubgroup V where
  carrier := {v | ∀ u ∈ U, u • v = v}
  zero_mem' := by intro u _; simp
  add_mem' := by intro a b ha hb u hu; rw [smul_add, ha u hu, hb u hu]
  neg_mem' := by intro a ha u hu; rw [smul_neg, ha u hu]

lemma Fix_smul (U : Subgroup G) [U.Normal] (g : G) (x : V) (hx : x ∈ Fix V U) :
    g • x ∈ Fix V U := by
  intro u hu
  have := hx (g⁻¹ * u * g) (by simpa using ‹U.Normal›.conj_mem u hu g⁻¹)
  calc u • g • x = g • (g⁻¹ * u * g) • x := by simp [← mul_smul, mul_assoc]
    _ = _ := by rw [this]

lemma Fix_closed [TopologicalSpace V] [T2Space V] [ContinuousConstSMul G V] (U : Subgroup G) :
    IsClosed (Fix V U : Set V) := by
  have : (Fix V U : Set V) = ⋂ u ∈ U, {v | u • v = v} := by
    ext v; simp [Fix]
  rw [this]
  exact isClosed_biInter fun u _ => isClosed_eq (continuous_const_smul u) continuous_id

end Avg

section Main

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

lemma not_noeth : ¬ IsNoetherian ℤ_[p] (ℕ → ℤ_[p]) := by
  intro h
  have := (Pi.linearIndependent_single_one ℕ ℤ_[p]).finite_of_isNoetherian
  exact not_finite ℕ

/-- standard neighbourhoods -/
def O (p : ℕ) [Fact p.Prime] (n : ℕ) : AddSubgroup (ℕ → ℤ_[p]) where
  carrier := {x | ∀ i < n, (p : ℤ_[p]) ^ n ∣ x i}
  zero_mem' := by intro i _; simp
  add_mem' := by intro a b ha hb i hi; exact dvd_add (ha i hi) (hb i hi)
  neg_mem' := by intro a ha i hi; exact (dvd_neg).2 (ha i hi)

lemma O_open (n : ℕ) : IsOpen (O p n : Set (ℕ → ℤ_[p])) := by
  have h : (O p n : Set (ℕ → ℤ_[p])) =
      ⋂ i ∈ Finset.range n, (fun x : ℕ → ℤ_[p] => x i) ⁻¹' {y | (p : ℤ_[p]) ^ n ∣ y} := by
    ext v; simp [O]
  rw [h]
  refine isOpen_biInter_finset fun i _ => IsOpen.preimage (continuous_apply i) ?_
  have h2 : {y : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ y} = Metric.ball 0 ((p : ℝ) ^ (-(n : ℤ) + 1)) := by
    ext y
    rw [Set.mem_setOf_eq, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, mem_ball_zero_iff]
  rw [h2]
  exact Metric.isOpen_ball

lemma O_anti {m n : ℕ} (h : m ≤ n) : O p n ≤ O p m := fun _ hx i hi =>
  (pow_dvd_pow _ h).trans (hx i (hi.trans_le h))

lemma O_inter (v : ℕ → ℤ_[p]) (h : ∀ n, v ∈ O p n) : v = 0 := by
  funext i
  by_contra hne
  have h1 : ∀ n, i < n → ‖v i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun n hn => by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact h n i hn
  have hv : 0 < ‖v i‖ := norm_pos_iff.2 hne
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hv
  have h2 := h1 (max k (i + 1)) (by omega)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h3 : (p : ℝ) ^ (-((max k (i + 1) : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_le_zpow_right₀ hp (by omega)
  linarith

variable [DistribMulAction G (ℕ → ℤ_[p])]

/-- invariant core -/
def C (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [DistribMulAction G (ℕ → ℤ_[p])] (n : ℕ) :
    AddSubgroup (ℕ → ℤ_[p]) where
  carrier := {x | ∀ g : G, g • x ∈ O p n}
  zero_mem' := by intro g; rw [smul_zero]; exact zero_mem _
  add_mem' := by intro a b ha hb g; rw [smul_add]; exact add_mem (ha g) (hb g)
  neg_mem' := by intro a ha g; rw [smul_neg]; exact neg_mem (ha g)

lemma C_smul (n : ℕ) (g : G) (x : ℕ → ℤ_[p]) (hx : x ∈ C p G n) : g • x ∈ C p G n := by
  intro h; rw [← mul_smul]; exact hx _

lemma C_le (n : ℕ) : C p G n ≤ O p n := fun x hx => by simpa using hx 1

lemma C_anti {m n : ℕ} (h : m ≤ n) : C p G n ≤ C p G m := fun _ hx g => O_anti h (hx g)

lemma C_pow (n : ℕ) (x : ℕ → ℤ_[p]) : (p ^ n) • x ∈ C p G n := by
  intro g i _
  rw [smul_comm g (p ^ n) x]
  exact ⟨(g • x) i, by simp⟩

/-- elements acting trivially modulo the core -/
def K (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [DistribMulAction G (ℕ → ℤ_[p])] (n : ℕ) :
    Subgroup G where
  carrier := {g | ∀ v : ℕ → ℤ_[p], g • v - v ∈ C p G n}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro a b ha hb v
    have := add_mem (ha (b • v)) (hb v)
    simpa [mul_smul] using this
  inv_mem' := by
    intro a ha v
    have := neg_mem (ha (a⁻¹ • v))
    simpa using this

instance K_normal (n : ℕ) : (K p G n).Normal := by
  constructor
  intro k hk g v
  have := C_smul n g _ (hk (g⁻¹ • v))
  simpa [smul_sub, mul_smul] using this

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G (ℕ → ℤ_[p])]

lemma C_open (n : ℕ) : IsOpen (C p G n : Set (ℕ → ℤ_[p])) := by
  have h : (C p G n : Set (ℕ → ℤ_[p]))ᶜ =
      Prod.snd '' {z : G × (ℕ → ℤ_[p]) | z.1 • z.2 ∈ (O p n : Set (ℕ → ℤ_[p]))ᶜ} := by
    ext v; simp [C]
  rw [← isClosed_compl_iff, h]
  exact isClosedMap_snd_of_compactSpace _
    ((O_open n).isClosed_compl.preimage (continuous_fst.smul continuous_snd))

lemma K_open (n : ℕ) : IsOpen (K p G n : Set G) := by
  have h : (K p G n : Set G)ᶜ =
      Prod.fst '' {z : G × (ℕ → ℤ_[p]) | z.1 • z.2 - z.2 ∈ (C p G n : Set (ℕ → ℤ_[p]))ᶜ} := by
    ext v; simp [K]
  rw [← isClosed_compl_iff, h]
  exact isClosedMap_fst_of_compactSpace _
    ((C_open n).isClosed_compl.preimage
      ((continuous_fst.smul continuous_snd).sub continuous_snd))

lemma exists_fixed (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Nat.Coprime U.index p)
    (U : Subgroup G) (j : ℕ) (v : ℕ → ℤ_[p]) (hv : ∀ u ∈ U, u • v - v ∈ C p G j) :
    ∃ x ∈ Fix (ℕ → ℤ_[p]) U, x - v ∈ C p G j := by
  let F : ℕ → Set (ℕ → ℤ_[p]) := fun n =>
    {x | x - v ∈ (C p G j : Set _)} ∩ ⋂ u ∈ U, {x | u • x - x ∈ (C p G n : Set _)}
  have hcl : ∀ n, IsClosed (C p G n : Set (ℕ → ℤ_[p])) := fun n =>
    AddSubgroup.isClosed_of_isOpen _ (C_open n)
  have hFc : ∀ n, IsClosed (F n) := fun n =>
    ((hcl j).preimage (continuous_id.sub continuous_const)).inter
      (isClosed_biInter fun u _ => (hcl n).preimage
        ((continuous_const_smul u).sub continuous_id))
  have hne : ∀ n, (F n).Nonempty := by
    intro n
    haveI : Finite (G ⧸ K p G n) := Subgroup.quotient_finite_of_isOpen _ (K_open n)
    haveI : (K p G n).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    haveI : Fintype (U ⧸ (K p G n).subgroupOf U) := Fintype.ofFinite _
    have hcop : Nat.Coprime ((K p G n).relIndex U) (p ^ j) :=
      ((hG _ (K_open n)).coprime_dvd_left
        (Subgroup.relIndex_dvd_index_of_normal _ _)).pow_right j
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
    refine ⟨a • T U (K p G n) v, ?_, ?_⟩
    · have h1 := (C p G j).zsmul_mem (T_sub U (K p G n) _ v hv) a
      have h2 := (C p G j).zsmul_mem (C_pow (G := G) j v) b
      have h3 := sub_mem h1 h2
      have h4 : a • (T U (K p G n) v - (K p G n).relIndex U • v) - b • p ^ j • v
          = a • T U (K p G n) v - v := by
        have h5 : a • ((K p G n).relIndex U) • v + b • (p ^ j) • v = v := by
          rw [← natCast_zsmul v ((K p G n).relIndex U), ← natCast_zsmul v (p ^ j), ← mul_smul,
            ← mul_smul, ← add_smul, hab, one_smul]
        rw [smul_sub, sub_sub, h5]
      rw [h4] at h3
      exact h3
    · refine Set.mem_iInter₂.2 fun u hu => ?_
      have h1 := (C p G n).zsmul_mem
        (T_smul_sub U (K p G n) _ (C_smul n) v (fun k hk => hk v) u hu) a
      rw [smul_sub, smul_comm a u] at h1
      exact h1
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n x hx => ⟨hx.1, Set.mem_iInter₂.2 fun u hu =>
      C_anti (Nat.le_succ n) (Set.mem_iInter₂.1 hx.2 u hu)⟩) hne (hFc 0).isCompact hFc
  rw [Set.mem_iInter] at hx
  refine ⟨x, fun u hu => ?_, (hx 0).1⟩
  exact sub_eq_zero.1 (O_inter _ fun n => C_le n (Set.mem_iInter₂.1 (hx n).2 u hu))

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma lin (g : G) (c : ℤ_[p]) (x : ℕ → ℤ_[p]) : g • c • x = c • g • x := by
  have : (fun c : ℤ_[p] => g • c • x) = fun c => c • g • x := by
    refine PadicInt.denseRange_natCast.equalizer
      ((continuous_const_smul g).comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const) ?_
    funext n
    simp only [Function.comp, Nat.cast_smul_eq_nsmul]
    exact smul_comm g n x
  exact congrFun this c

lemma span_closed (s : Set (ℕ → ℤ_[p])) (hs : s.Finite) :
    IsClosed (Submodule.span ℤ_[p] s : Set (ℕ → ℤ_[p])) := by
  haveI := hs.fintype
  have h := Fintype.range_linearCombination ℤ_[p] (fun x : s => (x : ℕ → ℤ_[p]))
  rw [Subtype.range_coe] at h
  rw [← h, LinearMap.coe_range]
  refine (isCompact_range ?_).isClosed
  have hf : (Fintype.linearCombination ℤ_[p] (fun x : s => (x : ℕ → ℤ_[p])) : _ → _) =
      fun c : s → ℤ_[p] => ∑ i : s, c i • (i : ℕ → ℤ_[p]) := by
    funext c; exact Fintype.linearCombination_apply _ _ _
  rw [hf]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

lemma span_top (s : Set (ℕ → ℤ_[p])) (hs : s.Finite) :
    (AddSubgroup.closure s).topologicalClosure = (Submodule.span ℤ_[p] s).toAddSubgroup := by
  apply le_antisymm
  · refine AddSubgroup.topologicalClosure_minimal _ ?_ (span_closed s hs)
    rw [AddSubgroup.closure_le]
    exact Submodule.subset_span
  · intro y hy
    change y ∈ Submodule.span ℤ_[p] s at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx =>
      have hc : IsClosed {c : ℤ_[p] | c • x ∈ (AddSubgroup.closure s).topologicalClosure} :=
        (AddSubgroup.isClosed_topologicalClosure _).preimage (continuous_id.smul continuous_const)
      refine PadicInt.denseRange_natCast.induction_on (p := fun c =>
        c • x ∈ (AddSubgroup.closure s).topologicalClosure) c hc fun n => ?_
      rw [Nat.cast_smul_eq_nsmul]
      exact AddSubgroup.nsmul_mem _ hx n

lemma span_stable (x : ℕ → ℤ_[p]) (g : G) (y : ℕ → ℤ_[p])
    (hy : y ∈ Submodule.span ℤ_[p] (MulAction.orbit G x)) :
    g • y ∈ Submodule.span ℤ_[p] (MulAction.orbit G x) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨h, rfl⟩ := hz
    exact Submodule.subset_span ⟨g * h, mul_smul g h x⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [lin]; exact Submodule.smul_mem _ _ ha

lemma orbit_finite (U : Subgroup G) (hU : IsOpen (U : Set G)) (x : ℕ → ℤ_[p])
    (hx : x ∈ Fix (ℕ → ℤ_[p]) U) : (MulAction.orbit G x).Finite := by
  haveI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hU
  refine (Set.finite_range (fun q : G ⧸ U => q.out • x)).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U g
  exact ⟨(g : G ⧸ U), by simp only [hk, mul_smul, hx _ k.2]⟩

/-- A finitely generated submodule meets the kernel of some truncation trivially. -/
lemma trunc (s : Set (ℕ → ℤ_[p])) (hs : s.Finite) :
    ∃ n : ℕ, ∀ y ∈ Submodule.span ℤ_[p] s, (∀ i < n, y i = 0) → y = 0 := by
  let ι : (ℕ → ℤ_[p]) → (ℕ → ℚ_[p]) := fun y i => (y i : ℚ_[p])
  let S : Submodule ℚ_[p] (ℕ → ℚ_[p]) := Submodule.span ℚ_[p] (ι '' s)
  haveI : FiniteDimensional ℚ_[p] S := FiniteDimensional.span_of_finite _ (hs.image _)
  have hS : ∀ y ∈ Submodule.span ℤ_[p] s, ι y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => convert S.zero_mem using 1; funext i; simp [ι]
    | add a b _ _ ha hb => convert S.add_mem ha hb using 1; funext i; simp [ι]
    | smul c a _ ha => convert S.smul_mem (c : ℚ_[p]) ha using 1; funext i; simp [ι]
  let f : ℕ →o (Submodule ℚ_[p] S)ᵒᵈ :=
    { toFun := fun n => OrderDual.toDual
        { carrier := {y | ∀ i < n, (y : ℕ → ℚ_[p]) i = 0}
          zero_mem' := by intro i _; rfl
          add_mem' := by
            intro a b ha hb i hi
            simp [ha i hi, hb i hi]
          smul_mem' := by
            intro c a ha i hi
            simp [ha i hi] }
      monotone' := by
        intro m n hmn y hy i hi
        exact hy i (hi.trans_le hmn) }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨n, fun y hy h0 => ?_⟩
  have h1 : ∀ m, n ≤ m → ∀ i < m, ι y i = 0 := by
    intro m hm
    have h2 : (⟨ι y, hS y hy⟩ : S) ∈ OrderDual.ofDual (f n) := by
      intro i hi
      simp [ι, h0 i hi]
    rw [hn m hm] at h2
    exact h2
  funext i
  have := h1 (max n (i + 1)) (le_max_left _ _) i (by omega)
  simpa [ι] using this

end Main

end OMA.P_mo_169196_c2

open OMA.S_mo_169196_c2 OMA.P_mo_169196_c2

theorem OMA.solution : type_of% @OMA.S_mo_169196_c2.main := by
  intro p _ G _ _ _ _ _ _ _ _ _ hG
  -- some open normal subgroup has a nonzero fixed vector
  have key1 : ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧
      ∃ x ∈ Fix (ℕ → ℤ_[p]) U, x ≠ 0 := by
    have h1 : (fun _ => 1 : ℕ → ℤ_[p]) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have h2 : ∃ j, (fun _ => 1 : ℕ → ℤ_[p]) ∉ C p G j := by
      by_contra h
      push Not at h
      exact h1 (O_inter _ fun n => C_le n (h n))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨x, hx, hxv⟩ := exists_fixed hG (K p G j) j (fun _ => 1) (fun u hu => hu _)
    refine ⟨K p G j, inferInstance, K_open j, x, hx, ?_⟩
    rintro rfl
    apply hj
    have := neg_mem hxv
    simpa using this
  obtain ⟨U, hUn, hUo, x, hxU, hx0⟩ := key1
  have hfin := orbit_finite U hUo x hxU
  have hxs : x ∈ Submodule.span ℤ_[p] (MulAction.orbit G x) :=
    Submodule.subset_span (MulAction.mem_orbit_self x)
  have hWG : IsClosedGSubmodule G (Submodule.span ℤ_[p] (MulAction.orbit G x)).toAddSubgroup :=
    ⟨span_closed _ hfin, fun g y hy => span_stable x g y hy⟩
  have hW0 : (Submodule.span ℤ_[p] (MulAction.orbit G x)).toAddSubgroup ≠ ⊥ := by
    intro h
    have : x ∈ (Submodule.span ℤ_[p] (MulAction.orbit G x)).toAddSubgroup := hxs
    rw [h] at this
    exact hx0 (AddSubgroup.mem_bot.1 this)
  refine ⟨⟨_, hWG, hW0, ?_, hfin.toFinset, ?_⟩, ?_⟩
  · intro h
    have h1 : Submodule.span ℤ_[p] (MulAction.orbit G x) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have : y ∈ (Submodule.span ℤ_[p] (MulAction.orbit G x)).toAddSubgroup := by
        rw [h]; trivial
      exact this
    haveI : Module.Finite ℤ_[p] (ℕ → ℤ_[p]) := ⟨⟨hfin.toFinset, by simpa using h1⟩⟩
    exact not_noeth (p := p) inferInstance
  · rw [Set.Finite.coe_toFinset]
    exact span_top _ hfin
  by_cases hU : Fix (ℕ → ℤ_[p]) U = ⊤
  · -- the action factors through a finite quotient
    obtain ⟨n, hn⟩ := trunc _ hfin
    haveI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hUo
    let B : AddSubgroup (ℕ → ℤ_[p]) :=
      { carrier := {v | ∀ g : G, ∀ i < n, (g • v) i = 0}
        zero_mem' := by intro g i _; rw [smul_zero]; rfl
        add_mem' := by
          intro a b ha hb g i hi
          rw [smul_add, Pi.add_apply, ha g i hi, hb g i hi, add_zero]
        neg_mem' := by
          intro a ha g i hi
          rw [smul_neg, Pi.neg_apply, ha g i hi, neg_zero] }
    refine ⟨_, B, hWG, ⟨?_, ?_⟩, hW0, ?_, ?_⟩
    · have : (B : Set (ℕ → ℤ_[p])) = ⋂ g : G, ⋂ i, ⋂ _ : i < n, {v | (g • v) i = 0} := by
        ext v; simp [B]
      rw [this]
      exact isClosed_iInter fun g => isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply i).comp (continuous_const_smul g)) continuous_const
    · intro g v hv h i hi
      rw [← mul_smul]
      exact hv _ i hi
    · intro hB
      let L : (ℕ → ℤ_[p]) →ₗ[ℤ_[p]] ((G ⧸ U) → Fin n → ℤ_[p]) :=
        { toFun := fun v q i => (q.out • v) i
          map_add' := by intro a b; funext q i; simp [smul_add]
          map_smul' := by intro c a; funext q i; simp [lin] }
      have hL : Function.Injective L := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have : v ∈ B := by
          intro g i hi
          obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U g
          have h1 : ((g : G ⧸ U).out • v) i = 0 := congrFun (congrFun hv (g : G ⧸ U)) ⟨i, hi⟩
          have h2 : v ∈ Fix (ℕ → ℤ_[p]) U := by rw [hU]; trivial
          rwa [hk, mul_smul, h2 _ k.2] at h1
        rw [hB] at this
        exact AddSubgroup.mem_bot.1 this
      exact not_noeth (p := p) (isNoetherian_of_injective L hL)
    · rw [eq_bot_iff]
      rintro v ⟨hv1, hv2⟩
      refine AddSubgroup.mem_bot.2 (hn v hv1 fun i hi => ?_)
      simpa using hv2 1 i hi
  · -- a smaller open normal subgroup has more fixed points
    have key2 : ∃ U' : Subgroup G, U'.Normal ∧ IsOpen (U' : Set G) ∧ U' ≤ U ∧
        ∃ v ∈ Fix (ℕ → ℤ_[p]) U', v ∉ Fix (ℕ → ℤ_[p]) U := by
      by_contra hcon
      push Not at hcon
      apply hU
      rw [eq_top_iff]
      intro v _ u hu
      rw [← sub_eq_zero]
      refine O_inter _ fun j => C_le (G := G) j ?_
      obtain ⟨y, hy, hyv⟩ := exists_fixed hG (K p G j) j v (fun u hu => hu _)
      have hy' := hcon (K p G j ⊓ U) inferInstance ((K_open j).inter hUo) inf_le_right y
        (fun u hu => hy u hu.1)
      have h1 := sub_mem hyv (C_smul j u _ hyv)
      rw [smul_sub, hy' u hu] at h1
      simpa using h1
    obtain ⟨U', hU'n, hU'o, hle, v, hvU', hvU⟩ := key2
    haveI : Finite (G ⧸ U') := Subgroup.quotient_finite_of_isOpen _ hU'o
    haveI : U'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    haveI : Fintype (U ⧸ U'.subgroupOf U) := Fintype.ofFinite _
    have hm : U'.relIndex U ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have Tadd : ∀ a b : ℕ → ℤ_[p], T U U' (a + b) = T U U' a + T U U' b := by
      intro a b; simp [T, smul_add, Finset.sum_add_distrib]
    have Tneg : ∀ a : ℕ → ℤ_[p], T U U' (-a) = - T U U' a := by
      intro a; simp [T]
    let B : AddSubgroup (ℕ → ℤ_[p]) :=
      { carrier := {w | w ∈ Fix (ℕ → ℤ_[p]) U' ∧ ∀ g : G, T U U' (g • w) = 0}
        zero_mem' := ⟨zero_mem _, by intro g; simp [T]⟩
        add_mem' := by
          intro a b ha hb
          refine ⟨add_mem ha.1 hb.1, fun g => ?_⟩
          rw [smul_add, Tadd, ha.2 g, hb.2 g, add_zero]
        neg_mem' := by
          intro a ha
          refine ⟨neg_mem ha.1, fun g => ?_⟩
          rw [smul_neg, Tneg, ha.2 g, neg_zero] }
    refine ⟨Fix (ℕ → ℤ_[p]) U, B, ⟨Fix_closed U, fun g y hy => Fix_smul U g y hy⟩, ⟨?_, ?_⟩,
      ?_, ?_, ?_⟩
    · have : (B : Set (ℕ → ℤ_[p])) = (Fix (ℕ → ℤ_[p]) U' : Set _) ∩
          ⋂ g : G, {w | T U U' (g • w) = 0} := by
        ext v; simp [B]
      rw [this]
      refine (Fix_closed U').inter (isClosed_iInter fun g => isClosed_eq ?_ continuous_const)
      unfold T
      exact continuous_finset_sum _ fun q _ =>
        (continuous_const_smul _).comp (continuous_const_smul g)
    · intro g w hw
      refine ⟨Fix_smul U' g w hw.1, fun h => ?_⟩
      rw [← mul_smul]
      exact hw.2 _
    · intro h
      rw [h] at hxU
      exact hx0 (AddSubgroup.mem_bot.1 hxU)
    · intro hB
      have hb : (∑ q : U ⧸ U'.subgroupOf U, (v - ((q.out : U) : G) • v)) ∈ B := by
        refine sum_mem fun q _ => ⟨sub_mem hvU' (Fix_smul U' _ v hvU'), fun g => ?_⟩
        have h1 := T_right U U' (g • v) (Fix_smul U' g v hvU') (g * ((q.out : U) : G) * g⁻¹)
          (hUn.conj_mem _ q.out.2 g)
        have h2 : (g * ((q.out : U) : G) * g⁻¹) • g • v = g • ((q.out : U) : G) • v := by
          simp [← mul_smul, mul_assoc]
        rw [h2] at h1
        rw [smul_sub, sub_eq_add_neg, Tadd, Tneg, h1, add_neg_cancel]
      rw [hB, AddSubgroup.mem_bot, Finset.sum_sub_distrib] at hb
      have h3 : (∑ _q : U ⧸ U'.subgroupOf U, v) = (U'.relIndex U) • v := by
        simp [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
      rw [h3, sub_eq_zero] at hb
      apply hvU
      intro u hu
      have h4 := T_smul_sub U U' (⊥ : AddSubgroup (ℕ → ℤ_[p]))
        (by intro g y hy; rw [AddSubgroup.mem_bot] at hy ⊢; rw [hy, smul_zero]) v
        (fun k hk => by rw [hvU' k hk, sub_self]; exact zero_mem _) u hu
      rw [AddSubgroup.mem_bot, sub_eq_zero] at h4
      change _ = T U U' v at hb
      rw [← hb, smul_comm] at h4
      exact smul_right_injective _ hm h4
    · rw [eq_bot_iff]
      rintro w ⟨hw1, hw2⟩
      have h1 := T_sub U U' (⊥ : AddSubgroup (ℕ → ℤ_[p])) w
        (fun u hu => by rw [hw1 u hu, sub_self]; exact zero_mem _)
      have h2 := hw2.2 1
      rw [one_smul] at h2
      rw [h2, zero_sub, AddSubgroup.mem_bot, neg_eq_zero] at h1
      exact AddSubgroup.mem_bot.2 ((smul_eq_zero.1 h1).resolve_left hm)
