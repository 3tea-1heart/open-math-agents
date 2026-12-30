import OMAStatements.S_mo_217937_c2

namespace OMA.P_mo_217937_c2

open OMA.S_mo_217937_c2 Representation Topology
open scoped TensorProduct Pointwise

universe u v w x

section Alg

variable {F : Type u} [Field F] {G : Type w} [Group G]
  {V : Type v} [AddCommGroup V] [Module F V] {W : Type v} [AddCommGroup W] [Module F W]
  {E : Type x} [Field E] [Algebra F E]

/-- contraction by a functional on `E` -/
noncomputable def ctr (l : E →ₗ[F] F) (M : Type*) [AddCommGroup M] [Module F M] :
    E ⊗[F] M →ₗ[F] M :=
  (TensorProduct.lid F M).toLinearMap ∘ₗ l.rTensor M

theorem ctr_tmul (l : E →ₗ[F] F) (M : Type*) [AddCommGroup M] [Module F M] (e : E) (m : M) :
    ctr l M (e ⊗ₜ m) = l e • m := by simp [ctr]

theorem ctr_nat (l : E →ₗ[F] F) (ρ : Representation F G V) (σ : Representation F G W)
    (z : E ⊗[F] IntertwiningMap ρ σ) (v : V) :
    ctr l W (naturalMap E ρ σ z (1 ⊗ₜ v)) = (ctr l (IntertwiningMap ρ σ) z) v := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul e f =>
    have : naturalMap E ρ σ (e ⊗ₜ f) (1 ⊗ₜ v) = e ⊗ₜ f v := by
      change e • ((1 : E) ⊗ₜ[F] f v) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, ctr_tmul, ctr_tmul]
    rfl
  | add y z hy hz =>
    have : naturalMap E ρ σ (y + z) (1 ⊗ₜ v)
      = naturalMap E ρ σ y (1 ⊗ₜ v) + naturalMap E ρ σ z (1 ⊗ₜ v) := by
      rw [map_add]; rfl
    rw [this, map_add, hy, hz, map_add]; rfl

theorem eq_zero_of_ctr {ι : Type*} (b : Module.Basis ι F E) (M : Type*) [AddCommGroup M]
    [Module F M] (z : E ⊗[F] M) (h : ∀ i, ctr (b.coord i) M z = 0) : z = 0 := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := M) b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero]
  exact h i

theorem nat_inj (ρ : Representation F G V) (σ : Representation F G W) :
    Function.Injective (naturalMap E ρ σ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply eq_zero_of_ctr (Module.Basis.ofVectorSpace F E)
  intro i
  apply IntertwiningMap.ext
  ext v
  have := ctr_nat ((Module.Basis.ofVectorSpace F E).coord i) ρ σ z v
  rw [hz] at this
  rw [IntertwiningMap.toLinearMap_apply, ← this]
  change ctr _ W 0 = 0
  simp

theorem ctr_equiv (l : E →ₗ[F] F) (σ : Representation F G W) (g : G) (y : E ⊗[F] W) :
    ctr l W (extend E σ g y) = σ g (ctr l W y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul e f =>
    change ctr l W (e ⊗ₜ σ g f) = _
    rw [ctr_tmul, ctr_tmul, map_smul]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- components of an equivariant map -/
noncomputable def comp (l : E →ₗ[F] F) (ρ : Representation F G V) (σ : Representation F G W)
    (h : IntertwiningMap (extend E ρ) (extend E σ)) : IntertwiningMap ρ σ where
  toLinearMap := ctr l W ∘ₗ h.toLinearMap.restrictScalars F ∘ₗ TensorProduct.mk F E V 1
  isIntertwining' g := by
    ext v
    change ctr l W (h (extend E ρ g (1 ⊗ₜ v))) = σ g (ctr l W (h (1 ⊗ₜ v)))
    rw [h.isIntertwining, ctr_equiv]

theorem nat_surj {ι : Type*} (b : Module.Basis ι F E)
    (ρ : Representation F G V) (σ : Representation F G W)
    (h : IntertwiningMap (extend E ρ) (extend E σ)) (S : Finset ι)
    (hS : ∀ i ∉ S, comp (b.coord i) ρ σ h = 0) : ∃ z, naturalMap E ρ σ z = h := by
  classical
  refine ⟨∑ i ∈ S, b i ⊗ₜ comp (b.coord i) ρ σ h, ?_⟩
  have key : ∀ v : V, naturalMap E ρ σ (∑ i ∈ S, b i ⊗ₜ comp (b.coord i) ρ σ h) (1 ⊗ₜ v)
      = h (1 ⊗ₜ v) := by
    intro v
    rw [← sub_eq_zero]
    apply eq_zero_of_ctr b
    intro j
    rw [map_sub, ctr_nat, map_sum]
    simp only [ctr_tmul, Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [sub_eq_zero]
    change _ = comp (b.coord j) ρ σ h v
    congr 1
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Finsupp.single_apply, hij]
      · intro h; exact absurd hj h
    · rw [hS j hj]
      apply Finset.sum_eq_zero
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [Finsupp.single_apply, this]
  apply IntertwiningMap.ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro e v
  have e1 : (e ⊗ₜ[F] v : E ⊗[F] V) = e • (1 ⊗ₜ[F] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e1, map_smul, map_smul]
  congr 1
  exact key v

theorem part_fin [FiniteDimensional F E] (ρ : Representation F G V) (σ : Representation F G W) :
    Function.Bijective (naturalMap E ρ σ) :=
  ⟨nat_inj ρ σ, fun h => nat_surj (Module.finBasis F E) ρ σ h Finset.univ (by simp)⟩

theorem part_gen (ρ : Representation F G V) (σ : Representation F G W) (K : Subgroup G)
    [FiniteDimensional F (fixed ρ K)]
    (hK : Submodule.span F {x : V | ∃ g : G, ∃ v ∈ fixed ρ K, x = ρ g v} = ⊤) :
    Function.Bijective (naturalMap E ρ σ) := by
  classical
  refine ⟨nat_inj ρ σ, fun h => ?_⟩
  let b := Module.Basis.ofVectorSpace F E
  obtain ⟨T, hT⟩ : (fixed ρ K).FG := Module.Finite.iff_fg.mp inferInstance
  refine nat_surj b ρ σ h (T.biUnion fun t =>
    (TensorProduct.equivFinsuppOfBasisLeft (N := W) b (h (1 ⊗ₜ t))).support) ?_
  intro i hi
  have h1 : ∀ t ∈ T, comp (b.coord i) ρ σ h t = 0 := by
    intro t ht
    by_contra hne
    apply hi
    rw [Finset.mem_biUnion]
    refine ⟨t, ht, ?_⟩
    rw [Finsupp.mem_support_iff, TensorProduct.equivFinsuppOfBasisLeft_apply]
    exact hne
  have h2 : fixed ρ K ≤ LinearMap.ker (comp (b.coord i) ρ σ h).toLinearMap := by
    rw [← hT, Submodule.span_le]
    intro t ht
    exact h1 t ht
  have h3 : (⊤ : Submodule F V) ≤ LinearMap.ker (comp (b.coord i) ρ σ h).toLinearMap := by
    rw [← hK, Submodule.span_le]
    rintro _ ⟨g, v, hv, rfl⟩
    change comp (b.coord i) ρ σ h (ρ g v) = 0
    rw [IntertwiningMap.isIntertwining]
    have : comp (b.coord i) ρ σ h v = 0 := h2 hv
    rw [this, map_zero]
  apply IntertwiningMap.ext
  ext v
  exact h3 (Submodule.mem_top (x := v))

end Alg

section Top

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_cos [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  obtain ⟨W, hW, h1W, hWC⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim (H := G)).mem_nhds_iff.mp hC
  have hWc : IsCompact W := hCc.of_isClosed_subset hW.1 hWC
  obtain ⟨T, hT, hWT⟩ := compact_open_separated_mul_right hWc hW.2 subset_rfl
  let K : Subgroup G :=
    { carrier := {g | ∀ x, x * g ∈ W ↔ x ∈ W}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        rw [← mul_assoc, hb, ha]
      inv_mem' := by
        intro a ha x
        rw [← ha (x * a⁻¹), inv_mul_cancel_right] }
  have hKo : IsOpen (K : Set G) := by
    apply K.isOpen_of_mem_nhds (g := 1)
    filter_upwards [hT, inv_mem_nhds_one G hT] with g hg hg' x
    constructor
    · intro h
      have := hWT (Set.mul_mem_mul h hg')
      simpa using this
    · intro h
      exact hWT (Set.mul_mem_mul h hg)
  have hKW : (K : Set G) ⊆ W := by
    intro g hg
    have := (hg 1).2 h1W
    simpa using this
  exact ⟨K, hKo, hWc.of_isClosed_subset (K.isClosed_of_isOpen hKo) hKW,
    hKW.trans (hWC.trans hCU)⟩

/-- decreasing finite intersections -/
def dec (H : ℕ → Subgroup G) : ℕ → Subgroup G
  | 0 => H 0
  | m + 1 => dec H m ⊓ H (m + 1)

theorem exists_seq [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [FirstCountableTopology G] :
    ∃ K : ℕ → Subgroup G, (∀ n, IsOpen (K n : Set G)) ∧ (∀ n, IsCompact (K n : Set G)) ∧
      Antitone K ∧ ∀ U ∈ 𝓝 (1 : G), ∃ n, (K n : Set G) ⊆ U := by
  obtain ⟨B, hB⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose H Ho Hc HB using fun n => exists_cos (B n) (hB.1.mem_of_mem trivial)
  obtain ⟨K, hKd⟩ : ∃ K, K = dec H := ⟨_, rfl⟩
  have K0 : K 0 = H 0 := by rw [hKd]; rfl
  have K1 : ∀ m, K (m + 1) = K m ⊓ H (m + 1) := fun _ => by rw [hKd]; rfl
  have hKH : ∀ n, K n ≤ H n := by
    intro n
    cases n with
    | zero => exact K0.le
    | succ m => rw [K1]; exact inf_le_right
  have hKo : ∀ n, IsOpen (K n : Set G) := by
    intro n
    induction n with
    | zero => rw [K0]; exact Ho 0
    | succ m ih => rw [K1, Subgroup.coe_inf]; exact ih.inter (Ho _)
  refine ⟨K, hKo, ?_, ?_, ?_⟩
  · intro n
    exact (Hc n).of_isClosed_subset ((K n).isClosed_of_isOpen (hKo n)) (fun x hx => hKH n hx)
  · refine antitone_nat_of_succ_le (f := K) ?_
    intro n
    rw [K1]; exact inf_le_left
  · intro U hU
    obtain ⟨n, -, hn⟩ := hB.1.mem_iff.mp hU
    exact ⟨n, fun x hx => hn (HB n (hKH n hx))⟩

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

theorem average [CharZero F] (ρ : Representation F G V) (hρ : IsSmooth ρ) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (S : Submodule F V) (v : V) (hv : ∀ k ∈ K, ρ k v - v ∈ S) :
    ∃ v' ∈ fixed ρ K, v' - v ∈ S := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → V := fun k => ρ (k : G) v
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro k
    obtain ⟨H, hH, hvH⟩ := hρ v
    refine ⟨(fun x : K => ((k : G)⁻¹ * (x : G))) ⁻¹' (H : Set G), hH.preimage (by fun_prop),
      by simp, ?_⟩
    intro x hx
    have h1 : ρ ((k : G)⁻¹ * (x : G)) v = v := hvH _ hx
    change ρ (x : G) v = ρ (k : G) v
    conv_rhs => rw [← h1]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hfin := hf.range_finite
  let O := hfin.toFinset
  have hO : ∀ y, y ∈ O ↔ ∃ k : K, ρ (k : G) v = y := by
    intro y; simp [O, f]
  have hne : (O.card : F) ≠ 0 := by
    have : v ∈ O := (hO v).2 ⟨1, by simp⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨v, this⟩).ne'
  refine ⟨(O.card : F)⁻¹ • ∑ y ∈ O, y, ?_, ?_⟩
  · intro k hk
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_nbij' (fun y => ρ k y) (fun y => ρ k⁻¹ y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨x, rfl⟩ := (hO y).1 hy
      exact (hO _).2 ⟨⟨k, hk⟩ * x, by simp⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := (hO y).1 hy
      exact (hO _).2 ⟨⟨k, hk⟩⁻¹ * x, by simp⟩
    · intro y _; simp
    · intro y _; simp
    · intro y _; rfl
  · have : (O.card : F)⁻¹ • ∑ y ∈ O, y - v = (O.card : F)⁻¹ • ∑ y ∈ O, (y - v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul F,
        smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [this]
    apply S.smul_mem
    apply S.sum_mem
    intro y hy
    obtain ⟨x, rfl⟩ := (hO y).1 hy
    exact hv x x.2

end Top

section Conv

variable {F : Type u} [Field F] {G : Type w} [Group G]
  {V : Type v} [AddCommGroup V] [Module F V]

/-- the subrepresentation generated by the `K`-fixed vectors -/
def gen (ρ : Representation F G V) (K : Subgroup G) : Submodule F V :=
  Submodule.span F {x : V | ∃ g : G, ∃ v ∈ fixed ρ K, x = ρ g v}

theorem gen_stable (ρ : Representation F G V) (K : Subgroup G) (h : G) :
    gen ρ K ≤ (gen ρ K).comap (ρ h) := by
  rw [gen, Submodule.span_le]
  rintro _ ⟨g, v, hv, rfl⟩
  exact Submodule.subset_span ⟨h * g, v, hv, by simp⟩

theorem fixed_le_gen (ρ : Representation F G V) (K : Subgroup G) : fixed ρ K ≤ gen ρ K :=
  fun v hv => Submodule.subset_span ⟨1, v, hv, by simp⟩

theorem fixed_anti (ρ : Representation F G V) {K L : Subgroup G} (h : K ≤ L) :
    fixed ρ L ≤ fixed ρ K := fun _ hv k hk => hv k (h hk)

theorem gen_anti (ρ : Representation F G V) {K L : Subgroup G} (h : K ≤ L) :
    gen ρ L ≤ gen ρ K := by
  apply Submodule.span_mono
  rintro _ ⟨g, v, hv, rfl⟩
  exact ⟨g, v, fixed_anti ρ h hv, rfl⟩

/-- the direct sum of the quotients -/
abbrev Q (ρ : Representation F G V) (K : ℕ → Subgroup G) : Type v :=
  Π₀ n, V ⧸ gen ρ (K n)

theorem sne {β : ℕ → Type*} [∀ i, Zero (β i)] {i j : ℕ} {b : β i} (h : ¬ i = j) :
    (DFinsupp.single i b : Π₀ i, β i) j = 0 := DFinsupp.single_eq_of_ne (fun e => h e.symm)

noncomputable def qrep (ρ : Representation F G V) (K : ℕ → Subgroup G) :
    Representation F G (Q ρ K) where
  toFun g := DFinsupp.mapRange.linearMap
    (fun n => (gen ρ (K n)).mapQ (gen ρ (K n)) (ρ g) (gen_stable ρ (K n) g))
  map_one' := by
    ext n v m
    by_cases h : n = m
    · subst h; simp
    · simp [sne h]
  map_mul' g h := by
    ext n v m
    by_cases h : n = m
    · subst h; simp
    · simp [sne h]

theorem qrep_apply (ρ : Representation F G V) (K : ℕ → Subgroup G) (g : G) (y : Q ρ K) (n : ℕ) :
    qrep ρ K g y n = (gen ρ (K n)).mapQ (gen ρ (K n)) (ρ g) (gen_stable ρ (K n) g) (y n) := rfl

theorem qrep_single (ρ : Representation F G V) (K : ℕ → Subgroup G) (g : G) (n : ℕ) (v : V) :
    qrep ρ K g (DFinsupp.single n (Submodule.Quotient.mk v)) =
      DFinsupp.single n (Submodule.Quotient.mk (ρ g v)) := by
  ext m
  rw [qrep_apply]
  by_cases h : n = m
  · subst h; simp
  · simp [sne h]

/-- the map from `V` to the direct sum of the quotients -/
noncomputable def phi (ρ : Representation F G V) (K : ℕ → Subgroup G)
    (N : V → ℕ) (hN : ∀ v, ∀ n, N v ≤ n → v ∈ gen ρ (K n)) : IntertwiningMap ρ (qrep ρ K) where
  toFun v := ⟨fun n => Submodule.Quotient.mk v, Trunc.mk ⟨Multiset.range (N v), fun n => by
    by_cases h : n < N v
    · left; simpa using h
    · right; exact (Submodule.Quotient.mk_eq_zero _).2 (hN v n (not_lt.mp h))⟩⟩
  map_add' a b := by ext n; rfl
  map_smul' a b := by ext n; rfl
  isIntertwining' g := by ext v n; rfl

theorem phi_apply (ρ : Representation F G V) (K : ℕ → Subgroup G)
    (N : V → ℕ) (hN : ∀ v, ∀ n, N v ≤ n → v ∈ gen ρ (K n)) (v : V) (n : ℕ) :
    phi ρ K N hN v n = Submodule.Quotient.mk v := rfl

theorem qrep_adm [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : Representation F G V) (hρ : IsSmoothAdmissible ρ)
    (K : ℕ → Subgroup G) (hKa : Antitone K)
    (N : V → ℕ) (hN : ∀ v, ∀ n, N v ≤ n → v ∈ gen ρ (K n)) :
    IsSmoothAdmissible (qrep ρ K) := by
  classical
  constructor
  · intro y
    induction y using DFinsupp.induction with
    | h0 => exact ⟨⊤, isOpen_univ, Submodule.zero_mem _⟩
    | ha n b f _ _ ih =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨H, hH, hv⟩ := hρ.1 v
      obtain ⟨L, hL, hf⟩ := ih
      refine ⟨H ⊓ L, by rw [Subgroup.coe_inf]; exact hH.inter hL, ?_⟩
      apply Submodule.add_mem
      · intro k hk
        rw [qrep_single, hv k hk.1]
      · exact fixed_anti _ inf_le_right hf
  · intro L hLo hLc
    have := hρ.2 L hLo hLc
    obtain ⟨T, hT⟩ : (fixed ρ L).FG := Module.Finite.iff_fg.mp inferInstance
    let M := T.sup N
    have hM : ∀ n, M ≤ n → fixed ρ L ≤ gen ρ (K n) := by
      intro n hn
      rw [← hT, Submodule.span_le]
      intro t ht
      exact hN t n ((Finset.le_sup (f := N) ht).trans hn)
    let i : (n : ℕ) → V →ₗ[F] Q ρ K := fun n =>
      DFinsupp.lsingle (M := fun n => V ⧸ gen ρ (K n)) n ∘ₗ (gen ρ (K n)).mkQ
    have hle : fixed (qrep ρ K) L ≤ (Finset.range M).sup fun n => (fixed ρ L).map (i n) := by
      intro y hy
      have hcomp : ∀ n, ∃ v ∈ fixed ρ L, Submodule.Quotient.mk v = y n := by
        intro n
        obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (y n)
        obtain ⟨v', h1, h2⟩ := average ρ hρ.1 L hLc (gen ρ (K n)) v (by
          intro k hk
          have := DFunLike.congr_fun (hy k hk) n
          rw [qrep_apply, ← hv] at this
          exact (Submodule.Quotient.eq _).1 this)
        exact ⟨v', h1, by rw [← hv]; exact (Submodule.Quotient.eq _).2 h2⟩
      have hy0 : ∀ n, n ∉ Finset.range M → y n = 0 := by
        intro n hn
        obtain ⟨v, hv, hvy⟩ := hcomp n
        rw [← hvy]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hM n (by simpa using hn) hv)
      have hsum : y = ∑ n ∈ Finset.range M, DFinsupp.single n (y n) := by
        ext m
        rw [DFinsupp.finsetSum_apply]
        by_cases hm : m ∈ Finset.range M
        · rw [Finset.sum_eq_single m]
          · simp
          · intro a _ ha; exact sne ha
          · intro h; exact absurd hm h
        · rw [hy0 m hm, Finset.sum_eq_zero]
          intro a ha
          exact sne (fun h => hm (h ▸ ha))
      rw [hsum]
      apply Submodule.sum_mem
      intro n hn
      obtain ⟨v, hv, hvy⟩ := hcomp n
      apply (Finset.le_sup (f := fun n => (fixed ρ L).map (i n)) hn)
      exact ⟨v, hv, by rw [← hvy]; rfl⟩
    have hfd : FiniteDimensional F
        ((Finset.range M).sup fun n => (fixed ρ L).map (i n) : Submodule F (Q ρ K)) := by
      apply Submodule.finiteDimensional_finset_sup
    exact Submodule.finiteDimensional_of_le hle

variable {E : Type x} [Field E] [Algebra F E]

theorem not_surj (ρ : Representation F G V) (K : ℕ → Subgroup G)
    (N : V → ℕ) (hN : ∀ v, ∀ n, N v ≤ n → v ∈ gen ρ (K n)) (hE : ¬ FiniteDimensional F E)
    (hs : Function.Surjective (naturalMap E ρ (qrep ρ K))) : ∃ n, gen ρ (K n) = ⊤ := by
  classical
  let b := Module.Basis.ofVectorSpace F E
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex F E) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hE (Module.Finite.of_basis b)
  let em := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex F E)
  let θ : Q ρ K →ₗ[F] E ⊗[F] Q ρ K := DFinsupp.lsum ℕ fun n =>
    TensorProduct.mk F E (Q ρ K) (b (em n)) ∘ₗ DFinsupp.lsingle (M := fun n => V ⧸ gen ρ (K n)) n
  have θs : ∀ n a, θ (DFinsupp.single n a) = b (em n) ⊗ₜ DFinsupp.single n a := by
    intro n a; simp [θ]
  have θe : ∀ g y, θ (qrep ρ K g y) = extend E (qrep ρ K) g (θ y) := by
    intro g y
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha n a f _ _ ih =>
      rw [map_add, map_add, ih, map_add, map_add]
      congr 1
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [qrep_single, θs, θs, ← qrep_single]
      rfl
  have θc : ∀ n y, ctr (b.coord (em n)) (Q ρ K) (θ y) = DFinsupp.single n (y n) := by
    intro n y
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha m a f _ _ ih =>
      rw [map_add, map_add, ih, θs, ctr_tmul, DFinsupp.add_apply, DFinsupp.single_add]
      congr 1
      by_cases h : m = n
      · subst h; simp
      · simp [sne h, Finsupp.single_apply, h]
  let ψ : IntertwiningMap (extend E ρ) (extend E (qrep ρ K)) :=
    { toLinearMap := LinearMap.liftBaseChange E (θ ∘ₗ (phi ρ K N hN).toLinearMap)
      isIntertwining' := by
        intro g
        apply TensorProduct.AlgebraTensorModule.ext
        intro e v
        change LinearMap.liftBaseChange E _ (e ⊗ₜ ρ g v) =
          extend E (qrep ρ K) g (LinearMap.liftBaseChange E _ (e ⊗ₜ v))
        rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, map_smul]
        congr 1
        change θ (phi ρ K N hN (ρ g v)) = extend E (qrep ρ K) g (θ (phi ρ K N hN v))
        rw [IntertwiningMap.isIntertwining, θe] }
  have ψ1 : ∀ v, ψ (1 ⊗ₜ v) = θ (phi ρ K N hN v) := by
    intro v
    change LinearMap.liftBaseChange E _ (1 ⊗ₜ v) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  obtain ⟨z, hz⟩ := hs ψ
  let s := (TensorProduct.equivFinsuppOfBasisLeft b z).support
  obtain ⟨n, hn⟩ : ∃ n, em n ∉ s := by
    by_contra h
    push Not at h
    exact (Set.infinite_range_of_injective em.injective)
      (s.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact h n))
  have hc : ctr (b.coord (em n)) (IntertwiningMap ρ (qrep ρ K)) z = 0 := by
    have := Finsupp.notMem_support_iff.mp hn
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply] at this
    exact this
  refine ⟨n, ?_⟩
  rw [eq_top_iff]
  intro v _
  have h1 := ctr_nat (b.coord (em n)) ρ (qrep ρ K) z v
  rw [hz, ψ1, θc, hc, phi_apply] at h1
  have h2 := DFunLike.congr_fun h1 n
  rw [DFinsupp.single_eq_same] at h2
  exact (Submodule.Quotient.mk_eq_zero _).1 h2

end Conv

end OMA.P_mo_217937_c2

open OMA.S_mo_217937_c2 OMA.P_mo_217937_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_217937_c2.main := by
  intro G _ _ _ _ _ _ F _ E _ _ V _ _ ρ hρ
  have A : (GeneratedByFixed ρ ∨ FiniteDimensional F E) →
      ∀ (W : Type _) [AddCommGroup W] [Module F W] (σ : Representation F G W),
        Function.Bijective (naturalMap E ρ σ) := by
    rintro (⟨K, h1, h2, h3⟩ | h) W _ _ σ
    · have := hρ.2 K h1 h2
      exact part_gen ρ σ K h3
    · exact part_fin ρ σ
  refine ⟨A, fun _ _ => ⟨fun h => ?_, fun h W _ _ σ _ => A h W σ⟩⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨K, Ko, Kc, Ka, Kb⟩ := exists_seq (G := G)
  have hN : ∀ v : V, ∃ N, ∀ n, N ≤ n → v ∈ gen ρ (K n) := by
    intro v
    obtain ⟨H, hH, hv⟩ := hρ.1 v
    obtain ⟨N, hN⟩ := Kb H (hH.mem_nhds H.one_mem)
    exact ⟨N, fun n hn => gen_anti ρ (Ka hn) (fixed_le_gen ρ _ (fixed_anti ρ hN hv))⟩
  choose N hN using hN
  obtain ⟨n, hn⟩ := not_surj ρ K N hN hcon.2 (h _ _ (qrep_adm ρ hρ K Ka N hN)).2
  exact hcon.1 ⟨K n, Ko n, Kc n, hn⟩
