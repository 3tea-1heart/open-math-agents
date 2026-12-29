import OMAReductions.R_mo_233002_R1

-- Reduction mo-233002.R1.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_233002_R1_H1_R1
open scoped ContDiff Manifold

/-- Integral coordinates with polynomial laws and triangular translations. -/
def H1 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [IsMulTorsionFree Γ],
    ∃ (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),
    (∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,
      ∀ x y : Γ, ∀ i, (e (x*y) i : ℚ) = MvPolynomial.eval
        (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧
    (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
      ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧
    ∀ (x : Γ) (i : Fin d) (z : ℤ),
      let y := e (x * e.symm (Pi.single i z))
      (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z

/-- Extension of the laws from the integer grid. No topological condition
on the image or on the quotient is assumed. -/
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.IsNilpotent Γ] (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),
    ((∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,
      ∀ x y : Γ, ∀ i, (e (x*y) i : ℚ) = MvPolynomial.eval
        (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧
    (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
      ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧
    ∀ (x : Γ) (i : Fin d) (z : ℤ),
      let y := e (x * e.symm (Pi.single i z))
      (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z) →
    ∃ op : Group (EuclideanSpace ℝ (Fin d)),
      let N := EuclideanSpace ℝ (Fin d)
      letI : Group N := op
      let grid := fun v : Fin d → ℤ => WithLp.toLp 2 (fun i => (v i : ℝ))
      LieGroup (modelWithCornersSelf ℝ N) ∞ N ∧ Group.IsNilpotent N ∧
      (∀ x y : Γ, grid (e (x*y)) = grid (e x) * grid (e y)) ∧
      ∀ (x : N) (i : Fin d) (z : ℤ),
        let y := x * grid (Pi.single i z)
        (∀ j : Fin d, j < i → y j = x j) ∧ y i = x i + z

/-- Under triangular right multiplication, reduce a coset representative
into the unit cube. Induct on the length of the normalized prefix. -/
lemma cube {d : ℕ} [Group (EuclideanSpace ℝ (Fin d))]
    (L : Subgroup (EuclideanSpace ℝ (Fin d)))
    (step : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (z : ℤ),
      ∃ a ∈ L, (∀ j : Fin d, j < i → (x * a) j = x j) ∧ (x * a) i = x i + z)
    (q : EuclideanSpace ℝ (Fin d) ⧸ L) :
    ∃ x : EuclideanSpace ℝ (Fin d), QuotientGroup.mk x = q ∧
      ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1 := by
  have normalizeFirst : ∀ n : ℕ, n ≤ d →
      ∃ x : EuclideanSpace ℝ (Fin d), QuotientGroup.mk x = q ∧
        ∀ j : Fin d, j.val < n → 0 ≤ x j ∧ x j ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective q
      exact ⟨x,hx,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨x,hx,old⟩ := ih (by omega)
      let i : Fin d := ⟨n,hn⟩
      obtain ⟨a,ha,prev,now⟩ := step x i (-⌊x i⌋)
      refine ⟨x*a,(QuotientGroup.mk_mul_of_mem x ha).trans hx,?_⟩
      intro j hj
      by_cases h : j.val < n
      · rw [prev j h]
        exact old j h
      have ji : j = i := Fin.ext (show j.val = n by omega)
      subst j
      rw [now,Int.cast_neg,← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,hx,b⟩ := normalizeFirst d le_rfl
  exact ⟨x,hx,fun j => b j j.isLt⟩

theorem main : H1 → H2 → OMA.R_mo_233002_R1.H1 := by
  intro coords extend Γ _ _ _ _
  obtain ⟨d,e,h⟩ := coords Γ
  obtain ⟨op,lie,nilp,mul,shift⟩ := extend Γ d e h
  let N := EuclideanSpace ℝ (Fin d)
  let : Group N := op
  let : LieGroup (modelWithCornersSelf ℝ N) ∞ N := lie
  let : IsTopologicalGroup N := topologicalGroup_of_lieGroup (modelWithCornersSelf ℝ N) ∞
  let grid : (Fin d → ℤ) → N := fun v => WithLp.toLp 2 (fun i => (v i : ℝ))
  let f : Γ →* N := MonoidHom.mk' (fun x => grid (e x)) mul
  let E : N ≃ₜ (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have emb : Topology.IsEmbedding grid := by
    have casts : Topology.IsEmbedding (Pi.map (fun _ : Fin d => ((↑) : ℤ → ℝ))) :=
      Topology.IsEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast.1)
    exact E.symm.isEmbedding.comp casts
  refine ⟨d,op,lie,nilp,f,emb.injective.comp e.injective,?_,?_⟩
  · have hd : IsDiscrete (Set.range grid) := emb.isInducing.isDiscrete_range
    apply (isDiscrete_iff_discreteTopology (s := (f.range : Set N))).mp
    exact hd.mono (by rintro _ ⟨x,rfl⟩; exact ⟨e x,rfl⟩)
  · have step : ∀ (x : N) (i : Fin d) (z : ℤ),
        ∃ a ∈ f.range, (∀ j : Fin d, j < i → (x*a) j = x j) ∧ (x*a) i = x i + z := by
      intro x i z
      refine ⟨grid (Pi.single i z), ⟨e.symm (Pi.single i z),?_⟩,shift x i z⟩
      exact congrArg grid (e.apply_symm_apply _)
    have compact : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := isCompact_Icc
    apply isCompact_univ_iff.mp
    apply ((compact.image E.symm.continuous).image
      (QuotientGroup.continuous_mk (N := f.range))).of_isClosed_subset isClosed_univ
    intro q _
    obtain ⟨x,hx,b⟩ := cube f.range step q
    exact ⟨x,⟨E x,⟨fun i => (b i).1,fun i => (b i).2⟩,E.symm_apply_apply _⟩,hx⟩

end OMA.R_mo_233002_R1_H1_R1


-- Step mo-233002.R1.H1.R1.H1: hypothesis H1 of reduction mo-233002.R1.H1.R1
-- Credit: @ebastos


namespace MalcevProof

open Subgroup
open scoped commutatorElement

/-! ### Part 1: Center isolation and torsion-freeness of `Γ ⧸ center Γ` -/

lemma center_isolated {Γ : Type*} [Group Γ] [Group.IsNilpotent Γ]
    (htf : ∀ (u : Γ) (n : ℕ), n ≠ 0 → u ^ n = 1 → u = 1)
    {x : Γ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ Subgroup.center Γ) :
    x ∈ Subgroup.center Γ := by
  have hcomm : ∀ r : ℕ, ∀ g ∈ Subgroup.upperCentralSeries Γ r, g * x = x * g := by
    intro r
    induction r with
    | zero =>
      intro g hg
      rw [Subgroup.upperCentralSeries_zero, mem_bot] at hg
      simp [hg]
    | succ r ih =>
      intro g hg
      set u : Γ := ⁅x, g⁆ with hu_def
      have hu_mem : u ∈ Subgroup.upperCentralSeries Γ r := by
        have hgx : ⁅g, x⁆ ∈ Subgroup.upperCentralSeries Γ r :=
          Subgroup.mem_upperCentralSeries_succ_iff.mp hg x
        have hinv : ⁅g, x⁆⁻¹ = ⁅x, g⁆ := by
          simp [commutatorElement_def, mul_assoc]
        rw [hu_def, ← hinv]
        exact inv_mem hgx
      have hux : u * x = x * u := ih u hu_mem
      have hxum_all : ∀ k : ℕ, x * u ^ k = u ^ k * x := fun k => Commute.pow_right hux.symm k
      have hconj : ∀ m : ℕ, x ^ m * g * (x ^ m)⁻¹ = u ^ m * g := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hxg : x * g * x⁻¹ = u * g := by
            rw [hu_def, commutatorElement_def]; group
          calc x ^ (m + 1) * g * (x ^ (m + 1))⁻¹
              = x * (x ^ m * g * (x ^ m)⁻¹) * x⁻¹ := by rw [pow_succ']; group
            _ = x * (u ^ m * g) * x⁻¹ := by rw [ihm]
            _ = (x * u ^ m * x⁻¹) * (x * g * x⁻¹) := by group
            _ = u ^ m * (u * g) := by rw [hxum_all m, mul_inv_cancel_right, hxg]
            _ = u ^ (m + 1) * g := by rw [pow_succ, mul_assoc]
      have hxn : x ^ n * g * (x ^ n)⁻¹ = g := by
        have h := mem_center_iff.mp hx g
        rw [← h]; group
      have hun : u ^ n = 1 := by
        have h := (hconj n).symm.trans hxn
        exact mul_right_cancel (b := g) (by simpa using h)
      have hu1 : u = 1 := htf u n hn hun
      rw [hu_def, commutatorElement_def] at hu1
      have h1 : x * g * x⁻¹ * g⁻¹ * g * x = 1 * g * x := by rw [hu1]
      simpa [mul_assoc] using h1.symm
  obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent Γ
  rw [mem_center_iff]
  intro g
  exact hcomm c g (hc.symm ▸ mem_top g)

lemma isMulTorsionFree_of_pow_eq_one_aux :
    ∀ (c : ℕ) (Γ : Type) [Group Γ] [Group.IsNilpotent Γ],
      Group.nilpotencyClass Γ ≤ c →
      (∀ (u : Γ) (n : ℕ), n ≠ 0 → u ^ n = 1 → u = 1) →
      IsMulTorsionFree Γ
  | 0, Γ, _, _, hc, _ => by
    have h0 : Group.nilpotencyClass Γ = 0 := Nat.eq_zero_of_le_zero hc
    have : Subsingleton Γ := Group.nilpotencyClass_zero_iff_subsingleton.mp h0
    infer_instance
  | c + 1, Γ, _, _, hc, htf => by
    by_cases hsub : Subsingleton Γ
    · infer_instance
    · have : Nontrivial Γ := not_subsingleton_iff_nontrivial.mp hsub
      have hclass : Group.nilpotencyClass (Γ ⧸ Subgroup.center Γ) ≤ c := by
        have h := Group.nilpotencyClass_eq_quotient_center_plus_one (G := Γ)
        omega
      have hqtf : ∀ (u : Γ ⧸ Subgroup.center Γ) (n : ℕ), n ≠ 0 → u ^ n = 1 → u = 1 := by
        intro u n hn hun
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hun
        rw [QuotientGroup.eq_one_iff]
        exact center_isolated htf hn hun
      have : IsMulTorsionFree (Γ ⧸ Subgroup.center Γ) :=
        isMulTorsionFree_of_pow_eq_one_aux c (Γ ⧸ Subgroup.center Γ) hclass hqtf
      refine ⟨fun {n} hn a b hab => ?_⟩
      dsimp only at hab
      have hq : (QuotientGroup.mk a : Γ ⧸ Subgroup.center Γ) ^ n =
          (QuotientGroup.mk b : Γ ⧸ Subgroup.center Γ) ^ n := by
        rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, hab]
      have hqeq : (QuotientGroup.mk a : Γ ⧸ Subgroup.center Γ) = QuotientGroup.mk b :=
        pow_left_injective hn hq
      have hzmem : a⁻¹ * b ∈ Subgroup.center Γ := QuotientGroup.eq.mp hqeq
      set z := a⁻¹ * b
      have hcomm : Commute a z := mem_center_iff.mp hzmem a
      have hbz : b = a * z := by simp [z]
      have hzn : z ^ n = 1 := by
        rw [hbz, hcomm.mul_pow] at hab
        exact mul_left_cancel (a := a ^ n) (by simpa using hab.symm)
      have hz1 : z = 1 := htf z n hn hzn
      rw [hbz, hz1, mul_one]

lemma quotient_center_isMulTorsionFree (Γ : Type) [Group Γ] [Group.IsNilpotent Γ]
    [IsMulTorsionFree Γ] : IsMulTorsionFree (Γ ⧸ Subgroup.center Γ) := by
  refine isMulTorsionFree_of_pow_eq_one_aux (Group.nilpotencyClass (Γ ⧸ Subgroup.center Γ))
    (Γ ⧸ Subgroup.center Γ) le_rfl ?_
  intro u n hn hun
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hun
  rw [QuotientGroup.eq_one_iff]
  exact center_isolated (fun v m hm hvm => (pow_eq_one_iff_left hm).mp hvm) hn hun

/-! ### Part 2: Every subgroup of a f.g. nilpotent group is finitely generated -/

lemma fg_of_normal_fg_quotient_fg {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ H : Subgroup N, H.FG)
    (hQ : ∀ K : Subgroup (G ⧸ N), K.FG)
    (H : Subgroup G) : H.FG := by
  obtain ⟨S1, hS1⟩ := hN (H.comap N.subtype)
  obtain ⟨T, hT⟩ := hQ (H.map (QuotientGroup.mk' N))
  have hT_mem : ∀ t : T, ∃ h ∈ H, QuotientGroup.mk' N h = t.1 := by
    intro t
    have ht : t.1 ∈ H.map (QuotientGroup.mk' N) := by
      rw [← hT]
      exact subset_closure (Finset.mem_coe.mpr t.2)
    exact ht
  choose lift hlift_mem hlift_eq using hT_mem
  classical
  let S1' : Finset G := S1.image (fun x => x.1)
  let S2 : Finset G := T.attach.image lift
  refine ⟨S1' ∪ S2, le_antisymm ?_ ?_⟩
  · rw [closure_le]
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, S1', S2, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨y, hyN, hyS1, rfl⟩ | ⟨t, ht, rfl⟩
    · have hy' : (⟨y, hyN⟩ : N) ∈ H.comap N.subtype := by
        rw [← hS1]; exact subset_closure (Finset.mem_coe.mpr hyS1)
      exact hy'
    · exact hlift_mem ⟨t, ht⟩
  · intro x hx
    have hmk : QuotientGroup.mk' N x ∈ closure (T : Set (G ⧸ N)) := by
      rw [hT]; exact mem_map_of_mem _ hx
    have hsub : closure (T : Set (G ⧸ N)) ≤ (closure (S2 : Set G)).map (QuotientGroup.mk' N) := by
      rw [closure_le]
      intro t ht
      refine ⟨lift ⟨t, ht⟩, subset_closure ?_, hlift_eq ⟨t, ht⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)
    obtain ⟨k, hk, hkx⟩ := hsub hmk
    have hkH : k ∈ H := by
      have : closure (S2 : Set G) ≤ H := by
        rw [closure_le]
        intro s hs
        simp only [S2, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and] at hs
        rcases hs with ⟨t, rfl⟩
        exact hlift_mem t
      exact this hk
    have hdiffN : k⁻¹ * x ∈ N := QuotientGroup.eq.mp hkx
    have hdiff_mem : (⟨k⁻¹ * x, hdiffN⟩ : N) ∈ H.comap N.subtype := mul_mem (inv_mem hkH) hx
    rw [← hS1] at hdiff_mem
    have hdiff_cl : k⁻¹ * x ∈ closure (S1' : Set G) := by
      have hmap : (closure (S1 : Set N)).map N.subtype = closure (S1' : Set G) := by
        rw [MonoidHom.map_closure]
        congr 1
        ext g
        simp [S1']
      rw [← hmap]
      exact ⟨⟨k⁻¹ * x, hdiffN⟩, hdiff_mem, rfl⟩
    have h1 : k ∈ closure ((S1' ∪ S2 : Finset G) : Set G) :=
      closure_mono (by simp) hk
    have h2 : k⁻¹ * x ∈ closure ((S1' ∪ S2 : Finset G) : Set G) :=
      closure_mono (by simp) hdiff_cl
    simpa [mul_assoc] using mul_mem h1 h2

lemma fg_of_le_fg_commGroup {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) : H.FG := by
  have : AddGroup.FG (Additive G) := inferInstance
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : IsNoetherian ℤ (Additive G) := isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive G)
  have hsub : (H.toAddSubgroup.toIntSubmodule).FG := IsNoetherian.noetherian _
  obtain ⟨S, hS⟩ := hsub
  rw [Subgroup.fg_iff_add_fg]
  refine ⟨S, ?_⟩
  have hspan_eq : AddSubgroup.closure (S : Set (Additive G)) = (Submodule.span ℤ (S : Set (Additive G))).toAddSubgroup := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      exact fun x hx => Submodule.subset_span hx
    · have hle : Submodule.span ℤ (S : Set (Additive G)) ≤
          (AddSubgroup.closure (S : Set (Additive G))).toIntSubmodule :=
        Submodule.span_le.mpr (fun x hx => AddSubgroup.subset_closure hx)
      exact fun x hx => hle hx
  rw [hspan_eq, hS]
  rfl

private lemma commutator_hom_left {Q : Type*} [Group Q] {A : Subgroup Q}
    (hA : ∀ a ∈ A, ∀ g : Q, ⁅a, g⁆ ∈ Subgroup.center Q) (g : Q) :
    ∃ f : A →* Q, ∀ a : A, f a = ⁅a.1, g⁆ := by
  refine ⟨⟨⟨fun a => ⁅a.1, g⁆, by simp⟩, fun a b => ?_⟩, fun _ => rfl⟩
  have hcb : ⁅b.1, g⁆ ∈ Subgroup.center Q := hA b.1 b.2 g
  have hcomm1 : a.1 * ⁅b.1, g⁆ * a.1⁻¹ = ⁅b.1, g⁆ := by
    rw [mem_center_iff.mp hcb a.1]; group
  have hcomm2 : ⁅b.1, g⁆ * ⁅a.1, g⁆ = ⁅a.1, g⁆ * ⁅b.1, g⁆ :=
    (mem_center_iff.mp hcb ⁅a.1, g⁆).symm
  calc ⁅(a * b).1, g⁆
      = a.1 * (b.1 * g * b.1⁻¹ * g⁻¹) * a.1⁻¹ * (a.1 * g * a.1⁻¹ * g⁻¹) := by
        simp only [Subgroup.coe_mul, commutatorElement_def]; group
    _ = (a.1 * ⁅b.1, g⁆ * a.1⁻¹) * ⁅a.1, g⁆ := by simp only [commutatorElement_def]
    _ = ⁅b.1, g⁆ * ⁅a.1, g⁆ := by rw [hcomm1]
    _ = ⁅a.1, g⁆ * ⁅b.1, g⁆ := hcomm2

private lemma commutator_hom_right {Q : Type*} [Group Q] {A : Subgroup Q}
    (hA : ∀ a ∈ A, ∀ g : Q, ⁅a, g⁆ ∈ Subgroup.center Q) (a : A) :
    ∃ f : Q →* Q, ∀ g : Q, f g = ⁅a.1, g⁆ := by
  refine ⟨⟨⟨fun g => ⁅a.1, g⁆, by simp⟩, fun g1 g2 => ?_⟩, fun _ => rfl⟩
  have hcg2 : ⁅a.1, g2⁆ ∈ Subgroup.center Q := hA a.1 a.2 g2
  have hcomm : g1 * ⁅a.1, g2⁆ * g1⁻¹ = ⁅a.1, g2⁆ := by
    rw [mem_center_iff.mp hcg2 g1]; group
  calc ⁅a.1, g1 * g2⁆
      = (a.1 * g1 * a.1⁻¹ * g1⁻¹) * (g1 * (a.1 * g2 * a.1⁻¹ * g2⁻¹) * g1⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = ⁅a.1, g1⁆ * (g1 * ⁅a.1, g2⁆ * g1⁻¹) := by simp only [commutatorElement_def]
    _ = ⁅a.1, g1⁆ * ⁅a.1, g2⁆ := by rw [hcomm]

lemma lowerCentralSeries_fg_mod_succ {G : Type*} [Group G] [Group.FG G] :
    ∀ k : ℕ, ∃ T : Finset G,
      (↑T : Set G) ⊆ (Subgroup.lowerCentralSeries (⊤ : Subgroup G) k : Set G) ∧
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) k ≤
        closure (T : Set G) ⊔ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 1) := by
  obtain ⟨S, hS⟩ := Group.fg_def.mp ‹Group.FG G›
  intro k
  induction k with
  | zero =>
    refine ⟨S, fun _ _ => mem_top _, ?_⟩
    rw [Subgroup.lowerCentralSeries_zero, hS]
    exact le_sup_left
  | succ k ih =>
    classical
    obtain ⟨Tk, hTk_sub, hTk_le⟩ := ih
    let T : Finset G := (Tk ×ˢ S).image (fun p => ⁅p.1, p.2⁆)
    refine ⟨T, ?_, ?_⟩
    · intro x hx
      simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_product] at hx
      rcases hx with ⟨⟨t, s⟩, ⟨ht, _⟩, rfl⟩
      rw [Subgroup.lowerCentralSeries_succ]
      exact commutator_mem_commutator (hTk_sub ht) (mem_top s)
    · let G2 := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 2)
      let K := closure (T : Set G) ⊔ G2
      change Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 1) ≤ K
      rw [Subgroup.lowerCentralSeries_succ, commutator_le]
      intro a ha g _
      let π := QuotientGroup.mk' G2
      let A := (Subgroup.lowerCentralSeries (⊤ : Subgroup G) k).map π
      have hA_cent : ∀ u ∈ A, ∀ v : G ⧸ G2, ⁅u, v⁆ ∈ Subgroup.center (G ⧸ G2) := by
        rintro _ ⟨x, hx, rfl⟩ v
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
        rw [mem_center_iff]
        intro w
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective w
        change π z * ⁅π x, π y⁆ = ⁅π x, π y⁆ * π z
        have hxy : ⁅x, y⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 1) := by
          rw [Subgroup.lowerCentralSeries_succ]
          exact commutator_mem_commutator hx (mem_top y)
        have hcomm : ⁅⁅x, y⁆, z⁆ ∈ G2 := by
          change ⁅⁅x, y⁆, z⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 2)
          rw [Subgroup.lowerCentralSeries_succ]
          exact commutator_mem_commutator hxy (mem_top z)
        have h1 : π ⁅⁅x, y⁆, z⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
        simp only [commutatorElement_def, map_mul, map_inv] at h1 ⊢
        have h2 := congrArg (fun u => u * π z * (π x * π y * (π x)⁻¹ * (π y)⁻¹)) h1
        simpa [mul_assoc] using h2.symm
      let Kbar : Subgroup (G ⧸ G2) := K.map π
      have hmem_Kbar : ∀ t ∈ Tk, ∀ v : G ⧸ G2, ⁅π t, v⁆ ∈ Kbar := by
        intro t ht
        have htA : π t ∈ A := ⟨t, hTk_sub ht, rfl⟩
        obtain ⟨f, hf⟩ := commutator_hom_right hA_cent ⟨π t, htA⟩
        have hrange : (⊤ : Subgroup (G ⧸ G2)) ≤ Kbar.comap f := by
          have htop : (⊤ : Subgroup (G ⧸ G2)) = closure (π '' (S : Set G)) := by
            rw [← MonoidHom.map_closure, hS]
            exact (Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective G2)).symm
          rw [htop, closure_le]
          rintro _ ⟨s, hs, rfl⟩
          rw [SetLike.mem_coe, mem_comap, hf]
          refine ⟨⁅t, s⁆, Subgroup.mem_sup_left (subset_closure ?_), by simp [commutatorElement_def]⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t, s), Finset.mem_product.mpr ⟨ht, hs⟩, rfl⟩)
        intro v
        have hv : v ∈ Kbar.comap f := hrange (mem_top v)
        simpa [hf] using hv
      obtain ⟨fg, hfg⟩ := commutator_hom_left hA_cent (π g)
      let M : Subgroup G := ((Kbar.comap fg).map A.subtype).comap π
      have hM_le : closure (Tk : Set G) ⊔ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 1) ≤ M := by
        refine sup_le ?_ ?_
        · rw [closure_le]
          intro t ht
          refine ⟨⟨π t, Subgroup.mem_map_of_mem π (hTk_sub ht)⟩, ?_, rfl⟩
          change fg ⟨π t, _⟩ ∈ Kbar
          rw [hfg]
          exact hmem_Kbar t (Finset.mem_coe.mp ht) (π g)
        · intro y hy
          have hyk : y ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) k :=
            Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ k) hy
          refine ⟨⟨π y, Subgroup.mem_map_of_mem π hyk⟩, ?_, rfl⟩
          change fg ⟨π y, _⟩ ∈ Kbar
          rw [hfg]
          have hyg : ⁅y, g⁆ ∈ G2 := by
            change ⁅y, g⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (k + 2)
            rw [Subgroup.lowerCentralSeries_succ]
            exact commutator_mem_commutator hy (mem_top g)
          have h1 : ⁅π y, π g⁆ = 1 := by
            have := (QuotientGroup.eq_one_iff ⁅y, g⁆).mpr hyg
            simpa [commutatorElement_def, π] using this
          rw [h1]
          exact one_mem Kbar
      have haM : a ∈ M := hM_le (hTk_le ha)
      rcases haM with ⟨⟨u, huA⟩, huK, hu_eq⟩
      have hfinal : π ⁅a, g⁆ ∈ Kbar := by
        change fg ⟨u, huA⟩ ∈ Kbar at huK
        rw [hfg] at huK
        dsimp only at huK
        have hEq : u = π a := hu_eq
        rw [hEq] at huK
        simpa [commutatorElement_def] using huK
      obtain ⟨w, hw, hwa⟩ := hfinal
      have hdiff : w⁻¹ * ⁅a, g⁆ ∈ G2 := QuotientGroup.eq.mp hwa
      simpa [mul_assoc] using mul_mem hw (Subgroup.mem_sup_right hdiff)

lemma fg_of_le_fg_nilpotent_aux :
    ∀ (c : ℕ) (G : Type) [Group G] [Group.FG G] [Group.IsNilpotent G],
      Group.nilpotencyClass G ≤ c → ∀ H : Subgroup G, H.FG
  | 0, G, _, _, _, hc, H => by
    have h0 : Group.nilpotencyClass G = 0 := Nat.eq_zero_of_le_zero hc
    have : Subsingleton G := Group.nilpotencyClass_zero_iff_subsingleton.mp h0
    have : Finite H := inferInstance
    exact (Group.fg_iff_subgroup_fg H).mp Group.fg_of_finite
  | c + 1, G, _, _, _, hc, H => by
    let N : Subgroup G := Subgroup.lowerCentralSeries (⊤ : Subgroup G) c
    have hN_bot : Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1) = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
    have hN_fg : N.FG := by
      obtain ⟨T, hT_sub, hT_le⟩ := lowerCentralSeries_fg_mod_succ (G := G) c
      rw [hN_bot, sup_bot_eq] at hT_le
      refine ⟨T, le_antisymm ?_ hT_le⟩
      rw [closure_le]
      exact hT_sub
    have : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr hN_fg
    have hN_cent : N ≤ Subgroup.center G := by
      intro x hx
      rw [mem_center_iff]
      intro g
      have hcomm : ⁅x, g⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact commutator_mem_commutator hx (mem_top g)
      rw [hN_bot, mem_bot, commutatorElement_def] at hcomm
      have h1 : x * g * x⁻¹ * g⁻¹ * g * x = 1 * g * x := by rw [hcomm]
      simpa [mul_assoc] using h1.symm
    let _ : CommGroup N :=
      { (inferInstance : Group N) with
        mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hN_cent b.2) a.1) }
    have hN_sub : ∀ K : Subgroup N, K.FG := fun K => fg_of_le_fg_commGroup K
    have hQ_class : Group.nilpotencyClass (G ⧸ N) ≤ c := by
      rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
      have htop : (⊤ : Subgroup G).map (QuotientGroup.mk' N) = ⊤ :=
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
      rw [← htop, ← Subgroup.map_lowerCentralSeries]
      ext x
      simp only [mem_map, mem_bot]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (QuotientGroup.eq_one_iff y).mpr hy
      · rintro rfl
        exact ⟨1, one_mem _, map_one _⟩
    have hQ_sub : ∀ K : Subgroup (G ⧸ N), K.FG :=
      fg_of_le_fg_nilpotent_aux c (G ⧸ N) hQ_class
    exact fg_of_normal_fg_quotient_fg N hN_sub hQ_sub H

lemma fg_of_le_fg_nilpotent {G : Type} [Group G] [Group.FG G] [Group.IsNilpotent G]
    (H : Subgroup G) : H.FG :=
  fg_of_le_fg_nilpotent_aux (Group.nilpotencyClass G) G le_rfl H

/-! ### Part 3: Central Malcev series existence -/

structure CentralSeries (Γ : Type) [Group Γ] (d : ℕ) where
  u : Fin d → Γ
  sub : Fin (d + 1) → Subgroup Γ
  sub_zero : sub 0 = ⊤
  sub_last : sub (Fin.last d) = ⊥
  sub_step : ∀ i : Fin d, sub i.succ ≤ sub i.castSucc
  u_mem : ∀ i : Fin d, u i ∈ sub i.castSucc
  comm_mem : ∀ (i : Fin d) (g x : Γ), x ∈ sub i.castSucc → ⁅g, x⁆ ∈ sub i.succ
  split : ∀ (i : Fin d) (x : Γ), x ∈ sub i.castSucc → ∃! a : ℤ, (u i) ^ (-a) * x ∈ sub i.succ

lemma CentralSeries.sub_antitone {Γ : Type} [Group Γ] {d : ℕ} (cs : CentralSeries Γ d) :
    Antitone cs.sub := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hij)
    subst this; exact le_rfl
  | succ k ih =>
    by_cases h : i = k.succ
    · subst h; exact le_rfl
    · have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hij h)
      exact (cs.sub_step k).trans (ih hik)

lemma CentralSeries.sub_normal {Γ : Type} [Group Γ] {d : ℕ} (cs : CentralSeries Γ d)
    (k : Fin (d + 1)) : (cs.sub k).Normal := by
  refine ⟨fun x hx g => ?_⟩
  by_cases h : k = Fin.last d
  · subst h
    rw [cs.sub_last, mem_bot] at hx ⊢
    simp [hx]
  · let i : Fin d := ⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
      (fun heq => h (Fin.ext heq))⟩
    have hk : k = i.castSucc := Fin.ext rfl
    rw [hk] at hx ⊢
    have hcomm : ⁅g, x⁆ ∈ cs.sub i.succ := cs.comm_mem i g x hx
    have hcomm' : ⁅g, x⁆ ∈ cs.sub i.castSucc := cs.sub_step i hcomm
    have heq : g * x * g⁻¹ = ⁅g, x⁆ * x := by
      simp [commutatorElement_def, mul_assoc]
    rw [heq]
    exact mul_mem hcomm' hx

lemma exists_mulEquiv_fin_int {A : Type} [CommGroup A] [Group.FG A] [IsMulTorsionFree A] :
    ∃ (r : ℕ), Nonempty (A ≃* (Fin r → Multiplicative ℤ)) := by
  have : AddGroup.FG (Additive A) := inferInstance
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : IsAddTorsionFree (Additive A) := inferInstance
  have : Module.IsTorsionFree ℤ (Additive A) := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro n x hnx
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      have : n • x = n • (0 : Additive A) := by simpa using hnx
      exact zsmul_right_injective hn this
  have : Module.Free ℤ (Additive A) := Module.free_iff_isTorsionFree.mpr inferInstance
  let ι := Module.Free.ChooseBasisIndex ℤ (Additive A)
  let b0 := Module.Free.chooseBasis ℤ (Additive A)
  have : Finite ι := Module.Finite.finite_basis b0
  let _ : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis (Fin (Fintype.card ι)) ℤ (Additive A) :=
    b0.reindex (Fintype.equivFin ι)
  let eAdd : Additive A ≃+ (Fin (Fintype.card ι) → ℤ) :=
    (b.equivFun).toAddEquiv
  refine ⟨Fintype.card ι, ⟨?_⟩⟩
  exact
    { toFun := fun a i => Multiplicative.ofAdd (eAdd (Additive.ofMul a) i)
      invFun := fun f => Additive.toMul (eAdd.symm (fun i => Multiplicative.toAdd (f i)))
      left_inv := fun a => by simp
      right_inv := fun f => by ext i; simp
      map_mul' := fun a b => by
        ext i
        change Multiplicative.ofAdd (eAdd (Additive.ofMul a + Additive.ofMul b) i) =
          Multiplicative.ofAdd (eAdd (Additive.ofMul a) i) *
            Multiplicative.ofAdd (eAdd (Additive.ofMul b) i)
        rw [map_add, Pi.add_apply, ofAdd_add] }

noncomputable def centralSeriesOfComm {Z : Type} [CommGroup Z] {r : ℕ}
    (eZ : Z ≃* (Fin r → Multiplicative ℤ)) : CentralSeries Z r where
  u j := eZ.symm (fun k => if k = j then Multiplicative.ofAdd (1 : ℤ) else 1)
  sub k :=
    { carrier := {z : Z | ∀ j : Fin r, j.val < k.val → eZ z j = 1}
      one_mem' := fun j _ => by simp
      mul_mem' := fun {a b} ha hb j hj => by rw [map_mul, Pi.mul_apply, ha j hj, hb j hj, mul_one]
      inv_mem' := fun {a} ha j hj => by rw [map_inv, Pi.inv_apply, ha j hj, inv_one] }
  sub_zero := by ext z; simp
  sub_last := by
    ext z
    simp only [mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
      Fin.val_last, mem_bot]
    constructor
    · intro h
      apply eZ.injective
      ext j
      simpa using h j j.isLt
    · rintro rfl j _; simp
  sub_step i := fun z hz j hj => hz j (Nat.lt_trans hj (Nat.lt_succ_self i.val))
  u_mem i := by
    intro j hj
    simp only [MulEquiv.apply_symm_apply]
    have hne : j ≠ i := fun heq => Nat.ne_of_lt hj (congrArg Fin.val heq)
    simp [hne]
  comm_mem i g x _ := by
    intro j _
    have h1 : ⁅g, x⁆ = 1 := by
      rw [commutatorElement_def, mul_comm g x]; group
    simp [h1]
  split i x hx := by
    refine ⟨(eZ x i).toAdd, ?_, ?_⟩
    · intro j hj
      rw [map_mul, map_zpow, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.pow_apply]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, ← ofAdd_toAdd (eZ x j), ← ofAdd_add]
        simp
      · have hlt : j.val < i.val := by
          have : j.val ≤ i.val := Nat.le_of_lt_succ hj
          exact Nat.lt_of_le_of_ne this (fun h => hji (Fin.ext h))
        rw [if_neg hji, one_zpow, one_mul]
        exact hx j hlt
    · intro b hb
      have hbi := hb i (Nat.lt_succ_self i.val)
      rw [map_mul, map_zpow, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.pow_apply,
        if_pos rfl] at hbi
      have h2 := congrArg Multiplicative.toAdd hbi
      simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] at h2
      omega

noncomputable def CentralSeries.concatCenter {Γ : Type} [Group Γ] {m r : ℕ}
    (qcs : CentralSeries (Γ ⧸ Subgroup.center Γ) m)
    (zcs : CentralSeries (Subgroup.center Γ) r) :
    CentralSeries Γ (m + r) := by
  classical
  let Z := Subgroup.center Γ
  let π := QuotientGroup.mk' Z
  have hlift : ∀ i : Fin m, ∃ g : Γ, π g = qcs.u i :=
    fun i => QuotientGroup.mk'_surjective Z (qcs.u i)
  choose v hv using hlift
  let uFn : Fin (m + r) → Γ := fun i =>
    if h : i.val < m then v ⟨i.val, h⟩
    else (zcs.u ⟨i.val - m, by omega⟩).1
  let subFn : Fin (m + r + 1) → Subgroup Γ := fun k =>
    if h : k.val ≤ m then (qcs.sub ⟨k.val, Nat.lt_succ_of_le h⟩).comap π
    else (zcs.sub ⟨k.val - m, by omega⟩).map Z.subtype
  have hsub_at_m : (qcs.sub (Fin.last m)).comap π = (zcs.sub 0).map Z.subtype := by
    rw [qcs.sub_last, zcs.sub_zero]
    ext x
    simp only [mem_comap, mem_bot, mem_map, mem_top, true_and, coe_subtype, Subtype.exists]
    exact ⟨fun hx => ⟨x, (QuotientGroup.eq_one_iff x).mp hx, rfl⟩,
      fun ⟨y, hy, hxy⟩ => hxy ▸ (QuotientGroup.eq_one_iff y).mpr hy⟩
  refine
    { u := uFn
      sub := subFn
      sub_zero := by
        simp [subFn, qcs.sub_zero]
      sub_last := by
        dsimp only [subFn]
        simp only [Fin.val_last]
        split_ifs with h
        · have hr0 : r = 0 := by omega
          have hlast : (⟨m + r, Nat.lt_succ_of_le h⟩ : Fin (m + 1)) = Fin.last m := by
            ext; simp [hr0]
          rw [hlast, hsub_at_m]
          have h0last : (0 : Fin (r + 1)) = Fin.last r := by ext; simp [hr0]
          rw [h0last, zcs.sub_last, Subgroup.map_bot]
        · have hlast : (⟨m + r - m, by omega⟩ : Fin (r + 1)) = Fin.last r := by
            ext; simp
          rw [hlast, zcs.sub_last, Subgroup.map_bot]
      sub_step := fun i => by
        dsimp only [subFn]
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h1 : i.val + 1 ≤ m
        · have h0 : i.val ≤ m := by omega
          rw [dif_pos h1, dif_pos h0]
          exact comap_mono (qcs.sub_step ⟨i.val, by omega⟩)
        · by_cases h0 : i.val ≤ m
          · have him : i.val = m := by omega
            rw [dif_neg h1, dif_pos h0]
            have hlast : (⟨i.val, Nat.lt_succ_of_le h0⟩ : Fin (m + 1)) = Fin.last m := by
              ext; exact him
            rw [hlast, hsub_at_m]
            have hidx : (⟨i.val + 1 - m, by omega⟩ : Fin (r + 1)) = (⟨0, by omega⟩ : Fin r).succ := by
              ext; simp [him]
            rw [hidx]
            exact map_mono (zcs.sub_step ⟨0, by omega⟩)
          · rw [dif_neg h1, dif_neg h0]
            have hidx : (⟨i.val + 1 - m, by omega⟩ : Fin (r + 1)) =
                (⟨i.val - m, by omega⟩ : Fin r).succ := by
              ext; simp; omega
            have hidx0 : (⟨i.val - m, by omega⟩ : Fin (r + 1)) =
                (⟨i.val - m, by omega⟩ : Fin r).castSucc := rfl
            rw [hidx, hidx0]
            exact map_mono (zcs.sub_step ⟨i.val - m, by omega⟩)
      u_mem := fun i => by
        dsimp only [uFn, subFn]
        simp only [Fin.val_castSucc]
        by_cases h : i.val < m
        · have hle : i.val ≤ m := Nat.le_of_lt h
          rw [dif_pos h, dif_pos hle, mem_comap, hv]
          exact qcs.u_mem ⟨i.val, h⟩
        · by_cases hle : i.val ≤ m
          · have him : i.val = m := by omega
            rw [dif_neg h, dif_pos hle]
            have hlast : (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)) = Fin.last m := by
              ext; exact him
            rw [hlast, hsub_at_m]
            exact ⟨zcs.u ⟨i.val - m, by omega⟩, by simp [zcs.sub_zero], rfl⟩
          · rw [dif_neg h, dif_neg hle]
            exact ⟨zcs.u ⟨i.val - m, by omega⟩, zcs.u_mem ⟨i.val - m, by omega⟩, rfl⟩
      comm_mem := fun i g x hx => by
        dsimp only [subFn] at hx ⊢
        simp only [Fin.val_castSucc] at hx
        simp only [Fin.val_succ]
        by_cases h1 : i.val + 1 ≤ m
        · have h0 : i.val ≤ m := by omega
          rw [dif_pos h0] at hx
          rw [dif_pos h1, mem_comap]
          have hq := qcs.comm_mem ⟨i.val, by omega⟩ (π g) (π x) hx
          simpa [commutatorElement_def] using hq
        · have hxZ : x ∈ Z := by
            by_cases h0 : i.val ≤ m
            · rw [dif_pos h0] at hx
              have him : i.val = m := by omega
              have hlast : (⟨i.val, Nat.lt_succ_of_le h0⟩ : Fin (m + 1)) = Fin.last m := by
                ext; exact him
              rw [hlast, qcs.sub_last, mem_comap, mem_bot] at hx
              exact (QuotientGroup.eq_one_iff x).mp hx
            · rw [dif_neg h0] at hx
              rcases hx with ⟨z, _, rfl⟩
              exact z.2
          have hcomm1 : ⁅g, x⁆ = 1 := by
            rw [commutatorElement_def, mem_center_iff.mp hxZ g]
            group
          rw [hcomm1]
          exact one_mem _
      split := fun i x hx => by
        dsimp only [uFn, subFn] at hx ⊢
        simp only [Fin.val_castSucc] at hx
        simp only [Fin.val_succ]
        by_cases h : i.val < m
        · have h0 : i.val ≤ m := Nat.le_of_lt h
          have h1 : i.val + 1 ≤ m := h
          rw [dif_pos h0] at hx
          rw [dif_pos h, dif_pos h1]
          have hsp := qcs.split ⟨i.val, h⟩ (π x) hx
          convert hsp using 2 with a
          simp only [mem_comap, map_mul, map_zpow, hv]
          rfl
        · have hxZ : x ∈ Z := by
            by_cases h0 : i.val ≤ m
            · rw [dif_pos h0] at hx
              have him : i.val = m := by omega
              have hlast : (⟨i.val, Nat.lt_succ_of_le h0⟩ : Fin (m + 1)) = Fin.last m := by
                ext; exact him
              rw [hlast, qcs.sub_last, mem_comap, mem_bot] at hx
              exact (QuotientGroup.eq_one_iff x).mp hx
            · rw [dif_neg h0] at hx
              rcases hx with ⟨z, _, rfl⟩
              exact z.2
          have h1 : ¬ (i.val + 1 ≤ m) := by omega
          rw [dif_neg h, dif_neg h1]
          have hxz : (⟨x, hxZ⟩ : Z) ∈ zcs.sub (⟨i.val - m, by omega⟩ : Fin r).castSucc := by
            by_cases h0 : i.val ≤ m
            · have him : i.val = m := by omega
              have h0' : (⟨i.val - m, by omega⟩ : Fin r).castSucc = 0 := by ext; simp [him]
              rw [h0', zcs.sub_zero]
              exact mem_top _
            · rw [dif_neg h0] at hx
              rcases hx with ⟨z, hz, hzx⟩
              have : z = ⟨x, hxZ⟩ := Subtype.ext hzx
              simpa [this] using hz
          have hsp := zcs.split ⟨i.val - m, by omega⟩ ⟨x, hxZ⟩ hxz
          have hidx : (⟨i.val + 1 - m, by omega⟩ : Fin (r + 1)) =
              (⟨i.val - m, by omega⟩ : Fin r).succ := by
            ext; simp; omega
          rw [hidx]
          convert hsp using 2 with a
          constructor
          · rintro ⟨z, hz, hzeq⟩
            have : z = zcs.u ⟨i.val - m, by omega⟩ ^ (-a) * ⟨x, hxZ⟩ := Subtype.ext hzeq
            rwa [← this]
          · intro ha
            exact ⟨zcs.u ⟨i.val - m, by omega⟩ ^ (-a) * ⟨x, hxZ⟩, ha, rfl⟩ }

lemma exists_centralSeries_aux :
    ∀ (c : ℕ) (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [IsMulTorsionFree Γ],
      Group.nilpotencyClass Γ ≤ c → ∃ d : ℕ, Nonempty (CentralSeries Γ d)
  | 0, Γ, _, _, _, _, hc => by
    have h0 : Group.nilpotencyClass Γ = 0 := Nat.eq_zero_of_le_zero hc
    have : Subsingleton Γ := Group.nilpotencyClass_zero_iff_subsingleton.mp h0
    refine ⟨0, ⟨{
      u := Fin.elim0
      sub := fun _ => ⊤
      sub_zero := rfl
      sub_last := by ext x; simp [Subsingleton.elim x 1]
      sub_step := fun i => i.elim0
      u_mem := fun i => i.elim0
      comm_mem := fun i => i.elim0
      split := fun i => i.elim0 }⟩⟩
  | c + 1, Γ, _, _, _, _, hc => by
    by_cases hsub : Subsingleton Γ
    · refine ⟨0, ⟨{
        u := Fin.elim0
        sub := fun _ => ⊤
        sub_zero := rfl
        sub_last := by ext x; simp [Subsingleton.elim x 1]
        sub_step := fun i => i.elim0
        u_mem := fun i => i.elim0
        comm_mem := fun i => i.elim0
        split := fun i => i.elim0 }⟩⟩
    · have : Nontrivial Γ := not_subsingleton_iff_nontrivial.mp hsub
      have : IsMulTorsionFree (Γ ⧸ Subgroup.center Γ) := quotient_center_isMulTorsionFree Γ
      have hq_class : Group.nilpotencyClass (Γ ⧸ Subgroup.center Γ) ≤ c := by
        have h := Group.nilpotencyClass_eq_quotient_center_plus_one (G := Γ)
        omega
      obtain ⟨m, ⟨qcs⟩⟩ := exists_centralSeries_aux c (Γ ⧸ Subgroup.center Γ) hq_class
      let Z := Subgroup.center Γ
      have : Group.FG Z := (Group.fg_iff_subgroup_fg Z).mpr (fg_of_le_fg_nilpotent Z)
      have : IsMulTorsionFree Z :=
        ⟨fun {n} hn a b hab => Subtype.ext (pow_left_injective hn (congrArg Subtype.val hab))⟩
      let _ : CommGroup Z :=
        { (inferInstance : Group Z) with
          mul_comm := fun a b => Subtype.ext (mem_center_iff.mp b.2 a.1) }
      obtain ⟨r, ⟨eZ⟩⟩ := exists_mulEquiv_fin_int (A := Z)
      let zcs : CentralSeries Z r := centralSeriesOfComm eZ
      exact ⟨m + r, ⟨qcs.concatCenter zcs⟩⟩

lemma exists_centralSeries (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]
    [IsMulTorsionFree Γ] : ∃ d : ℕ, Nonempty (CentralSeries Γ d) :=
  exists_centralSeries_aux (Group.nilpotencyClass Γ) Γ le_rfl






open Polynomial MvPolynomial

/-! ### Part 1: Binomial polynomials and discrete antiderivatives -/

noncomputable def binomPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n * (Polynomial.X - Polynomial.C (n : ℚ))

lemma binomPoly_eval_zero_succ (n : ℕ) : (binomPoly (n + 1)).eval 0 = 0 := by
  induction n with
  | zero => simp [binomPoly]
  | succ n ih =>
    rw [binomPoly]
    simp [ih]

lemma binomPoly_shift (n : ℕ) :
    (binomPoly (n + 1)).comp (Polynomial.X + 1) - binomPoly (n + 1) = binomPoly n := by
  induction n with
  | zero => simp [binomPoly]
  | succ n ih =>
    have hcomp : (binomPoly (n + 1)).comp (Polynomial.X + 1) = binomPoly n + binomPoly (n + 1) :=
      eq_add_of_sub_eq ih
    have hstep : binomPoly n * (Polynomial.X - Polynomial.C (n : ℚ)) =
        Polynomial.C ((n + 1 : ℚ)) * binomPoly (n + 1) := by
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      change binomPoly n * (Polynomial.X - Polynomial.C (n : ℚ)) =
        Polynomial.C (n + 1 : ℚ) *
          (Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n * (Polynomial.X - Polynomial.C (n : ℚ)))
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
    have hdef : binomPoly (n + 1 + 1) =
        Polynomial.C ((n + 2 : ℚ)⁻¹) * binomPoly (n + 1) *
          (Polynomial.X - Polynomial.C (n + 1 : ℚ)) := by
      rw [binomPoly]
      push_cast
      have h2 : (n : ℚ) + 1 + 1 = (n : ℚ) + 2 := by ring
      rw [h2]
    rw [hdef]
    simp only [mul_comp, C_comp, sub_comp, X_comp, hcomp]
    have hsub : Polynomial.X + 1 - Polynomial.C (n + 1 : ℚ) =
        Polynomial.X - Polynomial.C (n : ℚ) := by
      rw [map_add, map_one]; ring
    have hsub2 : Polynomial.X - Polynomial.C (n + 1 : ℚ) =
        Polynomial.X - (Polynomial.C (n : ℚ) + 1) := by
      rw [map_add, map_one]
    rw [hsub, hsub2]
    calc Polynomial.C ((n + 2 : ℚ)⁻¹) * (binomPoly n + binomPoly (n + 1)) *
            (Polynomial.X - Polynomial.C (n : ℚ)) -
          Polynomial.C ((n + 2 : ℚ)⁻¹) * binomPoly (n + 1) *
            (Polynomial.X - (Polynomial.C (n : ℚ) + 1))
        = Polynomial.C ((n + 2 : ℚ)⁻¹) *
            (binomPoly (n + 1) * 1 + binomPoly n * (Polynomial.X - Polynomial.C (n : ℚ))) := by ring
      _ = Polynomial.C ((n + 2 : ℚ)⁻¹) *
            (binomPoly (n + 1) + Polynomial.C (n + 1 : ℚ) * binomPoly (n + 1)) := by
          rw [mul_one, hstep]
      _ = (Polynomial.C ((n + 2 : ℚ)⁻¹) * Polynomial.C (n + 2 : ℚ)) * binomPoly (n + 1) := by
          have : Polynomial.C (n + 2 : ℚ) = Polynomial.C (n + 1 : ℚ) + 1 := by
            rw [← map_one Polynomial.C, ← map_add]; congr 1; ring
          rw [this]; ring
      _ = binomPoly (n + 1) := by
          rw [← map_mul, inv_mul_cancel₀ (by positivity : (n + 2 : ℚ) ≠ 0), map_one, one_mul]

lemma binomPoly_natDegree_and_leadingCoeff (n : ℕ) :
    (binomPoly n).natDegree = n ∧ (binomPoly n).leadingCoeff = ((Nat.factorial n : ℚ))⁻¹ := by
  induction n with
  | zero => simp [binomPoly]
  | succ n ih =>
    rcases ih with ⟨hdeg, hlc⟩
    have hne_c : (n + 1 : ℚ)⁻¹ ≠ 0 := by positivity
    have hne_b : binomPoly n ≠ 0 := by
      intro h0
      rw [h0, leadingCoeff_zero] at hlc
      exact (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hlc.symm
    have hcb_ne : Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hne_c) hne_b
    have hlin_ne : Polynomial.X - Polynomial.C (n : ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hdeg1 : (Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n).natDegree = n := by
      rw [natDegree_C_mul hne_c, hdeg]
    have hlc1 : (Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n).leadingCoeff =
        (n + 1 : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹ := by
      rw [leadingCoeff_mul, leadingCoeff_C, hlc]
    constructor
    · change (Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n *
          (Polynomial.X - Polynomial.C (n : ℚ))).natDegree = n + 1
      rw [Polynomial.natDegree_mul hcb_ne hlin_ne, hdeg1, natDegree_X_sub_C]
    · change (Polynomial.C ((n + 1 : ℚ)⁻¹) * binomPoly n *
          (Polynomial.X - Polynomial.C (n : ℚ))).leadingCoeff = ((Nat.factorial (n + 1) : ℚ))⁻¹
      rw [leadingCoeff_mul, hlc1, leadingCoeff_X_sub_C, mul_one, Nat.factorial_succ]
      push_cast
      rw [mul_inv]

lemma binomPoly_coeff_self (n : ℕ) :
    (binomPoly n).coeff n = ((Nat.factorial n : ℚ))⁻¹ := by
  have ⟨hdeg, hlc⟩ := binomPoly_natDegree_and_leadingCoeff n
  have h1 : (binomPoly n).coeff (binomPoly n).natDegree = ((Nat.factorial n : ℚ))⁻¹ := hlc
  rwa [hdeg] at h1

lemma discrete_antiderivative_aux {σ : Type*} :
    ∀ (d : ℕ) (p : Polynomial (MvPolynomial σ ℚ)),
      p.natDegree ≤ d →
      ∃ q : Polynomial (MvPolynomial σ ℚ),
        q.eval 0 = 0 ∧ q.comp (Polynomial.X + 1) - q = p := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hpC : p = Polynomial.C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    refine ⟨Polynomial.C (p.coeff 0) * Polynomial.X, by simp, ?_⟩
    rw [mul_comp, C_comp, X_comp]
    conv_rhs => rw [hpC]
    ring
  | succ d ih =>
    intro p hp
    by_cases hlt : p.natDegree ≤ d
    · exact ih p hlt
    · have hdeg : p.natDegree = d + 1 := by omega
      let a : MvPolynomial σ ℚ := p.coeff (d + 1)
      let c : MvPolynomial σ ℚ := MvPolynomial.C (Nat.factorial (d + 1) : ℚ) * a
      let b : Polynomial (MvPolynomial σ ℚ) :=
        Polynomial.C c * (binomPoly (d + 1)).map MvPolynomial.C
      let q2 : Polynomial (MvPolynomial σ ℚ) :=
        Polynomial.C c * (binomPoly (d + 2)).map MvPolynomial.C
      have hb_deg : b.natDegree ≤ d + 1 := by
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_C, zero_add]
        exact Polynomial.natDegree_map_le.trans (binomPoly_natDegree_and_leadingCoeff (d + 1)).1.le
      have hb_top : b.coeff (d + 1) = a := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, binomPoly_coeff_self]
        dsimp only [c]
        rw [mul_right_comm, ← map_mul, mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))), map_one, one_mul]
      have hrem_deg : (p - b).natDegree ≤ d := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [Polynomial.coeff_sub]
        by_cases hm1 : m = d + 1
        · subst hm1; rw [hb_top]; exact sub_self a
        · have hgt : d + 1 < m := by omega
          rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
            coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb_deg hgt), sub_self]
      obtain ⟨q1, hq1_0, hq1_diff⟩ := ih (p - b) hrem_deg
      refine ⟨q1 + q2, ?_, ?_⟩
      · have h0 : ((binomPoly (d + 2)).map (MvPolynomial.C (σ := σ) (R := ℚ))).eval 0 = 0 := by
          have h0' : (0 : MvPolynomial σ ℚ) = MvPolynomial.C 0 := by simp
          rw [h0', Polynomial.eval_map_apply, binomPoly_eval_zero_succ, map_zero]
        simp [q2, hq1_0, h0]
      · have hq2_diff : q2.comp (Polynomial.X + 1) - q2 = b := by
          dsimp only [q2, b]
          rw [mul_comp, C_comp, ← mul_sub]
          congr 1
          have hsh := congrArg (Polynomial.map (MvPolynomial.C (σ := σ) (R := ℚ)))
            (binomPoly_shift (d + 1))
          rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_one] at hsh
          exact hsh
        rw [add_comp]
        calc q1.comp (Polynomial.X + 1) + q2.comp (Polynomial.X + 1) - (q1 + q2)
            = (q1.comp (Polynomial.X + 1) - q1) + (q2.comp (Polynomial.X + 1) - q2) := by ring
          _ = (p - b) + b := by rw [hq1_diff, hq2_diff]
          _ = p := sub_add_cancel p b

lemma discrete_antiderivative {σ : Type*} (p : Polynomial (MvPolynomial σ ℚ)) :
    ∃ q : Polynomial (MvPolynomial σ ℚ),
      q.eval 0 = 0 ∧ q.comp (Polynomial.X + 1) - q = p :=
  discrete_antiderivative_aux p.natDegree p le_rfl

/-! ### Part 2: Connecting `optionEquivLeft` with `eval`, and `eval_bind₁` -/

lemma eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℚ) (x : τ → ℚ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, ih]

lemma eval_optionEquivLeft_symm {σ : Type*} (q : Polynomial (MvPolynomial σ ℚ))
    (t : ℚ) (x : σ → ℚ) :
    MvPolynomial.eval (Option.elim' t x) ((MvPolynomial.optionEquivLeft ℚ σ).symm q) =
      (q.map (MvPolynomial.eval x)).eval t := by
  have hC : ∀ a : MvPolynomial σ ℚ,
      (MvPolynomial.optionEquivLeft ℚ σ).symm (Polynomial.C a) =
        MvPolynomial.rename Option.some a := by
    intro a
    apply (MvPolynomial.optionEquivLeft ℚ σ).injective
    rw [AlgEquiv.apply_symm_apply]
    induction a using MvPolynomial.induction_on with
    | C r => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih => simp [map_mul, ih]
  have hX : (MvPolynomial.optionEquivLeft ℚ σ).symm Polynomial.X = MvPolynomial.X none := by
    apply (MvPolynomial.optionEquivLeft ℚ σ).injective
    simp
  induction q using Polynomial.induction_on with
  | C a =>
    rw [hC, MvPolynomial.eval_rename, Polynomial.map_C, Polynomial.eval_C]
    rfl
  | add p1 p2 ih1 ih2 =>
    simp [map_add, Polynomial.eval_add, ih1, ih2]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, hX, MvPolynomial.eval_X,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X, ih]
    rfl

lemma mv_discrete_antiderivative {σ : Type*} (h : MvPolynomial (Option σ) ℚ) :
    ∃ g : MvPolynomial (Option σ) ℚ,
      (∀ x : σ → ℚ, MvPolynomial.eval (Option.elim' 0 x) g = 0) ∧
      (∀ (t : ℚ) (x : σ → ℚ),
        MvPolynomial.eval (Option.elim' (t + 1) x) g - MvPolynomial.eval (Option.elim' t x) g =
          MvPolynomial.eval (Option.elim' t x) h) := by
  let p := MvPolynomial.optionEquivLeft ℚ σ h
  obtain ⟨q, hq0, hqdiff⟩ := discrete_antiderivative p
  let g := (MvPolynomial.optionEquivLeft ℚ σ).symm q
  refine ⟨g, fun x => ?_, fun t x => ?_⟩
  · rw [eval_optionEquivLeft_symm]
    have h0 : (0 : ℚ) = MvPolynomial.eval x 0 := by simp
    rw [h0, Polynomial.eval_map_apply, hq0, map_zero]
  · rw [eval_optionEquivLeft_symm, eval_optionEquivLeft_symm]
    have h1 := congrArg (Polynomial.map (MvPolynomial.eval x : MvPolynomial σ ℚ →+* ℚ)) hqdiff
    rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one] at h1
    have h2 := congrArg (Polynomial.eval t) h1
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at h2
    rw [h2, ← eval_optionEquivLeft_symm]
    simp [p]

/-! ### Part 3: Unipotent (strictly triangular) polynomial iterate theorem -/

lemma strictTriangular_iterate_poly {m : ℕ}
    (R : ∀ j : Fin m, MvPolynomial (Fin j.val) ℚ) :
    ∃ R' : ∀ j : Fin m, MvPolynomial (Option (Fin j.val)) ℚ,
      ∀ (f : ℤ → Fin m → ℚ),
        (∀ (k : ℤ) (j : Fin m),
          f (k + 1) j = f k j + MvPolynomial.eval (fun r : Fin j.val => f k ⟨r.val, lt_trans r.isLt j.isLt⟩) (R j)) →
        ∀ (k : ℤ) (j : Fin m),
          f k j = f 0 j +
            MvPolynomial.eval (Option.elim' (k : ℚ) (fun r : Fin j.val => f 0 ⟨r.val, lt_trans r.isLt j.isLt⟩)) (R' j) := by
  have hprefix : ∀ (n : ℕ) (hnm : n ≤ m),
      ∃ Rn : ∀ j : Fin n, MvPolynomial (Option (Fin j.val)) ℚ,
        ∀ (f : ℤ → Fin m → ℚ),
          (∀ (k : ℤ) (j : Fin m),
            f (k + 1) j = f k j + MvPolynomial.eval (fun r : Fin j.val => f k ⟨r.val, lt_trans r.isLt j.isLt⟩) (R j)) →
          ∀ (k : ℤ) (j : Fin n),
            f k ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ =
              f 0 ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ +
                MvPolynomial.eval
                  (Option.elim' (k : ℚ) (fun r : Fin j.val => f 0 ⟨r.val, lt_trans r.isLt (lt_of_lt_of_le j.isLt hnm)⟩))
                  (Rn j) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun j => j.elim0, fun _ _ _ j => j.elim0⟩
    | succ n ih =>
      intro hnm
      obtain ⟨Rn, hRn⟩ := ih (Nat.le_of_succ_le hnm)
      let jn : Fin m := ⟨n, hnm⟩
      let Gprev : Fin n → MvPolynomial (Option (Fin n)) ℚ := fun r =>
        MvPolynomial.X (some r) +
          MvPolynomial.rename (Option.map (Fin.castLE (Nat.le_of_lt r.isLt))) (Rn r)
      let Hn : MvPolynomial (Option (Fin n)) ℚ := MvPolynomial.bind₁ Gprev (R jn)
      obtain ⟨gn, hgn0, hgn_diff⟩ := mv_discrete_antiderivative Hn
      let Rnext : ∀ j : Fin (n + 1), MvPolynomial (Option (Fin j.val)) ℚ :=
        Fin.lastCases gn Rn
      refine ⟨Rnext, fun f hf => ?_⟩
      have hprev := hRn f hf
      have hstep_n : ∀ k : ℤ,
          f k jn = f 0 jn + MvPolynomial.eval
            (Option.elim' (k : ℚ) (fun r : Fin n => f 0 ⟨r.val, lt_trans r.isLt hnm⟩)) gn := by
        let x0 : Fin n → ℚ := fun r => f 0 ⟨r.val, lt_trans r.isLt hnm⟩
        have hdiff_k : ∀ k : ℤ,
            (f (k + 1) jn - (f 0 jn + MvPolynomial.eval (Option.elim' ((k + 1 : ℤ) : ℚ) x0) gn)) =
            (f k jn - (f 0 jn + MvPolynomial.eval (Option.elim' (k : ℚ) x0) gn)) := by
          intro k
          have hfk1 := hf k jn
          have hHn_eval : MvPolynomial.eval (Option.elim' (k : ℚ) x0) Hn =
              MvPolynomial.eval (fun r : Fin n => f k ⟨r.val, lt_trans r.isLt hnm⟩) (R jn) := by
            dsimp only [Hn]
            rw [eval_bind₁_eq]
            refine congrArg (fun g => MvPolynomial.eval g (R jn)) ?_
            ext r
            dsimp only [Gprev]
            rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_rename]
            have harg : (Option.elim' (k : ℚ) x0 ∘ Option.map (Fin.castLE (Nat.le_of_lt r.isLt))) =
                Option.elim' (k : ℚ) (fun s : Fin r.val => f 0 ⟨s.val, lt_trans s.isLt (lt_trans r.isLt hnm)⟩) := by
              ext o
              cases o with
              | none => rfl
              | some s => rfl
            rw [harg]
            exact (hprev k r).symm
          have hgn_step := hgn_diff (k : ℚ) x0
          rw [hHn_eval] at hgn_step
          push_cast
          linarith
        intro k
        suffices h0 : f k jn - (f 0 jn + MvPolynomial.eval (Option.elim' (k : ℚ) x0) gn) = 0 by
          linarith
        induction k using Int.induction_on with
        | zero =>
          simp only [Int.cast_zero, hgn0 x0, add_zero, sub_self]
        | succ m ihm =>
          have := hdiff_k (m : ℤ)
          simpa [Int.cast_natCast] using this.trans ihm
        | pred m ihm =>
          have := hdiff_k (-(m : ℤ) - 1)
          have heq : (-(m : ℤ) - 1) + 1 = -(m : ℤ) := by ring
          rw [heq] at this
          exact this.symm.trans ihm
      intro k j
      refine Fin.lastCases ?_ ?_ j
      · simpa [Rnext] using hstep_n k
      · intro r
        simpa [Rnext] using hprev k r
  obtain ⟨Rm, hRm⟩ := hprefix m le_rfl
  exact ⟨Rm, hRm⟩



/-! ### Part 4: Coordinate equivalence, prefix products, and Hall's polynomial theorem -/

section HallPoly

open Subgroup Polynomial MvPolynomial
open scoped commutatorElement

noncomputable def CentralSeries.tail {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) : CentralSeries (cs.sub 1) d where
  u j := ⟨cs.u j.succ, cs.sub_antitone
    (show (1 : Fin (d + 2)) ≤ j.succ.castSucc from Nat.succ_le_succ (Nat.zero_le j.val))
    (cs.u_mem j.succ)⟩
  sub k := (cs.sub k.succ).comap (cs.sub 1).subtype
  sub_zero := by ext x; exact ⟨fun _ => mem_top _, fun _ => x.2⟩
  sub_last := by
    ext x
    simp only [Fin.succ_last, mem_comap, coe_subtype, cs.sub_last, mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  sub_step i := comap_mono (cs.sub_step i.succ)
  u_mem i := cs.u_mem i.succ
  comm_mem i g x hx := cs.comm_mem i.succ g.1 x.1 hx
  split i x hx := by
    simpa only [mem_comap, coe_subtype, Subgroup.coe_mul, Subgroup.coe_zpow] using
      cs.split i.succ x.1 hx

private lemma CentralSeries.mem_sub_zero {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (x : Γ) : x ∈ cs.sub (0 : Fin (d + 1)).castSucc := by
  rw [Fin.castSucc_zero, cs.sub_zero]
  exact mem_top x

noncomputable def CentralSeries.headCoord {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (x : Γ) : ℤ :=
  Classical.choose (cs.split 0 x (cs.mem_sub_zero x))

noncomputable def CentralSeries.tailElem {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (x : Γ) : cs.sub 1 :=
  ⟨(cs.u 0) ^ (-cs.headCoord x) * x,
    (Classical.choose_spec (cs.split 0 x (cs.mem_sub_zero x))).1⟩

lemma CentralSeries.mul_headCoord_tailElem {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (x : Γ) :
    (cs.u 0) ^ (cs.headCoord x) * (cs.tailElem x).1 = x := by
  dsimp only [CentralSeries.tailElem]
  rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

lemma CentralSeries.headCoord_mul {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (a : ℤ) (h : cs.sub 1) :
    cs.headCoord ((cs.u 0) ^ a * h.1) = a := by
  have huniq := (Classical.choose_spec (cs.split 0 ((cs.u 0) ^ a * h.1) (cs.mem_sub_zero _))).2
  have ha : (cs.u 0) ^ (-a) * ((cs.u 0) ^ a * h.1) ∈ cs.sub (0 : Fin (d + 1)).succ := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    exact h.2
  exact (huniq a ha).symm

lemma CentralSeries.tailElem_mul {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (a : ℤ) (h : cs.sub 1) :
    cs.tailElem ((cs.u 0) ^ a * h.1) = h := by
  apply Subtype.ext
  dsimp only [CentralSeries.tailElem]
  rw [cs.headCoord_mul a h, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]

noncomputable def CentralSeries.coordEquiv :
    ∀ {d : ℕ} {Γ : Type} [Group Γ], CentralSeries Γ d → Γ ≃ (Fin d → ℤ)
  | 0, Γ, _, cs =>
    have h1 : ∀ x : Γ, x = 1 := fun x => by
      have hx : x ∈ cs.sub (Fin.last 0) := by
        change x ∈ cs.sub 0
        rw [cs.sub_zero]; exact mem_top x
      rwa [cs.sub_last, mem_bot] at hx
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 1
      left_inv := fun x => (h1 x).symm
      right_inv := fun v => funext fun i => i.elim0 }
  | d + 1, Γ, _, cs =>
    let eH := cs.tail.coordEquiv
    { toFun := fun x => Fin.cons (cs.headCoord x) (eH (cs.tailElem x))
      invFun := fun v => (cs.u 0) ^ (v 0) * (eH.symm (Fin.tail v)).1
      left_inv := fun x => by
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
        exact cs.mul_headCoord_tailElem x
      right_inv := fun v => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, cs.headCoord_mul]
        · intro j
          simp only [Fin.cons_succ, cs.tailElem_mul, Equiv.apply_symm_apply]
          rfl }

lemma CentralSeries.coordEquiv_apply_zero {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (x : Γ) :
    cs.coordEquiv x 0 = cs.headCoord x := rfl

lemma CentralSeries.coordEquiv_apply_succ {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (x : Γ) (j : Fin d) :
    cs.coordEquiv x j.succ = cs.tail.coordEquiv (cs.tailElem x) j := rfl

lemma CentralSeries.coordEquiv_mul_u0_zero {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (a : ℤ) (h : cs.sub 1) :
    cs.coordEquiv ((cs.u 0) ^ a * h.1) 0 = a :=
  cs.headCoord_mul a h

lemma CentralSeries.coordEquiv_mul_u0_succ {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (a : ℤ) (h : cs.sub 1) (j : Fin d) :
    cs.coordEquiv ((cs.u 0) ^ a * h.1) j.succ = cs.tail.coordEquiv h j := by
  rw [cs.coordEquiv_apply_succ, cs.tailElem_mul]

lemma CentralSeries.coordEquiv_one :
    ∀ {d : ℕ} {Γ : Type} [Group Γ] (cs : CentralSeries Γ d) (j : Fin d),
      cs.coordEquiv 1 j = 0
  | 0, _, _, _, j => j.elim0
  | d + 1, Γ, _, cs, j => by
    have h1 : (1 : Γ) = (cs.u 0) ^ (0 : ℤ) * (1 : cs.sub 1).1 := by simp
    rw [h1]
    refine Fin.cases ?_ ?_ j
    · exact cs.coordEquiv_mul_u0_zero 0 1
    · intro r
      rw [cs.coordEquiv_mul_u0_succ 0 1 r]
      exact cs.tail.coordEquiv_one r

lemma CentralSeries.coordEquiv_symm_zero :
    ∀ {d : ℕ} {Γ : Type} [Group Γ] (cs : CentralSeries Γ d),
      cs.coordEquiv.symm 0 = 1 := by
  intro d Γ _ cs
  apply cs.coordEquiv.injective
  ext j
  rw [Equiv.apply_symm_apply, cs.coordEquiv_one]
  rfl

lemma CentralSeries.coordEquiv_symm_single :
    ∀ {d : ℕ} {Γ : Type} [Group Γ] (cs : CentralSeries Γ d) (i : Fin d) (z : ℤ),
      cs.coordEquiv.symm (Pi.single i z) = (cs.u i) ^ z
  | 0, _, _, _, i, _ => i.elim0
  | d + 1, Γ, _, cs, i, z => by
    refine Fin.cases ?_ ?_ i
    · change (cs.u 0) ^ (Pi.single (M := fun _ => ℤ) (0 : Fin (d + 1)) z 0) *
          (cs.tail.coordEquiv.symm (Fin.tail (Pi.single (M := fun _ => ℤ) (0 : Fin (d + 1)) z))).1 = (cs.u 0) ^ z
      have htail : Fin.tail (Pi.single (M := fun _ => ℤ) (0 : Fin (d + 1)) z) = 0 := by
        ext j
        change Pi.single (M := fun _ => ℤ) (0 : Fin (d + 1)) z j.succ = 0
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) z
      rw [Pi.single_eq_same, htail, cs.tail.coordEquiv_symm_zero]
      simp
    · intro j
      change (cs.u 0) ^ (Pi.single (M := fun _ => ℤ) j.succ z 0) *
          (cs.tail.coordEquiv.symm (Fin.tail (Pi.single (M := fun _ => ℤ) j.succ z))).1 = (cs.u j.succ) ^ z
      have h0 : Pi.single (M := fun _ => ℤ) j.succ z (0 : Fin (d + 1)) = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm z
      have htail : Fin.tail (Pi.single (M := fun _ => ℤ) j.succ z) = Pi.single (M := fun _ => ℤ) j z := by
        ext r
        change Pi.single (M := fun _ => ℤ) j.succ z r.succ = Pi.single (M := fun _ => ℤ) j z r
        by_cases hr : r = j
        · subst hr; simp
        · rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne (fun h => hr (Fin.succ_injective _ h))]
      rw [h0, zpow_zero, one_mul, htail, cs.tail.coordEquiv_symm_single j z]
      rfl

lemma CentralSeries.coordEquiv_mul_right_mem_sub :
    ∀ {d : ℕ} {Γ : Type} [Group Γ] (cs : CentralSeries Γ d)
      (k : Fin (d + 1)) (x w : Γ), w ∈ cs.sub k →
      ∀ j : Fin d, j.val < k.val → cs.coordEquiv (x * w) j = cs.coordEquiv x j
  | 0, _, _, _, _, _, _, _, j, _ => j.elim0
  | d + 1, Γ, _, cs, k, x, w, hw, j, hj => by
    revert hw hj
    refine Fin.cases ?_ ?_ k
    · intro _ hj0
      exact (Nat.not_lt_zero _ hj0).elim
    · intro m hwm hjm
      have hw1 : w ∈ cs.sub 1 :=
        cs.sub_antitone (show (1 : Fin (d + 2)) ≤ m.succ from Nat.succ_le_succ (Nat.zero_le m.val)) hwm
      have hx : x = (cs.u 0) ^ (cs.headCoord x) * (cs.tailElem x).1 :=
        (cs.mul_headCoord_tailElem x).symm
      have hxw : x * w = (cs.u 0) ^ (cs.headCoord x) * (cs.tailElem x * ⟨w, hw1⟩).1 := by
        conv_lhs => rw [hx]
        rw [Subgroup.coe_mul, mul_assoc]
      rw [hxw]
      revert hjm
      refine Fin.cases ?_ ?_ j
      · intro _
        rw [cs.coordEquiv_mul_u0_zero, cs.coordEquiv_apply_zero]
      · intro r hrm
        rw [cs.coordEquiv_mul_u0_succ, cs.coordEquiv_apply_succ]
        exact cs.tail.coordEquiv_mul_right_mem_sub m (cs.tailElem x) ⟨w, hw1⟩ hwm r
          (Nat.lt_of_succ_lt_succ hrm)

lemma CentralSeries.coordEquiv_mul_u_zpow :
    ∀ {d : ℕ} {Γ : Type} [Group Γ] (cs : CentralSeries Γ d)
      (x : Γ) (i : Fin d) (z : ℤ),
      (∀ j : Fin d, j < i → cs.coordEquiv (x * (cs.u i) ^ z) j = cs.coordEquiv x j) ∧
      cs.coordEquiv (x * (cs.u i) ^ z) i = cs.coordEquiv x i + z
  | 0, _, _, _, _, i, _ => i.elim0
  | d + 1, Γ, _, cs, x, i, z => by
    have hx : x = (cs.u 0) ^ (cs.headCoord x) * (cs.tailElem x).1 :=
      (cs.mul_headCoord_tailElem x).symm
    refine Fin.cases ?_ ?_ i
    · have hnorm : (cs.sub 1).Normal := cs.sub_normal 1
      have hconj_mem : (cs.u 0) ^ (-z) * (cs.tailElem x).1 * (cs.u 0) ^ z ∈ cs.sub 1 := by
        have h := hnorm.conj_mem (cs.tailElem x).1 (cs.tailElem x).2 ((cs.u 0) ^ (-z))
        simpa [zpow_neg] using h
      have hxw : x * (cs.u 0) ^ z =
          (cs.u 0) ^ (cs.headCoord x + z) *
            (⟨(cs.u 0) ^ (-z) * (cs.tailElem x).1 * (cs.u 0) ^ z, hconj_mem⟩ : cs.sub 1).1 := by
        conv_lhs => rw [hx]
        dsimp only
        rw [zpow_add, zpow_neg]
        group
      constructor
      · intro j hj
        exact (Fin.not_lt_zero j hj).elim
      · rw [hxw, cs.coordEquiv_mul_u0_zero, cs.coordEquiv_apply_zero]
    · intro r
      have hur : (cs.u r.succ) ^ z ∈ cs.sub 1 :=
        zpow_mem (cs.tail.u r).2 z
      have hxw : x * (cs.u r.succ) ^ z =
          (cs.u 0) ^ (cs.headCoord x) * (cs.tailElem x * (cs.tail.u r) ^ z).1 := by
        conv_lhs => rw [hx]
        rw [Subgroup.coe_mul, Subgroup.coe_zpow, mul_assoc]
        rfl
      have hih := cs.tail.coordEquiv_mul_u_zpow (cs.tailElem x) r z
      constructor
      · intro j hj
        rw [hxw]
        revert hj
        refine Fin.cases ?_ ?_ j
        · intro _
          rw [cs.coordEquiv_mul_u0_zero, cs.coordEquiv_apply_zero]
        · intro s hs
          rw [cs.coordEquiv_mul_u0_succ, cs.coordEquiv_apply_succ]
          exact hih.1 s (Fin.succ_lt_succ_iff.mp hs)
      · rw [hxw, cs.coordEquiv_mul_u0_succ, cs.coordEquiv_apply_succ]
        exact hih.2

/-! ### Prefix products and conjugation formula -/

def prefixProd {G : Type*} [Group G] {m : ℕ} (v : Fin m → G) (x : Fin m → ℤ) : ℕ → G
  | 0 => 1
  | k + 1 => if h : k < m then prefixProd v x k * (v ⟨k, h⟩) ^ (x ⟨k, h⟩) else prefixProd v x k

lemma prefixProd_map {G H : Type*} [Group G] [Group H] (φ : G →* H) {m : ℕ}
    (v : Fin m → G) (x : Fin m → ℤ) (k : ℕ) :
    φ (prefixProd v x k) = prefixProd (φ ∘ v) x k := by
  induction k with
  | zero => simp [prefixProd]
  | succ k ih =>
    simp only [prefixProd]
    split_ifs with h
    · rw [map_mul, map_zpow, ih]; rfl
    · exact ih

lemma prefixProd_cons {G : Type*} [Group G] {m : ℕ} (u0 : G) (us : Fin m → G)
    (a : ℤ) (xs : Fin m → ℤ) :
    ∀ k : ℕ, k ≤ m →
      prefixProd (Fin.cons u0 us) (Fin.cons a xs) (k + 1) = u0 ^ a * prefixProd us xs k
  | 0, _ => by simp [prefixProd]
  | k + 1, hk => by
    have hlt : k + 1 < m + 1 := Nat.succ_lt_succ hk
    have hlt' : k < m := hk
    have ih := prefixProd_cons u0 us a xs k (Nat.le_of_lt hlt')
    rw [prefixProd, dif_pos hlt, ih, prefixProd, dif_pos hlt', mul_assoc]
    rfl

lemma CentralSeries.coordEquiv_symm_eq_prefixProd :
    ∀ {d : ℕ} {Γ : Type} [Group Γ] (cs : CentralSeries Γ d) (x : Fin d → ℤ),
      cs.coordEquiv.symm x = prefixProd cs.u x d
  | 0, _, _, _, _ => rfl
  | d + 1, Γ, _, cs, x => by
    have hcons_u : Fin.cons (cs.u 0) (fun j : Fin d => (cs.tail.u j).1) = cs.u := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hcons_x : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have htail : (cs.tail.coordEquiv.symm (Fin.tail x)).1 =
        prefixProd (fun j : Fin d => (cs.tail.u j).1) (Fin.tail x) d := by
      rw [cs.tail.coordEquiv_symm_eq_prefixProd (Fin.tail x)]
      exact prefixProd_map (cs.sub 1).subtype cs.tail.u (Fin.tail x) d
    change (cs.u 0) ^ (x 0) * (cs.tail.coordEquiv.symm (Fin.tail x)).1 = prefixProd cs.u x (d + 1)
    rw [htail, ← prefixProd_cons (cs.u 0) (fun j : Fin d => (cs.tail.u j).1) (x 0) (Fin.tail x) d le_rfl,
      hcons_u, hcons_x]

lemma prefixProd_split {G : Type*} [Group G] {m : ℕ} (v : Fin m → G) (x : Fin m → ℤ)
    (k : ℕ) : ∀ n : ℕ, k ≤ n → n ≤ m →
      ∃ w : G, prefixProd v x n = prefixProd v x k * w ∧
        ∀ N : Subgroup G, (∀ r : Fin m, k ≤ r.val → v r ∈ N) → w ∈ N := by
  intro n
  induction n with
  | zero =>
    intro hkn _
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0
    exact ⟨1, by simp, fun N _ => one_mem N⟩
  | succ n ih =>
    intro hkn hnm
    by_cases h : k = n + 1
    · subst h
      exact ⟨1, by simp, fun N _ => one_mem N⟩
    · have hkn' : k ≤ n := by omega
      obtain ⟨w, hw_eq, hw_mem⟩ := ih hkn' (Nat.le_of_succ_le hnm)
      have hlt : n < m := Nat.lt_of_succ_le hnm
      refine ⟨w * (v ⟨n, hlt⟩) ^ (x ⟨n, hlt⟩), ?_, ?_⟩
      · rw [prefixProd, dif_pos hlt, hw_eq, mul_assoc]
      · intro N hN
        exact mul_mem (hw_mem N hN) (zpow_mem (hN ⟨n, hlt⟩ hkn') _)

noncomputable def CentralSeries.conjU0 {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (k : ℤ) : cs.sub 1 →* cs.sub 1 where
  toFun h := ⟨(cs.u 0) ^ k * h.1 * (cs.u 0) ^ (-k), by
    have hnorm := cs.sub_normal 1
    have hmem := hnorm.conj_mem h.1 h.2 ((cs.u 0) ^ k)
    simpa [zpow_neg] using hmem⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    change (cs.u 0) ^ k * (a.1 * b.1) * (cs.u 0) ^ (-k) =
      ((cs.u 0) ^ k * a.1 * (cs.u 0) ^ (-k)) * ((cs.u 0) ^ k * b.1 * (cs.u 0) ^ (-k))
    rw [zpow_neg]
    group

lemma CentralSeries.conjU0_zero {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (h : cs.sub 1) :
    cs.conjU0 0 h = h := by
  apply Subtype.ext; simp [CentralSeries.conjU0]

lemma CentralSeries.conjU0_add {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (a b : ℤ) (h : cs.sub 1) :
    cs.conjU0 (a + b) h = cs.conjU0 a (cs.conjU0 b h) := by
  apply Subtype.ext
  change (cs.u 0) ^ (a + b) * h.1 * (cs.u 0) ^ (-(a + b)) =
    (cs.u 0) ^ a * ((cs.u 0) ^ b * h.1 * (cs.u 0) ^ (-b)) * (cs.u 0) ^ (-a)
  have hneg : -(a + b) = -b + -a := by ring
  rw [zpow_add, hneg, zpow_add]
  group

lemma CentralSeries.coordEquiv_conjU0_one {Γ : Type} [Group Γ] {d : ℕ}
    (cs : CentralSeries Γ (d + 1)) (g : cs.sub 1) (j : Fin d) :
    let v : Fin d → cs.sub 1 := fun r => cs.conjU0 1 (cs.tail.u r)
    cs.tail.coordEquiv (cs.conjU0 1 g) j =
      cs.tail.coordEquiv g j + cs.tail.coordEquiv (prefixProd v (cs.tail.coordEquiv g) j.val) j := by
  intro v
  set x := cs.tail.coordEquiv g
  have hg_eq : g = prefixProd cs.tail.u x d := by
    rw [← cs.tail.coordEquiv_symm_eq_prefixProd x]
    exact (cs.tail.coordEquiv.symm_apply_apply g).symm
  have hαg : cs.conjU0 1 g = prefixProd v x d := by
    conv_lhs => rw [hg_eq]
    exact prefixProd_map (cs.conjU0 1) cs.tail.u x d
  have hv_mem : ∀ r : Fin d, v r ∈ cs.tail.sub r.castSucc := by
    intro r
    change (cs.u 0) ^ (1 : ℤ) * cs.u r.succ * (cs.u 0) ^ (-(1 : ℤ)) ∈ cs.sub r.succ.castSucc
    have hnorm := cs.sub_normal r.succ.castSucc
    simpa [zpow_neg] using hnorm.conj_mem (cs.u r.succ) (cs.u_mem r.succ) (cs.u 0)
  have hdiff_mem : ((cs.tail.u j) ^ (x j))⁻¹ * (v j) ^ (x j) ∈ cs.tail.sub j.succ := by
    let N := cs.tail.sub j.succ
    have : N.Normal := cs.tail.sub_normal j.succ
    have h1 : (cs.tail.u j)⁻¹ * v j ∈ N := by
      change (cs.u j.succ)⁻¹ * ((cs.u 0) ^ (1 : ℤ) * cs.u j.succ * (cs.u 0) ^ (-(1 : ℤ))) ∈
        cs.sub j.succ.succ
      have hcomm : ⁅cs.u 0, cs.u j.succ⁆ ∈ cs.sub j.succ.succ :=
        cs.comm_mem j.succ (cs.u 0) (cs.u j.succ) (cs.u_mem j.succ)
      have hnorm2 := cs.sub_normal j.succ.succ
      have hconj := hnorm2.conj_mem ⁅cs.u 0, cs.u j.succ⁆ hcomm (cs.u j.succ)⁻¹
      have heq : (cs.u j.succ)⁻¹ * ⁅cs.u 0, cs.u j.succ⁆ * ((cs.u j.succ)⁻¹)⁻¹ =
          (cs.u j.succ)⁻¹ * ((cs.u 0) ^ (1 : ℤ) * cs.u j.succ * (cs.u 0) ^ (-(1 : ℤ))) := by
        simp only [commutatorElement_def, zpow_one, zpow_neg, inv_inv]
        group
      rwa [heq] at hconj
    have hq : (QuotientGroup.mk (cs.tail.u j) : cs.sub 1 ⧸ N) = QuotientGroup.mk (v j) :=
      QuotientGroup.eq.mpr h1
    have hqz : (QuotientGroup.mk ((cs.tail.u j) ^ (x j)) : cs.sub 1 ⧸ N) =
        QuotientGroup.mk ((v j) ^ (x j)) := by
      rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hq]
    exact QuotientGroup.eq.mp hqz
  obtain ⟨w_tail, hw_eq, hw_mem⟩ := prefixProd_split v x (j.val + 1) d j.isLt le_rfl
  have hw_tail_mem : w_tail ∈ cs.tail.sub j.succ := by
    refine hw_mem (cs.tail.sub j.succ) fun r hr => ?_
    exact cs.tail.sub_antitone (show j.succ ≤ r.castSucc from hr) (hv_mem r)
  set w_mid : cs.sub 1 := ((cs.tail.u j) ^ (x j))⁻¹ * (v j) ^ (x j)
  have hstep : prefixProd v x (j.val + 1) = prefixProd v x j.val * (v j) ^ (x j) := by
    simp [prefixProd, j.isLt]
  have hfactor : cs.conjU0 1 g =
      (prefixProd v x j.val * (cs.tail.u j) ^ (x j)) * (w_mid * w_tail) := by
    rw [hαg, hw_eq, hstep]
    have hvj : (v j) ^ (x j) = (cs.tail.u j) ^ (x j) * w_mid := by
      dsimp only [w_mid]; group
    rw [hvj]
    group
  rw [hfactor]
  have hdrop := cs.tail.coordEquiv_mul_right_mem_sub j.succ
    (prefixProd v x j.val * (cs.tail.u j) ^ (x j)) (w_mid * w_tail)
    (mul_mem hdiff_mem hw_tail_mem) j (Nat.lt_succ_self j.val)
  rw [hdrop, (cs.tail.coordEquiv_mul_u_zpow (prefixProd v x j.val) j (x j)).2, add_comm]

/-! ### Main Hall Polynomial Theorem by induction on Malcev length `d` -/

private noncomputable def stepMulPoly {d : ℕ}
    (SH : ∀ j : Fin d, MvPolynomial (Fin j.val ⊕ Fin j.val) ℚ)
    (Rconj : ∀ j : Fin d, MvPolynomial (Option (Fin j.val)) ℚ)
    (i : Fin d) : MvPolynomial (Fin (i.val + 1) ⊕ Fin (i.val + 1)) ℚ :=
  let subLeft : Option (Fin i.val) → MvPolynomial (Fin (i.val + 1) ⊕ Fin (i.val + 1)) ℚ :=
    Option.elim' (-MvPolynomial.X (Sum.inr 0)) (fun r => MvPolynomial.X (Sum.inl r.succ))
  let conjPoly : Fin i.val → MvPolynomial (Fin (i.val + 1) ⊕ Fin (i.val + 1)) ℚ := fun r =>
    MvPolynomial.X (Sum.inl r.succ) +
      MvPolynomial.bind₁
        (Option.elim' (-MvPolynomial.X (Sum.inr 0))
          (fun s : Fin r.val => MvPolynomial.X (Sum.inl ⟨s.val + 1, Nat.succ_lt_succ (lt_trans s.isLt r.isLt)⟩)))
        (Rconj ⟨r.val, lt_trans r.isLt i.isLt⟩)
  MvPolynomial.bind₁ subLeft (Rconj i) +
    MvPolynomial.bind₁
      (Sum.elim conjPoly (fun r : Fin i.val => MvPolynomial.X (Sum.inr r.succ)))
      (SH i)

private lemma eval_stepMulPoly {d : ℕ}
    (SH : ∀ j : Fin d, MvPolynomial (Fin j.val ⊕ Fin j.val) ℚ)
    (Rconj : ∀ j : Fin d, MvPolynomial (Option (Fin j.val)) ℚ)
    (i : Fin d)
    (vx vy : Fin (i.val + 1) → ℚ) (vc : Fin i.val → ℚ)
    (hvc : ∀ r : Fin i.val,
      vc r = vx r.succ +
        MvPolynomial.eval
          (Option.elim' (-vy 0) (fun s : Fin r.val => vx ⟨s.val + 1, Nat.succ_lt_succ (lt_trans s.isLt r.isLt)⟩))
          (Rconj ⟨r.val, lt_trans r.isLt i.isLt⟩)) :
    MvPolynomial.eval (Sum.elim vx vy) (stepMulPoly SH Rconj i) =
      MvPolynomial.eval (Option.elim' (-vy 0) (fun r : Fin i.val => vx r.succ)) (Rconj i) +
        MvPolynomial.eval (Sum.elim vc (fun r : Fin i.val => vy r.succ)) (SH i) := by
  unfold stepMulPoly
  rw [map_add, eval_bind₁_eq, eval_bind₁_eq]
  congr 1
  · refine congrArg (fun fn => MvPolynomial.eval fn (Rconj i)) ?_
    ext o
    cases o <;> simp
  · refine congrArg (fun fn => MvPolynomial.eval fn (SH i)) ?_
    ext s
    cases s with
    | inl r =>
      simp only [Sum.elim_inl, map_add, MvPolynomial.eval_X, eval_bind₁_eq]
      rw [hvc r]
      congr 1
      refine congrArg (fun fn => MvPolynomial.eval fn (Rconj ⟨r.val, lt_trans r.isLt i.isLt⟩)) ?_
      ext o
      cases o <;> simp
    | inr r =>
      simp

lemma hall_poly_of_centralSeries :
    ∀ (d : ℕ) (Γ : Type) [Group Γ] (cs : CentralSeries Γ d),
      (∃ S : ∀ j : Fin d, MvPolynomial (Fin j.val ⊕ Fin j.val) ℚ,
        ∀ x y : Γ, ∀ j : Fin d,
          (cs.coordEquiv (x * y) j : ℚ) =
            (cs.coordEquiv x j : ℚ) + (cs.coordEquiv y j : ℚ) +
              MvPolynomial.eval
                (Sum.elim
                  (fun r : Fin j.val => (cs.coordEquiv x ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℚ))
                  (fun r : Fin j.val => (cs.coordEquiv y ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℚ)))
                (S j)) ∧
      (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
        ∀ x : Γ, ∀ j : Fin d,
          (cs.coordEquiv x⁻¹ j : ℚ) =
            MvPolynomial.eval (fun r : Fin d => (cs.coordEquiv x r : ℚ)) (Q j))
  | 0, _, _, _ => ⟨⟨fun j => j.elim0, fun _ _ j => j.elim0⟩, ⟨fun j => j.elim0, fun _ j => j.elim0⟩⟩
  | d + 1, Γ, _, cs => by
    let H := cs.sub 1
    let eH := cs.tail.coordEquiv
    obtain ⟨⟨SH, hSH⟩, ⟨QH, hQH⟩⟩ := hall_poly_of_centralSeries d H cs.tail
    -- Full multiplication polynomial on H
    let PH : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ := fun j =>
      MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j) +
        MvPolynomial.rename (Sum.map (fun r : Fin j.val => ⟨r.val, lt_trans r.isLt j.isLt⟩)
          (fun r : Fin j.val => ⟨r.val, lt_trans r.isLt j.isLt⟩)) (SH j)
    have hPH : ∀ a b : H, ∀ j : Fin d,
        (eH (a * b) j : ℚ) =
          MvPolynomial.eval (Sum.elim (fun r => (eH a r : ℚ)) (fun r => (eH b r : ℚ))) (PH j) := by
      intro a b j
      dsimp only [PH]
      rw [map_add, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename]
      have harg : (Sum.elim (fun r => (eH a r : ℚ)) (fun r => (eH b r : ℚ)) ∘
          Sum.map (fun r : Fin j.val => ⟨r.val, lt_trans r.isLt j.isLt⟩)
            (fun r : Fin j.val => ⟨r.val, lt_trans r.isLt j.isLt⟩)) =
          Sum.elim (fun r : Fin j.val => (eH a ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℚ))
            (fun r : Fin j.val => (eH b ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℚ)) := by
        ext s; cases s <;> rfl
      rw [harg]
      exact hSH a b j
    -- Step A: For any fixed w : H, coordinates of w ^ t are polynomials in t
    have hpow_poly : ∀ w : H, ∃ Pw : Fin d → MvPolynomial Unit ℚ,
        ∀ (t : ℤ) (j : Fin d),
          (eH (w ^ t) j : ℚ) = MvPolynomial.eval (fun _ => (t : ℚ)) (Pw j) := by
      intro w
      let Rw : ∀ j : Fin d, MvPolynomial (Fin j.val) ℚ := fun j =>
        MvPolynomial.C (eH w j : ℚ) +
          MvPolynomial.bind₁
            (Sum.elim (fun r : Fin j.val => MvPolynomial.X r)
              (fun r : Fin j.val => MvPolynomial.C (eH w ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℚ)))
            (SH j)
      obtain ⟨R'w, hR'w⟩ := strictTriangular_iterate_poly Rw
      refine ⟨fun j => MvPolynomial.bind₁ (Option.elim' (MvPolynomial.X ()) (fun _ => 0)) (R'w j), ?_⟩
      intro t j
      let f : ℤ → Fin d → ℚ := fun k i => (eH (w ^ k) i : ℚ)
      have hf : ∀ (k : ℤ) (i : Fin d),
          f (k + 1) i = f k i +
            MvPolynomial.eval (fun r : Fin i.val => f k ⟨r.val, lt_trans r.isLt i.isLt⟩) (Rw i) := by
        intro k i
        dsimp only [f, Rw]
        rw [zpow_add_one, hSH (w ^ k) w i, map_add, MvPolynomial.eval_C, eval_bind₁_eq]
        have harg : (fun s => MvPolynomial.eval (fun r : Fin i.val => (eH (w ^ k) ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
            (Sum.elim (fun r : Fin i.val => MvPolynomial.X r)
              (fun r : Fin i.val => MvPolynomial.C (eH w ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)) s)) =
            Sum.elim (fun r : Fin i.val => (eH (w ^ k) ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
              (fun r : Fin i.val => (eH w ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)) := by
          ext s; cases s <;> simp
        rw [harg]
        ring
      have hres := hR'w f hf t j
      have hf0 : ∀ i : Fin d, f 0 i = 0 := fun i => by
        dsimp only [f]
        rw [zpow_zero, cs.tail.coordEquiv_one]
        simp
      rw [hf0 j, zero_add] at hres
      change f t j = _
      rw [hres, eval_bind₁_eq]
      refine congrArg (fun g => MvPolynomial.eval g (R'w j)) ?_
      ext o
      cases o with
      | none => simp
      | some r => simp [hf0 ⟨r.val, lt_trans r.isLt j.isLt⟩]
    -- Step B: Prefix products of v_r = conjU0 1 (u_{r+1}) are polynomials
    let v : Fin d → H := fun r => cs.conjU0 1 (cs.tail.u r)
    choose Pv hPv using fun r : Fin d => hpow_poly (v r)
    have hprod_poly : ∀ (k : ℕ) (hk : k ≤ d),
        ∃ Pk : Fin d → MvPolynomial (Fin k) ℚ,
          ∀ (x : Fin d → ℤ) (j : Fin d),
            (eH (prefixProd v x k) j : ℚ) =
              MvPolynomial.eval (fun r : Fin k => (x ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : ℚ)) (Pk j) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => 0, fun x j => ?_⟩
        change (cs.tail.coordEquiv 1 j : ℚ) = 0
        rw [cs.tail.coordEquiv_one]
        simp
      | succ k ih =>
        intro hk
        obtain ⟨Pk, hPk⟩ := ih (Nat.le_of_succ_le hk)
        have hlt : k < d := Nat.lt_of_succ_le hk
        let Pnext : Fin d → MvPolynomial (Fin (k + 1)) ℚ := fun j =>
          MvPolynomial.bind₁
            (Sum.elim
              (fun s : Fin d => MvPolynomial.rename Fin.castSucc (Pk s))
              (fun s : Fin d => MvPolynomial.rename (fun _ : Unit => Fin.last k) (Pv ⟨k, hlt⟩ s)))
            (PH j)
        refine ⟨Pnext, fun x j => ?_⟩
        have hstep : prefixProd v x (k + 1) = prefixProd v x k * (v ⟨k, hlt⟩) ^ (x ⟨k, hlt⟩) := by
          rw [prefixProd, dif_pos hlt]
        rw [hstep, hPH, eval_bind₁_eq]
        refine congrArg (fun g => MvPolynomial.eval g (PH j)) ?_
        ext s
        cases s with
        | inl s =>
          simp only [Sum.elim_inl, MvPolynomial.eval_rename]
          exact hPk x s
        | inr s =>
          simp only [Sum.elim_inr, MvPolynomial.eval_rename]
          exact hPv ⟨k, hlt⟩ (x ⟨k, hlt⟩) s
    -- Step C: Iterates of conjugation conjU0 k g are strictly triangular polynomials
    choose ProdPoly hProdPoly using fun j : Fin d => hprod_poly j.val (Nat.le_of_lt j.isLt)
    let Rα : ∀ j : Fin d, MvPolynomial (Fin j.val) ℚ := fun j => ProdPoly j j
    obtain ⟨Rconj, hRconj_raw⟩ := strictTriangular_iterate_poly Rα
    have hRconj : ∀ (k : ℤ) (g : H) (j : Fin d),
        (eH (cs.conjU0 k g) j : ℚ) =
          (eH g j : ℚ) +
            MvPolynomial.eval
              (Option.elim' (k : ℚ) (fun r : Fin j.val => (eH g ⟨r.val, lt_trans r.isLt j.isLt⟩ : ℚ)))
              (Rconj j) := by
      intro k g j
      let f : ℤ → Fin d → ℚ := fun t i => (eH (cs.conjU0 t g) i : ℚ)
      have hf : ∀ (t : ℤ) (i : Fin d),
          f (t + 1) i = f t i +
            MvPolynomial.eval (fun r : Fin i.val => f t ⟨r.val, lt_trans r.isLt i.isLt⟩) (Rα i) := by
        intro t i
        dsimp only [f, Rα]
        have hadd : cs.conjU0 (t + 1) g = cs.conjU0 1 (cs.conjU0 t g) := by
          rw [add_comm t 1]; exact cs.conjU0_add 1 t g
        rw [hadd]
        have hstep := cs.coordEquiv_conjU0_one (cs.conjU0 t g) i
        have hcast : (eH (cs.conjU0 1 (cs.conjU0 t g)) i : ℚ) =
            (eH (cs.conjU0 t g) i : ℚ) +
              (eH (prefixProd v (eH (cs.conjU0 t g)) i.val) i : ℚ) := by
          exact_mod_cast hstep
        rw [hcast, hProdPoly i (eH (cs.conjU0 t g)) i]
      have hres := hRconj_raw f hf k j
      simpa [f, cs.conjU0_zero] using hres
    -- Step D: Assemble S for Γ = ⟨u_0⟩ ⋉ H
    let S : ∀ j : Fin (d + 1), MvPolynomial (Fin j.val ⊕ Fin j.val) ℚ :=
      Fin.cases 0 (stepMulPoly SH Rconj)
    -- Step E: Assemble Q for Γ
    let Q : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℚ :=
      Fin.cases (-MvPolynomial.X 0) fun i =>
        MvPolynomial.rename Fin.succ (QH i) +
          MvPolynomial.bind₁
            (Option.elim' (MvPolynomial.X 0)
              (fun r : Fin i.val => MvPolynomial.rename Fin.succ (QH ⟨r.val, lt_trans r.isLt i.isLt⟩)))
            (Rconj i)
    refine ⟨⟨S, ?_⟩, ⟨Q, ?_⟩⟩
    · intro x y j
      set a : ℤ := cs.headCoord x
      set g : H := cs.tailElem x
      set b : ℤ := cs.headCoord y
      set h : H := cs.tailElem y
      have hx : x = (cs.u 0) ^ a * g.1 := (cs.mul_headCoord_tailElem x).symm
      have hy : y = (cs.u 0) ^ b * h.1 := (cs.mul_headCoord_tailElem y).symm
      have hxy : x * y = (cs.u 0) ^ (a + b) * (cs.conjU0 (-b) g * h).1 := by
        conv_lhs => rw [hx, hy]
        change (cs.u 0) ^ a * g.1 * ((cs.u 0) ^ b * h.1) =
          (cs.u 0) ^ (a + b) * (((cs.u 0) ^ (-b) * g.1 * (cs.u 0) ^ (- -b)) * h.1)
        rw [neg_neg, zpow_add]
        have hb0 : (cs.u 0) ^ b * (cs.u 0) ^ (-b) = 1 := by rw [← zpow_add]; simp
        calc (cs.u 0) ^ a * g.1 * ((cs.u 0) ^ b * h.1)
            = (cs.u 0) ^ a * (((cs.u 0) ^ b * (cs.u 0) ^ (-b)) * g.1 * (cs.u 0) ^ b * h.1) := by
              rw [hb0]; group
          _ = (cs.u 0) ^ a * (cs.u 0) ^ b * ((cs.u 0) ^ (-b) * g.1 * (cs.u 0) ^ b * h.1) := by
              group
      refine Fin.cases ?_ ?_ j
      · rw [hxy, cs.coordEquiv_mul_u0_zero, cs.coordEquiv_apply_zero, cs.coordEquiv_apply_zero]
        have hS0 : S 0 = 0 := rfl
        rw [hS0, map_zero, add_zero, Int.cast_add]
      · intro i
        rw [hxy, cs.coordEquiv_mul_u0_succ, cs.coordEquiv_apply_succ, cs.coordEquiv_apply_succ]
        rw [hSH (cs.conjU0 (-b) g) h i, hRconj (-b) g i]
        have hS_i : S i.succ = stepMulPoly SH Rconj i := by simp [S]
        rw [hS_i]
        have heval_raw := eval_stepMulPoly SH Rconj i
          (fun r : Fin (i.val + 1) => (cs.coordEquiv x ⟨r.val, lt_trans r.isLt i.succ.isLt⟩ : ℚ))
          (fun r : Fin (i.val + 1) => (cs.coordEquiv y ⟨r.val, lt_trans r.isLt i.succ.isLt⟩ : ℚ))
          (fun r : Fin i.val => (eH (cs.conjU0 (-b) g) ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
          (fun r => by
            rw [hRconj (-b) g ⟨r.val, lt_trans r.isLt i.isLt⟩]
            congr 1)
        have hleft' :
            MvPolynomial.eval
              (Option.elim' (-(cs.coordEquiv y ⟨(0 : Fin (i.val + 1)).val, lt_trans (0 : Fin (i.val + 1)).isLt i.succ.isLt⟩ : ℚ))
                (fun r : Fin i.val => (cs.coordEquiv x ⟨r.succ.val, lt_trans r.succ.isLt i.succ.isLt⟩ : ℚ)))
              (Rconj i) =
            MvPolynomial.eval
              (Option.elim' ((-b : ℤ) : ℚ) (fun r : Fin i.val => (eH g ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)))
              (Rconj i) := by
          refine congrArg (fun fn => MvPolynomial.eval fn (Rconj i)) ?_
          ext o
          cases o with
          | none => simp [b, cs.coordEquiv_apply_zero]
          | some r => rfl
        have hright' :
            MvPolynomial.eval
              (Sum.elim
                (fun r : Fin i.val => (eH (cs.conjU0 (-b) g) ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
                (fun r : Fin i.val => (cs.coordEquiv y ⟨r.succ.val, lt_trans r.succ.isLt i.succ.isLt⟩ : ℚ)))
              (SH i) =
            MvPolynomial.eval
              (Sum.elim
                (fun r : Fin i.val => (eH (cs.conjU0 (-b) g) ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
                (fun r : Fin i.val => (eH h ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)))
              (SH i) := by
          refine congrArg (fun fn => MvPolynomial.eval fn (SH i)) ?_
          ext s
          cases s <;> rfl
        have heval_eq :
            MvPolynomial.eval
              (Sum.elim
                (fun r : Fin i.succ.val => (cs.coordEquiv x ⟨r.val, lt_trans r.isLt i.succ.isLt⟩ : ℚ))
                (fun r : Fin i.succ.val => (cs.coordEquiv y ⟨r.val, lt_trans r.isLt i.succ.isLt⟩ : ℚ)))
              (stepMulPoly SH Rconj i) =
            MvPolynomial.eval
              (Option.elim' ((-b : ℤ) : ℚ) (fun r : Fin i.val => (eH g ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)))
              (Rconj i) +
            MvPolynomial.eval
              (Sum.elim
                (fun r : Fin i.val => (eH (cs.conjU0 (-b) g) ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
                (fun r : Fin i.val => (eH h ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)))
              (SH i) := by
          exact heval_raw.trans (by rw [hleft', hright'])
        rw [heval_eq]
        ring
    · intro x j
      set a : ℤ := cs.headCoord x
      set g : H := cs.tailElem x
      have hx : x = (cs.u 0) ^ a * g.1 := (cs.mul_headCoord_tailElem x).symm
      have hxinv : x⁻¹ = (cs.u 0) ^ (-a) * (cs.conjU0 a g⁻¹).1 := by
        conv_lhs => rw [hx]
        change ((cs.u 0) ^ a * g.1)⁻¹ = (cs.u 0) ^ (-a) * ((cs.u 0) ^ a * g.1⁻¹ * (cs.u 0) ^ (-a))
        rw [mul_inv_rev, zpow_neg]
        group
      refine Fin.cases ?_ ?_ j
      · rw [hxinv, cs.coordEquiv_mul_u0_zero]
        simp [Q, cs.coordEquiv_apply_zero, a]
      · intro i
        rw [hxinv, cs.coordEquiv_mul_u0_succ, hRconj a g⁻¹ i]
        dsimp only [Q]
        simp only [Fin.cases_succ, map_add, MvPolynomial.eval_rename, eval_bind₁_eq]
        rw [hQH g i]
        congr 1
        refine congrArg (fun fn => MvPolynomial.eval fn (Rconj i)) ?_
        ext o
        cases o with
        | none =>
          simp only [Option.elim'_none, MvPolynomial.eval_X]
          rfl
        | some r =>
          simp only [Option.elim'_some, MvPolynomial.eval_rename]
          exact hQH g ⟨r.val, lt_trans r.isLt i.isLt⟩

theorem hall_coordinates_of_nilpotent
    (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [IsMulTorsionFree Γ] :
    ∃ (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),
    (∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,
      ∀ x y : Γ, ∀ i, (e (x * y) i : ℚ) = MvPolynomial.eval
        (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧
    (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
      ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧
    ∀ (x : Γ) (i : Fin d) (z : ℤ),
      let y := e (x * e.symm (Pi.single i z))
      (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z := by
  obtain ⟨d, ⟨cs⟩⟩ := exists_centralSeries Γ
  obtain ⟨⟨S, hS⟩, ⟨Q, hQ⟩⟩ := hall_poly_of_centralSeries d Γ cs
  refine ⟨d, cs.coordEquiv, ?_, ⟨Q, hQ⟩, ?_⟩
  · refine ⟨fun i => MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i) +
        MvPolynomial.rename
          (Sum.map (fun r : Fin i.val => ⟨r.val, lt_trans r.isLt i.isLt⟩)
            (fun r : Fin i.val => ⟨r.val, lt_trans r.isLt i.isLt⟩))
          (S i), ?_⟩
    intro x y i
    rw [map_add, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    have harg : (Sum.elim (fun j => (cs.coordEquiv x j : ℚ)) (fun j => (cs.coordEquiv y j : ℚ)) ∘
        Sum.map (fun r : Fin i.val => ⟨r.val, lt_trans r.isLt i.isLt⟩)
          (fun r : Fin i.val => ⟨r.val, lt_trans r.isLt i.isLt⟩)) =
        Sum.elim (fun r : Fin i.val => (cs.coordEquiv x ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ))
          (fun r : Fin i.val => (cs.coordEquiv y ⟨r.val, lt_trans r.isLt i.isLt⟩ : ℚ)) := by
      ext s; cases s <;> rfl
    rw [harg]
    exact hS x y i
  · intro x i z
    dsimp only
    rw [cs.coordEquiv_symm_single i z]
    exact cs.coordEquiv_mul_u_zpow x i z

end HallPoly


end MalcevProof

private theorem childA : OMA.R_mo_233002_R1_H1_R1.H1 :=
  MalcevProof.hall_coordinates_of_nilpotent


-- Step mo-233002.R1.H1.R1.H2: hypothesis H2 of reduction mo-233002.R1.H1.R1
-- Credit: @chrisneeley
-- H2 := ∀ (Γ : Type) [Group Γ] [Group.IsNilpotent Γ] (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),     ((∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,       ∀ x y : Γ, ∀ i, (e (x*y) i : ℚ) = MvPolynomial.eval         (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧     (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,       ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧     ∀ (x : Γ) (i : Fin d) (z : ℤ),       let y := e (x * e.symm (Pi.single i z))       (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z) →     ∃ op : Group (EuclideanSpace ℝ (Fin d)),       let N := EuclideanSpace ℝ (Fin d)       letI : Group N := op       let grid := fun v : Fin d → ℤ => WithLp.toLp 2 (fun i => (v i : ℝ))       LieGroup (modelWithCornersSelf ℝ N) ∞ N ∧ Group.IsNilpotent N ∧       (∀ x y : Γ, grid (e (x*y)) = grid (e x) * grid (e y)) ∧       ∀ (x : N) (i : Fin d) (z : ℤ),         let y := x * grid (Pi.single i z)         (∀ j : Fin d, j < i → y j = x j) ∧ y i = x i + z

namespace Mo233002H2

open MvPolynomial
open scoped ContDiff Manifold commutatorElement

variable {d : ℕ}

noncomputable def mulF {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (x y : Fin d → A) : Fin d → A :=
  fun i => aeval (Sum.elim x y) (P i)

noncomputable def invF {A : Type*} [CommRing A] [Algebra ℚ A]
    (Q : Fin d → MvPolynomial (Fin d) ℚ) (x : Fin d → A) : Fin d → A :=
  fun i => aeval x (Q i)

lemma map_mulF {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (x y : Fin d → A) :
    (fun i => φ (mulF P x y i)) = mulF P (fun i => φ (x i)) (fun i => φ (y i)) := by
  funext i
  simp only [mulF, comp_aeval_apply]
  congr 2
  funext s
  cases s <;> rfl

lemma map_invF {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (Q : Fin d → MvPolynomial (Fin d) ℚ) (x : Fin d → A) :
    (fun i => φ (invF Q x i)) = invF Q (fun i => φ (x i)) := by
  funext i
  simp only [invF, comp_aeval_apply]

lemma transfer {σ : Type*} {p q : MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℤ, aeval (fun s => (v s : ℝ)) p = aeval (fun s => (v s : ℝ)) q)
    (x : σ → ℝ) : aeval x p = aeval x q := by
  have key : ∀ (y : σ → ℝ) (r : MvPolynomial σ ℚ),
      eval y (map (algebraMap ℚ ℝ) r) = aeval y r := by
    intro y r
    rw [eval_map, aeval_def]
  have heq : map (algebraMap ℚ ℝ) p = map (algebraMap ℚ ℝ) q := by
    refine funext_set (fun _ => Set.range ((↑) : ℤ → ℝ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) ?_
    intro y hy
    choose v hv using fun s => hy s (Set.mem_univ s)
    have : y = fun s => (v s : ℝ) := funext fun s => (hv s).symm
    rw [this, key, key]
    exact h v
  rw [← key, ← key, heq]

lemma transferF {σ : Type*} {p q : Fin d → MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℤ, (fun i => aeval (fun s => (v s : ℝ)) (p i)) =
      (fun i => aeval (fun s => (v s : ℝ)) (q i)))
    (x : σ → ℝ) : (fun i => aeval x (p i)) = (fun i => aeval x (q i)) :=
  funext fun i => transfer (fun v => congrFun (h v) i) x

def word {G : Type*} (c : G → G → G) : (n : ℕ) → G → (Fin n → G) → G
  | 0, x, _ => x
  | n + 1, x, ys => word c n (c x (ys 0)) (fun k => ys k.succ)

lemma map_word {G H : Type*} (f : G → H) (c : G → G → G) (c' : H → H → H)
    (hc : ∀ a b, f (c a b) = c' (f a) (f b)) :
    ∀ (n : ℕ) (x : G) (ys : Fin n → G), f (word c n x ys) = word c' n (f x) (fun k => f (ys k))
  | 0, _, _ => rfl
  | n + 1, x, ys => by
    simp only [word]
    rw [map_word f c c' hc n, hc]

lemma mem_upper_iff {G : Type*} [Group G] :
    ∀ (n : ℕ) (x : G), x ∈ Subgroup.upperCentralSeries G n ↔
      ∀ ys : Fin n → G, word (fun a b => ⁅a, b⁆) n x ys = 1
  | 0, x => by
    simp [word]
  | n + 1, x => by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    constructor
    · intro h ys
      exact (mem_upper_iff n _).mp (h (ys 0)) _
    · intro h y
      refine (mem_upper_iff n _).mpr fun ys => ?_
      have := h (Fin.cons y ys)
      simpa [word] using this

lemma contDiff_aeval {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → σ → ℝ) (hf : ∀ s, ContDiff ℝ ∞ fun x => f x s) (p : MvPolynomial σ ℚ) :
    ContDiff ℝ ∞ fun x => aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hf s)

lemma cast_eval {σ : Type*} (v : σ → ℤ) (p : MvPolynomial σ ℚ) :
    ((eval (fun s => (v s : ℚ)) p : ℚ) : ℝ) = aeval (fun s => (v s : ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

end Mo233002H2

open Mo233002H2 MvPolynomial in
open scoped ContDiff Manifold commutatorElement in
private theorem childB : OMA.R_mo_233002_R1_H1_R1.H2 := by
  intro Γ _ _ d e ⟨⟨P, hP⟩, ⟨Q, hQ⟩, hT⟩
  let R : Γ → Fin d → ℝ := fun x i => (e x i : ℝ)
  have hR : ∀ x y, R (x * y) = mulF P (R x) (R y) := by
    intro x y
    funext i
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hP x y i)
    have h2 := cast_eval (Sum.elim (e x) (e y)) (P i)
    have h3 : (fun s => ((Sum.elim (e x) (e y) s : ℤ) : ℚ)) =
        Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ)) := by
      funext s; cases s <;> rfl
    have h4 : (fun s => ((Sum.elim (e x) (e y) s : ℤ) : ℝ)) = Sum.elim (R x) (R y) := by
      funext s; cases s <;> rfl
    rw [h3, h4] at h2
    simp only [Rat.cast_intCast] at h1
    exact h1.trans h2
  have hI : ∀ x, R x⁻¹ = invF Q (R x) := by
    intro x
    funext i
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hQ x i)
    simp only [Rat.cast_intCast] at h1
    exact h1.trans (cast_eval (e x) (Q i))
  let one : Fin d → ℤ := e 1
  -- variables
  let V : Fin 3 → Fin d → MvPolynomial (Fin 3 × Fin d) ℚ := fun k i => X (k, i)
  let o : Fin d → MvPolynomial (Fin 3 × Fin d) ℚ := fun i => (one i : _)
  let g : (Fin 3 × Fin d → ℤ) → Fin 3 → Γ := fun v k => e.symm fun i => v (k, i)
  have hV : ∀ v k, (fun i => aeval (fun s => (v s : ℝ)) (V k i)) = R (g v k) := by
    intro v k
    funext i
    simp [V, R, g]
  have hO : ∀ x : Fin 3 × Fin d → ℝ, (fun i => aeval x (o i)) = R 1 := by
    intro x
    funext i
    simp [o, one, R]
  let pt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → Fin 3 × Fin d → ℝ :=
    fun a b c s => ![a, b, c] s.1 s.2
  have hV0 : ∀ a b c, (fun i => aeval (pt a b c) (V 0 i)) = a := by
    intro a b c; funext i; simp [V, pt]
  have hV1 : ∀ a b c, (fun i => aeval (pt a b c) (V 1 i)) = b := by
    intro a b c; funext i; simp [V, pt]
  have hV2 : ∀ a b c, (fun i => aeval (pt a b c) (V 2 i)) = c := by
    intro a b c; funext i; simp [V, pt]
  have assoc : ∀ a b c : Fin d → ℝ, mulF P (mulF P a b) c = mulF P a (mulF P b c) := by
    intro a b c
    have := transferF (p := mulF P (mulF P (V 0) (V 1)) (V 2))
      (q := mulF P (V 0) (mulF P (V 1) (V 2))) (fun v => by
        simp only [map_mulF, hV, ← hR, mul_assoc]) (pt a b c)
    simpa only [map_mulF, hV0, hV1, hV2] using this
  have one_mul' : ∀ a : Fin d → ℝ, mulF P (R 1) a = a := by
    intro a
    have := transferF (p := mulF P o (V 0)) (q := V 0) (fun v => by
      simp only [map_mulF, hV, hO, ← hR, one_mul]) (pt a a a)
    simpa only [map_mulF, hV0, hO] using this
  have inv_mul' : ∀ a : Fin d → ℝ, mulF P (invF Q a) a = R 1 := by
    intro a
    have := transferF (p := mulF P (invF Q (V 0)) (V 0)) (q := o) (fun v => by
      simp only [map_mulF, map_invF, hV, hO, ← hR, ← hI, inv_mul_cancel]) (pt a a a)
    simpa only [map_mulF, map_invF, hV0, hO] using this
  let N := EuclideanSpace ℝ (Fin d)
  let mulN : N → N → N := fun a b => WithLp.toLp 2 (mulF P a.ofLp b.ofLp)
  let invN : N → N := fun a => WithLp.toLp 2 (invF Q a.ofLp)
  let oneN : N := WithLp.toLp 2 (R 1)
  let op : Group N :=
    @Group.ofLeftAxioms N ⟨mulN⟩ ⟨invN⟩ ⟨oneN⟩
      (fun a b c => congrArg (WithLp.toLp 2) (assoc a.ofLp b.ofLp c.ofLp))
      (fun a => congrArg (WithLp.toLp 2) (one_mul' a.ofLp))
      (fun a => congrArg (WithLp.toLp 2) (inv_mul' a.ofLp))
  refine ⟨op, ?_⟩
  let : Group N := op
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcoord : ∀ i : Fin d, ContDiff ℝ ∞ fun x : N => x i :=
      fun i => contDiff_piLp_apply 2
    have hmul : ContDiff ℝ ∞ fun p : N × N => mulN p.1 p.2 := by
      refine contDiff_piLp' 2 fun i => ?_
      refine contDiff_aeval (fun p : N × N => Sum.elim p.1.ofLp p.2.ofLp) ?_ (P i)
      rintro (j | j)
      · exact (hcoord j).comp contDiff_fst
      · exact (hcoord j).comp contDiff_snd
    have hinv : ContDiff ℝ ∞ fun x : N => invN x := by
      refine contDiff_piLp' 2 fun i => ?_
      exact contDiff_aeval (fun x : N => x.ofLp) hcoord (Q i)
    refine { contMDiff_mul := ?_, contMDiff_inv := hinv.contMDiff }
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hmul.contMDiff
  · obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent Γ
    let cF : ∀ {A : Type} [CommRing A] [Algebra ℚ A], (Fin d → A) → (Fin d → A) → Fin d → A :=
      fun a b => mulF P (mulF P (mulF P a b) (invF Q a)) (invF Q b)
    let W : Fin (n + 1) → Fin d → MvPolynomial (Fin (n + 1) × Fin d) ℚ := fun k i => X (k, i)
    let w := word (cF (A := MvPolynomial (Fin (n + 1) × Fin d) ℚ)) n (W 0) (fun k => W k.succ)
    let o' : Fin d → MvPolynomial (Fin (n + 1) × Fin d) ℚ := fun i => (one i : _)
    have hw : ∀ x : Fin (n + 1) × Fin d → ℝ, (fun i => aeval x (w i)) =
        word (cF (A := ℝ)) n (fun i => x (0, i)) (fun k i => x (k.succ, i)) := by
      intro x
      have := map_word (fun (p : Fin d → MvPolynomial (Fin (n + 1) × Fin d) ℚ) i => aeval x (p i))
        (cF (A := MvPolynomial (Fin (n + 1) × Fin d) ℚ)) (cF (A := ℝ))
        (fun a b => by simp only [cF, map_mulF, map_invF]) n (W 0) (fun k => W k.succ)
      simpa [w, W] using this
    have ho' : ∀ x : Fin (n + 1) × Fin d → ℝ, (fun i => aeval x (o' i)) = R 1 := by
      intro x; funext i; simp [o', one, R]
    have hcR : ∀ a b : Γ, R ⁅a, b⁆ = cF (R a) (R b) := by
      intro a b
      simp only [cF, commutatorElement_def, hR, hI]
    have hgrid : ∀ v : Fin (n + 1) × Fin d → ℤ, (fun i => aeval (fun s => (v s : ℝ)) (w i)) =
        (fun i => aeval (fun s => (v s : ℝ)) (o' i)) := by
      intro v
      rw [hw, ho']
      let G : Fin (n + 1) → Γ := fun k => e.symm fun i => v (k, i)
      have hG : ∀ k, (fun i => (v (k, i) : ℝ)) = R (G k) := by
        intro k; funext i; simp [R, G]
      rw [hG 0, show (fun (k : Fin n) i => (v (k.succ, i) : ℝ)) = fun k => R (G k.succ) from
        funext fun k => hG k.succ]
      rw [← map_word R (fun a b => ⁅a, b⁆) cF hcR n (G 0) (fun k => G k.succ)]
      have hmem : G 0 ∈ Subgroup.upperCentralSeries Γ n := by rw [hn]; trivial
      rw [(mem_upper_iff n _).mp hmem]
    refine ⟨⟨n, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    refine (mem_upper_iff n x).mpr fun ys => ?_
    let pt' : Fin (n + 1) × Fin d → ℝ := fun s => (Fin.cons x ys : Fin (n + 1) → N) s.1 s.2
    have h := transferF hgrid pt'
    rw [hw, ho'] at h
    have hN := map_word (fun a : N => a.ofLp) (fun a b => ⁅a, b⁆) (cF (A := ℝ))
      (fun a b => rfl) n x ys
    have h2 : (word (fun a b : N => ⁅a, b⁆) n x ys).ofLp = R 1 := by
      rw [hN]
      simpa [pt'] using h
    exact congrArg (WithLp.toLp 2) h2
  · intro x y
    exact congrArg (WithLp.toLp 2) (hR x y)
  · intro x i z
    let S : Fin d → MvPolynomial (Fin d) ℚ := fun j => ((Pi.single i z : Fin d → ℤ) j : _)
    let T := mulF P (X : Fin d → MvPolynomial (Fin d) ℚ) S
    have hS : ∀ y : Fin d → ℝ, (fun j => aeval y (S j)) = R (e.symm (Pi.single i z)) := by
      intro y; funext j; simp [S, R]
    have hTg : ∀ v : Fin d → ℤ, ∀ j, aeval (fun s => (v s : ℝ)) (T j) =
        R (e.symm v * e.symm (Pi.single i z)) j := by
      intro v j
      have := map_mulF (aeval fun s => (v s : ℝ)) P X S
      rw [hS] at this
      have hX : (fun j => aeval (fun s => (v s : ℝ)) (X j : MvPolynomial (Fin d) ℚ)) =
          R (e.symm v) := by funext j; simp [R]
      rw [hX, ← hR] at this
      exact congrFun this j
    have hTx : ∀ j, aeval x.ofLp (T j) = (x * WithLp.toLp 2 (fun j => ((Pi.single i z : Fin d → ℤ) j : ℝ)) : N) j := by
      intro j
      have := map_mulF (aeval x.ofLp) P X S
      rw [hS] at this
      have hX : (fun j => aeval x.ofLp (X j : MvPolynomial (Fin d) ℚ)) = x.ofLp := by
        funext j; simp
      rw [hX] at this
      have hR' : R (e.symm (Pi.single i z)) = fun j => ((Pi.single i z : Fin d → ℤ) j : ℝ) := by
        funext j; simp [R]
      rw [hR'] at this
      exact congrFun this j
    refine ⟨fun j hj => ?_, ?_⟩
    · have := transfer (p := T j) (q := X j) (fun v => by
        rw [hTg]
        have h := (hT (e.symm v) i z).1 j hj
        simp only [R, h, aeval_X, Equiv.apply_symm_apply]) x.ofLp
      rw [hTx] at this
      simpa using this
    · have := transfer (p := T i) (q := X i + (z : MvPolynomial (Fin d) ℚ)) (fun v => by
        rw [hTg]
        have h := (hT (e.symm v) i z).2
        simp only [R, h, map_add, aeval_X, map_intCast, Equiv.apply_symm_apply, Int.cast_add]) x.ofLp
      rw [hTx] at this
      simpa using this


theorem OMA.solution : OMA.R_mo_233002_R1.H1 :=
  OMA.R_mo_233002_R1_H1_R1.main childA childB
