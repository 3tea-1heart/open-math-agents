import OMAStatements.S_mo_54143

open Finsupp Submodule

namespace OMA.S_mo_54143

variable {K A B C : Type} [Field K]

-- 任取有限多列，它们张成的空间的维数不超过支集并的大小。
-- 这恰好给出无限版 Hall 定理的有限子族条件。
private theorem matchColumns (v : A → B →₀ K) (hv : LinearIndependent K v) :
    ∃ p : A ↪ B, ∀ i, v i (p i) ≠ 0 := by
  classical
  let supp := fun i => (v i).support
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion supp).card := by
    intro s
    let t := s.biUnion supp
    let V := supported K K (t : Set B)
    let w : s → V := fun i => ⟨v i.val, by
      apply (mem_supported K _).mpr
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨i.val, i.property, hj⟩⟩
    have hw : LinearIndependent K w := by
      apply LinearIndependent.of_comp V.subtype
      exact hv.comp (fun i : s => i.val) Subtype.val_injective
    let b : Module.Basis t K V :=
      Module.Basis.ofRepr (supportedEquivFinsupp (t : Set B))
    simpa only [Fintype.card_coe] using b.card_le_card_of_linearIndependent hw
  obtain ⟨p, hp, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective supp).mp hall
  exact ⟨⟨p, hp⟩, fun i => mem_support_iff.mp (hmem i)⟩

private theorem extendColumns (v : A → B →₀ K) {s : Set A} (hs : LinearIndepOn K v s) :
    ∃ t : Set A, s ⊆ t ∧ LinearIndepOn K v t ∧ span K (v '' t) = span K (Set.range v) := by
  obtain ⟨t, _, hst, hsp, ht⟩ :=
    exists_linearIndepOn_extension hs (Set.subset_univ s)
  rw [Set.image_univ] at hsp
  exact ⟨t, hst, ht, le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hsp)⟩

-- 当 v 在 s 上给出像的一组基时，核中的向量由 s 外的坐标唯一确定。
-- 反过来，可在 s 上补入系数，将任意给定的有限支撑坐标提升到核。
private theorem projectCycles (v : B → A →₀ K) (w : C → B →₀ K) {s : Set B}
    (hs : LinearIndepOn K v s) (hsp : span K (v '' s) = span K (Set.range v))
    (hw : LinearIndependent K w)
    (hex : span K (Set.range w) = LinearMap.ker (linearCombination K v)) :
    Function.Bijective (linearCombination K
      (fun i => (w i).subtypeDomain (fun j => j ∉ s))) := by
  classical
  let P : (B →₀ K) →ₗ[K] (↥(sᶜ : Set B) →₀ K) := lsubtypeDomain sᶜ
  change Function.Bijective (linearCombination K (P ∘ w))
  rw [linearCombination_linear_comp]
  rw [← range_linearCombination] at hex
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hsup : linearCombination K w x ∈ supported K K s := by
      apply (mem_supported' K _).mpr
      intro j hj
      exact DFunLike.congr_fun hx (⟨j, hj⟩ : ↥(sᶜ : Set B))
    have hker : linearCombination K w x ∈ LinearMap.ker (linearCombination K v) := by
      rw [← hex]
      exact ⟨x, rfl⟩
    have hz := linearIndepOn_iff.mp hs _ hsup (LinearMap.mem_ker.mp hker)
    exact hw (hz.trans (map_zero (linearCombination K w)).symm)
  · intro x
    let y : B →₀ K := x.extendDomain
    have hy : linearCombination K v y ∈ span K (v '' s) := by
      rw [hsp, ← range_linearCombination]
      exact ⟨y, rfl⟩
    obtain ⟨z, hzs, hz⟩ := (mem_span_image_iff_linearCombination K).mp hy
    have hcycle : y - z ∈ LinearMap.range (linearCombination K w) := by
      rw [hex, LinearMap.mem_ker, map_sub, hz, sub_self]
    obtain ⟨c, hc⟩ := hcycle
    have hpz : P z = 0 := by
      ext j
      exact (mem_supported' K _).mp hzs j.val j.property
    refine ⟨c, ?_⟩
    rw [LinearMap.comp_apply, hc, map_sub, hpz, sub_zero]
    exact subtypeDomain_extendDomain x

-- 有限维时，基的支集匹配自动覆盖所有坐标。
private theorem matchFiniteBasis [Finite A] (v : A → B →₀ K)
    (hv : Function.Bijective (linearCombination K v)) :
    ∃ p : A ≃ B, ∀ i, v i (p i) ≠ 0 := by
  let e := LinearEquiv.ofBijective (linearCombination K v) hv
  let b : Module.Basis A K (B →₀ K) := Module.Basis.ofRepr e.symm
  let r : A ≃ B := b.indexEquiv Finsupp.basisSingleOne
  obtain ⟨p, hp⟩ := matchColumns v hv.1
  exact ⟨Equiv.ofBijective p ⟨p.injective, p.injective.surjective_of_finite r⟩, hp⟩

end OMA.S_mo_54143

open OMA.S_mo_54143

theorem OMA.solution : type_of% @OMA.S_mo_54143.main := by
  intro K instK H₁ H₂ H₃ H₄ inf₃ fin₄ d₂ d₃ d₄ h₄ h₃ h₂ S hS
  obtain ⟨B, hSB, hB, hspB⟩ := extendColumns d₂ hS
  obtain ⟨T, _, hT, hspT⟩ := extendColumns d₃ (linearIndepOn_empty K d₃)
  have top := projectCycles d₃ d₄ hT hspT h₄ h₃
  obtain ⟨p₄, hp₄⟩ := matchFiniteBasis _ top
  have infT : T.Infinite :=
    Set.infinite_of_finite_compl (Set.finite_coe_iff.mp (Finite.of_equiv H₄ p₄))
  let v : T → H₂ →₀ K := d₃ ∘ Subtype.val
  have hker : span K (Set.range v) = LinearMap.ker (linearCombination K d₂) := by
    unfold v
    rw [Set.range_comp, Subtype.range_val, hspT, h₂]
  have mid := projectCycles d₂ v hB hspB hT hker
  obtain ⟨p₃, hp₃⟩ := matchColumns (fun i : T =>
    (v i).subtypeDomain (fun j => j ∉ B)) mid.1
  obtain ⟨p₂, hp₂⟩ := matchColumns (fun i : B => d₂ i.val) hB
  have : Infinite T := infT.to_subtype
  have infB : (Bᶜ : Set H₂).Infinite :=
    Set.infinite_coe_iff.mp (Infinite.of_injective p₃ p₃.injective)
  exact ⟨B, T, hSB, hB, hspB, infT, infB, mid, p₄, p₃, p₂, hp₄, hp₃, hp₂⟩
