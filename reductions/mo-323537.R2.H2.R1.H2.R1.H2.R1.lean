import OMAReductions.R_mo_323537_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology Filter
open scoped Pointwise

namespace OMA.R_mo_323537_R2_H2_R1_H2_R1_H2_R1

private theorem eventually_subset {G : Type} [Group G] [TopologicalSpace G]
    [T2Space G] (C : ℕ → Set G) (hc : ∀ n, IsCompact (C n))
    (hdown : ∀ n, C (n + 1) ⊆ C n) (hinter : (⋂ n, C n) = {1})
    {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    ∃ n, C n ⊆ U := by
  by_contra! h
  have hex : (⋂ n, C n ∩ Uᶜ).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n => inter_subset_inter_left _ (hdown n))
      (fun n => by
        by_contra hn
        apply h n
        intro x hx
        by_contra hxu
        exact hn ⟨x, hx, hxu⟩)
      ((hc 0).inter_right ho.isClosed_compl)
      (fun n => (hc n).isClosed.inter ho.isClosed_compl)
  obtain ⟨x, hx⟩ := hex
  have hx1 : x = 1 := by
    have hh : x ∈ ⋂ n, C n := mem_iInter.mpr fun n => (mem_iInter.mp hx n).1
    simpa [hinter] using hh
  exact (mem_iInter.mp hx 0).2 (hx1 ▸ h1)

private theorem component_factor
    (td : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [T2Space Q] [LocallyCompactSpace Q] [TotallyDisconnectedSpace Q]
      (U : Set Q), IsOpen U → 1 ∈ U →
      ∃ P : OpenSubgroup Q, IsCompact (P : Set Q) ∧ (P : Set Q) ⊆ U) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (K : Subgroup G) (hk : IsCompact (K : Set G)) (C : ℕ → Set G)
    (hc : ∀ n, IsCompact (C n)) (hdown : ∀ n, C (n + 1) ⊆ C n)
    (hinter : (⋂ n, C n) = {1})
    (hfactor : ∀ n, ∀ g : G, ∃ h ∈ closure (Subgroup.closure (C n) : Set G),
      ∃ k ∈ K, g = h * k) :
    ∀ g : G, ∃ h ∈ connectedComponent (1 : G), ∃ k ∈ K, g = h * k := by
  let N := Subgroup.connectedComponentOfOne G
  letI : N.Normal := ⟨fun x hx g => by
    have hcont : Continuous (fun a : G => g * a * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    change g * x * g⁻¹ ∈ connectedComponent (1 : G)
    simpa using hcont.mapsTo_connectedComponent (1 : G) hx⟩
  letI : IsClosed (N : Set G) := isClosed_connectedComponent
  let Q := G ⧸ N
  let q : G →* Q := QuotientGroup.mk' N
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hfib (a : G) : q ⁻¹' {q a} = (fun x => x * a) '' (N : Set G) := by
    ext x
    constructor
    · intro hx
      exact ⟨x / a, QuotientGroup.eq_iff_div_mem.mp hx, div_mul_cancel x a⟩
    · rintro ⟨y, hy, rfl⟩
      exact QuotientGroup.eq_iff_div_mem.mpr (by simpa using hy)
  have hfibC (y : Q) : IsConnected (q ⁻¹' {y}) := by
    obtain ⟨a, rfl⟩ := hqs y
    rw [hfib]
    exact isConnected_connectedComponent.image _ (continuous_mul_const a).continuousOn
  have hqi : IsCoinducing q := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isCoinducing
  letI : TotallyDisconnectedSpace Q :=
    totallyDisconnectedSpace_iff_connectedComponent_one.mpr (by
      rw [← q.map_one, ← hqi.image_connectedComponent hfibC (1 : G), ← image_singleton]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxn : x ∈ N := hx
        have hxq : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hxn
        exact ⟨1, rfl, (q.map_one.trans hxq.symm)⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨1, mem_connectedComponent, rfl⟩)
  have hki : IsClosed (q '' (K : Set G)) := (hk.image hq).isClosed
  intro g
  have hqg : q g ∈ q '' (K : Set G) := by
    by_contra hg
    let U : Set Q := (fun v : Q => v⁻¹ * q g) ⁻¹' (q '' (K : Set G))ᶜ
    have hU : IsOpen U := (continuous_inv.mul continuous_const).isOpen_preimage _ hki.isOpen_compl
    have hU1 : 1 ∈ U := by simpa [U] using hg
    obtain ⟨P, _, hPU⟩ := td Q U hU hU1
    obtain ⟨n, hn⟩ := eventually_subset C hc hdown hinter
      (hq.isOpen_preimage _ P.isOpen) (show q 1 ∈ P from q.map_one.symm ▸ P.one_mem)
    have hcl : closure (Subgroup.closure (C n) : Set G) ⊆ q ⁻¹' (P : Set Q) :=
      closure_minimal ((Subgroup.closure_le (P.toSubgroup.comap q)).mpr hn) (P.isClosed.preimage hq)
    obtain ⟨h, hh, k, hk', hg'⟩ := hfactor n g
    exact (hPU (hcl hh)) ⟨k, hk', by simp [hg']⟩
  obtain ⟨k, hk', hkq⟩ := hqg
  exact ⟨g / k, QuotientGroup.eq_iff_div_mem.mp hkq.symm, k, hk', (div_mul_cancel g k).symm⟩

def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (U : Set G), IsOpen U → 1 ∈ U →
    ∃ P : OpenSubgroup G, IsCompact (P : Set G) ∧ (P : Set G) ⊆ U

-- This case has a connected homogeneous space and an almost connected ambient group.
-- The compact case is excluded. Lie approximation can use the whole ambient group.
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [LocallyCompactSpace Γ] [SigmaCompactSpace Γ]
    [SecondCountableTopology Γ] (K : Subgroup Γ),
    IsCompact (K : Set Γ) →
    (∀ g : Γ, ∃ h ∈ connectedComponent (1 : Γ), ∃ k ∈ K, g = h * k) →
    ¬ IsCompact (connectedComponent (1 : Γ)) →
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

theorem main : H1 → H2 → OMA.R_mo_323537_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 Γ _ _ _ _ _ _ _ K hK C hc hinv hconj hdec hinter hfactor
  have hcomp := component_factor h1 K hK C hc hdec hinter hfactor
  by_cases h : IsCompact (connectedComponent (1 : Γ))
  · have hΓ : IsCompact (univ : Set Γ) := by
      refine (h.mul hK).of_isClosed_subset isClosed_univ ?_
      intro g _
      obtain ⟨v, hv, k, hk, rfl⟩ := hcomp g
      exact Set.mul_mem_mul hv hk
    letI : CompactSpace Γ := ⟨hΓ⟩
    refine ⟨0, Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      MonoidHom.snd _ _, continuous_snd, ?_, ?_⟩
    · intro g
      exact ⟨(1, g), 1, K.one_mem, (mul_one g).symm⟩
    · exact (hK.isClosed.preimage continuous_snd).isCompact
  · exact h2 Γ K hK hcomp h C hc hinv hconj hdec hinter hfactor

end OMA.R_mo_323537_R2_H2_R1_H2_R1_H2_R1
