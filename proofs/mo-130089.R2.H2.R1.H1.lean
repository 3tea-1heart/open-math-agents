import OMAReductions.R_mo_130089_R2_H2_R1
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank

-- Step mo-130089.R2.H2.R1.H1: hypothesis H1 of reduction mo-130089.R2.H2.R1
-- Credit: @DavetheSlayer

open OMA.S_mo_130089

namespace OMA.P_mo_130089_R2_H2_R1_H1

private lemma int_of_smul_eq_int {K : Type} [Field K] [NumberField K]
    (x : NumberField.RingOfIntegers K) {k n : ℤ} (hk : k ≠ 0)
    (h : k • x = n • (1 : NumberField.RingOfIntegers K)) :
    ∃ a : ℤ, a • (1 : NumberField.RingOfIntegers K) = x := by
  have hK : (k : K) * (x : K) = (n : K) := by
    have h1 := congrArg Subtype.val h
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at h1
    push_cast at h1
    exact h1
  have hkK : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hxK : (x : K) = algebraMap ℚ K ((n : ℚ) / (k : ℚ)) := by
    rw [map_div₀, map_intCast, map_intCast, eq_div_iff hkK, mul_comm, hK]
  have hintK : IsIntegral ℤ (algebraMap ℚ K ((n : ℚ) / (k : ℚ))) := by
    rw [← hxK]
    exact x.2
  have hintQ : IsIntegral ℤ ((n : ℚ) / (k : ℚ)) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hintK
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  refine ⟨a, ?_⟩
  apply Subtype.ext
  have haK : (a : K) = (x : K) := by
    rw [hxK, ← ha]
    simp
  rw [zsmul_eq_mul, mul_one]
  push_cast
  exact haK

private lemma eq_zmultiples_of_index {T : AddSubgroup ℤ} {m : ℕ} (hm : 0 < m)
    (hT : T.index = m) : T = AddSubgroup.zmultiples (m : ℤ) := by
  let I : Ideal ℤ := T.toIntSubmodule
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  let d : ℕ := g.natAbs
  have hTd : T = AddSubgroup.zmultiples (d : ℤ) := by
    ext x
    have hx : x ∈ T ↔ x ∈ I := Iff.rfl
    rw [hx, hg, Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rcases Int.natAbs_eq g with h | h
      · exact ⟨c, by rw [← h]⟩
      · have h' : g = -(d : ℤ) := h
        exact ⟨-c, by change (-c) * (d : ℤ) = c * g; rw [h']; ring⟩
    · rintro ⟨c, rfl⟩
      rcases Int.natAbs_eq g with h | h
      · exact ⟨c, by rw [← h]⟩
      · have h' : g = -(d : ℤ) := h
        exact ⟨-c, by change (-c) * g = c * (d : ℤ); rw [h']; ring⟩
  by_cases hd : d = 0
  · rw [hTd, hd, Nat.cast_zero, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.index_bot,
        Nat.card_eq_zero_of_infinite] at hT
    omega
  · have : NeZero d := ⟨hd⟩
    let q : ℤ →+ ZMod d := Int.castAddHom (ZMod d)
    have hq_surj : Function.Surjective q := ZMod.intCast_surjective
    have hq_ker : q.ker = AddSubgroup.zmultiples (d : ℤ) := by
      ext x
      simp only [q, AddMonoidHom.mem_ker, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
        AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, by ring⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, by ring⟩
    have hidx : (AddSubgroup.zmultiples (d : ℤ)).index = d := by
      rw [AddSubgroup.index, ← hq_ker]
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv]
      exact Nat.card_zmod d
    rw [hTd, hidx] at hT
    rw [hTd, hT]

private lemma subringCount_fin2_ge_one (m : ℕ) (hm : 0 < m) :
    (1 : ℕ∞) ≤ subringCount (Fin 2 → ℤ) m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let S : Subring (Fin 2 → ℤ) :=
    { carrier := {f | (m : ℤ) ∣ f 0 - f 1}
      mul_mem' := by
        intro f g hf hg
        show (m : ℤ) ∣ f 0 * g 0 - f 1 * g 1
        have h : f 0 * g 0 - f 1 * g 1 = (f 0 - f 1) * g 0 + f 1 * (g 0 - g 1) := by ring
        rw [h]
        exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hg _)
      one_mem' := by simp
      add_mem' := by
        intro f g hf hg
        show (m : ℤ) ∣ (f 0 + g 0) - (f 1 + g 1)
        have h : (f 0 + g 0) - (f 1 + g 1) = (f 0 - f 1) + (g 0 - g 1) := by ring
        rw [h]
        exact dvd_add hf hg
      zero_mem' := by simp
      neg_mem' := by
        intro f hf
        show (m : ℤ) ∣ (-f 0) - (-f 1)
        have h : (-f 0) - (-f 1) = -(f 0 - f 1) := by ring
        rw [h]
        exact dvd_neg.mpr hf }
  let ψ : (Fin 2 → ℤ) →+ ZMod m :=
    { toFun := fun f => ((f 0 - f 1 : ℤ) : ZMod m)
      map_zero' := by simp
      map_add' := by
        intro f g
        simp only [Pi.add_apply]
        have h : (f 0 + g 0) - (f 1 + g 1) = (f 0 - f 1) + (g 0 - g 1) := by ring
        rw [h, Int.cast_add] }
  have hψ_surj : Function.Surjective ψ := by
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨fun i => if i = 0 then a else 0, ?_⟩
    simp [ψ]
  have hψ_ker : ψ.ker = S.toAddSubgroup := by
    ext f
    simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Subring.mem_toAddSubgroup]
    rfl
  have hidx : S.toAddSubgroup.index = m := by
    rw [AddSubgroup.index, ← hψ_ker]
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv]
    exact Nat.card_zmod m
  exact Set.one_le_encard_iff_nonempty.mpr ⟨S, hidx⟩

end OMA.P_mo_130089_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_130089_R2_H2_R1.H1 := by
  intro K _ _ p r hd hp hr _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hm_gt : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
  have hm_pos : 0 < p ^ r := by omega
  have h12 : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 := by omega
  rcases h12 with h1 | h2
  · -- Case finrank ℚ K = 1
    have hempty : {S : Subring (NumberField.RingOfIntegers K) |
        S.toAddSubgroup.index = p ^ r} = ∅ := by
      ext S
      simp only [Set.mem_empty_iff_false, iff_false]
      change S.toAddSubgroup.index ≠ p ^ r
      have htop : S.toAddSubgroup = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let bK : Module.Basis (Fin 1) ℚ K :=
          (Module.Free.chooseBasis ℚ K).reindex
            (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, h1]))
        have hw : ∀ w : K, bK.repr w 0 • bK 0 = w := fun w => by
          simpa using bK.sum_repr w
        let c0 : ℚ := bK.repr 1 0
        have hc0 : c0 • bK 0 = (1 : K) := hw 1
        have hc0_ne : c0 ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hc0
          exact zero_ne_one hc0
        let c : ℚ := bK.repr (x : K) 0
        have hc : c • bK 0 = (x : K) := hw (x : K)
        let q : ℚ := c / c0
        have hq : algebraMap ℚ K q = (x : K) := by
          rw [Algebra.algebraMap_eq_smul_one, ← hc0, smul_smul, div_mul_cancel₀ _ hc0_ne, hc]
        have hintK : IsIntegral ℤ (algebraMap ℚ K q) := by
          rw [hq]
          exact x.2
        have hintQ : IsIntegral ℤ q :=
          (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hintK
        obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
        have hx : x = a • (1 : NumberField.RingOfIntegers K) := by
          apply Subtype.ext
          have haK : (a : K) = (x : K) := by
            rw [← hq, ← ha]
            simp
          rw [zsmul_eq_mul, mul_one]
          push_cast
          exact haK.symm
        rw [hx]
        exact zsmul_mem S.one_mem a
      rw [htop, AddSubgroup.index_top]
      omega
    unfold subringCount
    rw [hempty, Set.encard_empty]
    exact zero_le
  · -- Case finrank ℚ K = 2
    let R := NumberField.RingOfIntegers K
    let Z1 : Submodule ℤ R := Submodule.span ℤ {(1 : R)}
    have hZ1_add : Z1.toAddSubgroup = AddSubgroup.zmultiples (1 : R) := by
      ext x
      simp [Z1, Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
    let Q := R ⧸ Z1
    have : NoZeroSMulDivisors ℤ Q := by
      refine ⟨fun {k} {q} hkq => ?_⟩
      by_cases hk : k = 0
      · exact Or.inl hk
      · right
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq
          rw [Submodule.mem_span_singleton] at hkq
          obtain ⟨n, hn⟩ := hkq
          obtain ⟨a, ha⟩ := OMA.P_mo_130089_R2_H2_R1_H1.int_of_smul_eq_int x hk hn.symm
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
          exact ⟨a, ha⟩
    have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
    have hrankR : Module.finrank ℤ R = 2 := by
      rw [NumberField.RingOfIntegers.rank K, h2]
    have hrankZ1 : Module.finrank ℤ Z1 = 1 := by
      let f : ℤ →ₗ[ℤ] R := LinearMap.toSpanSingleton ℤ R (1 : R)
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hsub : (a - b) • (1 : R) = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr hab
        have h0 : a - b = 0 := (smul_eq_zero.mp hsub).resolve_right one_ne_zero
        omega
      have hrange : LinearMap.range f = Z1 := by
        ext x
        simp [f, Z1, LinearMap.mem_range, Submodule.mem_span_singleton]
      have heq := (LinearEquiv.ofInjective f hf_inj).finrank_eq
      rw [hrange, Module.finrank_self] at heq
      exact heq.symm
    have hrankQ : Module.finrank ℤ Q = 1 := by
      have h : Module.finrank ℤ Q + Module.finrank ℤ Z1 = Module.finrank ℤ R := Submodule.finrank_quotient_add_finrank Z1
      omega
    let bQ : Module.Basis (Fin 1) ℤ Q :=
      (Module.Free.chooseBasis ℤ Q).reindex
        (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrankQ]))
    let eQ : Q ≃+ ℤ :=
      (bQ.equivFun.toAddEquiv).trans (AddEquiv.funUnique (Fin 1) ℤ)
    let φ : R →+ ℤ := eQ.toAddMonoidHom.comp Z1.mkQ.toAddMonoidHom
    have hφ_surj : Function.Surjective φ := eQ.surjective.comp Z1.mkQ_surjective
    have hφ_ker : φ.ker = AddSubgroup.zmultiples (1 : R) := by
      ext x
      simp only [φ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.map_eq_zero_iff]
      rw [← hZ1_add]
      exact Submodule.Quotient.mk_eq_zero Z1
    have hsub : {S : Subring R | S.toAddSubgroup.index = p ^ r}.Subsingleton := by
      intro S₁ hS₁ S₂ hS₂
      have hker₁ : φ.ker ≤ S₁.toAddSubgroup := by
        rw [hφ_ker, AddSubgroup.zmultiples_le]
        exact S₁.one_mem
      have hker₂ : φ.ker ≤ S₂.toAddSubgroup := by
        rw [hφ_ker, AddSubgroup.zmultiples_le]
        exact S₂.one_mem
      have hcm₁ : (S₁.toAddSubgroup.map φ).comap φ = S₁.toAddSubgroup :=
        AddSubgroup.comap_map_eq_self hker₁
      have hcm₂ : (S₂.toAddSubgroup.map φ).comap φ = S₂.toAddSubgroup :=
        AddSubgroup.comap_map_eq_self hker₂
      have hi₁ : (S₁.toAddSubgroup.map φ).index = p ^ r := by
        rw [← AddSubgroup.index_comap_of_surjective _ hφ_surj, hcm₁]
        exact hS₁
      have hi₂ : (S₂.toAddSubgroup.map φ).index = p ^ r := by
        rw [← AddSubgroup.index_comap_of_surjective _ hφ_surj, hcm₂]
        exact hS₂
      have heq : S₁.toAddSubgroup.map φ = S₂.toAddSubgroup.map φ := by
        rw [OMA.P_mo_130089_R2_H2_R1_H1.eq_zmultiples_of_index hm_pos hi₁,
            OMA.P_mo_130089_R2_H2_R1_H1.eq_zmultiples_of_index hm_pos hi₂]
      have hadd : S₁.toAddSubgroup = S₂.toAddSubgroup := by
        rw [← hcm₁, ← hcm₂, heq]
      exact Subring.toAddSubgroup_injective hadd
    have hle1 : subringCount R (p ^ r) ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hsub
    have hge1 : (1 : ℕ∞) ≤ subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r) := by
      rw [h2]
      exact OMA.P_mo_130089_R2_H2_R1_H1.subringCount_fin2_ge_one (p ^ r) hm_pos
    exact hle1.trans hge1
