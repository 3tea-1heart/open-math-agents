import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R2
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Finite.Basic

-- Step Erdos1160.erdos_1160.R2.H4.R2.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.R2.H4.R2
-- Credit: @Pampasgras
-- Source: `g_two_mul_odd_prime_le_two` (a group of order 2p, p an odd prime, is cyclic or dihedral) is copied from
-- reductions/Erdos1160.erdos_1160.R1.H2.R1.lean (credit @drdedge); `residual_add_g` is the `decomposition` step
-- of reductions/Erdos1160.erdos_1160.R2.H4.R2.lean (credit @bennybuoy), stated as a lemma.
-- With g p ≥ 1 (the cyclic group of order p) this gives residual p = g (2p) - g p ≤ 2 - 1.
-- Shortened: every residual class is the class of the dihedral group, since a cyclic group of order 2p is C_p × C₂,
-- so the two counting lemmas are no longer needed. The dihedral map is now built from Cauchy elements of order p and 2.

open OMA.R_Erdos1160_erdos_1160_R2 in
theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R2.H2 := by
  intro p hp hodd
  have := Fact.mk hp
  refine (Set.ncard_le_ncard (t := {⟦FiniteGrp.of (DihedralGroup p)⟧}) ?_).trans_eq
    (Set.ncard_singleton _)
  rintro _ ⟨⟨G, hG : Nat.card G = 2 * p, rfl⟩, hG'⟩
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_left p 2)
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 p)
  have hs2 : s * s = 1 := by rw [← sq, ← hs, pow_orderOf_eq_one]
  have hcop := Nat.coprime_two_left.mpr hodd
  have hN : (Subgroup.zpowers r).Normal := by
    have h := (Subgroup.zpowers r).index_mul_card
    rw [Nat.card_zpowers, hr, hG] at h
    exact Subgroup.normal_of_index_eq_two (Nat.eq_of_mul_eq_mul_right hp.pos h)
  obtain ⟨k, hk : r ^ k = MulAut.conj s r⟩ := hN.conj_mem r (Subgroup.mem_zpowers r) s
  have hkk : r ^ (k * k) = r := by
    rw [zpow_mul, hk, ← map_zpow, hk, ← MulAut.mul_apply, ← map_mul, hs2, map_one, MulAut.one_apply]
  have hdvd : (p : ℤ) ∣ k * k - 1 := hr ▸ orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (by rwa [zpow_one])
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (mul_self_sub_one k ▸ hdvd) with h | h <;>
    rw [← hr, orderOf_dvd_iff_zpow_eq_one] at h
  · rw [zpow_add_one, mul_eq_one_iff_eq_inv, hk] at h
    let e : Multiplicative (ZMod p) ≃* Subgroup.zpowers r :=
      mulEquivOfCyclicCardEq (by simp [hr])
    let ρ := (Subgroup.zpowers r).subtype.comp e.toMonoidHom
    have hconj : ∀ i, s * ρ i * s = (ρ i)⁻¹ := fun i => by
      obtain ⟨n, hn : r ^ n = ρ i⟩ := (e i).2
      rw [← hn, ← inv_zpow, ← h, ← map_zpow, MulAut.conj_apply, inv_eq_of_mul_eq_one_right hs2]
    let φ : DihedralGroup p →* G := MonoidHom.mk' (fun
        | .r i => ρ (.ofAdd i)
        | .sr i => s * ρ (.ofAdd i)) fun x y => by
      rcases x with i | i <;> rcases y with j | j <;>
        simp [div_eq_inv_mul, ← hconj, mul_assoc, ← mul_assoc s s, hs2]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ
      ((Nat.bijective_iff_surjective_and_card φ).mpr ⟨MonoidHom.range_eq_top.mp
        (Subgroup.eq_top_of_le_card _ (hG.trans_le (Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd
          (hs ▸ φ.range.orderOf_dvd_natCard ⟨.sr 0, show s * ρ 1 = s by rw [map_one, mul_one]⟩)
          (hr ▸ φ.range.orderOf_dvd_natCard
            ⟨.r (e.symm ⟨r, Subgroup.mem_zpowers r⟩), congrArg Subtype.val (e.apply_symm_apply _)⟩))))),
        DihedralGroup.nat_card.trans hG.symm⟩)).symm)
  · rw [zpow_sub_one, mul_inv_eq_one, hk] at h
    have : IsCyclic G := isCyclic_of_orderOf_eq_card (s * r) (by
      rw [(show Commute s r from mul_inv_eq_iff_eq_mul.mp h).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rwa [hs, hr]), hs, hr, hG])
    have : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod 2)) :=
      Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by simpa using hodd⟩
    exact absurd ⟨.of (Multiplicative (ZMod p)), Nat.card_zmod p,
      Quotient.sound (finiteGrp_iso_of_mulEquiv
        (mulEquivOfCyclicCardEq (hG := this) (by simp [FiniteGrp.of, hG, mul_comm])))⟩ hG'
