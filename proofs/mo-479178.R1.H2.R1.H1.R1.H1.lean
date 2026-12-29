import OMAReductions.R_mo_479178_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The class size divides the group order. An odd class size is coprime to
the order four of x, so four times the class size also divides the order
of the group. Under the size bound the class must therefore be a singleton.
-/

open MulAction

theorem OMA.solution : OMA.R_mo_479178_R1_H2_R1_H1_R1.H1 := by
  classical
  intro G _ _ small _ x hx _ _ noncentral odd
  let C := {y : G | IsConj y x}
  change Odd C.ncard at odd
  have hc : C.ncard ∣ Fintype.card G := by
    have e : C = orbit (ConjAct G) x := by
      ext y
      exact ConjAct.mem_orbit_conjAct.symm
    rw [e, ← Set.fintypeCard_eq_ncard]
    exact ⟨Fintype.card (stabilizer (ConjAct G) x),
      (card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x).symm⟩
  have h4 : 4 ∣ Fintype.card G := by rw [← hx]; exact orderOf_dvd_card
  have cop : Nat.Coprime C.ncard 4 := by
    exact (Nat.coprime_two_right.mpr odd).pow_right 2
  have b := Nat.le_of_dvd (Fintype.card_pos (α := G))
    (cop.mul_dvd_of_dvd_of_dvd hc h4)
  have singleton : C.ncard = 1 := by
    obtain ⟨k, hk⟩ := odd
    omega
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp singleton
  have hxz : x = z := Set.mem_singleton_iff.mp (hz ▸ (show x ∈ C from IsConj.refl x))
  exfalso
  apply noncentral
  apply Subgroup.pow_mem
  apply Subgroup.mem_center_iff.mpr
  intro g
  have hg : g * x * g⁻¹ ∈ C := (isConj_iff.mpr ⟨g, rfl⟩).symm
  rw [hz, Set.mem_singleton_iff, ← hxz] at hg
  exact mul_inv_eq_iff_eq_mul.mp hg
