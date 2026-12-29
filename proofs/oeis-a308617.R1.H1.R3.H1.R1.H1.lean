import OMAReductions.R_oeis_a308617_R1_H1_R3_H1_R1
import Mathlib

open Finset OMA.S_oeis_a308617

theorem OMA.solution : OMA.R_oeis_a308617_R1_H1_R3_H1_R1.H1 := by
  have hall : ∀ j ∈ Finset.Icc 33 100, 11 ∣ j →
      (((Finset.Icc (j / 2) (2 * j)).filter (fun x => 11 ∣ x ∧
        ∀ t ∈ Finset.Icc (min j x) (max j x), ¬ t.Prime))).card ≤ 2 := by
    decide +kernel
  intro p hp h8 i _ ⟨hp11, hi100⟩ hfac _ h3p
  have hp_eq : p = 11 := by
    interval_cases p
    · norm_num at hp
    · norm_num at hp
    · rfl
  subst hp_eq
  have hdvd : 11 ∣ i := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hfac
    omega
  have hsub : (Finset.Icc (i / 2) (2 * i)).filter (fun x => 11 ∣ x ∧ a088387 x = 11 ∧
      ∀ t ∈ Finset.Icc (min i x) (max i x), ¬ t.Prime) ⊆
      (Finset.Icc (i / 2) (2 * i)).filter (fun x => 11 ∣ x ∧
        ∀ t ∈ Finset.Icc (min i x) (max i x), ¬ t.Prime) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  exact (Finset.card_le_card hsub).trans (hall i (Finset.mem_Icc.mpr ⟨by omega, hi100⟩) hdvd)
