import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2
import Mathlib

open Finset

namespace OMA_Helpers

lemma cofactor_sum (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (he : (∑ p ∈ s, (1 : ℚ) / p) = 1 + 1 / (↑(∏ r ∈ s, r) : ℚ)) (n : ℕ) :
    (∑ p ∈ s, ∏ r ∈ s.erase p, (r : ZMod n)) = (∏ r ∈ s, (r : ZMod n)) + 1 := by
  have hpos : 0 < ∏ r ∈ s, r := prod_pos fun p h => (hp p h).pos
  have hn : (↑(∏ r ∈ s, r) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnat : (∑ p ∈ s, ∏ r ∈ s.erase p, r) = (∏ r ∈ s, r) + 1 := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
    calc
      _ = (∑ p ∈ s, (1 : ℚ) / p) * ↑(∏ r ∈ s, r) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro p h
        have hne : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
        rw [← mul_prod_erase s (fun r : ℕ => r) h, Nat.cast_mul, ← mul_assoc,
          one_div_mul_cancel hne, one_mul]
      _ = (↑(∏ r ∈ s, r) : ℚ) + 1 := by rw [he, add_mul, one_mul, one_div_mul_cancel hn]
  simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
    congrArg (fun x : ℕ => (x : ZMod n)) hnat

end OMA_Helpers

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2.H1 := by
  intro s hp h2 h3 _ hk he
  have hpos : 0 < ∏ r ∈ s, r := prod_pos fun p h => (hp p h).pos
  have hnormal := GiugaIndexOne.normal_of_predecessors s hp hpos hk
  have hone (t : Finset ℕ) (ht : t ⊆ s) : (∏ r ∈ t, (r : ZMod 2)) = 1 := by
    apply prod_eq_one
    intro p h
    exact ZMod.natCast_eq_one_iff_odd.mpr
      ((hp p (ht h)).eq_two_or_odd'.resolve_left fun e => h2 (e ▸ ht h))
  have heven : (s.card : ZMod 2) = 0 := by
    have h := OMA_Helpers.cofactor_sum s hp he 2
    calc
      _ = ∑ _p ∈ s, (1 : ZMod 2) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ p ∈ s, ∏ r ∈ s.erase p, (r : ZMod 2) := by
        exact sum_congr rfl fun p _ => (hone _ (erase_subset p s)).symm
      _ = 0 := by
        rw [h, hone s (Subset.refl s)]
        decide
  have hodd : Odd (s.erase 3).card := by
    rw [← ZMod.natCast_eq_one_iff_odd, cast_card_erase_of_mem h3, heven]
    decide
  have hminus (p : ℕ) (h : p ∈ s.erase 3) : (p : ZMod 3) = -1 := by
    obtain ⟨hne, hm⟩ := mem_erase.mp h
    have hnd : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime (hp p hm)).mp hd with h1 | h1
      · omega
      · exact hne h1.symm
    have hpred := hnormal 3 h3 p hm
    have hr : p % 3 = 2 := by
      have hn0 : p % 3 ≠ 0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
      have hn1 : p % 3 ≠ 1 := by
        intro h1
        exact hpred ⟨p / 3, by omega⟩
      omega
    rw [← ZMod.natCast_mod p 3, hr]
    decide
  have hprod : (∏ r ∈ s.erase 3, (r : ZMod 3)) = -1 := by
    calc
      _ = ∏ _r ∈ s.erase 3, (-1 : ZMod 3) := prod_congr rfl hminus
      _ = -1 := by rw [prod_const, hodd.neg_one_pow]
  have hzero (t : Finset ℕ) (ht : 3 ∈ t) : (∏ r ∈ t, (r : ZMod 3)) = 0 := by
    exact prod_eq_zero ht (by decide)
  have h := OMA_Helpers.cofactor_sum s hp he 3
  have hother (p : ℕ) (_ : p ∈ s) (hne : p ≠ 3) :
      (∏ r ∈ s.erase p, (r : ZMod 3)) = 0 :=
    hzero _ (mem_erase.mpr ⟨hne.symm, h3⟩)
  rw [sum_eq_single_of_mem 3 h3 hother, hprod, hzero s h3, zero_add] at h
  exact (by decide : (-1 : ZMod 3) ≠ 1) h
