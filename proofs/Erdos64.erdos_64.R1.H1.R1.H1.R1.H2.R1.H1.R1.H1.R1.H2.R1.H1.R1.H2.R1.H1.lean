import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Below 101, an odd composite order not divisible by three is a product
of two primes. Cauchy's theorem gives a subgroup whose index is the
smaller prime. This forces normality.
-/

private theorem small_composites : ∀ i : Fin 101,
    1 < i.val → i.val % 2 = 1 → ¬ 3 ∣ i.val →
    i.val.Prime ∨
      let p := i.val / i.val.minFac
      p.Prime ∧ p * i.val.minFac = i.val ∧ p < i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A _ _ _ hsize hodd _ hthree
  rcases small_composites ⟨Nat.card A, by omega⟩ Finite.one_lt_card
      (Nat.odd_iff.mp hodd) hthree with h | h
  · exact h
  let p := Nat.card A / (Nat.card A).minFac
  change p.Prime ∧ p * (Nat.card A).minFac = Nat.card A ∧ p < Nat.card A at h
  obtain ⟨hp, he, hlt⟩ := h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p ⟨_, he.symm⟩
  let H := Subgroup.zpowers x
  have hc : Nat.card H = p := (Nat.card_zpowers x).trans hx
  have hi : H.index = (Nat.card A).minFac := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    exact (show p * H.index = Nat.card A by rw [← hc, H.card_mul_index]).trans he.symm
  rcases (Subgroup.normal_of_index_eq_minFac_card hi).eq_bot_or_eq_top with h | h
  · exact (hp.ne_one (hc.symm.trans (Subgroup.card_eq_one.mpr h))).elim
  · rw [h, Subgroup.card_top] at hc
    exact (hlt.ne hc.symm).elim
