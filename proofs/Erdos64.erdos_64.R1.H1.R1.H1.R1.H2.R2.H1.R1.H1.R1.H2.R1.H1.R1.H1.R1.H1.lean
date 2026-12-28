import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f1ec9e5904ed54a477c1083abd6a6f329596d880/proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean
-- Credit: @jmillertasirio
-- この分割のH1に合わせてimportと証明の型を変更した。
/-! For each odd order n at most 100 divisible by three, find a prime
divisor p for which the Sylow congruence and divisibility force uniqueness. -/

private theorem small_orders : ∀ n : Fin 101,
    n.val % 2 = 1 → 3 ∣ n.val →
    ∃ p ∈ ([3,5,7,11,13,17,19,23,29,31] : List ℕ),
      p.Prime ∧ p ∣ n.val ∧
      ∀ s : Fin 101, p * s.val ∣ n.val → s.val % p = 1 % p → s.val = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A _ _ _ hsize hodd _ hthree
  obtain ⟨p, _, hp, hd, hs⟩ := small_orders ⟨Nat.card A, by omega⟩
    (Nat.odd_iff.mp hodd) hthree
  change p ∣ Nat.card A at hd
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p A := Classical.arbitrary _
  have hv := P.dvd_card_of_dvd_card hd
  have hdiv : p * Nat.card (Sylow p A) ∣ Nat.card A :=
    (Nat.mul_dvd_mul hv P.card_dvd_index).trans (Subgroup.card_mul_index _).dvd
  have hle := Nat.le_of_dvd (Nat.card_pos (α := A)) hdiv
  have hbound : Nat.card (Sylow p A) < 101 :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ hp.pos).trans hle) (by omega)
  have h1 : Nat.card (Sylow p A) = 1 :=
    hs ⟨_, hbound⟩ hdiv (card_sylow_modEq_one p A)
  let : Subsingleton (Sylow p A) := (Nat.card_eq_one_iff_unique.mp h1).1
  rcases P.normal_of_subsingleton.eq_bot_or_eq_top with h | h
  · exact (hp.not_dvd_one ((Subgroup.card_eq_one.mpr h) ▸ hv)).elim
  · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
    rw [h, Subgroup.card_top] at hk
    have hpg : IsPGroup p A := IsPGroup.iff_card.mpr ⟨k, hk⟩
    let := hpg.isNilpotent
    have hcomm : ∀ x y : A, x*y = y*x :=
      IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
    let : CommGroup A := { ‹Group A› with mul_comm := hcomm }
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three IsSimpleGroup.prime_card).mp hthree).symm
