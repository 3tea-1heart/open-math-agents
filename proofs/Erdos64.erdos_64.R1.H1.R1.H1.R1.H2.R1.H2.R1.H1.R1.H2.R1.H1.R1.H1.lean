import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! In every odd order n between 3 and 99 one can pick a prime p
for which the Sylow congruence and divisibility force uniqueness.
The normal p-subgroup and its smaller odd-order quotient are solvable. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma smallOrders :
    ∀ n : Fin 101, 1 < n.val → n.val % 2 = 1 →
      ∃ p : Fin 101, p.val.Prime ∧ p.val ∣ n.val ∧
        ∀ s : Fin 101, s.val * p.val ∣ n.val → s.val ≡ 1 [MOD p.val] → s.val = 1 := by
  decide +kernel

private lemma oddSolvable (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → n ≤ 100 → Odd n →
      Group.IsSolvable G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ size bound odd
    have pos : 0 < n := size ▸ Nat.card_pos (α := G)
    by_cases hn : 1 < n
    · obtain ⟨p, hp, hd, uniqueSylow⟩ :=
        smallOrders ⟨n, by omega⟩ hn (Nat.odd_iff.mp odd)
      let : Fact p.val.Prime := ⟨hp⟩
      let P : Sylow p.val G := Classical.choice inferInstance
      let H : Subgroup G := P
      have dvd : p.val ∣ Nat.card H :=
        P.dvd_card_of_dvd_card (by rw [size]; exact hd)
      have order : H.index * Nat.card H = n := H.index_mul_card.trans size
      have hi : H.index ∣ n := ⟨_, order.symm⟩
      have hs : Nat.card (Sylow p.val G) ≤ n :=
        Nat.le_of_dvd pos (P.card_dvd_index.trans hi)
      have one : Nat.card (Sylow p.val G) = 1 :=
        uniqueSylow ⟨_, by exact Nat.lt_succ_of_le (hs.trans bound)⟩
          (order ▸ Nat.mul_dvd_mul P.card_dvd_index dvd) (card_sylow_modEq_one _ _)
      let : Subsingleton (Sylow p.val G) := (Nat.card_eq_one_iff_unique.mp one).1
      let : H.Normal := P.normal_of_subsingleton
      have big : 1 < Nat.card H := hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos dvd)
      have lt : H.index < n := by
        have hiPos : 0 < H.index := by rw [H.index_eq_card]; exact Nat.card_pos
        calc
          H.index = H.index * 1 := (mul_one _).symm
          _ < H.index * Nat.card H := Nat.mul_lt_mul_of_pos_left big hiPos
          _ = n := order
      apply (Group.isSolvable_iff_subgroup_quotient H).mpr
      have : Group.IsNilpotent H := P.isPGroup'.isNilpotent
      exact ⟨inferInstance, ih H.index lt _ H.index_eq_card.symm
        (lt.le.trans bound) (odd.of_dvd_nat hi)⟩
    · have : Subsingleton G :=
        (Nat.card_eq_one_iff_unique.mp (show Nat.card G = 1 by omega)).1
      exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro G _ _ hn ho
  exact oddSolvable _ G rfl hn ho
