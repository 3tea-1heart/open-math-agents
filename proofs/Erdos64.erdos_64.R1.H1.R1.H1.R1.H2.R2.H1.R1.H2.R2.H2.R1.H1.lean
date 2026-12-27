import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2_H2_R1

-- Credit: @yxchen-leo
-- The order-at-most-100 case of the simple-group form of the odd-order theorem
-- (Feit and Thompson, Pacific J. Math. 13 (1963)). Direct Sylow proof.

/-- The Sylow congruence singles out 1 among the divisors for a suitable prime. -/
private theorem odd_order_prime :
    ∀ n ∈ Finset.Icc 2 100, n % 2 = 1 →
      ∃ p ∈ n.divisors, p.Prime ∧ ∀ d ∈ n.divisors, d ≡ 1 [MOD p] → d = 1 := by
  decide +kernel

/-- If only 1 can be a Sylow count at a prime divisor of the order of a
simple group, that group is a p-group and its nontrivial center is the whole group. -/
private theorem comm_of_sylow_congruence
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime]
    (hp : p ∣ Nat.card G)
    (hu : ∀ d ∈ (Nat.card G).divisors, d ≡ 1 [MOD p] → d = 1) :
    ∀ a b : G, a * b = b * a := by
  let P : Sylow p G := Classical.arbitrary _
  have hdiv : Nat.card (Sylow p G) ∣ Nat.card G :=
    P.card_dvd_index.trans (Subgroup.index_dvd_card _)
  have hcount := hu _ (Nat.mem_divisors.mpr ⟨hdiv, Nat.card_pos.ne'⟩)
    (card_sylow_modEq_one p G)
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hcount).1
  have htop : (P : Subgroup G) = ⊤ :=
    P.normal_of_subsingleton.eq_bot_or_eq_top.resolve_left (P.ne_bot_of_dvd_card hp)
  have hpg : IsPGroup p G := by
    have h := P.isPGroup'
    rw [htop] at h
    exact h.of_equiv Subgroup.topEquiv
  have hn : (Subgroup.center G).Normal := inferInstance
  have hc := hn.eq_bot_or_eq_top.resolve_left hpg.bot_lt_center.ne'
  intro a b
  have hb : b ∈ Subgroup.center G := hc.symm ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro S _ _ _ hle hodd
  obtain ⟨p, hp, hprime, hu⟩ := odd_order_prime (Nat.card S)
    (Finset.mem_Icc.mpr ⟨Finite.one_lt_card, hle⟩) (Nat.odd_iff.mp hodd)
  have : Fact p.Prime := ⟨hprime⟩
  exact comm_of_sylow_congruence (Nat.mem_divisors.mp hp).1 hu
