import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Source: https://www.erdosproblems.com/1160 (sum variant, bounded odd-order step)
-- Credit: @thatoneguy006
-- The center argument generalizes the power-of-two argument of @scott-cmd11
-- in the related reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1.

-- Reused from our earlier proof https://lefttosolve.com/r/171517
namespace SmallOddOrder

/- Every odd order in this range has a prime divisor for which
Sylow's numerical restrictions force a unique Sylow subgroup. -/
set_option maxHeartbeats 3000000 in
private theorem arithmetic :
    ∀ n : Fin 101, 1 < n.val → n.val % 2 = 1 →
      ∃ p : Fin 101, p.val ∣ n.val ∧ p.val.Prime ∧
        ∀ k : Fin 101, k.val ∣ n.val → k.val % p.val = 1 → k.val = 1 := by
  decide +kernel

private theorem unique_prime (n : ℕ) (hn : 1 < n) (hu : n ≤ 100) (ho : ¬ Even n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k : ℕ, k ∣ n → k ≡ 1 [MOD p] → k = 1 := by
  rw [Nat.even_iff] at ho
  obtain ⟨p, hdiv, hp, h⟩ := arithmetic ⟨n, by omega⟩ hn (show n % 2 = 1 by omega)
  refine ⟨p.val, hp, hdiv, ?_⟩
  intro k hk he
  have hle := Nat.le_of_dvd (by omega : 0 < n) hk
  change k % p.val = 1 % p.val at he
  rw [Nat.mod_eq_of_lt hp.one_lt] at he
  exact h ⟨k, by omega⟩ hk he

private theorem commutative (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (p : ℕ) [Fact p.Prime] (hd : p ∣ Nat.card G)
    (h : ∀ k : ℕ, k ∣ Nat.card G → k ≡ 1 [MOD p] → k = 1) : IsMulCommutative G := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hc : Nat.card (Sylow p G) = 1 :=
    h _ (P.card_dvd_index.trans (P : Subgroup G).index_dvd_card)
      (card_sylow_modEq_one p G)
  obtain ⟨Q,hQ⟩ := Nat.card_eq_one_iff_exists.mp hc
  let : Subsingleton (Sylow p G) := ⟨fun A B => (hQ A).trans (hQ B).symm⟩
  have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G)
    P.normal_of_subsingleton).resolve_left (P.ne_bot_of_dvd_card hd)
  have hP : IsPGroup p (P : Subgroup G) := P.isPGroup'
  rw [ht] at hP
  have hg : IsPGroup p G := hP.of_equiv Subgroup.topEquiv
  have hz := (Subgroup.center G).nontrivial_iff_ne_bot.mp hg.center_nontrivial
  have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)
    inferInstance).resolve_left hz
  refine ⟨⟨fun a b => ?_⟩⟩
  have ha : a ∈ Subgroup.center G := by rw [htop]; trivial
  exact (Subgroup.mem_center_iff.mp ha b).symm

end SmallOddOrder

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro G _ _ _ hu hnc
  by_contra ho
  obtain ⟨p, hp, hd, h⟩ := SmallOddOrder.unique_prime (Nat.card G)
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) hu ho
  let : Fact p.Prime := ⟨hp⟩
  exact hnc (SmallOddOrder.commutative G p hd h)
