import OMAReductions.R_mo_514726_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The nontrivial normal subgroup inside the Frattini subgroup is solvable
and leaves a quotient of order at most 50. We show all groups up to
that order are solvable. In the simple case, apart from squarefree order
30, a suitable Sylow action has too few points for a faithful action.
-/

open Subgroup

private theorem order_check : ∀ n : Fin 51, 1 < n.val → n.val ≠ 30 →
    ∃ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ),
      p.Prime ∧ p ∣ n.val ∧ ∀ s : Fin 51,
        p * s.val ∣ n.val → s.val % p = 1 % p → s.val.factorial < n.val := by
  decide +kernel

private theorem small_simple (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (size : Nat.card G ≤ 50) : Group.IsSolvable G := by
  by_cases h30 : Nat.card G = 30
  · let _ : IsZGroup G := IsZGroup.of_squarefree (by rw [h30]; decide +kernel)
    infer_instance
  obtain ⟨p, _, hp, hd, hs⟩ := order_check ⟨Nat.card G, by omega⟩ Finite.one_lt_card h30
  change p ∣ Nat.card G at hd
  let _ : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  have hv := P.dvd_card_of_dvd_card hd
  have hdiv : p * Nat.card (Sylow p G) ∣ Nat.card G :=
    (Nat.mul_dvd_mul hv P.card_dvd_index).trans (Subgroup.card_mul_index _).dvd
  have hle := Nat.le_of_dvd (Nat.card_pos (α := G)) hdiv
  have hbound : Nat.card (Sylow p G) < 51 :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ hp.pos).trans hle) (by omega)
  have hf : (Nat.card (Sylow p G)).factorial < Nat.card G :=
    hs ⟨_, hbound⟩ hdiv (card_sylow_modEq_one p G)
  let f := MulAction.toPermHom G (Sylow p G)
  have htop : f.ker = ⊤ := by
    rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h | h
    · have hle' := Nat.card_le_card_of_injective f (f.ker_eq_bot_iff.mp h)
      rw [Nat.card_perm] at hle'
      exact (hf.not_ge hle').elim
    · exact h
  have htriv : ∀ g : G, f g = 1 := fun g =>
    MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [htop]; exact mem_top _)
  let _ : Subsingleton (Sylow p G) := by
    constructor
    intro Q R
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q R
    change f g Q = R at hg
    rw [htriv] at hg
    exact hg
  rcases P.normal_of_subsingleton.eq_bot_or_eq_top with h | h
  · exact (hp.not_dvd_one ((Subgroup.card_eq_one.mpr h) ▸ hv)).elim
  · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
    rw [h, Subgroup.card_top] at hk
    have hpg : IsPGroup p G := IsPGroup.iff_card.mpr ⟨k, hk⟩
    let _ := hpg.isNilpotent
    infer_instance

private theorem all_small (n : ℕ) (hn : n ≤ 50) (G : Type) [Group G] [Finite G]
    (h : Nat.card G = n) : Group.IsSolvable G := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    cases subsingleton_or_nontrivial G with
    | inl hsub => exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
    | inr hnon =>
      by_cases simple : IsSimpleGroup G
      · exact small_simple G (h.le.trans hn)
      obtain ⟨H, hnormal, hb, ht⟩ : ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
        by_contra! no
        exact simple ((isSimpleGroup_iff G).mpr ⟨inferInstance, fun H nh =>
          or_iff_not_imp_left.mpr (no H nh)⟩)
      have hc := H.one_lt_card_iff_ne_bot.mpr hb
      have hi : 1 < H.index := by
        have hp : 0 < H.index := by rw [index_eq_card]; exact Nat.card_pos
        exact lt_of_le_of_ne hp (Ne.symm (mt index_eq_one.mp ht))
      have e := H.card_mul_index.trans h
      have hs : Nat.card H < n := by nlinarith
      have hq : Nat.card (G ⧸ H) < n := by rw [← index_eq_card]; nlinarith
      exact (Group.isSolvable_iff_subgroup_quotient H).mpr
        ⟨ih _ hs (by omega) H rfl, ih _ hq (by omega) (G ⧸ H) rfl⟩

theorem OMA.solution : OMA.R_mo_514726_R2_H2_R1_H3_R1.H1 := by
  intro G _ _ hsize hns _ N _ hN
  have hcard := N.one_lt_card_iff_ne_bot.mpr hN.1
  have hsmall : Nat.card (G ⧸ N) ≤ 50 := by
    rw [← index_eq_card]
    nlinarith [N.card_mul_index]
  let _ : Group.IsNilpotent (frattini G) := frattini_nilpotent
  have hs : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hN.2.1)
  exact (hns.1 ((Group.isSolvable_iff_subgroup_quotient N).mpr
    ⟨hs, all_small _ hsmall _ rfl⟩)).elim
