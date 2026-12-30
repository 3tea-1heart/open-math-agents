import OMAReductions.R_mo_206188_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

open Subgroup

/- A Sylow count d for a prime divisor p satisfies p*d ∣ n.
Below 51 this alone forces a normal Sylow subgroup except at five orders. -/
private theorem smallOrders : ∀ m : Fin 51, 2 ≤ m.val →
    m.val = 12 ∨ m.val = 24 ∨ m.val = 30 ∨ m.val = 36 ∨ m.val = 48 ∨
    ∃ p : Fin 51, p.val.Prime ∧ p.val ∣ m.val ∧
      ∀ d : Fin 51, p.val * d.val ∣ m.val → d.val % p.val = 1 → d.val = 1 := by
  decide +kernel

private theorem coreStep {G : Type} [Group G] [Finite G] (p e k : ℕ)
    (hp : p.Prime) (hk : 1 < k) (hc : Nat.card G = k * p ^ e)
    (hlt : k.factorial < Nat.card G) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p
    (n := e) (by rw [hc]; exact dvd_mul_left _ _)
  have hi : S.index = k := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e)
    rw [← hS, S.index_mul_card, hS, hc]
  have hd : S.normalCore.index ∣ S.index.factorial := by
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card _
  refine ⟨S.normalCore, inferInstance, ?_, ?_⟩
  · intro h
    rw [h, index_bot, hi] at hd
    exact hlt.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  · intro h
    have ht : S = ⊤ := top_unique (h ▸ S.normalCore_le)
    exact hk.ne ((index_eq_one.mpr ht).symm.trans hi)

private theorem solvable50 (n : ℕ) (hn : n ≤ 50) (G : Type) [Group G] [Finite G]
    (hc : Nat.card G = n) : Group.IsSolvable G := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have hpos : 0 < n := hc ▸ Nat.card_pos
    by_cases h1 : n = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (hc.trans h1)).1
      exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
    have extend (N : Subgroup G) (hnorm : N.Normal) (hN : N ≠ ⊥)
        (hs : Group.IsSolvable N) : Group.IsSolvable G := by
      have prod := N.card_mul_index.trans hc
      have hbig := N.one_lt_card_iff_ne_bot.mpr hN
      have hi : N.index < n := by
        have := Nat.mul_le_mul_right N.index (show 2 ≤ Nat.card N from hbig)
        omega
      refine (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨?_, ih N.index hi
        (hi.le.trans hn) (G ⧸ N) N.index_eq_card.symm⟩
      exact hs
    have core (hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤) :
        Group.IsSolvable G := by
      obtain ⟨N, normal, hbot, htop⟩ := hex
      have hl : Nat.card N < n := by
        have := Nat.mul_le_mul_left (Nat.card N) (show 2 ≤ N.index from
          Subgroup.one_lt_index_of_ne_top htop)
        have := N.card_mul_index.trans hc
        omega
      exact extend N normal hbot (ih _ hl (hl.le.trans hn) N rfl)
    have casesN := smallOrders ⟨n, by omega⟩ (by change 2 ≤ n; omega)
    dsimp only at casesN
    rcases casesN with h | h | h | h | h | ⟨p, hp, hpn, force⟩
    · exact core (coreStep 2 2 3 (by decide) (by decide) (hc.trans h)
        (by rw [hc,h]; decide))
    · exact core (coreStep 2 3 3 (by decide) (by decide) (hc.trans h)
        (by rw [hc,h]; decide))
    · have := IsZGroup.of_squarefree (G := G) (by
        rw [hc, h]
        exact (Nat.squarefree_mul (by decide : Nat.Coprime 6 5)).mpr
          ⟨(Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
            ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩, (by decide : Nat.Prime 5).squarefree⟩)
      infer_instance
    · exact core (coreStep 3 2 4 (by decide) (by decide) (hc.trans h)
        (by rw [hc,h]; decide))
    · exact core (coreStep 2 4 3 (by decide) (by decide) (hc.trans h)
        (by rw [hc,h]; decide))
    · have : Fact p.val.Prime := ⟨hp⟩
      let P : Sylow p.val G := Classical.choice inferInstance
      let N := P.toSubgroup
      have hd : p.val ∣ Nat.card N := P.dvd_card_of_dvd_card (hc.symm ▸ hpn)
      have hmul : p.val * Nat.card (Sylow p.val G) ∣ n :=
        by rw [← hc, ← N.card_mul_index]; exact Nat.mul_dvd_mul hd P.card_dvd_index
      have hdle := (Nat.le_of_dvd hpos (dvd_mul_left _ _ |>.trans hmul)).trans hn
      have he : Nat.card (Sylow p.val G) = 1 := by
        apply force ⟨Nat.card (Sylow p.val G), Nat.lt_succ_of_le hdle⟩ hmul
        exact Eq.trans (card_sylow_modEq_one p.val G) (Nat.mod_eq_of_lt hp.one_lt)
      have : Subsingleton (Sylow p.val G) := (Nat.card_eq_one_iff_unique.mp he).1
      have hbot : N ≠ ⊥ := N.one_lt_card_iff_ne_bot.mp
        (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hd))
      have : Group.IsNilpotent N := P.isPGroup'.isNilpotent
      exact extend N P.normal_of_subsingleton hbot (by infer_instance)

theorem OMA.solution : OMA.R_mo_206188_R1_H2_R1_H2_R1.H1 := by
  classical
  intro G _ _ H hn notSimple noAb _
  rcases subsingleton_or_nontrivial G with h | h
  · exact ⟨1, Subsingleton.elim _ _⟩
  exfalso
  apply notSimple
  refine { eq_bot_or_eq_top_of_normal := ?_ }
  intro N
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    intro normal
    by_cases ht : N = ⊤
    · exact Or.inr ht
    left
    by_contra hb
    have hl : Nat.card N ≤ 50 := by
      have := Nat.mul_le_mul_left (Nat.card N) (show 2 ≤ N.index from
        Subgroup.one_lt_index_of_ne_top ht)
      have := N.card_mul_index
      omega
    have := solvable50 _ hl N rfl
    have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hb
    have hlt : ⁅N, N⁆ < N := by
      rw [← N.range_subtype, MonoidHom.range_eq_map, ← map_commutator, map_subtype_lt_map_subtype]
      exact Group.IsSolvable.commutator_lt_top_of_nontrivial N
    have hcomm := (ih _ hlt (by infer_instance)).resolve_right (hlt.trans_le le_top).ne
    apply hb
    apply noAb _ normal
    intro x hx y hy
    exact (commutator_eq_bot_iff_le_centralizer.mp hcomm hy) x hx
