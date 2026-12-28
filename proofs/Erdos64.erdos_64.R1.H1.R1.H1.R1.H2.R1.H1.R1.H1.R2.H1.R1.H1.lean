import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1
-- Credit: @JJYYY-JJY
-- H1 := ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → Odd (Nat.card S) →     (∀ L : Subgroup S, L ≠ ⊤ → Group.IsSolvable L) →     (∀ P : Sylow (Nat.card S).minFac S, ¬ IsCyclic P) →     ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S,       Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)

-- Sylow's third theorem suffices for the small-order branch.
-- A unique Sylow subgroup of a simple group fills the group, forcing cyclicity.
-- This proves only the branch with odd order at most 100.

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem small_order (n : ℕ) (hn : 1 < n) (hle : n ≤ 100) (odd : Odd n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ t : ℕ, t ∣ n → t % p = 1 → t = 1 := by
  have cert : ∀ m : Fin 101, 1 < m.val → m.val % 2 = 1 →
      ∃ p : Fin 101, p.val.Prime ∧ p.val ∣ m.val ∧
        ∀ t : Fin 101, t.val ∣ m.val → t.val % p.val = 1 → t.val = 1 := by
    decide +kernel
  obtain ⟨p, hp, hd, ht⟩ := cert ⟨n, by omega⟩ hn (Nat.odd_iff.mp odd)
  refine ⟨p.val, hp, hd, ?_⟩
  intro t htdiv
  have htn := Nat.le_of_dvd (by omega : 0 < n) htdiv
  exact ht ⟨t, by omega⟩ htdiv

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro S _ _ _ hsize hodd _ hnoncyclic
  have hS : 1 < Nat.card S := Finite.one_lt_card
  obtain ⟨p, hp, hd, hsmall⟩ := small_order (Nat.card S) hS hsize hodd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p S))
  have hcard : Nat.card (Sylow p S) = 1 := by
    apply hsmall _ (P.card_dvd_index.trans P.toSubgroup.index_dvd_card)
    have hmod : Nat.card (Sylow p S) % p = 1 % p := card_sylow_modEq_one p S
    exact hmod.trans (Nat.mod_eq_of_lt hp.one_lt)
  let : Subsingleton (Sylow p S) := (Nat.card_eq_one_iff_unique.mp hcard).1
  have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup
    P.normal_of_subsingleton).resolve_left (P.ne_bot_of_dvd_card hd)
  have hn : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
  rw [htop] at hn
  let : Group.IsNilpotent S := Group.isNilpotent_top.mp hn
  obtain ⟨Q⟩ := (Sylow.nonempty : Nonempty (Sylow (Nat.card S).minFac S))
  exact (hnoncyclic Q inferInstance).elim
