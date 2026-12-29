import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R3

-- Credit: @qixingyiguan
namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1

/-- The number-theoretic input for the cyclic construction. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ Nat.Perfect m

/-- A divisor specifies a unique normal subgroup of the standard cyclic group. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m], ∀ d ∈ m.divisors,
    ∃! H : {H : Subgroup (Multiplicative (ZMod m)) // H.Normal}, Nat.card H.val = d

theorem main : H1 → H2 → OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3.H2 := by
  classical
  rintro abundant classify ⟨n, _, bound⟩
  obtain ⟨m, hnm, hm⟩ := abundant n
  have hm0 : 0 < m := hm.2
  letI : NeZero m := ⟨hm0.ne'⟩
  let G := Multiplicative (ZMod m)
  have cardG : Fintype.card G = m :=
    (Fintype.card_multiplicative (ZMod m)).trans (ZMod.card m)
  have maps (H : {H : Subgroup G // H.Normal}) : Nat.card H.val ∈ m.divisors := by
    refine Nat.mem_divisors.mpr ⟨?_, hm0.ne'⟩
    have div := Subgroup.card_subgroup_dvd_card H.val
    have eqG : Nat.card G = m := (Nat.card_eq_fintype_card).trans cardG
    rwa [eqG] at div
  have hG : LeinsterGroup.IsLeinster G := by
    unfold LeinsterGroup.IsLeinster
    rw [cardG, ← (Nat.perfect_iff_sum_divisors_eq_two_mul hm0).mp hm]
    refine Finset.sum_bij (fun H _ => Nat.card H.val) (fun H _ => maps H) ?_ ?_ (fun _ _ => rfl)
    · intro A _ B _ h
      exact (classify m _ (maps B)).unique h rfl
    · intro d hd
      obtain ⟨H, hH, _⟩ := classify m d hd
      exact ⟨H, Finset.mem_univ _, hH⟩
  exact (Nat.not_lt_of_ge (hnm.trans cardG.ge : n ≤ Fintype.card G)) (bound G _ _ hG)

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1
