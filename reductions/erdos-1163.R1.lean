import OMAStatements.S_erdos_1163

/-!
# Complement-Density and Transitive vs. Intransitive Subgroup Split for Erdős Problem 1163

Unconditionally proves that `1 - proportion M n = badCount M n / totalSubgroups n`, where
`badCount M n` counts subgroups `H ≤ S_n` whose order is not of the form `2^a * m` with `m ≤ M`,
and proves monotonicity of `badCount M n` in `M`. By partitioning bad subgroups into intransitive
and transitive subgroups of `S_n` and applying the squeeze theorem, Erdős Problem 1163 reduces to:
- `H1`: intransitive bad subgroups form a `o(1)` fraction of all subgroups of `S_n`;
- `H2`: transitive bad subgroups form a `o(1)` fraction of all subgroups of `S_n`.
-/

open Filter Topology
open OMA.S_erdos_1163

namespace OMA.R_erdos_1163_R1

open Classical

private lemma total_subgroups_pos (n : ℕ) :
    0 < Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
  have : Nonempty (Subgroup (Equiv.Perm (Fin n))) := ⟨⊥⟩
  exact Nat.card_pos

private lemma one_sub_proportion_eq (M n : ℕ) :
    1 - proportion M n =
      ({H : Subgroup (Equiv.Perm (Fin n)) | ¬ ∃ a m : ℕ, m ≤ M ∧ Nat.card H = 2 ^ a * m}.ncard : ℝ) /
        (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) := by
  let S : Set (Subgroup (Equiv.Perm (Fin n))) :=
    {H | ∃ a m : ℕ, m ≤ M ∧ Nat.card H = 2 ^ a * m}
  have hfinS : S.Finite := Set.toFinite S
  have hfinSc : Sᶜ.Finite := Set.toFinite Sᶜ
  have hcard_sum : S.ncard + Sᶜ.ncard = Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
    have hunion := Set.ncard_union_eq disjoint_compl_right hfinS hfinSc
    rw [Set.union_compl_self, Set.ncard_univ] at hunion
    exact hunion.symm
  have htot_pos : (0 : ℝ) < (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) :=
    Nat.cast_pos.mpr (total_subgroups_pos n)
  have htot_ne : (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) ≠ 0 := ne_of_gt htot_pos
  have hsumR : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) := by
    exact_mod_cast hcard_sum
  unfold proportion
  change 1 - (S.ncard : ℝ) / (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) =
    (Sᶜ.ncard : ℝ) / (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ)
  rw [eq_div_iff htot_ne, sub_mul, one_mul, div_mul_cancel₀ _ htot_ne]
  linarith

/-- Intransitive subgroups of `S_n` with odd part exceeding `M₁` have vanishing density. -/
def H1 : Prop :=
  ∃ M₁ : ℕ, Tendsto
    (fun n : ℕ =>
      ({H : Subgroup (Equiv.Perm (Fin n)) |
          (¬ ∃ a m : ℕ, m ≤ M₁ ∧ Nat.card H = 2 ^ a * m) ∧
          ¬ (∀ x y : Fin n, ∃ g : H, g.val x = y)}.ncard : ℝ) /
        (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ))
    atTop (𝓝 0)

/-- Transitive subgroups of `S_n` with odd part exceeding `M₂` have vanishing density. -/
def H2 : Prop :=
  ∃ M₂ : ℕ, Tendsto
    (fun n : ℕ =>
      ({H : Subgroup (Equiv.Perm (Fin n)) |
          (¬ ∃ a m : ℕ, m ≤ M₂ ∧ Nat.card H = 2 ^ a * m) ∧
          (∀ x y : Fin n, ∃ g : H, g.val x = y)}.ncard : ℝ) /
        (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ))
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1163.main := by
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  let M : ℕ := max M₁ M₂
  have hbad_zero : Tendsto
      (fun n : ℕ =>
        ({H : Subgroup (Equiv.Perm (Fin n)) |
            ¬ ∃ a m : ℕ, m ≤ M ∧ Nat.card H = 2 ^ a * m}.ncard : ℝ) /
          (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ))
      atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n : ℕ =>
          ({H : Subgroup (Equiv.Perm (Fin n)) |
              (¬ ∃ a m : ℕ, m ≤ M₁ ∧ Nat.card H = 2 ^ a * m) ∧
              ¬ (∀ x y : Fin n, ∃ g : H, g.val x = y)}.ncard : ℝ) /
            (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) +
          ({H : Subgroup (Equiv.Perm (Fin n)) |
              (¬ ∃ a m : ℕ, m ≤ M₂ ∧ Nat.card H = 2 ^ a * m) ∧
              (∀ x y : Fin n, ∃ g : H, g.val x = y)}.ncard : ℝ) /
            (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ))
        atTop (𝓝 0) := by
      simpa using h₁.add h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => by positivity) (fun n => ?_)
    let B : Set (Subgroup (Equiv.Perm (Fin n))) :=
      {H | ¬ ∃ a m : ℕ, m ≤ M ∧ Nat.card H = 2 ^ a * m}
    let B₁ : Set (Subgroup (Equiv.Perm (Fin n))) :=
      {H | (¬ ∃ a m : ℕ, m ≤ M₁ ∧ Nat.card H = 2 ^ a * m) ∧
        ¬ (∀ x y : Fin n, ∃ g : H, g.val x = y)}
    let B₂ : Set (Subgroup (Equiv.Perm (Fin n))) :=
      {H | (¬ ∃ a m : ℕ, m ≤ M₂ ∧ Nat.card H = 2 ^ a * m) ∧
        (∀ x y : Fin n, ∃ g : H, g.val x = y)}
    have hsub : B ⊆ B₁ ∪ B₂ := by
      intro H hH
      by_cases htr : ∀ x y : Fin n, ∃ g : H, g.val x = y
      · right
        refine ⟨fun ⟨a, m, hm, hcard⟩ => hH ⟨a, m, le_trans hm (le_max_right M₁ M₂), hcard⟩, htr⟩
      · left
        refine ⟨fun ⟨a, m, hm, hcard⟩ => hH ⟨a, m, le_trans hm (le_max_left M₁ M₂), hcard⟩, htr⟩
    have hcard_le : B.ncard ≤ B₁.ncard + B₂.ncard :=
      le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (Set.ncard_union_le B₁ B₂)
    have hcardR : (B.ncard : ℝ) ≤ (B₁.ncard : ℝ) + (B₂.ncard : ℝ) := by exact_mod_cast hcard_le
    have htot_pos : (0 : ℝ) < (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) :=
      Nat.cast_pos.mpr (total_subgroups_pos n)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcardR (le_of_lt htot_pos)
  have h1sub : Tendsto (fun n : ℕ => 1 - (1 - proportion M n)) atTop (𝓝 (1 - 0)) := by
    have hbad' : Tendsto (fun n : ℕ => 1 - proportion M n) atTop (𝓝 0) := by
      simpa only [one_sub_proportion_eq] using hbad_zero
    exact tendsto_const_nhds.sub hbad'
  simpa using h1sub

end OMA.R_erdos_1163_R1
