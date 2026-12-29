import OMAStatements.S_oeis_a336744_c2

/-!
# Reduction of A336744 by peeling off the universal fixed-point cycle `{1}`

Every base `b >= 2` has the fixed point `1` (`Ssq b 1 = 1`), giving the cycle `Orb b 1 ∈ Cycles b`.
Moreover `Cycles b` is finite for every base `b >= 2`. Together these give
`(Cycles b).ncard = (Cycles b \ {Orb b 1}).ncard + 1`, reducing `OMA.S_oeis_a336744_c2.main` to:
* `H1`: for every base `b >= 2`, `Orb b 1 ∈ Cycles b`.
* `H2`: for every base `b >= 2`, `(Cycles b).Finite`.
* `H3`: infinitely many bases `b >= 2` have exactly two cycles other than `Orb b 1`.
-/

namespace OMA.R_oeis_a336744_c2_R1

open OMA.S_oeis_a336744_c2

/-- `H1`: the fixed-point orbit `Orb b 1` lies in `Cycles b` for every base `b >= 2`. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → Orb b 1 ∈ Cycles b

/-- `H2`: `Cycles b` is finite for every base `b >= 2`. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → (Cycles b).Finite

/-- `H3`: infinitely many bases `b >= 2` have exactly two cycles distinct from `Orb b 1`. -/
def H3 : Prop :=
  {b : ℕ | 2 ≤ b ∧ (Cycles b \ {Orb b 1}).ncard = 2}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a336744_c2.main := by
  intro h1 h2 h3
  refine h3.mono fun b hb => ⟨hb.1, ?_⟩
  have hdiff : (Cycles b \ {Orb b 1}).ncard = 2 := hb.2
  have hmem : Orb b 1 ∈ Cycles b := h1 b hb.1
  have hfin : (Cycles b).Finite := h2 b hb.1
  have hEq : Cycles b = insert (Orb b 1) (Cycles b \ {Orb b 1}) := by
    ext O
    simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · intro hO
      by_cases h : O = Orb b 1
      · exact Or.inl h
      · exact Or.inr ⟨hO, h⟩
    · rintro (rfl | ⟨hO, _⟩)
      · exact hmem
      · exact hO
  have hnot : Orb b 1 ∉ Cycles b \ {Orb b 1} := by simp
  have hfin' : (Cycles b \ {Orb b 1}).Finite := hfin.subset Set.diff_subset
  rw [hEq, Set.ncard_insert_of_notMem hnot hfin', hdiff]

end OMA.R_oeis_a336744_c2_R1
