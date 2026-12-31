import OMAReductions.R_mo_17313_R2

-- Step mo-17313.R2.H2
-- Credit: @charlesbreeze
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5) for the statement.
-- Source: https://mathoverflow.net/questions/17313
-- Credit: @thatoneguy006 for the reduction and @para1lel for the template viewpoint.
-- Source: https://lefttosolve.com/r/188749
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53f369db116f097bc77665903eac1ab703d930af/reductions/mo-17313.R2.lean
-- Lean proof by GPT-6.

open Relation Set

/- At each vertex form the unordered pair of reachable sets in the
   parity cover. Its members are distinct by the odd-walk obstruction.
   Along any edge the pair stays fixed but its two labels exchange.
   Make one choice per unordered pair, even for an infinite graph. -/
theorem OMA.solution : OMA.R_mo_17313_R2.H2 := by
  classical
  intro X E symm odd
  let R := fun p q : X × Bool => E p.1 q.1 ∧ p.2 ≠ q.2
  let reach := fun (x : X) (b : Bool) => {p | ReflTransGen R (x,b) p}
  have changeSide (x y : X) (e : E x y) (b c : Bool) (ne : b ≠ c) :
      reach x b = reach y c := by
    ext p
    exact ⟨fun h => ReflTransGen.head ⟨symm x y e, ne.symm⟩ h,
      fun h => ReflTransGen.head ⟨e, ne⟩ h⟩
  let sides (x : X) : Set (Set (X × Bool)) := {reach x true, reach x false}
  let choose (S : Set (Set (X × Bool))) : Set (X × Bool) :=
    if h : S.Nonempty then h.choose else ∅
  have mem (x : X) : choose (sides x) ∈ sides x := by
    have h : (sides x).Nonempty := ⟨reach x true, Or.inl rfl⟩
    simp only [choose, dif_pos h]
    exact h.choose_spec
  refine ⟨fun x => decide (choose (sides x) = reach x true), ?_⟩
  intro x y e
  have swap := changeSide x y e true false (by decide)
  have rev := changeSide x y e false true (by decide)
  have same : sides y = sides x := by
    unfold sides
    rw [swap, rev, Set.pair_comm]
  have distinct : reach x true ≠ reach x false := by
    intro eq
    have h : (x,false) ∈ reach x false := ReflTransGen.refl
    rw [← eq] at h
    exact odd x h
  change decide (choose (sides x) = reach x true) ≠ decide (choose (sides y) = reach y true)
  rw [same, ← rev]
  rcases show choose (sides x) = reach x true ∨ choose (sides x) = reach x false from mem x with h | h
  · simp [h, distinct]
  · simp [h, distinct.symm]
