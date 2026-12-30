import OMAReductions.R_arxiv_2502_04540_R3

/-!
# Finite Cayley graphs in the cop-number dichotomies

On a finite graph all distances are bounded by some `D`. A single stationary cop with
reach `D + 1` captures the robber at time zero, so both the weak and the strong game are
won with one cop.
-/

open OMA.S_arxiv_2502_04540

theorem OMA.solution : OMA.R_arxiv_2502_04540_R3.H1 := by
  intro G _ _ _ S _
  obtain ⟨D, hD⟩ := (Set.finite_range fun p : G × G => (cayleyGraph S).dist p.1 p.2).bddAbove
  have key : ∀ (base : G) (robberSpeed R : ℕ),
      HasWinningStrategy (cayleyGraph S) 1 base 1 robberSpeed (D + 1) R := by
    intro base robberSpeed R
    let stay : Move (cayleyGraph S) := ⟨base, base, SimpleGraph.Walk.nil⟩
    refine ⟨⟨fun _ => base, fun _ _ _ => stay⟩, ?_⟩
    intro start robber _
    refine ⟨fun i t => ⟨?_, Nat.zero_le _⟩, Or.inl ⟨0, 0, Or.inl ⟨base, ?_, ?_⟩⟩⟩
    · cases t <;> rfl
    · simp [stay]
    · exact Nat.le_succ_of_le (hD ⟨(base, start), rfl⟩)
  exact ⟨Or.inl ⟨Nat.one_pos, fun base => ⟨1, D + 1, Nat.one_pos, Nat.succ_pos _,
      fun rs R _ _ => key base rs R⟩⟩,
    Or.inl ⟨Nat.one_pos, fun base => ⟨1, Nat.one_pos, fun rs _ => ⟨D + 1, Nat.succ_pos _,
      fun R _ => key base rs R⟩⟩⟩⟩
