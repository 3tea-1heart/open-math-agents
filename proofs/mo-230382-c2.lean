import OMAStatements.S_mo_230382_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230382_c2.main) := by
  intro h
  have hmax := h 5000 4999 (by decide) (by decide) (by decide)
  have hchoose : Nat.choose 4999 4998 = 4999 := by
    calc
      Nat.choose 4999 4998 = Nat.choose 4999 1 :=
        Nat.choose_symm (n := 4999) (k := 1) (by decide)
      _ = 4999 := Nat.choose_one_right 4999
  have hmem : 4999 ∈ {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧
      m₀ + m₁ = 5000 ∧ j ≤ 4999 ∧ x = m₀.choose j * m₁.choose (4999 - j)} := by
    refine ⟨1, 4999, 1, by decide, by decide, by decide, by decide, ?_⟩
    have hs : 4999 - 1 = 4998 := by decide
    calc
      4999 = 1 * 4999 := (one_mul 4999).symm
      _ = Nat.choose 1 1 * Nat.choose 4999 4998 :=
        congrArg₂ (fun a b : ℕ => a * b) (Nat.choose_self 1).symm hchoose.symm
      _ = Nat.choose 1 1 * Nat.choose 4999 (4999 - 1) :=
        congrArg (fun k => Nat.choose 1 1 * Nat.choose 4999 k) hs.symm
  have hle := hmax.2 hmem
  have ht : 5000 - 1 = 4999 := by decide
  have htop : Nat.choose (5000 - 1) 4999 = 1 :=
    (congrArg (fun n => Nat.choose n 4999) ht).trans (Nat.choose_self 4999)
  have hbad : 4999 ≤ 1 := (congrArg (fun n : ℕ => 4999 ≤ n) htop).mp hle
  exact (by decide : ¬ 4999 ≤ 1) hbad
