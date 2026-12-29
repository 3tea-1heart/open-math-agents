import OMAReductions.R_arxiv_1811_12857_R1

/-!
Split H2 at Fintype.card H = 10.
-/

namespace OMA.R_arxiv_1811_12857_R1_H2_R1

open OMA.S_arxiv_1811_12857

def H1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (a b c : H), Fintype.card H ≤ 10 → 3 ≤ Fintype.card H →
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + b + c = 0 → AddSubgroup.closure ({a, b, c} : Set H) = ⊤ →
    ∃ reduced : MvPowerSeries H ℕ,
      OMA.S_arxiv_1811_12857.colouredSeries a b c =
        OMA.S_arxiv_1811_12857.macMahonAtProduct H ^ Fintype.card H * reduced

def H2 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (a b c : H), 10 < Fintype.card H → 3 ≤ Fintype.card H →
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + b + c = 0 → AddSubgroup.closure ({a, b, c} : Set H) = ⊤ →
    ∃ reduced : MvPowerSeries H ℕ,
      OMA.S_arxiv_1811_12857.colouredSeries a b c =
        OMA.S_arxiv_1811_12857.macMahonAtProduct H ^ Fintype.card H * reduced

theorem main : H1 → H2 → OMA.R_arxiv_1811_12857_R1.H2 := by
  intro h1 h2 H _ _ a b c
  by_cases h : Fintype.card H ≤ 10
  · exact h1 H a b c h
  · exact h2 H a b c (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1811_12857_R1_H2_R1
