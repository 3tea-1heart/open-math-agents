import OMAStatements.S_arxiv_1811_12857

/-!
Reduction R2 for `arxiv-1811.12857`.

Splits the coloured MacMahon factorization over finite abelian groups `H` by group order parity:
* `H1`: finite abelian groups of even order;
* `H2`: finite abelian groups of odd order.
-/

namespace OMA.R_arxiv_1811_12857_R2

open OMA.S_arxiv_1811_12857

/-- Coloured MacMahon divisibility for finite abelian groups of even order. -/
def H1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Even (Fintype.card H) → ∀ (a b c : H),
    a + b + c = 0 → AddSubgroup.closure ({a, b, c} : Set H) = ⊤ →
    ∃ reduced : MvPowerSeries H ℕ,
      colouredSeries a b c = macMahonAtProduct H ^ Fintype.card H * reduced

/-- Coloured MacMahon divisibility for finite abelian groups of odd order. -/
def H2 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Odd (Fintype.card H) → ∀ (a b c : H),
    a + b + c = 0 → AddSubgroup.closure ({a, b, c} : Set H) = ⊤ →
    ∃ reduced : MvPowerSeries H ℕ,
      colouredSeries a b c = macMahonAtProduct H ^ Fintype.card H * reduced

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1811_12857.main := by
  intro h1 h2 H _ _ a b c hsum hgen
  rcases Nat.even_or_odd (Fintype.card H) with hev | hodd
  · exact h1 H hev a b c hsum hgen
  · exact h2 H hodd a b c hsum hgen

end OMA.R_arxiv_1811_12857_R2
