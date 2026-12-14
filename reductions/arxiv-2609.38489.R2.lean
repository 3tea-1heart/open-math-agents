import OMAStatements.S_arxiv_2609_38489

/-!
Reduction R2 for `arxiv-2609.38489`.

Decouples the exact adaptive quantitative group-testing threshold `328` for `11` tests and `2`
defectives into:
* `H1`: achievability — `328` items are searchable in `11` tests;
* `H2`: converse — no `n > 328` is searchable in `11` tests.
-/

namespace OMA.R_arxiv_2609_38489_R2

open OMA.S_arxiv_2609_38489

/-- Achievability: `328` items with `2` defectives are searchable in `11` adaptive tests. -/
def H1 : Prop :=
  searchable 328 11 ((Finset.univ : Finset (Fin 328)).powersetCard 2)

/-- Converse: no `n > 328` is searchable in `11` adaptive tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 328 < n → ¬ searchable n 11 ((Finset.univ : Finset (Fin n)).powersetCard 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_38489.main := by
  intro h1 h2
  refine ⟨h1, fun n hn => ?_⟩
  by_contra hgt
  exact h2 n (by omega) hn

end OMA.R_arxiv_2609_38489_R2
