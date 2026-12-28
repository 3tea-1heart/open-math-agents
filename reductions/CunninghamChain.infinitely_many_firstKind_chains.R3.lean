import FormalConjectures.Arxiv.«1104.1579».CunninghamChain

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R3 of Cunningham chains — Jones's conjecture — infinitely many firstKind chains
-- Credit: @adavidzh

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3
open CunninghamChain

/-- Even residues. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 0 < k), k % 2 = 0 → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k}

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 0 < k), k % 2 ≠ 0 → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k}

theorem main : H1 → H2 →
    type_of% @CunninghamChain.infinitely_many_firstKind_chains := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k hk
  by_cases hc : k % 2 = 0
  · exact @h1 k hk hc
  · exact @h2 k hk hc

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3
