import FormalConjectures.Wikipedia.Fermat

/-!
# Multiplicative-Order Divisibility Reduction for Infinitely Many Composite Fermat Numbers (`Fermat.infinite_fermat_composite.R1`)

Reduces `Fermat.infinite_fermat_composite` to:
- `H1`: any odd prime `p < F_n` with `orderOf (2 : ZMod p) = 2 ^ (n + 1)` divides `F_n`, proving
  `F_n` is composite,
- `H2`: for every `N : ℕ`, there exist `n > N` and an odd prime `p < F_n` with
  `orderOf (2 : ZMod p) = 2 ^ (n + 1)`.
-/

namespace OMA.R_Fermat_infinite_fermat_composite_R2

/-- Order criterion: an odd prime `p < F_n` with `orderOf (2 : ZMod p) = 2 ^ (n + 1)` implies `F_n` is composite. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → Odd p → p < n.fermatNumber →
    orderOf (2 : ZMod p) = 2 ^ (n + 1) → ¬ Prime n.fermatNumber

/-- Unbounded existence of Fermat indices `n` having an odd prime `p < F_n` with `orderOf (2 : ZMod p) = 2 ^ (n + 1)`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < n.fermatNumber ∧
    orderOf (2 : ZMod p) = 2 ^ (n + 1)

theorem main : H1 → H2 → type_of% @Fermat.infinite_fermat_composite := by
  intro h1 h2
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, p, hp, hodd, hlt, hord⟩ := h2 N
  exact ⟨n, h1 n p hp hodd hlt hord, hn⟩

end OMA.R_Fermat_infinite_fermat_composite_R2
