import OMAReductions.R_mo_265679_R1

/-!
# Low-Dimension (`n ≤ 1`) and `p = 2` Reduction for mo-265679.R1.H1

Rota's basis selection property holds unconditionally in dimensions `n = 0` and `n = 1` over any
field `K`, and on the `RotaOver (ZMod 2)` branch the prime `p = 2` is immediate.
-/

namespace OMA.R_mo_265679_R1_H1_R1

open OMA.S_mo_265679

/-- Unconditional basis selection in dimensions `n ≤ 1` over any field, plus `p = 2` from `RotaOver (ZMod 2)`. -/
def H1 : Prop :=
  (∀ (K : Type) [Field K] (n : ℕ), n ≤ 1 →
    ∀ row : Fin n → Module.Basis (Fin n) K (Fin n → K),
      ∃ perm : Fin n → Equiv.Perm (Fin n), ∀ j : Fin n,
        ∃ col : Module.Basis (Fin n) K (Fin n → K),
          ∀ i : Fin n, col i = row i (perm i j)) ∧
  (RotaOver (ZMod 2) → ∀ (p : ℕ) [Fact p.Prime], p = 2 → RotaOver (ZMod p))

/-- Prime-field transfer restricted to dimensions `2 ≤ n` (and odd primes `3 ≤ p` on the `ZMod 2` branch). -/
def H2 : Prop :=
  (RotaOver ℝ → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 2 ≤ n →
    ∀ row : Fin n → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p),
      ∃ perm : Fin n → Equiv.Perm (Fin n), ∀ j : Fin n,
        ∃ col : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p),
          ∀ i : Fin n, col i = row i (perm i j)) ∧
  (RotaOver (ZMod 2) → ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (n : ℕ), 2 ≤ n →
    ∀ row : Fin n → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p),
      ∃ perm : Fin n → Equiv.Perm (Fin n), ∀ j : Fin n,
        ∃ col : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p),
          ∀ i : Fin n, col i = row i (perm i j))

theorem main : H1 → H2 → OMA.R_mo_265679_R1.H1 := by
  rintro ⟨hlow, hp2⟩ ⟨hreal, hmod2⟩ hsrc p hp
  rcases hsrc with hR | hZ2
  · intro n row
    by_cases hn : n ≤ 1
    · exact hlow (ZMod p) n hn row
    · exact hreal hR p n (by omega) row
  · by_cases heq : p = 2
    · exact hp2 hZ2 p heq
    · have hp3 : 3 ≤ p := by
        have := hp.out.two_le
        omega
      intro n row
      by_cases hn : n ≤ 1
      · exact hlow (ZMod p) n hn row
      · exact hmod2 hZ2 p hp3 n (by omega) row

end OMA.R_mo_265679_R1_H1_R1
