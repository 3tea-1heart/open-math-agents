import OMAStatements.S_opg_crossing_sequences

/-!
# Strict-Descent Lower Bound and Orientable vs. Nonorientable Split for Crossing Sequences

Unconditionally proves from `StrictAnti a` (`a : Fin (n + 1) → ℕ`) that every entry satisfies
`n - i.val ≤ a i` (in particular `n ≤ a 0`), and splits the crossing-sequence realization problem
into its two independent surface-classification branches:
- `H1`: orientable closed surfaces (`SurfaceKind.orientable`);
- `H2`: nonorientable closed surfaces (`SurfaceKind.nonorientable`).
-/

open OMA.S_opg_crossing_sequences

namespace OMA.R_opg_crossing_sequences_R2

private lemma sub_le_of_strictAnti {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : StrictAnti a) :
    ∀ d : ℕ, ∀ i : Fin (n + 1), n - i.val = d → d ≤ a i := by
  intro d
  induction d with
  | zero => intro _ _; exact Nat.zero_le _
  | succ d ih =>
    intro i hi
    have hlt : i.val < n := by omega
    let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hij : i < j := Fin.lt_def.mpr (by dsimp [j]; omega)
    have hdj : d ≤ a j := ih j (by dsimp [j]; omega)
    have haj : a j < a i := ha hij
    omega

/-- Orientable crossing sequences with the strict-descent lower bound `∀ i, n - i.val ≤ a i`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), StrictAnti a → a (Fin.last n) = 0 →
    (∀ i : Fin (n + 1), n - i.val ≤ a i) →
    ∃ (v : ℕ) (G : SimpleGraph (Fin v)),
      ∀ i : Fin (n + 1), HasCrossingNumber G SurfaceKind.orientable i.val (a i)

/-- Nonorientable crossing sequences with the strict-descent lower bound `∀ i, n - i.val ≤ a i`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), StrictAnti a → a (Fin.last n) = 0 →
    (∀ i : Fin (n + 1), n - i.val ≤ a i) →
    ∃ (v : ℕ) (G : SimpleGraph (Fin v)),
      ∀ i : Fin (n + 1), HasCrossingNumber G SurfaceKind.nonorientable i.val (a i)

theorem main : H1 → H2 → type_of% @OMA.S_opg_crossing_sequences.main := by
  intro h1 h2 n a ha hlast kind
  have hlb : ∀ i : Fin (n + 1), n - i.val ≤ a i :=
    fun i => sub_le_of_strictAnti ha (n - i.val) i rfl
  cases kind with
  | orientable => exact h1 n a ha hlast hlb
  | nonorientable => exact h2 n a ha hlast hlb

end OMA.R_opg_crossing_sequences_R2
