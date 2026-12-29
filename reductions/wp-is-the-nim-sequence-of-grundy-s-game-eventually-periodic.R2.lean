import OMAStatements.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic

-- Reduction wp-is-the-nim-sequence-of-grundy-s-game-eventually-periodic.R2 of Grundy's game eventual periodicity
-- Credit: @Inous2018

/-!
# Finite-Horizon Lookback Automaton and Guy-Smith Window Reduction for Grundy's Game (`R2`)

We decompose Berlekamp-Conway-Guy's eventual periodicity conjecture for Grundy's game (`grundy`)
into three self-contained hypotheses and prove both the finite-horizon `mex` determination lemma
and Guy-Smith's finite-window periodicity theorem unconditionally in the reduction glue:

1. `H1` (**Lookback-Automaton Finite-Window Collision**): whenever `grundy` is uniformly bounded by
   `B` and for `m >= M` is uniquely determined by the length-`K` lookback tuple
   `(grundy (m - 1), ..., grundy (m - K))`, there exist `N₀ > 0` and `p > 0` such that
   `grundy (n + p) = grundy n` across the finite Guy-Smith certifying window
   `N₀ <= n < 2 * N₀ + 2 * p` (unconditionally true by Pigeonhole on `Fin K -> Fin B`).
2. `H2` (**Uniform Nim-Value Bound**): the Sprague-Grundy values `grundy n` are uniformly bounded.
3. `H3` (**Finite Effective Split Horizon**): there exist a finite small-heap horizon `K > 0` and
   threshold `M > 2 * K` such that for every `n >= M`, every attainable split nim-sum
   `grundy a ^^^ grundy (n - a)` (`0 < a`, `2 * a < n`) is already realized by a bounded split
   `0 < b <= K`.

In the reduction glue (`grundy_eq_of_lookback_eq` and `periodic_of_guy_smith_window`), we prove:
- Finite effective split horizon `H3` forces `grundy m` (`m >= M`) to depend solely on the
  length-`K` lookback values `grundy (m - 1), ..., grundy (m - K)`;
- Guy-Smith's finite-window periodicity criterion: agreement `grundy (n + p) = grundy n` on the
  finite block `N₀ <= n < 2 * N₀ + 2 * p` (`N₀ > 0`, `p > 0`) propagates by strong induction to all
  `n >= N₀`.
-/

namespace OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2

open OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic (grundy)

/-- Deterministic length-`K` lookback determination of a uniformly bounded `grundy` sequence yields
a positive threshold `N₀` and period `p` agreeing across the Guy-Smith finite certifying window
`N₀ ≤ n < 2 * N₀ + 2 * p`. -/
def H1 : Prop :=
  ∀ B K M : ℕ, 0 < K → K ≤ M →
    (∀ n : ℕ, grundy n < B) →
    (∀ m₁ m₂ : ℕ, M ≤ m₁ → M ≤ m₂ →
      (∀ d : ℕ, 0 < d ∧ d ≤ K → grundy (m₁ - d) = grundy (m₂ - d)) →
      grundy m₁ = grundy m₂) →
    ∃ N₀ p : ℕ, 0 < N₀ ∧ 0 < p ∧
      ∀ n : ℕ, N₀ ≤ n → n < 2 * N₀ + 2 * p → grundy (n + p) = grundy n

/-- Uniform upper bound on the Sprague-Grundy values of Grundy's game. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, grundy n < B

/-- Finite effective split horizon: for heaps `n ≥ M` (`M > 2 * K`), every unequal split nim-sum
is realized by a split whose smaller heap has size at most `K`. -/
def H3 : Prop :=
  ∃ K M : ℕ, 0 < K ∧ 2 * K < M ∧
    ∀ n : ℕ, M ≤ n → ∀ a : ℕ, 0 < a ∧ 2 * a < n →
      ∃ b : ℕ, 0 < b ∧ b ≤ K ∧ grundy a ^^^ grundy (n - a) = grundy b ^^^ grundy (n - b)

/-- Under a finite effective split horizon `K` above `M > 2 * K`, `grundy m` for `m ≥ M` is
uniquely determined by the `K` preceding values `grundy (m - 1), ..., grundy (m - K)`. -/
lemma grundy_eq_of_lookback_eq {K M : ℕ} (_hK : 0 < K) (hKM : 2 * K < M)
    (hsplit : ∀ n : ℕ, M ≤ n → ∀ a : ℕ, 0 < a ∧ 2 * a < n →
      ∃ b : ℕ, 0 < b ∧ b ≤ K ∧ grundy a ^^^ grundy (n - a) = grundy b ^^^ grundy (n - b))
    {m₁ m₂ : ℕ} (hm₁ : M ≤ m₁) (hm₂ : M ≤ m₂)
    (hlook : ∀ d : ℕ, 0 < d ∧ d ≤ K → grundy (m₁ - d) = grundy (m₂ - d)) :
    grundy m₁ = grundy m₂ := by
  rw [grundy.eq_def m₁, grundy.eq_def m₂]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx₁ a ha
    obtain ⟨b, hb_pos, hb_le, hbeq⟩ := hsplit m₂ hm₂ a ha
    rw [hbeq, ← hlook b ⟨hb_pos, hb_le⟩]
    exact hx₁ b ⟨hb_pos, by omega⟩
  · intro hx₂ a ha
    obtain ⟨b, hb_pos, hb_le, hbeq⟩ := hsplit m₁ hm₁ a ha
    rw [hbeq, hlook b ⟨hb_pos, hb_le⟩]
    exact hx₂ b ⟨hb_pos, by omega⟩

/-- Guy-Smith finite-window periodicity theorem for Grundy's game: if `grundy (n + p) = grundy n`
holds on the finite interval `N₀ ≤ n < 2 * N₀ + 2 * p` (`N₀ > 0`, `p > 0`), then it holds for all
`n ≥ N₀`. -/
lemma periodic_of_guy_smith_window {N₀ p : ℕ} (hN₀ : 0 < N₀) (hp : 0 < p)
    (hwin : ∀ n : ℕ, N₀ ≤ n → n < 2 * N₀ + 2 * p → grundy (n + p) = grundy n) :
    ∀ n : ℕ, N₀ ≤ n → grundy (n + p) = grundy n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 2 * N₀ + 2 * p
    · exact hwin n hn hlt
    · rw [grundy.eq_def (n + p), grundy.eq_def n]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxp b hb
        have hnb_ge : N₀ ≤ n - b := by omega
        have hnb_lt : n - b < n := by omega
        have heq : grundy (n + p - b) = grundy (n - b) := by
          have hstep := ih (n - b) hnb_lt hnb_ge
          rwa [show (n - b) + p = n + p - b by omega] at hstep
        rw [← heq]
        exact hxp b ⟨hb.1, by omega⟩
      · intro hxn a ha
        by_cases h2a : 2 * a < n
        · have hna_ge : N₀ ≤ n - a := by omega
          have hna_lt : n - a < n := by omega
          have heq : grundy (n + p - a) = grundy (n - a) := by
            have hstep := ih (n - a) hna_lt hna_ge
            rwa [show (n - a) + p = n + p - a by omega] at hstep
          rw [heq]
          exact hxn a ⟨ha.1, h2a⟩
        · have hap_ge : N₀ ≤ a - p := by omega
          have hap_lt : a - p < n := by omega
          have heq : grundy a = grundy (a - p) := by
            have hstep := ih (a - p) hap_lt hap_ge
            rwa [show (a - p) + p = a by omega] at hstep
          rw [heq, show n + p - a = n - (a - p) by omega]
          exact hxn (a - p) ⟨by omega, by omega⟩

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic.main := by
  intro h1 h2 h3
  rcases h2 with ⟨B, hB⟩
  rcases h3 with ⟨K, M, hK, hKM, hsplit⟩
  obtain ⟨N₀, p, hN₀, hp, hwin⟩ :=
    h1 B K M hK (by omega) hB (fun m₁ m₂ hm₁ hm₂ hlook =>
      grundy_eq_of_lookback_eq hK hKM hsplit hm₁ hm₂ hlook)
  exact ⟨N₀, p, hp, periodic_of_guy_smith_window hN₀ hp hwin⟩

end OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2
