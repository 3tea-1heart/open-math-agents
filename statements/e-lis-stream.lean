import Mathlib

/-!
# Polylog-space one-pass streaming estimate of LIS length

Source: https://www.wisdom.weizmann.ac.il/~robi/papers/GJKK-stream-SODA07.pdf
Credit: @arjmohammed124

The open question (Gopalan--Jayram--Krauthgamer--Kumar; ECCC 2025/197, Open
Problem 44 of sublinear.info): is there a randomized one-pass streaming
algorithm using polylog(n) bits that, on every length-n sequence over {1,...,n},
outputs with probability at least 2/3 a value between L/2 and L, where L is the
length of the longest increasing subsequence?

Modelling choices.
* A length-n sequence over {1,...,n} is a list of length n with entries in
  `Fin n` (the order isomorphism `Fin n` with {1,...,n} preserves increasing
  subsequences).
* `lis a` is the largest k such that some subsequence of `a` of length k is
  strictly increasing (both indices and values increase).
* A deterministic one-pass streaming algorithm with `s` bits of memory is an
  initial state, a transition reading one symbol, and an output function, with
  all states in `Fin (2 ^ s)`; thus the memory bound holds after every prefix of
  the stream.
* A randomized algorithm is a finite mixture of deterministic ones (public
  coins, not charged to the memory): a nonempty finite set of outcomes of size
  `Ω` with a one-pass algorithm per outcome. Its success probability is the
  fraction of outcomes on which the output lies between `lis a / 2` and `lis a`.
* Polylog space means `s n ≤ C * (log_2 n + 1) ^ c` for some constants `c, C`.
-/

namespace OMA.S_e_lis_stream

/-- `lis a` = length of a longest strictly increasing subsequence of `a`. -/
noncomputable def lis {n : ℕ} (a : List (Fin n)) : ℕ := by
  classical
  exact (Finset.range (a.length + 1)).sup fun k =>
    if ∃ f : Fin k → Fin a.length, StrictMono f ∧ StrictMono (fun i => a.get (f i))
    then k else 0

/-- Deterministic one-pass streaming algorithm with `s` bits of memory on inputs from `Fin n`. -/
structure OnePass (n s : ℕ) where
  init : Fin (2 ^ s)
  step : Fin (2 ^ s) → Fin n → Fin (2 ^ s)
  out : Fin (2 ^ s) → ℕ

/-- Output of a deterministic one-pass algorithm after reading the stream `a`. -/
def OnePass.run {n s : ℕ} (A : OnePass n s) (a : List (Fin n)) : ℕ :=
  A.out (a.foldl A.step A.init)

/-- The outcomes on which `A` returns a value between `lis a / 2` and `lis a`. -/
noncomputable def goodOutcomes {n s Ω : ℕ} (A : Fin Ω → OnePass n s)
    (a : List (Fin n)) : Finset (Fin Ω) := by
  classical
  exact Finset.univ.filter fun ω =>
    lis a ≤ 2 * (A ω).run a ∧ (A ω).run a ≤ lis a

/-- A randomized one-pass streaming algorithm with `s` bits of memory achieves
success probability at least 2/3 on every input stream of length `n`. -/
def Randomized (n s : ℕ) : Prop :=
  ∃ Ω : ℕ, 0 < Ω ∧ ∃ A : Fin Ω → OnePass n s,
    ∀ a : List (Fin n), a.length = n → 2 * Ω ≤ 3 * (goodOutcomes A a).card

/-- Space `s` is polylogarithmic: `s n ≤ C * (log_2 n + 1) ^ c` for some `c, C`. -/
def Polylog (s : ℕ → ℕ) : Prop :=
  ∃ c C : ℕ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → s n ≤ C * (Nat.log 2 n + 1) ^ c

/-- There is a randomized one-pass streaming algorithm using polylog(n) bits
that, on every length-n sequence over {1,...,n}, outputs with probability at
least 2/3 a value between `L / 2` and `L`, where `L` is the length of a longest
increasing subsequence. -/
theorem main :
    ∃ s : ℕ → ℕ, Polylog s ∧ ∀ n : ℕ, 1 ≤ n → Randomized n (s n) := by
  sorry

end OMA.S_e_lis_stream
