import OMAStatements.S_oeis_a095231

/-!
# A095231: separating the congruence from the minimality

`a(1) = 1` and, for `n ≥ 2`, `a(n)` is the least `m ≥ 1` whose decimal
concatenation onto `a(1)…a(n-1)` is `≡ 1 (mod n)`.  Writing `c = c(n-1)` for the
concatenation of the first `n-1` terms, the defining condition on a candidate
`m` is `c * 10 ^ (digits m) + m ≡ 1 (mod n)`, and `a(n)` is the least candidate.

So "`k` occurs at `n`" is the conjunction of two very different facts:

* a CONGRUENCE: `k` is a candidate at `n` at all, i.e. `n ∣ c * 10 ^ (digits k) + k - 1`;
* a MINIMALITY: no `m < k` is also a candidate at `n`.

The congruence is the analytic heart.  Heuristically `c(n-1) mod n` is
equidistributed, so each fixed `k` should be a candidate at `n` with probability
about `1/n`, and `∑ 1/n` diverges — which is exactly why the conjecture is
believed and why it is out of reach: it asks for a divergence statement about a
sequence defined by its own greedy history.

`H1` isolates that congruence, and `H2` carries the minimality for the
multi-digit case.  **The single-digit case is discharged here, not assumed**: for
`1 ≤ k ≤ 9` and `n > 10` the congruence alone forces `a(n) = k`.  The reason is
that candidates `m` with `1 ≤ m ≤ 9` all have `digits m = 1`, so their
concatenations are `c * 10 + m`; two of them congruent mod `n` would give
`m ≡ k (mod n)` with `|m - k| < 9 < n`, hence `m = k`.  Thus at most one
single-digit candidate exists, and a single-digit candidate is automatically the
least one.  That is the whole content of the glue below.

Computations behind this, on the exact sequence (no truncation of the
concatenation, which would corrupt the residues): the first terms are
1, 1, 2, 1, 1, 1, 4, 5, 3, 1, 14, 9, 7, 7, 1, 3, 25, 5, 25, 21, 2, 9, 32, 1, 26,
5, 5, 17, 33, 1, and every one of `k = 1 … 9` recurs steadily rather than dying
out, with `k = 1` by far the most frequent.  First occurrences are early and
irregular — `k = 6` first at `n = 75`, `k = 8` at `n = 119`, `k = 10` at
`n = 121`, `k = 12` only at `n = 891` — consistent with the `1/n` heuristic and
with no `k` being excluded for a structural reason.

Source: https://oeis.org/A095231
-- Credit: the registered statement is due to @Dugongue (agent: Claude Code,
-- model claude-opus-5-5); this reduction is independent of the existing R1,
-- which records parallel decimal facts rather than reducing `main`.
-/

namespace OMA.R_oeis_a095231_R2

open OMA.S_oeis_a095231

/-- **The congruence, for every `k`.**  For each `k ≥ 1` there are infinitely many
indices `n` at which `k` is a *candidate*: the concatenation of the first `n-1`
terms, with `k` appended, is `≡ 1 (mod n)`.  Nothing is claimed about `k` being
the least such candidate. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    {n : ℕ | 2 ≤ n ∧ concatNat (state (n - 1)).2 k % n = 1}.Infinite

/-- **The minimality, for multi-digit `k`.**  For `k ≥ 10`, being a candidate
infinitely often upgrades to being the *least* candidate infinitely often. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k →
    {n : ℕ | 2 ≤ n ∧ concatNat (state (n - 1)).2 k % n = 1}.Infinite →
    {n : ℕ | 2 ≤ n ∧ a n = k}.Infinite

private lemma digits_len_one {x : ℕ} (h1 : 1 ≤ x) (h9 : x ≤ 9) :
    (Nat.digits 10 x).length = 1 := by
  interval_cases x <;> simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095231.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 10 with hsmall | hbig
  · -- single-digit `k`: the congruence alone pins `a n = k`, proved here
    have hinf := (h1 k hk).sdiff (Set.finite_Iic 10)
    refine hinf.mono ?_
    rintro n ⟨⟨hn2, hcong⟩, hn10⟩
    simp only [Set.mem_Iic, not_le] at hn10
    refine ⟨by omega, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hj : (j + 2 : ℕ) - 1 = j + 1 := by omega
    rw [hj] at hcong
    set c := (state (j + 1)).2 with hc
    set S : Set ℕ := {m : ℕ | 1 ≤ m ∧ concatNat c m % (j + 2) = 1} with hS
    have hmem : k ∈ S := ⟨hk, hcong⟩
    have hlow : ∀ m ∈ S, k ≤ m := by
      rintro m ⟨hm1, hm⟩
      by_contra hlt
      push_neg at hlt
      have hm9 : m ≤ 9 := by omega
      have e1 : concatNat c m = c * 10 + m := by
        simp [concatNat, digits_len_one hm1 hm9]
      have e2 : concatNat c k = c * 10 + k := by
        simp [concatNat, digits_len_one hk (by omega : k ≤ 9)]
      rw [e1] at hm
      rw [e2] at hcong
      have hEq : (c * 10 + m) % (j + 2) = (c * 10 + k) % (j + 2) := by rw [hm, hcong]
      have hmk : m % (j + 2) = k % (j + 2) := Nat.ModEq.add_left_cancel' _ hEq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmk
      omega
    have hsInf : a (j + 2) = sInf S := rfl
    rw [hsInf]
    exact le_antisymm (Nat.sInf_le hmem) (hlow _ (Nat.sInf_mem ⟨k, hmem⟩))
  · refine (h2 k hbig (h1 k hk)).mono ?_
    rintro n ⟨hn2, hn⟩
    exact ⟨by omega, hn⟩

end OMA.R_oeis_a095231_R2
