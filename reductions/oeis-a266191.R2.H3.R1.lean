import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. A midpoint test and a cumulative loss bound for recurrence

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Sources: https://oeis.org/A266191 and lefttosolve2/open-math-agents
PRs #344571 (odd rays and greedy fairness) and #392646 (@MonMothma1ABY,
the product windows and byte scale). The two estimates below remain open.

For an odd multiplier u, f(j) counts indices surviving j bytes beyond
the initial two bits. We only test the size of f at k = floor(d/2).
Starting there, charge the positive part of f(j) - 10 f(j+1) with weight
10^(j-k). No comparison with any other multiplier is required.
The budget allows losing half the midpoint count plus a fixed multiple
of 10^(d-k). The result also works for a multiplier never previously seen.
-/

namespace OMA.R_oeis_a266191_R2_H3_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Supply at a single truncation. The modulus is of order the time horizon. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∀ K : ℕ, ∃ d : ℕ,
    let k := d/2
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    K * 10^(d-k) < (S.filter (fun i => IsFibbinary (u * P i % (4 * 256^k)))).card

/-- Total losses after the midpoint, with natural subtraction. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d : ℕ,
    let k := d/2
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    let f := fun j : ℕ => (S.filter
      (fun i => IsFibbinary (u * P i % (4 * 256^(k+j))))).card
    2 * (∑ j ∈ Finset.range (d-k + (Nat.log 256 u + 1)),
      10^j * (f j - 10 * f (j+1))) ≤ f 0 + C * 10^(d-k)

/-- Finite estimate, with no distributional hypotheses. -/
lemma cumulative_bound (f : ℕ → ℕ) (m : ℕ) :
    f 0 ≤ 10^m * f m + ∑ j ∈ Finset.range m, 10^j * (f j - 10 * f (j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_assoc]
    have h := Nat.mul_le_mul_left (10^m) (show f m ≤ 10 * f (m+1) +
      (f m - 10 * f (m+1)) by omega)
    rw [mul_add] at h
    omega

/-- If the terminal count is bounded by B, the normalized starting
count is at most 2 B 10^L + C. -/
lemma bounded_input {f : ℕ → ℕ} {D L B C : ℕ}
    (hb : f (D+L) ≤ B)
    (he : 2 * (∑ j ∈ Finset.range (D+L), 10^j * (f j - 10 * f (j+1))) ≤
      f 0 + C * 10^D) :
    f 0 ≤ (2 * B * 10^L + C) * 10^D := by
  have h := cumulative_bound f (D+L)
  have hb' := Nat.mul_le_mul_left (10^(D+L)) hb
  rw [show (2 * B * 10^L + C) * 10^D = 2 * (10^(D+L) * B) + C * 10^D by
    rw [pow_add]; ring]
  omega

/-- More than B surviving indices produce an actual compatible pair
at a stage at least B. The final truncation is exact. -/
lemma late_witness {u B d : ℕ}
    (h : let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
         let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
         B < (S.filter (fun i =>
           IsFibbinary (u * P i % (4 * 256^(d+(Nat.log 256 u + 1)))))).card) :
    ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (terms m).getLastD 0 *
      (terms m).dropLast.getLastD 0) := by
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
  let L := Nat.log 256 u + 1
  let T := S.filter (fun i => IsFibbinary (u * P i % (4 * 256^(d+L))))
  have hT : ¬ T ⊆ Finset.range B := by
    intro hs
    have hle := Finset.card_le_card hs
    rw [Finset.card_range] at hle
    exact (show B < T.card from h).not_ge hle
  obtain ⟨m, hm, hn⟩ := Finset.not_subset.mp hT
  refine ⟨m, le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt)), ?_⟩
  obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hm
  have hp : P m < 256^d := (Finset.mem_filter.mp hs).2.1
  have hu : u < 256^L := Nat.lt_pow_succ_log_self (by decide) _
  have hlt : u * P m < 4 * 256^(d+L) := by
    rw [pow_add, mul_comm u]
    exact (Nat.mul_lt_mul_of_lt_of_lt hp hu).trans_le (Nat.le_mul_of_pos_left _ (by decide))
  rw [Nat.mod_eq_of_lt hlt] at hf
  let x := a (m+2) * a (m+3)
  have hh := fibbinary_pow_two_mul (padicValNat 2 x) _ hf
  rw [terms_getLastD, terms_dropLast_getLastD,
    show u * a (m+3) * a (m+2) = u * x by unfold x; ring]
  change IsFibbinary (2 ^ padicValNat 2 x * (u * x.divMaxPow 2)) at hh
  rwa [mul_left_comm, Nat.pow_padicValNat_mul_divMaxPow] at hh

/-- The two estimates for one u imply recurrence without a prior visit. -/
lemma single_ray (u : ℕ)
    (supply : ∀ K : ℕ, ∃ d : ℕ,
      let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
      let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
      K * 10^(d-d/2) < (S.filter (fun i => IsFibbinary (u * P i % (4 * 256^(d/2))))).card)
    (budget : ∃ C : ℕ, ∀ d : ℕ,
      let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
      let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
      let f := fun j : ℕ => (S.filter
        (fun i => IsFibbinary (u * P i % (4 * 256^(d/2+j))))).card
      2 * (∑ j ∈ Finset.range (d-d/2 + (Nat.log 256 u + 1)),
        10^j * (f j - 10 * f (j+1))) ≤ f 0 + C * 10^(d-d/2)) :
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (terms m).getLastD 0 *
      (terms m).dropLast.getLastD 0) := by
  intro B
  obtain ⟨C,hC⟩ := budget
  let L := Nat.log 256 u + 1
  obtain ⟨d,hd⟩ := supply (2 * B * 10^L + C)
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
  let f := fun j : ℕ => (S.filter
    (fun i => IsFibbinary (u * P i % (4 * 256^(d/2+j))))).card
  have hsurv : B < f (d-d/2 + L) := by
    by_contra! hb
    exact (show (2 * B * 10^L + C) * 10^(d-d/2) < f 0 from hd).not_ge
      (bounded_input (f := f) (D := d-d/2) (L := L) hb (hC d))
  apply late_witness (d := d)
  unfold f at hsurv
  rw [show d/2 + (d-d/2+L) = d+L by omega] at hsurv
  exact hsurv

theorem main : H1 → H2 → OMA.R_oeis_a266191_R2.H3 := by
  intro hs he u n hu hn
  exact single_ray u (hs u n hu hn) (he u n hu hn)

end OMA.R_oeis_a266191_R2_H3_R1
