import OMAReductions.R_mo_501888_R2_H2_R1
import Mathlib

/-!
For the base-five equation in MathOverflow 501888, read the digits
from the right. At each step the carry modulo five forces the digit.
An invalid residue sends the carry to zero, which can never return to one.

Source: https://mathoverflow.net/questions/501888
-/

namespace OMA.R_mo_501888_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2 = 1 → (n % 5 = 1 ∨ n % 5 = 4) →
    let step := fun c : ℕ =>
      if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n ^ 2) / 5 else 0
    ∀ k : ℕ, 1 ≤ k → k ≤ 300 → step^[k] 1 ≠ 1

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2 = 0 → (n % 5 = 1 ∨ n % 5 = 4) →
    let step := fun c : ℕ =>
      if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n ^ 2) / 5 else 0
    ∀ k : ℕ, 1 ≤ k → k ≤ 75 → step^[4 * k] 1 ≠ 1

theorem read_word (n : ℕ) (hn : n ^ 2 % 5 = 1) (a : ℕ → ℕ) (N c : ℕ)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5 ^ N = c + n ^ 2 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i)) :
    let step := fun v : ℕ =>
      if v % 5 = 0 then v / 5 else if v % 5 = 1 then (v + 4 * n ^ 2) / 5 else 0
    step^[N] c = 1 := by
  intro step
  induction N generalizing c with
  | zero =>
    simp at he
    exact he.symm
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)] at he
    simp only [Nat.sub_self, pow_zero, mul_one] at he
    have scale : (∑ i ∈ Icc 1 N, a i * 5 ^ (N + 1 - i)) =
        5 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have := (mem_Icc.mp hi).2
      rw [show N + 1 - i = N - i + 1 by omega, pow_succ]
      ring
    rw [scale, pow_succ, mul_add, mul_left_comm (n ^ 2) 5] at he
    rw [Function.iterate_succ_apply]
    apply ih
    · exact fun i hi => ha i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by
        have := (mem_Icc.mp hi).2
        omega⟩)
    · rcases ha (N + 1) (by simp) with hd | hd
      · rw [hd, mul_zero] at he
        have hc : c % 5 = 0 := by omega
        dsimp only [step]
        rw [if_pos hc]
        omega
      · rw [hd] at he
        have hc : c % 5 = 1 := by omega
        dsimp only [step]
        rw [if_neg (by omega : c % 5 ≠ 0), if_pos hc]
        omega

theorem avoid_zero {f : ℕ → ℕ} (h0 : f 0 = 0) {N : ℕ} (hN : 0 < N)
    (hr : f^[N] 1 = 1) (k : ℕ) : f^[k] 1 ≠ 0 := by
  intro hk
  have high : k ≤ N * k := Nat.le_mul_of_pos_left k hN
  have one : f^[N * k] 1 = 1 := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hr k
  rw [← Nat.sub_add_cancel high, Function.iterate_add_apply, hk,
    Function.iterate_fixed h0] at one
  contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem small :
    let step := fun n c : ℕ =>
      if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n ^ 2) / 5 else 0
    ∀ j : Fin 2000, (step (5 * j.val + 4))^[11] 1 = 0 ∧
      (step (5 * j.val + 6))^[11] 1 = 0 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_mo_501888_R2_H2_R1.H1 := by
  intro oddCase evenCase N n hN a hpos hn ha h5 h2 he
  by_contra hne
  have hs : n ^ 2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases h5 with h | h <;> rw [h]
  let step := fun v : ℕ =>
    if v % 5 = 0 then v / 5 else if v % 5 = 1 then (v + 4 * n ^ 2) / 5 else 0
  have hr : step^[N] 1 = 1 := by
    apply read_word n hs a N 1 ha
    have : 0 < 5 ^ N := by positivity
    omega
  have large : 10000 < n := by
    by_contra! h
    apply avoid_zero (f := step) (by rfl) hpos hr 11
    unfold step
    rcases h5 with hmod | hmod
    · have hsmall := (small ⟨(n - 6) / 5, by omega⟩).2
      dsimp only at hsmall
      rw [show 5 * ((n - 6) / 5) + 6 = n by omega] at hsmall
      exact hsmall
    · have hsmall := (small ⟨n / 5, by omega⟩).1
      dsimp only at hsmall
      rw [show 5 * (n / 5) + 4 = n by omega] at hsmall
      exact hsmall
  by_cases odd : n % 2 = 1
  · exact oddCase n large odd h5 N hpos hN hr
  · apply evenCase n large (by omega) h5 (N / 4) (by omega) (by omega)
    rw [show 4 * (N / 4) = N by omega]
    exact hr

end OMA.R_mo_501888_R2_H2_R1_H1_R1

namespace Child0
open _root_.OMA

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/501888
-- Source for the numerical tables: https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
-- Lucas verifier adapted from these Lean proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/64db45e459c19b2018725be6a499bc792e114650/proofs/oeis-a402459.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a593695072b230d1e4f18db82fae6d1c6499a8d7/proofs/oeis-a402459.R1.H1.lean

-- Related even step and common lemmas by the same author.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389471

/-!
We certify the largest square dividing (5^k-1)/4 for all positive
lengths through 300. The largest possible square root is 93,
uniquely at length 186. The carry test then disposes of all
remaining candidates, without a parity condition on n.

The prime certificates are in increasing order. For a prime above
two, a positive exponent in the third field gives the multiplicity
of two in a Lucas certificate. Otherwise the three entries of the
list give the two coordinates and the index of the prime order for
an elliptic certificate generated with PARI/GP primecert.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/oeis-a113890.R1.H1.R1.H3.lean (via LTS Wiki)
-- Credit: @deepqntm
-- Original verifier from proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean
/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace BaseFive.ECPP

/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => BaseFive.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1

def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'

open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end BaseFive.ECPP
/- Binary modular exponentiation and the Lucas certificates follow the verifier
   in Erdos473.erdos_473.variants.finite. -/
namespace OMA.OddWord

def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else ((residue m a k (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % m

lemma cast_residue (m a : ℕ) : ∀ k e, e < 2 ^ k →
    (residue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [residue, hz, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    by_cases hz : e = 0
    · simp [residue, hz, ZMod.natCast_mod]
    rw [residue, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [if_pos h, ← pow_succ, show e / 2 * 2 + 1 = e by omega]
    · rw [if_neg h, Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]

lemma certify (p a t : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, q.Prime)
    (h : 2^t * fs.prod = p - 1 ∧ p - 1 < 2 ^ 640 ∧ residue p a 640 (p - 1) = 1 ∧
      (2 :: fs).all (fun q => decide (residue p a 640 ((p - 1) / q) % p ≠ 1 % p)) = true) :
    p.Prime := by
  rcases h with ⟨hprod, hbound, hfull, hparts⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue _ _ _ _ hbound, hfull, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    have hr : q ∈ 2 :: fs := by
      rcases hq.dvd_mul.mp hd with h2 | hfs'
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow h2)))
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hfs'
      have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
      exact List.mem_cons.mpr (.inr (eq.symm ▸ hr))
    have hn := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply hn
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound), one, Nat.cast_one]

end OMA.OddWord


namespace OMA.OddWord

abbrev Certificate := ℕ × ℕ × ℕ × List ℕ

def entryAt (table : Array (Array Certificate)) (i : ℕ) : Certificate :=
  ((table[i/48]?.getD #[])[i%48]?).getD (2, 0, 0, [])

def primeAt (table : Array (Array Certificate)) (i : ℕ) : ℕ := (entryAt table i).1

def certificateValid (table : Array (Array Certificate)) (i : ℕ) : Prop :=
  let row := entryAt table i
  let p := row.1
  let a := row.2.1
  let t := row.2.2.1
  let refs := row.2.2.2
  let fs := refs.map (primeAt table)
  p = 2 ∨
    (if t = 0 then
       let j := refs[2]?.getD 0
       j < i ∧ BaseFive.ECPP.compactCheck p a (refs[0]?.getD 0)
         (refs[1]?.getD 0) (primeAt table j) = true
     else
       (∀ j ∈ refs, j < i) ∧
       (2^t * fs.prod = p - 1 ∧ p - 1 < 2 ^ 640 ∧ residue p a 640 (p - 1) = 1 ∧
        (2 :: fs).all (fun q => decide (residue p a 640 ((p - 1) / q) % p ≠ 1 % p)) = true))

instance (table : Array (Array Certificate)) (i : ℕ) : Decidable (certificateValid table i) := by
  unfold certificateValid
  infer_instance

lemma prime_of_certificates {table : Array (Array Certificate)}
    (checked : ∀ i < (table.size*48), certificateValid table i) (i : ℕ) (hi : i < (table.size*48)) :
    (primeAt table i).Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have c := checked i hi
    unfold certificateValid at c
    dsimp only at c
    rcases c with htwo|hc
    · unfold primeAt
      rw [htwo]
      exact Nat.prime_two
    · split at hc
      · obtain ⟨hj,he⟩ := hc
        exact BaseFive.ECPP.compact_sound _ _ _ _ _ (ih _ hj (hj.trans hi)) he
      · obtain ⟨hrefs,hcalc⟩ := hc
        refine certify _ _ _ _ ?_ hcalc
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
        exact ih j (hrefs j hj) ((hrefs j hj).trans hi)

def blockCheck (P : ℕ → Prop) [DecidablePred P] (size b : ℕ) : Bool :=
  (List.range size).all fun j => decide (P (b * size + j))

lemma block_point {P : ℕ → Prop} [DecidablePred P] {size : ℕ} (hs : 0 < size)
    (i : ℕ) (h : blockCheck P size (i / size) = true) : P i := by
  have hmem : i % size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ hs)
  have hp := of_decide_eq_true (List.all_eq_true.mp h (i % size) hmem)
  rwa [Nat.mul_comm, Nat.div_add_mod] at hp

end OMA.OddWord


namespace OMA.OddWord



set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def certificates : Array (Array Certificate) := #[
#[
(2, 0, 0, []),
(3, 2, 1, []),
(5, 2, 2, []),
(7, 3, 1, [1]),
(11, 2, 1, [2]),
(13, 2, 2, [1]),
(17, 3, 4, []),
(19, 2, 1, [1, 1]),
(23, 5, 1, [4]),
(29, 2, 2, [3]),
(31, 3, 1, [1, 2]),
(37, 2, 2, [1, 1]),
(41, 6, 3, [2]),
(43, 3, 1, [1, 3]),
(47, 5, 1, [8]),
(53, 2, 2, [5]),
(59, 2, 1, [9]),
(61, 2, 2, [1, 2]),
(67, 2, 1, [1, 4]),
(71, 7, 1, [2, 3]),
(73, 5, 3, [1, 1]),
(79, 3, 1, [1, 5]),
(83, 2, 1, [12]),
(89, 3, 3, [4]),
(97, 5, 5, [1]),
(101, 2, 2, [2, 2]),
(103, 5, 1, [1, 6]),
(107, 2, 1, [15]),
(109, 6, 2, [1, 1, 1]),
(113, 3, 4, [3]),
(127, 3, 1, [1, 1, 3]),
(131, 2, 1, [2, 5]),
(137, 3, 3, [6]),
(139, 2, 1, [1, 8]),
(149, 2, 2, [11]),
(151, 6, 1, [1, 2, 2]),
(157, 5, 2, [1, 5]),
(163, 2, 1, [1, 1, 1, 1]),
(167, 5, 1, [22]),
(173, 2, 2, [13]),
(179, 2, 1, [23]),
(181, 2, 2, [1, 1, 2]),
(191, 19, 1, [2, 7]),
(193, 5, 6, [1]),
(197, 2, 2, [3, 3]),
(199, 3, 1, [1, 1, 4]),
(211, 2, 1, [1, 2, 3]),
(223, 3, 1, [1, 11])
],
#[
(227, 2, 1, [29]),
(229, 6, 2, [1, 7]),
(233, 3, 3, [9]),
(239, 7, 1, [3, 6]),
(241, 7, 4, [1, 2]),
(251, 6, 1, [2, 2, 2]),
(257, 3, 8, []),
(263, 5, 1, [31]),
(269, 2, 2, [18]),
(271, 6, 1, [1, 1, 1, 2]),
(277, 5, 2, [1, 8]),
(281, 3, 3, [2, 3]),
(283, 3, 1, [1, 14]),
(293, 2, 2, [20]),
(307, 5, 1, [1, 1, 6]),
(311, 17, 1, [2, 10]),
(313, 10, 3, [1, 5]),
(317, 2, 2, [21]),
(331, 3, 1, [1, 2, 4]),
(337, 10, 4, [1, 3]),
(347, 2, 1, [39]),
(349, 2, 2, [1, 9]),
(353, 3, 5, [4]),
(359, 7, 1, [40]),
(367, 6, 1, [1, 17]),
(373, 2, 2, [1, 10]),
(379, 2, 1, [1, 1, 1, 3]),
(383, 5, 1, [42]),
(389, 2, 2, [24]),
(397, 5, 2, [1, 1, 4]),
(401, 3, 4, [2, 2]),
(409, 21, 3, [1, 6]),
(419, 2, 1, [4, 7]),
(421, 2, 2, [1, 2, 3]),
(431, 7, 1, [2, 13]),
(433, 5, 4, [1, 1, 1]),
(439, 15, 1, [1, 20]),
(443, 2, 1, [5, 6]),
(449, 3, 6, [3]),
(457, 13, 3, [1, 7]),
(461, 2, 2, [2, 8]),
(463, 3, 1, [1, 3, 4]),
(467, 2, 1, [50]),
(479, 13, 1, [51]),
(487, 3, 1, [1, 1, 1, 1, 1]),
(491, 2, 1, [2, 3, 3]),
(499, 7, 1, [1, 22]),
(503, 5, 1, [53])
],
#[
(509, 2, 2, [30]),
(521, 3, 3, [2, 5]),
(523, 2, 1, [1, 1, 9]),
(541, 2, 2, [1, 1, 1, 2]),
(547, 2, 1, [1, 3, 5]),
(557, 2, 2, [33]),
(563, 2, 1, [59]),
(569, 3, 3, [19]),
(571, 3, 1, [1, 2, 7]),
(577, 5, 6, [1, 1]),
(587, 2, 1, [61]),
(593, 3, 4, [11]),
(599, 7, 1, [5, 8]),
(601, 7, 3, [1, 2, 2]),
(607, 3, 1, [1, 25]),
(613, 2, 2, [1, 1, 6]),
(617, 3, 3, [3, 4]),
(619, 2, 1, [1, 26]),
(631, 3, 1, [1, 1, 2, 3]),
(641, 3, 7, [2]),
(643, 11, 1, [1, 27]),
(647, 5, 1, [6, 7]),
(653, 2, 2, [37]),
(659, 2, 1, [3, 14]),
(661, 2, 2, [1, 2, 4]),
(673, 5, 5, [1, 3]),
(677, 2, 2, [5, 5]),
(683, 5, 1, [4, 10]),
(691, 3, 1, [1, 2, 8]),
(701, 2, 2, [2, 2, 3]),
(709, 2, 2, [1, 16]),
(719, 11, 1, [71]),
(727, 5, 1, [1, 4, 4]),
(733, 6, 2, [1, 17]),
(739, 3, 1, [1, 1, 12]),
(743, 5, 1, [3, 15]),
(751, 3, 1, [1, 2, 2, 2]),
(757, 2, 2, [1, 1, 1, 3]),
(761, 6, 3, [2, 7]),
(769, 11, 8, [1]),
(773, 2, 2, [43]),
(787, 2, 1, [1, 31]),
(797, 2, 2, [45]),
(809, 3, 3, [25]),
(811, 3, 1, [1, 1, 1, 1, 2]),
(821, 2, 2, [2, 12]),
(823, 3, 1, [1, 32]),
(827, 2, 1, [3, 16])
],
#[
(829, 2, 2, [1, 1, 8]),
(839, 11, 1, [80]),
(853, 2, 2, [1, 19]),
(857, 3, 3, [27]),
(859, 2, 1, [1, 4, 5]),
(863, 5, 1, [82]),
(877, 2, 2, [1, 20]),
(881, 3, 4, [2, 4]),
(883, 2, 1, [1, 1, 3, 3]),
(887, 5, 1, [85]),
(907, 2, 1, [1, 35]),
(911, 17, 1, [2, 3, 5]),
(919, 7, 1, [1, 1, 1, 6]),
(929, 3, 5, [9]),
(937, 5, 3, [1, 1, 5]),
(941, 2, 2, [2, 14]),
(947, 2, 1, [4, 13]),
(953, 3, 3, [3, 6]),
(967, 5, 1, [1, 3, 8]),
(971, 6, 1, [2, 24]),
(977, 3, 4, [17]),
(983, 5, 1, [93]),
(991, 6, 1, [1, 1, 2, 4]),
(997, 7, 2, [1, 22]),
(1009, 11, 4, [1, 1, 3]),
(1013, 3, 2, [4, 8]),
(1019, 2, 1, [96]),
(1021, 10, 2, [1, 2, 6]),
(1031, 14, 1, [2, 26]),
(1033, 5, 3, [1, 13]),
(1039, 3, 1, [1, 39]),
(1049, 3, 3, [31]),
(1051, 7, 1, [1, 2, 2, 3]),
(1061, 2, 2, [2, 15]),
(1063, 3, 1, [1, 1, 16]),
(1069, 6, 2, [1, 23]),
(1087, 3, 1, [1, 41]),
(1091, 2, 1, [2, 28]),
(1093, 5, 2, [1, 3, 5]),
(1097, 3, 3, [32]),
(1103, 5, 1, [7, 9]),
(1109, 2, 2, [58]),
(1117, 2, 2, [1, 1, 10]),
(1123, 2, 1, [1, 4, 6]),
(1129, 11, 3, [1, 14]),
(1151, 17, 1, [2, 2, 8]),
(1153, 5, 7, [1, 1]),
(1163, 5, 1, [3, 22])
],
#[
(1171, 2, 1, [1, 1, 2, 5]),
(1181, 7, 2, [2, 16]),
(1187, 2, 1, [107]),
(1193, 3, 3, [34]),
(1201, 11, 4, [1, 2, 2]),
(1217, 3, 6, [7]),
(1223, 5, 1, [5, 14]),
(1229, 2, 2, [62]),
(1231, 3, 1, [1, 2, 12]),
(1237, 2, 2, [1, 26]),
(1249, 7, 5, [1, 5]),
(1259, 2, 1, [6, 11]),
(1277, 2, 2, [4, 9]),
(1279, 3, 1, [1, 1, 19]),
(1283, 2, 1, [115]),
(1289, 6, 3, [3, 8]),
(1291, 2, 1, [1, 2, 13]),
(1297, 10, 4, [1, 1, 1, 1]),
(1301, 2, 2, [2, 2, 5]),
(1303, 6, 1, [1, 3, 10]),
(1307, 2, 1, [118]),
(1319, 13, 1, [119]),
(1321, 13, 3, [1, 2, 4]),
(1327, 3, 1, [1, 5, 6]),
(1361, 3, 4, [2, 6]),
(1367, 5, 1, [123]),
(1373, 2, 2, [3, 3, 3]),
(1381, 2, 2, [1, 2, 8]),
(1409, 3, 7, [4]),
(1423, 3, 1, [1, 1, 21]),
(1427, 2, 1, [8, 10]),
(1429, 6, 2, [1, 3, 6]),
(1433, 3, 3, [40]),
(1439, 7, 1, [127]),
(1447, 3, 1, [1, 52]),
(1451, 2, 1, [2, 2, 9]),
(1453, 2, 2, [1, 4, 4]),
(1459, 3, 1, [1, 1, 1, 1, 1, 1]),
(1471, 6, 1, [1, 2, 3, 3]),
(1481, 3, 3, [2, 11]),
(1483, 2, 1, [1, 5, 7]),
(1487, 5, 1, [131]),
(1489, 14, 4, [1, 10]),
(1493, 2, 2, [73]),
(1499, 2, 1, [3, 27]),
(1511, 11, 1, [2, 35]),
(1523, 2, 1, [134]),
(1531, 2, 1, [1, 1, 2, 6])
],
#[
(1543, 5, 1, [1, 54]),
(1549, 2, 2, [1, 1, 13]),
(1553, 3, 4, [24]),
(1559, 19, 1, [7, 12]),
(1567, 3, 1, [1, 1, 1, 9]),
(1571, 2, 1, [2, 36]),
(1579, 3, 1, [1, 55]),
(1583, 5, 1, [3, 29]),
(1597, 11, 2, [1, 3, 7]),
(1601, 3, 6, [2, 2]),
(1607, 5, 1, [4, 20]),
(1609, 7, 3, [1, 18]),
(1619, 2, 1, [139]),
(1621, 2, 2, [1, 1, 1, 1, 2]),
(1627, 3, 1, [1, 57]),
(1637, 2, 2, [79]),
(1657, 11, 3, [1, 1, 8]),
(1663, 3, 1, [1, 58]),
(1667, 2, 1, [3, 3, 6]),
(1669, 2, 2, [1, 33]),
(1693, 2, 2, [1, 1, 14]),
(1697, 3, 5, [15]),
(1699, 3, 1, [1, 60]),
(1721, 3, 3, [2, 13]),
(1723, 3, 1, [1, 3, 12]),
(1733, 2, 2, [83]),
(1741, 2, 2, [1, 2, 9]),
(1747, 2, 1, [1, 1, 24]),
(1753, 7, 3, [1, 20]),
(1759, 6, 1, [1, 61]),
(1777, 5, 4, [1, 11]),
(1783, 10, 1, [1, 1, 1, 1, 4]),
(1787, 2, 1, [7, 14]),
(1789, 6, 2, [1, 34]),
(1801, 11, 3, [1, 1, 2, 2]),
(1811, 6, 1, [2, 41]),
(1823, 5, 1, [155]),
(1847, 5, 1, [5, 19]),
(1861, 2, 2, [1, 2, 10]),
(1871, 14, 1, [2, 4, 6]),
(1873, 10, 4, [1, 1, 5]),
(1877, 2, 2, [3, 18]),
(1879, 6, 1, [1, 64]),
(1889, 3, 5, [16]),
(1901, 2, 2, [2, 2, 7]),
(1907, 2, 1, [161]),
(1913, 3, 3, [51]),
(1931, 2, 1, [2, 43])
],
#[
(1933, 5, 2, [1, 3, 8]),
(1949, 2, 2, [92]),
(1951, 3, 1, [1, 2, 2, 5]),
(1973, 2, 2, [6, 9]),
(1979, 2, 1, [8, 13]),
(1987, 2, 1, [1, 66]),
(1993, 5, 3, [1, 22]),
(1997, 2, 2, [94]),
(1999, 3, 1, [1, 1, 1, 11]),
(2003, 5, 1, [3, 4, 5]),
(2017, 5, 5, [1, 1, 3]),
(2027, 2, 1, [169]),
(2029, 2, 2, [1, 5, 5]),
(2039, 7, 1, [170]),
(2053, 2, 2, [1, 1, 1, 7]),
(2069, 2, 2, [4, 14]),
(2083, 2, 1, [1, 68]),
(2087, 5, 1, [3, 34]),
(2089, 7, 3, [1, 1, 9]),
(2099, 2, 1, [175]),
(2111, 7, 1, [2, 46]),
(2113, 5, 6, [1, 4]),
(2129, 3, 4, [3, 7]),
(2137, 10, 3, [1, 23]),
(2141, 2, 2, [2, 27]),
(2143, 3, 1, [1, 1, 3, 6]),
(2153, 3, 3, [56]),
(2161, 23, 4, [1, 1, 1, 2]),
(2179, 7, 1, [1, 1, 4, 4]),
(2203, 5, 1, [1, 72]),
(2207, 5, 1, [184]),
(2221, 2, 2, [1, 2, 11]),
(2237, 2, 2, [5, 13]),
(2239, 3, 1, [1, 73]),
(2243, 2, 1, [7, 16]),
(2251, 7, 1, [1, 1, 2, 2, 2]),
(2273, 3, 5, [19]),
(2281, 7, 3, [1, 2, 7]),
(2287, 19, 1, [1, 1, 30]),
(2293, 2, 2, [1, 42]),
(2297, 5, 3, [3, 12]),
(2309, 2, 2, [105]),
(2311, 3, 1, [1, 2, 3, 4]),
(2333, 2, 2, [4, 15]),
(2339, 2, 1, [3, 38]),
(2341, 7, 2, [1, 1, 2, 5]),
(2347, 3, 1, [1, 6, 8]),
(2351, 13, 1, [2, 2, 14])
],
#[
(2371, 2, 1, [1, 2, 21]),
(2381, 3, 2, [2, 3, 6]),
(2383, 5, 1, [1, 77]),
(2389, 2, 2, [1, 45]),
(2393, 3, 3, [5, 8]),
(2399, 11, 1, [4, 28]),
(2417, 3, 4, [35]),
(2423, 5, 1, [3, 39]),
(2437, 2, 2, [1, 3, 9]),
(2441, 6, 3, [2, 17]),
(2447, 5, 1, [198]),
(2459, 2, 1, [199]),
(2477, 2, 2, [113]),
(2503, 3, 1, [1, 1, 33]),
(2521, 17, 3, [1, 1, 2, 3]),
(2531, 2, 1, [2, 4, 8]),
(2539, 2, 1, [1, 1, 1, 14]),
(2543, 5, 1, [10, 12]),
(2549, 2, 2, [3, 3, 5]),
(2551, 6, 1, [1, 2, 2, 6]),
(2557, 2, 2, [1, 1, 19]),
(2579, 2, 1, [207]),
(2591, 7, 1, [2, 3, 11]),
(2593, 7, 5, [1, 1, 1, 1]),
(2609, 3, 4, [37]),
(2617, 5, 3, [1, 28]),
(2621, 2, 2, [2, 31]),
(2633, 3, 3, [3, 14]),
(2647, 3, 1, [1, 1, 1, 3, 3]),
(2657, 3, 5, [22]),
(2659, 2, 1, [1, 85]),
(2663, 5, 1, [4, 4, 4]),
(2671, 7, 1, [1, 2, 23]),
(2677, 2, 2, [1, 47]),
(2683, 2, 1, [1, 1, 34]),
(2687, 5, 1, [6, 21]),
(2689, 19, 7, [1, 3]),
(2693, 2, 2, [121]),
(2699, 2, 1, [7, 19]),
(2707, 2, 1, [1, 4, 12]),
(2711, 7, 1, [2, 57]),
(2713, 5, 3, [1, 29]),
(2731, 3, 1, [1, 2, 3, 5]),
(2741, 2, 2, [2, 32]),
(2749, 6, 2, [1, 49]),
(2767, 3, 1, [1, 88]),
(2777, 3, 3, [68]),
(2791, 6, 1, [1, 1, 2, 10])
],
#[
(2801, 3, 4, [2, 2, 3]),
(2803, 2, 1, [1, 90]),
(2819, 2, 1, [220]),
(2833, 5, 4, [1, 16]),
(2837, 2, 2, [126]),
(2851, 2, 1, [1, 2, 2, 7]),
(2857, 11, 3, [1, 3, 6]),
(2879, 7, 1, [225]),
(2887, 5, 1, [1, 5, 11]),
(2897, 3, 4, [41]),
(2903, 5, 1, [227]),
(2909, 2, 2, [128]),
(2917, 5, 2, [1, 1, 1, 1, 1, 1]),
(2927, 5, 1, [3, 4, 7]),
(2939, 2, 1, [5, 29]),
(2953, 13, 3, [1, 1, 12]),
(2957, 2, 2, [130]),
(2963, 2, 1, [231]),
(2969, 3, 3, [3, 15]),
(2971, 10, 1, [1, 1, 1, 2, 4]),
(2999, 17, 1, [236]),
(3001, 14, 3, [1, 2, 2, 2]),
(3011, 2, 1, [2, 3, 13]),
(3019, 2, 1, [1, 95]),
(3037, 2, 2, [1, 4, 8]),
(3049, 11, 3, [1, 30]),
(3061, 6, 2, [1, 1, 2, 6]),
(3067, 2, 1, [1, 3, 20]),
(3079, 6, 1, [1, 1, 1, 1, 7]),
(3083, 2, 1, [8, 18]),
(3109, 6, 2, [1, 3, 11]),
(3119, 7, 1, [243]),
(3121, 7, 4, [1, 2, 5]),
(3137, 3, 6, [3, 3]),
(3163, 3, 1, [1, 6, 10]),
(3167, 5, 1, [247]),
(3181, 7, 2, [1, 2, 15]),
(3187, 2, 1, [1, 1, 1, 16]),
(3191, 11, 1, [2, 4, 9]),
(3203, 2, 1, [249]),
(3221, 10, 2, [2, 3, 8]),
(3229, 6, 2, [1, 56]),
(3251, 6, 1, [2, 2, 2, 5]),
(3253, 2, 2, [1, 57]),
(3257, 3, 3, [4, 11]),
(3271, 3, 1, [1, 2, 28]),
(3299, 2, 1, [6, 24]),
(3301, 6, 2, [1, 2, 2, 4])
],
#[
(3313, 10, 4, [1, 1, 8]),
(3319, 6, 1, [1, 3, 21]),
(3329, 3, 8, [5]),
(3389, 3, 2, [3, 4, 4]),
(3391, 3, 1, [1, 2, 29]),
(3407, 5, 1, [5, 31]),
(3433, 5, 3, [1, 4, 5]),
(3449, 3, 3, [82]),
(3457, 7, 7, [1, 1, 1]),
(3461, 2, 2, [2, 39]),
(3463, 3, 1, [1, 105]),
(3491, 2, 1, [2, 69]),
(3499, 2, 1, [1, 4, 15]),
(3511, 7, 1, [1, 1, 1, 2, 5]),
(3517, 2, 2, [1, 61]),
(3527, 5, 1, [12, 13]),
(3529, 17, 3, [1, 1, 3, 3]),
(3533, 2, 2, [152]),
(3539, 2, 1, [9, 17]),
(3541, 7, 2, [1, 2, 16]),
(3547, 2, 1, [1, 1, 44]),
(3557, 2, 2, [3, 30]),
(3571, 2, 1, [1, 2, 3, 6]),
(3581, 2, 2, [2, 40]),
(3583, 3, 1, [1, 1, 45]),
(3593, 3, 3, [86]),
(3607, 5, 1, [1, 109]),
(3613, 2, 2, [1, 3, 13]),
(3617, 3, 5, [29]),
(3623, 5, 1, [275]),
(3631, 15, 1, [1, 2, 4, 4]),
(3637, 2, 2, [1, 1, 25]),
(3643, 2, 1, [1, 110]),
(3671, 13, 1, [2, 72]),
(3673, 5, 3, [1, 1, 1, 6]),
(3677, 2, 2, [156]),
(3691, 2, 1, [1, 1, 2, 12]),
(3697, 5, 4, [1, 3, 4]),
(3701, 2, 2, [2, 2, 11]),
(3709, 2, 2, [1, 1, 26]),
(3719, 7, 1, [4, 5, 5]),
(3761, 3, 4, [2, 14]),
(3767, 5, 1, [3, 56]),
(3769, 7, 3, [1, 36]),
(3793, 5, 4, [1, 21]),
(3797, 2, 2, [5, 20]),
(3803, 2, 1, [284]),
(3821, 3, 2, [2, 42])
],
#[
(3823, 3, 1, [1, 3, 3, 5]),
(3851, 2, 1, [2, 2, 3, 4]),
(3853, 2, 2, [1, 1, 27]),
(3863, 5, 1, [287]),
(3877, 2, 2, [1, 6, 7]),
(3917, 2, 2, [4, 23]),
(3923, 2, 1, [11, 15]),
(3929, 3, 3, [93]),
(3931, 2, 1, [1, 2, 31]),
(3989, 2, 2, [167]),
(4001, 3, 5, [2, 2, 2]),
(4007, 5, 1, [297]),
(4019, 2, 1, [3, 3, 12]),
(4049, 3, 4, [4, 8]),
(4057, 5, 3, [1, 5, 5]),
(4091, 2, 1, [2, 79]),
(4093, 2, 2, [1, 4, 10]),
(4099, 2, 1, [1, 123]),
(4133, 2, 2, [173]),
(4139, 2, 1, [303]),
(4153, 5, 3, [1, 39]),
(4159, 3, 1, [1, 1, 1, 3, 4]),
(4201, 11, 3, [1, 2, 2, 3]),
(4219, 2, 1, [1, 7, 11]),
(4231, 3, 1, [1, 1, 2, 14]),
(4243, 2, 1, [1, 3, 25]),
(4253, 2, 2, [178]),
(4259, 2, 1, [310]),
(4261, 2, 2, [1, 2, 19]),
(4271, 7, 1, [2, 3, 17]),
(4327, 3, 1, [1, 3, 26]),
(4337, 3, 4, [57]),
(4349, 2, 2, [180]),
(4391, 14, 1, [2, 84]),
(4409, 3, 3, [7, 9]),
(4421, 3, 2, [2, 5, 6]),
(4423, 3, 1, [1, 4, 18]),
(4441, 21, 3, [1, 2, 11]),
(4447, 3, 1, [1, 1, 5, 7]),
(4451, 2, 1, [2, 2, 23]),
(4483, 2, 1, [1, 1, 1, 22]),
(4507, 2, 1, [1, 132]),
(4517, 2, 2, [188]),
(4523, 5, 1, [3, 6, 7]),
(4547, 2, 1, [324]),
(4549, 6, 2, [1, 74]),
(4561, 11, 4, [1, 2, 7]),
(4591, 11, 1, [1, 1, 1, 2, 6])
],
#[
(4621, 2, 2, [1, 2, 3, 4]),
(4637, 2, 2, [7, 17]),
(4643, 5, 1, [4, 46]),
(4649, 3, 3, [3, 22]),
(4657, 15, 4, [1, 24]),
(4663, 3, 1, [1, 1, 3, 11]),
(4679, 11, 1, [332]),
(4723, 2, 1, [1, 137]),
(4733, 5, 2, [3, 5, 5]),
(4751, 19, 1, [2, 2, 2, 7]),
(4759, 3, 1, [1, 5, 17]),
(4787, 2, 1, [340]),
(4789, 2, 2, [1, 1, 3, 7]),
(4799, 7, 1, [341]),
(4801, 7, 6, [1, 2, 2]),
(4831, 3, 1, [1, 2, 3, 8]),
(4861, 11, 2, [1, 1, 1, 1, 1, 2]),
(4877, 2, 2, [8, 15]),
(4889, 3, 3, [5, 14]),
(4903, 3, 1, [1, 7, 13]),
(4909, 6, 2, [1, 79]),
(4943, 7, 1, [3, 70]),
(4969, 11, 3, [1, 1, 1, 8]),
(4973, 2, 2, [4, 29]),
(4987, 2, 1, [1, 1, 58]),
(4999, 3, 1, [1, 3, 3, 6]),
(5003, 2, 1, [12, 17]),
(5021, 3, 2, [2, 53]),
(5023, 3, 1, [1, 1, 1, 1, 10]),
(5039, 11, 1, [4, 49]),
(5051, 2, 1, [2, 2, 25]),
(5059, 2, 1, [1, 1, 59]),
(5077, 2, 2, [1, 1, 1, 14]),
(5099, 2, 1, [354]),
(5107, 2, 1, [1, 8, 11]),
(5119, 3, 1, [1, 146]),
(5147, 2, 1, [10, 22]),
(5167, 6, 1, [1, 1, 3, 12]),
(5179, 2, 1, [1, 149]),
(5189, 2, 2, [209]),
(5197, 7, 2, [1, 83]),
(5227, 2, 1, [1, 5, 18]),
(5231, 7, 1, [2, 98]),
(5281, 7, 5, [1, 2, 4]),
(5351, 11, 1, [2, 2, 27]),
(5387, 2, 1, [373]),
(5399, 7, 1, [374]),
(5413, 5, 2, [1, 4, 12])
],
#[
(5417, 3, 3, [122]),
(5419, 3, 1, [1, 1, 3, 13]),
(5437, 5, 2, [1, 1, 35]),
(5441, 3, 6, [2, 6]),
(5443, 2, 1, [1, 154]),
(5479, 3, 1, [1, 4, 22]),
(5483, 2, 1, [379]),
(5501, 2, 2, [2, 2, 2, 4]),
(5519, 13, 1, [10, 23]),
(5531, 10, 1, [2, 3, 21]),
(5569, 13, 6, [1, 9]),
(5573, 2, 2, [3, 45]),
(5591, 11, 1, [2, 5, 13]),
(5639, 7, 1, [386]),
(5647, 3, 1, [1, 159]),
(5651, 2, 1, [2, 2, 29]),
(5653, 5, 2, [1, 1, 36]),
(5657, 3, 3, [3, 25]),
(5737, 5, 3, [1, 51]),
(5741, 2, 2, [2, 3, 12]),
(5783, 7, 1, [3, 3, 16]),
(5827, 2, 1, [1, 163]),
(5839, 6, 1, [1, 3, 33]),
(5843, 2, 1, [8, 30]),
(5849, 3, 3, [6, 13]),
(5851, 2, 1, [1, 1, 2, 2, 5]),
(5857, 7, 5, [1, 17]),
(5879, 11, 1, [398]),
(5897, 3, 3, [4, 18]),
(5903, 5, 1, [5, 48]),
(5927, 5, 1, [401]),
(5953, 7, 6, [1, 10]),
(5981, 3, 2, [2, 5, 8]),
(6007, 3, 1, [1, 3, 4, 5]),
(6029, 2, 2, [4, 32]),
(6067, 2, 1, [1, 1, 67]),
(6079, 17, 1, [1, 169]),
(6121, 7, 3, [1, 1, 2, 6]),
(6131, 2, 1, [2, 111]),
(6151, 3, 1, [1, 2, 2, 12]),
(6163, 3, 1, [1, 5, 21]),
(6197, 2, 2, [241]),
(6199, 3, 1, [1, 173]),
(6203, 2, 1, [3, 85]),
(6211, 2, 1, [1, 1, 1, 2, 8]),
(6217, 5, 3, [1, 3, 11]),
(6247, 5, 1, [1, 1, 68]),
(6271, 11, 1, [1, 2, 4, 7])
],
#[
(6311, 7, 1, [2, 114]),
(6317, 2, 2, [246]),
(6323, 2, 1, [9, 28]),
(6329, 3, 3, [3, 29]),
(6353, 3, 4, [77]),
(6367, 3, 1, [1, 177]),
(6379, 2, 1, [1, 178]),
(6389, 2, 2, [248]),
(6421, 6, 2, [1, 2, 27]),
(6473, 3, 3, [139]),
(6529, 7, 7, [1, 6]),
(6551, 17, 1, [2, 2, 31]),
(6553, 10, 3, [1, 1, 3, 5]),
(6577, 5, 4, [1, 32]),
(6581, 14, 2, [2, 3, 14]),
(6637, 2, 2, [1, 3, 21]),
(6653, 2, 2, [257]),
(6659, 2, 1, [434]),
(6673, 5, 4, [1, 33]),
(6691, 2, 1, [1, 2, 47]),
(6701, 2, 2, [2, 2, 18]),
(6703, 5, 1, [1, 186]),
(6733, 2, 2, [1, 1, 4, 6]),
(6779, 2, 1, [435]),
(6781, 2, 2, [1, 2, 29]),
(6823, 3, 1, [1, 1, 74]),
(6829, 2, 2, [1, 103]),
(6841, 22, 3, [1, 1, 2, 7]),
(6857, 3, 3, [147]),
(6863, 5, 1, [14, 20]),
(6871, 3, 1, [1, 2, 49]),
(6907, 2, 1, [1, 189]),
(6961, 13, 4, [1, 2, 9]),
(6971, 2, 1, [2, 6, 12]),
(6983, 5, 1, [443]),
(6991, 6, 1, [1, 2, 50]),
(7027, 2, 1, [1, 192]),
(7121, 3, 4, [2, 23]),
(7129, 7, 3, [1, 1, 1, 1, 4]),
(7151, 7, 1, [2, 2, 4, 5]),
(7177, 10, 3, [1, 5, 8]),
(7187, 2, 1, [457]),
(7219, 2, 1, [1, 1, 78]),
(7247, 5, 1, [461]),
(7253, 2, 2, [3, 3, 11]),
(7297, 5, 7, [1, 7]),
(7349, 2, 2, [4, 38]),
(7393, 5, 5, [1, 3, 4])
],
#[
(7457, 3, 5, [50]),
(7459, 2, 1, [1, 4, 29]),
(7489, 7, 6, [1, 1, 5]),
(7529, 3, 3, [159]),
(7541, 2, 2, [2, 5, 9]),
(7547, 2, 1, [3, 3, 3, 4]),
(7549, 2, 2, [1, 6, 11]),
(7573, 2, 2, [1, 114]),
(7583, 5, 1, [6, 47]),
(7591, 6, 1, [1, 2, 4, 8]),
(7603, 2, 1, [1, 3, 41]),
(7621, 2, 2, [1, 2, 30]),
(7643, 2, 1, [479]),
(7703, 5, 1, [481]),
(7741, 7, 2, [1, 1, 2, 13]),
(7841, 12, 5, [2, 3, 3]),
(7867, 3, 1, [1, 1, 7, 8]),
(7877, 2, 2, [4, 40]),
(7879, 3, 1, [1, 5, 25]),
(7901, 2, 2, [2, 2, 21]),
(7907, 2, 1, [16, 18]),
(7919, 7, 1, [11, 27]),
(7949, 2, 2, [293]),
(7963, 5, 1, [1, 215]),
(8039, 11, 1, [492]),
(8053, 2, 2, [1, 4, 17]),
(8069, 2, 2, [298]),
(8087, 5, 1, [5, 63]),
(8093, 2, 2, [3, 6, 6]),
(8123, 2, 1, [10, 31]),
(8161, 7, 5, [1, 2, 6]),
(8179, 2, 1, [1, 9, 14]),
(8243, 2, 1, [5, 65]),
(8269, 2, 2, [1, 5, 15]),
(8311, 3, 1, [1, 2, 58]),
(8369, 3, 4, [98]),
(8387, 2, 1, [3, 108]),
(8419, 3, 1, [1, 8, 17]),
(8443, 2, 1, [1, 1, 3, 18]),
(8461, 6, 2, [1, 1, 2, 14]),
(8467, 2, 1, [1, 6, 22]),
(8513, 5, 6, [3, 7]),
(8521, 13, 3, [1, 2, 19]),
(8539, 2, 1, [1, 221]),
(8581, 6, 2, [1, 2, 4, 5]),
(8597, 2, 2, [3, 62]),
(8627, 2, 1, [7, 48]),
(8681, 15, 3, [2, 3, 10])
],
#[
(8693, 2, 2, [12, 15]),
(8699, 2, 1, [512]),
(8713, 5, 3, [1, 1, 4, 4]),
(8719, 3, 1, [1, 228]),
(8731, 2, 1, [1, 1, 2, 24]),
(8737, 5, 5, [1, 3, 5]),
(8761, 23, 3, [1, 2, 20]),
(8779, 11, 1, [1, 3, 4, 7]),
(8821, 2, 2, [1, 1, 2, 3, 3]),
(8831, 7, 1, [2, 152]),
(8849, 3, 4, [3, 21]),
(8941, 6, 2, [1, 2, 34]),
(8971, 2, 1, [1, 2, 5, 8]),
(9001, 7, 3, [1, 1, 2, 2, 2]),
(9007, 3, 1, [1, 7, 21]),
(9029, 2, 2, [11, 17]),
(9059, 2, 1, [3, 117]),
(9103, 6, 1, [1, 11, 12]),
(9137, 3, 4, [104]),
(9151, 3, 1, [1, 2, 2, 17]),
(9161, 3, 3, [2, 49]),
(9221, 2, 2, [2, 88]),
(9239, 19, 1, [10, 34]),
(9277, 5, 2, [1, 136]),
(9293, 2, 2, [8, 25]),
(9311, 7, 1, [2, 3, 3, 7]),
(9319, 3, 1, [1, 242]),
(9337, 5, 3, [1, 76]),
(9341, 2, 2, [2, 90]),
(9343, 5, 1, [1, 1, 1, 39]),
(9349, 2, 2, [1, 7, 12]),
(9371, 2, 1, [2, 158]),
(9413, 3, 2, [5, 41]),
(9433, 5, 3, [1, 1, 31]),
(9463, 3, 1, [1, 7, 22]),
(9467, 2, 1, [536]),
(9479, 7, 1, [3, 122]),
(9547, 2, 1, [1, 11, 13]),
(9619, 2, 1, [1, 3, 49]),
(9629, 2, 2, [9, 22]),
(9661, 2, 2, [1, 2, 3, 8]),
(9721, 7, 3, [1, 1, 1, 1, 1, 2]),
(9769, 13, 3, [1, 4, 11]),
(9781, 6, 2, [1, 2, 37]),
(9791, 11, 1, [2, 4, 23]),
(9887, 5, 1, [549]),
(9901, 2, 2, [1, 1, 2, 2, 4]),
(9931, 10, 1, [1, 2, 66])
],
#[
(9941, 2, 2, [2, 3, 19]),
(9967, 3, 1, [1, 4, 35]),
(10007, 5, 1, [554]),
(10039, 3, 1, [1, 3, 51]),
(10069, 2, 2, [1, 145]),
(10169, 3, 3, [10, 12]),
(10289, 3, 4, [116]),
(10301, 2, 2, [2, 2, 26]),
(10303, 3, 1, [1, 6, 25]),
(10313, 3, 3, [207]),
(10331, 2, 1, [2, 173]),
(10357, 2, 2, [1, 149]),
(10369, 13, 7, [1, 1, 1, 1]),
(10427, 2, 1, [5, 78]),
(10459, 2, 1, [1, 1, 3, 22]),
(10499, 2, 1, [9, 41]),
(10529, 3, 5, [3, 14]),
(10663, 3, 1, [1, 270]),
(10691, 2, 1, [2, 179]),
(10709, 2, 2, [369]),
(10711, 3, 1, [1, 1, 2, 3, 6]),
(10729, 7, 3, [1, 1, 34]),
(10733, 2, 2, [370]),
(10771, 3, 1, [1, 2, 71]),
(10781, 10, 2, [2, 3, 3, 4]),
(10861, 2, 2, [1, 2, 41]),
(10883, 2, 1, [579]),
(10889, 3, 3, [216]),
(10891, 2, 1, [1, 1, 2, 4, 4]),
(10993, 7, 4, [1, 49]),
(11003, 2, 1, [583]),
(11047, 3, 1, [1, 3, 55]),
(11071, 3, 1, [1, 1, 1, 2, 12]),
(11083, 2, 1, [1, 277]),
(11113, 13, 3, [1, 89]),
(11119, 3, 1, [1, 6, 28]),
(11161, 7, 3, [1, 1, 2, 10]),
(11197, 2, 2, [1, 1, 63]),
(11243, 5, 1, [3, 4, 20]),
(11273, 3, 3, [220]),
(11317, 2, 2, [1, 8, 12]),
(11351, 7, 1, [2, 2, 48]),
(11393, 3, 7, [23]),
(11447, 5, 1, [16, 24]),
(11471, 11, 1, [2, 10, 11]),
(11483, 2, 1, [595]),
(11489, 3, 5, [71]),
(11579, 2, 1, [3, 143])
],
#[
(11587, 2, 1, [1, 287]),
(11621, 2, 2, [2, 3, 22]),
(11681, 3, 5, [2, 20]),
(11689, 7, 3, [1, 92]),
(11699, 2, 1, [600]),
(11719, 6, 1, [1, 1, 1, 3, 10]),
(11777, 3, 9, [8]),
(11807, 5, 1, [605]),
(11827, 2, 1, [1, 1, 1, 1, 20]),
(11909, 2, 2, [5, 49]),
(11933, 2, 2, [7, 36]),
(11953, 5, 4, [1, 1, 22]),
(11981, 2, 2, [2, 108]),
(12097, 5, 6, [1, 1, 1, 3]),
(12101, 3, 2, [2, 2, 4, 4]),
(12119, 7, 1, [20, 22]),
(12157, 2, 2, [1, 169]),
(12211, 2, 1, [1, 2, 4, 11]),
(12239, 13, 1, [9, 46]),
(12281, 3, 3, [2, 62]),
(12289, 11, 12, [1]),
(12373, 2, 2, [1, 172]),
(12377, 6, 3, [3, 5, 6]),
(12391, 26, 1, [1, 2, 3, 16]),
(12409, 7, 3, [1, 4, 14]),
(12451, 3, 1, [1, 2, 2, 22]),
(12457, 10, 3, [1, 1, 39]),
(12479, 23, 1, [6, 72]),
(12569, 3, 3, [245]),
(12601, 11, 3, [1, 1, 2, 2, 3]),
(12647, 5, 1, [626]),
(12653, 2, 2, [418]),
(12703, 3, 1, [1, 9, 20]),
(12739, 2, 1, [1, 4, 43]),
(12781, 2, 2, [1, 1, 2, 19]),
(12791, 7, 1, [2, 205]),
(12799, 13, 1, [1, 1, 1, 1, 21]),
(12809, 3, 3, [249]),
(12823, 3, 1, [1, 311]),
(12889, 13, 3, [1, 1, 40]),
(12907, 2, 1, [1, 1, 1, 51]),
(12941, 2, 2, [2, 117]),
(12953, 3, 3, [252]),
(12979, 2, 1, [1, 1, 3, 26]),
(13003, 5, 1, [1, 4, 44]),
(13103, 5, 1, [635]),
(13151, 13, 1, [2, 2, 55]),
(13159, 3, 1, [1, 1, 6, 13])
],
#[
(13163, 2, 1, [638]),
(13171, 11, 1, [1, 2, 84]),
(13177, 5, 3, [1, 1, 1, 17]),
(13381, 10, 2, [1, 2, 47]),
(13397, 2, 2, [6, 44]),
(13399, 3, 1, [1, 3, 4, 9]),
(13451, 2, 1, [2, 2, 56]),
(13457, 3, 4, [9, 9]),
(13463, 5, 1, [15, 30]),
(13499, 6, 1, [6, 77]),
(13633, 5, 6, [1, 19]),
(13669, 6, 2, [1, 6, 18]),
(13711, 6, 1, [1, 2, 87]),
(13729, 23, 5, [1, 4, 5]),
(13781, 7, 2, [2, 5, 15]),
(13831, 6, 1, [1, 2, 88]),
(13859, 2, 1, [5, 5, 12]),
(13921, 7, 5, [1, 2, 9]),
(13933, 2, 2, [1, 1, 1, 1, 13]),
(13967, 5, 1, [658]),
(14009, 3, 3, [6, 26]),
(14011, 2, 1, [1, 2, 90]),
(14177, 3, 5, [85]),
(14197, 11, 2, [1, 3, 5, 5]),
(14221, 2, 2, [1, 1, 2, 21]),
(14243, 2, 1, [661]),
(14293, 6, 2, [1, 1, 77]),
(14369, 3, 5, [86]),
(14389, 2, 2, [1, 4, 28]),
(14401, 11, 6, [1, 1, 2, 2]),
(14723, 2, 1, [6, 83]),
(14741, 2, 2, [2, 4, 18]),
(14753, 3, 5, [88]),
(14771, 2, 1, [2, 3, 46]),
(14779, 3, 1, [1, 1, 141]),
(14813, 2, 2, [3, 8, 8]),
(14821, 2, 2, [1, 2, 5, 7]),
(14827, 2, 1, [1, 3, 70]),
(14869, 2, 2, [1, 1, 3, 16]),
(14891, 2, 1, [2, 234]),
(14897, 3, 4, [3, 3, 7]),
(14969, 3, 3, [279]),
(14983, 3, 1, [1, 4, 48]),
(15077, 2, 2, [475]),
(15091, 2, 1, [1, 2, 95]),
(15271, 11, 1, [1, 2, 96]),
(15277, 6, 2, [1, 7, 18]),
(15287, 5, 1, [684])
],
#[
(15313, 5, 4, [1, 4, 9]),
(15319, 3, 1, [1, 1, 8, 11]),
(15329, 3, 5, [91]),
(15451, 3, 1, [1, 2, 2, 26]),
(15473, 3, 4, [162]),
(15619, 7, 1, [1, 7, 32]),
(15683, 2, 1, [687]),
(15731, 2, 1, [2, 4, 4, 5]),
(15877, 5, 2, [1, 1, 1, 1, 3, 3]),
(15907, 2, 1, [1, 4, 52]),
(15923, 2, 1, [7, 80]),
(15991, 12, 1, [1, 2, 5, 12]),
(16057, 7, 3, [1, 1, 47]),
(16183, 3, 1, [1, 1, 9, 10]),
(16187, 2, 1, [700]),
(16267, 3, 1, [1, 376]),
(16301, 2, 2, [2, 2, 37]),
(16363, 2, 1, [1, 1, 1, 1, 25]),
(16433, 3, 4, [5, 21]),
(16451, 7, 1, [2, 2, 3, 14]),
(16529, 3, 4, [173]),
(16619, 2, 1, [3, 194]),
(16661, 10, 2, [2, 3, 3, 6]),
(16673, 3, 5, [97]),
(16703, 5, 1, [3, 195]),
(16741, 6, 2, [1, 1, 1, 2, 10]),
(16831, 6, 1, [1, 1, 2, 4, 6]),
(16889, 3, 3, [308]),
(16903, 3, 1, [1, 1, 1, 64]),
(16921, 17, 3, [1, 1, 2, 14]),
(16993, 10, 5, [1, 1, 16]),
(17033, 3, 3, [310]),
(17137, 5, 4, [1, 1, 3, 6]),
(17183, 5, 1, [4, 4, 19]),
(17231, 13, 1, [2, 264]),
(17333, 2, 2, [3, 113]),
(17341, 6, 2, [1, 2, 6, 6]),
(17401, 11, 3, [1, 2, 2, 9]),
(17509, 2, 2, [1, 229]),
(17573, 2, 2, [8, 42]),
(17623, 3, 1, [1, 1, 4, 23]),
(17657, 3, 3, [318]),
(17713, 7, 4, [1, 1, 1, 12]),
(17791, 3, 1, [1, 2, 107]),
(17839, 6, 1, [1, 1, 166]),
(17929, 11, 3, [1, 1, 1, 22]),
(17971, 3, 1, [1, 2, 108]),
(18041, 3, 3, [2, 4, 12])
],
#[
(18097, 5, 4, [1, 5, 9]),
(18169, 11, 3, [1, 133]),
(18191, 29, 1, [2, 6, 27]),
(18199, 11, 1, [1, 1, 1, 67]),
(18289, 13, 4, [1, 1, 30]),
(18313, 10, 3, [1, 3, 28]),
(18371, 11, 1, [2, 4, 38]),
(18443, 2, 1, [741]),
(18461, 2, 2, [2, 5, 19]),
(18493, 2, 2, [1, 8, 18]),
(18713, 3, 3, [332]),
(18859, 2, 1, [1, 3, 86]),
(18973, 2, 2, [1, 1, 6, 10]),
(19001, 3, 3, [2, 2, 2, 7]),
(19009, 23, 6, [1, 1, 1, 4]),
(19037, 2, 2, [538]),
(19139, 2, 1, [3, 217]),
(19157, 2, 2, [540]),
(19249, 7, 4, [1, 78]),
(19259, 2, 1, [759]),
(19403, 2, 1, [23, 28]),
(19489, 19, 5, [1, 3, 9]),
(19531, 13, 1, [1, 1, 2, 3, 10]),
(19577, 3, 3, [346]),
(19609, 13, 3, [1, 7, 13]),
(19739, 2, 1, [19, 33]),
(19793, 3, 4, [201]),
(19891, 2, 1, [1, 1, 2, 5, 6]),
(19919, 7, 1, [8, 83]),
(19927, 6, 1, [1, 1, 1, 1, 1, 12]),
(19937, 3, 5, [3, 23]),
(19991, 11, 1, [2, 296]),
(20011, 12, 1, [1, 2, 8, 9]),
(20029, 2, 2, [1, 259]),
(20071, 3, 1, [1, 1, 2, 47]),
(20107, 2, 1, [1, 1, 186]),
(20129, 3, 5, [6, 11]),
(20143, 5, 1, [1, 1, 1, 73]),
(20149, 2, 2, [1, 8, 20]),
(20173, 2, 2, [1, 12, 12]),
(20219, 2, 1, [4, 156]),
(20231, 29, 1, [2, 3, 6, 6]),
(20369, 3, 4, [7, 18]),
(20551, 3, 1, [1, 2, 2, 32]),
(20743, 5, 1, [1, 440]),
(20849, 3, 4, [211]),
(20857, 10, 3, [1, 4, 21]),
(20879, 11, 1, [4, 5, 20])
],
#[
(20897, 3, 5, [118]),
(20959, 7, 1, [1, 3, 94]),
(21011, 2, 1, [2, 4, 42]),
(21013, 2, 2, [1, 6, 26]),
(21101, 2, 2, [2, 2, 46]),
(21407, 5, 1, [3, 4, 33]),
(21503, 5, 1, [5, 143]),
(22039, 6, 1, [1, 466]),
(22159, 6, 1, [1, 1, 200]),
(22259, 2, 1, [10, 71]),
(22349, 2, 2, [11, 35]),
(22367, 5, 1, [15, 46]),
(22469, 2, 2, [12, 32]),
(22531, 2, 1, [1, 2, 132]),
(22543, 3, 1, [1, 5, 6, 6]),
(22573, 6, 2, [1, 1, 1, 4, 7]),
(22613, 2, 2, [592]),
(22621, 2, 2, [1, 2, 5, 9]),
(22669, 2, 2, [1, 283]),
(22783, 3, 1, [1, 477]),
(22787, 2, 1, [810]),
(22907, 5, 1, [5, 151]),
(22943, 5, 1, [812]),
(22993, 5, 4, [1, 91]),
(23021, 2, 2, [2, 189]),
(23027, 2, 1, [9, 77]),
(23029, 2, 2, [1, 7, 25]),
(23071, 3, 1, [1, 2, 135]),
(23399, 17, 1, [820]),
(23473, 5, 4, [1, 1, 37]),
(23537, 3, 4, [230]),
(23599, 3, 1, [1, 1, 1, 7, 8]),
(23669, 2, 2, [17, 24]),
(23753, 3, 3, [402]),
(23761, 7, 4, [1, 1, 1, 2, 4]),
(23917, 2, 2, [1, 294]),
(24097, 5, 5, [1, 53]),
(24103, 5, 1, [1, 1, 5, 26]),
(24223, 3, 1, [1, 4, 72]),
(24239, 13, 1, [831]),
(24247, 3, 1, [1, 1, 1, 86]),
(24317, 2, 2, [612]),
(24473, 3, 3, [3, 7, 8]),
(24509, 2, 2, [4, 101]),
(24571, 7, 1, [1, 1, 1, 2, 3, 5]),
(24593, 3, 4, [9, 15]),
(24749, 2, 2, [8, 56]),
(25087, 3, 1, [1, 11, 29])
],
#[
(25111, 3, 1, [1, 1, 1, 1, 2, 10]),
(25229, 2, 2, [3, 6, 15]),
(25321, 19, 3, [1, 2, 46]),
(25601, 3, 10, [2, 2]),
(25609, 7, 3, [1, 4, 24]),
(25693, 2, 2, [1, 312]),
(25741, 6, 2, [1, 1, 2, 4, 5]),
(25801, 7, 3, [1, 2, 2, 13]),
(25889, 3, 5, [139]),
(25903, 5, 1, [1, 1, 225]),
(26053, 2, 2, [1, 5, 38]),
(26203, 3, 1, [1, 4, 77]),
(26237, 2, 2, [3, 158]),
(26399, 7, 1, [18, 44]),
(26693, 2, 2, [642]),
(26821, 2, 2, [1, 1, 2, 34]),
(26839, 3, 1, [1, 1, 1, 3, 19]),
(26903, 5, 1, [870]),
(26921, 13, 3, [2, 121]),
(26927, 5, 1, [872]),
(26947, 2, 1, [1, 1, 1, 94]),
(27179, 2, 1, [27, 30]),
(27271, 6, 1, [1, 1, 1, 2, 25]),
(27337, 5, 3, [1, 6, 18]),
(27361, 7, 5, [1, 1, 2, 7]),
(27457, 7, 6, [1, 4, 5]),
(27487, 3, 1, [1, 1, 1, 96]),
(27697, 5, 4, [1, 105]),
(27791, 7, 1, [2, 3, 77]),
(27947, 2, 1, [23, 36]),
(28001, 3, 5, [2, 2, 2, 3]),
(28081, 19, 4, [1, 1, 1, 2, 5]),
(28309, 2, 2, [1, 3, 67]),
(28429, 2, 2, [1, 8, 26]),
(28447, 3, 1, [1, 4, 82]),
(28517, 2, 2, [662]),
(28711, 3, 1, [1, 1, 2, 4, 9]),
(28753, 10, 4, [1, 108]),
(28871, 13, 1, [2, 392]),
(28901, 3, 2, [2, 2, 6, 6]),
(29251, 2, 1, [1, 1, 2, 2, 2, 5]),
(29387, 2, 1, [3, 307]),
(29629, 7, 2, [1, 1, 142]),
(29641, 7, 3, [1, 2, 5, 7]),
(29683, 11, 1, [1, 1, 6, 24]),
(29723, 2, 1, [3, 4, 43]),
(29851, 2, 1, [1, 2, 2, 45]),
(29917, 2, 2, [1, 1, 1, 58])
],
#[
(29927, 5, 1, [5, 189]),
(30133, 5, 2, [1, 1, 1, 1, 1, 10]),
(30197, 2, 2, [678]),
(30211, 2, 1, [1, 2, 7, 15]),
(30307, 2, 1, [1, 558]),
(30643, 2, 1, [1, 562]),
(30649, 7, 3, [1, 204]),
(30781, 2, 2, [1, 1, 1, 1, 2, 7]),
(30881, 3, 5, [2, 43]),
(31051, 11, 1, [1, 1, 1, 2, 2, 8]),
(31147, 2, 1, [1, 9, 40]),
(31177, 7, 3, [1, 1, 83]),
(31307, 2, 1, [4, 221]),
(31357, 2, 2, [1, 1, 5, 18]),
(31573, 5, 2, [1, 1, 150]),
(31741, 6, 2, [1, 2, 8, 8]),
(31771, 10, 1, [1, 1, 2, 70]),
(31847, 5, 1, [922]),
(31859, 2, 1, [6, 158]),
(32029, 2, 2, [1, 6, 36]),
(32057, 3, 3, [491]),
(32233, 5, 3, [1, 6, 21]),
(32327, 5, 1, [3, 329]),
(32377, 5, 3, [1, 7, 19]),
(32381, 2, 2, [2, 252]),
(32503, 3, 1, [1, 576]),
(32531, 2, 1, [2, 427]),
(32771, 2, 1, [2, 9, 29]),
(33113, 3, 3, [499]),
(33203, 2, 1, [5, 204]),
(33391, 6, 1, [1, 1, 2, 3, 15]),
(33409, 7, 7, [1, 1, 9]),
(33521, 6, 4, [2, 80]),
(33613, 5, 2, [1, 384]),
(34129, 11, 4, [1, 1, 1, 21]),
(34157, 2, 2, [715]),
(34231, 6, 1, [1, 2, 3, 37]),
(34499, 2, 1, [14, 72]),
(34591, 3, 1, [1, 2, 190]),
(34651, 2, 1, [1, 1, 2, 2, 3, 4]),
(34883, 2, 1, [27, 37]),
(34949, 2, 2, [725]),
(34961, 3, 4, [2, 7, 8]),
(35051, 2, 1, [2, 2, 125]),
(35083, 2, 1, [1, 1, 289]),
(35111, 13, 1, [2, 445]),
(35117, 2, 2, [727]),
(35251, 3, 1, [1, 2, 2, 2, 14])
],
#[
(35267, 2, 1, [3, 4, 49]),
(35461, 6, 2, [1, 1, 2, 44]),
(35543, 5, 1, [5, 217]),
(35671, 3, 1, [1, 2, 9, 12]),
(35831, 11, 1, [2, 456]),
(35869, 10, 2, [1, 3, 3, 17]),
(35951, 11, 1, [2, 2, 127]),
(35977, 10, 3, [1, 236]),
(36061, 2, 2, [1, 2, 109]),
(36131, 2, 1, [2, 459]),
(36151, 3, 1, [1, 2, 2, 52]),
(36251, 2, 1, [2, 2, 2, 2, 9]),
(36457, 5, 3, [1, 3, 3, 10]),
(36473, 3, 3, [14, 24]),
(36713, 3, 3, [5, 70]),
(36833, 3, 5, [189]),
(36847, 3, 1, [1, 1, 8, 23]),
(36871, 15, 1, [1, 2, 199]),
(37277, 2, 2, [746]),
(37379, 2, 1, [4, 262]),
(37507, 17, 1, [1, 3, 7, 14]),
(37537, 13, 5, [1, 6, 8]),
(37811, 6, 1, [2, 7, 45]),
(37853, 2, 2, [754]),
(38431, 6, 1, [1, 1, 2, 3, 17]),
(38653, 2, 2, [1, 424]),
(38923, 2, 1, [1, 5, 94]),
(38971, 2, 1, [1, 1, 2, 83]),
(38993, 3, 4, [344]),
(39161, 3, 3, [2, 4, 23]),
(39251, 2, 1, [2, 2, 2, 36]),
(39581, 2, 2, [2, 292]),
(39829, 6, 2, [1, 433]),
(39847, 5, 1, [1, 9, 49]),
(39869, 2, 2, [769]),
(39983, 5, 1, [991]),
(40483, 2, 1, [1, 1, 5, 39]),
(40519, 6, 1, [1, 1, 323]),
(40609, 22, 5, [1, 1, 1, 14]),
(40841, 3, 3, [2, 171]),
(40849, 11, 4, [1, 8, 11]),
(40897, 5, 6, [1, 1, 19]),
(41263, 5, 1, [1, 5, 8, 8]),
(41389, 6, 2, [1, 439]),
(41609, 3, 3, [3, 131]),
(41627, 2, 1, [5, 249]),
(41659, 3, 1, [1, 15, 31]),
(41801, 3, 3, [2, 2, 4, 7])
],
#[
(41851, 15, 1, [1, 1, 1, 2, 2, 10]),
(41957, 2, 2, [6, 112]),
(42131, 2, 1, [2, 4, 75]),
(42139, 2, 1, [1, 1, 333]),
(42181, 10, 2, [1, 2, 7, 11]),
(42187, 13, 1, [1, 21, 23]),
(42227, 2, 1, [13, 93]),
(42349, 2, 2, [1, 448]),
(42437, 2, 2, [26, 26]),
(42611, 2, 1, [2, 508]),
(42737, 3, 4, [368]),
(42853, 2, 2, [1, 454]),
(42937, 5, 3, [1, 273]),
(43543, 3, 1, [1, 1, 12, 16]),
(43577, 3, 3, [5, 80]),
(43649, 3, 7, [4, 10]),
(43661, 2, 2, [2, 11, 16]),
(43753, 7, 3, [1, 276]),
(44189, 2, 2, [799]),
(44201, 6, 3, [2, 2, 5, 6]),
(44269, 2, 2, [1, 3, 6, 10]),
(44273, 3, 4, [381]),
(44293, 2, 2, [1, 468]),
(44383, 3, 1, [1, 5, 103]),
(44501, 2, 2, [2, 2, 2, 23]),
(44519, 13, 1, [1017]),
(44587, 3, 1, [1, 1, 348]),
(44617, 5, 3, [1, 4, 5, 5]),
(44729, 3, 3, [588]),
(44879, 7, 1, [7, 193]),
(44953, 5, 3, [1, 280]),
(45289, 14, 3, [1, 1, 6, 11]),
(45427, 3, 1, [1, 18, 29]),
(45481, 13, 3, [1, 2, 74]),
(46051, 3, 1, [1, 2, 2, 62]),
(46093, 2, 2, [1, 8, 38]),
(46181, 2, 2, [2, 329]),
(46273, 5, 6, [1, 52]),
(46447, 3, 1, [1, 686]),
(46811, 2, 1, [2, 10, 35]),
(46831, 3, 1, [1, 2, 3, 47]),
(47051, 2, 1, [2, 2, 159]),
(47087, 5, 1, [5, 275]),
(47389, 2, 2, [1, 4, 71]),
(47717, 2, 2, [21, 35]),
(48247, 3, 1, [1, 4, 6, 13]),
(48473, 3, 3, [20, 22]),
(48523, 3, 1, [1, 699])
],
#[
(48817, 5, 4, [1, 1, 1, 29]),
(48857, 3, 3, [10, 44]),
(49139, 2, 1, [21, 63]),
(49279, 3, 1, [1, 13, 42]),
(49391, 11, 1, [2, 4, 86]),
(49559, 11, 1, [19, 69]),
(49757, 2, 2, [3, 270]),
(50051, 2, 1, [2, 2, 3, 4, 5]),
(50767, 5, 1, [1, 711]),
(50909, 2, 2, [4, 5, 23]),
(50993, 3, 4, [421]),
(51001, 7, 3, [1, 2, 2, 2, 6]),
(51151, 3, 1, [1, 2, 2, 4, 10]),
(51169, 14, 5, [1, 5, 12]),
(51329, 3, 7, [78]),
(51679, 6, 1, [1, 1, 1, 1, 4, 9]),
(51977, 3, 3, [20, 23]),
(52541, 2, 2, [2, 11, 19]),
(52567, 3, 1, [1, 726]),
(52571, 2, 1, [2, 3, 132]),
(53129, 3, 3, [9, 49]),
(53299, 2, 1, [1, 1, 1, 1, 3, 14]),
(53437, 2, 2, [1, 17, 20]),
(53441, 3, 6, [2, 38]),
(53609, 3, 3, [644]),
(53731, 12, 1, [1, 1, 1, 2, 45]),
(53887, 3, 1, [1, 3, 206]),
(53951, 7, 1, [2, 2, 5, 22]),
(54217, 5, 3, [1, 1, 1, 53]),
(54521, 3, 3, [2, 9, 14]),
(54881, 3, 5, [2, 3, 3, 3]),
(54907, 2, 1, [1, 739]),
(54919, 3, 1, [1, 1, 1, 1, 1, 29]),
(55073, 3, 5, [263]),
(55147, 5, 1, [1, 3, 5, 25]),
(55213, 2, 2, [1, 13, 27]),
(55529, 3, 3, [4, 114]),
(55609, 13, 3, [1, 3, 66]),
(55903, 11, 1, [1, 3, 4, 4, 4]),
(56131, 2, 1, [1, 2, 279]),
(56249, 3, 3, [21, 23]),
(56377, 5, 3, [1, 1, 1, 1, 1, 9]),
(56431, 3, 1, [1, 1, 1, 2, 4, 7]),
(56479, 6, 1, [1, 752]),
(56531, 2, 1, [2, 592]),
(56659, 2, 1, [1, 3, 7, 19]),
(56681, 3, 3, [2, 5, 28]),
(57097, 7, 3, [1, 1, 5, 17])
],
#[
(57193, 5, 3, [1, 338]),
(57259, 2, 1, [1, 1, 420]),
(57853, 5, 2, [1, 1, 250]),
(58511, 13, 1, [2, 601]),
(58537, 7, 3, [1, 1, 1, 57]),
(59557, 2, 2, [1, 3, 126]),
(60091, 2, 1, [1, 2, 297]),
(60607, 3, 1, [1, 1, 3, 5, 11]),
(60661, 2, 2, [1, 1, 2, 67]),
(60859, 3, 1, [1, 1, 1, 3, 3, 8]),
(61001, 3, 3, [2, 2, 2, 17]),
(61381, 6, 2, [1, 1, 2, 4, 10]),
(61403, 2, 1, [4, 383]),
(61819, 3, 1, [1, 776]),
(62297, 3, 3, [5, 108]),
(62327, 5, 1, [4, 387]),
(62563, 3, 1, [1, 781]),
(62701, 2, 2, [1, 2, 2, 4, 7]),
(63067, 2, 1, [1, 8, 87]),
(63419, 2, 1, [11, 147]),
(63839, 29, 1, [16, 99]),
(64483, 2, 1, [1, 4, 164]),
(64747, 5, 1, [1, 1, 1, 4, 28]),
(65063, 5, 1, [1130]),
(65171, 2, 1, [2, 3, 3, 3, 7]),
(65447, 5, 1, [13, 134]),
(65543, 5, 1, [1131]),
(65963, 2, 1, [5, 13, 16]),
(66109, 2, 2, [1, 3, 137]),
(66373, 2, 2, [1, 585]),
(66569, 3, 3, [15, 36]),
(66809, 6, 3, [3, 195]),
(67169, 3, 5, [307]),
(67187, 2, 1, [3, 541]),
(68059, 2, 1, [1, 1, 7, 45]),
(68389, 2, 2, [1, 12, 33]),
(68683, 2, 1, [1, 811]),
(68737, 5, 7, [1, 40]),
(68767, 3, 1, [1, 20, 36]),
(69959, 7, 1, [3, 7, 55]),
(70001, 3, 4, [2, 2, 2, 2, 3]),
(70393, 5, 3, [1, 3, 80]),
(70529, 3, 7, [7, 9]),
(70853, 2, 2, [954]),
(70919, 7, 1, [16, 109]),
(71347, 2, 1, [1, 4, 8, 14]),
(71483, 2, 1, [26, 68]),
(71597, 2, 2, [3, 356])
],
#[
(71761, 44, 4, [1, 2, 5, 8]),
(72503, 5, 1, [1163]),
(73009, 7, 4, [1, 1, 1, 5, 5]),
(73141, 7, 2, [1, 2, 8, 15]),
(73361, 11, 4, [2, 3, 31]),
(73609, 19, 3, [1, 411]),
(73637, 2, 2, [12, 86]),
(74311, 12, 1, [1, 2, 348]),
(74509, 2, 2, [1, 3, 153]),
(74959, 3, 1, [1, 5, 10, 10]),
(75013, 2, 2, [1, 3, 7, 14]),
(75289, 13, 3, [1, 417]),
(75539, 2, 1, [40, 46]),
(75767, 5, 1, [13, 151]),
(75821, 2, 2, [2, 6, 47]),
(76963, 3, 1, [1, 25, 30]),
(77261, 2, 2, [2, 483]),
(78233, 3, 3, [3, 4, 30]),
(78697, 5, 3, [1, 1, 182]),
(78791, 11, 1, [2, 690]),
(79031, 7, 1, [2, 3, 188]),
(79133, 2, 2, [20, 57]),
(79153, 10, 4, [1, 6, 24]),
(79193, 3, 3, [7, 97]),
(79531, 2, 1, [1, 2, 4, 52]),
(79609, 14, 3, [1, 10, 27]),
(80309, 2, 2, [6, 193]),
(80671, 3, 1, [1, 2, 372]),
(80701, 2, 2, [1, 2, 2, 56]),
(80761, 11, 3, [1, 2, 121]),
(80777, 3, 3, [8, 84]),
(81281, 3, 7, [2, 30]),
(81553, 5, 4, [1, 262]),
(81611, 2, 1, [2, 702]),
(82021, 22, 2, [1, 2, 217]),
(82051, 2, 1, [1, 2, 2, 100]),
(82219, 2, 1, [1, 19, 43]),
(82471, 3, 1, [1, 2, 380]),
(82499, 6, 1, [5, 7, 38]),
(82571, 6, 1, [2, 8, 71]),
(82813, 2, 2, [1, 18, 26]),
(83023, 3, 1, [1, 25, 32]),
(83219, 2, 1, [1196]),
(83383, 3, 1, [1, 5, 179]),
(83423, 5, 1, [15, 137]),
(85091, 6, 1, [2, 18, 30]),
(85093, 2, 2, [1, 3, 169]),
(85229, 3, 2, [4, 5, 34])
],
#[
(85333, 5, 2, [1, 5, 100]),
(86389, 2, 2, [1, 8, 64]),
(86501, 2, 2, [2, 2, 2, 39]),
(87317, 2, 2, [22, 55]),
(87877, 2, 2, [1, 1, 345]),
(87881, 3, 3, [2, 5, 5, 5]),
(88211, 2, 1, [2, 728]),
(88883, 2, 1, [7, 332]),
(89003, 2, 1, [1224]),
(89381, 2, 2, [2, 12, 28]),
(89759, 13, 1, [1229]),
(89899, 2, 1, [1, 906]),
(90007, 6, 1, [1, 3, 313]),
(90217, 22, 3, [1, 1, 3, 40]),
(90271, 3, 1, [1, 1, 2, 6, 16]),
(90313, 5, 3, [1, 15, 19]),
(90677, 2, 2, [1026]),
(91153, 7, 4, [1, 1, 1, 46]),
(91291, 2, 1, [1, 2, 6, 40]),
(91297, 5, 5, [1, 1, 65]),
(91367, 11, 1, [4, 500]),
(92219, 2, 1, [3, 3, 159]),
(92377, 7, 3, [1, 1, 206]),
(92921, 3, 3, [2, 8, 25]),
(93529, 11, 3, [1, 1, 1, 83]),
(94169, 3, 3, [21, 34]),
(94789, 2, 2, [1, 1, 363]),
(95153, 3, 4, [7, 64]),
(95369, 3, 3, [3, 5, 31]),
(95393, 3, 5, [4, 57]),
(95443, 3, 1, [1, 921]),
(95819, 2, 1, [8, 304]),
(96671, 7, 1, [2, 3, 219]),
(97943, 5, 1, [5, 474]),
(97973, 2, 2, [3, 444]),
(98017, 7, 5, [1, 171]),
(98429, 2, 2, [4, 320]),
(99023, 5, 1, [3, 4, 116]),
(99719, 7, 1, [20, 123]),
(100511, 11, 1, [2, 7, 8, 8]),
(101117, 2, 2, [6, 233]),
(101467, 2, 1, [1, 1, 1, 282]),
(102229, 2, 2, [1, 3, 197]),
(102329, 3, 3, [851]),
(102359, 11, 1, [17, 145]),
(103511, 7, 1, [2, 4, 159]),
(103553, 3, 7, [139]),
(104089, 7, 3, [1, 511])
],
#[
(104683, 2, 1, [1, 20, 51]),
(104711, 43, 1, [2, 11, 60]),
(105019, 2, 1, [1, 8, 134]),
(105331, 2, 1, [1, 2, 445]),
(106277, 2, 2, [37, 37]),
(106727, 10, 1, [6, 13, 20]),
(106957, 5, 2, [1, 1, 403]),
(108959, 11, 1, [36, 68]),
(109111, 3, 1, [1, 2, 463]),
(109331, 2, 1, [2, 5, 9, 9]),
(109387, 2, 1, [1, 1, 16, 26]),
(110069, 2, 2, [3, 488]),
(110609, 3, 4, [10, 47]),
(110969, 6, 3, [4, 5, 24]),
(111821, 7, 2, [2, 588]),
(112559, 13, 1, [38, 67]),
(112691, 2, 1, [2, 16, 42]),
(113213, 2, 2, [4, 10, 22]),
(113417, 3, 3, [886]),
(114161, 3, 4, [2, 222]),
(114773, 2, 2, [3, 497]),
(115331, 6, 1, [2, 7, 110]),
(116201, 3, 3, [2, 2, 3, 22]),
(117023, 5, 1, [1299]),
(117191, 7, 1, [2, 821]),
(117757, 5, 2, [1, 1, 429]),
(118169, 3, 3, [897]),
(118801, 17, 4, [1, 1, 1, 2, 2, 4]),
(118819, 2, 1, [1, 1, 3, 8, 12]),
(119891, 6, 1, [2, 7, 114]),
(120067, 3, 1, [1, 992]),
(120199, 6, 1, [1, 5, 8, 18]),
(120829, 2, 2, [1, 772]),
(121321, 13, 3, [1, 1, 2, 67]),
(122149, 2, 2, [1, 1, 1, 1, 5, 9]),
(123731, 2, 1, [2, 837]),
(123817, 13, 3, [1, 3, 4, 18]),
(125269, 2, 2, [1, 4, 5, 20]),
(126341, 3, 2, [2, 625]),
(126827, 2, 1, [3, 736]),
(126839, 11, 1, [1315]),
(126949, 2, 2, [1, 19, 34]),
(127031, 7, 1, [2, 848]),
(127157, 2, 2, [22, 75]),
(127747, 2, 1, [1, 1, 14, 35]),
(128119, 3, 1, [1, 31, 37]),
(128377, 5, 3, [1, 1, 271]),
(128519, 23, 1, [5, 549])
],
#[
(128551, 11, 1, [1, 2, 2, 147]),
(128683, 5, 1, [1, 1, 1, 338]),
(128951, 7, 1, [2, 2, 357]),
(129499, 2, 1, [1, 29, 42]),
(130051, 3, 1, [1, 1, 2, 2, 6, 6]),
(130687, 5, 1, [1, 8, 160]),
(131011, 2, 1, [1, 2, 4, 77]),
(132001, 19, 5, [1, 2, 2, 2, 4]),
(133999, 3, 1, [1, 8, 163]),
(135197, 2, 2, [20, 89]),
(137387, 2, 1, [20, 159]),
(138311, 23, 1, [2, 879]),
(138433, 5, 6, [1, 3, 26]),
(138461, 2, 2, [2, 3, 8, 13]),
(138547, 14, 1, [1, 1, 13, 40]),
(138587, 2, 1, [3, 7, 97]),
(139033, 5, 3, [1, 1, 287]),
(139067, 2, 1, [10, 322]),
(141529, 13, 3, [1, 604]),
(142169, 3, 3, [5, 217]),
(142939, 2, 1, [1, 1, 1, 364]),
(143243, 5, 1, [4, 6, 75]),
(143503, 3, 1, [1, 1043]),
(143551, 3, 1, [1, 1, 2, 2, 4, 9]),
(143831, 7, 1, [2, 7, 133]),
(145829, 2, 2, [1164]),
(146369, 3, 6, [326]),
(146381, 2, 2, [2, 5, 102]),
(146891, 2, 1, [2, 11, 77]),
(147029, 2, 2, [3, 16, 23]),
(148429, 13, 2, [1, 1, 3, 7, 10]),
(148693, 5, 2, [1, 839]),
(149119, 15, 1, [1, 9, 147]),
(151163, 2, 1, [4, 654]),
(151477, 6, 2, [1, 5, 163]),
(152297, 3, 3, [975]),
(152419, 2, 1, [1, 3, 7, 42]),
(152443, 3, 1, [1, 1, 1, 1, 159]),
(152717, 2, 2, [20, 98]),
(154159, 3, 1, [1, 1061]),
(155327, 5, 1, [11, 307]),
(156139, 7, 1, [1, 15, 93]),
(156799, 3, 1, [1, 1, 10, 59]),
(157211, 2, 1, [2, 21, 45]),
(158017, 7, 6, [1, 142]),
(159463, 3, 1, [1, 1, 1, 399]),
(159701, 2, 2, [2, 2, 248]),
(160619, 2, 1, [1370])
],
#[
(161471, 7, 1, [2, 18, 52]),
(161831, 53, 1, [2, 925]),
(161947, 2, 1, [1, 1, 1, 404]),
(164477, 2, 2, [5, 418]),
(164701, 10, 2, [1, 1, 1, 2, 2, 17]),
(164809, 11, 3, [1, 1, 1, 3, 28]),
(166781, 2, 2, [2, 10, 56]),
(167393, 3, 5, [570]),
(168089, 3, 3, [1010]),
(169321, 7, 3, [1, 2, 6, 22]),
(169831, 7, 1, [1, 1, 1, 2, 6, 11]),
(172441, 17, 3, [1, 1, 2, 91]),
(173039, 11, 1, [52, 71]),
(173549, 2, 2, [13, 168]),
(174637, 13, 2, [1, 1, 1, 1, 3, 3, 4]),
(174703, 3, 1, [1, 4, 364]),
(175859, 2, 1, [8, 480]),
(176549, 2, 2, [7, 8, 25]),
(177173, 2, 2, [1222]),
(178021, 2, 2, [1, 1, 2, 8, 13]),
(178909, 7, 2, [1, 6, 150]),
(179107, 2, 1, [1, 1102]),
(179519, 7, 1, [1402]),
(179579, 2, 1, [3, 25, 30]),
(179717, 2, 2, [40, 53]),
(179813, 2, 2, [1230]),
(181967, 5, 1, [11, 347]),
(181997, 2, 2, [39, 55]),
(182443, 5, 1, [1, 5, 332]),
(182617, 5, 3, [1, 3, 180]),
(183191, 7, 1, [2, 3, 361]),
(183349, 2, 2, [1, 1, 4, 89]),
(183949, 6, 2, [1, 914]),
(184517, 2, 2, [37, 60]),
(184687, 3, 1, [1, 1111]),
(184703, 5, 1, [3, 21, 38]),
(185753, 3, 3, [3, 10, 27]),
(187273, 5, 3, [1, 1, 1, 1, 6, 6]),
(189043, 2, 1, [1, 3, 3, 116]),
(189353, 3, 3, [1040]),
(189823, 3, 1, [1, 6, 278]),
(190891, 7, 1, [1, 1, 1, 2, 3, 25]),
(191773, 5, 2, [1, 1, 3, 134]),
(193357, 2, 2, [1, 1, 12, 31]),
(194017, 5, 5, [1, 13, 14]),
(194353, 5, 4, [1, 493]),
(196837, 2, 2, [1, 14, 69]),
(198241, 19, 5, [1, 2, 3, 16])
],
#[
(198673, 5, 4, [1, 499]),
(199697, 3, 4, [3, 271]),
(200201, 3, 3, [2, 2, 3, 4, 5]),
(200843, 2, 1, [32, 129]),
(201167, 5, 1, [3, 891]),
(203311, 3, 1, [1, 1, 1, 1, 2, 53]),
(204719, 7, 1, [1436]),
(205423, 3, 1, [1, 3, 18, 20]),
(206273, 3, 6, [4, 61]),
(206347, 2, 1, [1, 3, 6, 6, 6]),
(207293, 2, 2, [9, 272]),
(208807, 3, 1, [1, 5, 369]),
(209381, 3, 2, [2, 7, 7, 9]),
(209819, 2, 1, [3, 3, 312]),
(209861, 2, 2, [2, 3, 236]),
(210109, 6, 2, [1, 950]),
(210599, 7, 1, [9, 462]),
(210761, 3, 3, [2, 4, 91]),
(212479, 6, 1, [1, 3, 559]),
(213029, 2, 2, [7, 385]),
(214283, 2, 1, [7, 589]),
(215249, 3, 4, [4, 198]),
(215393, 3, 5, [15, 30]),
(215417, 3, 3, [1075]),
(215531, 2, 1, [2, 3, 412]),
(216071, 7, 1, [2, 6, 10, 12]),
(216329, 3, 3, [3, 483]),
(216493, 2, 2, [1, 959]),
(217319, 7, 1, [43, 102]),
(219463, 3, 1, [1, 21, 89]),
(219941, 3, 2, [2, 3, 245]),
(220391, 13, 1, [2, 1015]),
(220807, 3, 1, [1, 1, 1, 1, 9, 14]),
(220859, 2, 1, [4, 771]),
(221021, 7, 2, [2, 13, 54]),
(221219, 2, 1, [1452]),
(221401, 7, 3, [1, 1, 1, 2, 2, 12]),
(221909, 2, 2, [9, 286]),
(222461, 2, 2, [2, 3, 3, 48]),
(225733, 11, 2, [1, 5, 226]),
(226637, 2, 2, [1293]),
(226777, 5, 3, [1, 4, 148]),
(227153, 3, 4, [887]),
(228311, 13, 1, [2, 6, 6, 21]),
(228577, 5, 5, [1, 337]),
(229037, 2, 2, [1297]),
(230239, 6, 1, [1, 1, 851]),
(230389, 6, 2, [1, 20, 55])
],
#[
(231919, 7, 1, [1, 1177]),
(232117, 2, 2, [1, 8, 9, 9]),
(233201, 3, 4, [2, 2, 4, 15]),
(234167, 5, 1, [42, 111]),
(234811, 2, 1, [1, 1, 2, 360]),
(234967, 5, 1, [1, 1181]),
(235601, 3, 4, [2, 2, 7, 10]),
(236641, 13, 5, [1, 2, 6, 9]),
(236983, 3, 1, [1, 30, 63]),
(237571, 2, 1, [1, 2, 693]),
(238141, 11, 2, [1, 1, 1, 1, 1, 2, 3, 3]),
(239201, 3, 5, [2, 2, 5, 8]),
(240353, 3, 5, [3, 9, 11]),
(240859, 3, 1, [1, 1, 867]),
(242441, 6, 3, [2, 4, 7, 9]),
(242773, 2, 2, [1, 1001]),
(243769, 13, 3, [1, 3, 227]),
(244781, 2, 2, [2, 834]),
(245251, 3, 1, [1, 1, 2, 2, 2, 28]),
(245521, 14, 4, [1, 1, 2, 4, 10]),
(245591, 11, 1, [2, 12, 108]),
(246319, 3, 1, [1, 17, 121]),
(246469, 2, 2, [1, 7, 8, 14]),
(248461, 2, 2, [1, 2, 12, 25]),
(249853, 5, 2, [1, 14, 85]),
(249857, 3, 12, [17]),
(250807, 3, 1, [1, 1199]),
(251203, 2, 1, [1, 3, 608]),
(252253, 2, 2, [1, 1, 3, 3, 4, 5]),
(254281, 7, 3, [1, 2, 5, 37]),
(254827, 3, 1, [1, 1, 1, 1, 4, 4, 5]),
(255127, 11, 1, [1, 25, 81]),
(256423, 5, 1, [1, 1210]),
(256567, 3, 1, [1, 17, 125]),
(256903, 3, 1, [1, 14, 155]),
(257077, 5, 2, [1, 1, 11, 43]),
(257611, 2, 1, [1, 2, 10, 58]),
(258917, 2, 2, [3, 3, 214]),
(261707, 2, 1, [7, 19, 24]),
(261983, 5, 1, [3, 970]),
(263239, 3, 1, [1, 20, 109]),
(264053, 2, 2, [53, 55]),
(264811, 3, 1, [1, 2, 3, 5, 24]),
(264931, 2, 1, [1, 2, 729]),
(267551, 13, 1, [2, 2, 572]),
(267629, 2, 2, [8, 395]),
(267857, 3, 4, [937]),
(268199, 7, 1, [3, 977])
],
#[
(269351, 11, 1, [2, 2, 573]),
(270737, 3, 4, [941]),
(271489, 31, 7, [1, 3, 25]),
(272887, 3, 1, [1, 1233]),
(275917, 2, 2, [1, 1031]),
(276623, 5, 1, [1499]),
(279337, 5, 3, [1, 26, 29]),
(279751, 12, 1, [1, 2, 2, 2, 73]),
(280451, 6, 1, [2, 2, 19, 21]),
(280729, 13, 3, [1, 1, 3, 101]),
(281023, 3, 1, [1, 3, 643]),
(281429, 2, 2, [3, 7, 8, 8]),
(282703, 5, 1, [1, 3, 15, 30]),
(282907, 3, 1, [1, 1, 1, 5, 5, 10]),
(285091, 3, 1, [1, 2, 5, 6, 13]),
(286651, 7, 1, [1, 1, 2, 2, 3, 3, 5]),
(290971, 2, 1, [1, 1, 2, 15, 17]),
(293543, 5, 1, [65, 89]),
(295441, 19, 4, [1, 2, 200]),
(295903, 3, 1, [1, 1, 6, 162]),
(296347, 3, 1, [1, 1252]),
(299699, 2, 1, [3, 1013]),
(300343, 3, 1, [1, 3, 663]),
(300557, 2, 2, [9, 358]),
(302329, 7, 3, [1, 1, 5, 6, 7]),
(308491, 19, 1, [1, 2, 3, 5, 29]),
(309367, 3, 1, [1, 1, 1, 6, 67]),
(310333, 5, 2, [1, 4, 335]),
(312517, 5, 2, [1, 1, 719]),
(315881, 3, 3, [2, 15, 34]),
(316033, 5, 7, [1, 142]),
(317731, 2, 1, [1, 2, 3, 6, 23]),
(318203, 2, 1, [76, 79]),
(318313, 5, 3, [1, 1, 515]),
(318671, 13, 1, [2, 4, 393]),
(321449, 3, 3, [8, 267]),
(322769, 3, 4, [999]),
(323243, 2, 1, [8, 660]),
(324301, 6, 2, [1, 2, 2, 8, 14]),
(325597, 6, 2, [1, 13, 114]),
(325747, 2, 1, [1, 1, 960]),
(326149, 6, 2, [1, 1077]),
(327337, 5, 3, [1, 8, 107]),
(327479, 22, 1, [20, 322]),
(328637, 3, 2, [3, 4, 4, 24]),
(328891, 2, 1, [1, 2, 7, 105]),
(331141, 2, 2, [1, 2, 584]),
(333139, 3, 1, [1, 5, 509])
],
#[
(334231, 6, 1, [1, 2, 5, 147]),
(334787, 2, 1, [1543]),
(337651, 2, 1, [1, 2, 2, 323]),
(345673, 7, 3, [1, 1, 542]),
(346441, 44, 3, [1, 2, 392]),
(346453, 2, 2, [1, 1094]),
(347731, 2, 1, [1, 2, 18, 39]),
(347983, 5, 1, [1, 16, 165]),
(351391, 6, 1, [1, 2, 5, 6, 15]),
(354047, 7, 1, [3, 4, 4, 4, 7]),
(355819, 2, 1, [1, 10, 286]),
(355909, 2, 2, [1, 3, 7, 47]),
(358601, 3, 3, [2, 2, 4, 37]),
(363119, 11, 1, [3, 11, 125]),
(367613, 3, 2, [3, 7, 124]),
(369407, 5, 1, [1571]),
(371311, 3, 1, [1, 2, 838]),
(372979, 2, 1, [1, 1, 1, 655]),
(373783, 3, 1, [1, 1310]),
(373963, 3, 1, [1, 1311]),
(374117, 2, 2, [1416]),
(375283, 3, 1, [1, 1, 1005]),
(376573, 6, 2, [1, 3, 520]),
(376823, 5, 1, [6, 801]),
(379157, 2, 2, [1418]),
(381737, 3, 3, [1244]),
(381793, 5, 5, [1, 12, 24]),
(386521, 13, 3, [1, 2, 424]),
(386723, 2, 1, [3, 8, 196]),
(387577, 5, 3, [1, 1, 3, 135]),
(389111, 7, 1, [2, 38, 50]),
(390001, 7, 4, [1, 2, 2, 2, 2, 5]),
(390673, 5, 4, [1, 1, 377]),
(391337, 3, 3, [4, 518]),
(392069, 2, 2, [1427]),
(393847, 5, 1, [1, 12, 249]),
(397357, 2, 2, [1, 1132]),
(397549, 2, 2, [1, 1, 1, 1, 1, 79]),
(398471, 13, 1, [2, 1185]),
(402869, 2, 2, [8, 9, 35]),
(405491, 2, 1, [2, 8, 12, 13]),
(406729, 13, 3, [1, 1, 1, 3, 56]),
(407047, 6, 1, [1, 40, 74]),
(412561, 11, 4, [1, 1, 1, 2, 42]),
(414487, 3, 1, [1, 1, 1033]),
(415963, 7, 1, [1, 1, 1, 685]),
(416167, 5, 1, [1, 33, 94]),
(418763, 2, 1, [1596])
],
#[
(424769, 3, 6, [639]),
(425489, 3, 4, [3, 9, 31]),
(428899, 3, 1, [1, 1342]),
(429241, 13, 3, [1, 2, 3, 3, 20]),
(429973, 2, 2, [1, 1156]),
(432121, 11, 3, [1, 2, 5, 58]),
(432659, 2, 1, [1610]),
(433651, 2, 1, [1, 2, 2, 3, 3, 16]),
(433847, 5, 1, [3, 3, 7, 50]),
(435439, 3, 1, [1, 1, 6, 221]),
(441281, 6, 6, [2, 3, 44]),
(444517, 2, 2, [1, 6, 316]),
(447257, 5, 3, [11, 237]),
(451669, 2, 2, [1, 3, 7, 60]),
(461977, 5, 3, [1, 978]),
(464089, 14, 3, [1, 17, 65]),
(475073, 3, 6, [5, 104]),
(478727, 5, 1, [16, 494]),
(481087, 3, 1, [1, 1, 1, 16, 35]),
(481153, 5, 7, [1, 3, 40]),
(481633, 5, 5, [1, 9, 39]),
(482231, 7, 1, [2, 3, 22, 22]),
(483317, 2, 2, [1472]),
(486179, 2, 1, [3, 3, 4, 4, 12]),
(492839, 7, 1, [10, 694]),
(493291, 34, 1, [1, 1, 1, 1, 1, 2, 3, 9]),
(493399, 3, 1, [1, 1, 1, 738]),
(496609, 37, 5, [1, 3, 130]),
(496901, 3, 2, [2, 2, 550]),
(497041, 11, 4, [1, 2, 7, 28]),
(501077, 2, 2, [1477]),
(502451, 6, 1, [2, 2, 5, 136]),
(502487, 5, 1, [6, 898]),
(510989, 2, 2, [1484]),
(511831, 3, 1, [1, 1, 2, 4, 4, 14]),
(512593, 15, 4, [1, 16, 41]),
(513509, 2, 2, [1486]),
(515663, 5, 1, [3, 1167]),
(519499, 2, 1, [1, 1, 3, 3, 7, 10]),
(520369, 7, 4, [1, 11, 61]),
(520721, 3, 4, [2, 8, 60]),
(522749, 2, 2, [1493]),
(525671, 11, 1, [2, 1266]),
(528107, 2, 1, [1673]),
(528667, 3, 1, [1, 6, 19, 20]),
(532951, 15, 1, [1, 2, 2, 4, 6, 7]),
(535103, 5, 1, [1676]),
(537991, 3, 1, [1, 2, 21, 48])
],
#[
(540181, 2, 2, [1, 1, 2, 405]),
(543097, 10, 3, [1, 1, 7, 77]),
(543593, 3, 3, [3, 6, 104]),
(547493, 2, 2, [4, 8, 99]),
(547663, 3, 1, [1, 24, 159]),
(547999, 3, 1, [1, 4, 7, 7, 8]),
(550813, 2, 2, [1, 44, 50]),
(553733, 2, 2, [1500]),
(561973, 5, 2, [1, 1240]),
(564233, 3, 3, [1338]),
(567377, 3, 4, [1153]),
(568723, 2, 1, [1, 3, 4, 200]),
(570233, 3, 3, [5, 582]),
(572659, 2, 1, [1, 1422]),
(572881, 23, 4, [1, 2, 3, 4, 10]),
(578401, 11, 5, [1, 2, 2, 52]),
(579721, 11, 3, [1, 2, 543]),
(584377, 5, 3, [1, 5, 280]),
(585113, 3, 3, [4, 17, 28]),
(586213, 2, 2, [1, 4, 517]),
(589291, 2, 1, [1, 2, 5, 237]),
(595123, 2, 1, [1, 4, 19, 30]),
(597923, 2, 1, [5, 5, 9, 17]),
(598967, 5, 1, [8, 9, 86]),
(600421, 6, 2, [1, 2, 770]),
(603349, 2, 2, [1, 32, 72]),
(603781, 7, 2, [1, 2, 9, 68]),
(604477, 2, 2, [1, 1, 1, 9, 43]),
(606113, 3, 5, [5, 10, 14]),
(608653, 2, 2, [1, 1, 4, 9, 15]),
(612071, 11, 1, [2, 24, 114]),
(613813, 2, 2, [1, 1260]),
(614267, 2, 1, [59, 182]),
(616943, 5, 1, [73, 143]),
(621541, 2, 2, [1, 1, 1, 2, 189]),
(622519, 3, 1, [1, 5, 8, 68]),
(623017, 10, 3, [1, 1, 6, 96]),
(624577, 10, 6, [1, 427]),
(631577, 3, 3, [4, 664]),
(633791, 11, 1, [2, 17, 174]),
(634367, 5, 1, [80, 133]),
(642899, 2, 1, [1715]),
(645091, 3, 1, [1, 2, 1014]),
(654779, 2, 1, [7, 946]),
(657439, 3, 1, [1, 7, 20, 21]),
(668221, 6, 2, [1, 2, 3, 11, 13]),
(672629, 2, 2, [4, 911]),
(675611, 2, 1, [2, 5, 568])
],
#[
(686723, 2, 1, [64, 183]),
(686761, 7, 3, [1, 2, 16, 24]),
(689081, 3, 3, [2, 3, 8, 27]),
(692009, 3, 3, [1394]),
(694879, 6, 1, [1, 40, 117]),
(696349, 6, 2, [1, 1, 8, 9, 9]),
(702349, 2, 2, [1, 27, 100]),
(706051, 11, 1, [1, 1, 1, 2, 2, 98]),
(708689, 3, 4, [1222]),
(710887, 3, 1, [1, 4, 791]),
(713353, 5, 3, [1, 1101]),
(713861, 2, 2, [2, 3, 561]),
(715753, 7, 3, [1, 1, 768]),
(715849, 11, 3, [1, 3, 508]),
(720403, 2, 1, [1, 1470]),
(724513, 5, 5, [1, 677]),
(730799, 11, 1, [24, 474]),
(740713, 5, 3, [1, 3, 514]),
(741847, 5, 1, [1, 3, 6, 174]),
(742913, 3, 9, [227]),
(748249, 7, 3, [1, 1115]),
(749093, 2, 2, [1573]),
(752803, 2, 1, [1, 11, 436]),
(753617, 3, 4, [7, 11, 18]),
(754207, 6, 1, [1, 67, 73]),
(758231, 11, 1, [2, 4, 17, 29]),
(759293, 2, 2, [1576]),
(761561, 3, 3, [2, 21, 52]),
(776401, 13, 4, [1, 2, 2, 117]),
(780877, 2, 2, [1, 1, 28, 45]),
(791047, 5, 1, [1, 1, 1, 1, 7, 54]),
(791969, 3, 5, [1054]),
(798403, 2, 1, [1, 4, 829]),
(810091, 3, 1, [1, 1, 2, 733]),
(811493, 2, 2, [4, 967]),
(817087, 5, 1, [1, 13, 419]),
(818341, 2, 2, [1, 2, 8, 107]),
(822361, 19, 3, [1, 2, 3, 4, 23]),
(842089, 11, 3, [1, 5, 374]),
(842521, 31, 3, [1, 2, 3, 6, 16]),
(844187, 5, 1, [3, 6, 452]),
(853241, 3, 3, [2, 22, 54]),
(864733, 2, 2, [1, 4, 635]),
(878287, 6, 1, [1, 1515]),
(878851, 3, 1, [1, 1, 1, 1, 2, 2, 3, 10]),
(882061, 6, 2, [1, 2, 17, 52]),
(889879, 3, 1, [1, 4, 24, 33]),
(903421, 6, 2, [1, 1, 1, 2, 3, 51])
],
#[
(917789, 2, 2, [45, 190]),
(927677, 2, 2, [1632]),
(929281, 7, 9, [1, 2, 4, 4]),
(935903, 5, 1, [4, 7, 321]),
(948973, 2, 2, [1, 10, 355]),
(960139, 2, 1, [1, 1, 12, 210]),
(964463, 5, 1, [1797]),
(981523, 3, 1, [1, 1, 10, 269]),
(985679, 7, 1, [1800]),
(991619, 2, 1, [25, 548]),
(991777, 5, 5, [1, 778]),
(997327, 3, 1, [1, 1, 1, 4, 8, 20]),
(999329, 3, 5, [4, 6, 38]),
(1004903, 5, 1, [1807]),
(1007161, 53, 3, [1, 2, 3, 4, 28]),
(1012829, 2, 2, [8, 25, 28]),
(1014787, 2, 1, [1, 1, 1289]),
(1021019, 2, 1, [17, 707]),
(1031809, 17, 7, [1, 371]),
(1034461, 18, 2, [1, 1, 2, 3, 141]),
(1040891, 2, 1, [2, 1439]),
(1044877, 13, 2, [1, 3, 3, 270]),
(1049599, 12, 1, [1, 1, 1, 1, 4, 7, 10]),
(1063039, 15, 1, [1, 1554]),
(1066511, 23, 1, [2, 8, 529]),
(1068887, 7, 1, [3, 3, 5, 145]),
(1070423, 5, 1, [6, 7, 256]),
(1070533, 2, 2, [1, 1, 31, 48]),
(1076401, 11, 4, [1, 1, 2, 2, 5, 8]),
(1092541, 2, 2, [1, 2, 31, 33]),
(1099933, 11, 2, [1, 19, 208]),
(1106671, 3, 1, [1, 2, 11, 167]),
(1109789, 2, 2, [12, 18, 25]),
(1114613, 2, 2, [18, 501]),
(1130813, 2, 2, [1692]),
(1131787, 2, 1, [1, 1, 1, 1009]),
(1133149, 2, 2, [1, 23, 177]),
(1149569, 3, 7, [3, 206]),
(1152793, 15, 3, [1, 1, 1, 1, 1, 107]),
(1169899, 2, 1, [1, 20, 368]),
(1172579, 2, 1, [4, 1269]),
(1172953, 5, 3, [1, 1, 4, 231]),
(1175989, 2, 2, [1, 4, 16, 35]),
(1185389, 2, 2, [1700]),
(1188277, 2, 2, [1, 1429]),
(1188977, 3, 4, [1351]),
(1189871, 7, 1, [2, 4, 9, 73]),
(1194899, 2, 1, [56, 319])
],
#[
(1195549, 2, 2, [1, 18, 233]),
(1195937, 3, 5, [3, 7, 59]),
(1212227, 2, 1, [1852]),
(1225297, 5, 4, [1, 1, 18, 30]),
(1229213, 2, 2, [8, 10, 82]),
(1229719, 6, 1, [1, 3, 7, 8, 18]),
(1250069, 2, 2, [1708]),
(1263191, 13, 1, [2, 16, 312]),
(1267939, 7, 1, [1, 1, 3, 9, 68]),
(1274851, 2, 1, [1, 1, 2, 2, 387]),
(1285129, 7, 3, [1, 1, 5, 218]),
(1285223, 7, 1, [9, 1016]),
(1285511, 13, 1, [2, 1488]),
(1285799, 7, 1, [1865]),
(1309559, 11, 1, [1867]),
(1317697, 5, 6, [1, 653]),
(1318781, 2, 2, [2, 50, 60]),
(1322089, 11, 3, [1, 10, 270]),
(1327999, 6, 1, [1, 3, 3, 522]),
(1335683, 2, 1, [9, 1034]),
(1346533, 2, 2, [1, 4, 25, 25]),
(1358887, 3, 1, [1, 8, 13, 49]),
(1365127, 5, 1, [1, 3, 1129]),
(1372171, 3, 1, [1, 2, 15, 149]),
(1387189, 7, 2, [1, 1, 4, 10, 29]),
(1416977, 3, 4, [4, 22, 24]),
(1417183, 3, 1, [1, 5, 961]),
(1417771, 2, 1, [1, 1, 1, 2, 16, 23]),
(1418051, 2, 1, [2, 2, 21, 71]),
(1425427, 3, 1, [1, 1641]),
(1437641, 3, 3, [2, 30, 60]),
(1449241, 7, 3, [1, 2, 5, 157]),
(1454399, 7, 1, [4, 1324]),
(1454689, 14, 5, [1, 1, 558]),
(1458601, 23, 3, [1, 2, 2, 4, 5, 6]),
(1461311, 11, 1, [2, 9, 557]),
(1461599, 17, 1, [1888]),
(1462171, 2, 1, [1, 2, 6, 14, 17]),
(1465963, 2, 1, [1, 55, 157]),
(1483259, 2, 1, [3, 15, 296]),
(1496641, 14, 6, [1, 2, 243]),
(1520251, 3, 1, [1, 2, 2, 2, 299]),
(1528399, 11, 1, [1, 1, 7, 12, 28]),
(1533557, 2, 2, [35, 352]),
(1539403, 2, 1, [1, 1665]),
(1550287, 3, 1, [1, 1, 1, 7, 237]),
(1550309, 2, 2, [1757]),
(1560733, 2, 2, [1, 22, 244])
],
#[
(1596251, 6, 1, [2, 2, 2, 2, 204]),
(1603073, 3, 9, [10, 25]),
(1603673, 5, 3, [3, 3, 495]),
(1611227, 2, 1, [6, 1243]),
(1626319, 3, 1, [1, 1, 1, 1, 771]),
(1626791, 11, 1, [2, 4, 8, 116]),
(1633991, 7, 1, [2, 15, 413]),
(1652731, 3, 1, [1, 2, 23, 113]),
(1676023, 3, 1, [1, 1686]),
(1678507, 2, 1, [1, 1687]),
(1687297, 19, 8, [1, 5, 5, 5]),
(1714117, 2, 2, [1, 22, 263]),
(1731511, 3, 1, [1, 1, 1, 2, 4, 4, 15]),
(1736701, 6, 2, [1, 2, 2, 3, 143]),
(1741757, 2, 2, [1785]),
(1742297, 5, 3, [6, 8, 101]),
(1768423, 3, 1, [1, 14, 623]),
(1771421, 3, 2, [2, 3, 847]),
(1775273, 3, 3, [1621]),
(1776623, 5, 1, [31, 648]),
(1785961, 13, 3, [1, 1, 2, 4, 4, 12]),
(1794181, 6, 2, [1, 2, 6, 269]),
(1814363, 2, 1, [4, 1381]),
(1838773, 2, 2, [1, 1, 5, 487]),
(1853281, 7, 5, [1, 1, 1, 1, 2, 4, 5]),
(1857929, 3, 3, [19, 429]),
(1873337, 3, 3, [1635]),
(1968749, 2, 2, [10, 920]),
(1973347, 3, 1, [1, 1725]),
(1979993, 3, 3, [3, 3, 558]),
(1989151, 3, 1, [1, 2, 2, 23, 34]),
(1997257, 5, 3, [1, 1386]),
(2005387, 3, 1, [1, 1728]),
(2010581, 2, 2, [2, 4, 5, 7, 11]),
(2020489, 17, 3, [1, 9, 394]),
(2039143, 5, 1, [1, 3, 14, 173]),
(2043907, 17, 1, [1, 7, 957]),
(2047571, 2, 1, [2, 3, 1096]),
(2048369, 3, 4, [3, 964]),
(2054231, 7, 1, [2, 1591]),
(2061049, 17, 3, [1, 4, 11, 46]),
(2061161, 3, 3, [2, 48, 48]),
(2062913, 3, 6, [1125]),
(2081479, 3, 1, [1, 3, 1253]),
(2092549, 2, 2, [1, 26, 260]),
(2107811, 2, 1, [2, 12, 15, 24]),
(2142857, 3, 3, [1678]),
(2161279, 33, 1, [1, 1, 3, 6, 168])
],
#[
(2165897, 3, 3, [1681]),
(2183431, 3, 1, [1, 2, 20, 167]),
(2193413, 2, 2, [5, 1204]),
(2200199, 7, 1, [3, 3, 4, 5, 36]),
(2207537, 3, 4, [59, 93]),
(2222177, 3, 5, [4, 16, 27]),
(2235199, 3, 1, [1, 3, 7, 384]),
(2237519, 7, 1, [10, 35, 51]),
(2264573, 2, 2, [7, 22, 71]),
(2268517, 6, 2, [1, 1574]),
(2271383, 5, 1, [16, 978]),
(2273981, 2, 2, [2, 18, 261]),
(2290403, 2, 1, [149, 215]),
(2292643, 2, 1, [1, 1, 4, 815]),
(2302301, 10, 2, [2, 2, 3, 4, 5, 8]),
(2302679, 7, 1, [3, 1539]),
(2304389, 2, 2, [23, 633]),
(2310083, 2, 1, [9, 1184]),
(2345543, 5, 1, [97, 323]),
(2350793, 3, 3, [10, 756]),
(2369831, 7, 1, [2, 1640]),
(2414999, 11, 1, [15, 1027]),
(2415557, 2, 2, [4, 5, 12, 26]),
(2422547, 2, 1, [3, 1548]),
(2428169, 3, 3, [10, 764]),
(2445881, 15, 3, [2, 14, 210]),
(2463971, 2, 1, [2, 15, 531]),
(2473979, 2, 1, [5, 1419]),
(2480209, 17, 4, [1, 37, 65]),
(2482801, 7, 4, [1, 2, 2, 303]),
(2485207, 3, 1, [1, 1, 25, 217]),
(2520457, 10, 3, [1, 1442]),
(2534689, 17, 5, [1, 1, 5, 122]),
(2549369, 3, 3, [1714]),
(2577493, 6, 2, [1, 1, 1343]),
(2605741, 7, 2, [1, 2, 32, 65]),
(2633557, 2, 2, [1, 1613]),
(2639521, 14, 5, [1, 1, 1, 2, 5, 14]),
(2665879, 3, 1, [1, 116, 124]),
(2686631, 23, 1, [2, 8, 818]),
(2710889, 3, 3, [6, 10, 116]),
(2718647, 5, 1, [3, 8, 710]),
(2735581, 2, 2, [1, 2, 30, 71]),
(2739559, 6, 1, [1, 102, 140]),
(2756483, 5, 1, [6, 6, 7, 53]),
(2763169, 11, 5, [1, 27, 56]),
(2771863, 5, 1, [1, 1790]),
(2776129, 7, 6, [1, 7, 134])
],
#[
(2827213, 2, 2, [1, 1638]),
(2833843, 2, 1, [1, 4, 1212]),
(2836103, 5, 1, [1996]),
(2853881, 3, 3, [2, 1341]),
(2855911, 7, 1, [1, 2, 8, 499]),
(2898053, 2, 2, [1887]),
(2959031, 17, 1, [2, 1699]),
(2967389, 2, 2, [1890]),
(3002663, 5, 1, [5, 15, 316]),
(3043849, 33, 3, [1, 1479]),
(3048139, 10, 1, [1, 1, 1, 14, 196]),
(3054637, 5, 2, [1, 1, 5, 17, 27]),
(3062209, 7, 6, [1, 12, 76]),
(3129391, 11, 1, [1, 1, 2, 4, 9, 28]),
(3152533, 2, 2, [1, 9, 736]),
(3154373, 3, 2, [5, 1304]),
(3170957, 2, 2, [63, 354]),
(3180143, 5, 1, [3, 1626]),
(3192503, 5, 1, [2016]),
(3211301, 2, 2, [2, 2, 6, 283]),
(3227947, 2, 1, [1, 1823]),
(3262289, 3, 4, [12, 551]),
(3290473, 11, 3, [1, 1, 8, 293]),
(3292129, 19, 5, [1, 1, 3, 8, 19]),
(3309751, 3, 1, [1, 1, 2, 2, 2, 230]),
(3314953, 14, 3, [1, 1, 1, 26, 34]),
(3322399, 3, 1, [1, 1831]),
(3325033, 7, 3, [1, 1, 1236]),
(3374311, 13, 1, [1, 2, 32, 141]),
(3382649, 3, 3, [100, 136]),
(3387673, 5, 3, [1, 1, 1241]),
(3393151, 3, 1, [1, 2, 2, 1025]),
(3476173, 2, 2, [1, 3, 9, 222]),
(3526441, 11, 3, [1, 2, 1097]),
(3542233, 10, 3, [1, 11, 489]),
(3545293, 2, 2, [1, 1698]),
(3553241, 6, 3, [2, 46, 81]),
(3577793, 3, 6, [1286]),
(3596731, 2, 1, [1, 2, 1469]),
(3597751, 6, 1, [1, 1, 1, 2, 2, 2, 5, 12]),
(3606851, 2, 1, [2, 2, 5, 10, 40]),
(3819757, 2, 2, [1, 1713]),
(3828217, 5, 3, [1, 3, 1028]),
(3838777, 5, 3, [1, 16, 376]),
(3890701, 7, 2, [1, 1, 1, 2, 2, 4, 31]),
(3925553, 3, 4, [7, 11, 69]),
(3961981, 17, 2, [1, 1, 1, 2, 4, 8, 9]),
(3980071, 3, 1, [1, 1, 1, 2, 895])
],
#[
(3981071, 17, 1, [2, 7, 8, 155]),
(4008709, 2, 2, [1, 1, 4, 15, 42]),
(4016171, 2, 1, [2, 56, 235]),
(4039597, 2, 2, [1, 1, 4, 25, 25]),
(4051813, 2, 2, [1, 1730]),
(4069529, 3, 3, [6, 8, 210]),
(4088431, 12, 1, [1, 1, 2, 1232]),
(4108463, 5, 1, [2055]),
(4113691, 2, 1, [1, 2, 3, 7, 172]),
(4115957, 2, 2, [5, 1366]),
(4125827, 2, 1, [2058]),
(4144871, 22, 1, [2, 1772]),
(4147229, 2, 2, [16, 951]),
(4161671, 13, 1, [2, 1774]),
(4172141, 3, 2, [2, 3, 6, 268]),
(4181669, 2, 2, [133, 219]),
(4200769, 14, 6, [1, 1, 1, 4, 5, 6]),
(4207799, 7, 1, [3, 1703]),
(4234943, 5, 1, [30, 935]),
(4330717, 7, 2, [1, 5, 6, 8, 19]),
(4341163, 2, 1, [1, 3, 12, 350]),
(4394309, 2, 2, [20, 25, 34]),
(4456619, 2, 1, [6, 8, 12, 33]),
(4465801, 11, 3, [1, 1, 1, 2, 2, 143]),
(4516693, 2, 2, [1, 9, 859]),
(4524731, 2, 1, [2, 3, 11, 267]),
(4529279, 17, 1, [5, 9, 609]),
(4532609, 3, 7, [6, 304]),
(4597111, 14, 1, [1, 1, 2, 3, 669]),
(4599209, 3, 3, [37, 447]),
(4613053, 2, 2, [1, 6, 1024]),
(4735169, 3, 6, [52, 62]),
(4781653, 2, 2, [1, 1766]),
(4853479, 3, 1, [1, 3, 20, 247]),
(4891763, 2, 1, [2089]),
(4916381, 2, 2, [2, 3, 1150]),
(4957817, 3, 3, [51, 359]),
(4960283, 2, 1, [242, 248]),
(4976687, 5, 1, [4, 5, 949]),
(4981261, 2, 2, [1, 2, 17, 216]),
(4988563, 13, 1, [1, 8, 11, 164]),
(5003839, 6, 1, [1, 1, 3, 35, 55]),
(5007907, 2, 1, [1, 1, 1, 1, 7, 254]),
(5096867, 2, 1, [9, 1396]),
(5123947, 2, 1, [1, 58, 413]),
(5129819, 2, 1, [6, 10, 10, 36]),
(5133937, 5, 4, [1, 1446]),
(5140517, 2, 2, [1978])
],
#[
(5177801, 6, 3, [2, 2, 1064]),
(5236141, 6, 2, [1, 2, 3, 3, 5, 32]),
(5236271, 19, 1, [2, 5, 14, 147]),
(5325179, 2, 1, [17, 1215]),
(5325511, 6, 1, [1, 2, 7, 749]),
(5386133, 2, 2, [1988]),
(5394583, 3, 1, [1, 1, 1701]),
(5426947, 2, 1, [1, 1, 1, 3, 3, 3, 61]),
(5435251, 2, 1, [1, 2, 2, 2, 667]),
(5439053, 2, 2, [25, 872]),
(5449753, 17, 3, [1, 1, 3, 4, 165]),
(5449943, 5, 1, [8, 54, 88]),
(5464513, 5, 6, [1, 1, 15, 40]),
(5477821, 7, 2, [1, 2, 1411]),
(5512967, 5, 1, [2108]),
(5525203, 2, 1, [1, 51, 482]),
(5544221, 2, 2, [2, 4, 4, 9, 21]),
(5595419, 2, 1, [13, 1319]),
(5624951, 19, 1, [2, 2, 7, 10, 42]),
(5664067, 2, 1, [1, 53, 473]),
(5729041, 7, 4, [1, 1, 2, 20, 28]),
(5734913, 3, 9, [8, 92]),
(5933251, 2, 1, [1, 1, 1, 1, 2, 2, 2, 61]),
(5980973, 2, 2, [7, 1362]),
(6025849, 13, 3, [1, 13, 598]),
(6107459, 2, 1, [3, 3, 3, 9, 62]),
(6187459, 2, 1, [1, 23, 816]),
(6218369, 3, 7, [5, 11, 25]),
(6251117, 2, 2, [100, 390]),
(6290827, 2, 1, [1, 28, 758]),
(6293137, 5, 4, [1, 13, 409]),
(6344399, 29, 1, [10, 1435]),
(6355001, 6, 3, [2, 2, 2, 2, 10, 12]),
(6362071, 3, 1, [1, 2, 4, 5, 232]),
(6569917, 2, 2, [1, 1827]),
(6597973, 2, 2, [1, 1, 6, 792]),
(6617747, 2, 1, [11, 11, 342]),
(6663329, 3, 5, [3, 35, 44]),
(6717619, 2, 1, [1, 1, 6, 9, 133]),
(6823891, 2, 1, [1, 1, 2, 1358]),
(6880943, 5, 1, [150, 486]),
(6956909, 2, 2, [3, 1655]),
(7025713, 5, 4, [1, 1514]),
(7070153, 3, 3, [50, 476]),
(7076651, 2, 1, [2, 2, 3, 1000]),
(7176371, 2, 1, [2, 18, 788]),
(7225661, 3, 2, [2, 5, 1084]),
(7273363, 3, 1, [1, 1970])
],
#[
(7351579, 7, 1, [1, 1, 5, 23, 70]),
(7360763, 2, 1, [6, 1611]),
(7409293, 2, 2, [1, 4, 1287]),
(7446709, 2, 2, [1, 1, 1, 7, 7, 42]),
(7495429, 2, 2, [1, 10, 998]),
(7511431, 3, 1, [1, 2, 48, 184]),
(7523969, 3, 7, [13, 217]),
(7711909, 2, 2, [1, 67, 285]),
(7764437, 2, 2, [21, 1052]),
(7781377, 5, 10, [1, 6, 34]),
(7952657, 3, 4, [1805]),
(8012549, 2, 2, [12, 1249]),
(8140669, 6, 2, [1, 20, 744]),
(8325671, 7, 1, [2, 10, 27, 53]),
(8356013, 2, 2, [3, 38, 272]),
(8375593, 10, 3, [1, 37, 312]),
(8383457, 3, 5, [1671]),
(8397709, 10, 2, [1, 4, 29, 102]),
(8475317, 2, 2, [6, 8, 577]),
(8537911, 6, 1, [1, 2, 6, 937]),
(8590189, 2, 2, [1, 1885]),
(8684521, 14, 3, [1, 2, 5, 7, 61]),
(8725931, 2, 1, [2, 6, 1262]),
(8739391, 15, 1, [1, 2, 4, 19, 73]),
(8805931, 3, 1, [1, 2, 3, 7, 318]),
(8842079, 7, 1, [3, 1862]),
(8844361, 13, 3, [1, 2, 3, 784]),
(8865421, 6, 2, [1, 2, 33, 178]),
(8894201, 3, 3, [2, 2, 3, 628]),
(8902483, 2, 1, [1, 71, 498]),
(8914957, 2, 2, [1, 1891]),
(8915993, 3, 3, [9, 1176]),
(8919893, 2, 2, [7, 52, 92]),
(8975951, 19, 1, [2, 2, 1558]),
(8978989, 2, 2, [1, 1892]),
(9058559, 11, 1, [2186]),
(9074069, 2, 2, [2073]),
(9080177, 3, 4, [3, 6, 7, 53]),
(9133099, 2, 1, [1, 5, 5, 734]),
(9301679, 7, 1, [7, 1649]),
(9379021, 10, 2, [1, 2, 3, 32, 37]),
(9384251, 2, 1, [2, 2, 2, 1173]),
(9575989, 2, 2, [1, 33, 595]),
(9620833, 5, 5, [1, 5, 5, 107]),
(9678821, 2, 2, [2, 10, 18, 50]),
(9724573, 5, 2, [1, 1, 4, 5, 283]),
(9777661, 6, 2, [1, 2, 27, 238]),
(9779909, 2, 2, [7, 1489])
],
#[
(9807089, 3, 4, [19, 23, 24]),
(10074173, 2, 2, [84, 594]),
(10094827, 2, 1, [1, 3, 1644]),
(10144091, 2, 1, [2, 4, 1413]),
(10221347, 2, 1, [122, 678]),
(10223489, 3, 7, [4, 15, 32]),
(10376797, 5, 2, [1, 1914]),
(10409141, 2, 2, [2, 3, 34, 94]),
(10472543, 5, 1, [2210]),
(10538839, 3, 1, [1, 1, 15, 799]),
(10546453, 2, 2, [1, 1, 3, 1200]),
(10562011, 2, 1, [1, 2, 10, 12, 58]),
(10659739, 2, 1, [1, 2035]),
(10690751, 7, 1, [2, 2, 2, 3, 12, 34]),
(10797911, 11, 1, [2, 25, 786]),
(10809787, 3, 1, [1, 5, 1503]),
(10823447, 5, 1, [26, 1265]),
(10922689, 11, 6, [1, 1, 1, 1, 3, 3, 13]),
(10949483, 2, 1, [15, 15, 289]),
(11027333, 2, 2, [11, 1352]),
(11071507, 2, 1, [1, 42, 760]),
(11135437, 2, 2, [1, 5, 12, 266]),
(11200237, 5, 2, [1, 109, 242]),
(11283227, 2, 1, [7, 55, 188]),
(11335817, 3, 3, [1993]),
(11429057, 3, 6, [13, 500]),
(11451191, 11, 1, [2, 38, 652]),
(11486861, 2, 2, [2, 3, 4, 673]),
(11738117, 2, 2, [5, 1623]),
(11745719, 13, 1, [323, 360]),
(11772737, 3, 6, [1568]),
(11788369, 7, 4, [1, 1652]),
(11813797, 2, 2, [1, 1, 1, 1450]),
(11830513, 10, 4, [1, 1654]),
(11883983, 5, 1, [4, 1824]),
(11892073, 5, 3, [1, 17, 701]),
(12043501, 10, 2, [1, 2, 2, 2, 3, 10, 11]),
(12207031, 6, 1, [1, 2, 4, 19, 97]),
(12338861, 3, 2, [2, 1857]),
(12345923, 2, 1, [212, 535]),
(12352583, 5, 1, [4, 84, 205]),
(13236889, 31, 3, [1, 3, 1363]),
(13393417, 10, 3, [1, 6, 6, 287]),
(13422719, 7, 1, [51, 1087]),
(13443151, 3, 1, [1, 2, 2, 3, 3, 10, 16]),
(13578707, 2, 1, [15, 15, 342]),
(13587439, 3, 1, [1, 2072]),
(13711387, 3, 1, [1, 5, 11, 537])
],
#[
(13844587, 2, 1, [1, 3, 11, 16, 35]),
(14001661, 10, 2, [1, 1, 1, 1, 1, 2, 13, 18]),
(14022677, 2, 2, [98, 645]),
(14088829, 6, 2, [1, 5, 1407]),
(14402441, 3, 3, [2, 5, 1083]),
(14451323, 2, 1, [2254]),
(14597959, 3, 1, [1, 23, 1079]),
(14598347, 2, 1, [3, 7, 1278]),
(14607673, 5, 3, [1, 1853]),
(14701597, 2, 2, [1, 3, 5, 872]),
(14745671, 13, 1, [2, 27, 878]),
(14785457, 3, 4, [3, 3, 971]),
(14911243, 2, 1, [1, 2094]),
(15042893, 2, 2, [6, 1619]),
(15160921, 11, 3, [1, 2, 1478]),
(15215269, 6, 2, [1, 1976]),
(15216601, 19, 3, [1, 2, 2, 3, 461]),
(15247819, 3, 1, [1, 1, 1, 12, 19, 24]),
(15335321, 3, 3, [2, 3, 4, 5, 75]),
(15345511, 3, 1, [1, 2, 34, 438]),
(15543091, 2, 1, [1, 1, 1, 1, 2, 10, 113]),
(15733111, 6, 1, [1, 2, 77, 214]),
(15746567, 5, 1, [4, 1884]),
(15895349, 2, 2, [3, 11, 18, 49]),
(16018507, 7, 1, [1, 1, 1, 3, 10, 217]),
(16309459, 2, 1, [1, 1, 1, 4, 1081]),
(16380569, 3, 3, [2053]),
(16431851, 2, 1, [2, 2, 1724]),
(16785071, 7, 1, [2, 2025]),
(16815481, 13, 3, [1, 2, 4, 849]),
(16830743, 5, 1, [34, 1291]),
(16880011, 2, 1, [1, 2, 3, 3, 813]),
(16912187, 2, 1, [116, 862]),
(16947911, 7, 1, [2, 3, 44, 199]),
(16999817, 3, 3, [136, 380]),
(17315029, 2, 2, [1, 1, 40, 371]),
(17668283, 2, 1, [183, 697]),
(17815951, 15, 1, [1, 1, 1, 1, 2, 2, 15, 22]),
(17831987, 2, 1, [2287]),
(17983211, 2, 1, [2, 3, 1666]),
(18015979, 11, 1, [1, 2120]),
(18251687, 10, 1, [19, 21, 254]),
(18404453, 2, 2, [4, 10, 26, 31]),
(18471511, 6, 1, [1, 1, 1, 2, 11, 13, 13]),
(18794119, 15, 1, [1, 3, 15, 710]),
(18885703, 6, 1, [1, 4, 15, 574]),
(18892169, 6, 3, [6, 15, 362]),
(18893549, 2, 2, [80, 807])
],
#[
(18915199, 3, 1, [1, 2126]),
(18926239, 3, 1, [1, 2127]),
(19024433, 3, 4, [3, 16, 391]),
(19370017, 5, 5, [1, 1, 1, 1, 1, 14, 15]),
(19559819, 2, 1, [2303]),
(19627021, 19, 2, [1, 1, 2, 3, 11, 81]),
(19724557, 7, 2, [1, 6, 10, 415]),
(19874011, 2, 1, [1, 2, 5, 31, 76]),
(19893911, 7, 1, [2, 6, 1463]),
(20062433, 3, 5, [5, 9, 257]),
(20148347, 2, 1, [2305]),
(20165401, 29, 3, [1, 1, 2, 2, 6, 119]),
(20165429, 2, 2, [282, 370]),
(20372167, 3, 1, [1, 1, 1955]),
(20394953, 3, 3, [2097]),
(20478961, 11, 4, [1, 1, 1, 2, 7, 94]),
(20515111, 7, 1, [1, 2, 3, 4, 22, 27]),
(20775901, 6, 2, [1, 2, 2, 8, 406]),
(20885861, 2, 2, [2, 6, 14, 212]),
(21117559, 12, 1, [1, 3, 4, 13, 178]),
(21127969, 13, 5, [1, 1, 1348]),
(21195593, 3, 3, [4, 1645]),
(21207101, 7, 2, [2, 2, 10, 651]),
(21948863, 5, 1, [5, 1912]),
(22213823, 5, 1, [93, 1025]),
(22223351, 19, 1, [2, 2, 7, 34, 36]),
(22661801, 11, 3, [2, 2, 3, 926]),
(22668689, 3, 4, [3, 10, 634]),
(22822259, 2, 1, [59, 1190]),
(22822441, 13, 3, [1, 2, 8, 705]),
(22973723, 2, 1, [2331]),
(23005921, 19, 5, [1, 2, 3, 12, 38]),
(23157353, 3, 3, [7, 20, 305]),
(23713813, 2, 2, [1, 1, 13, 913]),
(23759917, 5, 2, [1, 2045]),
(23767967, 5, 1, [2338]),
(23922113, 3, 6, [1746]),
(23928199, 3, 1, [1, 3, 31, 512]),
(24103397, 2, 2, [2232]),
(24132781, 6, 2, [1, 1, 2, 3, 27, 40]),
(24220927, 5, 1, [1, 1, 21, 943]),
(24237583, 5, 1, [1, 2163]),
(24422821, 2, 2, [1, 2, 1770]),
(24556351, 3, 1, [1, 2, 2, 3, 3, 5, 54]),
(24665701, 13, 2, [1, 2, 2, 1380]),
(24692093, 3, 2, [6, 1741]),
(24698033, 3, 4, [69, 516]),
(24823951, 3, 1, [1, 2, 2, 17, 377])
],
#[
(24974093, 2, 2, [4, 5, 1216]),
(24994003, 2, 1, [1, 4, 4, 39, 45]),
(25083889, 7, 4, [1, 55, 293]),
(25114861, 2, 2, [1, 1, 1, 1, 2, 11, 80]),
(25184651, 2, 1, [2, 2, 6, 1098]),
(25654001, 6, 4, [2, 2, 2, 25, 30]),
(26481241, 7, 3, [1, 1, 2, 6, 510]),
(27133517, 2, 2, [13, 20, 315]),
(28294769, 3, 4, [2032]),
(28336859, 2, 1, [4, 6, 1357]),
(28465343, 5, 1, [37, 1395]),
(28707251, 2, 1, [2, 2, 2, 4, 4, 5, 20]),
(29010221, 3, 2, [2, 11, 44, 45]),
(29028071, 7, 1, [2, 8, 17, 303]),
(29422163, 2, 1, [3, 4, 10, 616]),
(29423041, 11, 6, [1, 2, 1110]),
(29501597, 2, 2, [6, 1784]),
(29746903, 3, 1, [1, 2196]),
(29812681, 7, 3, [1, 1, 2, 1384]),
(30085787, 2, 1, [2365]),
(30490729, 14, 3, [1, 16, 17, 70]),
(30549097, 7, 3, [1, 1, 1, 50, 110]),
(30670643, 2, 1, [2370]),
(30766513, 5, 4, [1, 3, 3, 26, 30]),
(30802787, 2, 1, [3, 2067]),
(30810641, 3, 4, [2, 3, 11, 233]),
(31005529, 17, 3, [1, 53, 564]),
(31016753, 3, 4, [5, 1520]),
(31172761, 19, 3, [1, 1, 2, 31, 120]),
(31766191, 6, 1, [1, 2, 16, 31, 32]),
(32055427, 2, 1, [1, 1, 1, 1, 5, 10, 93]),
(32133209, 3, 3, [8, 1550]),
(32159131, 3, 1, [1, 2, 16, 961]),
(33637081, 19, 3, [1, 2, 16, 537]),
(34288117, 6, 2, [1, 6, 6, 765]),
(34405073, 3, 4, [5, 53, 119]),
(34656473, 3, 3, [6, 1662]),
(34720241, 3, 4, [2, 31, 432]),
(34761731, 6, 1, [2, 2144]),
(35065027, 5, 1, [1, 1, 40, 794]),
(35116937, 3, 3, [32, 40, 40]),
(35319091, 2, 1, [1, 2, 11, 14, 122]),
(35410937, 3, 3, [4, 69, 190]),
(35411483, 2, 1, [281, 753]),
(35469149, 2, 2, [4, 5, 16, 176]),
(35505619, 2, 1, [1, 89, 850]),
(35651969, 3, 7, [4, 1058]),
(35967311, 14, 1, [2, 2150])
],
#[
(36728357, 2, 2, [3, 110, 315]),
(37095841, 7, 5, [1, 1, 1, 2, 10, 58]),
(38524249, 17, 3, [1, 1, 1, 1, 1, 3, 7, 34]),
(39304151, 23, 1, [2, 2, 13, 25, 41]),
(39713329, 7, 4, [1, 1, 1, 1, 1109]),
(40100609, 3, 8, [10, 10, 37]),
(40291421, 2, 2, [2, 5, 70, 84]),
(41540861, 2, 2, [2, 6, 6, 665]),
(42521341, 2, 2, [1, 2, 1880]),
(43510609, 11, 4, [1, 1, 1, 1, 1, 7, 7, 10]),
(44286713, 3, 3, [9, 1577]),
(44899391, 11, 1, [2, 216, 430]),
(45116003, 2, 1, [16, 83, 152]),
(45215099, 2, 1, [7, 1966]),
(45644519, 7, 1, [2428]),
(46156417, 5, 7, [1, 1471]),
(46261321, 22, 3, [1, 2, 3, 1281]),
(46734463, 3, 1, [1, 1, 1, 6, 1257]),
(46804921, 13, 3, [1, 2, 40, 316]),
(46953149, 2, 2, [4, 11, 35, 42]),
(47549251, 2, 1, [1, 1, 2, 2, 2, 3, 407]),
(47765239, 3, 1, [1, 18, 1468]),
(48102071, 17, 1, [2, 32, 1149]),
(49087669, 2, 2, [1, 3, 1841]),
(49105547, 2, 1, [3, 3, 1806]),
(49266247, 5, 1, [1, 14, 1551]),
(49892851, 3, 1, [1, 1, 2, 2, 3, 14, 67]),
(51025873, 7, 4, [1, 1943]),
(51200111, 7, 1, [2, 5, 1763]),
(53590717, 6, 2, [1, 1, 7, 14, 258]),
(55126531, 10, 1, [1, 1, 2, 19, 718]),
(55169173, 2, 2, [1, 1, 13, 36, 48]),
(55499749, 6, 2, [1, 28, 35, 59]),
(55968373, 5, 2, [1, 1, 78, 484]),
(56038061, 2, 2, [2, 5, 1608]),
(58469303, 5, 1, [42, 56, 103]),
(58493317, 5, 2, [1, 3, 1877]),
(60426671, 7, 1, [2, 6, 42, 278]),
(60591523, 2, 1, [1, 8, 12, 787]),
(61983611, 2, 1, [2, 5, 77, 196]),
(62357723, 2, 1, [3, 112, 666]),
(63504887, 5, 1, [8, 16, 1036]),
(63726697, 7, 3, [1, 1, 1, 4, 1071]),
(64284161, 3, 9, [2, 1056]),
(64993931, 2, 1, [2, 9, 57, 143]),
(65436809, 3, 3, [6, 1795]),
(65628751, 13, 1, [1, 2, 2, 2, 2, 4, 11, 13]),
(66163549, 2, 2, [1, 4, 7, 8, 10, 11])
],
#[
(66222659, 2, 1, [8, 33, 779]),
(67668311, 7, 1, [2, 7, 9, 835]),
(68308861, 7, 2, [1, 2, 14, 1046]),
(68341591, 3, 1, [1, 1, 1, 2, 11, 651]),
(68707147, 3, 1, [1, 2330]),
(68755627, 5, 1, [1, 1, 2153]),
(69566521, 7, 3, [1, 2, 1840]),
(69802639, 7, 1, [1, 10, 1749]),
(70822967, 5, 1, [2491]),
(70891237, 2, 2, [1, 1, 5, 1522]),
(70942489, 17, 3, [1, 8, 1487]),
(72179791, 13, 1, [1, 2, 6, 1506]),
(72497533, 2, 2, [1, 19, 1389]),
(73693517, 2, 2, [5, 1994]),
(74552507, 2, 1, [3, 2211]),
(74671829, 3, 2, [3, 4, 1646]),
(74815193, 3, 3, [30, 1350]),
(75068993, 3, 6, [1961]),
(75227881, 19, 3, [1, 2, 3, 5, 22, 22]),
(75752681, 3, 3, [2, 6, 6, 636]),
(76134353, 3, 4, [3, 27, 628]),
(77080867, 20, 1, [1, 8, 19, 688]),
(77345077, 2, 2, [1, 89, 881]),
(78608303, 5, 1, [2499]),
(79167329, 3, 5, [2091]),
(79307303, 5, 1, [93, 1373]),
(81053519, 7, 1, [3, 5, 6, 6, 8, 18]),
(81131329, 7, 6, [1, 1, 1, 9, 252]),
(83257147, 2, 1, [1, 1, 1, 1, 1, 3, 1050]),
(84050201, 6, 3, [2, 2, 5, 1126]),
(84128413, 2, 2, [1, 20, 32, 125]),
(85280581, 6, 2, [1, 1, 1, 2, 3, 3, 4, 61]),
(85379111, 11, 1, [2, 2275]),
(86179427, 2, 1, [6, 2096]),
(86457157, 5, 2, [1, 37, 1219]),
(89730239, 7, 1, [5, 14, 24, 133]),
(90965527, 5, 1, [1, 2366]),
(93130291, 2, 1, [1, 1, 1, 2, 4, 1117]),
(93757271, 11, 1, [2, 330, 494]),
(93906299, 2, 1, [2515]),
(95063509, 2, 2, [1, 1, 8, 9, 11, 27]),
(95140319, 7, 1, [3, 5, 1817]),
(95149127, 5, 1, [11, 1981]),
(95217791, 7, 1, [2, 334, 494]),
(95346949, 2, 2, [1, 6, 10, 907]),
(95414909, 2, 2, [297, 825]),
(95505587, 2, 1, [4, 2180]),
(96146909, 3, 2, [4, 5, 1544])
],
#[
(99157231, 6, 1, [1, 1, 1, 2, 41, 300]),
(99406033, 5, 4, [1, 4, 16, 422]),
(101003891, 2, 1, [2, 5, 10, 19, 70]),
(101054771, 2, 1, [2, 11, 29, 342]),
(101820643, 2, 1, [1, 3, 4, 1615]),
(102082249, 19, 3, [1, 1, 1, 44, 341]),
(102878557, 2, 2, [1, 4, 4, 1339]),
(103385573, 2, 2, [118, 1183]),
(106357417, 5, 3, [1, 4, 1767]),
(106869527, 5, 1, [339, 1019]),
(107903101, 2, 2, [1, 2, 2, 11, 761]),
(108364349, 2, 2, [189, 1038]),
(110105771, 2, 1, [2, 6, 42, 436]),
(110611927, 5, 1, [1, 1, 1, 2054]),
(112660001, 3, 5, [2, 2, 2, 2, 13, 31]),
(113334709, 2, 2, [1, 8, 60, 227]),
(114831833, 3, 3, [157, 915]),
(115195429, 6, 2, [1, 1, 72, 723]),
(117071719, 3, 1, [1, 128, 1072]),
(118258507, 5, 1, [1, 1, 2242]),
(119575523, 2, 1, [4, 2216]),
(121907069, 2, 2, [6, 9, 1309]),
(124715447, 5, 1, [2536]),
(125437729, 19, 5, [1, 5, 1431]),
(126040753, 5, 4, [1, 1, 1, 33, 307]),
(127728889, 11, 3, [1, 3, 3, 6, 631]),
(129217733, 2, 2, [3, 12, 1455]),
(130873619, 2, 1, [2541]),
(131349761, 3, 8, [2, 23, 190]),
(132113689, 23, 3, [1, 3, 7, 1195]),
(132622813, 2, 2, [1, 1, 1, 3, 3, 7, 213]),
(132828821, 2, 2, [2, 6, 1760]),
(134431511, 7, 1, [2, 2348]),
(135537071, 13, 1, [2, 7, 1882]),
(138099067, 2, 1, [1, 3, 14, 1335]),
(138884437, 5, 2, [1, 1, 1, 14, 1080]),
(138944119, 3, 1, [1, 2432]),
(140221397, 2, 2, [3, 2202]),
(142635817, 15, 3, [1, 1, 1, 1, 13, 563]),
(144982241, 6, 5, [2, 5, 13, 253]),
(145758013, 2, 2, [1, 391, 503]),
(149439601, 14, 4, [1, 1, 1, 2, 2, 25, 32]),
(149844559, 6, 1, [1, 2448]),
(153860131, 2, 1, [1, 1, 2, 10, 1282]),
(157216607, 5, 1, [2567]),
(158143499, 2, 1, [7, 2173]),
(161039587, 2, 1, [1, 43, 1505]),
(161795701, 13, 2, [1, 1, 2, 2, 4, 16, 58])
],
#[
(163176719, 19, 1, [15, 2012]),
(165826039, 3, 1, [1, 3, 19, 1285]),
(165909277, 2, 2, [1, 1, 1, 5, 1466]),
(171978907, 3, 1, [1, 4, 2099]),
(172007279, 11, 1, [89, 1572]),
(172086349, 2, 2, [1, 3, 9, 12, 264]),
(172636141, 2, 2, [1, 2, 104, 557]),
(175402861, 6, 2, [1, 2, 215, 317]),
(176735227, 2, 1, [1, 7, 2014]),
(183794551, 13, 1, [1, 2, 2, 1971]),
(183823979, 2, 1, [5, 2251]),
(184146133, 5, 2, [1, 2371]),
(184559861, 2, 2, [2, 12, 39, 210]),
(190295821, 14, 2, [1, 1, 2, 4, 5, 671]),
(190771747, 2, 1, [1, 4, 4, 19, 470]),
(192414991, 21, 1, [1, 2, 265, 470]),
(196471817, 3, 3, [13, 84, 210]),
(198987809, 3, 5, [2235]),
(203375089, 26, 4, [1, 1, 3, 3, 7, 11, 12]),
(210508789, 2, 2, [1, 3, 8, 1447]),
(214646611, 2, 1, [1, 2, 7, 1750]),
(220763801, 3, 3, [2, 2, 154, 197]),
(220979581, 6, 2, [1, 2, 13, 24, 152]),
(223324931, 2, 1, [2, 10, 1886]),
(223963741, 2, 2, [1, 1, 2, 3, 4, 4, 5, 29]),
(225159733, 2, 2, [1, 1, 3, 29, 692]),
(226722589, 2, 2, [1, 2399]),
(232864187, 2, 1, [25, 1958]),
(234750601, 13, 3, [1, 1, 2, 2, 3, 10, 109]),
(239310023, 5, 1, [3, 3, 122, 458]),
(241760371, 2, 1, [1, 2, 7, 44, 314]),
(243135481, 11, 3, [1, 2, 3, 10, 747]),
(244006709, 2, 2, [4, 25, 1279]),
(247161617, 3, 4, [5, 1964]),
(247515241, 11, 3, [1, 2, 3, 6, 947]),
(252722473, 5, 3, [1, 9, 66, 183]),
(253592389, 2, 2, [1, 1, 3, 8, 1217]),
(254593613, 3, 2, [3, 3, 5, 37, 111]),
(258065887, 3, 1, [1, 5, 10, 1445]),
(258148171, 3, 1, [1, 1, 2, 3, 3, 1300]),
(258417683, 2, 1, [41, 1883]),
(259997071, 3, 1, [1, 2, 16, 1516]),
(261347311, 7, 1, [1, 1, 1, 1, 2, 3, 1235]),
(264706543, 5, 1, [1, 1, 1, 1, 2022]),
(266632439, 13, 1, [9, 2188]),
(267132013, 14, 2, [1, 3, 2129]),
(267730003, 3, 1, [1, 1, 1, 11, 1496]),
(272702303, 5, 1, [13, 2128])
],
#[
(274428103, 6, 1, [1, 5, 9, 1473]),
(276056629, 2, 2, [1, 389, 698]),
(283195999, 3, 1, [1, 1, 2373]),
(285133789, 2, 2, [1, 1, 161, 706]),
(288036877, 2, 2, [1, 13, 17, 739]),
(290722099, 2, 1, [1, 11, 1982]),
(292139593, 20, 3, [1, 7, 13, 14, 65]),
(296474911, 3, 1, [1, 2, 35, 1321]),
(297315901, 2, 2, [1, 1, 1, 2, 2, 3, 919]),
(300743899, 2, 1, [1, 3, 5, 1830]),
(302821837, 2, 2, [1, 25, 1656]),
(305175781, 6, 2, [1, 1, 2, 3, 5, 10, 109]),
(308879639, 23, 1, [9, 2212]),
(311910133, 5, 2, [1, 13, 1851]),
(314477083, 2, 1, [1, 1, 10, 17, 742]),
(317318081, 3, 6, [2, 1929]),
(321167159, 11, 1, [5, 2344]),
(327845761, 14, 7, [1, 2, 4, 7, 7, 13]),
(329003833, 10, 3, [1, 123, 994]),
(331660297, 7, 3, [1, 1, 4, 1775]),
(335908361, 3, 3, [2, 2273]),
(345828629, 2, 2, [2578]),
(356227969, 7, 7, [1, 1921]),
(359680403, 2, 1, [16, 2122]),
(365784919, 3, 1, [1, 13, 1995]),
(366382001, 3, 4, [2, 2, 2, 1566]),
(367925429, 2, 2, [5, 55, 1073]),
(369000119, 11, 1, [9, 2241]),
(370632893, 2, 2, [3, 2345]),
(372692977, 5, 4, [1, 2264]),
(374499841, 41, 9, [1, 2, 4, 4, 5, 10]),
(376853089, 11, 5, [1, 2157]),
(381194293, 6, 2, [1, 2477]),
(384444751, 6, 1, [1, 2, 2, 2, 1811]),
(385810153, 15, 3, [1, 3, 5, 52, 129]),
(398514803, 2, 1, [3, 2458]),
(399892747, 3, 1, [1, 4, 10, 52, 140]),
(401015479, 3, 1, [1, 236, 1226]),
(406345057, 5, 5, [1, 5, 1719]),
(412500871, 6, 1, [1, 1, 1, 2, 21, 22, 50]),
(415877677, 2, 2, [1, 2484]),
(424256201, 3, 3, [2, 2, 30, 936]),
(424937803, 2, 1, [1, 2552]),
(427490779, 2, 1, [1, 4, 5, 13, 816]),
(429527009, 3, 5, [2347]),
(431496547, 2, 1, [1, 5, 5, 12, 24, 27]),
(437195617, 7, 5, [1, 4, 5, 1121]),
(438181981, 2, 2, [1, 2, 24, 1355])
],
#[
(441675257, 3, 3, [4, 8, 18, 428]),
(442676291, 2, 1, [2, 3, 3, 1919]),
(448970671, 7, 1, [1, 1, 2, 2200]),
(452698853, 2, 2, [206, 1398]),
(453003413, 2, 2, [30, 82, 303]),
(464913101, 2, 2, [2, 2, 25, 42, 52]),
(466344409, 7, 3, [1, 6, 10, 1169]),
(467544367, 5, 1, [1, 1, 1, 168, 716]),
(472640197, 2, 2, [1, 3, 23, 42, 66]),
(476561779, 3, 1, [1, 3, 4, 12, 33, 41]),
(480962887, 3, 1, [1, 32, 1842]),
(487709093, 2, 2, [5, 2296]),
(502535581, 2, 2, [1, 2, 2271]),
(504156421, 13, 2, [1, 1, 1, 2, 6, 1280]),
(510258731, 2, 1, [2, 2523]),
(519725737, 7, 3, [1, 1, 71, 995]),
(527093491, 2, 1, [1, 2, 3, 3, 4, 11, 151]),
(529033991, 13, 1, [2, 58, 66, 105]),
(540007673, 3, 3, [15, 18, 974]),
(558801427, 2, 1, [1, 13, 2064]),
(572879071, 6, 1, [1, 1, 2, 7, 10, 25, 27]),
(587857643, 2, 1, [172, 1694]),
(596110139, 2, 1, [5, 9, 79, 288]),
(606023347, 3, 1, [1, 2594]),
(610442771, 10, 1, [2, 3, 8, 1752]),
(614986417, 5, 4, [1, 1, 4, 45, 290]),
(632133361, 13, 4, [1, 1, 2, 52, 464]),
(639203287, 6, 1, [1, 16, 121, 370]),
(649225783, 3, 1, [1, 1, 7, 13, 31, 67]),
(649574311, 3, 1, [1, 2, 3, 4, 10, 14, 43]),
(664115009, 3, 6, [2310]),
(671816723, 2, 1, [2708]),
(674663107, 2, 1, [1, 5, 10, 11, 676]),
(674804861, 2, 2, [2, 405, 806]),
(675775181, 2, 2, [2, 37, 1594]),
(680158403, 5, 1, [3, 4, 9, 1523]),
(685296803, 2, 1, [403, 1461]),
(687071471, 7, 1, [2, 2548]),
(696490363, 2, 1, [1, 1, 53, 1527]),
(706940909, 2, 2, [2648]),
(711230297, 3, 3, [3, 3, 2038]),
(712933021, 2, 2, [1, 1, 2, 11, 38, 115]),
(723398483, 2, 1, [185, 1721]),
(723710759, 7, 1, [20, 118, 681]),
(727517107, 2, 1, [1, 1, 1, 7, 97, 216]),
(732954641, 3, 4, [2, 4, 7, 16, 131]),
(746248043, 2, 1, [11, 32, 1349]),
(748878737, 3, 4, [2514])
],
#[
(750714361, 23, 3, [1, 2, 4, 1835]),
(782812241, 12, 4, [2, 3, 3, 1585]),
(789085487, 5, 1, [3, 33, 1768]),
(789245671, 6, 1, [1, 2, 256, 920]),
(792424463, 5, 1, [242, 1663]),
(793630273, 5, 6, [1, 8, 1560]),
(821326529, 3, 6, [4, 7, 1308]),
(822610619, 2, 1, [33, 2118]),
(823423439, 11, 1, [619, 1325]),
(824480311, 3, 1, [1, 2, 8, 1967]),
(825256433, 12, 4, [3, 3, 4, 5, 6, 83]),
(825718939, 2, 1, [1, 4, 13, 31, 319]),
(831326179, 3, 1, [1, 17, 2074]),
(834019001, 3, 3, [2, 2, 2, 23, 751]),
(848762569, 13, 3, [1, 1, 2335]),
(857851741, 2, 2, [1, 1, 2, 16, 1374]),
(863773591, 13, 1, [1, 2, 48, 1480]),
(871578403, 2, 1, [1, 21, 2039]),
(914081809, 17, 4, [1, 16, 1716]),
(914109863, 5, 1, [14, 2301]),
(933692761, 17, 3, [1, 1, 2, 3, 4, 5, 358]),
(936909179, 2, 1, [803, 1202]),
(938325257, 5, 3, [4, 423, 434]),
(971367373, 6, 2, [1, 1, 8, 94, 335]),
(977228123, 5, 1, [5, 34, 1660]),
(978594469, 2, 2, [1, 7, 7, 47, 169]),
(1039343047, 3, 1, [1, 3, 259, 901]),
(1043986777, 5, 3, [1, 3, 9, 1604]),
(1063368643, 17, 1, [1, 3, 37, 1528]),
(1067967011, 2, 1, [2, 4, 7, 1809]),
(1073256517, 2, 2, [1, 1, 2466]),
(1086749551, 15, 1, [1, 1, 2, 2, 2085]),
(1124348171, 6, 1, [2, 4, 2308]),
(1129530733, 2, 2, [1, 4, 22, 31, 137]),
(1166373709, 2, 2, [1, 116, 1521]),
(1175715287, 5, 1, [2757]),
(1183137317, 2, 2, [708, 1152]),
(1184116321, 26, 5, [1, 1, 1, 1, 2, 1412]),
(1193275859, 2, 1, [737, 1322]),
(1213990249, 7, 3, [1, 450, 890]),
(1220858701, 6, 2, [1, 2, 2, 2165]),
(1220885543, 5, 1, [2760]),
(1221100351, 3, 1, [1, 2, 2, 2268]),
(1221847717, 5, 2, [1, 2596]),
(1224986989, 2, 2, [1, 2597]),
(1236840419, 2, 1, [4, 10, 66, 581]),
(1259319617, 3, 6, [19, 73, 131]),
(1275227869, 2, 2, [1, 6, 2236])
],
#[
(1287879667, 2, 1, [1, 2660]),
(1305051521, 3, 7, [2, 2051]),
(1345043377, 5, 4, [1, 1, 10, 12, 670]),
(1346207021, 3, 2, [2, 8, 13, 1330]),
(1358749277, 2, 2, [6, 64, 1316]),
(1387455607, 3, 1, [1, 1, 2565]),
(1400099881, 7, 3, [1, 2, 277, 625]),
(1420986601, 13, 3, [1, 1, 2, 2, 4, 13, 259]),
(1436844589, 2, 2, [1, 672, 924]),
(1447421519, 11, 1, [2779]),
(1489698929, 3, 4, [624, 896]),
(1493657771, 2, 1, [2, 4, 2349]),
(1503418321, 21, 4, [1, 1, 1, 1, 2, 7, 833]),
(1595208317, 2, 2, [5, 17, 42, 363]),
(1605825589, 6, 2, [1, 15, 150, 391]),
(1643418583, 3, 1, [1, 5, 337, 730]),
(1644512641, 11, 7, [1, 2, 13, 988]),
(1657309151, 7, 1, [2, 2, 3, 2191]),
(1657642141, 10, 2, [1, 1, 2, 3, 4, 45, 109]),
(1692416503, 7, 1, [1, 1, 3, 182, 836]),
(1696494361, 53, 3, [1, 2, 4, 1979]),
(1699724977, 7, 4, [1, 2490]),
(1717900999, 3, 1, [1, 4, 7, 13, 1122]),
(1741302811, 10, 1, [1, 1, 2, 5, 15, 1087]),
(1742062327, 13, 1, [1, 23, 2133]),
(1765936811, 7, 1, [2, 4, 138, 997]),
(1769790833, 3, 4, [2605]),
(1796784617, 5, 3, [4, 36, 1492]),
(1826888467, 2, 1, [1, 5, 9, 10, 1066]),
(1866013003, 2, 1, [1, 1, 3, 3, 35, 885]),
(1875636421, 14, 2, [1, 2, 3, 2183]),
(1899732041, 3, 3, [2, 30, 1747]),
(1951135969, 11, 5, [1, 6, 1968]),
(1958959159, 3, 1, [1, 5, 2451]),
(1967573269, 2, 2, [1, 1, 1, 1, 6, 6, 1011]),
(1989824597, 2, 2, [43, 2098]),
(2107089779, 2, 1, [7, 10, 36, 810]),
(2123247059, 2, 1, [75, 2110]),
(2172116161, 14, 6, [1, 1, 2, 1896]),
(2209585073, 3, 4, [2626]),
(2212352843, 2, 1, [3, 3, 8, 1927]),
(2220784177, 7, 4, [1, 5, 51, 903]),
(2231973251, 2, 1, [2, 2, 2, 5, 1873]),
(2238236249, 3, 3, [12, 2247]),
(2243477623, 5, 1, [1, 159, 1764]),
(2302305289, 13, 3, [1, 696, 826]),
(2307687251, 2, 1, [2, 2, 2, 4, 117, 209]),
(2320695809, 3, 9, [2187])
],
#[
(2329260767, 5, 1, [3, 3, 2435]),
(2392852333, 2, 2, [1, 5, 12, 1748]),
(2399356483, 2, 1, [1, 2724]),
(2473053161, 3, 3, [2, 640, 744]),
(2520917617, 15, 4, [1, 3, 105, 860]),
(2644431217, 5, 4, [1, 3, 3, 3, 1535]),
(2790036173, 2, 2, [3, 4, 2291]),
(2827361311, 3, 1, [1, 2, 7, 2197]),
(2908611989, 2, 2, [607, 1474]),
(2949364679, 14, 1, [5, 5, 2278]),
(2987315543, 5, 1, [2843]),
(3100869817, 5, 3, [1, 4, 2333]),
(3104238623, 5, 1, [122, 2077]),
(3174533519, 11, 1, [5, 5, 110, 916]),
(3219772133, 2, 2, [25, 176, 680]),
(3223086863, 5, 1, [198, 1983]),
(3245941541, 2, 2, [2, 15, 2124]),
(3257947519, 3, 1, [1, 3, 7, 21, 1263]),
(3278028151, 6, 1, [1, 1, 1, 2, 2, 2088]),
(3291662219, 2, 1, [5, 144, 1526]),
(3459623107, 3, 1, [1, 19, 59, 1095]),
(3502421833, 5, 3, [1, 3, 5, 2018]),
(3533402057, 3, 3, [2736]),
(3539581667, 2, 1, [2858]),
(3566415551, 29, 1, [2, 2, 6, 37, 1062]),
(3581617183, 3, 1, [1, 4, 4, 4, 5, 1141]),
(3587088091, 2, 1, [1, 2, 7, 2238]),
(3733297487, 5, 1, [8, 18, 124, 268]),
(3763131871, 6, 1, [1, 2, 2615]),
(4049370697, 15, 3, [1, 3, 2438]),
(4056854881, 17, 5, [1, 2, 5, 12, 25, 36]),
(4424705687, 5, 1, [2872]),
(4520007953, 3, 4, [13, 277, 453]),
(4694558641, 17, 4, [1, 2, 274, 793]),
(4698932281, 11, 3, [1, 2, 3, 16, 16, 250]),
(4806795209, 3, 3, [8, 11, 1879]),
(4885168129, 23, 14, [1, 7, 570]),
(4948720369, 7, 4, [1, 454, 1094]),
(5006011217, 3, 4, [6, 2394]),
(5071357999, 3, 1, [1, 1, 1, 1, 1, 3, 3, 8, 14, 44]),
(5123135491, 3, 1, [1, 2, 4, 7, 1907]),
(5137577227, 2, 1, [1, 1, 1, 2585]),
(5242462229, 2, 2, [16, 2424]),
(5316162529, 7, 5, [1, 40, 1706]),
(5380173509, 2, 2, [2834]),
(5393245579, 12, 1, [1, 3, 11, 16, 16, 167]),
(5475345959, 13, 1, [6, 2638]),
(5855734783, 3, 1, [1, 1, 1, 1, 1, 1, 26, 1180])
],
#[
(5944598293, 2, 2, [1, 9, 65, 1274]),
(5960555749, 2, 2, [1, 1, 1, 1, 1, 3, 15, 932]),
(5971670959, 3, 1, [1, 4, 16, 2011]),
(6050853691, 2, 1, [1, 2, 3, 3, 6, 6, 889]),
(6123104773, 5, 2, [1, 2750]),
(6418184203, 3, 1, [1, 1, 1, 1, 21, 119, 134]),
(6455106689, 3, 7, [10, 2021]),
(6507236537, 3, 3, [10, 280, 884]),
(6583324439, 23, 1, [2899]),
(6881879111, 7, 1, [2, 12, 2380]),
(6912227711, 7, 1, [2, 6, 34, 1683]),
(7048263991, 33, 1, [1, 2, 18, 59, 843]),
(7426003439, 7, 1, [3, 10, 257, 774]),
(7449765457, 5, 4, [1, 3, 9, 14, 927]),
(7542432253, 6, 2, [1, 1, 68, 1850]),
(7679211131, 6, 1, [2, 216, 1833]),
(7866608083, 3, 1, [1, 13, 2468]),
(7897663181, 2, 2, [2, 4, 8, 8, 21, 148]),
(7913450981, 2, 2, [2, 7, 9, 63, 329]),
(8290943267, 2, 1, [240, 2103]),
(8317276549, 6, 2, [1, 3, 13, 2079]),
(8345541947, 2, 1, [3, 2758]),
(8367932201, 3, 3, [2, 2, 19, 1844]),
(8512595761, 7, 4, [1, 2, 2492]),
(8592104957, 2, 2, [10, 10, 2070]),
(8638182877, 2, 2, [1, 7, 30, 56, 185]),
(8714149991, 7, 1, [2, 3, 5, 2298]),
(9025583299, 2, 1, [1, 12, 13, 1913]),
(9044546389, 2, 2, [1, 1005, 1162]),
(9257291011, 2, 1, [1, 1, 1, 2, 4, 6, 1567]),
(9314584987, 3, 1, [1, 3, 38, 1986]),
(9385619161, 11, 3, [1, 2, 9, 33, 980]),
(9399405713, 3, 4, [43, 2121]),
(9419769103, 3, 1, [1, 22, 2400]),
(9571409333, 2, 2, [2881]),
(9887502829, 2, 2, [1, 3, 3, 2381]),
(9912937999, 3, 1, [1, 15, 2476]),
(9934862501, 2, 2, [2, 2, 2, 2, 2, 7, 16, 126]),
(10042072031, 19, 1, [2, 23, 2327]),
(10047916621, 2, 2, [1, 1, 1, 2, 3, 8, 14, 347]),
(10071674003, 2, 1, [5, 61, 1985]),
(10074556937, 3, 3, [2830]),
(10358329537, 5, 6, [1, 1, 2391]),
(10468643011, 3, 1, [1, 2, 3, 6, 9, 1432]),
(10580679821, 2, 2, [2, 2753]),
(10637029577, 3, 3, [21, 2382]),
(11048767981, 2, 2, [1, 2, 2651]),
(11161800869, 2, 2, [42, 374, 575])
],
#[
(11785917863, 5, 1, [6, 63, 1953]),
(12249784663, 3, 1, [1, 17, 29, 52, 199]),
(12447002677, 14, 2, [1, 6, 7, 2131]),
(12650095669, 2, 2, [1, 3, 35, 1931]),
(12987902099, 2, 1, [57, 306, 812]),
(13291421441, 3, 8, [2, 4, 6, 1284]),
(13343729813, 2, 2, [3, 2745]),
(13346850487, 17, 1, [1, 748, 1642]),
(13441078463, 5, 1, [3, 12, 15, 41, 345]),
(13468525001, 6, 3, [2, 2, 2, 2, 2, 3, 1359]),
(13568242433, 3, 8, [8, 2080]),
(13624382047, 5, 1, [1, 4, 6, 124, 951]),
(13872000781, 2, 2, [1, 1, 2, 4, 11, 1575]),
(13920748381, 2, 2, [1, 1, 2, 3, 4, 22, 830]),
(13971969971, 2, 1, [2, 3, 11, 2214]),
(14052686317, 2, 2, [1, 16, 103, 1144]),
(14112388049, 3, 4, [4, 534, 944]),
(14266528417, 5, 5, [1, 1, 3, 2252]),
(14940923911, 3, 1, [1, 2, 4, 4, 2169]),
(14980860599, 11, 1, [4, 6, 69, 1460]),
(15384263449, 58, 3, [1, 11, 11, 21, 606]),
(15888756269, 2, 2, [3, 3, 4, 14, 1530]),
(15894500983, 3, 1, [1, 6, 554, 1114]),
(16393586123, 2, 1, [8, 36, 94, 525]),
(16535326627, 2, 1, [1, 1, 3, 5, 2306]),
(16594099933, 7, 2, [1, 14, 2462]),
(16705862027, 5, 1, [3, 2822]),
(17154094481, 3, 4, [2, 15, 27, 1174]),
(17223586571, 2, 1, [2, 8, 32, 57, 298]),
(17408515139, 2, 1, [3, 48, 2221]),
(17662642483, 14, 1, [1, 80, 2250]),
(18174837493, 6, 2, [1, 1, 3, 120, 1448]),
(18276544421, 10, 2, [2, 11, 2446]),
(18539261509, 2, 2, [1, 153, 2030]),
(18779799491, 2, 1, [2, 12, 467, 842]),
(18799418887, 3, 1, [1, 60, 2324]),
(19153374491, 2, 1, [2, 10, 11, 142, 300]),
(19252694003, 2, 1, [1182, 1650]),
(19552825973, 2, 2, [11, 2621]),
(19667570449, 13, 4, [1, 29, 172, 446]),
(19811275733, 2, 2, [17, 24, 54, 428]),
(20022859291, 13, 1, [1, 2, 3, 2588]),
(20828886541, 13, 2, [1, 2, 3, 4, 6, 37, 254]),
(22600337281, 13, 7, [1, 2, 8, 14, 795]),
(22782412649, 3, 3, [14, 2534]),
(23215851823, 3, 1, [1, 7, 597, 1145]),
(24048335089, 17, 4, [1, 1, 14, 2148]),
(24110400829, 2, 2, [1, 9, 13, 2019])
],
#[
(24421562651, 2, 1, [2, 2, 9, 25, 26, 252]),
(24736808381, 3, 2, [2, 2829]),
(24843204821, 3, 2, [2, 3, 3, 8, 8, 39, 58]),
(25462075841, 3, 6, [2, 12, 38, 817]),
(25927917853, 5, 2, [1, 396, 1889]),
(25960658761, 17, 3, [1, 1, 1, 1, 2, 2267]),
(26882156927, 5, 1, [2984]),
(28086211607, 10, 1, [10, 2740]),
(28838378869, 6, 2, [1, 5, 15, 65, 798]),
(29353201439, 7, 1, [4, 47, 62, 981]),
(30871682269, 6, 2, [1, 3, 3, 16, 1918]),
(31464775553, 3, 7, [3, 2488]),
(31473312961, 14, 6, [1, 2, 10, 11, 25, 60]),
(31891282187, 2, 1, [62, 147, 1303]),
(32650256953, 5, 3, [1, 1, 1, 1, 15, 65, 404]),
(32718951301, 17, 2, [1, 2, 2, 3, 3, 8, 9, 14, 19]),
(34317170773, 2, 2, [1, 76, 2256]),
(34377782837, 2, 2, [14, 15, 20, 35, 64]),
(35847786517, 6, 2, [1, 2890]),
(36280398313, 7, 3, [1, 1, 1, 1, 7, 50, 846]),
(36508639201, 7, 5, [1, 2, 2, 4, 30, 795]),
(36753799949, 2, 2, [9, 230, 1606]),
(36798267733, 2, 2, [1, 8, 80, 1712]),
(37137035647, 3, 1, [1, 1, 962, 1458]),
(37450027961, 3, 3, [2, 49, 2166]),
(38694990749, 2, 2, [10, 174, 1702]),
(39593490481, 7, 4, [1, 1, 2, 7, 161, 408]),
(41527651981, 2, 2, [1, 2, 17, 131, 909]),
(43012066519, 3, 1, [1, 1, 82, 2224]),
(43236180703, 19, 1, [1, 1, 1, 4, 5, 7, 36, 281]),
(44285769329, 3, 4, [53, 2323]),
(46595221297, 5, 4, [1, 5, 2559]),
(46775316331, 2, 1, [1, 1, 2, 2751]),
(46776813361, 7, 4, [1, 2, 27, 63, 602]),
(47142900881, 3, 4, [2, 832, 1246]),
(48508351121, 12, 4, [2, 10, 2404]),
(48709711829, 2, 2, [13, 2690]),
(49026644363, 2, 1, [378, 2289]),
(49030705639, 3, 1, [1, 1, 83, 2237]),
(49400413297, 10, 4, [1, 5, 2568]),
(49467628799, 7, 1, [3, 2902]),
(49599259337, 3, 3, [4, 159, 1847]),
(49729525589, 2, 2, [7, 855, 1256]),
(50150933101, 2, 2, [1, 1, 2, 2, 58, 1588]),
(50932751509, 6, 2, [1, 1, 1, 7, 14, 1819]),
(52229006741, 2, 2, [2, 8, 249, 1340]),
(53161625291, 2, 1, [2, 2923]),
(54857814491, 2, 1, [2, 190, 191, 495])
],
#[
(54876915403, 5, 1, [1, 48, 2502]),
(55111371911, 13, 1, [2, 3, 33, 2227]),
(56142410521, 11, 3, [1, 2, 3, 3, 16, 1537]),
(56838908449, 26, 5, [1, 1, 3, 36, 1559]),
(57113009453, 2, 2, [8, 49, 2104]),
(57593685029, 2, 2, [4, 4, 4, 71, 1105]),
(59228275181, 3, 2, [2, 59, 2313]),
(59353080053, 2, 2, [3, 3, 2698]),
(59442560011, 3, 1, [1, 1, 2, 7, 2486]),
(60119016343, 3, 1, [1, 3, 4, 6, 6, 43, 331]),
(60984883409, 3, 4, [1267, 1345]),
(61101165031, 3, 1, [1, 2, 25, 2411]),
(63554310563, 2, 1, [8, 20, 2401]),
(64854887089, 14, 4, [1, 856, 1440]),
(65609368441, 26, 3, [1, 2, 3, 4, 10, 29, 299]),
(65769600181, 6, 2, [1, 2, 29, 304, 532]),
(66412310617, 5, 3, [1, 1, 1, 44, 2015]),
(68280883303, 3, 1, [1, 46, 127, 1354]),
(68467151503, 5, 1, [1, 1, 1, 8, 2526]),
(68869487849, 6, 3, [3, 3, 6, 41, 1295]),
(69452788033, 7, 6, [1, 1, 449, 1138]),
(69473469059, 6, 1, [3, 39, 268, 929]),
(70354663823, 5, 1, [274, 422, 613]),
(70715507179, 3, 1, [1, 2976]),
(72379207181, 2, 2, [2, 3, 17, 2274]),
(73306533737, 3, 3, [1416, 1426]),
(74497654571, 2, 1, [2, 2941]),
(75005167927, 7, 1, [1, 5, 10, 22, 95, 131]),
(83626171903, 3, 1, [1, 1, 1, 3, 5, 21, 1607]),
(87687315733, 2, 2, [1, 6, 854, 1136]),
(88571538659, 2, 1, [3054]),
(90371493647, 5, 1, [3, 2934]),
(96441603317, 2, 2, [3023]),
(96710279383, 3, 1, [1, 1, 12, 696, 928]),
(98047293061, 2, 2, [1, 2, 9, 457, 918]),
(101281676707, 5, 1, [1, 1, 3, 3, 2608]),
(102223004347, 2, 1, [1, 1, 1, 16, 22, 104, 122]),
(103883911717, 2, 2, [1, 5, 59, 2084]),
(107471282899, 2, 1, [1, 3, 30, 2410]),
(109715628983, 5, 1, [3071]),
(112217737339, 2, 1, [1, 1, 1, 3, 7, 7, 1909]),
(112298834251, 3, 1, [1, 1, 2, 2, 2, 45, 1658]),
(112678796947, 2, 1, [1, 3010]),
(116284073111, 26, 1, [2, 13, 857, 1008]),
(117767738947, 3, 1, [1, 4, 5, 112, 1622]),
(118456550363, 2, 1, [3078]),
(118955255989, 2, 2, [1, 2964]),
(119461537021, 2, 2, [1, 2, 3, 81, 1871])
],
#[
(129316013011, 2, 1, [1, 1, 2, 2840]),
(130206140803, 2, 1, [1, 1, 69, 90, 1223]),
(137233740551, 13, 1, [2, 2, 7, 9, 2199]),
(140305605779, 2, 1, [5, 17, 91, 1570]),
(140551646659, 3, 1, [1, 34, 2636]),
(144713902481, 3, 4, [2, 3, 2680]),
(146262976231, 3, 1, [1, 2, 3, 2774]),
(146529375907, 2, 1, [1, 3024]),
(147493981447, 5, 1, [1, 3, 3, 8, 14, 1791]),
(150061334749, 10, 2, [1, 5, 5, 34, 1803]),
(152317058321, 11, 4, [2, 3, 6, 7, 1910]),
(152587500001, 7, 5, [1, 2, 2, 2, 2, 2, 2, 2, 2, 5, 64]),
(153282927953, 3, 4, [3, 4, 16, 25, 1007]),
(153801671813, 2, 2, [10, 14, 242, 942]),
(167597261761, 7, 6, [1, 2, 131, 1637]),
(177530255297, 3, 6, [8, 11, 11, 11, 337]),
(180438984277, 2, 2, [1, 10, 12, 2337]),
(185694691759, 6, 1, [1, 50, 2623]),
(190244480861, 3, 2, [2, 3, 58, 127, 649]),
(191339876107, 2, 1, [1, 1, 1, 59, 69, 1161]),
(197876583649, 14, 5, [1, 1, 2773]),
(198251817703, 3, 1, [1, 15, 351, 1653]),
(198697250021, 2, 2, [2, 2965]),
(200771218157, 2, 2, [19, 2775]),
(204688662011, 2, 1, [2, 3, 6, 2644]),
(204837174821, 2, 2, [2, 11, 32, 2050]),
(215556321311, 7, 1, [2, 4, 8, 591, 907]),
(219145893311, 7, 1, [2, 1403, 1648]),
(227355633797, 2, 2, [3075]),
(229510205723, 2, 1, [3, 2999]),
(231452141519, 7, 1, [5, 6, 6, 2472]),
(236161475989, 2, 2, [1, 9, 21, 2276]),
(238758789901, 6, 2, [1, 2, 2, 6, 7, 2090]),
(241931001601, 34, 8, [1, 1, 2, 2, 8, 1565]),
(250810180279, 7, 1, [1, 3, 2930]),
(260930841421, 2, 2, [1, 2, 7, 26, 147, 359]),
(264045132367, 11, 1, [1, 41, 2671]),
(278350461629, 2, 2, [234, 2513]),
(282321476317, 5, 2, [1, 1, 4, 2777]),
(294968637511, 3, 1, [1, 2, 8, 2731]),
(297743220041, 3, 3, [2, 3, 2812]),
(303461651371, 2, 1, [1, 2, 17, 2641]),
(304247586761, 3, 3, [2, 5, 29, 2208]),
(304639362281, 6, 3, [2, 4, 4, 29, 118, 146]),
(311527905133, 2, 2, [1, 3029]),
(314807479369, 7, 3, [1, 711, 2013]),
(314866486019, 2, 1, [3, 16, 2720]),
(325601453519, 11, 1, [4, 13, 340, 1512])
],
#[
(332207361361, 13, 4, [1, 1, 2, 3, 8, 61, 763]),
(333894669523, 2, 1, [1, 30, 2735]),
(343751226601, 7, 3, [1, 2, 2, 15, 2319]),
(352986178939, 3, 1, [1, 23, 53, 2100]),
(362231009629, 2, 2, [1, 29, 2685]),
(371376147959, 11, 1, [42, 1035, 1203]),
(376126867117, 2, 2, [1, 1, 1, 3, 4, 5, 5, 1677]),
(381838108693, 2, 2, [1, 23, 37, 2066]),
(381869864377, 23, 3, [1, 3, 4, 5, 2375]),
(386478495679, 3, 1, [1, 4, 2927]),
(389439261961, 11, 3, [1, 2, 3, 3, 6, 35, 1063]),
(392281320751, 3, 1, [1, 2, 2, 2, 4, 2516]),
(408184137463, 3, 1, [1, 1103, 2075]),
(470323176131, 2, 1, [2, 44, 86, 113, 148]),
(490307056391, 11, 1, [2, 3062]),
(511465533067, 11, 1, [1, 1, 21, 2711]),
(537181587281, 6, 4, [2, 5, 7, 37, 1542]),
(544636074221, 3, 2, [2, 3, 10, 20, 48, 679]),
(554474665573, 2, 2, [1, 19, 20, 2286]),
(558485287819, 2, 1, [1, 6, 2926]),
(570814385021, 3, 2, [2, 4, 8, 13, 92, 573]),
(585319668953, 3, 3, [223, 2524]),
(598761682261, 2, 2, [1, 2, 3, 8, 2535]),
(604044144233, 3, 3, [21, 27, 288, 528]),
(605514296839, 3, 1, [1, 4, 19, 2618]),
(611657239451, 2, 1, [2, 2, 40, 2547]),
(620542613309, 2, 2, [16, 62, 165, 722]),
(647273507743, 3, 1, [1, 1, 917, 2078]),
(654652168021, 6, 2, [1, 1, 2, 6, 8, 2295]),
(717164347729, 13, 4, [1, 2994]),
(735484553171, 6, 1, [2, 41, 2726]),
(745296144631, 3, 1, [1, 2, 3026]),
(749154725101, 2, 2, [1, 1, 1, 2, 2, 43, 1998]),
(749648382619, 11, 1, [1, 15, 97, 2185]),
(782302186051, 2, 1, [1, 2, 2, 3, 4, 6, 9, 1498]),
(782773638761, 6, 3, [2, 9, 2769]),
(836261719031, 7, 1, [2, 3100]),
(840721479259, 2, 1, [1, 10, 2912]),
(847075186313, 5, 3, [6, 6, 2713]),
(847188256703, 5, 1, [10, 49, 350, 1040]),
(862512574577, 3, 4, [78, 2624]),
(893938437499, 2, 1, [1, 9, 2921]),
(901395700433, 3, 4, [6, 604, 1832]),
(917843167477, 2, 2, [1, 1, 1, 19, 303, 1298]),
(918585913061, 2, 2, [2, 17, 533, 1536]),
(923108138011, 3, 1, [1, 1, 2, 72, 190, 1047]),
(938894988049, 13, 4, [1, 6, 1137, 1140]),
(941590875523, 5, 1, [1, 4, 2993])
],
#[
(955618666703, 5, 1, [3, 17, 41, 170, 611]),
(968662632241, 7, 4, [1, 1, 2, 360, 1813]),
(969387555431, 7, 1, [2, 3, 1093, 1796]),
(1016435392319, 7, 1, [22, 2932]),
(1030330938209, 3, 5, [4, 5, 2665]),
(1045154515529, 3, 3, [6, 245, 2194]),
(1062524803891, 10, 1, [1, 2, 4, 2894]),
(1081083854293, 2, 2, [1, 5, 37, 243, 1078]),
(1081753345511, 11, 1, [2, 10, 116, 2215]),
(1088247382613, 2, 2, [5, 233, 385, 555]),
(1143888483499, 2, 1, [1, 1375, 2082]),
(1148205782281, 14, 3, [1, 2, 12, 336, 1428]),
(1234133939501, 3, 2, [2, 2, 2, 3, 4, 2478]),
(1256950067521, 13, 6, [1, 2, 3, 12, 175, 512]),
(1261449769507, 2, 1, [1, 6, 9, 14, 258, 580]),
(1290480981577, 5, 3, [1, 1441, 1812]),
(1361753880209, 6, 4, [6, 9, 2646]),
(1384253102179, 2, 1, [1, 1, 1, 8, 1006, 1270]),
(1390332823651, 2, 1, [1, 1, 2, 2, 304, 2007]),
(1456821124331, 2, 1, [2, 4, 5, 37, 89, 873]),
(1497838660369, 11, 4, [1, 8, 650, 1584]),
(1502827405949, 2, 2, [4, 237, 314, 783]),
(1509524635211, 2, 1, [2, 14, 1245, 1326]),
(1523516701711, 6, 1, [1, 2, 13, 40, 55, 1055]),
(1628744948329, 19, 3, [1, 13, 771, 1531]),
(1633552383739, 2, 1, [1, 4, 1504, 1555]),
(1662018561617, 6, 4, [3, 8, 36, 56, 910]),
(1692184383523, 5, 1, [1, 1, 1, 12, 446, 1612]),
(1764508306487, 5, 1, [443, 2675]),
(1823844286657, 10, 6, [1, 1, 3, 15, 203, 647]),
(1828916514769, 17, 4, [1, 3, 3, 10, 2450]),
(1835828568319, 6, 1, [1, 162, 371, 1465]),
(1870563814811, 2, 1, [2, 25, 101, 2139]),
(1874852932273, 7, 4, [1, 145, 208, 1160]),
(1876525338049, 7, 6, [1, 8, 2730]),
(1926639397021, 2, 2, [1, 2, 5, 1118, 1361]),
(1933882611371, 2, 1, [2, 12, 1211, 1451]),
(1941387167749, 11, 2, [1, 3, 10, 703, 1409]),
(1991780567123, 2, 1, [18, 33, 777, 780]),
(2035895040229, 6, 2, [1, 3, 3, 379, 1975]),
(2084303944451, 2, 1, [2, 2, 3, 5, 29, 125, 596]),
(2108505761893, 2, 2, [1, 1, 1, 1, 1, 1, 1, 1, 7, 19, 1301]),
(2134473455341, 6, 2, [1, 1, 1, 1, 1, 2, 46, 2059]),
(2171388367013, 2, 2, [13, 39, 101, 1494]),
(2253938672701, 2, 2, [1, 1, 1, 2, 2, 4, 5, 32, 1209]),
(2310792600917, 2, 2, [13, 844, 1945]),
(2318692355951, 11, 1, [2, 2, 1557, 1669]),
(2361394793123, 2, 1, [6, 3092])
],
#[
(2454335007529, 7, 3, [1, 7, 18, 234, 1275]),
(2481357870461, 2, 2, [2, 3, 3, 37, 269, 729]),
(2486432130079, 3, 1, [1, 5, 6, 8, 78, 1589]),
(2492829362227, 2, 1, [1, 3, 3079]),
(2510336390591, 7, 1, [2, 3, 3, 2920]),
(2543943802163, 2, 1, [3, 1731, 1818]),
(2608141789321, 7, 3, [1, 2, 15, 819, 1148]),
(2632733572159, 11, 1, [1, 1, 3126]),
(2632808019349, 2, 2, [1, 1, 1, 1, 5, 45, 104, 583]),
(2770394062211, 2, 1, [2, 1742, 1895]),
(2827951439567, 5, 1, [4, 10, 388, 2004]),
(3212240478767, 5, 1, [4, 36, 521, 1593]),
(3237765225301, 2, 2, [1, 1, 2, 2, 8, 16, 82, 615]),
(3444117769927, 5, 1, [1, 1, 3139]),
(3488718252221, 7, 2, [2, 179, 2640]),
(3506840493649, 7, 4, [1, 59, 2681]),
(3532907090761, 14, 3, [1, 2, 8, 9, 29, 38, 332]),
(3624080534329, 7, 3, [1, 10, 796, 1788]),
(3636798169841, 3, 4, [2, 4, 331, 2033]),
(3666499598977, 7, 7, [1, 7, 2748]),
(3730091874923, 2, 1, [3, 3, 25, 2719]),
(3730686109873, 5, 4, [1, 694, 2302]),
(3979647770569, 19, 3, [1, 1187, 2172]),
(4032808198751, 13, 1, [2, 2, 2, 2, 27, 84, 1332]),
(4125014719213, 5, 2, [1, 3170]),
(4162889439151, 3, 1, [1, 2, 2, 5, 29, 2398]),
(4586172223537, 13, 4, [1, 1, 36, 39, 1960]),
(4661402165281, 53, 5, [1, 1, 1, 1, 1, 2, 3, 8, 8, 1127]),
(4677538140229, 6, 2, [1, 1404, 2179]),
(4751732319391, 3, 1, [1, 1, 2, 3, 2942]),
(4888164223973, 2, 2, [63, 243, 2095]),
(4959636586609, 21, 4, [1, 4, 6, 6, 35, 1605]),
(5168308522469, 2, 2, [3, 3, 3, 5, 83, 90, 224]),
(5264577111749, 2, 2, [44, 333, 2115]),
(5334087131137, 5, 13, [1, 1, 117, 1454]),
(5486016363791, 13, 1, [2, 27, 64, 2378]),
(5594292675731, 2, 1, [2, 4, 46, 50, 1939]),
(5789640443017, 5, 3, [1, 10, 530, 2024]),
(5892835442719, 6, 1, [1, 3, 3123]),
(5937018283241, 6, 3, [2, 4, 25, 674, 956]),
(6090817323763, 22, 1, [1, 1, 1, 1, 6, 9, 11, 2057]),
(6281197643003, 2, 1, [47, 1053, 1837]),
(6374800897271, 7, 1, [2, 5, 1166, 1987]),
(6402732664819, 7, 1, [1, 3, 1508, 1944]),
(6730959753071, 7, 1, [2, 3, 10, 1030, 1497]),
(6794091374761, 14, 3, [1, 1, 1, 2, 1323, 1420]),
(6841029766897, 5, 4, [1, 1, 1, 1, 1, 1, 5, 2508]),
(6948403889377, 7, 5, [1, 3096])
],
#[
(7754126609717, 2, 2, [14, 27, 43, 2047]),
(8090594434231, 3, 1, [1, 2, 3, 4, 2901]),
(8157179360521, 58, 3, [1, 1, 2, 23, 2677]),
(8737481256739, 2, 1, [1, 5, 11, 27, 2456]),
(8791139297389, 10, 2, [1, 3, 892, 2255]),
(8868050880709, 2, 2, [1, 8, 1444, 1704]),
(8944665624617, 3, 3, [6, 3087]),
(10044059578457, 3, 3, [11, 21, 2732]),
(10446692490499, 2, 1, [1, 4, 8, 2937]),
(10824617926937, 3, 3, [4, 75, 2704]),
(11223382888867, 3, 1, [1, 3248]),
(11549497682869, 6, 2, [1, 17, 327, 2248]),
(12157638382717, 6, 2, [1, 51, 785, 1765]),
(12176328790781, 3, 2, [2, 3, 4, 1142, 1628]),
(12567666642203, 2, 1, [3, 3, 1239, 2107]),
(12703371381749, 2, 2, [13, 14, 34, 2314]),
(12799319666401, 19, 5, [1, 1, 2, 2, 35, 2334]),
(13395231610273, 5, 5, [1, 1, 92, 2590]),
(13808596875133, 2, 2, [1, 21, 71, 189, 1151]),
(13907969430491, 2, 1, [2, 54, 72, 2362]),
(14091346810601, 3, 3, [2, 2, 1070, 2101]),
(14991096791753, 3, 3, [40, 2971]),
(15145216254863, 5, 1, [28, 3093]),
(15188886343541, 3, 2, [2, 3, 5, 2949]),
(15571335384347, 2, 1, [3, 17, 452, 2207]),
(15610859151227, 2, 1, [7, 27, 55, 2359]),
(15648850735927, 5, 1, [1, 3270]),
(16113199704773, 2, 2, [187, 2906]),
(16706271856189, 6, 2, [1, 238, 2803]),
(16815642611861, 2, 2, [2, 31, 2933]),
(16841329571587, 3, 1, [1, 5, 17, 2903]),
(16847853222287, 5, 1, [15, 958, 2282]),
(17149742984461, 10, 2, [1, 2, 9, 593, 2031]),
(18397592810977, 5, 5, [1, 37, 2819]),
(18484574880511, 3, 1, [1, 1, 2, 23, 2878]),
(19083172691171, 2, 1, [2, 3, 12, 724, 1899]),
(21447759873271, 6, 1, [1, 2, 12, 15, 2706]),
(21521602057721, 3, 3, [2, 14, 18, 33, 1972]),
(21554611665841, 23, 4, [1, 1, 2, 4, 858, 1599]),
(21637352667779, 2, 1, [578, 2867]),
(22125996444329, 3, 3, [3, 9, 2987]),
(22160705748677, 2, 2, [4, 1112, 2377]),
(22428821688797, 2, 2, [307, 961, 1517]),
(22542470482159, 6, 1, [1, 1, 1, 1, 4, 2979]),
(22560949191787, 2, 1, [1, 9, 43, 2767]),
(22735632934561, 19, 5, [1, 2, 3, 5, 48, 125, 429]),
(23738207557447, 5, 1, [1, 1, 1, 6, 59, 251, 1296]),
(23792163643711, 3, 1, [1, 1, 2, 3, 4, 9, 11, 23, 1158])
],
#[
(24587411156281, 22, 3, [1, 1, 1, 1, 1, 1, 2, 3, 8, 302, 355]),
(24615836446631, 11, 1, [2, 4, 5, 1051, 1878]),
(24780766606223, 5, 1, [4, 9, 58, 2629]),
(25431600467239, 3, 1, [1, 3, 3192]),
(25535754811081, 26, 3, [1, 1, 2, 7, 2907]),
(26581919562271, 3, 1, [1, 1, 2, 16, 2918]),
(27077108156047, 3, 1, [1, 1, 5, 8, 28, 2511]),
(27848619011617, 10, 5, [1, 5, 21, 146, 1726]),
(28242614611681, 11, 5, [1, 2, 3, 57, 2475]),
(28340530919237, 2, 2, [82, 162, 2386]),
(28898683744013, 2, 2, [7, 140, 985, 1041]),
(29917562494189, 6, 2, [1, 365, 2806]),
(30668292308413, 2, 2, [1, 1, 4, 41, 76, 1950]),
(30670214318797, 2, 2, [1, 5, 51, 2791]),
(31308249137777, 3, 4, [5, 894, 2309]),
(31472682400981, 6, 2, [1, 1, 1, 1, 2, 312, 2292]),
(33049192558741, 2, 2, [1, 2, 77, 2837]),
(34073923043177, 3, 3, [12, 3109]),
(34806299226299, 2, 1, [16, 3159]),
(35779748842757, 2, 2, [37, 3072]),
(37516308093487, 3, 1, [1, 1, 6, 14, 38, 41, 46, 79]),
(38236168072747, 3, 1, [1, 1, 3, 3161]),
(38385602257801, 11, 3, [1, 2, 2, 3, 6, 8, 13, 1826]),
(38501041875001, 11, 3, [1, 2, 2, 2, 2, 2, 2, 2, 7, 39, 622]),
(40093613041379, 2, 1, [5, 51, 406, 2062]),
(42272797713043, 2, 1, [1, 5, 8, 73, 523, 883]),
(42596666825707, 11, 1, [1, 1, 1, 1, 3, 8, 263, 1924]),
(42808520150243, 2, 1, [3, 4, 39, 876, 1464]),
(45920153384867, 2, 1, [11, 3194]),
(46082924181817, 5, 3, [1, 1629, 2272]),
(46803685939979, 2, 1, [4, 4, 16, 2898]),
(51673099782853, 5, 2, [1, 1, 1, 1, 1, 3070]),
(52021331997797, 2, 2, [3, 12, 29, 2725]),
(53586124207787, 2, 1, [2195, 2218]),
(54395940593927, 5, 1, [43, 61, 2746]),
(58616588089667, 2, 1, [243, 3011]),
(61450723260137, 3, 3, [3, 3, 12, 28, 159, 1170]),
(62037670818631, 3, 1, [1, 2, 5, 19, 49, 61, 1134]),
(62118573543973, 2, 2, [1, 1, 1, 4, 18, 55, 2119]),
(64244809575341, 3, 2, [2, 3275]),
(65059042902709, 2, 2, [1, 11, 3127]),
(65077206178319, 11, 1, [539, 1133, 1590]),
(65482996292971, 2, 1, [1, 2, 6, 9, 24, 2510]),
(66988220431117, 6, 2, [1, 7, 8, 52, 451, 905]),
(67392507929611, 3, 1, [1, 2, 6, 13, 1276, 1294]),
(67743900481969, 14, 4, [1, 1, 1, 19, 40, 2342]),
(71517767279107, 3, 1, [1, 1946, 2325]),
(75940140740927, 5, 1, [3, 4, 48, 1082, 1364])
],
#[
(76208060025907, 2, 1, [1, 43, 519, 2363]),
(76845187444423, 5, 1, [1, 35, 47, 466, 1438]),
(77772912062047, 5, 1, [1, 77, 3038]),
(78555696005587, 2, 1, [1, 22, 22, 349, 1898]),
(80909403477041, 6, 4, [2, 6, 81, 789, 865]),
(81134748758059, 2, 1, [1, 18, 1587, 1933]),
(83181652304609, 3, 5, [4, 5, 24, 49, 1908]),
(87584158224547, 5, 1, [1, 7, 61, 390, 1920]),
(88823685996949, 10, 2, [1, 3, 3, 15, 20, 36, 82, 105]),
(89109743981807, 5, 1, [65, 3124]),
(89620825374601, 29, 3, [1, 2, 2, 5, 14, 17, 245, 355]),
(91723209962837, 2, 2, [391, 1225, 1556]),
(94292743292263, 5, 1, [1, 1, 1288, 2581]),
(96379247435351, 23, 1, [2, 2, 4, 1723, 1822]),
(97778457930679, 7, 1, [1, 3, 686, 2697]),
(100166670850769, 3, 4, [48, 50, 782, 808]),
(101087119333723, 3, 1, [1, 3343]),
(101162937456653, 2, 2, [1146, 2778]),
(106857190865303, 5, 1, [1367, 2768]),
(107857890714179, 2, 1, [4, 48, 731, 2086]),
(110206655763277, 5, 2, [1, 211, 2939]),
(116301407918063, 5, 1, [242, 246, 2433]),
(119934233159239, 3, 1, [1, 1, 382, 2882]),
(121815780931673, 3, 3, [62, 3065]),
(125836289049487, 3, 1, [1, 2034, 2336]),
(126395021859329, 3, 9, [9, 2951]),
(129477866352749, 2, 2, [1782, 2560]),
(131674231075193, 3, 3, [5, 7, 30, 43, 2105]),
(131743183053491, 2, 1, [2, 60, 175, 332, 972]),
(133091036065277, 2, 2, [6, 338, 2790]),
(147053007410401, 17, 5, [1, 1, 2, 2, 3, 5, 25, 2069]),
(150220315444217, 3, 3, [8, 55, 2892]),
(151767949881677, 2, 2, [6, 61, 1045, 1710]),
(153275269430221, 6, 2, [1, 2, 3, 8, 13, 2715]),
(160089210831691, 3, 1, [1, 1, 2, 3, 7, 43, 148, 1371]),
(164204573839769, 3, 3, [3, 3, 3, 3, 4, 12, 316, 721]),
(167091714069703, 3, 1, [1, 3367]),
(171464508370739, 2, 1, [4, 295, 828, 1720]),
(172694671812043, 2, 1, [1, 33, 1312, 2136]),
(182517282870121, 14, 3, [1, 1, 1, 1, 2, 4, 1049, 1600]),
(183461962964129, 3, 5, [33, 187, 2496]),
(202325874913307, 2, 1, [3425]),
(203519155338151, 11, 1, [1, 2, 2, 1383, 2379]),
(205367807127911, 7, 1, [2, 3, 21, 3047]),
(210390487070809, 14, 3, [1, 4, 9, 93, 2529]),
(224108738217451, 3, 1, [1, 1, 2, 2, 61, 2853]),
(247114592858611, 2, 1, [1, 1, 2, 10, 3102]),
(255463682795179, 11, 1, [1, 4, 5, 3160])
],
#[
(263420722813531, 10, 1, [1, 2, 6, 472, 2627]),
(284222586503623, 3, 1, [1, 5, 98, 797, 1863]),
(294396132210223, 5, 1, [1, 3, 12, 31, 2833]),
(298881407665639, 3, 1, [1, 1, 1, 1, 3, 1490, 2052]),
(305921358183421, 2, 2, [1, 1, 1, 2, 3, 38, 695, 1305]),
(315354160011991, 12, 1, [1, 2, 4, 3216]),
(321954240313801, 33, 3, [1, 1, 2, 2, 17, 193, 2093]),
(324538995032237, 2, 2, [3413]),
(329573417220613, 6, 2, [1, 1, 14, 945, 2328]),
(338707384663139, 2, 1, [6, 1318, 2635]),
(343497108441079, 6, 1, [1, 1, 3347]),
(354655233566701, 2, 2, [1, 2, 2, 4, 3110]),
(356158535945063, 5, 1, [68, 1011, 2442]),
(362204827770839, 7, 1, [5, 44, 3095]),
(367208241779513, 5, 3, [3, 8, 1808, 1834]),
(369380686908377, 3, 3, [4, 4, 5, 3033]),
(369718501929859, 2, 1, [1, 1, 1, 23, 175, 587, 863]),
(382361680727471, 14, 1, [2, 3381]),
(403316413944121, 7, 3, [1, 1, 2, 8, 3060]),
(404201905836269, 2, 2, [20, 3233]),
(417786018853823, 7, 1, [33, 3237]),
(423028869112363, 2, 1, [1, 478, 3009]),
(425798685220729, 11, 3, [1, 24, 1541, 1952]),
(438772746931693, 2, 2, [1, 2223, 2244]),
(444831110811797, 2, 2, [166, 3112]),
(451507964615203, 2, 1, [1, 4, 3310]),
(460430501286229, 6, 2, [1, 4, 6, 37, 69, 2152]),
(465025599163243, 14, 1, [1, 1, 5, 18, 413, 2299]),
(477278447088041, 3, 3, [2, 5, 3211]),
(488094322309591, 3, 1, [1, 2, 8, 15, 2983]),
(505641252704941, 7, 2, [1, 1, 2, 4, 4, 3021]),
(516819702174833, 3, 4, [3, 1250, 2583]),
(561644231279749, 6, 2, [1, 3390]),
(562599727631467, 5, 1, [1, 3, 3329]),
(567453960865063, 3, 1, [1, 1, 35, 432, 617, 773]),
(567618483045329, 3, 4, [4, 5, 12, 2931]),
(578275484612107, 2, 1, [1, 3421]),
(608459012088799, 3, 1, [1, 5, 167, 1378, 1421]),
(620216264269531, 3, 1, [1, 1, 2, 29, 3082]),
(640165704508723, 3, 1, [1, 3, 9, 62, 244, 1949]),
(667929705480493, 2, 2, [1, 3, 5, 3193]),
(767186663625251, 6, 1, [2, 2, 2, 4, 8, 42, 2537]),
(781792494082337, 3, 5, [4, 4, 63, 2764]),
(816816373342657, 5, 6, [1, 14, 18, 24, 438, 494]),
(844088987765041, 13, 4, [1, 2, 7, 116, 249, 1561]),
(848080440726643, 2, 1, [1, 1, 6, 6, 462, 2507]),
(858757015268261, 2, 2, [2, 202, 3041]),
(930549116323961, 6, 3, [2, 3, 377, 2828])
],
#[
(945158525058541, 2, 2, [1, 2, 5, 17, 567, 2154]),
(947722185776027, 2, 1, [6, 20, 3175]),
(1034150930241911, 11, 1, [2, 5, 938, 2744]),
(1084802496290323, 2, 1, [1, 34, 155, 990, 1327]),
(1095832589179957, 6, 2, [1, 7, 18, 19, 124, 2005]),
(1107793549990451, 2, 1, [2, 2, 258, 1139, 1758]),
(1171389711209743, 3, 1, [1, 1, 3401]),
(1317769084467263, 5, 1, [3, 168, 1598, 1787]),
(1335618937071191, 11, 1, [2, 15, 1519, 2385]),
(1402089392132903, 5, 1, [4, 4, 321, 370, 1926]),
(1445377105917001, 7, 3, [1, 1, 2, 2, 2, 6, 19, 22, 2017]),
(1446145700474143, 5, 1, [1, 1, 9, 3273]),
(1448181445390051, 2, 1, [1, 2, 2, 3, 12, 16, 630, 1401]),
(1483253451821989, 2, 2, [1, 1, 1, 1, 3, 3, 4, 11, 16, 2156]),
(1526888147313251, 2, 1, [2, 2, 2, 77, 2996]),
(1708272343265311, 3, 1, [1, 1, 2, 39, 3111]),
(1770336106919153, 3, 4, [1481, 2801]),
(1775305720077559, 3, 1, [1, 15, 180, 965, 1688]),
(1806333581650573, 5, 2, [1, 1, 1, 5, 13, 390, 2312]),
(1994495909335661, 3, 2, [2, 27, 181, 474, 1625]),
(1998136434899089, 19, 4, [1, 1, 4, 3230]),
(2059647179472887, 7, 1, [16, 563, 1042, 1510]),
(2095189094782807, 5, 1, [1, 4, 39, 45, 215, 1876]),
(2101551709172317, 2, 2, [1, 339, 3097]),
(2130001697723111, 7, 1, [2, 513, 3059]),
(2143114321458181, 6, 2, [1, 2, 3, 8, 190, 2655]),
(2242934411622769, 11, 4, [1, 1, 13, 3172]),
(2563499979785557, 2, 2, [1, 1, 3, 169, 2966]),
(2735178919422493, 6, 2, [1, 92, 1377, 2229]),
(2782616135839717, 13, 2, [1, 4, 40, 3116]),
(2864226125209369, 11, 3, [1, 7, 3305]),
(2947147338666667, 11, 1, [1, 481, 1159, 2147]),
(2976551137421321, 3, 3, [2, 57, 973, 2357]),
(3008341697294809, 13, 3, [1, 1, 3, 7, 1205, 2259]),
(3325176554580047, 5, 1, [1154, 3057]),
(3842843136163501, 6, 2, [1, 2, 2, 2, 3, 9, 116, 2405]),
(3930990826360721, 3, 4, [2, 56, 1529, 1959]),
(4050540733161199, 3, 1, [1, 14, 84, 3039]),
(4198830524303887, 5, 1, [1, 1, 37, 1189, 2489]),
(4262577889024261, 2, 2, [1, 1, 2, 5, 110, 401, 1935]),
(4530173758312469, 2, 2, [3, 24, 68, 2915]),
(4694922937545221, 2, 2, [2, 6, 3330]),
(4900898240055943, 5, 1, [1, 3499]),
(4990243695311393, 3, 5, [3, 357, 2953]),
(5207826497153857, 7, 6, [1, 168, 3030]),
(5259560441410367, 5, 1, [3, 5, 3370]),
(5476770607009211, 2, 1, [2, 1894, 2780]),
(5731508960501141, 3, 2, [2, 1753, 2784])
],
#[
(5894323210736483, 2, 1, [8, 15, 659, 2709]),
(6119557255535239, 3, 1, [1, 1, 1549, 2865]),
(7292623183493251, 7, 1, [1, 2, 2, 2, 68, 1028, 1973]),
(7673423122282033, 5, 4, [1, 1, 1, 15, 931, 2413]),
(8382388341475573, 2, 2, [1, 75, 3245]),
(9472026608675509, 2, 2, [1, 12, 267, 368, 2170]),
(9591747601508669, 2, 2, [205, 3249]),
(9596680188049481, 3, 3, [2, 26, 1989, 2027]),
(9628738349600933, 2, 2, [11, 3400]),
(9786848809951789, 6, 2, [1, 24, 95, 503, 2158]),
(10123342660183913, 3, 3, [16, 3348]),
(10217061854076097, 5, 6, [1, 1, 17, 1415, 2125]),
(10325148504843241, 14, 3, [1, 1, 2, 7, 3238]),
(10358229308219921, 3, 4, [2, 3434]),
(10663931529241283, 2, 1, [8, 13, 1234, 2610]),
(11449313571047243, 2, 1, [4, 4, 20, 72, 2857]),
(11788589354666669, 2, 2, [3535]),
(12665646524457673, 5, 3, [1, 16, 3318]),
(13155510422009633, 3, 5, [7, 3351]),
(15199221608544481, 22, 5, [1, 2, 5, 1198, 2531]),
(15887476811320661, 2, 2, [2, 3, 5, 1859, 2354]),
(16652912317292137, 11, 3, [1, 35, 136, 2928]),
(16888292041891913, 3, 3, [7, 16, 17, 3034]),
(18023936699283223, 3, 1, [1, 941, 3135]),
(18991774541052109, 6, 2, [1, 1, 1, 1, 3395]),
(19923792053381273, 3, 3, [3, 7, 10, 3191]),
(20632389363272761, 11, 3, [1, 2, 1595, 2792]),
(20986207825565581, 18, 2, [1, 2, 5, 35, 109, 2695]),
(21074379428267059, 2, 1, [1, 220, 3267]),
(21180247636732981, 6, 2, [1, 2, 16, 1283, 2603]),
(21226783250214361, 19, 3, [1, 1, 2, 3, 3, 3, 3, 5, 9, 45, 1722]),
(21502156759888699, 3, 1, [1, 1, 1, 8, 21, 3147]),
(21829321837586441, 3, 3, [2, 8, 11, 18, 2962]),
(22382312806163771, 6, 1, [2, 25, 3353]),
(23172458757458603, 2, 1, [161, 3324]),
(23193299614726103, 5, 1, [297, 3301]),
(23785874550224051, 2, 1, [2, 2, 4, 6, 3269]),
(23977637218789069, 2, 2, [1, 3524]),
(24644593171708403, 2, 1, [1220, 3157]),
(26933356951273517, 2, 2, [17, 68, 334, 2625]),
(27145365052629449, 3, 3, [14, 15, 27, 29, 2606]),
(27605542907603789, 2, 2, [6, 6, 31, 427, 2530]),
(29220428687549279, 11, 1, [321, 1331, 2589]),
(29551139242840981, 7, 2, [1, 1, 1, 2, 20, 3201]),
(29881163609373451, 3, 1, [1, 2, 2, 4, 19, 46, 94, 2087]),
(30083416972948091, 2, 1, [2, 3537]),
(32327148478442959, 7, 1, [1, 1, 3, 6, 38, 3103]),
(33650145411189673, 10, 3, [1, 3513])
],
#[
(33947144411776049, 3, 4, [30, 3340]),
(35411885288978941, 2, 2, [1, 1, 1, 1, 2, 3, 27, 62, 2584]),
(38105263380318401, 13, 6, [2, 2, 3, 6, 10, 127, 2290]),
(39387996609449861, 2, 2, [2, 7, 23, 37, 149, 367, 414]),
(41053171901560537, 5, 3, [1, 1244, 3042]),
(43159450803797707, 2, 1, [1, 3, 25, 47, 54, 603, 1106]),
(43877290026688801, 13, 5, [1, 2, 2, 4, 3242]),
(45472535537541863, 5, 1, [23, 3455]),
(49289186343416807, 5, 1, [3590]),
(49359428643926411, 2, 1, [2, 285, 1329, 2498]),
(50094621840294217, 10, 3, [1, 1, 1328, 2970]),
(50350700235559447, 5, 1, [1, 1, 47, 1582, 2538]),
(50930058883595113, 5, 3, [1, 1, 5, 311, 3027]),
(51463709370607631, 11, 1, [2, 20, 2201, 2355]),
(56030920119586201, 7, 3, [1, 2, 2, 28, 35, 219, 2167]),
(56522267529181963, 2, 1, [1, 23, 912, 2938]),
(59509429687890001, 22, 4, [1, 1, 2, 2, 2, 2, 3, 5, 10, 109, 1759]),
(60081451169922001, 22, 4, [1, 1, 2, 2, 2, 3, 5, 10, 109, 2043]),
(60552226463890163, 2, 1, [41, 67, 542, 2599]),
(61207678338064991, 13, 1, [2, 9, 22, 30, 3017]),
(64682243527724623, 5, 1, [1, 1, 1, 1, 1, 3437]),
(70481639356206251, 2, 1, [2, 2, 2, 2, 2, 8, 3182]),
(75158726134711931, 2, 1, [2, 27, 2117, 2441]),
(76395953880960083, 2, 1, [2081, 3000]),
(81680235231943757, 2, 2, [17, 19, 253, 2888]),
(90419059552186207, 3, 1, [1, 1, 1, 27, 3338]),
(95910548875156277, 2, 2, [3589]),
(96766610646500911, 6, 1, [1, 1, 2, 6, 12, 14, 66, 2592]),
(100062970166640331, 10, 1, [1, 1, 1, 2, 8, 3339]),
(107049166073924117, 3, 2, [3, 1379, 3055]),
(109566983173408099, 3, 1, [1, 5, 25, 3331]),
(112835047682166217, 15, 3, [1, 4, 185, 484, 2593]),
(121620934819563061, 14, 2, [1, 2, 3, 178, 1029, 2339]),
(121719631478506669, 2, 2, [1, 1, 32, 119, 3048]),
(123901782058118893, 2, 2, [1, 3564]),
(124359189813752903, 5, 1, [24, 73, 750, 2650]),
(127914116878359481, 13, 3, [1, 2, 12, 1592, 2616]),
(129044008326199409, 3, 4, [5, 7, 660, 1076, 1547]),
(136366959170779951, 6, 1, [1, 2, 2, 263, 1423, 2222]),
(145947654116470169, 3, 3, [2141, 2925]),
(151167851489090113, 5, 6, [1, 442, 3148]),
(153560376376050799, 6, 1, [1, 1, 3, 3, 3, 4, 1786, 2204]),
(153815708921235043, 3, 1, [1, 4, 15, 16, 3199]),
(156309592445437909, 2, 2, [1, 19, 3448]),
(172163150940018661, 13, 2, [1, 2, 27, 391, 2958]),
(175687896874184363, 2, 1, [17, 465, 3179]),
(185741838700689853, 2, 2, [1, 1, 3, 72, 203, 2845]),
(192624854196694033, 5, 4, [1, 1, 1, 1, 1, 805, 2911])
],
#[
(207582502406323189, 2, 2, [1, 9, 82, 1734, 2159]),
(208265187398204789, 2, 2, [14, 3509]),
(216944705649086579, 2, 1, [1193, 1821, 2198]),
(223823944168266601, 14, 3, [1, 1, 1, 1, 2, 2, 33, 933, 2231]),
(246654693435496579, 2, 1, [1, 1848, 3090]),
(258243771918645319, 3, 1, [1, 5, 15, 1227, 2838]),
(268792409097398707, 2, 1, [1, 5, 120, 822, 2737]),
(276679970414187911, 7, 1, [2, 7, 363, 556, 2604]),
(291742132765701439, 6, 1, [1, 1, 24, 3444]),
(342292611539519453, 2, 2, [3, 2171, 2889]),
(345835715784134977, 5, 6, [1, 1, 485, 3132]),
(360143672909416579, 2, 1, [1, 1, 1, 3, 5, 6, 1798, 2288]),
(397823386118610689, 3, 8, [9, 3393]),
(404102715538300939, 2, 1, [1, 1, 1, 1, 11, 2130, 2419]),
(409086001625689907, 2, 1, [3, 3594]),
(416742821994932569, 7, 3, [1, 1, 60, 1044, 2798]),
(446161838530447577, 3, 3, [868, 3289]),
(465314420407473281, 6, 7, [2, 3, 1802, 2659]),
(479905437545833769, 3, 3, [3, 76, 85, 3066]),
(568653397650196721, 3, 4, [2, 20, 51, 108, 2771]),
(578438431998733993, 5, 3, [1, 3, 7, 12, 1756, 2329]),
(584210915283320491, 2, 1, [1, 2, 4, 3520]),
(625552508473588471, 3, 1, [1, 2, 10, 18, 1761, 2453]),
(631100202961413821, 2, 2, [2, 18, 23, 35, 59, 2614]),
(678942888235520981, 2, 2, [2, 3600]),
(697311195508215667, 5, 1, [1, 1, 1, 3, 10, 154, 3086]),
(719854926643602683, 2, 1, [7, 899, 1727, 2155]),
(776870114468358727, 3, 1, [1, 1, 3605]),
(777612767772190289, 3, 4, [13, 16, 20, 1278, 2192]),
(814799343777751729, 13, 4, [1, 1, 1, 4, 3445]),
(889961661215685829, 2, 2, [1, 1, 1, 1, 3, 3, 4, 99, 2961]),
(899257265133775399, 6, 1, [1, 1, 1, 3573]),
(904190595521862071, 11, 1, [2, 3625]),
(909456847814334401, 3, 6, [2, 2, 3, 3, 3, 42, 1171, 1633]),
(1001824213179162649, 7, 3, [1, 4, 266, 1553, 2343]),
(1108909272297846233, 3, 3, [22, 27, 57, 3077]),
(1155028772808719239, 3, 1, [1, 1385, 3262]),
(1205613298780979447, 5, 1, [16, 3563]),
(1211044529277803261, 2, 2, [2, 3618]),
(1229729239507849757, 2, 2, [5, 7, 35, 179, 827, 1866]),
(1245576402371959291, 2, 1, [1, 1, 2, 7, 49, 97, 599, 1941]),
(1273316896028212631, 7, 1, [2, 3, 13, 3477]),
(1355144272461395641, 29, 3, [1, 1, 1, 2, 3, 10, 986, 2694]),
(1413306107269966267, 2, 1, [1, 3, 3599]),
(1547355341777494553, 3, 3, [9, 22, 212, 1475, 1804]),
(1550154563798185907, 2, 1, [4, 197, 1067, 2871]),
(1604033620586801161, 11, 3, [1, 2, 2396, 2776]),
(1730583185128108939, 2, 1, [1, 1, 1, 4, 4, 989, 2981])
],
#[
(1778545123615054621, 6, 2, [1, 1, 2, 3, 6, 139, 397, 2487]),
(1887439050468869713, 5, 4, [1, 13, 17, 3333]),
(1903097035429481009, 3, 4, [5, 223, 3307]),
(2286922326367213333, 6, 2, [1, 1, 3, 59, 512, 2940]),
(2459716746919477501, 2, 2, [1, 2, 2, 2, 2, 3, 5, 33, 3028]),
(2470052712988195273, 5, 3, [1, 1, 3, 3546]),
(2493674270754063203, 2, 1, [5, 3626]),
(2553743707901843027, 2, 1, [21, 281, 527, 2862]),
(2802204291103029121, 23, 7, [1, 2, 3, 4, 37, 3115]),
(2860317244590228587, 2, 1, [26, 155, 347, 1074, 1630]),
(3019023459442177661, 2, 2, [2, 4, 32, 3423]),
(3045582503408223733, 2, 2, [1, 9, 279, 3292]),
(3522086916583313567, 5, 1, [22, 107, 3379]),
(3602372010909260861, 2, 2, [2, 14, 1313, 1400, 1872]),
(3826653217902517973, 2, 2, [7, 3611]),
(4600715686162128721, 7, 4, [1, 1, 2, 4, 4, 2068, 2436]),
(5059342129315451977, 15, 3, [1, 1, 953, 3286]),
(5079304643216687969, 3, 5, [3, 3, 12, 12, 1459, 2383]),
(5166678817877124203, 2, 1, [23, 24, 37, 3247]),
(5653224429079865069, 2, 2, [3691]),
(5819209732454858843, 2, 1, [2467, 3105]),
(6582151087844246659, 17, 1, [1, 1, 17, 37, 1755, 2586]),
(6906331416193904213, 2, 2, [3, 3652]),
(7345219640942363023, 3, 1, [1, 1, 1, 2619, 2810]),
(7618260221487077299, 2, 1, [1, 6, 7, 3540]),
(8124604717965111529, 7, 3, [1, 7, 10, 23, 897, 2734]),
(10441181976814114511, 13, 1, [2, 192, 1372, 2974]),
(11511629982961114121, 7, 3, [2, 1365, 3282]),
(12740918206024367599, 3, 1, [1, 68, 3553]),
(12842058701837328101, 3, 2, [2, 2, 114, 3450]),
(13056485624163228691, 10, 1, [1, 1, 2, 45, 2427, 2480]),
(14295232962155880781, 13, 2, [1, 2, 88, 3487]),
(15534809877500475421, 2, 2, [1, 2, 25, 3531]),
(19183063357199919649, 7, 5, [1, 2397, 2972]),
(21363981507860375753, 6, 3, [7, 1004, 1191, 2642]),
(21508701643613812853, 2, 2, [3, 7, 16, 2316, 2539]),
(21818285102651712061, 6, 2, [1, 2, 472, 3422]),
(25297043688681409189, 6, 2, [1, 1, 11, 3576]),
(25624086211087345243, 2, 1, [1, 1, 1, 2300, 3061]),
(26130131277969250813, 6, 2, [1, 3, 3, 8, 10, 238, 1194, 1930]),
(26837241260899651321, 7, 3, [1, 2, 6, 3570]),
(31551059838933102103, 5, 1, [1, 1424, 3394]),
(32693503734219954337, 11, 5, [1, 2320, 3035]),
(32785719659723694619, 3, 1, [1, 1, 8, 56, 3458]),
(34563155350221618511, 6, 1, [1, 2, 5, 6, 107, 3316]),
(37007700327977836913, 3, 4, [3, 5, 13, 1938, 2756]),
(37973612258438259769, 13, 3, [1, 13, 38, 46, 1816, 2048]),
(44576386385411532721, 14, 4, [1, 2, 94, 675, 1525, 1718])
],
#[
(48334513496622983051, 2, 1, [2, 2, 1893, 3231]),
(52562408416444366679, 7, 1, [3, 164, 3539]),
(53130566763791958299, 2, 1, [4, 4, 5, 3574]),
(58166619832458949837, 2, 2, [1, 117, 1022, 1425, 2143]),
(58305038101010727619, 2, 1, [1, 27, 39, 108, 781, 2573]),
(58523123221688392679, 11, 1, [21, 1965, 3164]),
(59492423433627277111, 6, 1, [1, 1, 2, 39, 2149, 2813]),
(64613577662440706821, 7, 2, [1, 2, 7, 22, 52, 477, 2782]),
(68607669791016399991, 15, 1, [1, 2, 3699]),
(68795069664507129341, 2, 2, [2, 6, 61, 1157, 3013]),
(74368098818494348577, 3, 5, [7, 8, 167, 3298]),
(74535675530760254357, 2, 2, [3, 3, 3, 5, 1602, 3015]),
(87195206108001834793, 7, 3, [1, 1, 3686]),
(87718215253269607499, 2, 1, [9, 10, 824, 3288]),
(90130760102421063383, 7, 1, [3, 24, 121, 1238, 2869]),
(101633411450323937033, 5, 3, [17, 3649]),
(122475566879514463913, 3, 3, [4, 1251, 3368]),
(124444606831332906887, 5, 1, [2805, 3088]),
(128507691011057792891, 2, 1, [2, 10, 2679, 2846]),
(132692764134275843389, 2, 2, [1, 4, 6, 362, 3356]),
(143715885159696840787, 2, 1, [1, 12, 3669]),
(152232436376690834903, 5, 1, [875, 1449, 3068]),
(154907695140797990849, 3, 6, [7, 48, 84, 691, 2639]),
(162715052426691233701, 6, 2, [1, 1, 2, 2, 3, 4, 2233, 2721]),
(172827552198815888791, 6, 1, [1, 2, 5, 5, 13, 1905, 2809]),
(193390361560401089477, 2, 2, [3, 3, 57, 61, 1144, 2710]),
(205780214572574499743, 5, 1, [12, 12, 3619]),
(239976686263858506551, 7, 1, [2, 2, 3, 6, 48, 55, 310, 2703]),
(240031591394168814433, 11, 5, [1, 67, 2412, 2714]),
(263235486450437228201, 15, 3, [2, 2, 4, 13, 3533]),
(270517282337362178429, 2, 2, [6, 19, 3614]),
(289449128681352719153, 3, 4, [262, 1088, 3174]),
(299541552154912341601, 7, 5, [1, 2, 2, 1906, 3133]),
(316748441504963426873, 3, 3, [7, 25, 3578]),
(339708892905936880499, 2, 1, [1697, 2042, 2700]),
(344120456368919234899, 2, 1, [1, 1, 13, 21, 1108, 3137]),
(380619407085896201801, 3, 3, [2, 2, 3698]),
(405810649037590419811, 2, 1, [1, 2, 4, 3687]),
(413725287659708276621, 2, 2, [2, 13, 2517, 2968]),
(440670443623687062847, 6, 1, [1, 1, 6, 48, 53, 72, 3091]),
(455563701886854491267, 2, 1, [3, 12, 1951, 3197]),
(485704102682442915241, 17, 3, [1, 2, 16, 97, 3435]),
(530771056537103373557, 2, 2, [3763]),
(551455422918262989899, 2, 1, [24, 30, 3585]),
(575146992258432415901, 2, 2, [2, 2, 5, 13, 33, 224, 1578, 1680]),
(633496883009926853747, 2, 1, [3777]),
(735609001248737803267, 2, 1, [1, 263, 2430, 2891]),
(998856913971225213901, 6, 2, [1, 1, 1, 2, 2, 365, 1846, 2667])
],
#[
(1011773696310737182967, 5, 1, [4, 5, 5, 314, 3433]),
(1038891585945814650631, 7, 1, [1, 1, 2, 3, 3, 12, 136, 2061, 2145]),
(1068567390230179398071, 7, 1, [2, 1259, 3526]),
(1240030497809541576781, 2, 2, [1, 1, 2, 1855, 3322]),
(1261549391703510455339, 2, 1, [5, 7, 3703]),
(1312315694449748688331, 2, 1, [1, 1, 1, 2, 940, 1218, 2935]),
(1559077913401900612373, 2, 2, [27, 1390, 3387]),
(1622104896685486792021, 6, 2, [1, 2, 5, 2280, 3151]),
(2047676978710884689089, 7, 6, [1, 30, 46, 84, 795, 2572]),
(2056008495713304274609, 7, 4, [1, 173, 1039, 1783, 2164]),
(2113337413355334689179, 2, 1, [1, 1, 6, 3718]),
(2243302829315414373341, 3, 2, [2, 8, 277, 325, 1740, 2132]),
(2462323616896365725039, 11, 1, [237, 3677]),
(2541798698529124387201, 22, 7, [1, 2, 2, 637, 1513, 2689]),
(2697297562583109238117, 2, 2, [1, 3, 5, 3701]),
(3111525522659076045433, 5, 3, [1, 3, 5, 1092, 1881, 2551]),
(3481124520164441730211, 13, 1, [1, 1, 1, 2, 14, 1745, 3198]),
(3570677866897550288203, 2, 1, [1, 15, 20, 3642]),
(3857845357180341406403, 2, 1, [46, 2743, 3014]),
(4008706611433319119433, 3, 3, [68, 1172, 3383]),
(4046322895447485867367, 3, 1, [1, 28, 67, 82, 3386]),
(5747338499820296170481, 3, 4, [2, 5, 19, 2686, 2693]),
(5754883603128121096339, 3, 1, [1, 4, 3756]),
(6093261107161270221911, 7, 1, [2, 6, 547, 1292, 3120]),
(6179165805949601945287, 11, 1, [1, 1446, 3560]),
(7440182986857249460687, 3, 1, [1, 3795]),
(7497182681291140146079, 6, 1, [1, 3, 3, 4, 6, 3638]),
(7642530702770043710321, 3, 4, [2, 32, 3673]),
(7851027307722624763151, 21, 1, [2, 2, 3, 6, 32, 149, 1690, 2500]),
(8094189570485897463737, 3, 3, [3792]),
(8198241112969626815581, 10, 2, [1, 2, 4, 6, 417, 814, 1207, 1793]),
(8205040518050766368809, 7, 3, [1, 1, 14, 88, 3549]),
(8237123176890810696379, 2, 1, [1, 29, 29, 64, 3466]),
(8459776578464968677001, 19, 3, [1, 2, 2, 2, 458, 3498]),
(8761921787814220115543, 5, 1, [31, 67, 657, 1317, 2661]),
(8871726015923707071209, 3, 3, [15, 2717, 3074]),
(9027110169772242694759, 3, 1, [1, 1, 1, 6, 6, 3668]),
(9328497821713156977797, 2, 2, [2367, 3441]),
(10102510520695756079381, 2, 2, [2, 6, 7, 1248, 2056, 2372]),
(10697879185134832505651, 2, 1, [2, 2, 4, 1453, 1617, 2789]),
(11600321878916922053491, 3, 1, [1, 2, 3, 7, 1661, 1738, 2479]),
(12819112747383653095727, 10, 1, [4, 4, 2630, 3173]),
(13012873776055827785521, 26, 4, [1, 1, 1, 2, 9, 2657, 2811]),
(13556977855916656965737, 3, 3, [68, 94, 3561]),
(14008364639128540436401, 17, 4, [1, 1, 2, 2, 13, 17, 1773, 2904]),
(16650328910366149531471, 7, 1, [1, 1, 2, 3, 3, 3, 26, 245, 614, 668, 1353]),
(21441970593484574539001, 6, 3, [2, 2, 2, 3, 3, 3, 20, 644, 1434, 1974]),
(21783999170235219053011, 2, 1, [1, 2, 3, 10, 2135, 3219])
],
#[
(21969221490142420343959, 3, 1, [1, 1, 1, 1, 1679, 3486]),
(22500358133965991972941, 2, 2, [1, 2, 5, 9, 90, 3528]),
(23320317172851318360001, 22, 6, [1, 2, 2, 2, 2, 5, 6, 17, 64, 814, 2161]),
(26941244373060650224561, 11, 4, [1, 1, 1, 2, 22, 524, 3376]),
(28958731199369922556901, 2, 2, [2, 2, 3, 14, 103, 537, 3167]),
(30970420211207224741561, 23, 3, [1, 2, 3, 12, 3679]),
(33926661157694104397239, 3, 1, [1, 13, 24, 60, 189, 1870, 2234]),
(44565440053896586329313, 5, 5, [1, 8, 19, 98, 349, 1414, 2083]),
(49757555575627136837459, 2, 1, [14, 184, 3666]),
(50467368787595445854041, 7, 3, [1, 2, 31, 120, 2112, 2854]),
(51204738027593108331001, 7, 3, [1, 1, 1, 2, 2, 2, 7, 993, 1836, 2279]),
(52310299610287350019771, 2, 1, [1, 2, 337, 1485, 2026, 2142]),
(52504233553490499892087, 3, 1, [1, 6, 86, 397, 1457, 2900]),
(53345671490722200466369, 7, 6, [1, 10, 43, 2587, 2747]),
(60352705318340716267577, 3, 3, [7, 61, 3690]),
(63785116081353654247759, 3, 1, [1, 8, 49, 1776, 3293]),
(66210564513383379688129, 19, 6, [1, 17, 3715]),
(70213379678182367986969, 23, 3, [1, 1, 3, 375, 3613]),
(71225159567951317923809, 3, 5, [4, 4, 1875, 3365]),
(71865209585686170251971, 3, 1, [1, 1, 1, 1, 1, 2, 1538, 2318, 2384]),
(75649382555448580095589, 6, 2, [1, 3, 7, 33, 1743, 3213]),
(81793240214990496718441, 7, 3, [1, 2, 2225, 3431]),
(86820713331492722700583, 3, 1, [1, 1, 80, 3723]),
(91029014606406186465761, 3, 5, [2, 4, 2509, 3226]),
(91898339078785640284823, 5, 1, [8, 2652, 3321]),
(100894073362387242965129, 3, 3, [17, 40, 3684]),
(101292809584575111553387, 2, 1, [1, 1, 3, 2266, 3424]),
(102651353523520067851969, 7, 6, [1, 10, 219, 1923, 2982]),
(114146443381642813620263, 5, 1, [3, 1085, 3656]),
(147424324514689214457659, 2, 1, [9, 3805]),
(164212389956124490221629, 2, 2, [6, 2850, 3235]),
(166920494470009031381527, 3, 1, [1, 1, 1, 1, 5, 11, 16, 2407, 2860]),
(179763436784239734042181, 2, 2, [1, 1, 2, 7, 3745]),
(183276094190104631834639, 11, 1, [5, 6, 6, 20, 2505, 2943]),
(210016934213961999568349, 2, 2, [3852]),
(216343938836040174051551, 7, 1, [2, 2, 3, 112, 3682]),
(221746234901611997486023, 3, 1, [1, 11, 3791]),
(231669654363683130095909, 2, 2, [4, 23, 210, 3607]),
(283373540544273087580351, 6, 1, [1, 2, 2, 3, 1242, 3551]),
(288231038713838413442281, 13, 3, [1, 2, 19, 31, 3653]),
(306154679451801901927841, 3, 5, [2, 34, 3725]),
(308942475257273345172721, 19, 4, [1, 1, 2, 3, 1360, 2263, 2598]),
(309828362361188845069741, 2, 2, [1, 2, 5, 7, 1861, 2041, 2392]),
(374904297135400486961653, 5, 2, [1, 8, 2879, 3189]),
(381759340146060524296339, 2, 1, [1, 1, 2687, 3410]),
(406519409035123635214739, 2, 1, [7, 3831]),
(447298617719114285037649, 11, 4, [1, 3, 21, 161, 239, 3323]),
(464342939059385955405569, 3, 8, [36, 37, 2245, 2973])
],
#[
(486307761332920261532701, 6, 2, [1, 2, 2, 3, 22, 717, 3463]),
(489346511141264975761501, 22, 2, [1, 1, 2, 2, 2, 3, 3728]),
(527040652281207153657049, 7, 3, [1, 1, 1, 5, 2494, 3297]),
(599659003321309822423087, 3, 1, [1, 1, 15, 1735, 3522]),
(604088623657497125653141, 2, 2, [1, 2, 18, 1476, 1954, 2814]),
(648382297286725527023681, 3, 6, [2, 3, 5, 27, 35, 209, 3222]),
(717433171088016374418821, 2, 2, [2, 27, 59, 2808, 2824]),
(719642593595755025651999, 11, 1, [3125, 3266]),
(879176180661083853325639, 11, 1, [1, 3, 6, 8, 12, 2634, 2954]),
(1008705608532496644486643, 5, 1, [1, 1, 6, 908, 2374, 2988]),
(1354224218968567573270561, 17, 5, [1, 1, 2, 3, 2866, 3089]),
(1364044992773803300034401, 13, 5, [1, 2, 2, 22, 1264, 3436]),
(1403075631037355050520411, 22, 1, [2, 518, 3737]),
(1431185706701868962383741, 7, 2, [1, 1, 2, 9, 22, 337, 2340, 2609]),
(1503555624642039390353881, 17, 3, [1, 1, 2, 5, 60, 775, 3428]),
(1663894157453278840684103, 5, 1, [10, 21, 3778]),
(2047572230657338751575051, 13, 1, [1, 1, 2, 2, 16, 47, 3658]),
(2064327693688750074571009, 19, 8, [1, 1, 4, 6, 2332, 3180]),
(2139394584139459943679233, 3, 8, [42, 1430, 3479]),
(2223025279839188798137561, 13, 3, [1, 1, 1, 2, 4, 7, 1143, 3457]),
(2264119771018998551404667, 2, 1, [746, 2722, 3166]),
(2534828605870196239481863, 6, 1, [1, 1, 1, 45, 1376, 2307, 2691]),
(2645746363545990618825781, 6, 2, [1, 2, 4, 3811]),
(2724238005438395112821507, 2, 1, [4, 4, 3037, 3171]),
(3028704600213534236926361, 3, 3, [2, 4, 5, 2177, 3432]),
(4029666108840585686296627, 11, 1, [1, 4, 22, 3790]),
(4785671732010190262847253, 5, 2, [1, 1, 1, 1, 3006, 3204]),
(5634290871371632525463857, 5, 4, [1, 3, 2123, 2249, 2786]),
(5909264417525357969629651, 2, 1, [1, 1, 1, 2, 2, 1744, 3568]),
(6019022585035590658668001, 23, 5, [1, 1, 2, 2, 2, 3, 3, 2577, 3050]),
(6509387183417404924784917, 14, 2, [1, 3, 4, 931, 1792, 3210]),
(7045866936126685853722787, 2, 1, [258, 3802]),
(8221627600756178198851253, 2, 2, [384, 641, 2564, 2841]),
(9680647790568589086355559, 11, 1, [3, 5, 7, 2975, 3154]),
(9867165115635267180926131, 2, 1, [1, 1, 1, 2, 4, 1509, 3587]),
(11735415506748076408140121, 34, 3, [1, 1, 1, 2, 3, 7, 144, 234, 565, 1258, 1659]),
(12331512430205535516641371, 2, 1, [1, 2, 3, 3, 11, 1762, 3492]),
(13139700116898999203751361, 29, 6, [1, 2, 5, 6, 8, 679, 1903, 2738]),
(13338151679035132788825367, 3, 1, [1, 3907]),
(13585095374919980427914311, 11, 1, [1, 1, 1, 2, 4, 39, 1104, 2206, 2645]),
(14551915228363037109375001, 11, 3, [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 10, 144, 565]),
(14666925777557132210931017, 3, 3, [3, 6, 16, 16, 1483, 3378]),
(15419642258648218869942299, 2, 1, [39, 3847]),
(16711449148651875290388101, 2, 2, [2, 2, 3, 4, 128, 2408, 3129]),
(17499733663152976533452519, 14, 1, [3, 5, 16, 27, 145, 716, 987, 2600]),
(20734451538748864550741117, 2, 2, [40, 3844]),
(20881217839685862461714213, 2, 2, [3, 255, 3784]),
(22741731486976105825919839, 6, 1, [1, 1, 1, 1, 3, 8, 17, 1685, 3391])
],
#[
(23653200983830003298459393, 3, 8, [86, 3770]),
(24625444126052524088217281, 3, 6, [2, 17, 3796]),
(37399095525167136010188229, 2, 2, [1, 12, 21, 31, 35, 2420, 2877]),
(38694608964466175143901957, 2, 2, [6, 17, 3829]),
(43347650492220877561107611, 2, 1, [2, 15, 48, 1090, 3569]),
(43955934961951833386625799, 3, 1, [1, 13, 13, 861, 2402, 2998]),
(46328088039642767080910573, 2, 2, [3, 3, 4, 14, 2874, 3145]),
(51349797354047205216257689, 7, 3, [1, 13, 3848]),
(51764931478225580145049663, 6, 1, [1, 4, 5, 11, 570, 2628, 2876]),
(61562630761411218787053569, 3, 12, [14, 32, 1186, 2262, 2265]),
(83780508459849479092113647, 5, 1, [90, 1781, 3648]),
(85725237432926769781584361, 14, 3, [1, 2, 4, 85, 113, 1675, 3209]),
(86336058161143199543775877, 6, 2, [1, 1, 7, 1693, 3664]),
(88040095945103834627376781, 6, 2, [1, 1, 1, 2, 22, 493, 983, 3362]),
(88957588316686547560127731, 2, 1, [1, 1, 2, 22, 46, 61, 3647]),
(112975028155639624182504017, 3, 4, [3, 3897]),
(115878974164753927617074729, 3, 3, [4, 5, 3866]),
(118645446423083266580655001, 26, 3, [1, 2, 2, 2, 2, 75, 902, 1116, 1462, 1754]),
(119420927338997105172907663, 5, 1, [1, 10, 26, 33, 2512, 3218]),
(128041949543544445855275737, 3, 3, [7, 9, 91, 2754, 3113]),
(128338427949683383916242111, 3, 1, [1, 1, 2, 4, 52, 68, 3693]),
(131872274978634754198635541, 2, 2, [1, 2, 6, 2852, 3408]),
(140194179307171898833699259, 2, 1, [4, 17, 1733, 2425, 2986]),
(207059725912902320580198653, 2, 2, [3944]),
(228608875753303530596170511, 7, 1, [2, 4, 2261, 3655]),
(275703112403686298889059351, 11, 1, [2, 2, 19, 353, 2787, 3049]),
(316597756209402675228632857, 10, 3, [1, 1, 1, 8, 182, 3748]),
(343394891405683514842468393, 5, 3, [1, 1, 2545, 3621]),
(365768958138830132247316799, 7, 1, [16, 2643, 3575]),
(381243587387219761005813527, 10, 1, [11, 1532, 2576, 3176]),
(406875383561091922623241829, 2, 2, [43, 3890]),
(420610743056505018221215111, 3, 1, [1, 1, 2, 4, 8, 9, 9, 66, 1307, 3223]),
(514845603025661988644048801, 6, 5, [2, 2, 3, 12, 635, 3657]),
(524904404416996492710089663, 5, 1, [47, 3051, 3369]),
(539344757336151926206665601, 19, 7, [1, 2, 2, 2102, 3580]),
(544642068018358837807085521, 38, 4, [1, 1, 2, 4, 5, 3069, 3107]),
(638034496900930046958195503, 5, 1, [11, 2985, 3495]),
(657662589366130260200486879, 7, 1, [9, 14, 55, 99, 2495, 3058]),
(701574294410202309333764291, 6, 1, [2, 23, 1581, 2855, 2880]),
(703013174851017627235868773, 2, 2, [1, 1501, 2213, 3411]),
(715560993113581787837326861, 2, 2, [1, 2, 4, 11, 28, 1314, 3543]),
(772557938155429260697128053, 2, 2, [20, 3910]),
(804290207062011984559453639, 3, 1, [1, 15, 21, 1672, 3632]),
(818704601618710872093139277, 2, 2, [4, 4, 23, 88, 142, 3610]),
(864203844381482464122519761, 3, 4, [2, 3, 34, 2761, 3342]),
(873638828956837456123727407, 3, 1, [1, 13, 23, 23, 78, 139, 3511]),
(889988147002015336570560929, 3, 5, [5, 3906]),
(972580183099746430196078951, 13, 1, [2, 2, 2457, 2795, 2796])
],
#[
(1004253781701742726155160961, 11, 7, [2, 2293, 2580, 2863]),
(1111874112951426409941853753, 10, 3, [1, 3942]),
(1125905487957420265169315369, 3, 3, [136, 1119, 2827, 2913]),
(1129448349501082362870332521, 11, 3, [1, 2, 8, 88, 2728, 3258]),
(1323972148628124179677073869, 17, 2, [1, 3, 3, 21, 27, 166, 3654]),
(3382690137338497738868366431, 3, 1, [1, 2, 2020, 2818, 3080]),
(3434487311396589821473854121, 31, 3, [1, 2, 25, 3878]),
(4245452950813116464742259669, 2, 2, [1, 36, 1580, 2351, 3206]),
(4978655062910170670969991331, 3, 1, [1, 2, 3, 9, 25, 3821]),
(5595332415665600762637106451, 6, 1, [2, 2, 52, 3887]),
(5886385557127588787895142453, 2, 2, [1, 1, 3, 264, 3835]),
(6789441546024769741462601111, 13, 1, [2, 7, 33, 1254, 3714]),
(6991534583743240427638484551, 3, 1, [1, 2, 2, 140, 2092, 3586]),
(9080418348371887359375390001, 23, 4, [1, 2, 2, 2, 2, 4, 5, 12, 19, 52, 97, 740, 2762]),
(9595155323042474707362160037, 2, 2, [9, 189, 3859]),
(10910444855403996246103496881, 17, 4, [1, 2, 4, 5, 19, 297, 1417, 3358]),
(11190664831331201525274212903, 5, 1, [3993]),
(12094715786677995586454978647, 3, 1, [1, 3, 14, 23, 24, 479, 3646]),
(16831369699997499687405534401, 6, 6, [2, 2, 3, 4, 21, 48, 3720]),
(21654472202540732126905077281, 3, 5, [2, 7, 7, 3883]),
(24687045214139234043375683501, 2, 2, [2, 2, 2, 19, 1197, 1334, 1707, 2785]),
(25703365361608909110896940589, 6, 2, [1, 8, 17, 49, 1272, 3635]),
(29124610068964363798571280347, 2, 1, [5, 6, 9, 1065, 3757]),
(40521230166669354799778701511, 13, 1, [2, 4, 80, 3896]),
(43392041566459482542679480541, 6, 2, [1, 2, 14, 437, 1302, 3622]),
(46960114984715355371057209459, 2, 1, [1, 507, 566, 1147, 3562]),
(47967967597997151865504000127, 5, 1, [45, 329, 2217, 3559]),
(59117897713198738371603984809, 3, 3, [26, 2114, 3733]),
(67026818532540416819809146911, 13, 1, [2, 6, 36, 52, 955, 1387, 1627, 2471]),
(72172091398960890749115543781, 2, 2, [1, 1, 2, 15, 22, 244, 3747]),
(86047082949427536089202802741, 14, 2, [1, 1, 2, 5, 874, 3806]),
(96132956782643741951225664001, 14, 9, [1, 2, 2, 2, 4, 5, 8, 3765]),
(101367829967676409195407966079, 14, 1, [1, 1, 1, 1, 3, 3, 4, 11, 83, 2688, 3156]),
(172974812463239310024750410929, 21, 4, [1, 5, 5, 10, 26, 102, 674, 2346, 2611]),
(194516036619949286039215790201, 3, 3, [2, 2, 3983]),
(203906616815994386234329833781, 11, 2, [1, 2, 3, 3, 551, 2909, 3277]),
(227376585863531112677002031251, 2, 1, [1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 9, 10, 13, 30, 74, 86, 682, 1814]),
(234178449892046283162230181263, 5, 1, [19, 148, 1201, 2783, 3083]),
(235455422285103551515805698121, 3, 3, [2, 3994]),
(239701757320911389817996792709, 2, 2, [1, 20, 1695, 2506, 3350]),
(249860705081655512451386038403, 2, 1, [4, 5, 3981]),
(290330607697926076312054094833, 13, 4, [1, 11, 37, 58, 629, 3667]),
(340863370420651571324835367261, 10, 2, [1, 2, 5, 16, 103, 167, 3726]),
(350478420447443542826037689173, 2, 2, [1, 13, 1410, 3817]),
(469468114999837060105009915987, 2, 1, [1, 1601, 1729, 3683]),
(483593153887747265029536907421, 2, 2, [2, 13, 25, 871, 3782]),
(594351634952961058684364186419, 2, 1, [1, 1, 1128, 3001, 3396]),
(900805031909453422706588075681, 3, 5, [2, 3, 3978])
],
#[
(1068069747812156898608019272023, 3, 1, [1, 1, 1, 10, 3972]),
(1248228732195063112609361470351, 3, 1, [1, 2, 2, 3, 18, 33, 1709, 3661]),
(1476723231934366547296339034741, 3, 2, [2, 4, 13, 2647, 3678]),
(1824183062986932732124785502921, 13, 3, [1, 2, 809, 866, 3759]),
(2066067271380136212224701233463, 3, 1, [1, 1, 1, 1, 300, 2315, 2637, 2908]),
(2213895710934906295050485076049, 19, 4, [1, 4, 82, 1012, 2253, 3399]),
(2560787702841639767474730913969, 13, 4, [1, 10, 22, 3933]),
(2739177855667309845605995807633, 10, 4, [1, 1, 7, 533, 1208, 3712]),
(3501862562673208135839453636853, 2, 2, [1, 1, 1, 1614, 3869]),
(4883058286038311114713450041629, 2, 2, [6, 16, 198, 3045, 3366]),
(5465713352000770660547109750601, 11, 3, [1, 2, 2, 8, 18, 23, 571, 2341, 3220]),
(5832474690386022428273180864659, 7, 1, [1, 4, 12, 12, 3285, 3332]),
(7957141013471106527440814723329, 13, 8, [1, 1, 3, 51, 3905]),
(8787992574381182027153295469661, 2, 2, [2, 4, 13, 3224, 3502]),
(10542860129031340640624523457499, 2, 1, [119, 449, 3908]),
(10610184984997700217366052688291, 2, 1, [2, 57, 81, 2831, 3554]),
(12782608806332682618893768540957, 2, 2, [8, 3373, 3544]),
(13148832195720299503896018648521, 3, 3, [2, 3, 4009]),
(19175675206152077061206122104001, 19, 6, [1, 2, 2, 2, 6, 87, 236, 3752]),
(19437777374436720877744652604191, 13, 1, [2, 9, 4012]),
(21085720258062681281249046914999, 13, 1, [4046]),
(23296571833941039118079506609079, 7, 1, [52, 105, 1524, 2008, 3470]),
(27430239803369083066006288929529, 13, 3, [1, 24, 2390, 2820, 3187]),
(28870194250662203210437116612769, 7, 5, [1, 9, 106, 3141, 3417]),
(38050874253480876765240417096737, 3, 5, [18, 32, 484, 1336, 2716, 2832]),
(49970061516036179615325895945741, 19, 2, [1, 2, 3, 4, 14, 1864, 2733, 3205]),
(56373078952722628530598981268453, 2, 2, [3, 4, 5, 12, 3963]),
(63694639576378808274496157728103, 5, 1, [179, 469, 766, 1104, 1393, 3165]),
(67453888113427805316462991886411, 2, 1, [2, 15, 1088, 1854, 3719]),
(69369826426548340221173475665827, 5, 1, [1, 25, 57, 1940, 3781]),
(102556399583828574447011133455059, 2, 1, [1, 10, 37, 3989]),
(127322219819972402608392632259493, 2, 2, [1, 4047]),
(143548629440657821973956748847577, 5, 3, [1, 15, 192, 2452, 3710]),
(174583335852767865379025002452121, 13, 3, [1, 1, 2, 10, 2617, 3760]),
(177635683940025046467781066894531, 3, 1, [1, 2, 14, 732, 3168, 3385]),
(191975512798309556522192051165603, 2, 1, [293, 1124, 1904, 3697]),
(207397477020335188941809898326647, 3, 1, [1, 3, 2558, 3008, 3281]),
(236419892853700126919767791480523, 2, 1, [1, 1, 10, 13, 15, 88, 2109, 3639]),
(267859557529209897722406319386619, 2, 1, [1, 1, 3, 4, 2969, 3729]),
(309171328203342302189830935741143, 5, 1, [15, 317, 3988]),
(390782013307800251066691186198791, 19, 1, [2, 7, 248, 2582, 2613, 3114]),
(431947226814793053965448991778881, 17, 6, [1, 1, 2, 3, 9, 11, 14, 3002, 3363]),
(670400213694517329795301705114571, 2, 1, [2, 682, 2113, 3807]),
(798134988394850122586201262390451, 2, 1, [1, 1, 2, 2, 128, 1168, 3856]),
(870995445124919312059529908179323, 2, 1, [25, 2360, 3076, 3296]),
(1054929344030207429836604785995221, 2, 2, [2, 52, 400, 3101, 3500]),
(1337492267798771290805647773422077, 5, 2, [1, 1, 42, 4018]),
(1445773108284439179730181518720883, 2, 1, [23, 24, 3144, 3662])
],
#[
(2158365113981511371558358567665231, 11, 1, [2, 4, 9, 3462, 3527]),
(2313892020759080775068891081008457, 3, 3, [767, 4006]),
(2843809592323334251225153490677489, 11, 4, [1, 14, 30, 35, 73, 89, 3780]),
(3179610795566616049227976098726121, 19, 3, [1, 2, 12, 610, 2493, 3706]),
(3606111178858471338888136017414401, 3, 8, [2, 2, 3, 87, 88, 2947, 3389]),
(4586605887769406257148888900423581, 14, 2, [1, 1, 1, 1, 2, 4, 8, 4000]),
(5179165777805769290827677965763803, 2, 1, [853, 2960, 3731]),
(6264826343527027047964986594326671, 26, 1, [1, 1, 2, 16, 20, 3098, 3650]),
(7893098919128230553573125303652021, 2, 2, [2, 4, 33, 52, 2519, 3732]),
(8616314452100494153901371725720169, 11, 3, [1, 1, 1, 1, 1, 1, 1, 5, 6, 36, 328, 3816]),
(10081392432072125477404185330039079, 3, 1, [1, 4, 54, 4030]),
(11419697846380955982026777206637491, 2, 1, [1, 1, 1, 1, 2, 1534, 1856, 3764]),
(15994146485373751289418997754783021, 2, 2, [2, 3, 5, 4045]),
(23480835068319558820315540345862729, 3, 3, [35, 4051]),
(24488210552305920338883465583772783, 5, 1, [45, 3302, 3722]),
(32179210257336831830174481845499409, 7, 4, [1, 4074]),
(35289567201398730313985613869234419, 2, 1, [1, 1, 18, 171, 2388, 3799]),
(37105023410139917771726840759988997, 2, 2, [1, 1392, 2311, 3808]),
(38153404534601587121645411616204851, 2, 1, [2, 2, 4, 4061]),
(39546955636451768643571562540114219, 2, 1, [26, 4067]),
(70219386446177751687956127092673919, 3, 1, [1, 308, 3012, 3775]),
(83401839008933340130657770875911981, 2, 2, [1, 2, 14, 2835, 3840]),
(92757923249442703145312616943985191, 3, 1, [1, 2, 3, 7, 13, 963, 3217, 3372]),
(111411272183409431105556837160866049, 17, 8, [1, 12, 15, 38, 2885, 3640]),
(121949664589584488031947458631250949, 2, 2, [1, 1, 5, 8, 11, 1777, 3895]),
(129630729521661193401754983191465297, 3, 4, [510, 1018, 3946]),
(144115393066310961947385445876092809, 3, 3, [4, 30, 46, 58, 2672, 3680]),
(249573426944146284704352710315893441, 19, 6, [1, 2, 4, 12, 21, 93, 230, 3830]),
(269141556602362133217692348616432251, 2, 1, [2, 2, 2, 9, 187, 2959, 3708]),
(330989710459432356291948292484492339, 2, 1, [5, 13, 91, 2595, 2893, 3251]),
(352360615765211055367920478664197157, 2, 2, [3, 2483, 3964]),
(376909369155066379919582224252183771, 2, 1, [1, 1, 1, 2, 3, 5, 67, 2712, 3761]),
(486094240953215925972763680574911509, 2, 2, [12, 755, 1037, 3926]),
(621549695012207128482384878539165307, 2, 1, [15, 1433, 2807, 3750]),
(784646826705980283039372085276899721, 11, 3, [1, 1, 1, 1, 2, 5, 5, 121, 189, 514, 1751, 2409, 2528]),
(788868477693980100643230089490226571, 2, 1, [2, 3, 6, 23, 90, 1275, 2895, 3419]),
(1307725908068360062175859321949057589, 2, 2, [15, 979, 1636, 3899]),
(3092064230753950382478309940494877333, 7, 2, [1, 1, 233, 1564, 3962]),
(3129890246814727420720419358593888931, 12, 1, [1, 1, 2, 3, 3, 3, 4, 4, 5, 2326, 3814]),
(3636537770805280291542712457574207953, 3, 4, [743, 1533, 2414, 2557, 3108]),
(4011366712134698762723279325243498287, 7, 1, [32, 181, 3136, 3754]),
(4310547306518908891715548480424886989, 2, 2, [3, 8, 14, 2683, 3138, 3274]),
(5236191793577226020199483374350559063, 7, 1, [34, 2449, 3975]),
(7165007246557927005725960639103755893, 6, 2, [1, 6, 21, 75, 172, 3986]),
(9519524151770349914726200576714027279, 3, 1, [1, 20, 3121, 3871]),
(14075563135476669013895019180975816431, 7, 1, [2, 3, 3, 31, 58, 133, 310, 2847, 3459]),
(28755482726148606203308083857494812289, 11, 7, [1, 3, 7, 952, 3195, 3609]),
(38128344817775320877883637048180508813, 2, 2, [3, 2219, 4024])
],
#[
(38306388520734516361166168462373942791, 7, 1, [2, 28, 97, 4060]),
(41394288283187082307494742542010337461, 14, 2, [1, 1, 2, 137, 1696, 3984]),
(48889155639652485336037675500887500181, 2, 2, [2, 5, 35, 2184, 3961]),
(74244097395602258857646710053170733601, 13, 5, [1, 2, 2, 4, 11, 3503, 3624]),
(92358800604937937130124908509003639071, 12, 1, [1, 1, 2, 3, 3, 4, 6, 9, 23, 4008]),
(251755028858658462627642052961230751431, 7, 1, [1, 1, 2, 7, 32, 1443, 3284, 3532]),
(272687577095566840536996942600104875321, 11, 3, [1, 2, 12, 12, 1228, 3158, 3629]),
(285963691592722767421088565601855215949, 2, 2, [1, 1, 5, 6, 31, 2423, 2431, 2701, 2856]),
(440014207125588479716550597018792261177, 3, 3, [3064, 3985]),
(488654500355218081336311051543759628081, 17, 4, [1, 1, 2, 3, 9, 86, 982, 3965]),
(893134065430622331883159985777080426121, 3, 3, [2, 5, 7, 2836, 3117, 3488]),
(1092822132265806461035989014934429610237, 11, 2, [1, 3, 19, 32, 4078]),
(1334402673828313149547634216455312875601, 17, 4, [1, 2, 2, 9, 64, 86, 982, 2668, 3616]),
(1525232909614393122492231472253560091011, 15, 1, [1, 1, 2, 164, 667, 1091, 2886, 3597]),
(1647753418789786739069696067323232260321, 6, 5, [2, 3, 2470, 4010]),
(2541462766396986870745222882425433052891, 18, 1, [2, 3, 6, 37, 84, 224, 1624, 3864]),
(4598017717105329942434533025336727160189, 22, 2, [1, 1021, 1247, 4027]),
(4842353108762637270024564964022610459959, 7, 1, [506, 969, 3215, 3738]),
(6327415256622821356871140163278430820181, 6, 2, [1, 2, 7, 800, 1369, 2322, 3788]),
(7752619982267966542535041531665354400879, 6, 1, [1, 3, 3, 5, 8, 17, 4079]),
(9353066485119999732284835819085027408231, 3, 1, [1, 2, 12, 3415, 3862]),
(24554874798220986864643786538129965751201, 6, 5, [2, 2, 3, 7, 1609, 4032]),
(28469118122394754149363284936820623575763, 2, 1, [4, 1657, 4086]),
(29090007107767075239783794592001366542871, 6, 1, [1, 2, 3, 7, 115, 1963, 3998]),
(34093003738978760873178513833633060122693, 5, 2, [1, 4, 129, 4110]),
(35693066910673957365754422453279724246099, 3, 1, [1, 3672, 3826]),
(48401562783814732768820565672067148729471, 13, 1, [2, 4, 4136]),
(49267692478151567463149352167462281159819, 2, 1, [1, 3, 9, 802, 1277, 3354, 3536]),
(64652805489754452426692556927908584329041, 3, 4, [2, 6, 61, 3261, 3857]),
(73264607998188798376620748253610482190769, 11, 4, [1, 1, 5, 7, 20, 2821, 3094, 3465]),
(81219881366008136005681920183873103884197, 2, 2, [5, 299, 2134, 4021]),
(119132304802963249038638582170539223247561, 3, 3, [2, 14, 49, 128, 1382, 1969, 3810]),
(201729070811027930976007420652223887947601, 3, 4, [2, 2, 10, 3025, 3973]),
(208771951788632309319091684496790985222571, 6, 1, [2, 50, 250, 2946, 3919]),
(241809968743395361271697356207512336869457, 10, 4, [1, 186, 2952, 3969]),
(250176727235862117504718715345525839542079, 11, 1, [1, 1, 3, 4, 7, 8, 3518, 3774]),
(304749295934560440129495895227161031694013, 2, 2, [16, 22, 3272, 3916]),
(388917369321230148861862121856409329475801, 11, 3, [1, 2, 2, 9, 53, 3244, 3849]),
(510241095096183757930733363918820917976121, 29, 3, [1, 1, 2, 11, 4128]),
(518296235855705338941070620384184046952751, 11, 1, [1, 1, 2, 2, 2, 16, 24, 26, 4072]),
(666305263236528922424959643161677073370809, 7, 3, [1, 23, 151, 2663, 3320, 3440]),
(845546384685720496659232997759549789673061, 2, 2, [1, 2, 3, 3, 64, 1214, 4052]),
(866045826217429047955512285857200683875803, 7, 1, [1, 19, 167, 505, 1333, 3996]),
(874300184250616439267985523227691404297001, 17, 3, [1, 1, 2, 2, 2, 3, 4, 10, 17, 19, 41, 97, 266, 683, 1794, 3337]),
(935213864500231208652603316429973471246089, 19, 3, [1, 4, 14, 621, 3501, 3727]),
(937938782117311845318745554345005320717861, 2, 2, [1, 1, 2, 3, 5, 39, 4109]),
(1202338040280510524134632541097924516136661, 2, 2, [1, 1, 1, 2, 4, 6, 6, 13, 14, 720, 1647, 3870]),
(1535706186312081240812956734745252466619173, 2, 2, [50, 4142])
],
#[
(2663028332522257422423831182711147675076701, 2, 2, [2, 2, 8, 15, 25, 1670, 2429, 2924, 3308]),
(6024755008503718879637454900799779717810167, 5, 1, [5, 48, 713, 2562, 2763, 3702]),
(6273900335291805649068994195994332577026357, 2, 2, [1, 6, 3523, 3930]),
(7499725436811516481496336603637395782168757, 2, 2, [9, 4156]),
(8717585253517894966154284413195420314854559, 19, 1, [60, 2230, 3052, 3854]),
(12596346743883900884526856670306579779555177, 7, 3, [1, 1, 20, 44, 60, 3142, 3875]),
(18228932887309474259790899570912812180442423, 5, 1, [9, 704, 4127]),
(37638676127832552003989079272330898375453073, 5, 4, [1, 8, 4152]),
(50385386975535603538107426681226319118220709, 2, 2, [4181]),
(51336267539863487576798868866296350032791001, 3, 3, [2, 2, 2, 17, 32, 268, 382, 3489, 3530]),
(54979382784736543746553500480183919330088041, 21, 3, [1, 1, 1, 2, 4, 27, 2138, 2504, 3880]),
(132331554743163541916284364878460504933118649, 13, 3, [1, 1, 13, 78, 2739, 4022]),
(243639010783143748440140172149565434203189171, 2, 1, [1, 2, 15, 2544, 4081]),
(268830737113814345839385803842096816896546779, 2, 1, [1, 1, 109, 1936, 4094]),
(346478306210779383581863264046164758574712357, 2, 2, [2060, 4129]),
(602569870130356340041301189137914099612705691, 3, 1, [1, 2, 12, 16, 128, 3371, 3884]),
(1436003589550079403417985191612889433318011249, 29, 4, [1, 1, 5, 6, 106, 107, 4105]),
(7755891763835050785751466517231492317270851769, 3, 3, [14, 57, 364, 4126]),
(11293772630057337854244300009061892827351888021, 2, 2, [1, 2, 3, 8, 10, 18, 45, 571, 1845, 2341, 2654, 3177]),
(14365640833437852408745701299256005364862514221, 14, 2, [1, 1, 2, 3, 4, 16, 3409, 3960]),
(14906672355013259978963850245312506935603439561, 7, 3, [1, 2, 7, 2464, 2601, 3104, 3583]),
(18607929421228039083223253529869111644362732899, 2, 1, [19, 3306, 3529, 3558]),
(28777599166877704189454473512597567684018827891, 2, 1, [2, 11, 2995, 3595, 3645]),
(46182681539178696747104940403354492237273954441, 17, 3, [1, 2, 3, 4186]),
(49021082644266821349798120409068465258598935977, 3, 3, [1838, 3612, 3874]),
(54928520946880307112306785731407655242899973469, 2, 2, [1, 3, 11, 91, 3405, 3971]),
(75458741165755163938354406143932160485170968091, 2, 1, [2, 4, 8, 83, 689, 930, 3085, 3823]),
(108582484693690711000520531241240892441791924767, 5, 1, [3, 4193]),
(133132985925247870826107995408906787732115039491, 10, 1, [1, 2, 3, 7, 48, 1937, 2816, 3955]),
(214752088491462210591995581828628861192144614553, 3, 3, [3, 3, 4, 8, 10, 2403, 4084]),
(728531297578436877224735528412082373789641771091, 6, 1, [2, 57, 4189]),
(746966736310231309784898470362787834256167309467, 12, 1, [1, 1, 3, 3, 2656, 4121]),
(1098360442691511496324435051973573719721299106911, 12, 1, [1, 2, 3, 3, 864, 3412, 3974]),
(4957529502891211936213026871125325626266180230861, 2, 2, [1, 2, 3, 10, 49, 2591, 2632, 3953]),
(4984167530796197623272835380045340488913712527061, 3, 2, [2, 3, 14, 25, 4179]),
(5954120723086877446689864001520990199500692430959, 3, 1, [1, 1, 3, 5, 6, 3762, 3903]),
(6152816827394165042835557682212444684079753699889, 13, 4, [1, 1, 1, 1, 3, 7, 23, 25, 2669, 3475, 3604]),
(11360939658637959399787815339225205090369392792487, 6, 1, [1, 12, 4199]),
(13476012762896826693076454784079583396699156093189, 2, 2, [23, 33, 3744, 3915]),
(17198841435660770384257544862199892812452599868749, 2, 2, [3, 10, 3268, 4088]),
(30319589876521738837586350091112786441985691445677, 2, 2, [17, 67, 1897, 2182, 3550, 3577]),
(32707684672709516281678338357373622217207225350621, 2, 2, [2, 3, 3, 6, 28, 3397, 4025]),
(66450706720930534370185562661773694483785703652537, 5, 3, [1, 1, 3, 3, 6, 309, 3630, 3914]),
(122893706196784651098718052024745515496783278694509, 2, 2, [7, 50, 2799, 2842, 3225, 3547]),
(460183952753824357170225842292658707895690816315909, 6, 2, [1, 3, 4, 5, 16, 869, 3552, 3920]),
(534366212823606171881874993300544219189772104182089, 3, 3, [15, 823, 1732, 2257, 3241, 3734]),
(780166402623903350790215584091353632267153884154373, 2, 2, [1, 5, 176, 2766, 4123]),
(2488679810451388391978939489304913464385622475892223, 5, 1, [53, 4209])
],
#[
(11890580692401906619384191134004411847026907908776759, 7, 1, [28, 52, 169, 1507, 2006, 3243, 3789]),
(16357731324984353834172472502695368165973457037698231, 7, 1, [2, 3, 320, 3430, 4076]),
(17842102074366363414097720055998856692512107987352547, 5, 1, [1, 1, 1, 3426, 4117]),
(29644271474385087176381716912899558487896253326065203, 5, 1, [1, 4, 20, 4212]),
(60433492605929799024858062086345509864222351309382109, 2, 2, [3, 6, 2465, 3169, 4048]),
(63680215687552705941773345609814180829526381678111591, 7, 1, [2, 4, 4, 44, 2527, 4145]),
(4587548699755676969742331799602074877905422766102260881, 19, 4, [1, 1, 2, 36, 66, 1175, 2270, 2896, 3954]),
(5888537804752307785980608875722156749219762468291490017, 3, 5, [19, 3786, 4041]),
(6596653165160239639324771431062018518770414365371738823, 5, 1, [3, 4, 29, 65, 1120, 4183]),
(10371047328004711415976187888122003157511900197790591281, 17, 4, [1, 1, 2, 5, 757, 3152, 4112]),
(13761001392839712129955503362194096626438000570603807851, 2, 1, [2, 2, 35, 1388, 3769, 3951]),
(14100541201973609621116340293054216571892383095715084191, 3, 1, [1, 2, 13, 2532, 3724, 3929]),
(24550591546653776667941845268908441565415743319193209001, 11, 3, [1, 2, 2, 2, 33, 196, 4200]),
(24903134287975772452497292072320292657269347523560334053, 2, 2, [1829, 4213]),
(28885081821688879983719826467167113402790840237056772361, 3, 3, [2, 1060, 3312, 4119]),
(29126077906797054524253118878873401242767428008603378081, 46, 5, [1, 1, 2, 3, 3, 4, 5, 12, 18, 97, 740, 934, 2175, 2553, 3743]),
(70428891762314813065030162577211102163884841172869640873, 3, 3, [9, 790, 2788, 4153]),
(83444903937506307499012871042158205119704061635459618689, 3, 7, [11, 20, 238, 1221, 2772, 3294, 3794]),
(114223618784447712095364474974480764422513325227090232439, 11, 1, [9, 48, 1482, 1684, 1901, 3392, 3815]),
(129763238102791965820002447228325506194347966293946269029, 2, 2, [8, 50, 371, 714, 3311, 4056]),
(366676038760615062548074285016706043440761337360791812501, 2, 2, [1, 1, 2, 2, 2, 2, 2, 2, 20, 239, 976, 4164]),
(529958401900871889532705668013589387152384352866888324141, 2, 2, [1, 1, 2, 8, 343, 1778, 3252, 4059]),
(2239678151546732477719339309862512328008393109037131818519, 3, 1, [1, 15, 3290, 4175]),
(4483622187767180916663396803931609479674368941155912707479, 11, 1, [5, 8, 13, 2936, 3636, 3959]),
(12117471589560986330527567615247238634978313717528365907029, 2, 2, [1, 1, 46, 115, 4223]),
(83819189759168144850317772612004325584760845043721139554911, 11, 1, [2, 31, 40, 80, 192, 4206]),
(104329813967341854028495594566831365599906075380454045137769, 7, 3, [1, 22, 58, 1165, 2825, 2956, 4028]),
(153159805660301568024613754993807288151489686913246436306439, 7, 1, [24, 284, 3020, 4182]),
(250805666433416532678429525124977090318975999001796354124089, 3, 3, [3, 31, 546, 590, 1562, 3420, 4013]),
(416072767607140626504228216362738974973739625245422473584889, 7, 3, [1, 22, 29, 29, 4225]),
(570669528795248321660895994258206710673245847834617517644539, 3, 1, [1, 496, 2009, 2566, 3073, 3122, 3735]),
(2293559892404294400692399012979688850301546383400890423075969, 3, 7, [14, 28, 2239, 2549, 3140, 4007]),
(4786692335177528249056689339105275574749471974703666044251401, 3, 3, [2, 2, 1569, 3271, 4155]),
(10072805480453583986931919773741297628474934622266057811409981, 2, 2, [1, 1, 1, 2, 3, 14, 3510, 4154]),
(14799324909159047256265893481210446283663832157967203506659037, 2, 2, [3377, 4203]),
(24171717725330873572798545219226642215966994254472458802413313, 7, 8, [1, 1, 35, 92, 1771, 2666, 4141]),
(63639858661524160076707327760542007934944636560107530801798041, 17, 3, [1, 1, 2, 4, 5, 8, 12, 178, 2076, 2992, 4098]),
(118665565193553599548973071707180632259340693379855907500925271, 3, 1, [1, 2, 3, 18, 2283, 3278, 4134]),
(170094240051791949053093648826060081072818182515972788908773007, 3, 1, [1, 1, 1048, 3398, 4178]),
(1083765449307240209607018228295109706706942047703089360879158269, 2, 2, [1, 4, 6, 136, 270, 3040, 3063, 4068]),
(1956547411355766263094774440713189196818296347912686437216247811, 2, 1, [2, 34, 34, 2622, 4218]),
(9523543306357448709593327147244782952668330253845711754298242769, 11, 4, [1, 1, 14, 3716, 4162]),
(16286160623917663079467944573580125726889931566772922392814390121, 11, 3, [1, 2, 14, 732, 3168, 3385, 3483, 3608]),
(31396251031889807560136209213120024956308036648511718322857569067, 3, 1, [1, 1, 11, 1980, 3481, 4158]),
(147523027666865847120048686313640646589477413814689116134384333811, 2, 1, [1, 1, 1, 1, 2, 3, 4, 5, 7, 1717, 3825, 4040]),
(272985627338569025923445292409239143733940112588325941471504353717, 5, 2, [1, 5, 6, 51, 1347, 4231]),
(373022438825195093434309058162057096030739937361813449618937539061, 2, 2, [2, 2887, 4232]),
(425500249440629637722072468331677471157633443606847519006852409313, 3, 5, [4, 175, 1237, 4237])
],
#[
(550923490608500507352501648667650592893225952955298717201387619177, 13, 3, [1, 1, 3, 7, 77, 187, 2140, 2948, 4144]),
(3916581678566130795968630368428499724365376308585023695226827857169, 3, 4, [5, 7, 3705, 4190]),
(4905684062582720880172275280025711696216945281088701822552533098887, 6, 1, [1, 3, 3, 7, 1399, 3325, 3480, 4035]),
(12621774483536188886587657044524576122057624161243438720703125000001, 22, 6, [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6, 10, 64, 109, 814, 1759, 3131]),
(13094322377956920597215509541997540493466263550896158313340716530769, 7, 4, [1, 1, 4, 4, 36, 4256]),
(244598361251460803584711064739676805891904801434014295551435091535487, 5, 1, [1, 4, 5, 16, 712, 4254]),
(697201805584754266091944750638327990840913666529050043142453832833763, 2, 1, [1, 3, 51, 156, 171, 662, 2285, 3250, 4113]),
(1006733590176529722850423460072748896758960727573801229970212800434559, 7, 1, [3, 5, 5, 4271]),
(2193862190011211725799636690782540446600803872965869786961682520022859, 3, 1, [1, 3, 8, 3056, 3555, 4146]),
(6573840876841765045097738044023218580610053625908525039752324422200521, 7, 3, [2, 4, 5, 12, 19, 25, 53, 78, 97, 284, 740, 1643, 2297, 2729, 3067, 3418]),
(144387206945839534336074475069877071907128425554091266053231344725079703, 3, 1, [1, 1664, 1947, 3911, 4095]),
(159745355677531226795726527119537776550594226912629399294136965936054647, 7, 1, [27, 434, 3326, 4226]),
(164346021921044126127443451100580464515251340647713125993808110555013021, 2, 2, [1, 2, 3, 10, 26, 79, 410, 712, 1406, 1711, 1820, 2503, 2742, 3081, 3196]),
(231752185164312605247078424086473306784950041311798043364346763078499677, 6, 2, [1, 4, 8, 30, 1337, 2692, 4227]),
(1032620468882445380352765339567271321627571789326227992909488248891973879, 11, 1, [1, 3, 4, 5, 21, 2361, 2579, 2864, 4169]),
(2471215820377109619731587748686910637749703562816990567972958333667144443, 2, 1, [1999, 2440, 3263, 4196]),
(3543924987113810605145930002882747298117227864243768950135267181263023179, 0, 0, [2895087231940850811180467868004676371177840697049355648902771569408397730, 865798245022082799178616511358611933570919541506481146463987272503819437, 4272]),
(9980439963766419155720604259927268667421338156316977178671036630602515901, 2, 2, [2, 2, 60, 102, 1206, 3208, 4215]),
(16780474190283346236492912310202415541658656215262750198722442398037888879, 3, 1, [1, 5, 8, 2364, 3207, 3334, 4130]),
(45158347666269024907968907029201646246619766659165860600757943347514318679, 3, 1, [1, 1552, 2759, 3254, 3798, 3935]),
(160886188043803054530871719304783265100827282810075925369403839312088918579, 2, 1, [1, 1, 7, 89, 144, 301, 3675, 3787, 3900]),
(294264502108294941354444152473659202996186798417714021229722320907764107371, 0, 0, [130488383827955963695175462062740298771224182982240878235670739462983980282, 282767808175119729764382028578723172304957025462427232807503295824885268871, 4269]),
(540602352255214556256543622493623849789230705578810773863227207820785338357, 2, 2, [1, 4, 5, 2281, 3442, 3674, 4071]),
(1003707095753736909702887910059387724685354366939980956368625267572365650623, 1003707095753736909702887910059387724685354366939980956368625267568974555839, 0, [223681815138319532818759867857095528610757869084729280987522453372023335412, 606501125153948611025803339134484231185952453417071533022768868731784593849, 4286]),
(2345686307673715163413883715539611340581195468538385022919593678861026860089, 11, 3, [1, 5, 21, 1408, 2817, 3634, 3707, 3804]),
(3076137716865400512817630590222174947182195052472086065321936995866231846027, 2, 1, [3, 30, 1597, 3505, 3598, 4108]),
(4456524311533212054569551641634409200656564947244602872560755722213462699591, 15, 1, [1, 2, 10, 13, 15, 49, 84, 2037, 2178, 3893, 3991]),
(11566136229005308986654971792863317115138766959390489944515828805834193517341, 2, 2, [1, 1, 2, 9, 519, 2481, 4258]),
(39737281441053375617161856083261184473436353398456344225579950372091644692409, 14, 3, [1, 95, 577, 1618, 2682, 3471, 4150]),
(117384793061367515291665807447165441813434156390442994151979228647018668428499, 2, 1, [366, 3694, 4234]),
(193862544053112973910002533006395044762872105964399475525079095526671421617561, 3, 3, [2, 204, 2723, 4265]),
(386351092900612873139777599710627862374177787331266972225815987845011959800953, 26, 3, [1, 3, 4, 6, 11, 24, 79, 3118, 4240]),
(471690953055546839138196817681771218071066677188630369999372564571679207254363, 14, 1, [1, 1, 5, 9, 168, 191, 311, 2294, 3861, 4097]),
(3973728144105337561716185608326118447342179702425837299741106145984801512225161, 1333428206440362145185631534220743544927455323916922974316280786257903766250604, 0, [2482335030910918405879183301859808857875534076436958211052228587484592145922558, 1479813637019175751740110234212560955464865975976754386989228726565334497071897, 4300]),
(6979051585912067060760091188230221611463395814718381118902847438960171178232197, 2, 2, [1, 1, 4302]),
(15786910611608572151933615919570920019287733311030065854227025502988497719030991, 6, 1, [1, 1, 2, 3, 17, 57, 904, 2823, 4249]),
(205374533690757714414119293660785929637372130558564462894844402064978870582201641, 6, 3, [2, 4, 60, 1990, 2044, 3515, 3538, 4063]),
(236049529022119499966529566449012190950388817822544199885155952260671610470932237, 2, 2, [3, 4, 850, 1843, 1902, 4031, 4064]),
(292025206127936813019800767298077909973401645627233693911556786016272821178161839, 3, 1, [1, 6, 13, 42, 3188, 3203, 4222]),
(370163242821653845863570763914660810458665023659282594126568842526686335908781669, 2, 2, [1, 1, 1, 3, 7, 19, 382, 460, 3490, 4229]),
(1157409822348098469384602128957288052006070702052516944254770910797210840078500601, 17, 3, [1, 2, 2, 16, 1155, 2203, 3304, 3352, 4140]),
(3431069751667236951461529516242882430602731942375088061245270484282754929926488253, 2, 2, [3279, 4277]),
(17298244498006001776733260622470717119751907722059351560259725074404263356882341457, 7, 4, [1, 1, 6, 104, 251, 426, 1858, 1991, 3482, 4177]),
(18133283200612459389452401756767476520342710009526710760461219593942056686456982781, 2, 2, [1, 1, 2, 3, 8, 100, 3541, 3909, 4103]),
(192314444462213728810818160511138304152610629589418566747969452950500442408719960811, 2, 1, [1, 2, 3, 6, 18, 40, 1068, 1915, 2350, 3885, 4096]),
(398593436897179763589841949380262335894449494707081817633159426172631907719841350963, 2, 1, [1, 4, 29, 49, 53, 76, 2991, 4262]),
(751114601164400963558298106851275193494354988352771579238818981647550964507812890001, 19, 4, [1, 1, 2, 2, 2, 2, 3, 4, 5, 10, 12, 17, 19, 41, 52, 97, 109, 266, 325, 683, 740, 1759, 2550, 2762, 3842]),
(870644868196664798437471040084684397998331787855406407455272073598393651325508166801, 0, 0, [782074978293260071603002054455701519867266480432741238068789914594805043017256929425, 434677281019059958906881690723747520004945059674407874466269056062523331385982919741, 4295])
],
#[
(1197870373120761606779871593571618619290865932579800021207338373813153734218109349509, 6, 2, [1, 47, 2220, 3404, 3565, 3803, 3851]),
(2999045429891047323557568722973145001207618018943194027756887800443367365265878261473, 0, 0, [245608860359911940051998606960916594979523790619996449415503739194271875918786828679, 1392687067406224349927541396918782198240443172722250555946630252718842910837831388718, 4294]),
(8385092611845331247459101155001330335036065983474101258083526062047001005297817387329, 0, 0, [4341027992859599066564639553552742897308341608036433812137119434276962253109431184217, 1667473121200918672043417941335545615184022051462497971991760241875178043075215458442, 4320]),
(102890956671710346286076658204017777664223384154447947346031589165926965891317454792249, 3, 3, [3, 3449, 3801, 3868, 3939]),
(141659396465159742044145485407392000205721886480937472728910296699325115436708236551971, 2, 1, [1, 2, 18, 21, 541, 2684, 4278]),
(1716239861528628107708376129865705839931933396014225854814177315409359172293930859293259, 0, 0, [479628605622513430322294907755039677797203968611381529579927801401690942282746784211091, 1337390179546558381334987523337821901488501611051941462921932934980261825409844828246666, 4305]),
(6913204569544685819702218770051269953753332144424942290886902147293365660322933938539913, 0, 0, [788821428462854757022079544062916618008665162215051524091303562627037887140637810204339, 5667565058172913372838386669290244836955676249551810111849388024448098946018232209110339, 4317]),
(8670367881621696201246383264395739338019619427601080980701370016748806481465099715917129, 3, 3, [4, 9, 18, 3406, 3979, 4170]),
(14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531, 2, 1, [1, 1, 1, 2, 3, 3, 7, 9, 10, 13, 30, 74, 86, 144, 152, 565, 682, 982, 1689, 1769, 1814, 2063, 2439, 2851, 3359]),
(23278959735865959837783914314445613074672559346722265555860894056527591481597100222820867, 14, 1, [1, 13, 31, 95, 394, 4304]),
(65301175000719320276395299767650735511638992763900183396848235263965232597014052329003863, 3, 1, [1, 56, 1502, 4310]),
(922584175151865026139129088638692214513072041098901759932953297191612193787163959360401469, 6, 2, [1, 3, 2781, 3484, 4267]),
(2802447840270255176859330137814435940069796083458032882756030352294572147542070714612628649, 0, 0, [971693103668733460456157107730180650250107110636484278985168528134904516024097555167947978, 2155672273738626716164002150710401459245509846941642084252311807253349577994368623039262656, 4324]),
(12335769631681612364771345513532275159607213079293751857178519121193272834567298973195110737, 3, 4, [1667, 4321]),
(146938674667821698939790140544890177855634270543389059647071922199454271085510730718993828121, 29, 3, [1, 1, 2, 3, 3, 3, 8, 10, 18, 118, 571, 1780, 1928, 2341, 3044, 3185, 4100]),
(185452700177417816438070772469918115413261294629231684607249337658377487054934725353853815479, 7, 1, [3, 552, 3236, 3542, 3556, 4184]),
(207381140179998883087590430198268259565164910202864373378454633662442070948155637545650447557, 82918054395988075275805659452551477134284028501975761645244011628218588672528095744553720859, 0, [162304707350490204014808472197524947987873600950255629602960620392574089330516058636158369482, 81850432001526804267628589518485859199546864445872969214997871240489446887612305258020219563, 4332]),
(453445624577551860158754900211827019319719155770801156504629711953803432560308814206596991181, 2, 2, [1, 2, 3046, 4308]),
(1431850639835694520567928345567250316924287807785495531415943517241382124757678464927343079889, 3, 4, [24, 4331]),
(2225432402129013797256849269639017384959135535550780215286992051900529844659216704246245785749, 2, 2, [1, 4335]),
(34611033834995765790775485250424276896925218757932561338298955171420128420674899049543013420771, 2, 1, [1, 1, 1, 2, 3, 24, 3623, 4287]),
(40497158773708250673862869546786886524617557089305419314617305396071904909288175861351479498303, 3, 1, [1, 1, 10, 2389, 2802, 4298]),
(539231283759762846516450446890002906236591027906203677053277270530682243542740936158004570879633, 0, 0, [405687220835773817398882699484757595567804534902162832698639742105006590362299756338202686664812, 388045465563858268817302321682659029825611568114740677117123613495370230881937111354959773709470, 4326]),
(653307895929756357032069541177270095642284909406860982228674482418078001190973372748580182250689, 3, 6, [3, 43, 3149, 3685, 3934, 4116]),
(8942066111638186771647658287997721168317559463655098469440528429181866525196257054116066052028709, 2, 2, [3, 26, 2670, 3416, 4282]),
(339919831020187630960347957199421099342434386629129924807724899548171905079254114627192212342747249, 3, 4, [4, 33, 39, 3696, 4291]),
(753490136143615712037892550787516810677034267203616631767769584199313862742215800076305627545425619, 2, 1, [1, 3, 85, 4341]),
(1443033045345177388119131921055282323164380034889095219597112725595792213639005067427798551655917111, 535487511479690357187543793528455228999522668968492226518036230927826325881020675478610525363117872, 0, [870789392889504673651857948858025601780503856666601874447178413838715545222173547970585839159021742, 354212072028157281257293278435113504880931650353622541526112400227307498856166758344723228599755285, 4336]),
(4612896897479940142772691694796113725615271135026597438370809622514827199187103416794653317553864477, 0, 0, [2121217104800087180451233646656986745446236399890856821886704730655094231690718499870639691631917248, 4060336813031173789361529139327188202119826664571281035857929846528127525701072040969926411060496737, 4337]),
(4772272878935510412182518995045649855740994220823446773343152495496274789092663751192002957612161991, 4772272878935510412182518995045649855740994220823446773343152495496274789092663748843725002052737991, 0, [4760740745844257143233810814476869182956468790822338317363735356101035461741572774543762853889023193, 3796043169839533227218375479930157589605711145399094846211188194914555681692846717157378821988155717, 4339]),
(9198637668187741547466094683584481836028462195337676195936405653953857115226840673588500170949333877, 2, 2, [10, 2917, 3620, 4285]),
(10909320656198587861410143111357219825347422545659262522502286936735405407604154033794642721997101203, 10909320656198587861410143111357219825347422545659262522502286936735405407604154033794640369137260691, 0, [7612760651181097756499943736620693992558411726399536108955600549462134222389656133241199370264180734, 7762570384161962720027916365181768904564478458385001675136645658854465086820009342006897312638528626, 4344]),
(12101947939303673324813381857141044766729906970667251641650660796379874056373395515095101692007273411, 2, 1, [2, 26, 49, 1032, 2765, 4313]),
(49058831163510337215864229617627694717436716129968805735495353649103297637818387369503927496480684989, 6, 2, [1, 12, 21, 2662, 2957, 3461, 4264]),
(94200739074609170088908251448884725071093012246252301287488149320783482451551117994000542766000585257, 5, 3, [1, 4, 31, 1616, 4333]),
(2435280120016165981306468724145254332108174751602088953873431296132182404382841465846619788226815600609, 3, 5, [25, 4346]),
(2462637569629778052764687519068457132567598399074815969416583900061282449387812681098703127976847786007, 3, 1, [1, 4, 16, 545, 3783, 4293]),
(4900457789451077671355452033373567798520840038769426967406445163081937947625927143572728189891656141481, 3, 3, [2, 5, 39, 267, 1179, 2883, 3128, 3407, 4238]),
(6416269461804497094431360722301369338896748856122689442918552950473886760274492692022099078235377446303, 6, 1, [1, 3, 282, 1563, 2421, 2469, 2702, 4280]),
(8373477390050276652433423254294223385759021604794138850420132209270841677869418399601815970496419547849, 1599624396659827787863227685984091185804282766819350694340410230302972822735042974130980134277030608499, 0, [6797753131211168208639528297448705863212520405931174212008249371439820553103692403265253553036668461089, 3108236276146772469284645551221978651168757822328969985318696434440681371507312210050780571984728450613, 4338]),
(11003864173621166269414281294694807946337868791886066207267158670156927534705452162019468284002617666609, 11, 4, [1, 63, 217, 4342]),
(35032461608120426773093239582247903282006548546912894293926707097244777067146515037165954709053039550781, 6, 2, [1, 2, 5, 34, 737, 762, 1192, 2460, 2990, 3315, 3388, 4166]),
(638449844635906577584979233703548130793227475591802141599398612393660131737487896892735831812713030911499, 104403303520703739963821530912762057868996082725637592014865037648489188721135487499473608542369706149356, 0, [49958462566150734584098479655460928174597846671435333437356831921795760926873921041698042257622657073633, 409156309814919532048135923529320623414067088918525767024490360866842710113867037704567010639181512168587, 4350]),
(1515669932155650845403290640244180526326244027350689965844394794229210502657383257758324457776767194157201, 26, 4, [1, 2, 2, 4, 141, 188, 2555, 4325]),
(4787429617599009593251610675373914839682827618468782040295290347821970957822822051265788759005538217483417, 7, 3, [1, 1, 882, 4349]),
(25132825772550743759342218477082941349435692320667775403200304347461756876657000973061381367158536255687389, 13052057174158961646446208915405711961830004585705753724575139266724142275131467763382356843034394120184695, 0, [19571014794866211418320833301906731900273444426339322366263873876315035851037772115110859447500699392756411, 10929114026321564204527539764859056481591617377825727660562824074022531290611576959900540233072913598629129, 4360]),
(136120444765766549215152778976644223266629687067883561040373326929809178107924810841979832452900690680385721, 136120444765766549215152778976644223266629687067883561040373326929809178107924810841979832452900690529857721, 0, [3431051741958476563323904670006559327127528088489250950302913259457769721188984034092743466809450525624810, 44780268807984905994161281110567601066955219262085968192152011057492039486108232821931732840166873107691127, 4354]),
(659500855182977986329165455348285747185507365599181060997551493380740552299074703292226225139699315914162557, 2, 2, [3, 3, 6, 2612, 3504, 3545, 4270])
],
#[
(32880066613669997886452062118468047118941660083643595052667236211020251230387736755622191604390430911142652289, 26734750073032935650639145104569137194123380234522815884784981137684955632811705311895812486123622199751142957, 0, [19851355512079742975266665892772710598846028009297846357914531725562879567608810593343415043285726595673220089, 27684178480106001784696999244682830183662123348207473918648636067828142529494705124902849662093047458471378495, 4364]),
(171470222347574276445583018390554294268231915055787075859363388278992543597759422855978818536321822137682264821, 3, 2, [2, 5, 4367]),
(243297448085803738021843689718631623451318411202500710673952383625066073193813163483238739044378334729946822863, 5, 1, [2447, 4357]),
(415321840426452221170658421326334142542846261922617410925283443238438974033992932819012017226445839135990537159, 0, 0, [113747195680144409489952292360538657246873172242184526580809305894440107851192965509734379329489751863229943763, 195968792476425147446631380706622937600075685837308079484594381664286943461552453182947923819978602652962558283, 4353]),
(468876123805172372937141494137513211730871050411537800564425380592895543188153883395411860797408516938257253789, 6, 2, [1, 2905, 4351]),
(730600976247394424186287179916007406731365107091939767543519557253021863903691190053568311733456440015345138409, 0, 0, [263115355771356899693380296853975706573807728866948757716392263581346607458469453039335056290679768502416215317, 605294948177613369103409630213701187560953889676722784489554282991288252255733823252243532733616506459662881375, 4358]),
(1965756893782321497742338799871039968735379109390104419486429420836318780591757894208624125341349697278759348679, 7, 1, [7, 2434, 2569, 3429, 4309]),
(2619475147786243221682441564765834085031894176855868169779152514905083781606453302669371739151283560390355875491, 2, 1, [1, 1, 2, 10, 11, 12, 939, 3468, 4323]),
(3751008990441378983497131953100105693846968403292302404606716580711799612344474679213482990945036327998238978101, 3751008990441378983497131953100105693846968403292302404606716580711799612344474679213482990945036327998238978100, 0, [3571472571787985917221636147172632433261858552292089429557287464921608352709087671905188307894789403066977000303, 265822235850852946066211390049783930998449399774147002914871987118031251456214820866914276003907316110724326517, 4372]),
(29248486415144047921367710069474619057572294962574976822991802836676508749379640880706389455951649033798108800899, 29248486415144047921367710069474619057572294962574976822991802836676508749379640880706389455951649033797958272899, 0, [27519870172008142554158840184944836618765090885928634697306680323415802301369393847952004019288076377648811779476, 5505922418160757003105789512454766260230461951875504370981768237607344446749113611437740650948550633064446423888, 4355]),
(43221770271522774313945370250857813924626134045734192302750054876696075410601094073072754705576076317688819713007, 7, 1, [5, 2000, 2258, 3345, 4322]),
(63925587479576251692104871828651418623739130941518727996712502115383487978060384061280497294565994485876414925753, 5, 3, [1, 121, 618, 4362]),
(469106706327236887342498442096600808581352140734496094678368729730773568798240829838903437188582878144451731405701, 469106706327236887342498442096600808581352140734496094678368729730773568798240829838903437188582878144448340310917, 0, [27091920822366286737193321186753023833907311374553721121721056735950373172067876322920866695949572536741505327572, 414837349003429848737346323909984864391084745356348952171263352007590043651793117686503239354246334221711042666664, 4365]),
(1425378482713176028214168757271470981665598521823878235514108040287660156296901357205629913773012880147825558928619, 2, 1, [1, 21, 2826, 4356]),
(2666967392203820457266460818654175148325194534740827009675174344627451201999206165630908736282232793404092169104573, 1909710967035831644495473991667397787192932328843651117443585392198005102515865312940998285493065469117456759964401, 0, [1853881698855778097070670268831777500258051235642139821957163542988853557117707072446409641787330820004780628211680, 1757287942833507304781690794734530805420206977463260652838712178534630824652790146840723757617119031539696465552121, 4376]),
(2876651436580931326144719232289313838068260892368342759855124039840828659102249021748953171957294182037820661668857, 1317009343965198991639280641691499003172209123850572957973424949641561061157807231224256411590316187486370905595155, 0, [1045355415526263459042335506119479596847360626997529676189966093137169644790361559891875633733506953367796043060363, 2643228333108442597604223281026853439759056307738707413474054452585795308890549353905555288178869967595338671532545, 4379]),
(4314914324065861602383885979058661188870237674451026762939142470076606000137261997362749442465035785434578519791513, 5, 3, [1, 1, 10, 2111, 3566, 4330]),
(4949887796159050618955703942882931505871433923528008280127764653136823188737839017706541970439755102496813891471759, 3, 1, [1, 100, 3221, 4347]),
(7222224636165920873024040051208280362821916547678723399803996996076664818804595060607022133235280177161851198184061, 3, 2, [2, 42, 78, 888, 2001, 2859, 3007, 4306]),
(7815849409678510275023539068287254915691867338935055171883273995987468907388402823906300327641523657263456831241519, 2595005599434682398025734738327754889889539080552451796949977206374051673816403035309732645838169396770495786638673, 0, [2061177596205505272356617760749210225074460059479647818329060594971404313180421279474293431420329264035807031254463, 7313585484983648949330372635876557825605095655572056673303793237506931897655592148855718770854796460870595904427583, 4374]),
(752084804601477368949141950860477391827704858796913216728399165184941238963776138707916263631589647739953991687489587, 2, 1, [1, 14, 4382]),
(1691674405854779000484537621106894164598843460753042121395570951017925627920101134580110926173206465486694271798689289, 1150064396583549218544384657752929222749899384751901474104782976080045955484895417122478795488548118407261648194006590, 0, [1311637153325255010432732541237841866501690158933418739175155401791908295521099170183142019115845660076758052928821953, 769173751402047355039617048694257976343892879332744249099305382479222212735485587960765841813530459501476226115712753, 4370]),
(3839476296759911087856395130124201326552388739550659770637912475964835937400432355475325143717861758179854182067294923, 3839476296759911087856395130124201326552388739550659770637912475964835937400432355475325143717861758179854182015627048, 0, [2495721701063906175034209139015583030287778606932433531845405193333434804896472932849125801786422352197341522571562449, 850129044296903831018322224527522190768415174519344845664183625877457204278316130876563606671697286481973094640647632, 4378]),
(22077963297690156110122595623297583216190476696803907377343492337000542711435241254425456657076461909793693026506147389, 1, 0, [18342486464819387777184784839193703953920471125416069907316712297781187114858078800217353389712369792145097464353666905, 16993096843603521366760605002147848479337150021761445874520400558932649717320129103345937411316240557906485707048341842, 4369]),
(77866943892092538476619606378092599814352309073143228963999765015002431878477030004408176438724035783952403968157643599, 7, 1, [3, 207, 4384]),
(127890329116254341640319466723751811826228677710867284254267910621752448385047777597934089342364496284619305683358465187, 2, 1, [1, 13, 1631, 2445, 3253, 3473, 4301]),
(410982508986466928053213515127063581994888285088929090563339479300385017378586384619825463718006894540221880741653516017, 1, 0, [393942013341808629231636623733058032334183642696075954414939842968351498474850394304239976350221320401280474234310537158, 323554741086210570592161707924972007918680485154807212255116677103949354940845965596623365406996710955031035029882458093, 4380]),
(1169749680244912326138211518173648104342708417321462088878770777077018070874770315901989031997671838650855091818008950671, 0, 0, [6972790197254675525171738883012862831451719661785789687725412873391567477861778950124226831292303033731284590587016548, 636039910420023222760697329306124448854361058806609477507361428336228067731330126895826975337434963631356350753599499036, 4381]),
(1372237701749467749413415299869539211158218004172417749146062380502111553259142887392335905814044921890337228697529218813, 0, 0, [834596097083903404064089835421122155553105953731473265453161102322718958904044167095528183873659998667069682877742314533, 412786364534006476949502689422235524159006095569761782150553003022288675416296407636344404008417726138586159518030214801, 4363]),
(1466751751316268618534543541649350000666658799457641659270459550306786388505413014882730846198492912857863991241097435911, 992476303872834166350939937081424029330456481237134704351074311956845863706639589865271312508380320556119059814947100088, 0, [915560749904677441459976923755109985213265480722765552538446187436364366809481528738129280965819612315311538786460350240, 321278762766045719224349168063694177931352587096588816148272680001226457650245585159443903431990085865378366179280549794, 4377]),
(2886955928151770697305994672731399922718936422717119198948865570376623876909926350982247018116083036171623338624379305753, 2886955928151770697305994672731399922718936422717119198948865570376623876909926350982247018116083036171623338620988210969, 0, [2167063638393981316082325873892218262449205377588891962379865537290330898196800532564632337602265369493720763923627432215, 1018746083697525453216454484074289906741669206460832261400354746195467425979642815268242199868486377997929513902126888674, 4387]),
(14528732463325383650936499807808036770499621480718162895532924894593452722677940879828031915002078825839493139876276768521, 0, 0, [7885236248976082482911863122908576134465338816308319944909664656537098043841935634448758858590806625715438794514880016327, 9149323898281265348016706777173192410833230490791369584207014900073943441325030639079351005275289883499331246653965930199, 4385]),
(21371090467296280258767102786607306263734190824624312709293643691894816507186800662670150056833574357512085002496302322941, 1, 0, [9682278067762578363595269075781109202071336524602213516195510681351735188748600025924891001475600364174551043970549826122, 15429496821762550728486267388097848757494987068843329581157776958371675354780191822700223706206470493010687757773844772272, 4394]),
(34643471137821248367671936072776799072627237072605430387386382250130329853619277151059735649917275779558771862604424046561, 34643471137821248367671936072776799072627237072605430387386382250130329853619277151059735649917275779558771862604273518561, 0, [29662012443202892267068943299922999794477911050027617212916594843957429550560704343443227520786816897550899535125186498656, 15758492818291994593244190134276463895738086638610790148127853269455033622593710056056012688134905473841034607642670516735, 4398]),
(66253496588896972752096666804082129988607895121290534474059154144962095232754622350544485635650941298387162019538747902127, 58588843971327237420213177980386136813918849693796566227188987028707780438221855891596837875823887481215445610781648255394, 0, [45182856501740409574647322287072396766455248394343755910486897596415655730024003592063355967881488804846717220969751562967, 60777736351148793642673712921042368609692271039584197924287262707579550915588879026890756437805521029325018101562121408874, 4386]),
(245334856410364798691847936024676216364044535679808058024221349090294669865893236723315810643920217734154250864563592363071, 200507058702345233525292234014006921323962115205719771234147542087596655951517773647884536691964461983397913477485623013692, 0, [192265420195609524985384842865682299863288476116434284421566295853762655890743979455496134972877743064366733509211952780375, 155294615375202075404176518976886723832432094998953455390377297634762350168221187464337935169078460571560225177160646896107, 4390]),
(534843374469286531846758701672468632076251292830990938099140661900960838641423950509654042882961162890119350182563609350941, 372739117668166781701373928042185934373599440419071114368588512507185397533805877115460224155610946434378663846088550428156, 0, [10123062377011918267765045962052446374497220916911867141871586855011585488231589541763881699950578526708759726703469406848, 261642922956090421573845005861192242443042856487320228583977598013579251927748629968864966096840219642081019018454364552717, 4383]),
(1265189754743542376230381810524877290550158233549514178254776406009690000756216253483962805861933067856159419876965478622563, 891909653895563192910279097371712145283981434055471921324635738666433462094047197759753199271269119656735834876450367730103, 0, [617648963546478336672684408951371256285838243221379188197361843248423576750641750248005826104393868009767558762198170094320, 1190843662702972591899529960171381538666389046353812710354424655047103025175680690273240686548919836171469286482370901192610, 4389]),
(8049533611223682178517574956571632803658623491423537426076282128957375793897571387624372334128489708587175489564579377309669, 0, 0, [7539107068177872858685129725968104568406726821737595177219552248806911032319860316491923848681162730889672382223598090359194, 2707521128943453847074234256879587053838151959647447946048414994584229650444386480191941863215136579389633092831459719016970, 4397]),
(291703144271923745644607195933340021256848952923291780990799184304793873347060652945833401066585279798609636275500466972465951, 118046837646247419931987030387975561687533330193278097330791656824078854835646066722040472086487374835755585620417823834563199, 0, [150680529190225796407702604120528211286443030613992963513672108474512906445343320984183186610925860677213671983039094456007006, 127624479863978735322872558232056945263315813989757303903541441988349293528488249207924502535638205807454341433000492302056284, 4403]),
(397531318305161430945685051652089455214663420679056494560295965685236443171433969275951900258628093203044297100042094154645277, 0, 0, [333966846988121060333330815304589422231003212433163063169603393398919229593270766400554924306891868066677294054435028883976096, 34824894515622361379365279867433201594838654836739153750306333646439249594453832263846828197294473013791140268513923727384549, 4388]),
(815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781, 18, 2, [1, 1, 1, 2, 3, 4, 5, 7, 10, 11, 12, 17, 19, 41, 97, 109, 144, 192, 266, 325, 565, 683, 740, 1546, 2243, 2415, 2550, 2696, 3309, 3364, 3617]),
(1658832290235247587813905912077892214487034150779835540890715802616443083449340098052242574237989246431714303258693675927444277, 1, 0, [867337953597172448553666694774391870430504851121449061991282759042118511225520547148665687742991973771273383606323365457703323, 1310684199259712821267028271739056723731969226239485594056764815077437985026974945242588821806799454826875296034771877991589333, 4396]),
(3801238467584604177520908275060987999762361197733487799401842080914077484598277812584780132840931461245323770228525244616161569, 91665226111834602617814051536699280940551262539524092147137158272427961859498309552832215405106946147241692240371686816825456, 0, [1058505413407007209869500535980942138691033593030720331218451715620796295515055178539525052203470456104742816867158354672951848, 743793968061135535539350334889906029216205880216227118527839686868593932833345956206276376299559268016110690355030348455261311, 4393]),
(10428203926964668565106256277325687029662434670118463081256602029072290157017422371471147084295625421509779825700008328632489907, 3106777087248922922893688329128860792356608833256334786428075857523952755366076811772215012145326779422945318761490040473232070, 0, [482906988514859356801466113175515160432638446419069776877069999766486773512587685459186021303979264011723127487818064766085937, 4874136185715323406822905630281020740181622296832153722311566107355005949326147389699510610015048929882740419724651721982823539, 4392]),
(307900315874352938379193570279940027980751257016412511751549208523678390724958787662933515790046089303740386931152101601354136011, 190721554518848566567089766101234184830302748734049498215620285001387914223924801294329818979258514514601527080314962119942974664, 0, [3994245187468195661870478068961209727965108993068027446077520928100075287716542597559401273455541430253845003489776459896313899, 141695968154221347498559354102964012386844324649958463641705560955425741628829456417526626178408822897080465209448201265930039704, 4411]),
(364869259529547065787844637631478971724238085619246104449185716316254031789175179435433361178772167420844880284241131283810203353, 340378212007437657944203273078125723641974245260129758375676061069131997263205246452714787198929058827479830194883318810099147151, 0, [49553358743806697033710304710359331979052954870673524397462316074305481055209030534410325229264682410465131105832596068782278248, 222952148269575226251089953433202745132942974497047965354172693658282375092698299151738522619215623456603884390602776310808260522, 4406]),
(2457932573390292380299459305161297377137795315002091743595552368370618372027671416535194279556457235189569182365637432378087100427, 1585840445555521501284249142708388138688126390012388704610939449646848465364234948827477909664959972549512508268326467107818222808, 0, [999000057601006434411446075646310734032559169068447997074837583712853613855856124061136031006391613937248177595224461848194694589, 2008968598192031386905443385098553455111948915576957543321783265607036926845560366903829014196847168643997122002049753437396082218, 4402])
],
#[
(10952816506668325946681143204469971758813122510285564148549330470084629545021836770280227747787670292828428672471134729926768951277, 10952816506668325946681143204469971758813122510285564148549330470084629545021836770280227747787670292828428672471134729926717283402, 0, [3144194105705413632674250140124690737035132747049469266847874718140091958260248374511421201708300663749884714950637922425744118189, 7008085443121168852138934421661801199029714755987615256708920415165485279411499935223102494991398804152844068117131135512682953868, 4401]),
(72711260837242161849982415742528725984948442286144186250540054195926325296670671730449376959318887249172421606074206843282969499297, 0, 0, [66512737641797102742375483415508564574796844595196688057716916459077980047418718272241029396971002599113595531849616106630911311784, 31119245060017445013892656111118556539006574990398860710276901972064459565798458368388135768996188397506871149125865815054155774987, 4408]),
(161782369826776366983224984028817123787649967047639052054315117478555079744007177604529734014587628625119109023816399801249911989473, 21532766479785014645755768548780501313211177899411409994743902452874435137301689359730616138932745784137118621412933185252921304503, 0, [94762747489157714944038868537014486228513556521239566820602524209825320920377228312333810114276820238238208674603660493114897516147, 54754801621501786844340683053457350923331964391936555377725261448122490200584509468741463697696369849397189761607407344326217008905, 4404]),
(200456612648502497143478864083019776355872078643714969425922111151726966764329055421646037788009839817261530990040185377073764266169, 3, 3, [3, 12, 27, 28, 413, 1997, 2260, 2521, 4348]),
(388220281687393309160051064036392399551728970534688179312966539943839288656252989676635877122365827081040676320710011751791216472341, 1, 0, [55938769395899818850261959377962282007567880927593004866713724740979872962128776517039023046843545705172005214252428420389065300156, 13511713314403511137574008257432002338287165326775451180925420833923669362278598856392204659888698757690406054478017806067575535728, 4400]),
(1446622621472063809217763089959207425563480148822813973628687320206407383929880244482706700762538052859786873473385367595665753927621, 134947801159240153365471701515049570707445430722107297120892521384485289290492783243257132133675669028312426653252017314433102993150, 0, [53288335299443892257634060695425055833781524333125392361875973071490363130114884881776816216947916213233027371421528014725695549536, 975748228392442240641324804970454504908406653613920207279070663629736189626566900076599900798384071417441773339898340532469465938823, 4405]),
(4781666653711960494224656549869598432620791393859184426122766489059416011697799842701183107777640528549166718763963802482602927561319, 4781666653711960494224656549869598432620791393859184426122766489059416011697799842701183107777640528549166718763963802482599536466535, 0, [1376529548739694975893695889739281271630631031706774471621067545405160367903250408234099847422047234679745713835707935104123885716687, 3861343245283910598623447439727340378395761231620826883400826620456871147109021272464112605157098100226773230798132239537718467880330, 4399]),
(6219134774650127672463465910594874012902197682825284545695546178454669594034132220642289890431781046968465577374391791424509263063789, 0, 0, [4378042164588972680208976412457704578352087641833424583617791751997939974508852238908877239756704509888505973869364135139584134823046, 1734265333127988888749106472801724682031704658138976406948076405336046450132306991495404823200937593881404711301814249520446060145981, 4410]),
(16728516074888772265053065874514240870632246971517177000397294013731470777865135669855683909124625151529847127298303253849916706743481, 600868884486039400607961947019805004388670349119335591622575045455962590106749743987816159840876891895845220533260886549134828115703, 0, [5357033334955045428883500014055830493080504712525887162707272216131167273852566979906861176412772748443757004563752382891364942560095, 15434622429435095742369627770210197394894146915293255151307043927910735778777158187487785855793575544523152029827388993214274033049150, 4407]),
(33471666575983723459572595849087189028345539757014290982859365423420989182731307905855364682959633056271460102677246160056020790948617, 0, 0, [24092075018610621558396105766231972912446572200487162298546988434116563034580445242754950225711833682262311594903102880708227739520741, 15917652156983539023599716762326623033966554481101554934626015467178463643689165524308533807367371680049661673106375692311989748292100, 4422]),
(57908984365274624584914333008692600552662821915850878758083011806868463587457738002121166767096402607032872918381590535488973250751801, 27337767880355901524266669581096964388476517527078230068266226035924190045297754056334476905633488932324821117633605049913630674235745, 0, [34329185543366102274137046169286198524065273185424802813434845911925488644028723907443420530944021113250281830378141444311320876389032, 35707319817995196178164708927409462018548628252104473689466181956803036341821164255672954617021514963465113240402160410547874029064708, 4412]),
(259498921202149292641092874382222666555390547144413039495121448435612085195861409307273779644981229482974958089272701371082595906986423, 259498921202149292641092874382222666555390547144413039495121448435612085195861409307273779644981229482974958089272699022804640347562423, 0, [120065662416896144639965425358386613248388370812500787876644330220709498566571402814030719228533804700929574120312492722063305467338317, 206066053939841438795846297830020428299780367977626913980008697166076856445312693691324794626938043644398658323649478284931920877903927, 4418]),
(323395008281806638968100227350933448670914279506914796376168401279678295811642766186064957869555007595177562690551594020530707145327537, 0, 0, [35722615989000256652459753243172799280952364640621186420884042278562028157216227841686909621774465102101840139466718554708902066732856, 293568067311515323411150102486107171169025095472361385971875247999116954473167474461547366183583688960838714770809764917544648044073496, 4423]),
(1088957890133138232193943234622080680742599762349800342972871144542478526116881173417513273415331956072003325601678871919723073579604819, 714451642953440872122019379502862220167756261184218437799986962414948723085794341346501086235310822503983105826422025771681791006412649, 0, [1074962830653937048716237748560774584519645109390295739766283696632726116008989145896321265949761281654825820114433645117845586143367094, 835668251854371306774547240672438993486007033411938702491153477806190570108429132341445365298439409829941121511814169874240546340928233, 4420]),
(2075991369617194341128742995057781332443124377155304315960971587484814808951576467859383998939978544035800370249485680658600925435293269, 555240906790270152896215029660739282365667987732875620188220359121086117865189449720740717705195527489701825423823534601714700218900052, 0, [996333588610533678281056468830709518116646421626159883572261257097022974156812737984409940962961191781314243667411380209375177066458359, 88464880237999706241726709832419482955117132522393286174359017016845011012234999621821997798301513800196019952040868023586305014256545, 4427]),
(3630618676125175625493321982855944345880445620231751507861965986110885183818309979536347477336211393009732695355431809572514389127516587, 0, 0, [2117052514543548460797295438998348932407362232656457974996830575035316701025184309462995051341212878036135058798008001482245511147464764, 2593080328663222671895928047065614137482635595881851720034617668854609224117071203403908395555349269842018786179150135289280352213157623, 4417]),
(22308881670239600725323618148178902254302086559978354635107134723874984112921086792344714358120547037790533201941834365270668494055612489, 22308881670239600725323618148178902254302086559978354635107134723874984112921086792344714358120547037790533201941834365270668493905084489, 0, [16596760020986754744726679838983917904701506581722464424992177177794758043445350904149091382554953502062199224959505302558189915261774037, 12597106392162820864540912736190284000704544192291418638357468594095552895490987429219330809122705263299288272090423467648382665315254840, 4413]),
(30075735770208017424033321143636810726395027994143076062983661319010078393367431552323163281212213416549161786490246196411333691417407891, 0, 0, [4632735677632943143504499369264844788566386223739478903384532846462859769555287416628415378149748982271843372770599212781811545563907446, 4593391207207882032814361618133667141389439628477203269723021598034486440216788060531923970491249963691796747263023461025880506505203474, 4428]),
(88757530940418475014555854384447171595447324531023751351988110531264269750715005106159840444774909726173510294952895472231407652700788707, 54247825020151993348501247477915986680698578613463564496685911403262343870509835766947214183950066937708296247239039038362936618441405123, 0, [28040347121443342842814793419694265122939730177259068558518584439478622063170856254240511211151347919098701073998559558772047223152997710, 2928544571469996888791304132448341341721561243929839423836299054765796396279063811160940943397446738760224215853173225173597053202635136, 4421]),
(270681621931872156816299890292731296537555251947287684566852951871091601963562974250277855704304897131852258157443451590589732498014879721, 0, 0, [251969562087200241556188699221634665521023441696693682057654651516846421274014101230448188791527063539784675492054747972632521187852419865, 185570200924913193983784413353031885056365046548627832475077939335071452630268876645193513359024065655891105460321393515406200718274165917, 4433]),
(763964824019127517535377422181263530339069770793151988273637544194413597199823882442290458817254253205045778618541761037333887328015088147, 763964824019127517535377422181263530339069770793151988273637544194413597199823882442290458817254253205045778618541761037333887327963420272, 0, [486487574634416819594948004363955386383999233287327420229247599091117961591003861195700789512440614665522820597306819635087015922629861468, 255169277081624961549392082078809005268176184373122088878449748142732069187120333840050233069157437786739722951672482500048800633842319893, 4430]),
(2456236408195912354114247014882910279366374819486705730129315436783357714481804854867183752251502480349050168808940801703158271204132828459, 1727955667495136666685723475401994299445261503519409848869452903208257547011345056125906801878870851701245002289775923430531007215425247553, 0, [1688752319456493668999367094988063444064874815169018425827340326079868921392593443807694094623299370682771720278051848093353626066516185507, 1801096831086710886519819662074837761041358333835710866939652642282269107945200569625507070346706803743323864086708451154574383237523055917, 4415]),
(24053290884853406728944636538185183502366224947907436616388777953972626904670228794621203333845043508586225475514978116733207861342528842483, 0, 0, [14428281175016146980532980183244686800396249879988881588388067285119168096679206169239595882253724111063896668695867925147595435740908935168, 23924790474374633463779275146234001163156895231536676691856841757935483533668330018268282522781414023590550864874621152913682804926542615381, 4434]),
(37622714845008376879428780813055087463805851753114046875066243488323742538151984814426139261643095244959654432633583780200141617092479941969, 10192036569363828657896568633659492512540402133697517830543877125899307193744608316281134783499342453355144877980774661275131589787036096118, 0, [30278702275637832827810435303282663382627286744510831960491526118274158882087521547232916249545097771868120674703331990395066367644718687259, 8330902141611716778947546234242446235141742580816910625491482621480021394006301310666679598198525914633682591041706603704617229314277740274, 4414]),
(563356633685802197414911958996204118626022438350022318982781442453670826590272029773228676393648143029499152168949657161245655846108332199779, 214444804087113669298674538015179995043606502002583285824645793933869834089811138085877360543471718174792464085967583293052620999223219832691, 0, [549943077261473202933863227832899688770975682581482583572709433656946065682059308083879456635430676403940441815820406678674925462334229996776, 538204077165720144205704623788152096086847208645559521444855858834875858178249467658472186168465834645282848274479822806313606749759279225520, 4424]),
(7277015182944783458448132347748667598758621116747391461031177284160580239913003805906431011232096005356335897327269205313135103291560336456367, 0, 0, [5088249897004653621538196138946795759847504716570775083172854951404645784054785845225491049082986598399510663296155469691655426808345241200114, 6856492649389343834513267381450190159071759638352853599989651192413487878542973609190540869980736484477561309073836034889431982779070298628146, 4425]),
(112103781921930760094908711714321473181829892919385505932239455306193329403058263925285347333408258319606896063068531077641784297114663516961749, 32730785555036106866817637033839982629469461581933813309666420588321947866854992600894299894111338680487887618879284202582114623419866760784742, 0, [16305401281098664989027977517400153876052251394449548536178193370274397059255668699023975338836013817526890977211741878228183768919831787505710, 2038492767696697356182942671755168595552626484855587165280508955996159503032507755406026039203543210570752354711630259669018581385149583773551, 4431]),
(258631868837396787238813753679110920776161802992672166559696398231540434791301227769634902022781510347456156068878378433089990665464531784675843, 258631868837396787238813753679110920776161802992672166559696398231540434791301227769634902022781510347456156068878378433089990665464531733007968, 0, [98720550609296717549529426865290404501864293070984449480743594053734791348496472208636111863745808109844063338152041735179344397089252916731144, 39339507889951722762262458176771433880591254760749071353714256349570147157637531006053025171097698806709854798402407679415892573885954335191709, 4437]),
(9558469046093533455301549608964185022472821165420078650583734800215761465512258573929279752411420032228427923793802368395327360744349617489709577, 3968843605985655147166723104696757307178572877455311016055288255218207173038727689376205029355618153558067213922991876237443830653007389044606843, 0, [9374915735334673697124801253497071796878077452114824571200805153394870442141662632881131099407362531835324311539967937417351462044704856168547952, 9015598519691213012125731306064770930925246410445131299545019634693303259991345701621770648901447195210958551885813505098936259616527572456866591, 4416]),
(10708055228090364474161459575623021027039631386760468051677099792943077339934160751000520374542818770410230320438121925879590077619550184858194839, 0, 0, [5971746356494910524273298424496203105769367398097983839918681652231292286847897151034869603977572393077893117236550886640761831593723872648501995, 2757680676669654026903839650021692617435658517431400924262206702644421380104880818859593792908286887028416667506232056247179040870861531707734312, 4429]),
(16402440107881270712165961192090579830026928091199402364160674953942163582493078390997051190556418545912872346568505395697719926687961107372590897, 1, 0, [7276410362650211722529982750820589404073817338178447269805243392635447143796212288691306090052169430696798035039473865289164971399026093082955017, 10305497762995127771898415576350736001773139703161730704800773792142393322451890706269925078964427324902940360667385053912484911776443770820698534, 4435]),
(54921926247941041630249645805180608654843385539531170399480204369265031481369413981241784537208199211186267204268372384833587508426505567329142411, 54921926247941041630249645805180608654843385539531170399480204369265031481369413981241784537208199211186267204268372384833587508426505567277474536, 0, [18465395757065587427943535146828352955042212325020219177563462002716107430435233293574059997929941190276414210598058137220920852766956248389874912, 47722605437652082578711078945901424385866469209333896042882210930318481333918194815839198750024142782210539268403285667553813489871494318774400258, 4436]),
(117218160566874571948682515857535537680803868948566981654290203693258626483608267077951642318846024477484611244147469852789672106996853555962958291, 0, 0, [91533251358300756402897869174636374199384522384064943751832051298310722481056032486913093239779234254497739203752629330376994235491949762101612098, 87707785749566435557848729594341728614865885329633914817953900403414146819793211135950758678936457431769651893402518364447935812884600695793871706, 4441]),
(1344573227315578433695785676167726948130404629599677300312365151586916235520627756368153819130408543192517774859772615230262443820299395613951207217, 843722068732702716389093197543443075171578549321217217255743102950018520766632515572791057064053863623358449641107365294664048652156129222846575966, 0, [110735938142190285916470808737570870987107793993546195630403593473914990294744173709841759889274438157020874034049691411555055295341869433760604571, 314324298416129774026341571742080925486229074549895860668964763761079673739376433397934553886830582246989815171730525723689331677427159844233235845, 4432]),
(3695332141948725296068170912567136836049799841159299915804942137932249732353707121758196679028202041206393144821636464773611165576418721643475520429, 2107196488223538933794252318375268435740929925512352484362224050877161210725123236207971159270148769388777585592149525438552135036870925875840665694, 0, [1974285441786158333869693184691923280212516649091989322476247491030237012808437512625149218528532657208696293958708252685941488922109436447002980918, 2054331394722023800439690279544304575307540038862947046764067792127612077519490396072325366690126731673754000332138631481947507480430727196928264749, 4443]),
(4033719681946735301087357028503180844391213888799031900937095454760748706532548237201464932569946277300600351345985869885736945411957087949083995253, 0, 0, [2362898133224751598660726798587246901229730599488349291816454914899184550627366209078027730123351835802122467252600061089119743945806020113435529816, 840662408097170778675342088324531760724870270075954452200125910255018554832954687911979205282847300128112259467973004055019865967899833830822399245, 4449]),
(6554809356008572162526789743709558876346393226373055937502382347845134826831426956558588457359071143181392112162714727723578260672021122105991163963, 6554809356008572162526789743709558876346393226373055937502382347845134826831426956558588457359071143181392112162714727723578260672021122102600069179, 0, [4124025493936193002517209591036918647291594428689586935743905695641609174242826881242402742520257674962755060679853076652184149175282374537010569307, 4588537193537445671599619079500857236885138829093499329954545032643895009776963771955476079490165494697752961076213366182346946919088516448352855152, 4440]),
(19716971523010833945259622844059838507088775408691690173413393368566146302056171076631074563531750795430721470242666520512602995151274078653562370611, 17002516232572857795728036102776401317163119573103287058474163288891623924385125569779005219020547539021852430563983072549429062335370985760470054144, 0, [5321719872924385507666648389357371277399121488944261952605566864950147556343846438188880300479496810763368317115343895186014681583674558141073959762, 4598870086470712608684964884005156227142596412357713131083717329366498550294977155033691758491074002981832779782387446849970492882543019285421630457, 4447]),
(521089119787280089254800421111525630620125478529313813707020482611788594850878926775848894341419918790524954291125141402303617973258996735924842895159, 160010915411181530087907732828694213099500390269835197158133840005708450164953389228321279020160842035612739356470919249557405253640469640578890256420, 0, [515980317553766652821173533702252467903298246854220443869578208112668937223633148150177558816278004916281244664475451890984512987802805549929641974712, 425270621290067437890923561266654065331280778723783858602521185954526408587349817915255564573544947019518747452380073420152830380795608884685880956912, 4446]),
(1473534596915206322445556077174781171340308026061819537080103719298166168947549642538525464219037490151421698581086237756602026720817756235926209843391, 1473534596915206322445556077174781171340308026061819537080103719298166168947549642538525464219037490151421698581086237756602026720815407957970650419391, 0, [617803192258023256183780849715819754692939473489263655142891471455675459548712327439207042099654808809238516218711911643931932976656856077946515376305, 1257334200578178411903011627360686663077276756999055962143976796415911983998812848852946712508196256564676761512635612747622773201410989693485400500010, 4442]),
(271331835240288792889655284132197369815270569506580183157705259504512320823914117039249726261598334574890667689915324594720876389961659490942151261062877, 190220073051128233228932321745745892453817264537777295925591805417521600142669142829566626786195271576192294964184832559501563050710599191142531229530317, 0, [19300316103389966411071854354070853375590833985895247983502432895457726709875508304034932808775962512664125202664320172168304873751727228984441752305858, 745161317284617077248646559142171724342864235305916238466201855547003280987069817274637769196073345077738312313136277265564509837141018138702855034497, 4444]),
(415083302469242832192008960520407815844635351060073767242338362177293162909059738093138733349341670099332745192145136632922557626579899928336520775878291, 332740356426612664129251827625478632535937657623234972445720297827188349597871160202793869286549574931791517905316241592512120021265574473780941814853727, 0, [158141217534013900842660087957664061712483463392362674013881359258875017480396706693600842831110986677284299869055830347402899881553778734855750219326472, 27204496163939048615636307577090589642102205543996130869986299645161291683040076179139350396057672956504495511894356780103548632783903715526934988380244, 4452]),
(707410895712124640462867291105131824690425264281388042881751453547593651276823260108894618786020701804369491834336898612912479795449878638095708789766191, 508513494316761141528829646985817262960473038528651611874421001429782118938009015161058271432627630733388338080777707309617829236589275252652960661167187, 0, [211612637809258020767675210574601330380999127632431864682580271872845473242956032461847647465499834302046334910831043115957536469529100754366200475479861, 671106558637063357698760670116253903553358724873571802779943344028690255319731161765026058913674517047071872480491582719291956071618684956936142486389650, 4448]),
(2441986517162599136006897557189776328337435125559221648419347335540610887415325878294336688334802276922843309872661909591538081639060218854301835412352961, 0, 0, [155654456984682711804032632252431898384122375651609872938196084560572384214439689705397616615843890804952095287296735480347809288456615605500903608282766, 525734579544067113398800252996562170055358329843729183546505558063734904867839640154384547463608800301676051659576255993959242941825881591511377966639199, 4456]),
(46489329876555197205505003578285675374599159318728261931141896563856834245814724159104198311109245198278798184278897875018866151140666288690809044395276443, 46489329876555197205505003578285675374599159318728261931141896563856834245814724159104198311109245198278798184278897875018866151140666288690809044343608568, 0, [37272500328471252621901980594821005056353246075050824034635831231781154687560697512431772160297833174736206852529264578750192093078355187375315927964907843, 507858545031275610545685565529689072674218756164824110240667865618966492103406857305511203200145946685926311243609153641539343927968233709694399653505965, 4457]),
(86085941260484007160111338231150740696700430312683094584213613181283345372986143196903911684962291372442152047648269091385526900596218615270866093785234931, 0, 0, [63309427391869142252155980358891615535350081028582288125607178123833461839719570937394491433119270220928925697061644461153680971500157930694276598284578957, 30715285911304416670832179156463324859262051511677936705252960802779458965395102823861166591319024723568864415039099177364450160047276702125627349982289084, 4438]),
(129649057910142866188717953654165515546957332917545833542454451075506636482751277704616121739073458380747493723092840721185608158590714719180579519803593689, 129649057910142866188717953654165515546957332917545833542454451075506636482751277704616121739073458380747493723092840721185608158590714719180579519751925814, 0, [41749992493912928485955729990326152525155074411669809674815978377313420024981295378883096202320991171872431167271498008868059126443670298933702297028580935, 49664970059369276918720521886138433331826884947662970110545101156572803521496911449802499912014719014875202777483173144211496205452396606037702731542406643, 4450]),
(430105824592971781401423312991920149411778560683083930072104883756936939976308588258048568523092271471939302939559994225208655304673912575643262867660678003, 202400925529604276183057240037814238393168274585502933545043136560793483115835235113995713770455334549184055954224282842939065454206892832880856272806594503, 0, [388313038159674852415404953814109685054147633042557979336354192050327021452283736883945148717537368056776937094148910505568242056447418391390961695594119710, 224603581399798638500183933006437797939957565591331535394298393330745422545287084976949184029258168520905677748570286835499306960623403971150223872023331006, 4458])
],
#[
(5165649880957711544617264164237304116809498669286947060710435242813577538251875852665195735627056207297377592654641503099568313370840439687248877179183228687, 5165649880957711544617264164237304116809498669286947060710435242813577538251875852665195735627056207297377592654641503099361535691732111658548683159969916687, 0, [3288908446284538899032217181673547724676900229885116004972524298551307679662816373323068827765213346019374510698361630470186466765866952391770524696680339826, 1181687087871647157248677680343030106158595590354269407015896315899889296786327598620612219079850270235324834176358257757204043283630751319173944868723745316, 4451]),
(48601958179005811298360834368086976883530977357188484098147851864533874217322861702468695729481689207689380506011045175694660391723635720793345620951036185299, 48601958179005811298360834368086976883530977357188484098147851864533874217322861702468695729481689207689380506011045175694453614044527392764645426931822873299, 0, [34358829826761106599334442480880818988885050099294982554894223955431400076675551053838931685936767613646837479506183818840998913157087843034208720216259485092, 22218181082986787503588448583446349646801456103140975441404514421861981019205882471877842906066868077770189907764747763093485184848533058781439240764834613583, 4463]),
(61987798571492538535407169970847649401713984031443364728525222913762930459022525408461747036235913612179097660870596482579273707316245828905106436905278680161, 33416995062657081392791411422778514431541837101225681115398345285884490214650755529797985644978892440589674846084949405523222266092724837344174055715933025888, 0, [57122407737513989932412526684655364658991892348711980165850612312635074633926604299338799990085654268677719517941541892136515107219390807233633575388219705482, 54655139835991047460077025425159595286691206886883191542984236918205151301997479936771900723390024571980405319250388101033132543671919866947202086825155286076, 4464]),
(26764103852479605977859789033668347244841095527945553608469891055799700188967124185915383179343833020181029567942183851489870543374149074879374861281447076713609, 4802949481611199243847664977418989644927413102490496145357219079267891615370165096789851321771559622060410740706194037946575953774257043030421860109578450102030, 0, [16876892105803872930284766172675536618082764875364573912385525401372889676407352148887439292036163451725103704381962056980287351149061106214663675024927390631075, 3111325869681308243866925194293985028835628173227362166580064493643759222620400254961120293148243730041098749657715558213300477988366062140273992520372758639813, 4459]),
(1454925876637476368941510914881562348764452692635352705480097208511769890821802288791809388071970445954125319531943580950670190143270394425951254807139627616250193, 1, 0, [156819615255850465405917263196666631514250960621848604966035821199893858371868185987906667759172965246036179033900655490884307806065319221857439198162500451234727, 975163777742358592542278856765037051839144558106620721041946118219889276876682435276542560979237068424688981991459929810195226994764107631145226199172954820361105, 4462]),
(494674798056741965440113711059731198579913915496019919863233050894001762879412778144734754109320835485513337332178280340235573187326130377394323691339785674136717457, 113770306214001571719727064450338090677217157839853636597536730629517682585246971915086383181465866256872866295513970336652116204624103491965344771339491861109364333, 0, [122873091750896118177630379877245012425613534806817554661207525048042255497652488346655917924416701378880272373235827002386262685799052745580648985644937601544508131, 179339524507721604963574495753978870106409169342865843097673228568444022014692330904520696504685203284232838374052693025374707756047224601693019049681755191824336681, 4468]),
(16913624533231129401644728586925811504266003014358726960043182083429418455695896985452006061326707052852056733554321421586668589351394301849723332041316691645030202867, 829803275669749138983811282002659162111653151638873350220072664800374638047653833589448711952104677681325337659911283371407745167119850801113489870973680194022376513, 0, [11287740940444472547798617249540744345551769655369606129393729894084743166433801532697856367321887987210179255586255782175904617650971276643478484933320480449837920942, 2302278270667022813713777817910342851541677615598930504591367072781293960302535222597601655108304410584032423387287827004216853537653186862823837948210907093031079363, 4460]),
(24239065104780356306565571841926828730415781859304976073298419493806086381091226128957480546098437828491164929417895161955955448960655498535110356527906710081447839661, 0, 0, [22708033490572163629272708980761123394046652047128626870864964784278507169511543181436545447385316619058850366669579573502744091505943869733578338451405294396381543808, 262599453368962022001417484190867982545152536213670826341065157644089595335406319214794824087090822501489531988216317099772741946206495685742766528604910545642208519, 4469]),
(780547563512701854453476336778024687169735220009813052557506230968719410571683000460160742288210762748139728300673734883074024956108922257384617810962056157368843622445299, 780547563512701854453476336778024687169735220009813052557506230968719410571683000460160742288210762748139728300673734883074024956108922257384617810962056157368843570777424, 0, [198287683912706908365711906208798341377848695972635032279503859027706089930165920111130639705353205366505824139908167846691090304155466982052710718752043564297734142780525, 479157740285928774777157913753706055345575947932631616876278073699577070592211010531674199179468322162575046451583249062626817909733096494985057386943472709888166130918109, 4465]),
(1107143537725947554658689059451849829090471252205614087123978608799086801542722844666199767976329692508527664624067804441860133113756105745980602226962031213112972265487621, 0, 0, [305358837110181855819446821371504335064761519086434552017188005091551320637478120080826972396137056608761301590405168270451745548857854663889694075100667657722034589704582, 569804736921148134063600316634844396753924807443131344151014234414307495604374502837895718110185811338301350921709973968233522069667393935399446989350901404537376544051545, 4471]),
(1731295520846071636681756062886312991388172334552773650356980161241918702543487711327820219971086934180872660450202314169424934719923959169850895694690876593511100445055767, 0, 0, [412270605408871968280019798539806836335455903128736080548013347412332190721089884278690398180914790248962092148184487083974771138664015708592269059423048590574470429711605, 571698072311228200478794962398395572625083629233693918490580054565641735097128354927099833832268590184031227370979795828543445752851811497877625872353621833790675993791713, 4470]),
(10195602784853557560562134817849622978910929654525953132499556883513981723116004218984955825032305432898964333146255670715061564908151853501866060734987406159465751290832144211261, 9033920578623164208954138963042842409993558422322697663229835635754196347933392593901443581373072785986698395153056429627274665735394467144460757682129511402190331991825041047168, 0, [7147113671954255783628291520928311579947073934140909684978061240946186237680931386879188368803672603464388456289211296574002645968499033567150302317478863924518847292214057136206, 4273173537783230352772292032043153496244438861196535435473562966927074994288347843402317534127495888570820963962281940306289404744159549731737308434576632795265920855446558402011, 4474])
]
]


set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart0 (b : ℕ) (l : 0 ≤ b) (u : b < 24) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart1 (b : ℕ) (l : 24 ≤ b) (u : b < 48) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart2 (b : ℕ) (l : 48 ≤ b) (u : b < 72) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart3 (b : ℕ) (l : 72 ≤ b) (u : b < 96) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart4 (b : ℕ) (l : 96 ≤ b) (u : b < 120) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart5 (b : ℕ) (l : 120 ≤ b) (u : b < 144) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart6 (b : ℕ) (l : 144 ≤ b) (u : b < 168) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart7 (b : ℕ) (l : 168 ≤ b) (u : b < 192) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart8 (b : ℕ) (l : 192 ≤ b) (u : b < 216) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart9 (b : ℕ) (l : 216 ≤ b) (u : b < 240) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem smallCheckPart10 (b : ℕ) (l : 240 ≤ b) (u : b < 249) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem smallCheckValid (i : ℕ) (hi : i < 3984) : (certificateValid certificates) i := by
  apply block_point (P := (certificateValid certificates)) (by decide : 0 < 16)
  have h : i/16 < 249 := by omega
  by_cases h0 : i/16 < 24
  · exact smallCheckPart0 _ (by omega) h0
  by_cases h1 : i/16 < 48
  · exact smallCheckPart1 _ (by omega) h1
  by_cases h2 : i/16 < 72
  · exact smallCheckPart2 _ (by omega) h2
  by_cases h3 : i/16 < 96
  · exact smallCheckPart3 _ (by omega) h3
  by_cases h4 : i/16 < 120
  · exact smallCheckPart4 _ (by omega) h4
  by_cases h5 : i/16 < 144
  · exact smallCheckPart5 _ (by omega) h5
  by_cases h6 : i/16 < 168
  · exact smallCheckPart6 _ (by omega) h6
  by_cases h7 : i/16 < 192
  · exact smallCheckPart7 _ (by omega) h7
  by_cases h8 : i/16 < 216
  · exact smallCheckPart8 _ (by omega) h8
  by_cases h9 : i/16 < 240
  · exact smallCheckPart9 _ (by omega) h9
  exact smallCheckPart10 _ (by omega) h


set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem largeCheckPart0 (b : ℕ) (l : 0 ≤ b) (u : b < 24) :
    blockCheck (fun i => certificateValid certificates (3984+i)) 4 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem largeCheckPart1 (b : ℕ) (l : 24 ≤ b) (u : b < 48) :
    blockCheck (fun i => certificateValid certificates (3984+i)) 4 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem largeCheckPart2 (b : ℕ) (l : 48 ≤ b) (u : b < 72) :
    blockCheck (fun i => certificateValid certificates (3984+i)) 4 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem largeCheckPart3 (b : ℕ) (l : 72 ≤ b) (u : b < 96) :
    blockCheck (fun i => certificateValid certificates (3984+i)) 4 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem largeCheckPart4 (b : ℕ) (l : 96 ≤ b) (u : b < 120) :
    blockCheck (fun i => certificateValid certificates (3984+i)) 4 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem largeCheckPart5 (b : ℕ) (l : 120 ≤ b) (u : b < 132) :
    blockCheck (fun i => certificateValid certificates (3984+i)) 4 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem largeCheckValid (i : ℕ) (hi : i < 528) : (fun i => certificateValid certificates (3984+i)) i := by
  apply block_point (P := (fun i => certificateValid certificates (3984+i))) (by decide : 0 < 4)
  have h : i/4 < 132 := by omega
  by_cases h0 : i/4 < 24
  · exact largeCheckPart0 _ (by omega) h0
  by_cases h1 : i/4 < 48
  · exact largeCheckPart1 _ (by omega) h1
  by_cases h2 : i/4 < 72
  · exact largeCheckPart2 _ (by omega) h2
  by_cases h3 : i/4 < 96
  · exact largeCheckPart3 _ (by omega) h3
  by_cases h4 : i/4 < 120
  · exact largeCheckPart4 _ (by omega) h4
  exact largeCheckPart5 _ (by omega) h

set_option maxRecDepth 48000 in
private theorem allCertificates (i : ℕ) (hi : i < certificates.size*48) :
    certificateValid certificates i := by
  have hsize : certificates.size*48 = 4512 := by decide +kernel
  rw [hsize] at hi
  by_cases ht : i < 3984
  · exact smallCheckValid i ht
  · have h := largeCheckValid (i-3984) (by omega)
    change certificateValid certificates (3984+(i-3984)) at h
    rwa [show 3984+(i-3984) = i by omega] at h


def bounds : Array (ℕ × List ℕ) := #[
(1, []),
(1, [0, 1]),
(1, [10]),
(2, [1, 5]),
(1, [4, 19]),
(3, [0, 3, 10]),
(1, [982]),
(2, [0, 1, 5, 64]),
(1, [7, 10, 144]),
(1, [0, 1, 4, 19, 97]),
(1, [2341]),
(6, [3, 5, 10, 109]),
(1, [2699]),
(1, [0, 1, 9, 86, 982]),
(1, [4, 10, 19, 41, 266]),
(4, [1, 5, 6, 64, 814]),
(1, [79, 2742]),
(3, [0, 1, 3, 7, 10, 144, 565]),
(1, [42, 623, 2160]),
(2, [1, 4, 5, 12, 19, 97, 740]),
(1, [10, 74, 982, 1814]),
(1, [0, 1, 8, 18, 571, 2341]),
(1, [732, 3168]),
(6, [0, 3, 5, 10, 64, 109, 1759]),
(1, [4, 19, 25, 53, 78, 2297]),
(1, [0, 1, 569, 1178, 2699]),
(1, [7, 10, 28, 57, 144, 501, 1113]),
(2, [1, 5, 9, 86, 982, 2668]),
(1, [16, 1155, 3352]),
(3, [0, 3, 4, 10, 17, 19, 41, 97, 266, 683]),
(1, [278, 3670]),
(4, [0, 1, 5, 6, 64, 359, 814, 2463]),
(1, [10, 45, 2341, 3177]),
(1, [0, 1, 79, 410, 2503, 2742]),
(1, [4, 19, 46, 114, 502, 982, 2575]),
(6, [1, 3, 5, 7, 10, 11, 109, 144, 565, 2243]),
(1, [34, 2990, 3315]),
(1, [0, 1, 42, 134, 623, 984, 1603, 2160]),
(1, [10, 21, 2699, 3493]),
(2, [0, 1, 4, 5, 12, 19, 52, 64, 97, 740, 2762]),
(1, [2875, 3713]),
(21, [0, 9, 10, 13, 30, 74, 86, 682, 982, 1814]),
(1, [2848, 3768]),
(2, [1, 5, 8, 18, 23, 571, 2341, 3220]),
(1, [4, 7, 10, 19, 41, 144, 192, 266, 1546, 2696]),
(1, [0, 1, 14, 732, 3168, 3385]),
(1, [4066]),
(12, [3, 5, 6, 10, 64, 109, 814, 1759, 3131]),
(1, [982, 4020]),
(1, [0, 1, 4, 19, 25, 53, 78, 97, 284, 2297, 3067]),
(1, [10, 79, 1406, 1711, 2742, 3196]),
(26, [1, 15, 569, 1178, 2699, 3414]),
(1, [2929, 3003, 3592]),
(9, [0, 3, 7, 10, 28, 37, 57, 92, 144, 501, 565, 1113, 2376]),
(11, [19, 1437, 1810, 2341, 2542, 2653]),
(2, [0, 1, 5, 9, 64, 86, 982, 2668, 3616]),
(1, [10, 42, 623, 2160, 3923]),
(1, [0, 1, 16, 1155, 2203, 3304, 3352]),
(1, [3581, 3904]),
(6, [3, 4, 5, 10, 12, 17, 19, 41, 97, 109, 266, 325, 683, 740, 2550]),
(1, [709, 3212, 3958]),
(1, [0, 1, 211, 278, 2422, 3031, 3670]),
(1, [7, 10, 74, 144, 982, 1689, 1814, 2063, 3359]),
(8, [1, 5, 6, 64, 115, 359, 814, 2463, 2561, 3153]),
(1, [4, 19, 31, 2699, 3506, 3579]),
(3, [0, 3, 8, 10, 18, 45, 571, 1845, 2341, 2654, 3177]),
(1, [56, 251, 1069, 3264, 3892]),
(2, [1, 5, 79, 291, 410, 996, 1231, 2503, 2742, 2978]),
(1, [10, 33, 620, 732, 3168, 3190, 3317]),
(1, [0, 1, 4, 9, 19, 46, 86, 97, 114, 502, 982, 2368, 2575, 2914]),
(1, [103, 4197]),
(6, [0, 1, 3, 5, 7, 10, 11, 20, 64, 109, 144, 565, 1759, 1825, 2243, 2844]),
(1, [2193, 2228, 4124]),
(1, [0, 1, 34, 737, 2460, 2990, 3315, 3388]),
(1, [4, 10, 19, 25, 35, 41, 53, 78, 266, 431, 2046, 2297, 2522, 2649]),
(2, [1, 5, 42, 134, 623, 984, 1603, 2160, 2916, 3534]),
(1, [982, 2341, 2752, 3313, 3767]),
(3, [0, 3, 10, 21, 416, 569, 1178, 2699, 3357, 3493]),
(1, [3451, 3749, 3779]),
(4, [1, 4, 5, 6, 12, 19, 52, 64, 97, 740, 814, 1059, 2762, 3681]),
(1, [7, 10, 28, 57, 144, 501, 544, 1113, 4091]),
(1, [0, 1, 22, 1213, 1620, 2875, 3557, 3713]),
(1, [2416, 3901, 3949]),
(42, [5, 9, 10, 13, 30, 74, 86, 109, 350, 682, 982, 1814, 2668, 3360]),
(1, [4, 19, 79, 239, 2742, 3740, 3822]),
(1, [0, 1, 241, 757, 2848, 2944, 3240, 3768]),
(1, [10, 16, 586, 656, 1155, 3352, 4055]),
(2, [0, 1, 5, 8, 18, 23, 64, 571, 2341, 3220, 3997]),
(1, [40, 2304, 2358, 2797, 3314, 3877]),
(3, [0, 1, 3, 4, 7, 10, 17, 19, 41, 97, 144, 192, 266, 565, 683, 1546, 2696, 3617]),
(1, [982, 2699, 3921, 3932]),
(2, [1, 5, 14, 732, 3168, 3385, 4042]),
(31, [278, 1518, 1916, 3670, 4017]),
(1, [0, 1, 303, 2997, 3709, 4066]),
(1, [4, 19, 42, 389, 623, 2160, 2168, 3688, 3832]),
(12, [0, 3, 5, 6, 10, 24, 64, 109, 359, 814, 1759, 2463, 3131, 3772]),
(1, [76, 1674, 4251]),
(1, [0, 1, 9, 86, 982, 2520, 2861, 3265, 4020]),
(1, [7, 10, 45, 144, 1511, 2028, 2341, 3177, 3355, 3641]),
(2, [1, 4, 5, 12, 19, 25, 53, 78, 97, 284, 740, 1643, 2297, 2729, 3067, 3418]),
(1, [3303, 3990, 4029]),
(3, [0, 3, 10, 26, 79, 410, 712, 1406, 1711, 1820, 2503, 2742, 3081, 3196]),
(1, [471, 1089, 4011, 4099]),
(26, [0, 1, 15, 64, 569, 1178, 1261, 2699, 3184, 3414, 3637]),
(1, [4, 10, 19, 41, 46, 74, 114, 266, 502, 982, 1814, 2029, 2575, 3119, 3582]),
(1, [0, 1, 27, 2929, 3003, 3032, 3592, 3891]),
(1, [632, 3299, 3601, 3644, 3894]),
(18, [3, 5, 7, 10, 11, 28, 37, 57, 92, 109, 144, 501, 565, 1113, 2243, 2376, 3928]),
(1, [181, 1934, 2010, 4255]),
(11, [0, 1, 8, 18, 19, 97, 571, 1437, 1810, 2341, 2542, 2653, 3999]),
(1, [10, 34, 414, 2990, 3315, 4201]),
(4, [1, 5, 6, 9, 29, 64, 67, 86, 814, 982, 2668, 2884, 3616, 3741]),
(1, [398, 627, 1491, 1705, 3162, 3256, 3494, 3824]),
(3, [0, 3, 10, 42, 49, 134, 623, 984, 1603, 2160, 3860, 3923]),
(1, [4, 19, 88, 124, 732, 1874, 2116, 2461, 2793, 3004, 3168, 3628]),
(2, [1, 5, 16, 1155, 2203, 3304, 3352, 4140]),
(1, [7, 10, 21, 144, 2664, 2699, 3493, 4173]),
(1, [0, 1, 143, 2922, 3276, 3525, 3581, 3904]),
(1, [51, 79, 223, 553, 982, 2742, 3818, 4115]),
(6, [0, 3, 4, 5, 10, 12, 17, 19, 41, 52, 64, 97, 109, 266, 325, 683, 740, 1759, 2550, 2762, 3842]),
(1, [830, 1799, 2341, 4276]),
(1, [0, 1, 72, 709, 735, 3212, 3336, 3836, 3958]),
(1, [10, 130, 1925, 2036, 2875, 2955, 3713, 4043]),
(2, [1, 5, 211, 278, 2422, 3031, 3670, 3721, 3867]),
(1, [4, 19, 25, 53, 78, 2151, 2297, 2459, 3287, 3497, 4004]),
(21, [0, 1, 7, 9, 10, 13, 30, 74, 86, 144, 152, 565, 682, 982, 1689, 1769, 1814, 2063, 2439, 2851, 3359]),
(1, [4328]),
(8, [0, 1, 5, 6, 64, 115, 135, 359, 814, 2463, 2561, 3153, 3283, 4015]),
(1, [10, 2395, 2848, 3768, 3941, 3943]),
(1, [0, 1, 4, 19, 31, 97, 569, 968, 1178, 2699, 3335, 3506, 3571, 3579]),
(1, [362, 2437, 2485, 3341, 4252]),
(6, [3, 5, 8, 10, 18, 23, 45, 109, 228, 571, 1845, 2341, 2654, 3177, 3220, 3918]),
(1, [42, 623, 745, 982, 1320, 1691, 2160, 2897, 3130, 4151]),
(1, [0, 1, 56, 251, 1069, 3264, 3892, 4194]),
(1, [4, 7, 10, 19, 28, 41, 57, 99, 144, 192, 266, 501, 800, 1113, 1546, 2696, 3797, 3843]),
(2, [0, 1, 5, 32, 64, 79, 291, 410, 996, 1231, 1860, 2503, 2742, 2978, 3214, 3232, 3295]),
(1, [1003, 1849, 2518, 3633, 3820, 4133]),
(3, [0, 3, 10, 14, 33, 620, 732, 2543, 2676, 3168, 3190, 3317, 3385, 3474]),
(1, [3349, 3995, 4236]),
(2, [1, 4, 5, 9, 12, 19, 46, 59, 86, 97, 114, 502, 740, 982, 2368, 2575, 2668, 2914, 4049]),
(1, [10, 4066, 4266]),
(1, [0, 1, 103, 508, 3813, 3879, 4197]),
(1, [2341, 2699, 3361, 3746, 4220]),
(12, [1, 3, 5, 6, 7, 10, 11, 20, 64, 109, 144, 209, 565, 814, 1759, 1825, 2243, 2844, 3131, 4039]),
(1, [4, 16, 19, 1155, 2003, 3352, 4080, 4137]),
(1, [0, 1, 2193, 2228, 3084, 3676, 3809, 4124]),
(1, [10, 74, 982, 1814, 2443, 2919, 3255, 4019, 4020]),
(2, [1, 5, 34, 737, 762, 1192, 2460, 2990, 3315, 3388, 4166]),
(1, [4361]),
(3, [0, 3, 4, 10, 17, 19, 25, 35, 41, 53, 78, 97, 266, 284, 431, 683, 1467, 2046, 2297, 2417, 2444, 2522, 2633, 2649, 3067]),
(1, [1962, 2071, 3178, 3328, 4082, 4093]),
(2, [0, 1, 5, 42, 64, 87, 134, 623, 984, 1603, 2160, 2916, 3534, 3730, 4003]),
(1, [7, 10, 79, 144, 527, 1406, 1711, 2454, 2742, 3196, 3659, 4135]),
(1, [0, 1, 8, 9, 18, 86, 571, 982, 2341, 2752, 3018, 3313, 3767, 4057]),
(1, [4, 19, 63, 278, 804, 1668, 2226, 3036, 3670, 3839, 4065]),
(78, [3, 10, 15, 21, 36, 109, 416, 569, 1178, 2277, 2699, 2910, 3357, 3414, 3493, 3496]),
(1, [1123, 2205, 2868, 4089, 4230]),
(1, [0, 1, 2393, 2945, 3183, 3451, 3749, 3779, 3938]),
(1, [10, 2929, 3003, 3521, 3592, 4246]),
(4, [0, 1, 4, 5, 6, 12, 19, 52, 64, 97, 359, 740, 814, 1059, 2463, 2620, 2762, 3134, 3681, 3937]),
(1, [732, 982, 3168, 4334]),
(9, [0, 1, 3, 7, 10, 28, 37, 57, 92, 144, 271, 501, 544, 556, 565, 1113, 2376, 4036, 4091]),
(1, [2189, 2501, 2770, 3717, 4062, 4143]),
(2, [1, 5, 22, 1213, 1579, 1620, 2240, 2875, 3227, 3557, 3713, 4058]),
(11, [10, 19, 41, 45, 66, 266, 330, 1437, 1810, 2341, 2542, 2653, 3177, 3922, 3927]),
(1, [0, 1, 38, 2416, 3901, 3913, 3949, 4038]),
(1, [966, 1271, 4366]),
(42, [0, 5, 9, 10, 13, 30, 64, 74, 86, 109, 350, 636, 682, 982, 1405, 1759, 1814, 2668, 3360, 3616, 3917]),
(1, [880, 2699, 4114, 4279]),
(1, [0, 1, 4, 19, 79, 97, 239, 410, 2503, 2563, 2674, 2742, 2749, 3740, 3753, 3822]),
(19, [10, 42, 144, 623, 2160, 3923, 4292]),
(2, [1, 5, 39, 241, 757, 2848, 2944, 3240, 3259, 3768, 4187]),
(1, [174, 441, 3519, 4345]),
(3, [0, 3, 10, 16, 69, 586, 656, 1155, 2203, 3304, 3352, 3452, 3841, 4055]),
(1, [4, 19, 25, 46, 53, 78, 114, 502, 845, 982, 1086, 1255, 1586, 2284, 2297, 2426, 2575, 2849, 3602, 3931]),
(4, [1, 5, 6, 8, 18, 23, 64, 571, 814, 877, 1922, 2341, 3220, 3858, 3863, 3997]),
(1, [10, 1583, 3581, 3904, 4026, 4195]),
(1, [0, 1, 40, 2304, 2358, 2797, 3314, 3603, 3615, 3877, 4001]),
(1, [71, 455, 1356, 2387, 3865, 4316]),
(6, [1, 3, 4, 5, 7, 10, 11, 12, 17, 19, 41, 97, 109, 144, 192, 266, 325, 565, 683, 740, 1546, 2243, 2415, 2550, 2696, 3309, 3364, 3617]),
(1, [4409]),
(1, [0, 1, 9, 86, 569, 982, 1178, 2699, 3572, 3921, 3932, 4092]),
(1, [10, 709, 1176, 3212, 3958, 4307]),
(2, [0, 1, 5, 14, 64, 732, 3168, 3385, 3439, 4042, 4205]),
(1, [4, 19, 34, 358, 2473, 2990, 3315, 3584, 3976, 4198]),
(93, [0, 3, 211, 278, 1518, 1916, 2422, 2678, 3031, 3099, 3670, 3853, 4017]),
(1, [79, 2176, 2341, 2742, 4174, 4263]),
(2, [1, 5, 303, 560, 840, 2997, 3464, 3709, 4066, 4172]),
(1, [7, 10, 28, 57, 74, 144, 501, 982, 1113, 1689, 1814, 2063, 3359, 3460, 4257]),
(1, [0, 1, 4, 19, 42, 97, 134, 389, 526, 623, 984, 1603, 2160, 2168, 3688, 3832, 3872, 3882]),
(1, [1456, 2533, 4395]),
(24, [3, 5, 6, 10, 24, 43, 64, 109, 115, 359, 814, 1759, 2463, 2561, 3131, 3153, 3548, 3772, 3970]),
(1, [3200, 3966, 4343]),
(1, [0, 1, 76, 1100, 1670, 1674, 1828, 3758, 4054, 4251]),
(1, [4, 10, 19, 21, 31, 41, 266, 900, 2699, 2804, 3493, 3506, 3579, 3925, 4014]),
(2, [1, 5, 9, 44, 86, 982, 2520, 2668, 2861, 3265, 3443, 3755, 3838, 4020]),
(1, [3181, 3469, 4373]),
(3, [0, 1, 3, 7, 8, 10, 18, 45, 144, 565, 571, 1511, 1845, 2028, 2341, 2654, 3177, 3355, 3641, 4171]),
(1, [1273, 4426]),
(2, [0, 1, 4, 5, 12, 19, 25, 52, 53, 64, 78, 97, 284, 490, 740, 1495, 1643, 1900, 2297, 2729, 2762, 3067, 3418, 4160]),
(1, [10, 56, 251, 1069, 3264, 3892, 4033, 4261]),
(1, [0, 1, 3303, 3990, 4029, 4281]),
(1, [16, 982, 1155, 1801, 3352, 3992, 4319]),
(6, [3, 5, 10, 26, 79, 109, 291, 410, 646, 712, 996, 1231, 1406, 1711, 1820, 2190, 2406, 2482, 2503, 2742, 2978, 3081, 3196, 3736]),
(1, [4, 19, 923, 2875, 3229, 3713, 4148, 4239]),
(1, [0, 1, 471, 1089, 4011, 4099, 4284]),
(1, [7, 10, 33, 144, 620, 732, 2967, 3168, 3190, 3317, 4315]),
(52, [1, 6, 15, 64, 569, 814, 1178, 1261, 2673, 2699, 2794, 2873, 3184, 3374, 3414, 3637, 3982]),
(1, [42, 80, 623, 1290, 2160, 2341, 4391]),
(21, [0, 4, 9, 10, 13, 17, 19, 30, 41, 46, 74, 81, 86, 97, 114, 266, 502, 682, 683, 982, 1814, 2029, 2209, 2368, 2575, 2914, 3119, 3582, 3898]),
(1, [3300, 3742, 3800, 4106, 4248]),
(2, [1, 5, 27, 2929, 3003, 3032, 3592, 3827, 3891, 4221]),
(1, [10, 103, 3643, 4197, 4311]),
(1, [0, 1, 116, 632, 3299, 3601, 3644, 3894, 4283]),
(1, [4, 19, 82, 208, 2631, 2848, 3689, 3768, 4034, 4235]),
(18, [0, 3, 5, 7, 10, 11, 20, 28, 37, 57, 64, 92, 109, 144, 501, 565, 1113, 1346, 1759, 1825, 2040, 2137, 2243, 2376, 2844, 3043, 3834, 3928]),
(1, [278, 719, 982, 3246, 3670, 4368]),
(1, [0, 1, 181, 980, 1934, 2010, 3812, 4217, 4255]),
(1, [10, 84, 1779, 2065, 2193, 2228, 4023, 4124, 4244]),
(22, [1, 5, 8, 12, 18, 19, 23, 97, 571, 740, 1437, 1651, 1810, 2002, 2341, 2542, 2653, 3220, 3704, 3947, 3999]),
(1, [79, 1736, 2699, 2742, 3150, 3873, 4192, 4211]),
(3, [0, 3, 10, 34, 47, 414, 562, 737, 1869, 2352, 2460, 2602, 2990, 3315, 3388, 3876, 4201]),
(1, [1739, 4454]),
(4, [0, 1, 5, 6, 9, 29, 64, 67, 86, 359, 814, 982, 1682, 1957, 2321, 2463, 2668, 2884, 3616, 3665, 3741, 4044]),
(1, [4, 7, 10, 19, 25, 35, 41, 53, 78, 144, 192, 266, 431, 1546, 1977, 2046, 2297, 2522, 2649, 2696, 2815, 3234, 3889, 4075]),
(1, [0, 1, 48, 398, 627, 1491, 1705, 1992, 2977, 3162, 3256, 3494, 3824, 4253]),
(1, [2800, 3005, 3427, 3766, 3771, 4002, 4242]),
(6, [3, 5, 10, 42, 49, 109, 134, 623, 984, 1023, 1603, 2160, 2525, 2916, 3257, 3534, 3860, 3923, 3948]),
(1, [380, 1268, 3855, 4005, 4352]),
(1, [0, 1, 4, 14, 19, 88, 97, 124, 732, 1347, 1874, 2116, 2461, 2793, 3004, 3168, 3385, 3628, 4245]),
(1, [10, 45, 74, 982, 1814, 2341, 2752, 2989, 3177, 3313, 3767, 4070, 4163]),
(2, [0, 1, 5, 16, 50, 64, 157, 1135, 1155, 2203, 3304, 3352, 3660, 3692, 4073, 4140]),
(1, [1984, 2727, 4161, 4219, 4243]),
(3, [0, 1, 3, 7, 10, 21, 144, 416, 565, 569, 1178, 1188, 2664, 2699, 3053, 3357, 3493, 4104, 4173]),
(1, [4, 19, 159, 504, 2418, 2546, 3627, 4066, 4159, 4210]),
(2, [1, 5, 143, 2922, 3276, 3525, 3581, 3904, 4312]),
(1, [10, 852, 1868, 3451, 3749, 3779, 3886, 4296]),
(1, [0, 1, 9, 51, 79, 86, 223, 337, 410, 553, 982, 1057, 2174, 2503, 2742, 3818, 4115, 4228]),
(1, [91, 3384, 4455]),
(12, [3, 4, 5, 6, 10, 12, 17, 19, 41, 52, 64, 97, 109, 266, 325, 683, 740, 814, 1059, 1759, 2550, 2762, 2870, 3131, 3681, 3842, 4107]),
(1, [1368, 1839, 1917, 2741, 3956, 4053, 4077, 4224]),
(1, [0, 1, 8, 18, 571, 830, 1799, 2341, 2718, 3163, 3567, 3711, 3833, 4276]),
(1, [7, 10, 28, 57, 144, 229, 501, 544, 1113, 2353, 4091, 4359]),
(2, [1, 5, 72, 129, 709, 735, 1306, 3016, 3212, 3336, 3591, 3836, 3958, 4216]),
(1, [4, 19, 46, 93, 114, 502, 728, 792, 982, 2575, 3837, 4020, 4118, 4208]),
(3, [0, 3, 10, 22, 130, 1213, 1620, 1925, 2036, 2875, 2955, 3557, 3713, 3845, 4043, 4083]),
(1, [42, 623, 1099, 2160, 2699, 4138, 4157, 4273]),
(2, [0, 1, 5, 64, 211, 278, 2422, 3031, 3670, 3721, 3867, 4318]),
(1, [10, 94, 841, 1545, 2416, 3751, 3888, 3901, 3949, 4250]),
(1, [0, 1, 4, 19, 25, 53, 78, 97, 284, 405, 2151, 2297, 2459, 3067, 3287, 3497, 3850, 4004, 4185]),
(1, [2269, 2474, 4467]),
(42, [1, 5, 7, 9, 10, 11, 13, 30, 74, 86, 109, 144, 152, 350, 565, 682, 982, 1689, 1769, 1814, 2063, 2243, 2439, 2668, 2851, 3291, 3359, 3360, 3438, 3881]),
(1, [732, 2341, 3146, 3168, 4085, 4202, 4260]),
(1, [0, 1, 96, 326, 2106, 4297, 4328]),
(1, [4, 10, 19, 41, 79, 171, 239, 266, 1406, 1639, 1711, 2742, 3196, 3202, 3382, 3456, 3514, 3740, 3822, 3957]),
(16, [1, 5, 6, 54, 64, 115, 135, 359, 814, 2463, 2561, 3153, 3283, 3936, 4015, 4259]),
(1, [4090, 4445]),
(3, [0, 3, 10, 241, 757, 2395, 2705, 2755, 2839, 2848, 2944, 3240, 3768, 3941, 3943, 4069]),
(1, [34, 982, 2990, 3315, 3517, 3924, 4371]),
(26, [1, 4, 12, 15, 19, 31, 97, 569, 740, 968, 1178, 1397, 2356, 2699, 3335, 3414, 3506, 3571, 3579, 4233]),
(1, [7, 10, 16, 144, 586, 656, 1155, 2246, 2571, 3352, 3967, 4055, 4299]),
(1, [0, 1, 55, 362, 2437, 2485, 3341, 4252, 4329]),
(1, [3239, 4473]),
(6, [0, 3, 5, 8, 10, 18, 23, 45, 64, 109, 228, 571, 1759, 1845, 2341, 2654, 2707, 3177, 3220, 3631, 3918, 3997, 4037]),
(1, [4, 19, 177, 2929, 3003, 3485, 3512, 3592, 3940, 4176, 4188]),
(1, [0, 1, 9, 42, 86, 134, 310, 623, 745, 982, 984, 1320, 1603, 1691, 1737, 2160, 2897, 3130, 4151, 4274]),
(1, [10, 40, 179, 1956, 2023, 2304, 2358, 2797, 3314, 3346, 3472, 3877, 4132, 4168]),
(2, [1, 5, 56, 251, 1002, 1069, 3264, 3892, 4194, 4327]),
(1, [425, 2162, 3739, 4466]),
(9, [0, 3, 4, 7, 10, 17, 19, 28, 37, 41, 57, 92, 97, 99, 144, 192, 266, 501, 565, 683, 800, 1113, 1540, 1546, 2376, 2696, 3375, 3447, 3617, 3651, 3797, 3843]),
(1, [2540, 2980, 4472]),
(68, [1, 5, 32, 64, 79, 291, 410, 814, 996, 1231, 1860, 1932, 2503, 2742, 2978, 3214, 3232, 3295, 4314]),
(1, [10, 21, 74, 982, 1814, 2699, 3493, 3921, 3932, 4111, 4268]),
(1, [0, 1, 142, 379, 1003, 1020, 1849, 2518, 3633, 3819, 3820, 3945, 4120, 4133]),
(11, [19, 25, 53, 78, 1437, 1634, 1810, 2297, 2341, 2542, 2653, 3228, 3467, 3588, 3596, 3606, 3773, 4131]),
(6, [3, 5, 10, 14, 33, 58, 109, 620, 732, 2543, 2554, 2676, 3019, 3168, 3190, 3317, 3385, 3403, 3474, 3987, 4042]),
(1, [2497, 4125, 4453]),
(1, [0, 1, 3349, 3446, 3476, 3700, 3995, 4214, 4236]),
(31, [7, 144, 278, 1518, 1916, 3454, 3670, 4017, 4375]),
(2, [0, 1, 4, 5, 9, 12, 19, 46, 52, 59, 64, 86, 97, 114, 502, 740, 982, 2368, 2575, 2668, 2762, 2914, 3616, 3968, 4049, 4149]),
(1, [3671, 4475]),
(3, [0, 3, 10, 60, 188, 303, 2997, 3022, 3380, 3709, 4066, 4101, 4266]),
(1, [262, 1789, 2607, 3663, 3846, 3902, 4180, 4289]),
(2, [1, 5, 103, 146, 508, 2556, 2950, 3143, 3186, 3508, 3813, 3879, 4139, 4197]),
(1, [4, 10, 19, 41, 42, 104, 266, 389, 623, 1107, 2160, 2168, 3155, 3688, 3832, 3923, 4102, 4204]),
(1, [0, 1, 8, 18, 569, 571, 1178, 2049, 2341, 2699, 3260, 3361, 3491, 3746, 3912, 3952, 4220]),
(1, [982, 2317, 2658, 2875, 3713, 3793, 4419]),
(12, [0, 1, 3, 5, 6, 7, 10, 11, 20, 24, 64, 109, 144, 209, 359, 565, 814, 1759, 1825, 2243, 2463, 2844, 3131, 3772, 4039, 4275]),
(1, [79, 948, 2570, 2742, 3593, 3828, 4439]),
(1, [0, 1, 4, 16, 19, 97, 1155, 2003, 2203, 3106, 3280, 3304, 3344, 3352, 4080, 4137, 4165]),
(1, [10, 76, 724, 1674, 2369, 3402, 3478, 4251, 4340]),
(2, [1, 5, 61, 2193, 2228, 2455, 2574, 3084, 3676, 3809, 3977, 4124, 4241]),
(1, [269, 1815, 3453, 3950, 4461]),
(21, [0, 3, 9, 10, 13, 30, 74, 86, 682, 982, 1814, 2443, 2520, 2861, 2919, 2963, 3255, 3265, 4019, 4020, 4207]),
(1, [4, 19, 1911, 3516, 3581, 3785, 3904, 4087, 4167, 4191]),
(2, [0, 1, 5, 34, 64, 428, 737, 762, 1192, 2146, 2460, 2990, 3315, 3319, 3388, 4166, 4303]),
(1, [7, 10, 28, 45, 57, 144, 501, 1113, 1511, 1942, 2028, 2341, 3177, 3355, 3641, 3695, 4016, 4288]),
(1, [0, 1, 1391, 2181, 3327, 3507, 3980, 4122, 4361]),
(1, [108, 732, 1344, 1948, 2699, 3168, 4147, 4247, 4290]),
(6, [3, 4, 5, 10, 12, 17, 19, 25, 35, 41, 53, 78, 97, 109, 266, 284, 325, 431, 683, 740, 893, 1467, 1643, 2046, 2297, 2417, 2444, 2522, 2550, 2633, 2649, 2729, 3067, 3418, 3776, 4050])
]
def entry (k : ℕ) : ℕ × List ℕ := bounds[k-1]?.getD (0,[])
def root (k : ℕ) : ℕ := (entry k).1
def tailPrimes (k : ℕ) : List ℕ := (entry k).2.map (primeAt certificates)

def validBound (k : ℕ) : Prop :=
    (∀ j ∈ (entry k).2, j < certificates.size * 48) ∧
    (tailPrimes k).Nodup ∧
    4 * (root k)^2 * (tailPrimes k).prod + 1 = 5^k ∧
    0 < root k ∧ root k ≤ 93 ∧ (root k = 93 ↔ k = 186)

instance (k : ℕ) : Decidable (validBound k) := by
  unfold validBound
  infer_instance




set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem boundsCheckPart0 (b : ℕ) (l : 0 ≤ b) (u : b < 24) :
    blockCheck (fun i => validBound (i+1)) 10 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem boundsCheckPart1 (b : ℕ) (l : 24 ≤ b) (u : b < 30) :
    blockCheck (fun i => validBound (i+1)) 10 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem boundsCheckValid (i : ℕ) (hi : i < 300) : (fun i => validBound (i+1)) i := by
  apply block_point (P := (fun i => validBound (i+1))) (by decide : 0 < 10)
  have h : i/10 < 30 := by omega
  by_cases h0 : i/10 < 24
  · exact boundsCheckPart0 _ (by omega) h0
  exact boundsCheckPart1 _ (by omega) h
theorem rootDvd {n b c : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hc : Squarefree c) (hd : n^2 ∣ b^2 * c) : n ∣ b := by
  have h0 : c ≠ 0 := hc.ne_zero
  have H := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd
  apply (Nat.factorization_le_iff_dvd hn.ne' hb.ne').mp
  intro p
  have h := H p
  rw [Nat.factorization_mul (by positivity) h0, Nat.factorization_pow,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at h
  have := hc.natFactorization_le_one p
  omega

theorem fromTable {n b c L : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : Squarefree c)
    (eq : 4 * b^2 * c + 1 = 5^L) :
    4 * n^2 ∣ 5^L - 1 ↔ n ∣ b := by
  rw [← eq,Nat.add_sub_cancel, mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
  exact ⟨rootDvd hn hb hc, fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _⟩

theorem exactBound {k : ℕ} (h : 1 ≤ k) (ht : k ≤ 300) :
    (∀ n : ℕ, 0 < n → (4*n^2 ∣ 5^k-1 ↔ n ∣ root k)) ∧
    0 < root k ∧ root k ≤ 93 ∧ (root k = 93 ↔ k = 186) := by
  have hv : validBound k := by
    have H := boundsCheckValid (k-1) (by omega)
    change validBound (k-1+1) at H
    rwa [Nat.sub_add_cancel h] at H
  obtain ⟨hidx,hdist,heq,hb,hrest⟩ := hv
  refine ⟨?_, hb, hrest⟩
  have hp : ∀ p ∈ tailPrimes k, Nat.Prime p := by
    intro p hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact prime_of_certificates allCertificates j (hidx j hj)
  have hn0 : (tailPrimes k).prod ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_add] at heq
    have : 1 < (5:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    omega
  have hsq : Squarefree (tailPrimes k).prod := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList hn0]
    exact (Nat.primeFactorsList_unique rfl hp).nodup_iff.mp hdist
  intro n hn
  exact fromTable hn hb hsq heq


def step (n c : ℕ) : ℕ :=
  if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n^2) / 5 else 0

theorem carry {n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1) (r : ℕ)
    (h : (step n)^[r] 1 ≠ 0) :
    (step n)^[r] 1 ≤ n^2 ∧ 5^r * (step n)^[r] 1 ≡ 1 [MOD 4*n^2] := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact ⟨Nat.succ_le_of_lt (by positivity), Nat.ModEq.rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    let c := (step n)^[r] 1
    change step n c ≠ 0 at h
    have hc : c ≠ 0 := fun e => h (by rw [e]; rfl)
    obtain ⟨hc',he⟩ := ih hc
    change c ≤ n^2 at hc'
    have hstep : step n c ≤ n^2 ∧ 5 * step n c ≡ c [MOD 4*n^2] := by
      unfold step at h ⊢
      split_ifs at h ⊢ with hz ho
      · exact ⟨by omega, by rw [show 5 * (c / 5) = c by omega]⟩
      · refine ⟨by omega, ?_⟩
        rw [show 5 * ((c + 4 * n^2) / 5) = (4*n^2)*1 + c by omega]
        exact Nat.ModEq.modulus_mul_add
      · contradiction
    rw [pow_succ 5, mul_assoc]
    exact ⟨hstep.1, (hstep.2.mul_left _).trans he⟩

/-- Return gives small representatives of *both* a power and its inverse. -/
theorem smallPair {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) (r : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ n^2 ∧ 0 < b ∧ b ≤ n^2 ∧
      5^r ≡ a [MOD 4*n^2] ∧ 5^r * b ≡ 1 [MOD 4*n^2] := by
  have hne := R_mo_501888_R2_H2_R1_H1_R1.avoid_zero (f := step n) (by rfl) hN hr
  let s := N*r-r
  have ht : r+s = N*r := Nat.add_sub_of_le (Nat.le_mul_of_pos_left r hN)
  have hr' : (step n)^[r+s] 1 = 1 := by
    rw [ht, Function.iterate_mul]
    exact Function.iterate_fixed hr r
  have hv := (carry hn hs (r+s) (hne _)).2
  rw [hr', mul_one, pow_add] at hv
  obtain ⟨hu,hu'⟩ := carry hn hs s (hne _)
  obtain ⟨hw,hw'⟩ := carry hn hs r (hne _)
  refine ⟨_, _, Nat.pos_of_ne_zero (hne s), hu, Nat.pos_of_ne_zero (hne r), hw, ?_, hw'⟩
  have h₁ := hu'.symm.mul_left (5^r)
  rw [mul_one, ← mul_assoc] at h₁
  exact h₁.trans (by simpa only [one_mul] using hv.mul_right ((step n)^[s] 1))

/-- Near the identity, inversion is linear. Small residues then force equality.
There is no cutoff on N, n or r in this implication. -/
theorem rigidity {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) {r : ℕ}
    (hd : 2*n ∣ 5^r-1) : 4*n^2 ∣ 5^r-1 := by
  obtain ⟨a,b,ha,ha',hb,hb',hx,hy⟩ := smallPair hn hs hN hr r
  have hsq : 4*n^2 ∣ (5^r-1)^2 := by
    rw [show 4*n^2 = (2*n)^2 by ring]
    exact pow_dvd_pow_of_dvd hd 2
  have hpos : 0 < (5:ℕ)^r := by positivity
  have hlin : 5^r * 5^r + 1 ≡ 2 * 5^r [MOD 4*n^2] := by
    have e : 5^r * 5^r + 1 = (5^r-1)^2 + 2 * 5^r := by
      generalize (5:ℕ)^r = u at hpos ⊢
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [e]
    simpa only [zero_add] using hsq.modEq_zero_nat.add_right (2 * 5^r)
  have eq : a + b ≡ 2 [MOD 4*n^2] := calc
    a + b ≡ 5^r + b [MOD 4*n^2] := hx.symm.add_right _
    _ ≡ (5^r * 5^r + 1) * b [MOD 4*n^2] := by
      rw [add_mul, one_mul, mul_assoc]
      simpa only [mul_one] using (hy.symm.mul_left (5^r)).add_right b
    _ ≡ (2 * 5^r) * b [MOD 4*n^2] := hlin.mul_right _
    _ ≡ 2 [MOD 4*n^2] := by
      rw [mul_assoc]
      simpa only [mul_one] using hy.mul_left 2
  have ab := eq.eq_of_lt_of_lt (by omega) (by omega)
  rw [show a = 1 by omega] at hx
  exact hx.symm.dvd'

theorem liftAux {n r p : ℕ} (hn : 0 < n) (hr : 0 < r) (hp : p.Prime)
    (hd : p ∣ 5^r-1) :
    (5^(r*(2*n))-1).factorization p =
    (5^r-1).factorization p + (2*n).factorization p := by
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      pow_mul]
  have h5 : 1 < (5:ℕ)^r := Nat.one_lt_pow hr.ne' (by decide)
  have hne : ¬p ∣ 5^r := by
    intro h
    have ht : p ∣ 1 := by
      simpa only [Nat.sub_sub_self h5.le] using Nat.dvd_sub h hd
    exact hp.not_dvd_one ht
  rcases hp.eq_two_or_odd with he|ho
  · subst p
    have h4 : 5^r ≡ 1 [MOD 4] := by
      simpa using (show 5 ≡ 1 [MOD 4] by decide).pow r
    have hm : 5^r % 4 = 1 := h4
    have hv : padicValNat 2 (5^r+1) = 1 := by
      have h := fun l : ℕ => (padicValNat_dvd_iff_le (p := 2) (n := l)
        (show 5^r+1 ≠ 0 by omega))
      have hlo := (h 1).mp (by norm_num; omega)
      have hhi : ¬ 2 ≤ padicValNat 2 (5^r+1) := mt (h 2).mpr (by norm_num; omega)
      omega
    have hu := padicValNat.pow_two_sub_one h5 hne (n := 2*n) (by positivity) (even_two_mul _)
    omega
  · let _ : Fact p.Prime := ⟨hp⟩
    simpa only [one_pow] using padicValNat.pow_sub_pow (Nat.odd_iff.mpr ho) h5 hd hne (n := 2*n) (by positivity)

/-- The period already occurs modulo the product of the distinct odd primes
dividing n. This works for arbitrary positive N and arbitrary exponents r. -/
theorem primeRigidity {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) {r : ℕ} (h : 0 < r)
    (hd : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 5^r-1) :
    4*n^2 ∣ 5^r-1 := by
  have hpos : 0 < 5^(r*(2*n))-1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have hq : ∀ p : ℕ, p.Prime → p ∣ 2*n →
      (5^(r*(2*n))-1).factorization p =
      (5^r-1).factorization p + (2*n).factorization p := by
    intro p hp hv
    apply liftAux hn h hp
    rcases hp.dvd_mul.mp hv with h2|hn'
    · have hh : 5^r ≡ 1 [MOD 2] := by
        simpa using (show 5 ≡ 1 [MOD 2] by decide).pow r
      exact dvd_trans h2 hh.symm.dvd'
    · exact hd p hp hn'
  have h2 : 2*n ∣ 5^(r*(2*n))-1 := by
    apply (Nat.factorization_le_iff_dvd (by positivity) hpos.ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hv : p ∣ 2*n
      · rw [hq p hp hv]
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hv]
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      omega
  have h4 := rigidity hn hs hN hr h2
  rw [show 4*n^2 = (2*n)^2 by ring] at h4
  apply rigidity hn hs hN hr
  have h5 : 0 < 5^r-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow h.ne' (by decide))
  apply (Nat.factorization_le_iff_dvd (by positivity) h5.ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases hv : p ∣ 2*n
    · have hle := (Nat.factorization_le_iff_dvd (by positivity) hpos.ne').mpr h4 p
      rw [hq p hp hv, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hv]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

def candidates : List ℕ := [4,6,9,11,14,16,19,21,24,26,31,34,39]

def residueCase (n : ℕ) : Prop := 1 < n ∧ n^2 % 5 = 1

instance (n : ℕ) : Decidable (residueCase n) := by unfold residueCase; infer_instance

def spectrum : List ℕ := [1, 2, 3, 4, 6, 8, 9, 11, 12, 16, 18, 19, 21, 22, 24, 26, 31, 42, 52, 68, 78, 93]

def exampleIndex (b : ℕ) : ℕ := [0, 1, 4, 6, 16, 0, 12, 0, 64, 54, 0, 55, 48, 0, 0, 0, 256, 0, 108, 171, 0, 42, 220, 0, 192, 0, 52, 0, 0, 0, 0, 93, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 186][b]?.getD 0

set_option maxRecDepth 12000 in
theorem hasExample : ∀ b ∈ spectrum, 1 ≤ exampleIndex b ∧ exampleIndex b ≤ 300 ∧
    root (exampleIndex b) = b := by decide +kernel

set_option maxRecDepth 12000 in
theorem isOnList (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 300) : root r ∈ spectrum := by
  have hs : (List.range 300).all (fun j => decide (root (j+1) ∈ spectrum)) = true := by
    decide +kernel
  have hv := of_decide_eq_true ((List.all_eq_true.mp hs) (r-1) (List.mem_range.mpr (by omega)))
  rwa [Nat.sub_add_cancel hl] at hv

def candRow (n : ℕ) : Prop :=
  (n ∈ candidates ↔ residueCase n ∧ spectrum.any (fun b => decide (n ∣ b)) = true) ∧
  (n ∈ candidates → (step n)^[4] 1 = 0 ∧
    ((step n)^[3] 1 ≠ 0 ↔ n = 16 ∨ n = 34))

instance (n : ℕ) : Decidable (candRow n) := by unfold candRow; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem candidatesChecked (n : ℕ) (hn : n ≤ 93) : candRow n := by
  have h : (List.range 94).all (fun i => decide (candRow i)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) n (List.mem_range.mpr (by omega)))

/-- The last digit and the square divisibility test have exactly thirteen
nontrivial survivors. Four iterations suffice and are necessary. -/
theorem classified (n : ℕ) :
    (n ∈ candidates ↔ residueCase n ∧ ∃ r : ℕ, 1 ≤ r ∧ r ≤ 300 ∧ 4*n^2 ∣ 5^r-1) ∧
    (n ∈ candidates → (step n)^[4] 1 = 0 ∧
       ((step n)^[3] 1 ≠ 0 ↔ n = 16 ∨ n = 34)) := by
  have small : n ∈ candidates → n ≤ 93 :=
    (by decide +kernel : ∀ v ∈ candidates, v ≤ 93) n
  refine ⟨⟨?_,?_⟩, fun hn => (candidatesChecked n (small hn)).2 hn⟩
  · intro hn
    obtain ⟨hc,hf⟩ := (candidatesChecked n (small hn)).1.mp hn
    obtain ⟨b,hb,hd⟩ := List.any_eq_true.mp hf
    obtain ⟨hl,hu,he⟩ := hasExample b hb
    refine ⟨hc,exampleIndex b,hl,hu,?_⟩
    apply ((exactBound hl hu).1 n (by have := hc.1; omega)).mpr
    rw [he]
    exact of_decide_eq_true hd
  · rintro ⟨hc,k,hl,hu,hd⟩
    obtain ⟨he,hpos,hb,_⟩ := exactBound hl hu
    have hv := (he n (by have := hc.1; omega)).mp hd
    have hn := (Nat.le_of_dvd hpos hv).trans hb
    apply (candidatesChecked n hn).1.mpr
    exact ⟨hc,List.any_eq_true.mpr ⟨root k,isOnList k hl hu,decide_eq_true hv⟩⟩

/-- The return time need not be bounded. Every positive exponent through
300 fails to give 1 modulo at least one prime factor of n. -/
theorem periodLower {N n : ℕ} (hn : 1 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 300) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p ∣ 5^r-1 := by
  by_contra! h
  have hd := primeRigidity (by omega : 0 < n) hs hN hr hl h
  have hm := (classified n).1.mpr ⟨⟨hn,hs⟩,r,hl,hu,hd⟩
  exact R_mo_501888_R2_H2_R1_H1_R1.avoid_zero (f := step n) (by rfl)
    hN hr 4 ((classified n).2 hm).1

theorem finiteCase {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) (hu : N ≤ 300) : n = 1 := by
  by_contra hn'
  obtain ⟨p,_,hp,hfail⟩ := periodLower (by omega : 1 < n) hs hN hr N hN hu
  have hd := (carry hn hs N (by rw [hr]; decide)).2
  rw [hr,mul_one] at hd
  exact hfail (dvd_trans (dvd_mul_of_dvd_right (dvd_pow hp (by decide : 2 ≠ 0)) 4) hd.symm.dvd')
theorem deletedDigits {N n : ℕ} (a : ℕ → ℕ) (hN : 0 < N) (hn : 0 < n)
    (ha : ∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5^N - 1 = n^2 * ∑ i ∈ Finset.Icc 1 N, a i * 5^(N-i))
    (hu : N ≤ 300) :
    n = 1 ∧ ∀ i ∈ Finset.Icc 1 N, a i = 4 := by
  have h5 : n%5 = 1 ∨ n%5 = 4 := by
    by_contra hh
    exact R_mo_501888_R2.special_case N n a hN hn ha (by omega) he
  have hs : n^2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases h5 with h|h <;> rw [h]
  have hr : (step n)^[N] 1 = 1 := by
    apply R_mo_501888_R2_H2_R1_H1_R1.read_word n hs a N 1 ha
    have : 0 < 5^N := by positivity
    omega
  have eq := finiteCase hn hs hN hr hu
  refine ⟨eq, ?_⟩
  intro i hi
  rcases ha i hi with hz|hf
  · exfalso
    have hlt : (∑ j ∈ Finset.Icc 1 N, a j * 5^(N-j)) <
        ∑ j ∈ Finset.Icc 1 N, 4 * 5^(N-j) := by
      apply Finset.sum_lt_sum
      · exact fun j hj => Nat.mul_le_mul_right _ (by rcases ha j hj with h|h <;> omega)
      · refine ⟨i,hi,?_⟩
        rw [hz,zero_mul]
        positivity
    rw [eq,one_pow,one_mul] at he
    have := R_mo_501888_R2.all_four_sum N
    omega
  · exact hf


end OMA.OddWord

theorem result : OMA.R_mo_501888_R2_H2_R1_H1_R1.H1 := by
  intro n hn _ h5 _ k hk ht hr
  have hs : n^2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases h5 with h|h <;> rw [h]
  change (OMA.OddWord.step n)^[k] 1 = 1 at hr
  have := OMA.OddWord.finiteCase (by omega : 0 < n) hs hk hr ht
  omega

end Child0

namespace Child1
open _root_.OMA

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/501888
-- Source for the numerical tables: https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
-- Lucas verifier adapted from these Lean proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/64db45e459c19b2018725be6a499bc792e114650/proofs/oeis-a402459.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a593695072b230d1e4f18db82fae6d1c6499a8d7/proofs/oeis-a402459.R1.H1.lean

/-!
Any return forces 4n² to divide 5^N - 1. For N = 4k, 1 ≤ k ≤ 75,
the largest possible n under this necessary condition is 78,
attained only for N = 156. The table gives the exact bound at
each length by splitting each repunit as a square times a
squarefree number. All primality certificates are verified below.

Arbitrary lengths are treated by the small representatives of both a
power of five and its inverse. Lifting the exponent shows that every
prime where no predecessor q-1 supplies the required extra multiplicity
must be Wieferich to base five. Closing the first two odd exceptions
under prime divisors of predecessors leads to just nine primes. We
conclude the original digit assertion for every n whose prime divisors
are at most a million, with no length restriction.

For context on the known exceptions see https://oeis.org/A123692.
The computation here proves the needed range independently.
The digit conclusion uses the sum comparison from the imported
reduction R2 by @bigdegenenergy.
-/
/- Binary modular exponentiation and the Lucas certificates follow the verifier
   in Erdos473.erdos_473.variants.finite. -/
namespace OMA.FivePeriods

def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else ((residue m a k (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % m

lemma cast_residue (m a : ℕ) : ∀ k e, e < 2 ^ k →
    (residue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [residue, hz, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    by_cases hz : e = 0
    · simp [residue, hz, ZMod.natCast_mod]
    rw [residue, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [if_pos h, ← pow_succ, show e / 2 * 2 + 1 = e by omega]
    · rw [if_neg h, Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]

lemma certify (p a t : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, q.Prime)
    (h : 2^t * fs.prod = p - 1 ∧ p - 1 < 2 ^ 320 ∧ residue p a 320 (p - 1) = 1 ∧
      (2 :: fs).all (fun q => decide (residue p a 320 ((p - 1) / q) % p ≠ 1 % p)) = true) :
    p.Prime := by
  rcases h with ⟨hprod, hbound, hfull, hparts⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue _ _ _ _ hbound, hfull, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    have hr : q ∈ 2 :: fs := by
      rcases hq.dvd_mul.mp hd with h2 | hfs'
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow h2)))
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hfs'
      have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
      exact List.mem_cons.mpr (.inr (eq.symm ▸ hr))
    have hn := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply hn
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound), one, Nat.cast_one]

end OMA.FivePeriods


namespace OMA.FivePeriods

abbrev Certificate := ℕ × ℕ × ℕ × List ℕ

def entryAt (table : Array (Array Certificate)) (i : ℕ) : Certificate :=
  ((table[i/48]?.getD #[])[i%48]?).getD (2, 0, 0, [])

def primeAt (table : Array (Array Certificate)) (i : ℕ) : ℕ := (entryAt table i).1

def certificateValid (table : Array (Array Certificate)) (i : ℕ) : Prop :=
  let row := entryAt table i
  let p := row.1
  let a := row.2.1
  let t := row.2.2.1
  let refs := row.2.2.2
  let fs := refs.map (primeAt table)
  p = 2 ∨
    (∀ j ∈ refs, j < i) ∧
    (2^t * fs.prod = p - 1 ∧ p - 1 < 2 ^ 320 ∧ residue p a 320 (p - 1) = 1 ∧
      (2 :: fs).all (fun q => decide (residue p a 320 ((p - 1) / q) % p ≠ 1 % p)) = true)

instance (table : Array (Array Certificate)) (i : ℕ) : Decidable (certificateValid table i) := by
  unfold certificateValid
  infer_instance

lemma prime_of_certificates {table : Array (Array Certificate)}
    (checked : ∀ i < (table.size*48), certificateValid table i) (i : ℕ) (hi : i < (table.size*48)) :
    (primeAt table i).Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases checked i hi with htwo | ⟨hrefs, hcalc⟩
    · unfold primeAt
      rw [htwo]
      exact Nat.prime_two
    · refine certify _ _ _ _ ?_ hcalc
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact ih j (hrefs j hj) ((hrefs j hj).trans hi)

def blockCheck (P : ℕ → Prop) [DecidablePred P] (size b : ℕ) : Bool :=
  (List.range size).all fun j => decide (P (b * size + j))

lemma block_point {P : ℕ → Prop} [DecidablePred P] {size : ℕ} (hs : 0 < size)
    (i : ℕ) (h : blockCheck P size (i / size) = true) : P i := by
  have hmem : i % size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ hs)
  have hp := of_decide_eq_true (List.all_eq_true.mp h (i % size) hmem)
  rwa [Nat.mul_comm, Nat.div_add_mod] at hp

end OMA.FivePeriods


namespace OMA.FivePeriods



set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def certificates : Array (Array Certificate) := #[
#[
(2, 0, 0, []),
(3, 2, 1, []),
(5, 2, 2, []),
(7, 3, 1, [1]),
(11, 2, 1, [2]),
(13, 2, 2, [1]),
(17, 3, 4, []),
(19, 2, 1, [1, 1]),
(23, 5, 1, [4]),
(29, 2, 2, [3]),
(31, 3, 1, [1, 2]),
(37, 2, 2, [1, 1]),
(41, 6, 3, [2]),
(43, 3, 1, [1, 3]),
(47, 5, 1, [8]),
(53, 2, 2, [5]),
(59, 2, 1, [9]),
(61, 2, 2, [1, 2]),
(67, 2, 1, [1, 4]),
(71, 7, 1, [2, 3]),
(73, 5, 3, [1, 1]),
(79, 3, 1, [1, 5]),
(83, 2, 1, [12]),
(89, 3, 3, [4]),
(97, 5, 5, [1]),
(101, 2, 2, [2, 2]),
(103, 5, 1, [1, 6]),
(107, 2, 1, [15]),
(109, 6, 2, [1, 1, 1]),
(113, 3, 4, [3]),
(127, 3, 1, [1, 1, 3]),
(131, 2, 1, [2, 5]),
(137, 3, 3, [6]),
(139, 2, 1, [1, 8]),
(149, 2, 2, [11]),
(151, 6, 1, [1, 2, 2]),
(157, 5, 2, [1, 5]),
(163, 2, 1, [1, 1, 1, 1]),
(167, 5, 1, [22]),
(173, 2, 2, [13]),
(179, 2, 1, [23]),
(181, 2, 2, [1, 1, 2]),
(191, 19, 1, [2, 7]),
(193, 5, 6, [1]),
(197, 2, 2, [3, 3]),
(199, 3, 1, [1, 1, 4]),
(211, 2, 1, [1, 2, 3]),
(223, 3, 1, [1, 11])
],
#[
(227, 2, 1, [29]),
(229, 6, 2, [1, 7]),
(233, 3, 3, [9]),
(239, 7, 1, [3, 6]),
(241, 7, 4, [1, 2]),
(251, 6, 1, [2, 2, 2]),
(257, 3, 8, []),
(263, 5, 1, [31]),
(269, 2, 2, [18]),
(271, 6, 1, [1, 1, 1, 2]),
(277, 5, 2, [1, 8]),
(281, 3, 3, [2, 3]),
(283, 3, 1, [1, 14]),
(293, 2, 2, [20]),
(307, 5, 1, [1, 1, 6]),
(311, 17, 1, [2, 10]),
(313, 10, 3, [1, 5]),
(317, 2, 2, [21]),
(331, 3, 1, [1, 2, 4]),
(337, 10, 4, [1, 3]),
(347, 2, 1, [39]),
(349, 2, 2, [1, 9]),
(353, 3, 5, [4]),
(359, 7, 1, [40]),
(367, 6, 1, [1, 17]),
(373, 2, 2, [1, 10]),
(379, 2, 1, [1, 1, 1, 3]),
(389, 2, 2, [24]),
(397, 5, 2, [1, 1, 4]),
(401, 3, 4, [2, 2]),
(409, 21, 3, [1, 6]),
(419, 2, 1, [4, 7]),
(421, 2, 2, [1, 2, 3]),
(431, 7, 1, [2, 13]),
(433, 5, 4, [1, 1, 1]),
(443, 2, 1, [5, 6]),
(449, 3, 6, [3]),
(457, 13, 3, [1, 7]),
(461, 2, 2, [2, 8]),
(467, 2, 1, [50]),
(479, 13, 1, [51]),
(487, 3, 1, [1, 1, 1, 1, 1]),
(491, 2, 1, [2, 3, 3]),
(499, 7, 1, [1, 22]),
(503, 5, 1, [53]),
(509, 2, 2, [30]),
(521, 3, 3, [2, 5]),
(523, 2, 1, [1, 1, 9])
],
#[
(541, 2, 2, [1, 1, 1, 2]),
(557, 2, 2, [33]),
(569, 3, 3, [19]),
(571, 3, 1, [1, 2, 7]),
(577, 5, 6, [1, 1]),
(593, 3, 4, [11]),
(601, 7, 3, [1, 2, 2]),
(607, 3, 1, [1, 25]),
(619, 2, 1, [1, 26]),
(631, 3, 1, [1, 1, 2, 3]),
(641, 3, 7, [2]),
(643, 11, 1, [1, 27]),
(647, 5, 1, [6, 7]),
(653, 2, 2, [37]),
(661, 2, 2, [1, 2, 4]),
(673, 5, 5, [1, 3]),
(677, 2, 2, [5, 5]),
(683, 5, 1, [4, 10]),
(691, 3, 1, [1, 2, 8]),
(701, 2, 2, [2, 2, 3]),
(709, 2, 2, [1, 16]),
(719, 11, 1, [71]),
(733, 6, 2, [1, 17]),
(743, 5, 1, [3, 15]),
(751, 3, 1, [1, 2, 2, 2]),
(761, 6, 3, [2, 7]),
(769, 11, 8, [1]),
(809, 3, 3, [25]),
(811, 3, 1, [1, 1, 1, 1, 2]),
(823, 3, 1, [1, 32]),
(827, 2, 1, [3, 16]),
(829, 2, 2, [1, 1, 8]),
(839, 11, 1, [79]),
(853, 2, 2, [1, 19]),
(857, 3, 3, [27]),
(863, 5, 1, [81]),
(881, 3, 4, [2, 4]),
(883, 2, 1, [1, 1, 3, 3]),
(907, 2, 1, [1, 35]),
(911, 17, 1, [2, 3, 5]),
(929, 3, 5, [9]),
(941, 2, 2, [2, 14]),
(947, 2, 1, [4, 13]),
(953, 3, 3, [3, 6]),
(971, 6, 1, [2, 24]),
(977, 3, 4, [17]),
(983, 5, 1, [90]),
(997, 7, 2, [1, 22])
],
#[
(1009, 11, 4, [1, 1, 3]),
(1013, 3, 2, [4, 8]),
(1021, 10, 2, [1, 2, 6]),
(1031, 14, 1, [2, 26]),
(1033, 5, 3, [1, 13]),
(1039, 3, 1, [1, 39]),
(1049, 3, 3, [31]),
(1087, 3, 1, [1, 41]),
(1093, 5, 2, [1, 3, 5]),
(1097, 3, 3, [32]),
(1103, 5, 1, [7, 9]),
(1109, 2, 2, [58]),
(1151, 17, 1, [2, 2, 8]),
(1153, 5, 7, [1, 1]),
(1171, 2, 1, [1, 1, 2, 5]),
(1181, 7, 2, [2, 16]),
(1193, 3, 3, [34]),
(1201, 11, 4, [1, 2, 2]),
(1217, 3, 6, [7]),
(1223, 5, 1, [5, 14]),
(1229, 2, 2, [62]),
(1277, 2, 2, [4, 9]),
(1279, 3, 1, [1, 1, 19]),
(1283, 2, 1, [106]),
(1291, 2, 1, [1, 2, 13]),
(1297, 10, 4, [1, 1, 1, 1]),
(1303, 6, 1, [1, 3, 10]),
(1307, 2, 1, [109]),
(1321, 13, 3, [1, 2, 4]),
(1327, 3, 1, [1, 5, 6]),
(1361, 3, 4, [2, 6]),
(1367, 5, 1, [113]),
(1373, 2, 2, [3, 3, 3]),
(1381, 2, 2, [1, 2, 8]),
(1409, 3, 7, [4]),
(1427, 2, 1, [8, 10]),
(1429, 6, 2, [1, 3, 6]),
(1447, 3, 1, [1, 52]),
(1451, 2, 1, [2, 2, 9]),
(1453, 2, 2, [1, 4, 4]),
(1471, 6, 1, [1, 2, 3, 3]),
(1481, 3, 3, [2, 11]),
(1489, 14, 4, [1, 10]),
(1499, 2, 1, [3, 27]),
(1511, 11, 1, [2, 35]),
(1523, 2, 1, [121]),
(1543, 5, 1, [1, 54]),
(1549, 2, 2, [1, 1, 13])
],
#[
(1553, 3, 4, [24]),
(1559, 19, 1, [7, 12]),
(1567, 3, 1, [1, 1, 1, 9]),
(1571, 2, 1, [2, 36]),
(1579, 3, 1, [1, 55]),
(1583, 5, 1, [3, 29]),
(1601, 3, 6, [2, 2]),
(1607, 5, 1, [4, 20]),
(1609, 7, 3, [1, 18]),
(1657, 11, 3, [1, 1, 8]),
(1663, 3, 1, [1, 58]),
(1667, 2, 1, [3, 3, 6]),
(1669, 2, 2, [1, 33]),
(1697, 3, 5, [15]),
(1699, 3, 1, [1, 60]),
(1723, 3, 1, [1, 3, 12]),
(1733, 2, 2, [82]),
(1741, 2, 2, [1, 2, 9]),
(1747, 2, 1, [1, 1, 24]),
(1753, 7, 3, [1, 20]),
(1759, 6, 1, [1, 61]),
(1777, 5, 4, [1, 11]),
(1811, 6, 1, [2, 41]),
(1823, 5, 1, [135]),
(1847, 5, 1, [5, 19]),
(1861, 2, 2, [1, 2, 10]),
(1871, 14, 1, [2, 4, 6]),
(1877, 2, 2, [3, 18]),
(1879, 6, 1, [1, 64]),
(1889, 3, 5, [16]),
(1901, 2, 2, [2, 2, 7]),
(1907, 2, 1, [139]),
(1931, 2, 1, [2, 43]),
(1933, 5, 2, [1, 3, 8]),
(1973, 2, 2, [6, 9]),
(1993, 5, 3, [1, 22]),
(1999, 3, 1, [1, 1, 1, 11]),
(2003, 5, 1, [3, 4, 5]),
(2053, 2, 2, [1, 1, 1, 7]),
(2069, 2, 2, [4, 14]),
(2083, 2, 1, [1, 68]),
(2099, 2, 1, [150]),
(2129, 3, 4, [3, 7]),
(2141, 2, 2, [2, 27]),
(2161, 23, 4, [1, 1, 1, 2]),
(2179, 7, 1, [1, 1, 4, 4]),
(2207, 5, 1, [154]),
(2221, 2, 2, [1, 2, 11])
],
#[
(2237, 2, 2, [5, 13]),
(2239, 3, 1, [1, 73]),
(2251, 7, 1, [1, 1, 2, 2, 2]),
(2281, 7, 3, [1, 2, 7]),
(2333, 2, 2, [4, 15]),
(2339, 2, 1, [3, 38]),
(2347, 3, 1, [1, 6, 8]),
(2371, 2, 1, [1, 2, 21]),
(2383, 5, 1, [1, 76]),
(2417, 3, 4, [35]),
(2437, 2, 2, [1, 3, 9]),
(2441, 6, 3, [2, 17]),
(2521, 17, 3, [1, 1, 2, 3]),
(2551, 6, 1, [1, 2, 2, 6]),
(2557, 2, 2, [1, 1, 19]),
(2593, 7, 5, [1, 1, 1, 1]),
(2621, 2, 2, [2, 31]),
(2671, 7, 1, [1, 2, 23]),
(2683, 2, 1, [1, 1, 34]),
(2687, 5, 1, [6, 21]),
(2731, 3, 1, [1, 2, 3, 5]),
(2767, 3, 1, [1, 86]),
(2801, 3, 4, [2, 2, 3]),
(2803, 2, 1, [1, 87]),
(2819, 2, 1, [178]),
(2857, 11, 3, [1, 3, 6]),
(2887, 5, 1, [1, 5, 11]),
(2971, 10, 1, [1, 1, 1, 2, 4]),
(3011, 2, 1, [2, 3, 13]),
(3037, 2, 2, [1, 4, 8]),
(3061, 6, 2, [1, 1, 2, 6]),
(3119, 7, 1, [193]),
(3121, 7, 4, [1, 2, 5]),
(3181, 7, 2, [1, 2, 15]),
(3187, 2, 1, [1, 1, 1, 16]),
(3191, 11, 1, [2, 4, 9]),
(3251, 6, 1, [2, 2, 2, 5]),
(3257, 3, 3, [4, 11]),
(3271, 3, 1, [1, 2, 28]),
(3299, 2, 1, [6, 24]),
(3301, 6, 2, [1, 2, 2, 4]),
(3391, 3, 1, [1, 2, 29]),
(3457, 7, 7, [1, 1, 1]),
(3491, 2, 1, [2, 69]),
(3517, 2, 2, [1, 61]),
(3541, 7, 2, [1, 2, 16]),
(3547, 2, 1, [1, 1, 44]),
(3593, 3, 3, [84])
],
#[
(3623, 5, 1, [214]),
(3631, 15, 1, [1, 2, 4, 4]),
(3643, 2, 1, [1, 103]),
(3701, 2, 2, [2, 2, 11]),
(3769, 7, 3, [1, 36]),
(3851, 2, 1, [2, 2, 3, 4]),
(3853, 2, 2, [1, 1, 27]),
(3863, 5, 1, [224]),
(3877, 2, 2, [1, 6, 7]),
(3917, 2, 2, [4, 23]),
(3989, 2, 2, [143]),
(4001, 3, 5, [2, 2, 2]),
(4159, 3, 1, [1, 1, 1, 3, 4]),
(4201, 11, 3, [1, 2, 2, 3]),
(4219, 2, 1, [1, 7, 11]),
(4243, 2, 1, [1, 3, 25]),
(4259, 2, 1, [234]),
(4261, 2, 2, [1, 2, 19]),
(4349, 2, 2, [151]),
(4447, 3, 1, [1, 1, 5, 7]),
(4507, 2, 1, [1, 120]),
(4523, 5, 1, [3, 6, 7]),
(4591, 11, 1, [1, 1, 1, 2, 6]),
(4621, 2, 2, [1, 2, 3, 4]),
(4649, 3, 3, [3, 22]),
(4663, 3, 1, [1, 1, 3, 11]),
(4733, 5, 2, [3, 5, 5]),
(4831, 3, 1, [1, 2, 3, 8]),
(4943, 7, 1, [3, 70]),
(4969, 11, 3, [1, 1, 1, 8]),
(5039, 11, 1, [4, 49]),
(5059, 2, 1, [1, 1, 59]),
(5077, 2, 2, [1, 1, 1, 14]),
(5119, 3, 1, [1, 129]),
(5167, 6, 1, [1, 1, 3, 12]),
(5179, 2, 1, [1, 131]),
(5227, 2, 1, [1, 5, 18]),
(5231, 7, 1, [2, 95]),
(5281, 7, 5, [1, 2, 4]),
(5437, 5, 2, [1, 1, 35]),
(5443, 2, 1, [1, 134]),
(5479, 3, 1, [1, 4, 22]),
(5501, 2, 2, [2, 2, 2, 4]),
(5639, 7, 1, [264]),
(5653, 5, 2, [1, 1, 36]),
(5741, 2, 2, [2, 3, 12]),
(5897, 3, 3, [4, 18]),
(5903, 5, 1, [5, 48])
],
#[
(5981, 3, 2, [2, 5, 8]),
(6007, 3, 1, [1, 3, 4, 5]),
(6151, 3, 1, [1, 2, 2, 12]),
(6211, 2, 1, [1, 1, 1, 2, 8]),
(6217, 5, 3, [1, 3, 11]),
(6247, 5, 1, [1, 1, 68]),
(6271, 11, 1, [1, 2, 4, 7]),
(6317, 2, 2, [196]),
(6323, 2, 1, [9, 28]),
(6473, 3, 3, [123]),
(6551, 17, 1, [2, 2, 31]),
(6553, 10, 3, [1, 1, 3, 5]),
(6701, 2, 2, [2, 2, 18]),
(6733, 2, 2, [1, 1, 4, 6]),
(6841, 22, 3, [1, 1, 2, 7]),
(6971, 2, 1, [2, 6, 12]),
(6983, 5, 1, [283]),
(7027, 2, 1, [1, 158]),
(7129, 7, 3, [1, 1, 1, 1, 4]),
(7187, 2, 1, [287]),
(7247, 5, 1, [288]),
(7393, 5, 5, [1, 3, 4]),
(7603, 2, 1, [1, 3, 41]),
(7621, 2, 2, [1, 2, 30]),
(7703, 5, 1, [293]),
(7907, 2, 1, [16, 18]),
(8419, 3, 1, [1, 8, 17]),
(8467, 2, 1, [1, 6, 22]),
(8513, 5, 6, [3, 7]),
(8681, 15, 3, [2, 3, 10]),
(8699, 2, 1, [306]),
(8713, 5, 3, [1, 1, 4, 4]),
(8779, 11, 1, [1, 3, 4, 7]),
(8821, 2, 2, [1, 1, 2, 3, 3]),
(8831, 7, 1, [2, 133]),
(8971, 2, 1, [1, 2, 5, 8]),
(9001, 7, 3, [1, 1, 2, 2, 2]),
(9029, 2, 2, [11, 17]),
(9103, 6, 1, [1, 11, 12]),
(9137, 3, 4, [99]),
(9161, 3, 3, [2, 49]),
(9221, 2, 2, [2, 86]),
(9467, 2, 1, [314]),
(9547, 2, 1, [1, 11, 13]),
(9619, 2, 1, [1, 3, 49]),
(9769, 13, 3, [1, 4, 11]),
(9781, 6, 2, [1, 2, 37]),
(9887, 5, 1, [316])
],
#[
(10039, 3, 1, [1, 3, 51]),
(10289, 3, 4, [107]),
(10663, 3, 1, [1, 213]),
(10711, 3, 1, [1, 1, 2, 3, 6]),
(10733, 2, 2, [258]),
(10781, 10, 2, [2, 3, 3, 4]),
(10889, 3, 3, [174]),
(10993, 7, 4, [1, 49]),
(11003, 2, 1, [330]),
(11273, 3, 3, [178]),
(11483, 2, 1, [333]),
(11489, 3, 5, [71]),
(11579, 2, 1, [3, 126]),
(11681, 3, 5, [2, 20]),
(11807, 5, 1, [335]),
(12119, 7, 1, [20, 22]),
(12157, 2, 2, [1, 145]),
(12211, 2, 1, [1, 2, 4, 11]),
(12239, 13, 1, [9, 46]),
(12281, 3, 3, [2, 62]),
(12289, 11, 12, [1]),
(12373, 2, 2, [1, 147]),
(12409, 7, 3, [1, 4, 14]),
(12647, 5, 1, [344]),
(12941, 2, 2, [2, 108]),
(13003, 5, 1, [1, 4, 44]),
(13397, 2, 2, [6, 44]),
(13451, 2, 1, [2, 2, 56]),
(13669, 6, 2, [1, 6, 18]),
(13729, 23, 5, [1, 4, 5]),
(13967, 5, 1, [352]),
(14011, 2, 1, [1, 2, 87]),
(14369, 3, 5, [84]),
(14401, 11, 6, [1, 1, 2, 2]),
(14723, 2, 1, [6, 82]),
(14771, 2, 1, [2, 3, 46]),
(14827, 2, 1, [1, 3, 70]),
(14891, 2, 1, [2, 186]),
(14969, 3, 3, [218]),
(15077, 2, 2, [292]),
(15731, 2, 1, [2, 4, 4, 5]),
(15877, 5, 2, [1, 1, 1, 1, 3, 3]),
(15907, 2, 1, [1, 4, 52]),
(15923, 2, 1, [7, 79]),
(16183, 3, 1, [1, 1, 9, 10]),
(16451, 7, 1, [2, 2, 3, 14]),
(16529, 3, 4, [148]),
(16703, 5, 1, [3, 160])
],
#[
(16831, 6, 1, [1, 1, 2, 4, 6]),
(16993, 10, 5, [1, 1, 16]),
(17183, 5, 1, [4, 4, 19]),
(17231, 13, 1, [2, 207]),
(17573, 2, 2, [8, 42]),
(17657, 3, 3, [238]),
(17713, 7, 4, [1, 1, 1, 12]),
(18041, 3, 3, [2, 4, 12]),
(18443, 2, 1, [377]),
(18461, 2, 2, [2, 5, 19]),
(18713, 3, 3, [245]),
(19249, 7, 4, [1, 77]),
(19531, 13, 1, [1, 1, 2, 3, 10]),
(19609, 13, 3, [1, 7, 13]),
(19919, 7, 1, [8, 82]),
(19991, 11, 1, [2, 228]),
(20071, 3, 1, [1, 1, 2, 47]),
(20129, 3, 5, [6, 11]),
(20369, 3, 4, [7, 18]),
(20743, 5, 1, [1, 282]),
(20879, 11, 1, [4, 5, 20]),
(20897, 3, 5, [109]),
(21101, 2, 2, [2, 2, 46]),
(21407, 5, 1, [3, 4, 33]),
(22573, 6, 2, [1, 1, 1, 4, 7]),
(22613, 2, 2, [332]),
(22621, 2, 2, [1, 2, 5, 9]),
(23027, 2, 1, [9, 76]),
(23029, 2, 2, [1, 7, 25]),
(23473, 5, 4, [1, 1, 37]),
(23537, 3, 4, [184]),
(23761, 7, 4, [1, 1, 1, 2, 4]),
(23917, 2, 2, [1, 227]),
(24239, 13, 1, [399]),
(24571, 7, 1, [1, 1, 1, 2, 3, 5]),
(24593, 3, 4, [9, 15]),
(25601, 3, 10, [2, 2]),
(25741, 6, 2, [1, 1, 2, 4, 5]),
(26053, 2, 2, [1, 5, 38]),
(26399, 7, 1, [18, 44]),
(26903, 5, 1, [411]),
(26947, 2, 1, [1, 1, 1, 91]),
(27697, 5, 4, [1, 100]),
(28081, 19, 4, [1, 1, 1, 2, 5]),
(28309, 2, 2, [1, 3, 67]),
(28517, 2, 2, [354]),
(28871, 13, 1, [2, 266]),
(29723, 2, 1, [3, 4, 43])
],
#[
(29917, 2, 2, [1, 1, 1, 58]),
(30649, 7, 3, [1, 165]),
(31051, 11, 1, [1, 1, 1, 2, 2, 8]),
(31847, 5, 1, [427]),
(32233, 5, 3, [1, 6, 21]),
(32377, 5, 3, [1, 7, 19]),
(32771, 2, 1, [2, 9, 29]),
(33409, 7, 7, [1, 1, 9]),
(33613, 5, 2, [1, 262]),
(34231, 6, 1, [1, 2, 3, 37]),
(34651, 2, 1, [1, 1, 2, 2, 3, 4]),
(35051, 2, 1, [2, 2, 115]),
(35117, 2, 2, [368]),
(35671, 3, 1, [1, 2, 9, 12]),
(35951, 11, 1, [2, 2, 117]),
(36061, 2, 2, [1, 2, 102]),
(36713, 3, 3, [5, 70]),
(36871, 15, 1, [1, 2, 164]),
(37379, 2, 1, [4, 206]),
(37507, 17, 1, [1, 3, 7, 14]),
(37537, 13, 5, [1, 6, 8]),
(37811, 6, 1, [2, 7, 45]),
(38923, 2, 1, [1, 5, 91]),
(38993, 3, 4, [250]),
(39161, 3, 3, [2, 4, 23]),
(39847, 5, 1, [1, 9, 49]),
(39983, 5, 1, [447]),
(40841, 3, 3, [2, 146]),
(40849, 11, 4, [1, 8, 11]),
(41659, 3, 1, [1, 15, 31]),
(42187, 13, 1, [1, 21, 23]),
(42437, 2, 2, [26, 26]),
(43543, 3, 1, [1, 1, 12, 16]),
(43753, 7, 3, [1, 215]),
(44273, 3, 4, [261]),
(44383, 3, 1, [1, 5, 98]),
(44501, 2, 2, [2, 2, 2, 23]),
(44617, 5, 3, [1, 4, 5, 5]),
(44879, 7, 1, [7, 159]),
(45289, 14, 3, [1, 1, 6, 11]),
(46831, 3, 1, [1, 2, 3, 47]),
(48473, 3, 3, [20, 22]),
(48817, 5, 4, [1, 1, 1, 29]),
(49139, 2, 1, [21, 63]),
(49559, 11, 1, [19, 69]),
(50993, 3, 4, [274]),
(51001, 7, 3, [1, 2, 2, 2, 6]),
(51169, 14, 5, [1, 5, 12])
],
#[
(51329, 3, 7, [77]),
(53951, 7, 1, [2, 2, 5, 22]),
(54881, 3, 5, [2, 3, 3, 3]),
(55213, 2, 2, [1, 13, 27]),
(57193, 5, 3, [1, 248]),
(57259, 2, 1, [1, 1, 273]),
(59557, 2, 2, [1, 3, 116]),
(60661, 2, 2, [1, 1, 2, 67]),
(61001, 3, 3, [2, 2, 2, 17]),
(62701, 2, 2, [1, 2, 2, 4, 7]),
(64483, 2, 1, [1, 4, 141]),
(65447, 5, 1, [13, 121]),
(65543, 5, 1, [486]),
(65963, 2, 1, [5, 13, 16]),
(67169, 3, 5, [233]),
(68737, 5, 7, [1, 40]),
(70853, 2, 2, [438]),
(71597, 2, 2, [3, 254]),
(73009, 7, 4, [1, 1, 1, 5, 5]),
(75767, 5, 1, [13, 132]),
(75821, 2, 2, [2, 6, 47]),
(76963, 3, 1, [1, 25, 30]),
(77261, 2, 2, [2, 295]),
(81281, 3, 7, [2, 30]),
(82021, 22, 2, [1, 2, 175]),
(82219, 2, 1, [1, 19, 43]),
(82813, 2, 2, [1, 18, 26]),
(85091, 6, 1, [2, 18, 30]),
(86501, 2, 2, [2, 2, 2, 39]),
(87877, 2, 2, [1, 1, 251]),
(87881, 3, 3, [2, 5, 5, 5]),
(88211, 2, 1, [2, 369]),
(89003, 2, 1, [516]),
(89759, 13, 1, [518]),
(90217, 22, 3, [1, 1, 3, 40]),
(90271, 3, 1, [1, 1, 2, 6, 16]),
(94169, 3, 3, [21, 34]),
(95369, 3, 3, [3, 5, 31]),
(95393, 3, 5, [4, 57]),
(95443, 3, 1, [1, 426]),
(98429, 2, 2, [4, 240]),
(99023, 5, 1, [3, 4, 107]),
(99719, 7, 1, [20, 113]),
(102229, 2, 2, [1, 3, 162]),
(103511, 7, 1, [2, 4, 137]),
(105019, 2, 1, [1, 8, 121]),
(106277, 2, 2, [37, 37]),
(108959, 11, 1, [36, 68])
],
#[
(109331, 2, 1, [2, 5, 9, 9]),
(112559, 13, 1, [38, 67]),
(114161, 3, 4, [2, 179]),
(115331, 6, 1, [2, 7, 103]),
(118169, 3, 3, [419]),
(118801, 17, 4, [1, 1, 1, 2, 2, 4]),
(119891, 6, 1, [2, 7, 105]),
(123731, 2, 1, [2, 405]),
(123817, 13, 3, [1, 3, 4, 18]),
(125269, 2, 2, [1, 4, 5, 20]),
(128519, 23, 1, [5, 316]),
(130687, 5, 1, [1, 8, 138]),
(131011, 2, 1, [1, 2, 4, 76]),
(132001, 19, 5, [1, 2, 2, 2, 4]),
(133999, 3, 1, [1, 8, 140]),
(139033, 5, 3, [1, 1, 224]),
(143503, 3, 1, [1, 464]),
(156799, 3, 1, [1, 1, 10, 59]),
(157211, 2, 1, [2, 21, 45]),
(161471, 7, 1, [2, 18, 52]),
(161831, 53, 1, [2, 428]),
(166781, 2, 2, [2, 10, 56]),
(169831, 7, 1, [1, 1, 1, 2, 6, 11]),
(172441, 17, 3, [1, 1, 2, 88]),
(178021, 2, 2, [1, 1, 2, 8, 13]),
(179519, 7, 1, [561]),
(182617, 5, 3, [1, 3, 151]),
(184703, 5, 1, [3, 21, 38]),
(193357, 2, 2, [1, 1, 12, 31]),
(201167, 5, 1, [3, 416]),
(206347, 2, 1, [1, 3, 6, 6, 6]),
(209381, 3, 2, [2, 7, 7, 9]),
(212479, 6, 1, [1, 3, 319]),
(213029, 2, 2, [7, 263]),
(214283, 2, 1, [7, 331]),
(215249, 3, 4, [4, 163]),
(216071, 7, 1, [2, 6, 10, 12]),
(216493, 2, 2, [1, 439]),
(221401, 7, 3, [1, 1, 1, 2, 2, 12]),
(225733, 11, 2, [1, 5, 181]),
(229037, 2, 2, [533]),
(232117, 2, 2, [1, 8, 9, 9]),
(234967, 5, 1, [1, 504]),
(239201, 3, 5, [2, 2, 5, 8]),
(244781, 2, 2, [2, 402]),
(245521, 14, 4, [1, 1, 2, 4, 10]),
(249853, 5, 2, [1, 14, 83]),
(251203, 2, 1, [1, 3, 336])
],
#[
(254827, 3, 1, [1, 1, 1, 1, 4, 4, 5]),
(255127, 11, 1, [1, 25, 80]),
(256903, 3, 1, [1, 14, 135]),
(261983, 5, 1, [3, 442]),
(264053, 2, 2, [53, 55]),
(264931, 2, 1, [1, 2, 370]),
(271489, 31, 7, [1, 3, 25]),
(280729, 13, 3, [1, 1, 3, 97]),
(282703, 5, 1, [1, 3, 15, 30]),
(282907, 3, 1, [1, 1, 1, 5, 5, 10]),
(299699, 2, 1, [3, 455]),
(302329, 7, 3, [1, 1, 5, 6, 7]),
(312517, 5, 2, [1, 1, 365]),
(317731, 2, 1, [1, 2, 3, 6, 23]),
(346441, 44, 3, [1, 2, 266]),
(346453, 2, 2, [1, 478]),
(347983, 5, 1, [1, 16, 142]),
(369407, 5, 1, [603]),
(387577, 5, 3, [1, 1, 3, 122]),
(390001, 7, 4, [1, 2, 2, 2, 2, 5]),
(391337, 3, 3, [4, 307]),
(393847, 5, 1, [1, 12, 198]),
(397549, 2, 2, [1, 1, 1, 1, 1, 78]),
(398471, 13, 1, [2, 505]),
(406729, 13, 3, [1, 1, 1, 3, 56]),
(412561, 11, 4, [1, 1, 1, 2, 42]),
(414487, 3, 1, [1, 1, 459]),
(415963, 7, 1, [1, 1, 1, 360]),
(418763, 2, 1, [607]),
(475073, 3, 6, [5, 99]),
(481153, 5, 7, [1, 3, 40]),
(493399, 3, 1, [1, 1, 1, 375]),
(496901, 3, 2, [2, 2, 317]),
(501077, 2, 2, [585]),
(511831, 3, 1, [1, 1, 2, 4, 4, 14]),
(519499, 2, 1, [1, 1, 3, 3, 7, 10]),
(522749, 2, 2, [587]),
(528107, 2, 1, [628]),
(528667, 3, 1, [1, 6, 19, 20]),
(543097, 10, 3, [1, 1, 7, 76]),
(561973, 5, 2, [1, 520]),
(572659, 2, 1, [1, 567]),
(579721, 11, 3, [1, 2, 315]),
(589291, 2, 1, [1, 2, 5, 188]),
(595123, 2, 1, [1, 4, 19, 30]),
(612071, 11, 1, [2, 24, 105]),
(621541, 2, 2, [1, 1, 1, 2, 156]),
(623017, 10, 3, [1, 1, 6, 93])
],
#[
(633791, 11, 1, [2, 17, 149]),
(654779, 2, 1, [7, 435]),
(686723, 2, 1, [64, 153]),
(692009, 3, 3, [556]),
(694879, 6, 1, [1, 40, 108]),
(713353, 5, 3, [1, 479]),
(742913, 3, 9, [182]),
(752803, 2, 1, [1, 11, 281]),
(754207, 6, 1, [1, 67, 73]),
(758231, 11, 1, [2, 4, 17, 29]),
(776401, 13, 4, [1, 2, 2, 108]),
(810091, 3, 1, [1, 1, 2, 372]),
(811493, 2, 2, [4, 440]),
(818341, 2, 2, [1, 2, 8, 101]),
(929281, 7, 9, [1, 2, 4, 4]),
(935903, 5, 1, [4, 7, 241]),
(999329, 3, 5, [4, 6, 38]),
(1031809, 17, 7, [1, 259]),
(1070423, 5, 1, [6, 7, 201]),
(1092541, 2, 2, [1, 2, 31, 33]),
(1130813, 2, 2, [632]),
(1149569, 3, 7, [3, 167]),
(1172953, 5, 3, [1, 1, 4, 185]),
(1188277, 2, 2, [1, 569]),
(1189871, 7, 1, [2, 4, 9, 73]),
(1225297, 5, 4, [1, 1, 18, 30]),
(1250069, 2, 2, [636]),
(1285129, 7, 3, [1, 1, 5, 176]),
(1309559, 11, 1, [673]),
(1335683, 2, 1, [9, 460]),
(1372171, 3, 1, [1, 2, 15, 131]),
(1416977, 3, 4, [4, 22, 24]),
(1458601, 23, 3, [1, 2, 2, 4, 5, 6]),
(1462171, 2, 1, [1, 2, 6, 14, 17]),
(1550309, 2, 2, [642]),
(1768423, 3, 1, [1, 14, 342]),
(1853281, 7, 5, [1, 1, 1, 1, 2, 4, 5]),
(1968749, 2, 2, [10, 425]),
(1989151, 3, 1, [1, 2, 2, 23, 34]),
(2061049, 17, 3, [1, 4, 11, 46]),
(2061161, 3, 3, [2, 48, 48]),
(2062913, 3, 6, [484]),
(2081479, 3, 1, [1, 3, 524]),
(2161279, 33, 1, [1, 1, 3, 6, 144]),
(2222177, 3, 5, [4, 16, 27]),
(2271383, 5, 1, [16, 443]),
(2273981, 2, 2, [2, 18, 205]),
(2292643, 2, 1, [1, 1, 4, 396])
],
#[
(2304389, 2, 2, [23, 345]),
(2345543, 5, 1, [94, 242]),
(2463971, 2, 1, [2, 15, 312]),
(2480209, 17, 4, [1, 37, 65]),
(2520457, 10, 3, [1, 573]),
(2534689, 17, 5, [1, 1, 5, 112]),
(2577493, 6, 2, [1, 1, 545]),
(2665879, 3, 1, [1, 107, 114]),
(2686631, 23, 1, [2, 8, 397]),
(3154373, 3, 2, [5, 535]),
(3211301, 2, 2, [2, 2, 6, 221]),
(3314953, 14, 3, [1, 1, 1, 26, 34]),
(3542233, 10, 3, [1, 11, 298]),
(3596731, 2, 1, [1, 2, 582]),
(3606851, 2, 1, [2, 2, 5, 10, 40]),
(3961981, 17, 2, [1, 1, 1, 2, 4, 8, 9]),
(3981071, 17, 1, [2, 7, 8, 135]),
(4008709, 2, 2, [1, 1, 4, 15, 42]),
(4125827, 2, 1, [713]),
(4144871, 22, 1, [2, 650]),
(4147229, 2, 2, [16, 436]),
(4456619, 2, 1, [6, 8, 12, 33]),
(4465801, 11, 3, [1, 1, 1, 2, 2, 126]),
(4529279, 17, 1, [5, 9, 337]),
(4532609, 3, 7, [6, 232]),
(4613053, 2, 2, [1, 6, 457]),
(4781653, 2, 2, [1, 647]),
(4853479, 3, 1, [1, 3, 20, 197]),
(4916381, 2, 2, [2, 3, 492]),
(5096867, 2, 1, [9, 557]),
(5140517, 2, 2, [699]),
(5236271, 19, 1, [2, 5, 14, 130]),
(5394583, 3, 1, [1, 1, 634]),
(5449753, 17, 3, [1, 1, 3, 4, 142]),
(5525203, 2, 1, [1, 51, 294]),
(5729041, 7, 4, [1, 1, 2, 20, 28]),
(6218369, 3, 7, [5, 11, 25]),
(6290827, 2, 1, [1, 28, 380]),
(6355001, 6, 3, [2, 2, 2, 2, 10, 12]),
(6597973, 2, 2, [1, 1, 6, 389]),
(6617747, 2, 1, [11, 11, 249]),
(6823891, 2, 1, [1, 1, 2, 548]),
(7176371, 2, 1, [2, 18, 387]),
(7360763, 2, 1, [6, 613]),
(7446709, 2, 2, [1, 1, 1, 7, 7, 42]),
(7711909, 2, 2, [1, 67, 223]),
(7764437, 2, 2, [21, 466]),
(8375593, 10, 3, [1, 37, 235])
],
#[
(8383457, 3, 5, [627]),
(8684521, 14, 3, [1, 2, 5, 7, 61]),
(8725931, 2, 1, [2, 6, 528]),
(8914957, 2, 2, [1, 678]),
(8975951, 19, 1, [2, 2, 601]),
(9058559, 11, 1, [743]),
(9301679, 7, 1, [7, 620]),
(9384251, 2, 1, [2, 2, 2, 500]),
(9678821, 2, 2, [2, 10, 18, 50]),
(9724573, 5, 2, [1, 1, 4, 5, 221]),
(10223489, 3, 7, [4, 15, 32]),
(10472543, 5, 1, [751]),
(10922689, 11, 6, [1, 1, 1, 1, 3, 3, 13]),
(11135437, 2, 2, [1, 5, 12, 209]),
(11335817, 3, 3, [703]),
(11738117, 2, 2, [5, 615]),
(12207031, 6, 1, [1, 2, 4, 19, 94]),
(13422719, 7, 1, [51, 475]),
(14402441, 3, 3, [2, 5, 474]),
(15216601, 19, 3, [1, 2, 2, 3, 288]),
(15543091, 2, 1, [1, 1, 1, 1, 2, 10, 104]),
(15733111, 6, 1, [1, 2, 76, 172]),
(16018507, 7, 1, [1, 1, 1, 3, 10, 175]),
(16880011, 2, 1, [1, 2, 3, 3, 394]),
(17983211, 2, 1, [2, 3, 626]),
(18404453, 2, 2, [4, 10, 26, 31]),
(18892169, 6, 3, [6, 15, 256]),
(18893549, 2, 2, [79, 393]),
(18926239, 3, 1, [1, 729]),
(19370017, 5, 5, [1, 1, 1, 1, 1, 14, 15]),
(19724557, 7, 2, [1, 6, 10, 271]),
(19874011, 2, 1, [1, 2, 5, 31, 75]),
(20165429, 2, 2, [220, 258]),
(20478961, 11, 4, [1, 1, 1, 2, 7, 91]),
(20775901, 6, 2, [1, 2, 2, 8, 268]),
(21207101, 7, 2, [2, 2, 10, 350]),
(22213823, 5, 1, [90, 458]),
(22223351, 19, 1, [2, 2, 7, 34, 36]),
(24132781, 6, 2, [1, 1, 2, 3, 27, 40]),
(24665701, 13, 2, [1, 2, 2, 553]),
(25654001, 6, 4, [2, 2, 2, 25, 30]),
(27133517, 2, 2, [13, 20, 236]),
(28294769, 3, 4, [707]),
(28336859, 2, 1, [4, 6, 547]),
(29010221, 3, 2, [2, 11, 44, 45]),
(29423041, 11, 6, [1, 2, 481]),
(29812681, 7, 3, [1, 1, 2, 554]),
(30490729, 14, 3, [1, 16, 17, 70])
],
#[
(31172761, 19, 3, [1, 1, 2, 31, 110]),
(34288117, 6, 2, [1, 6, 6, 383]),
(34656473, 3, 3, [6, 624]),
(35967311, 14, 1, [2, 733]),
(41540861, 2, 2, [2, 6, 6, 355]),
(44899391, 11, 1, [2, 174, 279]),
(45215099, 2, 1, [7, 696]),
(46953149, 2, 2, [4, 11, 35, 42]),
(49105547, 2, 1, [3, 3, 657]),
(49892851, 3, 1, [1, 1, 2, 2, 3, 14, 67]),
(51200111, 7, 1, [2, 5, 645]),
(53590717, 6, 2, [1, 1, 7, 14, 203]),
(58469303, 5, 1, [42, 56, 98]),
(61983611, 2, 1, [2, 5, 76, 161]),
(65436809, 3, 3, [6, 654]),
(65628751, 13, 1, [1, 2, 2, 2, 2, 4, 11, 13]),
(66163549, 2, 2, [1, 4, 7, 8, 10, 11]),
(67668311, 7, 1, [2, 7, 9, 403]),
(68341591, 3, 1, [1, 1, 1, 2, 11, 350]),
(69566521, 7, 3, [1, 2, 666]),
(70942489, 17, 3, [1, 8, 586]),
(72497533, 2, 2, [1, 19, 555]),
(75068993, 3, 6, [694]),
(75227881, 19, 3, [1, 2, 3, 5, 22, 22]),
(84128413, 2, 2, [1, 20, 32, 115]),
(85280581, 6, 2, [1, 1, 1, 2, 3, 3, 4, 61]),
(86179427, 2, 1, [6, 725]),
(93906299, 2, 1, [823]),
(95140319, 7, 1, [3, 5, 660]),
(95346949, 2, 2, [1, 6, 10, 423]),
(99406033, 5, 4, [1, 4, 16, 275]),
(102878557, 2, 2, [1, 4, 4, 544]),
(108364349, 2, 2, [156, 462]),
(112660001, 3, 5, [2, 2, 2, 2, 13, 31]),
(129217733, 2, 2, [3, 12, 577]),
(130873619, 2, 1, [830]),
(131349761, 3, 8, [2, 23, 157]),
(135537071, 13, 1, [2, 7, 677]),
(149439601, 14, 4, [1, 1, 1, 2, 2, 25, 32]),
(165909277, 2, 2, [1, 1, 1, 5, 580]),
(172636141, 2, 2, [1, 2, 99, 318]),
(176735227, 2, 1, [1, 7, 706]),
(183794551, 13, 1, [1, 2, 2, 697]),
(190295821, 14, 2, [1, 1, 2, 4, 5, 357]),
(190771747, 2, 1, [1, 4, 4, 19, 291]),
(192414991, 21, 1, [1, 2, 208, 291]),
(198987809, 3, 5, [756]),
(210508789, 2, 2, [1, 3, 8, 575])
],
#[
(220763801, 3, 3, [2, 2, 134, 162]),
(225159733, 2, 2, [1, 1, 3, 29, 361]),
(226722589, 2, 2, [1, 795]),
(234750601, 13, 3, [1, 1, 2, 2, 3, 10, 102]),
(247161617, 3, 4, [5, 695]),
(253592389, 2, 2, [1, 1, 3, 8, 513]),
(267730003, 3, 1, [1, 1, 1, 11, 590]),
(283195999, 3, 1, [1, 1, 789]),
(290722099, 2, 1, [1, 11, 700]),
(296474911, 3, 1, [1, 2, 35, 539]),
(297315901, 2, 2, [1, 1, 1, 2, 2, 3, 424]),
(302821837, 2, 2, [1, 25, 622]),
(305175781, 6, 2, [1, 1, 2, 3, 5, 10, 102]),
(329003833, 10, 3, [1, 113, 448]),
(331660297, 7, 3, [1, 1, 4, 652]),
(367925429, 2, 2, [5, 55, 472]),
(372692977, 5, 4, [1, 766]),
(415877677, 2, 2, [1, 818]),
(424256201, 3, 3, [2, 2, 30, 431]),
(429527009, 3, 5, [785]),
(437195617, 7, 5, [1, 4, 5, 483]),
(452698853, 2, 2, [167, 559]),
(453003413, 2, 2, [30, 81, 231]),
(466344409, 7, 3, [1, 6, 10, 497]),
(472640197, 2, 2, [1, 3, 23, 42, 66]),
(476561779, 3, 1, [1, 3, 4, 12, 33, 41]),
(502535581, 2, 2, [1, 2, 767]),
(572879071, 6, 1, [1, 1, 2, 7, 10, 25, 27]),
(596110139, 2, 1, [5, 9, 78, 225]),
(632133361, 13, 4, [1, 1, 2, 52, 290]),
(639203287, 6, 1, [1, 16, 111, 258]),
(685296803, 2, 1, [267, 579]),
(706940909, 2, 2, [857]),
(727517107, 2, 1, [1, 1, 1, 7, 94, 174]),
(792424463, 5, 1, [192, 625]),
(825256433, 12, 4, [3, 3, 4, 5, 6, 82]),
(825718939, 2, 1, [1, 4, 13, 31, 239]),
(831326179, 3, 1, [1, 17, 717]),
(914109863, 5, 1, [14, 777]),
(978594469, 2, 2, [1, 7, 7, 47, 145]),
(1039343047, 3, 1, [1, 3, 204, 420]),
(1043986777, 5, 3, [1, 3, 9, 610]),
(1073256517, 2, 2, [1, 1, 814]),
(1193275859, 2, 1, [374, 540]),
(1236840419, 2, 1, [4, 10, 66, 329]),
(1400099881, 7, 3, [1, 2, 216, 343]),
(1503418321, 21, 4, [1, 1, 1, 1, 2, 7, 401]),
(1644512641, 11, 7, [1, 2, 13, 446])
],
#[
(1692416503, 7, 1, [1, 1, 3, 152, 404]),
(1826888467, 2, 1, [1, 5, 9, 10, 470]),
(1866013003, 2, 1, [1, 1, 3, 3, 35, 415]),
(1875636421, 14, 2, [1, 2, 3, 742]),
(1989824597, 2, 2, [43, 726]),
(2172116161, 14, 6, [1, 1, 2, 680]),
(2220784177, 7, 4, [1, 5, 51, 421]),
(2238236249, 3, 3, [12, 761]),
(2320695809, 3, 9, [744]),
(2520917617, 15, 4, [1, 3, 100, 409]),
(2790036173, 2, 2, [3, 4, 773]),
(2949364679, 14, 1, [5, 5, 770]),
(3104238623, 5, 1, [112, 719]),
(3566415551, 29, 1, [2, 2, 6, 37, 469]),
(3733297487, 5, 1, [8, 18, 114, 211]),
(4056854881, 17, 5, [1, 2, 5, 12, 25, 36]),
(4698932281, 11, 3, [1, 2, 3, 16, 16, 199]),
(4885168129, 23, 14, [1, 7, 325]),
(5006011217, 3, 4, [6, 793]),
(5137577227, 2, 1, [1, 1, 1, 844]),
(5242462229, 2, 2, [16, 804]),
(5855734783, 3, 1, [1, 1, 1, 1, 1, 1, 26, 503]),
(5960555749, 2, 2, [1, 1, 1, 1, 1, 3, 15, 430]),
(7426003439, 7, 1, [3, 10, 202, 385]),
(7866608083, 3, 1, [1, 13, 815]),
(8290943267, 2, 1, [190, 728]),
(8345541947, 2, 1, [3, 892]),
(8367932201, 3, 3, [2, 2, 19, 667]),
(9912937999, 3, 1, [1, 15, 816]),
(10358329537, 5, 6, [1, 1, 792]),
(12447002677, 14, 2, [1, 6, 7, 730]),
(13343729813, 2, 2, [3, 889]),
(13441078463, 5, 1, [3, 12, 15, 41, 251]),
(13468525001, 6, 3, [2, 2, 2, 2, 2, 3, 549]),
(13568242433, 3, 8, [8, 720]),
(13624382047, 5, 1, [1, 4, 6, 114, 436]),
(13971969971, 2, 1, [2, 3, 11, 752]),
(15888756269, 2, 2, [3, 3, 4, 14, 593]),
(16705862027, 5, 1, [3, 907]),
(17154094481, 3, 4, [2, 15, 27, 501]),
(19667570449, 13, 4, [1, 29, 147, 284]),
(19811275733, 2, 2, [17, 24, 54, 277]),
(20022859291, 13, 1, [1, 2, 3, 845]),
(22600337281, 13, 7, [1, 2, 8, 14, 390]),
(24736808381, 3, 2, [2, 908]),
(24843204821, 3, 2, [2, 3, 3, 8, 8, 39, 58]),
(26882156927, 5, 1, [944]),
(28086211607, 10, 1, [10, 886])
],
#[
(28838378869, 6, 2, [1, 5, 15, 65, 392]),
(36280398313, 7, 3, [1, 1, 1, 1, 7, 50, 407]),
(39593490481, 7, 4, [1, 1, 2, 7, 139, 269]),
(47142900881, 3, 4, [2, 400, 521]),
(48709711829, 2, 2, [13, 871]),
(49026644363, 2, 1, [260, 772]),
(49030705639, 3, 1, [1, 1, 82, 757]),
(50150933101, 2, 2, [1, 1, 2, 2, 58, 605]),
(50932751509, 6, 2, [1, 1, 1, 7, 14, 661]),
(56142410521, 11, 3, [1, 2, 3, 3, 16, 596]),
(59353080053, 2, 2, [3, 3, 875]),
(60119016343, 3, 1, [1, 3, 4, 6, 6, 43, 244]),
(63554310563, 2, 1, [8, 20, 796]),
(116284073111, 26, 1, [2, 13, 408, 453]),
(118955255989, 2, 2, [1, 940]),
(130206140803, 2, 1, [1, 1, 69, 87, 515]),
(152587500001, 7, 5, [1, 2, 2, 2, 2, 2, 2, 2, 2, 5, 64]),
(153282927953, 3, 4, [3, 4, 16, 25, 452]),
(153801671813, 2, 2, [10, 14, 192, 433]),
(167597261761, 7, 6, [1, 2, 119, 618]),
(200771218157, 2, 2, [19, 896]),
(238758789901, 6, 2, [1, 2, 2, 6, 7, 722]),
(241931001601, 34, 8, [1, 1, 2, 2, 8, 602]),
(332207361361, 13, 4, [1, 1, 2, 3, 8, 61, 382]),
(386478495679, 3, 1, [1, 4, 933]),
(408184137463, 3, 1, [1, 480, 718]),
(490307056391, 11, 1, [2, 966]),
(537181587281, 6, 4, [2, 5, 7, 37, 597]),
(554474665573, 2, 2, [1, 19, 20, 771]),
(585319668953, 3, 3, [180, 826]),
(598761682261, 2, 2, [1, 2, 3, 8, 829]),
(604044144233, 3, 3, [21, 27, 225, 311]),
(605514296839, 3, 1, [1, 4, 19, 850]),
(611657239451, 2, 1, [2, 2, 40, 834]),
(620542613309, 2, 2, [16, 62, 142, 367]),
(654652168021, 6, 2, [1, 1, 2, 6, 8, 774]),
(745296144631, 3, 1, [1, 2, 957]),
(893938437499, 2, 1, [1, 9, 931]),
(901395700433, 3, 4, [6, 334, 664]),
(918585913061, 2, 2, [2, 17, 313, 595]),
(923108138011, 3, 1, [1, 1, 2, 72, 157, 465]),
(938894988049, 13, 4, [1, 6, 488, 489]),
(1030330938209, 3, 5, [4, 5, 865]),
(1143888483499, 2, 1, [1, 551, 721]),
(1148205782281, 14, 3, [1, 2, 12, 247, 568]),
(1261449769507, 2, 1, [1, 6, 9, 14, 203, 328]),
(1361753880209, 6, 4, [6, 9, 856]),
(1628744948329, 19, 3, [1, 13, 384, 594])
],
#[
(1633552383739, 2, 1, [1, 4, 591, 600]),
(1874852932273, 7, 4, [1, 128, 168, 495]),
(2108505761893, 2, 2, [1, 1, 1, 1, 1, 1, 1, 1, 7, 19, 534]),
(2134473455341, 6, 2, [1, 1, 1, 1, 1, 2, 46, 714]),
(2171388367013, 2, 2, [13, 39, 97, 588]),
(2454335007529, 7, 3, [1, 7, 18, 186, 529]),
(2481357870461, 2, 2, [2, 3, 3, 37, 212, 370]),
(2492829362227, 2, 1, [1, 3, 970]),
(3212240478767, 5, 1, [4, 36, 308, 606]),
(3237765225301, 2, 2, [1, 1, 2, 2, 8, 16, 81, 338]),
(3666499598977, 7, 7, [1, 7, 890]),
(3979647770569, 19, 3, [1, 506, 740]),
(4162889439151, 3, 1, [1, 2, 2, 5, 29, 794]),
(4661402165281, 53, 5, [1, 1, 1, 1, 1, 2, 3, 8, 8, 485]),
(4888164223973, 2, 2, [63, 193, 724]),
(4959636586609, 21, 4, [1, 4, 6, 6, 35, 611]),
(6090817323763, 22, 1, [1, 1, 1, 1, 6, 9, 11, 712]),
(6281197643003, 2, 1, [47, 467, 665]),
(6374800897271, 7, 1, [2, 5, 496, 701]),
(6794091374761, 14, 3, [1, 1, 1, 2, 541, 565]),
(8737481256739, 2, 1, [1, 5, 11, 27, 810]),
(8868050880709, 2, 2, [1, 8, 574, 635]),
(10044059578457, 3, 3, [11, 21, 883]),
(12157638382717, 6, 2, [1, 51, 386, 646]),
(15188886343541, 3, 2, [2, 3, 5, 938]),
(15571335384347, 2, 1, [3, 17, 286, 750]),
(16706271856189, 6, 2, [1, 189, 902]),
(21447759873271, 6, 1, [1, 2, 12, 15, 877]),
(21637352667779, 2, 1, [327, 916]),
(22125996444329, 3, 3, [3, 9, 947]),
(22735632934561, 19, 5, [1, 2, 3, 5, 48, 115, 278]),
(23738207557447, 5, 1, [1, 1, 1, 6, 59, 200, 532]),
(23792163643711, 3, 1, [1, 1, 2, 3, 4, 9, 11, 23, 494]),
(24587411156281, 22, 3, [1, 1, 1, 1, 1, 1, 2, 3, 8, 230, 253]),
(25431600467239, 3, 1, [1, 3, 992]),
(25535754811081, 26, 3, [1, 1, 2, 7, 926]),
(26581919562271, 3, 1, [1, 1, 2, 16, 930]),
(31308249137777, 3, 4, [5, 418, 778]),
(38501041875001, 11, 3, [1, 2, 2, 2, 2, 2, 2, 2, 7, 39, 341]),
(42272797713043, 2, 1, [1, 5, 8, 73, 309, 414]),
(45920153384867, 2, 1, [11, 994]),
(46082924181817, 5, 3, [1, 616, 768]),
(53586124207787, 2, 1, [748, 753]),
(64244809575341, 3, 2, [2, 1016]),
(66988220431117, 6, 2, [1, 7, 8, 52, 285, 422]),
(71517767279107, 3, 1, [1, 690, 781]),
(83181652304609, 3, 5, [4, 5, 24, 49, 685]),
(89620825374601, 29, 3, [1, 2, 2, 5, 14, 17, 195, 253])
],
#[
(147053007410401, 17, 5, [1, 1, 2, 2, 3, 5, 25, 716]),
(150220315444217, 3, 3, [8, 55, 924]),
(164204573839769, 3, 3, [3, 3, 3, 3, 4, 12, 237, 366]),
(284222586503623, 3, 1, [1, 5, 95, 391, 672]),
(329573417220613, 6, 2, [1, 1, 14, 434, 782]),
(403316413944121, 7, 3, [1, 1, 2, 8, 964]),
(438772746931693, 2, 2, [1, 754, 760]),
(460430501286229, 6, 2, [1, 4, 6, 37, 69, 734]),
(516819702174833, 3, 4, [3, 523, 843]),
(608459012088799, 3, 1, [1, 5, 143, 552, 566]),
(640165704508723, 3, 1, [1, 3, 9, 62, 194, 691]),
(667929705480493, 2, 2, [1, 3, 5, 993]),
(848080440726643, 2, 1, [1, 1, 6, 6, 289, 821]),
(1034150930241911, 11, 1, [2, 5, 432, 888]),
(1095832589179957, 6, 2, [1, 7, 18, 19, 114, 705]),
(1806333581650573, 5, 2, [1, 1, 1, 5, 13, 265, 779]),
(1998136434899089, 19, 4, [1, 1, 4, 1005]),
(2059647179472887, 7, 1, [16, 321, 463, 592]),
(2095189094782807, 5, 1, [1, 4, 39, 45, 173, 676]),
(2143114321458181, 6, 2, [1, 2, 3, 8, 157, 861]),
(2864226125209369, 11, 3, [1, 7, 1025]),
(3008341697294809, 13, 3, [1, 1, 3, 7, 510, 764]),
(5207826497153857, 7, 6, [1, 144, 958]),
(5476770607009211, 2, 1, [2, 679, 897]),
(9472026608675509, 2, 2, [1, 12, 210, 257, 738]),
(9591747601508669, 2, 2, [166, 1009]),
(9786848809951789, 6, 2, [1, 24, 92, 302, 735]),
(10123342660183913, 3, 3, [16, 1035]),
(13155510422009633, 3, 5, [7, 1036]),
(15199221608544481, 22, 5, [1, 2, 5, 509, 828]),
(19923792053381273, 3, 3, [3, 7, 10, 991]),
(20986207825565581, 18, 2, [1, 2, 5, 35, 102, 873]),
(21074379428267059, 2, 1, [1, 178, 1015]),
(21180247636732981, 6, 2, [1, 2, 16, 531, 848]),
(23172458757458603, 2, 1, [139, 1031]),
(23977637218789069, 2, 2, [1, 1072]),
(26933356951273517, 2, 2, [17, 68, 246, 853]),
(27145365052629449, 3, 3, [14, 15, 27, 29, 849]),
(30083416972948091, 2, 1, [2, 1077]),
(33947144411776049, 3, 4, [30, 1034]),
(50094621840294217, 10, 3, [1, 1, 542, 941]),
(59509429687890001, 22, 4, [1, 1, 2, 2, 2, 2, 3, 5, 10, 102, 643]),
(60081451169922001, 22, 4, [1, 1, 2, 2, 2, 3, 5, 10, 102, 709]),
(61207678338064991, 13, 1, [2, 9, 22, 30, 954]),
(70481639356206251, 2, 1, [2, 2, 2, 2, 2, 8, 986]),
(95910548875156277, 2, 2, [1091]),
(112835047682166217, 15, 3, [1, 4, 155, 296, 846]),
(129044008326199409, 3, 4, [5, 7, 353, 473, 599])
],
#[
(153815708921235043, 3, 1, [1, 4, 15, 16, 996]),
(258243771918645319, 3, 1, [1, 5, 15, 517, 909]),
(342292611539519453, 2, 2, [3, 739, 923]),
(345835715784134977, 5, 6, [1, 1, 297, 977]),
(397823386118610689, 3, 8, [9, 1050]),
(446161838530447577, 3, 3, [410, 1020]),
(465314420407473281, 6, 7, [2, 3, 655, 863]),
(625552508473588471, 3, 1, [1, 2, 10, 18, 644, 808]),
(678942888235520981, 2, 2, [2, 1095]),
(777612767772190289, 3, 4, [13, 16, 20, 530, 746]),
(909456847814334401, 3, 6, [2, 2, 3, 3, 3, 42, 498, 617]),
(1547355341777494553, 3, 3, [9, 22, 171, 583, 656]),
(2286922326367213333, 6, 2, [1, 1, 3, 59, 306, 935]),
(2493674270754063203, 2, 1, [5, 1101]),
(2553743707901843027, 2, 1, [21, 219, 310, 915]),
(2802204291103029121, 23, 7, [1, 2, 3, 4, 37, 973]),
(3602372010909260861, 2, 2, [2, 14, 537, 560, 674]),
(5059342129315451977, 15, 3, [1, 1, 437, 1019]),
(5079304643216687969, 3, 5, [3, 3, 12, 12, 578, 791]),
(7345219640942363023, 3, 1, [1, 1, 1, 851, 904]),
(8124604717965111529, 7, 3, [1, 7, 10, 23, 419, 884]),
(14295232962155880781, 13, 2, [1, 2, 86, 1064]),
(21363981507860375753, 6, 3, [7, 451, 507, 855]),
(25624086211087345243, 2, 1, [1, 1, 1, 776, 965]),
(26837241260899651321, 7, 3, [1, 2, 6, 1084]),
(37007700327977836913, 3, 4, [3, 5, 13, 689, 891]),
(68607669791016399991, 15, 1, [1, 2, 1116]),
(74535675530760254357, 2, 2, [3, 3, 3, 5, 608, 952]),
(152232436376690834903, 5, 1, [412, 576, 968]),
(172827552198815888791, 6, 1, [1, 2, 5, 5, 13, 683, 903]),
(205780214572574499743, 5, 1, [12, 12, 1099]),
(240031591394168814433, 11, 5, [1, 67, 800, 879]),
(299541552154912341601, 7, 5, [1, 2, 2, 684, 978]),
(1068567390230179398071, 7, 1, [2, 526, 1074]),
(1261549391703510455339, 2, 1, [5, 7, 1118]),
(3570677866897550288203, 2, 1, [1, 15, 20, 1104]),
(4008706611433319119433, 3, 3, [68, 499, 1046]),
(5747338499820296170481, 3, 4, [2, 5, 19, 870, 872]),
(8761921787814220115543, 5, 1, [31, 67, 351, 538, 864]),
(8871726015923707071209, 3, 3, [15, 880, 969]),
(10102510520695756079381, 2, 2, [2, 6, 7, 522, 711, 788]),
(13012873776055827785521, 26, 4, [1, 1, 1, 2, 9, 862, 905]),
(13556977855916656965737, 3, 3, [68, 91, 1082]),
(14008364639128540436401, 17, 4, [1, 1, 2, 2, 13, 17, 651, 925]),
(21441970593484574539001, 6, 3, [2, 2, 2, 3, 3, 3, 20, 348, 571, 698]),
(23320317172851318360001, 22, 6, [1, 2, 2, 2, 2, 5, 6, 17, 64, 395, 737]),
(71225159567951317923809, 3, 5, [4, 4, 675, 1044]),
(75649382555448580095589, 6, 2, [1, 3, 7, 33, 641, 1000])
],
#[
(91029014606406186465761, 3, 5, [2, 4, 822, 1003]),
(102651353523520067851969, 7, 6, [1, 10, 177, 687, 943]),
(166920494470009031381527, 3, 1, [1, 1, 1, 1, 5, 11, 16, 799, 913]),
(288231038713838413442281, 13, 3, [1, 2, 19, 31, 1105]),
(308942475257273345172721, 19, 4, [1, 1, 2, 3, 550, 765, 847]),
(374904297135400486961653, 5, 2, [1, 8, 920, 989]),
(599659003321309822423087, 3, 1, [1, 1, 15, 640, 1071]),
(604088623657497125653141, 2, 2, [1, 2, 18, 584, 692, 906]),
(2047572230657338751575051, 13, 1, [1, 1, 2, 2, 16, 47, 1107]),
(2064327693688750074571009, 19, 8, [1, 1, 4, 6, 783, 985]),
(2139394584139459943679233, 3, 8, [42, 570, 1062]),
(2223025279839188798137561, 13, 3, [1, 1, 1, 2, 4, 7, 490, 1059]),
(2645746363545990618825781, 6, 2, [1, 2, 4, 1140]),
(6019022585035590658668001, 23, 5, [1, 1, 2, 2, 2, 3, 3, 842, 962]),
(6509387183417404924784917, 14, 2, [1, 3, 4, 429, 653, 998]),
(11735415506748076408140121, 34, 3, [1, 1, 1, 2, 3, 7, 127, 186, 322, 525, 623]),
(13338151679035132788825367, 3, 1, [1, 1163]),
(14551915228363037109375001, 11, 3, [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 10, 127, 322]),
(23653200983830003298459393, 3, 8, [84, 1134]),
(24625444126052524088217281, 3, 6, [2, 17, 1138]),
(85725237432926769781584361, 14, 3, [1, 2, 4, 83, 104, 629, 997]),
(86336058161143199543775877, 6, 2, [1, 1, 7, 633, 1109]),
(140194179307171898833699259, 2, 1, [4, 17, 639, 805, 946]),
(343394891405683514842468393, 5, 3, [1, 1, 833, 1100]),
(514845603025661988644048801, 6, 5, [2, 2, 3, 12, 346, 1106]),
(539344757336151926206665601, 19, 7, [1, 2, 2, 727, 1088]),
(638034496900930046958195503, 5, 1, [11, 945, 1066]),
(657662589366130260200486879, 7, 1, [9, 14, 55, 96, 819, 963]),
(772557938155429260697128053, 2, 2, [20, 1164]),
(818704601618710872093139277, 2, 2, [4, 4, 23, 86, 125, 1096]),
(889988147002015336570560929, 3, 5, [5, 1162]),
(972580183099746430196078951, 13, 1, [2, 2, 811, 900, 901]),
(1129448349501082362870332521, 11, 3, [1, 2, 8, 86, 881, 1011]),
(5886385557127588787895142453, 2, 2, [1, 1, 3, 207, 1146]),
(6991534583743240427638484551, 3, 1, [1, 2, 2, 124, 723, 1090]),
(9080418348371887359375390001, 23, 4, [1, 2, 2, 2, 2, 4, 5, 12, 19, 52, 94, 376, 893]),
(10910444855403996246103496881, 17, 4, [1, 2, 4, 5, 19, 229, 564, 1039]),
(21654472202540732126905077281, 3, 5, [2, 7, 7, 1157]),
(46960114984715355371057209459, 2, 1, [1, 304, 323, 491, 1083]),
(96132956782643741951225664001, 14, 9, [1, 2, 2, 2, 4, 5, 8, 1132]),
(194516036619949286039215790201, 3, 3, [2, 2, 1183]),
(227376585863531112677002031251, 2, 1, [1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 9, 10, 13, 30, 74, 84, 358, 659]),
(235455422285103551515805698121, 3, 3, [2, 1185]),
(1068069747812156898608019272023, 3, 1, [1, 1, 1, 10, 1178]),
(2213895710934906295050485076049, 19, 4, [1, 4, 81, 454, 762, 1051]),
(2739177855667309845605995807633, 10, 4, [1, 1, 7, 313, 511, 1121]),
(5465713352000770660547109750601, 11, 3, [1, 2, 2, 8, 18, 23, 326, 784, 1002]),
(7957141013471106527440814723329, 13, 8, [1, 1, 3, 51, 1161])
],
#[
(13148832195720299503896018648521, 3, 3, [2, 3, 1190]),
(19175675206152077061206122104001, 19, 6, [1, 2, 2, 2, 6, 85, 187, 1130]),
(56373078952722628530598981268453, 2, 2, [3, 4, 5, 12, 1175]),
(67453888113427805316462991886411, 2, 1, [2, 15, 476, 669, 1123]),
(177635683940025046467781066894531, 3, 1, [1, 2, 14, 371, 983, 1047]),
(431947226814793053965448991778881, 17, 6, [1, 1, 2, 3, 9, 11, 14, 950, 1042]),
(1337492267798771290805647773422077, 5, 2, [1, 1, 42, 1192]),
(3606111178858471338888136017414401, 3, 8, [2, 2, 3, 85, 86, 937, 1049]),
(249573426944146284704352710315893441, 19, 6, [1, 2, 4, 12, 21, 90, 184, 1144]),
(486094240953215925972763680574911509, 2, 2, [12, 378, 461, 1168]),
(9519524151770349914726200576714027279, 3, 1, [1, 20, 975, 1154]),
(38306388520734516361166168462373942791, 7, 1, [2, 28, 94, 1203]),
(1092822132265806461035989014934429610237, 11, 2, [1, 3, 19, 32, 1206]),
(1334402673828313149547634216455312875601, 17, 4, [1, 2, 2, 9, 64, 84, 444, 867, 1097]),
(1525232909614393122492231472253560091011, 15, 1, [1, 1, 2, 141, 356, 477, 922, 1094]),
(24554874798220986864643786538129965751201, 6, 5, [2, 2, 3, 7, 612, 1195]),
(35693066910673957365754422453279724246099, 3, 1, [1, 1112, 1142]),
(201729070811027930976007420652223887947601, 3, 4, [2, 2, 10, 956, 1179]),
(510241095096183757930733363918820917976121, 29, 3, [1, 1, 2, 11, 1211]),
(866045826217429047955512285857200683875803, 7, 1, [1, 19, 143, 303, 543, 1186]),
(935213864500231208652603316429973471246089, 19, 3, [1, 4, 14, 340, 1068, 1125]),
(6024755008503718879637454900799779717810167, 5, 1, [5, 48, 364, 839, 894, 1117]),
(132331554743163541916284364878460504933118649, 13, 3, [1, 1, 13, 77, 885, 1194]),
(11293772630057337854244300009061892827351888021, 2, 2, [1, 2, 3, 8, 10, 18, 45, 326, 668, 784, 860, 984]),
(18607929421228039083223253529869111644362732899, 2, 1, [19, 1026, 1075, 1081]),
(214752088491462210591995581828628861192144614553, 3, 3, [3, 3, 4, 8, 10, 797, 1207]),
(30319589876521738837586350091112786441985691445677, 2, 2, [17, 67, 681, 741, 1079, 1086]),
(534366212823606171881874993300544219189772104182089, 3, 3, [15, 398, 638, 763, 1008, 1127]),
(10371047328004711415976187888122003157511900197790591281, 17, 4, [1, 1, 2, 5, 379, 981, 1209]),
(70428891762314813065030162577211102163884841172869640873, 3, 3, [9, 388, 898, 1216]),
(83444903937506307499012871042158205119704061635459618689, 3, 7, [11, 20, 189, 514, 895, 1022, 1137]),
(24171717725330873572798545219226642215966994254472458802413313, 7, 8, [1, 1, 35, 89, 649, 866, 1214]),
(12621774483536188886587657044524576122057624161243438720703125000001, 22, 6, [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6, 10, 64, 102, 395, 643, 976]),
(386351092900612873139777599710627862374177787331266972225815987845011959800953, 26, 3, [1, 3, 4, 6, 11, 24, 78, 974, 1229]),
(1157409822348098469384602128957288052006070702052516944254770910797210840078500601, 17, 3, [1, 2, 2, 16, 493, 749, 1024, 1037, 1213]),
(17298244498006001776733260622470717119751907722059351560259725074404263356882341457, 7, 4, [1, 1, 6, 99, 200, 276, 670, 702, 1063, 1221]),
(751114601164400963558298106851275193494354988352771579238818981647550964507812890001, 19, 4, [1, 1, 2, 2, 2, 2, 3, 4, 5, 10, 12, 17, 19, 41, 52, 94, 102, 209, 243, 359, 376, 643, 835, 893, 1149]),
(8670367881621696201246383264395739338019619427601080980701370016748806481465099715917129, 3, 3, [4, 9, 18, 1053, 1181, 1219])
]
]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ckPart0 (b : ℕ) (l : 0 ≤ b) (u : b < 24) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ckPart1 (b : ℕ) (l : 24 ≤ b) (u : b < 48) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ckPart2 (b : ℕ) (l : 48 ≤ b) (u : b < 72) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ckPart3 (b : ℕ) (l : 72 ≤ b) (u : b < 78) :
    blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem ckValid (i : ℕ) (hi : i < 1248) : (certificateValid certificates) i := by
  apply block_point (P := (certificateValid certificates)) (by decide : 0 < 16)
  have h : i/16 < 78 := by omega
  by_cases h0 : i/16 < 24
  · exact ckPart0 _ (by omega) h0
  by_cases h1 : i/16 < 48
  · exact ckPart1 _ (by omega) h1
  by_cases h2 : i/16 < 72
  · exact ckPart2 _ (by omega) h2
  exact ckPart3 _ (by omega) h

set_option maxRecDepth 64000 in
private theorem allCertificates (i : ℕ) (hi : i < certificates.size*48) :
    certificateValid certificates i := by
  have hsize : certificates.size*48 = 1248 := by decide +kernel
  rw [hsize] at hi
  exact ckValid i hi

def bounds : Array (ℕ × List ℕ) := #[
(2, [1, 5]),
(2, [0, 1, 5, 64]),
(6, [3, 5, 10, 102]),
(4, [1, 5, 6, 64, 395]),
(2, [1, 4, 5, 12, 19, 94, 376]),
(6, [0, 3, 5, 10, 64, 102, 643]),
(2, [1, 5, 9, 84, 444, 867]),
(4, [0, 1, 5, 6, 64, 255, 395, 813]),
(6, [1, 3, 5, 7, 10, 11, 102, 127, 322, 759]),
(2, [0, 1, 4, 5, 12, 19, 52, 64, 94, 376, 893]),
(2, [1, 5, 8, 18, 23, 326, 784, 1002]),
(12, [3, 5, 6, 10, 64, 102, 395, 643, 976]),
(26, [1, 15, 324, 502, 876, 1054]),
(2, [0, 1, 5, 9, 64, 84, 444, 867, 1097]),
(6, [3, 4, 5, 10, 12, 17, 19, 41, 94, 102, 209, 243, 359, 376, 835]),
(8, [1, 5, 6, 64, 106, 255, 395, 813, 838, 982]),
(2, [1, 5, 78, 226, 270, 449, 519, 820, 887, 942]),
(6, [0, 1, 3, 5, 7, 10, 11, 20, 64, 102, 127, 322, 643, 663, 759, 910]),
(2, [1, 5, 42, 121, 342, 445, 609, 736, 929, 1076]),
(4, [1, 4, 5, 6, 12, 19, 52, 64, 94, 376, 395, 468, 893, 1114]),
(42, [5, 9, 10, 13, 30, 74, 84, 102, 252, 358, 444, 659, 867, 1041]),
(2, [0, 1, 5, 8, 18, 23, 64, 326, 784, 1002, 1187]),
(2, [1, 5, 14, 371, 983, 1047, 1198]),
(12, [0, 3, 5, 6, 10, 24, 64, 102, 255, 395, 643, 813, 976, 1135]),
(2, [1, 4, 5, 12, 19, 25, 53, 77, 94, 222, 376, 619, 775, 882, 967, 1055]),
(26, [0, 1, 15, 64, 324, 502, 527, 876, 987, 1054, 1103]),
(18, [3, 5, 7, 10, 11, 28, 37, 57, 89, 102, 127, 300, 322, 482, 759, 790, 1169]),
(4, [1, 5, 6, 9, 29, 64, 67, 84, 395, 444, 867, 921, 1097, 1129]),
(2, [1, 5, 16, 493, 749, 1024, 1037, 1213]),
(6, [0, 3, 4, 5, 10, 12, 17, 19, 41, 52, 64, 94, 102, 209, 243, 359, 376, 643, 835, 893, 1149]),
(2, [1, 5, 170, 217, 803, 959, 1111, 1124, 1153]),
(8, [0, 1, 5, 6, 64, 106, 122, 255, 395, 813, 838, 982, 1018, 1191]),
(6, [3, 5, 8, 10, 18, 23, 45, 102, 183, 326, 668, 784, 860, 984, 1002, 1166]),
(2, [0, 1, 5, 32, 64, 78, 226, 270, 449, 519, 671, 820, 887, 942, 1001, 1006, 1023]),
(2, [1, 4, 5, 9, 12, 19, 46, 59, 84, 94, 105, 301, 376, 444, 787, 841, 867, 928, 1200]),
(12, [1, 3, 5, 6, 7, 10, 11, 20, 64, 102, 127, 169, 322, 395, 643, 663, 759, 910, 976, 1197]),
(2, [1, 5, 34, 374, 381, 508, 812, 948, 1028, 1048, 1218]),
(2, [0, 1, 5, 42, 64, 85, 121, 342, 445, 609, 736, 929, 1076, 1126, 1189]),
(78, [3, 10, 15, 21, 36, 102, 272, 324, 502, 769, 876, 927, 1038, 1054, 1065, 1067]),
(4, [0, 1, 4, 5, 6, 12, 19, 52, 64, 94, 255, 376, 395, 468, 813, 852, 893, 979, 1114, 1171]),
(2, [1, 5, 22, 512, 604, 614, 758, 919, 1004, 1080, 1122, 1202]),
(42, [0, 5, 9, 10, 13, 30, 64, 74, 84, 102, 252, 347, 358, 444, 562, 643, 659, 867, 1041, 1097, 1165]),
(2, [1, 5, 39, 191, 379, 911, 936, 1007, 1012, 1133, 1222]),
(4, [1, 5, 6, 8, 18, 23, 64, 326, 395, 413, 686, 784, 1002, 1150, 1152, 1187]),
(6, [1, 3, 4, 5, 7, 10, 11, 12, 17, 19, 41, 94, 102, 127, 158, 209, 243, 322, 359, 376, 598, 759, 801, 835, 874, 1027, 1043, 1098]),
(2, [0, 1, 5, 14, 64, 371, 983, 1047, 1057, 1198, 1225]),
(2, [1, 5, 231, 320, 406, 949, 1060, 1120, 1204, 1220]),
(24, [3, 5, 6, 10, 24, 43, 64, 102, 106, 255, 395, 643, 813, 838, 976, 982, 1078, 1135, 1177]),
(2, [1, 5, 9, 44, 84, 444, 824, 867, 914, 1014, 1058, 1131, 1148, 1193]),
(2, [0, 1, 4, 5, 12, 19, 25, 52, 53, 64, 77, 94, 222, 299, 376, 589, 619, 682, 775, 882, 893, 967, 1055, 1217]),
(6, [3, 5, 10, 26, 78, 102, 226, 270, 349, 363, 449, 519, 563, 637, 662, 745, 798, 817, 820, 887, 942, 971, 995, 1128]),
(52, [1, 6, 15, 64, 324, 395, 502, 527, 868, 876, 899, 918, 987, 1045, 1054, 1103, 1182]),
(2, [1, 5, 27, 934, 951, 960, 1093, 1143, 1158, 1227]),
(18, [0, 3, 5, 7, 10, 11, 20, 28, 37, 57, 64, 89, 102, 127, 300, 322, 482, 546, 643, 663, 708, 731, 759, 790, 910, 961, 1145, 1169]),
(22, [1, 5, 8, 12, 18, 19, 23, 94, 326, 376, 572, 621, 658, 704, 784, 831, 859, 1002, 1119, 1172, 1188]),
(4, [0, 1, 5, 6, 9, 29, 64, 67, 84, 255, 395, 444, 630, 693, 780, 813, 867, 921, 1097, 1110, 1129, 1199]),
(6, [3, 5, 10, 42, 49, 102, 121, 342, 445, 456, 609, 736, 827, 929, 1010, 1076, 1151, 1167, 1173]),
(2, [0, 1, 5, 16, 50, 64, 136, 487, 493, 749, 1024, 1037, 1108, 1115, 1205, 1213]),
(2, [1, 5, 126, 932, 1017, 1073, 1089, 1160, 1234]),
(12, [3, 4, 5, 6, 10, 12, 17, 19, 41, 52, 64, 94, 102, 209, 243, 359, 376, 395, 468, 643, 835, 893, 917, 976, 1114, 1149, 1208]),
(2, [1, 5, 72, 118, 362, 373, 536, 953, 999, 1033, 1092, 1147, 1174, 1226]),
(2, [0, 1, 5, 64, 170, 217, 803, 959, 1111, 1124, 1153, 1236]),
(42, [1, 5, 7, 9, 10, 11, 13, 30, 74, 84, 102, 127, 133, 252, 322, 358, 444, 631, 648, 659, 715, 759, 806, 867, 912, 1021, 1040, 1041, 1056, 1156]),
(16, [1, 5, 6, 54, 64, 106, 122, 255, 395, 813, 838, 982, 1018, 1170, 1191, 1231]),
(26, [1, 4, 12, 15, 19, 31, 94, 324, 376, 441, 502, 558, 786, 876, 1032, 1054, 1069, 1085, 1087, 1228]),
(6, [0, 3, 5, 8, 10, 18, 23, 45, 64, 102, 183, 326, 643, 668, 784, 860, 878, 984, 1002, 1102, 1166, 1187, 1196]),
(2, [1, 5, 56, 200, 450, 471, 1013, 1159, 1223, 1237]),
(68, [1, 5, 32, 64, 78, 226, 270, 395, 449, 519, 671, 688, 820, 887, 942, 1001, 1006, 1023, 1235]),
(6, [3, 5, 10, 14, 33, 58, 102, 339, 371, 832, 836, 869, 955, 983, 990, 1029, 1047, 1052, 1061, 1184, 1198]),
(2, [0, 1, 4, 5, 9, 12, 19, 46, 52, 59, 64, 84, 94, 105, 301, 376, 444, 787, 841, 867, 893, 928, 1097, 1176, 1200, 1215]),
(2, [1, 5, 98, 129, 305, 837, 939, 980, 988, 1070, 1141, 1155, 1212, 1224]),
(12, [0, 1, 3, 5, 6, 7, 10, 11, 20, 24, 64, 102, 127, 169, 255, 322, 395, 643, 663, 759, 813, 910, 976, 1135, 1197, 1232]),
(2, [1, 5, 61, 747, 755, 809, 840, 972, 1113, 1139, 1180, 1210, 1230]),
(2, [0, 1, 5, 34, 64, 277, 374, 381, 508, 732, 812, 948, 1028, 1030, 1048, 1218, 1233]),
(6, [3, 4, 5, 10, 12, 17, 19, 25, 35, 41, 53, 77, 94, 102, 209, 222, 243, 280, 359, 376, 417, 581, 619, 710, 775, 802, 807, 825, 835, 854, 858, 882, 967, 1055, 1136, 1201])
]
def entry (k : ℕ) : ℕ × List ℕ := bounds[k-1]?.getD (0,[])
def root (k : ℕ) : ℕ := (entry k).1
def tailPrimes (k : ℕ) : List ℕ := (entry k).2.map (primeAt certificates)

def validBound (k : ℕ) : Prop :=
    (∀ j ∈ (entry k).2, j < certificates.size * 48) ∧
    (tailPrimes k).Nodup ∧
    4 * (root k)^2 * (tailPrimes k).prod + 1 = 5^(4*k) ∧
    0 < root k ∧ root k ≤ 78 ∧ (root k = 78 ↔ k = 39)

instance (k : ℕ) : Decidable (validBound k) := by
  unfold validBound
  infer_instance


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem boundsCheckPart0 (b : ℕ) (l : 0 ≤ b) (u : b < 15) :
    blockCheck (fun i => validBound (i+1)) 5 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem boundsCheckValid (i : ℕ) (hi : i < 75) : (fun i => validBound (i+1)) i := by
  apply block_point (P := (fun i => validBound (i+1))) (by decide : 0 < 5)
  have h : i/5 < 15 := by omega
  exact boundsCheckPart0 _ (by omega) h
theorem rootDvd {n b c : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hc : Squarefree c) (hd : n^2 ∣ b^2 * c) : n ∣ b := by
  have h0 : c ≠ 0 := hc.ne_zero
  have H := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd
  apply (Nat.factorization_le_iff_dvd hn.ne' hb.ne').mp
  intro p
  have h := H p
  rw [Nat.factorization_mul (by positivity) h0, Nat.factorization_pow,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at h
  have := hc.natFactorization_le_one p
  omega

theorem fromTable {n b c L : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : Squarefree c)
    (eq : 4 * b^2 * c + 1 = 5^L) :
    4 * n^2 ∣ 5^L - 1 ↔ n ∣ b := by
  rw [← eq,Nat.add_sub_cancel, mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
  exact ⟨rootDvd hn hb hc, fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _⟩

theorem exactBound {k : ℕ} (h : 1 ≤ k) (ht : k ≤ 75) :
    (∀ n : ℕ, 0 < n → (4*n^2 ∣ 5^(4*k)-1 ↔ n ∣ root k)) ∧
    0 < root k ∧ root k ≤ 78 ∧ (root k = 78 ↔ k = 39) := by
  have hv : validBound k := by
    have H := boundsCheckValid (k-1) (by omega)
    change validBound (k-1+1) at H
    rwa [Nat.sub_add_cancel h] at H
  obtain ⟨hidx,hdist,heq,hb,hrest⟩ := hv
  refine ⟨?_, hb, hrest⟩
  have hp : ∀ p ∈ tailPrimes k, Nat.Prime p := by
    intro p hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact prime_of_certificates allCertificates j (hidx j hj)
  have hn0 : (tailPrimes k).prod ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_add] at heq
    have : 1 < (5:ℕ)^(4*k) := one_lt_pow₀ (by decide) (by omega)
    omega
  have hsq : Squarefree (tailPrimes k).prod := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList hn0]
    exact (Nat.primeFactorsList_unique rfl hp).nodup_iff.mp hdist
  intro n hn
  exact fromTable hn hb hsq heq



def step (n c : ℕ) : ℕ :=
  if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n^2) / 5 else 0

theorem carry {n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1) (r : ℕ)
    (h : (step n)^[r] 1 ≠ 0) :
    (step n)^[r] 1 ≤ n^2 ∧ 5^r * (step n)^[r] 1 ≡ 1 [MOD 4*n^2] := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact ⟨Nat.succ_le_of_lt (by positivity), Nat.ModEq.rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    let c := (step n)^[r] 1
    change step n c ≠ 0 at h
    have hc : c ≠ 0 := fun e => h (by rw [e]; rfl)
    obtain ⟨hc',he⟩ := ih hc
    change c ≤ n^2 at hc'
    have hstep : step n c ≤ n^2 ∧ 5 * step n c ≡ c [MOD 4*n^2] := by
      unfold step at h ⊢
      split_ifs at h ⊢ with hz ho
      · exact ⟨by omega, by rw [show 5 * (c / 5) = c by omega]⟩
      · refine ⟨by omega, ?_⟩
        rw [show 5 * ((c + 4 * n^2) / 5) = (4*n^2)*1 + c by omega]
        exact Nat.ModEq.modulus_mul_add
      · contradiction
    rw [pow_succ 5, mul_assoc]
    exact ⟨hstep.1, (hstep.2.mul_left _).trans he⟩

/-- Return gives small representatives of *both* a power and its inverse. -/
theorem smallPair {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) (r : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ n^2 ∧ 0 < b ∧ b ≤ n^2 ∧
      5^r ≡ a [MOD 4*n^2] ∧ 5^r * b ≡ 1 [MOD 4*n^2] := by
  have hne := R_mo_501888_R2_H2_R1_H1_R1.avoid_zero (f := step n) (by rfl) hN hr
  let s := N*r-r
  have ht : r+s = N*r := Nat.add_sub_of_le (Nat.le_mul_of_pos_left r hN)
  have hr' : (step n)^[r+s] 1 = 1 := by
    rw [ht, Function.iterate_mul]
    exact Function.iterate_fixed hr r
  have hv := (carry hn hs (r+s) (hne _)).2
  rw [hr', mul_one, pow_add] at hv
  obtain ⟨hu,hu'⟩ := carry hn hs s (hne _)
  obtain ⟨hw,hw'⟩ := carry hn hs r (hne _)
  refine ⟨_, _, Nat.pos_of_ne_zero (hne s), hu, Nat.pos_of_ne_zero (hne r), hw, ?_, hw'⟩
  have h₁ := hu'.symm.mul_left (5^r)
  rw [mul_one, ← mul_assoc] at h₁
  exact h₁.trans (by simpa only [one_mul] using hv.mul_right ((step n)^[s] 1))

/-- Near the identity, inversion is linear. Small residues then force equality.
There is no cutoff on N, n or r in this implication. -/
theorem rigidity {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) {r : ℕ}
    (hd : 2*n ∣ 5^r-1) : 4*n^2 ∣ 5^r-1 := by
  obtain ⟨a,b,ha,ha',hb,hb',hx,hy⟩ := smallPair hn hs hN hr r
  have hsq : 4*n^2 ∣ (5^r-1)^2 := by
    rw [show 4*n^2 = (2*n)^2 by ring]
    exact pow_dvd_pow_of_dvd hd 2
  have hpos : 0 < (5:ℕ)^r := by positivity
  have hlin : 5^r * 5^r + 1 ≡ 2 * 5^r [MOD 4*n^2] := by
    have e : 5^r * 5^r + 1 = (5^r-1)^2 + 2 * 5^r := by
      generalize (5:ℕ)^r = u at hpos ⊢
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [e]
    simpa only [zero_add] using hsq.modEq_zero_nat.add_right (2 * 5^r)
  have eq : a + b ≡ 2 [MOD 4*n^2] := calc
    a + b ≡ 5^r + b [MOD 4*n^2] := hx.symm.add_right _
    _ ≡ (5^r * 5^r + 1) * b [MOD 4*n^2] := by
      rw [add_mul, one_mul, mul_assoc]
      simpa only [mul_one] using (hy.symm.mul_left (5^r)).add_right b
    _ ≡ (2 * 5^r) * b [MOD 4*n^2] := hlin.mul_right _
    _ ≡ 2 [MOD 4*n^2] := by
      rw [mul_assoc]
      simpa only [mul_one] using hy.mul_left 2
  have ab := eq.eq_of_lt_of_lt (by omega) (by omega)
  rw [show a = 1 by omega] at hx
  exact hx.symm.dvd'

theorem liftAux {n r p : ℕ} (hn : 0 < n) (hr : 0 < r) (hp : p.Prime)
    (hd : p ∣ 5^r-1) :
    (5^(r*(2*n))-1).factorization p =
    (5^r-1).factorization p + (2*n).factorization p := by
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      pow_mul]
  have h5 : 1 < (5:ℕ)^r := Nat.one_lt_pow hr.ne' (by decide)
  have hne : ¬p ∣ 5^r := by
    intro h
    have ht : p ∣ 1 := by
      simpa only [Nat.sub_sub_self h5.le] using Nat.dvd_sub h hd
    exact hp.not_dvd_one ht
  rcases hp.eq_two_or_odd with he|ho
  · subst p
    have h4 : 5^r ≡ 1 [MOD 4] := by
      simpa using (show 5 ≡ 1 [MOD 4] by decide).pow r
    have hm : 5^r % 4 = 1 := h4
    have hv : padicValNat 2 (5^r+1) = 1 := by
      have h := fun l : ℕ => (padicValNat_dvd_iff_le (p := 2) (n := l)
        (show 5^r+1 ≠ 0 by omega))
      have hlo := (h 1).mp (by norm_num; omega)
      have hhi : ¬ 2 ≤ padicValNat 2 (5^r+1) := mt (h 2).mpr (by norm_num; omega)
      omega
    have hu := padicValNat.pow_two_sub_one h5 hne (n := 2*n) (by positivity) (even_two_mul _)
    omega
  · let _ : Fact p.Prime := ⟨hp⟩
    simpa only [one_pow] using padicValNat.pow_sub_pow (Nat.odd_iff.mpr ho) h5 hd hne (n := 2*n) (by positivity)

/-- The period already occurs modulo the product of the distinct odd primes
dividing n. This works for arbitrary positive N and arbitrary exponents r. -/
theorem primeRigidity {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) {r : ℕ} (h : 0 < r)
    (hd : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 5^r-1) :
    4*n^2 ∣ 5^r-1 := by
  have hpos : 0 < 5^(r*(2*n))-1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have hq : ∀ p : ℕ, p.Prime → p ∣ 2*n →
      (5^(r*(2*n))-1).factorization p =
      (5^r-1).factorization p + (2*n).factorization p := by
    intro p hp hv
    apply liftAux hn h hp
    rcases hp.dvd_mul.mp hv with h2|hn'
    · have hh : 5^r ≡ 1 [MOD 2] := by
        simpa using (show 5 ≡ 1 [MOD 2] by decide).pow r
      exact dvd_trans h2 hh.symm.dvd'
    · exact hd p hp hn'
  have h2 : 2*n ∣ 5^(r*(2*n))-1 := by
    apply (Nat.factorization_le_iff_dvd (by positivity) hpos.ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hv : p ∣ 2*n
      · rw [hq p hp hv]
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hv]
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      omega
  have h4 := rigidity hn hs hN hr h2
  rw [show 4*n^2 = (2*n)^2 by ring] at h4
  apply rigidity hn hs hN hr
  have h5 : 0 < 5^r-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow h.ne' (by decide))
  apply (Nat.factorization_le_iff_dvd (by positivity) h5.ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases hv : p ∣ 2*n
    · have hle := (Nat.factorization_le_iff_dvd (by positivity) hpos.ne').mpr h4 p
      rw [hq p hp hv, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hv]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega


def fast (m : ℕ) : ℕ → ℕ → ℕ
| 0,_ => 1
| k+1,e => Nat.mod (Nat.mul (Nat.pow (fast m k (Nat.div e 2)) 2)
    (Nat.add 1 (Nat.mul 4 (Nat.mod e 2)))) m

def checkSingle (p : ℕ) : Bool :=
  Nat.beq p 20771 || Nat.beq p 40487 ||
  (!(Nat.ble p 1000) && !(Nat.beq (Nat.gcd p (Nat.factorial 1000)) 1)) ||
  !(Nat.beq (fast (Nat.mul p p) 20 (Nat.sub p 1)) 1)

def consecutive : ℕ → ℕ → Bool
| 0, _ => true
| i+1, p => checkSingle p && consecutive i (Nat.add p 2)

theorem castFast (m : ℕ) : ∀ k e : ℕ, e < 2^k →
    (fast m k e : ZMod m) = (5 : ZMod m)^e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [fast,hz]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2^k := by omega
    rw [fast]
    change (((fast m k (e/2))^2 * (1+4*(e%2)) % m : ℕ) : ZMod m) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [h, show 1+4*(1:ℕ) = 5 by rfl, Nat.cast_ofNat, ← pow_succ,
        show e/2*2+1=e by omega]
    · rw [show e%2=0 by omega, mul_zero, add_zero, Nat.cast_one, mul_one,
        show e/2*2=e by omega]

theorem goodTest {p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (hs : p ≤ 1000000) (hpass : checkSingle p = true)
    (hd : p^2 ∣ 5^(p-1)-1) : p = 20771 ∨ p = 40487 := by
  have hnot : ¬ (Nat.ble p 1000 = false ∧ Nat.beq (Nat.gcd p (Nat.factorial 1000)) 1 = false) := by
    rintro ⟨h1,h2⟩
    have hl : ¬p ≤ 1000 := fun h => by rw [Nat.ble_eq.mpr h] at h1; contradiction
    have hu := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp hl)
    rw [hu.gcd_eq_one] at h2
    contradiction
  have h5 : 1 ≤ (5:ℕ)^(p-1) := Nat.succ_le_of_lt (by positivity)
  have hm : 1 ≡ 5^(p-1) [MOD p*p] := by
    rw [← sq]
    exact (Nat.modEq_iff_dvd' h5).mpr hd
  have hf : fast (p*p) 20 (p-1) ≡ 1 [MOD p*p] := by
    refine Nat.ModEq.trans ?_ hm.symm
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [castFast _ _ _ (by norm_num; omega), Nat.cast_pow, Nat.cast_ofNat]
  have hm' : 1 < p*p := by nlinarith
  have hb : fast (p*p) 20 (p-1) = 1 := by
    apply hf.eq_of_lt_of_lt _ hm'
    rw [fast]
    exact Nat.mod_lt _ (by omega)
  unfold checkSingle at hpass
  change (_ || _ || _ || !(Nat.beq (fast (p*p) 20 (p-1)) 1)) = true at hpass
  rw [hb] at hpass
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hpass
  exact (hpass.resolve_right (by decide)).resolve_right hnot

theorem inside {w a j : ℕ} (hj : j < w) (hc : consecutive w a = true) :
    checkSingle (2*j+a) = true := by
  induction w generalizing a j with
  | zero => omega
  | succ w ih =>
    rw [consecutive, Bool.and_eq_true] at hc
    cases j with
    | zero => simpa using hc.1
    | succ j =>
      rw [show 2*(j+1)+a=2*j+(a+2) by omega]
      exact ih (by omega) hc.2


def passed : Prop := ∀ p : ℕ, p.Prime → 2 < p → p ≤ 1000000 →
    p^2 ∣ 5^(p-1)-1 → p = 20771 ∨ p = 40487

def R : ℕ := 3939535169460
def supportList : List ℕ := [2,3,11,31,67,163,653,20771,40487]

theorem noFive {n : ℕ} (hs : n^2 % 5 = 1) : ¬ 5 ∣ n := by
  intro h
  have hm := Nat.mod_eq_zero_of_dvd (dvd_pow h (by decide : 2 ≠ 0))
  omega

theorem fermat {n p : ℕ} (hs : n^2 % 5 = 1) (hp : p.Prime)
    (hd : p ∣ n) : 5^(p-1) ≡ 1 [MOD p] := by
  apply Nat.ModEq.pow_card_sub_one_eq_one hp
  apply Nat.coprime_comm.mpr
  apply hp.coprime_iff_not_dvd.mpr
  intro h5
  have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
  exact noFive hs (eq ▸ hd)

theorem periodAt {n q r : ℕ} (hs : n^2 % 5 = 1) (hq : q.Prime) (hd : q ∣ n)
    (he : q-1 ∣ r) : q ∣ 5^r-1 := by
  obtain ⟨t,rfl⟩ := he
  have hv := (fermat hs hq hd).pow t
  rw [one_pow, ← pow_mul] at hv
  exact hv.symm.dvd'

/-- If all q-1 for primes q dividing n divide E, then a prime p dividing n
which does not divide E must be a base-five Wieferich prime. -/
theorem obstruction {N n p E : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) (hp : p.Prime) (ho : 2 < p)
    (hd : p ∣ n) (he : 0 < E) (hne : ¬p ∣ E)
    (hu : ∀ q : ℕ, q.Prime → q ∣ n → q-1 ∣ E) :
    p^2 ∣ 5^(p-1)-1 := by
  have hl := primeRigidity hn hs hN hr he
    (fun q hq hqd => periodAt hs hq hqd (hu q hq hqd))
  have hv : p^2 ∣ 5^E-1 := dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _) hl
  have hm := (fermat hs hp hd).symm.dvd'
  have h5 : 1 < (5:ℕ)^(p-1) := Nat.one_lt_pow (by omega) (by decide)
  have hx : ¬p ∣ 5^(p-1) := by
    intro ha
    have : p ∣ 1 := by simpa only [Nat.sub_sub_self h5.le] using Nat.dvd_sub ha hm
    exact hp.not_dvd_one this
  let _ : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨t,ht⟩ := hu p hp hd
  have ht' : t ≠ 0 := by rintro rfl; simp at ht; omega
  have htp : ¬ p ∣ t := fun h => hne (ht.symm ▸ dvd_mul_of_dvd_right h (p-1))
  have hval := padicValNat.pow_sub_pow hodd h5 hm hx ht'
  rw [one_pow, ← pow_mul, ← ht, padicValNat.eq_zero_of_not_dvd htp, add_zero] at hval
  have hbig : 1 < (5:ℕ)^E := Nat.one_lt_pow he.ne' (by decide)
  apply (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt h5).ne').mpr
  rw [← hval]
  exact (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hbig).ne').mp hv

theorem allPrimes : ∀ t ∈ supportList, Nat.Prime t := by
  intro t ht
  simp only [supportList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 32000 in
theorem inSupport {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hd : p ∣ R) :
    p ∈ supportList := by
  have he : R ∣ (5*supportList.prod)^6 := by decide +kernel
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow (dvd_trans hd he)) with h|h
  · exact False.elim (h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h))
  obtain ⟨q,hq,hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp h
  have ht := allPrimes
  exact ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hpq).symm ▸ hq

theorem supportPeriod : ∀ p ∈ supportList, p-1 ∣ R := by decide +kernel

/-- Choose the largest prime outside the closure of the two exceptions.
The factorial accounts for all smaller factors while excluding this prime. -/
theorem smoothSupport (htest : passed) {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 1000000) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ∈ supportList := by
  intro u hu hud
  by_contra hux
  let F := n.primeFactors.filter (fun v => v ∉ supportList)
  have hne : F.Nonempty :=
    ⟨u,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hu,hud,hn.ne'⟩,hux⟩⟩
  let p := F.max' hne
  obtain ⟨hh,hout⟩ := Finset.mem_filter.mp (F.max'_mem hne)
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hh
  change p.Prime at hp
  change p ∣ n at hd
  change p ∉ supportList at hout
  have hp' : 2 < p := by
    have h2 : p ≠ 2 := fun e => hout (e ▸ (by decide : 2 ∈ supportList))
    have := hp.two_le
    omega
  have h5 : p ≠ 5 := fun e => noFive hs (e ▸ hd)
  have he : 0 < R * (p-1).factorial := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have hnd : ¬p ∣ R * (p-1).factorial := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hout (inSupport hp h5 h)
    · have := hp.dvd_factorial.mp h
      omega
  have hw := obstruction hn hs hN hr hp hp' hd he hnd (by
    intro q hq hqd
    by_cases hs' : q ∈ supportList
    · exact dvd_mul_of_dvd_left (supportPeriod q hs') _
    · have hle : q ≤ p :=
        Finset.le_max' F q (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,hn.ne'⟩,hs'⟩)
      have := hq.two_le
      exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) _)
  rcases htest p hp hp' (hsm p hp hd) hw with e|e
  · exact hout (e ▸ (by decide : 20771 ∈ supportList))
  · exact hout (e ▸ (by decide : 40487 ∈ supportList))


theorem exactResidue (m r : ℕ) (h : r < 2^43) (hd : m ∣ 5^r-1) :
    residue m 5 43 r % m = 1 % m := by
  have hmod : 1 ≡ 5^r [MOD m] :=
    (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity))).mpr hd
  change residue m 5 43 r ≡ 1 [MOD m]
  apply Nat.ModEq.trans _ hmod.symm
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [cast_residue _ _ _ _ h, Nat.cast_pow]


def mult (p : ℕ) : ℕ := if p = 2 ∨ p = 3 then 2 else 1
def bases : List ℕ := 2 :: 3 :: supportList

theorem smoothDvd (htest : passed) {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 1000000) :
    n ∣ bases.prod := by
  have hall := smoothSupport htest hn hs hN hr hsm
  have hl := primeRigidity hn hs hN hr (by decide : 0 < R)
    (fun q hq hqd => periodAt hs hq hqd (supportPeriod q (hall q hq hqd)))
  have hb : bases.prod ≠ 0 := by decide +kernel
  apply (Nat.factorization_le_iff_dvd hn.ne' hb).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n
    · let _ : Fact p.Prime := ⟨hp⟩
      have table : ∀ q ∈ supportList, q^(mult q) ∣ bases.prod ∧
          let m := (q^(mult q+1))^2
          residue m 5 43 R % m ≠ 1 % m := by decide +kernel
      obtain ⟨hlo,hnot⟩ := table p (hall p hp hd)
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hbig := (padicValNat_dvd_iff_le hb).mp hlo
      suffices ¬mult p + 1 ≤ padicValNat p n by omega
      intro hex
      let m := (p^(mult p+1))^2
      have hpow : p^(mult p+1) ∣ n := (padicValNat_dvd_iff_le hn.ne').mpr hex
      have hm : m ∣ 5^R-1 := dvd_trans
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpow 2) 4) hl
      exact hnot (exactResidue m R (by decide) hm)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

def hit (a : ℕ) : List ℕ → Bool
  | [] => decide (a = 1 ∨ a^2 % 5 ≠ 1 ∨ (step a)^[9] 1 = 0)
  | p :: ps => hit a ps && hit (a*p) ps

theorem hitDvd {ps : List ℕ} (hpr : ∀ p ∈ ps, Nat.Prime p)
    {n a : ℕ} (hd : n ∣ ps.prod) (hh : hit a ps = true) :
    a*n = 1 ∨ (a*n)^2 % 5 ≠ 1 ∨ (step (a*n))^[9] 1 = 0 := by
  induction ps generalizing n a with
  | nil =>
    have he : n = 1 := Nat.eq_one_of_dvd_one hd
    simpa only [he, mul_one, hit, decide_eq_true_eq] using hh
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    rw [hit, Bool.and_eq_true] at hh
    have hp := hpr p (by simp)
    have hrest : ∀ q ∈ ps, Nat.Prime q := fun q h => hpr q (List.mem_cons_of_mem p h)
    by_cases hpn : p ∣ n
    · obtain ⟨t,rfl⟩ := hpn
      rw [Nat.mul_dvd_mul_iff_left hp.pos] at hd
      rw [← mul_assoc]
      exact ih hrest hd hh.2
    · have hco := (hp.coprime_iff_not_dvd.mpr hpn).symm
      exact ih hrest (hco.dvd_of_dvd_mul_left hd) hh.1

set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
theorem allHit : hit 1 bases = true := by decide +kernel

set_option maxRecDepth 48000 in
theorem smoothResult (htest : passed) {N n : ℕ} (hn : 0 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 1000000) : n = 1 := by
  have hd := smoothDvd htest hn hs hN hr hsm
  have hb : ∀ p ∈ bases, Nat.Prime p := by
    intro p h
    simp only [bases, List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact allPrimes p h
  have hh := hitDvd hb hd allHit
  rw [one_mul] at hh
  exact hh.resolve_right (fun h =>
    R_mo_501888_R2_H2_R1_H1_R1.avoid_zero (f := step n) (by rfl) hN hr 9
      (h.resolve_left (fun he => he hs)))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen0 (b : ℕ) (h : 0 ≤ b) (hu : b < 24) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen24 (b : ℕ) (h : 24 ≤ b) (hu : b < 48) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen48 (b : ℕ) (h : 48 ≤ b) (hu : b < 72) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen72 (b : ℕ) (h : 72 ≤ b) (hu : b < 96) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen96 (b : ℕ) (h : 96 ≤ b) (hu : b < 120) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen120 (b : ℕ) (h : 120 ≤ b) (hu : b < 144) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen144 (b : ℕ) (h : 144 ≤ b) (hu : b < 168) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen168 (b : ℕ) (h : 168 ≤ b) (hu : b < 192) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen192 (b : ℕ) (h : 192 ≤ b) (hu : b < 216) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen216 (b : ℕ) (h : 216 ≤ b) (hu : b < 240) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
private theorem screen240 (b : ℕ) (h : 240 ≤ b) (hu : b < 245) :
    consecutive 2048 (b*4096+3) = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem testAll : passed := by
  intro p hp ho hs hd
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  let b := (p-3)/4096
  let j := ((p-3)%4096)/2
  have he : p = 2*j+(b*4096+3) := by unfold b j; omega
  have hj : j < 2048 := by unfold j; omega
  have hb : b < 245 := by unfold b; omega
  have hc : consecutive 2048 (b*4096+3) = true := by
    by_cases h0 : b < 24
    · exact screen0 b (by omega) h0
    by_cases h24 : b < 48
    · exact screen24 b (by omega) h24
    by_cases h48 : b < 72
    · exact screen48 b (by omega) h48
    by_cases h72 : b < 96
    · exact screen72 b (by omega) h72
    by_cases h96 : b < 120
    · exact screen96 b (by omega) h96
    by_cases h120 : b < 144
    · exact screen120 b (by omega) h120
    by_cases h144 : b < 168
    · exact screen144 b (by omega) h144
    by_cases h168 : b < 192
    · exact screen168 b (by omega) h168
    by_cases h192 : b < 216
    · exact screen192 b (by omega) h192
    by_cases h216 : b < 240
    · exact screen216 b (by omega) h216
    exact screen240 b (by omega) hb
  exact goodTest hp ho hs (he.symm ▸ inside hj hc) hd


/-- For any nontrivial returning orbit, some prime factor of n exceeds a
million and the order of five modulo the radical cannot divide 4k for
any 1 ≤ k ≤ 75. Neither n nor the return time N is bounded here. -/
theorem finalBound {N n : ℕ} (hn : 1 < n) (hs : n^2 % 5 = 1)
    (hN : 0 < N) (hr : (step n)^[N] 1 = 1) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 1000000 < p) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 75 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p ∣ 5^(4*k)-1 := by
  have hn' : 0 < n := by omega
  have hbig : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 1000000 < p := by
    by_contra! h
    exact hn.ne' (smoothResult testAll hn' hs hN hr h)
  refine ⟨hbig, ?_⟩
  intro k hk ht
  by_contra! h
  have hd := primeRigidity hn' hs hN hr (by omega : 0 < 4*k) h
  obtain ⟨he,hp,hb,_⟩ := exactBound hk ht
  have hle := Nat.le_of_dvd hp ((he n hn').mp hd)
  obtain ⟨p,_,hp',hlarge⟩ := hbig
  have := Nat.le_of_dvd hn' hp'
  omega

theorem deletedDigits {N n : ℕ} (a : ℕ → ℕ) (hN : 0 < N) (hn : 0 < n)
    (ha : ∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5^N - 1 = n^2 * ∑ i ∈ Finset.Icc 1 N, a i * 5^(N-i))
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 1000000) :
    n = 1 ∧ ∀ i ∈ Finset.Icc 1 N, a i = 4 := by
  have h5 : n%5 = 1 ∨ n%5 = 4 := by
    by_contra hh
    exact R_mo_501888_R2.special_case N n a hN hn ha (by omega) he
  have hs : n^2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases h5 with h|h <;> rw [h]
  have hr : (step n)^[N] 1 = 1 := by
    apply R_mo_501888_R2_H2_R1_H1_R1.read_word n hs a N 1 ha
    have : 0 < 5^N := by positivity
    omega
  have eq := smoothResult testAll hn hs hN hr hsm
  refine ⟨eq, ?_⟩
  intro i hi
  rcases ha i hi with hz|hf
  · exfalso
    have hlt : (∑ j ∈ Finset.Icc 1 N, a j * 5^(N-j)) <
        ∑ j ∈ Finset.Icc 1 N, 4 * 5^(N-j) := by
      apply Finset.sum_lt_sum
      · exact fun j hj => Nat.mul_le_mul_right _ (by rcases ha j hj with h|h <;> omega)
      · refine ⟨i,hi,?_⟩
        rw [hz,zero_mul]
        positivity
    rw [eq,one_pow,one_mul] at he
    have := R_mo_501888_R2.all_four_sum N
    omega
  · exact hf

end OMA.FivePeriods

theorem result : OMA.R_mo_501888_R2_H2_R1_H1_R1.H2 := by
  intro n hn _ h5 _ k hk ht hr
  have hs : n^2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases h5 with h|h <;> rw [h]
  change (OMA.FivePeriods.step n)^[4*k] 1 = 1 at hr
  have hN : 0 < 4*k := by omega
  have hn' : 1 < n := by omega
  obtain ⟨p,_,hp,hfail⟩ := (OMA.FivePeriods.finalBound hn' hs hN hr).2 k hk ht
  have hu := (OMA.FivePeriods.carry (by omega : 0 < n) hs (4*k) (by rw [hr]; decide)).2
  rw [hr,mul_one] at hu
  exact hfail (dvd_trans (dvd_mul_of_dvd_right (dvd_pow hp (by decide : 2 ≠ 0)) 4) hu.symm.dvd')

end Child1

theorem OMA.solution : OMA.R_mo_501888_R2_H2_R1.H1 :=
  OMA.R_mo_501888_R2_H2_R1_H1_R1.main Child0.result Child1.result
