import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1

/-!
# Book's Translational Padding Theorem (1974): `NEXP ≠ coNEXP` implies `NE ≠ coNE`

This reduction formalizes Book's classical translational padding argument (Book 1974,
*Tally languages and complexity classes*; Arora–Barak Chapter 2) on top of
`OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1.H1` (`NE ≠ coNE`): if linear-exponential
nondeterministic time is closed under complement (`NE = coNE`), then full nondeterministic
exponential time is also closed under complement (`NEXP = coNEXP`). Contrapositively,
`NEXP ≠ coNEXP` (`H1`) implies `NE ≠ coNE`.

## Construction

Given a language `L ∈ NEXP \ coNEXP` with polynomial witness exponent `p : Polynomial ℕ` and
polynomial-time verifier `R` (`L x = true ↔ ∃ w, |w| ≤ 2 ^ (p.eval |x|) ∧ R (x, w) = true`),
define the padded language `L_pad` accepting `y = delimit x ++ 0^{p(|x|)}` whenever `L x = true`.

* Because `|y| = 2 |x| + 1 + p(|x|) ≥ p(|x|)`, the witness bound `2 ^ (p(|x|))` is at most
  `2 ^ (1 * |y| + 1)`, while the padded verifier checks `|w| ≤ 2 ^ |pad| = 2 ^ (p(|x|))` directly.
  Together with `H2` (padding verifier `IsPolyTime`), this places `L_pad ∈ NE`.
* If `L_padᶜ ∈ NE` with constant `c'` and verifier `R'`, then on `y = delimit x ++ 0^{p(|x|)}`
  we have `L_padᶜ y = Lᶜ x` and `c' * |y| + c' = q(|x|)` for the polynomial
  `q := C c' * (2 * X + 1 + p) + C c'`. Together with `H3` (unpadding map `IsPolyTime`), this
  places `Lᶜ ∈ NEXP`, contradicting `H1`.

## Hypotheses

* **`H1`** (open core, `NEXP ≠ coNEXP`): there exists a language in `NEXP` whose complement is
  not in `NEXP`.
* **`H2`** (provable TM2 closure): the padded verifier checking `y = delimit x ++ 0^{p(|x|)}`,
  `|w| ≤ 2 ^ |pad|`, and `R (x, w)` is computable in polynomial time.
* **`H3`** (provable TM2 closure): precomposing any polynomial-time verifier `R'` with the
  polynomial padding map `(x, w) ↦ (delimit x ++ 0^{p(|x|)}, w)` preserves polynomial-time
  computability.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1

open ComplexityTheory BitstringEncoding

/-- `NEXP ≠ coNEXP`: some language in nondeterministic exponential time `NTIME(2^{poly(n)})`
(polynomial-time verifier, certificates of length at most `2 ^ (p.eval |x|)`) has a complement
that is not in `NEXP`. -/
def H1 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (p.eval x.length) ∧ R (x, w) = true) ∧
    Lᶜ ∉ {M : DecisionProblem | ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
      IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (p'.eval x.length) ∧ R' (x, w) = true}

/-- Padding verifier closure: for any polynomial `p` and polynomial-time verifier `R`, the padded
verifier checking `y = delimit x ++ 0^{p(|x|)}`, `|w| ≤ 2 ^ |pad|`, and `R (x, w)` is computable
in polynomial time. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun yw : List Bool × List Bool =>
      match undelimit yw.1 with
      | none => false
      | some (x, pad) =>
        decide (pad.length = p.eval x.length) && pad.all (fun b => !b) &&
          decide (yw.2.length ≤ 2 ^ pad.length) && R (x, yw.2))

/-- Unpadding map closure: for any polynomial `p` and polynomial-time verifier `R'`, evaluating `R'`
on the padded instance `(delimit x ++ 0^{p(|x|)}, w)` is computable in polynomial time. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (R' : List Bool × List Bool → Bool), IsPolyTime R' →
    IsPolyTime (fun xw : List Bool × List Bool =>
      R' (delimit xw.1 ++ List.replicate (p.eval xw.1.length) false, xw.2))

theorem undelimit_length_eq :
    ∀ (y x pad : List Bool), undelimit y = some (x, pad) →
      y.length = 2 * x.length + 1 + pad.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: xs, x, pad, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp; omega
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: xs, x, pad, h => by
    simp only [undelimit] at h
    cases hu : undelimit xs with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨a, r⟩
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := undelimit_length_eq xs a r hu
      simp only [List.length_cons]
      omega

theorem main : H1 → H2 → H3 →
    OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  rintro ⟨L, p, R, hR, hL, hNotCo⟩ hPadVer hUnpad
  let Lpad : DecisionProblem := fun y =>
    match undelimit y with
    | none => false
    | some (x, pad) =>
      decide (pad.length = p.eval x.length) && pad.all (fun b => !b) && L x
  let Rpad : List Bool × List Bool → Bool := fun yw =>
    match undelimit yw.1 with
    | none => false
    | some (x, pad) =>
      decide (pad.length = p.eval x.length) && pad.all (fun b => !b) &&
        decide (yw.2.length ≤ 2 ^ pad.length) && R (x, yw.2)
  refine ⟨Lpad, 1, Rpad, hPadVer p R hR, ?_, ?_⟩
  · intro y
    dsimp only [Lpad, Rpad]
    cases hu : undelimit y with
    | none =>
      simp
    | some q =>
      rcases q with ⟨x, pad⟩
      have hylen := undelimit_length_eq y x pad hu
      by_cases hfmt : (decide (pad.length = p.eval x.length) && pad.all (fun b => !b)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfmt
        rcases hfmt with ⟨hplen, hall⟩
        simp only [hplen, decide_true, hall, Bool.and_true, Bool.true_and]
        rw [hL x]
        constructor
        · rintro ⟨w, hw, hRw⟩
          have hpow : 2 ^ (p.eval x.length) ≤ 2 ^ (1 * y.length + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact ⟨w, hw.trans hpow, by simp [hw, hRw]⟩
        · rintro ⟨w, _, hRw⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hRw
          exact ⟨w, hRw.1, hRw.2⟩
      · have hfmtF : (decide (pad.length = p.eval x.length) && pad.all (fun b => !b)) = false :=
          Bool.eq_false_iff.mpr hfmt
        simp only [hfmtF, Bool.false_and, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro w _
        simp
  · rintro ⟨c', R', hR', hLpadC⟩
    apply hNotCo
    let q : Polynomial ℕ := Polynomial.C c' * (2 * Polynomial.X + 1 + p) + Polynomial.C c'
    refine ⟨q, fun xw => R' (delimit xw.1 ++ List.replicate (p.eval xw.1.length) false, xw.2),
      hUnpad p R' hR', ?_⟩
    intro x
    let pad := List.replicate (p.eval x.length) false
    let y := delimit x ++ pad
    have huy : undelimit y = some (x, pad) := undelimit_delimit x pad
    have hLpadEq : Lpad y = L x := by
      dsimp only [Lpad]
      rw [huy]
      have hlen : pad.length = p.eval x.length := List.length_replicate
      have hall : pad.all (fun b => !b) = true := by
        rw [List.all_eq_true]
        intro b hb
        have hbEq : b = false := List.eq_of_mem_replicate hb
        simp [hbEq]
      simp [hlen, hall]
    have hcompEq : Lpadᶜ y = Lᶜ x := by
      change (!(Lpad y)) = (!(L x))
      rw [hLpadEq]
    have hylen : y.length = 2 * x.length + 1 + p.eval x.length := by
      have h := undelimit_length_eq y x pad huy
      have hlen : pad.length = p.eval x.length := List.length_replicate
      omega
    have hqEq : c' * y.length + c' = q.eval x.length := by
      rw [hylen]
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    rw [← hcompEq, hLpadC y, hqEq]

end OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
