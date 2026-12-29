import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# `TFNP` from `DisjCoNP`

This reduction derives Pudlák's conjecture `TFNP` (no total NP search problem is complete)
from his conjecture `DisjCoNP` (no disjoint pair of coNP languages is complete). This is the
implication `DisjCoNP ⇒ TFNP` of Pudlák's diagram.

* `H1` (open, `DisjCoNP`): no disjoint pair `(A, B)` of `coNP` languages is complete under
  polynomial-time many-one reductions of pairs.
* `H2` (true, universal evaluation): there are a projection `π` and an evaluator `U` with
  three properties.
  * `π z` is never longer than `z`.
  * Every check `|y| ≤ p |π z|`, `R (π z, y)`, `U (z, y) = b` with `R` polynomial-time is
    polynomial-time.
  * For all polynomial-time `F`, `G` and every polynomial `p`, some polynomial-time code map
    `e` has `π (e x) = F x` and `U (e x, y) = head (G (x, y))` whenever `|y| ≤ p |F x|`.

  A clocked universal machine gives this: `e x` stores `F x`, a program for `G`, `x` and
  unary padding for the size and time bounds.
* `H3` (true, verifier closure): the tag-dispatch verifier is polynomial-time. It accepts
  `(x, true :: u)` when `|u| ≤ pA |x|` and `RA (x, u)`, and it accepts `(x, false :: u)` when
  `|u| ≤ pB |x|` and `RB (x, u)`.

The proof of `main` assumes a complete total search problem `T`.
* Define `A* z`: no `T`-solution `y` of `π z` (with `|y| ≤ T.p |π z|`) has `U (z, y) = true`.
  Define `B* z` the same way with `U (z, y) = false`. Both are in `coNP` by `H2`.
* `A*` and `B*` are disjoint, because `T` is total, so `π z` has some solution.
* Let `(A, B)` be a disjoint `coNP` pair with refutation verifiers `RA` and `RB`. By `H3` the
  search problem "find a refutation of `x ∈ A` (tag `true`) or of `x ∈ B` (tag `false`)" is in
  `TFNP`. It is total by disjointness.
* It reduces to `T` through some `(f, g)`. With `F = f` and `G = g`, `H2` gives a code map `e`.
* If `A x` holds, every `T`-solution `y` of `f x` maps to a valid solution `g (x, y)` that cannot
  carry tag `true`, so `U (e x, y) = false` and `A* (e x)` holds. The case `B x` is symmetric.
* So `(A*, B*)` is a complete disjoint `coNP` pair, which contradicts `H1`.
-/

namespace OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R2

open ComplexityTheory PudlakFiniteDomain

/-- `DisjCoNP`: no disjoint pair of `coNP` languages is complete under polynomial-time
many-one reductions of pairs. -/
def H1 : Prop :=
  ¬∃ A B : DecisionProblem, A ∈ coNP ∧ B ∈ coNP ∧ (∀ x, ¬(A x = true ∧ B x = true)) ∧
    ∀ A' B' : DecisionProblem, A' ∈ coNP → B' ∈ coNP → (∀ x, ¬(A' x = true ∧ B' x = true)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A' x = true → A (f x) = true) ∧ (∀ x, B' x = true → B (f x) = true)

/-- Universal evaluation with an instance slot: a projection `π` and an evaluator `U` such that
checks of the form `|y| ≤ p |π z|`, `R (π z, y)`, `U (z, y) = b` are polynomial-time, and every
polynomial-time pair `(F, G)` is realised by a polynomial-time code map `e` with
`π (e x) = F x` and `U (e x, y) = head (G (x, y))` for `|y| ≤ p |F x|`. -/
def H2 : Prop :=
  ∃ (π : List Bool → List Bool) (U : List Bool × List Bool → Bool),
    (∀ z, (π z).length ≤ z.length) ∧
    (∀ (R : List Bool × List Bool → Bool) (p : Polynomial ℕ) (b : Bool), IsPolyTime R →
      IsPolyTime (fun zy : List Bool × List Bool =>
        decide (zy.2.length ≤ p.eval (π zy.1).length) && R (π zy.1, zy.2) && (U zy == b))) ∧
    ∀ (F : List Bool → List Bool) (G : List Bool × List Bool → List Bool) (p : Polynomial ℕ),
      IsPolyTime F → IsPolyTime G →
        ∃ e : List Bool → List Bool, IsPolyTime e ∧ ∀ x, π (e x) = F x ∧
          ∀ y : List Bool, y.length ≤ p.eval (F x).length → U (e x, y) = (G (x, y)).headD false

/-- The tag-dispatch verifier is polynomial-time: it accepts `(x, true :: u)` when
`|u| ≤ pA |x|` and `RA (x, u)`, and `(x, false :: u)` when `|u| ≤ pB |x|` and `RB (x, u)`. -/
def H3 : Prop :=
  ∀ (RA RB : List Bool × List Bool → Bool) (pA pB : Polynomial ℕ),
    IsPolyTime RA → IsPolyTime RB →
      IsPolyTime (fun xw : List Bool × List Bool =>
        match xw.2 with
        | [] => false
        | true :: u => decide (u.length ≤ pA.eval xw.1.length) && RA (xw.1, u)
        | false :: u => decide (u.length ≤ pB.eval xw.1.length) && RB (xw.1, u))

lemma poly_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- A `coNP` language given by a refutation verifier. -/
lemma mem_coNP_of (L : DecisionProblem) (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (hV : IsPolyTime V)
    (hL : ∀ z, L z = false ↔ ∃ y : List Bool, y.length ≤ p.eval z.length ∧ V (z, y) = true) :
    L ∈ coNP := by
  refine ⟨p, V, hV, fun z => ?_⟩
  show (!L z) = true ↔ _
  rw [← hL z]
  cases L z <;> simp

theorem main : H1 → H2 → H3 → type_of% @PudlakFiniteDomain.tfnp_no_complete_problem := by
  rintro h1 ⟨π, U, hπ, hcl, huniv⟩ h3 ⟨T, hT⟩
  classical
  -- the complete pair
  let V : Bool → List Bool × List Bool → Bool := fun b zy =>
    decide (zy.2.length ≤ T.p.eval (π zy.1).length) && T.R (π zy.1, zy.2) && (U zy == b)
  let Pr : Bool → DecisionProblem := fun b z =>
    !decide (∃ y : List Bool, y.length ≤ T.p.eval z.length ∧ V b (z, y) = true)
  have hPr : ∀ b, Pr b ∈ coNP := fun b =>
    mem_coNP_of (Pr b) T.p (V b) (hcl T.R T.p b T.polyTime) (fun z => by simp [Pr])
  -- `Pr b z = true` means that no solution of `π z` is labelled `b`
  have hPr_false : ∀ b z y, y.length ≤ T.p.eval (π z).length → T.R (π z, y) = true →
      U (z, y) = b → Pr b z = false := by
    intro b z y hy hR hU
    have hex : ∃ y : List Bool, y.length ≤ T.p.eval z.length ∧ V b (z, y) = true :=
      ⟨y, hy.trans (poly_mono T.p (hπ z)), by simp [V, hy, hR, hU]⟩
    simp [Pr, hex]
  have hPr_true : ∀ b z, Pr b z = true → ∀ y, y.length ≤ T.p.eval (π z).length →
      T.R (π z, y) = true → U (z, y) ≠ b := by
    intro b z hz y hy hR hU
    rw [hPr_false b z y hy hR hU] at hz
    exact Bool.false_ne_true hz
  refine h1 ⟨Pr true, Pr false, hPr true, hPr false, ?_, ?_⟩
  · -- disjointness, from totality of `T`
    rintro z ⟨hA, hB⟩
    obtain ⟨y, hy, hR⟩ := T.total (π z)
    cases hU : U (z, y)
    · exact hPr_true false z hB y hy hR hU
    · exact hPr_true true z hA y hy hR hU
  · -- completeness
    intro A B hA hB hdisj
    obtain ⟨pA, RA, hRA, hAc⟩ := hA
    obtain ⟨pB, RB, hRB, hBc⟩ := hB
    have hAc' : ∀ x, A x = false ↔
        ∃ w : List Bool, w.length ≤ pA.eval x.length ∧ RA (x, w) = true := by
      intro x
      rw [← hAc x]
      show _ ↔ (!A x) = true
      cases A x <;> simp
    have hBc' : ∀ x, B x = false ↔
        ∃ w : List Bool, w.length ≤ pB.eval x.length ∧ RB (x, w) = true := by
      intro x
      rw [← hBc x]
      show _ ↔ (!B x) = true
      cases B x <;> simp
    let S : TFNPProblem :=
      { R := _
        p := pA + pB + 1
        polyTime := h3 RA RB pA pB hRA hRB
        total := by
          intro x
          simp only [Polynomial.eval_add, Polynomial.eval_one]
          cases hax : A x
          · obtain ⟨w, hw, hRw⟩ := (hAc' x).1 hax
            refine ⟨true :: w, by simp; omega, ?_⟩
            simp [hw, hRw]
          · cases hbx : B x
            · obtain ⟨w, hw, hRw⟩ := (hBc' x).1 hbx
              refine ⟨false :: w, by simp; omega, ?_⟩
              simp [hw, hRw]
            · exact absurd ⟨hax, hbx⟩ (hdisj x) }
    obtain ⟨f, g, hf, hg, hfg⟩ := hT S
    obtain ⟨e, he, hee⟩ := huniv f g T.p hf hg
    refine ⟨e, he, fun x hx => ?_, fun x hx => ?_⟩
    · cases hP : Pr true (e x)
      · exfalso
        simp only [Pr, V, Bool.not_eq_false', decide_eq_true_eq] at hP
        obtain ⟨y, -, hV⟩ := hP
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hV
        obtain ⟨⟨hy, hR⟩, hU⟩ := hV
        rw [(hee x).1] at hy hR
        obtain ⟨-, hS⟩ := hfg x y hy hR
        rw [(hee x).2 y hy] at hU
        rcases hgxy : g (x, y) with _ | ⟨c, u⟩
        · rw [hgxy] at hS; exact Bool.false_ne_true hS
        · rw [hgxy] at hS hU
          simp only [List.headD_cons] at hU
          subst hU
          simp only [S, Bool.and_eq_true, decide_eq_true_eq] at hS
          have := (hAc' x).2 ⟨u, hS.1, hS.2⟩
          rw [hx] at this; exact absurd this (by decide)
      · rfl
    · cases hP : Pr false (e x)
      · exfalso
        simp only [Pr, V, Bool.not_eq_false', decide_eq_true_eq] at hP
        obtain ⟨y, -, hV⟩ := hP
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hV
        obtain ⟨⟨hy, hR⟩, hU⟩ := hV
        rw [(hee x).1] at hy hR
        obtain ⟨-, hS⟩ := hfg x y hy hR
        rw [(hee x).2 y hy] at hU
        rcases hgxy : g (x, y) with _ | ⟨c, u⟩
        · rw [hgxy] at hS; exact Bool.false_ne_true hS
        · rw [hgxy] at hS hU
          simp only [List.headD_cons] at hU
          subst hU
          simp only [S, Bool.and_eq_true, decide_eq_true_eq] at hS
          have := (hBc' x).2 ⟨u, hS.1, hS.2⟩
          rw [hx] at this; exact absurd this (by decide)
      · rfl

end OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R2
