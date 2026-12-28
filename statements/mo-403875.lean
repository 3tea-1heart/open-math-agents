import Mathlib

namespace OMA.S_mo_403875

open Matrix

/-- A torus representation is a commuting pair of holonomies. Fix the trace
of the first generator, along which the torus is cut. -/
abbrev TraceLevel (n : ℕ) (t : ℂ) :=
  {p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ //
    p.1 ∈ specialUnitaryGroup (Fin n) ℂ ∧ p.2 ∈ specialUnitaryGroup (Fin n) ℂ ∧
    Commute p.1 p.2 ∧ p.1.trace = t}

/-- Change of frame for both generators by the same special unitary matrix. -/
def simultaneous {n : ℕ} {t : ℂ} (p q : TraceLevel n t) : Prop :=
  ∃ U ∈ specialUnitaryGroup (Fin n) ℂ,
    U * p.val.1 = q.val.1 * U ∧ U * p.val.2 = q.val.2 * U

/-- The fiber over the annulus holonomy class of diag(d), with the subspace
topology from the trace level modulo simultaneous conjugation. -/
def cutFiber {n : ℕ} (d : Fin n → ℂ) :
    Set (Quot (simultaneous (n := n) (t := ∑ i, d i))) :=
  {x | ∃ p : TraceLevel n (∑ i, d i), p.val.1 = diagonal d ∧ Quot.mk simultaneous p = x}

/-- At regular diagonal holonomy in SU(m+1), the gluing fiber is an m-torus.
For m ≥ 2 even a continuous injection into one circle is impossible. -/
theorem main :
    ∀ (m : ℕ) (d : Fin (m + 1) → ℂ), Function.Injective d →
      diagonal d ∈ specialUnitaryGroup (Fin (m + 1)) ℂ →
      Nonempty (↥(cutFiber d) ≃ₜ (Fin m → Circle)) ∧
      (2 ≤ m → ∀ f : ↥(cutFiber d) → Circle, Continuous f → ¬ Function.Injective f) := by sorry

end OMA.S_mo_403875
