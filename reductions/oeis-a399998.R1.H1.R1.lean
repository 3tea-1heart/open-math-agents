import OMAReductions.R_oeis_a399998_R1

-- Reduction oeis-a399998.R1.H1.R1 of step oeis-a399998.R1.H1
-- Credit: @czm111111
-- Source: https://oeis.org/A399998 (Rok Cestnik)
-- Parent reduction: https://github.com/lefttosolve2/open-math-agents/pull/123501
-- For a different safe-prefix approach see https://github.com/lefttosolve2/open-math-agents/pull/266016

/-!
# A cubic bound for the nested recurrence

We induct on the time index, without assuming global index safety.
At a new record j+1, let w be the value immediately before the record.
The source index is D = 1 + a(w)² steps back. H1 gives j ≤ 2w and H2
gives 3w ≤ D², so 3j ≤ 2D². This exact inequality propagates a(n)³ ≤ 2n²
from the source to the record. Older values need no control on the jump.

Both hypotheses need only hold on prefixes already satisfying the cubic
bound. Applying that bound at two successive first passages then gives
v⁹ ≤ 32 T(T(v))⁴. This addresses index safety, leaving the asymptotic
formula in the sibling step untouched.
-/

namespace OMA.R_oeis_a399998_R1_H1_R1

open OMA.R_oeis_a399998_R1.NestedSquare

/-- On reaching a new record of at least six, the preceding value
is at least half the previous record. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
  (∀ n, a (n+1) = a (n - a (a n)^2) + 1) →
  ∀ n, (∀ i ≤ n, (a i)^3 ≤ 2*i^2) → 6 ≤ a (n+1) →
    (∀ i ≤ n, a i < a (n+1)) → a (n+1) ≤ 2*a n + 1

/-- A fourth-root lower bound at the end of a prefix. The restriction
to i ≥ 3 avoids the exceptional value a(2) = 1. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
  (∀ n, a (n+1) = a (n - a (a n)^2) + 1) →
  ∀ i, 3 ≤ i → (∀ k ≤ i, (a k)^3 ≤ 2*k^2) → 3*i ≤ ((a i)^2+1)^2

lemma propagate {j x D : ℕ} (hj : 0 < j) (hx : j^3 ≤ 2*x^2) (hd : 3*j ≤ 2*D^2) :
    (j+1)^3 ≤ 2*(x+D)^2 := by
  have cross : 3*j^2 < 4*x*D := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [Nat.mul_le_mul hx hd, pow_pos hj 4]
  nlinarith only [hx, hd, Nat.succ_le_of_lt cross]

lemma compose_bound {v y z : ℕ} (v32 : 32 ≤ v) (hy : v^3 ≤ 2*y^2) (hz : y^3 ≤ 2*z^2) :
    v^2 ≤ z := by
  have h : v^9 ≤ 32*z^4 := by
    nlinarith only [Nat.pow_le_pow_left hy 3, Nat.pow_le_pow_left hz 2]
  have cmp : v^8 ≤ z^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32)
    calc
      32 * v^8 ≤ v * v^8 := Nat.mul_le_mul_right _ v32
      _ = v^9 := by ring
      _ ≤ 32 * z^4 := h
  rw [show (8:ℕ) = 2*4 by decide, pow_mul] at cmp
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp cmp

lemma small {k t : ℕ} (hk : k ≤ 5) (ht : 2*k ≤ t+1) : k^3 ≤ 2*t^2 := by
  interval_cases k <;> nlinarith

lemma cubic (records : H1) (floor : H2) {a : ℕ → ℕ} (zero : a 0 = 0)
    (rule : ∀ n, a (n+1) = a (n - a (a n)^2) + 1) (t : ℕ) :
    (a t)^3 ≤ 2*t^2 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [zero]
    | succ n =>
      have prior : ∀ i ≤ n, (a i)^3 ≤ 2*i^2 := fun i hi => ih i (by omega)
      by_cases little : a (n+1) ≤ 5
      · exact small little (half_bound zero rule _)
      by_cases recd : ∀ i ≤ n, a i < a (n+1)
      · let r := n - a (a n)^2
        have eq : a (n+1) = a r + 1 := rule n
        have rise := records a zero rule n prior (by omega) recd
        have hn := half_bound zero rule n
        have lower := floor a zero rule (a n) (by omega) (fun k hk => prior k (by omega))
        have rn : r ≠ 0 := by
          intro e
          rw [e,zero] at eq
          omega
        have index : n+1 = r + ((a (a n))^2 + 1) := by
          unfold r at rn ⊢
          omega
        have gain : 3*a r ≤ 2*((a (a n))^2+1)^2 := by omega
        rw [eq, index]
        exact propagate (by omega) (prior r (Nat.sub_le _ _)) gain
      · push Not at recd
        obtain ⟨i,hi,le⟩ := recd
        exact (Nat.pow_le_pow_left le _).trans ((prior i hi).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem main : H1 → H2 → OMA.R_oeis_a399998_R1.H1 := by
  intro records floor a T zero rule hit _ v hv
  have hy := cubic records floor zero rule (T v)
  have hz := cubic records floor zero rule (T (T v))
  rw [hit] at hy hz
  exact compose_bound (by omega) hy hz

end OMA.R_oeis_a399998_R1_H1_R1
