import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2
-- Credit: @NotoriousPyro
-- H1 normalizes polynomially bounded NP witnesses to exact length by padding.
-- H2 is the residual exclusion of an exact-length verifier for the same D.

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1

open ComplexityTheory

/-- Every polynomially bounded NP verifier has an exact-length normal form. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool) (L : DecisionProblem),
    IsPolyTime R →
    (∀ y, L y ↔ ∃ w : List Bool, w.length ≤ p.eval y.length ∧ R (y, w)) →
    ∃ R' : (List Bool × List Bool) → Bool, IsPolyTime R' ∧
      ∀ y, L y ↔ ∃ w : List Bool, w.length = p.eval y.length + 1 ∧ R' (y, w)

/-- The explicit signed-unary 3-DNF-TAUT core has no exact-length NP verifier. -/
def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length+1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ¬ ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R ∧
    ∀ y, D y ↔ ∃ w : List Bool, w.length = p.eval y.length + 1 ∧ R (y, w)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3.H2 := by
  intro hNorm hNoExact hDNP
  obtain ⟨p, R, hR, hSpec⟩ := hDNP
  obtain ⟨R', hR', hSpec'⟩ := hNorm p R _ hR hSpec
  exact hNoExact ⟨p, R', hR', hSpec'⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1
