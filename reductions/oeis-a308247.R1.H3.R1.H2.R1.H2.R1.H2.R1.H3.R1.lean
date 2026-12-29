import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @yxchen-leo
-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the statement, @Cameron-Lyons for the parent reduction
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/reductions/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean
-- Credit: @evelyn-pearce3 for the computational proof and the first reduction
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms

/-!
# The even-left obstruction split by the factors 3 and 5 of the other operand

For each possible intersection of the prime support of y with 3 and 5,
seek a single obstructing modulus valid at all heights. The four moduli
may be different. Take their product before quantifying over x and y.
A congruence modulo this product would give the forbidden congruence
for the unique support class containing y.

The split lets the finite exponent calculations for each class be
checked independently within the time limit.
-/

namespace OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,
    2 ∣ x → ¬ 3 ∣ y → ¬ 5 ∣ y → ¬ x ≡ y + 186323681 [MOD m]

def H2 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,
    2 ∣ x → ¬ 3 ∣ y → 5 ∣ y → ¬ x ≡ y + 186323681 [MOD m]

def H3 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,
    2 ∣ x → 3 ∣ y → ¬ 5 ∣ y → ¬ x ≡ y + 186323681 [MOD m]

def H4 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,
    2 ∣ x → 3 ∣ y → 5 ∣ y → ¬ x ≡ y + 186323681 [MOD m]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨a,ha,ea,A⟩ ⟨b,hb,_,B⟩ ⟨c,hc,_,C⟩ ⟨d,hd,_,D⟩
  have da : a ∣ a*b*(c*d) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have db : b ∣ a*b*(c*d) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dc : c ∣ a*b*(c*d) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dd : d ∣ a*b*(c*d) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have pos : 0 < a*b*(c*d) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  refine ⟨a*b*(c*d), ha.trans_le (Nat.le_of_dvd pos da), dvd_trans ea da, ?_⟩
  intro x hx y hy _ _ he h
  by_cases h3 : 3 ∣ y
  · by_cases h5 : 5 ∣ y
    · exact D x hx y hy he h3 h5 (h.of_dvd dd)
    · exact C x hx y hy he h3 h5 (h.of_dvd dc)
  · by_cases h5 : 5 ∣ y
    · exact B x hx y hy he h3 h5 (h.of_dvd db)
    · exact A x hx y hy he h3 h5 (h.of_dvd da)

end OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
