import OMAReductions.R_oeis_a069056_R1_H2_R1_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a069056_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m a B : ℕ, m ≤ 300 → m.Prime → 127 ≤ m → 3 ∣ m-1 → a.Prime → a < m →
    m ∣ a^2+a+1 → m ≤ (m-a-1)^2+(m-a-1)+1 →
    m^2+m+1 = 3*B →
    (∀ r : ℕ, r.Prime → r ∣ B → 3*r ≤ m ∧ 3*r ≤ (m-3*r)^2+(m-3*r)+1) →
    ∃ q : ℕ, m < q ∧ Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ x^3-1) m q

def H2 : Prop :=
  ∀ m a B : ℕ, 300 < m → m.Prime → 127 ≤ m → 3 ∣ m-1 → a.Prime → a < m →
    m ∣ a^2+a+1 → m ≤ (m-a-1)^2+(m-a-1)+1 →
    m^2+m+1 = 3*B →
    (∀ r : ℕ, r.Prime → r ∣ B → 3*r ≤ m ∧ 3*r ≤ (m-3*r)^2+(m-3*r)+1) →
    ∃ q : ℕ, m < q ∧ Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ x^3-1) m q

theorem main : H1 → H2 → OMA.R_oeis_a069056_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m a B
  by_cases h : m ≤ 300
  · exact h1 m a B h
  · exact h2 m a B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069056_R1_H2_R1_H1_R1_H1_R1
