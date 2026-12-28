import OMAReductions.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ n e f m R J p q w s t u v x y z : ℕ, n ≤ 300 → n = 2^e * (3^f*m) → 0 < n → 0 < e → (6:ℕ).Coprime m →
    e < 2*R → f < 2*R → 0 < J →
    (∀ a ∈ [p,q,w,s,t,u,v], Nat.Prime a ∧ n < a) →
    [2,3,s,t,p,q,w,u,v].Pairwise Nat.Coprime →
    s^2 + p^3*q^6*w^J*u*v = 2^(2*R)*3^(2*R)*t^2 →
    0 < x → 0 < y → 0 < z →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧
      (∀ a ∈ [2,3,s,t,p,q,w,u,v], Nat.Coprime a A ∧ Nat.Coprime a B ∧ Nat.Coprime a C) ∧
      2^(2*R)*(3^(2*R)*(t^2*A))+n =
        2^e*(3^f*(s*(p^3*(q^7*(w^J*(u*(v*B))))))) ∧
      2^e*(3^f*(s^3*(q*B)))+n =
        2^(2*R)*(3^(2*R)*(t^6*(p^4*C))) ∧
      s^2*A+n = t^4*(p^7*(q^6*(w^J*(u*(v*C))))) ∧
      ((A.divisors.card = 4*x ∧ B.divisors.card = 4*y) ∨
       (B.divisors.card = 4*y ∧ C.divisors.card = 4*z) ∨
       (A.divisors.card = 4*x ∧ C.divisors.card = 4*z))

def H2 : Prop :=
  ∀ n e f m R J p q w s t u v x y z : ℕ, 300 < n → n = 2^e * (3^f*m) → 0 < n → 0 < e → (6:ℕ).Coprime m →
    e < 2*R → f < 2*R → 0 < J →
    (∀ a ∈ [p,q,w,s,t,u,v], Nat.Prime a ∧ n < a) →
    [2,3,s,t,p,q,w,u,v].Pairwise Nat.Coprime →
    s^2 + p^3*q^6*w^J*u*v = 2^(2*R)*3^(2*R)*t^2 →
    0 < x → 0 < y → 0 < z →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧
      (∀ a ∈ [2,3,s,t,p,q,w,u,v], Nat.Coprime a A ∧ Nat.Coprime a B ∧ Nat.Coprime a C) ∧
      2^(2*R)*(3^(2*R)*(t^2*A))+n =
        2^e*(3^f*(s*(p^3*(q^7*(w^J*(u*(v*B))))))) ∧
      2^e*(3^f*(s^3*(q*B)))+n =
        2^(2*R)*(3^(2*R)*(t^6*(p^4*C))) ∧
      s^2*A+n = t^4*(p^7*(q^6*(w^J*(u*(v*C))))) ∧
      ((A.divisors.card = 4*x ∧ B.divisors.card = 4*y) ∨
       (B.divisors.card = 4*y ∧ C.divisors.card = 4*z) ∨
       (A.divisors.card = 4*x ∧ C.divisors.card = 4*z))

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 n e f m R J p q w s t u v x y z
  by_cases h : n ≤ 300
  · exact h1 n e f m R J p q w s t u v x y z h
  · exact h2 n e f m R J p q w s t u v x y z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1_H3_R1
