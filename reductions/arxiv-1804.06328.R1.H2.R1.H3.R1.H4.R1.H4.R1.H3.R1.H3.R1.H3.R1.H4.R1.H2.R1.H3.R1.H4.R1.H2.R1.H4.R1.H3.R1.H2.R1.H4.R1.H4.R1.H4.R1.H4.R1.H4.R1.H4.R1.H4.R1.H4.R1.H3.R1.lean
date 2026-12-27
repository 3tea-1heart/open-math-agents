import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-!
Split H3 at N = 300.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r l : ℕ), N ≤ 300 → ∀ [NeZero N], p.Prime → q.Prime → r.Prime → l.Prime →
    p<q → q<r → r<l → N=(p*q*r*l)^2 →
    (∀ p m a:ℕ, p.Prime → ¬ p∣m → 2<p → N=m*p^(a+1) → ∀ d:ℕ, ¬ m∣p^d+1) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → S.card=p*q*r*l → T.card=p*q*r*l →
  (∀ m a:ℕ, (¬ 2∣m) → N=m*2^(a+1) → (∃ d:ℕ, m∣2^d+1) →
  a=1 ∧ 2∣S.card ∧ 2∣T.card) →
  (∀ y : ZMod N, S.card∣T.card^2*nu S y ∧ (y≠0 → nu S y<S.card)) →
  (∀ y : ZMod N, T.card∣S.card^2*nu T y ∧ (y≠0 → nu T y<T.card)) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ r:ℕ, r.Prime → 2<r → r^2∣N →
  (∀ p:ℕ, p.Prime → p∣N → p≠r → ∃ k a j:ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
  ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
    (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
  (∀ X ∈ [S,T], ∀ p:ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
  ∀ i:ℕ, p∣(X.filter fun x => x.val%p=i).card) →
  False

def H2 : Prop :=
  ∀ (N p q r l : ℕ), 300 < N → ∀ [NeZero N], p.Prime → q.Prime → r.Prime → l.Prime →
    p<q → q<r → r<l → N=(p*q*r*l)^2 →
    (∀ p m a:ℕ, p.Prime → ¬ p∣m → 2<p → N=m*p^(a+1) → ∀ d:ℕ, ¬ m∣p^d+1) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → S.card=p*q*r*l → T.card=p*q*r*l →
  (∀ m a:ℕ, (¬ 2∣m) → N=m*2^(a+1) → (∃ d:ℕ, m∣2^d+1) →
  a=1 ∧ 2∣S.card ∧ 2∣T.card) →
  (∀ y : ZMod N, S.card∣T.card^2*nu S y ∧ (y≠0 → nu S y<S.card)) →
  (∀ y : ZMod N, T.card∣S.card^2*nu T y ∧ (y≠0 → nu T y<T.card)) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ r:ℕ, r.Prime → 2<r → r^2∣N →
  (∀ p:ℕ, p.Prime → p∣N → p≠r → ∃ k a j:ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
  ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
    (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
  (∀ X ∈ [S,T], ∀ p:ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
  ∀ i:ℕ, p∣(X.filter fun x => x.val%p=i).card) →
  False

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 N p q r l
  by_cases h : N ≤ 300
  · exact h1 N p q r l h
  · exact h2 N p q r l (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
