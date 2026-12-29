import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      (∀ G : Finset ℕ, G ⊆ T.image (fun i : Fin k => n + i.val) →
        ∀ (P : Finset ℕ) (L D : ℕ),
          (∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p ≤ k) → k < L * L →
          0 < D → D ≤ G.card → P.card ≤ 4 * G.card →
          (∀ x ∈ G, D ≤ (P.filter fun p => p ∣ x).card) →
          G.card * D ^ 5 ≤ 4000000000 * k ^ 2) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      (∀ G : Finset ℕ, G ⊆ T.image (fun i : Fin k => n + i.val) →
        ∀ (P : Finset ℕ) (L D : ℕ),
          (∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p ≤ k) → k < L * L →
          0 < D → D ≤ G.card → P.card ≤ 4 * G.card →
          (∀ x ∈ G, D ≤ (P.filter fun p => p ∣ x).card) →
          G.card * D ^ 5 ≤ 4000000000 * k ^ 2) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1
