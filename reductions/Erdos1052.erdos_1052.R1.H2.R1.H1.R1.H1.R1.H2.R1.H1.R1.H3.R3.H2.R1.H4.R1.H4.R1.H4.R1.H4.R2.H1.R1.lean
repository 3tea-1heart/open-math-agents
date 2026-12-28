import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ (p : Nat), p ≤ 300 → ∀ (S : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈S,283≤r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=2 → 283∈S →
    ∃q∈({751,991}:Finset Nat), S.filter (·≤q) = {283,383,q}

def H2 : Prop :=
  ∀ (p : Nat), 300 < p → ∀ (S : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈S,283≤r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=2 → 283∈S →
    ∃q∈({751,991}:Finset Nat), S.filter (·≤q) = {283,383,q}

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H1_R1
