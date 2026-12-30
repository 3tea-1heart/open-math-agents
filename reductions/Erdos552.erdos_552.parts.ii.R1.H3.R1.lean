import OMAReductions.R_Erdos552_erdos_552_parts_ii_R1
import Mathlib

-- Credit: @bigdegenenergy

/- Remove a maximum degree vertex after pruning redundant edges.
Its neighbours form the initial segment S. Their rows have size d and
are disjoint. They pair off consecutively inside S, with singles last.
Outside S the rows occupy successive blocks with no gaps.

The last step is easier to search. For each saving one finite obstruction
suffices. Once the size of S and the number of pairs are fixed, all entries
touching S are forced. Only the symmetric submatrix outside S remains.
No Ramsey evaluation, primes or counts over an interval are needed. -/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R1_H3_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  let f := fun n : ℕ => graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
  ∀ n d p : ℕ, 1 ≤ n → p.Prime → n ≤ p^2 →
    (∀ (G : SimpleGraph (Fin (n+d+1))) [DecidableRel G.Adj],
      ¬ (cycleGraph 4).IsContained G → ∃ v, G.degree v ≤ d) →
    ((Ico n (p^2)).filter (fun i => f (i+1) = f i)).card + p ≤
      ((Ico n (p^2)).filter (fun i => f (i+1) = f i+2)).card + d

def H2 : Prop :=
  ∀ N d : ℕ, ∀ (G : SimpleGraph (Fin (N+1))) [DecidableRel G.Adj],
    ¬ (cycleGraph 4).IsContained G → (∀ v, d + 1 ≤ G.degree v) →
    ∃ (S : Finset (Fin N)) (A : Fin N → Finset (Fin N)),
      d + 1 ≤ S.card ∧ S.card * d ≤ N ∧
      (∀ i ∈ S, ∀ j, j ∉ S → i < j) ∧
      (∀ i ∈ S, (A i).card = d) ∧
      (∀ i, i ∉ S → d + 1 ≤ (A i).card ∧ (A i).card ≤ S.card) ∧
      (∀ i, i ∉ A i) ∧ (∀ i j, i ∈ A j ↔ j ∈ A i) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, d + 1 < (A i).card → d + 1 < (A j).card → i ∉ A j) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → ∀ x ∈ S, x ∈ A j → ∃ y ∈ S, y ∈ A i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → j ∈ A i → ∀ z ∈ S, i < z → z < j → False) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → ∀ x ∈ A i, x ∉ S → ∀ y ∈ A j, y ∉ S → x < y) ∧
      (∀ i ∈ S, ∀ x ∈ A i, x ∉ S → ∀ y, y ∉ S → y < x → ∃ j ∈ S, y ∈ A j)

def H3 : Prop :=
  ∀ k : ℕ, ∃ n d : ℕ, 1 ≤ d ∧ (d+1+k)^2 ≤ n ∧
    let N := n + d
    ¬ ∃ (S : Finset (Fin N)) (A : Fin N → Finset (Fin N)),
      d + 1 ≤ S.card ∧ S.card * d ≤ N ∧
      (∀ i ∈ S, ∀ j, j ∉ S → i < j) ∧
      (∀ i ∈ S, (A i).card = d) ∧
      (∀ i, i ∉ S → d + 1 ≤ (A i).card ∧ (A i).card ≤ S.card) ∧
      (∀ i, i ∉ A i) ∧ (∀ i j, i ∈ A j ↔ j ∈ A i) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, d + 1 < (A i).card → d + 1 < (A j).card → i ∉ A j) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → ∀ x ∈ S, x ∈ A j → ∃ y ∈ S, y ∈ A i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → j ∈ A i → ∀ z ∈ S, i < z → z < j → False) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → ∀ x ∈ A i, x ∉ S → ∀ y ∈ A j, y ∉ S → x < y) ∧
      (∀ i ∈ S, ∀ x ∈ A i, x ∉ S → ∀ y, y ∉ S → y < x → ∃ j ∈ S, y ∈ A j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos552_erdos_552_parts_ii_R1.H3 := by
  classical
  intro jumps pack holes K B
  obtain ⟨n,d,hd,hsize,hole⟩ := holes (K+B)
  have hs := Nat.le_sqrt'.mpr hsize
  have hn : B < n := by have := Nat.sqrt_le_self n; omega
  have ex : ∃ p : ℕ, p.Prime ∧ n ≤ p^2 := by
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes n
    exact ⟨p, prime, by nlinarith [prime.two_le]⟩
  obtain ⟨hp,upper⟩ := Nat.find_spec ex
  refine ⟨n,Nat.find ex,hn,hp,upper,fun r hr u => Nat.find_min' ex ⟨hr,u⟩,?_⟩
  have gain := jumps n d (Nat.find ex) (by omega) hp upper (by
    intro G inst free
    by_contra! high
    exact hole (pack (n+d) d G free high))
  dsimp only at gain ⊢
  omega

end OMA.R_Erdos552_erdos_552_parts_ii_R1_H3_R1
