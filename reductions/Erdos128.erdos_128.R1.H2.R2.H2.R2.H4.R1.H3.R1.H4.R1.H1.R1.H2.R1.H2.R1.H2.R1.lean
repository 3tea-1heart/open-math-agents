import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
Keep every vertex of a fixed set and sample the remaining slots from a disjoint
reserve. A crossing edge is retained when its reserve endpoint is sampled.
An edge internal to the reserve requires both endpoints to be sampled.
With internal edges, require a nonempty proper sample. Allow the endpoints
of the sampling range when both sets are independent.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) →
    ∀ A B : Finset V, Disjoint A B →
      A.card ≤ n / 2 → n / 2 ≤ A.card + B.card →
      let b := B.card
      let m := n / 2 - A.card
      let w i := if i ≤ m then (b - i).choose (m - i) else 0
      ((0 < m ∧ m < b) ∨ (G.IsIndepSet ↑A ∧ G.IsIndepSet ↑B)) →
      b.choose m * (n ^ 2 / 50 + 1 - E A) ≤
        w 1 * (E (↑A ∪ ↑B) - E A - E B) + w 2 * E B

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d v := (N v).ncard
    let D := ∑ v, d v ^ 2
    let z := ({v | N v = ∅} : Set V).ncard
    0 < z → G.CliqueFree 3 →
    25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * D →
    11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    3 * n ^ 2 < 25 * e →
    (∃ col : G.Coloring (Fin 3),
      let c i := ({w : V | col w = i} : Set V).ncard
      c 2 ≤ c 1 ∧ c 1 ≤ c 0 ∧
      n < 5 * c 2 ∧ 3 * n < 10 * c 1) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * E (Set.univ \ N v) <
      (n - 1 - d v) * (n - 2 * d v)) →
    14 * z < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, G.Adj u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 * n ^ 2 * (n - z) < 25 * e * (n - 4 * z) →
    (∀ A B : Finset V, Disjoint A B →
      A.card ≤ n / 2 → n / 2 ≤ A.card + B.card →
      let b := B.card
      let m := n / 2 - A.card
      let w i := if i ≤ m then (b - i).choose (m - i) else 0
      ((0 < m ∧ m < b) ∨ (G.IsIndepSet ↑A ∧ G.IsIndepSet ↑B)) →
      b.choose m * (n ^ 2 / 50 + 1 - E A) ≤
        w 1 * (E (↑A ∪ ↑B) - E A - E B) + w 2 * E B) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity _
  by_contra h
  have hfail : ∀ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    intro S hS
    exact Nat.lt_of_not_ge fun he => h ⟨S, hS, he⟩
  exact h (finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity (budget V G hfail))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
