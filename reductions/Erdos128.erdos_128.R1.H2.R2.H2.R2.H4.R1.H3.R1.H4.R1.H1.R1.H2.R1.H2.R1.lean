import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-!
Include every isolated vertex and the first independent set. Fill the remaining
slots from the second independent set by taking vertices of least degree into
the first. Count edges using the integer threshold for failure.

The isolate bounds imply 15 ≤ n. The retained density floor implies the
weaker density floor 29 * n ^ 2 < 250 * e.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let Z : Set V := {v | G.neighborSet v = ∅}
    let z := Z.ncard
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * (G.induce S).edgeSet.ncard) →
    ∀ I J : Set V, G.IsIndepSet I → G.IsIndepSet J →
      let A := I \ Z
      let B := J \ (I ∪ Z)
      let a := A.ncard + z
      let b := B.ncard
      let k := n / 2
      k ≤ a + b →
      (n ^ 2 / 50 + 1) * b ≤ (G.induce (A ∪ B)).edgeSet.ncard * (k - a)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    let Z : Set V := {v | G.neighborSet v = ∅}
    let D := ∑ v, d v ^ 2
    let z := Z.ncard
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
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    14 * z < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, G.Adj u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 * n ^ 2 * (n - z) < 25 * e * (n - 4 * z) →
    (∀ I J : Set V, G.IsIndepSet I → G.IsIndepSet J →
      let A := I \ Z
      let B := J \ (I ∪ Z)
      let a := A.ncard + z
      let b := B.ncard
      let k := n / 2
      k ≤ a + b →
      (n ^ 2 / 50 + 1) * b ≤ (G.induce (A ∪ B)).edgeSet.ncard * (k - a)) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro budget finish V _ G
  dsimp only
  intro hz hTF _ _ hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap hmin
    hlow hheavy hmax htri hcycle hdensity _
  by_contra h
  have hfail : ∀ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    intro S hS
    exact Nat.lt_of_not_ge fun he => h ⟨S, hS, he⟩
  exact h (finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity (budget V G hfail))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
