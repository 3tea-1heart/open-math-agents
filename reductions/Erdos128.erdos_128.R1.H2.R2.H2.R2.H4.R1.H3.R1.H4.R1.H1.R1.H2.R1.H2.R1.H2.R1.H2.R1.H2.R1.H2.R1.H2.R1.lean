import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Express the four-class quota bound using class sizes and counts of edges between classes. -/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    (∀ (f : V → Fin 4) (k : Fin 4 → ℕ), n ≤ 2 * (∑ i, k i) + 1 →
    let B i := Finset.univ.filter (fun x => f x = i)
    let w i t := if t ≤ k i then ((B i).card - t).choose (k i - t) else 0
    2 * (n ^ 2 / 50 + 1) * (∏ i, w i 0) ≤ ∑ x, ∑ y, if G.Adj x y then
      ∏ i, w i (({x, y} ∩ B i : Finset V).card) else 0) →
    ∀ (f : V → Fin 4), (∀ x y, G.Adj x y → f x ≠ f y) →
    ∀ k : Fin 4 → ℕ, n ≤ 2 * (∑ i, k i) + 1 →
    let B i := Finset.univ.filter (fun x => f x = i)
    (∀ i, k i ≤ (B i).card) →
    2 * (n ^ 2 / 50 + 1) * (∏ i, max 1 (B i).card) ≤
    ∑ i, ∑ j, (∑ x ∈ B i, ((B j).filter (G.Adj x)).card) *
      ∏ t, if i = t ∨ j = t then k t else max 1 (B t).card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let g := G.Adj
    let n := Fintype.card V
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d v := (N v).ncard
    let D := ∑ v, d v ^ 2
    let z := ({v | N v = ∅} : Set V).ncard
    0 < z → G.CliqueFree 3 → 25 * e < 4 * n ^ 2 → n * e ≤ 2 * D →
    11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) → 3 * n ^ 2 < 25 * e →
    (∃ col : G.Coloring (Fin 3),
      let c i := ({w : V | col w = i} : Set V).ncard
      c 2 ≤ c 1 ∧ c 1 ≤ c 0 ∧
      n < 5 * c 2 ∧ 3 * n < 10 * c 1) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, g u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ g u w → 2 * (N u ∪ N w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * E (Set.univ \ N v) <
      (n - 1 - d v) * (n - 2 * d v)) → 14 * z < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, g u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, g u v ∧
      (∀ x y : V, g x y → d x + d y ≤ d u + d v) ∧
      1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2) →
    (∃ a b c : V, ¬ g a b ∧ ¬ g a c ∧ ¬ g b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ g a b ∧ g b c ∧ g c d ∧ g d a) →
    3 * n ^ 2 * (n - z) < 25 * e * (n - 4 * z) →
    (∀ (f : V → Fin 4), (∀ x y, G.Adj x y → f x ≠ f y) →
    ∀ k : Fin 4 → ℕ, n ≤ 2 * (∑ i, k i) + 1 →
    let B i := Finset.univ.filter (fun x => f x = i)
    (∀ i, k i ≤ (B i).card) →
    2 * (n ^ 2 / 50 + 1) * (∏ i, max 1 (B i).card) ≤
    ∑ i, ∑ j, (∑ x ∈ B i, ((B j).filter (G.Adj x)).card) *
      ∏ t, if i = t ∨ j = t then k t else max 1 (B t).card) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro normalize finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity hquota
  exact finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity (normalize V G hquota)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
