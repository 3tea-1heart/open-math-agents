import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1

/-!
For an edge, the two neighborhoods are disjoint independent sets. The
nonedge union bound limits the degrees left in their complement. A cut
keeps one whole neighborhood and all isolates. It fills from the other
neighborhood after deleting the root that meets every vertex on the first side.
This cut forces every edge to lie on a four-cycle.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d v := (N v).ncard
    G.CliqueFree 3 →
    (∀ u v, G.Adj u v → n ≤ 2 * (d u + d v)) →
    (∀ u v, ¬ G.Adj u v → 2 * (N u ∪ N v).ncard < n) →
    ∀ u v, G.Adj u v →
      let R := Set.univ \ (N u ∪ N v)
      let p := 2 - n % 2
      (∀ x ∈ R, d x + (N x ∩ R).ncard + p ≤ R.ncard) ∧
      (∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
        (n + 1) / 2 + (N x ∩ R).ncard + (N y ∩ R).ncard + 2 * p ≤ 2 * R.ncard)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let d v := (G.neighborSet v).ncard
    G.CliqueFree 3 →
    (∀ u v, G.Adj u v → n ≤ 2 * (d u + d v)) →
    (∃ z, d z = 0) →
    (∀ u v, G.Adj u v → 1 < d v) →
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * (G.induce S).edgeSet.ncard) →
    let Z : Set V := {x | d x = 0}
    ∀ u v, G.Adj u v →
      let B := G.neighborSet v \ ({u} : Set V)
      let cross : ℕ := ∑ x, ∑ y, if G.Adj u x ∧ y ∈ B ∧ G.Adj x y then 1 else 0
      n ^ 2 * (d v - 1) < 50 * (n / 2 - Z.ncard - d u) * cross

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let A := G.Adj
    let d v := (G.neighborSet v).ncard
    let Z : Set V := {x | d x = 0}
    15 ≤ n →
    (∃ z, d z = 0) →
    (∀ u v, G.Adj u v → 1 < d u) →
    (∀ u v, A u v →
      let B := G.neighborSet v \ ({u} : Set V)
      let cross : ℕ := ∑ x, ∑ y, if G.Adj u x ∧ y ∈ B ∧ G.Adj x y then 1 else 0
      n ^ 2 * (d v - 1) < 50 * (n / 2 - Z.ncard - d u) * cross) →
    ∀ u v, A u v → ∃ x y, x ≠ v ∧ y ≠ u ∧ A u x ∧ A x y ∧ A y v

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let A := G.Adj
    let c (S : Set V) := S.ncard
    let d v := c (N v)
    let E S := (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 15 ≤ n →
    29 * n ^ 2 < 250 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, d v ^ 2) →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * c I < 2 * n) →
    ¬ G.Colorable 3 → G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, A u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w, ¬ A u w → 2 * c (N u ∪ N w) < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ z, d z = 0) →
    14 * c {x | d x = 0} < n →
    (∀ x, 0 < d x → 23 * n < 200 * d x) →
    (∃ x, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v, A u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v, A u v ∧
      (∀ x y, A x y → d x + d y ≤ d u + d v) ∧
      1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2) →
    (∃ a b t, ¬ A a b ∧ ¬ A a t ∧ ¬ A b t ∧
      n ≤ 2 * c (N a ∪ N b ∪ N t)) →
    (∀ u v, A u v → ∃ x y, x ≠ v ∧ y ≠ u ∧ A u x ∧ A x y ∧ A y v) →
    (∀ a b x y, A a b → A x y → ¬ A a x → ¬ A b y →
      1 + n % 2 ≤ c (N a ∩ N x) + c (N b ∩ N y)) →
    (∀ (col : G.Coloring (Fin 4)) (r : Option V) (w : Fin 4 → ℚ),
      let f v := if d v = 0 ∨ (∃ u, r = some u ∧ A u v) then 1 else w (col v)
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ v, f v →
      (n : ℚ)^2 < 25 * (∑ u, ∑ v, if A u v then f u * f v else 0)) →
    (∀ u v, A u v → let R := Set.univ \ (N u ∪ N v)
      let p := 2 - n % 2
      (∀ x ∈ R, d x + c (N x ∩ R) + p ≤ c R) ∧
      (∀ x ∈ R, ∀ y ∈ R, A x y →
        (n + 1) / 2 + c (N x ∩ R) + c (N y ∩ R) + 2 * p ≤ 2 * c R)) →
      ∃ V', 2 * c V' + 1 ≥ n ∧ 50 * E V' ≤ n ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  classical
  intro residual shores cycles finish V _ G
  dsimp only
  intro hTF hn heLow heHigh hMoment hMomentSharp hIndep hNot3 hCol4 hNotCycle
    hUnion hWalk hCubic hDelete hIso hIsoCap hMin hSmall hEdge hMax hTriple _hCycle
    hContacts hCuts
  by_contra! hFail
  have hSum := fun u v huv => (hEdge u v huv).1
  have hDegree (u v : V) (huv : G.Adj u v) : 1 < (G.neighborSet v).ncard := by
    have hPos : 0 < (G.neighborSet v).ncard := (Set.ncard_pos (s := G.neighborSet v)).mpr ⟨u, huv.symm⟩
    have hLower := hMin v hPos
    omega
  have hShores := shores V G hTF hSum hIso hDegree hFail
  have hCycles := cycles V G hn hIso (fun u v huv => hDegree v u huv.symm) hShores
  obtain ⟨S, hSize, hCost⟩ := finish V G hTF hn heLow heHigh hMoment hMomentSharp hIndep
    hNot3 hCol4 hNotCycle hUnion hWalk hCubic hDelete hIso hIsoCap hMin hSmall hEdge
    hMax hTriple hCycles hContacts hCuts (residual V G hTF hSum hUnion)
  exact (not_lt_of_ge hCost) (hFail S hSize)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
