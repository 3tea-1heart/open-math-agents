import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

/-!
Keep each of the five pinned sets. Split its complement using an opposite-pair
neighborhood union and sample an exact number of vertices from each pool.
The empty split recovers uniform sampling from the whole complement.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-- Exact edge total for independent fixed-size samples from two disjoint pools. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B C : Finset V) (k l : ℕ),
    Disjoint A B → Disjoint (A ∪ B) C → A ∪ B ∪ C = univ →
    let w := fun r k j : ℕ => if j ≤ k then (r - j).choose (k - j) else 0
    (∑ U ∈ B.powersetCard k, ∑ W ∈ C.powersetCard l,
      (G.induce (↑(A ∪ U ∪ W) : Set V)).edgeSet.ncard) =
    ∑ e ∈ G.edgeFinset, w #B k #(e.toFinset ∩ B) * w #C l #(e.toFinset ∩ C)

/-- The large-codegree case with separate extension quotas for both pools. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let F := fun v => (N v).toFinset
    let d := fun v => (N v).ncard
    let J := G.Adj
    let m := ∑ v, d v^2
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let w := fun r k j : ℕ => if j ≤ k then (r - j).choose (k - j) else 0
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934*n^2 < 10000*e → 8*e ≤ n^2 →
    2*m ≤ n*e → 11240*m + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n ∧ 2*n*(n - I.ncard)^2 < 25*(n - 2*I.ncard)*e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, J x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ J x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ J a b ∧ ¬ J a c ∧ ¬ J b c ∧ n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
    10*n*e < 6*m + n^3 →
    3*n*m + 8*e^2 < 2*n^2*e + 6*(∑ v, d v^3) →
    (∀ v, 4*E (Set.univ \ N v) < (n - 1 - d v)*(n - 2*d v)) →
    (∀ v, 16*d v < 5*n) → (∃ v, 4*d v ≤ n) →
    (∀ x y, J x y → 2*(d x + d y) ≤ n) →
    (∀ S, n ≤ 2*S.ncard → 2*S.ncard^2 < 25*E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, J u v ∧ d u ≤ d v ∧ 41*n < 250*d u ∧ 4*e ≤ n*(d u + d v) ∧
      (∀ x y, J x y → d x + d y ≤ d u + d v) ∧ 625*(R u v).ncard < 392*n ∧
      1000*E (R u v) < 47*n^2 ∧ 3*n^2 < 400*E (N u ∪ N v) ∧ 250*E (N u ∪ N v) < 11*n^2) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ J a b ∧ J b c ∧ J c z ∧ J z a ∧
      n ≤ 8*(N a ∩ N c).ncard ∧
      ∀ A ∈ ({F a ∪ F c, F b ∪ F z, F a ∩ F c, F a, F c} : Finset (Finset V)),
        ∀ P ∈ ({∅, F a ∪ F c, F b ∪ F z} : Finset (Finset V)), ∀ k l,
          let B := P \ A;
          let C := univ \ (A ∪ B);
          #A + k + l = n / 2 →
          (n^2 / 50 + 1)*((#B).choose k*(#C).choose l) ≤ ∑ f ∈ G.edgeFinset,
            w #B k #(f.toFinset ∩ B) * w #C l #(f.toFinset ∩ C)) →
    ∃ S : Set V, n ≤ 2*S.ncard + 1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro hCount hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  by_contra hNo
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, _⟩ := hCycle
  apply hNo
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  intro A _ P _ k l
  dsimp only
  intro hQuota
  let B := P \ A
  let C := (univ : Finset V) \ (A ∪ B)
  have hAB : Disjoint A B := disjoint_sdiff
  have hABC : Disjoint (A ∪ B) C := disjoint_sdiff
  have hCover : A ∪ B ∪ C = univ := by
    ext x
    simp [C, or_comm]
  let T := Fintype.card V ^ 2 / 50 + 1
  change T * ((#B).choose k * (#C).choose l) ≤ _
  rw [← hCount V G A B C k l hAB hABC hCover, ← card_powersetCard, ← card_powersetCard]
  have hConstant : T * (#(B.powersetCard k) * #(C.powersetCard l)) =
      ∑ _U ∈ B.powersetCard k, ∑ _W ∈ C.powersetCard l, T := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [hConstant]
  apply sum_le_sum
  intro U hU
  apply sum_le_sum
  intro W hW
  obtain ⟨hUB, hUk⟩ := mem_powersetCard.mp hU
  obtain ⟨hWC, hWl⟩ := mem_powersetCard.mp hW
  have hAUW : Disjoint (A ∪ U) W :=
    hABC.mono (union_subset_union_right hUB) hWC
  have hTotal : #(A ∪ U ∪ W) = Fintype.card V / 2 := by
    rw [card_union_of_disjoint hAUW, card_union_of_disjoint (hAB.mono_right hUB),
      hUk, hWl]
    exact hQuota
  have hHalf : Fintype.card V ≤ 2 * (↑(A ∪ U ∪ W) : Set V).ncard + 1 := by
    rw [Set.ncard_coe_finset, hTotal]
    omega
  have hEdges : ¬ 50 * (G.induce (↑(A ∪ U ∪ W) : Set V)).edgeSet.ncard ≤
      Fintype.card V ^ 2 := fun h => hNo ⟨↑(A ∪ U ∪ W), hHalf, h⟩
  dsimp [T]
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
