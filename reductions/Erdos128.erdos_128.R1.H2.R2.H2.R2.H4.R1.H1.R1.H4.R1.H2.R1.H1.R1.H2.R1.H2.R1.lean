import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
Clear the fixed-size sampling denominators in both pools. Each edge then has a
weight given by falling factorials of order at most two. The half-set size
determines the second quota from the first.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- Clear the denominator of the probability that a fixed subset is sampled. -/
def H1 : Prop :=
  ∀ (r k j t : ℕ), j ≤ t →
    (if j ≤ k then (r - j).choose (k - j) else 0) * r.descFactorial t =
      r.choose k * (k.descFactorial j * (r - j).descFactorial (t - j))

/-- The large-codegree case with polynomial edge weights and one free quota. -/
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
    let w := fun r k j : ℕ => k.descFactorial j * (r-j).descFactorial (min r 2-j)
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934*n^2 < 10000*e → 8*e ≤ n^2 →
    2*m ≤ n*e → 11240*m + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n ∧ 2*n*(n-I.ncard)^2 < 25*(n-2*I.ncard)*e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, J x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ J x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ J a b ∧ ¬ J a c ∧ ¬ J b c ∧ n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
    10*n*e < 6*m + n^3 →
    3*n*m + 8*e^2 < 2*n^2*e + 6*(∑ v, d v^3) →
    (∀ v, 4*E (Set.univ \ N v) < (n-1-d v)*(n-2*d v)) →
    (∀ v, 16*d v < 5*n) → (∃ v, 4*d v ≤ n) →
    (∀ x y, J x y → 2*(d x + d y) ≤ n) →
    (∀ S, n ≤ 2*S.ncard → 2*S.ncard^2 < 25*E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, J u v ∧ d u ≤ d v ∧ 41*n < 250*d u ∧ 4*e ≤ n*(d u + d v) ∧
      (∀ x y, J x y → d x + d y ≤ d u + d v) ∧ 625*(R u v).ncard < 392*n ∧
      1000*E (R u v) < 47*n^2 ∧ 3*n^2 < 400*E (N u ∪ N v) ∧ 250*E (N u ∪ N v) < 11*n^2) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ J a b ∧ J b c ∧ J c z ∧ J z a ∧
      n ≤ 8*(N a ∩ N c).ncard ∧
      ∀ A ∈ ({F a ∪ F c, F b ∪ F z, F a ∩ F c, F a, F c} : Finset _),
        ∀ P ∈ ({F a ∪ F c, F b ∪ F z, ∅} : Finset _), ∀ k,
          let B := P \ A;
          let C := univ \ (A ∪ B);
          let l := n/2-(#A+k);
          #A+k ≤ n/2 → k ≤ #B → l ≤ #C →
          (n^2/50+1)*(w #B #B 0 * w #C #C 0) ≤ ∑ f ∈ G.edgeFinset,
            w #B k #(f.toFinset ∩ B) * w #C l #(f.toFinset ∩ C)) →
    ∃ S : Set V, n ≤ 2*S.ncard + 1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hScale hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hBound⟩ := hCycle
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  intro A hA P hP k
  dsimp only
  intro hHalf hk hl
  let B := P \ A;
  let C := (univ : Finset V) \ (A ∪ B)
  let l := Fintype.card V / 2 - (#A + k)
  let T := Fintype.card V ^ 2 / 50 + 1
  let bSize := (#B).descFactorial (min #B 2)
  let cSize := (#C).descFactorial (min #C 2)
  let samples := (#B).choose k * (#C).choose l
  let w := fun r k j : ℕ => if j ≤ k then (r - j).choose (k - j) else 0
  let q := fun r k j : ℕ => k.descFactorial j * (r - j).descFactorial (min r 2 - j)
  have hQuota : #A + k + l = Fintype.card V / 2 := by dsimp [l]; omega
  have hOld : T * samples ≤ ∑ f ∈ G.edgeFinset,
      w #B k #(f.toFinset ∩ B) * w #C l #(f.toFinset ∩ C) :=
    hBound A hA P (by
      simp only [mem_insert, mem_singleton] at hP ⊢
      tauto) k l hQuota
  have hPos : 0 < samples := Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos hl)
  have hSmall (f : Sym2 V) (D : Finset V) : #(f.toFinset ∩ D) ≤ min #D 2 := by
    refine le_min (card_le_card inter_subset_right) ((card_le_card inter_subset_left).trans ?_)
    rw [Sym2.card_toFinset]
    split <;> decide
  have hWeight (f : Sym2 V) :
      (w #B k #(f.toFinset ∩ B) * w #C l #(f.toFinset ∩ C)) * (bSize * cSize) =
      (q #B k #(f.toFinset ∩ B) * q #C l #(f.toFinset ∩ C)) * samples := by
    have hbScale : w #B k #(f.toFinset ∩ B) * bSize =
        (#B).choose k * q #B k #(f.toFinset ∩ B) :=
      hScale #B k _ _ (hSmall f B)
    have hcScale : w #C l #(f.toFinset ∩ C) * cSize =
        (#C).choose l * q #C l #(f.toFinset ∩ C) :=
      hScale #C l _ _ (hSmall f C)
    calc
      _ = (w #B k #(f.toFinset ∩ B) * bSize) * (w #C l #(f.toFinset ∩ C) * cSize) := by
        ac_rfl
      _ = _ := by rw [hbScale, hcScale]; dsimp [samples]; ac_rfl
  change T * (q #B #B 0 * q #C #C 0) ≤ ∑ f ∈ G.edgeFinset,
    q #B k #(f.toFinset ∩ B) * q #C l #(f.toFinset ∩ C)
  have hDiag (r : ℕ) : q r r 0 = r.descFactorial (min r 2) := by simp [q]
  rw [hDiag, hDiag]
  apply Nat.le_of_mul_le_mul_right _ hPos
  calc
    T * (bSize * cSize) * samples = (T * samples) * (bSize * cSize) := by ac_rfl
    _ ≤ (∑ f ∈ G.edgeFinset, w #B k #(f.toFinset ∩ B) * w #C l #(f.toFinset ∩ C)) *
        (bSize * cSize) := Nat.mul_le_mul_right _ hOld
    _ = (∑ f ∈ G.edgeFinset, q #B k #(f.toFinset ∩ B) * q #C l #(f.toFinset ∩ C)) *
        samples := by simp only [sum_mul, hWeight]

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
