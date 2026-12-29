import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bound the sum of common-neighbor counts using the sizes of the blocks
and the edge counts between them.
-/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B T : Finset V) (p : ℕ),
    let m := fun (U : Finset V) z => #(U.filter fun x => G.Adj x z)
    (∀ z ∈ T, m A z*m B z+p ≤ #A * #B) →
    (∑ z ∈ T, m A z*m B z) ≤
      min (#T*(#A * #B-p)) (min (#B*(∑ z ∈ T, m A z)) (#A*(∑ z ∈ T, m B z)))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V; let e := G.edgeSet.ncard
    let N := G.neighborSet; let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let k := n/2+1
    let S := fun (i : Fin 3×Fin 3) =>
      univ.filter fun x => c x=i.1 ∧ (if G.Adj u x then 0 else if G.Adj v x then 1 else 2) = i.2
    let m := fun i z => #((S i).filter fun x => G.Adj x z)
    let p := fun i j => ∑ z ∈ S j, m i z
    let t := fun T : Finset V => ∑ x ∈ T, d x
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    C 2≤C 1 → C 1≤C 0 → n<5*C 2 → 3*n<10*C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y)) →
    n*e ≤ 2*(∑ x, d x^2) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → c u=0 → c v=2 → 500*(d u+d v) < 361*n →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E (Set.univ \ (N u ∪ N v)) < 43*n^2 →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2*(N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ i j,
      let (A,B) := (S i,S j)
      let q := #(A∩B)+p j i;
      (#A * #B*k+n*q+#B*t A+#A*t B ≤ n*(#A * #B)+q*k+t (A∩B)+
        (∑ x ∈ A, d x*m j x)+(∑ y ∈ B, d y*m i y)+
        (∑ l, min (#(S l)*(#A * #B-p j i)) (min (#B*p i l) (#A*p j l))))) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2):ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound hcut
  apply h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 _ hcut
  intro i j
  dsimp only
  let f (z : V) : Fin 3 × Fin 3 :=
    (c z, if G.Adj u z then 0 else if G.Adj v z then 1 else 2)
  let S (i : Fin 3 × Fin 3) : Finset V :=
    univ.filter fun z => c z = i.1 ∧ (f z).2 = i.2
  let m (i : Fin 3 × Fin 3) (z : V) := #((S i).filter fun x => G.Adj x z)
  let p := ∑ z ∈ S i, m j z
  have hblock (l : Fin 3 × Fin 3) :
      (∑ z ∈ S l, m i z*m j z) ≤
        min (#(S l)*(#(S i) * #(S j)-p))
          (min (#(S j)*(∑ z ∈ S l, m i z)) (#(S i)*(∑ z ∈ S l, m j z))) := by
    exact h1 V G (S i) (S j) (S l) p (fun z _ => (hbound i j).2 z)
  have hfiber :
      (∑ l, ∑ z ∈ S l, m i z*m j z) = ∑ z, m i z*m j z := by
    simpa only [S, f, Prod.ext_iff] using
      (Finset.sum_fiberwise univ f (fun z => m i z*m j z))
  have hmoment := Finset.sum_le_sum (s := (univ : Finset (Fin 3 × Fin 3)))
    (fun l _ => hblock l)
  rw [hfiber] at hmoment
  have horiginal := (hbound i j).1
  dsimp only [S, m, p, f] at hmoment
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
