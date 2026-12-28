import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-!
Split the exceptional seven-cycle branch according to whether a residual vertex
has exactly one cycle neighbor. A two-edge residual path cannot join neighbors
of consecutive cycle vertices because that would give a closed five-walk.
In particular, a vertex can meet at most two double-neighbor classes.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,A x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧A a b∧A b c∧A c s∧A s a) →
  let B := (G.induce R).Adj
  ∀ f : Fin 7→R, let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (¬∃ g : Fin 5→R,∀ i,B (g i) (g (i+1))) →
  let C i x := a (i-1) x∧a (i+1) x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,a i x → B x y → a j y → j-i∈({1,3,4,6}:Finset (Fin 7))) →
  (∀ i x y z,a i x → B x y → B y z → ¬a (i+1) z) →
  (∀ i j x y,a i x → C j y → B x y → j-i∈({0,2,5}:Finset (Fin 7))) →
  (∀ i j x y z,C i x → C j z → B x y → B y z → j-i∈({0,2,5}:Finset (Fin 7))) →
  (∀ i j k w x y z,C i x → C j y → C k z → B w x → B w y → B w z →
    i=j∨j=k∨i=k) →
  (∀ x,(∃ i,C i x)∨∀ i j,a i x → a j x → i=j) →
  (∃ x i,∀ j,a j x ↔ j=i) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,A x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧A a b∧A b c∧A c s∧A s a) →
  let B := (G.induce R).Adj
  ∀ f : Fin 7→R, let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (¬∃ g : Fin 5→R,∀ i,B (g i) (g (i+1))) →
  let C i x := a (i-1) x∧a (i+1) x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,a i x → B x y → a j y → j-i∈({1,3,4,6}:Finset (Fin 7))) →
  (∀ i x y z,a i x → B x y → B y z → ¬a (i+1) z) →
  (∀ i j x y,a i x → C j y → B x y → j-i∈({0,2,5}:Finset (Fin 7))) →
  (∀ i j x y z,C i x → C j z → B x y → B y z → j-i∈({0,2,5}:Finset (Fin 7))) →
  (∀ i j k w x y z,C i x → C j y → C k z → B w x → B w y → B w z →
    i=j∨j=k∨i=k) →
  (∀ i x,a i x → ∃ j,C j x) → (∃ x,∀ i,¬a i x) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) → False

section CycleArithmetic

private lemma threeGaps (i j : Fin 7)
    (h : i.val ≤ j.val → j.val - i.val ∈ ({1,3,4,6} : Finset ℕ))
    (h' : j.val ≤ i.val → i.val - j.val ∈ ({1,3,4,6} : Finset ℕ)) :
    j - i ∈ ({1,3,4,6} : Finset (Fin 7)) :=
  (by decide : ∀ i j : Fin 7,
    (i.val ≤ j.val → j.val - i.val ∈ ({1,3,4,6} : Finset ℕ)) →
    (j.val ≤ i.val → i.val - j.val ∈ ({1,3,4,6} : Finset ℕ)) →
    j - i ∈ ({1,3,4,6} : Finset (Fin 7))) i j h h'

private lemma anchorCenter (i j : Fin 7)
    (hl : j-1-i∈({1,3,4,6}:Finset (Fin 7)))
    (hr : j+1-i∈({1,3,4,6}:Finset (Fin 7))) :
    j-i∈({0,2,5}:Finset (Fin 7)) :=
  (by decide : ∀ i j : Fin 7, j-1-i∈({1,3,4,6}:Finset (Fin 7)) →
    j+1-i∈({1,3,4,6}:Finset (Fin 7)) → j-i∈({0,2,5}:Finset (Fin 7))) i j hl hr

private lemma centersAtTwo (i j : Fin 7)
    (h₁ : j-1 ≠ (i-1)+1) (h₂ : i-1 ≠ (j-1)+1)
    (h₃ : j+1 ≠ (i-1)+1) (h₄ : i-1 ≠ (j+1)+1)
    (h₅ : j-1 ≠ (i+1)+1) (h₆ : i+1 ≠ (j-1)+1) :
    j-i∈({0,2,5}:Finset (Fin 7)) :=
  (by decide : ∀ i j : Fin 7, j-1 ≠ (i-1)+1 → i-1 ≠ (j-1)+1 →
    j+1 ≠ (i-1)+1 → i-1 ≠ (j+1)+1 → j-1 ≠ (i+1)+1 → i+1 ≠ (j-1)+1 →
    j-i∈({0,2,5}:Finset (Fin 7))) i j h₁ h₂ h₃ h₄ h₅ h₆

private lemma atMostTwoCenters (i j k : Fin 7)
    (hij : j-i∈({0,2,5}:Finset (Fin 7)))
    (hjk : k-j∈({0,2,5}:Finset (Fin 7)))
    (hik : k-i∈({0,2,5}:Finset (Fin 7))) : i=j∨j=k∨i=k :=
  (by decide : ∀ i j k : Fin 7, j-i∈({0,2,5}:Finset (Fin 7)) →
    k-j∈({0,2,5}:Finset (Fin 7)) → k-i∈({0,2,5}:Finset (Fin 7)) →
    i=j∨j=k∨i=k) i j k hij hjk hik

end CycleArithmetic

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hsingle hzero V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle five
    sides inter bridge classes exceptional cut
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let a (i : Fin 7) (x : R) := G.Adj (f i).1 x.1
  let C (i : Fin 7) (x : R) := a (i-1) x ∧ a (i+1) x
  have bridge' (i j : Fin 7) (x y : R) (hi : G.Adj (f i).1 x.1) (hxy : G.Adj x.1 y.1)
      (hj : G.Adj (f j).1 y.1) : j-i∈({1,3,4,6}:Finset (Fin 7)) :=
    threeGaps i j (fun h => bridge i j x y h hi hxy hj)
      (fun h => bridge j i y x h hj hxy.symm hi)
  have path (i : Fin 7) (x y z : R) (hx : G.Adj (f i).1 x.1) (hxy : G.Adj x.1 y.1)
      (hyz : G.Adj y.1 z.1) (hz : G.Adj (f (i+1)).1 z.1) : False := by
    let g : Fin 5 → _ := ![f i, x, y, z, f (i+1)]
    apply five
    refine ⟨g, ?_⟩
    intro k
    fin_cases k
    exacts [hx, hxy, hyz, hz.symm, (cycle i).symm]
  have attachedEdge (i j : Fin 7) (x y : R)
      (hi : a i x) (hj : C j y) (hxy : G.Adj x.1 y.1) :
      j-i∈({0,2,5}:Finset (Fin 7)) :=
    anchorCenter i j (bridge' i (j-1) x y hi hxy hj.1)
      (bridge' i (j+1) x y hi hxy hj.2)
  have centerPath (i j : Fin 7) (x y z : R)
      (hi : C i x) (hj : C j z) (hxy : G.Adj x.1 y.1) (hyz : G.Adj y.1 z.1) :
      j-i∈({0,2,5}:Finset (Fin 7)) := by
    have avoid (p q : Fin 7) (hp : a p x) (hq : a q z) : q ≠ p+1 ∧ p ≠ q+1 :=
      ⟨fun h => path p x y z hp hxy hyz (h ▸ hq),
        fun h => path q z y x hq hyz.symm hxy.symm (h ▸ hp)⟩
    obtain ⟨hl, hl'⟩ := avoid (i-1) (j-1) hi.1 hj.1
    obtain ⟨hr, hr'⟩ := avoid (i-1) (j+1) hi.1 hj.2
    obtain ⟨hb, hb'⟩ := avoid (i+1) (j-1) hi.2 hj.1
    exact centersAtTwo i j hl hl' hr hr' hb hb'
  have centerNeighbors (i j k : Fin 7) (w x y z : R)
      (hi : C i x) (hj : C j y) (hk : C k z)
      (hx : G.Adj w.1 x.1) (hy : G.Adj w.1 y.1) (hz : G.Adj w.1 z.1) :
      i=j∨j=k∨i=k :=
    atMostTwoCenters i j k (centerPath i j x w y hi hj hx.symm hy)
      (centerPath j k y w z hj hk hy.symm hz) (centerPath i k x w z hi hk hx.symm hz)
  by_cases hs : ∃ (x : R) (i : Fin 7), ∀ j, G.Adj (f j).1 x.1 ↔ j=i
  · exact (hsingle V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp
      hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      f finj cycle five sides inter bridge' path attachedEdge centerPath centerNeighbors classes hs cut).elim
  · have attach (i : Fin 7) (x : R) (hi : G.Adj (f i).1 x.1) :
        ∃ j, G.Adj (f (j-1)).1 x.1 ∧ G.Adj (f (j+1)).1 x.1 := by
      rcases classes x with h | h
      · exact h
      · exact (hs ⟨x, i, fun j => ⟨fun hj => h j i hj hi, fun hj => hj.symm ▸ hi⟩⟩).elim
    obtain ⟨x, hx⟩ := exceptional
    have none (i : Fin 7) (hi : G.Adj (f i).1 x.1) : False :=
      hs ⟨x, i, fun j => ⟨fun hj => hx j i hj hi, fun hj => hj.symm ▸ hi⟩⟩
    exact (hzero V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp
      hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      f finj cycle five sides inter bridge' path attachedEdge centerPath centerNeighbors attach ⟨x, none⟩ cut).elim

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
