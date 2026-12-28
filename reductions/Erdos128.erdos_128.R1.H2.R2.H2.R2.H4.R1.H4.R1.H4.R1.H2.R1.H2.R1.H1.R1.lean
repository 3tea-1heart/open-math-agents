import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
A residual vertex with two neighbors on the seven-cycle belongs to a unique
class indexed by their midpoint. Edges between these classes join consecutive
indices. Split on whether the classes cover the residual graph.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let t := ∑ x,(G.neighborSet x).ncard^2
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*t+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*t+n^3 →
 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 7+d u+d v≤n →
 (∀ l<7,Odd l → ¬∃ g : ℕ→R,g l=g 0∧∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 7→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i : Fin 7,(N (f i).1∩R).ncard)≤2*R.ncard →
 ∀ c : R→Fin 7,(∀ i,c (f i)=i) → (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
 (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let t := ∑ x,(G.neighborSet x).ncard^2
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*t+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*t+n^3 →
 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 7+d u+d v≤n →
 (∀ l<7,Odd l → ¬∃ g : ℕ→R,g l=g 0∧∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 7→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i : Fin 7,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ (i j : Fin 7),i.val+2≤j.val → j.val-i.val≤5 → ¬a i (f j)) →
 let C i x := a (i-1) x∧a (i+1) x
 (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
 (∀ i j x y,C i x → C j y → G.Adj x.1 y.1 → i+1=j∨j+1=i) →
 (∀ (i j : Fin 7) x y,i≤j → a i x → G.Adj x.1 y.1 → a j y →
  j.val-i.val∈({1,3,4,6} : Finset ℕ)) →
 (∀ x,(∃ i,C i x) ∨ ∀ i j,a i x → a j x → i=j) →
 (∃ x : R,∀ i j,a i x → a j x → i=j) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

section CycleArithmetic

private lemma modStep (i : Fin 7) : (i - 1) + 1 = i :=
  (by decide : ∀ j : Fin 7, (j - 1) + 1 = j) i

private lemma twoGaps (i j : Fin 7)
    (h : i.val ≤ j.val → j.val - i.val = 2 ∨ j.val - i.val = 5)
    (h' : j.val ≤ i.val → i.val - j.val = 2 ∨ i.val - j.val = 5) :
    j - i = 2 ∨ i - j = 2 :=
  (by decide : ∀ i j : Fin 7,
    (i.val ≤ j.val → j.val - i.val = 2 ∨ j.val - i.val = 5) →
    (j.val ≤ i.val → i.val - j.val = 2 ∨ i.val - j.val = 5) →
    j - i = 2 ∨ i - j = 2) i j h h'

private lemma threeGaps (i j : Fin 7)
    (h : i.val ≤ j.val → j.val - i.val ∈ ({1,3,4,6} : Finset ℕ))
    (h' : j.val ≤ i.val → i.val - j.val ∈ ({1,3,4,6} : Finset ℕ)) :
    j - i ∈ ({1,3,4,6} : Finset (Fin 7)) :=
  (by decide : ∀ i j : Fin 7,
    (i.val ≤ j.val → j.val - i.val ∈ ({1,3,4,6} : Finset ℕ)) →
    (j.val ≤ i.val → i.val - j.val ∈ ({1,3,4,6} : Finset ℕ)) →
    j - i ∈ ({1,3,4,6} : Finset (Fin 7))) i j h h'

private lemma exactSides (i j : Fin 7)
    (h : j - (i-1) = 2 ∨ (i-1) - j = 2)
    (h' : j - (i+1) = 2 ∨ (i+1) - j = 2) : False :=
  (by decide : ∀ i j : Fin 7,
    (j - (i-1) = 2 ∨ (i-1) - j = 2) →
    (j - (i+1) = 2 ∨ (i+1) - j = 2) → False) i j h h'

private lemma adjacentCenters (i j : Fin 7)
    (h₁ : (j-1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)))
    (h₂ : (j+1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)))
    (h₃ : (j-1) - (i+1) ∈ ({1,3,4,6} : Finset (Fin 7))) : i+1=j ∨ j+1=i :=
  (by decide : ∀ i j : Fin 7,
    (j-1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)) →
    (j+1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)) →
    (j-1) - (i+1) ∈ ({1,3,4,6} : Finset (Fin 7)) → i+1=j ∨ j+1=i) i j h₁ h₂ h₃

private lemma centerForPair (i j : Fin 7) (h : j-i=2 ∨ i-j=2) :
    ∃ k : Fin 7, (i=k-1 ∧ j=k+1) ∨ (j=k-1 ∧ i=k+1) :=
  (by decide : ∀ i j : Fin 7, (j-i=2 ∨ i-j=2) →
    ∃ k : Fin 7, (i=k-1 ∧ j=k+1) ∨ (j=k-1 ∧ i=k+1)) i j h

private lemma centersUnique (i j : Fin 7) (h : j-1=i-1 ∨ j-1=i+1)
    (h' : j+1=i-1 ∨ j+1=i+1) : i=j :=
  (by decide : ∀ i j : Fin 7, (j-1=i-1 ∨ j-1=i+1) →
    (j+1=i-1 ∨ j+1=i+1) → i=j) i j h h'

end CycleArithmetic

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro hcovered hpartial V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hsize g hg ge ginj hchord hmin _ hdegrees hgap hbridge hweights
  subst k
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let f (i : Fin 7) : R := g i.val
  let a (i : Fin 7) (x : R) := G.Adj (f i).1 x.1
  let C (i : Fin 7) (x : R) := a (i-1) x ∧ a (i+1) x
  have finj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (ginj i.isLt j.isLt hij)
  have cycle : ∀ i, a i (f (i+1)) := by
    intro i
    have hi := ge i.val i.isLt
    change G.Adj (g i.val).1 (g ((i+1 : Fin 7).val)).1
    rw [Fin.val_add]
    change G.Adj (g i.val).1 (g ((i.val+1)%7)).1
    by_cases h6 : i.val = 6
    · simpa [h6, hg] using hi
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact hi
  have anchor (i : Fin 7) : C i (f i) := by
    refine ⟨?_, (cycle i).symm⟩
    simpa only [modStep] using cycle (i-1)
  have two {i j : Fin 7} {x : R} (hne : i ≠ j) (hi : a i x) (hj : a j x) :
      j-i=2 ∨ i-j=2 := by
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    exact twoGaps i j
      (fun h => hgap i.val j.val (lt_of_le_of_ne h hne') j.isLt x hi ((G.adj_comm _ _).mp hj))
      (fun h => hgap j.val i.val (lt_of_le_of_ne h (Ne.symm hne')) i.isLt x hj ((G.adj_comm _ _).mp hi))
  have sides (i : Fin 7) (x : R) (hx : C i x) (j : Fin 7) :
      a j x ↔ j=i-1 ∨ j=i+1 := by
    constructor
    · intro hj
      by_contra h
      push Not at h
      exact exactSides i j (two h.1.symm hx.1 hj) (two h.2.symm hx.2 hj)
    · rintro (rfl | rfl)
      exacts [hx.1, hx.2]
  have bridge (i j : Fin 7) (x y : R) (hij : i ≤ j)
      (hi : a i x) (hxy : G.Adj x.1 y.1) (hj : a j y) :
      j.val-i.val ∈ ({1,3,4,6} : Finset ℕ) := by
    by_cases heq : i = j
    · subst j
      exact (G.isIndepSet_neighborSet_of_triangleFree ht _ hi hj hxy.ne hxy).elim
    · simpa [or_comm, or_left_comm, or_assoc] using hbridge i.val j.val
        (lt_of_le_of_ne hij (fun h => heq (Fin.ext h))) j.isLt x y hi hxy ((G.adj_comm _ _).mp hj)
  have inter (i j : Fin 7) (x y : R) (hi : C i x) (hj : C j y) (hxy : G.Adj x.1 y.1) :
      i+1=j ∨ j+1=i := by
    have allowed (p q : Fin 7) (hp : a p x) (hq : a q y) :
        q-p ∈ ({1,3,4,6} : Finset (Fin 7)) :=
      threeGaps p q (fun h => bridge p q x y h hp hxy hq)
        (fun h => bridge q p y x h hq hxy.symm hp)
    exact adjacentCenters i j (allowed _ _ hi.1 hj.1) (allowed _ _ hi.1 hj.2)
      (allowed _ _ hi.2 hj.1)
  have sparseOnCycle (x : R) (hnoc : ∀ i, ¬ C i x) (i j : Fin 7)
      (hi : a i x) (hj : a j x) : i = j := by
    by_contra hne
    obtain ⟨k, hk | hk⟩ := centerForPair i j (two hne hi hj)
    · exact hnoc k ⟨hk.1 ▸ hi, hk.2 ▸ hj⟩
    · exact hnoc k ⟨hk.1 ▸ hj, hk.2 ▸ hi⟩
  have classes (x : R) : (∃ i, C i x) ∨ ∀ i j, a i x → a j x → i=j := by
    by_cases hx : ∃ i, C i x
    · exact Or.inl hx
    · exact Or.inr (sparseOnCycle x (fun i hi => hx ⟨i, hi⟩))
  have degrees : (∑ i : Fin 7,(G.neighborSet (f i).1∩R).ncard) ≤ 2*R.ncard := by
    exact (Fin.sum_univ_eq_sum_range (fun i => (G.neighborSet (g i).1∩R).ncard) 7).trans_le hdegrees
  by_cases hall : ∀ x : R, ∃ i, C i x
  · choose c hc using hall
    have fixes (i : Fin 7) : c (f i) = i :=
      centersUnique _ _ ((sides _ _ (hc (f i)) _).mp (anchor i).1)
        ((sides _ _ (hc (f i)) _).mp (anchor i).2)
    exact hcovered V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hmin
      f finj cycle degrees c fixes (fun x i => sides (c x) x (hc x) i)
      (fun x y hxy => inter (c x) (c y) x y (hc x) (hc y) hxy) hweights
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    exact hpartial V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hmin
      f finj cycle degrees (fun i j hij hd => hchord i.val j.val hij j.isLt hd)
      sides inter bridge classes ⟨x, sparseOnCycle x hx⟩ hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
