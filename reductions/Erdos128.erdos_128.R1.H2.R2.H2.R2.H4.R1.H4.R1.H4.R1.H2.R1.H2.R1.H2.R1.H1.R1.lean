import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
A residual vertex with two neighbors on the nine-cycle has a unique midpoint.
Edges between these vertices join consecutive midpoints. Split on whether
every residual vertex has a midpoint.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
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
 9+d u+d v≤n →
 (∀ l<9,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 9→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
 ∀ c : R→Fin 9,(∀ i,c (f i)=i) → (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
 (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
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
 9+d u+d v≤n →
 (∀ l<9,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 9→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
 let C i x := a (i-1) x∧a (i+1) x
 (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
 (∀ i j x y,C i x → C j y → G.Adj x.1 y.1 → i+1=j∨j+1=i) →
 (∀ i j x y,a i x → G.Adj x.1 y.1 → a j y → j-i∈({1,3,6,8}:Finset (Fin 9))) →
 (∀ i j (x y z : R),a i x → G.Adj x.1 y.1 → G.Adj y.1 z.1 → a j z →
   j-i∈({0,2,4,5,7}:Finset (Fin 9))) →
 (∀ x,(∃ i,C i x) ∨ ∀ i j,a i x → a j x → i=j) →
 (∃ x : R,∀ i j,a i x → a j x → i=j) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

section CycleArithmetic

private lemma predecessor (i : Fin 9) : (i - 1) + 1 = i :=
  (by decide : ∀ j : Fin 9, (j - 1) + 1 = j) i

private lemma midpoint (i j : Fin 9)
    (h : i.val ≤ j.val → j.val - i.val = 2 ∨ j.val - i.val = 7)
    (h' : j.val ≤ i.val → i.val - j.val = 2 ∨ i.val - j.val = 7) :
    ∃ k : Fin 9, (i=k-1 ∧ j=k+1) ∨ (j=k-1 ∧ i=k+1) :=
  (by decide : ∀ i j : Fin 9,
    (i.val ≤ j.val → j.val - i.val = 2 ∨ j.val - i.val = 7) →
    (j.val ≤ i.val → i.val - j.val = 2 ∨ i.val - j.val = 7) →
    ∃ k : Fin 9, (i=k-1 ∧ j=k+1) ∨ (j=k-1 ∧ i=k+1)) i j h h'

private lemma threeSteps (i j : Fin 9)
    (h : i.val ≤ j.val → j.val - i.val ∈ ({1,3,6,8} : Finset ℕ))
    (h' : j.val ≤ i.val → i.val - j.val ∈ ({1,3,6,8} : Finset ℕ)) :
    j-i ∈ ({1,3,6,8} : Finset (Fin 9)) :=
  (by decide : ∀ i j : Fin 9,
    (i.val ≤ j.val → j.val - i.val ∈ ({1,3,6,8} : Finset ℕ)) →
    (j.val ≤ i.val → i.val - j.val ∈ ({1,3,6,8} : Finset ℕ)) →
    j-i ∈ ({1,3,6,8} : Finset (Fin 9))) i j h h'

private lemma fourSteps (i j : Fin 9)
    (h : i.val ≤ j.val → j.val - i.val ∈ ({0,2,4,5,7} : Finset ℕ))
    (h' : j.val ≤ i.val → i.val - j.val ∈ ({0,2,4,5,7} : Finset ℕ)) :
    j-i ∈ ({0,2,4,5,7} : Finset (Fin 9)) :=
  (by decide : ∀ i j : Fin 9,
    (i.val ≤ j.val → j.val - i.val ∈ ({0,2,4,5,7} : Finset ℕ)) →
    (j.val ≤ i.val → i.val - j.val ∈ ({0,2,4,5,7} : Finset ℕ)) →
    j-i ∈ ({0,2,4,5,7} : Finset (Fin 9))) i j h h'

private lemma adjacentCenters (i j : Fin 9)
    (h₁ : (j-1)-(i-1) ∈ ({1,3,6,8} : Finset (Fin 9)))
    (h₂ : (j+1)-(i-1) ∈ ({1,3,6,8} : Finset (Fin 9)))
    (h₃ : (j-1)-(i+1) ∈ ({1,3,6,8} : Finset (Fin 9))) : i+1=j ∨ j+1=i :=
  (by decide : ∀ i j : Fin 9,
    (j-1)-(i-1) ∈ ({1,3,6,8} : Finset (Fin 9)) →
    (j+1)-(i-1) ∈ ({1,3,6,8} : Finset (Fin 9)) →
    (j-1)-(i+1) ∈ ({1,3,6,8} : Finset (Fin 9)) → i+1=j ∨ j+1=i) i j h₁ h₂ h₃

private lemma centersUnique (i j : Fin 9) (h : j-1=i-1 ∨ j-1=i+1)
    (h' : j+1=i-1 ∨ j+1=i+1) : i=j :=
  (by decide : ∀ i j : Fin 9,
    (j-1=i-1 ∨ j-1=i+1) → (j+1=i-1 ∨ j+1=i+1) → i=j) i j h h'

end CycleArithmetic

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro covered incomplete V _ G _ u v
  dsimp only
  intro htf hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    hsize g hclosed hadj hinj _ hmin htwo hdegrees hgap hweights
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let f (i : Fin 9) : R := g i.val
  let a (i : Fin 9) (x : R) := G.Adj (f i).1 x.1
  let C (i : Fin 9) (x : R) := a (i-1) x ∧ a (i+1) x
  have finj : Function.Injective f := fun i j h =>
    Fin.ext (hinj i.isLt j.isLt h)
  have cycle (i : Fin 9) : a i (f (i+1)) := by
    have h := hadj i.val i.isLt
    change G.Adj (g i.val).1 (g ((i+1 : Fin 9).val)).1
    rw [Fin.val_add]
    change G.Adj (g i.val).1 (g ((i.val+1)%9)).1
    by_cases last : i.val = 8
    · simpa [last, hclosed] using h
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact h
  have anchor (i : Fin 9) : C i (f i) :=
    ⟨by simpa only [predecessor] using cycle (i-1), (cycle i).symm⟩
  have degrees :
      (∑ i : Fin 9,(G.neighborSet (f i).1∩R).ncard)≤2*R.ncard := by
    calc
      _ = ∑ i ∈ range 9,(G.neighborSet (g i).1∩R).ncard :=
        Fin.sum_univ_eq_sum_range (fun i => (G.neighborSet (g i).1∩R).ncard) 9
      _ ≤ _ := hdegrees
  have bound (x : R) : ({i : Fin 9 | a i x} : Finset (Fin 9)).card ≤ 2 := by
    let F : Finset (Fin 9) := {i | a i x}
    have hsub : F.map Fin.valEmbedding ⊆ (range 9).filter (fun i => G.Adj x.1 (g i).1) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2.symm⟩
    have h := (Finset.card_le_card hsub).trans (htwo x)
    simpa only [Finset.card_map] using h
  have pairGap (i j : Fin 9) (x : R) (hij : i.val < j.val) (hx : a i x)
      (hy : a j x) : j.val-i.val=2 ∨ j.val-i.val=7 := by
    let p (t : ℕ) := if t = 0 then f i else if t = 1 then x else f j
    have hp := hgap i.val j.val 2 p (le_of_lt hij) j.isLt (by simp [p, f])
      (by simp [p, f]) (by
        intro t ht
        interval_cases t
        · simpa [p] using hx
        · simpa [p] using hy.symm)
    split at hp <;> rename_i hparity <;> rw [Nat.odd_iff] at hparity <;> omega
  have sides (i : Fin 9) (x : R) (hx : C i x) (j : Fin 9) :
      a j x ↔ j=i-1 ∨ j=i+1 := by
    constructor
    · intro hj
      by_contra h
      push Not at h
      have hs : ({j, i-1, i+1} : Finset (Fin 9)) ⊆ ({p | a p x} : Finset (Fin 9)) := by
        simp [Finset.insert_subset_iff, hj, hx.1, hx.2]
      have hc := (Finset.card_le_card hs).trans (bound x)
      have hne : i-1 ≠ i+1 := (by decide : ∀ p : Fin 9, p-1 ≠ p+1) i
      simp [h.1, h.2, hne] at hc
    · rintro (rfl | rfl)
      exacts [hx.1, hx.2]
  have edgeGap (i j : Fin 9) (x y : R) (hij : i.val ≤ j.val)
      (hx : a i x) (hxy : G.Adj x.1 y.1) (hy : a j y) :
      j.val-i.val ∈ ({1,3,6,8} : Finset ℕ) := by
    let p (t : ℕ) := if t = 0 then f i else if t = 1 then x else if t = 2 then y else f j
    have hp := hgap i.val j.val 3 p hij j.isLt (by simp [p, f])
      (by simp [p, f]) (by
        intro t ht
        interval_cases t
        · simpa [p] using hx
        · simpa [p] using hxy
        · simpa [p] using hy.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split at hp <;> rename_i hparity <;> rw [Nat.odd_iff] at hparity <;> omega
  have bridge (i j : Fin 9) (x y : R) (hx : a i x) (hxy : G.Adj x.1 y.1)
      (hy : a j y) : j-i ∈ ({1,3,6,8} : Finset (Fin 9)) :=
    threeSteps i j (fun h => edgeGap i j x y h hx hxy hy)
      (fun h => edgeGap j i y x h hy hxy.symm hx)
  have twoEdgeGap (i j : Fin 9) (x y z : R) (hij : i.val ≤ j.val)
      (hx : a i x) (hxy : G.Adj x.1 y.1) (hyz : G.Adj y.1 z.1) (hz : a j z) :
      j.val-i.val ∈ ({0,2,4,5,7} : Finset ℕ) := by
    let p (t : ℕ) :=
      if t = 0 then f i else if t = 1 then x else if t = 2 then y else if t = 3 then z else f j
    have hp := hgap i.val j.val 4 p hij j.isLt (by simp [p, f])
      (by simp [p, f]) (by
        intro t ht
        interval_cases t
        · simpa [p] using hx
        · simpa [p] using hxy
        · simpa [p] using hyz
        · simpa [p] using hz.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split at hp <;> rename_i hparity <;> rw [Nat.odd_iff] at hparity <;> omega
  have bridge₂ (i j : Fin 9) (x y z : R) (hx : a i x) (hxy : G.Adj x.1 y.1)
      (hyz : G.Adj y.1 z.1) (hz : a j z) : j-i ∈ ({0,2,4,5,7} : Finset (Fin 9)) :=
    fourSteps i j (fun h => twoEdgeGap i j x y z h hx hxy hyz hz)
      (fun h => twoEdgeGap j i z y x h hz hyz.symm hxy.symm hx)
  have inter (i j : Fin 9) (x y : R) (hx : C i x) (hy : C j y)
      (hxy : G.Adj x.1 y.1) : i+1=j ∨ j+1=i :=
    adjacentCenters i j (bridge _ _ x y hx.1 hxy hy.1)
      (bridge _ _ x y hx.1 hxy hy.2) (bridge _ _ x y hx.2 hxy hy.1)
  by_cases hall : ∀ x : R, ∃ i, C i x
  · choose c hc using hall
    have fixes (i : Fin 9) : c (f i) = i :=
      centersUnique _ _ ((sides _ _ (hc (f i)) _).mp (anchor i).1)
        ((sides _ _ (hc (f i)) _).mp (anchor i).2)
    exact covered V G u v htf hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hmin
      f finj cycle degrees c fixes (fun x i => sides (c x) x (hc x) i)
      (fun x y hxy => inter (c x) (c y) x y (hc x) (hc y) hxy) hweights
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    have deficient (y : R) (hmiss : ∀ k, ¬ C k y) (i j : Fin 9)
        (ha : a i y) (hb : a j y) : i=j := by
      by_contra hne
      have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
      obtain ⟨k, hk | hk⟩ := midpoint i j
        (fun h => pairGap i j y (lt_of_le_of_ne h hv) ha hb)
        (fun h => pairGap j i y (lt_of_le_of_ne h hv.symm) hb ha)
      · exact hmiss k ⟨hk.1 ▸ ha, hk.2 ▸ hb⟩
      · exact hmiss k ⟨hk.1 ▸ hb, hk.2 ▸ ha⟩
    have profiles (y : R) : (∃ i, C i y) ∨ ∀ i j, a i y → a j y → i=j := by
      by_cases h : ∃ i, C i y
      · exact Or.inl h
      · exact Or.inr (deficient y fun i hi => h ⟨i, hi⟩)
    exact incomplete V G u v htf hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hmin
      f finj cycle degrees sides inter bridge bridge₂ profiles ⟨x, deficient x hx⟩ hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
