import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
The residual graph retracts to the fixed seven-cycle. Each exceptional
vertex can be assigned a cycle position adjacent to all its neighboring
double-neighbor classes. Split on whether the fixed cycle meets every
residual vertex's neighborhood.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let b := n^2
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let A := G.Adj
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let s := d u+d v
  G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
  A u v → d u≤d v → n<2*s → 26*n<125*d u →
  (∀ x y,A x y → d x+d y ≤ s) → 1000*E R<43*b →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (16≤n → ∃ a b c t,a≠c∧b≠t∧A a b∧A b c∧A c t∧A t a) →
  (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
  (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
  (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
  7+d u+d v≤n →
  let B := (G.induce R).Adj
  (¬∃ g : Fin 5→R,∀ i,B (g i) (g (i+1))) →
  ∀ f : Fin 7→R,let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
  (∀ i j,i.val+2≤j.val → j.val-i.val≤5 → ¬a i (f j)) →
  let C i x := a (i-1) x∧a (i+1) x
  let P x := ∀ i,¬C i x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,i ≤ j → a i x → B x y → a j y → j.val-i.val∈({1,3,4,6}:Finset ℕ)) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∃ x,P x) → (∀ x y,P x → P y → ¬B x y) →
  (∃ c:R→Fin 7,(∀ i x,C i x→c x=i)∧∀ x y,B x y→c x+1=c y∨c y+1=c x) → (G.induce R).Colorable 3 → (∀ x,∃ i,a i x) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤b

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let b := n^2
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let A := G.Adj
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let s := d u+d v
  G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
  A u v → d u≤d v → n<2*s → 26*n<125*d u →
  (∀ x y,A x y → d x+d y ≤ s) → 1000*E R<43*b →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (16≤n → ∃ a b c t,a≠c∧b≠t∧A a b∧A b c∧A c t∧A t a) →
  (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
  (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
  (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
  7+d u+d v≤n →
  let B := (G.induce R).Adj
  (¬∃ g : Fin 5→R,∀ i,B (g i) (g (i+1))) →
  ∀ f : Fin 7→R,let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
  (∀ i j,i.val+2≤j.val → j.val-i.val≤5 → ¬a i (f j)) →
  let C i x := a (i-1) x∧a (i+1) x
  let P x := ∀ i,¬C i x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,i ≤ j → a i x → B x y → a j y → j.val-i.val∈({1,3,4,6}:Finset ℕ)) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∀ x y,P x → P y → ¬B x y) →
  (∃ c:R→Fin 7,(∀ i x,C i x→c x=i)∧∀ x y,B x y→c x+1=c y∨c y+1=c x) → (G.induce R).Colorable 3 → (∃ x,∀ i,¬a i x) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤b

section CycleArithmetic

private lemma uniqueCenter (i j : Fin 7)
    (hl : j-1=i-1 ∨ j-1=i+1) (hr : j+1=i-1 ∨ j+1=i+1) : i=j :=
  (by decide : ∀ i j : Fin 7,
    (j-1=i-1 ∨ j-1=i+1) → (j+1=i-1 ∨ j+1=i+1) → i=j) i j hl hr

private lemma sharedNeighbor (i j : Fin 7)
    (h : j-i ∈ ({0,2,5} : Finset (Fin 7))) :
    ∃ k : Fin 7, (k+1=i ∨ i+1=k) ∧ (k+1=j ∨ j+1=k) :=
  (by decide : ∀ i j : Fin 7, j-i ∈ ({0,2,5} : Finset (Fin 7)) →
    ∃ k : Fin 7, (k+1=i ∨ i+1=k) ∧ (k+1=j ∨ j+1=k)) i j h

private lemma noThirdCenter (i j k : Fin 7) (hne : i ≠ j)
    (hij : j-i ∈ ({0,2,5} : Finset (Fin 7)))
    (hik : k-i ∈ ({0,2,5} : Finset (Fin 7)))
    (hjk : k-j ∈ ({0,2,5} : Finset (Fin 7))) : k=i ∨ k=j :=
  (by decide : ∀ i j k : Fin 7, i ≠ j →
    j-i ∈ ({0,2,5} : Finset (Fin 7)) →
    k-i ∈ ({0,2,5} : Finset (Fin 7)) →
    k-j ∈ ({0,2,5} : Finset (Fin 7)) → k=i ∨ k=j) i j k hne hij hik hjk

end CycleArithmetic

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hCovered hUncovered V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize
    five f finj cycle hdegrees hchord sides inter bridge paths few exceptional independent
    hColor hweights
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let B := (G.induce R).Adj
  let a (i : Fin 7) (x : R) := B (f i) x
  let C (i : Fin 7) (x : R) := a (i-1) x ∧ a (i+1) x
  let P (x : R) := ∀ i, ¬C i x
  let F (x : R) (i : Fin 7) := ∃ y, C i y ∧ B x y
  have pair (x : R) (i j : Fin 7) (hi : F x i) (hj : F x j) :
      j-i ∈ ({0,2,5} : Finset (Fin 7)) := by
    obtain ⟨y, hy, hxy⟩ := hi
    obtain ⟨z, hz, hxz⟩ := hj
    exact paths i j y x z hy hz (G.adj_symm hxy) hxz
  have fit (x : R) : ∃ k : Fin 7, ∀ i, F x i → k+1=i ∨ i+1=k := by
    by_cases h : ∃ i j, i ≠ j ∧ F x i ∧ F x j
    · obtain ⟨i, j, hne, hi, hj⟩ := h
      obtain ⟨k, hki, hkj⟩ := sharedNeighbor i j (pair x i j hi hj)
      refine ⟨k, fun l hl => ?_⟩
      rcases noThirdCenter i j l hne (pair x i j hi hj)
          (pair x i l hi hl) (pair x j l hj hl) with rfl | rfl
      · exact hki
      · exact hkj
    · by_cases someClass : ∃ i, F x i
      · obtain ⟨i, hi⟩ := someClass
        refine ⟨i+1, fun j hj => Or.inr ?_⟩
        have hij : i = j := Classical.byContradiction fun hne => h ⟨i, j, hne, hi, hj⟩
        rw [hij]
      · exact ⟨0, fun i hi => (someClass ⟨i, hi⟩).elim⟩
  let c (x : R) : Fin 7 :=
    if h : ∃ i, C i x then h.choose else (fit x).choose
  have pinned (i : Fin 7) (x : R) (hi : C i x) : c x = i := by
    let h : ∃ j, C j x := ⟨i, hi⟩
    have hj : C h.choose x := h.choose_spec
    have e := uniqueCenter i h.choose
      ((sides i x hi (h.choose-1)).mp hj.1)
      ((sides i x hi (h.choose+1)).mp hj.2)
    simpa only [c, dif_pos h] using e.symm
  have mapsEdges (x y : R) (hxy : B x y) : c x+1=c y ∨ c y+1=c x := by
    by_cases hx : ∃ i, C i x <;> by_cases hy : ∃ i, C i y
    · rw [pinned _ _ hx.choose_spec, pinned _ _ hy.choose_spec]
      exact inter _ _ _ _ hx.choose_spec hy.choose_spec hxy
    · rw [pinned _ _ hx.choose_spec]
      simpa only [c, dif_neg hy] using
        ((fit y).choose_spec hx.choose ⟨x, hx.choose_spec, G.adj_symm hxy⟩).symm
    · rw [pinned _ _ hy.choose_spec]
      simpa only [c, dif_neg hx] using
        (fit x).choose_spec hy.choose ⟨y, hy.choose_spec, hxy⟩
    · exact (independent x y (fun i hi => hx ⟨i, hi⟩)
        (fun i hi => hy ⟨i, hi⟩) hxy).elim
  by_cases covered : ∀ x : R, ∃ i, a i x
  · exact hCovered V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize
      five f finj cycle hdegrees hchord sides inter bridge few exceptional independent
      ⟨c, pinned, mapsEdges⟩ hColor covered hweights
  · have missing : ∃ x : R, ∀ i, ¬a i x := by
      push Not at covered
      exact covered
    exact hUncovered V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize
      five f finj cycle hdegrees hchord sides inter bridge few independent
      ⟨c, pinned, mapsEdges⟩ hColor missing hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
