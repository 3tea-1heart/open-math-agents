import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
Split the residual seven-cycle with exceptional vertices according to whether
the exceptional vertices are independent. A residual two-edge walk can only
join double-neighbor classes at cyclic distance zero or two. In the independent
case each exceptional vertex can extend a three-coloring of the seven classes.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
  (∀ i j x y z,C i x → C j z → B x y → B y z → j-i∈({0,2,5}:Finset (Fin 7))) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∃ x,P x) → (∀ x y,P x → P y → ¬B x y) → (G.induce R).Colorable 3 →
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
  (∀ i j x y z,C i x → C j z → B x y → B y z → j-i∈({0,2,5}:Finset (Fin 7))) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∃ x y,P x∧P y∧B x y) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤b

section CycleArithmetic

private lemma classesAtDistanceTwo (i j : Fin 7)
    (hl : j-1 ≠ (i-1)+1) (hl' : i-1 ≠ (j-1)+1)
    (hr : j+1 ≠ (i-1)+1) (hr' : i-1 ≠ (j+1)+1)
    (hb : j-1 ≠ (i+1)+1) (hb' : i+1 ≠ (j-1)+1) :
    j-i ∈ ({0,2,5} : Finset (Fin 7)) :=
  (by decide : ∀ i j : Fin 7,
    j-1 ≠ (i-1)+1 → i-1 ≠ (j-1)+1 → j+1 ≠ (i-1)+1 →
    i-1 ≠ (j+1)+1 → j-1 ≠ (i+1)+1 → i+1 ≠ (j-1)+1 →
    j-i ∈ ({0,2,5} : Finset (Fin 7))) i j hl hl' hr hr' hb hb'

private lemma neighborClassPair (i j k : Fin 7)
    (hij : j-i ∈ ({0,2,5} : Finset (Fin 7)))
    (hjk : k-j ∈ ({0,2,5} : Finset (Fin 7)))
    (hik : k-i ∈ ({0,2,5} : Finset (Fin 7))) : i=j ∨ j=k ∨ i=k :=
  (by decide : ∀ i j k : Fin 7, j-i ∈ ({0,2,5} : Finset (Fin 7)) →
    k-j ∈ ({0,2,5} : Finset (Fin 7)) → k-i ∈ ({0,2,5} : Finset (Fin 7)) →
    i=j ∨ j=k ∨ i=k) i j k hij hjk hik

end CycleArithmetic

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hIndependent hEdge V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hmin
    f finj cycle hdegrees hchord sides inter bridge classes exceptional hweights
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let B := (G.induce R).Adj
  let a (i : Fin 7) (x : R) := B (f i) x
  let C (i : Fin 7) (x : R) := a (i-1) x ∧ a (i+1) x
  let P (x : R) := ∀ i, ¬ C i x
  have few (x : R) (hx : P x) : ∀ i j, a i x → a j x → i=j := by
    rcases classes x with ⟨i, hi⟩ | h
    · exact (hx i hi).elim
    · exact h
  have exceptionalClass : ∃ x, P x := by
    obtain ⟨x, hx⟩ := exceptional
    refine ⟨x, fun i hi => ?_⟩
    exact (by decide : ∀ j : Fin 7, j-1 ≠ j+1) i (hx _ _ hi.1 hi.2)
  have five : ¬∃ g : Fin 5→R,∀ i,B (g i) (g (i+1)) := by
    rintro ⟨g, hg⟩
    apply hmin 5 (by decide) (by decide)
    let w (i : ℕ) := g ⟨i % 5, Nat.mod_lt i (by decide)⟩
    refine ⟨w, rfl, ?_⟩
    intro i hi
    interval_cases i
    exacts [hg 0, hg 1, hg 2, hg 3, hg 4]
  have noConsecutive (i : Fin 7) (x y z : R)
      (hx : a i x) (hxy : B x y) (hyz : B y z) (hz : a (i+1) z) : False := by
    let g : Fin 5 → R := ![f i, x, y, z, f (i+1)]
    apply five
    refine ⟨g, ?_⟩
    intro k
    fin_cases k
    exacts [hx, hxy, hyz, G.adj_symm hz, G.adj_symm (cycle i)]
  have centerPath (i j : Fin 7) (x y z : R)
      (hi : C i x) (hj : C j z) (hxy : B x y) (hyz : B y z) :
      j-i ∈ ({0,2,5} : Finset (Fin 7)) := by
    have avoid (p q : Fin 7) (hp : a p x) (hq : a q z) : q ≠ p+1 ∧ p ≠ q+1 :=
      ⟨fun h => noConsecutive p x y z hp hxy hyz (h ▸ hq),
        fun h => noConsecutive q z y x hq (G.adj_symm hyz) (G.adj_symm hxy) (h ▸ hp)⟩
    obtain ⟨hl, hl'⟩ := avoid (i-1) (j-1) hi.1 hj.1
    obtain ⟨hr, hr'⟩ := avoid (i-1) (j+1) hi.1 hj.2
    obtain ⟨hb, hb'⟩ := avoid (i+1) (j-1) hi.2 hj.1
    exact classesAtDistanceTwo i j hl hl' hr hr' hb hb'
  by_cases h : ∃ x y, P x ∧ P y ∧ B x y
  · exact hEdge V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize
      five f finj cycle hdegrees hchord sides inter bridge
      centerPath few h hweights
  have independent (x y : R) (hx : P x) (hy : P y) : ¬B x y :=
    fun hxy => h ⟨x, y, hx, hy, hxy⟩
  let palette : Fin 7 → Fin 3 := ![0,1,0,1,0,1,2]
  have paletteStep (i : Fin 7) : palette i ≠ palette (i+1) := by
    fin_cases i <;> decide
  have missing (x : R) : ∃ k : Fin 3, ∀ i y, C i y → B x y → palette i ≠ k := by
    by_contra! hAll
    obtain ⟨i, a₀, hi, hxa₀, ci⟩ := hAll 0
    obtain ⟨j, a₁, hj, hxa₁, cj⟩ := hAll 1
    obtain ⟨k, a₂, hk, hxa₂, ck⟩ := hAll 2
    rcases neighborClassPair i j k
      (centerPath i j a₀ x a₁ hi hj (G.adj_symm hxa₀) hxa₁)
      (centerPath j k a₁ x a₂ hj hk (G.adj_symm hxa₁) hxa₂)
      (centerPath i k a₀ x a₂ hi hk (G.adj_symm hxa₀) hxa₂) with hij | hjk | hik
    · exact (by decide : (0 : Fin 3) ≠ 1) (ci.symm.trans (hij ▸ cj))
    · exact (by decide : (1 : Fin 3) ≠ 2) (cj.symm.trans (hjk ▸ ck))
    · exact (by decide : (0 : Fin 3) ≠ 2) (ci.symm.trans (hik ▸ ck))
  let color (x : R) : Fin 3 :=
    if hx : ∃ i, C i x then palette hx.choose else (missing x).choose
  have colorable : (G.induce R).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro x y hxy
    change B x y at hxy
    by_cases hx : ∃ i, C i x <;> by_cases hy : ∃ i, C i y
    · have hAdj := inter _ _ x y hx.choose_spec hy.choose_spec hxy
      simp only [color, dif_pos hx, dif_pos hy]
      rcases hAdj with hAdj | hAdj
      · rw [← hAdj]
        exact paletteStep _
      · rw [← hAdj]
        exact (paletteStep _).symm
    · simpa only [color, dif_pos hx, dif_neg hy] using
        (missing y).choose_spec _ x hx.choose_spec (G.adj_symm hxy)
    · simpa only [color, dif_neg hx, dif_pos hy] using
        ((missing x).choose_spec _ y hy.choose_spec hxy).symm
    · exact (independent x y (fun i hi => hx ⟨i, hi⟩) (fun i hi => hy ⟨i, hi⟩) hxy).elim
  exact hIndependent V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize
      five f finj cycle hdegrees hchord sides inter bridge
    centerPath few exceptionalClass independent colorable hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
