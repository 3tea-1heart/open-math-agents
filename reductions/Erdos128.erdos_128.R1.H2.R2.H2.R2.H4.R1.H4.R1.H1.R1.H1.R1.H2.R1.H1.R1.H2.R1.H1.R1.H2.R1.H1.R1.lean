import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Split on contact between the five-cycle and the seven-cycle. Both branches
use the weighted half-set bound and the forbidden short paths at the seven-cycle.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let t := ∑ x,d x^2
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬ G.Colorable 4 →
  11240*t + 931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n) →
  (¬ ∃ c : V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x) →
  (∀ x y,¬ A x y→2*(N x∪N y).ncard<n) →
  10*n*e<6*t + n^3 →
  3*n*t + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n) →
  A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u →
  (∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n →
  3*n^2<500*E R→250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬ A x y∧¬ A x z∧¬ A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (∃ a b c t,a ≠ c∧b ≠ t∧A a b∧A b c∧A c t∧A t a) →
  (let q := E (N u∪N v)
  n^2*d v<25*q*(n-2*d u)∧n^2*d u<25*q*(n-2*d v)) →
  ∀ f : Fin 5→R,let a i := (f i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  let B := G.induce (R \ Set.range a)
  (∀ z,∀ w:B.Walk z z,w.length≠5)→
  ∀ g:Fin 7→↥(R \ Set.range a),let b i := (g i).1
  Function.Injective g→(∀ i j,B.Adj (g i) (g j)↔i+1=j∨j+1=i)→
  (∀ x i,B.Adj x (g i)→¬B.Adj x (g (i+3)))→
  (∀ x y i,B.Adj x y→B.Adj x (g i)→¬B.Adj y (g (i+2)))→
  (∀ x,∃ i,∀ j,B.Adj x (g j)→j=i∨j=i+2)→
  (∀ i j,¬A (a i) (b j))→
  (∀ S:Set V,n≤2*S.ncard+1→n^2/50<E S)→
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0)→False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let t := ∑ x,d x^2
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬ G.Colorable 4 →
  11240*t + 931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n) →
  (¬ ∃ c : V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x) →
  (∀ x y,¬ A x y→2*(N x∪N y).ncard<n) →
  10*n*e<6*t + n^3 →
  3*n*t + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n) →
  A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u →
  (∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n →
  3*n^2<500*E R→250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬ A x y∧¬ A x z∧¬ A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (∃ a b c t,a ≠ c∧b ≠ t∧A a b∧A b c∧A c t∧A t a) →
  (let q := E (N u∪N v)
  n^2*d v<25*q*(n-2*d u)∧n^2*d u<25*q*(n-2*d v)) →
  ∀ f : Fin 5→R,let a i := (f i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  let B := G.induce (R \ Set.range a)
  (∀ z,∀ w:B.Walk z z,w.length≠5)→
  ∀ g:Fin 7→↥(R \ Set.range a),let b i := (g i).1
  Function.Injective g→(∀ i j,B.Adj (g i) (g j)↔i+1=j∨j+1=i)→
  (∀ x i,B.Adj x (g i)→¬B.Adj x (g (i+3)))→
  (∀ x y i,B.Adj x y→B.Adj x (g i)→¬B.Adj y (g (i+2)))→
  (∀ x,∃ i,∀ j,B.Adj x (g j)→j=i∨j=i+2)→
  (∃ i j,A (a i) (b j))→
  (∀ S:Set V,n≤2*S.ncard+1→n^2/50<E S)→
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f a hf hadj hsingle hatt hsum hcycle hcap hdiag hgap B
    hNoFive hSeven hInt _ _ _
  classical
  obtain ⟨g, hg, hcycle7⟩ := hSeven
  have step (i : Fin 7) : B.Adj (g i) (g (i+1)) :=
    (hcycle7 i (i+1)).2 (Or.inl rfl)
  have step2 (i : Fin 7) : B.Adj (g (i+1)) (g (i+2)) := by
    simpa only [add_assoc, show (1 : Fin 7)+1=2 by decide] using step (i+1)
  have step3 (i : Fin 7) : B.Adj (g (i+2)) (g (i+3)) := by
    simpa only [add_assoc, show (2 : Fin 7)+1=3 by decide] using step (i+2)
  have hcommon (x) (i : Fin 7) (h₀ : B.Adj x (g i)) (h₃ : B.Adj x (g (i+3))) :
      False := by
    let w : B.Walk x x := .cons h₀ (.cons (step i) (.cons (step2 i)
      (.cons (step3 i) (.cons h₃.symm .nil))))
    exact hNoFive x w (by simp [w])
  have hpath (x y) (i : Fin 7) (hxy : B.Adj x y) (h₀ : B.Adj x (g i))
      (h₂' : B.Adj y (g (i+2))) : False := by
    let w : B.Walk x x := .cons hxy (.cons h₂' (.cons (step2 i).symm
      (.cons (step i).symm (.cons h₀.symm .nil))))
    exact hNoFive x w (by simp [w])
  have offsets : ∀ i j : Fin 7, j=i ∨ j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 ∨
      j=i+3 ∨ i=j+3 := by decide
  have opposite : ∀ i j : Fin 7, i=j+2 → j=(i+2)+3 := by decide
  have close (x) (i j : Fin 7) (hi : B.Adj x (g i)) (hj : B.Adj x (g j)) :
      j=i ∨ j=i+2 ∨ i=j+2 := by
    rcases offsets i j with h | h | h | h | h | h | h
    · exact Or.inl h
    · subst j
      exact (not_adj_of_cliqueFree_three hTF hi (step i) hj).elim
    · subst i
      exact (not_adj_of_cliqueFree_three hTF hj (step j) hi).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst j
      exact (hcommon x i hi hj).elim
    · subst i
      exact (hcommon x j hj hi).elim
  have shift : ∀ i : Fin 7, i=(i-2)+2 := by decide
  have hshape (x) : ∃ i, ∀ j, B.Adj x (g j) → j=i ∨ j=i+2 := by
    by_cases h : ∃ k, B.Adj x (g k)
    · obtain ⟨k, hk⟩ := h
      by_cases hp : B.Adj x (g (k+2))
      · refine ⟨k, ?_⟩
        intro j hj
        rcases close x k j hk hj with he | he | he
        · exact Or.inl he
        · exact Or.inr he
        · exact (hcommon x (k+2) hp ((opposite k j he) ▸ hj)).elim
      · refine ⟨k-2, ?_⟩
        intro j hj
        rcases close x k j hk hj with he | he | he
        · exact Or.inr (he.trans (shift k))
        · exact (hp (he ▸ hj)).elim
        · exact Or.inl (add_right_cancel (he.symm.trans (shift k)))
    · exact ⟨0, fun j hj => (h ⟨j,hj⟩).elim⟩
  have hweight (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : (↑(n/2) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25*∑ x,∑ y,if A x y then w x*w y else 0 := by
    by_contra! hle
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G w hw hm hle
    have hs := hInt S hS
    change 50 * E S ≤ n^2 at hE
    omega
  by_cases hc : ∃ i j, A (a i) (g j).1
  · exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj hsingle
      hatt hsum hcycle hcap hdiag hgap hNoFive g hg hcycle7 hcommon hpath hshape hc hInt hweight
  · exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj hsingle
      hatt hsum hcycle hcap hdiag hgap hNoFive g hg hcycle7 hcommon hpath hshape
      (fun i j he => hc ⟨i,j,he⟩) hInt hweight

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
