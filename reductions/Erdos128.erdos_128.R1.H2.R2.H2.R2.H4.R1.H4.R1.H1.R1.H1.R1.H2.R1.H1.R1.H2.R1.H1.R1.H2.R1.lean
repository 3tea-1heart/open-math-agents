import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
Split on a closed walk of length seven in the remainder. If one exists,
its vertices form an induced seven-cycle. Otherwise every odd closed walk
in the remainder has length at least nine.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

private theorem inducedSeven {X : Type} {B : SimpleGraph X} {z : X} (w : B.Walk z z)
    (hw : w.length = 7)
    (hshort : ∀ x, ∀ q : B.Walk x x, Odd q.length → 7 ≤ q.length) :
    ∃ g : Fin 7 → X, Function.Injective g ∧
      ∀ i j, B.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i := by
  let g (i : Fin 7) := w.getVert i.val
  have hg (i : Fin 7) : B.Adj (g i) (g (i + 1)) := by
    have h := w.adj_getVert_succ (i := i.val) (by omega)
    by_cases hi : (i : ℕ) + 1 < 7
    · simpa [g, Fin.val_add, Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = w.length := by omega
      have hz : w.getVert (i.val + 1) = w.getVert 0 := by
        rw [he, w.getVert_length, w.getVert_zero]
      have hz' : (i + 1 : Fin 7).val = 0 := by
        rw [Fin.val_add]
        change (i.val + 1) % 7 = 0
        rw [show i.val + 1 = 7 by omega]
      simpa [g, hz', hz] using h
  have steps (i : Fin 7) (k : ℕ) :
      ∃ p : B.Walk (g i) (g (i + Fin.ofNat 7 k)), p.length = k := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      have h : B.Adj (g (i + Fin.ofNat 7 k)) (g (i + Fin.ofNat 7 (k + 1))) := by
        have hk : Fin.ofNat 7 (k + 1) = Fin.ofNat 7 k + 1 := by
          apply Fin.ext
          simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
          omega
        rw [hk, ← add_assoc]
        exact hg _
      exact ⟨p.concat h, by simp [hp]⟩
  have hne (i : Fin 7) (k : ℕ) (hk : Odd k) (hlt : k < 7) :
      g (i + Fin.ofNat 7 k) ≠ g i := by
    intro he
    obtain ⟨p, hp⟩ := steps i k
    have hlength : (p.copy rfl he).length = k := by simpa using hp
    have h := hshort (g i) (p.copy rfl he) (by rwa [hlength])
    omega
  have hno (i : Fin 7) (k : ℕ) (hk : Odd (k + 1)) (hlt : k + 1 < 7) :
      ¬ B.Adj (g i) (g (i + Fin.ofNat 7 k)) := by
    intro he
    obtain ⟨p, hp⟩ := steps i k
    have hlength : (p.concat he.symm).length = k + 1 := by simp [hp]
    have h := hshort (g i) (p.concat he.symm) (by rwa [hlength])
    omega
  have hd : ∀ i j : Fin 7, i = j ∨
      (∃ k : Fin 3, j = i + Fin.ofNat 7 (2 * k.val + 1)) ∨
      (∃ k : Fin 3, i = j + Fin.ofNat 7 (2 * k.val + 1)) := by decide
  have hc : ∀ i j : Fin 7, ¬ (i + 1 = j ∨ j + 1 = i) → i = j ∨
      (∃ k : Fin 2, j = i + Fin.ofNat 7 (2 * (k.val + 1))) ∨
      (∃ k : Fin 2, i = j + Fin.ofNat 7 (2 * (k.val + 1))) := by decide
  have hOddShift (i : Fin 7) (k : Fin 3) :
      g (i + Fin.ofNat 7 (2 * k.val + 1)) ≠ g i :=
    hne i _ ⟨k.val, by omega⟩ (by have := k.isLt; omega)
  have hEvenShift (i : Fin 7) (k : Fin 2) :
      ¬ B.Adj (g i) (g (i + Fin.ofNat 7 (2 * (k.val + 1)))) :=
    hno i _ ⟨k.val + 1, by omega⟩ (by have := k.isLt; omega)
  refine ⟨g, ?_, ?_⟩
  · intro i j he
    rcases hd i j with hij | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hij
    · exact (hOddShift i k he.symm).elim
    · exact (hOddShift j k he).elim
  · intro i j
    constructor
    · intro ha
      by_contra hn
      rcases hc i j hn with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact B.irrefl ha
      · exact hEvenShift i k ha
      · exact hEvenShift j k ha.symm
    · rintro (rfl | h)
      · exact hg i
      · exact h ▸ (hg j).symm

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
  (∃ g:Fin 7→↥(R \ Set.range a),Function.Injective g∧
    ∀ i j,B.Adj (g i) (g j)↔i+1=j∨j+1=i)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=a i),decide (A x (a i))))
  (∀ w : (Fin 5 × (Fin 5→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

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
  (∀ z,∀ w:B.Walk z z,Odd w.length→9≤w.length)→
  (∃ z,∃ w:B.Walk z z,Odd w.length)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=a i),decide (A x (a i))))
  (∀ w : (Fin 5 × (Fin 5→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f a hf hadj hsingle hatt hsum hcycle hcap hdiag hgap B
    hNoFive hOdd hInt c p hcut
  classical
  have hshort (z) (w : B.Walk z z) (hw : Odd w.length) : 7 ≤ w.length := by
    have hOne : w.length ≠ 1 := fun h =>
      B.irrefl (SimpleGraph.Walk.adj_of_length_eq_one (p := w) h)
    have hThree : w.length ≠ 3 := by
      intro h
      have h01 : G.Adj (w.getVert 0).val (w.getVert 1).val :=
        w.adj_getVert_succ (i := 0) (by omega)
      have h12 : G.Adj (w.getVert 1).val (w.getVert 2).val :=
        w.adj_getVert_succ (i := 1) (by omega)
      have h23 : G.Adj (w.getVert 2).val (w.getVert 3).val :=
        w.adj_getVert_succ (i := 2) (by omega)
      have hz : w.getVert 3 = w.getVert 0 := by
        calc
          w.getVert 3 = z := by simpa only [h] using w.getVert_length
          _ = w.getVert 0 := w.getVert_zero.symm
      rw [hz] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    have hFive := hNoFive z w
    obtain ⟨k, hk⟩ := hw
    omega
  by_cases hSeven : ∃ z, ∃ w : B.Walk z z, w.length = 7
  · obtain ⟨z, w, hw⟩ := hSeven
    exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hsum hcycle hcap hdiag hgap hNoFive (inducedSeven w hw hshort) hInt hcut
  · have hlong (z) (w : B.Walk z z) (hw : Odd w.length) : 9 ≤ w.length := by
      have hge := hshort z w hw
      have hne : w.length ≠ 7 := fun he => hSeven ⟨z, w, he⟩
      obtain ⟨k, hk⟩ := hw
      omega
    obtain ⟨z, w, hw, _⟩ := hOdd
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hsum hcycle hcap hdiag hgap hlong ⟨z, w, hw⟩ hInt hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
