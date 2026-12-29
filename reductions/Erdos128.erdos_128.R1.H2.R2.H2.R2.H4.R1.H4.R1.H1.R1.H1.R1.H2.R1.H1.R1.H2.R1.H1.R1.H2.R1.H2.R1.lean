import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Split off the case of an induced nine-cycle in the remainder. Each vertex's
neighbors on this cycle lie in two positions at distance two. Edges in the
remainder also exclude short paths between certain positions of the cycle.
The other branch has odd girth at least eleven.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
  (∀ z,∀ w:B.Walk z z,Odd w.length→9≤w.length)→
  ∀ g:Fin 9→↥(R \ Set.range a),Function.Injective g→
  (∀ i j,B.Adj (g i) (g j)↔i+1=j∨j+1=i)→
  (∀ x,∃ i,∀ j,B.Adj x (g j)→j=i∨j=i+2)→
  (∀ x y i (k:Fin 3),B.Adj x y→B.Adj x (g i)→
    ¬B.Adj y (g (i+Fin.ofNat 9 (2*k.val))))→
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
  (∀ z,∀ w:B.Walk z z,Odd w.length→11≤w.length)→
  (∃ z,∃ w:B.Walk z z,Odd w.length)→
  (∀ S:Set V,n≤2*S.ncard+1→n^2/50<E S)→
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0)→False

section

private theorem inducedNine {X : Type} {B : SimpleGraph X} {z : X} (w : B.Walk z z)
    (hw : w.length = 9)
    (hshort : ∀ x, ∀ q : B.Walk x x, Odd q.length → 9 ≤ q.length) :
    ∃ g : Fin 9 → X, Function.Injective g ∧
      ∀ i j, B.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i := by
  let g (i : Fin 9) := w.getVert i.val
  have hg (i : Fin 9) : B.Adj (g i) (g (i + 1)) := by
    have h := w.adj_getVert_succ (i := i.val) (by omega)
    by_cases hi : (i : ℕ) + 1 < 9
    · simpa [g, Fin.val_add, Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = w.length := by omega
      have hz : w.getVert (i.val + 1) = w.getVert 0 := by
        rw [he, w.getVert_length, w.getVert_zero]
      have hz' : (i + 1 : Fin 9).val = 0 := by
        rw [Fin.val_add]
        change (i.val + 1) % 9 = 0
        rw [show i.val + 1 = 9 by omega]
      simpa [g, hz', hz] using h
  have steps (i : Fin 9) (k : ℕ) :
      ∃ p : B.Walk (g i) (g (i + Fin.ofNat 9 k)), p.length = k := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      have h : B.Adj (g (i + Fin.ofNat 9 k)) (g (i + Fin.ofNat 9 (k + 1))) := by
        have hk : Fin.ofNat 9 (k + 1) = Fin.ofNat 9 k + 1 := by
          apply Fin.ext
          simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
          omega
        rw [hk, ← add_assoc]
        exact hg _
      exact ⟨p.concat h, by simp [hp]⟩
  have hne (i : Fin 9) (k : ℕ) (hk : Odd k) (hlt : k < 9) :
      g (i + Fin.ofNat 9 k) ≠ g i := by
    intro he
    obtain ⟨p, hp⟩ := steps i k
    have hlength : (p.copy rfl he).length = k := by simpa using hp
    have h := hshort (g i) (p.copy rfl he) (by rwa [hlength])
    omega
  have hno (i : Fin 9) (k : ℕ) (hk : Odd (k + 1)) (hlt : k + 1 < 9) :
      ¬ B.Adj (g i) (g (i + Fin.ofNat 9 k)) := by
    intro he
    obtain ⟨p, hp⟩ := steps i k
    have hlength : (p.concat he.symm).length = k + 1 := by simp [hp]
    have h := hshort (g i) (p.concat he.symm) (by rwa [hlength])
    omega
  have hd : ∀ i j : Fin 9, i = j ∨
      (∃ k : Fin 4, j = i + Fin.ofNat 9 (2 * k.val + 1)) ∨
      (∃ k : Fin 4, i = j + Fin.ofNat 9 (2 * k.val + 1)) := by decide
  have hc : ∀ i j : Fin 9, ¬ (i + 1 = j ∨ j + 1 = i) → i = j ∨
      (∃ k : Fin 3, j = i + Fin.ofNat 9 (2 * (k.val + 1))) ∨
      (∃ k : Fin 3, i = j + Fin.ofNat 9 (2 * (k.val + 1))) := by decide
  have hOddShift (i : Fin 9) (k : Fin 4) :
      g (i + Fin.ofNat 9 (2 * k.val + 1)) ≠ g i :=
    hne i _ ⟨k.val, by omega⟩ (by have := k.isLt; omega)
  have hEvenShift (i : Fin 9) (k : Fin 3) :
      ¬ B.Adj (g i) (g (i + Fin.ofNat 9 (2 * (k.val + 1)))) :=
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

private theorem nineAttachments {X : Type} {B : SimpleGraph X} (g : Fin 9 → X)
    (step : ∀ i, B.Adj (g i) (g (i+1)))
    (hshort : ∀ z, ∀ w : B.Walk z z, Odd w.length → 9 ≤ w.length) :
    (∀ x, ∃ i, ∀ j, B.Adj x (g j) → j=i ∨ j=i+2) ∧
    (∀ x y i (k : Fin 3), B.Adj x y → B.Adj x (g i) →
      ¬ B.Adj y (g (i+Fin.ofNat 9 (2*k.val)))) := by
  have steps (i : Fin 9) (k : ℕ) :
      ∃ p : B.Walk (g i) (g (i+Fin.ofNat 9 k)), p.length = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      have hk : Fin.ofNat 9 (k+1) = Fin.ofNat 9 k+1 := by
        apply Fin.ext
        simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
        omega
      rw [hk, ← add_assoc]
      exact ⟨p.concat (step _), by simp [hp]⟩
  have common (x : X) (i : Fin 9) (k : Fin 3) (hi : B.Adj x (g i))
      (hj : B.Adj x (g (i+Fin.ofNat 9 (2*k.val+1)))) : False := by
    obtain ⟨p, hp⟩ := steps i (2*k.val+1)
    let q : B.Walk x x := .cons hi (p.concat hj.symm)
    have hq : q.length = 2*k.val+3 := by simp [q, hp]
    have h := hshort x q (by rw [hq]; exact ⟨k.val+1, by omega⟩)
    omega
  have near (x : X) (i j : Fin 9) (hi : B.Adj x (g i)) (hj : B.Adj x (g j)) :
      j=i ∨ j=i+2 ∨ i=j+2 := by
    have offsets : ∀ i j : Fin 9, j=i ∨ j=i+2 ∨ i=j+2 ∨
        (∃ k : Fin 3, j=i+Fin.ofNat 9 (2*k.val+1)) ∨
        (∃ k : Fin 3, i=j+Fin.ofNat 9 (2*k.val+1)) := by decide
    rcases offsets i j with h | h | h | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (common x i k hi hj).elim
    · exact (common x j k hj hi).elim
  constructor
  · intro x
    by_cases h : ∃ i, B.Adj x (g i)
    · obtain ⟨i, hi⟩ := h
      by_cases hplus : B.Adj x (g (i+2))
      · refine ⟨i, ?_⟩
        intro j hj
        rcases near x i j hi hj with he | he | he
        · exact Or.inl he
        · exact Or.inr he
        · have opposite : ∀ i j : Fin 9, i=j+2 →
              j=(i+2)+Fin.ofNat 9 (2*(2 : Fin 3).val+1) := by decide
          exact (common x (i+2) 2 hplus ((opposite i j he) ▸ hj)).elim
      · have offset : ∀ i : Fin 9, i=(i-2)+2 := by decide
        refine ⟨i-2, ?_⟩
        intro j hj
        rcases near x i j hi hj with he | he | he
        · exact Or.inr (he.trans (offset i))
        · exact (hplus (he ▸ hj)).elim
        · exact Or.inl (add_right_cancel (he.symm.trans (offset i)))
    · exact ⟨0, fun j hj => (h ⟨j,hj⟩).elim⟩
  · intro x y i k hxy hi hj
    obtain ⟨p, hp⟩ := steps i (2*k.val)
    let q : B.Walk x x := .cons hxy (.cons hj (p.reverse.concat hi.symm))
    have hq : q.length = 2*k.val+3 := by simp [q, hp]
    have h := hshort x q (by rw [hq]; exact ⟨k.val+1, by omega⟩)
    omega

end

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f a hf hadj hsingle hatt hsum hcycle hcap hdiag hgap B
    hshort hOdd hInt _ _ _
  classical
  have hweight (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : (↑(n/2) : ℚ) ≤ ∑ x, w x) : (n : ℚ)^2 <
        25*∑ x,∑ y,if A x y then w x*w y else 0 := by
    by_contra! hle
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G w hw hm hle
    have hs := hInt S hS
    change 50 * E S ≤ n^2 at hE
    omega
  by_cases hNine : ∃ z, ∃ w : B.Walk z z, w.length = 9
  · obtain ⟨z, w, hw⟩ := hNine
    obtain ⟨g, hg, hcycle9⟩ := inducedNine w hw hshort
    have step (i : Fin 9) : B.Adj (g i) (g (i+1)) :=
      (hcycle9 i (i+1)).2 (Or.inl rfl)
    obtain ⟨hshape, hpath⟩ := nineAttachments g step hshort
    exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hsum hcycle hcap hdiag hgap hshort g hg hcycle9 hshape hpath hInt hweight
  · have hlong (z) (w : B.Walk z z) (hw : Odd w.length) : 11 ≤ w.length := by
      have hge := hshort z w hw
      have hne : w.length ≠ 9 := fun he => hNine ⟨z, w, he⟩
      obtain ⟨k, hk⟩ := hw
      omega
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hsum hcycle hcap hdiag hgap hlong hOdd hInt hweight

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
