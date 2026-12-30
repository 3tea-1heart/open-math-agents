import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Extract a second disjoint five-cycle and use both cycles for the fractional
cut weights. Separate the cases by whether an edge joins the two cycles.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
  (fractional_sparse_half not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

private lemma cycle_injective {V : Type} {G : SimpleGraph V} (hTF : G.CliqueFree 3)
    (b : Fin 5 → V) (h : ∀ i, G.Adj (b i) (b (i+1))) : Function.Injective b := by
  have hn i : b i ≠ b (i+1) := (h i).ne
  have h₃ i : b i ≠ b (i+1+1+1) := by
    intro he
    have hh := h (i+1+1)
    rw [← he] at hh
    exact not_adj_of_cliqueFree_three hTF (h i) (h (i+1)) hh.symm
  intro i j e
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact (hn _ e).elim | exact (hn _ e.symm).elim |
    exact (h₃ _ e).elim | exact (h₃ _ e.symm).elim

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
  ∀ f g : Fin 5→R,let a i := (f i).1
  let b i := (g i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  Function.Injective g→(∀ i,A (b i) (b (i+1)))→(∀ i j,a i≠b j)→
  (∀ i j,¬ A (a i) (b j))→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let s := Sum.elim a b
  let p x := (c x,fun i => (decide (x=s i),decide (A x (s i))))
  (∀ w : (Fin 5 × ((Fin 5 ⊕ Fin 5)→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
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
  ∀ f g : Fin 5→R,let a i := (f i).1
  let b i := (g i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  Function.Injective g→(∀ i,A (b i) (b (i+1)))→(∀ i j,a i≠b j)→
  (∃ i j,A (a i) (b j))→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let s := Sum.elim a b
  let p x := (c x,fun i => (decide (x=s i),decide (A x (s i))))
  (∀ w : (Fin 5 × ((Fin 5 ⊕ Fin 5)→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f a hf hadj hsingle hatt hsum hcycle hcap hdiag hgap B hFive hInt c p hcut
  classical
  obtain ⟨z, w, hw⟩ : ∃ z, ∃ w : B.Walk z z, w.length = 5 := hFive
  let x (i : ℕ) := w.getVert i
  let g (i : Fin 5) : R := ⟨(x i).val, (x i).property.1⟩
  let b (i : Fin 5) : V := (g i).val
  have hstep (i : ℕ) (hi : i < 5) : G.Adj (x i).val (x (i+1)).val :=
    w.adj_getVert_succ (by omega)
  have hlast : x 5 = x 0 := by
    calc
      x 5 = z := by simpa only [x, hw] using w.getVert_length
      _ = x 0 := w.getVert_zero.symm
  have hb (i : Fin 5) : A (b i) (b (i+1)) := by
    fin_cases i
    · exact hstep 0 (by decide)
    · exact hstep 1 (by decide)
    · exact hstep 2 (by decide)
    · exact hstep 3 (by decide)
    · have h := hstep 4 (by decide)
      change G.Adj (x 4).val (x 5).val at h
      rw [hlast] at h
      exact h
  have hginj : Function.Injective g := fun _ _ he =>
    cycle_injective hTF b hb (congrArg Subtype.val he)
  have hdis (i j : Fin 5) : a i ≠ b j := by
    intro he
    exact (x j).property.2 ⟨i, he⟩
  let s := Sum.elim a b
  let q x := (c x, fun i => (decide (x = s i), decide (A x (s i))))
  have hweights (w : (Fin 5 × ((Fin 5 ⊕ Fin 5) → Bool × Bool)) → ℚ)
      (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hm : (↑(n/2) : ℚ) ≤ ∑ x, w (q x)) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if A x y then w (q x) * w (q y) else 0 := by
    by_contra! hle
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G (fun x => w (q x))
      (fun x => hw _) hm hle
    have hs := hInt S hS
    change 50 * E S ≤ n^2 at hE
    omega
  by_cases hcross : ∃ i j, A (a i) (b j)
  · exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f g hf hadj hsingle
      hatt hsum hcycle hcap hdiag hgap hginj hb hdis hcross hInt hweights
  · exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f g hf hadj hsingle
      hatt hsum hcycle hcap hdiag hgap hginj hb hdis
      (fun i j he => hcross ⟨i, j, he⟩) hInt hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
