import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Take one full color class and a uniform fraction of a second color class. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (A : Fin 3 × Fin 3 → ℕ) (p : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℕ)
    (C : Fin 3 → ℕ),
    let b (j : Fin 3) := univ.filter fun i : Fin 3 × Fin 3 => i.1 = j
    let a (T : Finset (Fin 3 × Fin 3)) := ∑ i ∈ T, A i
    let w T R := ∑ j ∈ R, ∑ i ∈ T, (p i j + p j i)
    (∀ j, a (b j) = C j) → (∑ j, C j) = n → (∀ j, 5 * C j < 2 * n) →
    (∀ i j, i.1 = j.1 → p i j = 0) →
    (∀ T R r, Disjoint T R → (∀ i ∈ R, ∀ j ∈ R, p i j = 0) →
      0 < a R → r ≤ a R → a T + r = n / 2 →
      a R * n^2 < 25 * (a R * (∑ i ∈ T, ∑ j ∈ T, p i j) + r * w T R)) →
    ∀ i j, i ≠ j → C j * n^2 < 25 * ((n / 2 - C i) * w (b i) (b j))

def H2 : Prop :=
  ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
  (c:G.Coloring (Fin 3)) (u v:V),
  let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard
  let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:=({x | c x=i}:Set V).ncard
  let k:=n/2+1
  let S (i:Fin 3×Fin 3):=
    univ.filter fun x=>c x=i.1∧(if G.Adj u x then 0 else if G.Adj v x then 1 else 2)=i.2
  let A i:=#(S i);let a (T:Finset _):=∑ i∈T,A i
  let p i j:=∑ z∈S j,#((S i).filter fun x=>G.Adj x z)
  let b j:=univ.filter fun i:Fin 3×Fin 3=>i.1=j
  let w T R:=∑ j∈R,∑ i∈T,(p i j+p j i)
  let t (T:Finset V):=∑ x∈T,d x;let L:=23*n/200+1
  let U (i:Fin 3×Fin 3):=
    if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (d u+d v-L)
  G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→
  C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→
  (∀ I:Set V,G.IsIndepSet I→5*I.ncard<2*n)→
  (¬ ∃ f:V→Fin 5,∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x)→
  (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→
  (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
  (∀ x y,G.Adj x y→n≤2*(d x+d y))→
  n*e≤2*(∑ x,d x^2)→10*n*e<6*(∑ x,d x^2)+n^3→
  3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
  11240*(∑ x,d x^2)+931*n^3<14163*n*e→
  (∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x))→
  G.Adj u v→c u=0→c v=2→500*(d u+d v)<361*n→
  (∀ x y,G.Adj x y→d x+d y≤d u+d v)→
  1000*E (Set.univ\(N u∪N v))<43*n^2→
  (∃ a b z,¬G.Adj a b∧¬G.Adj a z∧¬G.Adj b z ∧n≤2*(N a∪N b∪N z).ncard)→
  (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a)→
  (∀ i j,
    let a:=A i;let b:=A j;let p₀:=p j i;let q:=#(S i∩S j)+p₀;
    let W i j:=min (U i*p j i) (A j*t (S i)-L*(A i*A j-p j i))
    a*b*k+n*q+b*t (S i)+a*t (S j)≤n*(a*b)+q*k+t (S i∩S j)+W i j+W j i+
      (∑ l,min (A l*(a*b-p₀)) (min (b*p i l) (a*p j l))))→
  (∀ i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l))→
  (∀ T R r,Disjoint T R→(∀ i∈R,∀ j∈R,p i j=0)→0<a R → r≤a R → a T+r=n/2→
  a R*n^2<25*(a R*(∑ i∈T,∑ j∈T,p i j)+r*w T R))→
  (∀ i j,i≠j→C j*n^2<25*((n/2-C i)*w (b i) (b j)))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound htriangle hcut
  refine h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound htriangle hcut ?_
  let B := Fin 3 × Fin 3
  let tag (x : V) : B := (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
  let S (i : B) : Finset V := univ.filter fun x => c x = i.1 ∧ (tag x).2 = i.2
  let A (i : B) := #(S i)
  let p (i j : B) := ∑ z ∈ S j, #((S i).filter fun x => G.Adj x z)
  let C (j : Fin 3) := ({x | c x = j} : Set V).ncard
  let T (j : Fin 3) : Finset V := univ.filter fun x => c x = j
  let F (j : Fin 3) : Finset B := univ.filter fun i => i.1 = j
  have hT (j : Fin 3) : #(T j) = C j := by
    have hset : (↑(T j) : Set V) = {x | c x = j} := by ext x; simp [T]
    rw [← Set.ncard_coe_finset, hset]
  have hA (j : Fin 3) : (∑ i ∈ F j, A i) = C j := by
    rw [← hT j]
    have hmaps : ∀ x ∈ T j, tag x ∈ F j := by simp [T, F, tag]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro i hi
    have hcolor : i.1 = j := by simpa [F] using hi
    apply congrArg Finset.card
    ext x
    simp [T, S, tag, ← hcolor]
    intro hc
    exact ⟨fun ht => Prod.ext hc ht, fun ht => congrArg Prod.snd ht⟩
  have hC : (∑ j, C j) = Fintype.card V := by
    calc
      (∑ j, C j) = ∑ j, #(T j) :=
        Finset.sum_congr rfl fun j _ => (hT j).symm
      _ = Fintype.card V := by
        simpa only [T, Finset.card_univ] using
          (Finset.card_eq_sum_card_fiberwise
            (f := fun x : V => c x) (s := univ) (t := univ) (by simp)).symm
  have hsmall (j : Fin 3) : 5 * C j < 2 * Fintype.card V := by
    apply hα
    intro x hx y hy _ hxy
    exact c.valid hxy (hx.trans hy.symm)
  have hp (i j : B) (hij : i.1 = j.1) : p i j = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxs, hAdj⟩ := Finset.mem_filter.mp hx
    have hxc := (Finset.mem_filter.mp hxs).2.1
    have hzc := (Finset.mem_filter.mp hz).2.1
    exact c.valid hAdj (hxc.trans (hij.trans hzc.symm))
  exact h1 (Fintype.card V) A p C hA hC hsmall hp hcut


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
