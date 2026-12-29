import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3
-- Credit: @ThatServerGuy

/-!
Label the link and transfer the two finite cases to the common triangle and its two extensions.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ n : ℕ,
let V:=Fin n
∀ (J W:SimpleGraph V) (D:Finset (Finset V)) (x:V),
let A:=J.Adj
let E:=W.Adj
let P:=fun v=>univ.filter (A v)
let q:=fun v=> (P v).card
W≤J → W.CliqueFree 3 → J.CliqueFree 5 →
(∀ t∈D,J.IsBigMaximalClique t) →
(∀ v u,A v u→2≤((P v).filter (A u)).card) →
(∀ y,A x y→((P x).filter (A y)).card+3≤ q x) →
(∀ y,A x y→ ∃ a b,A x a ∧ A y a ∧ A x b ∧ A y b ∧ a≠b ∧ ¬A a b) →
(∀ C:Finset V,x∈C→C.card≤2→ ∀ K:SimpleGraph V,K≤J→K.CliqueFree 3→
 (∀ i∉C,∀ j∉C,E i j→K.Adj i j)→
 ∃ T∈D,(T∩C).Nonempty ∧ ∀ i∈T,∀ j∈T,¬K.Adj i j) →
(∀ y,A x y→8≤ q y) →
(∀ v a b c t,A x v→
 let B:=((P v).erase x).filter (A x)
 let i:=fun L:Finset V=> ∀ j∈L,∀ k∈L,¬E j k
 let M:=(D.filter fun T=>x∈T ∧ v∉T ∧ i (T.erase x)).image fun T=>T.erase x
 let p:=fun Y=> ∃ L,L⊆(P x).erase v ∧ i L ∧ (∀ T∈M,(T∩L).Nonempty) ∧ L∩B=Y
 ((B={a,b,t} ∧ c=a) ∨ (B={a,b,c,t} ∧ c∉({a,b,t}:Finset V)))→
 A a b→(A a c→E a c)→(c≠a→ ¬A b c)→(∀ z∈B,¬A t z)→
 p {a}→(c=a→p {b})→(c≠a→p {b,c})→(c≠a→ ¬A a c→p {a,t})→False) →
∀ d:ℕ,
let L:=Fin d
let F:=Finset L
∀ e:L→V,Function.Injective e→univ.image e=P x→(d=8 ∨ d=9)→
let H:=J.comap e
let R:=W.comap e
let h:=H.Adj
let r:=R.Adj
let N:=fun v=>univ.filter (h v)
let I:=fun S:F=> ∀ a∈S,∀ b∈S,¬r a b
let U:=fun T:F=>2≤T.card ∧ H.IsClique ↑T ∧ (∀ a,∃ b∈T,¬h a b) ∧ I T
R≤H ∧ R.CliqueFree 3 ∧ H.CliqueFree 4 ∧
(∀ v,2≤(N v).card) ∧ (∀ v,(N v).card+3≤d) ∧
(∀ v,∃ a b,h v a ∧ h v b ∧ a≠b ∧ ¬h a b) ∧
(∀ S:F,I S→ ∃ T,U T ∧ Disjoint S T) ∧
∀ v a b c t:L,
 let B:=N v
 let p:=fun Y=> ∃ S:F,v∉S ∧ I S ∧ (∀ T,U T→v∉T→(S∩T).Nonempty) ∧ S∩B=Y
 ((B={a,b,t} ∧ c=a) ∨ (B={a,b,c,t} ∧ B.card=4 ∧ c≠a)) →
 h a b → (c≠a→ ¬h b c) → ¬h a t → ¬h b t → ¬h c t →
 ((h a c→ r a c) → p {a} → (c=a→p {b}) → (c≠a→p {b,c}) →
   (c≠a→ ¬h a c→p {a,t}) → False) ∧
 (c≠a→ ¬9≤ q (e v)→h a c→p {b}→p {c}→False) ∧
 (c≠a→ ¬9≤ q (e v)→ ¬h a c→ ¬r a b→
   (∃ S⊆({a,c}:F),p S)→(∃ S⊆({b,c}:F),p S)→
   (∃ S⊆({a,b,c}:F),p S ∧ c∈S ∧ (a∈S ∨ b∈S))→False)

def H2 : Prop := ∀ n : ℕ,
let V:=Fin n
∀ J:SimpleGraph V,
let A:=J.Adj
let P:=fun v=>univ.filter (A v)
let q:=fun v=> (P v).card
let M:=fun v=> ∑ y∈P v,((P v).filter (A y)).card
(∀ x y,A x y→ ∃ a b,A x a ∧ A y a ∧ A x b ∧ A y b ∧ a≠b ∧ ¬A a b) →
(∀ x y,A x y→((P x).filter (A y)).card+3≤ q x) →
(∃ v,q v=8 ∧ 24<M v ∧ ∃ a b c,A v a ∧ A v b ∧ A v c ∧ A a b ∧ A a c ∧ A b c) →
J.CliqueFree 5 →
let book:=fun x y z a b=>
 A x y ∧ A x z ∧ A x a ∧ A x b ∧ A y z ∧ A y a ∧ A y b ∧ A z a ∧ A z b ∧ a≠b ∧ ¬A a b
(∀ x,
let L:=Fin 8
let F:=Finset L
∀ e:L→V,Function.Injective e→univ.image e=P x→
let H:=J.comap e
∃ R:SimpleGraph L,
let h:=H.Adj
let r:=R.Adj
let N:=fun v=>univ.filter (h v)
let I:=fun S:F=> ∀ a∈S,∀ b∈S,¬r a b
let U:=fun T:F=>2≤T.card ∧ H.IsClique ↑T ∧ (∀ a,∃ b∈T,¬h a b) ∧ I T
R≤H ∧ R.CliqueFree 3 ∧ H.CliqueFree 4 ∧
(∀ v,2≤(N v).card) ∧ (∀ v,(N v).card+3≤8) ∧
(∀ v,∃ a b,h v a ∧ h v b ∧ a≠b ∧ ¬h a b) ∧
(∀ S:F,I S→ ∃ T,U T ∧ Disjoint S T) ∧
∀ v a b c t:L,
 let B:=N v
 let p:=fun Y=> ∃ S:F,v∉S ∧ I S ∧ (∀ T,U T→v∉T→(S∩T).Nonempty) ∧ S∩B=Y
 ((B={a,b,t} ∧ c=a) ∨ (B={a,b,c,t} ∧ B.card=4 ∧ c≠a)) →
 h a b → (c≠a→ ¬h b c) → ¬h a t → ¬h b t → ¬h c t →
 ((h a c→ r a c) → p {a} → (c=a→p {b}) → (c≠a→p {b,c}) →
   (c≠a→ ¬h a c→p {a,t}) → False) ∧
 (c≠a→ ¬9≤ q (e v)→h a c→p {b}→p {c}→False) ∧
 (c≠a→ ¬9≤ q (e v)→ ¬h a c→ ¬r a b→
   (∃ S⊆({a,c}:F),p S)→(∃ S⊆({b,c}:F),p S)→
   (∃ S⊆({a,b,c}:F),p S ∧ c∈S ∧ (a∈S ∨ b∈S))→False)) →
(∃ x, q x = 8 ∧ ∃ y z a b, book x y z a b ∧
      ((P x).filter (A y)).card = 4 ∧ ((P x).filter (A z)).card = 4) ∧
  (∀ i j k a b, book i j k a b →
    ((P i).filter (A j)).card = 4 → q i = 8 →
    let U : Finset (Fin n) := {j,k,a,b}
    let W := P i \ U
    (∀ r ∈ U, (W.filter (A r)).card ≤ 1))

def H3 : Prop := ∀ n : ℕ,
let V:=Fin n
∀ J:SimpleGraph V,
let A:=J.Adj
let P:=fun v=>univ.filter (A v)
let q:=fun v=> (P v).card
let M:=fun v=> ∑ y∈P v,((P v).filter (A y)).card
(∀ x y,A x y→ ∃ a b,A x a ∧ A y a ∧ A x b ∧ A y b ∧ a≠b ∧ ¬A a b) →
(∀ x y,A x y→2≤((P x).filter (A y)).card) →
(∀ v,q v=9→M v+((P v).filter fun y=>9≤ q y).card≤27) →
let book:=fun x y z a b=>
 A x y ∧ A x z ∧ A x a ∧ A x b ∧ A y z ∧ A y a ∧ A y b ∧ A z a ∧ A z b ∧ a≠b ∧ ¬A a b
(∀ x,
let L:=Fin 9
let F:=Finset L
∀ e:L→V,Function.Injective e→univ.image e=P x→
let H:=J.comap e
∃ R:SimpleGraph L,
let h:=H.Adj
let r:=R.Adj
let N:=fun v=>univ.filter (h v)
let I:=fun S:F=> ∀ a∈S,∀ b∈S,¬r a b
let U:=fun T:F=>2≤T.card ∧ H.IsClique ↑T ∧ (∀ a,∃ b∈T,¬h a b) ∧ I T
R≤H ∧ R.CliqueFree 3 ∧ H.CliqueFree 4 ∧
(∀ v,2≤(N v).card) ∧ (∀ v,(N v).card+3≤9) ∧
(∀ v,∃ a b,h v a ∧ h v b ∧ a≠b ∧ ¬h a b) ∧
(∀ S:F,I S→ ∃ T,U T ∧ Disjoint S T) ∧
∀ v a b c t:L,
 let B:=N v
 let p:=fun Y=> ∃ S:F,v∉S ∧ I S ∧ (∀ T,U T→v∉T→(S∩T).Nonempty) ∧ S∩B=Y
 ((B={a,b,t} ∧ c=a) ∨ (B={a,b,c,t} ∧ B.card=4 ∧ c≠a)) →
 h a b → (c≠a→ ¬h b c) → ¬h a t → ¬h b t → ¬h c t →
 ((h a c→ r a c) → p {a} → (c=a→p {b}) → (c≠a→p {b,c}) →
   (c≠a→ ¬h a c→p {a,t}) → False) ∧
 (c≠a→ ¬9≤ q (e v)→h a c→p {b}→p {c}→False) ∧
 (c≠a→ ¬9≤ q (e v)→ ¬h a c→ ¬r a b→
   (∃ S⊆({a,c}:F),p S)→(∃ S⊆({b,c}:F),p S)→
   (∃ S⊆({a,b,c}:F),p S ∧ c∈S ∧ (a∈S ∨ b∈S))→False)) →
∀ i j k a b, book i j k a b →
    ((P i).filter (A j)).card = 4 → q i = 9 → q j = 8 →
    let U : Finset (Fin n) := {j,k,a,b}
    let W := P i \ U
    (∀ r ∈ U, (W.filter (A r)).card ≤ 1) ∧
    (∃ l : Fin n → Prop, ∀ u ∈ W, ∀ v ∈ W, A u v → (l u ↔ ¬ l v))

def H4 : Prop := ∀ (n : ℕ) (J : SimpleGraph (Fin n)),
  let V := Fin n
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let high := fun v => ((P v).filter fun x => 9 ≤ q x).card
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v) →
  (∀ v, q v ≤ 8 ∨ (q v = 9 ∧ M v + high v ≤ 27)) →
  (∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
      a ≠ b ∧ ¬ J.Adj a b) ∧
  (∀ x y, J.Adj x y → ((P x).filter (J.Adj y)).card + 3 ≤ q x) ∧
  (∃ v, q v = 8 ∧ 24 < M v ∧ ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧
     J.Adj a b ∧ J.Adj a c ∧ J.Adj b c) →
  J.CliqueFree 5 →
  let book := fun x y z a b =>
    J.Adj x y ∧ J.Adj x z ∧ J.Adj x a ∧ J.Adj x b ∧ J.Adj y z ∧ J.Adj y a ∧
    J.Adj y b ∧ J.Adj z a ∧ J.Adj z b ∧ a ≠ b ∧ ¬ J.Adj a b
  (∃ x, q x = 8 ∧ ∃ y z a b, book x y z a b ∧
      ((P x).filter (J.Adj y)).card = 4 ∧ ((P x).filter (J.Adj z)).card = 4) →
  (∀ i j k a b, book i j k a b →
    ((P i).filter (J.Adj j)).card = 4 → (q i = 9 → q j = 8) →
    let U : Finset (Fin n) := {j,k,a,b}
    let W := P i \ U
    (∀ r ∈ U, (W.filter (J.Adj r)).card ≤ 1) ∧
    (q i = 9 → ∃ l : Fin n → Prop, ∀ u ∈ W, ∀ v ∈ W, J.Adj u v → (l u ↔ ¬ l v))) →
  ∃ T Q : Finset V,
  T.card = 3 ∧ Q.card = 5 ∧ T ⊆ Q ∧
  (∀ x ∈ T, ∀ y ∈ Q, x ≠ y → J.Adj x y) ∧
  (∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y → x ∈ T ∨ y ∈ T) ∧
  (∀ x ∈ T, ∀ y ∈ Q, x ≠ y → ∀ z ∉ Q, ∀ w ∉ Q,
    J.Adj x z → J.Adj y z → J.Adj x w → J.Adj y w → z = w) ∧
  (∀ x ∈ T, let A := (univ.filter (J.Adj x)) \ Q
    A.card = 4 ∨ ∃ l : V → Prop, ∀ a ∈ A, ∀ b ∈ A, J.Adj a b → (l a ↔ ¬ l b))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro one two three four n J V P q M high data range facts nf blocked
  obtain ⟨D,req,all⟩ := blocked
  have each (x : V) {d : ℕ} (e : Fin d → V) (inj : Function.Injective e)
      (eq : univ.image e = P x) (sz : d=8 ∨ d=9) :
      let H := J.comap e
      let L := Fin d
      let F := Finset L
      ∃ R : SimpleGraph L,
      let h:=H.Adj
      let r:=R.Adj
      let N:=fun v=>univ.filter (h v)
      let I:=fun S:F=> ∀ a∈S,∀ b∈S,¬r a b
      let U:=fun T:F=>2≤T.card ∧ H.IsClique ↑T ∧ (∀ a,∃ b∈T,¬h a b) ∧ I T
      R≤H ∧ R.CliqueFree 3 ∧ H.CliqueFree 4 ∧
      (∀ v,2≤(N v).card) ∧ (∀ v,(N v).card+3≤d) ∧
      (∀ v,∃ a b,h v a ∧ h v b ∧ a≠b ∧ ¬h a b) ∧
      (∀ S:F,I S→ ∃ T,U T ∧ Disjoint S T) ∧
      ∀ v a b c t:L,
       let B:=N v
       let p:=fun Y=> ∃ S:F,v∉S ∧ I S ∧ (∀ T,U T→v∉T→(S∩T).Nonempty) ∧ S∩B=Y
       ((B={a,b,t} ∧ c=a) ∨ (B={a,b,c,t} ∧ B.card=4 ∧ c≠a)) →
       h a b → (c≠a→ ¬h b c) → ¬h a t → ¬h b t → ¬h c t →
       ((h a c→ r a c) → p {a} → (c=a→p {b}) → (c≠a→p {b,c}) →
         (c≠a→ ¬h a c→p {a,t}) → False) ∧
       (c≠a→ ¬9≤ q (e v)→h a c→p {b}→p {c}→False) ∧
       (c≠a→ ¬9≤ q (e v)→ ¬h a c→ ¬r a b→
         (∃ S⊆({a,c}:F),p S)→(∃ S⊆({b,c}:F),p S)→
         (∃ S⊆({a,b,c}:F),p S ∧ c∈S ∧ (a∈S ∨ b∈S))→False) := by
    have pos : 0 < (P x).card := by
      rw [← eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨R,sub,tf,_,stop,rule⟩ := all x y (mem_filter.mp hy).2
    exact ⟨R.comap e,one n J R D x sub tf nf req data.1 (facts.2.1 x) (facts.1 x)
      stop (fun z xz => (data.2 z ⟨x,mem_filter.mpr ⟨mem_univ _,xz.symm⟩⟩).1) rule d e inj eq sz⟩
  obtain ⟨rich,small⟩ := two n J facts.1 facts.2.1 facts.2.2 nf
    (fun x e inj eq => each x e inj eq (Or.inl rfl))
  have big := three n J facts.1 data.1
    (fun v (hv : q v = 9) => ((range v).resolve_left (by rw [hv]; decide)).2)
    (fun x e inj eq => each x e inj eq (Or.inr rfl))
  refine four n J data range facts nf rich ?_
  intro i j k a b book four low
  rcases range i with hi|⟨hi,_⟩
  · have min := (data.2 i ⟨j,mem_filter.mpr ⟨mem_univ _,book.1⟩⟩).1
    have eq := le_antisymm hi min
    exact ⟨small i j k a b book four eq,fun h => ((by decide : (8 : ℕ) ≠ 9) (eq.symm.trans h)).elim⟩
  obtain ⟨few,part⟩ := big i j k a b book four hi (low hi)
  exact ⟨few,fun _ => part⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
