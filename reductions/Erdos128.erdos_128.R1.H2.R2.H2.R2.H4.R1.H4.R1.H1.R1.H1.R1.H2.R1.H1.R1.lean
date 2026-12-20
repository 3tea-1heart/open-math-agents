import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
Split according to whether the residual five-cycle has an external neighbor.
If it does, the endpoints of the maximal edge miss the cycle and every other
external vertex meets it at most once. A diagonal pair has exactly one common
neighbor. If the cycle is isolated, adjacency bits add no information to cuts.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  (∀ i,N (a i)={a (i-1),a (i+1)})→(∀ i,d (a i)=2)→
  (¬(G.induce (R \ Set.range a)).Colorable 2)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => decide (x=a i))
  (∀ w : (Fin 5 × (Fin 5→Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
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
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=a i),decide (A x (a i))))
  (∀ w : (Fin 5 × (Fin 5→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hIso hAtt V _ _ G _ u v n e N d E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ hmaxEdge huv hord hheavy hdu hmax hRlo hRhi
    hlight htriple hC4 hq f hf hadj hcap hcycle hsingle hInt c p hcut
  classical
  let a (i : Fin 5) := (f i).1
  have ainj : Function.Injective a := fun _ _ h => hf (Subtype.ext h)
  have fprev (i : Fin 5) : G.Adj (a i) (a (i-1)) := by
    have he : ∀ j : Fin 5, (j-1)+1 = j := by decide
    have h := hadj (i-1)
    change G.Adj (a (i-1)) (a ((i-1)+1)) at h
    rw [he] at h
    exact h.symm
  have fnext (i : Fin 5) : G.Adj (a i) (a (i+1)) := hadj i
  have stepTwo : ∀ i : Fin 5, i+1+1 = i+2 := by decide
  have pattern (i j : Fin 5) : G.Adj (a i) (a j) ↔ j=i-1 ∨ j=i+1 := by
    constructor
    · intro hij
      have cases5 : ∀ i j : Fin 5, j=i ∨ j=i-1 ∨ j=i+1 ∨ j=i+2 ∨ j=i-2 := by decide
      rcases cases5 i j with rfl | h | h | rfl | rfl
      · exact (G.loopless.irrefl _ hij).elim
      · exact Or.inl h
      · exact Or.inr h
      · rw [← stepTwo i] at hij
        exact (not_adj_of_cliqueFree_three hTF (fnext i) (fnext (i+1)) hij).elim
      · have he : ∀ j : Fin 5, (j-1)-1 = j-2 := by decide
        have h := fprev (i-1)
        rw [he] at h
        exact (not_adj_of_cliqueFree_three hTF (fprev i) h hij).elim
    · rintro (rfl | rfl)
      · exact fprev i
      · exact fnext i
  have diag (i : Fin 5) : N (a i) ∩ N (a (i+2)) = {a (i+1)} := by
    ext x
    change (G.Adj (a i) x ∧ G.Adj (a (i+2)) x) ↔ x = a (i+1)
    constructor
    · rintro ⟨hx, hy⟩
      have hne : ∀ i : Fin 5, i ≠ i+2 := by decide
      obtain ⟨k, rfl⟩ := hsingle x i (i+2) (hne i) hx.symm hy.symm
      have hidx : ∀ i k : Fin 5, (k=i-1 ∨ k=i+1) →
          (k=(i+2)-1 ∨ k=(i+2)+1) → k=i+1 := by decide
      exact congrArg a (hidx i k ((pattern i k).mp hx) ((pattern (i+2) k).mp hy))
    · rintro rfl
      rw [← stepTwo i]
      exact ⟨fnext i, (fnext (i+1)).symm⟩
  have diagDegree (i : Fin 5) : 2*(d (a i)+d (a (i+2))) < n+2 := by
    have hno : ¬ G.Adj (a i) (a (i+2)) := by
      intro h
      have hgap : ∀ i : Fin 5, ¬ ((i+2)=i-1 ∨ (i+2)=i+1) := by decide
      exact hgap i ((pattern i (i+2)).mp h)
    have hc := Set.ncard_union_add_ncard_inter (N (a i)) (N (a (i+2)))
    rw [diag i, Set.ncard_singleton] at hc
    change (N (a i) ∪ N (a (i+2))).ncard + 1 = d (a i) + d (a (i+2)) at hc
    have hp := hpair _ _ hno
    omega
  have hbound : 8*(d u+d v)<5*n := hmaxEdge u v huv
  by_cases hatt : ∃ x i, (∀ j, x ≠ a j) ∧ G.Adj x (a i)
  · let C := (univ : Finset (Fin 5)).image a
    let b (x : V) := #((univ : Finset (Fin 5)).filter fun i => G.Adj x (a i))
    have hcard (z : V) : d z = #(univ.filter (G.Adj z)) := by
      change (G.neighborSet z).ncard = _
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext x
      simp
    have hsum : (∑ i, d (a i)) = ∑ x, b x := by
      simp only [hcard, b, card_filter]
      rw [sum_comm]
      simp only [G.adj_comm]
    have hu (i : Fin 5) : ¬ G.Adj u (a i) := fun hi => (f i).property.2 (Or.inl hi)
    have hv (i : Fin 5) : ¬ G.Adj v (a i) := fun hi => (f i).property.2 (Or.inr hi)
    have hpoint (x : V) :
        b x + (if x=u then 1 else 0) + (if x=v then 1 else 0) ≤
          1 + (if x∈C then 1 else 0) := by
      by_cases hxu : x=u
      · subst x
        have hbu : b u=0 := by simp [b, hu]
        simp [hbu, huv.ne]
      by_cases hxv : x=v
      · subst x
        have hbv : b v=0 := by simp [b, hv]
        simp [hbv, huv.ne.symm]
      simp only [hxu, hxv, if_false, add_zero]
      split_ifs with hc
      · exact hcap x
      · apply card_le_one.mpr
        intro i hi j hj
        by_contra hij
        obtain ⟨k, hk⟩ := hsingle x i j hij (mem_filter.mp hi).2 (mem_filter.mp hj).2
        exact hc (mem_image.mpr ⟨k, mem_univ _, hk.symm⟩)
    have hc : C.card = 5 := by
      simpa [C] using (card_image_of_injective (univ : Finset (Fin 5)) ainj)
    have hsum' := sum_le_sum (s := (univ : Finset V)) fun x _ => hpoint x
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      nsmul_eq_mul, mul_one] at hsum'
    have hcount : (∑ x : V, if x∈C then 1 else 0) = 5 := by
      rw [← card_filter]
      simpa using hc
    rw [hcount] at hsum'
    have hd : (∑ i, d (a i)) ≤ n+3 := by
      rw [hsum]
      change (∑ x, b x) + 1 + 1 ≤ n+5 at hsum'
      omega
    exact hAtt V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hd hcycle hcap diag diagDegree hInt hcut
  · have hiso (i : Fin 5) : N (a i) = {a (i-1), a (i+1)} := by
      ext x
      change G.Adj (a i) x ↔ x=a (i-1) ∨ x=a (i+1)
      constructor
      · intro hx
        by_cases h : ∃ j, x=a j
        · obtain ⟨j, rfl⟩ := h
          exact ((pattern i j).mp hx).imp (congrArg a) (congrArg a)
        · exact (hatt ⟨x, i, fun j hj => h ⟨j, hj⟩, hx.symm⟩).elim
      · rintro (rfl | rfl)
        · exact fprev i
        · exact fnext i
    have hdeg (i : Fin 5) : d (a i) = 2 := by
      change (N (a i)).ncard = 2
      rw [hiso]
      have hne : ∀ i : Fin 5, i-1 ≠ i+1 := by decide
      apply Set.ncard_pair (ainj.ne (hne i))
    have hnot2 : ¬ (G.induce (R \ Set.range a)).Colorable 2 := by
      rintro ⟨g⟩
      apply hnot4
      let S := R \ Set.range a
      let cycleColor : Fin 5 → Fin 4 := ![0, 1, 0, 1, 2]
      have cycleProper : ∀ i j : Fin 5, (j=i-1 ∨ j=i+1) →
          cycleColor i ≠ cycleColor j := by
        exact (by decide : ∀ i j : Fin 5, (j=i-1 ∨ j=i+1) →
          (![0, 1, 0, 1, 2] : Fin 5 → Fin 4) i ≠ ![0, 1, 0, 1, 2] j)
      let paint (x : V) : Fin 4 :=
        if hx : x ∈ Set.range a then cycleColor hx.choose
        else if hs : x ∈ S then Fin.castAdd 2 (g ⟨x, hs⟩)
        else if G.Adj u x then 2 else 3
      have noCross (x y : V) (hx : x ∈ Set.range a) (hy : y ∉ Set.range a) :
          ¬ G.Adj x y := by
        rw [← hx.choose_spec]
        intro h
        have hy' : y ∈ N (a hx.choose) := h
        rw [hiso] at hy'
        rcases (show y = a (hx.choose-1) ∨ y = a (hx.choose+1) from hy') with h' | h'
        · exact hy ⟨_, h'.symm⟩
        · exact hy ⟨_, h'.symm⟩
      refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
      intro x y hxy he
      by_cases hx : x ∈ Set.range a
      · by_cases hy : y ∈ Set.range a
        · have h' : G.Adj (a hx.choose) (a hy.choose) := by
            rw [hx.choose_spec, hy.choose_spec]
            exact hxy
          exact cycleProper _ _ ((pattern _ _).mp h') (by simpa only [paint, dif_pos hx, dif_pos hy] using he)
        · exact noCross x y hx hy hxy
      · by_cases hy : y ∈ Set.range a
        · exact noCross y x hy hx hxy.symm
        simp only [paint, dif_neg hx, dif_neg hy] at he
        by_cases hsx : x ∈ S <;> by_cases hsy : y ∈ S
        · rw [dif_pos hsx, dif_pos hsy] at he
          exact g.valid (show (G.induce S).Adj ⟨x, hsx⟩ ⟨y, hsy⟩ from hxy)
            (Fin.ext (congrArg (fun z : Fin 4 => z.val) he))
        · rw [dif_pos hsx, dif_neg hsy] at he
          have hlt := (g ⟨x, hsx⟩).isLt
          have hv := congrArg (fun z : Fin 4 => z.val) he
          by_cases h : G.Adj u y <;> simp [h] at hv <;> omega
        · rw [dif_neg hsx, dif_pos hsy] at he
          have hlt := (g ⟨y, hsy⟩).isLt
          have hv := congrArg (fun z : Fin 4 => z.val) he
          by_cases h : G.Adj u x <;> simp [h] at hv <;> omega
        · rw [dif_neg hsx, dif_neg hsy] at he
          have inV (z : V) (hzc : z ∉ Set.range a) (hz : z ∉ S) (huz : ¬ G.Adj u z) :
              G.Adj v z := by
            by_contra hvz
            exact hz ⟨⟨Set.mem_univ _, fun h => h.elim huz hvz⟩, hzc⟩
          split at he <;> split at he
          · exact not_adj_of_cliqueFree_three hTF ‹G.Adj u x› hxy ‹G.Adj u y›
          · contradiction
          · contradiction
          · exact not_adj_of_cliqueFree_three hTF (inV x hx hsx ‹¬ G.Adj u x›)
              hxy (inV y hy hsy ‹¬ G.Adj u y›)
    apply hIso V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj hiso hdeg hnot2 hInt
    intro w hw hm
    exact hcut (fun p => w (p.1,fun i => (p.2 i).1)) (fun p => hw _) hm

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
