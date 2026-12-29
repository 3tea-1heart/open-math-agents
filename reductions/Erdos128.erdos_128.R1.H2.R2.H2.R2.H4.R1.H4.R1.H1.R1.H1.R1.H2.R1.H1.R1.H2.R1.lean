import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Split according to whether the remainder outside the cycle is bipartite.
In the bipartite case, each cycle vertex meets both sides of the maximal
edge, or another cycle vertex has a neighbor in the residual remainder.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
  (¬(G.induce (R \ Set.range a)).Colorable 2)→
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
  let S := R \ Set.range a
  (G.induce S).Colorable 2 →
  (∀ k,((∃ x∈N u,A x (a k))∧(∃ y∈N v,A y (a k)))∨
    ∃ x∈S,∃ i,i≠k∧A x (a i))→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=a i),decide (A x (a i))))
  (∀ w : (Fin 5 × (Fin 5→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f a hf hadj hsingle hatt hsum hcycle hcap hdiag hgap hInt c p hcut
  classical
  let S := R \ Set.range a
  by_cases hb : (G.induce S).Colorable 2
  · have forced (k : Fin 5) :
        ((∃ x ∈ N u, A x (a k)) ∧ (∃ y ∈ N v, A y (a k))) ∨
          ∃ x ∈ S, ∃ i, i ≠ k ∧ A x (a i) := by
      by_contra! h
      have noOther (x : V) (hx : x ∈ S) (i : Fin 5) (ha : A x (a i)) : i = k := by
        by_contra hne
        exact h.2 x hx i hne ha
      have sideMissing :
          ∃ s t : V, N s ∪ N t = N u ∪ N v ∧ ∀ x ∈ N s, ¬ A x (a k) := by
        by_cases hu : ∃ x ∈ N u, A x (a k)
        · exact ⟨v, u, Set.union_comm _ _, h.1 hu⟩
        · push Not at hu
          exact ⟨u, v, rfl, hu⟩
      obtain ⟨s, t', hsides, hmiss⟩ := sideMissing
      obtain ⟨g⟩ := hb
      apply hnot4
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
      let cycleColor (i : Fin 5) : Fin 4 := (![2, 0, 1, 0, 1] : Fin 5 → Fin 4) (i-k)
      have cycleProper (i j : Fin 5) (hij : j=i-1 ∨ j=i+1) :
          cycleColor i ≠ cycleColor j :=
        (by decide : ∀ k i j : Fin 5, (j=i-1 ∨ j=i+1) →
          (![2, 0, 1, 0, 1] : Fin 5 → Fin 4) (i-k) ≠ ![2, 0, 1, 0, 1] (j-k)) k i j hij
      have cycleAt : cycleColor k = 2 :=
        (by decide : ∀ k : Fin 5, (![2, 0, 1, 0, 1] : Fin 5 → Fin 4) (k-k) = 2) k
      have cycleLow (i : Fin 5) (hne : i ≠ k) : (cycleColor i).val < 2 :=
        (by decide : ∀ k i : Fin 5, i ≠ k →
          ((![2, 0, 1, 0, 1] : Fin 5 → Fin 4) (i-k)).val < 2) k i hne
      have sideOf (x : V) (hx : x ∉ Set.range a) (hr : x ∉ S) (hs : ¬ A s x) :
          A t' x := by
        have hm : x ∈ N u ∪ N v := by
          by_contra hn'
          exact hr ⟨⟨Set.mem_univ _, hn'⟩, hx⟩
        rw [← hsides] at hm
        exact hm.resolve_left hs
      let paint (x : V) : Fin 4 :=
        if hx : x ∈ Set.range a then cycleColor hx.choose
        else if hr : x ∈ S then Fin.castAdd 2 (g ⟨x, hr⟩)
        else if A s x then 2 else 3
      have cross (x y : V) (hx : x ∈ Set.range a) (hy : y ∉ Set.range a)
          (hxy : A x y) : paint x ≠ paint y := by
        have ha : A y (a hx.choose) := hx.choose_spec.symm ▸ hxy.symm
        have he : paint x = cycleColor hx.choose := dif_pos hx
        rw [he]
        by_cases hr : y ∈ S
        · have hk := noOther y hr hx.choose ha
          simp only [paint, dif_neg hy, dif_pos hr, hk, cycleAt]
          intro hc
          have hv := congrArg Fin.val hc
          have hl := (g ⟨y, hr⟩).isLt
          change 2 = (g ⟨y, hr⟩).val at hv
          omega
        · simp only [paint, dif_neg hy, dif_neg hr]
          by_cases hk : hx.choose = k
          · rw [hk, cycleAt]
            have hs : ¬ A s y := fun hh => hmiss y hh (hk ▸ ha)
            simp [hs]
          · have hl := cycleLow hx.choose hk
            intro hc
            have hv := congrArg Fin.val hc
            split at hv <;> omega
      refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
      intro x y hxy hc
      by_cases hx : x ∈ Set.range a <;> by_cases hy : y ∈ Set.range a
      · have ha : A (a hx.choose) (a hy.choose) := by
          rw [hx.choose_spec, hy.choose_spec]
          exact hxy
        exact cycleProper _ _ ((pattern _ _).mp ha)
          (by simpa only [paint, dif_pos hx, dif_pos hy] using hc)
      · exact cross x y hx hy hxy hc
      · exact cross y x hy hx hxy.symm hc.symm
      · simp only [paint, dif_neg hx, dif_neg hy] at hc
        by_cases hr : x ∈ S <;> by_cases hr' : y ∈ S
        · rw [dif_pos hr, dif_pos hr'] at hc
          exact g.valid (show (G.induce S).Adj ⟨x, hr⟩ ⟨y, hr'⟩ from hxy)
            (Fin.ext (congrArg (fun z : Fin 4 => z.val) hc))
        · rw [dif_pos hr, dif_neg hr'] at hc
          have hl := (g ⟨x, hr⟩).isLt
          have hv := congrArg Fin.val hc
          split at hv
          · change (g ⟨x, hr⟩).val = 2 at hv
            omega
          · change (g ⟨x, hr⟩).val = 3 at hv
            omega
        · rw [dif_neg hr, dif_pos hr'] at hc
          have hl := (g ⟨y, hr'⟩).isLt
          have hv := congrArg Fin.val hc
          split at hv
          · change 2 = (g ⟨y, hr'⟩).val at hv
            omega
          · change 3 = (g ⟨y, hr'⟩).val at hv
            omega
        · rw [dif_neg hr, dif_neg hr'] at hc
          split at hc <;> split at hc
          · exact not_adj_of_cliqueFree_three hTF ‹A s x› hxy ‹A s y›
          · contradiction
          · contradiction
          · exact not_adj_of_cliqueFree_three hTF (sideOf x hx hr ‹¬ A s x›)
              hxy (sideOf y hy hr' ‹¬ A s y›)
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj hsingle
      hatt hsum hcycle hcap hdiag hgap hb forced hInt hcut
  · exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj hsingle
      hatt hsum hcycle hcap hdiag hgap hb hInt hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
