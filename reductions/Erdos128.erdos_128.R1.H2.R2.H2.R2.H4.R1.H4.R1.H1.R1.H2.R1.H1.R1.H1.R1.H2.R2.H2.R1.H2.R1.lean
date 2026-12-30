import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-!
For ten residual vertices, rotate the cycle classes to place a missing edge
between classes zero and one. An arithmetic witness selects three independent
classes and one root neighborhood. The other branch keeps the strengthened
size and representative degree bounds.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n a b : ℕ) (s : Fin 7 → ℕ),
  21 ≤ n → a+b+10=n → n<2*(a+b) → 8*(a+b)<5*n →
  a≤b → 93*n<500*a → 200*b<69*n →
  (∀ i,0<s i) → (∑ i,s i)=10 → 2 ≤ s 0 → 2 ≤ s 1 →
  (∀ i,b+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤(n-1)/2) →
  ∃ (sw : Bool) (i : Fin 7),
    let r := if sw then a else b
    let p := if sw then b else a
    let h := n/2-r
    let k l := (n-1)/2-p-s (l-1)-s (l+1)
    3≤h ∧ h≤ s i+s (i+2)+s (i+4) ∧
    50*(k i+k (i+2)+k (i+4)+(h-3)*((n-1)/2-p-2))≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 23≤n → 11≤R.ncard → 2*R.ncard≤E R+7 → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1) →
  let s i := ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i} : Set V).ncard
  (∑ i,s i)=R.ncard →
  (∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤(n-1)/2) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro hsmall hlarge
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing cut
  let n := Fintype.card V
  let N := G.neighborSet
  let A := N u
  let B := N v
  let R := Set.univ \ (A ∪ B)
  let a := A.ncard
  let b := B.ncard
  change 21 ≤ n at hn
  change 10 ≤ R.ncard at hr
  change a ≤ b at hord
  change n < 2*(a+b) at hheavy
  change 93*n < 500*a at hdu
  change 8*(a+b) < 5*n at hsum
  have hb : 200*b < 69*n := hdeg v
  have hd : Disjoint A B :=
    Set.disjoint_left.2 fun _ hx hy =>
      (G.isIndepSet_neighborSet_of_triangleFree htf _) hx.symm hy.symm huv.ne huv
  have hpart : a+b+R.ncard=n := by
    simpa [R, ← Set.compl_eq_univ_sdiff, Set.ncard_union_eq hd, Nat.card_eq_fintype_card, a,b,n]
      using Set.ncard_add_ncard_compl (A ∪ B)
  let C (i : Fin 7) := R.toFinset.filter (fun x => ∃ hx : x∈R, c ⟨x,hx⟩=i)
  let s (i : Fin 7) := (C i).card
  have hC (i : Fin 7) (x : V) : x∈C i ↔ ∃ hx : x∈R,c ⟨x,hx⟩=i := by
    simp only [C, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨And.right, fun h => ⟨h.choose,h⟩⟩
  have hlabel (x : R) (i : Fin 7) : x.1∈C i ↔ c x=i := by
    rw [hC]
    exact ⟨fun h => h.choose_spec, fun h => ⟨x.2,h⟩⟩
  have hmem (i : Fin 7) : (f i).1∈C i := (hlabel _ _).2 (fixes _)
  have hpos (i : Fin 7) : 0<s i := Finset.card_pos.mpr ⟨_, hmem i⟩
  have hdis (i j : Fin 7) (hij : i≠j) : Disjoint (C i) (C j) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    obtain ⟨hxR,hx'⟩ := (hC _ _).1 hx
    exact hij (hx'.symm.trans ((hlabel ⟨x,hxR⟩ _).1 hy))
  have htotal : ∑ i,s i = R.ncard := by
    have h₁ : (∑ i : Fin 7, ∑ _x ∈ C i, (1 : ℕ)) = ∑ _x ∈ R.toFinset, (1 : ℕ) := by
      classical
      let label (x : V) : Fin 7 := if hx : x∈R then c ⟨x,hx⟩ else 0
      have he (i : Fin 7) : C i = R.toFinset.filter (fun x => label x=i) := by
        ext x
        by_cases hx : x∈R <;> simp [C,label,hx]
      simp_rw [he]
      exact Finset.sum_fiberwise _ _ _
    simpa only [s, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one, Set.ncard_eq_toFinset_card'] using h₁
  have hR (x : R) : x.1∉A ∧ x.1∉B :=
    ⟨fun h => x.2.2 (Or.inl h),fun h => x.2.2 (Or.inr h)⟩
  have hne7 : ∀ i : Fin 7, i-1≠i+1 := by decide
  have repdeg (i : Fin 7) : (N (f i).1 ∩ R).ncard = s (i-1)+s (i+1) := by
    have he : ((C (i-1)∪C (i+1) : Finset V) : Set V) = N (f i).1 ∩ R := by
      ext x
      by_cases hx : x∈R
      · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hlabel ⟨x,hx⟩,
          Set.mem_inter_iff, hx, and_true]
        change (_ ∨ _) ↔ G.Adj (f i).1 x
        rw [sides ⟨x,hx⟩ i]
        have heq : ∀ i k : Fin 7, (k=i-1∨k=i+1) ↔ (i=k-1∨i=k+1) := by decide
        exact heq _ _
      · simp [hC, hx]
    rw [← he, Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdis _ _ (hne7 i))]
  have mindeg (x : R) : 2 ≤ (N x.1 ∩ R).ncard := by
    let j := c x
    have hne : (f (j-1)).1 ≠ (f (j+1)).1 :=
      fun he => hne7 j (finj (Subtype.ext he))
    have hsub : ({(f (j-1)).1,(f (j+1)).1} : Set V) ⊆ N x.1 ∩ R := by
      intro y hy
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact ⟨((sides x (j-1)).2 (Or.inl rfl)).symm,(f (j-1)).2⟩
      · obtain rfl := Set.mem_singleton_iff.1 hy
        exact ⟨((sides x (j+1)).2 (Or.inr rfl)).symm,(f (j+1)).2⟩
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub
  have row (P Q : Set V) (z : V) (x : R)
      (hP : P=N z) (hPQ : Disjoint P Q)
      (hPR : Disjoint P R) (hQR : Disjoint Q R) :
      P.ncard+(N x.1 ∩ Q).ncard+(N x.1 ∩ R).ncard ≤ (n-1)/2 := by
    have hPD : Disjoint P (N x.1 ∩ Q) := hPQ.mono_right Set.inter_subset_right
    have hRD : Disjoint (P ∪ (N x.1 ∩ Q)) (N x.1 ∩ R) :=
      (hPR.union_left (hQR.mono_left Set.inter_subset_right)).mono_right Set.inter_subset_right
    have hsub : (P ∪ (N x.1 ∩ Q)) ∪ (N x.1 ∩ R) ⊆ P ∪ N x.1 := by
      intro y hy
      exact hy.elim (fun hy => hy.elim Or.inl (fun hy => Or.inr hy.1)) (fun hy => Or.inr hy.1)
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hRD, Set.ncard_union_eq hPD] at hh
    have hzx : ¬ G.Adj z x.1 := fun h => Set.disjoint_left.1 hPR (hP ▸ h) x.2
    have hp := hpair z x.1 hzx
    change 2*(N z ∪ N x.1).ncard < n at hp
    rw [← hP] at hp
    omega
  have hAR : Disjoint A R := Set.disjoint_left.2 fun x hx hxr => (hR ⟨x,hxr⟩).1 hx
  have hBR : Disjoint B R := Set.disjoint_left.2 fun x hx hxr => (hR ⟨x,hxr⟩).2 hx
  have rowA (x : R) := row B A v x rfl hd.symm hBR hAR
  have rowB (x : R) := row A B u x rfl hd hAR hBR
  -- If the class is a singleton with no edge to A, it can join A in a two-coloring.
  have hsng (i : Fin 7) (hi : s i=1) : 0 < (N (f i).1 ∩ A).ncard := by
    by_contra! hzero
    have he : C i = {(f i).1} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (hmem i)) ?_
      simpa [s, hi] using Nat.le_refl 1
    apply obstruct i
    let D : Set V := {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}
    have hv (x : D) (hx : x.1∉B) : x.1∈A ∨ x.1=(f i).1 := by
      by_cases ha : x.1∈A
      · exact Or.inl ha
      · have hrx : x.1∈R := ⟨Set.mem_univ _,fun h => h.elim ha hx⟩
        have hm := (hC i x.1).2 ⟨hrx,x.2 hrx⟩
        rw [he, Finset.mem_singleton] at hm
        exact Or.inr hm
    refine ⟨SimpleGraph.Coloring.mk (fun x : D => if x.1∈B then 1 else 0) ?_⟩
    intro x y hxy
    change G.Adj x.1 y.1 at hxy
    have ha (z : V) (hz : z∈A) : ¬G.Adj (f i).1 z := by
      intro hadj
      have hp : 0 < (N (f i).1 ∩ A).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨z,hadj,hz⟩
      omega
    by_cases hx : x.1∈B <;> by_cases hy : y.1∈B <;> simp [hx,hy]
    · exact (G.isIndepSet_neighborSet_of_triangleFree htf v) hx hy hxy.ne hxy
    · rcases hv x hx with hx' | hx' <;> rcases hv y hy with hy' | hy'
      · exact (G.isIndepSet_neighborSet_of_triangleFree htf u) hx' hy' hxy.ne hxy
      · exact ha _ hx' (hy' ▸ hxy.symm)
      · exact ha _ hy' (hx' ▸ hxy)
      · exact hxy.ne (hx'.trans hy'.symm)
  have hcap (i : Fin 7) : b+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤(n-1)/2 := by
    have hh := rowA (f i)
    rw [repdeg] at hh
    change b+_+_≤_ at hh
    by_cases hi : s i=1
    · have hp := hsng i hi
      simp only [if_pos hi]
      omega
    · simp only [if_neg hi, Nat.add_zero]
      omega
  have crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) :
      (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [Finset.card_filter]
  have crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) : (∑ x ∈ A, #(B.filter (G.Adj x))) = (∑ x ∈ B, #(A.filter (G.Adj x))) := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
      (∑ x ∈ S, #(S.filter (G.Adj x))) = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm
  have crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B C : Finset V} (hAB : Disjoint A B) :
      (∑ x ∈ (A ∪ B), #(C.filter (G.Adj x))) = (∑ x ∈ A, #(C.filter (G.Adj x))) + (∑ x ∈ B, #(C.filter (G.Adj x))) := by
    exact Finset.sum_union hAB
  have crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B C : Finset V} (hBC : Disjoint B C) :
      (∑ x ∈ A, #((B ∪ C).filter (G.Adj x))) = (∑ x ∈ A, #(B.filter (G.Adj x))) + (∑ x ∈ A, #(C.filter (G.Adj x))) := by
    rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]
  have crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (∑ x ∈ S, #(S.filter (G.Adj x))) = 0 := by
    rw [crossEdges_eq_sum_ite]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    simp [hS x hx y hy]
  have crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B : Finset V} (hAB : Disjoint A B)
      (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
      (∑ x ∈ A, #(B.filter (G.Adj x))) = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
    have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
    rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
        crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
    omega
  by_cases h10 : R.ncard=10
  ·
    obtain ⟨x,y,hxy,hmiss⟩ := missing
    let j := c x
    have hyj : c y = j+1 := hxy.symm
    have hxne : x.1 ≠ (f j).1 := by
      intro h
      apply hmiss
      rw [h]
      exact (sides y j).2 (Or.inl (by rw [hyj,add_sub_cancel_right]))
    have hyne : y.1 ≠ (f (j+1)).1 := by
      intro h
      apply hmiss
      rw [h]
      exact ((sides x (j+1)).2 (Or.inr rfl)).symm
    have two (z : R) (i : Fin 7) (hzi : c z=i) (hne : z.1≠(f i).1) : 2≤ s i := by
      have hsub : ({z.1,(f i).1} : Finset V) ⊆ C i := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (hlabel _ _).2 hzi
        · obtain rfl := Finset.mem_singleton.mp hw
          exact hmem i
      simpa [Finset.card_insert_of_notMem, hne, s] using Finset.card_le_card hsub
    let s' (l : Fin 7) := s (j+l)
    have hsum' : ∑ l,s' l = R.ncard := (Equiv.sum_comp (Equiv.addLeft j) s).trans htotal
    have cap' (l : Fin 7) : b+s' (l-1)+s' (l+1)+(if s' l=1 then 1 else 0)≤(n-1)/2 := by
      simpa only [s', ← add_sub_assoc, ← add_assoc] using hcap (j+l)
    have hzero : 2 ≤ s' 0 := by simpa only [s', add_zero] using two x j rfl hxne
    obtain ⟨sw,l,hcut'⟩ := hsmall n a b s' hn (by omega) hheavy hsum hord hdu hb
      (fun l => hpos (j+l)) (hsum'.trans h10) hzero (two y (j+1) hyj hyne) cap'
    let i := j+l
    let Q := if sw then A else B
    let p := if sw then b else a
    let r := if sw then a else b
    let h := n/2-r
    let k (l : Fin 7) := (n-1)/2-p-s (l-1)-s (l+1)
    have hfine : 3≤h ∧ h≤ s i+s (i+2)+s (i+4) ∧
      50*(k i+k (i+2)+k (i+4)+(h-3)*((n-1)/2-p-2))≤n^2 := by
      simpa only [s', i, k, h, r, p, ← add_assoc, ← add_sub_assoc] using hcut'
    obtain ⟨h3, hmass, hcost⟩ := hfine
    have hQ : Q.ncard = r := by cases sw <;> rfl
    have hQR : Disjoint Q R := by cases sw <;> assumption
    have hIQ : G.IsIndepSet Q := by
      cases sw
      · exact G.isIndepSet_neighborSet_of_triangleFree htf v
      · exact G.isIndepSet_neighborSet_of_triangleFree htf u
    have hrow (z : R) : p+(N z.1 ∩ Q).ncard+(N z.1 ∩ R).ncard≤(n-1)/2 := by
      cases sw
      · exact rowB z
      · exact rowA z
    let F := Q.toFinset
    let cost (z : V) := (F.filter (G.Adj z)).card
    have hcosteq (z : V) : cost z = (N z ∩ Q).ncard := by
      have he : ((F.filter (G.Adj z) : Finset V) : Set V) = N z ∩ Q := by
        ext w
        simp [F,N,and_comm]
      rw [← he, Set.ncard_coe_finset]
    have hcostR (z : R) : cost z.1 ≤ (n-1)/2-p-2 := by
      rw [hcosteq]
      have h₁ := hrow z
      have h₂ := mindeg z
      omega
    have hcostf (l : Fin 7) : cost (f l).1 ≤ k l := by
      rw [hcosteq]
      have hh := hrow (f l)
      rw [repdeg] at hh
      dsimp only [k]
      omega
    have hidx : ∀ i : Fin 7, i≠i+2 ∧ i≠i+4 ∧ i+2≠i+4 := by decide
    obtain ⟨hi2, hi4, h24⟩ := hidx i
    let X : Finset V := {(f i).1, (f (i+2)).1, (f (i+4)).1}
    let T := C i ∪ C (i+2) ∪ C (i+4)
    have hx2 : (f i).1 ≠ (f (i+2)).1 := fun e => hi2 (finj (Subtype.ext e))
    have hx4 : (f i).1 ≠ (f (i+4)).1 := fun e => hi4 (finj (Subtype.ext e))
    have hx24 : (f (i+2)).1 ≠ (f (i+4)).1 := fun e => h24 (finj (Subtype.ext e))
    have h1mem : (f i).1 ∉ ({(f (i+2)).1,(f (i+4)).1} : Finset V) := by simp [hx2,hx4]
    have h2mem : (f (i+2)).1 ∉ ({(f (i+4)).1} : Finset V) := by simp [hx24]
    have hXcard : X.card = 3 := by simp [X, Finset.card_insert_of_notMem, h1mem, h2mem]
    have hXT : X ⊆ T := by
      intro z hz
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmem _))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem _))
      · exact Finset.mem_union_right _ (hmem _)
    have hTcard : T.card = s i+s (i+2)+s (i+4) := by
      unfold T
      have ht : Disjoint (C i ∪ C (i+2)) (C (i+4)) :=
        Finset.disjoint_left.2 fun z hz hw => (Finset.mem_union.1 hz).elim
          (fun hz => Finset.disjoint_left.1 (hdis _ _ hi4) hz hw)
          (fun hz => Finset.disjoint_left.1 (hdis _ _ h24) hz hw)
      rw [Finset.card_union_of_disjoint ht,
        Finset.card_union_of_disjoint (hdis _ _ hi2)]
    have hT (z : V) (hz : z∈T) : ∃ hzR : z∈R, c ⟨z,hzR⟩=i ∨
        c ⟨z,hzR⟩=i+2 ∨ c ⟨z,hzR⟩=i+4 := by
      simp only [T, Finset.mem_union, hC] at hz
      rcases hz with (⟨hz,hz'⟩ | ⟨hz,hz'⟩) | ⟨hz,hz'⟩
      · exact ⟨hz, Or.inl hz'⟩
      · exact ⟨hz, Or.inr (Or.inl hz')⟩
      · exact ⟨hz, Or.inr (Or.inr hz')⟩
    have indepT (z : V) (hz : z∈T) (w : V) (hw : w∈T) : ¬G.Adj z w := by
      intro hadj
      obtain ⟨hzR,hz'⟩ := hT z hz
      obtain ⟨hwR,hw'⟩ := hT w hw
      have hsep : ∀ i j l : Fin 7, (j=i∨j=i+2∨j=i+4) →
          (l=i∨l=i+2∨l=i+4) → j+1≠l := by decide
      exact (step ⟨z,hzR⟩ ⟨w,hwR⟩ hadj).elim (hsep _ _ _ hz' hw') (hsep _ _ _ hw' hz')
    obtain ⟨Y,hYT,hYcard⟩ := Finset.exists_subset_card_eq
      (show h-3≤(T\X).card by rw [Finset.card_sdiff_of_subset hXT, hXcard, hTcard]; omega)
    let S := X ∪ Y
    have hYS : Disjoint X Y := Finset.disjoint_left.2 fun z hx hy =>
      (Finset.mem_sdiff.1 (hYT hy)).2 hx
    have hST : S ⊆ T := Finset.union_subset hXT (fun _ hz => (Finset.mem_sdiff.1 (hYT hz)).1)
    have hSF : Disjoint S F := by
      refine Finset.disjoint_left.2 fun z hz hf => ?_
      exact Set.disjoint_left.1 hQR (Set.mem_toFinset.1 hf) (hT _ (hST hz)).choose
    have hFcard : F.card = r := (Set.ncard_eq_toFinset_card' Q).symm.trans hQ
    have hyedge : (∑ z ∈ Y,cost z)≤(h-3)*((n-1)/2-p-2) := by
      rw [← hYcard]
      calc
        _ ≤ ∑ _z ∈ Y, ((n-1)/2-p-2) := by
          refine Finset.sum_le_sum fun z hz => ?_
          exact hcostR ⟨z,(hT _ ((Finset.mem_sdiff.1 (hYT hz)).1)).choose⟩
        _ = _ := by simp
    have hxedge : (∑ z ∈ X,cost z)≤k i+k (i+2)+k (i+4) := by
      simp [X, Finset.sum_insert, h1mem, h2mem]
      have hp := hcostf i
      have hq := hcostf (i+2)
      have hs := hcostf (i+4)
      omega
    have hsumEdge : ∑ z ∈ S,cost z ≤
        k i+k (i+2)+k (i+4)+(h-3)*((n-1)/2-p-2) := by
      rw [show S=X∪Y from rfl, Finset.sum_union hYS]
      omega
    have hIF (z : V) (hz : z∈F) (w : V) (hw : w∈F) : ¬G.Adj z w := fun hadj =>
      hIQ (Set.mem_toFinset.1 hz) (Set.mem_toFinset.1 hw) hadj.ne hadj
    refine ⟨↑(S∪F), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hSF, hFcard,
        show S=X∪Y from rfl, Finset.card_union_of_disjoint hYS, hXcard,hYcard]
      dsimp only [h]
      omega
    · rw [← crossEdges_bipartite_eq_induce G hSF
        (fun z hz w hw => indepT z (hST hz) w (hST hw)) hIF]
      change 50*(∑ z ∈ S,cost z)≤n^2
      omega
  · have hr' : 11 ≤ R.ncard := by omega
    have hn' : 23 ≤ n := by omega
    let s' (i : Fin 7) := ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i} : Set V).ncard
    have hs' (i : Fin 7) : s' i = s i := by
      have he : ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i} : Set V) = ↑(C i) := by
        ext x
        exact (hC _ _).symm
      exact congrArg Set.ncard he |>.trans (Set.ncard_coe_finset (C i))
    have htotal' : ∑ i,s' i = R.ncard := by simpa only [hs'] using htotal
    have hcap' (i : Fin 7) :
        b+s' (i-1)+s' (i+1)+(if s' i=1 then 1 else 0)≤(n-1)/2 := by
      simpa only [hs'] using hcap i
    exact hlarge V G u v htf hn' hr' hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
      hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c
      fixes sides step obstruct missing htotal' hcap' cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1
