import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
The root neighborhoods and the seven cycle classes give nine blocks.
The ordered edge counts preserve every fractional cut with weights
constant on these blocks. Small orders use integer mass bounds.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n a b : ℕ) (s : Fin 7 → ℕ), let r := ∑ j,s j
  22 ≤ n → n ≤ 23 → a ≤ b → 200*b < 69*n → 93*n < 500*a →
  n < 2*(a+b) → 8*(a+b) < 5*n → a+b+r=n →
  (∀ j,0<s j) → 2*r ≤ 7*(n/2-b-1) → 3*r ≤ 7*(n/2-a-1) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<n/2) →
  n^2 < 50*((n-1)/2-a-2)*(n/2-b) → False

def H2 : Prop :=
  ∀ (n a b e : ℕ) (s : Fin 7 → ℕ) (q : Sum (Fin 7) Bool → Sum (Fin 7) Bool → ℕ),
  let L : Fin 7 → Sum (Fin 7) Bool := Sum.inl
  let A : Sum (Fin 7) Bool := Sum.inr false
  let B : Sum (Fin 7) Bool := Sum.inr true
  let m := Sum.elim s (fun k : Bool => if k then b else a)
  let t j := s j+s (j+2)+s (j+4)
  24≤ n → a≤ b → 200*b<69*n → 93*n<500*a → n<2*(a+b) → 8*(a+b)<5*n →
  a+b+(∑ j,s j)=n → (∀ j,0<s j) →
  197*n^2<2000*e → 9*e≤ n^2 → (∑ j,∑ k,q j k)=2*e →
  3*n^2<500*(∑ j,s j*s (j+1)) → 250*(∑ j,s j*s (j+1))<11*n^2 →
  (∀ j k,q j k=q k j) → q A A=0 → q B B=0 → q A B≤ a*b →
  (∀ j k,q (L j) (L k)=if j+1=k∨k+1=j then s j*s k else 0) →
  (∀ j,q (L j) A≤ s j*((n-1)/2-b-s (j+1)-s (j-1))) →
  (∀ j,q (L j) B≤ s j*((n-1)/2-a-s (j+1)-s (j-1))) →
  (∀ j,a+t j<n/2) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<n/2) →
  (∃ i,(∀ j,t j≤ t i) ∧ n/2≤ b+t i) →
  (∀ w : Sum (Fin 7) Bool → ℚ,(∀ j,0≤ w j∧w j≤1) →
    (↑(n/2) : ℚ)≤∑ j,(m j : ℚ)*w j →
    (n : ℚ)^2<25*∑ j,∑ k,w j*w k*(q j k : ℚ)) → False

section EdgeBound

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (∑ x ∈ A, #(B.filter (G.Adj x))) = (∑ x ∈ B, #(A.filter (G.Adj x))) := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    (∑ x ∈ (A ∪ B), #(C.filter (G.Adj x))) = (∑ x ∈ A, #(C.filter (G.Adj x))) + (∑ x ∈ B, #(C.filter (G.Adj x))) := by
  exact Finset.sum_union hAB

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    (∑ x ∈ A, #((B ∪ C).filter (G.Adj x))) = (∑ x ∈ A, #(B.filter (G.Adj x))) + (∑ x ∈ A, #(C.filter (G.Adj x))) := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
      crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega


private lemma bipartite_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Set V) (k : ℕ)
    (hd : Disjoint T A) (hT : G.IsIndepSet T) (hA : G.IsIndepSet A)
    (hrow : ∀ x ∈ T, (G.neighborSet x ∩ A).ncard ≤ k) :
    (G.induce (A ∪ T)).edgeSet.ncard ≤ T.ncard*k := by
  classical
  have hd' : Disjoint T.toFinset A.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hd
  have ht' : ∀ x ∈ T.toFinset, ∀ y ∈ T.toFinset, ¬ G.Adj x y := by
    intro x hx y hy h
    exact hT (by simpa using hx) (by simpa using hy) h.ne h
  have ha' : ∀ x ∈ A.toFinset, ∀ y ∈ A.toFinset, ¬ G.Adj x y := by
    intro x hx y hy h
    exact hA (by simpa using hx) (by simpa using hy) h.ne h
  have he := crossEdges_bipartite_eq_induce G hd' ht' ha'
  rw [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset, Set.union_comm] at he
  rw [← he]
  calc
    _ ≤ ∑ _x ∈ T.toFinset, k := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hf : (A.toFinset.filter (G.Adj x) : Set V) = G.neighborSet x ∩ A := by
        ext y
        simp [and_comm]
      simpa only [← hf, Set.ncard_coe_finset] using hrow x (by simpa using hx)
    _ = T.ncard*k := by simp [Set.ncard_eq_toFinset_card']

end EdgeBound

private lemma blockWeight {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Fintype K] [DecidableEq K]
    (c : V → K) (w : K → ℚ) :
    (∑ v : V, w (c v)) = ∑ i : K, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  have hpart : (∑ v : V, w (c v)) = ∑ i : K, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) = w i :=
    fun v hv => congrArg w (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma blockQuad {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → K) (w : K → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : K, ∑ j : K, w i * w j *
        ((∑ u ∈ (Finset.univ : Finset V).filter (fun v => c v = i),
          #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u))) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : K, w i * w j *
        (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        (if G.Adj u v then w (c u) * w (c v) else 0) =
        if G.Adj u v then w i * w j else 0 := fun v hv => by rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hsmall hlarge V _ G _ u v
  dsimp only
  intro htf hn hn21 helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hu pair_cap root_cap cut hp i hmaxT hcover hcut
  let n := Fintype.card V
  exfalso
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let a := (N u).ncard
  let b := (N v).ncard
  let s (j : Fin 7) := Nat.card {x : R // c x=j}
  let r := ∑ j,s j
  let T : Set V := {x | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}
  have hd : Disjoint (N u) (N v) :=
    Set.disjoint_left.mpr fun x hx hy =>
      G.isIndepSet_neighborSet_of_triangleFree htf x hx.symm hy.symm huv.ne huv
  have htotal : a+b+r=n := by
    have ht := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq hd] at ht
    change r=R.ncard at hsize
    rw [hsize]
    rw [show R = (N u ∪ N v)ᶜ from (Set.compl_eq_univ_sdiff _).symm]
    exact ht.trans Nat.card_eq_fintype_card
  have hspos (j : Fin 7) : 0 < s j := by
    obtain ⟨x,hx⟩ := surj j
    exact Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩, inferInstance⟩
  by_cases hn24 : 24 ≤ n
  ·
    let K := Sum (Fin 7) Bool
    let A : K := Sum.inr false
    let B : K := Sum.inr true
    let L : Fin 7 → K := Sum.inl
    let m : K → ℕ := Sum.elim s (fun k : Bool => if k then b else a)
    let label (x : V) : K :=
      if hx : x∈R then L (c ⟨x,hx⟩) else Sum.inr (decide (x∈N v))
    let C (j : K) := (univ : Finset V).filter (fun x => label x=j)
    let q (j k : K) := ∑ x ∈ C j, #((C k).filter (G.Adj x))
    have hC (j : K) (x : V) : x∈C j ↔ label x=j := by simp [C]
    have hA : (C A : Set V) = N u := by
      ext x
      change x∈C A ↔ x∈N u
      rw [hC]
      by_cases hu' : x∈N u
      · have hv' : x∉N v := fun hv' => Set.disjoint_left.mp hd hu' hv'
        have hr : x∉R := fun hr => hr.2 (Or.inl hu')
        simp [label, hr, A, hv', hu']
      · by_cases hv' : x∈N v
        · have hr : x∉R := fun hr => hr.2 (Or.inr hv')
          simp [label, hr, A, hv', hu']
          exact fun h => Bool.noConfusion (Sum.inr.inj h)
        · have hr : x∈R := ⟨Set.mem_univ _, fun hh => hh.elim hu' hv'⟩
          simp [label, hr, L, A, hu']
    have hB : (C B : Set V) = N v := by
      ext x
      change x∈C B ↔ x∈N v
      rw [hC]
      by_cases hr : x∈R
      · have hv' : x∉N v := fun hv' => hr.2 (Or.inr hv')
        simp [label, hr, L, B, hv']
      · simp [label, hr, B]
        exact ⟨fun h => of_decide_eq_true (Sum.inr.inj h),
          fun h => congrArg Sum.inr (decide_eq_true h)⟩
    have hL (j : Fin 7) (x : V) : x∈C (L j) ↔ ∃ hx : x∈R,c ⟨x,hx⟩=j := by
      rw [hC]
      by_cases hr : x∈R
      · simp [label, hr, L]
        exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
      · simp [label, hr, L]
    have hcard (j : K) : #(C j) = m j := by
      rcases j with j | j
      · change #(C (L j)) = s j
        classical
        let f : (C (L j) : Set V) ≃ {x : R // c x=j} :=
          { toFun := fun x =>
              let p := (hL j x.1).mp x.2
              ⟨⟨x.1,p.choose⟩,p.choose_spec⟩
            invFun := fun x => ⟨x.1.1,(hL j _).mpr ⟨x.1.2,x.2⟩⟩
            left_inv := fun x => Subtype.ext rfl
            right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
        exact (Set.ncard_coe_finset _).symm.trans (Nat.card_congr f)
      · cases j
        · change #(C A) = a
          rw [← Set.ncard_coe_finset, hA]
        · change #(C B) = b
          rw [← Set.ncard_coe_finset, hB]
    have hq (j k : K) : q j k ≤ m j*m k := by
      unfold q
      calc
        _ ≤ ∑ _x ∈ C j, #(C k) :=
          sum_le_sum fun _ _ => card_filter_le _ _
        _ = _ := by simp [hcard]
    have hdiag (j : K) (hj : G.IsIndepSet (C j : Set V)) : q j j=0 := by
      apply crossEdges_indep_self G
      exact fun x hx y hy hadj => hj hx hy hadj.ne hadj
    have hqL (j k : Fin 7) :
        q (L j) (L k) = if j+1=k∨k+1=j then s j*s k else 0 := by
      have hf (x : V) (hx : x∈C (L j)) :
          (C (L k)).filter (G.Adj x) = if j+1=k∨k+1=j then C (L k) else ∅ := by
        obtain ⟨hxR,hxj⟩ := (hL j x).mp hx
        ext y
        by_cases hy : y∈C (L k)
        · obtain ⟨hyR,hyk⟩ := (hL k y).mp hy
          have hab := hc ⟨x,hxR⟩ ⟨y,hyR⟩
          rw [hxj,hyk] at hab
          by_cases hjk : j+1=k∨k+1=j <;> simp [hy,hjk,hab]
        · by_cases hjk : j+1=k∨k+1=j <;> simp [hy,hjk]
      unfold q
      rw [Finset.sum_congr rfl (fun x hx => congrArg Finset.card (hf x hx))]
      by_cases hjk : j+1=k∨k+1=j <;> simp [hjk,hcard,m,L]
    have row (j k : K) (z : ℕ)
        (h : ∀ x∈C j, (N x ∩ (C k : Set V)).ncard ≤ z) : q j k≤ m j*z := by
      unfold q
      calc
        _ ≤ ∑ _x ∈ C j, z := by
          refine sum_le_sum fun x hx => ?_
          have hset : ((C k).filter (G.Adj x) : Set V) = N x ∩ C k := by
            ext y
            simp [N, and_comm]
          simpa only [← hset, Set.ncard_coe_finset] using h x hx
        _ = _ := by simp [hcard]
    have hset (x : V) :
        ((N x\R)\N u = N x ∩ N v) ∧ ((N x\R)\N v = N x ∩ N u) := by
      constructor <;> ext y <;>
        simp only [Set.mem_sdiff, Set.mem_inter_iff, R, Set.mem_univ, true_and, Set.mem_union, not_not]
      · constructor
        · rintro ⟨⟨hy, h | h⟩, h'⟩
          · exact (h' h).elim
          · exact ⟨hy,h⟩
        · rintro ⟨hy,h⟩
          exact ⟨⟨hy,Or.inr h⟩,fun h' => Set.disjoint_left.mp hd h' h⟩
      · constructor
        · rintro ⟨⟨hy, h | h⟩, h'⟩
          · exact ⟨hy,h⟩
          · exact (h' h).elim
        · rintro ⟨hy,h⟩
          exact ⟨⟨hy,Or.inl h⟩,fun h' => Set.disjoint_left.mp hd h h'⟩
    have hqA (j : Fin 7) : q (L j) A ≤ s j*((n-1)/2-b-s (j+1)-s (j-1)) := by
      apply row (L j) A
      intro x hx
      obtain ⟨hr,hj⟩ := (hL j x).mp hx
      have h := root_cap ⟨x,hr⟩ v (Or.inr rfl)
      change 2*(b+((N x\R)\N v).ncard+s (c ⟨x,hr⟩+1)+s (c ⟨x,hr⟩-1))<n at h
      rw [(hset x).2,hj] at h
      rw [hA]
      omega
    have hqB (j : Fin 7) : q (L j) B ≤ s j*((n-1)/2-a-s (j+1)-s (j-1)) := by
      apply row (L j) B
      intro x hx
      obtain ⟨hr,hj⟩ := (hL j x).mp hx
      have h := root_cap ⟨x,hr⟩ u (Or.inl rfl)
      change 2*(a+((N x\R)\N u).ncard+s (c ⟨x,hr⟩+1)+s (c ⟨x,hr⟩-1))<n at h
      rw [(hset x).1,hj] at h
      rw [hB]
      omega
    have htot : (∑ j,∑ k,q j k) = 2*G.edgeSet.ncard := by
      have h : (∑ x : V,∑ y : V,if G.Adj x y then (1 : ℚ) else 0) =
          ∑ j,∑ k,(q j k : ℚ) := by
        simpa only [q,C,Nat.cast_sum,one_mul] using blockQuad G label (fun _ => 1)
      have hcardAdj (x : V) :
          (∑ y : V,if G.Adj x y then (1 : ℚ) else 0) = ((N x).ncard : ℚ) := by
        rw [ncard_neighborSet_eq_card_filter]
        simp
      simp_rw [hcardAdj] at h
      have heq : (∑ x : V,(N x).ncard) = 2*G.edgeSet.ncard := by
        exact (two_mul_edgeSet_ncard G).symm
      exact_mod_cast (h.symm.trans (by exact_mod_cast heq) :
        (∑ j,∑ k,(q j k : ℚ)) = 2*(G.edgeSet.ncard : ℚ))
    have hTcard : T.ncard=s i+s (i+2)+s (i+4) := by
      have hTset : T = (C (L i) : Set V) ∪ (C (L (i+2)) : Set V) ∪ (C (L (i+4)) : Set V) := by
        ext x
        simp only [T, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, hL]
        constructor
        · rintro ⟨hx,h | h | h⟩
          · exact Or.inl (Or.inl ⟨hx,h⟩)
          · exact Or.inl (Or.inr ⟨hx,h⟩)
          · exact Or.inr ⟨hx,h⟩
        · rintro ((⟨hx,h⟩ | ⟨hx,h⟩) | ⟨hx,h⟩)
          · exact ⟨hx,Or.inl h⟩
          · exact ⟨hx,Or.inr (Or.inl h)⟩
          · exact ⟨hx,Or.inr (Or.inr h)⟩
      have hdis (j k : Fin 7) (hjk : j ≠ k) :
          Disjoint (C (L j) : Set V) (C (L k) : Set V) :=
        Set.disjoint_left.mpr fun x hx hy => hjk (Sum.inl.inj ((hC _ x).mp hx |>.symm.trans ((hC _ x).mp hy)))
      have hneq : ∀ j : Fin 7,j≠j+2 ∧ j≠j+4 ∧ j+2≠j+4 := by decide
      obtain ⟨hi2,hi4,h24⟩ := hneq i
      have hd4 : Disjoint ((C (L i) : Set V) ∪ (C (L (i+2)) : Set V)) (C (L (i+4)) : Set V) :=
        Set.disjoint_left.mpr fun x hx hy => hx.elim
          (fun h => Set.disjoint_left.mp (hdis _ _ hi4) h hy)
          (fun h => Set.disjoint_left.mp (hdis _ _ h24) h hy)
      rw [hTset, Set.ncard_union_eq hd4, Set.ncard_union_eq (hdis _ _ hi2)]
      simp [hcard,m,L]
    have htri (j : Fin 7) : a+(s j+s (j+2)+s (j+4))<n/2 := by
      have h := hu j
      change a+s j+s (j+2)+s (j+4)<n/2 at h
      omega
    change (G.induce R).edgeSet.ncard=(∑ j,s j*s (j+1)) at he
    have hRlo : 3*n^2<500*(∑ j,s j*s (j+1)) := by
      rw [← he]
      exact hrlo
    have hRhi : 250*(∑ j,s j*s (j+1))<11*n^2 := by
      rw [← he]
      exact hrhi
    have htc : ∃ k,(∀ j,s j+s (j+2)+s (j+4)≤ s k+s (k+2)+s (k+4)) ∧
        n/2≤ b+(s k+s (k+2)+s (k+4)) := by
      refine ⟨i,?_,?_⟩
      · intro j
        have hj := hmaxT j
        change s j+s (j+2)+s (j+4) ≤ T.ncard at hj
        rwa [hTcard] at hj
      · change n/2≤ b+T.ncard at hcover
        rwa [hTcard] at hcover
    refine hlarge n a b G.edgeSet.ncard s q hn24 hord (hdeg v) hdu hheavy hsum
      htotal hspos helo hehi htot hRlo hRhi (fun j k => crossEdges_comm G (C j) (C k))
      (hdiag A (hA ▸ G.isIndepSet_neighborSet_of_triangleFree htf u))
      (hdiag B (hB ▸ G.isIndepSet_neighborSet_of_triangleFree htf v))
      (hq A B) hqL hqA hqB htri hp htc ?_
    intro w hw hm
    have hwgt : (↑(n/2) : ℚ)≤∑ x,w (label x) := by
      rw [blockWeight label]
      change (↑(n/2) : ℚ)≤∑ j,w j*(#(C j) : ℚ)
      simpa only [hcard,mul_comm] using hm
    have h := cut (fun x => w (label x)) (fun x => hw (label x)) hwgt
    rw [blockQuad] at h
    simpa only [q,C,Nat.cast_sum] using h
  have hb2 (j : Fin 7) : s j+s (j+2) ≤ n/2-b-1 := by
    have hne : ∀ k : Fin 7,k≠k+2 ∧ k+1≠k+2 ∧ (k+2)+1≠k := by decide
    obtain ⟨h0,h1,h2⟩ := hne j
    have h := hp j (j+2) h0 h1 h2
    change b+s j+s (j+2)<n/2 at h
    omega
  have ha3 (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ n/2-a-1 := by
    have h := hu j
    change a+s j+s (j+2)+s (j+4)<n/2 at h
    omega
  have hs_shift (k : Fin 7) : (∑ j,s (j+k))=r := Equiv.sum_comp (Equiv.addRight k) s
  have hb_sum : 2*r ≤ 7*(n/2-b-1) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7))) fun j _ => hb2 j
    rw [Finset.sum_add_distrib, hs_shift 2] at h
    simpa [r, two_mul, mul_comm] using h
  have ha_sum : 3*r ≤ 7*(n/2-a-1) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7))) fun j _ => ha3 j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs_shift 2, hs_shift 4] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change r+r+r ≤ 7*(n/2-a-1) at h
    omega
  have hsub : T ⊆ R := fun _ hx => hx.choose
  have hdisT : Disjoint T (N v) := Set.disjoint_left.mpr fun _ hx hy => (hsub hx).2 (Or.inr hy)
  have hT : G.IsIndepSet T := by
    rintro x ⟨hx,hcx⟩ y ⟨hy,hcy⟩ _ hadj
    have noAdj : ∀ j l m : Fin 7, (l=j∨l=j+2∨l=j+4) → (m=j∨m=j+2∨m=j+4) →
        ¬(l+1=m∨m+1=l) := by decide
    exact noAdj i _ _ hcx hcy ((hc ⟨x,hx⟩ ⟨y,hy⟩).mp hadj)
  have hrow (x : V) (hx : x∈T) : (N x ∩ N v).ncard ≤ (n-1)/2-a-2 := by
    let y : R := ⟨x,hsub hx⟩
    have hset : (N x\R)\N u = N x ∩ N v := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, R, Set.mem_univ, true_and, Set.mem_union,
        not_not]
      constructor
      · rintro ⟨⟨hz, hzu | hzv⟩, hnu⟩
        · exact (hnu hzu).elim
        · exact ⟨hz, hzv⟩
      · rintro ⟨hz, hzv⟩
        exact ⟨⟨hz, Or.inr hzv⟩, fun hzu => Set.disjoint_left.mp hd hzu hzv⟩
    have h := root_cap y u (Or.inl rfl)
    change 2*(a+((N x\R)\N u).ncard+s (c y+1)+s (c y-1))<n at h
    rw [hset] at h
    have h1 := hspos (c y+1)
    have h2 := hspos (c y-1)
    omega
  have hbound := bipartite_bound G (N v) T ((n-1)/2-a-2) hdisT hT
    (G.isIndepSet_neighborSet_of_triangleFree htf v) hrow
  change n^2*T.ncard<50*(G.induce (N v∪T)).edgeSet.ncard*(n/2-b) at hcut
  have hprod := Nat.mul_le_mul_right (n/2-b) (Nat.mul_le_mul_left 50 hbound)
  have hlt := hcut.trans_le hprod
  have hlt' : n^2*T.ncard < (50*((n-1)/2-a-2)*(n/2-b))*T.ncard := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hlt
  have hineq := Nat.lt_of_mul_lt_mul_right hlt'
  exact hsmall n a b s (by omega) (by omega) hord (hdeg v) hdu hheavy hsum
    htotal hspos hb_sum ha_sum hp hineq

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
