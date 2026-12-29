import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Split the unused neighbors of the endpoint by color. Take the color-one
block first, and average over subsets of the block that fills the cut.
The original weighted inequality still applies to the whole unused neighborhood.
-/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  simp only [crossEdges, Finset.sum_union hd]

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G B₁ B₂ A hd, crossEdges_comm, crossEdges_comm G B₂ A]

private lemma crossEdges_eq_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card := by
  rw [crossEdges_comm]; dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.filter_congr fun a _ => G.adj_comm b a)

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = crossEdges G S S := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  dsimp only [crossEdges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma induce_union_indep_right_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hdisj : Disjoint S U) (hU : G.IsIndepSet (U : Set V)) :
    (G.induce ((S ∪ U : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
  have h1 := two_mul_induce_edgeSet_ncard G (S ∪ U)
  have h2 := two_mul_induce_edgeSet_ncard G S
  have hU0 : crossEdges G U U = 0 := crossEdges_indep_eq_zero G U U (by simpa using hU)
  rw [crossEdges_union_left G S U (S ∪ U) hdisj, crossEdges_union_right G S S U hdisj,
    crossEdges_union_right G U S U hdisj, hU0, crossEdges_comm G U S] at h1
  omega

private lemma appearances {V : Type} [DecidableEq V] (T : Finset V) (m : ℕ)
    (t : V) (ht : t ∈ T) :
    #T * #((T.powersetCard m).filter (fun U => t ∈ U)) = m * (#T).choose m := by
  cases m with
  | zero => simp
  | succ m =>
    have h := Finset.card_filter_powersetCard_subset {t} T (m+1)
      (Finset.singleton_subset_iff.mpr ht) (by simp)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, Nat.add_sub_cancel] at h
    rw [h]
    have hrec := Nat.add_one_mul_choose_eq (#T-1) m
    rw [Nat.sub_add_cancel (Finset.card_pos.mpr ⟨t, ht⟩)] at hrec
    simpa [Nat.mul_comm] using hrec

private lemma extend_by_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (hd : Disjoint S T) (hi : G.IsIndepSet (T : Set V))
    (hs : #S < Fintype.card V/2) (hst : Fintype.card V/2 ≤ #S + #T)
    (hf : ∀ U : Set V, Fintype.card V/2 ≤ U.ncard →
      Fintype.card V^2 < 50*(G.induce U).edgeSet.ncard) :
    let n := Fintype.card V
    let k := n/2
    let E U := (G.induce (U : Set V)).edgeSet.ncard
    n^2*#T < 50*((#S+#T-k)*E S+(k-#S)*E (S∪T)) := by
  dsimp only
  rw [← Finset.coe_union]
  let n := Fintype.card V
  let k := n/2
  let m := k-#S
  let E (U : Finset V) := (G.induce (U : Set V)).edgeSet.ncard
  have hm : m ≤ #T := by omega
  have ht : 0 < #T := by omega
  have hss : ∀ U ∈ T.powersetCard m, n^2 < 50*(E S+crossEdges G S U) := by
    intro U hU
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
    have hd' : Disjoint S U := Disjoint.mono_right hsub hd
    have hu := hf (↑(S∪U)) (by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hd', hcard]
      omega)
    rwa [induce_union_indep_right_edge_ncard G S U hd' (hi.mono hsub)] at hu
  have ha : (#T).choose m * n^2 <
      50*((#T).choose m * E S+∑ U ∈ T.powersetCard m, crossEdges G S U) := by
    have hc := Nat.choose_pos hm
    have h := Finset.sum_lt_sum_of_nonempty
      (show (T.powersetCard m).Nonempty from
        Finset.card_pos.mp (by rwa [Finset.card_powersetCard])) hss
    simpa only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_add_distrib] using h
  have hb : #T * (∑ U ∈ T.powersetCard m, crossEdges G S U) =
      m * (#T).choose m * crossEdges G S T := by
    have hswap : ∑ U ∈ T.powersetCard m, crossEdges G S U =
        ∑ t ∈ T, (S.filter (fun s => G.Adj s t)).card *
          #((T.powersetCard m).filter (fun U => t ∈ U)) := by
      simp_rw [crossEdges_eq_sum_right]
      have hstep : ∑ U ∈ T.powersetCard m, ∑ t ∈ U, (S.filter (fun s => G.Adj s t)).card =
          ∑ U ∈ T.powersetCard m, ∑ t ∈ T, if t ∈ U then (S.filter (fun s => G.Adj s t)).card else 0 := by
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hswap, Finset.mul_sum, crossEdges_eq_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht' => ?_
    rw [← mul_left_comm, appearances T m t ht', mul_comm]
  have hc := Nat.mul_lt_mul_of_pos_left ha ht
  rw [Nat.mul_left_comm #T 50, Nat.mul_add, hb] at hc
  have h' : (#T).choose m * (#T*n^2) <
      (#T).choose m * (50*(#T*E S+m*crossEdges G S T)) := by
    convert hc using 1 <;> ring
  have hcut := Nat.lt_of_mul_lt_mul_left h'
  have hsum : #S+#T-k+m = #T := by omega
  have hrew : 50*((#S+#T-k)*E S+m*E (S∪T)) =
      50*(#T*E S+m*crossEdges G S T) := by
    have hE : E (S∪T) = E S + crossEdges G S T :=
      induce_union_indep_right_edge_ncard G S T hd hi
    rw [hE]
    calc
      _ = 50*((#S+#T-k+m)*E S+m*crossEdges G S T) := by ring
      _ = _ := by rw [hsum]
  change n^2*#T < 50*((#S+#T-k)*E S+m*E (S∪T))
  rw [hrew]
  simpa only [mul_comm (n^2) #T] using hcut

private lemma extend {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Set V)
    (hd : Disjoint S T) (hi : G.IsIndepSet T)
    (hs : S.ncard < Fintype.card V/2) (hst : Fintype.card V/2 ≤ S.ncard+T.ncard)
    (hf : ∀ U : Set V, Fintype.card V/2 ≤ U.ncard →
      Fintype.card V^2 < 50*(G.induce U).edgeSet.ncard) :
    Fintype.card V^2*T.ncard <
      50*((S.ncard+T.ncard-Fintype.card V/2)*(G.induce S).edgeSet.ncard+
        (Fintype.card V/2-S.ncard)*(G.induce (S∪T)).edgeSet.ncard) := by
  classical
  have h := extend_by_subset G S.toFinset T.toFinset
      (by simpa using hd) (by simpa only [Set.coe_toFinset]) (by simpa only [← Set.ncard_eq_toFinset_card'] using hs)
      (by simpa only [← Set.ncard_eq_toFinset_card'] using hst) hf
  change Fintype.card V^2 * T.toFinset.card <
    50 * ((S.toFinset.card + T.toFinset.card - Fintype.card V/2) *
      (G.induce (S.toFinset : Set V)).edgeSet.ncard +
      (Fintype.card V/2 - S.toFinset.card) *
      (G.induce ((S.toFinset : Set V) ∪ (T.toFinset : Set V))).edgeSet.ncard) at h
  rw [show (S.toFinset : Set V) = S from Set.coe_toFinset S,
    show (T.toFinset : Set V) = T from Set.coe_toFinset T] at h
  simpa only [← Set.ncard_eq_toFinset_card'] using h

def H1 : Prop :=
∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
  let n := Fintype.card V
  let k := n/2
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let e := G.edgeSet.ncard
  let C i := {x | c x = i}
  let a i := (C i).ncard
  let R := Set.univ \ (N u ∪ N v)
  let S := C 0∪N x
  let A := N u \ N x
  let P := A∩C 1
  let U := S∪P
  G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
  11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
  (∀ x y, G.Adj x y → c x ≠ c y) →
  a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
  c u = 0 → c v = 1 →
  (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2) + n^3 →
  3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∃ x, 4*d x < n) →
  (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
  G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
    n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
    G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
  (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
    2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
  (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
  (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
  G.IsIndepSet R →
  (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
    5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
  x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
  2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
  n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
  c x = 0 →
  (∀ S, k ≤ S.ncard → n^2 < 50*E S) →
  S.ncard < k →
  n^2*A.ncard < 50*((a 0+d u-k)*E S+(k-S.ncard)*E (C 0∪N u)) →
  k ≤ U.ncard →
  n^2*P.ncard < 50*((U.ncard-k)*E S+(k-S.ncard)*E U) → False

def H2 : Prop :=
∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
  let n := Fintype.card V
  let k := n/2
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let e := G.edgeSet.ncard
  let C i := {x | c x = i}
  let a i := (C i).ncard
  let R := Set.univ \ (N u ∪ N v)
  let S := C 0∪N x
  let A := N u \ N x
  let P := A∩C 1
  let U := S∪P
  G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
  11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
  (∀ x y, G.Adj x y → c x ≠ c y) →
  a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
  c u = 0 → c v = 1 →
  (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2) + n^3 →
  3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∃ x, 4*d x < n) →
  (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
  G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
    n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
    G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
  (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
    2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
  (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
  (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
  G.IsIndepSet R →
  (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
    5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
  x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
  2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
  n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
  c x = 0 →
  (∀ S, k ≤ S.ncard → n^2 < 50*E S) →
  S.ncard < k →
  n^2*A.ncard < 50*((a 0+d u-k)*E S+(k-S.ncard)*E (C 0∪N u)) →
  U.ncard < k →
  n^2*(A \ P).ncard < 50*((a 0+d u-k)*E U+(k-U.ncard)*E (C 0∪N u)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 V _ G c u v x n k N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu
    hmax hlight htriple hC4 hrem hdeg hb hR hexpand hx hsub hsmall hcut hmass hcx
    hdense b hshort hw
  let S := C 0 ∪ N x
  let A := N u \ N x
  let P := A ∩ C 1
  let U := S ∪ P
  let Q := A \ P
  have hclass (z : V) (hz : c z = 0) : Disjoint (C 0) (N z) :=
    Set.disjoint_left.mpr fun y hy hyN => hc z y hyN (hz.trans hy.symm)
  have hS : S.ncard = a 0+d x := Set.ncard_union_eq (hclass x hcx)
  have hA : A.ncard = b := Set.ncard_sdiff hsub
  have hd : Disjoint S A := Set.disjoint_left.mpr fun y hy hyA =>
    hy.elim (fun hyC => Set.disjoint_left.mp (hclass u hu) hyC hyA.1) hyA.2
  have hi : G.IsIndepSet A := by
    intro y hy z hz _ hyz
    exact not_adj_of_cliqueFree_three hTF (show G.Adj u y from hy.1).symm
      (show G.Adj u z from hz.1) hyz
  have hP : P ⊆ A := Set.inter_subset_left
  have hU : U.ncard = S.ncard+P.ncard := Set.ncard_union_eq (hd.mono_right hP)
  have hST : S ∪ A = C 0 ∪ N u := by
    ext y
    constructor
    · rintro ((hy | hy) | hy)
      · exact Or.inl hy
      · exact Or.inr (hsub hy)
      · exact Or.inr hy.1
    · rintro (hy | hy)
      · exact Or.inl (Or.inl hy)
      · by_cases hyx : y ∈ N x
        · exact Or.inl (Or.inr hyx)
        · exact Or.inr ⟨hy, hyx⟩
  have hshort' : S.ncard < k := by omega
  have hweighted : n^2*A.ncard < 50*((a 0+d u-k)*E S+(k-S.ncard)*E (C 0∪N u)) := by
    rw [hA, hS, show k-(a 0+d x) = k-a 0-d x by omega]
    exact hw
  have hcap : k ≤ a 0+d u := by
    have htot : a 0+a 1+a 2 = n := by
      let F : Fin 3 → Finset V := fun i => Finset.univ.filter (fun y => c y = i)
      have hF (i : Fin 3) : a i = (F i).card := by
        have he : C i = (F i : Set V) := by ext y; simp [C, F]
        change (C i).ncard = _
        rw [he, Set.ncard_coe_finset]
      simp only [hF]
      have he := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset V) (Finset.univ : Finset (Fin 3)) c
      simpa [F, Fin.sum_univ_three, n] using he
    omega
  by_cases hh : k ≤ U.ncard
  · have he := extend G S P (hd.mono_right hP) (hi.mono hP) hshort'
      (by omega) hdense
    change n^2*P.ncard < 50*((S.ncard+P.ncard-k)*E S+(k-S.ncard)*E U) at he
    rw [← hU] at he
    exact h1 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple hC4
      hrem hdeg hb hR hexpand
      hx hsub hsmall hcut hmass hcx hdense hshort' hweighted hh he
  · have hq : Q ⊆ A := Set.sdiff_subset
    have hD : Disjoint U Q := Set.disjoint_left.mpr fun y hy hyQ =>
      hy.elim (fun hyS => Set.disjoint_left.mp hd hyS hyQ.1) hyQ.2
    have hUQ : U∪Q = C 0∪N u := by
      change (S∪P)∪(A \ P) = C 0∪N u
      rw [Set.union_assoc, Set.union_sdiff_self, Set.union_eq_right.mpr hP, hST]
    have hcard : U.ncard+Q.ncard = a 0+d u := by
      rw [← Set.ncard_union_eq hD, hUQ, Set.ncard_union_eq (hclass u hu)]
    have he := extend G U Q hD (hi.mono hq) (by omega) (by omega) hdense
    change n^2*Q.ncard < 50*((U.ncard+Q.ncard-k)*E U+(k-U.ncard)*E (U∪Q)) at he
    rw [hcard, hUQ] at he
    exact h2 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple hC4
      hrem hdeg hb hR hexpand
      hx hsub hsmall hcut hmass hcx hdense hshort' hweighted (lt_of_not_ge hh) he

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
