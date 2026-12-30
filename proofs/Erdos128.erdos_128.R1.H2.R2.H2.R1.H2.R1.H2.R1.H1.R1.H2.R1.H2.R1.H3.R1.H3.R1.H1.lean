import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_Proof
namespace Helpers

/- ## Section 1: Graph edge counting and cleared-denominator fractional sparse-half cut -/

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

private lemma crossEdges_empty_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : crossEdges G ∅ B = 0 := by
  simp [crossEdges]

private lemma crossEdges_empty_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : crossEdges G A ∅ = 0 := by
  simp [crossEdges]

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

private lemma induce_union_indep_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = crossEdges G A B := by
  rw [induce_union_indep_right_edge_ncard G A B hdisj hB]
  have hA0 : crossEdges G A A = 0 := crossEdges_indep_eq_zero G A A (by simpa using hA)
  have h2 := two_mul_induce_edgeSet_ncard G A
  omega

private lemma four_color_edge_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.Coloring (Fin 4)) :
    let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
    G.edgeSet.ncard =
      crossEdges G (Cf 0) (Cf 1) + crossEdges G (Cf 0) (Cf 2) + crossEdges G (Cf 0) (Cf 3) +
      crossEdges G (Cf 1) (Cf 2) + crossEdges G (Cf 1) (Cf 3) + crossEdges G (Cf 2) (Cf 3) := by
  intro Cf
  have hind : ∀ i : Fin 4, G.IsIndepSet (Cf i : Set V) := fun i x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (Cf i) (Cf j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  have huniv : ((Cf 0 ∪ Cf 1 ∪ Cf 2 ∪ Cf 3 : Finset V) : Set V) = Set.univ := by
    ext w; simp only [Cf, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    generalize h : col w = k; fin_cases k <;> simp [h]
  have heq_univ : G.edgeSet.ncard = (G.induce ((Cf 0 ∪ Cf 1 ∪ Cf 2 ∪ Cf 3 : Finset V) : Set V)).edgeSet.ncard := by
    rw [huniv]
    symm
    refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he; rcases e with ⟨⟨x, _⟩, ⟨y, _⟩⟩; exact he
    · intro e₁ e₂ _ _ h
      rcases e₁ with ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩; rcases e₂ with ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩
      simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · intro e he; rcases e with ⟨x, y⟩
      exact ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), he, rfl⟩
  rw [heq_univ]
  rw [induce_union_indep_right_edge_ncard G (Cf 0 ∪ Cf 1 ∪ Cf 2) (Cf 3)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 3 (by decide), hdisj 1 3 (by decide)⟩, hdisj 2 3 (by decide)⟩)
    (hind 3)]
  rw [induce_union_indep_right_edge_ncard G (Cf 0 ∪ Cf 1) (Cf 2)
    (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩)
    (hind 2)]
  rw [induce_union_indep_edge_ncard G (Cf 0) (Cf 1) (hdisj 0 1 (by decide)) (hind 0) (hind 1)]
  rw [crossEdges_union_left G (Cf 0 ∪ Cf 1) (Cf 2) (Cf 3)
    (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩)]
  rw [crossEdges_union_left G (Cf 0) (Cf 1) (Cf 3) (hdisj 0 1 (by decide))]
  rw [crossEdges_union_left G (Cf 0) (Cf 1) (Cf 2) (hdisj 0 1 (by decide))]
  omega

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    (T : Finset V) (k : ℕ) (t : V) (ht : t ∈ T) :
    #T * #((T.powersetCard k).filter (fun U => t ∈ U)) = k * (#T).choose k := by
  cases k with
  | zero =>
    have hempty : (T.powersetCard 0).filter (fun U => t ∈ U) = ∅ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro ⟨_, h0⟩ hmem; subst h0; exact Finset.notMem_empty t hmem
    rw [hempty]; simp
  | succ k' =>
    have hcard : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) = (#T - 1).choose k' := by
      have hbij : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) =
          #((T.erase t).powersetCard k') := by
        refine Finset.card_bij (fun U _ => U.erase t) ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
          exact ⟨Finset.erase_subset_erase t hU.1.1, by rw [Finset.card_erase_of_mem hU.2, hU.1.2]; omega⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter] at hU₁ hU₂
          rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
        · intro W hW
          simp only [Finset.mem_powersetCard] at hW
          have hnt : t ∉ W := fun h => (Finset.notMem_erase t T) (hW.1 h)
          refine ⟨insert t W, ?_, Finset.erase_insert hnt⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset ht (hW.1.trans (Finset.erase_subset t T)),
            by rw [Finset.card_insert_of_notMem hnt, hW.2]⟩, Finset.mem_insert_self t W⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ht]
    rw [hcard]
    have hTpos : 1 ≤ #T := Finset.card_pos.mpr ⟨t, ht⟩
    have hrec := Nat.add_one_mul_choose_eq (#T - 1) k'
    have hsub : #T - 1 + 1 = #T := by omega
    rw [hsub] at hrec
    linarith

private lemma fractional_sparse_half_cleared {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S T : Finset V) (hdisj : Disjoint S T) (hTind : G.IsIndepSet (T : Set V))
    (hS : 2 * #S ≤ Fintype.card V) (hST : Fintype.card V ≤ 2 * (#S + #T)) :
    let n : ℚ := Fintype.card V
    let wS : ℚ := (#S : ℚ) / n
    let wT : ℚ := (#T : ℚ) / n
    50 * (wT * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
          (1 / 2 - wS) * ((crossEdges G S T : ℚ) / n ^ 2)) ≥ wT := by
  intro n wS wT
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  by_cases hT0 : #T = 0
  · have hwT : wT = 0 := by dsimp [wT]; rw [hT0]; simp
    have h12S : 0 ≤ 1 / 2 - wS := by
      dsimp [wS]; rw [sub_nonneg, div_le_iff₀ hn_q]
      have : (2 * #S : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast hS
      linarith
    rw [hwT]; simp only [zero_mul, zero_div, zero_add]
    positivity
  · have hTpos : 0 < #T := Nat.pos_of_ne_zero hT0
    set k : ℕ := Fintype.card V / 2 - #S
    have hk_le : k ≤ #T := by omega
    have hch_pos : 0 < (#T).choose k := Nat.choose_pos hk_le
    have hU_bound : ∀ U ∈ T.powersetCard k,
        Fintype.card V ^ 2 ≤ 50 * ((G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U) := by
      intro U hU
      simp only [Finset.mem_powersetCard] at hU
      have hSU_disj : Disjoint S U := Disjoint.mono_right hU.1 hdisj
      have hU_ind : G.IsIndepSet (U : Set V) := fun x hx y hy hne hxy =>
        hTind (hU.1 hx) (hU.1 hy) hne hxy
      have hcard_SU : ((S ∪ U : Finset V) : Set V).ncard = Fintype.card V / 2 := by
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hSU_disj, hU.2]; omega
      have hhalf : 2 * ((S ∪ U : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
        rw [hcard_SU]; omega
      have hgt := hH ((S ∪ U : Finset V) : Set V) hhalf
      rw [induce_union_indep_right_edge_ncard G S U hSU_disj hU_ind] at hgt
      omega
    have hsum_le : (#T).choose k * Fintype.card V ^ 2 ≤
        50 * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard +
              ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have h1 := Finset.sum_le_sum hU_bound
      simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib] at h1
      exact h1
    have hdouble : #T * ∑ U ∈ T.powersetCard k, crossEdges G S U =
        k * (#T).choose k * crossEdges G S T := by
      have hswap : ∑ U ∈ T.powersetCard k, crossEdges G S U =
          ∑ t ∈ T, (S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)) := by
        simp_rw [crossEdges_eq_sum_right]
        have hstep : ∑ U ∈ T.powersetCard k, ∑ t ∈ U, (S.filter (fun s => G.Adj s t)).card =
            ∑ U ∈ T.powersetCard k, ∑ t ∈ T, if t ∈ U then (S.filter (fun s => G.Adj s t)).card else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ t ∈ T,
          #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U))) =
          k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by
        intro t ht
        have hc := card_powersetCard_filter_mem T k t ht
        calc #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)))
            = (S.filter (fun s => G.Adj s t)).card * (#T * #((T.powersetCard k).filter (fun U => t ∈ U))) := by ring
          _ = (S.filter (fun s => G.Adj s t)).card * (k * (#T).choose k) := by rw [hc]
          _ = k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← crossEdges_eq_sum_right]
    have hmulT : #T * ((#T).choose k * Fintype.card V ^ 2) ≤
        50 * (#T * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard) +
              #T * ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have := Nat.mul_le_mul_left (#T) hsum_le
      linarith
    rw [hdouble] at hmulT
    have hnat : #T * Fintype.card V ^ 2 ≤
        50 * (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T) := by
      have hfac : (#T).choose k * (#T * Fintype.card V ^ 2) ≤
          (#T).choose k * (50 * (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hfac hch_pos
    have hq : (#T : ℚ) * n ^ 2 ≤
        50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (k : ℚ) * (crossEdges G S T : ℚ)) := by
      dsimp only [n]; exact_mod_cast hnat
    have hk_le_q : (k : ℚ) ≤ n / 2 - (#S : ℚ) := by
      have : 2 * (k + #S) ≤ Fintype.card V := by omega
      have : (2 * (k + #S) : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast this
      linarith
    have hcr_nn : (0 : ℚ) ≤ (crossEdges G S T : ℚ) := by positivity
    have hq2 : (#T : ℚ) * n ^ 2 ≤
        50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (n / 2 - (#S : ℚ)) * (crossEdges G S T : ℚ)) := by
      nlinarith only [hq, hk_le_q, hcr_nn]
    have hn3 : (0 : ℚ) < n ^ 3 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq2 hn3.le
    have hL : (#T : ℚ) * n ^ 2 / n ^ 3 = wT := by dsimp [wT]; field_simp [hn_q.ne']
    have hR : 50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (n / 2 - (#S : ℚ)) * (crossEdges G S T : ℚ)) / n ^ 3 =
              50 * (wT * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
              (1 / 2 - wS) * ((crossEdges G S T : ℚ) / n ^ 2)) := by
      dsimp [wT, wS]; field_simp [hn_q.ne']; try ring
    linarith

/- ## Section 3: Exact Integer Degree-2 Putinar-SOS PreCut Leaf Verifier -/

private structure V7 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  deriving DecidableEq

private def zeroV7 : V7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
private def addV7 (a b : V7) : V7 := ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4, a.c5+b.c5, a.c6+b.c6⟩
private def negV7 (a : V7) : V7 := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6⟩
private def scaleV7 (c : ℤ) (a : V7) : V7 := ⟨c*a.c0, c*a.c1, c*a.c2, c*a.c3, c*a.c4, c*a.c5, c*a.c6⟩
private def x7ToV7 (a0 a1 a2 a3 a4 a5 a6 const : ℤ) : V7 :=
  ⟨const + a6, a0 - a6, a1 - a6, a2 - a6, a3 - a6, a4 - a6, a5 - a6⟩

private def evalLin (v : V7) (z0 z1 z2 z3 z4 z5 : ℚ) : ℚ :=
  (v.c0 : ℚ) + (v.c1 : ℚ) * z0 + (v.c2 : ℚ) * z1 + (v.c3 : ℚ) * z2 +
    (v.c4 : ℚ) * z3 + (v.c5 : ℚ) * z4 + (v.c6 : ℚ) * z5

private lemma evalLin_zero (z0 z1 z2 z3 z4 z5 : ℚ) : evalLin zeroV7 z0 z1 z2 z3 z4 z5 = 0 := by
  simp [evalLin, zeroV7]
private lemma evalLin_add (a b : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (addV7 a b) z0 z1 z2 z3 z4 z5 = evalLin a z0 z1 z2 z3 z4 z5 + evalLin b z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, addV7]; push_cast; ring
private lemma evalLin_neg (a : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (negV7 a) z0 z1 z2 z3 z4 z5 = -evalLin a z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, negV7]; push_cast; ring
private lemma evalLin_scale (c : ℤ) (a : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (scaleV7 c a) z0 z1 z2 z3 z4 z5 = (c : ℚ) * evalLin a z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, scaleV7]; push_cast; ring
private lemma evalLin_x7ToV7 (a0 a1 a2 a3 a4 a5 a6 const : ℤ) (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hsum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1) :
    evalLin (x7ToV7 a0 a1 a2 a3 a4 a5 a6 const) z0 z1 z2 z3 z4 z5 =
      (const : ℚ) + (a0 : ℚ)*z0 + (a1 : ℚ)*z1 + (a2 : ℚ)*z2 + (a3 : ℚ)*z3 +
        (a4 : ℚ)*z4 + (a5 : ℚ)*z5 + (a6 : ℚ)*z6 := by
  have hz6 : z6 = 1 - z0 - z1 - z2 - z3 - z4 - z5 := by linarith only [hsum]
  rw [hz6]; simp [evalLin, x7ToV7]; push_cast; ring

private structure V28 where
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  q3 : ℤ
  q4 : ℤ
  q5 : ℤ
  q6 : ℤ
  q7 : ℤ
  q8 : ℤ
  q9 : ℤ
  q10 : ℤ
  q11 : ℤ
  q12 : ℤ
  q13 : ℤ
  q14 : ℤ
  q15 : ℤ
  q16 : ℤ
  q17 : ℤ
  q18 : ℤ
  q19 : ℤ
  q20 : ℤ
  q21 : ℤ
  q22 : ℤ
  q23 : ℤ
  q24 : ℤ
  q25 : ℤ
  q26 : ℤ
  q27 : ℤ
  deriving DecidableEq

private def zeroV28 : V28 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def constV28 (k : ℤ) : V28 := ⟨k, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def addV28 (a b : V28) : V28 := ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3, a.q4 + b.q4, a.q5 + b.q5, a.q6 + b.q6, a.q7 + b.q7, a.q8 + b.q8, a.q9 + b.q9, a.q10 + b.q10, a.q11 + b.q11, a.q12 + b.q12, a.q13 + b.q13, a.q14 + b.q14, a.q15 + b.q15, a.q16 + b.q16, a.q17 + b.q17, a.q18 + b.q18, a.q19 + b.q19, a.q20 + b.q20, a.q21 + b.q21, a.q22 + b.q22, a.q23 + b.q23, a.q24 + b.q24, a.q25 + b.q25, a.q26 + b.q26, a.q27 + b.q27⟩
private def subV28 (a b : V28) : V28 := ⟨a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3, a.q4 - b.q4, a.q5 - b.q5, a.q6 - b.q6, a.q7 - b.q7, a.q8 - b.q8, a.q9 - b.q9, a.q10 - b.q10, a.q11 - b.q11, a.q12 - b.q12, a.q13 - b.q13, a.q14 - b.q14, a.q15 - b.q15, a.q16 - b.q16, a.q17 - b.q17, a.q18 - b.q18, a.q19 - b.q19, a.q20 - b.q20, a.q21 - b.q21, a.q22 - b.q22, a.q23 - b.q23, a.q24 - b.q24, a.q25 - b.q25, a.q26 - b.q26, a.q27 - b.q27⟩
private def scaleV28 (c : ℤ) (a : V28) : V28 := ⟨c * a.q0, c * a.q1, c * a.q2, c * a.q3, c * a.q4, c * a.q5, c * a.q6, c * a.q7, c * a.q8, c * a.q9, c * a.q10, c * a.q11, c * a.q12, c * a.q13, c * a.q14, c * a.q15, c * a.q16, c * a.q17, c * a.q18, c * a.q19, c * a.q20, c * a.q21, c * a.q22, c * a.q23, c * a.q24, c * a.q25, c * a.q26, c * a.q27⟩
private def prodV7 (a b : V7) : V28 := ⟨a.c0 * b.c0, a.c0 * b.c1 + b.c0 * a.c1, a.c0 * b.c2 + b.c0 * a.c2, a.c0 * b.c3 + b.c0 * a.c3, a.c0 * b.c4 + b.c0 * a.c4, a.c0 * b.c5 + b.c0 * a.c5, a.c0 * b.c6 + b.c0 * a.c6, a.c1 * b.c1, a.c1 * b.c2 + a.c2 * b.c1, a.c1 * b.c3 + a.c3 * b.c1, a.c1 * b.c4 + a.c4 * b.c1, a.c1 * b.c5 + a.c5 * b.c1, a.c1 * b.c6 + a.c6 * b.c1, a.c2 * b.c2, a.c2 * b.c3 + a.c3 * b.c2, a.c2 * b.c4 + a.c4 * b.c2, a.c2 * b.c5 + a.c5 * b.c2, a.c2 * b.c6 + a.c6 * b.c2, a.c3 * b.c3, a.c3 * b.c4 + a.c4 * b.c3, a.c3 * b.c5 + a.c5 * b.c3, a.c3 * b.c6 + a.c6 * b.c3, a.c4 * b.c4, a.c4 * b.c5 + a.c5 * b.c4, a.c4 * b.c6 + a.c6 * b.c4, a.c5 * b.c5, a.c5 * b.c6 + a.c6 * b.c5, a.c6 * b.c6⟩

private def evalPoly2 (p : V28) (z0 z1 z2 z3 z4 z5 : ℚ) : ℚ :=
  (p.q0 : ℚ) + (p.q1 : ℚ) * z0 + (p.q2 : ℚ) * z1 + (p.q3 : ℚ) * z2 + (p.q4 : ℚ) * z3 + (p.q5 : ℚ) * z4 + (p.q6 : ℚ) * z5 + (p.q7 : ℚ) * z0 * z0 + (p.q8 : ℚ) * z0 * z1 + (p.q9 : ℚ) * z0 * z2 + (p.q10 : ℚ) * z0 * z3 + (p.q11 : ℚ) * z0 * z4 + (p.q12 : ℚ) * z0 * z5 + (p.q13 : ℚ) * z1 * z1 + (p.q14 : ℚ) * z1 * z2 + (p.q15 : ℚ) * z1 * z3 + (p.q16 : ℚ) * z1 * z4 + (p.q17 : ℚ) * z1 * z5 + (p.q18 : ℚ) * z2 * z2 + (p.q19 : ℚ) * z2 * z3 + (p.q20 : ℚ) * z2 * z4 + (p.q21 : ℚ) * z2 * z5 + (p.q22 : ℚ) * z3 * z3 + (p.q23 : ℚ) * z3 * z4 + (p.q24 : ℚ) * z3 * z5 + (p.q25 : ℚ) * z4 * z4 + (p.q26 : ℚ) * z4 * z5 + (p.q27 : ℚ) * z5 * z5

private lemma evalPoly2_zero (z0 z1 z2 z3 z4 z5 : ℚ) : evalPoly2 zeroV28 z0 z1 z2 z3 z4 z5 = 0 := by
  simp [evalPoly2, zeroV28]
private lemma evalPoly2_const (k : ℤ) (z0 z1 z2 z3 z4 z5 : ℚ) : evalPoly2 (constV28 k) z0 z1 z2 z3 z4 z5 = (k : ℚ) := by
  simp [evalPoly2, constV28]
private lemma evalPoly2_add (a b : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (addV28 a b) z0 z1 z2 z3 z4 z5 = evalPoly2 a z0 z1 z2 z3 z4 z5 + evalPoly2 b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, addV28]; push_cast; ring
private lemma evalPoly2_sub (a b : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (subV28 a b) z0 z1 z2 z3 z4 z5 = evalPoly2 a z0 z1 z2 z3 z4 z5 - evalPoly2 b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, subV28]; push_cast; ring
private lemma evalPoly2_scale (c : ℤ) (a : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (scaleV28 c a) z0 z1 z2 z3 z4 z5 = (c : ℚ) * evalPoly2 a z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, scaleV28]; push_cast; ring
private lemma evalPoly2_prod (a b : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (prodV7 a b) z0 z1 z2 z3 z4 z5 = evalLin a z0 z1 z2 z3 z4 z5 * evalLin b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, evalLin, prodV7]; push_cast; ring

private def bit1000 (m i : Nat) : ℤ := if (m >>> i) &&& 1 == 1 then 1000 else 0
private def bitOn (m i : Nat) : Bool := (m >>> i) &&& 1 == 1
private def vec1000T (Tm : Nat) : V7 :=
  x7ToV7 (bit1000 Tm 0) (bit1000 Tm 1) (bit1000 Tm 2) (bit1000 Tm 3) (bit1000 Tm 4) (bit1000 Tm 5) (bit1000 Tm 6) 0
private def vec500m1000S (Sm : Nat) : V7 :=
  x7ToV7 (-bit1000 Sm 0) (-bit1000 Sm 1) (-bit1000 Sm 2) (-bit1000 Sm 3) (-bit1000 Sm 4) (-bit1000 Sm 5) (-bit1000 Sm 6) 500
private def vec1000STm500 (Sm Tm : Nat) : V7 :=
  x7ToV7 (bit1000 Sm 0 + bit1000 Tm 0) (bit1000 Sm 1 + bit1000 Tm 1) (bit1000 Sm 2 + bit1000 Tm 2)
    (bit1000 Sm 3 + bit1000 Tm 3) (bit1000 Sm 4 + bit1000 Tm 4) (bit1000 Sm 5 + bit1000 Tm 5)
    (bit1000 Sm 6 + bit1000 Tm 6) (-500)
private def vec1000A : V7 := x7ToV7 0 0 0 0 1000 1000 1000 0
private def vec1000A4 : V7 := x7ToV7 0 0 0 0 1000 0 0 0
private def vec1000A5 : V7 := x7ToV7 0 0 0 0 0 1000 0 0
private def vec1000A6 : V7 := x7ToV7 0 0 0 0 0 0 1000 0
private def vec5068m10000A : V7 := x7ToV7 0 0 0 0 (-10000) (-10000) (-10000) 5068
private def edgesOf (isSmall : Bool) : List (Nat × Nat × ℤ) :=
  if isSmall then [(0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 5, 1), (0, 6, 1), (1, 2, 2), (1, 3, 2), (1, 4, 1), (1, 6, 1), (2, 3, 2), (2, 4, 1), (2, 5, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1)] else [(0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 4, 1), (0, 5, 1), (0, 6, 1), (1, 2, 2), (1, 3, 2), (1, 5, 1), (1, 6, 1), (2, 3, 2), (2, 4, 1), (2, 6, 1), (3, 4, 1), (3, 5, 1)]
private def isIndepMask (isSmall : Bool) (Tm : Nat) : Bool :=
  (if isSmall then [1, 2, 4, 8, 16, 32, 64, 17, 34, 68, 112] else [1, 2, 4, 8, 16, 32, 64, 18, 36, 72, 112]).contains Tm
private def ceV7 (Sm Tm i j : Nat) : V7 :=
  if bitOn Sm i && bitOn Sm j then vec1000T Tm
  else if (bitOn Sm i && bitOn Tm j) || (bitOn Sm j && bitOn Tm i) then vec500m1000S Sm
  else zeroV7

private structure CutCert where
  Sm : Nat
  Tm : Nat
  dS : Nat
  fS : List (Nat × Nat)
  dST : Nat
  fST : List (Nat × Nat)
  alpha : List (Nat × Nat)

private def isSimplexNN (p : V28) : Bool :=
  (0 ≤ p.q0) &&
  (0 ≤ 2 * p.q0 + p.q1) && (0 ≤ 2 * p.q0 + p.q2) && (0 ≤ 2 * p.q0 + p.q3) &&
  (0 ≤ 2 * p.q0 + p.q4) && (0 ≤ 2 * p.q0 + p.q5) && (0 ≤ 2 * p.q0 + p.q6) &&
  (0 ≤ p.q0 + p.q1 + p.q7) && (0 ≤ p.q0 + p.q2 + p.q13) && (0 ≤ p.q0 + p.q3 + p.q18) &&
  (0 ≤ p.q0 + p.q4 + p.q22) && (0 ≤ p.q0 + p.q5 + p.q25) && (0 ≤ p.q0 + p.q6 + p.q27) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q2 + p.q8) && (0 ≤ 2 * p.q0 + p.q1 + p.q3 + p.q9) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q4 + p.q10) && (0 ≤ 2 * p.q0 + p.q1 + p.q5 + p.q11) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q6 + p.q12) && (0 ≤ 2 * p.q0 + p.q2 + p.q3 + p.q14) &&
  (0 ≤ 2 * p.q0 + p.q2 + p.q4 + p.q15) && (0 ≤ 2 * p.q0 + p.q2 + p.q5 + p.q16) &&
  (0 ≤ 2 * p.q0 + p.q2 + p.q6 + p.q17) && (0 ≤ 2 * p.q0 + p.q3 + p.q4 + p.q19) &&
  (0 ≤ 2 * p.q0 + p.q3 + p.q5 + p.q20) && (0 ≤ 2 * p.q0 + p.q3 + p.q6 + p.q21) &&
  (0 ≤ 2 * p.q0 + p.q4 + p.q5 + p.q23) && (0 ≤ 2 * p.q0 + p.q4 + p.q6 + p.q24) &&
  (0 ≤ 2 * p.q0 + p.q5 + p.q6 + p.q26)

private lemma evalPoly2_of_isSimplexNN (p : V28) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hchk : isSimplexNN p = true) :
    0 ≤ evalPoly2 p z0 z1 z2 z3 z4 z5 := by
  set z6 : ℚ := 1 - z0 - z1 - z2 - z3 - z4 - z5
  have hdecomp : evalPoly2 p z0 z1 z2 z3 z4 z5 =
      ((p.q0 : ℤ) : ℚ) * (z6 * z6) +
      ((2 * p.q0 + p.q1 : ℤ) : ℚ) * (z0 * z6) + ((2 * p.q0 + p.q2 : ℤ) : ℚ) * (z1 * z6) +
      ((2 * p.q0 + p.q3 : ℤ) : ℚ) * (z2 * z6) + ((2 * p.q0 + p.q4 : ℤ) : ℚ) * (z3 * z6) +
      ((2 * p.q0 + p.q5 : ℤ) : ℚ) * (z4 * z6) + ((2 * p.q0 + p.q6 : ℤ) : ℚ) * (z5 * z6) +
      ((p.q0 + p.q1 + p.q7 : ℤ) : ℚ) * (z0 * z0) + ((p.q0 + p.q2 + p.q13 : ℤ) : ℚ) * (z1 * z1) +
      ((p.q0 + p.q3 + p.q18 : ℤ) : ℚ) * (z2 * z2) + ((p.q0 + p.q4 + p.q22 : ℤ) : ℚ) * (z3 * z3) +
      ((p.q0 + p.q5 + p.q25 : ℤ) : ℚ) * (z4 * z4) + ((p.q0 + p.q6 + p.q27 : ℤ) : ℚ) * (z5 * z5) +
      ((2 * p.q0 + p.q1 + p.q2 + p.q8 : ℤ) : ℚ) * (z0 * z1) +
      ((2 * p.q0 + p.q1 + p.q3 + p.q9 : ℤ) : ℚ) * (z0 * z2) +
      ((2 * p.q0 + p.q1 + p.q4 + p.q10 : ℤ) : ℚ) * (z0 * z3) +
      ((2 * p.q0 + p.q1 + p.q5 + p.q11 : ℤ) : ℚ) * (z0 * z4) +
      ((2 * p.q0 + p.q1 + p.q6 + p.q12 : ℤ) : ℚ) * (z0 * z5) +
      ((2 * p.q0 + p.q2 + p.q3 + p.q14 : ℤ) : ℚ) * (z1 * z2) +
      ((2 * p.q0 + p.q2 + p.q4 + p.q15 : ℤ) : ℚ) * (z1 * z3) +
      ((2 * p.q0 + p.q2 + p.q5 + p.q16 : ℤ) : ℚ) * (z1 * z4) +
      ((2 * p.q0 + p.q2 + p.q6 + p.q17 : ℤ) : ℚ) * (z1 * z5) +
      ((2 * p.q0 + p.q3 + p.q4 + p.q19 : ℤ) : ℚ) * (z2 * z3) +
      ((2 * p.q0 + p.q3 + p.q5 + p.q20 : ℤ) : ℚ) * (z2 * z4) +
      ((2 * p.q0 + p.q3 + p.q6 + p.q21 : ℤ) : ℚ) * (z2 * z5) +
      ((2 * p.q0 + p.q4 + p.q5 + p.q23 : ℤ) : ℚ) * (z3 * z4) +
      ((2 * p.q0 + p.q4 + p.q6 + p.q24 : ℤ) : ℚ) * (z3 * z5) +
      ((2 * p.q0 + p.q5 + p.q6 + p.q26 : ℤ) : ℚ) * (z4 * z5) := by
    simp only [evalPoly2, z6]; push_cast; ring
  rw [hdecomp]
  simp only [isSimplexNN, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩
  have ht : ∀ {k : ℤ} {a b : ℚ}, 0 ≤ k → 0 ≤ a → 0 ≤ b → 0 ≤ (k : ℚ) * (a * b) :=
    fun hk ha hb => mul_nonneg ((by exact_mod_cast hk)) (mul_nonneg ha hb)
  have s0 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (ht h0 hz6 hz6) (ht h1 hz0 hz6)) (ht h2 hz1 hz6)) (ht h3 hz2 hz6)) (ht h4 hz3 hz6)) (ht h5 hz4 hz6)) (ht h6 hz5 hz6)
  have s1 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s0 (ht h7 hz0 hz0)) (ht h8 hz1 hz1)) (ht h9 hz2 hz2)) (ht h10 hz3 hz3)) (ht h11 hz4 hz4)) (ht h12 hz5 hz5)
  have s2 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s1 (ht h13 hz0 hz1)) (ht h14 hz0 hz2)) (ht h15 hz0 hz3)) (ht h16 hz0 hz4)) (ht h17 hz0 hz5)) (ht h18 hz1 hz2)
  have s3 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s2 (ht h19 hz1 hz3)) (ht h20 hz1 hz4)) (ht h21 hz1 hz5)) (ht h22 hz2 hz3)) (ht h23 hz2 hz4)) (ht h24 hz2 hz5)
  exact add_nonneg (add_nonneg (add_nonneg s3 (ht h25 hz3 hz4)) (ht h26 hz3 hz5)) (ht h27 hz4 hz5)

private def sumLin (G : List V7) (coeffs : List (Nat × Nat)) : V7 :=
  coeffs.foldl (fun acc kc => addV7 acc (scaleV7 (kc.2 : ℤ) (G.getD kc.1 zeroV7))) zeroV7
private def sumHandelman (G : List V7) (hs : List (Nat × Nat × Nat)) : V28 :=
  hs.foldl (fun acc ijc => addV28 acc (scaleV28 (ijc.2.2 : ℤ) (prodV7 (G.getD ijc.1 zeroV7) (G.getD ijc.2.1 zeroV7)))) zeroV28
private def sumSquares (qs : List (V7 × Nat)) : V28 :=
  qs.foldl (fun acc lc => addV28 acc (scaleV28 (lc.2 : ℤ) (prodV7 lc.1 lc.1))) zeroV28
private def sumNN (G : List V7) (hs : List (Nat × Nat × Nat)) (qs : List (V7 × Nat)) : V28 :=
  addV28 (sumHandelman G hs) (sumSquares qs)

private structure PreCut where
  Sm : Nat
  Tm : Nat
  uvT : V28
  uvS : V28

private def precompCuts (G : List V7) (cuts : List CutCert) : List PreCut :=
  cuts.map fun c =>
    let u := sumLin G c.alpha
    ⟨c.Sm, c.Tm, prodV7 u (vec1000T c.Tm), prodV7 u (vec500m1000S c.Sm)⟩

private def sumPreObj (pcs : List PreCut) : V28 :=
  pcs.foldl (fun acc pc => addV28 acc pc.uvT) zeroV28

private def sumPreEdge (pcs : List PreCut) (i j : Nat) : V28 :=
  pcs.foldl (fun acc pc =>
    if bitOn pc.Sm i && bitOn pc.Sm j then addV28 acc pc.uvT
    else if (bitOn pc.Sm i && bitOn pc.Tm j) || (bitOn pc.Sm j && bitOn pc.Tm i) then addV28 acc pc.uvS
    else acc) zeroV28

private def checkCutValid (isSmall : Bool) (G : List V7) (c : CutCert) : Bool :=
  (c.Sm &&& c.Tm == 0) && isIndepMask isSmall c.Tm && (0 < c.dS) && (0 < c.dST) &&
  (sumLin G c.fS == scaleV7 (c.dS : ℤ) (vec500m1000S c.Sm)) &&
  (sumLin G c.fST == scaleV7 (c.dST : ℤ) (vec1000STm500 c.Sm c.Tm))

private def checkEdgeCerts (G : List V7) (M_alpha : Nat) (betaPoly : V28) (mu4 mu5 mu6 : Nat) (pcs : List PreCut) :
    List (Nat × Nat × ℤ) → List (List (Nat × Nat × Nat) × List (V7 × Nat)) → Bool
  | [], [] => true
  | (i, j, we) :: es, (h_e, sq_e) :: cs =>
    let mu_e : Nat := (if i == 4 || j == 4 then mu4 else 0) +
                      (if i == 5 || j == 5 then mu5 else 0) +
                      (if i == 6 || j == 6 then mu6 else 0)
    let rhs_e := addV28 (constV28 ((we * (M_alpha : ℤ) + (mu_e : ℤ)) * 1000000)) betaPoly
    isSimplexNN (subV28 (subV28 rhs_e (sumPreEdge pcs i j)) (sumNN G h_e sq_e)) &&
    checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 pcs es cs
  | _, _ => false

private def unpackV7 (x : Nat) : V7 :=
  let c0 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c1 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c2 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c3 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c4 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c5 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c6 : ℤ := (x % 2048 : Nat) - 1024
  ⟨c0, c1, c2, c3, c4, c5, c6⟩

private def takeN : Nat → List Nat → List Nat × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := takeN n xs; (x :: a, r)
  | _ + 1, [] => ([], [])
private def decKV : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decKV n xs; ((x % 64, x / 64) :: a, r)
  | _ + 1, [] => ([], [])
private def decH : Nat → List Nat → List (Nat × Nat × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decH n xs; (((x / 64) % 64, x % 64, x / 4096) :: a, r)
  | _ + 1, [] => ([], [])
private def decSq (sqTbl : List V7) : Nat → List Nat → List (V7 × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decSq sqTbl n xs; ((sqTbl.getD (x % 64) zeroV7, x / 64) :: a, r)
  | _ + 1, [] => ([], [])
private def decFStbl : Nat → List Nat → List (Nat × Nat × List (Nat × Nat)) × List Nat
  | 0, xs => ([], xs)
  | n + 1, h :: len :: xs =>
    let (kv, r1) := decKV len xs
    let (rest, r2) := decFStbl n r1
    ((h % 128, h / 128, kv) :: rest, r2)
  | _ + 1, _ => ([], [])
private def decCuts (fSTbl : List (Nat × Nat × List (Nat × Nat))) : Nat → List Nat → List CutCert × List Nat
  | 0, xs => ([], xs)
  | n + 1, hdr :: lenFST :: xs =>
    let fid := hdr % 64
    let Tm := (hdr / 64) % 128
    let dST := hdr / 8192
    let (fST, r1) := decKV lenFST xs
    match r1 with
    | lenAl :: r2 =>
      let (al, r3) := decKV lenAl r2
      let (rest, r4) := decCuts fSTbl n r3
      let (Sm, dS, fS) := fSTbl.getD fid (0, 0, [])
      (⟨Sm, Tm, dS, fS, dST, fST, al⟩ :: rest, r4)
    | [] => ([], [])
  | _ + 1, _ => ([], [])
private def decEdges (sqTbl : List V7) : Nat → List Nat → List (List (Nat × Nat × Nat) × List (V7 × Nat)) × List Nat
  | 0, xs => ([], xs)
  | n + 1, lh :: xs =>
    let (he, r1) := decH lh xs
    match r1 with
    | lq :: r2 =>
      let (sqe, r3) := decSq sqTbl lq r2
      let (rest, r4) := decEdges sqTbl n r3
      ((he, sqe) :: rest, r4)
    | [] => ([], [])
  | _ + 1, _ => ([], [])

private def checkLeafCore (isSmall : Bool) (targetNum : ℤ) (G : List V7)
    (M_alpha : Nat) (beta_h : List (Nat × Nat × Nat)) (beta_sq : List (V7 × Nat))
    (mu4 mu5 mu6 : Nat) (cuts : List CutCert)
    (obj_h : List (Nat × Nat × Nat)) (obj_sq : List (V7 × Nat))
    (edge_certs : List (List (Nat × Nat × Nat) × List (V7 × Nat))) : Bool :=
  let pcs := precompCuts G cuts
  let betaPoly := sumNN G beta_h beta_sq
  let objLHS := addV28 (scaleV28 2000 (sumPreObj pcs))
                       (scaleV28 (20000 * (M_alpha : ℤ)) (prodV7 (G.getD 0 zeroV7) vec1000A))
  let objRHS := addV28 (constV28 (targetNum * 1000000 * (M_alpha : ℤ)))
               (addV28 (scaleV28 11335 betaPoly)
               (addV28 (scaleV28 (10000 * (mu4 : ℤ)) (prodV7 vec1000A4 vec5068m10000A))
               (addV28 (scaleV28 (10000 * (mu5 : ℤ)) (prodV7 vec1000A5 vec5068m10000A))
                       (scaleV28 (10000 * (mu6 : ℤ)) (prodV7 vec1000A6 vec5068m10000A)))))
  (0 < M_alpha) && cuts.all (checkCutValid isSmall G) &&
  isSimplexNN (subV28 (subV28 objLHS objRHS) (sumNN G obj_h obj_sq)) &&
  checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 pcs (edgesOf isSmall) edge_certs

private def checkLeafNats (isSmall : Bool) (targetNum : ℤ) (G : List V7) (xs : List Nat) : Bool :=
  match xs with
  | M_alpha :: mu4 :: mu5 :: mu6 :: nSq :: r0 =>
    let (sqRaw, r1) := takeN nSq r0
    let sqTbl := sqRaw.map unpackV7
    match r1 with
    | nFS :: r2 =>
      let (fSTbl, r3) := decFStbl nFS r2
      match r3 with
      | nBH :: r4 =>
        let (beta_h, r5) := decH nBH r4
        match r5 with
        | nBS :: r6 =>
          let (beta_sq, r7) := decSq sqTbl nBS r6
          match r7 with
          | nCuts :: r8 =>
            let (cuts, r9) := decCuts fSTbl nCuts r8
            match r9 with
            | nOH :: r10 =>
              let (obj_h, r11) := decH nOH r10
              match r11 with
              | nOS :: r12 =>
                let (obj_sq, r13) := decSq sqTbl nOS r12
                let (edge_certs, _) := decEdges sqTbl 15 r13
                checkLeafCore isSmall targetNum G M_alpha beta_h beta_sq mu4 mu5 mu6 cuts obj_h obj_sq edge_certs
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

-- Soundness helpers

private lemma evalLin_getD_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (k : Nat) :
    0 ≤ evalLin (G.getD k zeroV7) z0 z1 z2 z3 z4 z5 := by
  by_cases hk : k < G.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hG _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp [evalLin_zero]

private lemma evalLin_foldl_sumLin (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (coeffs : List (Nat × Nat)) (acc : V7)
    (hacc : 0 ≤ evalLin acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalLin (coeffs.foldl (fun a kc => addV7 a (scaleV7 (kc.2 : ℤ) (G.getD kc.1 zeroV7))) acc) z0 z1 z2 z3 z4 z5 := by
  induction coeffs generalizing acc with
  | nil => exact hacc
  | cons kc rest ih =>
    apply ih; rw [evalLin_add, evalLin_scale]
    have h1 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG kc.1
    have h2 : (0 : ℚ) ≤ ((kc.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h2 h1)

private lemma evalLin_sumLin_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (coeffs : List (Nat × Nat)) :
    0 ≤ evalLin (sumLin G coeffs) z0 z1 z2 z3 z4 z5 :=
  evalLin_foldl_sumLin G z0 z1 z2 z3 z4 z5 hG coeffs zeroV7 (by rw [evalLin_zero])

private lemma evalPoly2_foldl_sumHandelman (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) (acc : V28)
    (hacc : 0 ≤ evalPoly2 acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalPoly2 (hs.foldl (fun a ijc => addV28 a (scaleV28 (ijc.2.2 : ℤ) (prodV7 (G.getD ijc.1 zeroV7) (G.getD ijc.2.1 zeroV7)))) acc) z0 z1 z2 z3 z4 z5 := by
  induction hs generalizing acc with
  | nil => exact hacc
  | cons ijc rest ih =>
    apply ih; rw [evalPoly2_add, evalPoly2_scale, evalPoly2_prod]
    have h1 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG ijc.1
    have h2 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG ijc.2.1
    have h3 : (0 : ℚ) ≤ ((ijc.2.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h3 (mul_nonneg h1 h2))

private lemma evalPoly2_sumHandelman_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) :
    0 ≤ evalPoly2 (sumHandelman G hs) z0 z1 z2 z3 z4 z5 :=
  evalPoly2_foldl_sumHandelman G z0 z1 z2 z3 z4 z5 hG hs zeroV28 (by rw [evalPoly2_zero])

private lemma evalPoly2_foldl_sumSquares (z0 z1 z2 z3 z4 z5 : ℚ) (qs : List (V7 × Nat)) (acc : V28)
    (hacc : 0 ≤ evalPoly2 acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalPoly2 (qs.foldl (fun a lc => addV28 a (scaleV28 (lc.2 : ℤ) (prodV7 lc.1 lc.1))) acc) z0 z1 z2 z3 z4 z5 := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons lc rest ih =>
    apply ih; rw [evalPoly2_add, evalPoly2_scale, evalPoly2_prod]
    have h1 : (0 : ℚ) ≤ evalLin lc.1 z0 z1 z2 z3 z4 z5 * evalLin lc.1 z0 z1 z2 z3 z4 z5 := mul_self_nonneg _
    have h2 : (0 : ℚ) ≤ ((lc.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h2 h1)

private lemma evalPoly2_sumSquares_nonneg (z0 z1 z2 z3 z4 z5 : ℚ) (qs : List (V7 × Nat)) :
    0 ≤ evalPoly2 (sumSquares qs) z0 z1 z2 z3 z4 z5 :=
  evalPoly2_foldl_sumSquares z0 z1 z2 z3 z4 z5 qs zeroV28 (by rw [evalPoly2_zero])

private lemma evalPoly2_sumNN_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) (qs : List (V7 × Nat)) :
    0 ≤ evalPoly2 (sumNN G hs qs) z0 z1 z2 z3 z4 z5 := by
  dsimp [sumNN]; rw [evalPoly2_add]
  exact add_nonneg (evalPoly2_sumHandelman_nonneg G z0 z1 z2 z3 z4 z5 hG hs) (evalPoly2_sumSquares_nonneg z0 z1 z2 z3 z4 z5 qs)

private lemma evalPoly2_sumPreObj_foldl (G : List V7) (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) (acc : V28) :
    evalPoly2 ((precompCuts G cuts).foldl (fun a pc => addV28 a pc.uvT) acc) z0 z1 z2 z3 z4 z5 =
      evalPoly2 acc z0 z1 z2 z3 z4 z5 +
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum := by
  induction cuts generalizing acc with
  | nil => simp [precompCuts]
  | cons c rest ih =>
    simp only [precompCuts, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih, evalPoly2_add, evalPoly2_prod]; ring

private lemma evalPoly2_sumPreObj (G : List V7) (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (sumPreObj (precompCuts G cuts)) z0 z1 z2 z3 z4 z5 =
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum := by
  dsimp [sumPreObj]; rw [evalPoly2_sumPreObj_foldl, evalPoly2_zero, zero_add]

private lemma evalPoly2_sumPreEdge_foldl (G : List V7) (cuts : List CutCert) (i j : Nat) (z0 z1 z2 z3 z4 z5 : ℚ) (acc : V28) :
    evalPoly2 ((precompCuts G cuts).foldl (fun a pc =>
        if bitOn pc.Sm i && bitOn pc.Sm j then addV28 a pc.uvT
        else if (bitOn pc.Sm i && bitOn pc.Tm j) || (bitOn pc.Sm j && bitOn pc.Tm i) then addV28 a pc.uvS
        else a) acc) z0 z1 z2 z3 z4 z5 =
      evalPoly2 acc z0 z1 z2 z3 z4 z5 +
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum := by
  induction cuts generalizing acc with
  | nil => simp [precompCuts]
  | cons c rest ih =>
    simp only [precompCuts, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih]; dsimp [ceV7]
    split_ifs
    · rw [evalPoly2_add, evalPoly2_prod]; ring
    · rw [evalPoly2_add, evalPoly2_prod]; ring
    · rw [evalLin_zero]; ring

private lemma evalPoly2_sumPreEdge (G : List V7) (cuts : List CutCert) (i j : Nat) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (sumPreEdge (precompCuts G cuts) i j) z0 z1 z2 z3 z4 z5 =
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum := by
  dsimp [sumPreEdge]; rw [evalPoly2_sumPreEdge_foldl, evalPoly2_zero, zero_add]

private lemma sum_map_swap {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℚ) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
    (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]; clear ih
    induction l2 with
    | nil => simp
    | cons b bs ih2 => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℚ) (f : α → ℚ) :
    c * (l.map f).sum = (l.map (fun a => c * f a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map f).sum * c = (l.map (fun a => f a * c)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

private lemma checkEdgeCerts_sound (G : List V7) (M_alpha : Nat) (betaPoly : V28) (mu4 mu5 mu6 : Nat)
    (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (es : List (Nat × Nat × ℤ)) (cs : List (List (Nat × Nat × Nat) × List (V7 × Nat)))
    (hchk : checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 (precompCuts G cuts) es cs = true) :
    (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
      (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum ≤
    (1000000 : ℚ) * (M_alpha : ℚ) * (es.map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
    evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 * (es.map (fun e => Efn e.1 e.2.1)).sum +
    (1000000 : ℚ) * (mu4 : ℚ) * (es.map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum +
    (1000000 : ℚ) * (mu5 : ℚ) * (es.map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum +
    (1000000 : ℚ) * (mu6 : ℚ) * (es.map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum := by
  have hswap : (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
      (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum =
      (es.map (fun e =>
        (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5)).sum *
          Efn e.1 e.2.1)).sum := by
    have h1 : ∀ c ∈ cuts, evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
        (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum =
        (es.map (fun e => (evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5) * Efn e.1 e.2.1)).sum := by
      intro c _; rw [list_sum_map_mul_left]; refine congrArg List.sum (List.map_congr_left fun e _ => (mul_assoc _ _ _).symm)
    rw [List.map_congr_left h1, sum_map_swap]
    exact congrArg List.sum (List.map_congr_left fun e _ => (list_sum_map_mul_right cuts _ _).symm)
  rw [hswap]; clear hswap
  induction es generalizing cs with
  | nil => cases cs <;> simp [checkEdgeCerts] at hchk ⊢
  | cons e rest ih =>
    cases cs with
    | nil => simp [checkEdgeCerts] at hchk
    | cons ec restc =>
      rcases e with ⟨i, j, we⟩; rcases ec with ⟨h_e, sq_e⟩
      simp only [checkEdgeCerts, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hsimp, hrest⟩
      have hih := ih restc hrest
      have hHnn := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG h_e sq_e
      have hRnn := evalPoly2_of_isSimplexNN _ z0 z1 z2 z3 z4 z5 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hsimp
      rw [evalPoly2_sub, evalPoly2_sub, evalPoly2_add, evalPoly2_const, evalPoly2_sumPreEdge] at hRnn
      have hmu_ite : ∀ (b : Bool) (m : Nat), ((if b then m else 0 : Nat) : ℚ) * Efn i j =
          (m : ℚ) * (if b then Efn i j else 0) := by intro b m; cases b <;> simp
      have hbound : (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
          evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum ≤
          (we : ℚ) * 1000000 * (M_alpha : ℚ) + evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 +
          1000000 * ((if i == 4 || j == 4 then mu4 else 0 : Nat) : ℚ) +
          1000000 * ((if i == 5 || j == 5 then mu5 else 0 : Nat) : ℚ) +
          1000000 * ((if i == 6 || j == 6 then mu6 else 0 : Nat) : ℚ) := by
        push_cast at hRnn ⊢; linarith only [hRnn, hHnn]
      have hmul := mul_le_mul_of_nonneg_right hbound (hE_nn i j)
      simp only [List.map_cons, List.sum_cons]
      have h4 := hmu_ite (i == 4 || j == 4) mu4
      have h5 := hmu_ite (i == 5 || j == 5) mu5
      have h6 := hmu_ite (i == 6 || j == 6) mu6
      linarith only [hih, hmul, h4, h5, h6]

private lemma checkLeafCore_sound (isSmall : Bool) (targetNum : ℤ)
    (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf isSmall).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf isSmall).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf isSmall).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf isSmall).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask isSmall Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf isSmall).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (G : List V7) (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (M_alpha : Nat) (beta_h : List (Nat × Nat × Nat)) (beta_sq : List (V7 × Nat))
    (mu4 mu5 mu6 : Nat) (cuts : List CutCert)
    (obj_h : List (Nat × Nat × Nat)) (obj_sq : List (V7 × Nat))
    (edge_certs : List (List (Nat × Nat × Nat) × List (V7 × Nat)))
    (hchk : checkLeafCore isSmall targetNum G M_alpha beta_h beta_sq mu4 mu5 mu6 cuts obj_h obj_sq edge_certs = true) :
    (targetNum : ℚ) / 100000 ≤
      ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  simp only [checkLeafCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hMpos, hcuts⟩, hobj⟩, hedges⟩
  have hM_q : (0 : ℚ) < (M_alpha : ℚ) := by exact_mod_cast hMpos
  have hsum_cuts :
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum ≤
      50 * (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
        ((edgesOf isSmall).map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum := by
    have hpoint : ∀ c ∈ cuts,
        evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * (evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
          ((edgesOf isSmall).map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) := by
      intro c hc
      have hcv := hcuts c hc
      simp only [checkCutValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcv
      rcases hcv with ⟨⟨⟨⟨⟨hdisj_m, hind_m⟩, hdS⟩, hdST⟩, hfS⟩, hfST⟩
      have hSnn : 0 ≤ evalLin (vec500m1000S c.Sm) z0 z1 z2 z3 z4 z5 := by
        have h1 := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.fS
        rw [hfS, evalLin_scale] at h1
        exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hdS)
      have hSTnn : 0 ≤ evalLin (vec1000STm500 c.Sm c.Tm) z0 z1 z2 z3 z4 z5 := by
        have h1 := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.fST
        rw [hfST, evalLin_scale] at h1
        exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hdST)
      have hcs := hcut_sound c.Sm c.Tm (by simp [hdisj_m]) hind_m hSnn hSTnn
      have hu := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.alpha
      have hm := mul_le_mul_of_nonneg_left hcs hu
      linarith only [hm]
    clear hcuts hobj hedges
    induction cuts with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hpoint c (List.mem_cons_self ..)
      have h2 := ih (fun c' hc' => hpoint c' (List.mem_cons_of_mem _ hc'))
      linarith only [h1, h2]
  let betaPoly := sumNN G beta_h beta_sq
  have hedge_b := checkEdgeCerts_sound G M_alpha betaPoly mu4 mu5 mu6 cuts z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hG hE_nn (edgesOf isSmall) edge_certs hedges
  have hbeta_nn : 0 ≤ evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG beta_h beta_sq
  have hmu4_nn : (0 : ℚ) ≤ (mu4 : ℚ) := by positivity
  have hmu5_nn : (0 : ℚ) ≤ (mu5 : ℚ) := by positivity
  have hmu6_nn : (0 : ℚ) ≤ (mu6 : ℚ) := by positivity
  have hb_eV := mul_le_mul_of_nonneg_left heV_hi (by positivity : (0 : ℚ) ≤ 100000 * evalPoly2 betaPoly z0 z1 z2 z3 z4 z5)
  have hb_A4 := mul_le_mul_of_nonneg_left heA4 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu4 : ℚ))
  have hb_A5 := mul_le_mul_of_nonneg_left heA5 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu5 : ℚ))
  have hb_A6 := mul_le_mul_of_nonneg_left heA6 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu6 : ℚ))
  have hHobj := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG obj_h obj_sq
  have hRobj := evalPoly2_of_isSimplexNN _ z0 z1 z2 z3 z4 z5 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hobj
  rw [evalPoly2_sub, evalPoly2_sub, evalPoly2_add, evalPoly2_add, evalPoly2_add,
    evalPoly2_add, evalPoly2_add, evalPoly2_scale, evalPoly2_scale, evalPoly2_scale,
    evalPoly2_scale, evalPoly2_scale, evalPoly2_scale, evalPoly2_const,
    evalPoly2_sumPreObj, evalPoly2_prod, evalPoly2_prod,
    evalPoly2_prod, evalPoly2_prod, hG0] at hRobj
  have hG0_ev : evalLin ⟨1000, 0, 0, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 = 1000 := by simp [evalLin]
  rw [hG0_ev] at hRobj
  push_cast at hRobj
  have hcomb : (targetNum : ℚ) * 1000000 * (M_alpha : ℚ) ≤
      100000 * 1000000 * (M_alpha : ℚ) *
        (((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
         (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) := by
    linarith only [hsum_cuts, hedge_b, hb_eV, hb_A4, hb_A5, hb_A6, hHobj, hRobj]
  have hscale_pos : (0 : ℚ) < 100000 * 1000000 * (M_alpha : ℚ) := by positivity
  have hfin := div_le_div_of_nonneg_right hcomb hscale_pos.le
  have hL : (targetNum : ℚ) * 1000000 * (M_alpha : ℚ) / (100000 * 1000000 * (M_alpha : ℚ)) =
      (targetNum : ℚ) / 100000 := by field_simp [hM_q.ne']
  have hR : 100000 * 1000000 * (M_alpha : ℚ) *
        (((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
         (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) /
        (100000 * 1000000 * (M_alpha : ℚ)) =
        ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
        (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by field_simp [hM_q.ne']
  linarith only [hfin, hL, hR]

private lemma checkLeafNats_sound (isSmall : Bool) (targetNum : ℤ)
    (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf isSmall).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf isSmall).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf isSmall).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf isSmall).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask isSmall Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf isSmall).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (G : List V7) (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (xs : List Nat) (hchk : checkLeafNats isSmall targetNum G xs = true) :
    (targetNum : ℚ) / 100000 ≤
      ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  unfold checkLeafNats at hchk
  rcases xs with _ | ⟨M_alpha, _ | ⟨mu4, _ | ⟨mu5, _ | ⟨mu6, _ | ⟨nSq, r0⟩⟩⟩⟩⟩
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · dsimp only at hchk
    rcases h1 : (takeN nSq r0).2 with _ | ⟨nFS, r2⟩
    · rw [h1] at hchk; simp at hchk
    · rw [h1] at hchk; dsimp only at hchk
      rcases h2 : (decFStbl nFS r2).2 with _ | ⟨nBH, r4⟩
      · rw [h2] at hchk; simp at hchk
      · rw [h2] at hchk; dsimp only at hchk
        rcases h3 : (decH nBH r4).2 with _ | ⟨nBS, r6⟩
        · rw [h3] at hchk; simp at hchk
        · rw [h3] at hchk; dsimp only at hchk
          rcases h4 : (decSq ((takeN nSq r0).1.map unpackV7) nBS r6).2 with _ | ⟨nCuts, r8⟩
          · rw [h4] at hchk; simp at hchk
          · rw [h4] at hchk; dsimp only at hchk
            rcases h5 : (decCuts (decFStbl nFS r2).1 nCuts r8).2 with _ | ⟨nOH, r10⟩
            · rw [h5] at hchk; simp at hchk
            · rw [h5] at hchk; dsimp only at hchk
              rcases h6 : (decH nOH r10).2 with _ | ⟨nOS, r12⟩
              · rw [h6] at hchk; simp at hchk
              · rw [h6] at hchk; dsimp only at hchk
                exact checkLeafCore_sound isSmall targetNum z0 z1 z2 z3 z4 z5 Efn
                  hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound
                  G hG0 hG M_alpha _ _ mu4 mu5 mu6 _ _ _ _ hchk

private lemma split_step (hp : V7) (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) {P : Prop}
    (hpos : 0 ≤ evalLin hp z0 z1 z2 z3 z4 z5 →
            (G ++ [hp]).getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ →
            (∀ g ∈ G ++ [hp], 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) → P)
    (hneg : 0 ≤ evalLin (negV7 hp) z0 z1 z2 z3 z4 z5 →
            (G ++ [negV7 hp]).getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ →
            (∀ g ∈ G ++ [negV7 hp], 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) → P) : P := by
  rcases le_total 0 (evalLin hp z0 z1 z2 z3 z4 z5) with hp_nn | hn_le
  · refine hpos hp_nn ?_ ?_
    · cases G with | nil => simp [zeroV7] at hG0 | cons g gs => simpa using hG0
    · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl; exact hG g hg; exact hp_nn
  · have hneg_nn : 0 ≤ evalLin (negV7 hp) z0 z1 z2 z3 z4 z5 := by rw [evalLin_neg]; linarith only [hn_le]
    refine hneg hneg_nn ?_ ?_
    · cases G with | nil => simp [zeroV7] at hG0 | cons g gs => simpa using hG0
    · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl; exact hG g hg; exact hneg_nn

/- ## Section 4: 7-Cell Bridge and `seven_cell_contradiction` -/

private def baseFacets : List V7 :=
  [⟨1000, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1000, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1000, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1000⟩, ⟨1000, -1000, -1000, -1000, -1000, -1000, -1000⟩, ⟨-78, 0, 0, 0, 1000, 0, 0⟩, ⟨186, 0, 0, 0, -1000, 0, 0⟩, ⟨-252, 1000, 0, 0, 0, 1000, 0⟩, ⟨313, -1000, 0, 0, 0, -1000, 0⟩, ⟨-911, 3000, 0, 0, 1000, 3000, 0⟩, ⟨1067, -3000, 0, 0, -1000, -3000, 0⟩, ⟨-252, 0, 1000, 0, 0, 0, 1000⟩, ⟨313, 0, -1000, 0, 0, 0, -1000⟩, ⟨-911, 0, 3000, 0, 1000, 0, 3000⟩, ⟨1067, 0, -3000, 0, -1000, 0, -3000⟩, ⟨748, -1000, -1000, 0, -1000, -1000, -1000⟩, ⟨-687, 1000, 1000, 0, 1000, 1000, 1000⟩, ⟨2089, -3000, -3000, 0, -2000, -3000, -3000⟩, ⟨-1933, 3000, 3000, 0, 2000, 3000, 3000⟩, ⟨782, -1000, -1000, -1000, -1000, 0, 0⟩, ⟨-715, 1000, 1000, 1000, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, -1000⟩, ⟨-1000, 1000, 1000, 1000, 1000, 1000, 2000⟩]

private def initFacets : List V7 :=
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, -1000, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨-1095, -1000, 2000, 2000, 1000, 3000, 0⟩]

private lemma induce_biUnion_indep_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 7 → Finset V)
    (hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 7, G.IsIndepSet (P i : Set V))
    (Sm : Nat) :
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    (G.induce (S : Set V)).edgeSet.ncard =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then crossEdges G (P i) (P j) else 0 := by
  intro S
  -- Prove by induction on prefix k ≤ 7 of Fin 7!
  let cell : ℕ → Finset V := fun i => if h : i < 7 then (if bitOn Sm i then P ⟨i, h⟩ else ∅) else ∅
  have hcell_ind : ∀ i, G.IsIndepSet (cell i : Set V) := by
    intro i; dsimp [cell]
    split_ifs with h1 h2
    · exact hind ⟨i, h1⟩
    · intro x hx; simp at hx
    · intro x hx; simp at hx
  have hcell_disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j) := by
    intro i j hij; dsimp [cell]
    split_ifs with h1 h2 h3 h4
    · exact hdisj ⟨i, h1⟩ ⟨j, h3⟩ (fun h => hij (congrArg Fin.val h))
    all_goals simp
  have hpref : ∀ k ≤ 7,
      (G.induce (((Finset.range k).biUnion cell : Finset V) : Set V)).edgeSet.ncard =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        if i < j then crossEdges G (cell i) (cell j) else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.biUnion_empty, Finset.coe_empty, Finset.sum_empty]
      rw [Set.ncard_eq_zero]; ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro he
      rcases e with ⟨⟨x, hx⟩, _⟩; simp at hx
    | succ k ih =>
      have ih' := ih (by omega)
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hd : Disjoint ((Finset.range k).biUnion cell) (cell k) := by
        rw [Finset.disjoint_biUnion_left]; intro i hi
        exact hcell_disj i k (by simp only [Finset.mem_range] at hi; omega)
      rw [induce_union_indep_right_edge_ncard G _ _ hd (hcell_ind k), ih']
      have hcr : crossEdges G ((Finset.range k).biUnion cell) (cell k) =
          ∑ i ∈ Finset.range k, crossEdges G (cell i) (cell k) := by
        have hcr_m : ∀ m, (∀ i < m, Disjoint (cell i) (cell k)) →
            crossEdges G ((Finset.range m).biUnion cell) (cell k) =
            ∑ i ∈ Finset.range m, crossEdges G (cell i) (cell k) := by
          intro m; induction m with
          | zero => intro _; simp [crossEdges_empty_left]
          | succ m ihm =>
            intro hdm
            rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
            have hd' : Disjoint (cell m) ((Finset.range m).biUnion cell) := by
              rw [Finset.disjoint_biUnion_right]; intro i hi
              exact hcell_disj m i (by simp only [Finset.mem_range] at hi; omega)
            rw [crossEdges_union_left G _ _ _ hd', ihm (fun i hi => hdm i (by omega))]
        exact hcr_m k (fun i hi => hcell_disj i k (by omega))
      rw [hcr]
      rw [Finset.sum_insert Finset.notMem_range_self]
      have h0 : ∑ j ∈ insert k (Finset.range k), (if k < j then crossEdges G (cell k) (cell j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_insert, Finset.mem_range] at hj
        split_ifs with hlt <;> omega
      rw [h0, zero_add]
      have hstep : ∑ i ∈ Finset.range k, ∑ j ∈ insert k (Finset.range k),
          (if i < j then crossEdges G (cell i) (cell j) else 0) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if i < j then crossEdges G (cell i) (cell j) else 0) +
          ∑ i ∈ Finset.range k, crossEdges G (cell i) (cell k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_insert Finset.notMem_range_self]
        simp only [Finset.mem_range] at hi
        rw [if_pos hi, add_comm]
      linarith
  have hS_eq : S = (Finset.range 7).biUnion cell := by
    ext w; simp only [S, cell, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, i.isLt, by simpa [i.isLt] using hi⟩
    · rintro ⟨i, hi, hw⟩; exact ⟨⟨i, hi⟩, by simpa [hi] using hw⟩
  rw [hS_eq, hpref 7 (le_refl 7)]
  have hL : ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, (if i < j then crossEdges G (cell i) (cell j) else 0) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then crossEdges G (P i) (P j) else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [dif_pos hi, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [dif_pos hj]
    dsimp [cell]
    rw [dif_pos hi, dif_pos hj]
    by_cases h1 : i < j <;> by_cases h2 : bitOn Sm i = true <;> by_cases h3 : bitOn Sm j = true <;>
      simp [h1, h2, h3, crossEdges_empty_left, crossEdges_empty_right]
  exact hL

private lemma crossEdges_biUnion_disj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 7 → Finset V)
    (hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j))
    (Sm Tm : Nat) (hST_disj : (Sm &&& Tm == 0) = true) :
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    let T : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Tm i.val then P i else ∅)
    crossEdges G S T =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i.val < j.val ∧ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true))
        then crossEdges G (P i) (P j) else 0 := by
  intro S T
  have hbit_disj : ∀ i : Fin 7, ¬ (bitOn Sm i.val = true ∧ bitOn Tm i.val = true) := by
    intro i ⟨h1, h2⟩
    simp only [beq_iff_eq] at hST_disj
    simp only [bitOn, beq_iff_eq] at h1 h2
    have h0 : ((Sm &&& Tm) >>> i.val) &&& 1 = 0 := by rw [hST_disj]; simp
    have hland : ((Sm &&& Tm) >>> i.val) &&& 1 = ((Sm >>> i.val) &&& 1) &&& ((Tm >>> i.val) &&& 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      cases Sm.testBit (i.val + k) <;> cases Tm.testBit (i.val + k) <;> cases (1 : Nat).testBit k <;> rfl
    rw [hland, h1, h2] at h0; exact absurd h0 (by decide)
  have hsum_biU_l : ∀ (s : Finset (Fin 7)) (f : Fin 7 → Finset V) (B : Finset V),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) →
      crossEdges G (s.biUnion f) B = ∑ i ∈ s, crossEdges G (f i) B := by
    intro s f B hd
    induction s using Finset.induction_on with
    | empty => simp [crossEdges_empty_left]
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hda : Disjoint (f a) (s.biUnion f) := by
        rw [Finset.disjoint_biUnion_right]; intro j hj
        exact hd a (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      rw [crossEdges_union_left G _ _ _ hda, ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
  have hsum_biU_r : ∀ (A : Finset V) (s : Finset (Fin 7)) (f : Fin 7 → Finset V),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) →
      crossEdges G A (s.biUnion f) = ∑ i ∈ s, crossEdges G A (f i) := by
    intro A s f hd
    rw [crossEdges_comm, hsum_biU_l s f A hd]
    exact Finset.sum_congr rfl fun i _ => crossEdges_comm G _ _
  have hd_S : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (if bitOn Sm i.val then P i else ∅) (if bitOn Sm j.val then P j else ∅) := by
    intro i _ j _ hij; split_ifs <;> simp [hdisj i j hij]
  have hd_T : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (if bitOn Tm i.val then P i else ∅) (if bitOn Tm j.val then P j else ∅) := by
    intro i _ j _ hij; split_ifs <;> simp [hdisj i j hij]
  have hexp : crossEdges G S T = ∑ i : Fin 7, ∑ j : Fin 7,
      if bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0 := by
    dsimp [S, T]
    rw [hsum_biU_l _ _ _ hd_S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_biU_r _ _ _ hd_T]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : bitOn Sm i.val = true <;> by_cases h2 : bitOn Tm j.val = true <;>
      simp [h1, h2, crossEdges_empty_left, crossEdges_empty_right]
  rw [hexp]
  -- Split (i, j) into i < j and j < i (i = j impossible by hbit_disj), swap (i, j) in j < i using crossEdges_comm!
  have hsplit : ∑ i : Fin 7, ∑ j : Fin 7, (if bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j.val < i.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · by_cases h : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;> simp [hlt, h, Nat.not_lt_of_gt hlt]
    · have hij : i = j := Fin.ext heq
      subst hij
      have hno := hbit_disj i
      simp [hno]
    · by_cases h : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;> simp [hgt, h, Nat.not_lt_of_gt hgt]
  rw [hsplit, Finset.sum_comm (f := fun i j : Fin 7 => if j.val < i.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · by_cases h1 : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;>
    by_cases h2 : bitOn Sm j.val = true ∧ bitOn Tm i.val = true
    · exact absurd ⟨h1.1, h2.2⟩ (hbit_disj i)
    · simp [hlt, h1, h2]
    · simp [hlt, h1, h2, crossEdges_comm G (P j) (P i)]
    · simp [hlt, h1, h2]
  · simp [hlt]



private lemma evalLin_div_nonneg_iff (v : V7) {N : ℕ} (hN : 0 < N) (a0 a1 a2 a3 a4 a5 : ℕ) :
    0 ≤ evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) ↔
    (0 : ℤ) ≤ v.c0 * (N : ℤ) + v.c1 * (a0 : ℤ) + v.c2 * (a1 : ℤ) + v.c3 * (a2 : ℤ) +
      v.c4 * (a3 : ℤ) + v.c5 * (a4 : ℤ) + v.c6 * (a5 : ℤ) := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hmul : evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) * (N : ℚ) =
      ((v.c0 * (N : ℤ) + v.c1 * (a0 : ℤ) + v.c2 * (a1 : ℤ) + v.c3 * (a2 : ℤ) +
        v.c4 * (a3 : ℤ) + v.c5 * (a4 : ℤ) + v.c6 * (a5 : ℤ) : ℤ) : ℚ) := by
    dsimp only [evalLin]; field_simp [hNq.ne']; push_cast; ring
  constructor
  · intro h; have h1 := mul_nonneg h hNq.le; rw [hmul] at h1; exact_mod_cast h1
  · intro h
    have h1 : (0 : ℚ) ≤ evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) * (N : ℚ) := by
      rw [hmul]; exact_mod_cast h
    exact nonneg_of_mul_nonneg_left h1 hNq

private lemma sum_fin7_lt (g : Nat → Nat → ℚ) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then g i.val j.val else 0) =
    g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 0 5 + g 0 6 +
    g 1 2 + g 1 3 + g 1 4 + g 1 5 + g 1 6 +
    g 2 3 + g 2 4 + g 2 5 + g 2 6 +
    g 3 4 + g 3 5 + g 3 6 +
    g 4 5 + g 4 6 + g 5 6 := by
  have hrow : ∀ k : Nat, (∑ j : Fin 7, if k < j.val then g k j.val else 0) =
      (if k < 0 then g k 0 else 0) + (if k < 1 then g k 1 else 0) + (if k < 2 then g k 2 else 0) +
      (if k < 3 then g k 3 else 0) + (if k < 4 then g k 4 else 0) + (if k < 5 then g k 5 else 0) +
      (if k < 6 then g k 6 else 0) := fun k => by rw [Fin.sum_univ_seven]; rfl
  rw [Fin.sum_univ_seven]
  change (∑ j : Fin 7, if 0 < j.val then g 0 j.val else 0) +
         (∑ j : Fin 7, if 1 < j.val then g 1 j.val else 0) +
         (∑ j : Fin 7, if 2 < j.val then g 2 j.val else 0) +
         (∑ j : Fin 7, if 3 < j.val then g 3 j.val else 0) +
         (∑ j : Fin 7, if 4 < j.val then g 4 j.val else 0) +
         (∑ j : Fin 7, if 5 < j.val then g 5 j.val else 0) +
         (∑ j : Fin 7, if 6 < j.val then g 6 j.val else 0) = _
  rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6]
  norm_num; abel

private lemma sum_fin7_eq_edgesOf (Efn f : Nat → Nat → ℚ)
    (hz0 : Efn 0 4 = 0) (hz1 : Efn 1 5 = 0)
    (hz2 : Efn 2 6 = 0)
    (hz3 : Efn 4 5 = 0) (hz4 : Efn 4 6 = 0) (hz5 : Efn 5 6 = 0) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
    ((edgesOf true).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
  rw [sum_fin7_lt (fun i j => f i j * Efn i j)]
  simp only [edgesOf, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hz0, hz1, hz2, hz3, hz4, hz5, mul_zero, zero_add, add_zero]
  abel

private lemma baseFacets_nonneg (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hz_sum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5) (hz6 : 0 ≤ z6)
    (hC3_lo : (78 : ℚ) / 1000 ≤ z3)
    (hC3_hi : z3 ≤ 186 / 1000)
    (h0 : (252 : ℚ) / 1000 ≤ z0 + z4 ∧ z0 + z4 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z0 + z4) + (z3) ∧
      3 * (z0 + z4) + (z3) ≤ 1067 / 1000)
    (h1 : (252 : ℚ) / 1000 ≤ z1 + z5 ∧ z1 + z5 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z1 + z5) + (z3) ∧
      3 * (z1 + z5) + (z3) ≤ 1067 / 1000)
    (h2 : (252 : ℚ) / 1000 ≤ z2 + z6 ∧ z2 + z6 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z2 + z6) + (z3) ∧
      3 * (z2 + z6) + (z3) ≤ 1067 / 1000)
    (ha_lo : (218 : ℚ) / 1000 ≤ z4 + z5 + z6) (ha_hi : z4 + z5 + z6 ≤ 285 / 1000)
    (hsym1 : z5 ≤ z4) (hsym2 : z6 ≤ z5) :
    ∀ g ∈ baseFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5 := by
  rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
  rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
  rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
  intro g hg
  simp only [baseFacets, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalLin]; norm_num
  · simp only [evalLin]; norm_num; linarith only [hz0]
  · simp only [evalLin]; norm_num; linarith only [hz1]
  · simp only [evalLin]; norm_num; linarith only [hz2]
  · simp only [evalLin]; norm_num; linarith only [hz3]
  · simp only [evalLin]; norm_num; linarith only [hz4]
  · simp only [evalLin]; norm_num; linarith only [hz5]
  · simp only [evalLin]; norm_num; linarith only [hz6, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hC3_lo, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hC3_hi, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [ha_lo, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [ha_hi, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hsym1]
  · simp only [evalLin]; norm_num; linarith only [hsym2, hz_sum]

private lemma aq_div_lhs (x n : ℚ) (hn : n ≠ 0) :
    (10000 : ℚ) * x / (10000 * n ^ 2) = x / n ^ 2 := by field_simp [hn]

private lemma aq_div_eq (a b n : ℚ) (hn : n ≠ 0) :
    a * (5068 * n - 10000 * b) / (10000 * n ^ 2) = (a / n) * (5068 / 10000 - b / n) := by
  field_simp [hn]

private lemma obj_lt_of_scaled (e1 e2 a n t : ℚ) (hn : 0 < n)
    (h : 100000 * (e1 + e2) + 20000 * n * a < t * n ^ 2) :
    (e1 + e2) / n ^ 2 + (1 / 5) * (a / n) < t / 100000 := by
  have hdiv := div_lt_div_of_pos_right h (show (0 : ℚ) < 100000 * n ^ 2 by positivity)
  have h1 : (100000 * (e1 + e2) + 20000 * n * a) / (100000 * n ^ 2) = (e1 + e2) / n ^ 2 + (1 / 5) * (a / n) := by
    field_simp [hn.ne']; ring
  have h2 : t * n ^ 2 / (100000 * n ^ 2) = t / 100000 := by field_simp [hn.ne']
  linarith only [hdiv, h1, h2]

set_option maxHeartbeats 800000 in
private lemma seven_cell_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (he11335 : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (col : G.Coloring (Fin 4)) (u : V) (hu_col : col u = 3)
    (hb_le : ∀ w : V, G.Adj u w → 10000 * ((G.neighborSet u).ncard + (G.neighborSet w).ncard) ≤ 5068 * Fintype.card V)
    (hC3_lo : 78 * Fintype.card V ≤ 1000 * ({w : V | col w = 3} : Set V).ncard)
    (hC3_hi : 1000 * ({w : V | col w = 3} : Set V).ncard ≤ 186 * Fintype.card V)
    (hCbig : ∀ k : Fin 4, k ≠ 3 →
      252 * Fintype.card V ≤ 1000 * ({w : V | col w = k} : Set V).ncard ∧
      1000 * ({w : V | col w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
      911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ∧
      1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V)
    (ha_lo : 218 * Fintype.card V ≤ 1000 * (G.neighborSet u).ncard)
    (ha_hi : 1000 * (G.neighborSet u).ncard ≤ 285 * Fintype.card V)
    (hsym : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 0 ∧ G.Adj u w} : Set V).ncard ∧ ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard)
    (hobj_lt : 100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet u).ncard < 21578 * Fintype.card V ^ 2)
    (hIncl : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -219 * N - 200 * c 0 + 400 * c 1 + 400 * c 2 + 200 * c 3 + 600 * a 0))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       True)
    (hCert : ∀ (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ),
      0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → 0 ≤ z4 → 0 ≤ z5 → 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5 →
      (∀ i j, 0 ≤ Efn i j) →
      ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 →
      ((edgesOf true).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf true).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf true).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      (∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask true Tm = true →
        0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
        0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
        evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
          50 * ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) →
      (∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) →
      True →
      (21578 : ℚ) / 100000 ≤
        ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
        (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) :
    False := by
  let n : ℚ := Fintype.card V
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hn2_q : (0 : ℚ) < n ^ 2 := by positivity
  let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
  let Af : Finset V := Finset.univ.filter (fun w => G.Adj u w)
  have hAf_ind : G.IsIndepSet (Af : Set V) := by
    intro x hx y hy hne hxy
    simp only [Af, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hcl : G.IsNClique 3 ({u, x, y} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hx
        · exact hy
        · exact hx.symm
        · exact absurd rfl hab
        · exact hxy
        · exact hy.symm
        · exact hxy.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne]
        · simp [G.ne_of_adj hx, G.ne_of_adj hy]
    exact hTF _ hcl
  have hCf_ind : ∀ k : Fin 4, G.IsIndepSet (Cf k : Set V) := fun k x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hAf_ncard : (G.neighborSet u).ncard = #Af := by
    have heq : G.neighborSet u = (Af : Set V) := by ext w; simp [Af, SimpleGraph.mem_neighborSet]
    rw [heq, Set.ncard_coe_finset]
  have hCs_eq : ∀ k : Fin 4, ({w : V | col w = k} : Set V).ncard = #(Cf k) := by
    intro k; have heq : ({w : V | col w = k} : Set V) = (Cf k : Set V) := by ext w; simp [Cf]
    rw [heq, Set.ncard_coe_finset]
  let cellCol : Fin 7 → Fin 4 := fun i =>
    match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 1 | _ => 2
  let P : Fin 7 → Finset V := fun i =>
    if i.val < 4 then Cf (cellCol i) \ Af else Cf (cellCol i) ∩ Af
  have hP_sub_Cf : ∀ i : Fin 7, P i ⊆ Cf (cellCol i) := by
    intro i; dsimp [P]; split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.inter_subset_left
  have hP_sub_Af : ∀ i : Fin 7, 4 ≤ i.val → P i ⊆ Af := by
    intro i hi; dsimp [P]; rw [if_neg (by omega)]; exact Finset.inter_subset_right
  have hP_ind : ∀ i : Fin 7, G.IsIndepSet (P i : Set V) := fun i x hx y hy hne hxy =>
    hCf_ind (cellCol i) (hP_sub_Cf i hx) (hP_sub_Cf i hy) hne hxy
  have hP_disj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    dsimp only [P] at hwi hwj
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [if_pos hi, if_pos hj, Finset.mem_sdiff, Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
      have hcc : cellCol i = cellCol j := hwi.1.symm.trans hwj.1
      exact hij (by revert hcc hi hj; fin_cases i <;> fin_cases j <;> decide)
    · simp only [if_pos hi, if_neg hj, Finset.mem_sdiff, Finset.mem_inter] at hwi hwj
      exact hwi.2 hwj.2
    · simp only [if_neg hi, if_pos hj, Finset.mem_sdiff, Finset.mem_inter] at hwi hwj
      exact hwj.2 hwi.2
    · simp only [if_neg hi, if_neg hj, Finset.mem_inter, Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
      have hcc : cellCol i = cellCol j := hwi.1.symm.trans hwj.1
      exact hij (by revert hcc hi hj; fin_cases i <;> fin_cases j <;> decide)
  have hAf_no_colu : ∀ w ∈ Af, col w ≠ 3 := by
    intro w hw hcw
    simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact col.valid hw (hu_col.trans hcw.symm)
  have hP_part : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hw : G.Adj u w
    · have hne := hAf_no_colu w (by simp [Af, hw])
      generalize hc : col w = k; fin_cases k
      · exact ⟨4, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨5, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨6, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact absurd hc hne
    · generalize hc : col w = k; fin_cases k
      · exact ⟨0, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨1, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨2, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨3, by simp [P, cellCol, Cf, Af, hc, hw]⟩
  let z : Fin 7 → ℚ := fun i => (#(P i) : ℚ) / n
  have hz_nn : ∀ i : Fin 7, 0 ≤ z i := fun i => by dsimp [z]; positivity
  have hz_sum : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 = 1 := by
    have hcard : ∑ i : Fin 7, #(P i) = Fintype.card V := by
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 7))) (t := P)
        (fun i _ j _ hij => hP_disj i j hij)
      rw [hP_part, Finset.card_univ] at hc; linarith only [hc]
    have hsum7 : ∑ i : Fin 7, #(P i) = #(P 0) + #(P 1) + #(P 2) + #(P 3) + #(P 4) + #(P 5) + #(P 6) := by
      simp [Fin.sum_univ_succ]; ring
    dsimp [z]; field_simp [hn_q.ne']
    have : (#(P 0) : ℚ) + #(P 1) + #(P 2) + #(P 3) + #(P 4) + #(P 5) + #(P 6) = n := by
      dsimp only [n]; exact_mod_cast (hsum7.symm.trans hcard)
    linarith only [this]
  have hCf_split : ∀ k : Fin 4, #(Cf k) = #(Cf k \ Af) + #(Cf k ∩ Af) := fun k => by rw [Finset.card_sdiff_add_card_inter]
  have hAf_split : #Af = #(P 4) + #(P 5) + #(P 6) := by
    have hU : Af = P 4 ∪ P 5 ∪ P 6 := by
      ext w; simp only [Finset.mem_union]
      constructor
      · intro hw; have hne := hAf_no_colu w hw
        generalize hc : col w = k; fin_cases k
        · exact Or.inl (Or.inl (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inl (Or.inr (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inr (by simp [P, cellCol, Cf, Af, hc, hw])
        · exact absurd hc hne
      · rintro ((hw | hw) | hw)
        · exact hP_sub_Af 4 (by decide) hw
        · exact hP_sub_Af 5 (by decide) hw
        · exact hP_sub_Af 6 (by decide) hw
    rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP_disj 4 6 (by decide), hP_disj 5 6 (by decide)⟩),
      Finset.card_union_of_disjoint (hP_disj 4 5 (by decide))]
  have ha_eq : ((G.neighborSet u).ncard : ℚ) / n = z 4 + z 5 + z 6 := by
    rw [hAf_ncard, hAf_split]; dsimp [z]; push_cast; ring
  have hcolu_empty : #(Cf 3 ∩ Af) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; simp only [Cf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hAf_no_colu w hw.2 hw.1
  -- Cell ncard equalities connecting c0..c5 in hIncl/hExcl_int to P 0..P 5!
  have hP0_nc : ({w : V | col w = 0 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 0) := by
    have heq : ({w : V | col w = 0 ∧ ¬ G.Adj u w} : Set V) = (P 0 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP1_nc : ({w : V | col w = 1 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 1) := by
    have heq : ({w : V | col w = 1 ∧ ¬ G.Adj u w} : Set V) = (P 1 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP2_nc : ({w : V | col w = 2 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 2) := by
    have heq : ({w : V | col w = 2 ∧ ¬ G.Adj u w} : Set V) = (P 2 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP3_nc : ({w : V | col w = 3 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 3) := by
    have heq : ({w : V | col w = 3 ∧ ¬ G.Adj u w} : Set V) = (P 3 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP4_nc : ({w : V | col w = 0 ∧ G.Adj u w} : Set V).ncard = #(P 4) := by
    have heq : ({w : V | col w = 0 ∧ G.Adj u w} : Set V) = (P 4 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP5_nc : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard = #(P 5) := by
    have heq : ({w : V | col w = 1 ∧ G.Adj u w} : Set V) = (P 5 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hhp_iff : ∀ (v : V7), 0 ≤ evalLin v (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ↔
      (0 : ℤ) ≤ v.c0 * (Fintype.card V : ℤ) + v.c1 * (#(P 0) : ℤ) + v.c2 * (#(P 1) : ℤ) +
        v.c3 * (#(P 2) : ℤ) + v.c4 * (#(P 3) : ℤ) + v.c5 * (#(P 4) : ℤ) + v.c6 * (#(P 5) : ℤ) :=
    fun v => evalLin_div_nonneg_iff v hn #(P 0) #(P 1) #(P 2) #(P 3) #(P 4) #(P 5)
  -- Forbidden pairs
  have hforb : ∀ i j : Fin 7, (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → crossEdges G (P i) (P j) = 0 := by
    intro i j h; rcases h with hcol | ⟨hi, hj⟩
    · apply crossEdges_indep_eq_zero; intro x hx y hy hne hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      have hx' : x ∈ (Cf (cellCol i) : Set V) := by rcases hx with hx | hx; exact hP_sub_Cf i hx; rw [hcol]; exact hP_sub_Cf j hx
      have hy' : y ∈ (Cf (cellCol i) : Set V) := by rcases hy with hy | hy; exact hP_sub_Cf i hy; rw [hcol]; exact hP_sub_Cf j hy
      exact hCf_ind (cellCol i) hx' hy' hne hxy
    · apply crossEdges_indep_eq_zero; intro x hx y hy hne hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      have hx' : x ∈ (Af : Set V) := by rcases hx with hx | hx; exact hP_sub_Af i hi hx; exact hP_sub_Af j hj hx
      have hy' : y ∈ (Af : Set V) := by rcases hy with hy | hy; exact hP_sub_Af i hi hy; exact hP_sub_Af j hj hy
      exact hAf_ind hx' hy' hne hxy
  let Efn : Nat → Nat → ℚ := fun i j =>
    if h : i < 7 ∧ j < 7 then (crossEdges G (P ⟨i, h.1⟩) (P ⟨j, h.2⟩) : ℚ) / n ^ 2 else 0
  have hEfn_fin : ∀ i j : Fin 7, Efn i.val j.val = (crossEdges G (P i) (P j) : ℚ) / n ^ 2 :=
    fun i j => dif_pos ⟨i.isLt, j.isLt⟩
  have hE_nn : ∀ i j, 0 ≤ Efn i j := fun i j => by dsimp [Efn]; split_ifs <;> positivity
  have hsum_all_eq_edges : ∀ (f : Nat → Nat → ℚ),
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
      ((edgesOf true).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
    intro f
    have hzero : ∀ i j : Fin 7, i.val < j.val → (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → Efn i.val j.val = 0 := by
      intro i j _ h; rw [hEfn_fin, hforb i j h]; simp
    exact sum_fin7_eq_edgesOf Efn f
      (hzero 0 4 (by decide) (Or.inl rfl))
      (hzero 1 5 (by decide) (Or.inl rfl))
      (hzero 2 6 (by decide) (Or.inl rfl))
      (hzero 4 5 (by decide) (Or.inr ⟨by decide, by decide⟩))
      (hzero 4 6 (by decide) (Or.inr ⟨by decide, by decide⟩))
      (hzero 5 6 (by decide) (Or.inr ⟨by decide, by decide⟩))
  -- Convert nat color/degree bounds to ℚ for baseFacets!
  have hC3_lo_q : (78 : ℚ) / 1000 ≤ (#(Cf 3) : ℚ) / n := by
    rw [hCs_eq 3] at hC3_lo; rw [div_le_div_iff₀ (by norm_num) hn_q]
    have : (78 : ℚ) * n ≤ 1000 * (#(Cf 3) : ℚ) := by dsimp only [n]; exact_mod_cast hC3_lo
    linarith only [this]
  have hC3_hi_q : (#(Cf 3) : ℚ) / n ≤ 186 / 1000 := by
    rw [hCs_eq 3] at hC3_hi; rw [div_le_div_iff₀ hn_q (by norm_num)]
    have : 1000 * (#(Cf 3) : ℚ) ≤ (186 : ℚ) * n := by dsimp only [n]; exact_mod_cast hC3_hi
    linarith only [this]
  have hCbig_q : ∀ k : Fin 4, k ≠ 3 →
      (252 : ℚ) / 1000 ≤ (#(Cf k) : ℚ) / n ∧ (#(Cf k) : ℚ) / n ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * ((#(Cf k) : ℚ) / n) + (#(Cf 3) : ℚ) / n ∧
      3 * ((#(Cf k) : ℚ) / n) + (#(Cf 3) : ℚ) / n ≤ 1067 / 1000 := by
    intro k hk; have h := hCbig k hk; rw [hCs_eq k, hCs_eq 3] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) hn_q]
      have : (252 : ℚ) * n ≤ 1000 * (#(Cf k) : ℚ) := by dsimp only [n]; exact_mod_cast h.1
      linarith only [this]
    · rw [div_le_div_iff₀ hn_q (by norm_num)]
      have : 1000 * (#(Cf k) : ℚ) ≤ (313 : ℚ) * n := by dsimp only [n]; exact_mod_cast h.2.1
      linarith only [this]
    · have h1 : (911 : ℚ) * n ≤ 1000 * (3 * (#(Cf k) : ℚ) + (#(Cf 3) : ℚ)) := by dsimp only [n]; exact_mod_cast h.2.2.1
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℚ) ≤ 1000 * n by positivity)
      field_simp [hn_q.ne'] at h2 ⊢; linarith only [h2]
    · have h1 : 1000 * (3 * (#(Cf k) : ℚ) + (#(Cf 3) : ℚ)) ≤ (1067 : ℚ) * n := by dsimp only [n]; exact_mod_cast h.2.2.2
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℚ) ≤ 1000 * n by positivity)
      field_simp [hn_q.ne'] at h2 ⊢; linarith only [h2]
  have ha_lo_q : (218 : ℚ) / 1000 ≤ ((G.neighborSet u).ncard : ℚ) / n := by
    rw [div_le_div_iff₀ (by norm_num) hn_q]
    have : (218 : ℚ) * n ≤ 1000 * ((G.neighborSet u).ncard : ℚ) := by dsimp only [n]; exact_mod_cast ha_lo
    linarith only [this]
  have ha_hi_q : ((G.neighborSet u).ncard : ℚ) / n ≤ 285 / 1000 := by
    rw [div_le_div_iff₀ hn_q (by norm_num)]
    have : 1000 * ((G.neighborSet u).ncard : ℚ) ≤ (285 : ℚ) * n := by dsimp only [n]; exact_mod_cast ha_hi
    linarith only [this]
  have hBase_nn : ∀ g ∈ baseFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    have h0 := hCbig_q 0 (by decide); have h1 := hCbig_q 1 (by decide); have h2 := hCbig_q 2 (by decide)
    have hc3 : (#(Cf 3) : ℚ) / n = z 3 := by
      have h := hCf_split 3; rw [hcolu_empty] at h
      have hp : #(Cf 3) = #(P 3) := by dsimp [P, cellCol]; omega
      dsimp [z]; rw [hp]
    have hc0 : (#(Cf 0) : ℚ) / n = z 0 + z 4 := by have h := hCf_split 0; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc1 : (#(Cf 1) : ℚ) / n = z 1 + z 5 := by have h := hCf_split 1; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc2 : (#(Cf 2) : ℚ) / n = z 2 + z 6 := by have h := hCf_split 2; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hP6_nc : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard = #(P 6) := by
      have heq : ({w : V | col w = 2 ∧ G.Adj u w} : Set V) = (P 6 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
      rw [heq, Set.ncard_coe_finset]
    have hsym_q1 : z 5 ≤ z 4 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP4_nc, ← hP5_nc]; exact_mod_cast hsym.1
    have hsym_q2 : z 6 ≤ z 5 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP5_nc, ← hP6_nc]; exact_mod_cast hsym.2
    rw [hc0, hc3] at h0; rw [hc1, hc3] at h1; rw [hc2, hc3] at h2; rw [hc3] at hC3_lo_q hC3_hi_q
    rw [ha_eq] at ha_lo_q ha_hi_q
    exact baseFacets_nonneg (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) hz_sum
      (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (hz_nn 6)
      hC3_lo_q hC3_hi_q h0 h1 h2 ha_lo_q ha_hi_q hsym_q1 hsym_q2
  have hInit_nn : ∀ g ∈ initFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    dsimp only at hIncl
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hIncl
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
      · rw [hhp_iff]; dsimp only; linarith only [hi4]
      · rw [hhp_iff]; dsimp only; linarith only [hi5]
      · rw [hhp_iff]; dsimp only; linarith only [hi6]
      · rw [hhp_iff]; dsimp only; linarith only [hi7]
      · rw [hhp_iff]; dsimp only; linarith only [hi8]
  have hExcl_z : True := by
    trivial
  -- hcut_sound, heV_hi, heA4/5/6 (reused identically!)
  have hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask true Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      0 ≤ evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ≤
        50 * ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum := by
    intro Sm Tm hST_disj hTm_ind hS_nn hST_nn
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    let T : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Tm i.val then P i else ∅)
    have hbit_disj : ∀ i : Fin 7, ¬ (bitOn Sm i.val = true ∧ bitOn Tm i.val = true) := by
      intro i ⟨h1, h2⟩; simp only [beq_iff_eq] at hST_disj; simp only [bitOn, beq_iff_eq] at h1 h2
      have h0 : ((Sm &&& Tm) >>> i.val) &&& 1 = 0 := by rw [hST_disj]; simp
      have hland : ((Sm &&& Tm) >>> i.val) &&& 1 = ((Sm >>> i.val) &&& 1) &&& ((Tm >>> i.val) &&& 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_shiftRight]
        cases Sm.testBit (i.val + k) <;> cases Tm.testBit (i.val + k) <;> cases (1 : Nat).testBit k <;> rfl
      rw [hland, h1, h2] at h0; exact absurd h0 (by decide)
    have hdisj_ST : Disjoint S T := by
      rw [Finset.disjoint_left]; intro w hwS hwT
      simp only [S, T, Finset.mem_biUnion, Finset.mem_univ, true_and] at hwS hwT
      rcases hwS with ⟨i, hi⟩; rcases hwT with ⟨j, hj⟩
      by_cases hbi : bitOn Sm i.val = true
      · by_cases hbj : bitOn Tm j.val = true
        · rw [if_pos hbi] at hi; rw [if_pos hbj] at hj
          by_cases hij : i = j
          · subst hij; exact hbit_disj i ⟨hbi, hbj⟩
          · exact Finset.disjoint_left.mp (hP_disj i j hij) hi hj
        · rw [if_neg hbj] at hj; exact Finset.notMem_empty w hj
      · rw [if_neg hbi] at hi; exact Finset.notMem_empty w hi
    have hcard_mask : ∀ M : Nat,
        (#(Finset.univ.biUnion (fun i : Fin 7 => if bitOn M i.val then P i else ∅)) : ℚ) / n =
        (if bitOn M 0 then z 0 else 0) + (if bitOn M 1 then z 1 else 0) + (if bitOn M 2 then z 2 else 0) +
        (if bitOn M 3 then z 3 else 0) + (if bitOn M 4 then z 4 else 0) + (if bitOn M 5 then z 5 else 0) +
        (if bitOn M 6 then z 6 else 0) := by
      intro M
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 7)))
        (t := fun i : Fin 7 => if bitOn M i.val then P i else ∅)
        (fun i _ j _ hij => by change Disjoint (if bitOn M i.val then P i else ∅) (if bitOn M j.val then P j else ∅); split_ifs <;> simp [hP_disj i j hij])
      rw [hc]; simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]; dsimp [z]
      have hite : ∀ (b : Bool) (i : Fin 7), ((#(if b then P i else ∅) : ℕ) : ℚ) / n = if b then (#(P i) : ℚ) / n else 0 := by
        intro b i; cases b <;> simp
      simp only [Nat.cast_add, add_div, hite]
    have hT_ev : evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = 1000 * ((#T : ℚ) / n) := by
      dsimp [vec1000T, T]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Tm]
      have hb : ∀ (k : Nat) (v : ℚ), (bit1000 Tm k : ℚ) * v = 1000 * (if bitOn Tm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]; by_cases h : ((Tm >>> k) &&& 1 == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hS_ev : evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = 1000 * (1 / 2 - (#S : ℚ) / n) := by
      dsimp [vec500m1000S, S]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Sm]
      have hb : ∀ (k : Nat) (v : ℚ), ((-bit1000 Sm k : ℤ) : ℚ) * v = -1000 * (if bitOn Sm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]; by_cases h : ((Sm >>> k) &&& 1 == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hST_ev : evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) =
        1000 * ((#S : ℚ) / n + (#T : ℚ) / n - 1 / 2) := by
      dsimp [vec1000STm500, S, T]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Sm, hcard_mask Tm]
      have hb : ∀ (k : Nat) (v : ℚ), ((bit1000 Sm k + bit1000 Tm k : ℤ) : ℚ) * v =
          1000 * (if bitOn Sm k then v else 0) + 1000 * (if bitOn Tm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]
        by_cases h1 : ((Sm >>> k) &&& 1 == 1) = true <;> by_cases h2 : ((Tm >>> k) &&& 1 == 1) = true <;>
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hS_nat : 2 * #S ≤ Fintype.card V := by
      rw [hS_ev] at hS_nn; have h1 : (#S : ℚ) / n ≤ 1 / 2 := by linarith only [hS_nn]
      rw [div_le_iff₀ hn_q] at h1
      exact_mod_cast (show ((2 * #S : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) by push_cast; linarith only [h1])
    have hST_nat : Fintype.card V ≤ 2 * (#S + #T) := by
      rw [hST_ev] at hST_nn; have h1 : 1 / 2 ≤ (#S : ℚ) / n + (#T : ℚ) / n := by linarith only [hST_nn]
      have h2 := mul_le_mul_of_nonneg_right h1 hn_q.le; field_simp [hn_q.ne'] at h2
      exact_mod_cast (show (Fintype.card V : ℚ) ≤ ((2 * (#S + #T) : ℕ) : ℚ) by push_cast; linarith only [h2])
    have hT_ind : G.IsIndepSet (T : Set V) := by
      have hsub_ind : ∀ (I : Set V), G.IsIndepSet I → (∀ i : Fin 7, bitOn Tm i.val = true → (P i : Set V) ⊆ I) → G.IsIndepSet (T : Set V) := by
        intro I hI hsub x hx y hy hne hxy
        simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨i, hi⟩; rcases hy with ⟨j, hj⟩
        by_cases hbi : bitOn Tm i.val = true
        · rw [if_pos hbi] at hi
          by_cases hbj : bitOn Tm j.val = true
          · rw [if_pos hbj] at hj; exact hI (hsub i hbi hi) (hsub j hbj hj) hne hxy
          · rw [if_neg hbj] at hj; exact absurd hj (Finset.notMem_empty y)
        · rw [if_neg hbi] at hi; exact absurd hi (Finset.notMem_empty x)
      simp only [isIndepMask, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hTm_ind
      rcases hTm_ind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ hAf_ind (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Af _ (by decide)))
    have hcut := fractional_sparse_half_cleared G hn hH S T hdisj_ST hT_ind hS_nat hST_nat
    have heS : ((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then Efn i.val j.val else 0 := by
      rw [induce_biUnion_indep_edges G P hP_disj hP_ind Sm]
      simp only [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hEfn_fin]
      · simp
    have hcrST : (crossEdges G S T : ℚ) / n ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7,
          if i.val < j.val ∧ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true))
          then Efn i.val j.val else 0 := by
      rw [crossEdges_biUnion_disj G P hP_disj Sm Tm hST_disj]
      simp only [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hEfn_fin]
      · simp
    have hRHS_eq : ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum =
        evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
        evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * ((crossEdges G S T : ℚ) / n ^ 2) := by
      rw [← hsum_all_eq_edges (fun i j => evalLin (ceV7 Sm Tm i j) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)),
        heS, hcrST, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val
      · by_cases hSS : bitOn Sm i.val = true ∧ bitOn Sm j.val = true
        · have hnotST : ¬ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩); exact hbit_disj j ⟨hSS.2, h⟩; exact hbit_disj i ⟨hSS.1, h⟩
          have hce : ceV7 Sm Tm i.val j.val = vec1000T Tm := by dsimp [ceV7]; simp [hSS.1, hSS.2]
          rw [hce, if_pos hlt, if_pos ⟨hlt, hSS⟩, if_neg (fun h => hnotST h.2)]; ring
        · by_cases hST : (bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true)
          · have h1 : (bitOn Sm i.val && bitOn Sm j.val) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hSS; simpa [Bool.and_eq_true] using h
            have h2 : ((bitOn Sm i.val && bitOn Tm j.val) || (bitOn Sm j.val && bitOn Tm i.val)) = true := by rcases hST with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
            have hce : ceV7 Sm Tm i.val j.val = vec500m1000S Sm := by
              dsimp [ceV7]; rw [if_neg (by rw [h1]; decide), if_pos h2]
            rw [hce, if_pos hlt, if_neg (fun h => hSS h.2), if_pos ⟨hlt, hST⟩]; ring
          · have h1 : (bitOn Sm i.val && bitOn Sm j.val) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hSS; simpa [Bool.and_eq_true] using h
            have h2 : ((bitOn Sm i.val && bitOn Tm j.val) || (bitOn Sm j.val && bitOn Tm i.val)) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hST; simpa [Bool.or_eq_true, Bool.and_eq_true] using h
            have hce : ceV7 Sm Tm i.val j.val = zeroV7 := by
              dsimp [ceV7]; rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)]
            rw [hce, if_pos hlt, if_neg (fun h => hSS h.2), if_neg (fun h => hST h.2), evalLin_zero]; ring
      · simp [hlt]
    dsimp only at hcut
    rw [hRHS_eq, hT_ev, hS_ev]
    have hLHS : 50 * (1000 * ((#T : ℚ) / n) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
        1000 * (1 / 2 - (#S : ℚ) / n) * ((crossEdges G S T : ℚ) / n ^ 2)) =
        1000 * (50 * (((#T : ℚ) / n) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
          (1 / 2 - (#S : ℚ) / n) * ((crossEdges G S T : ℚ) / n ^ 2))) := by ring
    rw [hLHS]; linarith only [hcut]
  have heV : (G.edgeSet.ncard : ℚ) / n ^ 2 = ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then Efn i.val j.val else 0 := by
    have h127 : Finset.univ.biUnion (fun i : Fin 7 => if bitOn 127 i.val then P i else ∅) = Finset.univ := by
      have : ∀ i : Fin 7, bitOn 127 i.val = true := fun i => by fin_cases i <;> decide
      simp only [this, ↓reduceIte]; exact hP_part
    have heq_univ : G.edgeSet.ncard = (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard := by
      rw [Finset.coe_univ]; symm
      refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he; rcases e with ⟨⟨x, _⟩, ⟨y, _⟩⟩; exact he
      · intro e₁ e₂ _ _ h
        rcases e₁ with ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩; rcases e₂ with ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩
        simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro e he; rcases e with ⟨x, y⟩; exact ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), he, rfl⟩
    rw [heq_univ, ← h127, induce_biUnion_indep_edges G P hP_disj hP_ind 127]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : bitOn 127 i.val = true := by fin_cases i <;> decide
    have hj : bitOn 127 j.val = true := by fin_cases j <;> decide
    by_cases hlt : i.val < j.val
    · simp [hlt, hi, hj, Efn, i.isLt, j.isLt]
    · simp [hlt]
  have heV_hi : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 := by
    have h1 : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum = (G.edgeSet.ncard : ℚ) / n ^ 2 := by
      rw [heV]; have h2 := hsum_all_eq_edges (fun _ _ => (1 : ℚ)); simp only [one_mul] at h2; exact h2.symm
    rw [h1, div_le_iff₀ hn2_q]
    have : (100000 * G.edgeSet.ncard : ℚ) < 11335 * n ^ 2 := by dsimp only [n]; exact_mod_cast he11335
    linarith only [this]
  have heAq_bound : ∀ q : Fin 7, 4 ≤ q.val →
      ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum ≤
      z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
    intro q hq4
    have hsum_q : ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
        (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 := by
      have h1 := hsum_all_eq_edges (fun i j => if i == q.val || j == q.val then (1 : ℚ) else 0)
      have h1' : ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
          ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0 := by
        have hmap : ((edgesOf true).map (fun e => (if e.1 == q.val || e.2.1 == q.val then (1 : ℚ) else 0) * Efn e.1 e.2.1)).sum =
            ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum := by
          congr 1; apply List.map_congr_left; intro e _; split_ifs <;> ring
        rw [← hmap, ← h1]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i.val < j.val <;> by_cases hq : i.val = q.val ∨ j.val = q.val
        · have hb : (i.val == q.val || j.val == q.val) = true := by
            rcases hq with h | h <;> simp [h]
          simp only [hlt, hq, hb, and_self, ↓reduceIte, one_mul]
        · have hb : (i.val == q.val || j.val == q.val) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact hq h
          simp only [hlt, hq, hb, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul]
        · simp only [hlt, false_and, ↓reduceIte]
        · simp only [hlt, false_and, ↓reduceIte]
      rw [h1']
      have hcr_all : crossEdges G (P q) Finset.univ = ∑ i : Fin 7, crossEdges G (P i) (P q) := by
        rw [← hP_part]
        have hsum_biU_r : ∀ (s : Finset (Fin 7)), crossEdges G (P q) (s.biUnion P) = ∑ i ∈ s, crossEdges G (P i) (P q) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [crossEdges_empty_right]
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hda : Disjoint (P a) (s.biUnion P) := by
              rw [Finset.disjoint_biUnion_right]; intro j hj; exact hP_disj a j (fun h => ha (h ▸ hj))
            rw [crossEdges_union_right G _ _ _ hda, crossEdges_comm G (P q) (P a), ih]
        exact hsum_biU_r Finset.univ
      rw [hcr_all, Nat.cast_sum, Finset.sum_div]
      have hzero_ge4 : ∀ i : Fin 7, 4 ≤ i.val → crossEdges G (P i) (P q) = 0 := fun i hi => hforb i q (Or.inr ⟨hi, hq4⟩)
      have hE_eq : ∀ i : Fin 7, (crossEdges G (P i) (P q) : ℚ) / n ^ 2 = if i.val < q.val then Efn i.val q.val else 0 := by
        intro i; by_cases hlt : i.val < q.val
        · rw [if_pos hlt, hEfn_fin]
        · rw [if_neg hlt, hzero_ge4 i (by omega)]; simp
      simp_rw [hE_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hzero_r : ∀ j : Fin 7, i.val = q.val → i.val < j.val → Efn i.val j.val = 0 := by
        intro j hi hlt; rw [hEfn_fin, hforb i j (Or.inr ⟨by omega, by omega⟩)]; simp
      have hinner : (∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0) =
          (∑ j : Fin 7, if j = q then (if i.val < q.val then Efn i.val q.val else 0) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjq : j = q
        · subst hjq; by_cases hlt : i.val < j.val <;> simp [hlt]
        · have hjne : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          by_cases hlt : i.val < j.val
          · by_cases hiq : i.val = q.val
            · rw [if_pos ⟨hlt, Or.inl hiq⟩, if_neg hjq, hzero_r j hiq hlt]
            · simp [hlt, hiq, hjne, hjq]
          · simp [hlt, hjq]
      rw [hinner, Finset.sum_ite_eq', if_pos (Finset.mem_univ q)]
    rw [hsum_q]
    have hcr_le : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) ≤ (#(P q) : ℚ) * (5068 * n - 10000 * (#Af : ℚ)) := by
      have hnat : 10000 * crossEdges G (P q) Finset.univ ≤ #(P q) * (5068 * Fintype.card V - 10000 * #Af) := by
        rw [crossEdges_comm, crossEdges_eq_sum_right]
        have hterm : ∀ w ∈ P q, 10000 * (Finset.univ.filter (fun a => G.Adj a w)).card ≤ 5068 * Fintype.card V - 10000 * #Af := by
          intro w hw
          have hwA : G.Adj u w := by
            have := hP_sub_Af q hq4 hw; simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          have hdeg : (Finset.univ.filter (fun a => G.Adj a w)).card = (G.neighborSet w).ncard := by
            have heq : G.neighborSet w = ((Finset.univ.filter (fun a => G.Adj a w) : Finset V) : Set V) := by
              ext a; simp [SimpleGraph.mem_neighborSet, G.adj_comm]
            rw [heq, Set.ncard_coe_finset]
          have hb := hb_le w hwA; rw [hAf_ncard] at hb; rw [hdeg]; omega
        have hsum_le := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_le; exact hsum_le
      have hge : 10000 * #Af ≤ 5068 * Fintype.card V := by
        rw [← hAf_ncard]; omega
      have hq' : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) ≤ (#(P q) : ℚ) * ((5068 * Fintype.card V - 10000 * #Af : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hge] at hq'; push_cast at hq'; exact hq'
    have hdiv := div_le_div_of_nonneg_right hcr_le (show (0 : ℚ) ≤ 10000 * n ^ 2 by positivity)
    have hAf_q : (#Af : ℚ) / n = z 4 + z 5 + z 6 := by rw [← hAf_ncard]; exact ha_eq
    have hL : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) / (10000 * n ^ 2) = (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 :=
      aq_div_lhs (crossEdges G (P q) Finset.univ : ℚ) n hn_q.ne'
    have hR : (#(P q) : ℚ) * (5068 * n - 10000 * (#Af : ℚ)) / (10000 * n ^ 2) = z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
      rw [← hAf_q]; exact aq_div_eq (#(P q) : ℚ) (#Af : ℚ) n hn_q.ne'
    linarith only [hdiv, hL, hR]
  have hba_ev : evalLin vec5068m10000A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 10000 = 5068 / 10000 - (z 4 + z 5 + z 6) := by
    dsimp [vec5068m10000A]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA4_ev : evalLin vec1000A4 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 4 := by
    dsimp [vec1000A4]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA5_ev : evalLin vec1000A5 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 5 := by
    dsimp [vec1000A5]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA6_ev : evalLin vec1000A6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 6 := by
    dsimp [vec1000A6]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hmain := hCert (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) Efn
    (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (by linarith only [hz_sum, hz_nn 6])
    hE_nn heV_hi
    (by rw [hA4_ev, hba_ev]; exact heAq_bound 4 (by decide))
    (by rw [hA5_ev, hba_ev]; exact heAq_bound 5 (by decide))
    (by rw [hA6_ev, hba_ev]; exact heAq_bound 6 (by decide))
    hcut_sound hInit_nn hExcl_z
  have hA_ev : evalLin vec1000A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = ((G.neighborSet u).ncard : ℚ) / n := by
    rw [ha_eq]; dsimp [vec1000A]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have heVA : ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ) / n ^ 2 =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ i.val < 4 ∧ j.val < 4 then Efn i.val j.val else 0 := by
    have h15 : ((Finset.univ.biUnion (fun i : Fin 7 => if bitOn 15 i.val then P i else ∅) : Finset V) : Set V) =
        Set.univ \ G.neighborSet u := by
      ext w; simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_diff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp [bitOn, P, Af] at hi <;> exact ⟨Set.mem_univ w, hi.2⟩
      · intro hw; generalize hc : col w = k; fin_cases k
        · exact ⟨0, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨1, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨2, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨3, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
    rw [← h15, induce_biUnion_indep_edges G P hP_disj hP_ind 15]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hbi : bitOn 15 i.val = decide (i.val < 4) := by fin_cases i <;> decide
    have hbj : bitOn 15 j.val = decide (j.val < 4) := by fin_cases j <;> decide
    by_cases hlt : i.val < j.val <;> by_cases hi4 : i.val < 4 <;> by_cases hj4 : j.val < 4
    · simp [hlt, hi4, hj4, hbi, hbj, Efn, i.isLt, j.isLt]
    all_goals simp [hlt, hi4, hj4, hbi, hbj]
  have hobj_edges : ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum =
      ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) / n ^ 2 := by
    rw [add_div, heV, heVA]
    have hcomb : (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then Efn i.val j.val else 0) +
        (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ i.val < 4 ∧ j.val < 4 then Efn i.val j.val else 0) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then (if i.val < 4 ∧ j.val < 4 then (2 : ℚ) else 1) * Efn i.val j.val else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val <;> by_cases h4 : i.val < 4 ∧ j.val < 4 <;> simp [hlt, h4] <;> ring
    rw [hcomb, hsum_all_eq_edges (fun i j => if i < 4 ∧ j < 4 then (2 : ℚ) else 1)]
    simp [edgesOf]
  rw [hA_ev, hobj_edges] at hmain
  have hlt_q : ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) / n ^ 2 +
      (1 / 5) * (((G.neighborSet u).ncard : ℚ) / n) < (21578 : ℚ) / 100000 := by
    have hq : (100000 : ℚ) * ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) +
        20000 * n * ((G.neighborSet u).ncard : ℚ) < (21578 : ℚ) * n ^ 2 := by dsimp only [n]; exact_mod_cast hobj_lt
    exact obj_lt_of_scaled (G.edgeSet.ncard : ℚ) ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)
      ((G.neighborSet u).ncard : ℚ) n (21578 : ℚ) hn_q hq
  linarith only [hmain, hlt_q]

/- ## Section 5: Per-Leaf Exact Kernel Certificates (15 leaves) and Proof of `OMA.solution` -/

private def G_2 : List V7 := initFacets
private def G_51 : List V7 := G_2 ++ [⟨-1435, 3000, 2000, 2000, 1000, 0, -1000⟩]
private def G_52 : List V7 := G_2 ++ [negV7 ⟨-1435, 3000, 2000, 2000, 1000, 0, -1000⟩]
private def G_53 : List V7 := G_51 ++ [⟨2025, -1000, -1000, -3000, -4000, -2000, -2000⟩]
private def G_54 : List V7 := G_51 ++ [negV7 ⟨2025, -1000, -1000, -3000, -4000, -2000, -2000⟩]
private def G_55 : List V7 := G_53 ++ [⟨130, 0, 1000, -2000, 1000, 0, -1000⟩]
private def G_56 : List V7 := G_53 ++ [negV7 ⟨130, 0, 1000, -2000, 1000, 0, -1000⟩]
private def G_57 : List V7 := G_52 ++ [⟨840, -1000, 1000, -2000, -1000, -1000, -2000⟩]
private def G_58 : List V7 := G_52 ++ [negV7 ⟨840, -1000, 1000, -2000, -1000, -1000, -2000⟩]
private def G_59 : List V7 := G_57 ++ [⟨2345, -1000, -2000, -4000, -4000, -2000, -1000⟩]
private def G_60 : List V7 := G_57 ++ [negV7 ⟨2345, -1000, -2000, -4000, -4000, -2000, -1000⟩]
private def G_61 : List V7 := G_59 ++ [⟨-2085, 3000, 3000, 2000, 0, 3000, 3000⟩]
private def G_62 : List V7 := G_59 ++ [negV7 ⟨-2085, 3000, 3000, 2000, 0, 3000, 3000⟩]
private def G_63 : List V7 := G_61 ++ [⟨-75, 1000, -2000, 2000, 0, -1000, 0⟩]
private def G_64 : List V7 := G_61 ++ [negV7 ⟨-75, 1000, -2000, 2000, 0, -1000, 0⟩]
private def G_65 : List V7 := G_63 ++ [⟨-2175, 3000, 3000, 1000, 3000, 2000, 2000⟩]
private def G_66 : List V7 := G_63 ++ [negV7 ⟨-2175, 3000, 3000, 1000, 3000, 2000, 2000⟩]
private def G_67 : List V7 := G_64 ++ [⟨40, 1000, 0, 0, 0, -2000, 0⟩]
private def G_68 : List V7 := G_64 ++ [negV7 ⟨40, 1000, 0, 0, 0, -2000, 0⟩]
private def G_69 : List V7 := G_62 ++ [⟨-480, 1000, 1000, 2000, 0, -2000, -1000⟩]
private def G_70 : List V7 := G_62 ++ [negV7 ⟨-480, 1000, 1000, 2000, 0, -2000, -1000⟩]
private def G_71 : List V7 := G_60 ++ [⟨75, 2000, -1000, -1000, 1000, -2000, 1000⟩]
private def G_72 : List V7 := G_60 ++ [negV7 ⟨75, 2000, -1000, -1000, 1000, -2000, 1000⟩]
private def G_73 : List V7 := G_71 ++ [⟨-1835, 4000, 2000, 0, 1000, 4000, 2000⟩]
private def G_74 : List V7 := G_71 ++ [negV7 ⟨-1835, 4000, 2000, 0, 1000, 4000, 2000⟩]
private def G_75 : List V7 := G_58 ++ [⟨-2270, 4000, 2000, 2000, 3000, 1000, 2000⟩]
private def G_76 : List V7 := G_58 ++ [negV7 ⟨-2270, 4000, 2000, 2000, 3000, 1000, 2000⟩]
private def G_77 : List V7 := G_75 ++ [⟨710, -1000, 0, 1000, -2000, -3000, -1000⟩]
private def G_78 : List V7 := G_75 ++ [negV7 ⟨710, -1000, 0, 1000, -2000, -3000, -1000⟩]

private def L_24 : List Nat := [1000000,0,0,0,6,129295994587793519068252,1819768456776828646403,65974438254813208691918,67138310591154970537015,111747133440357775987733,59566245905785091943441,23,384042,3,3904,128009,64017,42624076,7,775232,8576010,18688025,2112034,768035,6144036,3008037,384025,3,3904,128009,64013,1536035,6,8256,64017,64020,384029,384030,192034,17408081,7,1041088,1696013,5952025,4608030,1248034,1664035,1536037,149,1,95,31232098,7,1605568,7616017,14720025,4864030,1920034,2560035,4032037,198,2,89,93,416050,7,18368,16017,16025,96029,192030,64035,16036,166,1,93,147,1,94,1024005,7,45248,256022,64025,64030,192031,64034,128037,307203,7,12736,12817,51222,38425,38429,115230,25634,960006,7,28352,64022,320025,512029,160030,32031,64036,1536010,7,60608,64009,256017,128020,192022,768025,192036,19209,5,1152,6409,1613,3222,1634,2048069,7,24128,256022,704025,192030,64031,192034,384037,3481617,7,338496,480013,140825,614430,57634,76835,204837,3648049,7,196224,320013,344020,480030,216034,288035,504037,332884,6,15552,166425,89629,140831,51235,12836,24576100,7,1523008,3328010,1344017,5504025,1152034,1536035,5440037,3840012,7,210752,368010,432022,736025,48034,624036,224037,31232034,7,2927424,6208017,2944025,4096030,384034,512035,2368037,25,1938300928,4714414105,9210875933,1275142174,6462406687,1927532579,1646383140,5332320868,1093583498,314733219,1005519714,985199460,608105317,2880529490,8475169887,92910877,2699810210,6264141219,6126650981,3425093538,4003678117,193063076,1292015844,3467493,4586223973,3,128263168,31550209,43871746,41,1114112256,7,1041088,1696013,5952025,4608030,1248034,1664035,1536037,7,280804352,307360022,218483545,197892125,23096734,20016932,289485605,26624065,7,18368,16017,16025,96029,192030,64035,16036,7,100633344,310364689,340009558,246682521,694326623,38211426,33898597,1572864130,7,1523008,3328010,1344017,5504025,1152034,1536035,5440037,7,209750080,571024081,1460189593,1321570782,26348323,393054372,651370981,2727937027,7,775232,8576010,18688025,2112034,768035,6144036,3008037,7,484375616,414554125,553974617,805808350,209818210,392263395,209184869,24576260,3,3904,128009,64017,7,101007744,416695505,1135300569,362412765,1337828190,476813731,490986596,24580101,3,3904,128009,64017,7,415346048,1241151242,257985617,385928729,853788574,482300451,328956965,24576262,3,3904,128009,64013,3,277562573,203966434,350698724,24578055,3,3904,128009,64013,7,438151168,717443857,793787097,1729467166,307793442,558502627,564531429,2727936072,7,775232,8576010,18688025,2112034,768035,6144036,3008037,7,48624512,567305226,73663825,89163298,175649507,223258852,335738405,24580105,3,3904,128009,64013,4,580181120,24601873,121461283,282101029,1998848258,7,1605568,7616017,14720025,4864030,1920034,2560035,4032037,7,145473152,1037549130,226604377,849336862,10143139,173787620,319812325,233472129,7,196224,320013,344020,480030,216034,288035,504037,7,325861504,122033425,571053401,673119837,690579486,47897059,103320804,2727938058,7,775232,8576010,18688025,2112034,768035,6144036,3008037,5,376358144,217348817,187409694,102031779,108122085,131072139,6,68416,512009,96013,192025,32034,384035,3,436858526,57378402,172786661,131072268,6,68416,512009,96013,192025,32034,384035,2,256843358,27538658,1966604,7,448,6425,3869,1310,5151,5155,3877,7,32442496,62793681,230285650,1055143646,103594402,316235043,148025061,131072077,6,68416,512009,96013,192025,32034,384035,3,277318553,743977309,35207589,1998848517,7,1605568,7616017,14720025,4864030,1920034,2560035,4032037,4,252061770,340513117,17430434,20276964,1966158,7,448,6425,3869,1310,5151,5155,3877,7,6435456,366202445,473094353,535941401,142260130,146006051,340974949,1966223,7,448,6425,3869,1310,5151,5155,3877,2,278481821,18266531,233472519,7,196224,320013,344020,480030,216034,288035,504037,3,60888017,648555806,125646819,24577040,3,3904,128009,64017,7,396354240,191583053,96173841,621150430,144987362,359641891,343310245,21299264,6,15552,166425,89629,140831,51235,12836,7,190200640,205090902,36740313,90424477,573916191,70426980,121135461,135168071,6,140992,224009,96013,128020,288035,192036,2,55825890,120528611,1114112521,7,1041088,1696013,5952025,4608030,1248034,1664035,1536037,6,559999705,273582367,69654178,121286627,95989668,237335333,2727938193,7,775232,8576010,18688025,2112034,768035,6144036,3008037,7,11055872,51468749,2321177497,1146954717,562118371,403969060,379266341,2727936146,7,775232,8576010,18688025,2112034,768035,6144036,3008037,2,187614925,206563556,1572864522,7,1523008,3328010,1344017,5504025,1152034,1536035,5440037,4,264446809,529244061,84775138,45355109,24576083,3,3904,128009,64017,5,851369354,120782993,442858329,175608547,38507748,24576148,3,3904,128009,64013,6,214318989,473573785,358015391,182236706,134036643,115995300,1114112149,7,389696,992013,2496025,6144030,2208034,2944035,2048037,4,49597213,130566238,110414370,78626277,1114112525,7,389696,992013,2496025,6144030,2208034,2944035,2048037,6,9715601,912575577,1724546205,133125086,228535778,200560739,1114112270,7,389696,992013,2496025,6144030,2208034,2944035,2048037,4,276801374,27142178,26730467,97355045,1998848523,7,124736,4672017,11392025,11776030,128034,5376035,3392037,7,53279168,687949593,455975134,1127953119,219976354,292510307,20984549,1998848271,7,124736,4672017,11392025,11776030,128034,5376035,3392037,4,642729689,25957853,108368611,72322661,1998848085,7,124736,4672017,11392025,11776030,128034,5376035,3392037,7,96940416,168337609,63841869,315603929,296949278,114667491,33619365,21299715,6,15552,166425,89629,140831,51235,12836,2,21425502,674985503,9831433,5,4672,51209,6413,38425,19234,4,573885853,57740702,11749667,53019557,52429897,6,97728,320009,64010,230425,38434,51235,3,723000601,108186147,55164965,12288,1,95,1,271904413,24580374,3,3904,128009,64013,7,40327872,423177677,134750233,213522974,166162978,379655971,39519397,0,0,8,16720578137,826787421,10543842916,4956534693,138422434,704764067,4545468580,6269384869,5,245139459,90927492,16875904,133587649,1591010754,7,36028700249,15917057634,17214002787,11569268325,6437423013,2289883300,3274262757,4,504632771,576660608,33798465,124333634,10,7940572761,8180311646,21340522085,24261498725,8845645731,19055253475,4417185954,7505094819,3866249380,6564358371,3,752430979,108202820,354794306,12,848393635,4767295065,6500288098,15272789603,12852840290,35994290079,10940135332,15152121823,5164238821,4754016420,5898066085,2585729252,2,95772416,1944221250,13,4024649123,11925415517,7861933666,1714349668,1121736546,11791079326,32005539743,33163507621,2015418339,1409890467,928073956,3656304869,5863147813,3,574557443,725926336,299825601,7,3596850595,6829606498,822298211,9093658213,6190876515,1656661986,1918068899,3,359878595,53831876,1477693441,13,27879482969,7134762594,1698768483,10338297444,21457811045,7047907235,3805198306,11709798373,2403711138,25663652,282015909,1113708771,5359429989,4,2651139,41166021,199334784,336295361,12,41448146521,8592205407,1489966690,18316670563,10301068900,6841656933,23279556445,6374467554,251725986,4635900068,610117797,2924857572,1,144210241,11,4420703833,7400068706,8809281123,3222693476,6291965790,1724929890,3788437410,85297061,1973655715,3088234661,3667470564,2,176200963,1184252225,15,870507365,1067107746,32708941401,14048597603,673855076,26891523685,19702359902,11408222050,999327650,9774606309,341534882,831678628,2034845923,8831834341,265693476,2,52117184,633853314,10,156001442,52022912601,26096629341,15589611106,23129323109,3919878050,1274406820,1570404325,3635362,780236963,3,29696067,40832517,127628416,10,19492648345,29680977497,2750027359,3973023332,19493897829,8382724002,6325700581,569551010,1268529315,674896100,2,446978181,171483968,16,235504482,2455496099,7380547161,1651099229,11704202846,7845717602,3410138723,16605910629,13911140197,11252508642,3346565092,4105365666,4960344227,3874244772,3190630628,187251045,3,381433731,175564996,526776834,13,8711247269,11251070553,14138619486,929822306,5071734371,23245403749,1401485219,5443131362,16057595877,574560420,2453305572,1006197029,2938890597,2,155585091,483405697,12,24168596121,13594805849,11246962269,6745208419,1481123428,10468476517,17612760926,5154158562,745883813,1203968227,5840713956,4437551461,3,120231365,200352580,268603202]
private theorem ok_24 : checkLeafNats true 21578 G_55 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,0,0,0,4,44577299725642044744746,31717462403292588422257,52872253847911516425416,149376024602967969952886,22,11776042,7,17984,5824010,1776020,176034,64035,512036,528037,11392076,7,168512,2144021,256025,352034,128035,1024036,928037,1377305,7,26048,25625,793631,125474,117795,148516,363557,144035,7,832,8020,51229,33630,19234,1635,4837,2048081,7,118208,128020,832025,320030,704031,192034,256035,149,1,95,1280098,7,76352,416025,761629,236830,153634,204835,134437,198,2,89,93,21120050,7,977728,128020,6464029,9024030,3328035,576036,768037,166,1,93,147,1,94,307205,6,12736,12821,51222,38429,115231,25634,704003,7,31168,96022,64025,160029,256030,64034,32037,312326,7,6208,48661,15382,135709,115230,15396,20517,2432010,7,143552,32010,96021,160022,576029,160036,608037,13952009,7,999232,704022,576025,3200031,1984034,1664036,2176037,34373,6,6101,729,2525,7902,6815,4322,3200017,7,298176,336020,512025,1536031,144034,192035,176037,4096049,7,219328,448020,192029,256030,1600031,384034,512035,3328084,7,99776,832021,64029,1664030,576031,512035,128036,4096100,7,220608,576021,1216029,256030,576031,384034,512035,844812,6,44864,73621,102422,3234,115236,9637,27,485392384,1589514258,10133835805,5727698974,808955939,127291428,2147049509,15546225305,1729409699,3638809893,3036587353,5018211747,1692546469,373491298,11554436959,6445684579,136890212,8008873954,524339173,788154530,151001251,429611172,2189826213,1777993956,1119312164,1873279269,489539941,1,40236352,39,131072256,7,118208,128020,832025,320030,704031,192034,256035,7,263181888,23769620,171996246,532622237,227410590,46476834,22537573,1351680065,7,977728,128020,6464029,9024030,3328035,576036,768037,7,89632384,52286294,1415022941,518304030,116595426,20756452,457781349,262144130,7,220608,576021,1216029,256030,576031,384034,512035,7,86558080,146870997,778177693,659503326,23446755,59092196,20200613,729089027,7,168512,2144021,256025,352034,128035,1024036,928037,7,320129152,124730073,77319901,720852574,178219618,454468195,164820069,753664260,7,17984,5824010,1776020,176034,64035,512036,528037,7,22911573,99099545,1288423965,1196362782,566965475,305018404,655362341,753668101,7,17984,5824010,1776020,176034,64035,512036,528037,7,238031808,1936796490,486350930,651283549,1842863454,759954915,33421540,88146182,7,26048,25625,793631,125474,117795,148516,363557,6,1155670482,1992624095,387884514,286813539,601252,447661925,88147975,7,26048,25625,793631,125474,117795,148516,363557,7,438250624,699598681,1601941021,1240311710,159412511,371560034,715850531,729088072,7,168512,2144021,256025,352034,128035,1024036,928037,6,174987733,396485341,117923871,123676130,320024227,252164580,88150025,7,26048,25625,793631,125474,117795,148516,363557,7,440837376,22254293,2233875999,351845474,639744995,43192996,476861285,81920258,7,76352,416025,761629,236830,153634,204835,134437,7,202518912,672939530,81210901,253895069,842539294,32690851,129045732,262144129,7,219328,448020,192029,256030,1600031,384034,512035,6,254490304,178948569,186024413,527647646,20585123,14936869,729090058,7,168512,2144021,256025,352034,128035,1024036,928037,5,293701248,546856989,7000994,173511907,389776741,440729739,7,266304,921625,1024031,384034,1484835,524836,691237,3,357037785,444721375,53946978,440729868,7,266304,921625,1024031,384034,1484835,524836,691237,4,221687070,353627551,74660578,45391717,157286924,7,3776,320021,448029,460830,729631,76834,512035,7,110299328,185468882,623309853,244355486,173066655,61558114,165506147,440729677,7,266304,921625,1024031,384034,1484835,524836,691237,3,169916121,1228516701,63853346,81920517,7,76352,416025,761629,236830,153634,204835,134437,6,272496458,794394653,118219234,74785059,48701924,230499941,157286478,7,3776,320021,448029,460830,729631,76834,512035,7,66413760,550721618,1119180319,156122146,325669603,67711396,272113765,157286543,7,3776,320021,448029,460830,729631,76834,512035,4,63711389,87296162,156813603,69164261,262144519,7,219328,448020,192029,256030,1600031,384034,512035,5,39210580,573410525,61095006,245915427,134115749,753665040,7,17984,5824010,1776020,176034,64035,512036,528037,7,458907840,296403929,738735518,2154078623,360956834,723686371,327534629,212992064,7,99776,832021,64029,1664030,576031,512035,128036,7,75115904,420750745,646826077,550507423,24839715,101159716,35382501,331776071,7,361536,296020,832031,136034,832035,640036,408037,5,56613981,24633378,141301731,74920548,160410213,131072521,7,118208,128020,832025,320030,704031,192034,256035,6,454828505,1147441055,144847842,316846883,280767204,27798693,729090193,7,168512,2144021,256025,352034,128035,1024036,928037,7,86585728,288214730,851611609,678281117,267961950,27263138,217752611,729088146,7,168512,2144021,256025,352034,128035,1024036,928037,2,294061215,278129892,262144522,7,220608,576021,1216029,256030,576031,384034,512035,1,90328029,753664083,7,17984,5824010,1776020,176034,64035,512036,528037,6,416385738,640450905,624493149,45540130,180551139,190714533,88146068,7,26048,25625,793631,125474,117795,148516,363557,3,171383778,103230307,160431909,393216149,7,110272,384021,64025,2624030,1472031,960034,1280035,5,36158233,317981,6117730,27581539,1267812,393216525,7,110272,384021,64025,2624030,1472031,960034,1280035,7,622778378,30205333,865915417,1466213533,973163486,391253602,220463779,393216270,7,110272,384021,64025,2624030,1472031,960034,1280035,2,367070367,60621026,81920523,7,11584,352025,467229,505630,51234,281635,44837,7,23493120,1080083545,16576029,632695838,1408243743,188675746,444365667,81920271,7,11584,352025,467229,505630,51234,281635,44837,3,275239769,515728925,5588643,81920085,7,11584,352025,467229,505630,51234,281635,44837,7,72498432,258485322,616367961,685155551,208701730,296592163,53972772,212992515,7,99776,832021,64029,1664030,576031,512035,128036,1,196819679,440730633,7,255424,2137625,844831,1177634,192035,691236,742437,3,444468185,676071709,7242660,145818697,7,281152,224021,332825,172834,166435,192036,352037,3,584071257,135812067,8680804,0,0,8,11994871385,9568249698,17075681125,10260948959,4156872674,4037052580,4063488293,456366437,3,932086016,136558209,91873666,9,15772595801,9690048098,3424765539,1963820899,12217391071,2580838370,1578842275,1012312229,3052017957,3,1099334337,82826242,202901891,14,14929073753,1036609122,8866666083,12392761181,9359407074,14103484387,5094275044,4797921442,5197310115,4745685156,8112744613,5412493539,1625987364,914774309,2,544665088,562598465,17,246273443,16663012953,3376117346,20448568931,2761926499,39500822431,13382530980,12874803167,5315733474,2373478373,771336355,4058257572,17528997,7362357476,2295761125,6908647717,3154057573,1,848386368,12,5244519843,16881223263,14728361570,2630776420,688076643,5427140453,36707973023,21750278111,5277607906,305809571,2539374756,643545316,4,198242240,1213596225,407926338,535406467,10,7214552675,14576691037,9685428067,3300087778,8174233573,287979682,3368446115,2301548708,1485822245,5269465445,1,281768513,8,7829382745,5872883298,6823523939,9586956131,5373921250,2798483619,3844118821,2404178277,3,393285760,21213570,581797443,14,20508526169,3486832226,6873671267,2164844132,31417743197,2803402660,7407994850,1834891235,258197666,31328419,2520303780,844237028,4797982949,6495791397,0,13,2886481497,7590032994,2737239652,26219386717,6287726435,12587055074,170325989,173209762,4289779875,802920612,899516644,99481829,2956101925,3,663222657,223977794,163217347,8,7933392473,9025820514,952895461,4365981858,1114286243,2097543332,2782898341,167512291,2,303785408,308954050,10,2409309602,33890862681,38796510813,10215192162,7623145314,1670629284,4421789861,1599244515,3194435813,982714725,0,11,2143745634,3318192034,1460582309,12677662690,12806473701,1366472866,3193993379,2248104101,1867872484,1290643685,2784954725,2,26501248,369127363,17,4208813475,13113751129,23864559197,1125480031,8865269346,32617871327,23951476706,25032288229,4952307874,5916063907,3341994148,9746008229,2040584420,2165246181,241285412,4089878821,6277532005,3,121268928,507300865,112819714,14,3874186405,7881926233,12162176605,6251402850,21715085149,10119608290,9338517476,7036004325,1836275875,2932328612,27265189,3010201828,4753115365,7203576101,2,442793857,180638914,15,59413794,21364160089,101124777823,14370625378,4716525411,28160857957,4086048674,3442292644,30283904933,5847603173,193231010,700373156,6979762341,6716020964,8162789669,3,288013824,185007298,111582979]
private theorem ok_25 : checkLeafNats true 21578 G_56 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,0,0,0,5,86787933200652653878430,1817667370596247907360,41856337631879460293656,59249227015950620189759,41480765863226962396456,22,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,7680035,7,27584,960020,768022,1984029,64031,640034,512036,7680081,7,457152,1312013,512021,576025,96034,384035,768036,149,1,95,5120098,7,309056,832017,320021,384025,64034,256035,512036,198,2,89,93,384050,5,15936,64009,128029,192030,64035,166,1,93,147,1,94,307205,6,12736,12821,51222,38429,115231,25634,3840003,6,163264,320020,1408022,64029,64031,512036,384006,5,3904,128009,64021,192029,192030,192010,5,3904,128009,32017,32021,96030,19209,5,1152,6409,1613,3222,1634,7680069,7,48704,960021,768022,64029,1984031,640034,512036,7488017,6,740544,928013,160020,1056031,96035,288036,19968049,7,1072576,2496020,704029,8000031,1664034,2304035,256036,768084,7,19008,128009,192021,64029,384030,192031,128035,19968100,7,1127488,2496021,5696029,3008031,1664034,2304035,256036,153612,5,5696,102409,12821,38429,38431,26,2548367360,2841272329,2256130061,3555467281,9325203485,5202010142,3466379299,6350869076,21413712537,3935744674,9656607395,602665805,4383343441,9544987743,992416867,11488609688,1653155235,1900783012,12184110617,252192290,2496865828,1790625636,11782780898,7921080291,7220152292,2847983908,2,148214592,907038209,45,491520256,7,457152,1312013,512021,576025,96034,384035,768036,7,296263616,696312330,296933073,94617110,364474008,1296051551,105342692,24576065,5,15936,64009,128029,192030,64035,7,120105088,535951369,316257869,779529169,260309846,378777113,690120927,1277952130,7,1127488,2496021,5696029,3008031,1664034,2304035,256036,7,147227264,497425417,265977290,795792273,664122969,1452085087,155077603,24577027,3,3904,128009,64021,7,477190912,29678346,85553681,72844185,367774431,387156771,7295076,24576260,3,3904,128009,64017,6,2179323209,375347729,520894105,1488342813,2480904478,936025955,24580101,3,3904,128009,64017,7,382649792,992270921,1539105802,555605905,1554662686,500092575,925645923,24576262,3,3904,128009,64013,7,501123721,1164600973,294000593,310448402,866832856,571485983,368756579,24578055,3,3904,128009,64013,7,591656704,12677833,106095757,374909777,61592418,317779491,242802212,24576072,3,3904,128009,64021,5,787231433,368237461,67456728,601278173,532299811,24580105,3,3904,128009,64013,7,546358016,279203017,814143309,892289998,667641048,808226015,627758691,327680258,7,309056,832017,320021,384025,64034,256035,512036,7,217340352,39716041,1878556362,170039953,945650910,1374808799,131020579,1277952129,7,1072576,2496020,704029,8000031,1664034,2304035,256036,7,272812096,233487817,83377805,861971793,596365593,1346000927,131275171,24578058,3,3904,128009,64021,3,506881984,106370513,140907294,131072139,6,68416,512009,96013,192025,32034,384035,5,151632921,388684191,2519970,37123107,188425508,131072268,6,68416,512009,96013,192025,32034,384035,1,188534303,638976524,6,93376,832021,1472029,3264031,1792035,384036,7,17415424,151679373,232560532,137811992,184343581,222115043,238199780,131072077,6,68416,512009,96013,192025,32034,384035,2,782797853,142810852,327680517,7,309056,832017,320021,384025,64034,256035,512036,5,746025930,88012630,58295449,281179613,53789156,638976078,6,93376,832021,1472029,3264031,1792035,384036,7,56632512,339037197,99390161,322290328,529868063,135219875,143490916,638976143,6,93376,832021,1472029,3264031,1792035,384036,3,104625802,166771609,362525789,1277952519,7,1072576,2496020,704029,8000031,1664034,2304035,256036,3,173031825,85609955,188005604,319489088,6,488896,832021,320029,384031,64035,192036,2,62565917,23237475,24577040,3,3904,128009,64017,7,522712832,559561229,81960657,267979480,802324895,270123875,285660836,49152064,7,19008,128009,192021,64029,384030,192031,128035,7,172637952,541094089,200838029,130805329,23600152,531000735,99532963,9830471,6,8512,76809,12820,12829,38431,25635,3,9248482,175806051,57964388,491520521,7,457152,1312013,512021,576025,96034,384035,768036,5,275593173,509474585,627790303,84804066,228838499,24578193,3,3904,128009,64021,6,855385097,767228313,1106520925,334838494,334382623,540901795,24576146,3,3904,128009,64021,5,88286336,483641097,291100810,754377823,106108194,1277952522,7,1127488,2496021,5696029,3008031,1664034,2304035,256036,2,436664285,2398754,24576083,3,3904,128009,64017,6,1205904970,130015569,311653401,54214498,240320611,17881252,24576148,3,3904,128009,64013,6,507510153,146611533,126679762,383663769,244953442,226182051,319488149,7,139968,288013,64020,1088031,416034,704035,448036,5,18492758,371891929,67180701,115248482,69177892,319488525,7,139968,288013,64020,1088031,416034,704035,448036,5,61046282,32926809,1581313245,58251298,62690916,319488270,7,139968,288013,64020,1088031,416034,704035,448036,4,45206102,67492125,103117663,29985764,98308362,7,163136,768009,64020,384024,64029,192031,128035,2,217400605,50014434,64217611,7,104593,119125,33625,7901,468126,180131,38628,6,185954701,355182361,1111768543,42205282,152908963,275907428,64217359,7,104593,119125,33625,7901,468126,180131,38628,3,696149,73265245,146788319,64217173,7,104593,119125,33625,7901,468126,180131,38628,7,68737344,48068749,419497813,257692511,14964770,215163683,169841956,479234177,6,740544,928013,160020,1056031,96035,288036,2,345306137,28009060,49152515,7,19008,128009,192021,64029,384030,192031,128035,1,456033887,7373059,7,5952,57609,6413,12821,19225,38430,19235,1,235655647,9831433,5,4672,51209,6413,38425,19234,4,625407129,771807709,106319327,101517156,31458377,7,57664,204809,12817,12821,138265,23074,30755,2,119063897,107195107,319489089,6,494656,576017,128020,704029,64035,192036,3,60063897,68928802,78918756,12288,1,95,1,944607389,0,0,7,14763717220,1356420450,1982989923,3561883490,2364331876,703719394,2168588451,3,278254338,488730051,1259082564,11,1941521762,1846682979,1882903971,3890255449,9443034722,4382934627,1829373795,15666812831,1194321891,157247460,51247266,2,806731459,1913625601,13,801604451,4189087076,11613288036,32731260765,7341623140,4676077471,21804595171,2316597220,2159851682,2423343267,6095239395,11659925732,42232100,3,135645890,856317379,549860420,12,6013964900,7340200867,2742728036,6876923300,9656358498,12427179619,3666970212,10323388258,8908961636,20108498847,3455281124,2147911843,4,145627970,20168643,62472448,1479442628,9,18569499235,20143772511,825456035,9804695138,1540224611,41280681887,28683253727,9055393763,23429130212,3,250464962,427009603,1929264641,12,18607886943,2237244771,815883620,4703188387,3052869209,9043555935,6880261731,5322274404,13847930717,2759440226,692361060,444950691,5,387741634,282768771,126249792,284813569,233502660,12,870507874,83940707,16010786393,1268430435,18505820003,4196640612,17042348002,3579140068,780961954,1068447908,1161689315,4003035364,4,48529794,69388928,1129668353,700308804,11,810636445,227059042,872949091,2894521763,19011401305,39683950175,10537674338,7026161251,5685786466,5151430626,501823459,1,120630018,9,3249607267,4192032163,7628797538,2919704164,81098884957,3894749026,36003006308,4512221154,156092579,3,119346114,306011075,642695617,10,8055792477,10038244509,1660519779,10686428761,4641953634,5707986787,9973954404,13212235747,9184983012,545462499,2,515356610,159487300,5,4019970724,8274830681,327480740,4870379106,927032931,2,96001984,535062145,10,9674809955,187266466,17762731613,2637895267,2011096930,1983477666,11864053727,5119432674,8216283108,748021987,1,374471680,14,353149539,1869260131,4004169123,11633333853,5818783330,1728575075,862692964,2316351332,9664255967,10911078370,1482291172,1530071202,459573411,1862936868,4,287634371,367112256,537602177,484578884,11,1041691235,673023332,1303160227,17460639327,2197030498,7541732963,8633292388,5115316061,9776432996,9325570018,17914019,4,142052098,139385091,226256512,362720769,17,1277751908,17356583583,36261827421,277521570,3394524515,6791984548,18526451293,29952566879,5235402339,5845702494,1082926943,6918154084,505886626,6272587746,318031843,1271461860,1834420451,3,167043330,654124096,922517956]
private theorem ok_26 : checkLeafNats true 21578 G_54 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,0,0,0,4,41983947572253889516563,28593966958972748110876,1823537775507426950188,56406849379407845442702,22,4480042,6,55488,288020,1632024,416037,224038,608039,322636,7,8256,10264,5154,10275,25637,38438,35880,47232025,7,503616,7808013,3392020,576034,384036,2304037,4416038,1008035,7,6144,64020,320029,184030,136034,8035,32039,14336081,7,808768,2656013,192025,1056034,640035,1536039,3072040,149,1,95,166498,7,10688,1624,49629,20834,3238,32039,20840,102470,6,64,28829,16035,6438,12839,22440,160050,7,6336,16020,32029,16031,16036,32039,16040,166,1,93,147,1,94,92165,7,4672,6941,14879,4130,11555,7204,4904,506883,7,26816,62749,97310,43554,55075,40999,3880,3481606,7,131776,1056029,89631,428835,204837,332839,416040,896010,7,54912,104024,46434,59235,108837,51238,179239,12364809,7,810816,838413,1068820,1363234,576035,998437,1209638,12672069,7,190144,288013,448031,928034,1728035,256036,2560040,3072017,7,290112,368013,128020,288030,288031,48034,192040,576049,7,23872,19213,134420,64031,25634,44836,102440,5728084,7,274496,312013,960031,56035,392037,520039,1600040,35300,5,2176,6424,3229,1636,6440,232332,7,14528,344,13474,676,41637,6118,12520,25,1921024,3984986130,631566356,1891201053,145911842,1596547108,976273447,3298497364,10065617752,532054882,185398117,4138379108,5549303655,2277930980,20707490,1164830883,9066662,1570977959,107796708,2063952102,430467303,1111611624,2586978597,4514941287,1987439079,3,5900544,34869185,135905794,39,917504256,7,808768,2656013,192025,1056034,640035,1536039,3072040,7,225990784,139508685,20079193,524838941,53760418,90021539,90829220,10240065,7,6336,16020,32029,16031,16036,32039,16040,7,75843392,310254872,387721437,137535715,166094756,29930917,309078631,2252930,5,2176,6424,3229,1636,6440,7,108182400,7070605,183969495,40194712,357483549,46721253,44795175,20644867,7,8256,10264,5154,10275,25637,38438,35880,7,313226240,318318413,263138839,59517602,169367268,164580518,201970279,286720260,6,55488,288020,1632024,416037,224038,608039,7,43553728,115886296,563671005,635792612,42475941,114103910,974909159,286724101,6,55488,288020,1632024,416037,224038,608039,7,204719552,102635725,1811441815,1108821592,1001479709,387152357,467609767,3022848262,7,503616,7808013,3392020,576034,384036,2304037,4416038,6,456700813,151881111,351213986,778122084,20456870,637819559,3022850055,7,503616,7808013,3392020,576034,384036,2304037,4416038,7,346627264,100489428,571148183,729882072,656028381,38456163,415245223,20643912,7,8256,10264,5154,10275,25637,38438,35880,7,35187776,231666904,361556132,144967717,221524134,318952295,123099176,3022852105,7,503616,7808013,3392020,576034,384036,2304037,4416038,7,308540288,425691917,1124917207,499064792,477577828,57511526,358295271,10649858,7,10688,1624,49629,20834,3238,32039,20840,7,182352896,71079181,113422232,141335138,66514659,154409893,286549479,36864129,7,23872,19213,134420,64031,25634,44836,102440,7,216695232,215696845,499236440,128382105,131120671,63200995,321715367,20645898,7,8256,10264,5154,10275,25637,38438,35880,4,255230144,21743193,68252002,131192231,319488139,7,109248,64013,256020,1344023,768036,768038,576039,5,26365849,870197727,37689954,45473699,112306790,319488268,7,109248,64013,256020,1344023,768036,768038,576039,4,174354654,107086626,130189091,113112999,35840524,7,3136,16020,32029,56031,96036,72039,136040,7,179593344,124925005,90398615,88919458,271470884,86307046,449757415,319488077,7,109248,64013,256020,1344023,768036,768038,576039,5,1022658525,120706530,61255525,76130470,169080039,10650117,7,10688,1624,49629,20834,3238,32039,20840,6,48796376,714495581,17528162,22032741,210276390,71307815,35840078,7,3136,16020,32029,56031,96036,72039,136040,5,183666007,985442,271641252,11396710,52518951,35840143,7,3136,16020,32029,56031,96036,72039,136040,3,74989469,161963300,197616039,42599488,7,70336,12824,35229,48035,12837,19238,144040,2,1961314,8795108,286721040,6,55488,288020,1632024,416037,224038,608039,7,312919552,685127821,428439575,542233689,21417951,170942498,91221092,366592064,7,274496,312013,960031,56035,392037,520039,1600040,7,86704256,25848973,45917016,185713119,119832420,64720421,40480807,917504521,7,808768,2656013,192025,1056034,640035,1536039,3072040,4,904906591,17653026,86602020,359634982,20646033,7,8256,10264,5154,10275,25637,38438,35880,6,16761408,1033476311,3229528,295082137,104615394,268425893,20643986,7,8256,10264,5154,10275,25637,38438,35880,4,462774109,404532127,25269539,49736548,2253322,5,2176,6424,3229,1636,6440,3,535008349,48109410,48045286,286720083,6,55488,288020,1632024,416037,224038,608039,5,346901213,137674658,224602342,221562471,26197800,3022848148,7,503616,7808013,3392020,576034,384036,2304037,4416038,5,177523853,97223586,18827748,23250982,45710055,4915349,6,576,6413,12820,6423,6434,19240,5,59136727,234102751,36329762,72021799,182866664,4915725,6,576,6413,12820,6423,6434,19240,7,50570880,914948503,694437080,474117657,897325725,65497635,244981031,4915470,6,576,6413,12820,6423,6434,19240,4,312807775,72348450,76825380,11789800,163840523,7,9792,352020,80024,176029,16034,384039,656040,7,123938240,382994317,380281305,57595298,375703204,180772071,374676712,163840271,7,9792,352020,80024,176029,16034,384039,656040,4,486001885,45650277,149022950,244976680,163840085,7,9792,352020,80024,176029,16034,384039,656040,7,3343616,75020493,16063959,339064921,100947426,25571942,309856935,196610177,7,290112,368013,128020,288030,288031,48034,192040,1,35401891,368641097,7,739008,64013,96020,128023,128034,1056038,192039,3,404309849,14226726,54313192,64513025,7,6144,64020,320029,184030,136034,8035,32039,3,63425442,78391907,95014695,40964354,7,62272,32020,80024,176029,16034,64039,16040,5,261306589,312623455,47014948,37399525,72868200,0,0,13,6818911845,8642942818,4697835495,1569908900,2270390437,2742282406,1623275688,2837317862,1386907879,244410663,1778891111,1571412390,1790929448,2,29875138,435857987,9,570710182,2092894375,1038504,7936743652,2818894055,1892919589,220457382,59386280,1622448680,3,120235264,1156854530,231459331,12,13571647331,4099766117,665356450,2043865253,969980070,3932170467,5763832038,90392868,1460414886,2192443816,4516534759,1184565800,2,427448640,504951043,11,4827919972,673958052,623728805,127252646,5413032,638437604,402684135,1353652456,222902631,6183197094,2721954216,2,196875328,94464451,9,5762172516,5283399527,12960249823,887031971,854329509,1698003111,1835497700,1899591911,2192800103,3,516782592,1329704450,194647875,12,2391881698,585562276,1144920229,2152761512,5340158180,5344999655,185968997,3102120294,862804390,1491556776,1088498152,1867672104,2,499992320,251879554,13,4305114726,9007699938,869599394,2756409507,1958774952,3098441955,934217956,6892308709,3516082408,1083296101,3841268134,3733170663,896604648,1,557023106,10,5335724902,4150969960,19860514653,4337563495,6215305190,815118501,2215860390,1530231012,288897383,3462666664,1,159883778,12,4342126434,8375916391,3778594786,4579887078,1337444515,2902059175,1804019880,418326755,1388423590,4271417768,2387655143,957639208,4,522609344,82293121,184335362,180396483,11,3387606630,109688674,3665197032,1943713956,2410821799,4846323939,2175154407,1483958568,1139480935,2602748326,1463413159,2,89604866,404841155,8,9893328739,12247750504,46307494,1924343975,534075560,467523879,1372838247,2090023464,2,52907392,275523971,9,4054050402,600495716,9192212450,599672999,60242088,643741923,495794599,575379943,2110769704,2,327436417,114925763,17,1195393890,5129807331,169674338,14145886054,3265611623,2070923112,15940388831,11815872482,1007544482,1907943590,7186660,1104877798,488802536,53422375,954714471,2395052454,2279946792,3,197819456,276593218,155618435,16,1459655525,553047650,5374973542,32316073821,23670835047,4939622370,595032227,583944357,423594151,94058724,2913515752,85199141,833767846,4550797735,2986346983,2026293800,1,40320321,15,1695609701,43744638815,6614423522,4277716966,3063281829,279926952,797325542,3390400743,3500968168,366422312,26098022,2805971303,506411430,2332158439,3661277736,1,465459459]
private theorem ok_27 : checkLeafNats true 21578 G_65 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,0,44025,2,149379596960509590875218,78287140260006536586327,23,640042,7,11456,224024,25636,44837,25638,108839,38440,34176076,7,740672,3264021,128024,384034,256036,1664037,3200038,27008025,7,451904,4544013,1331236,409637,2355238,793639,1996840,3264035,7,20032,224013,1440029,416030,512034,256039,96040,2304081,7,119232,224013,256023,576025,384027,384030,160034,149,1,95,11904098,7,629824,1088021,1920027,3264029,128030,1856034,2752039,198,2,89,93,2944050,6,116288,256013,448023,1088029,192036,512039,166,1,93,147,1,94,32256005,7,1553728,1216021,3392029,7872031,1920034,2816035,1536036,8064003,7,420672,64021,1024029,1664030,704034,832035,640039,8908806,7,282304,832021,3008029,1036831,742435,230437,998439,1863690,7,115776,290584,130595,144677,151078,305959,74280,4551689,7,338624,352013,464674,81955,256037,343078,427560,131269,7,14101,5465,29979,16158,9567,14562,12515,64017,6,6016,8013,6427,9630,3231,1634,1766449,7,75072,352013,358423,576029,147234,153636,115239,22272084,7,664896,1216013,3776021,5568027,4608031,192037,2688039,192100,7,9408,16021,8023,24024,48027,24029,8034,2848012,7,172352,104021,32024,96034,64036,416037,88038,576113,6,6336,32013,160023,96027,96030,64034,25,32264227,1028382757,1095716902,664822627,247632742,5269968217,7099233757,6283671077,3512170083,31067739869,578442979,7535613669,4419995490,5787871078,8331626343,1911429092,1411860643,99596456,7126042852,3299608807,2763086116,1184954725,1137322342,3538532711,276130215,0,41,147456256,7,119232,224013,256023,576025,384027,384030,160034,7,206475264,559049243,187073437,431457123,240108708,23249637,225306086,188416065,6,116288,256013,448023,1088029,192036,512039,7,80763712,91435224,57695133,66843811,36810917,50503398,253122791,12288130,7,9408,16021,8023,24024,48027,24029,8034,7,129421248,103564887,24806169,443390301,32161444,96807781,123645862,2187265027,7,740672,3264021,128024,384034,256036,1664037,3200038,7,272183488,232457101,837650071,148037858,174677668,284672166,54526759,40960260,7,11456,224024,25636,44837,25638,108839,38440,6,224678365,325714847,10013476,148055845,494447271,46257960,40964101,7,11456,224024,25636,44837,25638,108839,38440,7,116163840,908223259,101103389,169033890,784666788,347081062,1046220583,1728512262,7,451904,4544013,1331236,409637,2355238,793639,1996840,6,14551501,514004247,164090146,163949732,29537894,508690984,1728514055,7,451904,4544013,1331236,409637,2355238,793639,1996840,7,406605696,156547021,1054708631,736143003,124767074,153800548,387446695,2187264072,7,740672,3264021,128024,384034,256036,1664037,3200038,6,31503509,413013787,896633117,47958882,169996324,482853030,1728516105,7,451904,4544013,1331236,409637,2355238,793639,1996840,7,243709440,379087949,1921247451,250719714,418415716,218909606,603701927,761856258,7,629824,1088021,1920027,3264029,128030,1856034,2752039,7,154037376,370261977,561453853,62407651,68914981,88589670,139747175,113049729,7,75072,352013,358423,576029,147234,153636,115239,7,226919744,2216151,598728856,276267293,398214239,85731045,189912999,2187266058,7,740672,3264021,128024,384034,256036,1664037,3200038,4,209321664,652913047,120090713,61597799,28508299,7,10944,12813,94743,10274,92196,61478,84519,6,213360537,1051003359,16696482,38584547,29756070,94765288,28508428,7,10944,12813,94743,10274,92196,61478,84519,5,62542430,96015074,90451811,110278439,66530920,8716,1,91,7,124848896,467254477,876461208,818541723,103073765,203182566,476048615,28508237,7,10944,12813,94743,10274,92196,61478,84519,6,1617959005,230241698,84935267,257271270,213471911,12355752,761856517,7,629824,1088021,1920027,3264029,128030,1856034,2752039,4,761986461,57755938,172387622,158741352,8270,1,91,5,44784013,59377431,196265311,212956836,43581926,8335,1,91,2,478796061,71244455,152372288,7,213824,448021,230427,153629,332830,64034,12839,1,237501341,40961040,7,11456,224024,25636,44837,25638,108839,38440,7,365974848,395181453,970990807,118658786,321300068,193321126,128978600,1425408064,7,664896,1216013,3776021,5568027,4608031,192037,2688039,7,51486464,106110669,364470807,84905560,137114085,33021542,83240999,147456521,7,119232,224013,256023,576025,384027,384030,160034,4,233776089,571045535,160266084,265893030,2187266193,7,740672,3264021,128024,384034,256036,1664037,3200038,7,46063744,207513307,228040605,3203875,114228965,282261030,260616487,2187264146,7,740672,3264021,128024,384034,256036,1664037,3200038,3,273764893,1135522335,46714917,12288522,7,9408,16021,8023,24024,48027,24029,8034,2,23698210,21735014,40960083,7,11456,224024,25636,44837,25638,108839,38440,7,75560192,740625053,110585570,252962596,3942117,320293414,422974695,1728512148,7,451904,4544013,1331236,409637,2355238,793639,1996840,5,248998925,670899031,123197474,95273894,247951080,36864149,6,6336,32013,160023,96027,96030,64034,4,193274777,662810079,96313058,185456295,36864525,6,6336,32013,160023,96027,96030,64034,7,9231936,1000246935,260869721,1662825949,242816162,81457318,353894247,36864270,6,6336,32013,160023,96027,96030,64034,3,212514903,257455135,77163234,25543179,7,10581,345,148123,32349,36318,30050,85799,7,101822464,447815309,437254933,628212311,64378715,97323749,111106087,25542927,7,10581,345,148123,32349,36318,30050,85799,2,171515549,33981862,25542741,7,10581,345,148123,32349,36318,30050,85799,6,344843415,309027672,313106713,27791906,69793382,113666215,4098177,6,6016,8013,6427,9630,3231,1634,3,302277593,64325219,34947109,570163734,7,282304,832021,3008029,1036831,742435,230437,998439,1,35912735,7341065,7,4160,8973,1561,12578,5155,16422,4135,4,217849753,66861661,650944927,17797539,534529097,7,1078848,136013,32023,248034,144036,1488038,480039,2,122587225,74313766,208897025,7,20032,224013,1440029,416030,512034,256039,96040,4,76589593,26223970,75221219,51957287,1187844354,7,1866816,32013,6848029,1504034,1088036,3072039,128040,2,189716895,38423908,0,0,14,9919288808,10895922781,7487477671,13608355815,16889255912,476661922,2386651300,8837499048,73238756,4860004582,3626539366,2717174182,14731581928,1635281448,0,15,2860725730,6215169625,14855480927,7807117159,7965353832,14421628895,3513673704,2579568802,374622374,8424089767,6751533284,7011588456,1073940902,3232266727,1412368872,1,130781120,9,1781163878,12793935720,2986551458,1824749731,368531623,3607308456,6556145896,3102636456,2927364583,2,689932353,54719552,12,8391562713,2717353572,17048377190,6413182824,7425955810,8903739367,16544262120,293509285,6823618728,78182628,10884700582,9875429864,1,268595905,11,4199077347,23755535967,4768085602,2547787624,48998901727,3346302946,215791779,2748676263,538515624,4610037988,314431976,2,252621249,667215168,9,7063496281,9550829405,1847228258,4697851874,6408755175,2291357860,251509032,4492884456,9769687592,0,14,539358050,6304720354,4439979495,9380001375,1263957604,11669354086,3777230440,1456228519,1893709992,996341988,2981910760,2502019494,110795176,6057871847,1,621323584,15,223483368,3346646628,5078283878,1321637480,42770863965,6907197282,17835980647,11166455782,1492736163,711612580,1927698597,146176168,1735481638,626645479,3867945448,1,217232192,15,1689658978,453539430,24047732573,7134021474,5210347367,9789376360,11715639266,15444678632,229202082,2647558311,1526360296,534559080,83532198,1610562023,3281791464,2,545294849,94547584,13,3259463270,4607858530,3128264551,13272717160,3464480930,1410795684,4597479591,2243102888,212453606,1137047910,335157735,8783325672,1047534120,2,156741761,330818176,9,1034728290,3094828642,3134986407,2687985832,412498214,25602343,10305124648,672844264,7823727144,2,304029441,54150080,10,1884669410,4632999524,4790581218,9030576104,3759610023,284449062,115108198,4964338151,3234302440,3845823016,2,324876609,337137472,19,12643631967,3980620642,535171944,7141602787,11939857896,8419239519,2419893860,2541549414,25556363231,6268258274,11234031591,2100545698,786303143,2440063144,1720559846,243620198,3988031912,2678327784,6050085416,1,32799425,17,15991977437,10740930019,26762303325,582174562,585230180,9675278183,1051252710,3191805928,145225890,522549412,5315926183,1153915048,992229604,517744936,121788774,7349045735,1650772520,1,121397824,13,1068446568,12119041507,7449323106,164542055,6284093032,4246284258,4595820712,2296125671,1665837350,147564966,86968744,631138791,3972713000,0]
private theorem ok_28 : checkLeafNats true 21578 G_66 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,0,15721,0,4,96884178030236145249312,54063011801339634549860,19660863318677402993893,14240032649847831968789,23,5904042,7,62592,992017,416020,72034,48036,288037,552038,5248076,7,136384,614425,793629,153637,780838,384039,204840,47232025,7,503616,7808013,3392020,576034,384036,2304037,4416038,1536035,6,8256,64017,64020,384029,384030,192034,2304081,7,119232,224013,256023,576025,384031,384033,160034,149,1,95,10240098,7,507072,704017,1664025,2176029,3328033,832034,320038,198,2,89,93,640050,5,23744,64020,128029,128033,64040,166,1,93,147,1,94,627205,7,32832,51229,115231,32033,19234,51235,57639,3392003,7,158272,224017,128025,704030,320033,192034,416035,7296006,7,263744,128017,1536025,3136029,640035,192037,576040,16416010,7,783552,2704017,1120020,2688035,144037,2976038,2640040,12364809,7,810816,838413,1068820,1363234,576035,998437,1209638,214469,7,1152,43225,4831,76833,8034,20835,44839,64017,6,6016,8013,3230,9631,6433,1634,512049,7,23104,64020,96023,128031,32033,32034,32036,243284,7,11072,76825,32029,12831,44833,38439,51240,83300,6,3904,3224,16029,41633,6438,19239,4224012,6,269632,64017,64029,512037,256038,256039,576113,6,6336,32013,160023,96031,96033,64034,23,1680965649,4173930514,1836392478,255320102,1297203240,172012372,3262329699,3435176805,4840833896,1107678292,2720367711,3361612899,3807638629,18596201576,5163718179,11755337638,3375491237,881404134,8007555304,190691685,519465318,3967797736,6261013032,3,6074112,200605633,695813378,41,147456256,7,119232,224013,256023,576025,384031,384033,160034,7,243863168,9321489,31077337,449487133,51267422,15971426,20045347,40960065,5,23744,64020,128029,128033,64040,7,50215872,8270861,324064145,152882334,174353123,63412839,198361576,5324930,6,3904,3224,16029,41633,6438,19239,7,148138240,62374161,245055577,531367389,17571619,44935397,135195752,335873027,7,136384,614425,793629,153637,780838,384039,204840,7,378073728,199041165,62824081,111549857,344445666,14623590,756693672,377856260,7,62592,992017,416020,72034,48036,288037,552038,7,44889152,85307213,783910161,216022873,95378787,197304486,706523368,377860101,7,62592,992017,416020,72034,48036,288037,552038,7,226759936,567131665,835471256,50061789,11921061,177007270,1040948840,3022848262,7,503616,7808013,3392020,576034,384036,2304037,4416038,5,368549005,971796562,561364450,13579045,873561576,3022850055,7,503616,7808013,3392020,576034,384036,2304037,4416038,7,326890880,385780177,673759521,433961698,29478886,146305063,833170344,335872072,7,136384,614425,793629,153637,780838,384039,204840,7,52784576,570608792,239871773,65358693,213937958,123704615,601310440,3022852105,7,503616,7808013,3392020,576034,384036,2304037,4416038,7,389692352,95774093,1343798034,1362823895,59501348,52385446,320573160,655360258,7,507072,704017,1664025,2176029,3328033,832034,320038,7,143113280,74162637,209704849,416737438,27671139,40023014,32989032,32768129,7,23104,64020,96023,128031,32033,32034,32036,7,194983808,236442445,346546641,762633569,313118243,150200742,121525736,335874058,7,136384,614425,793629,153637,780838,384039,204840,6,176880640,18843661,231029204,714436769,418227430,129294504,7209099,7,2112,2577,11540,33303,7716,19238,7720,5,57013709,10471842,91489827,89902310,229091559,7209228,7,2112,2577,11540,33303,7716,19238,7720,4,170214482,479608222,18400098,111994723,1688076,7,4823,1497,4125,6945,422,4967,3816,7,144831104,228797396,56329177,22250913,346107234,33197286,900551080,7209037,7,2112,2577,11540,33303,7716,19238,7720,5,116664529,93833623,402676569,957202717,33658338,655360517,7,507072,704017,1664025,2176029,3328033,832034,320038,3,190999697,360063773,107303590,1687630,7,4823,1497,4125,6945,422,4967,3816,6,488580056,30994717,90973858,46308198,98463527,333211240,1687695,7,4823,1497,4125,6945,422,4967,3816,2,73348241,12490905,86836288,7,132672,435225,345629,243233,51238,217639,64040,1,5021927,377857040,7,62592,992017,416020,72034,48036,288037,552038,7,256309312,724020237,1176509783,15210466,185409827,32354278,138892583,15564864,7,11072,76825,32029,12831,44833,38439,51240,7,72094400,162013709,199048081,172202979,33943525,196618535,339584616,147456521,7,119232,224013,256023,576025,384031,384033,160034,5,384053401,36851490,36184742,347109799,354842792,335874193,7,136384,614425,793629,153637,780838,384039,204840,3,29160640,6733137,95155815,335872146,7,136384,614425,793629,153637,780838,384039,204840,5,47327521,79078755,81250342,77064167,475024360,5325322,6,3904,3224,16029,41633,6438,19239,4,70311257,715839069,15790562,112330534,377856083,7,62592,992017,416020,72034,48036,288037,552038,5,83661521,274062617,325837469,32601122,189385446,3022848148,7,503616,7808013,3392020,576034,384036,2304037,4416038,5,14725261,39142610,187256034,28387237,26060584,36864149,6,6336,32013,160023,96031,96033,64034,5,216174873,62493087,134239330,26616679,67189096,36864525,6,6336,32013,160023,96031,96033,64034,7,11534720,264103377,900831191,561816408,580696025,920119773,313377694,36864270,6,6336,32013,160023,96031,96033,64034,5,100223773,455246239,71647074,84985063,193448680,8715,1,97,7,149394560,163238925,364205273,18244129,486495266,239047463,1143269224,8463,1,97,4,354487065,1268047325,281247014,4757799,8277,1,97,6,11947661,360714713,476486878,218784354,127418982,478738344,466944534,7,263744,128017,1536025,3136029,640035,192037,576040,1,10636072,688129033,7,361536,608013,512020,960025,1056034,384035,1536038,1,82807336,442369097,7,860736,32013,320020,192025,384033,96034,1344038,2,588511193,112313575,98305025,6,8256,64017,64020,384029,384030,192034,2,249971737,7725795,19665154,7,28992,33297,2580,46109,15390,30753,7714,2,6075997,78370213,12288,1,95,3,73623314,58404579,77064421,0,0,12,3863594595,70084197,1617868390,11500656231,10567055202,1795401575,6807779235,216987813,1345067175,1123289315,10115057896,2085222822,1,344047938,12,35283811,5644063911,16066405986,5738690150,19747952232,5260118179,1511012582,6427650279,9614776552,690977191,4846098920,1432111656,2,98228352,745814019,10,13917833061,48605030,19986949991,30865570,5022701734,7935625383,20417476776,5613480163,1980443047,26823068200,3,376796800,36009923,745870722,13,670500326,6260192871,5185226344,4711036774,8523229086,2865104799,8542267304,582801379,916261027,461277349,563685604,1849460968,8065816998,2,110874691,78127746,12,409990440,8227718749,692741730,8259974759,9312548766,121821096,1936701603,301234341,33151143,2736097702,397384103,411073064,1,959329027,6,1504441954,10432554600,2467669858,176064679,53455272,9884633576,2,122092288,241349635,10,15896516185,3157071458,1996043878,12682057319,5000402791,677935271,930699432,4290418915,1546295525,5717264871,2,87276483,538985986,13,4687356774,2014016359,20398904921,11564361314,14844647015,34682058344,1551644838,2382452903,1108412584,942110950,854538663,1116228071,2303261160,1,94593600,14,2212079206,506934887,11265156962,848898216,2958129379,353536229,2674878695,515848424,1379199336,1365555622,6508198311,3085740456,3433507303,7915694568,2,217062592,38280258,10,11433010777,489932387,2355009127,9125492328,3757021032,5931366627,1749977511,2893126056,6751185383,11020978664,2,202134849,304511362,11,1832273506,322365030,2186327655,1602959523,163145893,703498406,830593254,1186461927,30050726,1226037736,819284520,1,136526656,12,2931356775,9263105629,4328027747,427623,4373567335,1085720739,2129356968,2047981795,1052834023,295479654,781556072,4385655208,2,396991616,49968193,15,1561912163,960529571,245634649,2863314530,7010887526,1884292967,14856767336,1233934242,7506999208,5675067362,1653340323,2881370279,5121902824,150763877,753805800,4,146291200,113061697,249140675,126772226,15,1761769049,3892434530,11447379558,5922645607,7135385192,15667844968,3664238755,1114036389,3186874535,2963724456,1509210342,4783855848,2595264935,8253942184,860060135,3,159992576,151824385,53972803,18,1188762723,2016187555,6828864999,3844802137,9924576861,5305476710,3851671144,10100160359,22835279720,487991203,562784165,3917142181,4672727400,6290061735,6858443176,6864361959,3657882088,270617128,2,31330177,170675394]
private theorem ok_29 : checkLeafNats true 21578 G_67 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,0,93546,0,5,41513389169888202607713,149359084742105190575182,23584109747199772114167,38351393850944294474833,73842338805827897644073,23,5904042,7,62592,992017,416020,72034,48036,288037,552038,3404876,7,82624,409625,204827,384029,153637,473638,179239,47232025,7,503616,7808013,3392020,576034,384036,2304037,4416038,1536035,6,8256,64017,64020,384029,384030,192034,51281,7,2496,6413,12825,5147,5151,10273,3874,149,1,95,4864098,6,242752,64017,576029,2496033,256038,832040,198,2,89,93,1152050,7,30528,128020,64027,128029,64031,448033,64037,166,1,93,147,1,94,166405,7,8704,8027,14429,30431,6434,14435,11239,3392003,7,158272,224017,128025,704030,320033,192034,416035,345606,7,9664,51225,19227,115229,70433,38435,25637,17472010,7,796224,2528017,2000020,5280025,576035,1728037,1392038,12364809,7,810816,838413,1068820,1363234,576035,998437,1209638,42949,7,192,7705,16347,3554,6115,1319,1000,64017,6,6016,8013,6427,9630,3231,1634,5184049,7,205632,224013,800020,1536027,576031,384034,96036,230484,6,8384,64025,102427,25630,12831,12837,332900,7,16832,153627,57629,6433,6434,19238,44840,4224012,6,269632,64017,64029,512037,256038,256039,128113,5,448,16013,32027,32033,16034,25,2238054429,3787546654,72724511,351485988,643268645,76013608,2790052712,2797204581,643175527,18254795922,3901912228,1015121192,17533167080,16106665502,7044859746,1477531494,1391019879,8322942888,322234342,386267299,2589260071,53569893,1971415398,7853660584,6267439656,2,6305792,50623617,42,3277056,7,2496,6413,12825,5147,5151,10273,3874,7,247143296,392430491,443358941,163649955,41317029,88842087,101551656,73728065,7,30528,128020,64027,128029,64031,448033,64037,7,58255616,177971857,53231133,535360158,115791973,50185127,47631912,21299330,7,16832,153627,57629,6433,6434,19238,44840,7,65690048,498659227,1235292257,71743907,456599525,84610918,625777768,217908227,7,82624,409625,204827,384029,153637,473638,179239,7,334867712,66056660,571755095,305360095,89512486,41346087,8384360,377856260,7,62592,992017,416020,72034,48036,288037,552038,7,57893952,205974993,52677458,8746203,134440094,950208545,252515813,377860101,7,62592,992017,416020,72034,48036,288037,552038,7,150087552,518188497,583077399,1499994209,472057509,156450086,306155943,3022848262,7,503616,7808013,3392020,576034,384036,2304037,4416038,5,322749517,772525202,494550231,196862690,93189284,3022850055,7,503616,7808013,3392020,576034,384036,2304037,4416038,7,299167488,597526930,328716824,212343963,63699165,895277537,38320230,217907272,7,82624,409625,204827,384029,153637,473638,179239,6,59825625,515435099,329377949,94301861,220656870,82317479,3022852105,7,503616,7808013,3392020,576034,384036,2304037,4416038,7,350052224,173826893,660421970,1325101591,10882018,115380324,43585382,311296258,6,242752,64017,576029,2496033,256038,832040,7,153963968,146668881,26525209,8765661,269161886,10941797,42035304,331776129,7,205632,224013,800020,1536027,576031,384034,96036,7,206655488,250409361,414451550,455745633,13708453,143907303,168152168,217909258,7,82624,409625,204827,384029,153637,473638,179239,1,213825536,380928139,7,94272,32017,656020,2688023,192036,288037,912038,6,127708941,69871897,270794719,13233507,128220455,18641576,380928268,7,94272,32017,656020,2688023,192036,288037,912038,5,215216850,15384797,389789406,9263269,128785064,8716,1,91,7,85372032,394658445,56905489,674245089,98857380,8987046,60016232,380928077,7,94272,32017,656020,2688023,192036,288037,912038,7,13527104,36577617,755464349,332159393,56582307,157353830,119367656,311296517,6,242752,64017,576029,2496033,256038,832040,4,183691089,422794781,95783014,62299496,8270,1,91,7,6793792,223209042,87280727,18261149,175788196,278245,168050982,8335,1,91,4,79391185,71779735,296242973,298537889,88474688,7,136896,448025,243227,320029,38438,102439,12840,3,50859941,491366,105383848,377857040,7,62592,992017,416020,72034,48036,288037,552038,7,236799296,427915533,689561633,184007458,70689252,88147750,76188839,14745664,6,8384,64025,102427,25630,12831,12837,7,64794304,39374093,261847127,633429150,45264863,132810596,66703141,3277321,7,2496,6413,12825,5147,5151,10273,3874,6,395396183,728147161,147786267,99828063,125934117,359010983,217909393,7,82624,409625,204827,384029,153637,473638,179239,6,72895949,8100306,1113440417,69056612,108592421,214923430,217907346,7,82624,409625,204827,384029,153637,473638,179239,7,27182976,86690516,103881309,633415647,139666725,61034279,152283496,21299722,7,16832,153627,57629,6433,6434,19238,44840,5,62811289,479446365,11644005,187368870,28018791,377856083,7,62592,992017,416020,72034,48036,288037,552038,5,51533713,68279257,219969565,262706534,20787560,3022848148,7,503616,7808013,3392020,576034,384036,2304037,4416038,4,284030541,48893847,70759842,31371750,8192149,5,448,16013,32027,32033,16034,4,194790871,226985881,166862687,61041447,8192525,5,448,16013,32027,32033,16034,5,23490449,207159383,618619037,1071730081,243359976,8192270,5,448,16013,32027,32033,16034,4,148119326,310549599,63554850,60144676,8715,1,97,7,113740032,272354381,981623063,768102425,154653855,159317285,177089959,8463,1,97,5,772823,91885785,57936283,831113181,268423014,8277,1,97,6,619907346,329586519,636637145,9899870,140442977,41094498,4098177,6,6016,8013,6427,9630,3231,1634,2,271327257,41412709,22118934,7,9664,51225,19227,115229,70433,38435,25637,1,14224485,688129033,7,361536,608013,512020,960025,1056034,384035,1536038,1,238031005,442369097,7,860736,32013,320020,192025,384033,96034,1344038,3,335413145,35476838,12305383,98305025,6,8256,64017,64020,384029,384030,192034,3,274191449,252001502,88402408,19665154,7,28992,33297,2580,46109,15390,30753,7714,3,12058845,139119070,462634719,12288,1,95,1,87769061,0,0,9,19424642653,3615200869,8474494566,1446549096,2214573928,1667032997,274266341,7407298983,1507637672,2,560251457,98258434,10,9119552985,7040308712,1725146722,1763108455,4614064039,294950883,2996607204,639912167,3107432807,2782316966,2,396693569,121724419,11,1764554329,3286058600,17075566437,2633258854,34450995048,1208445285,6080334184,1766554022,1258973607,4742818216,9284053544,4,917706244,38403840,84943489,249409794,10,5567559129,2509624933,11168700006,7904093799,5023229798,18426345374,4934842271,586914152,2316757414,92268967,2,103797634,283702275,12,3993011673,1948493285,590018022,3657512537,112522850,9058358887,1617413992,22577837983,599623653,2113329317,666941799,108206632,3,293482500,179798273,681076995,9,555021157,8578975208,1437927001,237119077,1539921510,7107749479,10247432040,262838183,292047013,2,158745860,259727553,11,4011353689,13088511590,10166658663,3228391016,1415202662,4020537573,2808924391,815204709,4706535784,2984933863,1387846120,4,342722948,412409857,239777538,166999555,9,2571118041,234178021,552773096,4532512345,222668386,13162145383,2085136296,1582860262,2494945767,3,125983492,194124545,33451779,11,2787410789,1015363048,691086946,5669557863,24739731304,5724297128,4410509288,482158949,924285287,2144524710,2172381607,3,347687812,350554241,120803586,11,10924017241,3267847775,109200999,16385292126,166217570,9804502888,2084054947,1064658853,9823123368,4484470760,1791613157,2,411733314,306306435,6,1541813849,17076872797,145806952,3447895976,1545164965,1502816616,2,241286592,98252034,10,3089741286,12788545117,8969061992,8091322215,6340736931,14872602600,9697507,361539943,2670430631,1245538792,2,201819200,78123777,10,297014110,4220208611,2558072296,2010359336,5238625885,3675891303,7333070694,539519144,1622792616,177289704,4,374097732,159559233,119166978,423627715,15,6226441049,2203018088,14372980185,1846826469,8784745960,4956993113,1175897698,7880767078,6638392935,3142752168,1134499814,4001511400,986388645,250849639,1792633319,4,333092164,35572801,83765058,175433923,17,1551627112,3452023907,3976029349,455349731,2275628517,1441330663,4439397864,2842179161,11156207197,16224171871,196605926,6835754984,2183608485,661936421,1970460967,1389680998,2334362023,2,139902464,252883394]
private theorem ok_30 : checkLeafNats true 21578 G_68 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,0,0,0,4,88440037136022227682362,113559028698499831383053,8830562781051063712773,110336855196384691799164,22,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,6272035,7,73152,704017,256025,448030,640034,192035,576038,3072081,7,172608,352013,64021,640023,960025,160034,192038,149,1,95,768098,7,37632,56012,112017,160023,240025,40034,48038,198,2,89,93,9856050,7,352832,1408012,128017,2752030,320037,896038,1536039,166,1,93,147,1,94,54144005,7,2493504,1568013,5440021,2016034,6336035,4992036,4224038,12544003,7,617664,1088017,1536025,2688030,704034,1152035,320038,3968006,7,122176,576012,1088025,128030,128035,384037,640038,3840010,7,157376,928009,256013,832017,1344025,96035,288037,1344009,7,86016,504009,104013,16017,120034,72035,24037,10752069,7,32832,608013,2176021,960025,1056034,384035,1152038,3072017,7,297792,480013,64021,128023,192025,32034,192038,11520049,7,705472,704013,448027,832034,576036,1216038,960039,5568084,7,204352,96013,1328021,1376025,288037,944038,832039,720100,7,33984,64012,40021,192027,48034,24036,24038,8064012,7,465216,192009,32012,512021,480034,1344037,192039,24,338690048,699199497,2850148369,916434980,297009189,112844838,2741026855,1180430929,229114466,4885033574,3162980967,439853861,14817702738,13682434904,3601060711,2871473252,795133030,1587316259,1762236004,9984145255,1364170916,263456933,1400096999,902801703,4,94255872,63294529,133692418,16424643,42,196608256,7,172608,352013,64021,640023,960025,160034,192038,7,191325184,106371021,412381137,1064153307,45007906,265429667,97793636,630784065,7,352832,1408012,128017,2752030,320037,896038,1536039,7,40328448,420595148,29498008,411153566,242071007,556572899,666686567,46080130,7,33984,64012,40021,192027,48034,24036,24038,7,147388480,114998988,5795217,31654052,67750501,5607974,81295143,24577027,3,3904,128009,64021,7,345223104,434259544,486230811,612762078,121849058,184920932,445539623,24576260,3,3904,128009,64017,6,58852937,276031505,570900242,229516633,102692005,332511719,24580101,3,3904,128009,64017,7,258288576,226466828,180611025,118470872,9439453,42616997,593828071,24576262,3,3904,128009,64013,6,593751007,649197538,670963555,298288613,24154022,1451703271,24578055,3,3904,128009,64013,7,343439424,103869777,1607102104,1934102297,2354453789,721575902,840122279,24576072,3,3904,128009,64021,6,1118003914,4560149,615337243,53869986,413832484,152492775,24580105,3,3904,128009,64013,7,413512000,101775384,276294043,689629214,280388898,187274468,723566503,49152258,7,37632,56012,112017,160023,240025,40034,48038,7,166935424,232608073,137715788,171462225,420471961,18438755,159435173,737280129,7,705472,704013,448027,832034,576036,1216038,960039,7,237246016,268324745,47362253,371279761,72622681,61048802,25967783,24578058,3,3904,128009,64021,4,217404096,197763020,531029841,132803943,28672139,6,10176,96009,16012,32021,16034,96039,6,93823757,338685785,374447263,52341474,50763427,6878437,28672268,6,10176,96009,16012,32021,16034,96039,4,31940514,147100195,176896230,152931303,8716,1,91,7,121479488,776371977,31763089,98776985,43145182,113012194,248385831,28672077,6,10176,96009,16012,32021,16034,96039,4,29076817,491130329,1173252061,103305570,49152517,7,37632,56012,112017,160023,240025,40034,48038,2,628156426,342164317,8270,1,91,7,45534413,19033553,876391835,441479070,105737826,102462307,166168230,8335,1,91,3,55564497,444785629,111926951,737280519,7,705472,704013,448027,832034,576036,1216038,960039,2,82645713,62848807,7865408,7,11712,1292,23061,5143,7705,1314,7718,2,40852645,43543398,24577040,3,3904,128009,64017,7,424729600,218841101,5133592,119044761,524243611,13829861,240184999,356352064,7,204352,96013,1328021,1376025,288037,944038,832039,7,49379008,1169734985,154212813,86763285,114682905,234772763,1333989,196608521,7,172608,352013,64021,640023,960025,160034,192038,3,1105776921,586643492,18586213,24578193,3,3904,128009,64021,7,27610560,319337801,51000012,1165315673,2654692,156461605,296593767,24576146,3,3904,128009,64021,3,200640100,55910245,204447078,46080522,7,33984,64012,40021,192027,48034,24036,24038,2,165935389,13246498,24576083,3,3904,128009,64017,6,226475082,467217937,617594969,202573149,33029925,365610983,24576148,3,3904,128009,64013,5,163601378,19336228,37666725,3610534,219449319,196608149,7,47424,224013,64021,1152023,192025,288034,192038,5,383463449,522913247,47924706,117307235,213790631,196608525,7,47424,224013,64021,1152023,192025,288034,192038,5,227990796,750063257,1785316061,221867746,458823079,196608270,7,47424,224013,64021,1152023,192025,288034,192038,5,2954969,82543714,84935587,76463398,71484007,49152523,7,576,64012,64017,96023,288025,96038,96039,7,60061888,882122201,149557787,754487391,145856738,168663460,604159911,49152271,7,576,64012,64017,96023,288025,96038,96039,3,35752981,107319961,612491165,49152085,7,576,64012,64017,96023,288025,96038,96039,7,36059840,129599308,540349465,173328795,288277150,170866466,110842595,9831433,5,4672,51209,6413,38425,19234,3,314224345,72471973,11824166,344065097,7,604736,2176009,288012,128021,1344025,288034,384039,3,324494169,785508,4849189,401409025,7,73152,704017,256025,448030,640034,192035,576038,1,165702233,9834754,7,14784,4812,22417,6423,9625,1634,9638,3,40898274,239886502,143914407,302284871,7,318528,6412,179217,307234,115236,595237,998439,2,5311505,38870503,12288,1,95,2,14229474,265426150,0,0,11,25283040857,24443446884,3416094562,2516486306,893311139,3629164709,2363869350,4055513317,4207024359,6144965030,8169900455,4,442714688,7710145,11143362,221978499,12,3262039138,30126437977,13530158687,11349292642,5041358436,383157862,875911330,1979705511,2589386983,292493669,2017122662,5644446055,3,21281665,579075266,253146883,13,2622243941,13880829533,15285143143,3871217509,719952034,2371610787,1999394982,1859070119,807532773,2346830181,3855661478,216902055,8290601447,2,407385217,216789187,15,690897766,410104933,2738529881,10239116901,10255640421,1935268003,2062764197,3150313638,1083599015,23908374758,7477266663,2514123110,2127825318,25107798439,6667209191,2,159954049,1834499,14,274109794,10356049497,45799155295,5790697058,5931157094,1965553506,1674295270,1959778279,2612435174,305625319,2046048551,390986087,5580417446,2301413799,2,2138113,703367234,10,5351724633,927262306,5840819815,12684506978,29943973,1134454950,172447973,1816041703,2147707237,1991330215,1,625352001,11,43068200537,14562981471,15043647074,11845064292,6976247397,9915897826,6498908324,2633652391,3789912291,311318885,868911526,2,139332482,162809923,8,8629539494,22114575961,14674368100,2634278758,2705336484,2595580069,3863202150,1640954215,1,174943810,12,412816482,16821196377,8580859490,7642998372,3625457253,4476827490,94976165,3882616998,893417639,3148257509,192710887,1917782375,2,386414849,298011138,12,10823685721,663467618,11933501028,1246517410,1129609379,2805000358,7113750755,679753957,314145125,215644518,4312123814,1800231399,2,38595072,101363139,9,1593304162,4296545442,31685609049,4840904290,8544544356,261650597,68266151,9820453,226113893,1,57440259,7,8199001698,8318654053,9825678951,2231789410,1644828838,2008066277,98601190,2,54627264,92138691,18,270029670,771274329,16656553567,408475236,15237903974,6869837794,15846639590,1248319463,1880631458,5480417443,4995733670,5969295527,436517091,1910708453,3405650151,351885607,4429392230,7777601959,1,277728769,17,15144129190,3120022370,825648230,6482072921,1705797213,10035734114,1803007588,4097529826,4892891298,7133493413,3754313895,2262792421,3172292839,1815480615,263350629,2251753831,2435049895,3,161942016,285601281,1082754,12,8263660133,4064961881,6566618724,3463509605,5834254499,1548789925,8404834471,105273575,192485733,2752633191,528406950,1059817895,2,370020864,61752643]
private theorem ok_31 : checkLeafNats true 21578 G_69 L_31 = true := by decide +kernel
private def L_32 : List Nat := [1000000,0,54015,31599,4,113356080312417062536247,96853227907869120017504,23306138816645572738103,102439272997172000734274,22,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,5632035,7,58688,576017,384030,256033,576034,256035,448038,3072081,7,172608,352013,64021,640023,960025,160034,192038,149,1,95,12288098,7,560448,992012,512017,576025,4608033,864034,384035,198,2,89,93,20736050,7,657984,1088013,1600017,1536023,7296033,1536037,1344038,166,1,93,147,1,94,54144005,7,2493504,1568013,5440021,2016034,6336035,4992036,4224038,3392003,7,158272,224017,128025,704030,320033,192034,416035,3968006,7,122176,576012,1088025,128030,128035,384037,640038,3840010,7,157376,928009,256013,832017,1344025,96035,288037,1344009,7,86016,504009,104013,16017,120034,72035,24037,10752069,7,32832,608013,2176021,960025,1056034,384035,1152038,3072017,7,297792,480013,64021,128023,192025,32034,192038,1344049,7,69312,160013,64017,256023,64034,96036,96038,1440084,7,19776,208013,344021,96027,528033,96037,72038,720100,7,33984,64012,40021,192027,48034,24036,24038,8832012,7,500928,960009,32012,512021,288034,192036,1152037,26,981463057,3248132114,638631970,2479484965,2787672102,455827495,12406157905,2363589218,2087166565,10628174439,7979229863,5283308369,1508991845,511321186,706065508,7019185318,9258153447,3405284902,530695781,7270364775,6056601506,1659217894,233298082,2866055332,2312345767,110393639,1,335118784,42,196608256,7,172608,352013,64021,640023,960025,160034,192038,7,254240128,149733339,591692253,40376738,81119523,117943652,57885287,1327104065,7,657984,1088013,1600017,1536023,7296033,1536037,1344038,7,76372224,75436681,59373196,41442193,903902878,96437733,62417127,46080130,7,33984,64012,40021,192027,48034,24036,24038,7,122361152,41530381,463117277,7901151,5734882,29012707,54960101,24577027,3,3904,128009,64021,7,273755520,162559305,41927565,134278353,906665047,69711522,232260196,24576260,3,3904,128009,64017,7,21539904,351565645,243678161,213568477,839429409,95944740,350533733,24580101,3,3904,128009,64017,7,144224640,887062665,53527948,630446481,524882007,368778459,19474270,24576262,3,3904,128009,64013,7,832966029,420797137,93970843,94016226,379543844,1551718,69433511,24578055,3,3904,128009,64013,7,225963840,586908361,322114449,169104021,136880473,1604712033,73066725,24576072,3,3904,128009,64021,7,546944,472451081,837458843,663463069,36192226,258799844,31429671,24580105,3,3904,128009,64013,7,255298880,737332105,716602829,502404375,750105633,1707682,416214244,786432258,7,560448,992012,512017,576025,4608033,864034,384035,7,96729408,831437385,1243155210,57254417,335200859,895981150,78195237,86016129,7,69312,160013,64017,256023,64034,96036,96038,7,192971328,125690889,187726221,523021073,138079457,148164772,47530149,24578058,3,3904,128009,64021,5,122486720,80714889,347075404,137596945,500124761,8192139,3,1856,64009,64023,6,103575181,534168665,243404447,151167906,50592228,157139109,8192268,3,1856,64009,64023,6,129142093,41270482,8313566,26474722,22772963,259074854,8716,1,91,7,92956288,477711497,224256525,94836561,234365147,297831713,18438436,8192077,3,1856,64009,64023,7,25364608,242381644,30858257,361705633,69410338,617316,170968807,786432517,7,560448,992012,512017,576025,4608033,864034,384035,4,294965002,15111959,5143513,247142173,8270,1,91,7,31213184,62611533,515081879,19168349,10470114,72476132,76203175,8335,1,91,5,177108618,57806225,159104535,20069208,102228893,86016519,7,69312,160013,64017,256023,64034,96036,96038,1,14527398,319489088,7,472896,992021,64023,192025,192033,64034,288038,4,28128420,109043493,52337318,109822695,24577040,3,3904,128009,64017,7,255219584,531094025,220115213,658107425,202431906,80775332,8262822,92160064,7,19776,208013,344021,96027,528033,96037,72038,7,44734016,201970377,254618637,98868497,200111767,102787550,110578213,196608521,7,172608,352013,64021,640023,960025,160034,192038,2,1397881113,571576740,24578193,3,3904,128009,64021,4,1461179081,1128456353,65935971,103733925,24576146,3,3904,128009,64021,5,123661197,253421273,739275807,479395,302277991,46080522,7,33984,64012,40021,192027,48034,24036,24038,4,7096669,5822500,6582373,36234215,24576083,3,3904,128009,64017,5,289203082,296592593,341068185,276315101,17021541,24576148,3,3904,128009,64013,5,166587922,219989593,58831714,8734563,5270245,196608149,7,47424,224013,64021,1152023,192025,288034,192038,5,85353869,823108185,475120479,129335778,99774118,196608525,7,47424,224013,64021,1152023,192025,288034,192038,4,285113297,769874647,124007961,852962973,196608270,7,47424,224013,64021,1152023,192025,288034,192038,2,52916578,126450406,8715,1,97,7,95416384,134990985,315674765,58370645,824128215,49069337,59256229,8463,1,97,5,52762645,322833561,503685533,33758693,26128871,8277,1,97,7,4677056,79087561,74160721,74598613,496547991,279522137,63331170,196610177,7,297792,480013,64021,128023,192025,32034,192038,2,106693849,121346279,9831433,5,4672,51209,6413,38425,19234,3,206460761,18402982,63949223,360449025,7,58688,576017,384030,256033,576034,256035,448038,3,452962905,23536870,136147239,1916932354,7,2878272,704012,3776017,2688033,384034,1344038,384039,5,30574733,317134559,80306274,8601635,212886502,233472071,7,150208,1280009,352013,384017,1536023,192036,288037,1,48550818,12288,1,95,3,79451874,20833125,271945126,0,0,9,4171055778,1682125670,1616352738,529868322,348026468,11614582373,3758769766,2307979493,335907111,3,172406465,114815746,108115331,8,787731106,6183048679,10817525337,2243917410,13322535,3354003813,5202442598,1208695143,2,131027968,233655490,9,11434287783,2214663271,6739273316,2060089506,1266436453,295373158,3045562727,455510438,7419591143,2,374579392,145363587,15,3279278759,117490521,21334336358,2531792357,3827234399,937141858,3977279076,11245733477,4781033062,4198283109,6707550055,1716836517,2923952294,1408313702,1045928423,2,239251072,172919875,13,4278682457,1206874982,12475053657,33556391519,4975109730,4526650982,1434506978,297384101,332314790,2398083302,2361239847,312957285,6061517222,2,949639234,40793731,6,2436801639,2501547495,18245494361,10423547490,2349303974,708393317,2,188041280,156952386,9,75061151321,12928513634,21263717988,6403712613,3515975844,4427835558,1079482725,729704807,1206766055,3,108720193,272665088,154920963,13,1677427814,1090008665,2378528354,6567134820,265487973,15310919271,1704118118,3962063012,2502813861,761759911,1943169319,2346277287,1208326631,2,96448,242688962,10,26413524569,21097997922,9900512868,9707771493,22887827298,847386853,2314316135,638581158,3922647463,1240812007,3,1097639424,236528450,45573443,9,50955892313,19333654116,13376075365,1060694182,85965157,218397031,346945958,3769801127,2600696295,3,89357505,59830720,231001923,8,6594442402,740189671,2058253922,2602366567,3081013541,537672037,486230374,2775226791,1,40622657,10,16767026786,13354534501,4614334306,4801787879,1594747045,1444690149,2569550119,350566,5540247975,666008039,2,98022785,104165251,15,811467367,6070370981,2635154087,371143781,179602535,4461765796,6114878951,2172253794,54802019,2696754789,13128291942,2676708967,1420167330,635283622,424683814,1,294928320,14,340239202,653837159,413037669,2898564198,4651590823,5844678105,5774304743,19668051545,6308988516,870787042,220248228,613640357,87939367,8022439,2,90910721,524187904,15,9751482981,83456866,2927883365,1701008486,1786336418,3793761447,9656710631,13305902692,2402924133,867276962,936384675,2468018341,2057906342,2410633638,1444567463,3,264035393,35709120,68162307]
private theorem ok_32 : checkLeafNats true 21578 G_70 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,0,0,4,58561082062822422842417,88431564970415404053519,1834960276524823551019,51160737071975714833626,21,384042,3,3904,128009,64017,153676,4,2368,12809,25613,38439,384025,3,3904,128009,64013,18816035,7,113344,2624017,832020,128029,2432035,1728036,2112037,844881,7,51904,64013,192014,51225,12831,102437,25638,149,1,95,40960098,7,2618048,5376017,2176025,64035,4928037,1280038,2752039,11008070,7,10688,256017,384029,1344035,1088037,1280038,1472039,66048050,7,2288448,6016017,6400020,4032023,3072036,2496037,7872038,166,1,93,147,1,94,2611205,7,131008,128031,473635,460836,192037,76838,89639,4368003,7,219456,280017,256020,288025,696035,288037,48038,66048006,7,2388032,1664017,13504029,7360035,192037,5568038,2688039,5568010,7,227648,2656009,768017,160020,1056025,384035,288038,7488009,7,477376,3104009,448013,96020,576034,480035,96036,12544069,7,176448,1024014,4480031,640034,832035,1216037,1600039,23040017,7,2265024,2816013,416020,2976031,96035,864037,288038,30848084,7,1259968,8384014,2240031,2112036,2752037,4544038,1984039,793700,7,49856,80029,12835,134436,102437,35238,99239,8832012,7,417088,3584009,64017,768035,1152036,576038,576039,26,1277054976,383836173,477454353,3320406051,4387913764,2713276453,2743058470,492085837,2131415633,10267386467,5536649828,1795232605,410129251,674841447,236430246,6866695332,2555954452,3345303011,3050145379,2317031587,6878304420,708233381,1313794214,572184804,5216811302,1182124455,2,42179584,111038657,43,54067456,7,51904,64013,192014,51225,12831,102437,25638,7,249968128,239800785,468174882,412701475,487755684,645924262,4543463,4227072065,7,2288448,6016017,6400020,4032023,3072036,2496037,7872038,6,111029440,25287249,91516189,676654046,47850402,1002723,50790530,7,49856,80029,12835,134436,102437,35238,99239,7,214522816,109514897,162963608,179728547,145331812,112621989,222800230,9831427,4,2368,12809,25613,38439,7,278730368,990452622,502938324,1294086807,84979682,330302819,239204324,24576260,3,3904,128009,64017,7,114790912,289825545,33130765,516786193,641121111,113245092,166850086,24580101,3,3904,128009,64017,7,368380352,43964237,424125777,738609559,440579096,4638564,177211238,24576262,3,3904,128009,64013,6,503869065,564670669,565479250,132556247,669942052,449174245,24578055,3,3904,128009,64013,7,405298112,196927945,359400973,692743121,634807319,597888857,13751714,9830472,4,2368,12809,25613,38439,6,283219337,146517585,108906967,298074916,158672229,75147815,24580105,3,3904,128009,64013,7,312463488,1073017613,1252189335,2103349144,1013490905,278847204,348644518,2621440258,7,2618048,5376017,2176025,64035,4928037,1280038,2752039,7,166617152,176242833,93575587,22395556,46087397,135337254,85814759,415334529,7,345792,262413,684820,345631,979236,614437,153638,7,308322944,151644561,15379992,54739555,74058788,156709413,141660134,9832458,4,2368,12809,25613,38439,7,190689536,357913417,278608081,241049367,513708825,77004770,196491431,8192139,3,1856,64009,64023,5,32182605,351981983,33776482,48891235,47244453,8192268,3,1856,64009,64023,6,91395922,3342365,392610078,96536419,114071844,65573605,483328524,7,32064,192014,704023,1408036,768037,960038,448039,7,97662016,78221581,192703892,348015447,7169636,25503589,37812070,8192077,3,1856,64009,64023,7,2331584,41534737,644441944,16747107,23979237,198413222,65872103,2621440517,7,2618048,5376017,2176025,64035,4928037,1280038,2752039,4,162419421,64021797,36990054,244512679,483328078,7,32064,192014,704023,1408036,768037,960038,448039,6,230953812,473800408,189301213,64418340,19342053,109844518,483328143,7,32064,192014,704023,1408036,768037,960038,448039,4,34798353,209864599,27623590,15532775,696321088,7,1139136,128014,384025,3264031,768037,192038,1792039,4,208467103,185465252,23335013,9687079,24577040,3,3904,128009,64017,7,292311360,349733897,230442445,514250894,60116707,185617445,131641638,1974272064,7,1259968,8384014,2240031,2112036,2752037,4544038,1984039,7,78644672,178649289,547473998,113431703,281196569,269972062,11901026,54067721,7,51904,64013,192014,51225,12831,102437,25638,4,1429121689,126443935,614238756,58565734,9832593,4,2368,12809,25613,38439,7,109787840,309426574,86279075,346894500,66552357,462724582,257607015,24576082,3,3904,128009,64017,4,146952521,119266385,349042393,104110887,24576147,3,3904,128009,64013,5,317105737,279587789,468556377,2095714,73013093,103219348,7,38592,102413,38414,243223,12834,115236,192037,5,329370841,481665503,88749091,141318565,22183911,103219725,7,38592,102413,38414,243223,12834,115236,192037,6,236980113,808471,723410461,361471077,187104422,107490855,103219470,7,38592,102413,38414,243223,12834,115236,192037,2,127558628,21448167,98304523,6,4928,256009,128017,192023,192037,192038,7,97201920,57963273,215427789,375875929,241312804,135276389,129631014,98304271,6,4928,256009,128017,192023,192037,192038,4,46010724,16596005,92126886,100526375,98304084,6,4928,256009,128017,192023,192037,192038,7,45377088,198134281,174904590,467705879,279533145,105148386,8821287,1474562177,7,2265024,2816013,416020,2976031,96035,864037,288038,1,164987747,9831433,5,4672,51209,6413,38425,19234,4,169917021,48281381,16391462,78357799,27034697,7,48832,224009,44823,76825,6434,19237,19239,2,8683929,82377127,1204225025,7,113344,2624017,832020,128029,2432035,1728036,2112037,2,20043358,72007203,983044354,7,1509056,1920017,256020,1984029,64035,576037,192038,4,29603869,409989023,102482531,979876,12289095,6,20032,89609,19217,25623,6434,19236,2,222613021,37276069,5529671,7,3584,44809,1617,8020,24023,9636,4838,1,78258065,12288,1,95,1,689697181,1474564352,7,2265024,2816013,416020,2976031,96035,864037,288038,2,15348771,17123173,50790922,7,49856,80029,12835,134436,102437,35238,99239,4,79490589,79560101,17409766,288085543,0,0,7,3972974179,4045719845,2233362727,379021669,1562351974,246688103,6114875879,2,324419458,40693827,10,2216358755,1930732389,3132098146,512144995,1691760229,2489690020,1190193380,1657514341,445737318,657172967,1,714136770,11,5079324133,3212076645,29958432605,122718375,3267934435,3979253991,1694710053,656763237,463739238,1366915494,8241908199,3,55815424,286889986,171863107,10,5298373541,11714614884,10388604517,1470048227,8935118821,278419622,268298468,2236463397,263002471,12702558695,2,445607744,348806402,11,496919395,385577829,1134224997,7954577375,8739465189,296523942,1699821796,302528741,2580076838,3268938023,1615423975,3,283965632,742559810,108255939,9,3751003619,3533948517,8889956189,1545087142,447596772,1263012070,864520551,927832487,847899111,2,1006384256,219518978,14,1299859033,7769405026,8583411303,19817150308,551970979,3309779171,4359596260,7931705637,2133596454,1970161959,5120973157,6205978982,1197168999,1173010919,3,593041600,545237122,791629571,9,11532654180,11289401181,5577795557,466667495,742611172,103184613,1582582055,7743846,116578663,1,664798976,10,5012985444,32905058141,493254501,1745422307,1022990502,733096163,780794149,229845349,2162133350,1972484455,3,720064448,206560578,462219651,5,12525528665,5357438567,2074040547,22989157,267544935,4,188346112,114208769,220834434,640138627,7,332740453,110303398,765970660,1279719653,5515494,410024229,1539025255,2,58697409,245911619,14,10205718109,2648364644,5272147557,6134429666,8194201571,341170149,9563772903,935454886,1188153571,1797851365,157485414,5138426215,3600693671,5080132071,2,663577280,546867905,13,2944308067,1575281573,1611011682,6208382564,3609876069,4254869471,1321670627,88529124,981502181,390306022,3909265701,73574695,7063939559,3,542324288,235539841,86494786,16,18074146393,10500130402,5945697892,23819220829,3597375333,1006499686,4668487588,322099111,8283719651,6520657893,282245286,1534630116,1450060069,997534054,486996327,2915690919,3,811315648,30281985,269666562,17,1927984227,2211706339,18955609693,15349348,2128242279,40040953695,3217045349,1186113382,5074556901,12020672487,136837286,2029717733,557570278,1594587494,1521715559,1620568487,1784355303,3,78894336,157390401,437258947]
private theorem ok_33 : checkLeafNats true 21578 G_73 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,0,0,3,69331288113757433803830,1837514384481672559709,68076270015778877178885,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,512025,4,7104,192009,128014,64039,30176035,7,264512,4864017,272034,3680035,2512036,2960037,1056039,2176081,6,138176,768014,128025,256037,64038,128039,149,1,95,972898,7,53056,179217,76821,38423,102425,89637,12838,198,2,89,93,10816050,7,436416,1472017,1344023,224036,32037,1024038,800039,166,1,93,4096019,7,5568,256017,640025,320035,64037,256038,576039,119040005,7,5770304,3968021,2368029,21568035,21120036,7872037,3264038,1280003,6,68544,128017,128025,192035,64037,64039,259206,7,7168,22417,17621,32029,32035,4836,24038,44544010,7,1872064,22208009,6784017,8448025,3072035,2304038,960039,3993609,7,265152,1779209,281614,307234,256035,51236,217639,6630469,7,62528,896021,947231,256034,588835,243236,524837,128017,4,12992,12814,12821,25639,112084,6,4352,24014,8021,8036,8037,16038,416100,7,20288,32017,64021,32027,32029,48036,32037,4416012,7,163904,2080009,224017,384021,384035,576036,288038,20864113,7,524992,2496014,3520023,320034,1344036,2240037,1024039,1536114,6,4928,256009,128017,192023,192037,192038,26,692338688,5436362762,390656025,1951375391,1627156515,581689381,1264889894,4539945553,13452190307,3044483684,8224555623,1447740323,4602680230,3520693348,1445119332,5874107876,19104089639,12225570531,13306066914,1713354983,782657828,3073620262,791026022,990759334,4804352423,3896408551,2,315833792,61093889,43,139264256,6,138176,768014,128025,256037,64038,128039,7,246796608,208320590,69760917,227647267,225917668,77565989,37892774,692224065,7,436416,1472017,1344023,224036,32037,1024038,800039,7,84591872,85815377,753087385,659637149,31049058,190546531,128384359,26624130,7,20288,32017,64021,32027,32029,48036,32037,7,186319680,110094929,126743586,217874595,91232292,285704102,36638375,24577027,3,3904,128009,64021,7,416012992,80127369,79979022,506759959,39426338,464440228,417525863,24576260,3,3904,128009,64017,5,421116169,394126545,267704663,129925734,142131303,24580101,3,3904,128009,64017,7,272446464,788963273,471925713,283748836,464732389,270461030,30330279,32768262,4,7104,192009,128014,64039,6,825417481,18911511,44058009,391062628,177686245,581875943,32770055,4,7104,192009,128014,64039,7,460486208,1232621129,36123338,254376977,241705243,467150501,276206182,24576072,3,3904,128009,64021,6,762761,363621642,114083217,321795479,272600216,328355492,32772105,4,7104,192009,128014,64039,7,398728768,109993865,474967054,1055920279,177436504,420879140,280405095,62259458,7,53056,179217,76821,38423,102425,89637,12838,7,1787078537,1197100376,916035106,361329507,91149860,1504204454,87800615,2768896129,7,2821184,768017,2112023,5760036,2368037,64038,5120039,7,268258752,319632649,204483537,2331161,67312611,150367846,35688551,24578058,3,3904,128009,64021,7,229369088,34428041,2325062474,16026705,37383652,237293093,82695334,8192139,3,1856,64009,64023,6,414698073,549106015,56085412,141367397,2790950,64040103,8192268,3,1856,64009,64023,6,25679261,12554402,5755235,16923876,1334949,195705831,8716,1,91,7,7006976,717864137,505705112,367106267,104892837,234345510,271533607,8192077,3,1856,64009,64023,7,13294464,333029450,129686353,247936537,190224027,800089117,54859106,62259717,7,53056,179217,76821,38423,102425,89637,12838,5,791781898,10539857,55085849,62846109,14069797,8270,1,91,7,80385600,149095697,477400283,140722210,148609763,49903973,200798695,8335,1,91,5,28073233,251920919,260010653,13111652,48058213,761857088,7,1143232,1984021,512029,320035,384036,576037,384038,5,128318621,29638370,17337315,10575588,105847783,24577040,3,3904,128009,64017,7,435345792,436806793,543416023,953570073,324681892,232693414,233162983,7168064,6,4352,24014,8021,8036,8037,16038,7,70425664,489121417,747136526,9690583,472925977,772742557,497638,139264521,6,138176,768014,128025,256037,64038,128039,4,893175065,424680740,27839141,52292134,24578193,3,3904,128009,64021,5,686757065,241434453,884628121,314338404,403317030,24576082,3,3904,128009,64017,6,1582677193,118921873,94602201,216685029,323338982,22700711,32768147,4,7104,192009,128014,64039,6,838077897,396536855,797337945,178695138,152278564,218104679,1335296148,7,524992,2496014,3520023,320034,1344036,2240037,1024039,6,290550425,312321759,126798818,68041891,52645028,24081639,1335296525,7,524992,2496014,3520023,320034,1344036,2240037,1024039,5,413076042,76630225,744094685,249684453,107187174,1335296270,7,524992,2496014,3520023,320034,1344036,2240037,1024039,3,154928925,22004709,19356135,98304523,6,4928,256009,128017,192023,192037,192038,7,1309632,647919833,357016799,222039076,233052645,108650150,191383783,98304271,6,4928,256009,128017,192023,192037,192038,3,105595865,94051748,58930534,98304084,6,4928,256009,128017,192023,192037,192038,7,142153664,274498062,265049495,112606617,182531554,67429542,28823399,8194177,4,12992,12814,12821,25639,4,92195609,62607907,24171812,34658085,7168515,6,4352,24014,8021,8036,8037,16038,2,30454819,37956391,16589333,7,7168,22417,17621,32029,32035,4836,24038,1,74676903,131073033,6,64192,704009,128014,512025,256034,64039,3,226073738,519488605,11908582,21505097,7,36608,208009,8017,24021,24023,48025,24037,2,522273561,41545444,1931265025,7,264512,4864017,272034,3680035,2512036,2960037,1056039,2,127902371,34069349,12289095,6,20032,89609,19217,25623,6434,19236,3,32687505,164712541,77199589,176947271,7,124864,1625609,179217,768023,307236,153638,192039,3,28973154,16385637,7921447,255590678,7,265152,1779209,281614,307234,256035,51236,217639,1,2129317,8196352,4,12992,12814,12821,25639,2,454642205,49519206,0,0,11,5198803555,5755020889,2125407843,11759171428,10346264421,4762912615,3407575204,816183589,1890982245,906815911,7492676071,0,10,15308359257,1942079074,9459508837,6716630631,4539471716,59283620,1490196711,3074570533,1046100325,438970791,1,460157249,12,3647202789,9351292505,2134681190,14154717021,7306499939,1979352932,1523083491,784136485,2972272997,2200680807,843717030,1216031207,2,520923904,88707009,11,3738735205,3289743975,7503738469,575232164,386865318,1493522661,97204454,2373306599,2842384677,2530519463,19495786983,1,105838914,11,11595269721,4559881826,7143347812,7231886951,1492568034,1907894436,891148454,869206244,3194116327,6433061,548526437,3,69419778,289815040,594696705,5,14383116903,7271663204,17372370781,1630927014,505485799,2,110731584,168355905,11,40401864281,6096680547,17804367460,3703396199,7115282402,3270723747,456612007,2708125923,242944228,2143566181,814651751,2,307428546,167820608,10,1432883815,2924070429,16168609380,722482789,2880210789,1300023460,630327462,2205837541,5248854308,525199717,1,156877376,9,11302168164,13060806493,3427055461,1460852899,2795174054,812120231,877123811,2339916004,2174851367,2,734558848,182879489,10,1747678311,11161556569,3478009703,7436867554,392042659,62724260,49522855,2176465123,1223018853,4088523239,1,378832385,9,492729945,3552765541,41093283,350058724,779307237,145897766,2575366439,692468069,2251356647,1,52298560,16,1052050020,10102968935,3022709412,444462180,5357442649,7004599907,17281750628,773035877,1248630754,9654548451,169330661,1353451686,1650702503,878147813,1304377575,1200589287,1,386218690,16,229921381,176841637,197809762,842049124,7408698981,2600527719,3573057507,1510664359,822618340,1033595109,2348968166,2050435303,4178401573,1685997863,2179230055,3737041383,3,89435778,491266496,93517889,15,753664613,2988814951,514372263,39026308697,9455314531,27427870308,8382756701,879466466,420505764,1758312614,207378659,7086037220,5647673636,663857445,814487910,3,111573506,322283648,21667201,14,6260270183,668824933,1678931495,8949376605,2445371237,4162541541,349145252,578361510,41072807,1404238053,3360180455,1145674020,711694629,594270565,2,179414914,183391808]
private theorem ok_34 : checkLeafNats true 21578 G_74 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,0,0,4,66536022224377655604270,118942588597799352644693,108270786878011942462596,149363087995731127501901,22,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,18816035,7,113344,2624017,832020,128029,2432035,1728036,2112037,192081,6,10304,32013,16021,16025,16033,16037,149,1,95,192098,6,10304,32017,16021,16025,16033,16037,198,2,89,93,768050,6,10688,256009,64020,192029,192031,384033,166,1,93,147,1,94,37632005,7,1856576,1472021,1984029,3264031,5632035,4992036,1920037,326403,7,16704,22417,12820,19225,19230,48035,19237,384006,5,3904,128009,64021,192029,192030,192010,5,3904,128009,32017,32021,96030,11136009,6,815552,3520009,704013,192025,576035,960038,2257989,7,17856,51213,332821,15391,291875,207396,253477,276497,7,27072,33293,2580,7707,15390,30751,7717,384084,5,3904,128009,64021,192031,192033,416100,7,20288,32017,64021,32027,32029,48036,32037,153612,5,5696,102409,12821,38429,38431,66048113,7,1579968,4736013,640021,10176023,4608036,7872037,576038,26,200732690,6423265309,4974714910,1741701151,2238169126,7451034194,12349944414,1465979741,4860883806,1409729382,8493950046,308991076,18788639890,11168240804,10245731805,16415868382,1908659686,3340580454,29955940,5528561633,2661365733,89930020,605333797,272775525,315378022,213555622,0,43,12288256,6,10304,32013,16021,16025,16033,16037,7,262551360,128347157,649383965,112907043,155109092,19830629,78995174,49152065,6,10688,256009,64020,192029,192031,384033,7,27974592,12215697,186125332,392260893,9311841,142173603,51758885,26624130,7,20288,32017,64021,32027,32029,48036,32037,7,68192000,570253130,11248345,137324894,160685855,337125409,143333795,24577027,3,3904,128009,64021,7,287234560,244962569,154575693,252594389,406868887,9893348,55000358,24576260,3,3904,128009,64017,6,592278793,920315410,494035869,19880350,261796895,806088033,24580101,3,3904,128009,64017,7,45367808,1182461577,614524874,725315153,158291863,1333484827,1093484702,24576262,3,3904,128009,64013,7,456837837,182254996,475948631,387341598,397358692,74610789,186210918,24578055,3,3904,128009,64013,7,313831680,239185162,460799761,32613725,301452833,17573987,108514469,24576072,3,3904,128009,64021,7,72456512,184104137,252244682,92773461,108364059,189479268,24780453,24580105,3,3904,128009,64013,7,226417152,303976009,569808397,63544145,1600865505,534358244,195702822,12288258,6,10304,32017,16021,16025,16033,16037,7,174563712,65715145,177957258,289494545,2418463,80825955,52120228,13312129,7,10688,8013,24020,16027,16031,24036,16037,7,217399104,314010505,97637130,411321233,212697247,276068833,68017507,24578058,3,3904,128009,64021,7,111315776,105582409,484126218,162634197,506040609,115519204,64739942,8192139,3,1856,64009,64023,6,115860365,159958999,232792793,245868511,13861860,67523814,8192268,3,1856,64009,64023,6,96406413,40587410,117829279,17235876,36898213,12137382,8716,1,91,7,45422080,34832585,73447949,53983825,623282273,284607268,76985190,8192077,3,1856,64009,64023,7,64425024,327659722,88073749,305067293,396463585,132359971,84735973,12288517,6,10304,32017,16021,16025,16033,16037,4,265108170,191831953,253846173,8104614,8270,1,91,7,128023936,188714708,51908381,435198239,911908,75898341,21535142,8335,1,91,3,59034193,227251543,12747494,294913088,7,436416,832021,128027,320029,256030,192031,128037,3,35810077,265079263,27933219,24577040,3,3904,128009,64017,7,339704896,263214221,100646039,59239129,152904347,54074209,49951717,24576064,5,3904,128009,64021,192031,192033,7,219072,217971657,85654541,133444753,135923995,30211812,840934,12288521,6,10304,32013,16021,16025,16033,16037,4,242702537,1165133721,193487135,423615908,24578193,3,3904,128009,64021,7,28360704,443788553,148713105,269299803,139433630,399639519,775974,24576082,3,3904,128009,64017,4,289496713,557672906,158216151,311287769,24576147,3,3904,128009,64013,5,143064402,386572313,69762974,13056933,107298086,4227072148,7,1579968,4736013,640021,10176023,4608036,7872037,576038,4,324401497,546008479,5159589,93334054,4227072525,7,1579968,4736013,640021,10176023,4608036,7872037,576038,5,63234065,985317725,27494302,96615585,181682981,4227072270,7,1579968,4736013,640021,10176023,4608036,7872037,576038,4,194266846,152378463,27592037,41982246,8715,1,97,7,86273997,553767438,180817879,260936095,374018657,128882724,193671013,8463,1,97,3,92863573,201723673,67128285,8276,1,97,7,129488768,486138201,170360091,175809309,87800927,83588517,11809638,17696897,7,27072,33293,2580,7707,15390,30751,7717,3,354101273,49725021,190660319,24576533,5,3904,128009,64021,192029,192030,1,104053663,33793033,6,22144,104009,16013,24023,168025,72038,3,227132249,160571035,217909661,4916297,6,8256,51209,6421,6425,6433,6437,2,110682393,41186596,1204225025,7,113344,2624017,832020,128029,2432035,1728036,2112037,3,7334493,197037091,134005349,17699074,7,27072,33297,2580,38429,7710,7713,7717,4,12526619,81875677,484190687,61445412,663553095,7,1110464,4480009,1024017,64021,1536023,960036,384038,2,208415581,47451813,24576071,4,10688,256009,64020,192027,4,94730322,72277527,6835941,30154470,12288,1,95,2,245957522,37046051,17699072,7,27072,33293,2580,7707,15390,30751,7717,2,192455710,26668383,0,0,5,407007846,3156304550,4437469030,817010982,389392806,4,104107520,152310081,3229890,82371011,10,4905501350,2981270630,5036643491,988866019,4755355237,1569916518,2433886054,9079347103,11046090719,1464277220,1,231786435,7,6296674918,11748320857,31783671389,4427216485,35173521245,3128022886,3826219235,2,593427904,377197057,15,1072567117,4520559762,39446762654,2756531366,98100710,5885613657,1238558299,7566976612,3217639261,282085222,19506198430,543078303,1929185253,917035237,1233078566,2,151243776,94817921,12,378758627,2043377126,20394108505,6200698463,11504572004,150087269,3389695590,2467202783,45521881055,16303036389,435964198,581999014,3,104106112,73264065,503359043,5,359843299,5517055588,695432805,24024618845,1187887014,2,479728256,318430275,11,1073230694,48118650457,8209970783,11900343908,5854103142,749705061,9359742883,7842445286,278833379,684824806,964954534,4,300367552,206681089,134177538,159243203,7,49440274009,11954902623,24851687012,1549731430,1963239269,363194342,2723264806,3,475629760,111213314,4965507,10,6454059620,1956176486,5082314340,862078694,37166581597,1500272478,3561629541,3283429222,1367906278,94398821,2,276836352,425496515,13,1570506214,22276040281,8417199711,15212955236,7503943518,5050664806,3418773411,3892225958,5121218531,1760364518,148699365,32459109,651204966,4,244761728,247249729,151616194,229538371,7,1753506918,4296324701,3512804964,943396454,2565187430,670943142,252864742,2,42989954,96573059,10,9602986598,1611735910,23634093661,2961073766,2117339046,13901031391,10000078819,3196024806,331524325,445372646,2,59960704,224274178,17,2198291277,2588177254,3744326822,640591193,3887642086,1085326941,27383957087,6081328740,4872869477,7636835,1095047071,21420570591,3630266341,186669030,2043357413,1505384742,553642342,4,443086848,150001601,137528258,8696643,11,2272039526,79975270,4624757670,13405693529,3553420900,280811109,1025644134,4313650915,40364029789,1398032357,1549908196,4,151874240,66535873,40271746,37502723,17,3589939814,3597046630,1701573731,1239856274,10745771166,1531446438,4655486435,1474930150,1569732189,4178503268,14943012702,12152534879,814102371,17258391454,2077542310,3642320869,3530270694,2,79876545,111817538]
private theorem ok_35 : checkLeafNats true 21578 G_72 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,0,0,0,4,107637652815813056453645,31229996832797417124894,1831639912004486835315,130319088295469463422061,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,6784025,7,116032,768009,640014,512031,192034,512035,1152038,1536035,6,8256,64017,64020,384029,384030,192034,3379281,7,209216,576025,601630,883231,448034,409637,281638,149,1,95,234338,7,14464,36817,5790,24994,14435,356,47717,1161286,7,43473,106005,189597,13858,140259,62564,158693,256050,6,10432,32020,80029,16030,32037,16038,166,1,93,147,1,94,307205,7,13568,6409,12821,62424,115231,4834,24035,11712003,7,591296,832017,2880030,768034,1344035,160036,416037,2688006,7,84928,384009,64021,1280029,512035,384037,192038,1920010,7,85824,992009,272017,336035,16036,272037,96038,179209,7,11968,64009,3224,12831,16034,16035,12838,10368069,7,85824,768021,1088027,1792031,1280034,1216035,832037,3379217,7,334784,38425,678430,960031,217634,102437,281638,4800049,7,196416,736020,32024,1376027,992031,416034,160038,26196,7,1216,2581,1309,6943,547,3877,1574,3840100,7,184512,64017,320021,384024,1152027,384029,192034,153612,5,5696,102409,12821,38429,38431,880753,7,13248,89620,79387,232991,158754,156197,43558,27,1090969600,4438138897,4827869214,801005602,775266339,181514276,2108309542,10071335502,9212146276,6565577318,59769507,2537640849,7728915362,1607832675,3867403366,1401562402,5470614822,1807316324,2152523490,6430480099,10933520228,6459844514,1033410722,2650642595,3399858404,4405098726,1057823012,1,73937408,41,216269056,7,209216,576025,601630,883231,448034,409637,281638,7,383253696,748124893,297076895,77787554,89687971,50614052,58804134,16384065,6,10432,32020,80029,16030,32037,16038,7,159397888,310496529,243204116,34673307,137475042,150321379,67603940,245760130,7,184512,64017,320021,384024,1152027,384029,192034,7,605976777,193833297,694565083,5845026,164459939,149651428,54023910,24577027,3,3904,128009,64021,7,286438528,698729097,113871822,83612706,43021476,341301989,100246630,24576260,3,3904,128009,64017,4,471834769,1114665949,316628132,860296806,24580101,3,3904,128009,64017,7,205173568,1060131281,454338965,46551771,852455901,415277029,897492646,434176262,7,116032,768009,640014,512031,192034,512035,1152038,6,45208212,815586461,1067193567,700730338,145185379,1446841446,434178055,7,116032,768009,640014,512031,192034,512035,1152038,7,435352128,212450058,1044483345,2185948443,272146658,717034084,243641830,24576072,3,3904,128009,64021,7,40687552,30791753,166604881,486232405,87000667,124999645,361776166,434180105,7,116032,768009,640014,512031,192034,512035,1152038,7,367843968,988650510,283581784,1350007643,172221151,379877858,1083975590,14991618,7,14464,36817,5790,24994,14435,356,47717,7,312053760,742475146,335667793,329142495,3482978,146583651,22978276,307200129,7,196416,736020,32024,1376027,992031,416034,160038,7,224652096,322647690,69639889,454792350,7050146,80138851,316234790,24578058,3,3904,128009,64021,3,189903872,427524617,119291302,69632139,7,17472,64017,160021,192024,32034,96037,288038,5,419663641,828375199,96669474,14865253,137713382,69632268,7,17472,64017,160021,192024,32034,96037,288038,2,200079459,94563236,8716,1,91,7,201459968,161382089,131134993,179517592,22603554,54740197,335303142,69632077,7,17472,64017,160021,192024,32034,96037,288038,6,167106762,73397720,983591453,199054754,65902756,214470693,14991877,7,14464,36817,5790,24994,14435,356,47717,4,898858954,388322392,364331549,65321444,8270,1,91,7,23137216,7323337,164804568,172319387,96327261,373841183,185736678,8335,1,91,5,34275409,364719640,142747229,109938469,173967142,307200519,7,196416,736020,32024,1376027,992031,416034,160038,3,1045744925,70622498,143523428,24577040,3,3904,128009,64017,7,453552896,124316881,1464402139,2095540831,463610082,764506980,627617702,1671232,7,1216,2581,1309,6943,547,3877,1574,6,655776137,27872344,466374557,262881375,60677219,166115878,216269321,7,209216,576025,601630,883231,448034,409637,281638,4,102727182,188691605,808855967,22494885,24578193,3,3904,128009,64021,6,134971456,360273674,232548561,112261720,16054690,31788003,24576146,3,3904,128009,64021,5,50604433,462172511,54603362,28313827,167058086,24576083,3,3904,128009,64017,5,362217737,519429066,94703202,351481316,292245093,434176148,7,116032,768009,640014,512031,192034,512035,1152038,5,641434585,308713058,40102820,129490085,52630054,56361109,7,13248,89620,79387,232991,158754,156197,43558,6,9787285,379181981,223488031,259531234,235959587,487084581,56361485,7,13248,89620,79387,232991,158754,156197,43558,6,192812113,49199320,451877789,292271586,452492581,135604518,56361230,7,13248,89620,79387,232991,158754,156197,43558,2,693770655,7798690,451083,7,64,337,660,349,670,354,1637,7,31661824,15173396,1882127583,382454434,246701668,440312613,374259366,450831,7,64,337,660,349,670,354,1637,3,594197789,57875874,107521317,450645,7,64,337,660,349,670,354,1637,5,301851733,239755545,1906978,51269860,98433125,216270977,7,334784,38425,678430,960031,217634,102437,281638,5,18928543,52222434,103660579,99729636,68276645,172032534,7,84928,384009,64021,1280029,512035,384037,192038,1,41322975,368641033,7,182336,1408009,128021,1344025,768034,192035,384038,4,67340383,25620963,167128740,66181349,98305025,6,8256,64017,64020,384029,384030,192034,3,213243037,110331874,134580900,216273154,7,325056,396817,89620,537629,230430,115234,153637,2,603358303,63366886,216273152,7,334784,38425,678430,960031,217634,102437,281638,1,876706,12288,1,95,2,225296605,65422374,0,0,8,4035953250,8004170340,612762978,3590882850,8075544418,9497618276,2517858276,2912000228,2,104382016,210172353,10,4524393122,2416006498,9719744036,521054051,2440316772,19289610207,5234039014,36682021,584513830,1528215909,2,592601922,172482691,11,39985051485,14772746083,4584933220,18865313766,3560482979,1630353574,3215562980,2114218276,966723877,2241333605,3444292006,1,452745857,13,13037785698,21709247077,3233400165,1345271650,13710006116,1733138402,1479079910,2193836195,1228757220,2854705381,3122530534,3440912678,4183841190,3,429276480,30493250,69628483,15,11443253861,9308111778,19146602020,2852153188,79103899615,22534055906,15170959332,12692998118,664623266,1282828451,1268889766,7044147428,1428449509,5649103142,1978390886,3,399410944,831726146,56004355,8,9305740901,3117221725,3034330978,6220461923,3778459622,2176911525,1101846758,2474764582,2,274845120,1183748995,12,169522788,5493425765,20347418470,6351763423,10259896290,12507772899,2619300002,7506086053,3759278307,940050660,1103444261,3439487333,4,241394048,134157186,317418177,68195331,11,2127459682,3877279077,3072439909,24848045917,1053247330,856909668,6477314018,5604567012,121559202,2999142563,4388460773,2,22160768,233558658,12,813507170,2606297701,95489255261,21258139490,35770963812,29037102950,2684397732,3311745189,5339347110,3335330020,2238290212,11567626598,3,42600768,183113089,1239964931,10,2578096738,4825899620,5651092130,2733770274,552810658,1589889187,6133352676,51853604,420845925,914860390,3,333345856,231925570,326934273,9,12902646370,1927541349,4848478050,1385326436,649488547,4064553124,1397004516,211159269,2797365670,1,183453313,13,2915652194,5611827813,367903652,4433917285,8404502367,9618593762,9476749283,5269305316,2417199269,1279011043,3398572260,406026534,4687505830,1,230150017,16,889329507,6822819684,59496839135,31238690786,11933472740,13930567653,11486042086,4170360994,4266313892,1285085349,4556249254,1383401701,5007288550,941467940,99072357,4981619110,2,107102402,225572737,14,3385664098,148264290,4751267173,13957703524,6158116709,8713041890,1982896291,2040817829,3431311589,959785252,399448357,3442116902,1559877989,571062694,2,138676353,207221379,18,1461421346,5827655013,6393697885,101143267167,9106290530,13888153443,15898666852,27539490662,4564752290,16009451490,6711674852,4694058981,2083342498,6657530019,10435340516,2565466341,10665392358,9891227942,1,618465409]
private theorem ok_36 : checkLeafNats true 21578 G_77 L_36 = true := by decide +kernel
private def L_37 : List Nat := [1000000,0,0,0,2,37362438561963912936454,149366301192945517757459,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,50688035,7,215616,64017,11584020,1536027,3264034,768037,8064038,18001,5,1088,3213,1954,1315,3877,149,1,95,1392098,7,91264,152017,48020,120034,56036,208037,72038,470086,7,34513,36885,18589,66787,7012,76005,13862,2304050,6,80192,256009,448020,576029,192031,384037,166,1,93,147,1,94,307205,7,13568,6409,12821,62424,115231,4834,24035,6067203,7,319296,320013,704020,153634,345635,537636,691238,2304006,7,67904,640009,64020,960029,192031,384035,384037,144010,6,5888,88009,16017,8020,24035,24037,384009,6,23936,160009,32013,24024,24034,24035,25344069,7,168768,4192013,2624021,768027,1632034,384037,4032038,25344017,7,2341056,5216013,1088020,1536027,96034,768037,1728038,1920049,7,71616,160013,256020,192024,576027,192031,96034,1152084,5,55744,128009,64021,384031,192037,20096100,7,1031104,1088021,4032024,6144027,256034,64037,640038,153612,5,5696,102409,12821,38429,38431,25344113,7,221376,2912013,2240020,6144027,3552034,3072037,576038,26,2139189248,4889567252,5622894616,6123135005,8577478686,1396482084,3269955621,608346722,4851032675,2286441060,9471079076,3724804941,4991296343,5301625762,6133658533,18300449702,243156068,10175559142,12489504285,5909632542,18207241759,1590851107,1229547238,6536349668,696682658,1844201894,2,11969728,100609473,43,1147136,5,1088,3213,1954,1315,3877,7,434163968,395234829,45098584,181078555,903332253,83229219,177818214,147456065,6,80192,256009,448020,576029,192031,384037,7,196994240,195527561,681976781,553470225,185863835,40280733,142196258,1286144130,7,1031104,1088021,4032024,6144027,256034,64037,640038,7,32295744,274115849,203160913,132652050,614114013,101602,60921188,24577027,3,3904,128009,64021,7,177500736,861178761,1141843658,98219598,488941655,307687005,23091173,24576260,3,3904,128009,64017,7,2334016,1408193929,3701834898,2289418973,101451811,42535268,880996133,24580101,3,3904,128009,64017,7,177524800,3337141833,361100941,1195846033,2890969819,1854814493,749037988,24576262,3,3904,128009,64013,7,32458944,893677385,988452429,697850322,642535191,967310557,235131298,24578055,3,3904,128009,64013,7,300950144,584594633,675385165,745081617,2403352475,226734562,614095460,24576072,3,3904,128009,64021,6,1033366921,219996120,344052699,303391837,323635557,98437926,24580105,3,3904,128009,64013,7,379639680,237576585,636363533,1493389262,847919000,971173403,11664482,89088258,7,91264,152017,48020,120034,56036,208037,72038,7,324046336,879563337,119398801,2220426203,540416547,327700516,112491302,122880129,7,71616,160013,256020,192024,576027,192031,96034,7,255463296,1356049,759231570,94683607,73770077,764447838,44450146,24578058,3,3904,128009,64021,5,200925632,412504585,201739345,381405787,177961060,8192139,3,1856,64009,64023,6,278834893,19327566,509538137,537888991,24033058,953125,8192268,3,1856,64009,64023,5,209357855,78875682,108119076,54145957,42018278,8716,1,91,7,128196352,703188169,656591250,252896472,519747675,161458525,87471844,8192077,3,1856,64009,64023,7,5257216,204147529,345774289,254111000,54932059,151862949,266111910,89088517,7,91264,152017,48020,120034,56036,208037,72038,5,217993801,426271576,168712541,160170469,223074598,8270,1,91,7,21114496,78862601,170210125,101899473,216171291,340499359,20417700,8335,1,91,4,369396370,477909463,3168221,81216095,122880519,7,71616,160013,256020,192024,576027,192031,96034,2,386616273,397789725,1622017088,7,2510784,992013,3136021,1536027,96034,768037,1728038,2,577604061,12656229,24577040,3,3904,128009,64017,7,377876288,927454541,330644177,1304200095,604370722,264479140,869533413,73728064,5,55744,128009,64021,384031,192037,7,5729088,694449481,333353933,70046353,8359704,190000735,76729253,1147401,5,1088,3213,1954,1315,3877,3,265470094,687577951,161253861,24578193,3,3904,128009,64021,4,279777792,923213,71042257,112837079,24576146,3,3904,128009,64021,5,227495949,295512407,1089454045,75615970,256631268,24576083,3,3904,128009,64017,6,465573641,495578200,253885282,462785700,686014565,230513062,24576148,3,3904,128009,64013,6,131481353,350332941,58228558,268495769,395398754,524416869,1622016149,7,221376,2912013,2240020,6144027,3552034,3072037,576038,7,137602510,38577691,263694175,229163234,35799140,336952869,212785190,1622016525,7,221376,2912013,2240020,6144027,3552034,3072037,576038,6,92900052,163447895,282937629,221866463,160563362,246324581,1622016270,7,221376,2912013,2240020,6144027,3552034,3072037,576038,3,159527122,71857949,399338079,2850816523,7,410048,960017,6848020,1344034,256036,10496037,1920038,5,326110605,815951447,711968479,35928418,63557157,2850816271,7,410048,960017,6848020,1344034,256036,10496037,1920038,3,65168657,337927517,43412196,2850816085,7,410048,960017,6848020,1344034,256036,10496037,1920038,7,142105802,41862926,338188761,93843483,7796130,201368037,549530534,1622018177,7,2341056,5216013,1088020,1536027,96034,768037,1728038,3,284746852,80657893,333740006,147456534,7,67904,640009,64020,960029,192031,384035,384037,1,98599519,9831433,5,4672,51209,6413,38425,19234,3,45328036,75654885,188087910,319489097,7,588224,2688009,64021,576025,384034,64036,512037,1,20369510,3244033025,7,215616,64017,11584020,1536027,3264034,768037,8064038,3,353486623,7987874,171827046,3244036354,7,4771392,6464017,4160020,3072027,192034,1536037,3456038,5,73723794,184129364,48083997,111191262,360927327,1622020352,7,2341056,5216013,1088020,1536027,96034,768037,1728038,1,96864421,12288,1,95,2,920223517,34475234,0,0,8,2610651746,6597026404,1109218850,9412867938,6895183845,743213348,250841382,61675878,0,7,22236901990,2711615012,22003459622,1536792418,11855087460,53288032223,9750100326,2,167412096,994144001,11,26254873190,7463884324,30660523869,10353625055,1135638501,1138997410,527546534,3106994470,3530000741,3885484390,9888410022,2,456631744,204921665,13,6701793890,2334429796,26627658341,4709491618,3633521810,5038576997,425448996,2853262886,7761348452,4516767714,930715813,119134565,2827491686,1,218344576,14,2819482210,26348446308,63885169254,60495352671,2930889570,13546390373,28063344164,21682020,40014432102,28371970015,30277777378,7409924069,2993440930,5834815717,2,471320320,1619987649,14,3893219942,3148518054,10722399141,770180578,11339879974,6462043749,27889235805,8724166626,12255520741,2551085221,107100452,2160200037,4873386342,1464396198,2,323722944,287864641,10,8897122916,192139877,1658086306,5775393702,565888095,623806303,10415900642,2398304418,9635252389,9832540517,2,676382720,1063131841,8,868041314,13417198181,8091526050,1643427364,4720318434,313542822,4898810214,1476917670,2,81226944,19101569,13,21060895330,15187698276,5075284581,29996921949,2286359652,8393413797,5547574820,1578747429,885045090,2651596644,13938837474,20945059,4023240998,2,511066048,569540289,8,2175546277,960550245,17605986277,502245539,1164777764,2975906086,4784179557,7645952422,2,459045120,479681537,7,13155320418,11107701348,10105492070,6065587748,1410549285,819562854,4271233446,0,12,2409824866,3119227492,4298850917,1356805477,1467160100,2649040421,10900502498,494323875,662681765,665053350,5961677158,7088519590,1,556444353,15,665850466,14573736548,2581136226,4093866914,3428930724,404616674,180536806,3384092196,10903123812,14864332646,42589566943,1413584866,7542355941,1661487266,3935603046,2,32815232,13531457,17,11337040479,4311384674,5589124196,188482724,3293746660,4003153381,16010266086,404305444,1135839074,4646348644,1316980581,11532167014,7457331170,3211655141,7083702246,606267557,1304353125,1,382214273,19,5019279970,3603767908,23275987557,3567198822,10012185437,4219994982,26595116178,7171691682,9926612131,17240491172,5733819938,32846251871,10398939106,18389854181,1296656358,70830308,1041291556,4807829861,10966972774,1,343492608]
private theorem ok_37 : checkLeafNats true 21578 G_78 L_37 = true := by decide +kernel
private def L_38 : List Nat := [1000000,0,0,120820,7,111334675762584097053743,91422946543030672088085,82369227001650671260941,129844829673951007910921,1809054891495467471935,68727451913637881826335,1819793277211068134602,24,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,1536035,6,8256,64017,64020,384029,384030,192034,1152081,6,55104,224013,64021,384027,96034,192036,149,1,95,2304098,6,123072,320017,64021,768027,192034,384036,198,2,89,93,768050,7,11584,224009,128020,384027,192029,96030,96036,166,1,93,147,1,94,32256005,7,1509952,1984021,4160029,10176031,1920034,1280035,1536037,11712003,7,621248,416017,832029,2880030,768034,928035,576036,1152006,6,33472,320009,64021,576029,384031,192036,51210,5,2624,32009,12829,6430,6436,1612809,6,106048,627209,102413,115234,76835,38437,383429,7,50901,68699,55838,42527,44002,28195,5476,64017,6,6016,8013,6427,9630,3231,1634,691249,7,26304,35213,102420,249627,57631,48034,19237,1152084,6,33472,320009,64021,576027,384031,192036,3840100,7,184512,64017,320021,384024,1152027,384029,192034,153612,5,5696,102409,12821,38429,38431,576113,6,6336,32013,160023,96027,96030,64034,1152114,6,576,64017,64020,192023,384027,192036,27,6390624285,3233804318,412254242,2363301925,5080621661,9487991397,1296224932,383320925,1109398431,283747234,1426621541,7362036884,529007778,658306327,55600414,9762198815,2813326821,1936504349,9977812511,5910484701,5606749919,11241186,3801786206,2482595684,4845914018,676837538,623581476,0,43,73728256,6,55104,224013,64021,384027,96034,192036,7,241080128,209222345,57684181,378092829,77502306,4638883,149002468,49152065,7,11584,224009,128020,384027,192029,96030,96036,7,99180608,41053517,77227665,10162071,376513688,612277662,45365407,245760130,7,184512,64017,320021,384024,1152027,384029,192034,7,58615936,245215241,139895576,371770141,135490655,17861347,73417957,24577027,3,3904,128009,64021,7,196940928,265143241,513087758,259980248,61516834,50763683,9378020,24576260,3,3904,128009,64017,5,82053065,1231474066,212872987,607779229,104705124,24580101,3,3904,128009,64017,7,85773312,1519695113,155719629,526497617,928989335,32347032,878138781,24576262,3,3904,128009,64013,5,368709133,145527186,1360840279,278386335,619403109,24578055,3,3904,128009,64013,7,371688576,217485777,977005783,457267032,567167005,227225822,234829092,24576072,3,3904,128009,64021,7,9710144,219279113,185468682,130266453,236475480,56774361,1390691,24580105,3,3904,128009,64013,7,178089280,616377481,813045197,350073806,1018245144,1127795995,135179677,147456258,6,123072,320017,64021,768027,192034,384036,7,218540544,207049545,308185674,17114257,1581531,77067103,165822756,44236929,7,26304,35213,102420,249627,57631,48034,19237,7,196354304,42133321,521561674,324001044,16096605,10338082,10893027,24578058,3,3904,128009,64021,5,167438656,186310665,174045144,597462173,62507490,8192139,3,1856,64009,64023,6,108826189,482099351,283642073,692620319,43976482,142234468,8192268,3,1856,64009,64023,5,93712927,17949922,19438947,61119908,108942053,8716,1,91,7,99990592,325761801,774416786,250963928,507361883,100832861,93084644,8192077,3,1856,64009,64023,7,32694656,258573386,120208151,267176856,269314841,546837021,50530660,147456517,6,123072,320017,64021,768027,192034,384036,3,155582857,204755594,764930781,8270,1,91,7,63253440,206993993,264002381,25610126,28307287,3932632,17220836,8335,1,91,4,9872138,599848983,50592984,341852509,44237319,7,26304,35213,102420,249627,57631,48034,19237,5,20077770,202832145,173244440,88228893,18117924,30721088,7,44608,64021,105627,12829,9634,22435,19236,2,295055135,61234725,24577040,3,3904,128009,64017,7,368606848,256409354,528609870,1029667538,553667735,538138715,281364644,73728064,6,33472,320009,64021,576027,384031,192036,7,16382144,339746313,59978445,380492174,307094423,132006232,744143005,73728521,6,55104,224013,64021,384027,96034,192036,2,918667534,7386277,24578193,3,3904,128009,64021,6,71613568,929868169,28712849,853939995,417856222,5273314,24576146,3,3904,128009,64021,3,13447188,577586333,56085796,24576083,3,3904,128009,64017,6,814420425,4594706,626949527,124085595,428607645,325030308,24576148,3,3904,128009,64013,6,92405705,47829005,53960014,269508951,95021465,102329314,36864149,6,6336,32013,160023,96027,96030,64034,6,271866201,40847323,127565213,449542623,93793698,23275108,36864525,6,6336,32013,160023,96027,96030,64034,6,5180693,713410519,178643288,980403229,60473634,232545380,36864270,6,6336,32013,160023,96027,96030,64034,3,154037527,547576095,38054626,73728523,6,576,64017,64020,192023,384027,192036,7,24465280,64933005,66938638,672800855,277655967,123880354,242176676,73728271,6,576,64017,64020,192023,384027,192036,1,204011229,73728085,6,576,64017,64020,192023,384027,192036,7,28360896,85507210,409168206,261009240,260336793,777609563,208992611,4098177,6,6016,8013,6427,9630,3231,1634,4,83398421,9259746,68136547,141976612,73728534,6,33472,320009,64021,576029,384031,192036,2,240188575,4059428,9831433,5,4672,51209,6413,38425,19234,4,72139861,123755165,175970,20306788,98305025,6,8256,64017,64020,384029,384030,192034,5,2629461,337003997,62611874,101259107,52697060,630788354,7,918976,1472017,1024027,896029,960030,256034,192036,2,403025117,516776927,2064384535,7,1509952,1984021,4160029,10176031,1920034,1280035,1536037,2,167287517,4226338,4100352,6,6016,8013,6427,9630,3231,1634,3,176389597,369941599,128180581,49152528,7,11584,224009,128020,384027,192029,96030,96036,3,84522637,561049887,10814436,0,0,6,4059595362,6296506980,2252813924,2045482850,907204581,3077802341,3,173019648,252590721,237387970,10,8916923042,1286931301,1294263650,5098964452,3613578725,3034666724,12585306079,5391488996,699762661,359372962,1,200179842,8,7051081060,74028642,7694411613,17287161695,31936235364,4346988708,433850660,2525170021,3,139515968,749100801,47631554,11,5327196770,3997438821,2647880997,1350591842,8899425765,2725762596,2513434340,3407058788,414193573,1727137762,701835237,3,215431040,209870721,575717186,6,1823917796,1841403748,1724508005,947283940,611039397,3159509285,6,12819392,93276483,456896641,377316676,404069125,607627398,8,1131226277,4561147236,8660739620,11839149796,12133070685,2458691426,2600896356,1410324325,3,190275713,911317442,552955462,10,28407739300,1226401250,1986373218,12054890084,5325223906,11596896228,5625481189,415885474,7505635621,3984824677,5,178203648,560006916,221362245,258242178,123317638,7,1248896345,8239130085,6120343129,254244580,9176815453,3361535970,5415122916,3,117580992,301922690,396585542,12,3610645090,660709989,2322584738,1571215197,1052497762,16360408932,493533156,10951243749,1598072996,1740003620,2454284581,116611429,3,70269828,129747077,1269220038,8,768148834,8432444772,2491610981,9523746725,2955655140,2280351717,388040866,438946085,5,290747648,289726532,54217541,616164354,44569478,8,2157249122,2072806943,8408974884,4033828707,6222301028,4848514917,1010370725,28571941,4,111054851,95624833,108223876,273090370,8,1406005858,3542545253,1547559842,1328276965,564561890,5979080676,7855605733,4020840741,4,53066691,158071748,113689413,61582722,14,1667433573,10250953893,575866146,1548199394,2817684965,12331841119,1488476002,15104083812,6642247586,13310236639,4718245858,1695004644,922290338,2916526373,3,315254209,91089413,229720710,13,2872500837,276964453,409269597,3776857572,3190789605,3186636516,41105827677,5197494114,1404655459,11096635236,379774821,1776138210,353044772,4,18109251,44307525,216206914,13080006,15,7423533663,6208299679,5133214621,2963141727,5845537957,6217155877,8295929316,10647352805,46821668703,6618609508,488589284,22632610,1034811556,1894131877,4446648613,2,182302592,505444418]
private theorem ok_38 : checkLeafNats true 21578 G_76 L_38 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ (11335 : ℚ) / 100000)
    (heA4 : ((edgesOf true).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf true).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf true).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask true Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (hG : ∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hExcl : True) :
    (21578 : ℚ) / 100000 ≤
      ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_2.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-1435, 3000, 2000, 2000, 1000, 0, -1000⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨2025, -1000, -1000, -3000, -4000, -2000, -2000⟩ G_51 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨130, 0, 1000, -2000, 1000, 0, -1000⟩ G_53 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_55 hG0 hG L_24 ok_24)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_56 hG0 hG L_25 ok_25))
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_54 hG0 hG L_26 ok_26))
    (fun _ hG0 hG => split_step ⟨840, -1000, 1000, -2000, -1000, -1000, -2000⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨2345, -1000, -2000, -4000, -4000, -2000, -1000⟩ G_57 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-2085, 3000, 3000, 2000, 0, 3000, 3000⟩ G_59 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-75, 1000, -2000, 2000, 0, -1000, 0⟩ G_61 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-2175, 3000, 3000, 1000, 3000, 2000, 2000⟩ G_63 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_27 ok_27)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_66 hG0 hG L_28 ok_28))
            (fun _ hG0 hG => split_step ⟨40, 1000, 0, 0, 0, -2000, 0⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_67 hG0 hG L_29 ok_29)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_68 hG0 hG L_30 ok_30)))
          (fun _ hG0 hG => split_step ⟨-480, 1000, 1000, 2000, 0, -2000, -1000⟩ G_62 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_69 hG0 hG L_31 ok_31)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_70 hG0 hG L_32 ok_32)))
        (fun _ hG0 hG => split_step ⟨75, 2000, -1000, -1000, 1000, -2000, 1000⟩ G_60 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-1835, 4000, 2000, 0, 1000, 4000, 2000⟩ G_71 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_33 ok_33)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_74 hG0 hG L_34 ok_34))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_72 hG0 hG L_35 ok_35)))
      (fun _ hG0 hG => split_step ⟨-2270, 4000, 2000, 2000, 3000, 1000, 2000⟩ G_58 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨710, -1000, 0, 1000, -2000, -3000, -1000⟩ G_75 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_77 hG0 hG L_36 ok_36)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_78 hG0 hG L_37 ok_37))
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_76 hG0 hG L_38 ok_38)))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro V _ G n₀ e₀ hTF hn23 he11335 hex
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'; by_contra hle; push Not at hle; exact hno ⟨V', hV', hle⟩
  have hn_pos : 0 < Fintype.card V := by omega
  dsimp only at hex
  obtain ⟨col, u, hu_col, hb_le, hC3_lo, hC3_hi, hCbig, ha_lo, ha_hi, hsym, hobj_lt, hExtra⟩ := hex
  exact Helpers.seven_cell_contradiction G hTF hn_pos hH he11335 col u hu_col hb_le
    hC3_lo hC3_hi hCbig ha_lo ha_hi hsym hobj_lt
    hExtra trivial
    Helpers.prove_subtree
