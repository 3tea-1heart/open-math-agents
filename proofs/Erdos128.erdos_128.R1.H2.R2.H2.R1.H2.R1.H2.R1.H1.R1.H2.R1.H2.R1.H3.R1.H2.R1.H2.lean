import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, -1000, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨1095, 1000, -2000, -2000, -1000, -3000, 0⟩, ⟨1880, -1000, -1000, -4000, -2000, -2000, -2000⟩, ⟨1445, -3000, -1000, -3000, -1000, 1000, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ 219 * N + 200 * c 0 - 400 * c 1 - 400 * c 2 - 200 * c 3 - 600 * a 0 ∧ 0 ≤ 47 * N - 25 * c 0 - 25 * c 1 - 100 * c 2 - 50 * c 3 - 50 * a 0 - 50 * a 1 ∧ 0 ≤ 289 * N - 600 * c 0 - 200 * c 1 - 600 * c 2 - 200 * c 3 + 200 * a 0))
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
      · rw [hhp_iff]; dsimp only; linarith only [hi4]
      · rw [hhp_iff]; dsimp only; linarith only [hi5]
      · rw [hhp_iff]; dsimp only; linarith only [hi6]
      · rw [hhp_iff]; dsimp only; linarith only [hi7]
      · rw [hhp_iff]; dsimp only; linarith only [hi8]
      · rw [hhp_iff]; dsimp only; linarith only [hi9]
      · rw [hhp_iff]; dsimp only; linarith only [hi10]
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (22 leaves) and Proof of `OMA.solution` -/

private def G_2 : List V7 := initFacets
private def G_29 : List V7 := G_2 ++ [⟨-220, 0, 2000, 0, -1000, 0, 0⟩]
private def G_30 : List V7 := G_2 ++ [negV7 ⟨-220, 0, 2000, 0, -1000, 0, 0⟩]
private def G_31 : List V7 := G_29 ++ [⟨-345, 0, 1000, 0, 2000, -1000, -1000⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨-345, 0, 1000, 0, 2000, -1000, -1000⟩]
private def G_33 : List V7 := G_31 ++ [⟨1205, 0, -1000, -2000, -2000, -3000, 0⟩]
private def G_34 : List V7 := G_31 ++ [negV7 ⟨1205, 0, -1000, -2000, -2000, -3000, 0⟩]
private def G_35 : List V7 := G_33 ++ [⟨10, 1000, 0, -1000, 0, 0, 0⟩]
private def G_36 : List V7 := G_33 ++ [negV7 ⟨10, 1000, 0, -1000, 0, 0, 0⟩]
private def G_37 : List V7 := G_34 ++ [⟨-345, 0, 1000, 2000, -1000, -1000, 0⟩]
private def G_38 : List V7 := G_34 ++ [negV7 ⟨-345, 0, 1000, 2000, -1000, -1000, 0⟩]
private def G_39 : List V7 := G_38 ++ [⟨-85, 2000, -1000, 0, 0, 0, -1000⟩]
private def G_40 : List V7 := G_38 ++ [negV7 ⟨-85, 2000, -1000, 0, 0, 0, -1000⟩]
private def G_41 : List V7 := G_32 ++ [⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_42 : List V7 := G_32 ++ [negV7 ⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_43 : List V7 := G_41 ++ [⟨-2185, 3000, 3000, 1000, 3000, 2000, 2000⟩]
private def G_44 : List V7 := G_41 ++ [negV7 ⟨-2185, 3000, 3000, 1000, 3000, 2000, 2000⟩]
private def G_45 : List V7 := G_43 ++ [⟨-90, 1000, 0, 0, 0, -1000, 0⟩]
private def G_46 : List V7 := G_43 ++ [negV7 ⟨-90, 1000, 0, 0, 0, -1000, 0⟩]
private def G_47 : List V7 := G_45 ++ [⟨2255, -2000, 0, -4000, -4000, -3000, -2000⟩]
private def G_48 : List V7 := G_45 ++ [negV7 ⟨2255, -2000, 0, -4000, -4000, -3000, -2000⟩]
private def G_49 : List V7 := G_46 ++ [⟨-240, 0, 1000, 2000, -1000, -2000, 0⟩]
private def G_50 : List V7 := G_46 ++ [negV7 ⟨-240, 0, 1000, 2000, -1000, -2000, 0⟩]
private def G_51 : List V7 := G_44 ++ [⟨2120, -1000, -2000, -4000, -3000, -2000, -1000⟩]
private def G_52 : List V7 := G_44 ++ [negV7 ⟨2120, -1000, -2000, -4000, -3000, -2000, -1000⟩]
private def G_53 : List V7 := G_51 ++ [⟨-380, 2000, 1000, 0, 0, -2000, 0⟩]
private def G_54 : List V7 := G_51 ++ [negV7 ⟨-380, 2000, 1000, 0, 0, -2000, 0⟩]
private def G_55 : List V7 := G_53 ++ [⟨180, 2000, -2000, -1000, -1000, 1000, 1000⟩]
private def G_56 : List V7 := G_53 ++ [negV7 ⟨180, 2000, -2000, -1000, -1000, 1000, 1000⟩]
private def G_57 : List V7 := G_54 ++ [⟨-1085, 2000, 1000, 2000, -1000, 1000, 2000⟩]
private def G_58 : List V7 := G_54 ++ [negV7 ⟨-1085, 2000, 1000, 2000, -1000, 1000, 2000⟩]
private def G_59 : List V7 := G_52 ++ [⟨-1095, 2000, 2000, 1000, -1000, 2000, 1000⟩]
private def G_60 : List V7 := G_52 ++ [negV7 ⟨-1095, 2000, 2000, 1000, -1000, 2000, 1000⟩]
private def G_61 : List V7 := G_60 ++ [⟨-85, 1000, 0, 0, 0, -1000, 0⟩]
private def G_62 : List V7 := G_60 ++ [negV7 ⟨-85, 1000, 0, 0, 0, -1000, 0⟩]
private def G_63 : List V7 := G_30 ++ [⟨-95, 1000, 0, 0, 0, -1000, 0⟩]
private def G_64 : List V7 := G_30 ++ [negV7 ⟨-95, 1000, 0, 0, 0, -1000, 0⟩]
private def G_65 : List V7 := G_63 ++ [⟨-1350, 1000, 2000, 1000, 3000, 1000, 0⟩]
private def G_66 : List V7 := G_63 ++ [negV7 ⟨-1350, 1000, 2000, 1000, 3000, 1000, 0⟩]
private def G_67 : List V7 := G_64 ++ [⟨-2205, 2000, 3000, 2000, 4000, 2000, 0⟩]
private def G_68 : List V7 := G_64 ++ [negV7 ⟨-2205, 2000, 3000, 2000, 4000, 2000, 0⟩]
private def G_69 : List V7 := G_68 ++ [⟨-635, 3000, 0, -1000, 0, 2000, 1000⟩]
private def G_70 : List V7 := G_68 ++ [negV7 ⟨-635, 3000, 0, -1000, 0, 2000, 1000⟩]

private def L_14 : List Nat := [1000000,0,0,0,4,59677112435019873217559,112254418905344641899676,126572321643759338046597,121239587938175172002890,21,384042,3,3904,128009,64017,2560076,7,54208,512009,384024,832025,64036,256037,640040,384025,3,3904,128009,64013,163,2,88,94,1920081,7,100032,320013,64017,128023,320024,832025,192038,12032021,7,19008,896013,960025,128034,1472036,1920038,1152039,1920098,6,100032,384017,128023,320024,832025,192038,198,2,89,93,691250,7,28224,25613,102417,102423,76830,51234,38438,166,1,93,147,1,94,1020805,7,52928,16013,51225,171236,20837,102438,24039,2304003,7,80832,128013,256017,384024,576025,768030,192036,1536006,7,54592,64017,320025,448029,64030,128034,128036,768010,7,30528,256009,32013,128017,128022,192025,32034,122889,7,5824,51209,20493,5137,30744,23065,7716,793669,6,9024,102424,307225,102436,38437,115238,9600049,6,489792,1600013,704017,1344024,384037,1344038,140884,7,8384,51225,6434,5155,7717,21798,17960,3174500,7,204736,1203224,832025,12836,153637,460838,793640,320012,6,19136,104009,24036,16037,8039,72040,25,2556882944,3009409037,2041446417,3269386264,987213861,4276125734,894046248,3484897894,11337769809,19687576407,4067296088,7182472280,5914539110,7294923880,7124214952,21737928152,5722514916,20816402022,32479077992,14197991336,5842868389,3432376488,2935834917,4516624741,11393485224,3,42849408,111176129,319043074,37,122880256,7,100032,320013,64017,128023,320024,832025,192038,7,271841152,126470994,708820568,135423261,230489316,336535398,73167784,44236865,7,28224,25613,102417,102423,76830,51234,38438,7,190439936,394820301,292576209,35610084,93985317,300191974,209244904,203161730,7,204736,1203224,832025,12836,153637,460838,793640,7,265422144,107704589,355534929,366994006,354193561,23742818,5475942,163841027,7,54208,512009,384024,832025,64036,256037,640040,7,424629184,1030910989,3036772951,999659544,135379235,646954276,428057701,24576260,3,3904,128009,64017,7,117818112,417733577,60450957,831738577,1130303319,269906274,158623013,24580101,3,3904,128009,64017,7,442718784,559003657,666587473,1843596887,253529826,67968611,126557992,24576262,3,3904,128009,64013,7,30571584,1379063693,1609252183,1714192152,292124441,215350949,78406376,24578055,3,3904,128009,64013,7,367672384,915610065,169808727,504085982,137050914,115681893,198697894,163840072,7,54208,512009,384024,832025,64036,256037,640040,7,121946816,354192269,205509975,1553407320,898386597,312567910,274443048,24580105,3,3904,128009,64013,7,496368704,907804493,312437649,1963178647,1212891032,543490969,141838373,122880258,6,100032,384017,128023,320024,832025,192038,7,213293504,211538829,113192601,905772381,37164386,72475814,30469224,614400129,6,489792,1600013,704017,1344024,384037,1344038,7,283842240,142932497,906428696,601849945,1429267550,65069476,67625384,163842058,7,54208,512009,384024,832025,64036,256037,640040,7,341638336,1247755793,246100759,201927320,2298061017,386104550,2492035304,8192139,3,1856,64009,64023,2,131627492,119658214,8192268,3,1856,64009,64023,3,107935448,348158750,69352676,1638924,7,448,3863,1304,2585,1317,3878,6440,7,5209536,601572237,897155473,1221617305,110636453,430332326,12562407,8192077,3,1856,64009,64023,5,298518553,18608222,78549796,163013606,161990568,122880517,6,100032,384017,128023,320024,832025,192038,3,883420952,553480793,713127656,1638478,7,448,3863,1304,2585,1317,3878,6440,5,121675736,55610787,30515044,241711334,130583336,1638543,7,448,3863,1304,2585,1317,3878,6440,4,50514513,38458200,158226278,159726568,40633408,7,67904,107544,243225,28196,20517,61478,158760,1,420690854,24577040,3,3904,128009,64017,7,304471104,183203017,536078861,359375959,780960600,126152985,953479582,9011264,7,8384,51225,6434,5155,7717,21798,17960,7,222744960,60121933,1553266642,1032376665,329584164,210415013,306457511,122880521,7,100032,320013,64017,128023,320024,832025,192038,5,1506658457,249578724,429955173,108147238,542219432,163840145,7,54208,512009,384024,832025,64036,256037,640040,7,6472384,29960273,352826711,1365289689,166493222,414122343,1058058088,24576082,3,3904,128009,64017,4,179543122,149750615,766023896,998603993,24576147,3,3904,128009,64013,5,127991821,5362322,317914649,245907365,126484135,61440148,7,4416,160013,32017,224023,320024,256025,96038,6,60098445,301320786,103151832,728352345,74408677,51280998,61440525,7,4416,160013,32017,224023,320024,256025,96038,7,19017152,815565329,875961497,160908830,59834852,657419430,405962984,61440270,7,4416,160013,32017,224023,320024,256025,96038,5,506209880,843545,183761189,93232998,399409576,885259,7,2257,4119,3865,1374,354,998,231,7,129368384,157689037,122789335,314052505,82068318,33540578,179914214,885007,7,2257,4119,3865,1374,354,998,231,5,286070360,333179225,150603173,120684070,317511656,884820,7,2257,4119,3865,1374,354,998,231,4,347602322,26588887,872259353,54485094,9011715,7,8384,51225,6434,5155,7717,21798,17960,2,39115236,99471270,24577033,5,3904,128009,64013,192024,192025,2,267516966,128755112,40634498,7,67904,107544,243225,28196,20517,61478,158760,4,26696164,150936934,39788007,28990632,770052096,7,19008,896013,960025,128034,1472036,1920038,1152039,1,455684120,0,0,9,1054086745,10743723620,33588524645,6254483047,31793415784,3915786533,561453350,1252362535,20366952872,2,1612014272,1143958275,12,2994505240,5366085209,7224591973,6471923302,6620128872,23328413606,745912614,2933909799,709785959,1762425254,1633425831,4587321832,2,62582530,1027404931,14,2382091110,3876779097,11767764504,29749216793,1286190629,33908942425,25982244456,6955984806,52371519400,3301579044,12718168360,8026573222,5795522983,5406095912,1,861009027,12,4259222374,16287388761,10806916569,58558137881,578147876,14633997861,5988398632,11229177433,84768482920,60922148,1104005414,5163366823,1,2675348291,11,3326588006,16008299686,22815348248,34938586649,2915595876,30567704168,17141229478,622807333,4280203558,2529773863,2272774566,2,729593090,566043267,9,32595760665,482182692,18339538470,21207496281,21026674277,3416643877,4751866150,421767527,16423479656,2,1415374016,502002435,14,10231100249,5822731815,42356082265,1521612388,27290289765,4494571110,2661644197,6385510310,6969092388,4036552997,1507895590,3810421031,21302548840,6628608422,1,34297282,11,20290573854,2979661348,14641268262,27235587673,14291654244,29144884837,52040787558,16197760615,2843814181,1883998565,16388286888,1,1955695872,12,4676482596,12606998054,33889527385,6027761252,37358597733,21631882854,5829318247,349157286,52365604,4850436390,14612359525,11642919271,2,35214016,131166210,17,26877195801,13853287973,43221411366,31988778585,1831188068,16543454821,11719652966,28859995752,1132394404,549001508,6930004325,4760029542,46160922984,10754599334,13173025192,21027304,3758029352,1,223265282,15,4365817381,882923046,912922151,32806049369,18389968484,13370013285,41545991782,10334971495,14219351656,1022343460,2619549990,3008436520,5517769061,2297268584,14416849448,0,15,78803322393,6757377572,1265296934,1907545639,10421339688,51901564505,6896166500,1057257061,6750639718,48353236584,2170419492,8170043686,915425576,8333240742,1203726760,0,19,2346488678,2065839204,17739982360,34672117273,5317293605,19104773721,3652671076,2516563557,22330316390,19331135080,5930354596,7356782504,1294702756,7483803942,908400936,6213777765,11874818470,2520324519,9288858152,0,15,3169477734,4998211108,11031717413,11100173863,38037550681,2912200292,37423634021,17112208998,19229890406,714655654,236783908,921024805,1749924197,3017058726,10508605864,2,484479808,280325314,18,1169036136,4488168548,28645762585,7521228324,6908364325,24275183142,14691690023,8344016473,8010397284,10131871334,62961342056,4018288934,4995770664,13896452453,18504677736,33520038,5414418856,12522162664,0]
private theorem ok_14 : checkLeafNats true 21578 G_35 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,0,4,75522975863721871860798,109630077551661380809807,78228941890596500456623,31034725179543312022624,21,384042,3,3904,128009,64017,1587276,7,25792,512010,473625,76835,38436,230437,25639,320025,6,7872,8009,8036,32037,56039,136040,1484835,7,2112,256017,89625,76830,140836,153638,332840,512081,7,33472,166425,51230,38437,76838,12839,115240,5478421,7,4032,473625,1177630,678436,512037,947238,588839,1920098,6,100032,384017,128023,320024,832025,192038,198,2,89,93,1920050,6,88128,256017,128023,256034,192038,384040,166,1,93,147,1,94,547845,7,28224,28185,25630,92196,23077,56358,12839,14848003,7,619712,1664017,2624025,3840030,1472036,256038,1792040,1536006,7,54592,64017,320025,448029,64030,128034,128036,2112010,7,88256,1024009,320017,480025,288030,96034,96036,320009,6,20736,104009,24036,16037,8039,88040,793669,6,9024,102424,307225,102436,38437,115238,2432049,7,149184,128017,192035,128037,448038,128039,1024040,3392084,7,180288,64010,512023,1472025,96034,448035,352038,992100,7,52032,496010,48024,144025,48036,80037,240038,1088012,6,61376,80009,288010,96036,112037,128039,25,1840898048,6857064458,3053953041,2298085399,3315970082,3924824101,11518529576,2152944231,23556186777,10516415140,21974639269,5485961894,1978819673,4090684517,3215484008,6638487012,12005725730,4712842852,4005886119,1860151589,7621990696,3387992422,12019829096,7116446120,3871349224,3,222573120,181860481,152399618,37,32768256,7,33472,166425,51230,38437,76838,12839,115240,7,342230272,182304010,157016733,77584932,196466789,13840998,94804519,122880065,6,88128,256017,128023,256034,192038,384040,7,165834176,758929097,205841809,305709410,100557923,208101156,773834344,63488130,7,52032,496010,48024,144025,48036,80037,240038,7,208648768,551995466,59521361,160670882,45211237,89614694,451260968,101581827,7,25792,512010,473625,76835,38436,230437,25639,7,515128896,1315240087,1341276377,320108388,830298597,234013287,330707176,24576260,3,3904,128009,64017,6,1068457809,1245940887,257067801,194472357,1313327143,1841675304,24580101,3,3904,128009,64017,7,343377024,74648777,2140897546,1533351319,2206493,793685922,1057504552,20480262,6,7872,8009,8036,32037,56039,136040,7,5212608,643310033,1483189150,347928803,1877839205,595248678,1226244648,20482055,6,7872,8009,8036,32037,56039,136040,7,301556288,5545933578,320960471,649650782,1251667426,834288358,5077394408,101580872,7,25792,512010,473625,76835,38436,230437,25639,7,184455104,1251781706,263131673,32041058,1021204069,323900134,19950248,20484105,6,7872,8009,8036,32037,56039,136040,7,539577984,300959817,360967575,826208741,647529190,245214759,527996008,122880258,6,100032,384017,128023,320024,832025,192038,7,231931712,498643721,442788810,573468957,378217438,145068386,95684644,155648129,7,149184,128017,192035,128037,448038,128039,1024040,7,248307200,1335509578,165017169,787387614,11295268,239628582,401929192,101582858,7,25792,512010,473625,76835,38436,230437,25639,7,101395968,2848211722,219546385,1728920151,1638963934,273993442,370702884,8192139,3,1856,64009,64023,6,35650521,34599454,91931236,311893862,23886951,200397416,8192268,3,1856,64009,64023,4,233098841,5214430,166121956,120401448,135168524,7,15168,384010,512023,384025,224035,32037,320038,7,71674368,186863689,1855042314,572260194,2670627,449505958,2095759656,8192077,3,1856,64009,64023,3,166407769,593506269,8370084,122880517,6,100032,384017,128023,320024,832025,192038,1,219417432,135168078,7,15168,384010,512023,384025,224035,32037,320038,6,66777489,203799704,300069733,278243750,427450151,659821864,135168143,7,15168,384010,512023,384025,224035,32037,320038,4,173461208,78705305,502659485,62392614,1458177088,7,2217024,7552010,8768025,1280035,1216036,768037,3584038,3,99431204,72570726,21734759,24577040,3,3904,128009,64017,7,405271488,307922698,2092546775,277333657,514739102,523724132,885559528,217088064,7,180288,64010,512023,1472025,96034,448035,352038,7,130229952,825141770,155966551,334473246,243347491,8403620,640102440,32768521,7,33472,166425,51230,38437,76838,12839,115240,6,883244697,88757923,114932644,250650661,168710694,25884775,101580945,7,25792,512010,473625,76835,38436,230437,25639,4,8329105,299205463,228000153,317626599,24576082,3,3904,128009,64017,6,1441893514,152989713,72324823,1294874904,1189604377,32421798,20480147,6,7872,8009,8036,32037,56039,136040,6,204461073,247793431,1482375833,277353893,114200743,684581736,1638548,7,576,3863,1304,2585,1317,3878,6440,4,683707225,154729764,239031782,3975591,1638925,7,576,3863,1304,2585,1317,3878,6440,6,813868362,521236945,690315545,87382557,43641762,596247910,1638670,7,576,3863,1304,2585,1317,3878,6440,3,158240408,79928356,153624998,10076683,7,24337,47319,41497,14430,5730,10022,1384,7,109915968,73309129,248043417,178018077,37347620,243045735,274716328,10076431,7,24337,47319,41497,14430,5730,10022,1384,5,755002841,43803107,47476324,14659429,430627494,10076244,7,24337,47319,41497,14430,5730,10022,1384,6,562071127,112873752,351375193,103737573,8604966,106097832,217088515,7,180288,64010,512023,1472025,96034,448035,352038,4,54639268,227480038,286064615,656268392,163841033,7,67008,512009,384024,832025,64036,256037,640040,2,391015833,217026726,262145089,7,392384,768017,320025,128029,128030,64036,256038,4,311754137,2569764,54687206,367244840,350621696,7,4032,473625,1177630,678436,512037,947238,588839,1,11955558,0,0,10,6063531558,9168565860,21937579621,15088248423,17791948712,1131124966,1628506405,2926045542,3163814375,16103807464,2,1248506179,399186242,17,75450271321,16348866148,4894762597,95386637926,20298581607,4703942566,2713491748,4193720613,17715521830,14771681575,25041078568,3343661415,29723646374,23308044711,21662046632,3395168743,5693413864,0,10,23962646041,2742593126,427800420,1655273319,14930524518,28123015528,3783420326,7358630311,16896354728,3426277863,2,429532481,420855682,11,12540945945,6037526117,3844564582,9722402407,5082827046,1799473447,16133003560,6307891623,33565534632,8784517607,34373417448,2,32327553,1240216066,14,27102975590,36945364583,110646597224,1257957668,16020625702,23808239911,68689336616,1405372773,7112993126,18373728678,44564474279,100859222440,10273180135,30061771240,3,272816065,32736771,128461698,9,9755186789,490202726,705415461,407517478,876390695,3156445543,3479357863,16173357480,11289397736,2,1695385795,562654978,17,2331518502,29265466969,7156565604,14949103205,11846379110,8426624615,35689281128,11523164006,3056625956,3018926373,9716861223,17328884008,1081878887,3059567014,18348210600,4720593383,7102200296,1,214861953,10,5293696548,12480566822,63950943833,11273209444,55425168997,21056144998,19000477287,717281510,2609285414,345496040,1,1539457091,11,2073248870,7043569252,22985815653,1140213350,24853993063,70374872680,1058978088,7140583783,2316151207,13911779752,4322851304,2,218025153,1795232259,14,1828156965,19249858137,6845888100,1345623653,7324915302,9250678375,18874980200,831912232,10194311525,2947479910,7555213734,1833605543,160913895,6425487912,2,45783745,575159234,11,27014280742,20394378791,62903166504,48348964441,9378682467,776656484,2577872485,28615947878,4215470437,1371036006,12502284711,1,95935489,11,15279129704,66711823897,10989798948,5385000485,1944905254,4658595367,48498435673,17978861155,1288562278,4269943142,13650606568,2,260065153,860038274,17,6992159396,12565001753,1677747748,11878811173,14491846237,6027224676,11116996200,2998859686,3621935398,2654865703,153991525,811977126,312744359,13575768488,1389472231,6187940328,41952836136,2,210451713,42465026,15,577942628,5630092836,750151207,16538306137,8524863076,9005573733,3606926950,15874348648,38508388,1934584102,1721637221,2040551782,4801399144,5560744,1991637479,2,310305603,21747714,14,1544639591,15593879065,4159710759,12990887513,7549527651,959780454,16856061800,1502869733,7640901928,9326360933,1505208678,2119362983,3997256104,3177380328,2,48425603,715754818]
private theorem ok_15 : checkLeafNats true 21578 G_36 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,0,3,116236417055256624546911,58623305081805856506973,124633015743842183332945,22,384042,3,3904,128009,64017,6400076,7,98496,2048010,1856025,128034,256035,192036,1024037,83225,6,1792,4830,8031,4834,11236,25640,6816035,7,14528,656017,1040018,1024030,448036,400038,672039,172881,7,11072,51225,16030,35231,16038,12839,22440,149,1,95,2432098,7,129472,384010,448017,832025,320038,128039,64040,198,2,89,93,6835250,7,323904,1024017,256025,793630,537634,857638,409640,166,1,93,147,1,94,235525,6,12096,7705,25631,33316,5157,15398,614403,7,25408,25617,102422,38425,204830,12836,51239,3072006,7,108864,128017,448025,512029,512034,320036,256039,2688010,7,118592,512009,384017,704022,576025,128034,192040,1024009,6,68928,96009,128022,128036,32039,224040,3507269,7,43968,1280025,204835,358436,166437,396838,307239,518417,7,51776,3225,92830,169631,6438,22439,60840,13873,7,832,3858,1060,165,3110,167,1448,4544084,7,248256,448010,1856025,288034,320035,256037,800038,2048100,7,112704,832010,384025,192035,128037,384038,192039,128012,6,6592,19209,25610,12834,12836,19237,26,2201800704,186564617,1826684945,2399449106,3075854373,596729895,756760616,21729428072,14751056548,515912793,11775960158,3117683807,1550865506,8684246120,8198956198,2738181288,6776112670,3548034661,2762082146,2738325667,706341028,4810897640,934463782,4841843046,705808806,1066363303,2,299863424,3060929,39,11059456,7,11072,51225,16030,35231,16038,12839,22440,7,313903808,235139914,266470233,393919075,217874213,149473766,228880167,437452865,7,323904,1024017,256025,793630,537634,857638,409640,7,157243968,4451409,1210221842,233630436,62276709,56038438,43975655,131072130,7,112704,832010,384025,192035,128037,384038,192039,7,220267200,433415901,43152548,177871269,25955174,50636327,33168616,409601027,7,98496,2048010,1856025,128034,256035,192036,1024037,7,517673856,345608266,265029848,1356073369,36072036,555824165,752516198,24576260,3,3904,128009,64017,7,77406016,282384842,738671825,407391906,274126115,347464806,926488936,24580101,3,3904,128009,64017,7,376932416,2574145482,362039377,226883225,608226146,548455654,556406568,5325062,6,1792,4830,8031,4834,11236,25640,7,78358144,1426601874,134361694,360309412,590618214,285793255,1361861416,5326855,6,1792,4830,8031,4834,11236,25640,7,463776704,1324773706,295223185,446272089,413928541,174564770,775952870,409600072,7,98496,2048010,1856025,128034,256035,192036,1024037,7,138028224,931272522,93865617,150679523,15299300,860361829,504187750,5328905,6,1792,4830,8031,4834,11236,25640,7,582895168,82579786,240859025,39815971,118133093,730351462,398656616,155648258,7,129472,384010,448017,832025,320038,128039,64040,7,224828928,881074057,23441105,232823769,828006813,531098142,62822434,884865,7,832,3858,1060,165,3110,167,1448,7,293064896,431510609,406387865,363490974,9106468,45150501,46525862,409602058,7,98496,2048010,1856025,128034,256035,192036,1024037,5,283114112,658518282,724778321,208782233,85156068,1228800139,7,557248,7744010,1280025,576034,1088037,2560038,4736040,4,53789790,7489314,113664996,276096934,1228800268,7,557248,7744010,1280025,576034,1088037,2560038,4736040,2,191844894,139281380,290816524,7,43456,1408010,640025,256034,32035,480037,1216038,7,106515456,54464849,517117278,742248546,39644902,740727399,467174312,1228800077,7,557248,7744010,1280025,576034,1088037,2560038,4736040,2,127846681,9714018,155648517,7,129472,384010,448017,832025,320038,128039,64040,1,599564696,290816078,7,43456,1408010,640025,256034,32035,480037,1216038,6,162715352,81731490,167923299,283668901,303725990,340627944,290816143,7,43456,1408010,640025,256034,32035,480037,1216038,4,22310609,304617501,173242466,288763751,24577040,3,3904,128009,64017,7,442690752,1043542169,1387622174,249346788,183185254,373213479,693247848,290816064,7,248256,448010,1856025,288034,320035,256037,800038,7,164153216,43956105,537665106,244086878,14518242,208561252,23120616,11059721,7,11072,51225,16030,35231,16038,12839,22440,5,1241742681,198087139,20767716,365371877,139653030,409602193,7,98496,2048010,1856025,128034,256035,192036,1024037,5,4043776,263379082,635768409,243340770,60619366,409600146,7,98496,2048010,1856025,128034,256035,192036,1024037,4,120619106,436728805,19018214,222828072,131072522,7,112704,832010,384025,192035,128037,384038,192039,1,146291367,24576083,3,3904,128009,64017,5,1295453386,6432664,610762649,356468711,159101864,5324948,6,1792,4830,8031,4834,11236,25640,6,621857433,266641252,431353829,238488998,34855,340461992,33177749,7,14656,44825,3230,41631,89638,54439,73640,5,734436505,126922340,327883878,26440231,89969960,33178125,7,14656,44825,3230,41631,89638,54439,73640,6,595759050,539684753,48436189,343526242,399173862,541779879,33177870,7,14656,44825,3230,41631,89638,54439,73640,2,137842270,128576932,708608523,7,65856,352010,2304017,4640025,544034,2368038,992040,7,111748672,617249433,202817950,165434274,128914340,146150693,390253030,708608271,7,65856,352010,2304017,4640025,544034,2368038,992040,4,359518104,582258137,68643107,96922854,708608085,7,65856,352010,2304017,4640025,544034,2368038,992040,6,385581322,627610585,88329698,141698085,280833702,223974760,290816515,7,248256,448010,1856025,288034,320035,256037,800038,5,39982366,219731871,254341156,62378982,326551080,98305033,7,45632,288009,384025,128036,64037,160039,224040,3,1206373017,149884835,111424486,737281089,7,1116608,1776017,272030,656034,128036,432038,848039,1,289369049,183502978,7,287552,576010,1305625,448035,25637,281638,243239,2,31156834,1073384,12288,1,95,1,23406499,0,0,11,27692140121,28257756771,10719905381,18682009192,1147926692,93825254,1997863143,830392614,3010042278,4910606824,1686465064,3,238309504,1371285697,306201538,13,54180533849,22126376547,29963486822,2432022438,19670513638,1952012452,7811942566,684792035,9373321444,614123752,12369672486,5906655528,19585522088,2,1151335040,315016898,11,4509693543,20761868195,1027860392,1367558307,2402896038,2215749862,6684604838,28657510824,2283452903,841365992,8018364968,1,246739330,13,1246700633,52943177309,6766290530,7552743016,34835953574,21881866152,515184806,4263864548,1487649062,4798126376,4961220967,1353546150,5432850984,1,1012400320,16,19025421923,212330086,24562034280,3622647715,40616425446,1911412900,2363099302,11792963812,3089950950,13594233064,10597206310,5319014696,272906599,781355368,21144844712,3228809703,2,2234803968,199964354,11,1305134691,17903318630,6242760295,3286124711,7339493544,4895750376,1447086374,7596902696,3342461286,4623288742,3006355880,3,267225152,48494721,998232002,14,52202284633,8367621731,30331545188,21772949093,16365200998,14930663270,50817192,15189170404,287230184,1954416932,2016991525,5518133670,5041854887,6444411367,1,18013953,13,140927645273,41399076451,58965231205,24550422118,21111924328,1547413670,3617601766,727173351,1827600677,4477286694,92023079,1014942056,698546664,1,935562433,11,1713116761,23209567844,61114295912,4677286052,1447397543,1775945955,2508667108,35977087208,4426004772,254560678,722839975,1,207683010,14,154859046,12728477224,50778125913,27159578211,687286180,514951079,1626577059,2626054371,987101414,755353892,237889958,2917292456,2605992423,483752488,1,907120961,13,1849016998,39450228313,6818387555,7378024037,25476290150,8981935974,1210132647,6517700838,1648720103,2958952742,2362968359,7853611496,4021819944,1,839964289,14,4752708708,27901384217,7061968422,1396967015,1723807592,8625981348,2832705700,10100369576,3842124006,4322375911,3627858152,3295230247,4451486118,1670834599,0,16,550622308,2034140771,10995701348,8708040294,6441231975,1641428900,11509471142,6113904804,2696857766,765585640,2117654823,7302609255,159545766,1886828968,6386833895,6106778152,0,14,33086613081,12962559588,23671912037,5420807782,4960990823,14134933096,4054730598,6014773159,1264081128,1000266023,1786054952,155466150,1216555431,10099173928,1,1061246721,18,26161820313,6574736035,1227383462,435221604,35029767705,2377279011,10025690662,33000330841,13069592163,12228216422,851912550,9201596324,3962448101,9219889447,3006921000,2559900070,9619343848,7230589480,2,104493888,951292865]
private theorem ok_16 : checkLeafNats true 21578 G_37 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,0,0,21,25642,7,256,6409,6418,3222,1624,1639,4841,102476,5,2112,38425,12836,25637,25641,384025,3,3904,128009,64013,1760035,7,5952,816018,96030,48038,240039,240040,16041,27264081,7,1585728,4416013,9152025,832037,2624038,2240039,2048041,149,1,95,12416098,7,809152,384013,1728025,896030,192038,2240039,3264041,10368070,7,86464,128022,3200025,320030,192039,1728040,1216041,640050,5,33216,128018,128030,64038,128041,9856038,7,16704,1952018,960024,288035,320038,1888040,1120041,147,1,94,235525,6,12096,7705,25631,33316,5157,15398,1728003,6,71488,416022,32025,608030,192039,64041,1664006,7,68288,256022,64025,128030,64034,256040,128041,2944010,7,132672,576009,896018,832022,704025,64039,512041,1056009,6,58048,512009,112013,48022,48036,96039,199749,7,2624,61465,20516,17957,23078,10279,10280,742449,6,40896,76813,140818,115224,12837,115238,390484,7,21952,134425,35234,57637,60838,32040,12841,1228900,7,78912,179225,300837,140838,121639,211240,217641,4608012,7,258112,1408009,704025,512035,320036,256037,384041,28,3950063616,8637800466,2041188382,2100555812,4361568294,1799110695,8408760361,11179090770,6424810342,2220258152,6057809318,2920187426,4211119651,2011629093,6344910439,19145573992,224204966,255604904,617883943,2761353513,6873086309,8334010728,7981775209,1767848359,10112371112,3791665577,1940810281,4669180521,0,38,1744896256,7,1585728,4416013,9152025,832037,2624038,2240039,2048041,7,393496320,487730520,127084958,263788450,230297380,148454502,215999656,40960065,5,33216,128018,128030,64038,128041,7,212088064,267733074,1003446936,1240378142,82720291,92293926,184223785,78643330,7,78912,179225,300837,140838,121639,211240,217641,7,240876800,777299858,57798498,326593444,126390886,85661352,979529769,6554627,5,2112,38425,12836,25637,25641,7,431137728,1934330841,789287973,527494694,45075111,14971048,1052695913,1638660,7,256,6409,6418,3222,1624,1639,4841,7,155480320,829035785,287869645,800702232,1900019550,170276323,1619834473,1642501,7,256,6409,6418,3222,1624,1639,4841,7,599517248,215564818,336158040,44147683,47247589,358016102,1685365609,24576262,3,3904,128009,64013,7,77897408,177155405,2839553234,480662937,794880101,998684966,383724007,24578055,3,3904,128009,64013,7,578616256,1314592914,559150233,1045535774,329420838,720488743,1447402665,6553672,5,2112,38425,12836,25637,25641,6,591109337,1576244581,190171942,267902375,769683432,1378324393,24580105,3,3904,128009,64013,7,633662528,1561199245,76305817,803238821,1098502630,655380135,1622594025,794624258,7,809152,384013,1728025,896030,192038,2240039,3264041,7,366010816,163758809,188526110,133384482,257677988,97298982,75966312,47513729,6,40896,76813,140818,115224,12837,115238,7,371474496,198635017,858678866,645837790,53546087,294588968,410999977,6555658,5,2112,38425,12836,25637,25641,7,617261824,1607514258,605051289,417868446,355314150,208093031,874176169,174489739,7,55104,576013,620825,800037,6438,371239,1235241,2,40222886,126887784,174489868,7,55104,576013,620825,800037,6438,371239,1235241,4,68142814,16174564,129509414,112199015,249856524,7,68928,716825,57634,697637,844838,300840,588841,7,42935872,366702413,537112850,258642777,161264990,52556386,293877222,174489677,7,55104,576013,620825,800037,6438,371239,1235241,1,373478504,794624517,7,809152,384013,1728025,896030,192038,2240039,3264041,3,301086823,302973352,550157929,249856078,7,68928,716825,57634,697637,844838,300840,588841,7,31709312,269564813,327944472,106358692,36906150,136221415,285969769,249856143,7,68928,716825,57634,697637,844838,300840,588841,2,45057126,29276135,1639440,7,256,6409,6418,3222,1624,1639,4841,7,409012224,1322444237,259565977,440226661,136509350,736396199,948754025,24985664,7,21952,134425,35234,57637,60838,32040,12841,7,199396672,419847629,1335493720,293047714,26959140,161870758,29097319,1744896521,7,1585728,4416013,9152025,832037,2624038,2240039,2048041,5,1757963801,61278883,682292581,145571558,489072488,6553745,5,2112,38425,12836,25637,25641,7,245751040,42525965,337387154,154551714,406796197,119997670,322049832,78643722,7,78912,179225,300837,140838,121639,211240,217641,3,229751911,182422824,468658025,1638482,7,256,6409,6418,3222,1624,1639,4841,5,360672585,869327961,603555749,633835943,1060720617,24576147,3,3904,128009,64013,3,416024018,915926745,584717605,116326548,7,27584,320013,294425,192037,256038,307239,332841,4,309634329,187338919,129747432,138076969,116326925,7,27584,320013,294425,192037,256038,307239,332841,5,172182878,474798758,366567335,245735400,645774505,116326670,7,27584,320013,294425,192037,256038,307239,332841,2,157798750,99925350,794624523,7,104384,2048013,3008025,640030,1024038,1600039,4992041,7,40327424,797571149,988207577,152609951,220795428,204146853,117750054,794624271,7,104384,2048013,3008025,640030,1024038,1600039,4992041,3,254300505,161592550,925164585,794624084,7,104384,2048013,3008025,640030,1024038,1600039,4992041,6,1001131865,437909989,293147174,123185511,326224232,31025577,24986115,7,21952,134425,35234,57637,60838,32040,12841,2,294825182,97841830,167117833,7,54592,1049609,179213,652825,38436,153637,384039,1,284432665,450561089,7,702272,2176018,256030,128038,640039,640040,1216041,3,345223129,80124903,73048744,47188098,7,78144,240665,131877,48678,14119,134440,64041,1,164702950,12288,1,95,2,193432296,7911593,0,0,15,27110221401,31942043235,18648868453,7521158761,5488822183,964221095,495352102,2122688807,27234216293,46732396904,9549175145,8309606888,11725085224,18924575273,5548677737,0,17,791368550,13979817561,4593501797,26973255270,13955200615,16144127592,6066689641,9452230566,5097375718,4956453159,654080357,14561769894,4275427815,671001064,27827816937,24672520745,39518481001,0,15,3356362329,16665880167,25697678953,4238669734,7838431528,26119301417,164665701,5281761639,11739703718,8796269031,12242024936,1459202537,55241256,24818596393,17013365353,0,12,2056590947,6017123941,20108113510,29347898985,9982740454,826693863,1610103078,3704985895,3421256039,19276544361,3468372390,2195896872,0,15,18777473894,36327966302,2888181347,12906997348,4073584230,27486164894,39290390438,10498148264,6459296038,4085672232,14109743401,18582489449,7440607719,39043054057,58647382633,0,9,27902727781,6038242921,2484050149,9891363173,10846824809,2111601128,26741242345,156400169,31399549545,0,13,70820669017,36505237093,4273682022,619976935,3801491688,9233447269,4864592230,6668593512,5827381670,8296872423,15821429225,304761385,18670713449,0,14,28198552743,102707492441,26971637347,52654224997,14290245222,5922039719,330836262,5254949159,10567948645,7913814376,301337000,4640455145,6656555560,238770793,0,14,6379115366,15934924377,7552292452,18020574821,19812959846,2362107815,6172711208,14524807465,6472112485,117799334,2446371303,14873213416,24373352937,35300985449,0,15,48318748249,5278631523,17019360869,6542497382,1372157544,3818444702,6336681895,6715881705,1984706855,28513278309,3089385830,15027853672,8804268454,4923427303,2714843753,0,15,22006322777,14353319525,25967883878,8031483495,47343339112,1046083751,6147360998,1769593064,960477478,8495036713,1302677861,4251412838,15203080552,17212860968,1922198121,0,18,8660203107,11654616677,1520526950,15554393703,31504324200,22570477161,766080934,5043611622,10972182759,17471400168,1684805926,807692583,6704814377,403302759,10161154408,33990117737,4087118246,16799312489,0,20,2344211302,5337089635,5639308902,15265441383,16359990888,12919563881,31257610142,6010419174,1144895720,4709222694,4442364200,12089383209,217217382,4191988071,5170231656,395127145,517446054,6246746599,25389410793,41184168553,0,18,56155137625,19072263781,7860270694,4552496743,3563976296,3273217950,5465044902,360073383,3764201704,4794001702,5733206373,248920423,2760845672,2725656998,6086543784,458922473,1482525225,6348307049,0,20,5270127463,15575139929,22780888677,9913738854,4618528359,27039815272,14332032617,47544952734,11504060327,1618036712,4347439398,1250855207,212150568,11811801445,7421376870,6734690664,4491315561,2567723430,10335926696,994351591,0]
private theorem ok_17 : checkLeafNats true 21578 G_39 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,0,2,83480223235834712349773,30395685446151556224001,21,384042,3,3904,128009,64017,6400076,7,98496,2048010,1856025,128034,256035,192036,1024037,384025,3,3904,128009,64013,232227,7,9805,38225,29022,12708,11366,19047,9897,1136081,7,66112,144013,120023,320025,8030,72038,64039,3200021,7,12288,56013,344034,96035,176036,384038,576041,4672098,7,240192,64010,768017,1120023,1152025,288039,256040,5952070,7,7104,384010,352017,416023,2016025,160034,1056040,691250,7,28224,25613,102417,102423,76830,51234,38438,166,1,93,147,1,94,58885,6,3264,2595,3876,2598,3880,7721,614403,7,25408,25617,102422,38425,204830,12836,51239,704006,7,28096,32017,80022,48025,16030,48034,112040,768010,7,30528,256009,32013,128017,128022,192025,32034,192009,4,11968,80009,16017,48041,199749,7,2624,61465,20516,17957,23078,10279,10280,16256049,7,820672,2560013,1664017,448035,1152037,2240038,896039,342484,7,18304,32023,105625,33634,48037,40038,35240,217700,6,11328,32010,76823,35237,9639,48040,128012,6,6592,19209,25610,12834,12836,19237,28,2988687360,1899503629,6185623569,7851700247,833470498,4388483109,2389622822,26698388306,19191948120,990610280,2319775208,4822607385,1595852325,5352089127,2730317414,4185036392,19145758313,3462772902,1356003497,1004595431,1343650149,1429248358,484968808,5324499305,991848870,1183738280,8466971049,4734659113,0,38,72704256,7,66112,144013,120023,320025,8030,72038,64039,7,395990976,168673418,786516760,160060387,22570917,87127590,196129576,44236865,7,28224,25613,102417,102423,76830,51234,38438,7,145212800,527506573,988275857,76309794,484969189,120829606,123228072,13926530,6,11328,32010,76823,35237,9639,48040,7,235649920,207044561,274060184,156134169,43916706,32527332,28619302,409601027,7,98496,2048010,1856025,128034,256035,192036,1024037,7,12189143306,3907805261,547744017,1835815577,59824101,1790586854,379071529,24576260,3,3904,128009,64017,6,38871232,715059849,560344017,1528332562,891824471,455167394,24580101,3,3904,128009,64017,7,352000448,498142858,1187695313,1697850647,734573218,726603877,208560680,24576262,3,3904,128009,64013,7,71908800,2641582738,2153833815,56670370,438277733,380868006,1081399145,24578055,3,3904,128009,64013,7,2741061517,1155040913,296374359,11723955864,6121684889,2984669602,16380901,409600072,7,98496,2048010,1856025,128034,256035,192036,1024037,7,252102784,387372170,1483315223,195151650,744343269,549972840,64190953,24580105,3,3904,128009,64013,7,452980288,290752657,2141366743,1294921240,4166506398,2091867045,329182118,299008258,7,240192,64010,768017,1120023,1152025,288039,256040,7,315847040,151213450,319693521,252738210,169239588,259506085,1744230,1040384129,7,820672,2560013,1664017,448035,1152037,2240038,896039,7,325402624,314205517,628200849,560599641,261878374,85561960,69005929,409602058,7,98496,2048010,1856025,128034,256035,192036,1024037,7,209062400,816647625,620597330,530299927,1020842840,548229282,332047207,8192139,3,1856,64009,64023,3,43468899,208002662,245991337,8192268,3,1856,64009,64023,5,365754073,226040478,24831975,148104744,28714537,17531404,7,1344,117783,5145,14114,39717,10278,47400,7,100601088,952071690,1394357202,276936409,171480354,206522853,340569254,8192077,3,1856,64009,64023,5,107202378,63895505,170558434,257518759,198774312,299008517,7,240192,64010,768017,1120023,1152025,288039,256040,3,112585226,414514328,73325864,17530958,7,1344,117783,5145,14114,39717,10278,47400,5,4293265,253066962,65792984,147634598,44657895,17531023,7,1344,117783,5145,14114,39717,10278,47400,2,34054434,30398245,24577040,3,3904,128009,64017,7,424066496,906911949,954633681,1568474073,693970853,749926246,339639465,21913664,7,18304,32023,105625,33634,48037,40038,35240,7,186111872,903261522,35922329,200761762,195375013,318762726,297116649,72704521,7,66112,144013,120023,320025,8030,72038,64039,6,2132683801,367630435,574354277,185116838,209339688,9695785,409600145,7,98496,2048010,1856025,128034,256035,192036,1024037,4,400474073,219735010,585660069,85088294,13926922,6,11328,32010,76823,35237,9639,48040,2,104662375,48717160,24576082,3,3904,128009,64017,5,1437525642,69662865,1183352855,657344345,380836903,24576147,3,3904,128009,64013,3,23802834,458157401,401106597,1236992148,7,296768,1856013,4992023,576025,448037,1152038,2048039,3,535070553,22547431,57322344,1236992525,7,296768,1856013,4992023,576025,448037,1152038,2048039,6,101422922,356912209,154341154,473651430,241753703,40821864,1236992270,7,296768,1856013,4992023,576025,448037,1152038,2048039,2,295812454,149066984,434699,7,1105,466,1751,2201,350,290,678,7,82632448,277341081,370825310,133715170,264255397,231591334,61163689,434447,7,1105,466,1751,2201,350,290,678,4,92562649,454135590,13461031,44237480,434260,7,1105,466,1751,2201,350,290,678,6,331017930,1458711065,50056548,106992165,68423335,91171432,21914115,7,18304,32023,105625,33634,48037,40038,35240,3,141891362,151364070,549515689,90113033,7,32576,576009,64013,320025,64037,192039,64041,2,193068441,21622376,237569089,7,362688,576017,128030,128034,128038,192039,64040,3,500339097,126482536,147585385,655362178,7,1020992,576010,1920023,2560025,64034,1472037,2176040,4,178563858,112583842,336256742,28309993,204804096,7,12288,56013,344034,96035,176036,384038,576041,5,36813841,166458840,49095075,30364582,32222120,0,0,11,72814659161,39021000291,17526699621,12336768614,412510373,3451480233,2117265637,1718704550,5283989927,64600488,228170216,2,460454336,146896897,14,29844850265,13391070819,20935399014,9817855910,3711375522,5272279203,13425842342,26450872489,1280112869,1138403561,14323804520,5809895846,21231765929,32374192745,1,319383169,14,1712849766,35189413465,4567758437,6718600806,18108814951,3400583330,5435406502,1462720681,1203353833,5611649382,5117516198,1533491687,834685416,1068685864,2,310620736,476822849,14,9755923625,3639232098,673678947,10745050726,2165159846,11444873129,204581030,2075650217,4121061607,3426720103,1914788262,7727294889,1387534888,2037398121,2,248113280,114630721,15,8640238438,45963293862,15620814435,26261718633,3526002598,7601559714,604539045,6840289446,41254119593,2093107557,1623923110,31025674665,1706957288,3824351785,58842905193,2,100098560,142247681,6,5157492262,37556450917,340412581,9109543141,1120176551,3398523304,1,1002609601,12,70867301977,7856637539,29363357285,19573093993,1131755682,1568589990,157022376,10339391721,4947167654,7475198375,2542873128,7494658665,2,667063424,320342721,13,2922517094,73308128857,2442909282,15465543267,43928884837,4303898214,4004251241,1876986023,1313736935,16180705637,2872797607,8519338408,7136053801,0,14,20330702425,9682609763,5017101925,9065162342,15260472937,4408780710,1739913381,3378682022,4066629801,724928806,3457001829,7955888553,805583401,10153745001,1,937263681,15,31960208038,49159345753,17386145379,35733923429,6889584230,9012450921,778766498,3485350054,6342113509,14258362725,7382522214,4520155496,22567672230,4969847273,1536055849,1,140920640,9,31638182,2575857241,6071838307,21885314662,25205356136,5410011366,3258575080,1655523686,5621877288,1,19287744,16,4499711081,6044575257,6343898665,23317988965,6822635111,12539717224,2569042087,1238767847,767838502,9440741734,200399207,3813951911,11548514728,6049167849,4257503784,6025816617,0,13,789206118,10939040937,3070338585,4516779619,16835376743,3251234408,8980535206,1088526498,358787238,1586559144,6011988327,2762967463,832903592,2,212499968,248734273,13,7108875814,54131533401,3340580450,42336216677,13375661670,12318590569,3332659367,816728295,2900076901,4222441830,18128636265,2863987110,8277756328,2,241069376,223771841,21,2738905702,72061354649,879973481,1238725800,6905910441,8112526824,4562101801,10878977625,11612325474,25495893605,20242523750,11143624296,1590929575,2905053352,244472038,747153639,202471718,5234862437,4845803878,6844750248,3500988905,1,477067456]
private theorem ok_18 : checkLeafNats true 21578 G_40 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,0,6,62919233377563278525480,117507993113466264970361,22045470534379619906583,119024281448579478352983,127299600701922882929720,33858023992637816112263,21,307203,6,9408,25617,51220,115225,38436,51239,13248005,7,599616,992013,576024,480035,1824036,1472039,768040,972806,7,30016,128017,140825,128034,140836,102439,51240,23808009,7,1443904,3968013,6400024,1344025,448036,1408037,3712038,3993610,7,244416,243217,166420,230425,115234,768038,153641,384017,3,36672,64013,64039,1808068,7,193408,16017,48025,40034,120036,72038,392040,384034,3,36672,64017,64039,166,1,93,2375756,7,68032,40984,23076,102437,460838,489000,105002,198,2,89,93,8064042,6,116544,1472017,128020,768037,768038,384041,147,1,94,8064025,6,122304,1216013,256020,768037,768038,384041,832012,7,56256,25624,57635,6436,128038,64040,57642,144098,7,6528,24017,16020,24024,48025,8039,24040,2304050,6,81984,192017,448020,192034,128039,384040,163,2,88,94,149,1,95,144081,7,6528,24013,16020,24024,48025,8039,24040,2816069,7,11328,256013,512024,576025,320036,256039,384040,24,234250240,2940297233,1554858004,348966947,76070948,4032847909,240709670,1564656465,2181903462,8604550290,1571628194,2947241253,6053230047,1500427750,10683012639,1177720354,6568310309,8084367593,1359259941,1789876518,3212335401,2927397222,992565610,2464885160,4,10371776,24921665,36194434,68002819,37,172032256,7,56256,64017,64020,1344023,384037,384038,192041,2,598867102,90190820,20480512,5,2112,32020,48023,32035,80040,7,70660928,1749148882,647602455,73445336,360027609,50430501,798961191,172032129,7,56256,64017,64020,1344023,384037,384038,192041,5,4119053,179225567,143214564,95215397,99517288,17498625,7,39057,78679,39193,58398,290,19432,18857,7,165472256,132900946,185407127,226795032,363651545,278376549,380664359,172032066,7,56256,64017,64020,1344023,384037,384038,192041,4,63096409,546779229,23448742,66908328,393730,7,1037,148,1879,2072,1049,935,232,7,95943616,227163473,230698007,190435230,146004262,366103720,58724777,20480131,5,2112,32020,48023,32035,80040,2,22508446,274720745,17498371,7,39057,78679,39193,58398,290,19432,18857,4,9398353,105442713,227075048,499282665,20480068,5,2112,32020,48023,32035,80040,5,292747608,119044575,59801252,192594728,70312298,393476,7,1037,148,1879,2072,1049,935,232,5,112197261,264661720,145358887,262079848,22428970,152045701,7,68032,40984,23076,102437,460838,489000,105002,7,39656448,28238673,104598243,331096613,14312102,220247400,509633833,516098182,6,122304,1216013,256020,768037,768038,384041,4,22298957,472964825,76941221,31842729,516100359,6,122304,1216013,256020,768037,768038,384041,6,242884045,380138452,539448471,723713240,232402713,752728357,1639496,6,3008,7703,2584,5145,2597,5158,4,268287065,66189028,20749734,188045096,516097094,6,116544,1472017,128020,768037,768038,384041,4,1502464856,783393305,217927334,79424617,516100357,6,116544,1472017,128020,768037,768038,384041,7,51011584,105366033,294773015,713047256,379593830,729205543,1840392873,245760137,7,141504,640013,704020,960024,192035,128039,768040,7,198261952,185366861,76287441,601952792,415202270,2003108,206333478,147456073,6,81984,192017,448020,192034,128039,384040,7,123481600,133138001,117393876,23664665,158454950,421154023,34573865,245760522,7,141504,640013,704020,960024,192035,128039,768040,1,27730025,9216267,7,6528,24013,16020,24024,48025,8039,24040,7,169976256,165903629,563144728,99593891,22266724,6641189,85854822,245760524,6,241344,64020,960024,192035,128039,768040,5,322871768,268998557,196852070,29864040,344650217,1229068,6,1344,8983,5144,665,1957,3878,3,327887000,167288806,119559144,9216269,7,6528,24017,16020,24024,48025,8039,24040,7,151909632,70545105,96637336,336620894,80010404,50735589,164008230,245760141,6,241344,64020,960024,192035,128039,768040,7,184346624,155593681,388694429,53208037,22264039,174789673,35898026,393358,7,1037,148,1879,2072,1049,935,232,4,113559249,250079191,67038104,186981150,17498190,7,39057,78679,39193,58398,290,19432,18857,4,101805581,156037906,353016921,41181598,152045580,7,68032,40984,23076,102437,460838,489000,105002,7,221001216,282317265,823940055,545877336,512378585,1162860766,80959590,516096271,6,122304,1216013,256020,768037,768038,384041,3,287696525,87846233,59667429,152043600,7,68032,40984,23076,102437,460838,489000,105002,7,33398016,155378840,624392285,507128293,71815334,99515240,187722729,152044561,7,68032,40984,23076,102437,460838,489000,105002,7,354438720,357544141,691074263,92434712,355475609,283446117,90249318,516100114,6,116544,1472017,128020,768037,768038,384041,5,298116736,109747287,532643672,55476069,642809001,516096275,6,116544,1472017,128020,768037,768038,384041,2,329125652,85970918,12301,1,93,4,1379102,94815203,174970153,14053034,516100104,6,122304,1216013,256020,768037,768038,384041,4,395587904,72450903,104735463,453505129,1015808075,7,857536,1152013,512025,1408034,320036,3520040,64042,7,165864832,151999117,137140241,87325923,112900452,103414693,178030119,516098058,6,122304,1216013,256020,768037,768038,384041,6,247735552,921291153,620523927,26457433,579015838,336054503,516097044,6,116544,1472017,128020,768037,768038,384041,7,139430208,1237102292,1298345177,864411359,47628452,934934821,518228583,0,0,7,394012200,11258783338,329980197,2798160168,1768036774,5501602216,8080874024,3,425771076,73826693,185196035,15,1391756452,12899780120,3180680740,20256097830,17922516584,724297321,2335766442,157644778,3767540005,5911460137,9734442,2857933160,3118963110,4917520808,12727560745,3,34577472,908426180,134528450,11,9167042073,7197537829,2108499496,1927767594,1786287718,913794916,724551590,4879079718,2094795048,1743141224,5590178282,3,392715392,343410177,46412931,13,12262245913,2009777700,2969605672,14152033897,3284903780,157509482,7384549290,308271338,678123880,824961385,1710143910,5156575656,946645544,1,413931716,8,9816012313,5352699432,15698908713,19222103657,28321706,3124672809,6160083368,9500711465,5,239447872,62097409,1230399684,41412485,114387330,16,5460669988,12178408999,5806515752,6295787109,3133658726,4911183466,1042765738,2571770149,2184366374,9716730153,17197354,1616255336,5102705062,2553067944,9280666025,389024362,3,19757888,200705156,1149121730,8,6982207065,4036196,9835574886,5359781736,6327290148,101091622,875833642,957569576,3,19227584,273163140,39746307,12,90457624,8133670442,32919090777,23405930085,5067023978,195115304,710461798,3538327912,927316392,5772847530,1102666282,2022111849,3,102097989,532333378,611971,9,11086317097,16181544537,6795597418,2199865318,992835881,327792938,1748081000,2060544424,270437034,2,174265221,809481154,13,2709046104,35288290841,6215509866,7842600870,2292234534,12963514728,3671845286,779671978,2261129768,18920229417,105314858,2772445802,1739913898,3,184680961,37850373,127005699,14,673719142,7268660760,742045226,650831449,2552821348,26147063400,2587379622,4915837224,5095479593,1349536106,5864860071,7888235048,7213017641,1854433834,1,328600833,10,6391895577,1897604644,15132538409,3441686438,1554581736,1713408292,5651560744,2733709673,2736196074,2102069800,2,253662400,23140609,16,302626328,1007121956,8818243110,5085935144,9179866666,4909311581,2972178026,603572072,817387814,580438312,2337929513,1333672358,6189259176,3485317546,2039700008,3529382506,5,240905472,10710529,105288900,20590085,11244547,17,228705382,19334542873,2821383716,156952102,7479068202,6601188966,5509744232,476792677,5607626600,860198762,773998885,426707242,746899880,6389651881,3150535209,4213582441,1166150314,2,64376516,39552259,18,73487206,17754879513,3095021092,1614730789,10132600362,4666037862,2880276330,3294169062,1502824742,2370488616,6852577577,1876404582,100301226,6208891432,9276701225,4301322794,7215975018,370522794,2,5552705,67267589]
private theorem ok_19 : checkLeafNats true 21578 G_47 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,0,4,9407493421496324885558,33235041901312961674370,42334972235904448414743,149353370320671806608516,21,42432003,7,1801536,1768013,3712020,1608034,5328036,1536038,4800042,13248005,7,599616,992013,576024,480035,1824036,1472039,768040,129024006,7,4552256,10752017,19456034,19904036,1280038,9280040,6208042,19104009,7,1163328,896013,1520020,1536036,4176037,2256038,1152042,39936010,7,2512704,1664017,1472020,1152034,8256038,2112041,576042,8064042,6,116544,1472017,128020,768037,768038,384041,384017,3,36672,64013,64039,2150468,6,231232,51234,140836,102438,473640,12842,384034,3,36672,64017,64039,8064025,6,122304,1216013,256020,768037,768038,384041,166,1,93,4038476,7,108352,16034,147235,48036,368037,784038,764840,36864070,7,18368,1536017,4096034,4160036,2816038,6592040,3520042,147,1,94,16153612,7,1049408,51234,2086435,153636,1177637,2508838,832040,11008098,7,658496,1472017,64023,576037,64038,1088040,1088042,2304050,6,81984,192017,448020,192034,128039,384040,163,2,88,94,149,1,95,30720081,7,1732416,5632013,1408025,192036,1792037,3520040,2752042,3840069,7,30528,256013,64025,576036,256037,640040,256042,26,532733952,5971603474,5090975768,2561200163,189055012,1516388389,1265950758,1345368925,7436469336,5266490462,3870209122,3834979428,7280014437,3601544294,1445590179,7624590505,2352592165,192685604,1856423461,1629350054,254953702,8096831721,4389693733,1280301414,643176870,1235741096,2,75601792,329538689,40,172032256,7,56256,64017,64020,1344023,384037,384038,192041,3,258737822,136979492,30385706,20480512,5,2112,32020,48023,32035,80040,7,123506048,1190705234,647675863,303033886,24512677,173510953,93284010,172032129,7,56256,64017,64020,1344023,384037,384038,192041,3,147482137,643267807,7719268,58982913,6,6336,38417,12820,281623,64034,76842,7,159576704,258596953,253663006,19626914,35547875,554046245,547506663,172032066,7,56256,64017,64020,1344023,384037,384038,192041,3,490502493,105859558,75902890,54067714,7,4416,166413,12820,172823,230424,96040,38442,7,85466176,682930711,456929117,121353190,87256360,201908841,122074282,20480131,5,2112,32020,48023,32035,80040,3,243669912,352608809,29269290,58982659,6,6336,38417,12820,281623,64034,76842,4,54082008,18520358,322706664,380014761,20480068,5,2112,32020,48023,32035,80040,6,37793869,227269208,292551007,22109283,225772005,135780073,54067460,7,4416,166413,12820,172823,230424,96040,38442,4,377647128,439424863,23056995,64747816,137626693,6,231232,51234,140836,102438,473640,12842,2,141725923,46349540,24580357,3,36672,64013,64039,2,187674840,204397027,258459782,7,108352,16034,147235,48036,368037,784038,764840,7,85393472,1775825,127595865,241728866,272367589,232752872,68565481,516098183,6,122304,1216013,256020,768037,768038,384041,4,349618061,468247833,181642085,29196330,516100360,6,122304,1216013,256020,768037,768038,384041,6,9756365,302609108,180362391,819766296,647071973,70565033,137627785,6,231232,51234,140836,102438,473640,12842,3,154619037,82939491,41872036,22938698,7,44608,6423,89637,64038,19240,38441,38442,4,46238745,83544420,84222310,297113896,516097095,6,116544,1472017,128020,768037,768038,384041,6,933631320,306652901,405278054,188426792,220378729,343714858,516100358,6,116544,1472017,128020,768037,768038,384041,6,44733056,1422620957,459035941,265675942,181641512,1365550761,245760139,7,141504,640013,704020,960024,192035,128039,768040,7,216289856,57873165,156175252,492969816,223157030,447305255,189052202,147456075,6,81984,192017,448020,192034,128039,384040,7,110579328,229439309,165313489,122763166,253227555,64228580,326970662,245760524,7,141504,640013,704020,960024,192035,128039,768040,3,6119572,269146648,542115,1966080261,7,1732416,5632013,1408025,192036,1792037,3520040,2752042,7,213005440,71084820,164353694,132106852,391152101,60575590,167334250,245760525,6,241344,64020,960024,192035,128039,768040,6,294980056,128432093,14738915,140602982,87389224,69748969,88064269,7,97856,192017,128023,464037,128038,112040,112042,2,124217176,82270054,704512265,7,658496,1472017,64023,576037,64038,1088040,1088042,7,202865984,105764877,262142161,93282915,71795876,28977061,172777254,245760137,6,241344,64020,960024,192035,128039,768040,7,143766528,57042013,2759651,64556262,37295015,108425704,9808105,54067342,7,4416,166413,12820,172823,230424,96040,38442,5,139300951,1486808,34146783,48280104,39849705,58982478,6,6336,38417,12820,281623,64034,76842,5,12502541,89988697,8205864,105702889,178354538,258459661,7,108352,16034,147235,48036,368037,784038,764840,7,251605312,426440209,108445847,3786658,254858023,59601128,111941098,516096271,6,122304,1216013,256020,768037,768038,384041,1,369030029,258457680,7,108352,16034,147235,48036,368037,784038,764840,7,3224960,223800721,821206941,912330085,107126886,90116264,85302569,258458641,7,108352,16034,147235,48036,368037,784038,764840,7,319265792,287976594,152681688,94911716,919614565,630642151,44722922,516100114,6,116544,1472017,128020,768037,768038,384041,6,273115328,1045626904,565558237,60932837,373055526,512488681,516096275,6,116544,1472017,128020,768037,768038,384041,2,317610900,701415710,12297,1,93,2,302543971,37011944,516100106,6,122304,1216013,256020,768037,768038,384041,6,401685184,245151449,275490661,633388455,603375209,33257066,1294336069,7,1086656,1472013,576025,1856034,448036,128037,4480040,7,131217664,120252557,16208209,185811736,108813021,134459110,240386279,516098060,6,122304,1216013,256020,768037,768038,384041,7,315169408,790273361,26516564,29490263,233229159,687214377,66169770,516097044,6,116544,1472017,128020,768037,768038,384041,7,202458880,1204651149,467189457,535619544,716542693,29073190,353709738,0,0,9,2569242152,1362552362,6249752808,1544317221,308337002,4961933734,7913437608,11283147177,8262044200,2,64488322,315261505,11,10039580198,16166704681,1852573226,13419480677,7722772773,780359977,5510629737,10300332456,5597370793,8420129320,5468600873,2,512195202,322603395,14,13383263781,2593678886,3289806376,11992708964,142829416,1277712611,2072316138,266520868,2160445734,3991914794,2343569765,5021780394,5843175978,10954017385,2,319174914,18067075,11,8691148313,16300578342,19068401192,413993187,4056205609,6557718950,8535108008,21207845289,1568295464,18996541993,288533034,2,227253442,73323139,14,4121982499,42349491750,48141864,16179824169,3222378730,7158159653,1643133225,1556117864,40868084073,7539337578,7696370086,31981750697,4431149482,4114164330,2,1405854786,765656579,10,20708382243,20574172714,1323354341,574871786,2750576933,1608304937,6745237929,1148242346,1439316520,868641322,2,432557506,900776641,12,4264478232,129930852,545396326,1164097446,365373669,7418206500,1121966373,4804802854,1019074922,5414250918,17948551593,316873258,2,195151424,142296963,11,591164963,6704498265,7351293544,326519018,5338626345,625621290,2112141673,7462611306,1048570278,141875626,512092712,1,1754799681,9,6476076586,2054854884,330074346,15739172,1910749542,16480303465,1777420712,4278209065,279927402,3,240189762,51890819,1268343105,12,1516992037,791029354,6278944678,1977006307,901048552,3119880484,1705740586,10662713704,4503562601,4513835430,17625995817,1517656746,1,27082627,14,4297061862,1228670499,3592062502,17281361449,9171904104,1891920100,2445351146,3787725096,6320429354,2367932774,7690815849,2930026922,2781092392,10796628586,2,1044670592,233171649,14,21605918233,2469492264,7900431913,3907425898,388757733,3441666340,6962231592,1101355306,1903012201,18807206,4072446377,277117354,7654767144,2725558826,1,23345987,17,9904453156,4216948261,3345589798,4647351848,1261234154,3375929574,1422252264,2371549417,1124456682,1284802853,44312870,4262238505,446552362,89147754,3382913446,4261890472,183188008,2,207115842,163575875,15,566973987,2367464996,6163084838,3598718504,85673833,1861519592,948713765,1674520872,1974503846,7609412009,249354666,1007475240,9296444009,626293354,14756522,3,14201986,19054019,65199041,16,957330969,5744236063,442066469,638932518,17938026,1165686755,1958799336,1604753635,6854342888,4314642789,2554034534,4450019754,4672379432,8832240169,1172187753,4657068650,1,191070657]
private theorem ok_20 : checkLeafNats true 21578 G_48 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,0,2,92260020978991556512892,149366799365895304631319,21,1536003,6,67904,128017,192025,512030,64036,256041,2752005,6,121152,192020,416031,416036,64037,288040,972806,7,30016,128017,140825,128034,140836,102439,51240,6176009,7,434496,176020,512036,400037,528038,1024041,768042,33024010,7,2013888,2240017,1088020,1920025,1344034,6144038,384042,15744042,7,233664,3008017,128034,128035,1280037,1408038,384042,51217,6,5056,6430,12831,6439,6441,6442,3824025,7,81216,16020,104030,112034,624036,48038,1048042,1808068,7,193408,16017,48025,40034,120036,72038,392040,384034,3,36672,64017,64039,166,1,93,4038476,7,108352,16034,147235,48036,368037,784038,764840,198,2,89,93,147,1,94,16153612,7,1049408,51234,2086435,153636,1177637,2508838,832040,2240098,7,104384,480017,224020,544025,512040,288041,32042,2304050,6,81984,192017,448020,192034,128039,384040,163,2,88,94,149,1,95,435281,7,26304,19225,140830,32031,89640,115241,70442,563269,6,7488,64025,102431,12836,76840,153641,27,1281941521,5349437464,1691009058,1069535270,3649888296,1853788202,6295032930,1066570852,2686985318,12318082584,11095778856,10943235626,1286305699,1360099242,662661286,11921655976,1243318441,6761699498,3045161187,1481554148,4407089382,4743985450,4609247592,1772317094,4026997160,3106109866,3397442218,0,40,6938624256,7,3248832,13184017,640034,13248037,3840038,17856040,18816042,2,274584158,456273065,102400512,7,7872,25617,243220,160035,19237,563240,38442,7,116671872,270860049,139440345,766366110,15486178,339457447,651688362,6938624129,7,3248832,13184017,640034,13248037,3840038,17856040,18816042,4,18173913,403558879,66250724,11767337,1998848513,7,52032,6144017,1152025,9920030,192034,8064040,3392042,7,234461888,130349848,319276249,13040546,186144165,6393318,123911146,6938624066,7,3248832,13184017,640034,13248037,3840038,17856040,18816042,3,806303581,7117730,83612134,66355714,7,5312,256020,83231,12837,384040,300841,108842,7,68007744,111784529,132965976,87553510,754713191,464158952,30534058,102400131,7,7872,25617,243220,160035,19237,563240,38442,2,549443421,12865762,1998848259,7,52032,6144017,1152025,9920030,192034,8064040,3392042,5,10672657,25102237,951778,5456038,104409896,102400068,7,7872,25617,243220,160035,19237,563240,38442,6,533907352,272229283,48812775,283144616,373582121,322045226,66355460,7,5312,256020,83231,12837,384040,300841,108842,3,260720344,259875879,33322218,115713093,7,193408,16017,48025,40034,120036,72038,392040,1,101349092,3281157,6,5056,6430,12831,6439,6441,6442,3,178662755,123709033,92949226,258459782,7,108352,16034,147235,48036,368037,784038,764840,7,31122048,366908760,4485215,398138274,258804645,477580392,106383850,24580359,3,36672,64017,64039,2,71146786,1532835,244738184,7,81216,16020,104030,112034,624036,48038,1048042,4,123735647,230117416,547046185,449545770,244740361,7,81216,16020,104030,112034,624036,48038,1048042,5,142450787,344525735,61631592,429533737,407385386,5080138,7,10048,10264,2585,16678,14120,5161,11562,2,145589350,326861800,1007617096,7,233664,3008017,128034,128035,1280037,1408038,384042,4,560849809,210706392,242659238,561618280,1007620358,7,233664,3008017,128034,128035,1280037,1408038,384042,6,77937472,348843601,250032610,95680870,432134632,397056170,88064139,6,40768,528020,112031,112036,176037,448040,7,234396288,84523473,277616029,125135902,100862630,174057512,253732521,147456075,6,81984,192017,448020,192034,128039,384040,7,59003392,291472657,691663902,49825762,242644646,388508648,188165738,88064524,6,40768,528020,112031,112036,176037,448040,2,252860817,20647128,27853061,7,26304,19225,140830,32031,89640,115241,70442,7,223201600,139970641,7199832,158221479,200679784,170811113,21840618,245760525,6,241344,64020,960024,192035,128039,768040,3,684873949,314794470,396868904,61440269,7,76736,32017,352024,32037,128038,160040,160042,4,144945629,11639142,452584,2285929,143360263,7,104384,480017,224020,544025,512040,288041,32042,7,113214976,310303441,225780450,35397029,106959078,255470888,150831209,245760135,6,241344,64020,960024,192035,128039,768040,7,188526976,13100184,145215517,7670436,39310758,179591720,71185769,66355342,7,5312,256020,83231,12837,384040,300841,108842,3,379444190,64052007,121622698,1998848078,7,52032,6144017,1152025,9920030,192034,8064040,3392042,4,18404497,267202905,188092136,196667434,258459661,7,108352,16034,147235,48036,368037,784038,764840,7,205533440,472638993,232478809,636745310,247974504,438071529,556637162,244736271,7,81216,16020,104030,112034,624036,48038,1048042,5,48114392,155958883,525048679,656196329,550040874,258457680,7,108352,16034,147235,48036,368037,784038,764840,7,1081136600,186351010,179161699,111406693,393450726,535054952,304023402,258458641,7,108352,16034,147235,48036,368037,784038,764840,7,378562816,442192664,368662302,540974111,650516327,346522217,648814442,1007620114,7,233664,3008017,128034,128035,1280037,1408038,384042,6,188304000,311337176,296288543,112620901,173134568,36654890,1007616275,7,233664,3008017,128034,128035,1280037,1408038,384042,2,239161118,334687977,244740106,7,81216,16020,104030,112034,624036,48038,1048042,3,474924928,76904415,585562472,42188869,7,37184,49625,110431,44834,3237,115240,17642,7,87923008,268370520,80827870,208552610,110132518,332109416,61068074,244738060,7,81216,16020,104030,112034,624036,48038,1048042,7,320547776,855285905,717883614,41498786,177829350,987050792,471827562,1007617044,7,233664,3008017,128034,128035,1280037,1408038,384042,7,192955264,276556376,1016326687,68071010,482037988,144855269,962067498,61440146,7,76736,32017,352024,32037,128038,160040,160042,6,1535768,513059,15028197,136579878,46496104,62567913,0,0,13,6518916648,17576232489,6908057187,5869811302,408561834,12536432872,9103120617,974395690,14836455846,29809293736,733755818,28389046824,23643732521,1,199811776,12,13303510566,6749075048,7564752490,5691312106,722512041,714782947,6708156649,155212010,2412931370,2526583206,269761064,4226091561,2,822170817,100640448,11,4253329251,11269490534,3850356902,1583278307,8071203049,2363783590,14156478889,3053812264,35433241193,17785985642,12967676586,0,14,9938871846,1078941225,5608515171,8088917610,3326715747,137992042,14701397923,995231975,5762271465,7836469670,21600405928,13424163368,3893267049,5043743338,1,405380992,17,427689059,7690438182,1175983715,5559543402,9975375718,7837157279,21710464937,806594538,169699491,865831082,3355769064,899803434,808348008,4625586600,12368640553,967277098,9333119593,2,671617793,215894848,7,18459219946,2219845801,6528260329,801814762,3691067944,9763584618,4411263658,1,357529537,14,1699210339,10046699107,22902605667,4544829347,14402758633,5903440042,1928644838,8122353897,345295206,5177424294,870857128,7046814185,5505391145,10739866217,1,135094081,13,5425645157,6646716008,15025530473,1067841443,3322357731,5912881385,12101142889,2845583722,2916137384,5550025257,4147235370,3844557417,426621610,1,233492993,11,2977371747,8520885865,17500067753,196442086,254515369,475465958,2934421738,112343465,2428676522,11782244906,315599530,2,813650497,24798912,15,7874561576,9604802403,4752414633,3761576102,1174698153,2164046051,593598694,4883118312,1450715430,506440040,2282453414,3079465450,6600104488,4139887146,9288231530,1,162804736,14,7306950233,15895856744,24261941161,809269414,1370273960,175626467,1573529834,5559130474,284289446,3883620778,1275775528,11154733673,5615872618,1546451626,2,18474369,5258624,15,772973667,2579584601,8928069215,1257334372,9416029801,6513899366,3525605283,19597596585,11098122216,954640553,946075879,4077099304,2010757417,5985630760,7568890538,0,17,1251001443,6204695849,7548671526,6746969640,3395131240,4311066527,5026740131,46846695337,38360672170,772716775,4984314089,1326524838,6542502312,13593442793,33604090473,27769903722,3901725354,1,299025088,16,367703142,1801614873,573756962,2868737571,5313250854,1657116265,6436537962,8601130985,3046570213,5847849192,2940295401,742185258,2592598442,8608578089,4269886057,4734794346,1,19265920,19,3412366441,1949259299,1683994214,10638067304,1399089002,5123504041,855029923,1189644456,2708502697,2150566115,1574086886,9180186856,1196882154,281680230,36157862,1716423080,2531936681,29960746,4717234794,1,73135104]
private theorem ok_21 : checkLeafNats true 21578 G_49 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,68917,0,3,129593049908746142139437,44834810656052273517642,93636556741078921614410,21,3488003,7,164928,176017,224025,1248030,80038,720041,112042,13248005,7,599616,992013,576024,480035,1824036,1472039,768040,10048006,7,460224,128017,32025,928030,896034,320038,1632042,2016009,6,135744,128013,80020,240037,240038,384041,1792010,6,107456,64017,64020,128033,64034,384038,3840042,7,48576,704017,64020,128023,64034,384037,384038,384017,3,36672,64013,64039,960025,7,12864,144013,32020,32023,16034,96037,96038,916548,7,99008,17945,17954,51236,38438,192040,10282,384034,3,36672,64017,64039,166,1,93,4038476,7,108352,16034,147235,48036,368037,784038,764840,496070,7,1792,24017,144025,32033,24034,16040,72042,147,1,94,16153612,7,1049408,51234,2086435,153636,1177637,2508838,832040,1152098,7,55744,128017,128024,192025,320033,64040,128041,2304050,6,81984,192017,448020,192034,128039,384040,163,2,88,94,149,1,95,384081,7,18752,64013,32023,64025,64033,32040,64041,2304069,7,24384,128013,192025,192036,128039,384040,384041,26,614117376,1435852813,2710683665,1563910178,639701027,1497817125,341647398,3182875494,18776938,1674597457,3381838930,2314892386,2264560739,516269158,7006615012,1373460068,903841955,1018763430,1877063848,2925127909,525121893,2399779174,3790973290,1336564134,1259661929,338467498,2,14521792,35416577,40,163840256,7,46656,64017,64020,1408023,64034,384037,384038,3,494226142,62439967,191249577,20480512,5,2112,32020,48023,32035,80040,7,74350080,522359885,261688529,310302615,473762913,89634146,49748391,163840129,7,46656,64017,64020,1408023,64034,384037,384038,6,9790221,36370585,466469727,60522277,45261734,119486569,8705,1,97,7,146422464,214549783,419354265,302296421,356880615,16484969,23664042,163840066,7,46656,64017,64020,1408023,64034,384037,384038,6,122869777,247410264,54979106,43870054,56395304,250144042,49152514,6,4416,64013,64020,288023,96040,192041,7,42968192,226902673,52824279,94697506,153426789,594784103,425063016,20480131,5,2112,32020,48023,32035,80040,3,26561041,6942552,54710568,8451,1,97,4,134893841,91777826,92038374,311824360,20480068,5,2112,32020,48023,32035,80040,5,50159252,67730711,379571992,111491363,222686821,49152260,6,4416,64013,64020,288023,96040,192041,5,252713175,180447832,59284511,165029287,97980073,58655813,7,99008,17945,17954,51236,38438,192040,10282,2,16355234,92647779,24580357,3,36672,64013,64039,6,21627284,17115672,444875357,57200227,12529447,15586602,258459782,7,108352,16034,147235,48036,368037,784038,764840,7,103953024,177878039,336959071,95367970,76591459,64267173,260544360,24580359,3,36672,64017,64039,3,61594909,83010722,27694755,61442184,7,12864,144013,32020,32023,16034,96037,96038,4,366417101,596899417,175604197,192573033,61444361,7,12864,144013,32020,32023,16034,96037,96038,3,110294157,620780119,302392421,1639498,6,3008,7703,2584,5145,2597,5158,3,125021017,263268584,86061674,245761096,7,48576,704017,64020,128023,64034,384037,384038,4,50302737,575297176,198311654,426800168,245764358,7,48576,704017,64020,128023,64034,384037,384038,6,61781248,569987025,770070945,325204130,102354533,299739302,245760139,7,141504,640013,704020,960024,192035,128039,768040,7,207163136,96550285,102014481,47434721,973218,321588006,1153239847,147456075,6,81984,192017,448020,192034,128039,384040,7,123500416,66570637,815587026,68460322,16009444,244323494,264178727,245760524,7,141504,640013,704020,960024,192035,128039,768040,3,214669585,82586648,9470307,24576261,7,18752,64013,32023,64025,64033,32040,64041,7,259289600,131580365,121997017,30911139,121251365,104219622,144284906,245760525,6,241344,64020,960024,192035,128039,768040,6,182103889,176953816,44839266,274057830,249278248,20123690,1229069,6,1344,8983,5144,665,1957,3878,5,220677144,47766627,95944230,141497704,69098666,73728263,7,55744,128017,128024,192025,320033,64040,128041,7,192430208,219605645,85882385,80524313,60322018,35615462,215446570,245760135,6,241344,64020,960024,192035,128039,768040,7,158818880,1605777,507668312,137970269,16591326,232339362,104109734,49152142,6,4416,64013,64020,288023,96040,192041,3,120327513,126163806,82585833,8270,1,97,6,31136397,357499991,17118745,359609950,152248168,56711593,258459661,7,108352,16034,147235,48036,368037,784038,764840,7,116604032,175706765,305876697,1459819553,332884965,279203110,209325801,61440271,7,12864,144013,32020,32023,16034,96037,96038,3,383439252,352531813,214325481,258457680,7,108352,16034,147235,48036,368037,784038,764840,6,324563601,248242466,103936547,588164069,197933798,203715048,258458641,7,108352,16034,147235,48036,368037,784038,764840,7,349876416,125281165,201429716,941050583,159068578,138343717,328319654,245764114,7,48576,704017,64020,128023,64034,384037,384038,7,192999168,238670161,1165753111,130292450,479602725,205956006,260182442,245760275,7,48576,704017,64020,128023,64034,384037,384038,1,21280909,61444106,7,12864,144013,32020,32023,16034,96037,96038,6,481632256,5152589,147440850,852917271,77539490,95650790,1294336069,7,1086656,1472013,576025,1856034,448036,128037,4480040,7,130172800,106089165,12498903,54759449,138170911,11122981,24707369,61442060,7,12864,144013,32020,32023,16034,96037,96038,7,260711040,180569937,1318783570,693824407,971080097,79578082,174014566,245761044,7,48576,704017,64020,128023,64034,384037,384038,7,174742912,946003085,176506900,435623455,816869665,528498981,162298537,1228946,6,1344,8983,5144,665,1957,3878,3,33922789,118253926,85384232,0,0,10,969311768,7193781800,7925704290,4948420195,2692617830,14393473384,5849000298,3468659112,2407807528,7789107754,1,152366465,13,14918730922,1962030696,229546154,135248099,1287911654,663181546,7507954022,12315064681,7621544298,2920458662,9605589416,2479897002,5319686696,2,430028992,2157128898,10,12523562598,1179842152,1665452194,3451635882,3996977386,847796585,4748970410,6148262440,9971083881,3230493354,2,217358272,493272322,15,693621610,8484623530,4305839715,1819125349,6325122979,460503206,598608041,397678822,2722470121,6671018342,8262621544,987625834,2855381414,11851913640,8931162664,2,282036801,14266754,11,3120453094,1163240998,1350637155,3103118949,2056894633,785324202,216951014,518203626,814193000,1221245289,5929826728,2,1244777216,1992140738,6,4043946153,262510762,6533118313,4513294760,6245517864,4185954857,3,137938176,358054273,330628674,11,3560904216,8015947366,1382684902,3980241129,1156278506,1961023782,2080815466,1764460966,1962158632,8452110953,7289932394,1,545935040,8,166532643,20406830693,1070631080,3641759977,1607153898,5318093157,572602920,871762537,1,1757569,13,476787557,7674742373,2041300963,19986406,4996769961,1237141674,1830566121,919374184,1341933992,5501000105,535738794,1799760424,1440238250,2,316430080,443047809,17,918057834,24948688421,5161797209,5621346,6341293670,7856420774,32243427241,9360730086,5479139306,2408994984,461416617,1820469418,1167251690,3284031848,4371671462,760691114,5878073896,1,294035521,7,6527383142,12829390440,4918929002,393070760,1894463912,2270165546,5188762282,1,370827458,15,1400968294,191137318,294811225,7580403304,5897770601,2683389546,20339894185,2774054826,1197476008,2687584425,1678874794,509061542,4343200296,12726274602,9731873450,0,14,23017395689,502834726,2363598437,71346339,2128591018,3642697960,1394510058,5665925478,1250027880,6066043241,1464637862,3164637608,3758774824,9131309673,2,327376448,300970754,16,1725952870,239723814,116733414,456431082,2248115737,4032968222,1973392930,666572389,1888208808,2805364709,1463515302,1222285539,2969975016,9138887017,2590148970,4843309610,2,270594240,123049665,19,1681662822,4287673194,5338662371,2714392042,2294703647,5070124579,10548524581,2955077222,5015799400,4198397926,1945159848,3884599466,895109347,5423245544,722180454,2500024744,5671770537,5161998888,4686301738,1,225350337]
private theorem ok_22 : checkLeafNats true 21578 G_50 L_22 = true := by decide +kernel
private def L_23 : List Nat := [1000000,0,0,0,4,87183763896175220065329,77146048712312175944754,82294724903170960573509,149387919767427741799540,23,2304003,7,80832,128013,256017,384024,576025,768030,192036,38405,4,1728,6423,6431,6436,56326,7,2496,2589,5150,2595,2596,15399,7723,23808009,7,1443904,3968013,6400024,1344025,448036,1408037,3712038,26624010,7,1732672,384017,3136033,4352038,2112040,576042,1024043,384017,3,36672,64013,64039,6220825,6,85824,1139213,204817,537637,614438,153642,115268,6,10944,12823,32024,64025,19235,19239,384034,3,36672,64017,64039,166,1,93,460876,7,10944,12823,89624,179225,38435,76837,38443,198,2,89,93,6220842,6,85824,102413,1241617,537637,614438,153642,147,1,94,432012,7,29696,12835,17636,75237,1638,17641,41643,768098,6,36672,64017,192024,192025,192033,64039,163,2,88,94,307250,6,12864,12813,51217,38430,64039,38442,1861,6,279,152,537,292,229,615,149,1,95,48081,6,2304,8013,8023,8024,16025,8039,960049,7,36288,208013,48017,192023,240024,48035,160039,230500,6,10944,64023,102424,89625,38435,38439,22,161858392,545477477,3252458980,8864794143,6903518760,4662826,3499681380,578676325,5820737126,219236267,2855679973,3256531237,668719400,1541044522,1479362917,1380391271,5167315432,1729825258,1302432296,2178767403,3086031466,724732587,0,40,663552256,7,206784,256013,512017,5184023,1344037,1536038,384042,5,28518680,308634713,60560740,602701543,393607592,74240,5,535,152,281,227,231,7,114585792,315095437,247733784,1158947361,42457955,370663653,367184360,663552129,7,206784,256013,512017,5184023,1344037,1536038,384042,6,247083289,50879007,298390948,195755429,318659623,214344362,8705,1,97,7,93328320,356355289,424872161,694108325,1315697959,28140842,106905899,663552066,7,206784,256013,512017,5184023,1344037,1536038,384042,4,301868120,34387161,623260903,240069547,24576514,6,192,64013,128023,128024,64025,64039,7,117776384,625661847,380970904,226570649,340563109,798882215,255391339,73859,5,535,152,281,227,231,5,70762263,398265560,81379545,202397738,150180523,8451,1,97,5,293245976,190739481,274862759,178462698,44627819,73796,5,535,152,281,227,231,4,65659799,247054181,529122471,7581674,24576260,6,192,64013,128023,128024,64025,64039,4,158893912,218733343,6122468,14095845,29493381,7,10944,12823,89624,179225,38435,76837,38443,7,345063512,470695321,1495023265,124574564,356258085,21599526,110395691,24580358,3,36672,64017,64039,3,305762023,108771241,24632427,398133383,6,85824,1139213,204817,537637,614438,153642,2,98147351,633969177,398135560,6,85824,1139213,204817,537637,614438,153642,3,371123479,547885285,864396647,1639497,6,3008,7703,2584,5145,2597,5158,1,96511961,398132295,6,85824,102413,1241617,537637,614438,153642,5,450464855,785858712,1084878809,234886184,185307115,398135557,6,85824,102413,1241617,537637,614438,153642,6,995504152,126578521,649173409,566671463,634573738,181765547,24577098,3,36672,64017,64039,1,204929817,61440138,7,36288,208013,48017,192023,240024,48035,160039,7,110055360,195509069,8447953,297979096,595884897,136831140,129561126,19660874,6,12864,12813,51217,38430,64039,38442,7,158822784,130698136,265208990,75621988,27751333,142363687,77992744,61440523,7,36288,208013,48017,192023,240024,48035,160039,5,152231697,290162391,115371032,245029416,9648683,3072268,6,2304,8013,8023,8024,16025,8039,7,196458816,92618328,124625945,125959844,207996773,504835431,3809643,14746125,6,10944,64023,102424,89625,38435,38439,6,134610839,504992856,16941593,35770599,11523626,195829419,49152262,6,36672,64017,192024,192025,192033,64039,7,170325824,384694168,333671129,254251422,16419300,61173414,34144491,14745734,6,10944,64023,102424,89625,38435,38439,7,123160384,26552845,29606673,152052067,203111975,36321194,22062123,24576142,6,192,64013,128023,128024,64025,64039,5,341225431,205468440,261931161,10429733,71623976,8270,1,97,4,241507095,231714969,332124574,180470952,29493261,7,10944,12823,89624,179225,38435,76837,38443,1,269563200,398131471,6,85824,1139213,204817,537637,614438,153642,4,16641869,455025368,90712537,414901224,2293836,7,1728,7703,14105,1311,5155,6439,1322,7,106255616,87719838,172177887,122390499,52416612,30580455,38283755,29492240,7,10944,12823,89624,179225,38435,76837,38443,7,213275072,361245965,1264857559,420129304,148602841,151027877,363739046,398135305,6,85824,1139213,204817,537637,614438,153642,7,287032000,137798417,358843799,24032733,256539749,140897002,141623147,29491281,7,10944,12823,89624,179225,38435,76837,38443,6,739954392,223755481,23266276,116809125,175216937,267684010,398132242,6,85824,102413,1241617,537637,614438,153642,7,182551424,1051135373,632321752,182551257,1316069153,412680677,402171751,398135315,6,85824,102413,1241617,537637,614438,153642,5,321524544,333820824,66982180,215364453,53902954,398133259,6,85824,1139213,204817,537637,614438,153642,6,312948096,1085053783,135734497,517190184,147032554,92822763,19661330,6,12864,12813,51217,38430,64039,38442,2,68415653,174440808,398131476,6,85824,102413,1241617,537637,614438,153642,2,577355176,49645803,29491349,7,10944,12823,89624,179225,38435,76837,38443,6,124817421,505039257,481793955,116540004,139625445,196226407,398131350,6,85824,1139213,204817,537637,614438,153642,5,484649485,326356184,312179993,160332005,244517927,0,0,9,5619463704,1171068441,17343506025,251229802,906291498,1249962346,5554727275,7368722984,75950698,3,114194048,111928577,443457474,16,44786468376,2700400153,2806228522,42294289963,606254681,4758378085,2825849125,102902058,371067241,1670048107,532793896,1403509289,243071531,487598697,5762575019,5206153963,1,66308928,10,9617831448,7708505625,4235953700,7740180005,9162376747,1249064537,3713443435,694778155,1283869354,3571800811,3,273551041,245191426,327720067,14,32084026904,41943180825,6733526570,14542415403,1077954137,12397516389,9223460458,21064803947,82041195,2949798314,2805246440,940198440,602782379,431762155,2,173167298,173861699,11,65763440152,14121743897,13655664170,39398655531,229713508,13809915496,5913430312,6696634856,73771561,5218826923,4857477867,2,339422337,297016002,12,4130424345,3053094439,4982048298,10404668971,3506792025,1426507370,2441909867,2906405162,1856182698,2176064040,699103786,550447787,2,64356993,374380866,10,12612863512,14658827801,7534949930,23469360729,5443622507,3592354084,37370152,4581255723,2571582123,1254587115,3,186665344,207361858,398493315,9,2097780266,1084007979,17566672473,27609933413,6806140521,6550824554,426883365,8545970533,113781290,1,22990659,10,4921792024,26936104487,958699048,2952689194,14769292843,4180633194,8081582437,3231271274,7483042280,444021483,3,178613440,187996290,93535235,17,14061397529,1857414686,4268009000,7400691242,20859893337,242005604,800110183,2080508200,1568532837,3525511529,3131300202,4683905512,9602169384,107674219,3333950122,4736723627,1645619947,2,195178688,346072387,11,7745525272,12287923737,6824375844,40344880679,7738050091,6016390756,5088081513,57734763,22924868075,7026514472,3204041258,4,600463680,29584065,128268802,219187779,13,19541009945,13530568228,2371249701,518256169,16755123754,2118166116,2375513705,722728555,7738722599,2828298602,1076156779,7463053864,2740582954,2,335850112,128694979,17,1055110628,8715179544,4122396196,12011173413,1220310569,748746283,3935880799,3700663907,5465581156,824604261,1078487016,367352101,2594904362,554248549,4287191403,1304345064,1001429546,1,567362434,18,14689781227,9915794974,633472552,1440310826,3197486635,5456451161,3071460964,1765029477,750745193,2041661034,10429081195,2579437861,391981354,742844773,3616242152,1181616682,7451474475,1341131499,1,387033408,13,1660544489,17515304479,6324725284,8809051688,6846735913,13777897049,9587111524,5914564201,4199782698,1216215531,8399718952,5755923050,2185943723,3,180447040,78874049,224289475]
private theorem ok_23 : checkLeafNats true 21578 G_55 L_23 = true := by decide +kernel
private def L_24 : List Nat := [1000000,0,0,0,2,85116572260716743963680,85336114848000391103565,23,27136003,7,999104,3968017,6464025,8192030,2752036,768038,1792043,512005,7,24768,38425,25631,25635,64036,51239,25643,960006,7,32832,64017,192025,192029,96034,96036,64039,524809,7,37056,12831,12836,24357,116518,21800,73003,34816010,7,2154176,1152017,3776033,1024034,6912038,1728040,192042,327697,7,32576,48665,28190,33311,17954,25640,46123,97305,6,1984,25625,7714,15397,20520,10283,115268,6,10944,12823,32024,64025,19235,19239,384034,3,36672,64017,64039,166,1,93,1689676,7,35136,524824,819225,204835,128037,140838,115242,198,2,89,93,7808042,7,120256,1472017,588837,819238,102440,256042,102443,147,1,94,1126412,7,71488,89624,153625,179235,76837,140838,12842,768098,6,36672,64017,192024,192025,192033,64039,163,2,88,94,3328050,7,128064,448017,192030,448033,384034,64039,320043,4421,7,1111,472,1625,227,740,423,235,149,1,95,249681,6,15168,80025,32030,9633,6442,35243,53248049,7,2899904,3648017,2688030,2752034,1280035,832040,11456043,524884,7,25792,89623,211225,76835,108839,25642,6443,24,4581474328,2102980633,55570470,2321383466,3347702872,1490596966,416420970,3060586013,2070476321,3395528226,18320348769,2352412258,10616039013,10709800550,8354092648,11997103974,12316637034,1318226090,5156243813,2048760166,236292457,372042150,2446244266,644336106,1,11176448,41,368640256,7,128448,256017,2624023,576037,1024038,384042,256043,4,171596889,93273444,149095719,198415592,74240,5,535,152,281,227,231,7,136781376,253418321,568223255,1507608862,588880805,200199206,36586602,368640129,7,128448,256017,2624023,576037,1024038,384042,256043,5,350355289,79670692,259618087,34463593,161595947,8705,1,97,7,130578816,513207768,591796185,11106273,247770466,360240997,849555559,368640066,7,128448,256017,2624023,576037,1024038,384042,256043,3,53136984,336668953,754087197,14746114,6,3264,12823,12824,25625,38433,38443,7,64957120,216301201,1263514520,1273336217,136620899,986228711,515554218,73859,5,535,152,281,227,231,5,16543057,691469848,250759257,107070429,357417002,8451,1,97,5,3094417,563970520,648887705,200397021,327858218,73796,5,535,152,281,227,231,4,64712344,63917993,50109738,150849963,14745860,6,3264,12823,12824,25625,38433,38443,1,218664811,108136581,7,35136,524824,819225,204835,128037,140838,115242,3,400905049,169058794,157712875,24580358,3,36672,64017,64039,3,93091353,42806761,39742314,6228103,6,1984,25625,7714,15397,20520,10283,6,715887961,164502181,106128102,245684072,265310186,671478699,6230280,6,1984,25625,7714,15397,20520,10283,5,345824727,788895256,927834073,14289635,297621738,7374982,6,10944,12823,32024,64025,19235,19239,1,22022888,1639497,6,3008,7703,2584,5145,2597,5158,4,171315032,307919705,10220900,116731049,499713095,7,120256,1472017,588837,819238,102440,256042,102443,3,366956689,57436631,734138265,499716357,7,120256,1472017,588837,819238,102440,256042,102443,3,257705361,183225751,438218137,24577098,3,36672,64017,64039,4,100821080,240542553,2185576,114553707,3407872138,7,2899904,3648017,2688030,2752034,1280035,832040,11456043,7,191398016,171750232,522564573,586664801,41712165,255782310,57370024,212992074,7,128064,448017,192030,448033,384034,64039,320043,7,77039168,164128153,90238046,34806623,97973026,162863270,361080359,3407872523,7,2899904,3648017,2688030,2752034,1280035,832040,11456043,2,235452177,340298088,15974668,6,15168,80025,32030,9633,6442,35243,7,206975360,486616280,794787353,223691555,70757349,268099175,66585450,14746125,6,10944,64023,102424,89625,38435,38439,3,331534936,35027801,20611178,49152262,6,36672,64017,192024,192025,192033,64039,7,185638784,60862737,48055768,100739421,11488804,36108198,369505767,14745734,6,10944,64023,102424,89625,38435,38439,7,93155648,17140881,577664537,930816477,122573410,341001829,51741414,14745742,6,3264,12823,12824,25625,38433,38443,3,227983710,36424424,63908715,8270,1,97,5,46909009,199223127,508420825,279295912,50405675,108136461,7,35136,524824,819225,204835,128037,140838,115242,5,211161280,443564561,265493918,106004962,265601510,6226191,6,1984,25625,7714,15397,20520,10283,3,19916453,407554472,247984939,33587276,7,25792,89623,211225,76835,108839,25642,6443,7,92909888,69003153,155036831,148628963,51771364,6691559,36471723,108135440,7,35136,524824,819225,204835,128037,140838,115242,7,344834112,381948177,1023953561,558157541,308306087,297076458,225442795,6230025,6,1984,25625,7714,15397,20520,10283,6,375302592,771618456,469356377,152290338,473496807,58773290,108134481,7,35136,524824,819225,204835,128037,140838,115242,7,588608,477392465,1606561625,1409989277,1491381413,1357175527,262450986,499713042,7,120256,1472017,588837,819238,102440,256042,102443,5,375387840,223419493,67026856,476455466,159621355,499716115,7,120256,1472017,588837,819238,102440,256042,102443,7,237222976,443578712,270581977,263214179,583107621,704387047,192743274,6227979,6,1984,25625,7714,15397,20520,10283,7,277805440,60275537,998730456,1019193702,2627973991,774266986,52886763,212992530,7,128064,448017,192030,448033,384034,64039,320043,5,247888537,351537640,146885545,93936042,394438187,499712276,7,120256,1472017,588837,819238,102440,256042,102443,3,34326881,88321000,126923306,108134549,7,35136,524824,819225,204835,128037,140838,115242,4,324818009,79272613,289491369,92335211,499712086,7,120256,1472017,588837,819238,102440,256042,102443,5,349146193,683872280,601779929,206316136,533024618,0,0,8,3682702889,16923592281,29296088677,15119341161,1834153896,2888857961,6984550952,5371263531,1,583345088,13,17428174360,2079634982,265430568,16725546585,6272665188,32365258345,43126429291,6162688361,4934896168,4314507881,3317176938,14739966571,7496583915,1,266826688,15,13482886680,20548040217,6161618468,1664685606,7653029480,1972450923,7141459817,9507486056,2782624107,2860444137,3698813482,6899890731,1620048554,4336405163,4873624299,1,165118913,14,2532230680,30325536294,161527385,17263961702,6123017833,3200951914,903309227,612264228,1054853417,2555910506,11990722986,625904104,6769588713,16232520171,0,15,37998065176,6976517670,6157424170,10658035300,18202007143,8030107241,26543470187,554101032,727837029,3837561194,491645416,2165652011,3004582507,733313707,3931593451,1,352657025,13,22904051289,3047581285,1969084009,5406062186,12534642283,1767024938,3567704426,9692428840,9588455978,9832184363,2274531947,5527685803,5634304747,1,205944832,14,6826071576,2693826090,22142371417,12421199460,2257147493,8154195561,912688747,4482210084,5301385513,6152145195,307263847,3904346601,3172665835,7983647272,0,11,20256146984,3763537449,28445476441,37942937189,10441451113,10660407653,133605737,173636009,3225987498,2511612331,3889699370,2,111441280,1673537,13,5103478297,1189365288,2466752041,1812989482,24710952537,3878577764,6572742245,3149948523,1792891176,655985001,1409137065,1189440107,123968171,2,129724928,101569601,15,1561941546,23145100889,14596884068,13528589927,315659880,402388907,1175312676,5927307560,2989791594,2714253737,6017812968,17968413224,83843627,997571177,1740557035,1,255964480,13,322860568,6092310052,2555475499,9918633572,15359538789,8535078504,8288429673,5148395882,545528235,3961068072,3355716138,666987113,1017223786,1,258668673,14,543663205,10430739993,859526697,1105409578,17815287385,3044169320,1052899620,3157686567,4093208938,2195282409,9942387240,6580173354,7454755371,1651452587,0,18,276747369,1421665816,6738777637,3115013670,16924894809,21737748072,1528817257,5232731754,11601069675,529492264,1309305130,856414568,35694955,4325091817,3047586345,6893050411,314808939,6326373099,1,128313665,14,4363540006,5110601258,3437995609,4193433189,7006426728,2119300713,3966056042,769513067,573458724,1475356971,636357030,801540522,3122596395,2132683499,2,366459072,29003009,17,10836583976,16659441193,5523854937,8671000164,1369966182,9226761833,984181034,410151274,2258041195,212584872,2659248617,14955358760,9964882474,7149034027,3084835433,4213590634,3560397483,2,67960640,119077825]
private theorem ok_24 : checkLeafNats true 21578 G_56 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,0,7418,64722,4,108195753241174786427920,90003446758538421615631,149363784031986402923621,72976191033970473602120,23,1376003,7,67776,32017,48025,368030,16033,32034,208042,38405,4,1728,6423,6431,6436,144006,6,5184,8021,24029,24034,8039,24042,45056009,7,3253952,2304013,1088036,6080037,3264040,4544042,3264043,40960010,7,2711232,2624017,3392034,1792040,960041,4736042,6208043,135552042,7,2311488,26176017,2304036,9600037,3840040,2560041,10496043,384017,3,36672,64013,64039,145536025,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,384068,3,36672,64021,64039,384034,3,36672,64017,64039,166,1,93,3840100,6,183744,448021,768023,960024,192035,640039,27264076,7,505536,768017,3904021,768036,1920037,640041,2432043,198,2,89,93,147,1,94,13632012,7,866496,576017,656021,576036,1440037,1616041,688043,17664098,7,712896,1664017,1408021,2496023,5568033,2112042,384043,88355,7,3341,6289,8279,8856,26151,8296,8874,384050,6,13248,32013,64017,64023,32034,64039,86085,7,269,7445,10393,10399,10597,28647,10794,149,1,95,2688081,7,129984,384013,64021,768023,576025,256039,192042,960049,7,36288,208013,48017,192023,240024,48035,160039,20,442355753,1875288936,10376795625,8018421226,1976456741,2046158376,2767447593,2934658602,4760135275,3525760875,1257838763,1756211429,1759090921,2151299434,4298705384,2308991529,3542698538,3075156587,3955636907,676469483,3,88027840,73687361,35466626,44,10158336,7,4032,2573,10257,53783,2594,23077,15403,5,69042393,235508766,106844520,69105193,178759786,61440512,5,192,64021,384023,96035,160039,7,184038400,71821133,989966935,89556002,55615205,483514280,130082027,10158209,7,4032,2573,10257,53783,2594,23077,15403,4,515303833,815199327,63178149,21949034,8705,1,97,7,63590848,28044237,76471320,230470873,509170271,1164382817,529146853,10158146,7,4032,2573,10257,53783,2594,23077,15403,6,40185489,603396312,508225625,927988317,6637671,64210155,290816514,6,13888,416013,2944023,224036,32037,512042,7,52692352,172246549,300934551,147537432,483405215,641412193,132246250,61440131,5,192,64021,384023,96035,160039,5,341921751,278867544,241596637,97708393,117250539,8451,1,97,2,153735897,581997917,61440068,5,192,64021,384023,96035,160039,4,10646733,262570967,263002847,83841317,290816260,6,13888,416013,2944023,224036,32037,512042,4,34166807,73510936,200843301,506440551,24577093,3,36672,64021,64039,1,32972707,24580357,3,36672,64013,64039,2,268949912,64853738,1744898182,7,505536,768017,3904021,768036,1920037,640041,2432043,5,66935936,162591317,99925538,230624229,51823783,24580359,3,36672,64017,64039,2,153044055,478028063,9314306184,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,4,155211149,176084695,632363097,231619103,9314308361,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,3,212979405,578691223,334619935,24578183,3,36672,64021,64039,3,11411170,437731815,57713576,1302529098,7,2542272,1024021,2752023,320024,1088037,1536042,3712043,2,197942489,12511461,8675329096,7,2311488,26176017,2304036,9600037,3840040,2560041,10496043,6,165246545,714659608,325879705,527826013,925731943,497604267,8675332358,7,2311488,26176017,2304036,9600037,3840040,2560041,10496043,3,157728465,232816162,109002987,9314304139,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,1,197302693,24577100,3,36672,64017,64039,3,238684569,47552167,5343658,24578188,3,36672,64013,64039,4,220002201,166663655,36728233,58465834,61440140,7,36288,208013,48017,192023,240024,48035,160039,7,172458432,90017549,222093137,144804184,2810019,41682023,96399914,24576076,6,13248,32013,64017,64023,32034,64039,7,130435008,7240653,115681175,110387362,2242213,213368296,12460843,61440525,7,36288,208013,48017,192023,240024,48035,160039,4,190046673,80997725,73166184,37644587,172032261,7,129984,384013,64021,768023,576025,256039,192042,7,201092096,178126669,164548309,186960034,94439011,68592167,176867818,245760526,6,183744,448021,768023,960024,192035,640039,3,161767256,187881629,85651627,1130496263,7,712896,1664017,1408021,2496023,5568033,2112042,384043,7,169170560,242884177,145019925,124669657,51887266,158313892,193119659,245760135,6,183744,448021,768023,960024,192035,640039,7,80214848,46159384,430204189,10919908,123744421,91960745,116605419,290816143,6,13888,416013,2944023,224036,32037,512042,3,144273623,25856095,940647,8271,1,97,3,293296279,397656025,113796138,1744898062,7,505536,768017,3904021,768036,1920037,640041,2432043,5,131644928,274378253,560477329,743472343,823697561,9314304272,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,5,206194957,903772760,169913637,128686632,105890730,24576069,6,13248,32013,64021,64023,32034,64039,7,69183552,43110805,62442466,72859875,16877092,133392037,189205671,1744897041,7,505536,768017,3904021,768036,1920037,640041,2432043,7,231343040,197205389,38762321,933834903,336428325,293123882,197294059,9314308106,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,5,258271872,522187672,591627169,43499682,801959909,1744896082,7,505536,768017,3904021,768036,1920037,640041,2432043,7,26754560,204591765,89901079,459433112,203508003,2490917,140177387,8675329043,7,2311488,26176017,2304036,9600037,3840040,2560041,10496043,7,260214080,665740493,190237393,313301911,29830115,546800101,678305639,8675332116,7,2311488,26176017,2304036,9600037,3840040,2560041,10496043,5,225652800,1123241111,737021272,276592994,349433701,9314306061,7,2974656,20672013,768036,10368037,8448040,2048041,9472043,7,221536896,190994701,555102417,1220694113,315398562,615024613,137315371,24576531,6,13248,32013,64017,64023,32034,64039,3,195008525,82169317,34744360,8675328277,7,2311488,26176017,2304036,9600037,3840040,2560041,10496043,5,94555409,352036887,374291998,63864296,71601451,1744896150,7,505536,768017,3904021,768036,1920037,640041,2432043,4,88579288,174012770,14155684,251454759,0,0,10,6215902744,493184549,6324872747,9707578985,14287795819,528812202,34883883,2690759144,7367457320,8468105835,1,658580417,11,7672079833,4359448041,15549310442,5736629784,5542848042,6788896299,2624624229,6187550697,4143516137,2370845224,1176902185,2,239167232,256882498,13,1403483685,9006081576,8555894315,10064021081,10706601565,7277573993,556374373,377825834,4663573097,6088833642,2233125483,6276672170,1105603243,2,122365312,918907011,13,3078903147,2247374313,2253592042,1192560153,83461673,16226719275,8073918057,15269566059,4001699690,1649101034,4163451370,5363538472,2265209451,3,251200704,79664001,281392835,10,1271133736,3263809065,3617642026,5312415275,12469413477,2082530921,1317795749,1614743717,1192544491,266857066,2,315058816,592344002,8,525805033,1571104297,9951004261,6169577067,1251236010,865577259,9328318955,742005354,1,338579392,14,4191016487,15697802841,6278784613,6748976745,4618810986,783431657,5407885290,15431186791,2691705193,3976542698,1052101161,2204289641,2135788202,2622773995,3,267423232,252171649,226660290,11,963909144,4747822627,15546177113,18844825189,6461646441,1285859307,5606009189,3272960363,1252678250,292461163,37571242,2,258850624,63474753,11,7338583586,8641926762,5095679850,323491817,3320080554,9164245355,5332543976,7460366826,939330153,1101638250,4304886442,1,802856320,10,5544707673,1661867625,6085850730,4030564266,1998977513,6953114152,1138141738,948947561,1662671530,214137579,3,538425281,69359426,222310339,15,3796465182,14312584744,1597867563,6637831785,5194999402,26359722,1889130473,687532011,545151146,1707858155,13209491945,11352660458,107215339,7916235304,636074601,2,173762049,105819203,11,3782899177,33338111513,3390055977,126694955,5033096810,3015694506,9126721895,4604013033,3338885610,3024062955,3314194984,3,117216001,439895554,739022595,15,3269068265,12208743914,4467152408,4042462761,4050310698,1737811560,8283342697,1958234088,179050475,1388800235,2172303722,190069227,5905431082,5983636075,3100904107,4,173798848,273616897,70967106,69193731,16,1671619673,3480942041,1662752233,7745947114,3247928857,8716547621,2477762090,329885288,104826473,5455046633,4737804649,304851306,344676906,2527435307,1137683115,2277362411,2,242631168,36651777,17,15456798185,4928370154,1690838565,2119288361,557499993,55973820255,2986137445,3803178858,7235385323,1636599978,885168361,1835186475,4393675113,110901611,8942799400,3862055531,345139883,1,233392385]
private theorem ok_25 : checkLeafNats true 21578 G_57 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,49713,24345,0,4,81136798849233118903314,128685373457450239036503,49431454453786459718656,81143155508174506265679,24,1376003,7,67776,32017,48025,368030,16033,32034,208042,61445,7,2496,6413,6421,3875,1321,7722,5163,326406,6,11328,17612,12821,62434,57642,19243,31104009,6,2031552,3136013,1088017,4800037,3264038,3072042,896010,6,52288,32013,64017,64033,32034,192038,1920042,7,22848,32013,384017,64023,32034,192037,192038,576017,5,54848,96013,32025,32033,32043,1920025,7,22848,352013,64017,64023,32034,192037,192038,576068,5,54848,96021,32025,32033,32043,2352034,7,221184,40012,328017,72030,192033,24042,96043,166,1,93,4608100,7,216384,320012,448021,896023,448024,256037,448043,96076,7,1536,1612,12821,3223,1634,9637,9638,198,2,89,93,147,1,94,430092,7,27072,1292,16661,49955,30757,53798,3881,960098,7,42816,64012,64017,192023,96025,192033,96042,51875,7,2573,6097,7127,2526,616,7338,3307,4224050,7,149568,320013,576017,448023,576033,320034,192043,255045,7,13965,32789,15319,44505,13797,28266,29931,149,1,95,54353,7,2752,7181,533,16407,14873,3626,2091,1152049,7,50496,192013,80017,224023,112024,64037,112043,48000113,7,216384,4672013,896021,26688023,1152037,6336042,1344043,25,366506009,1183277093,1125700458,1310180203,522331225,475125093,46695784,2426217945,2430305765,4173297129,25498125802,4553246249,6204749414,4866532970,1184016232,6466181093,147699688,2693802341,3774105962,1435609451,4218235305,4211481002,3330447914,474782251,4603341482,0,45,40960256,7,10944,16013,32017,352023,16034,96037,96038,4,286943705,370292392,11233770,177031787,98304512,6,1344,128021,640023,32034,96035,96043,7,136160000,50423309,1531601623,81449061,170077478,550455336,23999530,40960129,7,10944,16013,32017,352023,16034,96037,96038,6,749422169,113345183,251618021,682664,92480745,287715371,8705,1,97,7,105793792,116710285,200737045,575984535,111004121,22997477,72392426,40960066,7,10944,16013,32017,352023,16034,96037,96038,6,40254609,214040472,419338137,835560093,218044327,16643370,3072000514,7,216384,4672013,896021,26688023,1152037,6336042,1344043,7,90143040,304520842,162008337,890173463,482344985,312464743,75336874,98304131,6,1344,128021,640023,32034,96035,96043,4,65966097,239914455,139104733,9893026,8451,1,97,5,444428311,182271512,401416025,167950877,212183593,98304068,6,1344,128021,640023,32034,96035,96043,5,190026071,231197401,48697059,77233193,138818539,3072000260,7,216384,4672013,896021,26688023,1152037,6336042,1344043,2,237823333,132869227,36865093,5,54848,96021,32025,32033,32043,2,29998057,19525675,36868357,5,54848,96013,32025,32033,32043,3,5600680,12664938,98065003,6146182,7,1536,1612,12821,3223,1634,9637,9638,2,682829399,115802661,150532359,7,221184,40012,328017,72030,192033,24042,96043,4,60617817,26643682,48995689,27773931,122882184,7,22848,352013,64017,64023,32034,192037,192038,3,295120525,925444377,164799333,122884361,7,22848,352013,64017,64023,32034,192037,192038,5,85387213,1512275607,543425317,164617896,225206379,36866183,5,54848,96021,32025,32033,32043,1,58413419,247809098,7,444736,96012,1360023,576025,464037,784038,144042,3,382847257,126348133,66910569,122881096,7,22848,32013,384017,64023,32034,192037,192038,6,17347148,449391121,108567191,520525656,705962649,17792477,122884358,7,22848,32013,384017,64023,32034,192037,192038,4,87194698,55189713,862247127,256749794,122880139,7,22848,352013,64017,64023,32034,192037,192038,2,40103018,122898731,150529100,7,221184,40012,328017,72030,192033,24042,96043,2,561629273,35806506,36866188,5,54848,96013,32025,32033,32043,2,87002410,57946091,73728140,7,50496,192013,80017,224023,112024,64037,112043,7,175419392,927949,137188632,919583713,294092709,210314344,68649962,270336076,7,149568,320013,576017,448023,576033,320034,192043,7,84424960,68874321,190735650,161651555,89391016,234970794,23243947,73728525,7,50496,192013,80017,224023,112024,64037,112043,1,206693480,3473669,7,2752,7181,533,16407,14873,3626,2091,7,213044800,105558421,65616089,48355037,68024415,148413095,98217642,294912526,7,216384,320012,448021,896023,448024,256037,448043,2,138596184,43738585,61440263,7,42816,64012,64017,192023,96025,192033,96042,7,192823424,150855193,250493213,211574494,144707873,22292134,79523050,294912135,7,216384,320012,448021,896023,448024,256037,448043,7,102095232,575603978,265172255,159501157,77765737,15769578,35197291,3072000143,7,216384,4672013,896021,26688023,1152037,6336042,1344043,4,53662169,3686184,6376490,126417003,8271,1,97,5,1751121,540235607,371502873,162562920,24024810,6146062,7,1536,1612,12821,3223,1634,9637,9638,7,241516800,131188298,1816533,790810273,82551458,23943589,391326438,122880272,7,22848,352013,64017,64023,32034,192037,192038,2,175657896,333213738,54067269,7,24768,89613,166421,89623,115233,64034,38443,7,97008384,132028441,203821599,12958434,103884515,220216101,123223846,6145041,7,1536,1612,12821,3223,1634,9637,9638,7,279798848,206955149,412391321,1186094049,944353445,174201319,285744810,122884106,7,22848,352013,64017,64023,32034,192037,192038,6,298236736,716451530,16957335,478050,54970277,8144363,6144082,7,1536,1612,12821,3223,1634,9637,9638,7,53280768,258364364,131005143,38121368,259626077,473364709,165712043,122881043,7,22848,32013,384017,64023,32034,192037,192038,7,155726080,16494097,2364141022,1785591905,2052754405,356029482,32454059,122884116,7,22848,32013,384017,64023,32034,192037,192038,6,263550336,940742410,532257317,338909991,31151210,117509739,122882061,7,22848,352013,64017,64023,32034,192037,192038,7,226838848,53718093,797849297,356379159,233954338,63591269,195560230,270336531,7,149568,320013,576017,448023,576033,320034,192043,2,178312077,86202856,122880277,7,22848,32013,384017,64023,32034,192037,192038,3,43751185,287607014,60338345,6144150,7,1536,1612,12821,3223,1634,9637,9638,5,55550549,623660249,280264159,342662697,259691,20890135,6,11328,17612,12821,62434,57642,19243,2,91452773,27081387,0,0,7,16536954457,18243999333,16988714601,4648978793,4678183464,2074675755,301972139,2,258668800,270793537,11,205075946,2570860074,17543611993,19816732261,9149646443,5183576425,2011781482,1120823659,135129640,810912297,770087529,2,384798978,130743617,12,88220761,2234316330,2074445414,7405053545,317933737,3446487466,1174854059,4169169449,799824427,1801472617,7975791211,1940003498,2,98429506,405421315,12,1139492325,1583396330,8086836761,10303620713,2087831147,410523813,422492330,1743411752,9363417643,18377321,106801771,3840068331,3,302694850,36647555,234507713,10,12198880857,15900997221,2970707561,3123902058,17315317355,5363406762,1360296101,440060074,2490374698,6580472363,3,410768834,173576451,516113089,6,10966730217,3758503402,9048098393,8378816101,1979263146,398395753,2,507564866,14430019,15,27637904985,6585763429,23662810729,28612273770,8486069867,113060201,5178857834,202029419,5237893673,4542896745,8915307114,2507938411,3574225578,6116919979,4307450603,3,131591938,550693952,63198209,11,393340393,2893825579,44614153817,41632204389,13473879657,1095911019,1186346986,11331475813,1614944683,967342698,1013332651,2,11557058,131434880,12,6884529704,2108876377,19618166373,2499876457,7351158378,4109125227,511760554,6575221093,7560571241,2417404459,1278999146,422640235,3,419519362,79275136,68444867,11,540152682,1053447720,7131956825,669095529,7423760936,233155113,2990647850,3815234153,1772071531,1012775595,947993323,2,392047360,158724483,14,633132521,22985885209,8811714078,570287650,2243401259,36739860057,5951858277,19907925609,19850626667,239638693,1643796840,3338533416,1427724907,1733610155,2,922002048,390316291,13,2666677349,5020722665,7788451306,4242560537,7266809385,12802934378,19441493611,457238698,5308283369,13144758824,2688408171,5371341483,5636307691,1,92662401,15,397050537,3371562089,8405546474,1430091243,9819756057,7639737896,13164078696,2781611625,3098269291,2187233449,7671400808,211196266,1384331627,3401046570,1401526827,2,31754242,145602689,17,1043686249,1150288746,3067422185,3059193322,8815531550,1334687275,2198062681,299968101,751429222,3260741225,4557665898,3231398245,2922809705,7109138794,527178091,2146970024,1109891819,2,134251842,205428864,14,7633303017,6831355370,508950041,3647133225,4108621354,4299355737,1935865445,2643805801,381978981,2179799398,8489974121,3106756970,7502580264,282999403,2,289340544,500673]
private theorem ok_26 : checkLeafNats true 21578 G_58 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,0,0,0,3,55247298938754781600779,149358800257524620192807,114069650312370544847914,21,7552003,7,321088,576017,512025,2432030,768036,256038,448041,38405,4,1728,6423,6431,6436,960006,7,32832,64017,192025,192029,96034,96036,64039,116096009,7,8181696,11072013,9792036,768038,12096040,6016041,17408042,3776010,7,240576,192017,256034,704038,160040,160041,32042,2688042,6,54336,16013,416017,48034,192040,288042,384017,3,36672,64013,64039,358425,7,6592,64013,6434,6437,6438,19240,32042,58948,7,5696,15385,2589,5155,1316,37159,11562,384034,3,36672,64017,64039,166,1,93,83300,6,4288,3223,9624,6435,73639,22442,294476,7,7872,76825,12829,25635,6436,38439,57642,198,2,89,93,147,1,94,1561612,7,101952,89634,115235,102436,64037,64038,166442,18944098,7,1049792,1344017,2880025,6272029,832034,3328041,1216042,1114019,7,13901,121169,54563,86628,234535,116584,148649,384050,6,13248,32013,64017,64023,32034,64039,1733,5,471,537,227,356,233,149,1,95,20,1454527972,1684874786,1474586147,139413032,8231265890,10245150314,4853565282,3164485480,4315580266,215451812,422533289,2146478307,1194871018,2351458597,566642984,3059534121,1023613226,59714088,237955625,145037994,1,62628480,43,3277056,6,1152,4813,3217,19223,1634,9642,5,127790553,24236388,243898279,237956136,149586345,9011712,6,192,51223,12825,19235,57639,12842,7,120171712,584510221,500550161,101177890,21837030,107123049,250431466,3276929,6,1152,4813,3217,19223,1634,9642,5,418999065,565553503,76129187,103842340,2548074,983040513,7,104256,512017,1216023,2112029,2432034,3264041,384042,7,153067008,687960535,24530073,36972450,184717349,158616806,62265514,3276866,6,1152,4813,3217,19223,1634,9642,5,137867096,377882137,916796765,35844388,45260778,39322114,7,9152,32013,70423,44831,70435,12837,140841,7,70983488,1049640023,275920280,661789849,733214621,30534309,77223142,9011331,6,192,51223,12825,19235,57639,12842,5,323875479,389384669,75176994,8509801,137548778,983040259,7,104256,512017,1216023,2112029,2432034,3264041,384042,6,37800281,7591453,122040098,679648743,33971241,154115306,9011268,6,192,51223,12825,19235,57639,12842,4,260792279,166145695,895522,188099493,39321860,7,9152,32013,70423,44831,70435,12837,140841,4,277721887,218787683,72101,130882729,3769413,7,5696,15385,2589,5155,1316,37159,11562,2,59674403,4744362,24580357,3,36672,64013,64039,3,65871448,125595747,191427689,18843782,7,7872,76825,12829,25635,6436,38439,57642,7,6718144,958907223,416721817,305874402,345145636,224168677,77816874,24580359,3,36672,64017,64039,2,29292835,42854441,22939784,7,6592,64013,6434,6437,6438,19240,32042,3,73139106,315371365,244550889,22941961,7,6592,64013,6434,6437,6438,19240,32042,6,260340119,658249375,67386851,372484325,56306664,404626345,3770503,7,5696,15385,2589,5155,1316,37159,11562,3,10530525,68520162,44352617,966657098,7,1954624,288013,1600025,416034,640038,1024041,2688042,3,302442969,43075747,52362154,172033096,6,54336,16013,416017,48034,192040,288042,6,205507289,1292959901,154725410,240795366,566647849,168674986,172036358,6,54336,16013,416017,48034,192040,288042,7,6073856,71953613,224237777,773409943,296892834,83330277,298655462,22937739,7,6592,64013,6434,6437,6438,19240,32042,3,122189581,364943769,355360031,24577100,3,36672,64017,64039,2,344835993,64103592,24578188,3,36672,64013,64039,2,26177956,2263593,49152140,5,33216,128013,64017,192035,192041,7,201462336,142884049,13740055,209031000,71010969,296655774,25112999,24576076,6,13248,32013,64017,64023,32034,64039,7,85087552,75062673,142222174,108144034,57427556,7876582,108949991,49152525,5,33216,128013,64017,192035,192041,4,110297681,35756962,270078696,23214825,98304077,7,79872,152013,272017,224023,136034,384037,48042,4,20644952,87892712,45662505,12451882,113049861,7,101184,128013,166423,358425,307231,12837,166441,7,214946432,35073997,60537177,5943518,101549666,190860644,82072678,5325326,6,4288,3223,9624,6435,73639,22442,4,72574936,12323545,352873437,5451172,1212416263,7,1049792,1344017,2880025,6272029,832034,3328041,1216042,7,181953216,207174809,367252125,124999394,89632100,61953573,43981926,5324935,6,4288,3223,9624,6435,73639,22442,7,102212864,48224729,383940317,49396575,78994020,108510693,25397801,39321743,7,9152,32013,70423,44831,70435,12837,140841,3,23339295,116289383,171669225,983040079,7,104256,512017,1216023,2112029,2432034,3264041,384042,5,204667417,35237282,6920037,170420713,62007082,18843662,7,7872,76825,12829,25635,6436,38439,57642,7,205902400,225898449,378294626,155695782,13192168,472135721,211098602,22937872,7,6592,64013,6434,6437,6438,19240,32042,1,285550248,6144069,7,4416,27223,38425,4831,1634,14435,12839,7,72128064,330981785,197292701,136994659,1736548,117766437,292553127,18842641,7,7872,76825,12829,25635,6436,38439,57642,7,299623040,354403405,90633041,598318807,170021080,55560419,127787754,22941706,7,6592,64013,6434,6437,6438,19240,32042,6,328229824,363165335,821025944,306421282,72510885,51571498,18841682,7,7872,76825,12829,25635,6436,38439,57642,7,38674368,447117783,502611480,331414617,2282786,259375907,231029674,172033043,6,54336,16013,416017,48034,192040,288042,7,229273408,638186317,212683665,250523543,718012197,87684710,145156329,172036116,6,54336,16013,416017,48034,192040,288042,7,214572864,368989207,654176408,58791837,243064675,297583399,227660586,22939661,7,6592,64013,6434,6437,6438,19240,32042,7,309044352,287953553,31843421,515545826,269760995,584455465,271196010,24576531,6,13248,32013,64017,64023,32034,64039,3,25351181,517166751,121989544,0,0,10,748426850,6900946538,2237683561,605202600,2109155561,4666198313,9334180138,15477369384,3586890281,3540179626,0,6,15038735971,8903415401,1158833770,3060091050,1005168868,5005732522,2,344564672,322868353,15,1203570216,3093046826,11109520985,23711200861,9048786787,8989980516,3486689443,3038894312,723724582,775293226,142428521,5765573162,794057321,2590231146,1460636330,2,476340736,299820738,12,2340066841,9932121693,252454499,24434853482,14765881194,1959892969,312551587,10204707048,833902953,8189663784,13645330985,9382353578,2,180951488,17211714,13,2531644962,19362895459,8602617449,20707288936,17536264042,1003042793,995350691,425547940,4810741925,847169706,4812085736,3999099433,5221407402,3,663932032,49440386,749837249,5,5946689130,385697641,1662748836,944273578,1733540073,2,392317248,640403777,11,19449538137,1174173284,8227800682,11606915044,502704296,2062612708,1906473192,4319181033,3393390890,5001882154,9262373481,2,329624962,183018497,12,4048598568,564057699,14408963685,1656206954,12951390186,15653033,137005284,1321027816,1849555242,4317305194,3247884713,1263344234,3,156295168,84510722,67675009,13,3914044962,3253155368,1585444451,6205597284,6922106728,240138403,1005889706,385140968,1440069866,2485897512,1463814506,1563785768,1591667370,3,565234560,55041986,214216257,10,13110441561,1837201000,1764951912,3736221604,426289321,4315588835,406669608,10261133864,4791700009,4420278954,1,291645890,11,4121818717,3336775267,3974903972,2821220522,4429670695,1558001961,2413582696,2370713962,6331456040,10543487529,1713351338,1,352892802,13,684996138,6080886372,5379368551,5590161001,1599543268,1888958628,2585884905,4710533354,6347569447,155933224,496966185,4057918058,155503274,2,268248066,231422081,17,10215052761,1811154404,583521890,6757033576,5031302761,2627049322,5134829544,4876728297,362784932,1361160420,1942219050,2441603432,3006515561,1533917674,3520170536,9340455465,3191421545,2,153248320,93055809,17,519063012,3558094367,4247926361,4710745693,562349673,1834595946,1287063394,5788313448,4155926499,2887120868,1423468710,1603025124,612911337,3579410725,1045879081,1063766442,202365482,1,119316864,17,6390392292,7257290329,1710650985,15737198186,7468103524,1099606180,257870051,1078450408,10816559338,2296645929,4065437994,4547590504,2929203625,4209330666,9721039400,2477283946,1904110250,0]
private theorem ok_27 : checkLeafNats true 21578 G_59 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,0,0,2,38653297329861375591433,129771828293352973392980,21,9523203,7,489792,294429,486436,1612838,268840,934441,1715242,4101,5,192,543,548,293,807,1011206,7,39616,256025,377629,70435,108838,102442,19243,1781769,7,127552,212505,110116,312357,56358,291880,102441,46090,7,3008,6429,10918,3240,2601,682,8363,337962,7,6976,117784,28189,46118,43560,17961,112683,2534417,7,249024,179225,1075231,102437,332840,307241,320043,2534425,7,51648,512025,537631,473637,588840,153641,371243,435268,7,41792,76824,256025,51229,115235,64041,12843,1689634,7,165568,102424,704029,76838,166440,217641,281643,166,1,93,435300,7,21824,166424,192025,38429,140835,102441,64043,88396,7,1728,27544,43545,10915,8997,6438,11563,198,2,89,93,563219,7,3008,124825,35231,92840,22441,86442,57643,883212,7,55872,70424,121625,140835,64037,108838,19243,128098,7,7232,12824,12825,51229,12838,25641,25643,182435,7,1536,19224,35229,6436,24040,22441,11242,537650,7,28352,51224,102429,64040,51241,38442,217643,102469,5,448,38425,25635,12836,25641,149,1,95,27,2207051800,3436732441,699125795,1600618533,264646694,1763414059,3840837151,5309658659,2319910437,6698780198,103433768,11227244133,5768107622,2066933352,13423658603,22871537515,5189941221,3296532709,964028648,198080745,9260497195,924748133,437152107,1268746662,668203433,6265170347,23653468907,0,42,144179456,7,72768,345624,422437,153638,51240,294441,985643,5,108961945,30543460,157911208,104748713,205265002,27853312,7,1856,38424,128025,25629,166435,140841,115243,7,184580352,95625496,84900837,497379752,309388393,148720938,579478699,144179329,7,72768,345624,422437,153638,51240,294441,985643,5,373574809,174505823,74476131,172215268,20052901,131072513,7,24896,25625,499229,140838,396841,89642,780843,7,165663488,93985432,432307225,467843493,614174503,17082665,452565291,144179266,7,72768,345624,422437,153638,51240,294441,985643,5,219865944,398877657,655906717,87629731,14301668,60621314,7,17984,51231,64035,140837,217641,89642,76843,7,74800128,1578322776,958610201,149484579,110276646,825904359,1198903147,27852931,7,1856,38424,128025,25629,166435,140841,115243,3,557419160,3056617,550076011,131072259,7,24896,25625,499229,140838,396841,89642,780843,4,164269016,463991193,194860189,254682219,27852868,7,1856,38424,128025,25629,166435,140841,115243,5,185407395,315610533,187825449,113233130,216208939,60621060,7,17984,51231,64035,140837,217641,89642,76843,3,239474853,60267753,95172778,27853893,7,41792,76824,256025,51229,115235,64041,12843,2,32316456,147885738,162205957,7,249024,179225,1075231,102437,332840,307241,320043,2,159200152,112180650,5654662,7,1728,27544,43545,10915,8997,6438,11563,7,14700992,19636760,795487961,230603619,408521829,543956135,567957931,108138759,7,165568,102424,704029,76838,166440,217641,281643,1,58826090,162203784,7,51648,512025,537631,473637,588840,153641,371243,4,29455845,8515814,362385192,317484777,162205961,7,51648,512025,537631,473637,588840,153641,371243,3,242833432,238063721,206711787,27854983,7,41792,76824,256025,51229,115235,64041,12843,3,46137897,38785450,160338475,111412298,7,213184,320024,409625,243237,256038,115241,345643,3,277515353,1533796,59334565,21627976,7,6976,117784,28189,46118,43560,17961,112683,7,33846016,111837465,1656110941,403837541,562285990,632537897,479807787,21631238,7,6976,117784,28189,46118,43560,17961,112683,6,165215517,288981670,50918760,127122025,121749098,1243264043,162201739,7,51648,512025,537631,473637,588840,153641,371243,6,3382400,718383129,904582367,17423587,488710501,273037547,108135500,7,165568,102424,704029,76838,166440,217641,281643,2,156270681,46005478,162203788,7,249024,179225,1075231,102437,332840,307241,320043,1,98404825,253952140,7,220864,704035,691237,473640,972841,601642,371243,7,214503232,365035288,6336741,22936550,44589800,82883625,179014123,34406476,7,28352,51224,102429,64040,51241,38442,217643,7,100531520,63212505,70212765,129079140,211305062,210221098,393182379,253952525,7,220864,704035,691237,473640,972841,601642,371243,5,215736024,331894632,170208873,10068714,305294891,14745861,7,13632,51225,76831,12837,12840,38441,25643,7,204553792,325897176,379831129,221522084,419571429,206151591,541807723,27853326,7,21824,166424,192025,38429,140835,102441,64043,2,184559896,34891622,8192263,7,7232,12824,12825,51229,12838,25641,25643,7,173055552,274821784,185806681,350977885,141525861,157113830,235144299,27852935,7,21824,166424,192025,38429,140835,102441,64043,7,120375488,68741400,633253337,148305117,318629539,65481764,39341222,60620943,7,17984,51231,64035,140837,217641,89642,76843,6,130767513,31679076,60787046,33396840,130270825,272218154,131072079,7,24896,25625,499229,140838,396841,89642,780843,3,67299560,213094761,269529451,5654542,7,1728,27544,43545,10915,8997,6438,11563,7,209061504,1039923800,950776422,1141216551,259494248,521862953,1691256171,162201872,7,51648,512025,537631,473637,588840,153641,371243,3,591211365,97288360,222896810,4096069,7,3136,25625,12835,3237,16039,6441,12843,7,69185408,600550936,515738521,330928740,147259237,122031078,1103835051,5653521,7,1728,27544,43545,10915,8997,6438,11563,7,340050496,20341976,1160306917,471177766,407319657,544867498,476215595,162205706,7,51648,512025,537631,473637,588840,153641,371243,7,337639936,885667928,443911001,93769379,573361445,1104046951,1012515499,5652562,7,1728,27544,43545,10915,8997,6438,11563,7,24150464,1467120024,836678937,351725731,230514661,353754855,675520875,21627923,7,6976,117784,28189,46118,43560,17961,112683,7,266584768,565570777,1577574821,630418280,442365865,773656106,532493931,21630996,7,6976,117784,28189,46118,43560,17961,112683,7,230287296,699724632,241446169,117494755,318078181,569463015,161721515,162203661,7,51648,512025,537631,473637,588840,153641,371243,4,389910656,513349912,63961128,1322307883,34406931,7,28352,51224,102429,64040,51241,38442,217643,3,268037477,155247528,188485226,0,0,13,377136664,2878830179,1531876966,521725547,2037516521,22993189,1496025387,328653158,17144564264,11874802217,4837083690,10889263659,3268909739,1,90216704,7,1072219672,9075414629,2952825061,1957763302,363936036,5162445163,375954025,2,628944448,10305281,12,2292594201,9365423652,7460054630,621680233,650963171,2421565672,5212199206,4703226213,8972228968,10581346665,2257775209,2464918187,2,73200640,242577025,13,4860536358,2315126371,5630142053,8160446059,2042661094,13303544168,10568399210,6264551787,8292100523,3095677480,4117850665,16359594538,13396794026,2,87358720,139823681,12,5352605224,2768811609,1698276964,15081879141,2709386857,19588372074,261404969,928631145,13724506475,1864157737,1713039914,3828181674,1,612397248,9,6156641816,13785794137,5645473381,6032746795,2189187434,1645496747,5096860200,1417398827,4702059114,1,640836928,15,4784363045,7635105369,4295947876,707225189,1186924134,11143886693,1569532196,9696524581,1252886886,5123451302,169310632,7375514155,1111980649,1367960170,3743787627,1,398005761,15,3222025763,6578415144,132572714,6205449817,33479906917,3210778472,412788965,704932073,12855937381,9791342950,2064947625,1016605098,7564003755,135113259,319109739,1,280454465,11,4659955240,3670017579,9739925081,579860063,773154404,1030481509,1268390184,283302245,2915735910,5668522347,784689578,2,318956416,200114625,14,1756214821,9054144040,2529130025,7205525081,5907896549,641988904,4699003243,8766761384,4137945640,16710302250,228657769,285293162,725617322,3569859307,1,320641665,10,677635609,12388181546,4013242603,2676783403,2594363750,1871165800,1258006954,8404359720,9741638185,6357912107,1,500351617,12,4394128921,1000019492,6850147945,3485587301,1122064617,77596969,3255101802,13865613864,4218878505,2310556202,11966638635,1913547370,1,364908929,19,655341080,585143844,12401329701,2152617561,13013517928,7209039465,5533496939,1759602984,2015635753,1712351531,8770251112,9217198441,419510634,2884401705,2701597226,2591767145,6042233450,1629076138,2666695339,1,159757632,16,146548265,2976691755,3721393765,6141859432,4110563176,860207331,260389092,3789224165,9847032101,565471654,5692582312,3135531433,1689270825,933673514,4276943403,1693661866,2,5468800,95546497,14,15536764441,2102691363,620295716,16415864409,2034489579,48838953,1905072427,4333930854,5151574376,2664429931,8375630376,6732425769,5536471595,1079495274,1,88471041]
private theorem ok_28 : checkLeafNats true 21578 G_61 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,0,0,0,2,33270555967005675645961,97384211346735542871101,21,6208003,7,335296,32017,1072038,16040,320041,1264042,848043,4633605,7,203712,320013,448021,473635,25638,422442,1382443,9696006,7,308544,920012,608021,216034,576035,1440038,2112042,22912009,7,1643328,1376013,2720037,2240038,1280040,320041,3808043,23072010,7,1456704,1248017,1584034,208037,4464038,864040,1008041,18457642,7,250304,3520017,563234,2124837,1587238,307240,358441,4320017,7,415104,680013,88021,48023,72035,120041,240042,7859225,7,129344,1088013,307234,947237,563238,409640,256041,8640068,7,817728,80012,1616021,96023,144035,240041,480042,34560034,7,3302592,1024012,5056017,384023,576035,960041,1920042,166,1,93,192100,5,9024,16012,16021,48035,48041,57984076,7,919488,1280012,7616021,1536034,6528037,5376038,768041,198,2,89,93,10560012,7,661824,16012,416021,16034,1312035,736037,1376038,252179,7,16333,9113,13410,26918,8616,18089,45994,11136098,7,574272,1376012,512017,480034,192038,1728041,384042,8768035,7,86976,512017,1152024,544040,384041,992042,1152043,768050,6,30336,40013,112017,160023,56034,48042,11904069,7,15552,320013,1984021,1728031,576041,576042,2688043,149,1,95,23,210722850,1355571238,9752122022,492618595,693093465,3722011747,366240870,2513007722,1403585643,1551537506,10660709859,13564655205,2541827933,175876258,1994025123,3785603238,10107881701,4230482278,3885615466,18957306219,361105830,2922539433,883231272,0,41,253952256,7,76608,256017,1216023,384034,960037,384038,384041,5,60677913,284481448,23306729,271217706,67267051,2728448,7,3221,17303,413,4451,4583,425,810,7,143166144,235579917,359284369,161164898,277939813,53162918,226492201,253952129,7,76608,256017,1216023,384034,960037,384038,384041,6,720449817,501645535,118532643,87053797,10156776,167687915,294912513,7,20928,176012,224017,576023,624034,768041,96042,7,153092160,15945869,370549847,42067353,62810783,16424290,112396389,253952066,7,76608,256017,1216023,384034,960037,384038,384041,4,506785048,543681561,976763165,26407273,30720514,6,6144,40013,8021,48023,72035,120041,7,43328,596660684,136026961,998868447,310483938,432898149,564998889,2728067,7,3221,17303,413,4451,4583,425,810,5,136192977,239678871,207268056,46389922,21164387,294912259,7,20928,176012,224017,576023,624034,768041,96042,5,87709911,502139865,312862109,3148898,20800163,2728004,7,3221,17303,413,4451,4583,425,810,6,297128215,76730722,410397733,14878760,3745833,140506026,30720260,6,6144,40013,8021,48023,72035,120041,4,193109541,13483305,209533994,32252843,552961093,7,817728,80012,1616021,96023,144035,240041,480042,2,24177315,131145194,276484357,7,415104,680013,88021,48023,72035,120041,240042,3,62032856,48140643,103589738,3710978182,7,919488,1280012,7616021,1536034,6528037,5376038,768041,7,28927756,391642263,721357273,209661599,219173986,176935651,230969189,2211844359,7,3302592,1024012,5056017,384023,576035,960041,1920042,2,4560681,48171946,502990984,7,129344,1088013,307234,947237,563238,409640,256041,2,72943397,166522729,502993161,7,129344,1088013,307234,947237,563238,409640,256041,4,47663000,336285283,457712937,194592874,552962183,7,817728,80012,1616021,96023,144035,240041,480042,2,34996578,13377897,1236993098,7,2214208,608012,960021,1696034,3584037,3520038,3264041,3,457070233,97455715,50072101,1181287496,7,250304,3520017,563234,2124837,1587238,307240,358441,7,3557376,1165654346,124965137,6922594,174363814,391870569,164090538,1181290758,7,250304,3520017,563234,2124837,1587238,307240,358441,6,62825421,185869713,581933026,150599589,72324198,115016553,502988939,7,129344,1088013,307234,947237,563238,409640,256041,5,73859021,913432345,573066725,246179304,364099562,2211841100,7,3302592,1024012,5056017,384023,576035,960041,1920042,2,242421401,91136038,276482188,7,415104,680013,88021,48023,72035,120041,240042,1,196514347,49152140,5,33216,128013,64017,192035,192041,7,213562816,70698954,137522833,131064098,67659555,86948709,167040233,49152076,6,30336,40013,112017,160023,56034,48042,7,78432960,101982474,29291857,43664994,44017379,311700838,385057386,49152525,5,33216,128013,64017,192035,192041,4,133498705,14542242,262385064,61364265,884736261,7,678336,2144013,1408021,576025,480034,1920041,384042,7,230353408,130521740,126536985,83511327,123712290,262333221,487993323,712704263,7,574272,1376012,512017,480034,192038,1728041,384042,7,179927168,90020044,110984401,196803234,133795749,46586598,361027819,12288135,5,9024,16012,16021,48035,48041,7,96336704,153836565,11147807,233895906,114194659,10734634,555851947,30720142,6,6144,40013,8021,48023,72035,120041,4,132854297,58708393,123192746,144774763,294912078,7,20928,176012,224017,576023,624034,768041,96042,5,401991383,232768729,85384994,99583717,93522921,3710978063,7,919488,1280012,7616021,1536034,6528037,5376038,768041,7,169728256,444940362,181058065,1155178455,13395874,630140134,225363369,502989072,7,129344,1088013,307234,947237,563238,409640,256041,3,6648024,427595429,228108200,39321669,6,21696,44813,115221,128023,44834,38442,7,49537216,7629517,161645717,86034210,117309411,48197285,176083750,3710977041,7,919488,1280012,7616021,1536034,6528037,5376038,768041,7,337901632,193346509,62662993,41054178,714000293,145387302,336452073,502992906,7,129344,1088013,307234,947237,563238,409640,256041,6,309014848,531373834,963093847,212535394,698457189,45164582,3710976082,7,919488,1280012,7616021,1536034,6528037,5376038,768041,7,63183488,95405589,257371351,690744856,80367133,255259299,117019878,1181287443,7,250304,3520017,563234,2124837,1587238,307240,358441,7,244114304,746013581,247662801,57248930,893308837,83991207,239557097,1181290516,7,250304,3520017,563234,2124837,1587238,307240,358441,7,172754560,1016880906,630395863,773949720,356586335,4937058,249308837,502990861,7,129344,1088013,307234,947237,563238,409640,256041,6,316539072,128188298,2101345239,215540386,514274022,474316712,49152531,6,30336,40013,112017,160023,56034,48042,3,286258405,40957160,139232298,0,0,11,8530400866,3433006691,7267587686,4298892904,1277085866,170830051,32008555,7487502888,2154273321,5460163114,1254386282,0,9,6258550251,8650753637,1924921571,2988050661,4812560614,654035302,3463870826,5887629675,2313095787,1,462004288,12,9140196953,1793357414,2617837414,1098139811,1399888099,5765130470,1177594088,12406475109,7882991977,3465951594,21073668523,1976068651,2,64915392,303839105,11,3316880994,4496000611,863262953,874985707,11892414824,9279764842,2643806760,2603674153,20367002154,3534535274,12776180394,2,151341504,137011201,13,11288745561,24463009381,28863477354,3349886571,2457278627,3436910757,1509189803,1934076134,6412999209,7018359338,2754349611,7098956458,5890366123,2,910940864,43205697,8,7328794201,1175049829,3798710115,125536419,3605301608,2971793770,2427787627,1247140392,1,315698944,16,36247991897,16735323747,146880102,43604743787,7961401323,199239848,2732513507,1489742053,580872424,16655538411,15389874539,3970714022,957421992,1784846953,353376938,2395814635,1,194313025,13,18752427609,34757838437,1633667301,2802804969,1185888491,14587283813,6064912742,6903359851,1549527466,728943145,534489707,11366935211,1143139051,1,167967297,12,10593404505,3959653987,4344378981,7934244459,822483107,315033770,4628441259,2206210278,5003123045,648853930,7493073323,6940875307,2,417116800,375632193,12,34946217561,18312283747,5436962410,8471840363,1502328680,737142955,4060289251,1578789093,5140564520,2280081962,2274409130,5104667307,1,97989953,15,11451516458,7504721497,6972900963,6761571947,2544961699,6358894763,1195952357,2062084326,1306974565,2040338792,620210602,8044821032,9815366185,52312618,6470261355,1,466018497,10,2303473177,5111621226,10753533547,4438329515,624826601,1457551786,9085385256,2516683305,3507247658,3261241963,1,610206849,19,9470826,58893401,12419237355,3027637803,8681195112,11627685481,1212180457,1413564586,4328175973,5424048488,9823234409,4350052714,5234010475,1029192233,1014565418,8263203371,7692540522,5850528363,647019178,1,41343872,18,6896723435,3446769241,15750891109,1367697003,1498842981,907163817,1044011235,8436218085,1008330985,118733158,2344552810,17378589035,2246490534,461511080,2348890537,61159976,826956329,2008091242,2,27178880,78246913,17,5982606827,889873955,672060971,15739463257,3218487141,2340829349,2856945893,938678502,1521436905,10271242598,3258968424,996997482,1634781609,9064540712,5831559721,303131178,5623855723,0]
private theorem ok_29 : checkLeafNats true 21578 G_62 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,0,49271,0,3,100078976167243556111434,99362609481509833163907,85804544373996821984277,24,384025,3,9792,64013,128039,29952049,7,944832,224013,3200020,12768032,2688035,672036,96037,384042,3,9792,64017,128039,166,1,93,384076,3,9792,64021,128039,147,1,94,149,1,95,1228898,7,33984,281617,102421,268825,307232,153633,38436,1920081,6,83136,128013,64021,384025,192030,576032,163,2,88,94,307203,7,9408,35857,20500,84505,61470,30752,38436,198,2,89,93,1792006,7,34112,192017,192021,256030,256033,192034,256036,768010,7,45504,112017,48020,240025,48034,48036,320039,244,1,91,640100,6,27712,64021,128024,128027,64029,64032,89605,5,3904,6427,12831,6432,12836,197,3,88,89,95,368652,7,25536,2577,23061,7714,30755,15396,143399,19209,7,1152,3220,1944,5785,1956,2917,4199,153650,7,5184,2577,17940,15387,15389,30753,7714,115234,7,10304,16017,9629,3230,6432,12833,3236,2688068,7,233024,448021,64027,128031,64032,448033,128036,960084,7,25344,8013,160021,48030,48031,288032,120034,22,2770350110,27787295,5172327518,269337823,1692419348,373503256,651732259,2962027815,14664140253,1398564318,3689432548,852825630,13691102751,36256343591,182663071,2986760098,638912421,2723817439,1386985635,9526118567,1242339555,1898920231,1,147696000,43,78643456,7,33984,281617,102421,268825,307232,153633,38436,7,172841280,319697873,113011352,685172569,205405790,89408868,372793255,24576129,3,9792,64021,128039,7,63126400,756268243,485590679,300235800,85983902,220979618,200292579,122880258,6,83136,128013,64021,384025,192030,576032,7,199352000,131830027,374379411,110929817,73201819,310794846,70206176,24580099,3,9792,64013,128039,7,297810752,354554381,926560151,46917849,125602786,159834213,226729831,40964354,5,59712,64013,64030,64031,64032,4,120051032,399405085,45395940,456450151,9830468,7,5184,2577,17940,15387,15389,30753,7714,7,50330752,927440907,566992593,633687449,187576802,83109988,243900517,24578053,3,9792,64021,128039,7,238422016,93917139,839607128,939606304,91341729,582713826,4862117,24580102,3,9792,64017,128039,7,204655744,83025620,1923257688,1188528545,823700578,484615525,55264743,24576263,3,9792,64013,128039,6,652407181,457722263,769504536,50888665,386979166,206026855,24576264,3,9792,64017,128039,6,496224721,427397527,448903070,173596705,239434914,419124263,24577033,3,9792,64021,128039,6,209109824,505304331,639058329,1034200608,68335457,603653991,409866,4,128,3233,1637,1639,4,472528728,694259166,69281828,516180199,1916928132,7,944832,224013,3200020,12768032,2688035,672036,96037,7,137869888,83696205,187876241,136106073,386757150,368117920,125423396,49152075,6,40256,64017,64020,128033,64034,256037,3,28589393,387417176,522756903,49153035,7,10944,128020,230424,115225,38436,153637,51239,2,161741977,299145309,8716,1,96,7,1847288079,191607255,932052697,417701853,505151520,133858914,550948069,40962180,5,59712,64013,64030,64031,64032,4,296969880,454402137,11476643,28909092,8269,1,91,5,577489559,57464152,143215971,93762917,697187943,8714,1,91,7,162493312,231900305,4863320,409217566,469331617,15478947,224039269,40960128,6,27712,64021,128024,128027,64029,64032,7,51564224,41941080,47556953,1014713185,80500067,266225124,195116453,49152078,7,45504,112017,48020,240025,48034,48036,320039,1,37603175,1228942,7,1152,3220,1944,5785,1956,2917,4199,1,13909848,24576143,3,9792,64013,128039,5,178139469,313772823,296015833,18798879,107869669,61440066,7,25344,8013,160021,48030,48031,288032,120034,7,76038464,939235403,32127256,137650073,158072349,143796195,28541476,19661326,7,9408,35857,20500,84505,61470,30752,38436,2,137417305,24486503,409744,4,128,3233,1637,1639,6,24896717,93959256,244393113,491071775,28534948,58508325,8720,1,97,7,135642688,28716053,214223191,492437849,208706911,43794020,1239589,49152145,6,40256,64017,64020,128033,64034,256037,3,21017,68450591,9740325,8274,1,97,5,172966551,231666328,406372249,5912603,109375455,8467,1,97,4,488454295,171610395,57238429,64929059,24577041,3,9792,64017,128039,7,247739840,1927832395,176524628,87957016,234292129,405492645,733791527,24576084,3,9792,64021,128039,5,62138769,212778261,127785431,330931160,23417369,24577109,3,9792,64021,128039,3,18276992,134681246,994761191,409676,4,128,3233,1637,1639,4,7038872,692078361,931632989,39239454,24578059,3,9792,64013,128039,7,265467904,71509005,52794516,1598771169,63507810,90296995,166945829,24577091,5,44352,64017,192025,96037,32039,2,102039,217186585,9216067,7,9088,8020,48025,40033,8034,32037,32039,2,14176791,593628248,1916928523,7,944832,224013,3200020,12768032,2688035,672036,96037,3,53915863,18768797,4422375,122880515,6,83136,128013,64021,384025,192030,576032,5,345043481,460954463,86324003,19657316,248298341,8461,1,96,5,145817367,186360216,165206809,519980127,81531237,24577110,3,9792,64017,128039,3,324667735,665200536,1019973273,24576087,3,9792,64017,128039,2,148861457,7457821,7377152,7,10304,16017,9629,3230,6432,12833,3236,3,435234527,81259938,112255075,0,0,12,12807476569,5754029535,1355658776,6673671709,3826845219,2538305113,1953424995,25591482215,34795833246,21097265063,9957873959,18558179815,2,57925953,135318786,11,2274919908,1700345368,20797273625,8328066589,22218511911,25370629727,10122135141,3879204455,32221480927,15095777575,5735631335,1,425676544,10,239842151,2135680483,5371377176,51878024743,3473675865,2355119719,2718480221,19088062302,22117758887,7201736999,3,331495680,314551681,234695170,8,324486681,419882525,114275874,17359205927,2499827289,14240999327,60365031,18281064935,2,526556544,310151874,14,7291241831,18299631064,3155129829,46203205095,12918556185,42266396189,67233232423,51838572127,2568472167,2195703645,10848126879,1407354788,2842093927,34349783527,2,905218624,305721026,10,2853221223,3075081700,16367760871,22393464349,3651647065,3957524071,10852435806,10314233831,13530831207,8068585959,2,388346944,88656642,14,5822133593,24192685528,17323402779,98276899,5534631513,12787287651,240469605,24889191,25183975391,3304650724,1435584740,5046184167,1487542564,17560082919,3,223942976,49025793,233396034,14,19471749991,12898588135,11166590488,10863359523,42908702297,168552031,5358761571,1602283108,38467114597,11756246878,55333165031,181795108,2943211879,46349605351,2,256201216,103677313,12,10045916631,41170240999,9164699161,26421544477,8191682078,2194245219,49116829287,16575535071,74963208167,86391076,18456443239,41097316839,2,258376960,82959873,12,3675645016,12788876759,1155532313,14505141789,8071304743,43998836574,29044750183,4153591715,2396473252,1121777828,1898309927,34756692455,2,644709761,260715586,13,3770443097,60382021095,7874053657,16428385821,12743321118,113182242,28447794727,11633202781,10218767971,3566753636,64303298471,2518525923,68859300327,2,137762497,184163138,9,6136444199,21676140007,9691325977,22508848669,4483737177,2827507300,159778727,8328603815,2058975524,1,113660098,16,8163119960,2874660324,9532622311,5179446808,9970984478,442529316,13057148455,1519736409,15435404895,4609504868,1114392165,58566883,1673763047,2639833381,2634254695,12006427111,2,12967424,263496130,13,4766692824,8690849245,4372248036,17833162215,3663705629,2023421474,5486630499,2319009383,273790947,24273274855,14924004,7097932135,18076670439,3,855990784,102173505,18704258,15,5517857887,1482589657,10651792861,6805513700,13642749415,3962402334,199271967,5712614946,14700160551,11682526819,58801084255,7271343973,9472866206,32249681895,10543720807,2,466048641,146898050]
private theorem ok_30 : checkLeafNats true 21578 G_42 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,0,0,0,4,76580765029407301518349,99414572743755122656460,5106344965319448939765,72497081484127261033507,22,32042,3,64,16010,16018,32076,3,64,16010,16014,384025,3,3904,128009,64013,6656035,7,19008,896013,640018,3072024,192025,64036,1408037,38481,7,2112,4813,4818,1623,1624,12825,4839,149,1,95,1152098,7,59328,192010,192018,320023,320024,256025,192037,5580870,7,18112,1408010,1856025,460835,115236,972837,332839,102450,7,4928,32018,25623,6424,6435,19237,12838,3456038,7,19904,192010,832024,448035,704037,192038,64039,38419,4,64,3209,6413,9637,1120005,7,55232,16013,32014,128031,16035,144036,64039,83203,7,3648,6413,22418,16024,19225,6436,16037,1920006,7,88256,128009,192010,256025,256035,64036,448037,128010,3,7104,96009,32037,1024009,7,51776,384009,128013,128018,256024,192025,64036,2816069,6,24768,384014,128024,576025,320036,384039,768017,5,75584,128013,32031,32037,32039,640049,7,30976,72013,200018,24023,56024,32035,104039,1600084,7,92864,32014,544025,96031,160035,320038,192039,32100,6,1664,11210,4814,1624,1635,6439,2048012,7,107968,640009,256010,128014,192025,256035,64036,25,4254732288,8676933641,17165877266,11962404887,1439064088,2332557347,2396684325,30944473682,4999463512,31830577765,83225477791,14623351634,1489032024,9853985635,8984535910,10616284070,11744679396,830326371,14817592933,10671138789,1809418470,704686373,30988582,7119759719,8266987943,3,163491840,742540161,659942850,40,2457856,7,2112,4813,4818,1623,1624,12825,4839,7,424212352,159023177,1532170,630487128,78471331,135810596,489088485,6553665,7,4928,32018,25623,6424,6435,19237,12838,7,231128896,1091994761,147606541,2210834258,450064536,348749465,285788519,2048130,6,1664,11210,4814,1624,1635,6439,7,285050112,112739465,675225746,881691864,123086809,412989605,367264870,2049027,3,64,16010,16014,7,171944512,6482379721,727801293,946104914,472007012,818684325,2725807719,2048260,3,64,16010,16018,7,87384640,2027620106,4016742802,312716579,253326373,2342023206,489506151,2052101,3,64,16010,16018,7,648725760,1627744841,10020109,88287054,2468810648,48608356,4542371750,24576262,3,3904,128009,64013,7,10479040,826948169,2354895885,3974997400,38488419,2755027558,19208295,24578055,3,3904,128009,64013,7,237274496,3456841354,4680687506,5386358679,1765581785,1585863076,971366949,2048072,3,64,16010,16014,3,2230599640,28366435,592630630,24580105,3,3904,128009,64013,7,449910336,4755257929,1522861709,1668916376,1905349791,1836329638,1463030503,73728258,7,59328,192010,192018,320023,320024,256025,192037,7,384426752,928484617,27556106,80092184,20770147,134045668,581234341,40960129,7,30976,72013,200018,24023,56024,32035,104039,7,349398464,368843338,2220170962,352761176,187405861,168832614,94678823,2050058,3,64,16010,16014,1,636847168,8192139,3,1856,64009,64023,3,55935459,177948900,216132391,8192268,3,1856,64009,64023,2,32880932,400767909,65536524,7,9408,64010,256023,128025,128035,64038,128039,7,79835136,222603721,330091213,195998290,171793751,46274905,543093734,8192077,3,1856,64009,64023,4,226607257,34515427,257931557,213187879,73728517,7,59328,192010,192018,320023,320024,256025,192037,5,1102123096,185485209,8899299,344423141,494627366,65536078,7,9408,64010,256023,128025,128035,64038,128039,4,95465304,145630372,362602021,333797927,65536143,7,9408,64010,256023,128025,128035,64038,128039,5,463796562,141140568,104536613,202185318,79720039,6554128,7,4928,32018,25623,6424,6435,19237,12838,2,2571661,58772903,40960519,7,30976,72013,200018,24023,56024,32035,104039,1,215325669,2049040,3,64,16010,16018,7,434949120,665288269,3639556626,1848535769,191522852,188581541,1008724135,102400064,7,92864,32014,544025,96031,160035,320038,192039,7,216921280,378120521,880067853,712024142,1631000600,246135843,734240934,2458121,7,2112,4813,4818,1623,1624,12825,4839,4,1443948569,302116131,101008292,290481319,2050193,3,64,16010,16014,6,920408585,2116975306,769285262,356563863,464389669,1900350822,2048146,3,64,16010,16014,7,199548160,357812365,262506894,497108121,468080996,676833958,316152935,2048522,6,1664,11210,4814,1624,1635,6439,3,876818264,19244261,292030438,2048083,3,64,16010,16018,6,875317705,231738130,2411287768,2165110105,394337445,326294758,24576148,3,3904,128009,64013,6,836251401,179000845,320918930,610339927,1061352920,1924987481,4915349,7,576,9613,9618,16023,16024,12825,9639,5,454351320,999445529,151330531,90749222,205133543,4915725,7,576,9613,9618,16023,16024,12825,9639,5,501152082,1002484568,240606757,832713830,161346599,4915470,7,576,9613,9618,16023,16024,12825,9639,4,183257251,221272037,6194214,208022247,98304523,7,8256,192010,256018,640023,128025,256037,64038,6,199071757,1652516302,90327455,55226851,133480102,281771559,98304271,7,8256,192010,256018,640023,128025,256037,64038,5,382583704,38389731,487947173,368983078,20330407,98304085,7,8256,192010,256018,640023,128025,256037,64038,5,837965017,231763172,46798565,464555302,508631975,49154177,5,75584,128013,32031,32037,32039,4,163564377,318042148,188694245,934906726,24577089,5,40128,64018,128024,64037,64038,5,647516377,260679076,58466021,130922214,280798119,101582978,7,156992,332810,51214,524825,153635,38436,204839,4,219756557,351950499,30561189,561933862,12288,1,95,4,178823320,42509859,26834404,540534949,0,0,13,11375691288,52695062041,21566002725,58981811750,12785440295,5944264291,6381774437,24000087654,2690606695,9891834087,4027713893,12053596518,4229855655,2,1585916160,247787841,9,18682679911,74969875992,70664824357,6646613593,37925103207,6522530086,4578285925,41946712422,30144993703,3,1249206144,1466468929,142854146,13,4098532198,23806006808,36044670489,15072945700,19730544165,23230928423,21484176985,22247642727,149551335,10357623077,10517752165,15046351271,5700729319,1,1012300224,13,24349549159,7390557029,128057312793,1395926563,43069273638,9180939815,13891884633,398923363,26791622245,82650957414,18110167271,1538668837,9248676263,2,2017407936,416203009,13,33952096869,19839234663,3021177702,7287227559,84863661592,72231171609,13612541475,3128596067,18268436070,12473190694,2853976359,13736966503,29543623079,2,1027275648,2970017857,14,1551439013,45103654424,3870000675,85405640229,50287191591,11851593305,11170641508,36423423591,14904236263,13510453542,11105126757,29116791142,7326837095,12646263207,1,353563840,9,13395842599,61788747353,8009373286,3698284135,3704051941,2211645732,12576524710,4777310631,870382055,2,747255553,1045314946,14,6958957159,28726785176,6956697123,58304595494,3232482915,775468644,18450896487,6246959333,3798755559,5684816167,17024178533,1837042022,11518159270,11612350887,1,519591682,10,140854150680,138266883621,76803995174,1772688995,5066495588,2877778151,2901182759,38183590245,50624809318,5440575911,0,11,17033364645,20299056678,4440704551,35870094937,7125186147,890762852,9823570150,8731363685,14366718311,20456630694,1286167015,1,204494144,14,17309864551,8312148824,10942268325,27503195687,7733003865,11600619108,1293997669,54677919334,68581033575,3744737509,3095853286,16192293095,12183386405,6084684198,2,405981187,1154092418,12,6954910311,22225909273,6606251556,12248331815,4994123363,5510743653,10903221862,706319975,7038568679,2646685989,4908042534,1099499815,1,128407107,11,21261984934,51197609496,26266609177,39070291494,4475377191,621880932,10266035813,14574683751,6153107813,8763459942,3946633639,2,82468224,548344705,14,7516395044,6506599973,65250629158,36898776665,22092633702,3402110567,1870903525,6996805927,375675237,47483754854,390429031,19731552678,12464859559,1294883303,2,3791744,134233025,18,10779845477,45081679385,11342632479,11952420387,46511302182,12763301415,14331926105,8472880739,6180537957,98631816806,35399493223,41194060006,13127276775,15171500390,5212060007,6247192998,3704064423,3514677735,2,61434496,773665218]
private theorem ok_31 : checkLeafNats true 21578 G_65 L_31 = true := by decide +kernel
private def L_32 : List Nat := [1000000,0,0,0,5,78541550413301023818820,64869973055211288003731,94706032437248594592993,46347399953491158942926,20821294436973719917793,23,1216042,7,21952,32020,320023,512024,96037,96038,320039,384076,3,3904,128009,64021,384025,3,3904,128009,64013,194083,7,14797,14868,72728,10137,8160,6116,32357,4608081,6,212928,320013,128016,960025,1344032,192037,149,1,95,64098,6,3648,25623,25624,12825,12837,6439,1152070,7,3264,192021,25623,25624,12825,268837,38439,1792050,7,89792,192020,256023,192024,64035,256037,384038,4480038,7,25792,64021,64023,1280024,576035,960037,320038,9600019,6,30144,1472013,128020,192025,2112037,192039,10688005,7,447936,192021,1408031,1440032,288035,1408036,160037,5632003,7,227136,896020,512024,1600025,128032,576036,640037,79104006,7,3757504,5568021,1472024,7616035,1536036,19072037,4480039,32010,6,2112,6423,6424,3225,3237,9639,1075209,7,58048,281609,179213,384024,192025,38436,76839,197,3,88,89,95,1408017,5,133056,192013,128031,128032,64037,19200049,7,610752,256013,1984020,192024,8064032,1728035,384036,2560084,7,108096,320016,192021,512023,128035,320037,320038,8960100,7,384448,1216021,1536023,2240024,1280032,704035,640037,17664012,7,973888,5120009,1216021,192024,1728035,384036,768039,500,5,87,280,153,223,230,26,130850816,5525037074,532774936,1252130841,1022193700,2021793829,914178087,1945211469,402469475,7170298468,3125486181,5883556455,2388673379,96854947,2066666404,5656368152,2306774292,606266648,3799553381,8004675044,4829312485,3194328613,984615,818071587,2583623910,954067366,2,23190464,151335809,40,294912256,6,212928,320013,128016,960025,1344032,192037,7,202441216,91823117,135384792,176194208,12393059,181379748,256953317,114688065,7,89792,192020,256023,192024,64035,256037,384038,7,142277376,967291858,130353432,508805152,143965027,97177892,28621477,573440130,7,384448,1216021,1536023,2240024,1280032,704035,640037,7,58861120,30246160,456765138,189004256,57987235,86220132,245779877,24577027,3,3904,128009,64021,7,112611712,601137225,26997909,345012440,575514393,625736736,74068260,77824260,7,21952,32020,320023,512024,96037,96038,320039,7,17755584,955885074,774893976,34494243,325663269,1454764070,281679463,77828101,7,21952,32020,320023,512024,96037,96038,320039,7,239116800,1747207497,400178258,1796388439,469860259,381161573,80604966,24576262,3,3904,128009,64013,5,884435853,1462887704,73170787,532407270,153108327,24578055,3,3904,128009,64013,7,298144768,1528685897,1292800471,630363992,26262361,457841312,762360549,24576072,3,3904,128009,64021,4,615561944,305579289,144563747,46929446,24580105,3,3904,128009,64013,7,210975168,1004015881,560227469,338306896,1079544407,321951640,313176739,4096258,6,3648,25623,25624,12825,12837,6439,7,243943488,40378384,105223253,34104355,76880100,278812837,68222759,1228800129,7,610752,256013,1984020,192024,8064032,1728035,384036,7,132296640,695686290,225393176,955929,108289252,132390949,73514343,24578058,3,3904,128009,64021,3,200622016,1112755273,184830566,8192139,3,1856,64009,64023,5,407512846,111014552,485686681,598756767,92021924,8192268,3,1856,64009,64023,5,223467853,547905752,23131236,331242277,284829735,25100,5,87,280,153,223,230,7,161771328,641806153,233623629,79087700,729787095,33621027,95776294,8192077,3,1856,64009,64023,5,1023168920,684091481,138173987,400176805,494409126,4096517,6,3648,25623,25624,12825,12837,6439,6,1521023960,334743193,55188067,50925093,799263782,35600551,24654,5,87,280,153,223,230,4,48914061,248192142,149819543,163538591,24719,5,87,280,153,223,230,4,643491480,79067353,10555813,504978214,1228800519,7,610752,256013,1984020,192024,8064032,1728035,384036,3,151800984,163236773,58588135,77825040,7,21952,32020,320023,512024,96037,96038,320039,7,274324736,278442957,888631698,673653657,1634595232,48685220,66807589,163840064,7,108096,320016,192021,512023,128035,320037,320038,7,110264064,179684105,130744461,29013717,223680088,171526627,53247204,294912521,6,212928,320013,128016,960025,1344032,192037,3,136621855,2062371,59913252,24578193,3,3904,128009,64021,7,131621888,241574793,219571863,927627544,303775001,311052773,1130840934,24576146,3,3904,128009,64021,4,39269581,223688784,229862244,88948775,573440522,7,384448,1216021,1536023,2240024,1280032,704035,640037,3,559613080,145330981,71454695,77824083,7,21952,32020,320023,512024,96037,96038,320039,5,318702290,1038840728,1009170201,500676261,135251943,24576148,3,3904,128009,64013,6,168052941,182513618,430437591,691452888,917032345,85429863,8341,1,96,6,241963529,79392525,33168526,424155799,231484504,267345113,8717,1,96,7,105796608,129679829,802894039,308271192,37192931,225823333,146109542,8462,1,96,4,53604309,8116503,125673304,40372899,24576523,6,3648,217623,25624,12825,76837,38439,7,44843840,106678221,401274256,241476767,477377952,173642405,328561574,24576271,6,3648,217623,25624,12825,76837,38439,5,459521560,105581017,12507235,221481509,672540518,24576085,6,3648,217623,25624,12825,76837,38439,4,615217048,518209433,172749861,1205030,90114177,5,133056,192013,128031,128032,64037,3,225691801,74278116,105978789,155649089,7,251968,128020,64023,832024,384037,384038,64039,3,355449113,34688804,59437605,360448534,7,227136,896020,512024,1600025,128032,576036,640037,1,346463897,1368066178,7,1947072,3904021,128031,2560032,512035,128036,1472037,3,166347235,8964133,87809319,12288,1,95,3,1941347,232271973,53275751,0,0,8,102298533,5180761635,15819114022,3886786087,3001968227,923260516,2036799782,591157607,1,170331010,11,52536624664,22623704601,36438988325,11838080550,24503182887,4981053017,6452369639,4580206886,93624677,10380015974,7969241447,4,120081344,526706691,775274050,76237249,13,77615674904,89241519641,380253731,27741034021,12058392102,10220328487,31436916313,20454782566,2164623591,2847451429,1035016487,8505538917,7756233063,3,247475395,262870468,467572418,12,3562141156,10442163687,25529312792,37323777561,53255956006,6336742951,1883694691,6741829221,36033594982,6126499431,262994213,3434211687,4,123973696,528016771,114829316,799304706,13,78369981976,44239394329,5176256035,26224809509,37955757606,32800159271,1343542883,14484215398,4498470503,3481331941,1066027301,10267048295,3232213479,3,8697408,929246339,539153282,10,14137906712,13397567011,19567216165,5878822489,7909877735,1213339877,12983220518,7105812838,1224628583,12376664487,2,47036804,104725570,12,5798774232,11308574232,10631222821,14749107750,8293070425,4248700903,951961831,5358631204,1456281895,3835156837,7423351143,1429600743,2,172036288,61832514,12,1714640359,3315885592,4073424421,23887476262,18726786599,36683912793,11280610915,7649842788,5538887909,4806535525,9009928550,1847552423,2,32200064,302803329,11,2266052071,74613052952,65271133733,62020032038,10499696230,2858772071,1823291621,20647958885,21898488166,1250576743,145807783,2,40668480,452002882,11,5118432103,22555325976,26096588313,513255011,6191003237,8294164070,1194772711,2596342055,341551461,15311051174,2148714983,4,307211971,18771268,865849218,121637185,13,3740160856,10265109349,3078796135,197452709,2438415847,9030170137,14605678117,18363401767,8614520419,260523620,1637591270,8700537125,3603540390,2,336125956,651356673,6,4728985112,4094662179,17099175462,3062736483,3880941156,3086823,4,227944704,192998276,28457090,85609345,9,124901316120,76095591961,85191468582,19084863015,860952153,3877820005,87406886,12049439078,8187857319,3,158837312,111085124,310606850,14,2020516711,8218768551,2859218405,7582459367,11896804889,2883089956,14328546853,16178853414,4446934567,19617728101,17182078567,385821029,22489471334,3156343206,1,151751872,15,1102242648,2822583141,1104589671,11175855587,7876748773,29926127129,5847946783,1616557605,10573551193,1521440357,43258119782,192779879,7793846502,8356153638,2858912231,3,85952131,589494978,271827905]
private theorem ok_32 : checkLeafNats true 21578 G_66 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,0,0,4,101771256944242548851742,38536134065973349895171,86114501835428512973896,12301302432577896193137,23,384042,3,3904,128009,64017,32076,3,64,16010,16014,384025,3,3904,128009,64013,73507,7,6477,10385,5650,3364,5861,11750,5031,1920081,5,109632,320013,64017,576025,192039,149,1,95,640098,4,36544,128017,192025,64039,1312070,7,768,344010,328025,104034,104036,152037,96039,5760050,7,225984,608013,960017,448023,608034,192037,384039,72832038,7,39232,8000010,5824017,9472035,2368036,9984037,4288039,38419,4,64,3209,6413,9637,1632005,7,81472,16013,32014,256031,16035,208036,64039,1024003,7,42048,128013,128017,192025,64036,128037,128038,2624006,6,108096,448010,288034,288036,320037,64039,128010,3,7104,96009,32037,384009,4,22976,160009,32013,96038,3584069,6,40128,384014,704025,128031,448036,384039,4224017,5,416832,704013,256031,192037,128039,9600049,7,430656,2176013,896017,384023,960024,576035,960039,16128084,7,826048,3584014,2880025,2048034,640035,192036,2176039,2099300,7,122304,588810,179214,64025,153635,38436,332839,2048012,7,107968,640009,256010,128014,192025,256035,64036,896116,7,7744,64010,128014,128023,64034,64035,128039,24,4835250176,321716234,4256509969,2306555938,1003958307,2029936676,1787969575,9152148067,23345603173,8939590295,2938975064,4874335075,23140975512,9279456338,4168946787,16968143974,4206450148,718042599,8711976548,5715023461,5562071205,1960618151,3038013670,7013153127,4,205668608,86349377,134820226,29789955,43,122880256,5,109632,320013,64017,576025,192039,5,453724864,455509514,408293006,574155558,73564007,368640065,7,225984,608013,960017,448023,608034,192037,384039,7,275302400,1114621449,315014733,13805015,250408600,209389977,90262627,134348930,7,122304,588810,179214,64025,153635,38436,332839,7,259695936,1031955593,16049034,77007694,537247447,253663000,145407523,2049027,3,64,16010,16014,7,311558976,3727071433,447961613,921276942,701460952,531106531,1087038183,24576260,3,3904,128009,64017,7,122073344,1223747090,796571351,1446438488,977721442,127610851,70855013,24580101,3,3904,128009,64017,7,397953216,2131609097,1375664266,1129041998,1601702743,2254080152,1524245538,24576262,3,3904,128009,64013,7,2568832,2071039433,1559620173,1858577047,2570210328,592460259,614707557,24578055,3,3904,128009,64013,7,451788800,658693517,1219058257,1112040663,753765592,1847228313,199017829,2048072,3,64,16010,16014,6,1159616009,1080561098,854841432,61870242,356935651,591592231,24580105,3,3904,128009,64013,7,470175360,1387865997,1968987982,1799581463,3815588696,789931938,257809508,40960258,4,36544,128017,192025,64039,7,411897536,461638986,64655705,52707170,263008612,657834661,39365351,614400129,7,430656,2176013,896017,384023,960024,576035,960039,6,285903360,416416713,637299917,1187916433,672656217,368481958,2050058,3,64,16010,16014,7,243233280,2448152906,712900689,234848802,330136099,250252581,122456167,8192139,3,1856,64009,64023,5,63788301,509934105,543146015,26865382,48345511,8192268,3,1856,64009,64023,5,145163875,3682020,283669797,48616870,16531175,57344524,7,7744,64010,128014,128023,64034,64035,128039,7,76668800,316911309,106016530,430444311,258031128,46607266,74282917,8192077,3,1856,64009,64023,5,539110872,187354009,86492899,447050277,230584231,40960517,4,36544,128017,192025,64039,4,294788760,102792547,28833637,111871527,57344078,7,7744,64010,128014,128023,64034,64035,128039,4,162866904,10967714,422146853,177389735,57344143,7,7744,64010,128014,128023,64034,64035,128039,6,39140301,942576210,79327191,122864546,76836515,62477607,368640528,7,225984,608013,960017,448023,608034,192037,384039,1,317010189,614400519,7,430656,2176013,896017,384023,960024,576035,960039,2,63208226,59498853,77988928,7,124864,179210,437785,10274,133155,43556,122919,4,57470546,166579032,225655459,70199589,24577040,3,3904,128009,64017,7,406133696,3243085842,1880535447,55350104,546674265,642980901,1645730470,1032192064,7,826048,3584014,2880025,2048034,640035,192036,2176039,7,2949390794,1894558541,639848727,1705766360,1637150617,511308579,548734309,122880521,5,109632,320013,64017,576025,192039,3,1094205977,310840035,211013671,2050193,3,64,16010,16014,5,289275968,1145723609,50118244,182267493,128364711,2048146,3,64,16010,16014,2,147047768,574617890,24576083,3,3904,128009,64017,6,441969674,805576913,1372997464,2193373977,6448549,143725479,24576148,3,3904,128009,64013,5,268757513,194540749,631942030,1433672921,185461799,122880149,6,21184,320009,320013,128017,192025,384039,4,1011840409,218419747,20559910,240388327,122880525,6,21184,320009,320013,128017,192025,384039,6,157182225,50478034,23276248,31242851,11764581,184132647,122880270,6,21184,320009,320013,128017,192025,384039,4,268386136,339019939,638733221,207961703,16384523,7,832,6413,25617,102423,38425,6434,25637,7,51250624,21679885,668166361,15650,197896483,32965477,271664487,16384271,7,832,6413,25617,102423,38425,6434,25637,3,115479266,21823587,35694695,16384085,7,832,6413,25617,102423,38425,6434,25637,6,20174989,349631065,387328031,259850981,147404134,232323623,270338177,5,416832,704013,256031,192037,128039,4,547323097,449658659,238425125,126151207,1032192515,7,826048,3584014,2880025,2048034,640035,192036,2176039,2,33686617,20879327,4268033089,7,6628928,1024013,10432017,1024035,256036,4032037,2432039,4,273406425,183944292,355780773,146866983,65536534,7,42048,128013,128017,192025,64036,128037,128038,3,156059993,105775846,6103911,77990018,7,124864,179210,437785,10274,133155,43556,122919,4,13080994,402723555,453516197,13159591,270340352,5,416832,704013,256031,192037,128039,3,323046563,218066277,12698151,12288,1,95,3,1145909720,55841187,808296293,2,34248063125095,9730331470311,0,5,46092374629,7831926311,15529793113,6025922789,3193719015,3,1939904,931929858,679821827,13,4319773285,40531096166,32650359399,1734722403,5303371237,11142915558,2770548199,16210343513,5985265250,4991919715,4063098471,1393932455,1395878118,3,989259584,982546690,488176387,11,3644482407,12301079715,22368110104,18059933287,2457053351,19222997221,2386036966,4449675621,9543276902,9938995559,7210183143,1,558019842,11,22126490467,11695608743,20053390873,9595491939,23899747941,7414965863,16164636645,7601756390,12444461287,15410678118,9428224423,1,3170519234,12,17366463079,2887222114,3125539683,32301868185,4072728088,1740540069,7501674662,2936723623,6432827621,5926914278,2475686119,455227687,2,2709870208,450363074,10,11759559781,6491534501,242681378,16872457767,15349585497,182782179,3736705255,16899631463,1750006183,1732106727,2,242676802,293492291,10,9636606887,3212543463,29248239193,33179854438,564930725,87197863,7027423461,2256619751,16512125350,256457191,3,350221248,809745281,290587523,10,11309851239,1703925223,18067736098,11393267235,14208185895,1975740003,17642841703,10063382693,6280292581,11658631399,3,36474752,70426241,1923309571,12,707224167,2543813287,16350745701,14697395303,1771558051,3428156967,9588045411,11804886630,677603493,3314845862,10744093029,4649662823,1,553858432,12,9815220903,42841048601,195356199,45091104345,351168677,2037065895,1881352421,6296303847,15781054821,9085426023,13735852454,5083310567,3,364508672,51887937,179010627,13,7169716839,5276193624,10788210210,5596829223,77741979225,34238260835,36180096613,54740604519,4929280166,32520911077,21609851111,9241905509,3510897063,2,1351538497,1271008579,12,8019645081,50990429721,12416551,14648534617,7722698339,47299851877,2525616294,19346102501,1904810214,4594231527,2551294247,5157599590,2,124215744,469390593,8,385565529,746271591,545203736,1498167462,1225152679,18729695461,6657595749,7833209191,3,195219264,147851202,113740739,12,33036436133,1728627555,1561277541,1359848933,5961205287,12273296997,22903826022,9411860645,3371079847,3550255335,12057041255,5568059814,1,568884800,17,21630030489,7959732903,9242915672,16638604133,54865671705,11421918751,781735462,1386776162,12190951013,12864501351,198920355,3951511717,2019252451,15100299495,9875687781,10397903207,5459986919,1,102925761]
private theorem ok_33 : checkLeafNats true 21578 G_67 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,745,0,8211,5,88944325013110632147988,87167149124563293488349,53679178396147965029543,1824828411126667213827,20902390819564868961417,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,512035,6,64,64020,64024,64027,64037,128038,704081,7,34752,80013,32016,224023,128025,48037,112038,149,1,95,480098,6,26304,48017,112023,112024,128025,48037,3072070,7,18368,384021,140825,12836,640037,25638,102440,5376050,7,206016,320017,576020,640023,768027,320034,384037,3409190,7,164113,72085,598680,243675,414947,15012,621157,1680019,6,4416,248013,32020,48025,360037,24039,768005,6,30784,48013,160027,128036,16037,16038,3360003,7,178944,152013,128020,192025,600037,840038,96039,11728006,7,577536,112021,472034,496035,760036,2000037,656040,1920010,5,107968,320009,256017,384025,192039,384009,4,22976,160009,32013,96038,197,3,88,89,95,256017,5,23744,48013,32027,16037,16038,512049,6,15936,64013,64020,64024,192027,64038,5376084,7,206016,576016,320021,640023,768027,320034,384037,2560100,6,120896,192021,576024,832027,64037,128038,6432012,7,350848,2120009,376021,600035,168036,120039,72040,244,1,91,25,25829376,350810125,2024722450,257724451,3454066725,299167783,13404267108,738640485,2188321383,9838363557,1434252328,549684326,41402582502,7196857832,935560728,13768877603,9235695141,5710824999,2497103400,4098623075,15806080614,9244919400,997455586,1441565032,22991702438,3,108455168,9042177,176294466,42,45056256,7,34752,80013,32016,224023,128025,48037,112038,7,187129728,168391053,106905232,112814683,98798754,115356132,83421541,344064065,7,206016,320017,576020,640023,768027,320034,384037,7,107148160,310891657,313638029,6551504,69476951,53085401,322453797,163840130,6,120896,192021,576024,832027,64037,128038,7,96387392,259992653,15629265,12302231,621861912,194790754,93716389,24577027,3,3904,128009,64021,7,168567232,176198153,197955853,275461966,446220503,495578840,130431135,24576260,3,3904,128009,64017,7,68680896,343814409,150375245,374824145,275291543,116880482,320465189,24580101,3,3904,128009,64017,7,223048384,478554441,542963794,932538903,579368472,152435746,215391589,24576262,3,3904,128009,64013,5,694930765,231413138,504451863,793987096,65473379,24578055,3,3904,128009,64013,7,170037952,816304713,417946189,958562769,306532952,1305477465,1244848027,24576072,3,3904,128009,64021,4,105414807,297025496,129479971,104900264,24580105,3,3904,128009,64013,7,237714176,555759625,478242253,156182416,1438855767,706811992,201418147,30720258,6,26304,48017,112023,112024,128025,48037,7,180249792,133988304,22372312,186720866,200776805,436144358,131756776,32768129,6,15936,64013,64020,64024,192027,64038,7,163361152,165178765,347918417,53040151,240972191,56952674,112444709,24578058,3,3904,128009,64021,5,220286592,565068233,616769297,1090646873,650554459,8192139,3,1856,64009,64023,7,13903872,98767309,244395536,4112802,103148068,117742821,50365607,8192268,3,1856,64009,64023,6,907085,398538386,32973849,135361317,300200934,145177447,8716,1,91,7,116740032,143601097,517768014,402866516,908317591,37943769,153188326,8192077,3,1856,64009,64023,6,334199895,479272920,42202073,200919451,310909989,218287656,30720517,6,26304,48017,112023,112024,128025,48037,4,130253399,480776216,99078821,270586344,8270,1,91,5,96614285,401339671,42507544,154554979,259291174,8335,1,91,5,18433553,186496471,48689826,21015205,242483624,344064528,7,206016,320017,576020,640023,768027,320034,384037,1,28751331,32768519,6,15936,64013,64020,64024,192027,64038,3,21007896,185134565,63420007,196609088,6,287808,64016,448021,384027,192037,192038,2,144267992,133079077,24577040,3,3904,128009,64017,7,206950976,197483337,849372942,159228756,765406295,102934693,248041062,344064064,7,206016,576016,320021,640023,768027,320034,384037,7,67944128,143756553,388911053,87860688,297199704,41593755,295848040,45056521,7,34752,80013,32016,224023,128025,48037,112038,4,675842265,154916383,170508451,33513574,24578193,3,3904,128009,64021,4,77255373,166855445,221201367,22912226,24576146,3,3904,128009,64021,5,126203328,73388233,62551586,129510117,126210216,163840522,6,120896,192021,576024,832027,64037,128038,3,299815640,11216549,175633064,24576083,3,3904,128009,64017,5,8020681,210020497,97831703,300256281,107420456,24576148,3,3904,128009,64013,5,242932937,37417805,231867287,424973785,339377574,32768149,6,2624,48013,256023,32027,16037,144038,5,9571285,310039127,6435672,485202073,211956966,32768525,6,2624,48013,256023,32027,16037,144038,7,80592256,81570573,117897809,216938903,204256472,596043483,35243621,32768270,6,2624,48013,256023,32027,16037,144038,2,43917207,253489496,6554123,7,448,7697,2580,40983,15385,2594,10277,7,82466624,321104009,425016845,23850260,329661912,446273305,737439579,6553871,7,448,7697,2580,40983,15385,2594,10277,4,250025367,122515800,71310885,198400232,6553685,7,448,7697,2580,40983,15385,2594,10277,5,254070290,341770903,238462552,230121433,182605157,16386177,5,23744,48013,32027,16037,16038,3,227406745,69581285,296151142,147457089,6,222912,256017,64020,192024,192027,192037,2,168358758,142042024,215040534,7,178944,152013,128020,192025,600037,840038,96039,2,204374105,26699560,196610178,6,287808,64016,448021,384027,192037,192038,4,53899747,138103013,68147366,15042279,16388352,5,23744,48013,32027,16037,16038,3,425241048,90229283,183311653,0,0,8,8383612440,5503329891,3866474085,5157582440,1946372454,2430925159,3020077479,2287368744,1,134964481,9,4083242470,517334553,5656385062,3975562791,7941223976,392034531,3816429798,5820512487,1851689512,2,249090755,218798594,13,13988455960,770778713,2988615272,4836604133,2658662630,4831516903,12206623077,6052989286,4739975527,20917615014,2636024231,31336585640,8201067048,3,187526976,1195481537,189126722,11,598111718,7123039720,11323913753,3414320678,20852131368,911427171,21800683112,1967597797,3472136550,65612135,6117714472,2,151496515,14060801,12,266753187,11521508518,5815453158,10463004197,13078668838,3759949351,13060752936,383403619,1109883111,1416657253,3118238055,204573224,2,392074371,156878529,10,1059648675,2485081253,41104901606,19933648408,9113867811,20579681829,6819997224,2183992921,2694519015,646875493,2,165385924,103912834,12,17687545433,5939795558,1205999843,863705317,10084428006,1460734183,352958696,8848283942,4332968294,4900899175,1461344680,1512966631,4,366856260,124753283,912175553,244937090,8,218547746,4012430883,2895812133,4084815399,6500734563,6543341158,381569253,1394100581,2,233256708,108845507,8,793044440,2969232872,32622249509,691255462,450140389,4920985830,6221887845,7900535143,3,440505156,187804163,361314945,11,77108069,11704116760,7055664680,2242229849,8590984805,14545868392,97552615,1967008101,20517890406,1013619175,59812392,4,129076164,80375491,1218129089,283619138,8,4033410534,1546839576,7501887014,10370934311,3554900197,768837864,11826915686,7539939688,2,143855040,98980738,9,1406203366,125666851,5858432611,1489144037,4133542118,15632546150,1827682663,3068385704,153659879,3,330117888,48247811,758879105,13,10858148454,2047492965,24708965862,6962873881,19574773286,15111083560,2494608985,3619481190,9373955688,445319397,20691175,451287399,244689448,3,124803524,257443715,881265089,14,1137132392,3074495656,14826776037,7157646822,1631864295,2832360936,3703199267,7011124773,5425452633,2179503717,6785468006,5958395495,2464164200,244251046,4,145535104,50635332,506377729,266426626,16,6826799973,6501651622,2517046439,8762529251,7987385829,12858140134,9249547752,19906295321,26260989471,216630819,5010228773,3745461864,382539752,359360739,1959626984,854333927,4,26014592,56203908,210079425,491070402]
private theorem ok_34 : checkLeafNats true 21578 G_69 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,0,125126,3,57078717172077666043006,21805177553155327677552,94188386260198913944614,24,384042,3,3904,128009,64017,384076,3,3904,128009,64021,21888025,7,292928,7296009,3712014,832034,128035,640039,3456040,1664035,7,16704,128017,256024,64036,192037,64038,192040,499281,7,29376,40021,56023,115225,11234,9637,100840,149,1,95,480098,6,26304,48017,112023,112024,128025,48037,3360070,6,5952,64017,560021,96025,720037,48039,17664050,7,755904,2368017,1856023,1536027,1792034,768037,1728040,3409190,7,164113,72085,598680,243675,414947,15012,621157,188819,7,1664,16025,11234,3236,30437,8039,32040,7552005,7,343488,96021,864027,800031,1088036,32037,288040,15680003,7,924736,32017,608025,2880037,3360038,864039,1120040,9523206,7,370368,524817,627221,806434,153635,844836,1228837,1920010,5,107968,320009,256017,384025,192039,5760009,7,361792,2304009,448014,64036,1088038,128039,448040,197,3,88,89,95,5824017,7,603584,192014,352025,736031,224034,32039,896040,5376049,7,302656,192017,448023,256024,512027,384035,1088040,3072084,7,115008,656021,304023,192027,368034,96037,432040,23296100,7,1098816,2112021,5952024,6848027,128036,704037,384040,22272012,7,1203904,6656009,1600021,576024,2112035,384036,768039,244,1,91,11648068,7,1098816,2112021,128024,1024027,128036,704037,384040,26,828956672,4624642073,388640795,2938626079,1551601698,987553828,2489634853,9334231651,11010642533,2410320486,3877966439,8284603302,718849105,3897885795,3122345061,887751783,8189699176,3758589285,7608165858,6624073188,956270114,2604115491,141641896,270375208,1776011621,4205096,2,131639680,186777857,43,31949056,7,29376,40021,56023,115225,11234,9637,100840,7,225424192,364679833,425909275,65253279,157430114,298565668,181638437,1130496065,7,755904,2368017,1856023,1536027,1792034,768037,1728040,7,119079808,381139081,975150926,436390047,68811426,648991205,104528616,1490944130,7,1098816,2112021,5952024,6848027,128036,704037,384040,7,174055872,382808078,132171285,63773787,81113186,160024227,232058597,24577027,3,3904,128009,64021,7,380847552,13285449,892801678,339164759,163579299,227867494,566433128,24576260,3,3904,128009,64017,6,109527689,292588497,796787602,141498914,99462435,22902183,24580101,3,3904,128009,64017,7,147856384,1171897929,567138769,225655573,690823131,193285282,29016036,1400832262,7,292928,7296009,3712014,832034,128035,640039,3456040,6,830438089,364106258,746911063,98609432,364784163,679373864,1400834055,7,292928,7296009,3712014,832034,128035,640039,3456040,7,489363328,171750929,1178464919,188935897,364778021,48333734,70040487,24576072,3,3904,128009,64021,7,89121216,88513681,326299224,218313499,140444131,80416612,39333352,1400836105,7,292928,7296009,3712014,832034,128035,640039,3456040,7,266409792,1806807945,159004433,2296251227,55273827,71160486,766691048,30720258,6,26304,48017,112023,112024,128025,48037,7,185888128,116229513,245719438,89527637,48500386,62860004,490262949,344064129,7,302656,192017,448023,256024,512027,384035,1088040,7,266947456,147140745,239916433,38220119,119410850,19103715,1656680,24578058,3,3904,128009,64021,6,183671680,2108756682,197243159,37418139,84824866,21036581,8192139,3,1856,64009,64023,4,970848665,363518307,65490534,284851752,8192268,3,1856,64009,64023,5,212269976,50648611,261527461,138604583,300802280,8716,1,91,7,147160960,352784777,61017937,75578519,181675554,6008163,104689192,8192077,3,1856,64009,64023,6,222374602,75496149,178631639,652033944,61956579,324924773,30720517,6,26304,48017,112023,112024,128025,48037,1,486136088,8270,1,91,5,538145815,232732184,21338659,96918245,268066280,8335,1,91,5,16584137,118123159,496618200,195075618,3309603,1130496528,7,755904,2368017,1856023,1536027,1792034,768037,1728040,2,56707299,348468584,344064519,7,302656,192017,448023,256024,512027,384035,1088040,2,190913944,376516133,745473088,7,1098816,2112021,128024,1024027,128036,704037,384040,3,85335768,260429283,291673320,24577040,3,3904,128009,64017,4,411015808,153434647,303880667,114399583,196608064,7,115008,656021,304023,192027,368034,96037,432040,7,114786624,445527305,333969,162721749,220075609,13317666,16010852,31949321,7,29376,40021,56023,115225,11234,9637,100840,3,1192737497,277073443,25095270,24578193,3,3904,128009,64021,4,79695946,800082967,1462969113,169231010,24576146,3,3904,128009,64021,3,14829833,191841177,581351459,1490944522,7,1098816,2112021,5952024,6848027,128036,704037,384040,1,293757848,24576083,3,3904,128009,64017,5,106676553,376957521,263349721,143218786,163248552,1400832148,7,292928,7296009,3712014,832034,128035,640039,3456040,6,255173769,692940750,2706135,404810072,744112921,387154472,90112149,7,18368,96021,480023,64024,32037,96038,224040,5,606649177,27958371,44426852,30986278,114474344,90112525,7,18368,96021,480023,64024,32037,96038,224040,7,5923776,112991253,689061207,979960792,350823195,204238754,223647141,90112270,7,18368,96021,480023,64024,32037,96038,224040,4,295632152,73596003,204525413,157858280,458752523,7,33472,704017,2752023,1152025,256034,640037,192040,7,90009664,719751054,338207129,284991451,123629154,128079461,15410408,458752271,7,33472,704017,2752023,1152025,256034,640037,192040,4,225165143,111179608,38753571,37658277,458752085,7,33472,704017,2752023,1152025,256034,640037,192040,6,200814601,28126801,514021015,332246808,126065305,80927592,372738177,7,603584,192014,352025,736031,224034,32039,896040,3,211819225,198671013,214620454,1138689089,7,1719872,2624017,640024,1536027,128036,1216037,384040,2,172017318,24713063,1003520534,7,924736,32017,608025,2880037,3360038,864039,1120040,1,6109414,745474178,7,1098816,2112021,128024,1024027,128036,704037,384040,3,11827170,192022501,59302823,12288,1,95,4,91141015,292610392,3662243,452556197,24577111,3,3904,128009,64017,5,50502528,589813783,801302617,131244386,112051237,0,0,11,5467190823,13670078051,5124642405,794375782,1344723109,621992167,1367660776,132933989,5789108711,3972508136,12072712744,1,12292992,11,610890342,6232794597,3719050726,2343441959,11342992998,4387580069,1860184232,2741090535,1341774056,139868519,1527265767,1,264747393,13,5954287080,17212220953,42981078566,3936376359,16833545817,506603109,3376761000,11463272677,526813415,14485621093,1584200103,3784161767,9337518632,0,16,2507060711,10245506585,5475292771,1323439717,4478076520,669739175,6589020328,6673930469,4578068711,13213731048,1321462053,2355530085,3559405927,10149341544,8647977448,27413006888,2,50409794,215733953,14,3886843367,427288088,3018475047,1175373411,53211559528,3889236197,370047207,20331931880,1891817768,8689351013,2618820966,4429875559,11256007016,15928068648,1,336813377,10,13000205798,28249044504,12084688419,32659879461,392607321,2203600488,1700174051,599771367,452618599,1830230504,1,109453376,11,10190722595,3850479144,38434043481,24899155558,3735242981,2952804583,8830482792,14539561382,4894402984,563894759,1453562408,2,278253760,520649153,8,4608992802,7043405347,10080278053,1183512103,18214340195,3148957927,3900463461,7332981224,2,717451968,441850049,11,3795920408,8057095715,32030385701,2579187299,422520423,10012407400,2912413991,9215936869,1486252391,916842919,3115821544,2,251742784,10738113,11,2810496536,76735858265,20460148323,279464165,3466774758,3954186472,4661946725,9686784358,13696252264,8007567782,2916878823,1,271973569,11,3518457319,629593624,2536105507,3970262565,9323386407,4505138777,2180576867,6221490533,6136822118,824015336,1295997480,2,220464192,32578689,11,4442326563,4461205030,168965672,3981854307,3243137253,2800007398,25321986406,9639868776,2412812775,2896337384,1482107432,1,399858753,16,14954370534,21439665688,25646630,6972970535,7273952867,14517458533,10716255846,910620264,3139299304,1149913251,10777794789,2357872872,5684455781,1518303592,283552231,2138368552,2,278955392,310386945,13,1852286309,21349254629,1508910567,19556480549,30821910105,2698188388,2482943590,122938983,13195430,318638248,1106458853,9767561573,218814952,2,176034880,394589313,18,649024099,3310576231,11401216675,824534120,417875429,9710249446,60574570009,82986530,16716617251,2352793127,8134374952,52993861209,19782628963,938804837,8680888680,1013709287,5819447784,75024936,1,181707649]
private theorem ok_35 : checkLeafNats true 21578 G_70 L_35 = true := by decide +kernel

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
  exact split_step ⟨-220, 0, 2000, 0, -1000, 0, 0⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨-345, 0, 1000, 0, 2000, -1000, -1000⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨1205, 0, -1000, -2000, -2000, -3000, 0⟩ G_31 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨10, 1000, 0, -1000, 0, 0, 0⟩ G_33 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_35 hG0 hG L_14 ok_14)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_36 hG0 hG L_15 ok_15))
        (fun _ hG0 hG => split_step ⟨-345, 0, 1000, 2000, -1000, -1000, 0⟩ G_34 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_16 ok_16)
          (fun _ hG0 hG => split_step ⟨-85, 2000, -1000, 0, 0, 0, -1000⟩ G_38 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_17 ok_17)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_40 hG0 hG L_18 ok_18))))
      (fun _ hG0 hG => split_step ⟨-140, 0, 0, 0, 1000, 0, 0⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-2185, 3000, 3000, 1000, 3000, 2000, 2000⟩ G_41 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-90, 1000, 0, 0, 0, -1000, 0⟩ G_43 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨2255, -2000, 0, -4000, -4000, -3000, -2000⟩ G_45 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_19 ok_19)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_48 hG0 hG L_20 ok_20))
            (fun _ hG0 hG => split_step ⟨-240, 0, 1000, 2000, -1000, -2000, 0⟩ G_46 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_49 hG0 hG L_21 ok_21)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_50 hG0 hG L_22 ok_22)))
          (fun _ hG0 hG => split_step ⟨2120, -1000, -2000, -4000, -3000, -2000, -1000⟩ G_44 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-380, 2000, 1000, 0, 0, -2000, 0⟩ G_51 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨180, 2000, -2000, -1000, -1000, 1000, 1000⟩ G_53 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_55 hG0 hG L_23 ok_23)
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_56 hG0 hG L_24 ok_24))
              (fun _ hG0 hG => split_step ⟨-1085, 2000, 1000, 2000, -1000, 1000, 2000⟩ G_54 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_57 hG0 hG L_25 ok_25)
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_58 hG0 hG L_26 ok_26)))
            (fun _ hG0 hG => split_step ⟨-1095, 2000, 2000, 1000, -1000, 2000, 1000⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_59 hG0 hG L_27 ok_27)
              (fun _ hG0 hG => split_step ⟨-85, 1000, 0, 0, 0, -1000, 0⟩ G_60 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_61 hG0 hG L_28 ok_28)
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_62 hG0 hG L_29 ok_29)))))
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_30 ok_30)))
    (fun _ hG0 hG => split_step ⟨-95, 1000, 0, 0, 0, -1000, 0⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-1350, 1000, 2000, 1000, 3000, 1000, 0⟩ G_63 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_31 ok_31)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_66 hG0 hG L_32 ok_32))
      (fun _ hG0 hG => split_step ⟨-2205, 2000, 3000, 2000, 4000, 2000, 0⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_67 hG0 hG L_33 ok_33)
        (fun _ hG0 hG => split_step ⟨-635, 3000, 0, -1000, 0, 2000, 1000⟩ G_68 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_69 hG0 hG L_34 ok_34)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_70 hG0 hG L_35 ok_35))))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
