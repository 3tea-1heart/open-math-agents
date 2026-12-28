import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 0, 1000, 1000, 0, 0, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2))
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
    rcases hIncl with ⟨hi0, hi1, hi2⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (5 leaves) and Proof of `OMA.solution` -/

private def G_2 : List V7 := initFacets
private def G_89 : List V7 := G_2 ++ [⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_90 : List V7 := G_2 ++ [negV7 ⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_91 : List V7 := G_89 ++ [⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_92 : List V7 := G_89 ++ [negV7 ⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_93 : List V7 := G_91 ++ [⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_94 : List V7 := G_91 ++ [negV7 ⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_95 : List V7 := G_94 ++ [⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_96 : List V7 := G_94 ++ [negV7 ⟨500, -1000, -1000, 0, 0, -1000, 0⟩]

private def L_43 : List Nat := [1000000,0,0,0,0,16,384002,6,41664,64017,64022,128025,64030,64031,384003,7,19008,64012,256017,192022,384025,384028,576031,15364,4,1856,2569,2572,7711,64009,3,6976,32022,32028,768010,6,10048,320009,64017,192022,192025,192030,256076,6,2496,128009,64012,64025,64028,128031,76817,6,8768,12817,12818,25625,25628,51231,768049,6,73152,64012,256017,192025,576028,768031,768034,6,73152,64012,256017,192025,192028,384031,96025,6,2112,32009,32018,16025,16028,32031,384042,3,3904,128009,64017,256068,5,26304,64012,64025,64028,128031,64069,7,1984,32012,32017,32022,64025,96028,128031,256098,6,17728,64012,128017,192025,192028,256031,178,1,94,384035,7,9024,128012,320017,192022,384025,576028,768031,25,633545195520,1684597923849,644332081164,452507881489,443757133849,8270393371,450441945116,22979232329,2067526775370,893539050065,31437771350,538958983820,4176254448281,4470449865372,1112527414033,11438224153,1869288222,133489673297,187519194271,104218711641,208437425755,27387500252,242226312990,283294033695,285998552991,0,29,8448,1,92,5,321036233,5930970385,21300688857,23795760860,4953182,8705,1,91,7,35326848,1441921036,974490001,5250591065,255067355,6831616540,3999251039,8322,1,92,3,3722342025,12660979338,1922007825,12290178,6,2112,32009,32018,64025,64028,32031,7,7778159168,127973250185,98271733714,37537303193,145220827,35391491932,112558405535,8323,1,91,4,971835473,527427410,72003673,2480174175,8260,1,91,6,30134144,1016269900,1621757841,524287705,452284060,3456745887,49153093,6,73152,64012,256017,192025,192028,384031,7,34157941056,15968291276,7961107921,36411123737,161730011,39227695196,31303885727,16386182,6,2496,128009,64012,64025,64028,128031,3,17869336729,15618701980,166188725343,16384135,6,2496,128009,64012,64025,64028,128031,1,31322902,16385096,6,2496,128009,64012,64025,64028,128031,6,38588185600,159777293065,91933291852,162804248153,162771103068,108299472223,16386185,5,26304,64012,64025,64028,128031,3,55453750028,4316431196,15428288671,49152266,6,73152,64012,256017,576025,576028,768031,1,28393343049,4919562,6,8768,12817,12818,25625,25628,51231,3,5102510921,5759555018,4223201820,24577099,3,3904,128009,64017,7,28559841280,105670680209,53412761106,52067750041,56269848732,5793134942,58635601439,16385098,5,26304,64012,64025,64028,128031,6,34958462400,17931315985,88396380950,48491077465,131120059740,86489151198,24577036,3,3904,128009,64017,6,950425856,1122714633,3791524492,2156368790,2156368798,3642506335,4097034,7,1984,32012,32017,32022,64025,96028,128031,3,144528081,1185373714,51096583583,6144269,6,2112,32009,32018,16025,16028,32031,7,39202800704,145427756489,89691373772,13736836625,502874587,103164124,61944353631,16384265,6,17728,64012,128017,192025,192028,256031,6,618269248,7534152713,10205716362,38310961241,23708384348,48994016479,8261,1,94,5,2169352524,3517069649,16483639257,15877227356,22307513759,8716,1,94,5,1445873420,2513873873,3401824025,4191309084,8751290783,49156361,6,73152,64012,256017,192025,192028,384031,7,21646731456,21023110604,106320720401,12216069401,704654235,21033113308,30287574815,49152137,6,58944,320012,128017,192025,576028,768031,7,335474752,4122648905,2070412748,51605718,12400784025,10244415260,2323025887,49152133,6,73152,64012,256017,192025,576028,768031,2,50963785,35096534,16384078,6,2496,128009,64012,64025,64028,128031,4,6491735446,5067120857,8618670171,7223489628,4917381,6,8768,12817,12818,25625,25628,51231,1,28020947530,24576139,5,3904,128009,64017,192028,192031,1,27603290335,16385039,6,2496,128009,64012,64025,64028,128031,4,420399040,522178697,2087645708,2126934747,73728074,7,10688,256009,64012,384025,384027,192030,384031,4,647382208,2483357593,4384516700,53946352991,13,6702778626695961,6966160187052828,22330537144935199,6756431253566545,8323251393934425,6387667453957212,3615406126294111,856281076381087,2523390623503961,3647866123920988,4071231134914143,1695018406749980,3097590921389855,0,17,28982558751,3976293241417,5575982486105,5916517548636,8994036773471,6927265366666,150238990998,671515841177,220097295007,242944332572,2294714053713,11045794908,6070532158559,215395726745,294830511516,177028011423,154122909663,0,14,2309407330889,300840157791,2018401653401,2668466901660,2538265531039,968041702156,637420204817,490828895001,2320589640785,1070078084185,1256983901276,356606071903,51122054553,127953266076,0,21,2561695256601,2533502328860,4980504576031,402739901001,2186122953290,219226297100,6184934474513,1096352367385,176656687899,1034319282972,3926249768025,206930977883,4447608222812,6971044312159,370537322075,323510425182,16324310747,536202106588,374037468958,1012696389407,969047504799,0,15,63723212825,76217192476,30360592415,4114165461577,222926602826,4403683926,6005011538521,5955994370652,9043616445023,6490311062154,2294714053713,5989109269599,108827751833,183654303132,113406735775,0,16,98566262809,24547774492,3539239420489,3527004299865,2933743616604,7460095603295,112956383884,729912226572,1557362701393,51122054553,240096757148,112143492697,3123899111007,112143492894,2675325142815,5799224252383,0,14,2174010466889,4363782734410,2221321585290,2863185146655,179809100881,326411048028,1100994573407,209560512091,1088920872540,515226699359,271053903580,311451567839,1110280881948,441509316383,0,14,2573366223628,1650550133521,2708090270489,3009770418972,3276531344159,183334184017,5287625817,317631222879,257874450011,16324310747,282228868828,99625314015,16333420318,179075319583,0,19,17222144028,3790585131593,197589934666,5042595533401,5166699553372,8544794907231,6380347863690,602753147545,326737945244,69582005004,77934043921,2362472903761,279984034905,4206507099,366544626780,6422002517087,103520327065,178346878364,102791882143,0,19,521446854687,2771828130378,18463605334,165384987225,140295500380,5643936670303,10766902772362,318089400977,4284150653599,13720367899,25089487964,819395490969,832043979932,919048476249,1927796012636,209560512094,320428701407,931916326684,270736901918,0,15,537662304906,240793572108,4704524272401,1571064632089,1246704964380,499043160863,3029838025809,4267171673177,4110917739612,8872690582623,532491953561,379731985820,386739955103,286876837468,59531831068,0,14,2217879450185,2709712990873,2854561186460,3551252206239,991282656012,741131666193,542927049497,207567053596,2371864237137,884883969113,1038724039772,291332957279,51122054553,127953266076,0,17,135272738841,172768313372,2196857201225,4841782481482,1123091030,3607903212170,3686265494,1240020804255,3693323457311,94945530961,49414972569,319869232729,659648476764,208437425758,308888393439,262948034332,269613815582,0,16,2604881989657,2599268175900,5027618889759,8388597568138,7647637586705,3258728489753,3244914746140,4160036135711,57070453841,3958706414681,4753930974300,7437039580255,164779648603,229258798812,1012696389407,201985759135,0,15,73357037593,71985963036,156608995913,529580040857,2533426918156,1697979429649,2345930507033,2777885135644,3318578918175,179809100881,296797533279,2304120217,62801913244,16333420124,130302711583,0,20,84220239889,121100042265,61244805148,3019321000521,1661516505674,4569898881625,3278119739996,6776086217311,1093501067914,1205108912796,3210309866257,434384941849,467248129105,423286826073,2981008999583,532491953561,607076988316,960493626783,227345004318,573753669535,0]
private theorem ok_43 : checkLeafNats true 21578 G_93 L_43 = true := by decide +kernel
private def L_44 : List Nat := [1000000,0,0,614348,0,20,15362,4,1856,2569,2572,7712,192003,5,6976,32022,64024,32025,96032,1920004,7,169152,960007,64012,256021,192026,192027,192032,133,2,71,90,64009,3,6976,32022,32028,384010,4,10688,256009,64012,192032,384012,4,3904,192007,128009,64021,384076,3,3904,128009,64021,64017,7,6016,16007,8014,8026,8027,16028,24032,1329,7,64,519,280,154,411,540,544,320034,5,27712,64017,32026,32027,32032,384050,5,3904,128009,64017,192027,192032,384042,3,3904,128009,64017,1920068,6,169152,64012,256021,192026,192027,192032,197,1,90,1920098,7,89408,576017,640025,448026,448027,320028,128032,128025,6,2112,32007,32009,32014,32028,32032,163,2,88,96,2922,6,73,2250,145,217,1244,1056,148,3,135,89,91,23,216956940,9349054486,5436629017,7169560604,3011416524,3599638998,18026369622,24627159641,39116808860,17976222479,15852040986,5412098843,7101838112,4802270172,5213840480,31714288851,442332504,10091943322,5453600284,15062550107,24938153628,40035849888,2139543264,0,38,8448,1,92,6,247547143,410772374,144320856,675671835,1030436188,856737248,8705,1,91,7,115539648,9689417,201366922,41623953,161222872,33415771,179394396,8322,1,92,7,12025351,890531977,162152081,10894488,92245083,582148252,827004320,36864131,7,16192,320009,64017,96025,288027,192028,96032,7,71827719,12501194,294195982,144241558,321196314,347756699,331607904,8324,1,91,5,710185423,99502929,774790235,370227868,331114208,8261,1,91,6,116213440,723494791,272776206,193588435,209315481,474420506,40960134,6,27712,64017,192026,192027,320028,192032,6,185738643,383494870,239565338,61014811,80270108,191231072,122881094,7,89408,576017,640025,448026,448027,320028,128032,5,262070099,61529877,60849371,57172188,167625376,20481095,5,27712,64017,32026,32027,32032,7,52035200,686235734,365287000,288071449,331974106,654682268,245410976,24578184,3,3904,128009,64021,4,494937993,452095694,534282329,187813979,24576137,3,3904,128009,64021,3,383960982,40410652,398226656,24577098,3,3904,128009,64021,5,542232969,3933774,892273883,24745628,290223584,8715,1,90,2,350143765,138954713,49420,6,64,153,154,155,284,288,7,153757504,641248967,22241545,28491601,293759387,312290332,599100576,24580360,3,3904,128009,64017,2,1441116873,362798112,24577101,3,3904,128009,64017,5,759254153,878054474,966349467,32645852,1061613536,9830542,7,5696,38407,102409,12817,76827,38428,38432,1,32342169,24577038,3,3904,128009,64017,7,254145792,111644743,94275537,696746840,784446363,397109020,2038901856,9228,1,90,7,73459200,647494410,341276110,1089934355,113477078,37268184,270187545,8192271,6,2112,32007,32009,32014,32028,32032,7,117277952,629224975,136898966,91062040,18920729,176098202,243952544,122880272,7,89408,576017,640025,448026,448027,320028,128032,7,65658240,298043719,71521553,120380568,383539291,164664284,196261856,24576071,5,3904,128009,64017,192027,192032,7,312491712,180327367,656642127,541905242,898758939,289175132,557727840,24576526,5,3904,128009,64017,192027,192032,6,994037967,1591045782,248221720,1961887579,1552044828,2172239648,20484368,5,27712,64017,32026,32027,32032,2,66371420,773398176,15360144,6,10752,8012,8021,48024,24026,72027,7,75344640,351171657,83291724,257942862,426526230,9021272,65816601,82055,7,64,519,280,154,411,540,544,7,45859712,119780041,53319377,254179353,174824347,400983964,93422944,24576075,3,3904,128009,64021,4,405188041,75965977,393538971,130078560,4098183,7,6016,16007,8014,8026,8027,16028,24032,3,308326665,427527894,190985369,8333,2,71,92,6,140027008,101024519,109689161,242725452,253378897,235809947,24577041,3,3904,128009,64021,3,331866944,49028295,168378577,36864257,7,16192,320009,64017,96025,288027,192028,96032,4,139661897,40005398,134577113,64627804,180488,6,73,2250,145,217,1244,1056,4,563580298,173600977,195158044,110612000,181251,6,73,2250,145,217,1244,1056,4,70142604,38085334,55404508,44564960,8194189,6,2112,32007,32009,32014,32028,32032,7,56673152,291837127,241071113,1080143310,458471323,197417116,759663200,9234,2,71,90,3,67869065,516585430,278245724,180307,6,73,2250,145,217,1244,1056,3,121945034,137747409,171983200,40960261,6,27712,64017,192026,192027,320028,192032,3,94208790,30726492,860704,12288266,6,2112,32009,32014,32025,64028,32032,4,141343502,330210389,802517142,293185884,6,24741153785244,145848142370524,24834216994528,180964393891612,421427564689184,189964858914848,0,14,37795213788,25424576992,24145334870,12763738780,72408105952,658830417,3068560470,2878506329,5914903900,2672457244,3255604825,26960430811,24681494240,14122043164,0,15,32064115273,6323810954,10294461073,11776713500,11744506844,1614476369,7258658198,3399538204,9957348896,6741194336,11326928544,3448243931,20705867484,60551501536,20437588000,0,17,1090474012,1309593632,29118673481,25842049628,16801387104,1972257548,7147524892,5089154129,5883802715,754955356,19526517856,9759970710,20499129756,4621051420,7232812633,28254213856,4775671840,0,21,716984348,399724576,5756047830,11713597916,39770083808,19951100489,8542798422,12434670236,41464685519,39330739155,16020022235,23223886934,23774442588,24889570400,15094551963,14830110112,15984018972,30765544992,9557186137,15685269212,25528743968,0,15,12755001929,13009945169,29966906012,4309185302,18458764256,15867274454,467522901,9268700502,15704708502,22427682204,7365367324,7035467296,13110752924,28126471900,31411996384,0,8,8802878025,13786055260,15162802784,23797207968,1122501973,5879379291,15643665820,30046959388,0,14,30681785244,68657341651,116555973846,70251881691,35006465372,19619976544,125542565270,86389958043,116233086364,82938635680,3637622368,44875921052,55113586336,2693847072,0,10,19414766364,24159916832,15736681376,5208978396,13218764117,15094551963,112887324,6778140192,38631655132,18853381916,0,20,6385496086,8774291484,3213697056,78138884553,7061123542,7916769753,24676721120,14919791177,55470436956,50837750368,4202795804,24904065952,2498028630,8598979675,9426359704,32395883931,19094136224,3961218592,12005893724,26946725596,0,11,20426289820,4301226656,29014160335,24365872096,4899009947,6200927772,2480326233,525518428,3462002336,6581929696,593798940,0,9,10550436425,56070748,17960276764,42317624288,7276016721,8367084950,4900165339,2463250140,27478988512,0,17,7257706524,29462974934,7997850076,53535007200,31293141596,13022831200,14803993494,717570972,32257016736,3095729241,8964686939,10553341334,461399451,25886090652,8236156448,5017876060,17299687456,0,19,97265779360,13021201179,23807136540,20204884892,29589177304,6677849050,2977170395,149296907475,22912267482,14189966742,12861060506,26294875547,9335789080,16858719836,10649618016,42979411612,84139525792,37616244444,9453934304,0,20,26614837838,5258220117,43580629590,4297208411,28709728924,41625428640,987755419,3528905632,5548549201,7495046230,16677020764,32617223579,34426983836,93630023072,12523943456,10254505561,32488609371,32630019676,12858300000,16195454748,0,14,26758431177,11298161105,22583730652,31122747872,4158607968,18337067675,20799623840,17457279894,2818659409,6350709852,20640359520,447776086,37960480155,11606800092,0]
private theorem ok_44 : checkLeafNats true 21578 G_95 L_44 = true := by decide +kernel
private def L_45 : List Nat := [1000000,0,0,209725,12,86422263252947897803826,135039733305884468169830,59926286529837633444975,1821363079382746952719,36610417973177109425700,78838069108088769905702,149358897820455683898548,1820147902174201060423,80387595610744065053726,112312353213836879305940,98966494156689698997342,77217061472645890352143,21,153602,6,14912,12808,12817,38422,38425,38430,768003,6,14144,128008,64020,192022,192025,192029,384004,4,32704,192007,64008,64021,133,2,71,90,64009,3,6976,32022,32028,768010,6,10048,320009,64017,192022,192025,192030,384012,4,3904,192007,128009,64021,384076,3,3904,128009,64021,384017,3,32704,64008,64013,1920049,6,63168,320013,128020,576027,576029,384032,384034,3,32704,64008,64017,178,1,94,384042,3,3904,128009,64017,384068,3,32704,64008,64021,197,1,90,64098,3,2496,32008,32031,384025,3,3904,128009,64013,163,1,93,234,1,95,148,3,135,89,91,146,3,71,89,94,25,467402760,842571787,1028173839,1537933334,51421209,13688050141,33439269391,22295654937,4857512474,18051924508,22895596061,1055011360,35638403677,4861993677,2191405786,1245639449,2367931222,4979622937,1604600918,3841541526,7357978009,7215941214,16536917600,4781491869,7436617437,2,5915456,10057921,41,8448,1,92,5,597166863,2727441,16615892,255215964,171140958,8705,1,91,7,7520768,289388552,218150733,751110031,19155930,394498331,377044380,8322,1,92,5,620974599,665206473,498973838,140242843,406920796,5120131,7,2048,32009,8025,24027,24028,16030,8031,4,568716488,535654027,10257238,137847065,8324,1,91,4,266299791,20628884,16307739,231540892,8261,1,91,7,151655360,264158791,965081672,168351053,31124497,171783766,275266336,4096134,3,2496,32008,32028,5,782633352,58026575,648735379,6514262,83236057,4097094,3,2496,32008,32031,1,277746905,24577095,3,32704,64008,64017,5,172408723,6040214,157018137,78896346,190062173,24578184,3,3904,128009,64021,5,274066375,22917709,541536921,97419163,545769310,24576137,3,3904,128009,64021,3,135063437,57466450,292094742,24577098,3,3904,128009,64021,4,539027785,24285781,246895958,790097755,8715,1,90,4,105312726,315361817,36865180,186388768,9830668,5,9536,51208,12813,38425,38428,7,98522112,937079432,217164877,566141206,162392731,629419550,881997152,24580360,3,3904,128009,64017,3,118964937,458871890,470416542,24577101,3,3904,128009,64017,5,305614417,312985945,840155,51933918,242402079,24577038,3,3904,128009,64017,7,109298112,183955015,701549384,475067149,68501210,504700891,37710941,9228,1,90,7,4902336,84961864,104193228,165210128,411994710,174093337,182333470,24576271,3,3904,128009,64013,7,103817344,328974984,155088205,286720337,823805142,1325799899,325029344,4096272,3,2496,32008,32031,7,105576192,425281543,666530248,75277840,107342614,342728478,386610208,8263,1,94,7,191684352,496239176,40963724,1260486034,272120150,394664154,785024731,8718,1,94,6,8985863,961340683,501025423,469874198,169377627,307303582,24580368,3,32704,64008,64017,2,38368711,35463700,81920144,6,58304,64012,192026,384027,192029,256032,7,20775680,83499080,14171213,41622739,465317974,232299099,207791325,122880135,6,63168,320013,128020,576027,576029,384032,7,144823048,619781065,124562125,21798801,262624918,316804057,821075421,24576075,3,3904,128009,64021,3,43614026,154859609,119512987,24578183,3,32704,64008,64013,4,9445580,3296847,55512729,14715164,8333,2,71,92,7,723520,315950728,178162061,436296977,591445849,127161819,220614430,24577041,3,3904,128009,64021,6,220247616,495920392,204621517,160079005,433075998,324178271,8456,1,95,5,11957897,668205194,39928017,77877849,170985886,9219,1,95,7,41035264,418267273,265397324,173683542,15554845,96953630,92920735,24578189,3,3904,128009,64013,5,234557963,9806221,97641168,43163414,83490521,9234,2,71,90,1,20440412,8275,1,95,3,88995018,237878427,35632927,4096261,3,2496,32008,32028,4,67200911,314529430,121505369,288949148,49152266,5,3904,128009,64013,192025,192028,3,668310539,244289936,572303513,24580362,3,3904,128009,64013,6,214916359,269360651,848943894,99450971,537273116,10707293,24580364,3,32704,64008,64013,3,63732359,1694541,226551062,9217,1,96,5,45070601,168633365,405740374,247605851,67793760,8328,1,96,5,637736777,108060554,229068121,384075931,430261728,8276,1,96,1,199213529,0,0,9,186712668,8456790678,1790661276,1078904153,9217910169,15821890976,5912327769,27621025376,26610243292,4,20029313,122398338,76403907,526191748,9,28761883222,3631363097,2699228246,2347611353,184628638,522929753,10044130907,5160519260,6326089436,5,133382789,37947526,154184706,563657031,165237827,14,2880504348,73189368539,10418754329,2317853517,48280560603,29185610969,11050267868,4049597723,13106324889,5586372185,37496153692,23503726299,8363280092,11026806556,4,136907656,2170950,129936905,911434436,13,4956824470,2556191961,4793697500,3734123862,5381936473,366069084,10729448854,36582008220,7676818848,3821131355,21945513568,44041795292,18658236188,3,1619264,65726978,653975556,14,44731626134,8607482652,2305020749,22414926812,7081128985,8342213852,3314087257,26706560406,22168397209,18798364060,26137552287,25052210779,18520155740,7459243804,2,368577409,23399812,7,19412439772,33866588,24652469465,3229648283,12017841755,14550935132,9660331804,7,159416065,154119624,250990918,295644802,144240135,28558083,236863492,11,20162900700,1887146777,7468454742,3646092249,17215788182,10677101785,2458568086,9219434073,17504564828,36875470556,17837090590,6,171716170,7123649,497772555,34889545,188924743,83659331,5,21191091609,1723200923,13484164699,16356734556,1801021148,3,169224392,277650695,690576644,11,5440061913,21887349337,70959956694,6436422364,12813230940,4777633052,4867179929,2843338139,17070360156,8906557024,782333726,5,27488714,122289537,33184646,611466370,562392452,7,12858479068,727343964,1900696985,10029389211,8479118939,13279545052,11541931804,4,407559179,36828678,108100035,927157060,5,25928668,3005027740,46573147,8317097564,2083653339,4,114913857,244265543,168417027,73620740,12,1300148822,580112985,4473549660,17512747926,86246806,5893432729,4242789788,6121035168,3323930201,15461197404,17262548575,7414683420,2,506872705,241207879,14,7600149084,3379770070,9075639001,1243824982,14714336412,3954275606,6836925846,2974004633,7598970457,19645433434,18357904988,6989043484,332175134,6670931743,3,106323777,184492808,14011970,16,3337679387,12322456150,5478265433,1016263456,5904389017,5743694811,3689128928,1591788636,2501170585,6924846491,13158270364,8299505241,10997315164,5220488800,15712978716,9969821471,3,104351233,12809801,259098052,14,2494083612,1931223643,2781356758,5903213276,619254610,22191084761,15260701916,6914606489,6675948955,7302604188,2553075102,15156229728,1835947676,36405966556,4,17340106,105179974,172033154,806704580]
private theorem ok_45 : checkLeafNats true 21578 G_96 L_45 = true := by decide +kernel
private def L_46 : List Nat := [1000000,0,355761,127054,5,84894874674149766153395,149365188993217015438599,64892348805488611814604,74037376865194070213669,91541894992301801827393,24,384002,5,32704,192007,64008,64017,192025,768003,7,19136,320008,64017,128020,192022,192025,192030,64004,3,6976,32022,32027,64005,4,2496,32007,32008,32030,15369,4,1856,2569,2580,7710,384010,5,3904,192007,128009,64017,192025,141,2,71,94,205,1,94,1152076,7,16832,448009,64012,192022,192025,384027,192030,16012,4,256,8009,8022,8027,384025,3,3904,128009,64013,384042,3,3904,128009,64017,66156,7,11719,14217,7820,3217,21339,11740,21342,249,1,92,192035,5,2496,96008,32017,32020,96030,384034,3,32704,64008,64017,384017,3,32704,64008,64013,64049,4,2496,32007,32008,32028,768098,6,37696,256008,64012,128017,192025,192028,153681,5,9536,51208,12813,38425,38428,1152068,7,110144,128008,64012,192022,192025,384027,192030,64069,3,2496,32008,32030,212,3,71,89,91,244,1,91,24,2534826011,8531480606,295367,8090165785,9629295131,762749470,39410692815,1172988625,19866362585,47807046364,18168611670,13069226843,4579603294,72296063951,45897483225,16411861980,16365978715,17284445278,2626557337,4131222942,16802928219,37358462558,27254130396,15355868958,1,51618880,42,8448,1,92,7,608135367,453376904,586683402,304568401,242144278,998282075,607653150,4228160,7,11719,14217,7820,3217,21339,11740,21342,1,28685275,12288257,7,3648,96009,16017,16020,48025,96027,48028,6,144427016,706854283,598631823,123143766,738808283,22823774,8705,1,91,6,443457675,1088966159,341648345,376767643,158216412,12463198,4228097,7,11719,14217,7820,3217,21339,11740,21342,6,78978311,528314761,253878538,788092697,205332379,524303838,1031169,4,256,8009,8022,8027,1,516187,8322,1,92,4,193007565,812812114,903787865,645205084,49154178,5,3904,128009,64013,192025,192028,6,655022023,290006665,80639757,662567321,665225051,657295710,12288131,7,3648,96009,16017,16020,48025,96027,48028,5,251616967,113348425,19343821,66709010,147731673,24583171,5,3904,192007,128009,64017,192025,1,68892057,8324,1,91,6,615554183,49006545,95949652,174709275,71066716,129778910,8261,1,91,7,87664128,363466888,24132108,156044881,11382169,29024923,392954588,4096261,3,2496,32008,32028,7,45523520,172364488,673611915,312820822,71378521,350938715,194723230,24577093,5,32704,64008,64017,192027,192030,4,154078601,263412185,168987,78882142,985222,5,1856,2569,2580,7705,7707,2,492867919,74831633,985223,6,1856,7687,2569,2580,7705,7707,3,108842454,283526555,1077918,6144134,6,10752,8017,8020,24025,48027,24028,7,73678528,119072328,90743692,56731732,288444246,208666777,373399131,983175,4,1856,2569,2580,7707,4,379956555,158069209,72846619,305516894,24583174,5,32704,192007,64008,64017,192025,6,377437383,452158281,50031693,518370969,200096859,459247582,24577096,3,32704,64008,64017,7,80255808,980398792,6151564,11202961,134894681,224277852,65189342,49153097,6,37696,256008,64012,128017,192025,192028,1,184406683,49152266,6,37696,256008,64012,128017,192025,192028,6,35513472,1031704648,121424717,60449425,234324955,268462492,24580362,3,32704,64008,64017,7,26812928,530381257,4137036,111133329,724736790,483651739,184573534,73729099,7,110144,128008,64012,192022,192025,384027,192030,5,82922380,10666262,282617817,330926747,262221790,24580363,3,32704,64008,64013,7,155114240,785599625,94604877,1135221334,151842521,1335779163,636435678,9830667,5,9536,51208,12813,38425,38428,7,439136968,54732428,1350381007,455292633,242920027,302907548,40557086,24576140,3,32704,64008,64013,2,624612747,153799567,24576269,5,32704,192007,64008,64017,192025,1,36487885,73729038,7,16832,448009,64012,192022,192025,384027,192030,7,140643008,1279144776,487728397,471782737,227062422,782056345,315686620,73729103,7,16832,448009,64012,192022,192025,384027,192030,5,686755847,546863369,250651082,1083825691,53104734,24576270,5,10688,256009,64020,192025,192027,3,45585739,225611151,167278041,73730192,7,16832,448009,64012,192022,192025,384027,192030,6,1068065607,1099589321,73525578,738832345,950491419,450982238,24576273,4,3904,128009,64017,192025,1,81249233,24580367,3,3904,128009,64013,7,176101696,318587593,584617931,323804049,504247705,614284955,72193372,24576274,3,3904,128009,64013,6,169930632,905389003,593050070,268708249,938418523,1098476382,24576275,3,3904,128009,64017,1,463617563,24580368,3,3904,128009,64017,6,391055943,610877769,145614673,15727698,592162457,280079707,24577108,3,3904,128009,64017,2,390737233,15816601,24577045,3,3904,128009,64017,6,125860160,32373959,685713608,65012813,449505746,24315417,24576086,3,3904,128009,64017,1,160667806,12288534,5,2496,96008,32017,32020,96030,1,96212763,24576087,5,3904,192007,128009,64017,192025,3,86433305,15802203,76449822,2,67041929762395,64494491891420,0,12,2004210125,38398554585,97706587,55057453662,4789216089,1863509086,11428398238,17063728729,20775376475,14792251099,10024867548,51583760094,2,19997953,243453568,15,20269376073,2585281115,23434166878,3025896153,3611439949,4052202329,5410657115,6867460958,28143051931,7262324313,24245233246,31251912411,8721389276,7784609566,2618431390,2,58596417,148178944,15,37810864601,9130979917,12810560089,15171707611,1482703693,5803123545,1792402268,2620613583,43739870171,39005508766,8876074585,58057082459,72754447966,48447067868,24489010974,3,268727042,213334467,62971969,17,11557802462,25081676313,60969939550,15756006091,4237918925,11282957012,17058636507,11940520783,326017878,1367626585,5614110108,3225777753,10182579803,4384437854,29687105244,24698824414,5448099742,1,186775488,16,111443995,4651168205,2262700633,10660790875,77025088203,31903863631,2254467924,12786930521,19085308763,60103787678,1079235870,16971191705,9713333849,8030496347,35389097566,5782398686,3,258692546,48789379,133414016,7,26280657627,6978802509,314360665,18367628126,47695070171,44591404763,19305223900,2,1631827586,83265153,12,92645339609,8085324505,2142036813,1389179742,12183307355,12196885787,2593637785,20255872601,41839208027,62518543966,32201164507,21125707550,2,532370050,35062529,10,1677148633,45677875806,458667099,73407870555,10745742942,2329114331,32077862620,37531772638,4036798238,7204775838,0,12,44312990157,20684800473,35812213214,3554800217,33501745755,22844052313,10685539163,41949521054,80603022745,115053250139,71340996190,19578140380,2,1870648066,35192000,11,27575620123,15802413662,20788687577,37983154907,14169043806,3782805081,10563741275,31038789214,51183257310,2162808606,5510383518,3,182242243,354713476,91165824,8,918970841,24139666014,1223803995,1156699419,3109344857,29039400542,7216346844,15221475038,4,72251650,90370371,3273345,263140160,16,89116058059,8322175437,6277530189,6523564635,6456320729,12589577049,15841469275,36882391902,7591146587,961218137,20886185563,2270783068,13560600158,3378939611,24040752860,5294847774,2,461571458,41423428,10,10152276699,611529549,185435225,36375418014,5760963867,9966282137,17853048411,32486303326,2550585052,30308169438,2,224886915,23844932,19,19131421137,34424914393,1600561628,6648316493,4584018521,20480848475,4375179870,5624410779,48309084,4954870622,11086603673,11740542363,5501048409,6731093595,24067118686,12953884379,7542822622,58255134,4592097182,1,80781700,21,31760401,1442615321,398868510,765157918,18293142097,32387932761,73875399259,6653174412,8991912591,13709632150,8475874137,8278504411,9725924444,13091013918,23986251161,4201571929,32455710299,42706282078,16641849052,16115799774,5962823454,1,423863746]
private theorem ok_46 : checkLeafNats true 21578 G_92 L_46 = true := by decide +kernel
private def L_47 : List Nat := [1000000,0,0,0,2,4217114924518478175338,69919098475658986888231,23,384001,5,49856,192011,64022,128024,64025,128002,4,11968,64007,64015,64025,192003,6,1856,96011,96015,64022,32024,64025,64004,3,6976,32022,32027,133,2,71,90,64009,3,6976,32022,32028,220,1,93,128088,6,11968,64007,64015,64025,64028,64029,128056,5,11968,64007,64015,64028,64029,249,1,92,32042,5,1472,32015,16022,16028,16029,192106,7,1856,192015,64022,32024,64025,96028,96029,192076,5,6976,32022,64024,32025,96029,128012,5,6976,32007,32022,32024,64029,236,2,88,93,51281,5,3392,12808,12811,12825,12828,128017,2,11968,64011,96068,5,6976,32022,16024,32025,48027,197,1,90,153,3,135,89,92,6130,7,264,1931,6031,1945,859,1116,2205,128034,2,11968,64015,128050,4,3904,64011,128015,64029,22,744296474,964395037,8703181274,70708806166,67110494746,132762571292,119080522269,171065897935,30009082841,171823940570,39223879064,9692992921,48945620378,47057114652,66148615709,35172791898,18536777308,44496750173,45920237212,4293809885,8282126108,52920211229,1,119329472,39,10368,1,93,6,950714759,134665167,2212498582,1360170459,1267987356,664666269,8449,1,92,7,96067520,828435979,111986905,928128602,4950107,259665052,852221085,9281,2,88,93,7,422118731,1401208975,889401302,110784280,328804633,165781850,719640476,12545,2,71,92,3,2401217999,343066201,91518556,8192258,4,11968,64015,64028,64029,4,465727695,1229135638,1066158044,86598301,8706,1,91,7,445557120,1027461579,3553002639,1715438422,715528729,2787130844,3196107229,10242,1,93,7,227099840,86220872,1690300815,659948185,373586010,60787803,1532841756,8199170,5,6976,32007,32022,32024,64029,3,120582283,609857110,232876633,8323,1,92,6,657319111,388015883,1412241679,891630550,1236638364,1496142173,10371,3,71,89,92,6,134061696,793507851,232326425,210702554,123496155,167332636,385540,7,264,1931,6031,1945,859,1116,2205,7,390993472,1428777611,2995190351,3067027734,1349227033,1738843612,1420560733,12289028,7,1856,192015,64022,32024,64025,96028,96029,7,92704128,301788295,792707407,128398102,227647640,481488540,343980189,2055172,7,1472,16007,32015,16022,16025,16028,16029,5,230613839,1194079126,336417691,802473756,690532509,8325,1,91,6,2177646223,196584086,123688280,884508123,1254655644,1605709405,385285,7,264,1931,6031,1945,859,1116,2205,4,1519566735,129600153,294224988,1754659357,24578182,5,49856,192011,64022,128024,64025,2,175715979,130891225,10375,2,71,90,2,140522646,9061788,8192134,3,11968,64011,64024,4,12062486,226470362,82606428,381253341,8328,1,90,2,585999951,35745821,4096137,3,6976,32022,32027,3,86131670,364612572,16472925,8196362,2,11968,64011,5,105140423,52790159,1062507990,861580379,686115101,4097099,3,6976,32022,32027,2,61927883,77007325,8192267,2,11968,64011,4,139307399,2954955,423855830,89283996,3277066,5,3392,12808,12811,12825,12828,7,157778496,530559112,572318731,364399768,330072986,159931867,397552924,3072140,7,1984,8007,24011,8015,8024,8027,8028,7,174452096,689670347,2227347983,537047257,47482714,369427611,310916508,3278989,5,3392,12808,12811,12825,12828,3,34716441,14932570,188636573,8193102,4,11968,64007,64015,64025,5,729921871,12467222,419772185,86260316,79804829,2048271,5,1472,32015,16022,16028,16029,6,63049728,136879627,956241103,1045681046,493134489,576735005,2052368,5,1472,32015,16022,16028,16029,6,178948679,965632911,821957078,842715675,798062556,205557085,2049105,5,1472,32015,16022,16028,16029,6,46793472,1384542735,107782360,281899097,292086683,41526429,8335,3,71,88,93,2,421787862,62524444,8192146,5,11968,64007,64015,64028,64029,7,12477760,865853575,312800456,108791243,597538522,637216540,469208797,12288147,5,6976,32022,64024,32025,96027,6,90225415,445783371,1632735126,1134310427,48985244,49125597,4096276,3,6976,32022,32028,1,586625564,6553875,6,5568,64015,12824,38425,12827,12828,7,169938304,129934859,1017303375,215895446,188099096,407842841,48314266,8192084,5,6976,32007,32022,32024,64029,6,87085824,2663965131,793355288,667628570,241161820,1704997981,8196371,2,11968,64015,3,276450331,258761820,382647325,12289109,5,6976,32022,64024,32025,96029,6,3032135887,1227055513,662138458,728300187,491115548,1482602973,12288086,5,6976,32022,64024,32025,96029,6,627192455,457721743,513331414,520402648,62044828,669917597,11,140149821469,752843195524060,252841352463325,195319329486230,434047759769,779167165318556,696011142305181,5368880207389,511190588577564,494675375159069,233091366238045,0,7,2380006102,35378959322,37167543259,25354098074,17300256410,25276839709,76274624349,0,11,9328194076,15126741533,39690834652,92390732751,77331133398,48348087261,54601811350,35362289052,15021176412,4745004698,15228921500,0,12,18948858588,14503125967,155033416662,39759098845,25440294299,17536333212,34129155485,7439148698,11991807644,3434096412,55554975517,73158678365,0,11,50747822614,32203682332,43940352982,38848202139,22007109020,31041017372,43429090973,9031911131,58524186332,63711160093,26923104093,2,75361921,14636544,17,20581593565,6923170326,48400368156,73136767702,28953178842,100362601423,846398426,28304471005,24395457946,66427938203,282101339,12443809372,1327023772,36990330525,42187364060,45318252253,6382536476,0,12,14269944349,40437007051,56502076374,17052169178,16440702360,19508516250,72749647261,29872756378,51902482077,11942622940,24556803868,65091241757,0,15,25698243037,10222633500,12543611612,30934033359,159299613654,99384886678,192591291802,77726975388,20133918235,82880677405,47455151771,23874963100,430937757,43846846237,121774864221,0,12,56687481372,4048351964,77309436879,122360435670,168067892189,47602587032,1122596250,45250561435,5627069981,68321576541,11687580,33097545436,0,20,14571848150,20234076694,80127123996,33968812747,21200458459,223881368527,145835107290,153474302940,115626537949,49477404056,29534610842,27137668507,62501520925,31199544922,41933899357,53117695644,20734899869,9821992668,15756424988,19397015325,0,17,1339150364,48995013078,3504681500,81230098973,12921258699,11412566742,22372066012,114671535055,70255825878,94319793113,27535381915,50398934428,15095453276,30011676253,20080072346,4230440604,15099705053,2,340338945,367087680,13,49196274141,9729032924,162276762575,130187772886,63114617816,22548947932,132904969181,27431064984,3996509594,30254200348,62067234333,51624847068,50810668893,0,16,3419721756,10164601302,26181173725,4934853323,20123468502,3744039644,184079180751,228250215382,39872050139,99080123356,135335539677,15722591773,2957895322,1041925916,25989314333,27260528477,1,144487360,14,11675824598,5680284125,3697693387,6739374812,24582157021,143694083030,163143214043,4280440216,33418429851,5772584476,3741456026,40526608029,97315612380,97562597085,0,17,460701718,25365533404,46772429533,41656783823,78900462550,19705033690,135299740635,83207562204,22983787928,8729773466,55051494811,30841464349,14122354268,56635324061,80528299740,133823293149,26394138397,1,412561345,20,6602702870,129879003606,38768128475,33130234332,15243149789,7439147723,8990753487,45874819805,4716684251,8008275352,74953299354,133798311323,42460042652,6467884572,24231474844,63145309853,80051234523,103059052252,65570272989,16577423133,0]
private theorem ok_47 : checkLeafNats true 21578 G_90 L_47 = true := by decide +kernel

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
  exact split_step ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ G_89 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ G_91 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_93 hG0 hG L_43 ok_43)
        (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ G_94 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_95 hG0 hG L_44 ok_44)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_96 hG0 hG L_45 ok_45)))
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_92 hG0 hG L_46 ok_46))
    (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_90 hG0 hG L_47 ok_47)

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
