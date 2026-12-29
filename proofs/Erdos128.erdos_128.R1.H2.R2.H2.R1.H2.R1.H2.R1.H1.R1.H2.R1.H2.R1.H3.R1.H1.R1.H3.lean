import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       ¬ (0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3))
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
      ¬ (0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5) →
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (14 leaves) and Proof of `OMA.solution` -/

private def G_4 : List V7 := initFacets
private def G_61 : List V7 := G_4 ++ [⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_62 : List V7 := G_4 ++ [negV7 ⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_63 : List V7 := G_61 ++ [⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_64 : List V7 := G_61 ++ [negV7 ⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_65 : List V7 := G_63 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_66 : List V7 := G_63 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_67 : List V7 := G_66 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_69 : List V7 := G_64 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_70 : List V7 := G_64 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_71 : List V7 := G_70 ++ [⟨-50, 2000, -1000, 0, 0, -2000, 1000⟩]
private def G_72 : List V7 := G_70 ++ [negV7 ⟨-50, 2000, -1000, 0, 0, -2000, 1000⟩]
private def G_73 : List V7 := G_71 ++ [⟨-2440, 2000, 2000, 4000, 4000, 1000, 1000⟩]
private def G_74 : List V7 := G_71 ++ [negV7 ⟨-2440, 2000, 2000, 4000, 4000, 1000, 1000⟩]
private def G_75 : List V7 := G_74 ++ [⟨695, 0, 1000, -1000, -1000, -3000, -3000⟩]
private def G_76 : List V7 := G_74 ++ [negV7 ⟨695, 0, 1000, -1000, -1000, -3000, -3000⟩]
private def G_77 : List V7 := G_72 ++ [⟨2360, -1000, -4000, -3000, -4000, -1000, 0⟩]
private def G_78 : List V7 := G_72 ++ [negV7 ⟨2360, -1000, -4000, -3000, -4000, -1000, 0⟩]
private def G_79 : List V7 := G_62 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_80 : List V7 := G_62 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_81 : List V7 := G_80 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_82 : List V7 := G_80 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_83 : List V7 := G_81 ++ [⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_84 : List V7 := G_81 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_85 : List V7 := G_82 ++ [⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_86 : List V7 := G_82 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_87 : List V7 := G_86 ++ [⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]
private def G_88 : List V7 := G_86 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]

private def L_29 : List Nat := [1000000,1000000,0,1803667,0,21,64042,7,2496,32013,96023,96024,32025,32030,128032,384025,6,10176,192013,256023,256024,128025,384032,163,2,88,94,96081,5,4416,48011,16023,16024,32025,149,1,95,9698,6,576,6423,6424,3225,4830,4832,15430,7,192,12823,12824,10265,7710,7711,15392,640050,7,37312,64013,640023,320024,384030,64031,576032,15398,7,192,12823,12824,2585,7710,7711,15392,64076,7,2496,32013,96023,96024,64025,32031,128032,147,1,94,9606,7,576,6423,6424,3225,4830,4831,9632,197,3,88,89,95,384012,7,33216,192013,512023,512024,256025,192031,768032,128017,2,11968,64011,640049,7,28224,128013,320023,320024,128030,128031,192032,9684,6,576,6423,1624,3225,4831,4832,9700,6,576,6423,6424,3225,4831,4832,25668,6,2752,12823,12824,12825,12831,12832,384010,7,33216,192013,512023,512024,256025,192030,768032,96072,6,12864,48013,112023,112024,80025,144032,22,4523737088,52214841357,84026064919,131851657240,56966680601,40977829918,103082942496,231858000600,13846659917,49303999321,111158596447,550073656799,39257282016,8913024542,313805211167,37828249177,67763181150,205785536095,38514460256,34639247262,233257318303,503928203232,0,35,6144256,5,4416,48011,16023,16024,32025,7,66133248,3635557015,3515514264,576776729,3108361438,2859036063,3499358496,614529,6,576,6423,6424,3225,4831,4832,1,220289945,4097026,7,2496,32013,96023,96024,64025,32031,128032,3,4898491991,3277606872,2037477472,4096259,7,2496,32013,96023,96024,32025,32030,128032,7,1371405248,1077987725,874373079,4859060696,115175582,4089955935,2280972448,4100100,7,2496,32013,96023,96024,32025,32030,128032,7,1333248,1319847629,8455604247,7728720664,2697535966,155217695,8917678112,24576261,6,10176,192013,256023,256024,128025,384032,6,103611456,412681037,3012933976,1290988569,378517726,81461087,24578054,6,10176,192013,256023,256024,128025,384032,2,108245005,1491994911,4096071,7,2496,32013,96023,96024,64025,32031,128032,4,4899337495,3278452376,93943129,2045561312,24580104,6,10176,192013,256023,256024,128025,384032,7,1120107008,7283621069,13560902167,5912860568,4118827673,2149591582,5279800736,614657,6,576,6423,6424,3225,4830,4832,7,1096566336,1320929421,4233471640,1383003801,187662302,3033222687,1822053280,40960137,7,28224,128013,320023,320024,128030,128031,192032,6,673684224,5169355863,6539718296,3222887577,6952195550,5996974944,4098058,7,2496,32013,96023,96024,64025,32031,128032,5,673282816,2154821335,1235177304,3983837022,498783327,4096075,6,2496,32013,96023,64024,32025,96032,1,1703968,614916,6,576,6423,6424,3225,4830,4832,5,986181655,2634977368,3112318046,191794207,1898858400,24576132,6,33216,192013,512023,512024,256025,576032,6,6174554263,4748384664,1679908185,3140053470,36646111,7117205728,40960524,7,37312,64013,640023,320024,384030,64031,576032,1,638519065,6146188,6,12864,48013,112023,64024,32025,144032,1,1699608,40960518,7,28224,128013,320023,320024,128030,128031,192032,3,397652312,1414915545,1101030174,1639488,6,2752,12823,12824,12825,12831,12832,3,1107018584,94905433,990931488,24576140,6,33216,192013,512023,320024,64025,576032,3,1699607,46971609,1703968,4097036,7,2496,32013,96023,96024,32025,32030,128032,1,980131360,6145094,6,12864,48013,112023,112024,32025,144032,1,500574744,6146189,5,4416,48011,16023,16024,32025,2,943468952,889375257,6144520,5,4416,48011,16023,16024,32025,1,1814539934,4098190,7,2496,32013,96023,96024,64025,32031,128032,6,700663872,2851762445,5425976087,10294754648,5465190105,11539003680,4096143,7,2496,32013,96023,96024,64025,32031,128032,2,1943307405,481728223,614922,6,576,6423,6424,3225,4831,4832,4,1557145165,198263959,1457982744,2662676830,4096080,7,2496,32013,96023,96024,32025,32030,128032,2,20402519,1433269913,24576145,6,10176,192013,256023,256024,128025,384032,4,3764681047,3310458840,1780499550,1573951839,24578194,6,10176,192013,256023,256024,128025,384032,5,2896531981,5021787735,7042156376,4732022233,8638714720,615501,6,576,6423,6424,3225,4830,4832,1,797197655,40964371,7,28224,128013,320023,320024,128030,128031,192032,1,1014434008,24576258,6,33216,192013,512023,320024,256025,576032,3,422743,854104,46971609,10388,1,95,7,428480000,2875561101,3034446807,1359756440,7402521,1534180318,2043605152,8711,3,88,89,95,2,703192,3407840,19,1062643257368,1794474569753,2452560436929367,903295467381592,2033297124713312,8458830214514135,11776779387700696,5876102376367577,2931306736362974,15434309777892832,3730160689514008,3959483463546393,981361285465630,10476422825162272,865756832306777,280374316754527,5019560930240096,1535527291484064,6810737558165536,0,7,62234656,9110360,22268126046,186766472671,28725765727,34685458016,89811445664,0,20,24331448344,985174041,22947520544,61631107808,50873779031,179369517913,22268126046,1333368280,434136004057,50955498974,220290721247,356043372057,54113822,67836732959,133596550745,236347614814,548993574496,107370366880,228894590944,43967146016,0,15,5283864,26824736,6927192,33276511065,22268126046,15681836504,488708117982,145401312,15681836568,2400294425,365985416734,6927903,291022427742,89169167968,525945816992,0,22,5620015128,14997848089,915244544727,453475697368,398411055840,38209966936,31636394841,330851341150,97311941471,108774872,63050700249,124520797662,412220327391,164160808416,52537886233,334237652510,284929869343,332076697182,128257865311,452492122015,498891536288,346680580064,0,16,3772989465,268974355161,34541089623,25168048985,151312987607,152618747352,85880927710,305785091552,28216079902,26029258272,31383721566,86792787552,48485902238,49262331808,169990342623,91672946720,0,18,1516658713,28908503072,151247114967,26895709005,213435671384,316274291545,27608536,363012732377,222208751070,374337521182,80832611872,176293996126,81127605856,282120681374,272076396448,141070440415,17727801312,85386954784,0,19,17892814872,101286429528,103480341337,98369545055,55871292256,115451229656,207497868766,351131366879,37484299744,115496232472,87246124569,252485588510,140760458783,20442510937,30286022240,150227535774,90273232799,83402876832,236964968416,0,9,22268126046,81720793,54113758,186848191967,3033511449,6012360286,28725765727,31543170656,90219763616,0,14,35194634272,343639401175,820364571352,1219433988832,248250950477,489672766295,211578303320,414890746713,302602425817,70324852190,245691336222,57821173337,417439057822,176909186975,0,20,43692249943,75905782617,392841479640,232972666329,91930187230,483476354527,186922931680,392841479704,341770941977,450728605214,400726210079,431129388576,336506898014,177957832287,362540459616,234300835742,199722489760,182978308063,270126098400,162259879968,0,16,24211460120,29072752672,253824783063,50329674456,17554911968,46775026521,22268126046,34804762072,75866510809,170722702815,33499006488,16903738905,67836732959,144618341982,107370366880,166275233760,0,21,2026643479,37801971736,47698030617,65044529184,1028981007064,684412322528,55421453133,277611008857,136381912,316263728601,152630576606,493486323167,120122775071,406664132128,254551266910,91044861535,43670771296,347430438815,127062968287,297188632544,368917866528,0,13,218100448,33276511065,22268126046,15598753240,488708117982,15643756056,43268974105,365933491742,40865220185,291022427742,40865220191,89314567776,525727717280,0,22,16495329303,62390702104,38336745497,36740964384,584352989912,223485166304,33083876183,37662843737,153493025630,98369545055,5376939480,71014032862,384215246303,4636816864,5421942296,56323565081,86142518873,136368043614,10638542431,29239801440,214574901151,181093677024,0,19,24100261911,72648437784,29188190233,65609920544,370881934040,13451252567,59239134041,7397864286,97311941471,135347607006,425644525023,24414840288,85882643998,215398856223,107378624095,109715424864,344509978526,136978483104,375278921696,0]
private theorem ok_29 : checkLeafNats true 21578 G_65 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,135642,558386,510516,0,23,384042,3,3904,128009,64017,128076,6,2112,32009,32010,32025,32027,32033,128025,5,1856,64009,64023,64030,64033,163,2,88,94,9681,6,576,6423,1624,3225,4830,4833,149,3,91,94,97,96098,5,4416,48015,16023,16024,32025,198,2,89,93,384050,5,3904,128009,64017,192027,192030,166,1,93,147,1,94,1285,7,64,408,281,539,157,670,801,1280003,7,59712,64017,384024,320025,64029,704030,256033,48006,7,1024,16009,16025,8027,32029,16030,8033,64010,4,2112,32009,32010,32030,384009,6,30144,192018,64023,64024,128025,192033,197,5,88,89,91,94,97,25617,4,2752,12823,12830,12833,128049,7,5824,32018,64023,32024,32027,64030,64033,48084,7,1024,16009,16025,32027,8029,16030,8033,1380,6,64,408,281,539,157,161,708,6,64,88,281,219,157,161,48012,7,2048,32009,8025,16027,16029,8030,16033,25,207187977,3652255769,2422992923,5702483997,2029346846,57002467914,2652168792,10916344409,26986750555,71919481441,20515472025,42311238299,619606685,23342502558,2752091229,7439725665,5729265179,28110419485,23811237409,28304381531,1202746973,5975520862,14227592923,4135925473,10830288734,0,41,614656,6,576,6423,1624,3225,4830,4833,7,148084928,549173400,642810777,1221006043,691532765,674231454,429789729,24576065,5,3904,128009,64017,192027,192030,7,317458496,494749143,983872216,454515481,1171518299,1668118046,625682849,82050,6,64,408,281,539,157,161,5,1243980169,509138713,416971035,867653085,270229473,8193027,6,2112,32009,32010,32025,32027,32033,7,440380352,58848152,56701145,1306242331,8142557,773096222,486225889,24576260,3,3904,128009,64017,4,900938185,145339985,392886941,981282270,24580101,3,3904,128009,64017,7,39198016,661712201,1015310353,1701251671,271078872,211875417,792690462,8192262,5,1856,64009,64023,64030,64033,7,282972544,24303369,1221331799,173924632,225091673,545163294,1030920481,8194055,5,1856,64009,64023,64030,64033,5,108420992,1040963785,301078231,76877848,484536347,8192072,6,2112,32009,32010,32025,32027,32033,7,43828992,1040487689,35948049,269272,626212889,1542706267,682960093,8196105,5,1856,64009,64023,64030,64033,7,399195712,1171337289,2342038999,940201944,1046698585,1488502174,1663199713,6144258,5,4416,48015,16023,16024,32025,7,221173888,494223832,716252377,1699758619,869998557,816618462,903648865,8192129,7,5824,32018,64023,32024,32027,64030,64033,7,97953600,495745417,1474730127,396208472,911648729,105730525,1222503585,8194058,6,2112,32009,32010,32025,32027,32033,2,809956441,233321757,8192139,3,1856,64009,64023,6,1020718615,209583000,334397849,106670941,162212574,361671521,8192268,3,1856,64009,64023,5,85736655,89867225,237425245,572450014,449187745,8716,1,91,7,36440896,225341329,267542674,2053231575,439473693,1500849246,1304197025,8192077,3,1856,64009,64023,5,168468055,236366937,611826077,340018142,689194465,6144517,5,4416,48015,16023,16024,32025,5,281303383,19569560,759216025,1651642589,146299809,6144133,5,5952,48009,32023,32024,16025,2,249683609,116735521,8270,1,91,6,272576,219957514,113085969,790038103,118088792,336078363,8335,1,91,3,153005465,287174622,482370145,24576528,5,3904,128009,64017,192027,192030,5,1702788695,204433048,602133853,2168976030,1569903137,8192519,7,5824,32018,64023,32024,32027,64030,64033,5,216501585,46135512,154810905,515813726,447974433,42048,6,64,88,281,219,157,161,6,89889664,379840338,115555799,30201752,508107294,1169697825,24577040,3,3904,128009,64017,7,307032384,606419017,632361034,199819537,1158107031,698267291,203776670,3072064,7,1024,16009,16025,32027,8029,16030,8033,7,186713024,129392913,252526616,786788505,730736987,20859485,204148510,4096071,4,2112,32009,32018,32027,3,27478985,72130263,163767577,820295,5,1216,6409,3218,3224,3227,2,192077271,104992413,614921,6,576,6423,1624,3225,4830,4833,6,908159959,1042979353,95723547,1221159773,91888030,798187297,8194193,6,2112,32009,32010,32025,32027,32033,4,549207817,674681177,876418267,12540897,8192146,6,2112,32009,32010,32025,32027,32033,3,375409737,997961691,1290260830,82442,6,64,408,281,539,157,161,3,1582078025,115331545,749048733,24576083,3,3904,128009,64017,3,1881182601,385127131,529387485,8192148,5,1856,64009,64023,64030,64033,2,557390489,653677409,8194197,5,1856,64009,64023,64030,64033,5,826499081,1032884375,698831963,1134725022,628222625,6145110,5,4416,48015,16023,16024,32025,1,338407449,983190,6,192,12823,5144,2585,7710,7713,1,91144161,983565,6,192,12823,5144,2585,7710,7713,1,91813725,24580367,5,3904,128009,64017,192027,192030,1,322432030,6144266,5,5952,48009,32023,32024,16025,2,108900489,248308257,823562,5,1216,6409,3218,3224,3227,2,395244377,450381153,7,421313733617121,19239280350809,48713630160478,526221954238049,174135206622945,451135566878625,383419671255137,0,16,19088429641,38030860894,19649331809,10429870745,55563133601,12423337054,27474105945,89073325659,33337927261,7398516318,11797350107,61757621985,40624150369,66851887006,78037567393,26026723425,0,12,66592178761,44131631709,90494550622,81691378337,10370258009,6088344729,4590232734,123937051809,16931706329,103946458590,167200345,93585447009,0,17,67691074142,24393385049,8454911069,194618229921,134298035671,173131597278,16987887133,19106059809,74038433369,42750576221,10724697694,141784901217,27096643291,38632634078,108967921377,15852549981,104905058206,0,16,12951773217,51502228057,27699122785,33666544286,73116636318,27585140189,48436704798,37599688281,84948768347,27392452189,79495321310,21827565281,5724796766,16175159137,139779037086,21755000737,0,18,1397477979,2165703265,24051967069,1021138457,14366078494,15203440217,80680572507,36269135453,86598612574,77522400865,93819926235,178995988190,145282025185,41799608158,71174690657,58202310558,145180120993,173795555425,0,9,1285911641,5475808349,34780906969,26970293849,28627171035,8783120221,38851037022,43259848545,28274317409,0,12,40873182177,91984930270,18991035873,30496945753,67301906011,45530203742,31350441691,62238476001,1841497949,13595457374,37541189534,94377203617,0,7,50316551771,10850149981,1446811355,56364078817,958105437,25660614558,33089706081,0,13,67880006241,12182418401,4634666077,32192218206,23557305889,13372442201,20220077659,14726252125,56842647134,567092833,84560385885,13209847710,79648835489,0,19,303958431191,90347312600,43187869145,269911684573,143074469342,255249364449,17253791256,114657351193,119829779997,61358925342,97424799265,75162719833,178550642267,45362439773,53075338977,50813491037,499795806,37481789281,44755867550,0,14,16041337953,5267428825,3116213725,9062041113,37747910237,18036893278,2891319003,9416009438,40547419997,5164259166,43647354721,3422316446,28208420769,119442143329,0,17,6470905889,51684946505,3855082078,15039578785,5396182105,24899495005,27459634713,15785252385,65031263833,79592822365,15440402014,22946997857,12388386523,27218917213,42834900830,92929124193,23100082078,0,17,16362386009,1671697561,103748769239,273747817950,278199789025,3746776600,56458249758,9860908577,13203502683,5811590749,64627713630,18938308445,3244484446,11960870753,167431821214,281361962913,189016975457,0,18,193753113,25333596745,521884249,2722894941,43471451607,47169451481,58630223325,24513258974,17533175265,1720448541,19391211038,20530304545,19854800473,20253931099,9275598433,48900409057,45629593502,35985553313,0,20,876556313,57696174665,16368128601,77751558747,24566800989,84870271582,63072002657,80772903577,56748573345,23763563489,18395542621,7146603677,15539299486,31543559646,10007606753,11988358745,48547698267,3183498849,29972612827,28779157406,0]
private theorem ok_30 : checkLeafNats true 21578 G_67 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,1000000,1000000,0,0,21,384025,6,10176,192013,256023,256024,128025,384032,512081,7,23232,64013,128023,64025,128026,64030,64031,64076,7,2496,32013,96023,64024,32025,32026,128032,128100,6,7488,64011,128023,64024,64026,128032,128049,5,5696,128011,64023,64024,64032,128005,6,5696,128011,64023,64024,64026,128032,147,1,94,640042,7,28224,128013,320023,320024,128030,192031,512032,15430,7,192,12823,5144,2585,7706,7710,15392,197,1,90,1280003,7,59712,64013,576024,256025,64026,704030,256032,32009,6,2368,16013,16023,32024,16025,32032,640010,5,59712,64013,64030,256031,256032,384012,7,33216,192013,512023,320024,64025,192026,768032,16004,6,2432,16011,16023,8024,8026,24032,64020,6,6592,96011,96023,32024,32026,128032,128017,2,11968,64011,128038,7,1216,128011,192023,128024,64026,64030,256032,128006,7,7488,64011,128023,64024,64026,64030,192032,163,2,88,94,25634,5,2752,12823,12824,12830,12832,23,7517966336,29614665741,61503164439,13438570520,61694799898,43270844447,90147745824,18549723863,31487484632,65640862551,20808987481,31239308122,43147883358,83605996384,67815769566,8670111264,4884571737,16252303002,56131384990,55320467104,9953134494,41437267871,114699794336,0,39,1640576,4,2752,12823,12826,12832,5,879875648,530189709,265456023,1163205150,152240864,40960257,7,28224,128013,320023,320024,128030,192031,512032,3,581200384,72264794,2393375,8194178,2,11968,64011,6,660136320,1073915275,57025549,165903129,119241050,128807774,24576131,6,10176,192013,256023,256024,128025,384032,6,540575936,715317453,1581684567,894927512,1379960350,1532067872,4096132,7,2496,32013,96023,64024,32025,32026,128032,7,1005847936,9422796823,2131144344,7040107930,1583864862,3146383199,9162410400,9221,1,95,2,424268506,784683486,4098054,7,2496,32013,96023,64024,32025,32026,128032,7,1005847936,9389391127,2041788248,6828112730,1332560286,2878855903,9373097056,32768263,7,23232,64013,128023,64025,128026,64030,64031,7,660789632,4298203339,4574517591,2730496856,2573760986,1362762526,5492066592,24578056,6,10176,192013,256023,256024,128025,384032,4,547234816,323617677,276018583,983133214,8192071,5,7488,64011,128023,64026,128032,5,895363799,685305240,613128346,912435038,35240927,40961033,7,28224,128013,320023,320024,128030,192031,512032,2,237526295,134563808,8192522,6,1216,128011,192023,64024,64026,192032,4,24789207,85422234,135562846,387722272,8192139,6,1216,128011,192023,64024,64026,192032,3,982323864,21215326,535466080,8192076,6,1216,128011,192023,64024,64026,192032,1,822362656,983117,6,192,12823,5144,2585,7710,7712,1,53401945,9294,1,95,4,243904855,533762010,1489171615,1015046048,8271,1,95,1,73224640,8464,1,95,6,516523136,1650572173,5292470295,5144985176,1157004126,8836731552,4096133,6,2496,32013,96023,64024,32025,96032,1,30763934,6145105,7,12864,48013,112023,32024,80026,80031,144032,3,19798360,139256921,520337311,24576081,7,33216,192013,512023,64024,256026,256031,576032,3,209714647,220487322,357842336,4096082,6,2496,32013,96023,64024,32025,96032,1,341604960,32768529,7,23232,64013,128023,64025,128026,64030,64031,3,566445335,977086490,71782238,983307,6,192,12823,5144,2585,7710,7712,5,194046551,195292376,27528158,409495711,89748832,614656,7,576,6423,3224,3226,4830,3231,4832,2,11733335,351782553,4097043,7,2496,32013,96023,64024,32025,32026,128032,5,1154737239,716704024,691975450,757492255,2528365664,983557,6,192,12823,5144,2585,7710,7712,4,168500183,552051993,30763934,27033823,32770189,7,23232,64013,128023,64025,128026,64030,64031,1,623794586,8192128,6,7488,64011,128023,64024,64026,128032,1,112318618,9218,2,88,94,5,1476746199,872381144,539714905,720824794,3254907104,1642752,5,2752,12823,12824,12830,12832,6,2016830807,498216152,751530266,491139806,712783903,2457616992,8192066,6,7488,64011,128023,64024,64030,128032,2,146783513,10180895,24580113,6,10176,192013,256023,256024,128025,384032,5,197646103,251023384,220010586,1082527967,287332640,24580372,6,10176,192013,256023,256024,128025,384032,5,17479936,1709785291,690263181,171595230,204542815,1639490,5,2752,12823,12824,12830,12832,2,248814551,138610778,24576137,6,33216,192013,512023,320024,64025,576032,4,610239383,1120762136,121305882,1219396960,24576072,6,33216,192013,512023,320024,64025,576032,2,140448984,125554207,24576275,7,33216,192013,512023,64024,256026,256031,576032,4,162167512,114444250,227820063,715684640,40964368,7,28224,128013,320023,320024,128030,192031,512032,7,371796288,2558504077,7464469207,1807248600,6467124826,1979433503,9324760096,19,239677979165406,2402780998448599,1455708302247384,1363877458597337,1616649497142746,996298338436574,5225349035021792,587848932709913,173128298202655,55444275967520,65927420315230,895322136442522,599186229577374,790448147773087,3444040878069408,22063975511966,1063363335108512,2433271741827040,3188555567597600,0,17,1295978527,1482080288,4241994455,146719216350,8664482649,103305758168,104640378335,69408142816,32688920094,61667644960,22387979865,26545579610,44069320287,24943724190,20360193952,1993263071,56703756256,0,12,42191581911,119936471774,43371660121,20521399767,34003477976,63509407198,4740019679,44577830432,10027423321,31236859487,52938778208,51387287519,0,12,18056237080,2553950239,124650083032,117184778974,59168301791,48269267799,65776972640,21439895064,1715901978,80164337184,5937370782,18556831392,0,14,9925070872,24018739232,121475396318,1035043673,9990014426,95653119455,9443522016,9990014490,35915126362,60335507039,33836201568,20919957150,23401731998,43867142112,0,10,21286236192,13915444057,1761801054,18005018071,70865995226,1980978654,84314961434,50717455962,13273622112,160778532512,0,15,4385685536,22665569113,2067751776,113849652696,24273139162,23790388760,25047266842,18512897567,116304590368,10408244830,57075439258,24318375582,3634263968,68141463519,284960800,0,22,96247001111,35615252504,41528537114,36482428958,111022932000,210304684762,160172733150,182841463520,146102924119,2967896921,35122086746,49082860383,77809275744,51112515032,8109290975,30559041054,10166863392,10761266777,60906047071,26412037786,12901389984,20083603423,0,19,12890664983,20946935832,10339495962,6699249694,9234272287,47385501728,246904947422,6623576919,8429171546,37942863321,2797422046,61836944863,20971443680,21506557465,50813875802,91984688735,123694454368,16802834080,7318243230,0,17,4140515351,21082210328,9023926302,23289876511,22591168544,26510041945,14220268383,84099945944,4735456735,36833306136,12851775006,110587717152,32070641306,31751030431,4594063262,33575098272,63690967007,0,12,3426287641,1248002078,84863353562,123247788768,9504883544,11798680415,36497843673,57991960158,19503154842,33900537823,12973316064,31557507104,0,19,3691384855,8001151000,55488538,1106755614,2355249183,36892779353,9065083742,21370442591,564114903,16794875352,78213625310,20531562010,62392374815,106293003808,84998567518,58918315615,7303280542,127897413536,33416939487,0,20,951189528,2821496858,164073502,2768015391,9276915744,28735816537,1546625887,133592315352,10524595680,29152806424,70517876250,10477430303,130030777888,14550617,3699414624,33160238746,9391302304,328148894,73204832223,9431054368,0,18,29738709016,1144250394,7471112222,9431130143,112380195545,10677342942,48269267799,34952508248,75780408160,20329117152,16252302874,40514840096,7342466654,1948673631,12507240095,55561160352,7318243230,99234871200,0,24,96325107735,45474820120,42513342490,37529772062,58576927,130243448864,224964453082,160476095198,151278719712,150374331223,64977261400,37723411289,10881626975,89677075296,13709194711,12805830104,19218359832,21927036442,36082890330,47067375199,6401693344,7318243230,42386397151,3302758368,0,22,15373266968,10125856798,19101151263,8266645536,6456599256,114176123615,103178126048,3033908055,28416533338,19850078,17079211480,6049465824,16400827928,9477260826,11418834463,22768940638,6637823646,1647408799,10879231648,2852112286,17556707295,6622668768,0]
private theorem ok_31 : checkLeafNats true 21578 G_69 L_31 = true := by decide +kernel
private def L_32 : List Nat := [1000000,0,0,0,8,15300540826339267837011,85224855005263071116344,86417286239617552532730,88062639916374793700596,1806137167774621013247,69612066969499564960778,40141347575855020600626,117815713723816219821115,21,384025,3,3904,128009,64013,3072081,7,189888,320013,128016,288025,288026,96031,288034,384076,3,3904,128009,64021,2688100,7,129216,192021,608024,128026,704027,128029,32034,4224049,7,155712,832013,256020,1056024,960027,384029,96034,576005,7,10944,64013,64016,96022,96024,96026,192029,147,1,94,768042,5,10688,256009,64020,192029,192031,198,2,89,93,197,1,90,1152003,7,40256,64020,704022,64026,64029,64030,192034,384009,7,17856,128009,64013,64022,64024,64026,64031,1248010,7,69056,160009,64020,384022,48025,336031,96033,384012,4,10688,256009,64016,192029,460820,7,27328,89609,51213,64016,76827,230429,38433,6144017,7,576192,1088013,128016,192026,768029,192030,192034,166,1,93,2688006,7,73152,192021,512022,128025,960029,448030,128033,163,2,88,94,2560034,6,259136,192020,128022,832029,448031,128034,12672084,7,508608,1696016,544021,1632027,1920029,1056033,480034,25,2271703040,3043962898,1338048534,5659951128,2372616218,14469873694,366362655,11578049108,8730124894,6167822945,983114338,5651415890,710509410,6301942678,3403051929,11014145048,304620577,1269794081,11812595039,3384694241,2065401377,19960358490,20342928989,5362189921,1763616610,3,139300800,144811073,90158210,44,430082176,7,636864,160016,928021,576026,768029,96033,192034,4,488158806,124657433,594051485,94816223,49152257,5,10688,256009,64020,192029,192031,6,984600278,590024344,117069850,269148253,199282719,251516194,393218178,7,576192,1088013,128016,192026,768029,192030,192034,6,968750550,551792345,60925533,122691102,266406303,128576482,24576131,3,3904,128009,64013,5,602938770,706525143,680402136,415454623,117973666,24576132,3,3904,128009,64021,7,220303488,534694537,799374802,261047896,591519771,105162913,100061474,9221,1,95,6,350590089,561059154,77060246,1422196637,1731216735,45374369,24578054,3,3904,128009,64021,7,515873728,332001609,789179154,545870872,540236507,93334557,182737697,270336130,7,155712,832013,256020,1056024,960027,384029,96034,7,246376128,278122068,436081432,25361758,50574751,131624801,20901538,196608263,7,189888,320013,128016,288025,288026,96031,288034,7,333952832,309035597,176436496,305458006,486839770,696348893,199145182,24578056,3,3904,128009,64013,7,552155840,1661556247,1370079000,313540058,1629684765,1570983902,267690847,811008071,7,508608,1696016,544021,1632027,1920029,1056033,480034,7,67274560,244641353,150359629,83884052,241341847,128911832,383506525,49153033,5,10688,256009,64020,192029,192031,7,327584064,921107789,1800199382,162924312,801996954,2656377755,1513209438,8714,1,91,7,427852813,728321238,1088044504,657316827,375818718,290314593,83755106,8331,1,91,7,45613440,93177421,344277336,46180699,179259613,105014241,62093730,8268,1,91,7,59166912,13274377,200353229,205220306,201639319,13760477,684257,212992077,7,82624,64020,320024,320029,192031,384033,448034,4,355701710,301403349,3216346,232961890,8270,1,95,4,56962778,1050223005,316324830,56813858,8192266,3,1856,64009,64023,2,90219866,112092962,8463,1,95,7,51914688,597288585,113041301,406010774,1296989592,330561311,334682913,8192133,3,1856,64009,64023,4,15513677,249456538,85489758,92248866,442368080,7,423872,4288009,576016,128021,384023,576033,768034,3,22487581,344199839,41609313,8192081,3,1856,64009,64023,3,169369753,487793181,49979682,196608528,7,189888,320013,128016,288025,288026,96031,288034,4,104346765,2348672334,98414232,81914651,212992267,7,82624,64020,320024,320029,192031,384033,448034,2,502099997,47171105,270336520,7,155712,832013,256020,1056024,960027,384029,96034,2,108117215,30415842,163840256,6,184384,64021,384022,576029,704031,384034,7,356634176,6727949,316292752,90163158,504561373,399873630,4000417,24577042,3,3904,128009,64021,7,245890624,47864077,272253328,319677974,382655389,15237662,49332577,212992517,7,82624,64020,320024,320029,192031,384033,448034,4,75578637,278216144,284652570,179352866,172032128,7,129216,192021,608024,128026,704027,128029,32034,7,58982464,47178569,287004813,550929688,136636125,189556446,179246689,163844352,6,259136,192020,128022,832029,448031,128034,2,75744285,13173410,237568066,7,160448,448020,512023,32024,896029,320033,96034,7,151798912,110321353,583459789,546666584,689928093,581906846,104176225,24580112,3,3904,128009,64013,7,232898048,145325769,653572944,518660123,324272733,31835743,28098977,24580371,3,3904,128009,64013,5,18213641,1142384717,579243154,758475160,198997147,163841090,6,259136,192020,128022,832029,448031,128034,4,196898262,189016666,173063197,157995938,24576072,4,10688,256009,64020,192027,3,93648841,151828447,24520353,49156367,5,10688,256009,64020,192029,192031,6,382704781,1874364498,992233179,262868445,650370657,19599778,43008529,7,9792,80013,32016,48023,168024,48027,72034,6,93907222,208734489,71166682,2213071453,443356319,356826338,43008268,7,9792,80013,32016,48023,168024,48027,72034,1,128149277,43008141,7,9792,80013,32016,48023,168024,48027,72034,6,48268821,91028953,465899610,181617885,14116001,92341986,49152084,5,10688,256009,64020,192029,192031,4,146224085,160183769,135928541,1414860063,24577107,3,3904,128009,64021,2,423165781,254595743,49156358,5,70976,448009,64020,192024,192027,3,2981528,414580637,248686367,811008530,7,508608,1696016,544021,1632027,1920029,1056033,480034,1,123938461,24576137,4,10688,256009,64020,192027,2,21687949,44946073,0,0,9,1926312546,2986529698,4303144287,1642505817,7210026591,1786828449,10852193,5890049890,583366754,3,33543488,126704259,50963713,2,1144162,1647371809,4,30913536,1213995713,930529986,522671428,13,6454445087,29219751263,1308353890,40663623069,29848638879,5680260641,23692060253,30947079775,24460056223,27566036829,10759890782,877135970,4634532002,5,432137856,36350533,183322054,97169219,460631745,7,11051009375,1445238114,6072526237,7961212322,498845213,1624110625,2437252765,5,275846080,196064709,248002502,121245953,270757378,8,186110562,1493173090,5350138786,7997892002,577123865,12589303327,3317749281,10558506530,5,128354304,140175430,1441744193,469013890,47259524,8,3568923999,2604393826,1769575841,50109691421,6805542433,20761065309,48839616351,144324577,4,322923136,264399878,550707842,1516193156,7,5524513823,685819234,18446726685,9331586594,276268898,3149330401,3387373730,5,107941189,20540486,143237379,79182466,1546178436,10,17722049567,388638047,7367464354,1327916577,675907167,1428809314,10166634335,4168664930,29046753,576186466,4,411403648,275433157,113296902,1193547908,13,23538103709,1979864482,28207408669,7158752798,1470785057,245650978,25501140575,88070829917,133392013151,17867523938,5697583071,1948174305,2548639714,6,12603527,210233600,5132357,213607302,199987138,898987716,6,1359213922,13818328477,2296706589,3977131553,3595650911,171923425,4,709025477,118270083,720066754,1045375364,6,445240728,2193163679,20649440861,16409151071,29627246239,775534434,4,76153728,76402438,54190403,175346497,7,1441461663,394372513,3573081506,675530273,22120589151,102307682,11169937377,2,706813186,1896509700,13,5825045407,368727385,3735643490,506516888,16102901149,144623010,5339125273,2002114081,17226483293,4990236319,14653908829,21244434270,4855600994,6,205072128,185016901,312589318,8613443,44587777,406553794,16,2017768802,70984512925,10419611038,7029474722,2129286745,67896411741,179295841,7471265378,2502883039,126492415837,5054941022,16539129695,23488751458,4004833249,4023760866,186632290,3,152394502,565353282,688441668,16,10248405848,2003264349,51362727062,68279141789,9175684511,3654096290,17747977758,425948705,44114736733,20357019231,303015585,5027239774,13577537378,6483576735,854112162,969963489,2,359211206,2140600258]
private theorem ok_32 : checkLeafNats true 21578 G_73 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,0,0,4,51822413566889997059109,56689382826868852096094,81647998290396513879109,45742012415035554385146,21,1510425,7,19648,340493,66576,481311,5153,112674,30755,240081,6,10752,8013,8016,48025,24030,72032,22656076,7,354624,2329616,2444821,7219231,76833,1689634,460835,10980,7,448,1621,663,1624,2269,1952,355,1024049,7,42944,128013,192024,128029,128030,192032,64035,512005,6,13632,64013,32024,192026,128029,32034,147,1,94,3216042,7,77312,856018,440029,1192031,8033,176034,48035,198,2,89,93,197,1,90,192003,6,6976,32022,32024,32026,96030,32031,640009,7,31552,128013,64016,128022,160024,256031,32034,6912010,7,410304,320013,448018,2176022,2688031,576033,128034,3776012,7,216384,147216,185621,518431,25633,563234,153635,14160020,7,1063488,736013,2200016,5616029,1296033,192034,696035,1920017,6,169152,256013,64016,192029,192030,192032,166,1,93,2688006,7,73152,192021,512022,128025,960029,448030,128033,163,2,88,94,64034,6,6016,8018,24029,8030,16031,8032,3984084,7,110976,464016,344021,840029,864032,480033,24035,25,463032320,3400187930,2952327197,5437288478,669954081,1138933794,8224977752,8007107422,1784173584,29540582550,3296400545,5129725091,669287843,3544278493,2184824290,791987745,13259093597,6803351199,3041425315,3933534177,1925425122,398530657,1131927650,628189283,1784289507,2,72881792,23704705,43,20482176,5,27712,64021,32029,32030,32032,3,6929625,70464481,31946210,205824257,7,77312,856018,440029,1192031,8033,176034,48035,5,640856406,510968217,147986714,229489631,28096290,122882178,6,169152,256013,64016,192029,192030,192032,4,32370134,194340505,175376666,110026974,96665731,7,19648,340493,66576,481311,5153,112674,30755,5,226662733,83102873,587702874,791051743,269924835,1449984132,7,354624,2329616,2444821,7219231,76833,1689634,460835,7,181201344,543324560,161954456,1602982557,1056516383,177225378,365148195,9221,1,95,6,1250605853,54247262,2110189791,59686561,117408930,31993443,1449986054,7,354624,2329616,2444821,7219231,76833,1689634,460835,7,394795968,856885720,283545050,24672349,354660257,270748962,123003811,65536130,7,42944,128013,192024,128029,128030,192032,64035,7,173735808,56708749,224768854,157460376,505002846,415670623,8259937,15360263,6,10752,8013,8016,48025,24030,72032,7,183292800,1241208914,716125270,2032880858,252020253,385720097,234626723,96667656,7,19648,340493,66576,481311,5153,112674,30755,7,460713088,322981650,1070626717,210115103,987564960,50250529,15604643,254976071,7,110976,464016,344021,840029,864032,480033,24035,7,159463117,191185941,330171094,689388248,376754333,240595105,75751651,205825033,7,77312,856018,440029,1192031,8033,176034,48035,7,346212608,740894989,748065808,1539472093,682265822,754667168,7790305,10641930,7,5141,37975,17049,36698,36253,6433,18787,7,193127552,419013330,152977430,105314781,462147679,42376033,69490659,10641547,7,5141,37975,17049,36698,36253,6433,18787,7,43550720,311621463,253519837,82466334,302054303,17863649,33639267,10641484,7,5141,37975,17049,36698,36253,6433,18787,5,312823117,395678862,3749528,145976543,203688611,34406477,7,2624,217623,51225,115229,140830,115231,12833,5,199750167,231897816,423718361,73893789,148704223,8270,1,95,6,81762775,495693785,1253440989,148074462,447875103,106896611,307200266,7,176832,256013,544016,288023,2688031,96033,576035,5,62767830,45904024,136907930,138283549,220529630,8463,1,95,7,87366976,165964240,247165714,205581656,797801439,223652002,33084387,307200133,7,176832,256013,544016,288023,2688031,96033,576035,2,139196633,294422106,120832080,7,131648,163213,358416,1139231,172833,25634,92835,3,258635417,289992287,24273315,307200081,7,176832,256013,544016,288023,2688031,96033,576035,3,10592985,102425754,450599709,15360528,6,10752,8013,8016,48025,24030,72032,5,106019213,772897550,87043672,55928730,13171682,34406667,7,2624,217623,51225,115229,140830,115231,12833,5,310226777,431614813,170045471,2176097,80740259,65536520,7,42944,128013,192024,128029,128030,192032,64035,3,261035358,418209503,2603683,82176,6,64,281,541,158,543,416,7,277246784,265232912,425009366,257391449,227224541,7925281,58193699,1449985042,7,354624,2329616,2444821,7219231,76833,1689634,460835,7,103880896,693164235,598152338,347378902,298348824,977022745,187724190,34406917,7,2624,217623,51225,115229,140830,115231,12833,6,105458445,503662105,760813594,676812254,337566304,240418403,696448,7,448,1621,663,1624,2269,1952,355,7,6561792,203048781,40257552,162216154,540030237,11302305,11697699,4100352,6,6016,8018,24029,8030,16031,8032,2,654324509,34571234,139264066,7,83392,576018,576023,640029,320030,64031,128033,7,142902592,155675021,109161296,634743517,455611358,8232609,51996194,96669712,7,19648,340493,66576,481311,5153,112674,30755,7,219455680,638483024,933599128,167364383,249893344,443308193,42530211,96669971,7,19648,340493,66576,481311,5153,112674,30755,4,677943373,737120216,181789662,125760547,4097090,6,6016,8018,24029,8030,16031,8032,2,50919510,146895960,2097152072,7,2556736,3392013,320018,12672031,832033,1920034,4992035,3,237189277,342565599,43105059,205828367,7,77312,856018,440029,1192031,8033,176034,48035,6,60648727,634106653,1603217374,639490143,215773665,630387107,8721,1,96,6,840485271,294543449,651555610,1329350749,413417438,569480287,8460,1,96,4,8143501,152562264,19101338,68191395,8333,1,96,6,431992983,443027481,235876890,472481885,49775902,14049507,205824084,7,77312,856018,440029,1192031,8033,176034,48035,2,112124569,540965279,1449985107,7,354624,2329616,2444821,7219231,76833,1689634,460835,2,600025049,216689695,1155076358,7,2200128,1600013,448016,3648024,7872031,1536034,1728035,3,154429085,187068831,3455650,2097152137,7,2556736,3392013,320018,12672031,832033,1920034,4992035,2,280762073,128254883,0,0,10,17122456927,3322701218,4619843106,20472878681,4339517027,1871009443,32440440799,2453157857,25815885794,12467992547,2,126369282,713912705,5,32648152927,3717150563,31717894111,2013685730,219379683,1,119586882,19,3091002719,3304355234,10714469919,6458230306,2811041315,5047113305,61179647581,34481014367,27993683615,4022855330,31850919773,49217169246,8709985,2297898850,3116742563,2197854178,1780869091,926349474,2419476707,1,733883265,13,15204119903,7482348963,5503788573,2350007839,1409709601,22187628121,3508196962,3031971427,19257952093,10316642211,11429087199,15589615586,16512268259,2,45080706,602362177,9,57844557343,840197665,5227157081,5533480538,23062824797,35399268191,42241947615,18607941602,6435842019,4,171844162,34410176,99600577,87324803,8,12193781277,930313763,14026647129,7026853471,20120110941,61358327647,930686882,45412456415,2,61104129,38266627,14,3693446681,5477631578,517711458,5196822115,7086565018,8004720479,16229947235,13134235554,34333149151,13345880033,5498247138,11799173091,5666437282,23058659,1,367942784,14,8381642079,6867277219,1421035039,1188521507,13331654233,7705331290,991614562,40624519005,26233227103,1011246947,12803438499,756717535,17026758626,18138699747,1,404850177,12,39765343,2281784739,1035867681,8168814169,21713561183,3433277026,48802121565,91609245535,480270243,22851307487,2132309986,994109411,2,26874880,375385475,9,4095903138,11276764701,674469410,4469470879,2893883294,11566241698,7641720802,4089382883,2652514531,3,159622720,675998273,33549251,8,6029800991,1636754977,41861711453,34057500255,4990322274,285640291,12370331295,6149875618,2,340693697,115542147,9,6404539993,34701383258,810874466,42857658207,425011106,48186963935,9706936289,4722694114,3174078435,2,159286274,15762691,11,5484627289,15081989657,1202374170,4724114979,6556059226,28744697437,6457931359,1948735074,6915319450,4549015519,3713382371,3,145367170,311471681,104820931,16,249496994,2137994786,940217945,13798946394,15407597149,7549363869,28897396573,22630061918,7801800543,19914532767,1619752865,4248352674,33754286047,4293597153,1684662243,198834338,2,116431680,37549443,14,3072185186,989975966,10014496286,4747388449,11711706717,11700704863,13564577631,29859731358,9908524962,2720954335,9732315105,14221006818,124590243,318982371,3,113950594,445188417,216613763]
private theorem ok_33 : checkLeafNats true 21578 G_75 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,0,0,8,16194666107024508607854,149384575246344524508305,47553544932697754764357,45676855140366749224048,149358761132100207836243,96395867405679092352081,31156925727372819406213,67700522715812989027392,22,384025,3,3904,128009,64013,6912081,7,274368,352013,352016,480025,2592032,288033,384035,384076,3,3904,128009,64021,640100,6,27712,64021,128024,128027,64029,64032,1920049,7,63168,320013,128020,384024,384027,192029,192032,512005,6,13632,64013,32024,192026,128029,32034,147,1,94,3968042,7,75584,384020,64023,768024,1216031,256033,320034,198,2,89,93,197,1,90,172803,7,6336,3213,22420,28826,19229,9630,19235,5760009,7,286784,2176009,896013,192016,1632024,96034,384035,224010,7,13504,32009,16020,48031,16033,16034,16035,576012,5,28352,64009,32021,96023,96034,5068820,7,350784,473613,435216,1113627,1459229,422433,268834,1280017,7,115136,192013,64026,64027,64029,128030,64032,166,1,93,5465606,7,178496,352016,2380829,307230,339233,185634,390435,163,2,88,94,6144034,7,575296,576020,896023,128024,1984029,832031,256035,4992084,6,193728,256016,64021,960026,1152027,576033,244,1,91,26,147644416,245276688,1865293844,73019416,2629484574,855388192,2533429283,12017721931,1306804820,16922272349,4274299489,13284831842,10158568035,2859348813,1034064737,29734871960,1220670497,10536092889,3120608483,1906669027,1802786403,1431930593,786569187,7874910242,823969889,1174382690,2,122931392,16244161,44,75368576,7,108352,128021,115226,179227,38429,12833,38435,3,80816157,670367,42997857,253952257,7,75584,384020,64023,768024,1216031,256033,320034,5,282834973,338530462,143993311,12518946,148043747,81922178,7,115136,192013,64026,64027,64029,128030,64032,4,183047693,19553694,270448351,200840227,24576131,3,3904,128009,64013,5,104206800,107450711,196583192,82104537,158159199,24576132,3,3904,128009,64021,7,215610048,375546185,9310160,331333853,24911838,175154209,86983587,9221,1,95,5,136893783,1386585496,74956829,929750303,394772769,24578054,3,3904,128009,64021,7,336538432,798072841,386675731,896118168,180423903,486654625,186838819,122880130,7,63168,320013,128020,384024,384027,192029,192032,7,159389824,177697492,77889816,132741533,136494239,87014112,22168931,442368263,7,274368,352013,352016,480025,2592032,288033,384035,7,265260416,802829259,252919514,86348573,9643809,84774178,114449123,24578056,3,3904,128009,64013,7,397235712,50306900,1141515869,708865567,1014810656,218824993,31977251,319488071,6,193728,256016,64021,960026,1152027,576033,7,10555904,1539273,268027480,376910490,62425179,194839521,118796386,253953033,7,75584,384020,64023,768024,1216031,256033,320034,7,351629504,143446921,2104331595,3495256,407086106,274422555,67851298,8714,1,91,7,173667584,688255049,175197266,165175511,40731032,60634651,242682464,8331,1,91,6,387899730,230726359,96149720,254023837,89596191,94543713,8268,1,91,5,72602953,354858893,640879703,149963096,165243554,18726989,7,14100,149975,48797,16990,20639,17505,24547,6,161312727,322583769,356569242,209922139,32692381,179983327,8270,1,95,6,81417175,22401241,181478683,572745949,169552606,52028193,8192266,3,1856,64009,64023,4,196909469,179199966,225442079,43832099,8463,1,95,7,20482688,1162836553,28710549,207587416,748100701,353038047,73539299,8192133,3,1856,64009,64023,5,303833101,145234192,5623833,42306586,121624547,147456080,7,139968,576009,128013,320016,384023,768031,192033,3,347019214,70889879,49260248,8192081,3,1856,64009,64023,6,53049815,177205272,328731417,991126045,249948127,24906467,442368528,7,274368,352013,352016,480025,2592032,288033,384035,4,123327949,1054475470,8889499,10174050,18727179,7,14100,149975,48797,16990,20639,17505,24547,5,18138581,57211675,665087901,258296735,13974433,122880520,7,63168,320013,128020,384024,384027,192029,192032,4,69373908,292573533,39478942,320155231,131072256,7,108864,64020,896023,128024,448029,320031,256035,7,282723264,569680154,241067421,456711646,101486945,73743906,31840931,24577042,3,3904,128009,64021,7,75791488,795337225,225397840,533552152,239745049,251493728,37862625,18727429,7,14100,149975,48797,16990,20639,17505,24547,6,794756043,70741968,709796375,286379353,237517914,65106587,40960128,6,27712,64021,128024,128027,64029,64032,7,4567296,74620813,149871320,123147930,119143515,103407453,114075042,393220352,7,575296,576020,896023,128024,1984029,832031,256035,1,74818850,131072066,7,78656,256020,480023,512029,32030,160033,32035,7,119920192,128702985,388399117,355628827,443068637,13285089,8950242,24580112,3,3904,128009,64013,7,167408832,328356361,110367696,480228823,297136923,114527521,5129251,24580371,3,3904,128009,64013,4,880286733,154727447,828877272,296141535,393217090,7,575296,576020,896023,128024,1984029,832031,256035,2,147744285,199362723,18432072,5,10432,80009,32020,192023,48034,2,68198367,6335585,253956367,7,75584,384020,64023,768024,1216031,256033,320034,6,268054029,913202642,108944279,586560539,367762717,331816737,8721,1,96,7,348644695,1361405080,633945178,388066779,468945502,423555553,51650339,8460,1,96,1,181401755,8333,1,96,3,106800537,214709594,160860635,253952084,7,75584,384020,64023,768024,1216031,256033,320034,3,102546585,812034207,21325027,24577107,3,3904,128009,64021,2,73367381,313651480,73732358,6,111296,448009,64020,384023,288024,96034,2,17238168,25906271,81924359,7,115136,192013,64026,64027,64029,128030,64032,2,279536029,43239650,11059733,7,6336,3213,22420,28826,19229,9630,19235,2,100876447,13531171,0,0,6,877008483,2111354847,12664797154,5651277795,1310402659,471517347,4,11239362,33828931,45140804,176329152,4,1733273119,5127976481,5768939487,8383023074,2,242456068,342313349,14,10478851423,1513625057,3107624482,3993151011,40848954975,13140121247,4240373473,16151021405,9687648098,6102771555,3564939234,371062755,3006191778,2627782819,5,13510338,97326083,94666944,392180870,339677889,12,4469921113,27952141663,7206184481,4418799331,30545532767,10491747,15379425247,7569872865,9021958114,1124440162,289720419,376674467,6,182971330,138092675,479359040,90035397,40395078,50892289,9,33086866975,631121441,1340024355,1861703521,4306990946,29768374239,20007626722,3853604835,704170082,2,126380354,104613824,8,92517727,34458834461,10265269791,2491176675,11883181917,409872482,312297571,667297954,3,8367875,242929860,378190406,6,6042256920,11422549593,23128958687,1187678306,1481468066,3383859363,5,308521220,44242432,374234565,1538700294,45627649,11,15550743903,366421474,1572337181,6438463009,341313059,1223608031,2539284195,5317769053,15612909407,7767287778,700848226,6,6577799,123028610,129612291,165000768,188970053,912255366,8,15629055517,13287314974,2253375325,11974731619,1005938658,6355703779,534968418,448350370,8,23088199,11980994,62503043,739411204,34406400,46886405,462368966,27336321,6,7260025695,8737220125,194807385,4636669603,19793942365,2147748002,5,168052036,67878208,261672389,848169734,132968641,5,6299235873,2676614691,18545743455,13935540067,22402095071,3,90545218,234140672,105041089,6,3343738399,3521332769,2944276191,7290804063,241289122,1577981919,4,156574147,393667332,373554373,52863041,10,82142050,7065392031,8894363161,4126320159,1515443747,788522653,1907672803,2751748002,1828550626,322865250,5,120229314,43473731,213678976,107633477,35070977,15,2379617122,814646754,1965090275,10476971549,1172833825,1114490402,1681511971,632166051,8227805022,2087290719,7739193187,8408430495,635537377,4586325986,4342634467,5,11370823,189183106,151192771,499112580,398456454,14,6287893341,7567168350,1746658146,34064208797,2701157405,790385954,2637354466,4139165155,1028412961,28653213,4935579615,7331092449,8170829794,829966435,5,3510599,5685571,362767616,36079237,727069318]
private theorem ok_34 : checkLeafNats true 21578 G_76 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,0,0,6,5250589260421458757172,128404543339945993190664,23548925724317933061344,130182378464026124403872,68215735754367242761239,27396452750349825711117,22,384025,3,3904,128009,64013,704081,7,35392,64013,192023,160025,64026,96030,32033,384076,3,3904,128009,64021,1280100,7,61504,128021,192023,128024,192027,192029,64033,816049,6,30144,64013,112020,288027,24030,72033,1152005,7,32448,112013,112016,192026,432029,96033,48034,147,1,94,57642,7,512,6409,6420,9624,9627,14431,4834,198,2,89,93,197,1,90,46083,7,2176,6425,7069,21790,5471,5793,1634,6144009,7,393152,1600009,704013,384025,480031,768033,288034,432010,6,28224,16013,16020,24025,120031,48034,3456012,7,111296,1024009,64013,128016,1536027,384033,576034,960004,7,117888,8013,104016,192027,264029,48033,72034,1152020,7,67648,128013,64016,576027,192029,64030,128034,352017,6,32384,48013,8026,40027,56030,8033,166,1,93,576006,5,16192,64021,192029,160030,32034,163,2,88,94,1536034,7,149824,64020,128023,128024,448029,256030,320031,1152084,6,35264,64016,192025,576027,128030,64034,27,406085632,769880077,948305941,5732110361,6884933662,1883430945,247844898,17590927966,2989687393,2199605858,4674806605,6506967899,15661421405,581858145,3832488983,1868686361,7455052831,2551309345,1907570014,6461429214,8649475678,1274885727,2788730465,17113573085,22845265759,343148641,133437538,1,166099776,41,49154176,6,69184,128021,64023,64026,64029,64030,4,239862553,497404189,21523873,76022114,3686657,7,512,6409,6420,9624,9627,14431,4834,4,396395929,10843611,477631773,71127969,22530178,6,32384,48013,8026,40027,56030,8033,5,751208921,359085022,399405663,238737761,47777186,24576131,3,3904,128009,64013,6,279392333,573924503,86824921,50810974,72872671,235148705,24576132,3,3904,128009,64021,7,222008704,330662745,711237659,64594141,522486175,120357985,87831010,9221,1,95,3,22649819,1503028703,13106466,24578054,3,3904,128009,64021,7,351828992,887795593,975805267,154242647,388575901,51732830,588559007,52224130,6,30144,64013,112020,288027,24030,72033,7,172679424,188018896,282526996,135984025,339187099,680260829,53955106,45056263,7,35392,64013,192023,160025,64026,96030,32033,7,259106112,54216653,486996752,790407901,538100958,89215137,20604130,24578056,3,3904,128009,64013,7,436068224,71065748,1273808599,720675421,678052382,45365599,228111009,73728071,6,35264,64016,192025,576027,128030,64034,7,9874432,136586633,46360781,444552462,93885595,278908445,54068961,3687433,7,512,6409,6420,9624,9627,14431,4834,7,369757376,507673101,233552784,219979931,186327645,264398430,74539873,8714,1,91,7,160167616,686590793,287977367,126153437,107029918,188255135,21005665,8331,1,91,6,58170829,16665362,171158871,216673179,444416093,51499362,8268,1,91,7,4618112,381260425,225791117,759220178,474952599,243576283,61826145,14745677,7,64,115223,25625,51229,64030,44831,6434,7,12160832,517365207,159477720,506847641,289000218,263857821,35647070,9294,1,95,2,148224987,545839645,8271,1,95,2,87352989,207589342,8192266,3,1856,64009,64023,5,145701017,30114333,195809310,38403745,1645602,8464,1,95,7,34066880,271970505,531475864,283502491,167352477,481890911,222804386,8192133,3,1856,64009,64023,7,19132992,99539085,134450265,128234714,304356190,36370593,3873634,3440721,7,2624,21769,2573,1296,26903,11545,3874,4,230113742,54313945,17776091,306103647,8192082,3,1856,64009,64023,7,9223296,118481047,192993625,894633053,45145246,231440735,67861409,45056529,7,35392,64013,192023,160025,64026,96030,32033,4,193090573,1351583246,237964247,28528866,14745867,7,64,115223,25625,51229,64030,44831,6434,3,49553177,152410075,495903517,52224520,6,30144,64013,112020,288027,24030,72033,5,121083796,192967767,44977309,401926559,20427681,3277056,7,2752,12823,12824,12825,12829,12830,12831,7,1115616905,1016785812,646082777,2513549274,2328047835,502867679,498998050,24577043,3,3904,128009,64021,7,112368384,250759049,232518672,342151059,323236767,19607521,51148130,14746117,7,64,115223,25625,51229,64030,44831,6434,6,106886733,205546320,773277271,352904217,101162398,88058785,81920128,7,61504,128021,192023,128024,192027,192029,64033,6,17289225,542551307,127013328,58122459,202790557,66116705,49152066,6,21824,64020,384023,192029,128030,64034,7,52825728,435209744,321227348,50732183,506415261,136501790,55601634,24580113,3,3904,128009,64013,7,124481792,958759625,384189584,160454613,1087189015,165087385,1265766109,24580372,3,3904,128009,64013,5,379000653,456935826,207650519,33851743,152884961,98305090,7,149824,64020,128023,128024,448029,256030,320031,5,39205913,120471389,309111646,220000031,45378849,24576072,4,10688,256009,64020,192027,2,28571223,65424159,3690768,7,512,6409,6420,9624,9627,14431,4834,6,325264397,1193058071,578438171,145329501,787921054,327360738,135168530,7,19648,96013,992023,64025,96026,320030,224033,6,814033367,656534745,1655139101,142887646,103167263,109152929,135168268,7,19648,96013,992023,64025,96026,320030,224033,2,83960535,57513825,135168141,7,19648,96013,992023,64025,96026,320030,224033,5,27361431,315487193,28703261,110899102,63947425,3686485,7,512,6409,6420,9624,9627,14431,4834,1,997439263,24577108,3,3904,128009,64021,1,21250773,0,0,12,6020612703,4517802593,2562102113,5552686431,7617689177,3536193122,5049214878,15330908127,12687570913,12887697378,464050273,615524514,1,86842497,6,1109336926,958534561,306894433,7144716255,5983229922,15726690,4,158013378,84906049,54984515,378408000,15,1496806431,11345978719,1670841945,11185587805,49265280607,4701075042,28882183903,21002127197,2922645342,4663461729,20870420322,7448512481,2400598113,5972953186,2639403170,4,85742532,209449349,253556546,215018051,11,6279005005,1173959521,8680699231,4703905250,13959509853,7853381471,2231568226,5858215838,889079713,14400686047,4340979682,3,95656322,12881667,403010496,13,1026643426,6509946461,4377683551,3294520929,894682722,4815173469,2519431006,2778203999,2133841762,1356257186,23591020511,17146161121,14586238946,2,31904773,654164608,9,4620334431,3853092321,1548510690,10987837151,37732104029,57524725599,7671801697,28536731615,250234849,1,743480960,9,2499568353,8834904921,3200877409,8809694687,32221271901,12506330975,6965536735,923420769,1298430114,4,146497346,71226497,248828867,627133696,10,18754000223,461444577,4778776034,4075791965,16897873757,14329268063,1016825697,879486945,3046471650,960609,3,113338434,79336003,930754304,12,3754534239,16391738975,3208865378,38791108445,42374076254,82563876703,4053546849,4244551585,7118137311,1718369,1125673058,151746722,3,78254277,38007170,148961859,11,950493919,4555998817,20802479965,17131562847,13589481313,3238651746,179177377,758130657,1336744033,1816180834,2952136866,3,154758597,544118531,487503104,6,35251689053,52131120735,3280467805,4311160673,3502450593,939456481,2,337824261,404338880,6,316413537,12467705567,376231649,57325336415,7295522721,16066836447,4,228537605,202048577,152410499,460522816,16,437629773,174977886,3669967777,266929503,347120993,779593177,985265634,1853019,564242013,3487434337,2444543711,463566685,559413090,1972742113,330463329,643270754,2,81092546,439131072,14,3540518175,222606626,11621504473,15696086495,1430083042,49722230365,104926930781,434239326,60662802271,50218153887,320374690,29811644383,1996580834,538187873,1,216388163,12,5392638814,3198600033,5744247711,237286562,282252578,3230971231,37096998493,777369183,2814842721,4793886562,7861733278,373557218,3,27489666,94232195,374004928]
private theorem ok_35 : checkLeafNats true 21578 G_77 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,0,0,0,8,129256139307937741777951,79961411814942814481409,94860580394890740311106,42612843938165572365326,50032631050261439235390,80065583789227131323710,19723755739143048162529,92274828813906347541511,22,384025,3,3904,128009,64013,768081,5,50752,64013,192025,64030,64034,384076,3,3904,128009,64021,2560100,7,133056,192021,768027,384029,288031,192033,32034,6912049,7,310464,832013,1984018,1280027,1152029,320033,384034,5760005,7,157248,448013,640016,768022,576026,2112029,384033,147,1,94,128042,5,2112,32009,32018,32029,32031,198,2,89,93,197,1,90,268803,7,12096,32022,32025,38429,121630,38431,25633,4224009,7,254272,1280009,448013,576022,192025,384031,384033,48010,6,2048,32009,8025,16029,16030,8031,384012,4,10688,256009,64016,192029,15364,4,1856,2569,2576,7709,384020,6,10688,256009,64016,192027,192029,192030,576017,6,54976,80013,16016,48029,64030,16034,166,1,93,384006,5,3904,128009,64021,192029,192030,896035,7,7232,96018,240029,320030,168031,112033,24034,448034,6,45888,64018,160029,64030,112031,16034,384084,5,3904,128009,64021,192027,192030,23,2100854784,2088304654,1986748441,120320029,9489747998,189988897,1230909474,19782382158,28057285214,6677783137,5471404893,5386994527,602219361,1327514651,2117342626,2485929441,16725132890,4097209947,7346779741,1477305951,3970549345,4074063582,841492577,5,34402688,18706305,54946434,43577155,671981700,44,147458176,5,217024,448021,192029,256030,64034,4,10951062,281595545,430551837,7938399,8192257,5,2112,32009,32018,32029,32031,5,486341769,40949462,331542109,179481502,235504671,36866178,6,54976,80013,16016,48029,64030,16034,6,804049305,30180317,380542302,174963999,134021665,16422754,24576131,3,3904,128009,64013,7,45161280,201809225,231596237,283541529,156967775,125564641,74938594,24576132,3,3904,128009,64021,7,132265472,1366546569,402618261,1231107227,362014237,808175198,264843487,9221,1,95,1,930292127,24578054,3,3904,128009,64021,7,413804224,2005090505,138730325,760341849,1392984411,1408691037,289304735,442368130,7,310464,832013,1984018,1280027,1152029,320033,384034,7,300763200,597264338,74146134,357301467,252901469,469175134,93569439,49152263,5,50752,64013,192025,64030,64034,7,268040128,328599565,16574480,34867478,708889882,774778653,253536734,24578056,3,3904,128009,64013,7,523411200,282910034,870156375,1206304413,806032222,502525087,149282273,24576071,5,3904,128009,64021,192027,192030,7,113077120,391503113,175502029,238035280,107550043,358384733,15264033,8193033,5,2112,32009,32018,32029,32031,7,436926720,577049805,419642841,238009114,192256475,339001502,125510818,8714,1,91,7,85501696,100978064,627221394,41971867,78878429,85103710,86767714,8331,1,91,6,18228233,166448530,344650331,28791325,70321310,226232927,8268,1,91,7,22526592,554853714,642102427,190395741,543240030,28516959,118875489,8269,3,91,94,95,7,49395648,1268041,47119053,507602009,680793947,30624223,151347105,9294,1,95,3,118245145,123734811,772159773,8271,1,95,7,7966464,456224537,292190235,619649245,307284254,319762719,69456097,8192266,3,1856,64009,64023,4,37657817,205269854,14951841,509282,8464,1,95,7,1641344,1388159945,688065298,5991131,675673629,976203039,92592929,8192133,3,1856,64009,64023,4,112867792,367693662,20159457,113259106,16384081,6,10048,192009,64023,64025,64027,64030,4,509576649,37698779,314639391,96597218,8192082,3,1856,64009,64023,5,457593625,1128277533,125743070,48076961,44432610,49152529,5,50752,64013,192025,64030,64034,4,1245238670,165370320,309210137,253539547,8459,3,91,94,95,3,161756377,50821595,340267549,442368520,7,310464,832013,1984018,1280027,1152029,320033,384034,5,210145618,14924503,283077982,352204191,84296546,2457856,6,2752,6425,12829,6430,16031,3234,7,204089280,165652553,1238341206,385720153,1469299675,580712862,123955551,24577043,3,3904,128009,64021,7,256388672,108613577,231640909,81291216,335330073,44535265,24243554,8709,3,91,94,95,6,11788493,277064208,118831897,144042907,432652958,155441442,163840128,7,133056,192021,768027,384029,288031,192033,32034,7,125875520,148290765,476090258,177026969,201373854,74228577,32261858,28676352,6,45888,64018,160029,64030,112031,16034,2,9672649,183951261,8192066,5,1856,64009,64023,64029,64030,7,102781760,617342345,10241424,35641177,75072347,577571421,905232478,24580113,3,3904,128009,64013,7,232454272,1238427145,480717525,1196086235,468728285,1161462558,80979807,24580372,3,3904,128009,64013,6,573620553,541273869,990015698,26356443,327315805,386062946,28673090,6,45888,64018,160029,64030,112031,16034,4,30295769,48114141,138857310,82794529,4096072,4,2112,32009,32018,32027,5,94641353,9871821,42823762,77091159,45785826,8196368,5,2112,32009,32018,32029,32031,5,1426131017,187935634,2246197531,98558173,2117911326,73728530,5,37312,64013,64030,96031,160034,5,285909977,1838951005,232601758,574668255,181791778,73728268,5,37312,64013,64030,96031,160034,2,10118049,60725922,73728141,5,37312,64013,64030,96031,160034,5,517008089,254262237,28493150,60388385,15193314,8192085,5,2112,32009,32018,32029,32031,2,191848537,690677151,24577108,3,3904,128009,64021,2,193462303,107191202,49156358,7,71104,512009,128018,192023,64027,192029,64033,3,145881,381922013,128959775,294912262,7,364864,2048009,64021,768027,1440031,192033,288034,4,9311893,42896345,139042847,26120610,0,0,11,5416755807,3907650145,9925342105,9256858526,1447556447,2496427425,2960295513,4153706210,3877205858,5192939487,2569471969,2,354715269,969708740,7,7426417247,19359490969,2786399833,9969415778,330803037,51989354335,25336264671,4,466590785,61554050,53222917,330113796,8,20979627423,8234309090,20697077339,44919993951,5029054171,30434842461,10077955934,13857834977,4,552841344,358873153,121448070,204265604,11,12405674591,6775013986,5050721177,1722897826,5847070299,5855159906,2591741665,10624452445,35029538654,14031120223,1215199201,4,20275846,1529956549,325520707,1900733636,8,2599776866,342647714,13535532447,18821547869,33654503262,30460708703,2911422433,10098786,3,337251782,626503109,71973060,6,2675279449,2717644386,38669178717,74063476575,6300358497,24718411743,3,649402117,138623939,651640772,11,4961432473,94488446109,14535402975,3175122521,7770064733,37425416031,878389089,3560159074,3331053473,5397956575,7195715554,3,533812416,525514369,300982338,11,20166656927,5501134169,4290270626,6091875929,3159504479,1014498913,5735462623,1876317921,12084889437,34250024798,45181622111,3,15782146,818209285,208179587,12,5250323039,1578021474,6207776159,56358306,9798518367,55013558109,23617488734,108088678239,8449943393,4345661282,4606416801,25805481951,2,98429057,587477125,8,1219871581,6958703455,17887024729,38472394590,44861601631,1227167585,1769256865,1813940386,8,43993031,161087168,252820609,144448070,32770498,534349189,287196547,278827076,6,20533904989,13793842783,1626261089,1897273055,5166831457,2987300769,3,196542662,448800963,228223748,4,2339440034,38666848095,245589858,6690363297,4,102316994,409535173,310066179,479190660,9,3792012893,7735756383,5171459681,24803338078,2040178530,1536669601,1133250530,143693921,915966050,5,71966785,549342406,294960453,12141187,52650308,11,8907010977,1305318818,11357935065,3848517215,28167063263,79344985949,27983370078,75454666591,31487637407,411469730,33013106655,4,45258816,38636545,69685186,399206083,10,3302421341,2568295837,36248983133,2887284319,47068770,569833185,65253353310,2314278753,14024800159,5145388961,3,221810822,1180465733,205948868]
private theorem ok_36 : checkLeafNats true 21578 G_78 L_36 = true := by decide +kernel
private def L_37 : List Nat := [1000000,987879,0,979203,0,20,256002,6,35136,32015,32020,96025,64029,32031,128003,6,3136,32015,32020,32025,64026,32031,640006,5,27712,64013,192025,384029,128031,64009,7,4544,19213,6420,32024,25625,19230,25631,19210,6,1472,1615,4820,8025,6430,8031,768012,7,69184,128013,64023,64026,64029,320030,384031,76825,6,1728,17933,10260,15385,30750,15391,25668,4,2752,12823,12826,12831,128034,2,11968,64015,197,1,90,51300,5,2752,12823,12826,12829,12830,128042,6,3136,32015,32020,32025,64030,32031,96098,5,4416,48015,16023,16024,32025,64049,5,2368,16013,16023,16024,16029,128017,2,11968,64011,112076,7,5184,8013,8023,24025,8026,48030,32031,160084,7,8256,32013,160023,16025,80026,32029,144031,198,2,89,93,166,1,93,960050,7,36672,64013,160020,480023,192025,384029,288031,19,335133261824,193853980685,288399470612,177061818392,141357010969,469694226462,225942790175,500281393876,740707205847,1643579765470,80400012125,335867425754,1017757561822,261411579162,84671788570,204771657245,384773269085,700814178142,217845839711,0,44,9280,1,94,5,137475712,104017741,561142868,597748696,1717438814,3072513,7,64,8013,40023,16026,16029,8030,24031,3,305228696,77840025,328199135,9217,1,94,4,146036416,14858893,172296148,323847385,4096066,7,2112,6413,12820,32023,19225,38430,19231,2,2482043595,638785753,3072131,7,64,8013,40023,16026,16029,8030,24031,4,187670167,123815321,223428698,145493342,61444355,7,36672,64013,160020,480023,192025,384029,288031,3,3598635863,1693621272,1969744735,3072068,7,64,8013,40023,16026,16029,8030,24031,2,937240920,1229625497,4100356,5,2368,16013,16023,16024,16029,3,3051069337,6976824030,3412163551,6145093,5,4416,48015,16023,16024,32025,3,2879873047,837384408,86872538,8196358,2,11968,64015,5,16801665920,14453243661,9317765015,11779897114,12098708573,49154181,6,31296,64013,64020,192023,192025,192026,3,1105846167,2101712666,1841560351,4917383,6,1728,17933,10260,15385,30750,15391,7,3035587392,37374594829,14223068759,3524781209,14099335450,23477545374,25226182175,4919560,6,1728,17933,10260,15385,30750,15391,7,13442283328,55351166027,16810696279,10423433753,15745242074,23250334494,16833811551,24576137,6,31296,64013,64020,192023,192030,192031,2,456924887,875330776,4915338,6,1728,17933,10260,15385,30750,15391,4,2429182091,685859031,2341714330,1403743773,49152267,6,31296,64013,64020,192023,192025,192026,4,2383923531,33634573,96635737,158755614,4915468,6,1728,17933,10260,15385,30750,15391,4,152638720,1162051725,3072940442,1460215391,7168141,7,5184,8013,8023,24025,8026,48030,32031,6,613117581,846560212,2089944856,1976669081,4799858718,1897320991,7170190,7,5184,8013,8023,24025,8026,48030,32031,5,26700800896,33501473103,31145402452,19541259033,57866924062,7169096,7,5184,8013,8023,24025,8026,48030,32031,5,19909881367,30247855832,24383481241,31076982046,26724386399,8193095,6,3136,32015,32020,32025,64030,32031,3,23530462871,22146454040,21153081823,8193103,2,11968,64015,6,6948011584,49059601163,27218388047,2043293209,5627149725,24786257695,8196366,6,3136,32015,32020,32025,64030,32031,6,16861081664,92256033423,7378201751,14851767642,7321629469,15297096286,8192080,6,3136,32015,32020,32025,64030,32031,2,236123279,2139018777,8192269,6,3136,32015,32020,96025,64030,32031,2,144076505,269935199,24576081,6,31296,64013,64020,192023,192030,192031,1,1092668311,4096529,5,2368,16013,16023,16024,16029,5,2389576395,1123478424,2916644762,4245460190,3191685151,4096143,5,2368,16013,16023,16024,16029,5,14797654603,4382001815,7900587545,4551146010,25154798365,61440079,7,36672,64013,160020,480023,192025,384029,288031,3,2587527051,23698637,493296479,6144262,5,4416,48015,16023,16024,32025,5,338821261,1664868441,338821274,507735902,801705055,10240075,7,8256,32013,160023,16025,80026,32029,144031,2,5904865305,1312244063,4916241,7,1728,17933,10260,38424,15385,30750,15391,2,1570896523,188077527,8196363,2,11968,64011,6,19397414976,13167838797,17861366234,6831605341,12537672798,7934090207,1639499,4,2752,12823,12826,12831,5,2760894615,7647320664,1691169690,1297716958,14681644255,61440521,7,36672,64013,160020,480023,192025,384029,288031,3,478755479,433155417,3046361311,3276934,5,2752,12823,12826,12829,12830,2,2699431194,4070924830,49152530,6,31296,64013,64020,192023,192025,192026,4,398324811,7484262874,2925093214,948490271,8193033,6,3136,32015,32020,32025,64030,32031,5,11101575063,14329586264,8887204121,2235445662,22777874655,4919314,6,1728,17933,10260,15385,30750,15391,3,5094938895,475562584,329432669,24576082,7,31296,64013,64020,192023,192025,192030,192031,1,1274101081,7168083,7,5184,8013,8023,24025,8026,48030,32031,4,245393431,1088755033,1598367582,419567839,12289106,6,24384,6413,44820,115225,134430,19231,1,479198231,1640582,4,2752,12823,12826,12831,5,19183966743,8216996824,5966746649,5495209242,19807918175,9227,1,90,4,491093720,7477781785,405021274,281515870,18,436081156534295,22772136816671,8605595525116634,99312620925783,353827902792537,4715886928638814,14087549026546647,10722582910522328,9480321272816607,3214827387016671,3593004346619417,5206633009698334,5315314592896543,3701328705230425,15446553153291870,393313081845405,1768706842163039,19403576536922014,0,13,9604853783,370479128,583611478047,31181202265,1601594327,3868026328,13833991645,61719340573,125549864478,202794354207,64187672158,43768112794,103059941278,0,16,296617922583,412250640408,332995407897,585851731999,243710563019,865137767130,50209723230,1108936975319,1682712568792,432877163482,1758336263135,43776738845,105672754719,29407299161,141070583647,46546331550,0,11,215801602072,102757290712,242443289562,51075864026,37858018781,146853365274,169395918365,10290943519,320586212958,108234860189,31775197086,0,12,23553990680,8398675993,555509071903,223845561047,78851318494,377875808991,143294919514,49767499231,68966610456,11357333021,215317354015,3106182745,0,18,312627486743,402815213592,340262191129,2454560798,560902627359,938559763162,1134561518551,1799781598168,466592117722,2020068795359,32557294878,8576505309,102953571807,51737437721,99532936735,55397353055,57355953823,183493003166,0,14,43797291033,75336143578,716481925965,62663127897,881682269022,348741370839,257911362522,141643048413,54048294366,4105098777,188996290077,112944870943,182102754910,234079283102,0,16,352717230103,57123242008,7080149017,6127775770,651198494,67333063371,804562359006,131416150999,50348098520,161427084250,119435318746,413793543645,184915981850,299807507997,5331060381,132892350431,0,12,570481037343,23939162842,30329914335,62975997215,41319048669,13576570392,63758169629,167369704990,175194293791,94939698781,55390041754,59281319839,0,16,36004864023,54513422361,67429720090,9738076191,202997650136,130486256350,637220049741,586286375774,11025147353,100517172698,76955694557,107913446941,160215823962,28626789981,100517172890,561103324829,0,18,877030121495,972194144282,186910474271,207102309067,1430980985562,1043348779741,119055131479,296205747162,203366446046,167435261464,230830667289,220386862622,44175324762,222357362269,5273441887,69797807770,268347303838,33208666015,0,19,424710082583,526924861464,375046701081,10000142362,775126216735,1293527986891,1723272061658,15635776345,279776510814,1057038296024,768819856351,181503747358,755971179992,129429210586,763479455256,267073721881,1197674567199,64221763166,48053131231,0,17,190888005655,187030233114,216128135199,68816982744,2215427244766,694816920397,74499699671,28402054104,47018767640,87915754782,17398232543,120243652186,276656424541,84671788698,363367798429,566434637662,152411608927,0,21,57109721111,244632899608,2168844313,1995816986,32214573087,205106459351,91057533656,126063661791,1942115161,42603479902,14649275352,225623339994,8180770271,2167158296,207537935901,485168729,285173159518,30162417247,82504631962,51651593885,100606891679,0,19,575103016983,101014249496,211150536730,279915524127,148763079384,1587372217054,13532005087,44922798937,22387139421,259831788504,634072036318,84866971102,84866971161,68439381594,419474175581,27320432282,290081134238,955306612574,138572982111,0,19,936420556823,1019482492954,199571623967,1229130281690,928087851741,68471206743,14587540313,69242868697,545824773086,71402841560,17538852319,212091344408,227047089689,65576945178,149388580445,30967625370,519975618205,477779326878,119284033439,0]
private theorem ok_37 : checkLeafNats true 21578 G_79 L_37 = true := by decide +kernel
private def L_38 : List Nat := [1000000,1000000,1000000,1000000,0,18,1920002,7,250944,128017,320020,960025,768029,192032,192033,128003,7,3136,32011,32020,32024,96025,64029,32032,1920010,7,129216,512017,320020,960025,192029,768032,768033,256025,7,7104,64020,12824,51225,38431,89632,102433,640012,5,59712,64017,64029,256032,256033,708,7,64,88,281,349,223,160,225,128034,2,11968,64015,197,4,89,93,95,96,1380,7,64,408,281,669,543,160,545,76842,7,1728,17937,10260,15384,15385,15392,30753,1152098,7,46656,192017,128023,128024,448025,192029,192031,64049,7,2752,12811,6420,19223,12829,12831,19232,128017,2,11968,64011,1280076,7,59712,64017,320024,320025,64029,256032,576033,256084,6,11968,64011,64025,128029,64031,128033,198,2,89,93,166,1,93,128050,6,4032,32020,32023,32025,64029,32033,26,12977209344,77496647691,5901615124,6365192215,51059388445,32534171680,35027783713,32921043663,64841016020,65987130073,13266993889,64694924248,66350724064,161171882977,56850945113,55314850909,35197113623,91921171741,9243772383,67067471385,126615811613,62439937567,67659617885,112316331872,159129392993,116796012513,0,35,9280,2,88,97,3,54285913,264221664,70956577,8705,3,93,95,97,1,574010464,9217,2,88,97,2,22873111,1134659037,8258,3,93,95,97,1,21534945,8196355,2,11968,64015,6,988940288,2807588107,660038233,2543946333,1168243039,1752415137,16386180,4,11968,64011,64025,64031,1,395760225,16386181,7,7104,64020,12824,51225,38431,89632,102433,2,1480390880,1340084897,16388358,7,7104,64020,12824,51225,38431,89632,102433,6,12818403979,854490905,7820335325,4236200735,6222476128,6986027489,28672135,7,34368,128020,64023,160024,32029,32032,352033,3,1126937,4409760,503578913,16384136,7,7104,64020,12824,51225,38431,89632,102433,3,1378697175,2416768089,213787229,16384265,4,11968,64011,64025,64031,2,47467865,4064957405,16384266,7,7104,64020,12824,51225,38431,89632,102433,5,961138688,5283402127,443908824,887575193,2757733533,81920139,7,59712,64017,320024,320025,64029,256032,576033,5,22873111,381559513,1134659037,1485773792,368974753,81922188,7,59712,64017,320024,320025,64029,256032,576033,4,2759693195,122573213,2276746528,3855812577,81921094,7,59712,64017,320024,320025,64029,256032,576033,7,1653454848,6076971083,133151385,1082248157,1964951711,1793472160,2003047841,4916293,7,1728,17937,10260,15384,15385,15392,30753,4,8678442703,2670060120,1083022681,5311813473,8193101,2,11968,64015,7,388112512,5050715915,1509405721,6761306141,2552450015,2280349920,1375910113,4919564,7,1728,17937,10260,15384,15385,15392,30753,7,833166336,4235509259,2553340431,1896404121,2808046301,3414461088,4353761,4915278,7,1728,17937,10260,15384,15385,15392,30753,1,253405337,28672079,7,34368,128020,64023,160024,32029,32032,352033,2,1425174176,103141153,4096141,7,2752,12811,6420,19223,12829,12831,19232,4,1039076759,3158548825,492843933,1774917408,16384073,6,11968,64011,64025,128029,64031,128033,2,4491293,132110880,16385039,7,7104,64020,140824,51225,38431,89632,102433,2,276744025,1577667616,8196361,2,11968,64011,7,1048793664,4953791179,1043658513,1089080217,2236543261,4004841311,3338868449,42057,7,64,88,281,349,223,160,225,3,1217781657,1734169629,1001187297,82051,7,64,408,281,669,543,160,545,1,224336281,16384528,4,11968,64011,64025,64031,6,8543905355,4726846359,3837901849,9413597,6637883296,1817180193,4916231,7,1728,17937,10260,15384,15385,15392,30753,2,2204896,2204897,16388112,7,7104,64020,12824,51225,38431,89632,102433,1,663183872,12288080,6,15168,48020,16023,64024,80025,144033,2,4225803,23338713,81920081,7,59712,64017,320024,320025,64029,256032,576033,3,5634455,3042013,227774241,12289104,7,24384,6417,44820,115224,115225,19232,134433,4,46765131,1614428561,92511897,308547936,43139,7,64,88,281,349,223,160,225,2,383741725,466036320,8450,1,95,1,73191065,16386063,7,7104,64020,12824,51225,38431,89632,102433,3,1679072281,5482272,1888646369,15,104675495969,814271635092185,1557969988342496,702026328888416,514592448013789,667864388605529,1236030939854429,574604872050271,1281499048744544,1631640006264417,693592023816160,144724162942945,1537632749426720,2319868341348385,1237351659108449,0,15,4126081049,1304879137,1223475927,20390929376,4681135393,46555194839,36079539681,40072775193,91165201952,28011386401,17615455833,112014247517,89411454816,157320066913,127315998753,0,9,1724002329,334813995735,109784335065,496862503645,92856747105,4688361049,26978801501,9900693344,30328317921,0,13,5362602016,284804047563,25751515863,338073191133,87309935581,74140857312,49520723040,15282001185,18973758935,55710430753,34929674077,2951136,1653884897,0,14,4162142233,262529056,1223475927,5380203809,46555194839,50644964832,18983024153,9983976992,20832359969,97728849501,74255017568,217641494368,123551872865,53766129633,0,11,1724002329,334813995735,109784335065,500125922013,103323427933,92856747105,4688361049,7414437469,26978801501,29647759200,30328317921,0,16,4628824089,2103341088,73746146007,267143398105,212991480544,302622290657,44014040032,14942008289,220233290841,85621712353,70035498529,41092073055,8994063969,83059865437,49438685024,7732266849,0,22,61054308384,4112146465,33005322955,137326293719,365209293529,135778403041,62146155488,63704425561,145724642397,85302682912,53231781153,200142624215,180788155865,14738228761,89345066525,68457035297,76661696096,267026351965,143180437344,207767377761,285423400928,161345402913,0,15,4127883289,5068484640,143721757,47898871255,20171937248,40048735769,72601187869,81832085024,22051235361,95851443805,16097158753,108198684512,257993840481,50109499361,100982061089,0,16,580703466187,746099421911,764491539161,266546766557,950191665888,327426687713,33627395041,180329841753,145477166551,163346441696,25508533729,76123416093,46593820192,38646867489,4787443289,186672453215,0,19,8125239321,633656365771,588832535255,348852318937,351545352925,289609298656,966989085,91214456096,47818458401,31123326425,94860015069,166701549023,58066925025,122024838689,261488789341,73530095455,137908869088,23602690080,40355227745,0,13,70557728,6892736545,334813995735,122807591641,497132954333,86396826721,3511330265,141112864,12990400033,9584047711,26978801501,36576569313,12849289313,0,15,28155498521,462413853,44072079392,13103280161,250534724321,174453953625,80991380951,42045482525,117399225951,96742246237,49370044255,75251468256,77715584993,3079280672,84070660129,0,18,8654704672,251113505,284804047563,25751515863,338612691677,88981509085,170211894240,32929477728,12244575520,15557645601,18973758935,269751837,56261723681,269751901,36733724256,275650145,34642233181,37287966752,0,25,4946800663,26097258521,492126237,82720366624,6023225377,33005322955,37414957783,220010345177,74040627933,75378991840,187631948513,137638638560,101907469281,29954851929,171091031133,104787072473,166732195295,59768075745,57328883225,142136387101,51312981537,15243781728,292392740701,181520066401,114931525600,0,22,7205756953,25888186397,3933241376,10294493217,633656365771,737673204439,398841250521,692032488157,460236862176,7463232225,168449061849,191544919008,136267248609,128995247575,93273486808,131995207129,204324951517,52753950176,60775986657,28679775773,43743798817,49988929113,0]
private theorem ok_38 : checkLeafNats true 21578 G_83 L_38 = true := by decide +kernel
private def L_39 : List Nat := [1000000,119538,444230,59323,7,109146686156018699682917,106341629524483539682421,87367634594440192513047,119093053988841094827197,102360014369683954156630,110469161975352368514185,108176904935006697112736,24,15362,5,1856,2569,2580,7705,7709,1920003,7,68928,64013,256020,960025,576029,384032,576033,256005,7,11968,64011,64025,64027,64029,128032,64033,384006,5,3904,128009,64013,192025,384029,144009,7,8512,56009,16013,24025,24030,24032,48033,384010,5,10688,256009,64020,192025,192029,384025,3,3904,128009,64013,708,7,64,281,219,157,94,160,97,128034,2,11968,64015,384042,3,3904,128009,64017,1152098,7,46656,192017,128023,448025,192027,128030,320033,1920049,6,63168,320013,128020,576027,384030,576033,128017,2,11968,64011,48076,7,1024,16009,16025,8027,8029,8030,8032,384084,6,3904,128009,64013,192025,192027,192029,198,2,89,93,197,4,89,91,96,97,166,1,93,4018,6,265,3218,276,2009,2011,2013,153612,7,5696,102409,12813,38425,38427,76829,38432,141,1,96,163,1,97,384072,6,42048,192009,64023,128025,64030,64033,384073,6,3904,128009,64013,192025,192030,192033,25,953602065,2546642969,9123368989,308969502,4287696928,16831394385,50980078169,69893452381,25125003870,93282976352,3631330129,37467468640,561058897,4154680411,9828443232,7830906137,18778072670,39680964192,15845328481,3031713504,22466705245,28697024350,67765364576,12919072609,9860396958,1,122681280,49,9280,1,94,2,792858969,276788896,8192257,3,1856,64009,64023,6,167366539,138797517,28435476,68102295,100175193,558333597,8705,1,91,7,57986688,418424395,885885010,760815127,437401049,881623197,3347489,9217,1,94,6,629095305,235245657,187805723,227389853,958446814,118357024,8192130,3,1856,64009,64023,7,23655232,238962443,277034129,439144658,174725463,325683993,19630689,8192067,3,1856,64009,64023,4,391789961,62007185,358003229,249987934,8324,1,91,1,105105746,8261,1,91,6,3267977,375924178,1035740439,374263321,103286878,741187296,8196358,2,11968,64015,6,614851721,31752781,1893763346,1766495321,736954651,1813561821,24578183,3,3904,128009,64013,3,227594519,51771678,1158711776,24580360,3,3904,128009,64013,6,80703808,207646025,1773040587,237116241,1399011097,641025627,73728265,7,46656,192013,128023,448025,192027,128030,320033,7,86561856,2569035979,698775057,717115993,1122837275,283168797,256049249,24576266,3,3904,128009,64013,3,102002509,335283793,156421533,3072139,7,1024,16009,16025,8027,8029,8030,8032,7,3821696,258553177,184435227,88600541,315085470,71016800,337324705,3074188,7,1024,16009,16025,8027,8029,8030,8032,4,847726345,435943181,535327065,1532483997,3073096,7,1024,16009,16025,8027,8029,8030,8032,5,1204162953,192164109,442871705,1440851483,1011371037,8193101,2,11968,64015,2,741663129,952932573,24580364,3,3904,128009,64017,7,199244096,317594507,146292241,870815577,724192477,513337568,43885985,24576078,3,3904,128009,64017,4,521216969,446689233,728802589,697857374,24576079,4,10688,256009,64020,192027,4,138294797,486913303,152776729,68435616,122880527,6,63168,320013,128020,576027,384030,576033,3,475693835,103902487,45849113,122880141,6,63168,320013,128020,576027,384030,576033,7,133663040,517422091,308257105,597694425,505618843,225530845,598406817,254029,6,265,3218,276,2009,2011,2013,1,283130059,73728262,7,46656,192017,128023,448025,192027,128030,320033,7,17948800,143502221,935496217,1747820251,1012777630,1398308896,1506844193,24576073,6,3904,128009,64013,192025,192027,192029,3,211936655,967774045,18442465,24577039,5,3904,128009,64013,192030,192033,2,39557652,54164833,8196361,2,11968,64011,7,114573248,646042761,691246745,308880027,1242321693,689382174,1233990240,42057,7,64,281,219,157,94,160,97,4,391134473,732430681,28218779,159198944,254480,6,265,3218,276,2009,2011,2013,2,44707737,125558176,82054,7,64,281,539,157,414,160,417,5,679569609,58092365,168210770,303433881,1584732957,73728529,7,46656,192013,128023,448025,192027,128030,320033,6,1057509003,2188447127,1914046297,201144987,1507118173,1904402528,24577040,3,3904,128009,64017,6,1243180559,353298071,397443481,703317085,1061645022,17490721,24580113,3,3904,128009,64013,5,269343488,781115529,187056155,773581341,632967648,24576081,5,10688,256009,64020,192025,192027,3,473937049,138517531,231169117,3072082,7,1024,16009,16025,8027,8029,8030,8032,3,927262793,537639323,565061344,24577105,6,42048,192009,64023,128025,64030,64033,5,498652559,438472537,160974749,395820958,93767905,43142,7,64,281,219,157,94,160,97,3,75962765,44040155,18967261,2875539,7,4813,21463,9113,4827,5342,8096,18209,3,134012939,215585881,300031901,24578063,3,3904,128009,64013,6,189866697,240197714,103696919,193605145,213347230,614672352,985236,5,1856,2569,2580,7705,7707,1,130044446,1638548,2,2752,12823,6,108069568,45948683,3349841,152049369,410937499,183221281,990228,5,1856,2569,2580,7705,7709,3,418470601,923614937,429193440,73729044,7,46656,192017,128023,448025,192027,128030,320033,4,184395277,34005777,29029079,1015968093,3073045,7,1024,16009,16025,8027,8029,8030,8032,5,283037120,871200141,712466001,1315896985,188580893,258068,6,265,3218,276,2009,2011,2013,6,312732233,148328269,1231053778,435891163,184206813,57581470,256020,6,265,3218,276,3993,2011,2013,5,96952137,176440593,346215069,128598814,45054432,24576533,6,3904,128009,64013,192025,192027,192029,1,147215129,9302,1,93,2,48449177,86956445,9239,1,93,4,526766217,327068301,50861458,245401440,3,288401001584217,472175388481117,299787653645920,0,11,1542959705,6025355997,72896157147,64603649627,30451701341,85822461536,5842953950,134195345120,72706103133,72525604704,98677905440,1,59992513,10,26352546400,16028529373,28359975769,9742112029,45262099929,11971315289,8174618209,3646527200,5955032992,6513596448,1,465957058,11,22595748697,17037943648,13733094489,6214399264,34812094045,1564583520,62457767773,60171437920,3733567329,14534018974,10013206560,2,171761282,2587651,9,53066232409,69464380000,25318757533,37549471197,46851552859,55333263072,99999045472,24957937566,27932157984,2,3600001,98580932,14,17127600733,57216160350,52028318551,11703022425,42781254496,16583840861,20166239703,11506165211,6515484251,10986657374,4201981537,14408271584,6328469342,45910533984,1,187944322,6,53973725785,15913132640,10429219673,4802974560,1792496925,3975026720,1,82929666,11,33515311705,11385447008,51490652875,42181235805,12606059993,29825455579,48429143648,5914822368,41497417565,45797255008,19413682208,2,7785410,110659457,11,9595572825,11398431577,466043993,36004545629,29128840795,15597016669,1264129630,19416799069,41556432736,17509746590,22349645856,1,19580354,12,41363382873,57297506912,5240292185,33002595168,728663133,20605400224,19606980185,42738116187,49261631072,23598999262,34776487648,372283233,1,126795265,15,46716392032,113540985547,100353528541,3502490455,38877381465,23563170656,12212605913,55365801433,37132871131,33054664283,22400980576,23267432033,75141211872,67550865245,13943670624,2,64363585,68000772,11,761208857,27059634777,25707840096,8671368025,48178468000,17077548505,7974069725,9590978137,11796362849,12988188512,7481661281,2,132311682,34166787,12,39412875865,31243268702,140689887968,7810687833,6772843360,5501715549,40731731040,19728786585,22722418144,39302750,3481597537,3140392862,1,1481473,16,24010187360,26337698507,1984541527,13453865817,13489070944,5104497505,44290647513,35996095963,8133477853,21916501593,24336467549,25056851553,69814720224,32067344224,26441131873,1023150112,1,49014273,16,2072084505,12890370649,83290759904,1885275225,39104607325,9292641565,33571562967,67627328985,63558628829,62671287776,53293962848,5312104161,147466102624,4914431841,26519152542,8150480929,2,52645125,117954690,13,56923869787,23782785888,27290621405,44783183453,32431875678,39976818272,8806041185,37045356251,103969728224,51590047581,76305487712,16022108001,54371604512,2,10946,26448838]
private theorem ok_39 : checkLeafNats true 21578 G_84 L_39 = true := by decide +kernel
private def L_40 : List Nat := [1000000,0,0,0,2,97446367156840763384881,86151456081878563472445,22,64002,3,6976,32022,32032,1152003,7,14784,64017,256020,192022,384025,384026,192029,384005,7,9664,64013,64022,64024,128026,128029,64033,179206,7,3904,12813,51222,38425,102429,25632,25633,1152009,7,57664,192013,384018,320022,640024,320025,384033,1152010,7,57664,192017,384018,320022,64024,320025,384033,1152025,7,15808,192013,384018,128022,256024,128025,384033,1920034,6,169152,256017,64020,192026,192029,192032,197,1,90,1152042,7,15808,192017,384018,128022,256024,128025,384033,640098,6,27712,64017,128024,128025,64026,192032,64049,5,2368,16013,16023,16024,16029,320017,5,27712,64013,32026,32029,32032,153668,7,15552,12823,12824,25625,38426,38429,38433,192076,5,6976,32022,64024,32025,96033,198,2,89,93,166,1,93,1920050,6,68928,64013,256020,576029,576032,384033,144012,7,9216,8013,8020,48022,48024,24029,96033,244,3,93,95,97,384001,7,49984,32013,32020,32022,64024,32025,96026,1920033,7,169152,256013,64020,768024,192026,192029,192031,25,624635904,2689138701,493416465,4857741336,12429340701,3452219423,3551920161,621150925,8505537242,8489951965,2281226977,1373332305,4018860886,10306437984,26508362721,17049101400,3020117407,3675067869,9502995937,13107852824,27095746081,4526077533,4032050784,873055898,14518871905,2,46500864,50219713,49,9280,2,88,97,2,180475225,653881178,12288257,6,5952,96018,64023,64024,32025,96033,3,230090710,87832664,220307677,8705,3,93,95,97,3,1070136971,282875610,111489761,9217,2,88,97,5,1105708171,445934866,269025047,970712728,235312985,12288130,6,5952,96018,64023,64024,32025,96033,6,70573197,102525778,312780438,568460248,30795737,142590497,12288067,6,5952,96018,64023,64024,32025,96033,3,94292886,349299677,199019297,8324,3,93,95,97,3,545667607,30892697,196473629,8261,3,93,95,97,1,289060509,122884358,6,169152,256017,64020,192026,192029,192032,3,20718297,171829405,138324641,73732359,7,15808,192013,384018,128022,256024,128025,384033,3,841636695,813470552,853022553,18432136,7,21504,8013,80020,24023,120024,24029,240033,5,178389773,29325720,13915353,4815770,209633121,40960265,6,27712,64013,128025,64026,128031,64032,7,313348177,170345236,661314006,7518041,1038679130,81432925,579846112,73728266,7,15808,192013,384018,128022,256024,128025,384033,5,1028913805,425593812,1528717208,250022745,1606529761,12288139,5,6976,32022,64024,32025,96033,6,366389899,170797527,447871448,395647258,116396573,141378657,12290188,5,6976,32022,64024,32025,96033,5,1613278923,371651800,826194586,869009053,730662177,12289095,5,6976,32022,64024,32025,96033,5,415402897,639084178,51383382,472360536,1157963169,73729101,7,15808,192017,384018,128022,256024,128025,384033,3,313301969,441378136,605100513,122881102,6,169152,256017,64020,192026,192029,192032,1,44310113,73732364,7,15808,192017,384018,128022,256024,128025,384033,7,271146048,281769617,476611610,713890717,59564063,280971104,538726753,18432079,7,21504,8013,80020,24023,120024,24029,240033,1,21949345,4096527,5,2368,16013,16023,16024,16029,6,456546893,284507026,59903894,360445720,558826713,166066145,4096142,5,2368,16013,16023,16024,16029,7,283778752,425170637,559190737,332428182,374678682,471368989,326557408,122880078,6,68928,64013,256020,576029,576032,384033,3,397207961,445830877,129584352,40960262,6,27712,64017,128024,128025,64026,192032,7,118136896,332411665,195080022,153667608,326739098,355278237,14825569,40960073,6,27712,64013,192026,192029,192032,320033,7,196850880,335897165,236076881,117249176,428397018,501204509,448298591,73729039,7,15808,192013,384018,128022,832024,128025,384033,2,62189848,678352797,20484361,5,27712,64013,32026,32029,32032,5,45945677,1291540,72507542,7205913,462362653,9831497,7,15552,12823,12824,25625,38426,38429,38433,6,366772301,104292118,788989208,80606745,17390042,821033505,122880520,6,68928,64013,256020,576029,576032,384033,4,295641430,4459608,74473241,198892129,3276934,6,2752,12823,12824,12826,12829,12833,7,122529792,487167437,809220303,628761622,674647194,384668893,723237984,40960528,6,27712,64013,128025,64026,128031,64032,4,889097369,324945882,845354141,61444193,73729032,7,15808,192017,384018,128022,256024,128025,384033,7,55060224,538404749,56807633,18543958,1165728920,493946205,337099489,73732112,7,15808,192013,384018,128022,256024,128025,384033,5,541162816,2111165771,680606927,434182098,607772823,24576080,6,30144,192018,64023,64024,128025,192033,5,803235736,321153753,264371354,199460317,925319713,12288081,5,6976,32022,64024,32025,96033,5,583232,64718609,123513558,296911257,548800157,9832582,7,15552,12823,12824,25625,38426,38429,38433,3,79135639,295060381,528731489,8338,1,95,2,211298839,14559009,8707,1,95,6,5482240,3925202,335002456,762137309,223733727,830384544,8453,1,95,2,43926541,353697623,73730063,7,15808,192013,384018,128022,256024,128025,384033,7,77789376,866706635,124554575,500551250,474750166,314897049,1002532640,8706,1,96,7,270905344,18476685,10526418,72802201,6443231,244334176,470404961,8452,1,96,6,164833291,210719188,822101465,346632861,124049184,944535777,8274,1,96,5,446368340,57599255,974649944,539102233,904437409,73728531,7,14784,64017,256020,192022,384025,384026,192029,1,346204193,10388,1,97,4,205106385,218394201,87685664,165248481,8341,1,97,3,371515737,105249181,355737505,8263,1,97,6,35453824,383052557,571271130,446417117,403162399,1057548897,10241,1,97,3,137292736,267006223,236071190,8332,2,88,97,7,55872384,1381900625,106593368,176694489,873368282,196451040,2250103905,4,56693069878689,43465202218593,9628576724833,245531698792545,0,8,31115363416,88768714265,116166911517,92515366433,16052196953,38275114589,43497760353,33719908449,2,324047616,718367681,10,5303678033,31351104600,16470742113,93914520,6987355553,33905301017,7413818909,24989132321,11215054425,12414494817,1,166286593,10,10594546401,3958174553,15606547737,42618185117,14587729432,20209149465,154625565,9335240225,8440989345,495699805,2,341695232,381676225,5,4541555809,15988512152,6392071585,1377068505,79926873,0,13,4031587033,1354728269,6757229401,129180513,22237697112,8808383585,8112965025,899589656,10035885597,51071075873,24283645530,11041183325,16751482721,2,258306048,54271425,9,21034439521,39484081569,57623488025,50585593377,24534922841,12378846810,13166458461,35730835041,11427838049,2,33759872,237591297,13,1493701325,91366488,38086526358,17927083416,5041698201,25113843105,35943331353,24038303261,24439805529,47877805661,77584225889,9793664865,14488586337,2,348601920,166368833,7,7062631265,542139800,31300961816,20227773981,68233897505,6331389533,27107063777,0,11,16580965784,11292866072,49154262553,13288183322,39745472033,16557778521,12970780257,2184181402,46354871969,2821842977,44065912929,1,27810561,14,28830102625,15453394326,19052135841,11426792919,30865937881,52436661784,8895718937,9515677213,33617700385,18171311705,41968498269,1569568410,11431335777,46709381217,2,104742464,43555649,14,40242783320,4765959265,8616981911,2437694873,6928913944,1443227161,40606807581,53296104993,17095964249,41195710042,36588762717,23907546973,21338187617,2069755873,2,16748160,16365377,13,4170511201,7078478936,29401539681,2270938520,1956668825,31771297181,28391253409,58595108377,97908758045,3036440153,14792386138,18195072605,6008149857,2,99183872,427988993,14,504689368,8448877401,4134069345,551552280,2370377111,13120583065,25782769053,2114819544,15162050017,36324353560,14085412381,76757435937,2832967329,18567235421,1,132090881,20,1575239713,4952027851,9075557069,29858353882,172675929,10761094232,38188024929,11120649369,2862618007,5047272857,7145751965,474072480,3805169176,11111994909,7650887257,51310458465,10572404378,11519141537,21917583201,13854898209,0,16,6071022433,3826238422,48841814,4319773974,10578847136,8215442849,10994906585,34940028440,14686291481,10593781277,69027427873,70209648221,8347633313,59100301149,3786168161,24783882337,1,239906304]
private theorem ok_40 : checkLeafNats true 21578 G_85 L_40 = true := by decide +kernel
private def L_41 : List Nat := [1000000,0,0,0,7,104201486806968363336763,125984453009749717574770,79219254626959756043312,108637403701833428419663,30354261927178714524731,108138721107965111987235,73787849638469633022988,24,64002,3,6976,32022,32032,576003,7,15936,32013,32020,96022,192025,96029,192033,384005,6,9664,64013,64022,128026,128029,64030,69894,7,19401,7757,3920,11734,23257,58205,11744,153609,5,5696,102409,12813,38426,38433,16010,4,256,8009,8022,8032,384025,3,3904,128009,64013,1280034,6,122304,64020,320029,128032,128033,192034,1380,7,64,282,411,157,286,161,162,768042,5,10688,256009,64020,192029,192034,1378,6,64,282,157,416,161,418,1920049,6,63168,320013,128020,576029,384030,576031,320017,5,27712,64013,32026,32029,32032,1280068,7,122304,64016,320025,128026,128027,320029,192030,198,2,89,93,768076,6,10688,256009,64016,192025,192029,192030,166,1,93,197,1,90,384050,5,3904,128009,64013,192029,192032,384012,4,10688,256009,64016,192029,163,1,97,384020,6,704,256009,64013,128016,384029,192032,42708,7,14217,3213,7824,9625,9627,21341,11744,236,1,94,24,517324800,6340755482,365031451,2182787101,4365885471,313942048,635502626,22305575521,2798179149,7109198683,3998724957,2694579040,2770875233,2733949974,1483170841,2128626970,2253419927,24626898397,19705923166,13807035999,6726645408,7390291682,8335292254,6422292577,4,33218304,90672385,16308994,95976067,48,9280,1,94,3,735219481,104481501,600341150,8192257,3,1856,64009,64023,3,127891021,73039321,213255969,8705,1,91,7,31098752,147398029,377681362,617499099,34652381,131342688,453148769,9217,1,94,6,284865993,303643918,13477910,558269785,753666525,1022145118,8192130,3,1856,64009,64023,4,144532301,33902166,49762778,55393505,8192067,3,1856,64009,64023,4,41078998,380533273,275202394,1425795037,8324,1,91,5,208088466,85737561,120645149,223814432,93318050,8261,1,91,7,36088512,12423049,28150733,2744468,259697815,335996189,410093278,81924358,6,122304,64020,320029,128032,128033,192034,3,957590,63616665,40278621,24580359,3,3904,128009,64013,3,404549901,119445535,183350754,24576136,3,3904,128009,64013,5,498629643,326448909,138760025,303048090,677516318,40960265,6,27712,64013,128025,64026,128031,64032,7,86864064,860452169,352973,797349264,822815899,983742429,1440616801,24576266,3,3904,128009,64013,4,320121431,117854942,174625951,679250785,49152139,6,10688,256009,64016,192025,192029,192030,6,348736726,535382937,279111578,1036042909,581542558,238971362,49154188,6,10688,256009,64016,192025,192029,192030,6,916273481,531395917,619271961,1171890075,646636573,676123232,49153095,6,10688,256009,64016,192025,192029,192030,1,255413534,49153101,5,10688,256009,64020,192029,192034,1,535412962,49156364,5,10688,256009,64020,192029,192034,7,145466240,55584137,177138573,751250702,420557591,1194123101,418687520,24576078,4,10688,256009,64020,192027,3,40392205,231512855,371408350,122880526,6,63168,320013,128020,576029,384030,576031,4,684397835,145467284,166088993,525641826,122880143,6,63168,320013,128020,576029,384030,576031,7,184316736,824329291,743696406,447957274,861828000,544851297,411656482,24576079,5,3904,128009,64013,192029,192032,7,64643008,191269001,166610061,109251600,201560921,693076509,138878304,82182,6,64,282,157,416,161,418,7,136974272,23304909,18972048,25748758,322796057,321904538,397651485,2728009,7,14217,3213,7824,9625,9627,21341,11744,7,47929664,199641737,666813643,98084560,357040982,118721373,476323104,24577038,5,3904,128009,64013,192030,192033,4,33667479,505921117,111543392,2865122,20484361,5,27712,64013,32026,32029,32032,5,175331350,54499546,62053085,249008094,99349537,82054,7,64,282,411,157,286,161,162,7,186010752,173141197,335716694,112148570,640536861,449777504,124759905,40960528,6,27712,64013,128025,64026,128031,64032,6,527304720,316787417,194781466,223987675,338767709,378074078,49153041,5,10688,256009,64020,192029,192034,7,207962368,45620297,199512653,274357712,18551446,299785824,448612961,24580112,3,3904,128009,64013,6,281338176,789589899,186510746,213458651,334712285,920489888,24576080,4,10688,256009,64016,192032,4,221497869,51086868,445857566,1026856290,49152082,6,10688,256009,64016,192025,192029,192030,1,64759645,81922182,7,122304,64016,320025,128026,128027,320029,192030,2,71287705,6427997,8339,1,95,1,367969689,8707,1,95,5,428609559,327036185,595537949,144533985,31809762,8453,1,95,3,214133335,85399517,225728801,24578062,3,3904,128009,64013,7,291062528,322991568,1108346258,908391131,101105182,62927967,715284962,8706,1,96,7,33130048,635750921,30519181,136815632,428131287,504005786,402607904,8452,1,96,4,216081289,190932633,199079323,70044701,8275,1,96,7,35603968,242422285,225975321,279578909,228185695,246162656,37200929,49153044,6,10688,256009,64016,192025,192029,192030,7,216434112,1957946379,595150226,737144406,225642777,409099679,605556704,8332,1,94,6,50929984,534836425,124129110,700721181,76612960,104902306,8460,1,98,7,784913929,5963410,476644950,655459805,449073056,62030689,424137506,9218,1,98,4,171923543,308159773,165652830,406572642,8277,1,98,4,125695319,20329245,258764446,86602530,8726,1,97,1,40054169,36865047,7,15936,32013,32020,96022,192025,96029,192033,2,78351190,335664921,6148372,6,3648,96009,16013,16016,48029,48032,2,38562445,15486553,0,0,9,5467948438,11410122137,5776811426,6943647321,30111471198,20381840994,3032749918,49038972770,35037984670,2,23401090,198266052,7,575849630,33347462558,11315598946,1128802141,17925711710,10822490014,42988881826,2,139964805,529365698,13,9035248798,39006938518,16680158622,22979409314,9643902423,675452505,15874258530,441743010,11161233245,11680421730,40244324254,80210018,14417078434,3,1072710,21954115,196235844,8,429434269,18034181534,1784518233,14880032350,30031095394,1259333469,56523245474,1594890402,2,308546502,168493508,10,2928501593,1333863831,8438551970,982910558,9003665245,8137062238,27690846050,6185949086,10793064354,7897442466,1,156232388,3,1948341849,606791517,11895691106,4,274036037,336007298,178501702,1550148,14,3650220638,1931395929,3828970338,9162896790,6978233753,9837036957,29292398169,1210615386,46992021086,2204940002,34711566173,16879978337,46587529058,9053648798,3,710756165,459112642,279743171,9,6769509081,1968313826,10585687642,30248130142,14529021662,34438899549,56462677858,27629787038,5910317218,2,8027459,30832260,12,23369454174,3514467801,15802189406,16149038690,10743731938,4992423773,56377587550,2865301345,43195803490,12956747678,23037384608,8483518370,3,86228870,148683331,174795396,11,2587329826,45267989917,18862298590,48676787801,7815620187,27360720477,47430620766,33822099166,14356735841,58241529698,22125848480,5,564289989,43714881,1121442050,466439811,60785604,9,241718679,4608501218,10539898457,12574099037,20469003870,1376691869,61128329054,32506718050,24610756770,2,40501377,198238084,7,28608782946,11075040094,2507167134,9236420190,2993628898,31982126942,21297837922,3,210556742,154645379,154312836,10,15640236766,710554457,555992542,2852808285,10970457694,6375122590,14288844642,19655313310,1414064225,5855058018,3,6408321,317485955,205607364,15,32344896098,7857394398,25065866073,1232081758,35957822626,7145559447,9022019033,31218796121,70816491102,31970391650,11129177949,67435394914,25591027614,30687672354,4512262306,3,74230725,22817794,155734979,15,29427094110,1628340962,25101142,4072215841,7336863127,3285591517,22904862297,29225510493,38280652382,19323369117,33478510302,1133471458,6661953373,17918375774,21404960610,3,173773893,94038595,153602756]
private theorem ok_41 : checkLeafNats true 21578 G_87 L_41 = true := by decide +kernel
private def L_42 : List Nat := [1000000,0,0,0,8,105904128572573964256321,93828067128257720841278,100888892107658673898512,68676763808848693642250,148479176543664568534075,144552459496060207809547,74811513481836011775059,49117031835821922579478,21,64002,3,6976,32022,32032,768003,7,22208,64020,128022,256025,64029,256033,64034,192005,6,6976,32022,32025,64030,64033,96034,32006,7,256,8009,8022,8025,16029,8032,8034,16009,4,256,8009,8022,8031,16010,4,256,8009,8022,8032,384025,3,3904,128009,64013,640034,5,59712,64017,64029,64032,64033,1380,6,64,281,541,542,415,162,384042,3,3904,128009,64017,320098,6,11712,64017,128025,64029,32030,96031,1280049,6,46912,192020,64029,256030,384031,320034,480017,7,43712,64013,16025,16031,32032,32033,64034,198,2,89,93,48076,6,1024,16009,16025,8029,16030,8034,197,4,89,94,97,98,166,1,93,768050,6,10688,256009,64020,192029,384032,192034,48012,6,2048,32009,8025,16029,8030,16034,163,1,97,149,1,98,23,1062842368,2540711956,7245004823,9711484953,6686171165,7095640097,9481510946,11855897177,2285441629,25397346913,5007913677,17112736465,4464960224,34415129566,1424856153,9489651103,1521198496,8742987225,5871822305,15141533278,5395674719,21077628514,16766945186,5,49412288,90818305,1919490,250473219,69851396,46,9280,1,94,4,528178071,636815833,265889373,18958430,8192257,3,1856,64009,64023,3,138251405,1235924,171246945,8705,3,94,96,98,6,235783371,297442068,561398423,161983072,333585569,630097442,9217,1,94,6,385172425,159226449,597704089,465110429,876012638,29101024,8192130,3,1856,64009,64023,2,117103009,185358882,8192067,3,1856,64009,64023,3,453571417,821672029,290622689,8324,3,94,96,98,1,138817440,8261,3,94,96,98,7,9817920,216668313,386442653,231184798,162845983,92922273,88058146,40964358,5,59712,64017,64029,64032,64033,3,11293398,40118425,272948194,24580359,3,3904,128009,64013,6,12915776,733365133,172348505,303354207,467557472,465075425,24576136,3,3904,128009,64013,2,849862814,117322401,61440265,7,43712,64013,256025,256031,32032,32033,64034,7,168480960,868223117,3588817,1393244569,2100088477,580961247,319038305,24576266,3,3904,128009,64013,5,170727689,263028621,45197076,484756889,419680223,3072139,6,1024,16009,16025,8029,16030,8034,3,596488089,87602781,96163936,3074188,6,1024,16009,16025,8029,16030,8034,6,1099989513,52514765,477064402,288274585,1652053920,1791682978,3073095,6,1024,16009,16025,8029,16030,8034,5,259205017,574897629,342029086,315685536,618899170,24580364,3,3904,128009,64017,7,144285184,635613193,1003500817,1040448791,1235800025,190405853,615269602,49152077,6,21824,640009,64020,384023,192029,192034,5,84051154,192448983,88221657,415624606,24782304,81920525,6,46912,192020,64029,256030,384031,320034,3,243849165,87167572,412705697,81920142,6,46912,192020,64029,256030,384031,320034,7,199573824,1530254027,863820881,28284695,1432193753,611212641,1006193122,49152078,6,10688,256009,64020,192029,384032,192034,7,99292544,458200854,165031705,195331997,506248480,31696161,118399010,20480262,6,11712,64017,128025,64029,32030,96031,7,82066816,332849233,21367574,911677209,62221341,256705185,1001531042,3072073,7,1024,16009,16025,8029,16030,24032,32034,7,93085248,133142925,138704209,563918806,817506400,146465,294240098,24577037,5,3904,128009,64013,192030,192033,3,51363159,420241949,132867296,30724361,7,43712,64013,16025,16031,32032,32033,64034,4,179667542,1176657438,112313569,169787170,42057,6,64,281,221,222,95,162,3,113127830,151619873,290488802,49152527,6,10688,256009,64020,192029,384032,192034,1,12262689,82054,6,64,281,541,542,415,162,7,257363392,78102349,658047441,527759897,43835295,273009312,568633250,61440528,7,43712,64013,256025,256031,32032,32033,64034,6,184739287,1742876441,1351318814,22016031,465005985,1414723298,24577039,3,3904,128009,64017,7,187040704,105938509,221764242,282761695,149176992,229556961,465831394,24580112,3,3904,128009,64013,3,431942080,1015470496,92814434,16384080,6,10048,192009,64023,64025,64032,64034,6,51297741,29719892,66728023,61906713,204301534,47586721,3072081,6,1024,16009,16025,8029,16030,8034,3,89941449,800357022,54217440,43142,6,64,281,221,222,95,162,2,182223833,173456669,8338,1,95,4,71544919,566255001,183689118,143642977,8707,1,95,4,477554903,15938457,650128157,129608798,8453,1,95,5,238069847,655055581,579058718,163021409,54535266,24578061,3,3904,128009,64013,7,224140672,732197513,775065425,712429911,610687705,1034814750,1272621730,8706,1,96,7,97600768,79103817,1147583243,266860375,467857945,495280222,3824866,8452,1,96,6,612230665,313063705,439767965,374603550,275620512,223183522,8274,1,96,7,21616256,199997261,221512151,130079385,169073440,122708449,141112546,3073043,6,1024,16009,16025,8029,16030,8034,5,383687936,566250893,83841681,357769181,703220319,8332,1,94,7,17313984,695226825,579710678,636890329,981325533,1236386334,166352546,20480532,6,11712,64017,128025,64029,32030,96031,4,23933590,618470041,608393821,342451870,24580116,3,3904,128009,64017,7,231470848,148891275,165956761,442644702,102776735,268022496,468970338,14747796,6,24896,102409,12817,76825,38430,38431,2,234176350,14600289,0,0,10,9788990041,3407308253,31348880985,53321668189,30675035742,2682062432,19648509538,30664398686,10454046622,123955106,3,78673026,177079811,23346820,7,7777661534,10964153438,5896430745,11683882398,2010834397,32979703390,3228542878,3,339718402,185366595,265083717,14,3469694233,14393021846,59468494238,19249018327,4045178457,33044866653,3960141408,7707084385,3563304546,32617899869,2803300190,35880626018,33832740766,29185501089,3,427166790,226448577,33682626,8,6983008857,44733556126,21678339673,68780594781,6208685666,3244283742,51027806050,25923360670,1,123685893,12,16222311518,3846907033,6393185438,3651204503,2503300514,33424602718,11256780385,5082515042,23432755102,5618804640,391510049,11793954914,2,402619522,206041413,7,2144617305,410100574,17840571545,1493489113,313054685,16222934617,16285427614,3,52518529,703473093,453141252,10,5472518745,1528988825,17085285782,47358535257,103963211358,7071278941,14581876578,59137918878,89745311,48846067618,4,254534854,200456707,575016773,353174020,10,4389332386,13671241182,6398879321,20076320350,3529938529,21338613346,11666503582,1158969249,24215017378,7756560482,3,58397958,43034626,416890181,9,10083857881,14125565529,45250455134,41406281314,6279468894,16403842974,288024480,36704638882,2799544418,3,8698944,247935239,279192389,9,21223572953,50575758814,68476479065,20866864733,33516287582,22481765986,55183955870,70471223202,20555266146,5,553487046,574312193,313230211,151363077,107098372,8,4686656798,1746023831,474719641,26758964825,24461248093,58534884958,6256064098,29135824734,1,298535365,12,22984705118,2137920665,22148093214,562521495,12073600409,49291839070,10966148706,7343253341,33285048158,30381774689,4422129568,20315035746,3,433532226,216512327,660132229,10,8283506071,218228126,23975638621,32854005342,12931077730,34826413922,13208999838,15129151393,17378105250,15688718434,5,60422592,431254274,40203779,282864263,388963909,12,28993721177,3859338078,12902507927,4444087769,2782250461,32286995934,40654800473,117359785566,7589660258,18594469790,11471071330,3117451426,3,89554497,193647175,329456197,14,2418033241,9888736663,7552325025,36221634137,70827370077,70944532062,32283616866,20049880925,16950187870,43945498466,97693079454,31224584096,127576364962,3869341793,3,22028098,60077831,92732292]
private theorem ok_42 : checkLeafNats true 21578 G_88 L_42 = true := by decide +kernel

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
    (hExcl : ¬ (0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5)) :
    (21578 : ℚ) / 100000 ≤
      ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_4.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun he0 hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ G_61 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun he1 hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_63 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_29 ok_29)
        (fun he2 hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_66 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_67 hG0 hG L_30 ok_30)
          (fun he3 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3⟩))))
      (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_69 hG0 hG L_31 ok_31)
        (fun _ hG0 hG => split_step ⟨-50, 2000, -1000, 0, 0, -2000, 1000⟩ G_70 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-2440, 2000, 2000, 4000, 4000, 1000, 1000⟩ G_71 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_32 ok_32)
            (fun _ hG0 hG => split_step ⟨695, 0, 1000, -1000, -1000, -3000, -3000⟩ G_74 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_75 hG0 hG L_33 ok_33)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_76 hG0 hG L_34 ok_34)))
          (fun _ hG0 hG => split_step ⟨2360, -1000, -4000, -3000, -4000, -1000, 0⟩ G_72 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_77 hG0 hG L_35 ok_35)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_78 hG0 hG L_36 ok_36)))))
    (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_62 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_79 hG0 hG L_37 ok_37)
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_80 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩ G_81 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_83 hG0 hG L_38 ok_38)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_84 hG0 hG L_39 ok_39))
        (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩ G_82 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_85 hG0 hG L_40 ok_40)
          (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩ G_86 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_87 hG0 hG L_41 ok_41)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_88 hG0 hG L_42 ok_42)))))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
    hExtra.1 hExtra.2
    Helpers.prove_subtree
