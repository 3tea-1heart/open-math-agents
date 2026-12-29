import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_Proof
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
  [⟨1000, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1000, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1000, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1000⟩, ⟨1000, -1000, -1000, -1000, -1000, -1000, -1000⟩, ⟨922, -1000, -1000, -1000, 0, -1000, -1000⟩, ⟨-814, 1000, 1000, 1000, 0, 1000, 1000⟩, ⟨-252, 1000, 0, 0, 0, 0, 0⟩, ⟨313, -1000, 0, 0, 0, 0, 0⟩, ⟨89, 2000, -1000, -1000, 0, -1000, -1000⟩, ⟨67, -2000, 1000, 1000, 0, 1000, 1000⟩, ⟨-252, 0, 1000, 0, 0, 1000, 0⟩, ⟨313, 0, -1000, 0, 0, -1000, 0⟩, ⟨89, -1000, 2000, -1000, 0, 2000, -1000⟩, ⟨67, 1000, -2000, 1000, 0, -2000, 1000⟩, ⟨-252, 0, 0, 1000, 0, 0, 1000⟩, ⟨313, 0, 0, -1000, 0, 0, -1000⟩, ⟨89, -1000, -1000, 2000, 0, -1000, 2000⟩, ⟨67, 1000, 1000, -2000, 0, 1000, -2000⟩, ⟨782, -1000, -1000, -1000, -1000, 0, 0⟩, ⟨-715, 1000, 1000, 1000, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, -1000⟩]

private def initFacets : List V7 :=
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨500, -1000, -1000, 0, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩, ⟨500, 0, -1000, -1000, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, 0⟩, ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩, ⟨-500, 0, 0, 1000, 1000, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩, ⟨1180, -1000, 1000, -2000, -2000, -3000, 0⟩]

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
    (hz0 : Efn 1 4 = 0) (hz1 : Efn 2 5 = 0)
    (hz2 : Efn 3 6 = 0)
    (hz3 : Efn 4 5 = 0) (hz4 : Efn 4 6 = 0) (hz5 : Efn 5 6 = 0) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
    ((edgesOf false).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
  rw [sum_fin7_lt (fun i j => f i j * Efn i j)]
  simp only [edgesOf, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hz0, hz1, hz2, hz3, hz4, hz5, mul_zero, zero_add, add_zero]
  abel

private lemma baseFacets_nonneg (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hz_sum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5) (hz6 : 0 ≤ z6)
    (hC3_lo : (78 : ℚ) / 1000 ≤ z3 + z6)
    (hC3_hi : z3 + z6 ≤ 186 / 1000)
    (h0 : (252 : ℚ) / 1000 ≤ z0 ∧ z0 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z0) + (z3 + z6) ∧
      3 * (z0) + (z3 + z6) ≤ 1067 / 1000)
    (h1 : (252 : ℚ) / 1000 ≤ z1 + z4 ∧ z1 + z4 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z1 + z4) + (z3 + z6) ∧
      3 * (z1 + z4) + (z3 + z6) ≤ 1067 / 1000)
    (h2 : (252 : ℚ) / 1000 ≤ z2 + z5 ∧ z2 + z5 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z2 + z5) + (z3 + z6) ∧
      3 * (z2 + z5) + (z3 + z6) ≤ 1067 / 1000)
    (ha_lo : (218 : ℚ) / 1000 ≤ z4 + z5 + z6) (ha_hi : z4 + z5 + z6 ≤ 285 / 1000)
    (hsym : z5 ≤ z4) :
    ∀ g ∈ baseFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5 := by
  rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
  rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
  rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
  intro g hg
  simp only [baseFacets, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · simp only [evalLin]; norm_num; linarith only [hsym]
  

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
    (col : G.Coloring (Fin 4)) (u : V) (hu_col : col u = 0)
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
    (hsym : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard)
    (hobj_lt : 100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet u).ncard < 21658 * Fintype.card V ^ 2)
    (hIncl : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ 59 * N - 50 * c 0 + 50 * c 1 - 100 * c 2 - 100 * c 3 - 150 * a 1))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       True)
    (hCert : ∀ (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ),
      0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → 0 ≤ z4 → 0 ≤ z5 → 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5 →
      (∀ i j, 0 ≤ Efn i j) →
      ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 →
      ((edgesOf false).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf false).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf false).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      (∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
        0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
        0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
        evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
          50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) →
      (∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) →
      True →
      (21658 : ℚ) / 100000 ≤
        ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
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
    match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 3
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
  have hAf_no_colu : ∀ w ∈ Af, col w ≠ 0 := by
    intro w hw hcw
    simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact col.valid hw (hu_col.trans hcw.symm)
  have hP_part : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hw : G.Adj u w
    · have hne := hAf_no_colu w (by simp [Af, hw])
      generalize hc : col w = k; fin_cases k
      · exact absurd hc hne
      · exact ⟨4, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨5, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨6, by simp [P, cellCol, Cf, Af, hc, hw]⟩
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
        · exact absurd hc hne
        · exact Or.inl (Or.inl (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inl (Or.inr (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inr (by simp [P, cellCol, Cf, Af, hc, hw])
      · rintro ((hw | hw) | hw)
        · exact hP_sub_Af 4 (by decide) hw
        · exact hP_sub_Af 5 (by decide) hw
        · exact hP_sub_Af 6 (by decide) hw
    rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP_disj 4 6 (by decide), hP_disj 5 6 (by decide)⟩),
      Finset.card_union_of_disjoint (hP_disj 4 5 (by decide))]
  have ha_eq : ((G.neighborSet u).ncard : ℚ) / n = z 4 + z 5 + z 6 := by
    rw [hAf_ncard, hAf_split]; dsimp [z]; push_cast; ring
  have hcolu_empty : #(Cf 0 ∩ Af) = 0 := by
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
  have hP4_nc : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard = #(P 4) := by
    have heq : ({w : V | col w = 1 ∧ G.Adj u w} : Set V) = (P 4 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP5_nc : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard = #(P 5) := by
    have heq : ({w : V | col w = 2 ∧ G.Adj u w} : Set V) = (P 5 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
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
      ((edgesOf false).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
    intro f
    have hzero : ∀ i j : Fin 7, i.val < j.val → (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → Efn i.val j.val = 0 := by
      intro i j _ h; rw [hEfn_fin, hforb i j h]; simp
    exact sum_fin7_eq_edgesOf Efn f
      (hzero 1 4 (by decide) (Or.inl rfl))
      (hzero 2 5 (by decide) (Or.inl rfl))
      (hzero 3 6 (by decide) (Or.inl rfl))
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
    have hc0 : (#(Cf 0) : ℚ) / n = z 0 := by
      have h := hCf_split 0; rw [hcolu_empty] at h
      have hp : #(Cf 0) = #(P 0) := by dsimp [P, cellCol]; omega
      dsimp [z]; rw [hp]
    have hc1 : (#(Cf 1) : ℚ) / n = z 1 + z 4 := by have h := hCf_split 1; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc2 : (#(Cf 2) : ℚ) / n = z 2 + z 5 := by have h := hCf_split 2; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc3 : (#(Cf 3) : ℚ) / n = z 3 + z 6 := by have h := hCf_split 3; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hsym_q : z 5 ≤ z 4 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP4_nc, ← hP5_nc]; exact_mod_cast hsym
    rw [hc0, hc3] at h0; rw [hc1, hc3] at h1; rw [hc2, hc3] at h2; rw [hc3] at hC3_lo_q hC3_hi_q
    rw [ha_eq] at ha_lo_q ha_hi_q
    exact baseFacets_nonneg (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) hz_sum
      (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (hz_nn 6)
      hC3_lo_q hC3_hi_q h0 h1 h2 ha_lo_q ha_hi_q hsym_q
  have hInit_nn : ∀ g ∈ initFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    dsimp only at hIncl
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hIncl
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · rw [hhp_iff]; dsimp only; linarith only [hi11]
  have hExcl_z : True := by
    trivial
  -- hcut_sound, heV_hi, heA4/5/6 (reused identically!)
  have hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      0 ≤ evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ≤
        50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum := by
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
      simp only [isIndepMask, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hTm_ind
      rcases hTm_ind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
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
    have hRHS_eq : ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum =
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
  have heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 := by
    have h1 : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum = (G.edgeSet.ncard : ℚ) / n ^ 2 := by
      rw [heV]; have h2 := hsum_all_eq_edges (fun _ _ => (1 : ℚ)); simp only [one_mul] at h2; exact h2.symm
    rw [h1, div_le_iff₀ hn2_q]
    have : (100000 * G.edgeSet.ncard : ℚ) < 11335 * n ^ 2 := by dsimp only [n]; exact_mod_cast he11335
    linarith only [this]
  have heAq_bound : ∀ q : Fin 7, 4 ≤ q.val →
      ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum ≤
      z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
    intro q hq4
    have hsum_q : ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
        (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 := by
      have h1 := hsum_all_eq_edges (fun i j => if i == q.val || j == q.val then (1 : ℚ) else 0)
      have h1' : ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
          ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0 := by
        have hmap : ((edgesOf false).map (fun e => (if e.1 == q.val || e.2.1 == q.val then (1 : ℚ) else 0) * Efn e.1 e.2.1)).sum =
            ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum := by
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
  have hobj_edges : ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum =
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
      (1 / 5) * (((G.neighborSet u).ncard : ℚ) / n) < (21658 : ℚ) / 100000 := by
    have hq : (100000 : ℚ) * ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) +
        20000 * n * ((G.neighborSet u).ncard : ℚ) < (21658 : ℚ) * n ^ 2 := by dsimp only [n]; exact_mod_cast hobj_lt
    exact obj_lt_of_scaled (G.edgeSet.ncard : ℚ) ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)
      ((G.neighborSet u).ncard : ℚ) n (21658 : ℚ) hn_q hq
  linarith only [hmain, hlt_q]

/- ## Section 5: Per-Leaf Exact Kernel Certificates (23 leaves) and Proof of `OMA.solution` -/

private def G_1 : List V7 := initFacets
private def G_3 : List V7 := G_1 ++ [⟨80, 0, 0, 1000, -2000, 0, 0⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨80, 0, 0, 1000, -2000, 0, 0⟩]
private def G_5 : List V7 := G_3 ++ [⟨-2195, 2000, 3000, 2000, 2000, 2000, 3000⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨-2195, 2000, 3000, 2000, 2000, 2000, 3000⟩]
private def G_7 : List V7 := G_5 ++ [⟨1255, -1000, 1000, -3000, -2000, -2000, -1000⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨1255, -1000, 1000, -3000, -2000, -2000, -1000⟩]
private def G_9 : List V7 := G_7 ++ [⟨-170, 1000, 0, 0, -1000, 0, 0⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨-170, 1000, 0, 0, -1000, 0, 0⟩]
private def G_11 : List V7 := G_9 ++ [⟨-1110, 2000, 0, -1000, 2000, 2000, 2000⟩]
private def G_12 : List V7 := G_9 ++ [negV7 ⟨-1110, 2000, 0, -1000, 2000, 2000, 2000⟩]
private def G_13 : List V7 := G_8 ++ [⟨-125, 1000, 0, 1000, -1000, 0, -2000⟩]
private def G_14 : List V7 := G_8 ++ [negV7 ⟨-125, 1000, 0, 1000, -1000, 0, -2000⟩]
private def G_15 : List V7 := G_13 ++ [⟨-285, 1000, -1000, 0, -2000, 2000, 1000⟩]
private def G_16 : List V7 := G_13 ++ [negV7 ⟨-285, 1000, -1000, 0, -2000, 2000, 1000⟩]
private def G_17 : List V7 := G_14 ++ [⟨-1220, 3000, -1000, 0, 0, 2000, 2000⟩]
private def G_18 : List V7 := G_14 ++ [negV7 ⟨-1220, 3000, -1000, 0, 0, 2000, 2000⟩]
private def G_19 : List V7 := G_6 ++ [⟨-1360, 2000, 2000, 2000, -1000, 1000, 1000⟩]
private def G_20 : List V7 := G_6 ++ [negV7 ⟨-1360, 2000, 2000, 2000, -1000, 1000, 1000⟩]
private def G_21 : List V7 := G_20 ++ [⟨1200, -1000, 1000, -3000, -1000, -3000, 0⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨1200, -1000, 1000, -3000, -1000, -3000, 0⟩]
private def G_23 : List V7 := G_4 ++ [⟨-2400, 3000, 2000, 3000, 2000, 2000, 2000⟩]
private def G_24 : List V7 := G_4 ++ [negV7 ⟨-2400, 3000, 2000, 3000, 2000, 2000, 2000⟩]
private def G_25 : List V7 := G_23 ++ [⟨500, 0, -1000, 0, -1000, -1000, -1000⟩]
private def G_26 : List V7 := G_23 ++ [negV7 ⟨500, 0, -1000, 0, -1000, -1000, -1000⟩]
private def G_27 : List V7 := G_26 ++ [⟨500, -1000, 0, 0, -1000, 0, -1000⟩]
private def G_28 : List V7 := G_26 ++ [negV7 ⟨500, -1000, 0, 0, -1000, 0, -1000⟩]
private def G_29 : List V7 := G_28 ++ [⟨1180, -1000, -1000, 1000, -2000, -2000, -3000⟩]
private def G_30 : List V7 := G_28 ++ [negV7 ⟨1180, -1000, -1000, 1000, -2000, -2000, -3000⟩]
private def G_31 : List V7 := G_29 ++ [⟨120, 0, 2000, -1000, -1000, -1000, 0⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨120, 0, 2000, -1000, -1000, -1000, 0⟩]
private def G_33 : List V7 := G_31 ++ [⟨-235, 2000, -2000, 0, -1000, 1000, 0⟩]
private def G_34 : List V7 := G_31 ++ [negV7 ⟨-235, 2000, -2000, 0, -1000, 1000, 0⟩]
private def G_35 : List V7 := G_32 ++ [⟨-1345, 3000, 0, 0, 0, 2000, 2000⟩]
private def G_36 : List V7 := G_32 ++ [negV7 ⟨-1345, 3000, 0, 0, 0, 2000, 2000⟩]
private def G_37 : List V7 := G_30 ++ [⟨825, 0, 0, -1000, -3000, -1000, -1000⟩]
private def G_38 : List V7 := G_30 ++ [negV7 ⟨825, 0, 0, -1000, -3000, -1000, -1000⟩]
private def G_39 : List V7 := G_38 ++ [⟨-240, 2000, -2000, -1000, 0, 0, 1000⟩]
private def G_40 : List V7 := G_38 ++ [negV7 ⟨-240, 2000, -2000, -1000, 0, 0, 1000⟩]
private def G_41 : List V7 := G_40 ++ [⟨-155, 0, 0, 0, 2000, -1000, 0⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨-155, 0, 0, 0, 2000, -1000, 0⟩]
private def G_43 : List V7 := G_24 ++ [⟨1955, -2000, -1000, 0, -3000, -3000, -4000⟩]
private def G_44 : List V7 := G_24 ++ [negV7 ⟨1955, -2000, -1000, 0, -3000, -3000, -4000⟩]
private def G_45 : List V7 := G_44 ++ [⟨940, 0, 1000, -2000, -3000, -2000, -1000⟩]
private def G_46 : List V7 := G_44 ++ [negV7 ⟨940, 0, 1000, -2000, -3000, -2000, -1000⟩]

private def L_0 : List Nat := [1000000,0,0,0,4,56264682634288003601494,45747083224328264651787,29825394357615923321931,31371201878259102959054,19,384001,3,32704,64008,64013,384018,3,32704,64008,64017,1956,4,128,328,332,336,179273,7,3136,19213,6416,12834,28837,19238,3241,6528090,7,105792,128012,1088017,384024,960037,768038,192041,1728108,6,20544,160012,224016,192024,192038,384040,912009,7,26688,96007,128013,8016,72022,120037,24039,131,2,71,98,133,1,95,403214,7,8263,24844,6033,156502,9048,73000,18089,25678,3,192,6437,6441,3878,7,775,584,268,207,81,1176,425,7296044,7,48576,768007,1408012,1280016,576022,960037,192039,83222,6,6407,8520,28879,2129,6439,9641,304026,7,8064,32007,8012,48017,24022,40037,8039,480017,6,1472,128008,48013,64020,96023,48039,25648,3,2752,12807,12823,209,1,93,230514,7,1856,12808,12812,25617,76823,38424,38434,19,24059777512,730145257,4044985192,3181265871,4503172184,3611284713,3912529176,1649513880,9248474536,16900265445,9075688937,3435914789,4793046567,2692175401,1653131240,1866406247,567490983,1172105705,6972820009,2,276339840,77656641,43,110593152,6,20544,160012,224016,192024,192038,384040,5,81276811,128565712,1196652695,270535768,146264167,417794304,7,105792,128012,1088017,384024,960037,768038,192041,6,1218927311,22614161,204737748,760981783,65454424,114887205,110592065,6,20544,160012,224016,192024,192038,384040,7,45115392,202040328,106802701,163461712,154864790,249249767,162925993,417792066,7,105792,128012,1088017,384024,960037,768038,192041,5,756763407,162030289,629469016,226852962,22334565,11469954,7,3136,19213,6416,12834,28837,19238,3241,5,310572301,758935895,192840536,223818405,76301031,124035,4,128,328,332,336,3,217190607,114854247,30796073,24578308,3,32704,64008,64013,4,99712456,114213335,154169816,80539177,122948,4,128,328,332,336,7,76375808,442218056,110331917,77874895,528148887,116918629,21733159,24576069,3,32704,64008,64017,7,49209024,548364360,21731089,169483604,663435607,348792792,180240933,24578307,3,32704,64008,64017,7,33445440,796160072,256783757,19752656,69245846,234480216,31649833,614400134,7,116928,768008,128012,256016,4416023,768039,960041,7,196022408,1011102092,1122660109,105738321,801494,318605464,126326697,122880260,7,8256,768008,256013,64016,384023,384024,192037,6,25992256,375413581,5966929,163972950,8156568,192377832,122880131,6,18752,512008,192012,64016,384023,192039,5,137281352,503207819,78584271,118165207,134204009,14745862,7,1856,12808,12812,25617,76823,38424,38434,7,127981896,101560076,1054881872,1009754193,172316694,148535704,110436585,122880259,7,8256,768008,64012,256017,384023,384024,192037,1,78075985,614400519,7,116928,768008,128012,256016,4416023,768039,960041,4,18408279,92196774,183552424,86459497,417794056,7,105792,128012,1088017,384024,960037,768038,192041,7,191874048,1017380812,1234253648,103675544,1131137821,381376357,379279720,110593031,6,20544,160012,224016,192024,192038,384040,6,392314432,67741768,8577805,274770321,591737431,310639845,14746633,7,1856,12808,25613,12816,76823,38424,38434,7,67456832,92457105,309757268,112557029,57045926,247222247,255922985,30722058,6,1472,128008,48013,64020,96023,48039,4,780490119,24715303,652703336,301345321,11469835,7,3136,19213,6416,12834,28837,19238,3241,7,159701248,546744903,503739592,29863437,156985940,30011111,129558697,14746120,7,1856,12808,12812,25617,76823,38424,38434,4,65378895,285088599,29947554,45551785,1638473,2,2752,12823,7,27511616,148625032,36436684,32966544,89262360,67104486,43057705,8332,1,93,1,8144599,122884616,7,8256,768008,64012,256017,384023,384024,192037,5,89111315,348722647,564991448,268940071,119787497,24583177,3,32704,64008,64013,6,239331783,469780623,127205203,681812055,698329176,273020264,272793736,7,172224,204812,83216,1651223,844837,134438,115239,5,80481927,226214667,734172691,418127320,24793127,10249,1,93,6,405417224,269408143,205438036,119299031,292286429,207733991,272793863,7,172224,204812,83216,1651223,844837,134438,115239,5,40732295,123865291,1581347087,16349335,61276135,9221,2,71,98,5,60798472,587305931,38848463,106963623,211352233,11470861,7,3136,19213,6416,12834,28837,19238,3241,7,76912512,1282309640,190274637,82277968,34450781,110065445,84805671,122884615,6,18752,512008,192012,64016,384023,192039,2,196707537,89800151,14746125,7,1856,12808,25613,12816,76823,38424,38434,1,83471179,14745870,7,1856,12808,25613,12816,76823,38424,38434,2,255456663,33886424,5326851,6,6407,8520,28879,2129,6439,9641,6,15705280,98836236,88292440,92162278,904743336,8775785,246787,7,775,584,268,207,81,1176,425,4,18637831,142045206,993127,278513832,30720133,6,1472,128008,48013,64020,96023,48039,6,233893832,155801037,97404244,115803677,121386791,173032681,110592143,6,20544,160012,224016,192024,192038,384040,2,133506727,127891177,1638480,3,192,6437,6441,2,764219752,30159209,25806865,7,8263,24844,6033,156502,9048,73000,18089,3,90486423,626097432,175503270,58368274,7,26688,96007,128013,8016,72022,120037,24039,2,55951906,88095397,11471105,7,3136,19213,6416,12834,28837,19238,3241,5,72528333,704624215,60455906,265318757,132003494,10244,1,95,3,768672523,142397075,22747945,0,0,12,11476207063,15911654872,649991654,6459905511,15719384552,3293308393,2547447334,1738151463,7805019688,8218069480,474315241,2957249065,4,288027522,100927808,129264961,199634755,6,3958125031,4151768549,15542339048,14861252120,8255456807,1006156328,3,105024514,239385728,630662273,11,9128072677,7129388518,27165898216,1274521126,282654248,2080695849,3936934310,4827986408,16115448360,4527585833,782367337,2,174810114,175581443,8,28803769815,8130700760,23935702504,1854641641,5077268007,1112152425,8786217512,9316588073,4,95852674,192570432,333123201,92867971,9,10925049303,32768288232,1420735977,3760334360,3762521637,32871278120,1535580648,11661933096,12915407401,2,14213122,305020611,15,2594317415,1023206505,5071766760,17711576536,14943852005,2616268263,4625245673,14900540952,3380057639,5178439208,1601321129,722065767,1649400169,2115561894,13510457896,3,117323266,60316673,77869059,15,2692764120,4143800807,4945658344,71075107800,34705822695,975086821,30356436200,14462297560,9825150501,24962799144,937126054,894462311,6858439017,24267177,501942889,2,476843010,1100037249,15,5025169895,7762268903,12224054743,5330392546,3156628966,18165986792,5167105513,920307224,1477396007,7061575208,9066731049,10882865576,2567522793,25828330024,90020393,3,179935362,48484416,185198721,7,526791785,4994201058,2002007526,3286890023,7456941608,3556607529,1922488873,3,136640386,131637056,282606657,17,6684230119,5749187049,242394087,15903077847,5913548248,12079490530,186398181,1304213016,4364531239,11177952808,2786903593,8940718248,7243204968,11844676008,739105257,5569501736,264710761,1,155990081,14,1407083623,3306087895,30207542744,21470479846,33174713832,2643195430,2080957991,11252753960,1936918886,2760808807,1184962921,353610152,2031184360,1334827561,2,246243010,373388355,7,6312904162,8784582118,4053022185,2093598247,435186153,4519160361,1003727465,3,126932674,37691264,35665729,14,8245662185,6477398888,1548375128,1703138407,30514128344,11306034662,5992879591,12306306597,6640703015,10880534056,6604892519,14105577896,3861826024,1625147881,2,29675330,209224067,12,668000745,1301529432,1705407575,12498081250,6290224613,8663619046,5729949221,378824230,3501807143,3703932457,1944861033,125766119,1,168615488,18,1069015527,398889449,22366941720,1037509159,5326803689,2955932503,6688949096,5682516967,3721557208,15700042983,1483888088,7797716454,66184681,2285647399,2272994857,1983314280,2084981160,1206446569,3,16831170,84556160,94509891]
private theorem ok_0 : checkLeafNats false 21658 G_11 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,0,0,4,30989677212912049421320,89319909737051417789561,123145419840730026884149,66751014102500427007227,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,1075290,7,17088,12812,166417,38433,76835,153637,115238,179308,6,2752,32021,6433,12835,25637,19238,71753,7,1216,7693,2576,2593,5154,10277,7718,1696009,7,51648,192013,16016,272022,176037,48039,64041,3456050,7,47936,896008,192012,512017,384023,768024,192041,1728033,7,33728,416008,160016,96023,192024,288034,192041,131,2,71,98,133,1,95,142,2,71,97,206,1,97,166,2,71,99,7296044,7,190656,768007,128012,1280021,576022,960037,192039,150,1,94,304026,7,8064,32007,8012,48017,24022,40037,8039,176657,7,1216,40968,3853,12820,38429,11559,7721,4800048,7,507968,896008,384012,32021,1152023,96039,480041,209,1,93,2304114,7,25664,128008,320017,768023,384024,192034,192035,21,10861523422,4509483491,7060931048,4963398376,1092174614,6743958305,362480598,24410833880,2689852504,4576462035,8077898977,5349868775,17073628584,4503737816,9119860193,3787863576,9506518562,2365838889,1035667432,3381516519,3333265961,2,67932864,112725057,43,11469952,6,2752,32021,6433,12835,25637,19238,4,133685712,259629783,69159128,61864550,68815104,7,17088,12812,166417,38433,76835,153637,115238,4,465170577,623865047,172632034,89865382,11468865,6,2752,32021,6433,12835,25637,19238,7,239754188,275284749,527583829,214068637,415106783,210949607,66914153,68812866,7,17088,12812,166417,38433,76835,153637,115238,7,271910353,407868628,82665237,1162828824,529186462,78917733,45234409,4588674,7,1216,7693,2576,2593,5154,10277,7718,5,41313099,329732823,439939224,333976678,270400553,24578307,3,32704,64008,64013,3,784633803,434307096,67020642,24576067,3,32704,64008,64021,7,387560525,428423505,658864213,517223453,337332190,27048165,129595817,24576068,3,32704,64008,64017,7,301678728,583695052,355477965,94517520,163200536,514824221,110490985,24578309,3,32704,64008,64017,7,54725575,146909896,268774604,8913805,25058832,304264088,44601377,46473350,7,95432,4300,69781,226391,106782,85478,17127,7,988084492,916705357,175279252,113777750,568900707,78639461,127559783,110592259,7,33728,416008,160016,96023,192024,288034,192041,5,14510097,169553118,26015137,133593122,108242406,30720133,6,6464,128008,32012,16021,96023,48039,7,335865864,260831951,23365457,98148116,22314013,424665439,26551783,147456262,7,25664,128008,320017,768023,384024,192034,192035,7,703316940,1048075981,224701841,42860310,1009605731,161828645,284402471,221184261,7,47936,896008,192012,512017,384023,768024,192041,5,1451266955,137061708,99768013,75808916,261051363,4587783,7,1216,7693,2576,2593,5154,10277,7718,3,159772951,68958168,275624486,68813064,7,17088,12812,166417,38433,76835,153637,115238,1,127750249,46473737,7,95432,4300,69781,226391,106782,85478,17127,5,165926547,17336599,18753176,229484710,79151719,68814858,7,17088,12812,166417,38433,76835,153637,115238,7,1891224589,1771030225,2188788565,371277079,12819557,247955815,113344937,11469833,6,2752,32021,6433,12835,25637,19238,7,2413237772,1810437645,711127124,821028375,34423128,97060961,205201061,55297035,7,6848,32008,112016,240023,48024,288034,48041,7,389144652,359654861,170497876,425867293,169295711,103516006,34081447,11307020,7,1216,40968,3853,12820,38429,11559,7721,3,323147038,44064743,521095144,4588557,7,1216,7693,2576,2593,5154,10277,7718,7,131392320,1187376007,285627848,22879501,548774740,1228966819,378423527,147456522,7,25664,128008,320017,768023,384024,192034,192035,5,44189320,66147599,90457559,270296354,358870179,1638475,2,2752,12823,7,243999816,35336076,80089295,9832529,262480856,195894110,112747363,8334,1,93,3,326885911,156103398,117971049,221188618,7,47936,896008,192012,512017,384023,768024,192041,5,245065875,250064215,429577112,42430694,256895847,24583179,3,32704,64008,64013,6,251351180,338063887,241897939,378066392,543789800,45271337,55296138,7,33216,80012,32021,192023,120037,96038,72041,6,118340871,32383688,7175695,733957203,335583384,149753182,10251,1,93,6,200671115,441024655,470633943,343894813,796934495,12534439,55296265,7,33216,80012,32021,192023,120037,96038,72041,5,24129671,83594376,175198475,721577743,47678697,9220,2,71,98,4,17998731,450649551,247375647,93981922,4589583,7,1216,7693,2576,2593,5154,10277,7718,7,117152840,1373283916,1049290317,235262288,595404253,158471271,23616617,30724617,6,6464,128008,32012,16021,96023,48039,4,666823887,315750231,248804834,4501353,55296527,7,6848,32008,112016,240023,48024,288034,48041,3,31528715,63930381,104735778,55296272,7,6848,32008,112016,240023,48024,288034,48041,4,7635159,52023522,94293798,112525225,10245,1,94,2,696323926,97415525,9221,2,71,99,6,192881031,199952527,158527827,52605214,4707943,254119720,11305092,7,1216,40968,3853,12820,38429,11559,7721,5,80358228,296458326,34047518,122154911,348927458,11468945,6,2752,32021,6433,12835,25637,19238,1,238655891,8274,1,97,1,464909800,10259,2,71,97,5,81386647,404428440,360010982,183074152,16927657,108544276,7,51648,192013,16016,272022,176037,48039,64041,1,55217768,4589825,7,1216,7693,2576,2593,5154,10277,7718,2,144339746,275572201,0,0,7,12304356824,3798222312,12480402979,1109952934,274868647,4014721448,2628770280,3,96103746,859676672,30499905,5,9885418712,988923416,6420321831,14766840232,123398697,3,119587650,276340547,5873728,11,129758183,4374504536,8038938072,2269476328,5135689251,11367040552,6199421350,9770625448,10907179560,943225385,185834089,1,168049538,9,8381228136,19426354647,8839226840,10546533862,349263399,1418270953,7307516328,3071564201,439724521,3,191644931,289512256,373851649,9,45155816,521823721,8563922470,2212402727,12164789800,303355433,3317627113,12307208616,14981302824,1,742710145,16,18217333735,9888437720,3218933272,2842576422,5691909671,18398447144,158737961,2952312999,601024745,233285990,4961593766,4973476264,4953844137,831326697,6509685288,13644413481,2,13877890,380118657,17,26362737118,33639334867,4499157991,8144295,18652181992,3575580137,3867760152,4666091043,412964392,3201550249,9838868646,3397298343,11297978601,39610726,4104468969,5890517544,705284649,3,225135234,139816960,947752321,13,1637528663,7604340183,17731061222,9196619240,8954045976,10086700577,2942776871,1080571432,1496389799,1786825126,24356743592,315517417,2655386152,3,133437890,227664899,85813441,6,7887623650,8290522598,3994728870,2208885161,2073856489,4764707369,4,61146370,4061251,296985408,177038337,17,2707944423,424399977,8058779095,14045566424,26015203,16317433320,404022822,1318802983,8658617896,4684658217,198027175,31896303784,633063593,1913424103,850016489,18540198312,22215977513,1,58123776,15,2599867625,973739351,801346920,8952747479,3532645848,17438836195,14458676712,4501046819,6960731688,1219491753,1230538919,168081640,25128749480,1135417833,22111193640,1,299475201,6,5690807768,3837683174,313050648,104847721,174639528,568039977,3,59255106,158802112,303100097,18,9417408975,7805145880,1214596056,4576384233,11169424855,16908555736,8054187495,3178300904,478377511,12450477608,1462773289,5301774503,1160096166,30952024488,9248606696,5487081,18810165801,605895273,1,6583298,15,10110534095,24144487375,5746418648,3277128802,15605028322,4770428393,6044501528,4149020200,8974944424,1066440873,33491177,4634671526,1582741929,140446183,3653753385,1,23479619,18,2756166119,91795992,8443331288,3051389783,1572668391,19511968984,2278741215,6328624359,1749530072,13425800735,1621989481,5595269288,5226264998,933394856,1269721513,1314879975,543824361,3035478569,1,95316995]
private theorem ok_1 : checkLeafNats false 21658 G_12 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,71029,6,98893412134315263597761,118844747079258594133131,72674995360989700244502,118281393963893926270313,34838143846712803284444,62775084024794613597537,21,4928001,7,484544,448022,128024,736037,96038,160039,2048040,1536018,5,136512,192007,64012,256017,192040,1536036,5,136512,192007,64012,256021,192040,4928073,7,84416,672022,544024,1280037,1024038,64039,1312040,1075290,7,17088,12812,166417,38433,76835,153637,115238,179308,6,2752,32021,6433,12835,25637,19238,4928009,7,155968,896022,256024,1472037,192038,320039,1632040,1536050,7,27072,576007,64012,256017,384023,384024,192040,332833,7,11712,64007,51223,89624,51237,12839,140840,19587,7,2001,852,5014,4248,610,805,5992,195205,7,192,9621,54422,3230,11238,14439,60840,142,2,71,97,206,1,97,166,2,71,99,7296044,7,190656,768007,128012,1280021,576022,960037,192039,150,1,94,304026,7,8064,32007,8012,48017,24022,40037,8039,2944017,7,66624,448007,384020,512023,128037,320039,832040,3558481,7,45632,384020,716823,128037,409638,217639,934440,128006,4,6976,32022,32030,32035,25712,2,2752,12823,21,575668248,6893924812,404918753,942256918,8858329889,9098310744,4363273317,2299356504,8432817559,6541993368,10582316453,5077616039,5372839393,4331591205,3520378406,2340423207,4479244391,10778155173,1029794149,844527976,946633191,1,409043456,42,11469952,6,2752,32021,6433,12835,25637,19238,2,156817429,387367960,11468865,6,2752,32021,6433,12835,25637,19238,7,60314496,177704915,335474709,89200727,279994723,265532263,135709032,68812866,7,17088,12812,166417,38433,76835,153637,115238,7,59457031,819606993,249138261,39828887,812255768,328110053,656507752,315393154,7,84416,672022,544024,1280037,1024038,64039,1312040,6,237393495,287271896,301822373,236476006,146635943,518555304,98305155,5,136512,192007,64012,256021,192040,2,311096463,83538087,315394308,7,484544,448022,128024,736037,96038,160039,2048040,6,233517976,11096481,98403365,1223142,33741863,319108456,98304068,5,136512,192007,64012,256021,192040,7,186365824,63918037,30056023,119441509,34972070,39146471,256433768,98304069,5,136512,192007,64012,256017,192040,7,187720256,33582471,43973141,64682711,34716056,111730469,265570792,98306307,5,136512,192007,64012,256017,192040,6,477591047,234531919,84857494,149672024,191683553,56137128,1449984134,7,164544,3136012,1216021,4992023,2304038,1344039,4416040,7,155352064,54194705,82152660,221669592,110353569,83014694,1387112,21299460,7,11712,64007,51223,89624,51237,12839,140840,4,86021713,125848481,5815141,8351527,61440131,7,18624,192007,128012,32021,192023,96039,192040,6,20536512,240686673,366342037,448673750,182562917,968471912,5243142,7,1216,12817,25623,15384,2594,7715,5160,7,149936192,71973589,61835479,190104737,231314402,90012517,48453159,98304259,7,27072,576007,64012,256017,384023,384024,192040,7,51483136,76244743,30711628,44989073,283034008,260186334,669264296,315392263,7,84416,672022,544024,1280037,1024038,64039,1312040,4,6621457,121996311,168366950,1037313704,68813064,7,17088,12812,166417,38433,76835,153637,115238,5,427846545,248222359,160614754,330803557,96568552,1449984521,7,164544,3136012,1216021,4992023,2304038,1344039,4416040,4,85117335,7653464,83753447,128501288,68814858,7,17088,12812,166417,38433,76835,153637,115238,7,423388416,258326159,46079060,1410761687,94438629,360685799,1459880,11469833,6,2752,32021,6433,12835,25637,19238,7,304155456,333203793,396831380,1477122967,457539429,178453031,140641384,126157835,7,48064,358423,601624,256037,204838,12839,755240,7,14260608,10779732,43525729,271118181,130224422,68650727,199372776,188418060,7,66624,448007,384020,512023,128037,320039,832040,2,98018917,68339047,315393037,7,84416,672022,544024,1280037,1024038,64039,1312040,7,200378944,343569095,276986060,106874705,394605078,168692325,2521383,5243402,7,1216,12817,25623,15384,2594,7715,5160,3,171493015,175741411,215222184,1638475,2,2752,12823,7,57020736,172155788,32707797,203460246,100047064,127136355,322234088,227737742,7,45632,384020,716823,128037,409638,217639,934440,4,4671063,242283045,15931942,574200424,98308618,7,27072,576007,64012,256017,384023,384024,192040,3,279268119,292776664,200440551,315399179,7,484544,448022,128024,736037,96038,160039,2048040,5,66444871,224712140,525015503,275840919,50619111,2727936138,7,1814592,1216012,832021,16512023,8448037,1344038,1152039,5,200387413,50802903,858577432,83182055,618601768,227739659,7,45632,384020,716823,128037,409638,217639,934440,7,6817792,179344341,25190294,143517285,199705766,24108199,116219048,2727936265,7,1814592,1216012,832021,16512023,8448037,1344038,1152039,5,472373583,347312081,77169367,141920103,733168360,1254405,7,2001,852,5014,4248,610,805,5992,5,43175126,135864737,231101285,60797415,405543784,315394063,7,84416,672022,544024,1280037,1024038,64039,1312040,5,236954816,219433868,36204133,73914215,1042423464,61444617,7,18624,192007,128012,32021,192023,96039,192040,3,156997969,108491031,199385384,126157327,7,48064,358423,601624,256037,204838,12839,755240,2,38425688,25425185,126157072,7,48064,358423,601624,256037,204838,12839,755240,4,116940514,113014181,1436134,348613608,9219,2,71,99,3,49729351,50367719,161284136,188416133,7,66624,448007,384020,512023,128037,320039,832040,5,103332111,32276945,19102807,7249383,98388904,11468945,6,2752,32021,6433,12835,25637,19238,2,146398950,254783783,10258,2,71,97,2,331047768,20112673,2727936083,7,1814592,1216012,832021,16512023,8448037,1344038,1152039,2,122011399,16738343,315394305,7,84416,672022,544024,1280037,1024038,64039,1312040,5,10049792,158871957,527316567,820608037,23168039,8276,2,71,97,2,225728485,171658534,0,0,7,15508767848,10109175265,7941596709,356915301,1102657639,1007552872,1650276774,4,17479169,558323968,429880770,797007747,7,3366295011,11870025255,58714023464,8703236197,898455909,4271749607,20145699304,3,75251522,278316996,221406661,9,1755567192,6744225239,2141423078,6401480226,182703653,526407781,591341928,1508370854,678742503,2,177077185,300111364,8,9966650839,1026651608,521541144,6240020005,7076148775,11550586981,445057127,4894652904,3,201059520,727478853,455336259,13,1678501336,2858903011,7251244518,7820908069,5556524582,8617608743,16402986536,241084517,4173101159,10653415653,2939488615,734058856,4457548328,4,330506561,158738176,241209026,240795781,15,9303044568,10170393560,1597678695,1894327784,8902116888,6836172323,2472928808,389625957,2672539814,3494459559,173803879,9734162792,7107025320,2083367400,13736016424,2,110453057,624732484,16,4703637991,7855928408,5734306919,34148115685,585803175,567440856,19218679320,5821937189,34201789992,6264022949,5744662629,5416179816,6115453157,16516352360,26268686760,361347559,2,892077313,1003702980,11,6196749783,932247011,7498081766,11398866456,5916063265,12154873383,60462632,10915547237,881797479,3131541991,5686213096,4,124926209,105185986,324601604,370681989,7,12533655009,1201251814,4324759078,4088354917,698390887,2700421542,5124557224,4,190307713,756015168,160922180,80900739,14,7001342424,9798882088,4353352664,32695377,1191695447,1295299683,5224973861,2178344487,5210813992,19785660517,5624584549,2250738022,10801056104,5102754280,2,342100098,293666052,15,24521831400,3734746200,13075256792,847697377,13668910563,8824002022,848897573,695694887,2648500327,1118574949,6977513830,2294983015,1663277416,2867276198,1930648104,5,133098625,246031424,92607874,90370820,632423813,5,9666700769,820327975,161741157,911776103,904935846,3,265514049,352678724,73152579,16,19277562344,1514128152,6942118696,7422157800,10779104344,2930820567,753190375,1543493150,2861119009,6028191271,2154043493,3941328999,10438928613,5594474855,3730790822,1478814119,3,195405314,679471876,242536387,12,2528010727,5567177701,2648540248,6771848296,5132490149,2728580582,736478757,882275878,1071863335,2944739429,7133157541,9522633192,4,140666112,183251074,173478084,183511557,16,1605841704,2298721368,438150616,9560794598,6077830694,12537808423,7350851112,1857570917,146843751,1107241064,612837607,1786018150,4743723430,4129946023,4356897255,6392265192,2,55209924,224014147]
private theorem ok_2 : checkLeafNats false 21658 G_10 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,0,45519,5,92051778635939992093829,119833754397346964810815,1796898113503369237655,16158513397756179115217,109539919980904520402101,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,7,7872,48653,10256,43045,46118,6183,9257,15488090,7,328256,128012,2496017,1024037,1920038,512040,640041,2265708,7,48576,384021,6436,128037,281638,89640,102441,4070409,7,116544,729607,640013,64016,115236,384037,153641,1920050,7,38976,672008,32012,176017,144023,48039,240040,320033,7,3584,112008,48013,24016,24023,8039,40040,3459,7,647,456,141,212,799,487,169,133,1,95,7168014,7,84416,896007,192021,1664030,512031,64036,1280041,3008078,7,4416,32021,576030,64031,320035,352038,512041,28838,7,3207,3400,9043,1813,4830,3239,1641,2035244,7,57408,364807,12816,358421,57636,192037,76841,150,1,94,6784026,7,200896,1216007,64012,1024017,192036,640037,256041,7697,6,2120,75,845,660,1303,676,3072048,6,306752,896008,64020,768023,192036,384040,1920097,6,19136,128008,192013,256016,576023,192039,2304052,6,9664,640008,128012,192021,384023,192036,20,386338857,1419723212,3520213457,4080415198,2310103528,5445362217,1126585129,446473252,800511081,120489256,2047632740,666633705,335865380,2364958632,2417227748,8766568424,289028390,978450729,1461914088,2903898665,3,82514944,31164801,82756994,44,144999552,7,48576,384021,6436,128037,281638,89640,102441,3,113135312,10924264,1060969,991234304,7,328256,128012,2496017,1024037,1920038,512040,640041,4,166770449,130852372,393665111,50578662,144998465,7,48576,384021,6436,128037,281638,89640,102441,7,151807948,119011021,399370133,169878365,412472735,254766244,36702121,991232066,7,328256,128012,2496017,1024037,1920038,512040,640041,7,541996616,419246540,35019472,564324308,336650904,21925928,120059689,24577154,7,7872,48653,10256,43045,46118,6183,9257,4,242452237,307351127,42769060,71526120,24577155,3,32704,64008,64021,3,14789523,112281566,35678372,24578308,3,32704,64008,64013,5,151107591,512366795,87510168,1050527,21024297,24576068,3,32704,64008,64021,7,160790728,174121104,933166612,774313877,350855767,135805859,48422500,24576069,3,32704,64008,64017,7,327070728,423876620,535994640,526607636,349975639,21490980,10911592,24578307,3,32704,64008,64017,4,352734151,254021406,142819943,19805289,19005574,7,16264,30485,105623,52830,18527,4324,25766,7,411564040,317507661,560769808,775628753,571287587,67209828,250095209,20480260,7,3584,112008,48013,24016,24023,8039,40040,2,46483878,15686183,147456131,6,9664,640008,128012,192021,384023,192036,7,373645256,133948237,116621781,158883415,65002655,340378786,161230052,122880262,6,39104,128008,128012,64017,576023,192039,7,358883336,656809549,570298129,525175061,661478051,232138596,84938601,122880259,7,38976,672008,32012,176017,144023,48039,240040,6,167089735,445503309,452936977,436058709,255165592,486559071,24576263,7,7872,48653,10256,43045,46118,6183,9257,6,235582861,526094615,20078500,57603813,203221222,130358376,991232264,7,328256,128012,2496017,1024037,1920038,512040,640041,2,318591461,42270567,19005961,7,16264,30485,105623,52830,18527,4324,25766,4,57674259,470522519,105702303,5060708,991234058,7,328256,128012,2496017,1024037,1920038,512040,640041,7,73655496,1104270028,1310610128,1066645268,814889815,112978596,210202728,144999433,7,48576,384021,6436,128037,281638,89640,102441,7,36280456,2135847372,1701188109,223948561,1264920925,259615207,550180264,122881035,6,19136,128008,192013,256016,576023,192039,7,381437777,71149588,884907359,20177507,274130918,28023335,40647273,493580,6,2120,75,845,660,1303,676,2,810252254,234343017,24577037,7,7872,48653,10256,43045,46118,6183,9257,6,450356552,115237261,1247558932,1175269525,62288228,228214056,122880522,6,39104,128008,128012,64017,576023,192039,3,130090383,129956903,22653288,1638475,2,2752,12823,7,190615304,59226828,19343568,65180692,21739671,494378915,63340516,8334,1,93,6,183292045,31215959,10853592,166578214,10524007,53260904,122884618,7,38976,672008,32012,176017,144023,48039,240040,3,93534483,262719701,308951063,24583179,3,32704,64008,64013,5,39277580,559359955,35814039,313842142,613021224,724992138,7,524736,160017,256020,1152023,768036,1440038,2496040,6,136448720,933349523,90784983,72208472,27776678,76179495,10251,1,93,7,424654024,174278928,186805396,637992925,39195486,125260068,59274600,724992265,7,524736,160017,256020,1152023,768036,1440038,2496040,6,80173511,260348168,342387659,774664079,178896926,107000868,222213,7,647,456,141,212,799,487,169,5,10880007,399081355,123430479,26379412,2844708,24578063,7,7872,48653,10256,43045,46118,6183,9257,7,312237512,850206540,1099150160,953300820,80893412,178244325,248549928,147460617,6,9664,640008,128012,192021,384023,192036,2,186007439,32290023,122880527,6,19136,128008,192013,256016,576023,192039,6,20109645,23364560,18852644,55914917,14389862,2597224,122880272,6,19136,128008,192013,256016,576023,192039,3,102635979,3070103,47722790,10243,1,94,3,249125523,200990623,41219369,1844227,7,3207,3400,9043,1813,4830,3239,1641,3,291261703,33155432,87368553,491653,6,2120,75,845,660,1303,676,5,3641415,189806155,14940820,20678245,30283431,144998545,7,48576,384021,6436,128037,281638,89640,102441,3,335170325,64241060,64437478,192512082,7,4416,32021,576030,64031,320035,352038,512041,3,148803622,173143592,93609705,8723,1,94,1,32017895,24576148,7,7872,48653,10256,43045,46118,6183,9257,2,358815831,20050150,192513032,7,4416,32021,576030,64031,320035,352038,512041,2,88692324,3330665,0,0,4,476272100,6492222952,1404164391,1440467368,2,90996608,640765569,5,2643387944,2068695463,263621032,2603252200,230218217,3,229901891,59849345,312235906,11,2076370276,40355176,9168291287,67155430,13443360232,549565929,1021024548,1337219369,4843858342,5195012520,4462422569,3,83149952,267893444,200503106,11,59995364,15227332055,6029567462,1009903080,1837327908,4519434152,3549538280,3530144039,3659844006,4601907624,2403391977,2,232418563,618128900,10,1220130020,13504402903,1618658788,1911617444,1533642664,4898990502,7112784296,3309382057,51628519,897624552,3,77754307,270432001,326814340,16,9381520087,262816487,3502478308,1184560145,2331341863,938423657,357705704,628685095,3952130345,4962765158,2478066086,2709498279,1913543080,2206730665,3353516585,106404457,2,58086976,489167108,19,1245946334,12409688552,3656073769,5316236134,35425354707,584340457,4144952548,18985276648,3920192745,3051300325,847283689,15374628772,2936592296,1566633,779540772,2525063464,5512386918,2423126438,976546215,2,221827648,473430532,14,1456120868,1726112855,5156127955,7778096356,3854112228,1239737832,709306664,3018402150,2971646374,1504438695,7499663784,604854697,4012931624,516016681,4,37293184,124146627,111619076,80928322,7,1641812712,106849766,986469865,259090727,57952552,3646069158,1346845161,2,180573760,220925825,17,20556264158,10526974696,2046641001,1779708903,3390198871,621417574,76280935,1139131620,2627945768,3989140777,640062948,2300900840,1493993700,577366377,3293411752,4349675945,1498642920,1,64358530,15,3495367143,4117406487,2491167695,1481274663,459826647,458135080,1293609254,1080187177,3347286377,5047204262,14775081384,5193013673,629471719,1121581544,5723560488,3,98970048,9123969,513301956,4,457700836,7919130089,139155752,5302024614,2,357260928,254044929,19,393790231,2743845732,262046568,616571753,12242650067,2496132132,551810088,3687707879,4638250327,9858643432,940963305,563882276,11188517,2702313766,1134237993,7281809830,9727441320,4125252009,746744360,1,4296066,14,157077967,760726248,1734808527,1413604455,399451364,662660392,76605608,974362921,1643108711,4165728678,2221189544,179943849,332532199,250739176,1,122930561,15,599098125,201462632,2423350293,1733067812,901125161,540538152,96462180,595548454,3135002982,281377128,4648819110,5770615208,1321408937,1254631912,1029741161,1,120797122]
private theorem ok_3 : checkLeafNats false 21658 G_15 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,33420,4,2065203440403257920648,119767928377157009157162,109251211523069411640469,108423823382327641728095,20,921601,7,81344,64007,115213,12816,115222,25639,64041,960018,6,86464,128007,128017,96030,32039,32041,3840036,7,332992,512007,704021,192030,192031,128039,128041,21120073,7,378816,2752013,640016,1152033,2688037,2304038,384039,7040090,7,119616,256012,960017,384033,896037,768038,128039,81004,7,1344,15381,5665,9253,8742,1063,1064,2944009,7,78144,320007,384013,64016,256022,64036,384037,537650,7,16192,166407,51212,25617,51239,38440,51241,1856033,7,58432,384007,224013,480024,32039,64040,192041,2304003,7,6976,224007,64013,32020,864022,320039,224041,133,1,95,142,2,71,97,206,1,97,166,2,88,94,1104044,7,25728,120007,16012,208021,96022,24036,144037,150,1,94,8832026,7,214464,960007,320012,1280017,768022,192036,1152037,6067248,7,721728,460807,217612,140817,153636,844840,806441,44416097,7,892608,2368013,5824016,3072038,5376039,3392040,4352041,21504052,7,399936,2688007,2048012,1856021,384030,960036,2304041,21,2180599815,33628190,1342132684,1697825233,3577405910,8705196513,1092948455,6273163752,2204304158,14456615894,9079448926,229139812,1374369192,2403423657,1280595879,4083480488,883591081,4283308004,1908725737,1440688228,222447908,2,19716928,97600193,43,5178496,7,1344,15381,5665,9253,8742,1063,1064,5,65981840,206622165,161794980,234911910,39273065,450562304,7,119616,256012,960017,384033,896037,768038,128039,3,64922708,177958886,109828327,5177409,7,1344,15381,5665,9253,8742,1063,1064,7,39511680,83124368,492079765,116685206,218214049,266307492,21787109,450560066,7,119616,256012,960017,384033,896037,768038,128039,7,372816139,648467276,159222544,513960980,458246038,26868455,190529000,1351681154,7,378816,2752013,640016,1152033,2688037,2304038,384039,2,144146408,254270313,245761155,7,332992,512007,704021,192030,192031,128039,128041,3,232301063,89261470,176252065,58984708,7,81344,64007,115213,12816,115222,25639,64041,4,178085703,91948688,214700118,73858143,245760068,7,332992,512007,704021,192030,192031,128039,128041,7,144588864,18934471,48415053,24218837,91556263,18721704,258058985,61440069,6,86464,128007,128017,96030,32039,32041,7,141751488,224110791,47735949,11631829,71684647,38820904,227112169,61442307,6,86464,128007,128017,96030,32039,32041,4,73176967,420153686,105835550,6710823,1012531334,7,122304,1945612,1292821,38436,2227238,153640,1843241,7,371285580,580379152,415365396,1007689118,545695202,143046885,157737128,118784260,7,58432,384007,224013,480024,32039,64040,192041,4,7229517,73854358,58611940,73268837,1376256131,7,399936,2688007,2048012,1856021,384030,960036,2304041,6,289546956,301422416,328245780,8918174,12160740,21572905,1351680262,7,508992,1792012,640017,4608023,2304039,192040,768041,7,118648384,118372365,251930325,10498648,568281310,371957730,166446373,34406659,7,16192,166407,51212,25617,51239,38440,51241,7,188445447,206445068,328191056,284319124,368248216,402610782,108446633,1351680263,7,378816,2752013,640016,1152033,2688037,2304038,384039,6,137013837,215789669,365901734,42532071,242407144,217614441,450560264,7,119616,256012,960017,384033,896037,768038,128039,3,316213777,307890277,165388777,1012531721,7,122304,1945612,1292821,38436,2227238,153640,1843241,3,112545811,105767974,3477865,450562058,7,119616,256012,960017,384033,896037,768038,128039,7,309256960,74197580,15091856,56693861,231072358,339031080,412257897,5178377,7,1344,15381,5665,9253,8742,1063,1064,7,330706112,249660369,191765268,1091366,304931175,398244968,266292009,2842625035,7,892608,2368013,5824016,3072038,5376039,3392040,4352041,7,53228992,62584717,174707156,113452830,17304164,222631462,53420329,67586060,7,22272,120007,64013,88020,24022,48036,120041,2,216092126,361980385,1351681037,7,378816,2752013,640016,1152033,2688037,2304038,384039,7,230892160,475867719,87184400,202731924,47897447,23523880,73152745,1351680522,7,508992,1792012,640017,4608023,2304039,192040,768041,4,65433484,127940254,101665767,20370409,1638475,2,2752,12823,6,5702156,469246430,166523171,15432679,55739176,18343273,49561742,7,10816,32013,64020,6437,108838,3240,92841,6,164845325,22464805,164040934,59527975,110246184,159646633,34411018,7,16192,166407,51212,25617,51239,38440,51241,3,318744021,25334760,200650857,58989579,7,81344,64007,115213,12816,115222,25639,64041,6,161602503,186600469,689684510,91372833,318549219,564426152,2531328138,7,1872576,1216017,448020,2496036,6336038,9984040,1152041,7,22478976,69523463,4980880,150087061,685712984,305727006,48411561,49563659,7,10816,32013,64020,6437,108838,3240,92841,7,604033421,272042385,224632981,108528286,113157924,80458086,200242473,2531328265,7,1872576,1216017,448020,2496036,6336038,9984040,1152041,5,483247367,959555919,112018526,23859687,103230121,147457029,7,6976,224007,64013,32020,864022,320039,224041,6,49603851,101437716,91733278,37627231,92769447,108853481,1351682063,7,378816,2752013,640016,1152033,2688037,2304038,384039,7,240319104,437082247,149403917,98287056,72149796,293565608,145476201,1376260617,7,399936,2688007,2048012,1856021,384030,960036,2304041,3,398737295,124211175,233871337,2842624527,7,892608,2368013,5824016,3072038,5376039,3392040,4352041,5,16090765,70109776,7247140,143295141,43184166,2842624272,7,892608,2368013,5824016,3072038,5376039,3392040,4352041,5,118666701,121377574,24334695,74157352,80168041,10243,1,94,2,190362131,44312223,9219,2,88,94,2,162370311,11658579,67584133,7,22272,120007,64013,88020,24022,48036,120041,3,25053844,320575062,60811429,8273,1,97,2,20677030,146556264,8722,1,94,1,16020645,1351680147,7,378816,2752013,640016,1152033,2688037,2304038,384039,3,160379981,101260901,153624614,67588621,7,22272,120007,64013,88020,24022,48036,120041,3,31697380,62471717,25650280,0,0,5,813651302,590050856,2201020521,1905318183,70121831,3,323974146,656886977,32910851,8,563295593,757430375,1776740649,113441127,1434380711,3819420136,1217137193,22530665,2,122516418,365063232,11,727757608,2462450792,183203177,4787611112,17013032,500214057,1659722085,2819111270,5429680550,2780953000,2929568361,1,344371650,14,892511016,3153732705,2000053352,520578409,2540533284,4678535271,4489287784,3413367079,932637031,4701092262,7853054376,364706217,1975290408,720706153,3,122354114,199733120,233241089,11,1648243814,3766638501,664918116,5149595750,5819857000,6626920870,13256006056,234973671,1876367848,1345296873,1700350504,3,17440960,187050177,217723523,18,2493571942,446501735,1507414889,3586888743,1170949161,1374381141,1109746792,1925265385,455162085,805079335,4350183782,738392423,3016579494,2577095079,887503272,30136809,297114152,2243238505,2,302479682,45198659,15,9746235870,4230758881,4652917606,1110357220,4608263400,4179178853,10591893412,8531158952,5334452325,449587492,2666965288,825030953,3137067430,5218228647,6140590632,1,1041074050,15,1164424294,3654775912,609772885,549422436,1763222889,4459714022,744007204,1457928489,1643534696,2047945126,1080101287,8772147624,2042661289,1862228520,375212649,4,508647170,91987200,121739137,60949763,6,946456871,511666536,2377247142,114104743,4912081321,56527465,3,348733890,64860096,324798593,18,1320121126,5169791785,287417425,69911649,3776394341,1043465318,240440424,4356453737,5576431080,372430756,2077415333,5691168871,6397175913,375433511,903645606,4424927656,4461758952,2239146537,1,13589184,12,300724711,2360959784,173642857,741930342,809399784,11766347878,5384612262,18516834728,250321383,601741801,6419839528,535517801,2,613603842,194713857,4,1143867497,439789863,6000204198,3584784807,3,256744898,512011585,225765955,17,4830311209,1987711844,563520542,610202660,1604203880,9794602526,3590428200,5170759593,9009977446,2720258153,3039021288,1819867430,515512677,6988745126,16173459880,5135968808,5520644649,1,31508033,13,14936154575,2580063183,592852071,1041708327,995256233,7239370853,4786067814,2333841767,3424700776,4052416934,1322191272,1395968487,2646780393,2,296706305,88202563,16,1318614046,104485929,849265765,1803793510,2871383381,12485272927,196445540,11619334245,280172836,1560402214,183331175,3129989480,4934875558,8934263208,431561129,1660566056,0]
private theorem ok_4 : checkLeafNats false 21658 G_16 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,10667,0,170623,6,1817794571730799096990,107437244948862132642882,149347426905007168159118,31828661299249108049066,117073537819987782190104,20968648181344675313087,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,25728073,7,503232,3520013,832016,3264037,2880038,384039,576041,8576090,7,171072,256012,1152017,1088037,960038,128039,192041,25728108,7,468672,64016,5056021,3264037,2880038,384039,576041,7552009,7,199232,1600007,1280013,192016,192036,896037,256041,5760050,7,12608,2816008,576012,128017,1152023,960037,384039,1920033,7,8256,768008,256013,64016,384023,384024,192037,806403,7,9408,345607,51213,12816,130599,84520,3881,46085,5,64,7687,2568,5136,7720,24960014,7,332736,11136007,1280013,896016,768036,192040,5184041,63360078,7,777024,3008013,2240016,1536036,1344038,384040,13056041,67238,7,647,23880,2124,7955,12696,359,6697,2832044,7,75072,600007,80016,464021,72036,336037,96041,150,1,94,5664026,7,172608,1200007,784017,16020,144036,672037,192041,7697,6,2120,75,845,660,1303,676,25648,3,2752,12807,12823,15104081,7,99392,1664013,960020,6144023,320036,128038,1792040,1920097,6,19136,128008,192013,256016,576023,192039,20,377811404,10095841743,4381942231,6133248478,1977545188,85762537,802263849,3411334104,5449339881,389407780,5243622633,3011056996,6119040472,1902908901,9434887656,2104239652,567072681,2153994536,194234665,885770600,1,40098816,42,1646593152,7,468672,64016,5056021,3264037,2880038,384039,576041,2,3476181,2968424,548866304,7,171072,256012,1152017,1088037,960038,128039,192041,2,87003604,732279063,1646592065,7,468672,64016,5056021,3264037,2880038,384039,576041,7,40496712,5076620,84061715,516598421,93003095,248235108,257960744,548864066,7,171072,256012,1152017,1088037,960038,128039,192041,7,38392320,361967560,41570444,553258449,691149080,299204709,288423848,1646593154,7,503232,3520013,832016,3264037,2880038,384039,576041,5,223571021,13572176,853122455,154055832,166212453,24577155,3,32704,64008,64021,5,17387712,17289109,80064100,19934374,47561000,24578308,3,32704,64008,64013,2,431976408,213550696,24576068,3,32704,64008,64021,7,103118848,531165576,125271501,39224208,476679959,51448868,131305573,24576069,3,32704,64008,64017,7,87920896,560425224,101679184,166865300,458860631,69384344,121455781,24578307,3,32704,64008,64017,6,269692615,219526280,98060108,65095893,267330072,142251432,2899968134,7,348096,2560012,4672021,18432023,960036,384038,5376040,7,112298368,41327623,269723473,105524117,588976536,269193061,344840872,122880260,7,8256,768008,256013,64016,384023,384024,192037,6,224389517,50579476,363186903,49520421,41061543,54705000,147456131,6,9664,640008,128012,192021,384023,192036,6,35354688,534054024,150199117,77630609,76135383,101756520,122880262,6,39104,128008,128012,64017,576023,192039,7,127166720,436572488,77722768,29409636,95183141,69222056,169622953,368640259,7,12608,2816008,576012,128017,1152023,960037,384039,6,59741056,168770637,439668943,43972631,567165400,244404136,1646592263,7,503232,3520013,832016,3264037,2880038,384039,576041,5,114020941,412394391,82318820,103310245,119284966,548864264,7,171072,256012,1152017,1088037,960038,128039,192041,4,3049675,146283668,32920103,20166440,2899968521,7,348096,2560012,4672021,18432023,960036,384038,5376040,2,269018199,104442728,548866058,7,171072,256012,1152017,1088037,960038,128039,192041,6,336388992,189987528,56859024,848062551,114108580,48424869,1646593033,7,468672,64016,5056021,3264037,2880038,384039,576041,5,413008384,320073361,1299754711,202002213,130712103,122881035,6,19136,128008,192013,256016,576023,192039,7,724372487,379273869,142817681,546686232,108951909,114161511,217117416,493580,6,2120,75,845,660,1303,676,4,398664647,187676179,15329188,169670441,1646593037,7,503232,3520013,832016,3264037,2880038,384039,576041,7,136083968,898772296,211855949,191663121,67840727,8154020,294684837,1638475,2,2752,12823,7,2231232,127095308,105483413,251554775,84975527,150561512,26358953,966656142,7,99392,1664013,960020,6144023,320036,128038,1792040,3,123730277,50602279,61578536,368644618,7,12608,2816008,576012,128017,1152023,960037,384039,3,521268691,84573781,229770519,24583179,3,32704,64008,64013,6,225609863,315285004,27246415,1060839319,24019806,146680100,1622016138,7,1022016,640012,832021,9600023,576036,4992037,768038,7,16152896,346240775,79325137,245679317,737812952,9613797,90669288,966658059,7,99392,1664013,960020,6144023,320036,128038,1792040,7,30500032,389706951,4700556,42103569,766161112,226411109,517022440,1622016265,7,1022016,640012,832021,9600023,576036,4992037,768038,6,617464647,86513227,932897231,43238996,194481175,598052,51610629,7,9408,345607,51213,12816,130599,84520,3881,3,67757323,34829847,113394856,1646594063,7,503232,3520013,832016,3264037,2880038,384039,576041,7,172441728,542176008,192564173,279594512,537306839,125454564,191913893,147460617,6,9664,640008,128012,192021,384023,192036,3,540268175,43666791,6453032,122880272,6,19136,128008,192013,256016,576023,192039,1,52277348,10243,1,94,2,23994213,154706089,4301827,7,647,23880,2124,7955,12696,359,6697,3,61883788,8932645,38695145,491653,6,2120,75,845,660,1303,676,7,9832192,49340552,386836941,1821204,264108311,1988775,72067368,1646592145,7,468672,64016,5056021,3264037,2880038,384039,576041,6,240506704,542725267,113463509,438781655,29290084,125481704,4055040082,7,777024,3008013,2240016,1536036,1344038,384040,13056041,4,136028311,8332580,286026917,92107625,1597442067,7,332736,11136007,1280013,896016,768036,192040,5184041,4,122860951,113519960,234225445,41824041,8724,1,94,1,137630501,122881036,7,8256,768008,256013,64016,384023,384024,192037,5,1188440711,116826515,256415063,40164900,424222697,0,0,4,4552791526,260471079,7863740776,14133801,2,561404865,232789122,5,16155129303,6594323941,2344527335,88881447,2206317033,3,139728641,241304192,243464067,7,14498051543,5128275429,4442396134,413231399,425466153,1991272805,5613021545,4,340855172,122397376,12756546,44844613,10,1903613033,40685376983,7987906020,10287441381,19510253033,63825448,1783888167,1022757161,4363495785,3416492649,2,85050628,79853568,8,19310540247,3325765094,7152973289,3104302628,389769511,375646567,2468129129,1034226281,5,289448900,293553153,90179522,235737859,202446853,15,11135803880,4156781523,1184052181,2821759972,1621448037,7090017765,13555500520,3316475369,1922943271,974985574,814745961,3273464231,60991976,7206017576,244656745,3,389538244,81180672,195063429,16,9800421860,8401760741,514703849,1400955685,351978327,103523285,8404079588,1750918121,8653571301,3209242071,19884090853,2793212197,583919911,11524647273,6877817256,1560042025,1,1010734852,15,3120104420,1581798424,1701557592,23455081,13087540695,1203045860,7229707749,7983457766,15687456233,5252908584,454510887,114227497,6939257193,1850948009,1975421545,5,154420676,59828289,34635328,5705282,105981955,8,7880439269,4830877158,5527762408,20584741,1427216741,658684392,128379369,1211959913,3,375774084,424073281,37794048,17,17743540683,4564726223,9502118376,4764828627,12325659607,7144821732,18875004375,8850957790,4278752744,1175938597,1037801767,3994605925,6204393833,464001449,1786726889,1466493481,561527401,1,35537603,13,16351229271,2602112471,1387693540,13657265637,15218419174,7666017769,744479015,2301421865,3271342437,2608527718,2575800681,1299519976,825539177,2,247348996,281625733,8,1726866263,18028201445,6361884135,9664853480,155695399,48474409,339683816,3141954089,4,328992324,190889921,61416384,267023811,16,9932836,15169135080,938713892,15553405907,11296204119,4687533413,19108115927,7029810660,1584412136,1508009508,551668007,1614313768,1772173609,2244716901,654473577,851810857,2,203640320,157076293,14,5656183247,252670697,3305685865,8662569935,282297447,42718505,2926978520,3319346663,2451629544,6777255401,2746152485,291162469,2130028903,1218996713,2,14254017,53131269,16,1058141033,617472997,605099027,1092977687,2217272531,3417347285,2704258391,3385247076,2888898020,10366797286,1389823464,5341607401,710756649,704199016,3258489193,185752040,2,238971840,194551683]
private theorem ok_5 : checkLeafNats false 21658 G_17 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,97972,8,123594074980679072261370,91307221618681029426279,35641508478517253631470,145632217042410567371792,79309303433188169794693,1823704734098669446196,90375198342512145161483,65252056006683816674889,19,184321,7,17088,10253,2576,23062,7719,7720,15401,2496018,7,219072,192007,32012,320017,384030,96039,96041,128036,7,10944,12807,25621,12830,5159,2600,5161,21120073,7,378816,2752013,640016,1152033,2688037,2304038,384039,7040090,7,119616,256012,960017,384033,896037,768038,128039,21120108,7,330048,128012,4160021,1152033,2688037,2304038,384039,448009,7,11968,40013,8016,80022,8036,64037,16041,2534450,7,50112,537607,524812,102417,38437,307239,307241,80003,6,896,16007,16022,12839,6440,4841,1614725,7,32336,132181,299542,8664,17703,264232,120425,142,2,71,97,166,2,88,94,1104044,7,25728,120007,16012,208021,96022,24036,144037,150,1,94,8832026,7,214464,960007,320012,1280017,768022,192036,1152037,4736017,7,119232,192013,448017,64022,128036,320040,640041,44160048,7,4538688,8768012,320017,3072023,2496037,960039,7296041,1216081,6,17856,96017,224038,44839,70440,172841,7904097,7,155456,1096016,1008023,8037,408038,1072039,600041,22,5571318220,3652411856,4250759633,2591957470,4087718369,3731505636,2454057765,1081049896,2969699172,2274345829,4216460389,3986040164,366884200,3270903269,7984756200,192316964,6874024036,824445221,1871472936,60684648,1118751081,328419945,2,47133504,96136321,40,1351681152,7,330048,128012,4160021,1152033,2688037,2304038,384039,5,581968469,126558551,175950244,57109606,22266408,450562304,7,119616,256012,960017,384033,896037,768038,128039,6,465295441,196464087,142286693,75996966,87887079,41058409,1351680065,7,330048,128012,4160021,1152033,2688037,2304038,384039,7,136532237,123086161,586077333,352037143,85503844,182421349,284005352,450560066,7,119616,256012,960017,384033,896037,768038,128039,7,476129805,809916369,380094997,41914454,442667416,88532325,60958377,1351681154,7,378816,2752013,640016,1152033,2688037,2304038,384039,6,492894615,297489688,258459109,159515942,52254375,206145449,8193155,7,10944,12807,25621,12830,5159,2600,5161,2,133126663,37314334,11798788,7,17088,10253,2576,23062,7719,7720,15401,4,37830535,33453075,226812056,34141928,8192068,7,10944,12807,25621,12830,5159,2600,5161,7,1029509581,879690449,898050581,80933590,75524068,40051816,72607017,159744069,7,219072,192007,32012,320017,384030,96039,96041,7,168928455,120238413,1130000016,1163199633,11699940,28081128,55466665,264192134,7,10944,560012,368021,1008023,336038,384040,240041,7,609852877,864900241,736958357,488627736,154399653,311172520,59459561,65536260,7,35392,16007,32021,112022,176024,64039,160041,3,105859983,20652903,5845480,1327104131,7,225216,4096012,1600021,768030,576036,1152040,2688041,7,287968268,440786317,13002581,330588056,790964446,116721768,125147177,18432262,7,5952,32012,8017,72023,33639,4840,9641,7,702327629,785088721,767285717,114430039,249154520,217353000,6345065,162201859,7,50112,537607,524812,102417,38437,307239,307241,7,626395148,324220941,158956945,469565526,716241880,272571560,218526889,1351680263,7,378816,2752013,640016,1152033,2688037,2304038,384039,7,112468109,548017943,462935589,170240678,58089255,170931944,57984105,264192520,7,10944,560012,368021,1008023,336038,384040,240041,5,9575887,202566167,42708135,82840936,29691113,450562057,7,119616,256012,960017,384033,896037,768038,128039,7,1416506957,1385552017,1914895637,1030978775,105428644,262198440,121051113,1351681032,7,330048,128012,4160021,1152033,2688037,2304038,384039,6,1515688780,2128061709,897450129,865412887,580163160,124365801,505857034,7,155456,1096016,1008023,8037,408038,1072039,600041,6,62476039,60645720,202509157,168577511,218407272,61538217,1351681035,7,378816,2752013,640016,1152033,2688037,2304038,384039,7,214819264,1048393991,188878860,70795217,25596952,318527656,49499177,18432521,7,5952,32012,8017,72023,33639,4840,9641,3,21238679,53883239,91564393,1638474,2,2752,12823,7,151408400,531563921,257579413,117057494,438760920,221504872,81912745,77824140,6,17856,96017,224038,44839,70440,172841,5,129433421,71646552,67944934,74027623,37528745,162206217,7,50112,537607,524812,102417,38437,307239,307241,4,292988755,118824149,34314007,22419689,11803658,7,17088,10253,2576,23062,7719,7720,15401,6,127649351,379741964,45694101,437647255,27317540,43668069,1622016137,7,1022016,640012,832021,9600023,576036,4992037,768038,6,287518855,767977107,425101144,115588263,101859688,123804969,77826058,6,17856,96017,224038,44839,70440,172841,6,572399054,43268248,226981477,56307686,233837032,106611753,1622016264,7,1022016,640012,832021,9600023,576036,4992037,768038,4,1214611727,1061009,23036136,146655145,5121029,6,896,16007,16022,12839,6440,4841,6,106940679,289716367,23540773,11672935,139740392,82075049,1351682061,7,378816,2752013,640016,1152033,2688037,2304038,384039,7,138717767,1484656269,1207972433,1483434517,242335204,313914981,39594088,1327108616,7,225216,4096012,1600021,768030,576036,1152040,2688041,4,503845647,35618193,101285143,27658983,505856525,7,155456,1096016,1008023,8037,408038,1072039,600041,4,27092773,12135462,54562663,74938216,505856270,7,155456,1096016,1008023,8037,408038,1072039,600041,5,21193509,75370854,47777383,29447656,105790441,10243,1,94,4,147689671,253320659,41841889,55370856,9219,2,88,94,1,35088488,303104133,7,119232,192013,448017,64022,128036,320040,640041,5,28020551,9160591,6089107,80803799,14565545,1351680143,7,330048,128012,4160021,1152033,2688037,2304038,384039,1,20233704,8272,1,97,1,205946917,10257,2,71,97,3,32395928,50387301,9714663,8722,1,94,2,28980453,19488679,0,0,4,1302993192,2950768999,541272424,3051067753,3,472450880,500340994,27046339,6,4732646761,46421479,15268198,673220967,5247244648,2146765223,5,278267396,426165701,237018118,51115843,295328135,8,3179386408,858338857,865003815,2450655589,1216145766,2337589609,1579870630,1151334889,4,17812420,104751425,71239811,1010611335,6,14928885222,5271025765,1781098791,1753184614,725174631,3860203880,4,116406596,464395585,312270086,294580679,10,847598053,1786381414,2299692518,1798247911,106509865,281094437,153884967,8430963048,3679537640,3805157865,5,290038660,59543680,263816193,92529347,1528687367,18,7507722728,4902515561,187270183,3600671976,162711078,1185678887,1479816744,2592929321,4129937766,1717381479,1517136233,3628104102,2988214695,1042307497,3972721128,1889204713,3516910120,2307754537,2,20861635,393342983,17,26750579148,7897162663,1136194517,2010313765,2433148392,1681151465,15561606693,1650329127,768571684,1938385254,2410158440,2809801065,3278592422,5844085159,791689640,2155477417,882420200,2,415413828,126537411,11,956117800,754840678,302765416,18318697,10644346327,7097443814,12635260392,3280098857,729016615,6846728550,3492510119,6,136668804,12926469,196973638,101920450,159861059,874699591,6,18090915304,57669927,3702036841,1813334439,1609230760,2510674345,4,40581636,814319617,95836934,929469314,15,869646803,3249316623,1759793959,2795197224,1808954153,2453754837,18378130391,5446223081,600454503,21153842647,1644287463,266869031,4298357093,7027865958,5488052583,2,101119173,72728514,10,2025325029,1578091302,3220321384,5451060695,3457930726,3027192101,1222412648,2076981670,941746663,3057588713,4,54379008,396968130,195485059,894247751,8,680080869,2391844327,9214264808,975624551,1810995622,1277999527,662997416,496429543,4,233992960,50611845,22862785,246322818,17,941625816,2358186473,3595252504,2368967465,8171738072,2080740329,2584355944,83580247,80446821,20127909335,4830012888,1248298532,903170342,2654509352,2345785702,814258536,2571606438,3,3979584,133229253,529241794,15,8641405413,2872837221,1995990119,853959784,1379120233,162665958,3675489767,5621778533,1008380200,1761978725,1307085159,4116023656,867637670,110283239,182192617,3,144360448,300644674,650681543,11,818410597,4972557545,746739048,8368993766,2898757097,1631856152,243140709,4429637991,1402595688,897014182,948906471,4,90398528,150519365,327339393,68947207]
private theorem ok_6 : checkLeafNats false 21658 G_18 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,73568,8,1838674418030241313810,35875921019493334175066,128124464670323112985889,76001484356735340305541,81269891832931378316552,59323899841201882694863,38464329960966081005109,91837196342775907402902,21,1056001,7,92352,112013,16016,144029,96031,48034,96038,1408018,6,122176,192017,192029,128030,64035,128038,1056036,7,92352,16016,112021,144025,96031,48035,96038,6528073,7,96192,1088013,128016,384029,768033,384034,768039,435290,6,7744,64017,25629,51233,25634,51239,2176108,7,35904,128016,192021,128025,256033,128035,256039,12672009,7,359232,1712013,272016,1248022,432036,1632037,480038,2304050,7,88896,192017,640023,128029,64034,192035,512038,1152033,7,30912,128013,128016,320023,64029,128034,256038,5376003,7,57024,64013,256020,192022,576031,1728034,768038,133,1,95,333582,7,19468,1237,78614,101985,10148,7333,26726,206,1,97,1792038,7,23744,64021,64022,128030,64031,576035,256038,50688044,7,1308096,512012,9536021,4992022,1728036,6528037,1920038,150,1,94,12672026,7,339264,400012,1840017,1248022,432036,1632037,480038,3456017,7,35136,64013,64020,1536029,192031,192036,576038,5376048,7,635328,32013,32016,2304023,192029,288036,960038,209,1,93,1408097,7,13632,128013,128016,512023,128024,320034,64038,21,774553638,3804721895,1053119334,1418920996,3283022950,367904039,6143149406,98137439,139982180,4159559078,7715440095,7020447201,8428373474,404428326,8087369633,1819461539,723376100,43292647,825026660,5678344294,22485350,2,37755008,19497921,46,27855104,6,7744,64017,25629,51233,25634,51239,5,264557265,121916884,516901719,162071206,177236455,139264065,7,35904,128016,192021,128025,256033,128035,256039,6,621796307,104088151,24925086,457132831,167404324,32269030,27852866,6,7744,64017,25629,51233,25634,51239,7,16893952,194433613,2020223311,40537488,76650263,649828248,71278758,417793154,7,96192,1088013,128016,384029,768033,384034,768039,4,282397773,413964951,56114340,201199143,67585155,7,92352,16016,112021,144025,96031,48035,96038,3,4524639,71499042,64102886,67586308,7,92352,112013,16016,144029,96031,48034,96038,4,8097168,110005400,283177631,82283366,67584068,7,92352,16016,112021,144025,96031,48035,96038,7,126137920,212623821,122429840,498712983,315693790,28622884,109604070,90112069,6,122176,192017,192029,128030,64035,128038,7,1803522511,504995664,198924117,223513880,408020893,22180452,93626725,90114307,6,122176,192017,192029,128030,64035,128038,6,54841984,65697741,189888597,120744790,146151710,131309990,8326,1,89,7,132492032,154312077,4023444,209397982,140928033,139661603,112571622,73728260,7,30912,128013,128016,320023,64029,128034,256038,5,124377421,122513490,66506081,91723042,22845988,14745731,5,3008,102425,12831,12836,38438,6,272610575,75214103,413995357,292127903,102430946,163336294,36045062,7,9152,64017,204823,51224,64034,64035,25638,7,126551680,164932625,120246293,72511768,365945567,140757537,45505957,147456259,7,88896,192017,640023,128029,64034,192035,512038,6,319741899,695207951,309388048,14945431,160598499,9662054,417792263,7,96192,1088013,128016,384029,768033,384034,768039,4,399000909,737537559,84260838,90408103,27853064,6,7744,64017,25629,51233,25634,51239,2,280998434,35155431,8713,1,89,6,424782487,202850269,105340958,13855839,109673761,14913762,27854858,6,7744,64017,25629,51233,25634,51239,6,302819904,181826128,583374808,973093593,113726877,87685284,139265033,7,35904,128016,192021,128025,256033,128035,256039,7,256272192,549556049,383562964,2063101912,1573991385,428917732,43795749,90113035,7,13632,128013,128016,512023,128024,320034,64038,7,10419136,48096592,159615892,131328024,327947801,106565285,123015334,221186060,7,35136,64013,64020,1536029,192031,192036,576038,3,53839505,23506782,198624801,417793037,7,96192,1088013,128016,384029,768033,384034,768039,7,175274048,190199501,102921809,700599833,191308638,46266467,523591078,36045322,7,9152,64017,204823,51224,64034,64035,25638,5,400994967,66265880,108015202,119264419,31818726,1638475,2,2752,12823,7,23264832,106729869,412611599,54038424,377611289,194508639,219973667,8334,1,93,5,56870743,13871192,190679714,6383206,119865447,147460618,7,88896,192017,640023,128029,64034,192035,512038,4,4078414,353178389,57581924,22278055,67591179,7,92352,112013,16016,144029,96031,48034,96038,5,93070092,212395031,14126820,153828710,449767,634880138,7,511552,32016,3200023,192036,192037,480038,1472039,7,7277645,165988816,257282967,245801304,81493917,151729375,88236006,10251,1,93,7,73958336,17281804,67158864,69911576,18964185,20051236,60354853,344064076,7,635328,32013,32016,2304023,192029,288036,960038,4,18495756,52068190,89064422,103685991,634880265,7,511552,32016,3200023,192036,192037,480038,1472039,4,480745935,201807188,68947236,48780134,344065029,7,57024,64013,256020,192022,576031,1728034,768038,6,39440139,157852367,253332052,273192919,55814242,65176806,417794063,7,96192,1088013,128016,384029,768033,384034,768039,7,238657856,126855245,227236240,563335191,114596121,62055204,398067686,14750217,5,3008,102425,12831,12836,38438,4,199279377,17214740,125350743,111250466,90112527,7,13632,128013,128016,512023,128024,320034,64038,4,15471437,24954847,40159137,10737510,90112272,7,13632,128013,128016,512023,128024,320034,64038,1,41730519,73729036,7,30912,128013,128016,320023,64029,128034,256038,6,146064277,254032990,251827681,8952740,39917606,16923367,10243,1,94,2,30752548,10243429,114689027,7,23744,64021,64022,128030,64031,576035,256038,4,63923028,147079390,117107745,21015204,221184133,7,35136,64013,64020,1536029,192031,192036,576038,6,116751691,11083469,181659220,165005405,125570399,86654946,139264145,7,35904,128016,192021,128025,256033,128035,256039,6,63437520,178349331,427668437,582959703,89357412,24664742,8274,1,97,2,287469665,250944295,21350419,7,19468,1237,78614,101985,10148,7333,26726,3,21865304,26949282,108013543,21349396,7,19468,1237,78614,101985,10148,7333,26726,1,25767844,40961034,7,13632,64017,192024,64034,128035,64037,64039,1,46914901,114692625,7,23744,64021,64022,128030,64031,576035,256038,1,13675093,0,0,6,42354023,4239529431,934204900,8197899751,60307751,442300838,4,221399808,206517121,241337922,58280323,5,6199313879,2843338211,1587885543,2572208295,99465510,4,218090048,23343236,96148741,567078790,8,32513779159,6350992865,7582995943,4752226406,5352466535,112007396,5211240870,3086580199,3,309886535,300880774,11178371,7,13889938903,3008869863,2303694372,3288512422,13451716519,1118406758,1376110820,4,592554567,27302272,172141188,443806086,9,2189481313,3726038375,14260991447,396768740,4680423334,3381233761,334469348,13232928999,2572671270,5,267090247,6876352,229323969,5687362,280411142,11,7180235607,4822246630,13195318753,912897506,5836903911,2131011494,15202101218,1220843684,1395140902,1593199014,562149863,4,141817799,94345730,420501318,129332931,12,4828697382,501409057,9092351334,3281704420,7468643814,7386584990,10329442212,9419868070,895842402,2043472166,682182951,3890145702,4,501416007,59001541,149628098,51694211,14,565756814,852497749,1004266847,892466529,7501911511,3433731549,5949863393,5019739623,2553677345,409765412,6350894951,9448974439,2043410660,318843367,3,184357252,96990789,161131523,3,6583748065,504952742,2504161378,5,279161223,397523456,4790405,54515138,33350595,12,722023270,4440290391,758432870,1416291622,1453434278,10203993570,5482313187,276522534,3425572770,297179300,5794351270,6865647783,4,23760448,64899329,483386118,115112387,11,1870861399,4352111778,1397077282,9908573666,4537103846,13112763879,2110101346,2564220902,1820432546,1152948455,626546982,5,42685063,50127745,309349506,656308870,76778243,3,3943142881,636913826,52181414,2,244166919,415435072,16,392274855,24851797,2219525463,781722977,1314915683,1421223385,7656187361,570082788,14166185958,2008586215,2552363105,1803999332,1291425895,2008144100,1344260518,4334983655,2,75486849,83583938,13,4685575255,7535490146,5553800294,161232038,2246219031,9682744802,1348339558,1307068518,558131364,2958907558,3819735207,268175588,785484263,3,284292352,150392705,7527046,16,2655183893,4704773333,675005781,16375158111,541451620,493774305,2641663459,5581723111,4908005350,1313040484,3869546599,2559908007,321374500,599042342,176527782,1484474855,1,16822598]
private theorem ok_7 : checkLeafNats false 21658 G_19 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,178972,8,92786929176506772272141,138499036309881861819407,90514462637636143559740,110842716203975566214379,97809408512627621020825,106961521474825678275905,18186057561271902979445,55207769680382405684598,19,2912001,7,275648,496013,112023,32029,128038,144039,32040,32064018,7,3047232,5152017,256020,1440023,1344038,1632039,384040,10688036,7,1019072,64016,1696021,480023,448038,544039,128040,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,26496009,7,785472,3680013,512016,2400022,3936037,1056038,864040,5120050,6,206528,576017,1472023,448024,832038,192039,15360033,7,489792,2560013,832016,4416023,1344024,2496038,576039,332803,7,4288,12813,12820,25622,89634,38438,12839,133,1,95,1744142,7,115148,4373,436438,494241,71653,123494,45544,3456038,7,60864,64012,160021,288033,768035,480038,192039,206,1,97,565654,7,36364,54417,5398,86625,11174,71271,43624,4224017,7,61248,256013,160020,192023,1440029,672038,288040,52992048,7,6364224,1216013,256020,24384023,1344037,9408038,2880040,912120,7,36224,64009,16012,24021,360023,168037,24040,3648097,7,45504,448013,160016,1248023,672024,480034,96039,23,1315012646,98996263,1092829985,98599719,1824224087,273617766,1821799464,1441436760,674960481,1850057830,2649761127,9713000,4500120998,10973558241,10947937767,782825000,3513698278,4697712742,2804295784,372721830,2595641573,1039567207,1062250984,1,173208704,42,24578304,3,3904,128009,64017,4,429152273,1225678231,195720549,228204710,24576065,3,3904,128009,64021,6,77923408,339053397,209096599,57635237,32377510,93639656,24576066,3,3904,128009,64017,7,44604480,178483025,190391380,3583831,388309528,68022054,147449895,24577154,3,3904,128009,64013,6,163226573,431642830,19225552,720531415,268963429,15996584,684033155,7,1019072,64016,1696021,480023,448038,544039,128040,7,4565056,100149961,299503882,93833109,28492897,123757989,67849448,186369156,7,275648,496013,112023,32029,128038,144039,32040,5,179557457,129430039,44552546,141820515,221427046,186370309,7,275648,496013,112023,32029,128038,144039,32040,5,62236629,157878936,37316961,87563238,120595431,684032069,7,1019072,64016,1696021,480023,448038,544039,128040,7,145181888,227494221,34770321,303171159,108790246,69489511,125190888,2052096068,7,3047232,5152017,256020,1440023,1344038,1632039,384040,7,123933248,81546381,49539540,296926167,126910182,20941351,101949736,2052098307,7,3047232,5152017,256020,1440023,1344038,1632039,384040,5,30792768,63852561,2868501,229151958,539474776,4915334,7,448,1289,2581,23063,3869,19235,7720,7,120259968,21473868,54146772,51789078,100627423,130719971,31638631,983040261,7,489792,2560013,832016,4416023,1344024,2496038,576039,7,221132169,151516557,105618196,17939541,25396246,135589282,18377128,820838531,7,360384,435212,857621,3148823,1228838,576039,1267240,7,6515392,4398028,180412052,486250781,239626726,497818727,45248808,311296262,7,72512,704017,1664023,896024,320034,320035,128039,7,128597376,12038477,35421589,77397469,88765921,61093607,6482984,327680259,6,206528,576017,1472023,448024,832038,192039,6,69820608,32881557,309229527,573406111,83828070,177817767,24576263,3,3904,128009,64013,5,184828365,186452628,310457239,106729509,15879528,24576264,3,3904,128009,64017,3,340315745,22526114,117119526,4915721,7,448,1289,2581,23063,3869,19235,7720,5,17855185,1754004,352850967,28977762,147959463,24578058,3,3904,128009,64017,6,352186688,105138893,402392592,828026839,298006693,112727912,24577033,3,3904,128009,64021,7,456875328,18644369,174326548,1476192791,553414885,123226215,164776104,233473035,7,45504,448013,160016,1248023,672024,480034,96039,3,180829709,48065189,73149094,24577036,3,3904,128009,64013,7,144930112,233232460,183235732,541162781,568416934,164265127,91558568,311296522,7,72512,704017,1664023,896024,320034,320035,128039,4,333293655,144262627,91308262,13194087,1638475,2,2752,12823,7,91099968,105644492,522704,98656279,190125282,105278823,41419688,327684618,6,206528,576017,1472023,448024,832038,192039,3,304367957,22016551,60182568,186375179,7,275648,496013,112023,32029,128038,144039,32040,4,224299018,316363607,60282214,23086888,58368138,7,36224,64009,16012,24021,360023,168037,24040,7,16154189,91951696,172100373,120036183,161814040,92600230,294217959,10251,1,93,5,56948365,316264590,4036760,287453217,128216229,3391488077,7,6364224,1216013,256020,24384023,1344037,9408038,2880040,4,24345100,35580759,68063782,17768552,58368265,7,36224,64009,16012,24021,360023,168037,24040,6,198892625,206998548,240102423,123317222,230439463,79153640,21300228,7,4288,12813,12820,25622,89634,38438,12839,1,191328167,24578062,3,3904,128009,64013,7,247260480,37961101,282708624,407078359,4515749,183271398,145544424,820843017,7,360384,435212,857621,3148823,1228838,576039,1267240,3,205289617,54490263,27248806,233472526,7,45504,448013,160016,1248023,672024,480034,96039,2,28533413,57812454,983041037,7,489792,2560013,832016,4416023,1344024,2496038,576039,4,671950026,86807777,107953446,17547496,36202499,7,36364,54417,5398,86625,11174,71271,43624,3,54989521,9850274,97843621,270336132,7,61248,256013,160020,192023,1440029,672038,288040,7,289974089,338629069,39343956,13349654,446290207,11695457,304704035,24576143,3,3904,128009,64021,6,15055628,434911765,501348247,56688998,78957735,250474344,8272,1,97,2,325780705,134945317,8337,1,95,2,99007310,72154721,24577162,6,38336,102409,12821,76823,76824,38437,2,14926229,163123096,36200978,7,36364,54417,5398,86625,11174,71271,43624,1,17364581,0,0,6,8116786279,415688168,869516840,519436647,912882086,5391853991,4,425281537,65805696,228436290,304485507,6,1169187927,1558652263,10465121751,1279530465,288364968,155691560,5,234772868,49587521,288188485,167454722,437667910,6,16379266519,19095234017,1230571621,497731944,1648761254,3428632999,3,211854532,459205573,279709570,11,16734971351,9667048929,5042066920,1088468513,1455154728,492537957,9700997222,1424152936,595532198,5542082983,1182177704,3,406778501,37496834,494113350,10,404034917,24186668503,3574953441,2946733608,393889893,4089428072,6301391077,93284712,2488920487,2155567528,3,90837824,513121541,327953091,11,1126589282,536261479,355058792,14448821729,1945487462,1546156136,447895784,2501999014,1651161511,951650728,5082405351,4,297740804,95572421,56366854,14251783,12,958722726,6467826470,2053710933,6165292136,3573155159,4207088998,5658015201,2170688998,8706480487,871557542,3880274344,1525582376,2,499882884,658327554,11,148637025,1138455912,14526457303,20868814305,5403252257,530163240,2405103717,166168678,5174356391,3268852199,2463209960,5,104220353,143767877,378073986,204879558,137489671,7,1595491415,1476629975,13394609633,373184040,181287272,2944940455,2284861864,4,272159553,59776898,105910982,1275728135,13,6801359959,642937957,657106022,10302063777,682108198,2336105954,9012992101,3319982184,1754401125,567073190,10004101543,2370644392,708065768,5,101376320,186580421,400519170,154071430,329863879,13,732259217,372888663,2249192546,614503714,4585354535,8525919703,4308362721,19087873507,382048357,599849128,206596518,5068167591,5153683943,4,13879684,52145989,119496578,151003843,3,1082210408,2245405096,43837928,4,224969217,102008064,200400258,144555843,15,1322238871,14538069,6840251735,1264862561,2896905573,1104635351,1889170984,2436581473,6351013989,2914371688,1725282664,1096018342,9827506599,1274718632,156236263,3,87849344,471881794,34631491,16,217551654,1121502295,7379018850,4181550182,496723047,532780503,9992971746,5489829350,2089543208,5906266213,942729381,807516328,2182572391,3192658342,2212481447,148052456,6,172605761,176304512,209283653,80161794,4632323,2321671,15,16978678679,3526775720,1707664405,3209729064,2700768615,6507333089,2059564514,1275795557,5249706086,1908451432,1489971559,3657075110,4652210599,1915406760,82860520,3,179437825,72021120,22817478]
private theorem ok_8 : checkLeafNats false 21658 G_21 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,0,172744,9,78045244531744303778823,81244350498134219081045,89920686581915800618128,149351234037601569428500,18023837637870437387590,8950902078177327164934,28908974126216382094882,116264230125785420186855,81416130225412335864991,19,5056001,6,477632,864013,224023,64036,192038,288039,7584018,7,717888,1232017,32020,336023,96036,288038,432039,7584036,7,717888,32016,1232021,336023,96036,288038,432039,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,12672009,7,359232,1712013,272016,1248022,432036,1632037,480038,32064050,7,1407168,448012,2560017,9504023,5664038,1152039,672040,10688033,7,347584,1632013,928016,3168023,1888038,384039,224040,64128003,7,1061568,3328013,4672020,7104022,1920038,6912039,4032040,133,1,95,333582,7,19468,1237,78614,101985,10148,7333,26726,12825638,7,128448,1472012,1203221,1420822,384038,1382439,806440,50688044,7,1308096,512012,9536021,4992022,1728036,6528037,1920038,206,1,97,150,1,94,2208017,7,27072,80013,32020,912029,144036,336038,48039,10112048,6,1204416,192013,4544023,576036,1728038,64039,6912120,7,267712,512009,128012,192021,2688023,192036,1152037,21,501768230,4732990247,898319185,100209495,904639334,1731101732,2364118310,7019615527,7111112039,6567216535,4605674918,3700618719,12940547623,2936641383,5115860964,6628178020,8016115814,2531690790,255637800,1050741094,1781729639,2,96992704,188806657,42,24578304,3,3904,128009,64017,4,216764433,586865111,52076580,237545061,24576065,3,3904,128009,64021,5,403124622,132001173,192547351,255956644,93502245,24576066,3,3904,128009,64017,7,472664012,156184848,526764756,486327261,319057958,74620647,239137576,24577154,3,3904,128009,64013,5,184085197,783902359,186647909,85428838,1820008,485377155,7,717888,32016,1232021,336023,96036,288038,432039,4,7260116,343154135,27107686,330944871,323585156,6,477632,864013,224023,64036,192038,288039,3,61819284,31953316,148280871,323586309,6,477632,864013,224023,64036,192038,288039,5,60070997,1058721,2225764,65903654,203493223,485376069,7,717888,32016,1232021,336023,96036,288038,432039,7,513828108,630568464,488150164,521747933,20434212,2031461,220106918,485376068,7,717888,1232017,32020,336023,96036,288038,432039,7,631448144,631184145,247544596,691947288,337929625,137310372,173177959,485378307,7,717888,1232017,32020,336023,96036,288038,432039,5,32798416,6932181,30819926,41840036,40928038,8326,1,89,7,114732813,753101392,798502353,71094550,94572184,178919777,136038695,684032261,7,347584,1632013,928016,3168023,1888038,384039,224040,7,14570828,283302029,62026961,198012633,168502177,53969125,9590312,3883008131,7,1261632,2944012,5056021,14592023,6336036,3840038,5760039,5,497809165,419004305,372738325,367394006,56306276,13025542,7,5184,6412,16017,71063,7715,9639,13480,7,538456204,503917136,480249492,108824993,10956836,21644901,42986471,2052096259,7,1407168,448012,2560017,9504023,5664038,1152039,672040,7,119084800,127024848,1549844,10050326,97751014,404011047,14604968,24576263,3,3904,128009,64013,5,251274253,105416212,342377559,186679197,49256932,24576264,3,3904,128009,64017,2,115019092,9528742,8713,1,89,5,22884049,527369431,108662174,7024932,104065383,24578058,3,3904,128009,64017,7,226888896,461817676,273023184,1120553176,657235293,387481252,76376357,24577033,3,3904,128009,64021,7,1686841805,2341441105,2002159189,1045100631,985001496,241360548,302739879,95233035,7,24768,136013,160016,456023,96029,72039,120040,5,76135053,40504663,79973286,23537127,44854696,24577036,3,3904,128009,64013,7,195125120,97946636,155948560,232202781,2564580,357560294,41028391,13025802,7,5184,6412,16017,71063,7715,9639,13480,4,360876183,28708134,229894247,4474024,1638475,2,2752,12823,7,425259852,298096592,224602004,293400861,2880673,144110247,20790696,8333,1,93,4,135349517,171483746,1607783,1090344,2052100618,7,1407168,448012,2560017,9504023,5664038,1152039,672040,3,288191125,85541079,38994663,323591179,6,477632,864013,224023,64036,192038,288039,6,287534474,53685457,186685975,46272548,4480741,67796774,442368138,7,267712,512009,128012,192021,2688023,192036,1152037,6,155732368,257228693,349924311,81955110,267282023,26549416,10251,1,93,7,179531465,17927308,135080080,7043409,161991649,13026468,149909541,647168078,6,1204416,192013,4544023,576036,1728038,64039,3,177226,22392548,30462438,442368265,7,267712,512009,128012,192021,2688023,192036,1152037,6,159163217,284946132,246919511,97122596,76542566,258431975,4104193028,7,1061568,3328013,4672020,7104022,1920038,6912039,4032040,4,99900109,92100823,26724132,99013030,24578063,3,3904,128009,64013,7,56997644,1996681488,1549207057,256848797,122506852,30346469,281543526,3883012617,7,1261632,2944012,5056021,14592023,6336036,3840038,5760039,3,169290257,6552919,29562215,684033038,7,347584,1632013,928016,3168023,1888038,384039,224040,3,339257802,182518668,39861734,10243,1,94,2,126150156,108789989,820839427,7,128448,1472012,1203221,1420822,384038,1382439,806440,5,128399057,5999125,444061793,93587172,323737445,141312132,7,27072,80013,32020,912029,144036,336038,48039,6,27096384,20890769,72195860,25817047,68047969,82506213,24576144,3,3904,128009,64021,5,86853072,560446613,394443159,142901924,223602983,8273,1,97,2,266346017,22903397,8338,1,95,2,6058701,104868065,8716,1,93,2,74056417,35966884,0,0,8,12603921511,445621542,8297706967,1674479073,541632807,921356584,1981372775,2250795431,3,291074562,348010179,241659204,5,4563957217,3584488936,596007206,81234215,408537384,5,34148546,273551363,1063360,1180680965,290707334,8,36493432279,11684914657,448333928,585890086,627648869,867252584,1714370983,210237992,5,286646594,131798980,156166087,51227397,104126214,7,20425864663,492599397,2548947046,1691097192,779409702,1476127016,2046601639,2,1126317442,41868864,9,4483605670,1949005271,2296989160,10136205412,675305574,4319107366,1566763304,3934796135,1332033959,4,229730624,693879879,39356166,412754177,11,1958392679,2345149591,5458802145,5180896744,3206117478,910346534,1043577127,219347240,1018870182,895408551,6641580519,5,342686402,11161536,158120261,130292742,9047361,14,18775196326,189719637,2167714916,2235385121,2978563415,7353185638,3155588577,1796151204,1244813414,489330980,2679818534,958486887,15550824,4895803814,1,656559490,13,1469006497,13305242519,869476,7875184097,177219048,791013476,5024254053,729352294,3462576422,910055719,516765992,789916071,5175925223,7,203363394,80552835,293722048,86065860,214234181,348357894,21770824,4,23914227169,1660573990,1092929832,1026439591,5,39456258,260903171,269903296,72973572,1074583560,12,1128850215,1872343910,1920070737,1301427287,7711061158,4310017383,3765638625,1075213800,1528760614,4131232039,487242024,6309079463,3,144053056,371488836,250249798,12,3475694184,593433681,277767255,1395274855,4032672934,1622254760,10853283287,12165309921,4005631464,393242920,1156872552,8768866727,5,54110147,275303172,219788231,123474625,32609544,4,10318800353,1380129062,635521320,707873191,6,128557634,105950531,275429696,101628676,317128389,74555016,14,1961861793,217838886,2931955031,714515812,4017653207,881633188,93120612,2301978725,2815174758,28277028,1411320102,2037254439,5505464677,13685447079,4,4162242,62456640,214232516,95433089,13,799159140,238457701,5054899287,4528882790,1724491223,413046246,2211526120,600512616,969169190,2505906471,228329768,3631622503,3402770855,4,84865411,207171968,334803780,80524998,17,855991142,23306150807,249156516,4868289447,1384727573,469394773,1258120548,936842599,784102822,4114728417,3899844582,2261301350,2491738216,702437668,351861095,6113048999,484874728,3,273091520,43656135,297599557]
private theorem ok_9 : checkLeafNats false 21658 G_22 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,0,0,0,19,320001,5,30272,64013,32031,32037,64039,1440018,7,143552,192020,192033,48036,336037,16038,608039,1920036,6,184512,64016,256021,192031,192037,384039,384108,3,3904,128009,64021,23040090,7,416576,2496020,5376033,1344036,768037,3328038,5504039,921644,7,19136,102409,51216,140821,153622,38436,230439,92169,7,1856,10249,16653,3856,15382,3876,23079,384073,3,3904,128009,64013,4224050,7,228288,64013,256020,384023,384024,960037,2304039,156291,7,7949,26772,35542,40152,2530,28453,23847,133,1,95,2048014,7,5952,64021,640022,640033,64036,128037,512039,206,1,97,1920038,7,42432,64021,320022,384024,256033,512037,704039,6144022,7,42048,448020,640022,1664033,576036,2176037,2560039,3072026,7,103104,320020,128022,640033,192036,128037,1280039,3379217,7,74688,716813,217620,307223,345636,768037,1152039,5632052,7,192576,256016,320021,512023,576036,1280037,1920039,2816048,7,340032,224013,160016,768023,160036,512037,1472039,23,6373343265,33660964,787677221,1364218469,1881142308,4431803686,18129569063,1185092949,1397220705,837133668,585229669,5023864228,3834348966,3995375015,18590250465,3856938469,1741133348,9833457639,17673820257,3491977316,19026208871,2641291557,1586800997,0,40,24577152,3,3904,128009,64021,5,709285077,714136353,265932196,53651046,1412390055,1474562304,7,416576,2496020,5376033,1344036,768037,3328038,5504039,7,23807040,248557709,259620180,904359127,1434923937,299234340,1433275815,24576065,3,3904,128009,64021,2,335897825,145003812,1474560066,7,416576,2496020,5376033,1344036,768037,3328038,5504039,6,245865293,565836568,505078370,940263909,42955878,2057930791,20481155,5,30272,64013,32031,32037,64039,6,97224896,123616589,147962068,137337060,566148517,543370535,20482308,5,30272,64013,32031,32037,64039,6,496639442,57989076,589411041,108766500,698462309,1340757159,122880068,6,184512,64016,256021,192031,192037,384039,5,41997,113830288,13316324,126671141,111321703,92160067,7,143552,192020,192033,48036,336037,16038,608039,2,143137253,272087783,46080069,7,59776,96020,96033,24036,168037,128038,184039,1,73929318,147456134,7,40256,192021,384023,192036,384037,256038,128039,7,187746688,42526228,84498071,492800097,273363108,161807973,795904487,54067460,7,29376,204813,89616,76823,76824,192037,460839,5,125563008,594781517,7393044,194502358,102360,360448135,7,192576,256016,320021,512023,576036,1280037,1920039,7,101978560,66793741,451717012,288997335,91866084,1110093221,312101607,344064262,7,194624,384020,576023,576024,1152037,832038,1856039,7,118196928,202255573,640219030,46494881,757392994,295094437,305896359,270336263,7,228288,64013,256020,384023,384024,960037,2304039,5,273737300,87828118,794033441,177667557,761483367,24576264,3,3904,128009,64013,6,748577421,31158228,253927588,763723429,612434598,769863463,147456521,7,40256,192021,384023,192036,384037,256038,128039,2,108557093,52650982,1474562058,7,416576,2496020,5376033,1344036,768037,3328038,5504039,7,416445120,610289872,642082325,2869871383,1867075233,551016164,459247013,24577033,3,3904,128009,64021,6,404296064,1323144137,634364173,655494868,1517836055,581152165,65537035,7,17088,176013,304023,256024,48034,64037,16038,7,106920640,884477837,327848533,580104919,20142882,730571813,727364903,216270860,7,74688,716813,217620,307223,345636,768037,1152039,3,120382288,299795221,58439591,24577037,3,3904,128009,64013,7,171927232,346965204,474855254,185074209,144856356,477887141,904227687,344064522,7,194624,384020,576023,576024,1152037,832038,1856039,2,134365973,53543780,1638475,2,2752,12823,4,21639702,336107169,336106213,402836263,577536133,7,36288,1312013,832020,1824023,672036,1248037,768038,4,330020772,351642213,500881574,662411815,20487179,5,30272,64013,32031,32037,64039,5,152679949,104360727,242808420,124669670,1299780263,196608138,7,126656,96013,288016,384023,288036,640038,1088039,4,200025805,430663184,1511803544,366568997,577538059,7,36288,1312013,832020,1824023,672036,1248037,768038,6,158581120,15671181,514019800,125306911,244876961,445708645,196608265,7,126656,96013,288016,384023,288036,640038,1088039,6,1049426770,343983380,251789473,202082788,1009350245,1895120871,10003459,7,7949,26772,35542,40152,2530,28453,23847,5,25628864,59410517,249852183,22551012,153634981,24578062,3,3904,128009,64013,4,346368845,137821520,235499351,385803108,360452617,7,192576,256016,320021,512023,576036,1280037,1920039,3,670398501,18666470,636449575,65536271,7,17088,176013,304023,256024,48034,64037,16038,2,60741733,177102182,54068236,7,29376,204813,89616,76823,76824,192037,460839,3,270934741,1178194977,366186535,393218055,7,42048,448020,640022,1664033,576036,2176037,2560039,7,55734080,134418384,466916820,239964886,1463864536,1662526881,1028307239,122881031,7,42432,64021,320022,384024,256033,512037,704039,7,628549965,433229136,542039637,1120866839,572026273,368844196,1391152615,216268931,7,74688,716813,217620,307223,345636,768037,1152039,3,521533005,600869400,81043873,24576144,3,3904,128009,64021,2,123952420,926734885,24576145,3,3904,128009,64013,4,335550541,364281623,783468120,4488614,10244,1,95,2,177717281,409101413,8274,1,97,4,278124769,122107556,355081638,342819687,2,85898940385639,270737132919271,0,16,19758064679,5515597141,21704762721,14451860838,17871787367,21875730529,14050236516,52296243301,65216583783,2180925732,18148817189,4073351462,33375856997,17120442726,79768693095,8500550055,0,10,68854925415,4220877092,3176442149,2147842342,48984733991,19417241958,7068379495,6343424422,69113268647,23500659175,0,12,6245996644,41678583909,4710193254,17301739623,239413540,2543196453,13334931813,3837552998,20017039719,3945351590,7318509991,14603282919,0,15,33834288165,5325767719,12122752353,2265228644,20094932327,774677989,2066736676,18703582759,18272782433,16330840166,11899148582,15135390053,7666202982,45731948903,14043773350,0,19,26129802085,13525288289,5970273636,20936459622,8412947815,59507054055,7156672036,1617933861,46982801505,18439997540,72827226213,17950992486,182202677351,33465686181,13294815526,2594683175,12627188070,52152592743,28423825830,0,15,3530560865,4326974820,2006771047,369026470,2724218343,6252652071,6867531876,42890070117,11968448614,28738611303,4566386980,1088682277,1116727590,8909228389,15874128231,0,19,2228884519,25500783765,18235057316,13926712673,12206806373,1273509222,61170259303,11084371367,5044562017,13169420388,24502564965,5862656102,5765892388,35609516325,1507899686,29798865191,17046645093,31086233959,5470407078,0,17,546047317,419456353,135521636,3793937765,668210535,54994204133,63288329703,3168298532,16937859174,16037185829,15562733862,2586679591,30174157157,75949828455,13476977062,38114097575,10968222183,0,12,3304165415,4596409637,21759640871,14685671,839308839,8143366245,23592409190,7895542053,2802739494,37392955749,62745885031,18506185191,0,20,1382772772,1592639527,1050522468,9996129127,3037606949,980198549,6014715236,11421541733,9039611238,102554576359,4075607588,8052082788,21292365926,33029085287,10012797221,4377352486,38253631845,12526668134,75294140775,6455990694,0,18,1578749991,2532369556,12414989605,9794454823,1034241377,1386034532,3945121126,17237304741,2084812263,895665700,10518328871,2984040545,7788464228,5283031141,4426414182,9128613991,20520466789,35571439975,0,7,6991868773,18455557543,350922854,562657572,5860022565,6034819367,6181919077,0,20,1788773223,58448106663,12851029285,766117217,4768540004,4555560294,4244993509,29954942439,3130919009,9811384420,40087591013,8543258726,11157940327,3313121572,11118258469,11105503526,6066538791,13251660133,42676808039,8890784166,0,19,725008421,24382833255,6054728545,2138821476,12212949861,15374906214,1243984932,25659724837,14513636391,11593971047,1690228196,65150526949,83616593383,4858525220,5651978533,995932455,1670170981,23604025703,5364701606,0,17,1678271329,1397908324,7081620325,8261305190,15024128871,992658325,105415718,2967909796,5228524965,7220831780,37563364901,57657964071,4786886821,45252888743,2397161829,5022153063,15948421607,0]
private theorem ok_10 : checkLeafNats false 21658 G_25 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,100047,0,19,5632001,7,566464,576020,256022,64036,768037,768039,1920040,320018,5,30272,64017,32030,32037,64040,1920036,6,184512,64012,256021,192030,192037,384040,11520090,7,178752,1664017,320020,2304033,576036,1536038,1920040,3840108,7,67648,576021,768033,192036,512038,128039,768040,10752044,7,275136,1024012,1216021,768022,1536033,576036,3456040,3584009,7,120768,320020,256022,512033,192036,384039,1536040,1920073,7,36032,192020,384033,96036,256038,544039,864040,4224050,7,132672,704012,896017,384023,384034,960037,2688040,1408003,6,13376,192017,320022,384034,256037,576040,5632005,7,41664,64020,1280022,320036,1024037,1024039,1152040,142,3,94,97,104,206,1,97,97190,7,26060,4561,13462,19041,16162,29797,62248,150,1,94,5376026,7,124608,224012,1184017,384022,768033,288036,1728040,3379217,7,89664,51217,550420,307223,345636,768037,1152040,8448048,7,970176,800012,992017,2304023,480036,1536037,4416040,896010,7,77632,64012,128017,128022,256033,64034,384040,24,1367461905,5092376606,2234011681,554258468,13104906913,1743614732,5882250001,10117006113,1609720917,16793744482,465032293,17475757160,7229428904,8338863454,4911027553,1378202980,2037392804,12592690654,5192455649,1181390948,8804251752,274602276,3830008165,12193659240,0,41,245761152,7,67648,576021,768033,192036,512038,128039,768040,1,380996456,737282304,7,178752,1664017,320020,2304033,576036,1536038,1920040,2,444555921,273893332,245760065,7,67648,576021,768033,192036,512038,128039,768040,6,655949394,976925013,663216535,626012769,341169892,261581415,737280066,7,178752,1664017,320020,2304033,576036,1536038,1920040,4,590637324,781246353,635968294,1685892712,122881154,7,36032,192020,384033,96036,256038,544039,864040,1,514755880,360450307,7,566464,576020,256022,64036,768037,768039,1920040,2,116324389,435523304,122880067,6,184512,64012,256021,192030,192037,384040,7,182339840,142966604,111609297,387042390,30174818,315160933,104441896,20480068,5,30272,64017,32030,32037,64040,7,178122752,212180369,47922325,276873494,299372446,197581925,310867240,122880069,6,158912,256017,64020,192037,256038,64039,5,231087122,115776357,49233062,231793511,13629096,192512134,7,45376,64012,224021,608023,224036,416037,256038,7,131412800,22642828,226227220,524518231,434495905,202572578,451781477,90112259,6,80832,64017,128023,128034,320037,896040,3,613542034,219812948,64100772,180224135,7,73536,480012,32017,256023,288036,640037,960040,7,24371008,510050508,304198612,253159958,130425377,128199908,55450149,270336262,7,28224,704012,320017,1344023,1344034,192037,960040,7,215673164,750968404,684317205,235486230,43543140,129836901,888949992,270336263,7,132672,704012,896017,384023,384034,960037,2688040,7,134065856,29271564,179793425,466608470,124559586,667547749,845375016,122880264,7,36032,192020,384033,96036,256038,544039,864040,7,67174336,296915604,297826199,44934372,80364774,438357351,98952168,192512521,7,45376,64012,224021,608023,224036,416037,256038,1,37187537,737282058,7,178752,1664017,320020,2304033,576036,1536038,1920040,7,482765056,1267751701,811772247,165080225,191085220,582845031,484786984,245761033,7,67648,576021,768033,192036,512038,128039,768040,7,249533696,889144908,1167277524,745617943,53031908,865818277,1483833896,45057035,7,16576,32021,224023,224034,32037,96039,256040,6,84868369,69747220,34513558,70577505,4956964,154209384,216270860,7,89664,51217,550420,307223,345636,768037,1152040,3,72483861,24668325,379010216,122881037,7,36032,192020,384033,96036,256038,544039,864040,7,177997568,656421260,318211796,503197655,528978657,165476772,166462568,270336522,7,28224,704012,320017,1344023,1344034,192037,960040,1,216911206,1638475,2,2752,12823,7,97875136,300872908,103515793,243100566,27302498,518888165,719186216,180224133,7,11968,448020,896023,128036,128037,832039,320040,3,39004241,79481876,386242984,270340618,7,132672,704012,896017,384023,384034,960037,2688040,5,416253194,109372836,1193624165,59656678,772027368,360455179,7,566464,576020,256022,64036,768037,768039,1920040,2,47090404,168603238,589824138,7,389952,800012,224017,1152023,864036,1920038,3264040,5,115959692,10650965,95154273,989174757,1814393576,180226059,7,11968,448020,896023,128036,128037,832039,320040,7,9686720,64236949,25865825,110369252,189543462,288636839,186802920,589824265,7,389952,800012,224017,1152023,864036,1920038,3264040,6,506206033,265404564,83998230,151228964,992868453,1485744232,90113028,6,13376,192017,320022,384034,256037,576040,4,155414348,188822353,58161316,118119974,122882062,7,36032,192020,384033,96036,256038,544039,864040,7,311925376,287846229,559430679,179353316,71974245,639513767,606356328,180228617,7,73536,480012,32017,256023,288036,640037,960040,2,214231461,5263976,45056271,7,16576,32021,224023,224034,32037,96039,256040,2,11127716,68602471,90113036,6,80832,64017,128023,128034,320037,896040,1,58064652,10247,1,94,5,326138257,146121172,420550166,643271269,1514172712,6218759,7,26060,4561,13462,19041,16162,29797,62248,5,18834442,2899532,6826709,204845473,90215140,216268932,7,89664,51217,550420,307223,345636,768037,1152040,1,78072356,245760144,7,67648,576021,768033,192036,512038,128039,768040,2,17413281,164587492,360450051,7,41664,64020,1280022,320036,1024037,1024039,1152040,6,181792661,228901665,134257892,463477477,114131942,493774696,8273,1,97,1,141896929,192512082,7,45376,64012,224021,608023,224036,416037,256038,1,13066920,2,39546561206696,188633863674408,0,20,30873932453,12694852689,9581692008,1158681941,2208167268,5277889894,11113219432,137287223393,53552887908,82901600357,72137042022,301334997096,4138772772,16941783333,12285421862,52340795688,35800631654,12787775910,83410745768,74350168616,0,9,37576901989,70240691560,24750946405,19556046952,528054564,2252855589,13329885541,46656477544,2011003304,0,17,3049403148,13995037477,5617558629,1024124260,10543023464,23447955553,29729753188,1621866597,13911689318,33532139624,4588112164,8221624613,3639707942,40193255720,13809367400,5911718310,10389748200,0,14,3346052456,6871991720,54840903777,9789429860,91699038309,105077713000,20354603301,4514912550,17930594600,44345039205,10746939750,85419829608,6607927718,23109175784,0,13,2113745572,16370746661,7875114342,4446795876,15820802150,824666404,11434477862,14506748200,18585459045,36372142440,22128290214,29660907944,13826484776,0,18,35840785,5597000478,4108321573,302367528,1885889637,14400554088,4352771496,12124624805,18555517025,10290075748,14429374565,665381156,3329194278,17816951079,11192961320,5115222438,29391727015,63587977704,0,20,62197800,7873893132,707220254,4937757781,122750049,11263542372,8139080805,2685817960,47973061800,24471921953,705602852,34993636769,16224200168,23339083877,10883524712,1998842148,12054812965,6136138024,18193729894,19346454888,0,15,14684410506,46562611880,1358504740,1080243556,8367949158,1768925284,4572227877,366344486,2690664744,16533858661,13109819750,19238201704,11682494886,73516001768,52362496552,0,17,7922259304,5442967652,56341866597,18940360806,5466515748,29171132709,22611077414,34869569832,61259188581,55443884390,13330791,146006067560,22384314790,82916403624,28887292391,121382509032,113079257640,0,18,8226681612,3929305873,39080740,2664977189,14188405544,4224013406,12507841633,2829317221,6199948773,404711524,12416284774,13852764264,3445618981,2800658726,12886972774,6848010600,9646184870,26095933864,0,17,9008612004,29415998118,3086242897,203707492,27969905765,19855885416,1922557204,8890463525,18493310248,3248420964,51300644,6004783398,10360101221,12537067878,61206292840,13145483686,22118308264,0,9,1624007460,8826881128,2102274340,565139749,7117519142,4415195432,3654830440,5926689190,496474536,0,19,2749305505,2342716172,402637905,4742476894,35055834213,18377499752,2282579108,20049986856,4210132392,5040928865,6219184228,819984676,5937785126,4532519,2066561320,4401256805,11963644262,39422757224,9295620518,0,15,2297631521,4640834344,916407572,6810236264,2807600552,528988068,1601439653,6090045540,191998053,22621010024,1080281380,3885377829,11019467048,9404795240,1032563110,0,22,71192612,7476310824,8044037473,235742564,1563207013,18034906472,4766959080,10523560033,21186738276,41989621861,1836992614,5881653540,30458218789,15099103526,32662821160,51108587877,9300531558,86932035944,14554507686,22258858407,11520723431,55573633512,0]
private theorem ok_11 : checkLeafNats false 21658 G_27 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,132546,2,126471765368129908169772,91115619686398780556361,20,6144001,7,555072,576007,1024013,64020,192022,576037,192041,6144018,7,555072,576007,1024017,64020,192022,576037,192041,460836,7,40256,192024,64036,102437,12841,12842,38443,23552090,7,300864,512017,2368020,1984036,3456038,128041,2688043,4608108,7,88768,1024014,768024,320037,384038,832042,576043,2528009,7,38976,528013,384022,64036,176041,192042,208043,230473,5,2496,64013,25638,25642,25643,2288050,7,72512,56007,184017,8036,536037,424041,152043,131,2,71,98,6405,7,135,653,1622,536,228,1317,490,3328014,6,7872,1024022,128036,192037,192042,576043,206,1,97,55334,7,832,12807,11800,1572,12837,1065,7723,1664044,7,30912,64022,832024,320036,64037,64042,192043,3584022,7,192,384007,384017,320022,320036,832037,320043,2208026,7,38592,176017,128020,192022,192036,144041,240043,345652,7,8384,19224,25636,121637,51241,51242,38443,9024081,7,36288,1312013,832020,1824023,672036,1248037,768038,998448,7,109376,153623,64036,179237,166441,12842,38443,1280033,7,34496,64007,192013,288024,32036,224037,160041,21,1805378022,5215850984,167457637,197690219,704533797,2799887659,4650239397,7875143081,12835489194,3665520043,1632208344,274564632,13004084778,10811742309,3271706729,7874898026,7628761195,1388173669,3507915114,5669493418,38578859,0,42,294913152,7,88768,1024014,768024,320037,384038,832042,576043,6,91812231,882737752,291646117,82262313,655401706,25272299,1507330304,7,300864,512017,2368020,1984036,3456038,128041,2688043,4,213437841,161760407,135507177,174744426,294912065,7,88768,1024014,768024,320037,384038,832042,576043,7,58964608,150949206,547950872,296598625,364920101,700102250,123331883,1507328066,7,300864,512017,2368020,1984036,3456038,128041,2688043,7,6461760,208699153,241737492,238853718,880059032,295336289,133501737,14746754,5,2496,64013,25638,25642,25643,3,234238605,41465765,271165738,393218307,7,555072,576007,1024013,64020,192022,576037,192041,4,200291277,349480280,26045541,112715879,29491267,7,40256,192024,64036,102437,12841,12842,38443,7,122650944,52069645,172172180,94382295,137609508,359966629,193300649,393216068,7,555072,576007,1024017,64020,192022,576037,192041,7,125748352,6404881,237622932,78607895,307662629,197695017,163908906,78643333,7,27968,358423,51224,243237,25638,192042,89643,7,140732480,9342477,219694609,35331670,328669400,189298913,50760997,81920259,7,34496,64007,192013,288024,32036,224037,160041,2,90088214,25287074,22118534,7,8384,19224,25636,121637,51241,51242,38443,7,23666432,221298893,356166607,216963478,588585496,274780580,155199525,154829061,7,57152,144017,60834,553637,406438,339241,92843,7,129566720,430194710,331154392,105584036,279303717,23538153,54049515,146432262,7,72512,56007,184017,8036,536037,424041,152043,7,110080256,371105415,269356365,158289620,360205848,401534501,110795179,14745863,5,2496,64013,25638,25642,25643,6,56185613,12722196,639393751,69114214,131880809,61081962,78643720,7,27968,358423,51224,243237,25638,192042,89643,3,23011543,314633253,13715305,1507330057,7,300864,512017,2368020,1984036,3456038,128041,2688043,5,382295232,1515540631,359502628,536645157,357659243,294913032,7,88768,1024014,768024,320037,384038,832042,576043,7,335349888,269510289,600089364,486931799,173280485,366141478,165583849,27444234,7,7488,80013,92823,102424,44837,25638,9641,7,15584128,445253127,194685969,343698260,915789528,382608869,301227,5122059,6,1152,8013,8020,8036,16037,8041,5,42345671,350842917,78282985,145671530,399472043,14746636,5,2496,64013,25638,25642,25643,7,179174784,162943757,216418900,222983510,20950308,286255269,310583849,154829321,7,57152,144017,60834,553637,406438,339241,92843,6,279662359,95694744,17292773,30630822,38219689,41335211,1638474,2,2752,12823,7,30569984,26400525,143598040,91882337,153618469,36256102,58872938,577536141,7,36288,1312013,832020,1824023,672036,1248037,768038,2,19453464,101806822,146436617,7,72512,56007,184017,8036,536037,424041,152043,5,32559255,142905304,409292453,26831977,173573162,393223178,7,555072,576007,1024013,64020,192022,576037,192041,5,185716881,165493655,174797542,109979049,615075626,28672137,7,19648,30423,1624,70438,46441,64042,14443,6,838718599,1408978584,423337509,31633193,314129770,85470187,577538058,7,36288,1312013,832020,1824023,672036,1248037,768038,7,47215296,570928775,226189261,236212625,502866904,579030693,259070251,28672264,7,19648,30423,1624,70438,46441,64042,14443,6,141781063,1182576335,81840148,67663190,349758949,23993515,9220,2,71,98,4,127547271,306379467,83531608,144229605,14747662,5,2496,64013,25638,25642,25643,7,224445440,244776397,101725460,813943127,13116001,117078820,211423337,22123016,7,8384,19224,25636,121637,51241,51242,38443,2,239706193,91048809,27443471,7,7488,80013,92823,102424,44837,25638,9641,1,204526680,81921035,7,34496,64007,192013,288024,32036,224037,160041,5,665688839,270226831,332562277,251018858,544403307,229378054,7,192,384007,384017,320022,320036,832037,320043,7,13086080,404355399,383074838,142953944,228098405,94784938,131555563,3539974,7,832,12807,11800,1572,12837,1065,7723,2,368361002,377357675,5120132,6,1152,8013,8020,8036,16037,8041,5,273787789,4096406,397676248,75047141,42884650,14745744,5,2496,64013,25638,25642,25643,3,111830743,406691416,161426214,411651,7,135,653,1622,536,228,1317,490,6,148685069,31919383,91683288,113422437,135649830,130605418,212994065,6,7872,1024022,128036,192037,192042,576043,1,373259608,8274,1,97,4,141880422,4559209,51410026,54989803,1507328275,7,300864,512017,2368020,1984036,3456038,128041,2688043,4,308660689,75501716,155375526,30096745,29492358,7,40256,192024,64036,102437,12841,12842,38443,2,34981329,163705957,0,0,10,4489970789,125134309,25101674022,14090110505,21876819498,2263841125,741493098,8708655530,1101757035,6679100074,1,670698496,5,3314766698,37515793957,12778563941,2248493417,15793084778,1,500200129,7,61084969,1454675493,4742997546,4904814949,2195147113,6924466598,286866155,1,379997569,12,2551411819,1756780056,307078693,534743397,7007013286,355146153,7846586794,306530731,430611049,368515690,1060575851,1288702699,1,276993985,9,2952332838,19106715178,2870716777,8530377126,5937129898,3104074155,7931333290,4058122923,35064555,2,832661633,279360064,17,12696797669,2999710185,5272581093,3433718954,6253770153,837969387,9677698584,1681106469,3680101929,9231562854,11524851877,1440975205,3943541097,871971238,984869290,2919287402,5649980075,1,221209985,17,7826022885,18311008745,15894258155,2811306854,6398534744,26158181,9371067498,4629185834,18033616422,10460493353,3445270059,5057202537,4033919338,2267359595,587283049,452536938,629848811,1,1029293697,19,27315696088,1384239978,574100582,2013774953,5690467736,11858691562,3937150488,15647147557,5430335018,8576440677,6202546537,5536029034,10161105318,2813147561,3124537771,1341729258,110910059,1259346602,4962233003,2,533437569,40971648,10,1945736038,2248069993,161588074,13597877227,1949742634,9477896549,2604231017,1194649963,1240209830,1853708970,0,17,2842358232,8678031845,1039610725,2258875241,581182566,1347798123,10974664170,5311591973,42440234,3269957989,5050018154,7744293286,4373576105,1344469418,4815059562,915696299,1903852267,0,15,2305946705,1013531753,1041778150,2902562281,13832054251,2733504038,16613910885,17366038889,4334217579,5765274022,14873278890,2639403625,2342177387,4642646698,681335467,2,64711937,253548736,6,6399861221,9221327205,500771178,8912226667,2645440934,1058470570,1,251963584,21,8052576715,1194717652,5606183786,2209448811,2995467365,2405058021,6385776102,10284398058,1241048614,6290482730,5855951018,1562159461,2649864553,419801450,2500630891,503339433,5681576362,1289820587,3107183081,89332203,6633425578,1,175510080,11,1114202602,2866033515,2280887397,1448473705,1891886377,17349985834,1309645161,4833487270,1409751465,1626700395,3987946154,1,267223488,20,3127640536,3616592357,21590505,11520455397,26719064,4378153835,4519843224,3514582441,5794080170,9069356568,9048659493,17194305066,242305130,7982721381,3261028713,5906573674,872262054,6546827754,1388890731,6461790890,0]
private theorem ok_12 : checkLeafNats false 21658 G_33 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,117915,4,97925785016886288290908,121154001268399648326754,87623907432699043890266,136693741848559041430533,20,6144001,7,555072,576007,1024013,64020,192022,576037,192041,6144018,7,555072,576007,1024017,64020,192022,576037,192041,3840036,6,359488,512007,576021,64024,320037,64041,384090,3,3904,128009,64017,384108,3,3904,128009,64021,6912009,7,91328,832009,896013,1824022,96036,576041,288042,384073,3,3904,128009,64013,1459250,7,36672,64012,179217,76822,153624,268837,230441,131,2,71,98,526597,7,37773,25685,145238,17188,70245,13607,25579,142,2,71,97,206,1,97,63014,7,5191,7756,2769,12502,19608,9445,617,768044,7,6592,51209,140821,153622,76833,38436,76841,150,2,71,104,172826,7,1984,3209,25617,28822,28833,9636,19241,1152017,5,40896,192007,64017,64020,192043,480052,6,9408,32012,32021,48036,96037,48041,7104048,7,783168,992012,32017,384023,288037,864041,768043,195,1,98,22,7444242889,48373465548,35059143117,4896596436,13532643800,2982506987,1539502865,1007293206,9296974625,12928643877,10096092005,6091977816,4064892246,572585317,1581102506,8998925797,2367350315,5769250921,1154808165,270715241,2226145642,2712836778,1,92200960,43,24577152,3,3904,128009,64021,2,368755224,115725738,24578304,3,3904,128009,64017,5,431424145,172721240,29089698,254616294,134929897,24576065,3,3904,128009,64021,7,36374601,225046092,528712021,347271382,197474788,631664743,188450601,24576066,3,3904,128009,64017,7,121700301,625011281,219705109,496555862,126783384,76823461,220538793,24577154,3,3904,128009,64013,2,190213289,275454955,393218307,7,555072,576007,1024013,64020,192022,576037,192041,4,214331158,150911768,49573029,74485035,245760067,6,359488,512007,576021,64024,320037,64041,7,154110272,234241735,14139341,358912721,586243352,124317733,313841067,393216068,7,555072,576007,1024017,64020,192022,576037,192041,7,924702733,932244369,755310933,176855126,26268324,341324261,184518569,442368133,7,117696,1024012,384021,576037,896038,320042,832043,7,57119625,57171853,862409748,888924245,179979158,15938212,228377704,39936259,7,20416,56007,72013,136024,80037,64041,24043,3,18366983,317092566,65406306,30720134,6,9408,32012,32021,48036,96037,48041,7,69270925,622555537,518588117,467166870,417270114,67611305,267061739,81920261,7,28736,8012,136017,136024,248037,208038,136041,7,742691661,771661137,740884053,71371542,114476056,14770849,157539621,93389062,7,36672,64012,179217,76822,153624,268837,230441,7,306165836,456486349,147559957,992846742,653099109,293379945,19786794,24576263,3,3904,128009,64013,7,61908876,160760845,813971474,375847255,285663192,1377897,108062058,442368520,7,117696,1024012,384021,576037,896038,320042,832043,5,88399953,419383333,69548582,131746985,83584747,24578057,3,3904,128009,64017,7,586432013,1979533588,2437792597,851744023,287608164,158485157,146630569,24577032,3,3904,128009,64021,6,48974225,2635025940,2371593941,818107991,100202917,148612009,35021834,7,16768,172824,88034,3237,59238,11241,83243,7,461025543,8444621,394533332,55128405,220389528,129427621,84871019,73730059,5,40896,192007,64017,64020,192043,2,72105676,76490730,24577036,3,3904,128009,64013,6,1168925581,1255239697,1350765909,187931990,70248677,108596265,81920521,7,28736,8012,136017,136024,248037,208038,136041,6,138319308,138275671,445654296,270952165,83560489,92192170,1638474,2,2752,12823,7,231171341,395395601,304380885,39194391,74575576,195743137,114530021,147456141,6,59072,192020,256038,64039,192040,384043,5,22145878,45082200,64839970,47440997,170135467,93393417,7,36672,64012,179217,76822,153624,268837,230441,4,92072085,9785176,328445285,139064426,393223178,7,555072,576007,1024013,64020,192022,576037,192041,6,833114506,120978892,286954520,103901286,38643689,172193066,95232137,7,62272,32009,40012,8021,264038,168041,192042,6,274277959,489085080,339580197,62352361,30958058,49635307,147458058,6,59072,192020,256038,64039,192040,384043,7,4585152,366383243,123036948,318501206,230844568,218779173,105008297,95232264,7,62272,32009,40012,8021,264038,168041,192042,6,501000455,679020687,205427092,296559013,13476329,77335723,9220,2,71,98,6,48928785,67574226,15698964,16977112,42124326,45554793,24578062,3,3904,128009,64013,7,149550601,18339153,1824169364,2137956757,83907863,88861737,126326571,30724616,6,9408,32012,32021,48036,96037,48041,2,428928975,5668841,35021071,7,16768,172824,88034,3237,59238,11241,83243,3,49800216,34764710,196355691,39937035,7,20416,56007,72013,136024,80037,64041,24043,3,339178503,89806092,19065489,10246,2,71,104,6,659772359,244554646,141811224,204812706,52147237,31973483,4031494,7,5191,7756,2769,12502,19608,9445,617,5,358051015,51849425,342613153,65417129,51111338,73728132,5,40896,192007,64017,64020,192043,4,106403798,197435032,6407717,126135595,24576144,3,3904,128009,64021,4,34252309,74629601,166991973,442631914,24576145,3,3904,128009,64013,4,78772877,19051666,155444390,41559723,33703939,7,37773,25685,145238,17188,70245,13607,25579,5,504450776,371843681,84766245,244788266,44771051,8274,1,97,1,112035238,958466067,7,124608,1024012,64021,1344022,2304033,2688036,384041,1,21318315,411656,6,64,1313,676,678,680,682,1,12434001,155655177,7,181696,128017,64020,576022,128024,832033,320041,3,330710232,24971941,42944746,0,0,8,7494894693,7042155,7226304024,9355134506,455137385,2674399339,1540028777,5864126890,2,58927169,637953024,11,298624363,29798565400,7557522981,11428771370,16681670187,145983593,1249355946,4472289637,861841770,4229650854,7195425451,1,222741312,8,1449513432,2469684773,257975851,1776015721,6800472486,2436827562,1444370859,581540459,3,276226625,49059202,165900867,11,14816577048,1936573985,8309708325,16935740970,461076585,4899199339,4358896038,678996393,4973824426,1041062506,1759709931,1,97149443,8,7653131800,17912505894,192955945,4749108778,7130749350,977369513,13499201962,2276698731,2,333171392,373562178,20,20525568485,438387493,5488964459,12780807141,2514826539,1816229289,7039694370,4176737829,942315046,565003817,7333344811,16899598438,7071119466,4193093798,8245307749,2738796905,1808652710,6927485355,2536282794,1773480683,1,94192512,10,18245394892,11265262058,10599003114,294982753,7386297450,1983960619,468932715,1549683049,4043966826,4322822571,2,301390593,634200899,12,4561028202,18964354584,33305097761,2915825189,2819814954,11530663467,1430112358,1199749477,14109251946,6427154854,3176647082,1876708075,3,208052481,422105090,170704451,6,5551408209,6427272742,2294744619,3365820521,3445737830,1300162987,2,185423106,151821251,18,6156562897,1607905750,14922445281,15868289509,493990571,351040273,997823569,59651173,1132446826,1647170923,1579189784,3181741611,2620094821,5850450342,722274729,303274410,2164071018,2224138923,1,206535745,12,8371090539,14082135589,9652172326,3784812073,5180118571,3620341862,2568579178,1624365163,131901611,4371577193,13195717030,12617464234,4,184738753,99144640,433961346,320566083,4,312370022,1315006821,1841961382,396745131,4,145232705,230838784,56724610,160583747,16,11956351461,8860664600,10983613221,126767913,3195331371,2536039512,2297701482,2093286949,884160617,5533423723,3947207017,7373199782,2950404521,9505843626,2155616874,2923420330,2,24992449,189611202,14,3998545,68858964,125498473,1264374891,10084639910,759301545,1520305688,462988838,805189734,659691881,774060395,1511639462,887171755,1821321963,2,394760576,11495682,17,14624047589,7622808235,5419214166,1126385003,12427924888,4378215850,18007975448,27905259045,16694666794,4563396709,8749127786,2276018283,3816307045,10835777898,4579748262,3496020650,989084331,1,318399234]
private theorem ok_13 : checkLeafNats false 21658 G_34 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,200809,8,149356319446949149619261,80723835266267834506789,105057566688847322989593,55994836871681780270215,41354490892951656676427,52000456679954602574950,100167998332303758294261,1789377559672801187230,19,3072001,7,281664,403207,524813,25620,249637,57641,19242,102418,7,9408,13447,16657,1300,8357,1961,682,7680036,7,715584,1008007,32016,1184021,624037,144041,48042,4633690,7,73536,217617,435220,204836,460838,256041,537643,384108,3,3904,128009,64021,6144009,7,78144,1168013,112016,1056022,336036,672041,480043,384073,3,3904,128009,64013,480050,7,13248,24007,64017,32021,72037,72041,24042,4096003,7,52544,768007,384013,192020,320022,256037,576042,133,2,71,103,384014,4,4032,128007,64022,64043,38400078,7,344256,2176013,64020,1728022,768037,192042,8448043,12288038,7,67392,2304007,896017,2368021,960022,768037,1728042,24576044,7,338496,1024016,3520021,4224022,1344036,2688041,1920043,1127830,7,241671,157457,26325,90518,56868,222949,68459,8192026,7,136128,1024017,192020,1408022,448036,896041,640043,80017,6,1152,8013,8020,8036,16037,8041,9024081,7,36288,1312013,832020,1824023,672036,1248037,768038,25712,2,2752,12823,22,518742485,7660593623,6198571492,2227950053,3904254441,5357625835,83538793,1974649816,2577974308,1109197910,2007172202,826684523,1750599013,4230194601,1633056292,879946021,915577131,4624353637,3385420137,226863467,2211035754,579730155,0,40,24577152,3,3904,128009,64021,6,315381902,104329360,149498133,350511895,294558040,220929764,296552704,7,73536,217617,435220,204836,460838,256041,537643,6,168653329,136784212,329260055,68084516,146045094,59998441,24576065,3,3904,128009,64021,7,15699776,89376333,506555797,151357591,119548772,48139749,11463593,296550466,7,73536,217617,435220,204836,460838,256041,537643,7,59219456,313744145,207742228,125918614,374560152,195718121,95409322,24577154,3,3904,128009,64013,5,297671501,545433559,81398308,36572070,129184105,196610307,7,281664,403207,524813,25620,249637,57641,19242,6,173094541,89706648,58648038,58633321,6793706,29975915,491520067,7,715584,1008007,32016,1184021,624037,144041,48042,7,137043904,182050189,785813,228158935,126920484,235919077,98499049,6553668,7,9408,13447,16657,1300,8357,1961,682,7,132502912,107621709,58038100,56512164,314719845,58716518,233165353,48128133,7,10624,16017,72021,152023,56036,104037,64038,7,133333632,195874449,5628821,91702102,312252120,11329769,89301803,20480259,7,8128,16007,32013,32016,48037,48041,16042,4,52547536,296135574,272882981,65609897,61440134,6,15936,64017,128021,96036,192037,96041,7,71269824,459381255,609103051,42060308,56413220,415484197,8569577,105677061,7,38592,139537,52501,299557,276518,195881,65322,7,103905408,4957137,90891349,550959318,54016101,219671144,123212138,30720262,7,13248,24007,64017,32021,72037,72041,24042,7,144870784,468482247,173163533,24622480,234117733,73175337,170406378,24576263,3,3904,128009,64013,6,149149261,27621518,326143511,48439076,73528038,26460839,48128520,7,10624,16017,72021,152023,56036,104037,64038,1,236361765,296552457,7,73536,217617,435220,204836,460838,256041,537643,7,280397760,251691081,55719377,447224405,570084951,182516836,103536167,24577032,3,3904,128009,64021,6,255398720,1260872713,608802705,350394516,541690341,357679785,32769034,5,6976,64013,64016,192023,64042,6,474410887,215479885,294315862,179072152,58790053,81819946,5122059,6,1152,8013,8020,8036,16037,8041,5,228534215,64997717,72022692,18174569,284330283,24577036,3,3904,128009,64013,7,193737024,195887047,41692237,87310548,29349924,190095333,195996777,105677321,7,38592,139537,52501,299557,276518,195881,65322,3,421214167,23531748,84823845,1638474,2,2752,12823,7,44286208,17048589,32305681,291441303,104038693,73693290,70826667,577536141,7,36288,1312013,832020,1824023,672036,1248037,768038,3,38996818,90336230,87212523,30724617,7,13248,24007,64017,32021,72037,72041,24042,3,258812949,270593957,58525673,196615178,7,281664,403207,524813,25620,249637,57641,19242,5,780891031,215159716,400449829,346732521,191608363,103219337,7,53824,51209,12816,76821,153636,345638,192041,6,943119559,141006160,110126549,630245336,438825829,85781099,577538058,7,36288,1312013,832020,1824023,672036,1248037,768038,7,13663872,170441095,118372173,27339285,697134870,131128152,25892197,103219464,7,53824,51209,12816,76821,153636,345638,192041,6,355097671,881491791,182398868,57215268,217410277,12327081,262145028,7,52544,768007,384013,192020,320022,256037,576042,5,98864331,70224788,21292260,176038949,13869097,24578062,3,3904,128009,64013,7,212803264,279595273,290158605,179671125,295984791,6520868,92814441,61444616,6,15936,64017,128021,96036,192037,96041,4,188653393,47859223,260527909,77094185,32768271,5,6976,64013,64016,192023,64042,1,31250533,20481035,7,8128,16007,32013,32016,48037,48041,16042,4,826933959,108812817,106350569,431738859,72181766,7,241671,157457,26325,90518,56868,222949,68459,7,167370119,53008784,98876757,432213078,36648420,25921129,69213099,786433030,7,67392,2304007,896017,2368021,960022,768037,1728042,5,147445063,14659989,134023012,52484713,201667819,5120132,6,1152,8013,8020,8036,16037,8041,7,7147392,179707783,311995021,19013397,299489317,41474921,6024682,24576144,3,3904,128009,64021,1,97632868,10243,2,71,103,3,99889741,187613994,37808491,24578065,4,4032,128007,64022,64043,2,16446825,136783082,24576082,4,4032,128007,64022,64043,1,109525227,0,0,8,480332070,1010686250,897493291,12439071078,7920843113,1772788074,87194217,3710937706,2,547288192,766794369,7,222172645,2460141035,1518340393,2727897449,1079257510,507656811,1390906027,4,38858114,49165123,292486660,925110981,7,21122491863,4605396453,3405620710,2064913956,2421422441,3186264486,1634175403,3,263207362,19403590,217104135,9,1646576747,1318159831,303097317,11380401638,5197838629,454252838,2832435498,2106349929,1399884523,2,508148099,47783364,10,3079292390,5833430507,3671848484,2431060266,1639303529,3791636902,3450538409,878889578,2949016171,5254154987,4,135444611,563336005,657932486,158641543,17,1328497111,8150938089,5109281258,1349165930,2247185449,626885674,2373493848,1965724965,376780134,3471402534,7489833,282691882,6265125221,8153975145,311081322,2626591147,1087232619,3,168943618,67134915,199599815,15,2691146666,11075036132,1874662485,451097771,1622345065,90105303,4707845605,4727617066,128674085,6275930470,985086313,423135849,396089963,1071905451,55618283,3,228779522,6927363,934545799,11,213316069,1687213413,110028137,1470760407,3479000612,5767624997,10024679781,4820220265,9729890726,1935215019,1051511403,5,239148354,85033987,38006532,100010949,33539654,7,1198359977,5735216612,3021702635,754116902,2065242409,973015338,732887659,4,217979842,555000001,339840068,93507525,18,469696553,4305400298,5389214437,2683564905,2906961189,2121229609,459171178,18470290903,6078294309,1655732521,416454954,22199351653,15480002921,8391240105,2895907243,2016680553,2307898027,636103403,1,49170627,11,1058862053,5850199,7557379543,1726363942,3472963882,2501335397,4032493929,15867128170,3980474790,4630329771,1771457130,6,44318658,177810433,179866692,43512837,428827270,239489927,5,2224063979,902944292,927271210,1509099877,961952107,5,50391362,93837632,245924993,237398532,786180549,15,7220531661,6916448745,12209275370,2876613349,1954251621,282813289,27460326871,2264716836,797709865,2244900395,11944413541,16352581993,6517877098,1777306217,508938922,3,44916160,280925697,112674438,14,44429801,577000535,2409329769,2809693290,340596005,829760809,3709527530,1900386597,318691685,179763558,2573035946,1287158377,1029876330,633358955,1,265172545,14,832877029,1297691497,298701675,11840205719,2557346857,1507992932,1124783529,7001232868,1861805547,7154550309,2292803113,546126116,474827109,1539078763,0]
private theorem ok_14 : checkLeafNats false 21658 G_35 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,268826,8,112019349593996412566543,52148029664973116159024,149374510608214334835868,73508929589138175816906,145860968038889445966973,27553217596275812936771,24611991401372835384351,101559125543170691718287,18,19200001,7,1832256,2176013,64020,1728022,768037,192042,1152043,9344018,7,869184,1152007,64012,1600017,512037,128042,192043,28032036,7,2613312,3456007,320012,4544021,1536037,384042,576043,384090,3,3904,128009,64017,384108,3,3904,128009,64021,576009,7,6016,80009,72013,8016,144022,24036,48041,384073,3,3904,128009,64013,39552050,7,1156032,192007,6976012,1792017,1728041,3648042,4608043,12800003,7,186304,384013,576020,2752022,512037,1728042,768043,133,2,71,103,142,2,71,97,206,1,97,12288038,7,107712,2304007,896012,1472021,960022,768037,1728042,768044,7,6592,51209,140821,153622,76833,38436,76841,150,2,71,104,172826,7,1984,3209,25617,28822,28833,9636,19241,17664017,7,494912,256013,1664020,1280036,1216037,64038,1856043,18688052,7,356928,2816012,1344021,128023,1344036,1280037,1920043,23,3408211975,713105445,1642181068,3086102997,773312982,2382123498,6210859499,1532564246,3064955681,368853802,586806117,1279022117,2590045290,74900833,2999928164,5835253096,8583157221,348591652,355731557,5683771497,543914341,4163123562,2683210346,0,40,24577152,3,3904,128009,64021,4,337781781,243272932,69101030,1711979,24578304,3,3904,128009,64017,4,372089553,90905702,213848169,126555434,24576065,3,3904,128009,64021,7,6689664,466381065,119182028,400427413,97653207,155447332,52467816,24576066,3,3904,128009,64017,7,56373888,272044233,302305868,287880852,117447126,51344489,84040234,24577154,3,3904,128009,64013,5,213850505,226736269,9216721,125642455,106198377,1794048067,7,2613312,3456007,320012,4544021,1536037,384042,576043,7,148027520,100329351,214850957,21603856,8586340,380166181,231704169,598016068,7,869184,1152007,64012,1600017,512037,128042,192043,7,172373056,187546887,38251277,117917076,18573604,163840613,124420971,192512133,7,45376,64012,224021,608023,224036,416037,256038,7,336725004,490603216,506719572,105353623,205348065,1439716,79622569,1114112259,7,649408,1920016,192021,64022,768041,1600042,2048043,6,42485197,134216468,219467798,93434788,38342885,175289063,1196032134,7,356928,2816012,1344021,128023,1344036,1280037,1920043,7,100914496,56465676,193956305,343796822,27720100,304760869,54451883,98304261,5,40896,64012,64017,576023,192042,7,104274944,87285900,24775249,128610518,280795365,56658537,49652202,2531328262,7,1156032,192007,6976012,1792017,1728041,3648042,4608043,7,117683456,95104848,81579157,785066070,35249828,394373157,153206697,24576263,3,3904,128009,64013,7,61409165,53244756,18432343,39620004,269179366,19758121,172286699,192512520,7,45376,64012,224021,608023,224036,416037,256038,4,28534500,329776805,15844390,32037736,24578057,3,3904,128009,64017,7,260114560,304071629,316600400,970040023,165437604,122455141,101730345,24577032,3,3904,128009,64021,7,58002384,2592470164,2142971925,423486103,433342309,366621673,174899690,330957834,7,123968,102413,716816,115237,960038,435242,652843,6,111136849,41718802,24029478,25271913,35229354,16891883,1130498059,7,494912,256013,1664020,1280036,1216037,64038,1856043,2,98647687,246959637,24577036,3,3904,128009,64013,6,221651328,82893265,154129620,152967780,311669285,282746409,98304521,5,40896,64012,64017,576023,192042,4,104216215,129664869,65883241,3736170,1638474,2,2752,12823,7,84577984,56765777,60817173,85975382,14329316,49219877,75793704,28262541,7,4288,44813,33620,40036,65637,84838,30443,2,100009063,24986667,2531332617,7,1156032,192007,6976012,1792017,1728041,3648042,4608043,4,314427413,339572709,58239593,73653035,1228807178,7,1832256,2176013,64020,1728022,768037,192042,1152043,5,106380746,99817365,13758500,64314726,85801577,103219337,7,53824,51209,12816,76821,153636,345638,192041,7,238279815,187435541,87440086,271190040,451250853,228872297,24401962,28264458,7,4288,44813,33620,40036,65637,84838,30443,5,162836758,8317912,242532071,57786090,132978731,103219464,7,53824,51209,12816,76821,153636,345638,192041,6,45936775,212880465,276633572,227522725,384966442,106754731,819201028,7,186304,384013,576020,2752022,512037,1728042,768043,5,109571857,19257830,69729833,23982762,4299883,24578062,3,3904,128009,64013,7,247749120,27848268,344271760,137805079,21104228,99514153,89947051,1196036616,7,356928,2816012,1344021,128023,1344036,1280037,1920043,5,40728975,305595601,37426981,83021034,234505003,330957071,7,123968,102413,716816,115237,960038,435242,652843,3,86886949,45792234,146539,1114113035,7,649408,1920016,192021,64022,768041,1600042,2048043,3,57285900,107613649,37768745,10246,2,71,104,4,215631751,15252246,100910808,196414945,786433030,7,107712,2304007,896012,1472021,960022,768037,1728042,4,304963015,19277974,70860897,40124714,1130496132,7,494912,256013,1664020,1280036,1216037,64038,1856043,6,53429069,138766038,165831640,84589415,67678954,83639531,24576144,3,3904,128009,64021,2,525863630,108518821,24576145,3,3904,128009,64013,3,143222997,105130135,68768932,10243,2,71,103,6,195793166,222312917,159648918,57885720,352445089,73290468,524288075,7,891456,1024012,64021,1152023,192036,384041,896043,1,133747020,184320077,6,239808,320017,128020,288037,384038,96040,2,28939981,19715047,0,0,9,2839396842,304321637,10053403755,3168078117,1321523498,313170278,4015188329,1783892390,563464615,4,386036032,44893697,447105026,429407555,4,1434948965,5089593451,364144939,4896639398,5,86877700,419014272,174979713,115296389,170128198,5,2930784549,503925034,53139814,5748361638,258591467,2,379851524,17832455,8,1701418532,3419563557,6072281194,4422760742,486586665,1148143914,4504492395,6849182118,3,56836352,127184194,176654598,9,2593408548,2286631206,1710803241,20011371,9661946278,5587335593,147204523,527391273,4401253035,5,59420103,221352577,276971842,51072134,240034371,14,14851957221,80765797,4487955621,1988834597,769873259,2264962598,2153716010,281790763,8008382826,1032206699,3549616550,769726891,3984062955,1833466603,4,246409860,43899008,2334402,144258565,12,17067893194,3686846933,2401391205,251044709,7269774436,10539373733,4494292330,8022870113,3627554922,635730217,405190954,1361656166,4,356802500,53464448,40733890,338768197,15,10577490858,328209508,178029670,3285308773,890901867,3698755044,2028668390,1383192088,737199658,3607984235,2677516581,1990310182,2201958757,5543340395,6899906982,2,119839044,422247296,8,1333741028,1161042027,893204774,982509867,487991654,859077030,6752393639,3769362987,5,769944896,59034753,55273157,264974022,221445891,17,6613561814,5633475032,19518861797,118637329,7220143018,1434899541,27456613,185931114,1878873451,2376951210,492168746,886707755,4103288937,1541904490,498038891,5353785701,2883279270,3,155551172,64432007,401598656,14,2313540074,4950152102,2568496216,2426147941,600745067,2985862502,1847798054,2058287465,8386414954,485955947,8562944422,2108787243,1922370218,3366673067,4,331474820,93862663,279252545,109118402,7,5422982629,3251415147,15468837,1013696869,3359070630,659270314,923556523,2,991499521,26053958,16,4697678294,3145953761,10323517925,8768451050,3374650149,2753836117,6201189464,832320613,1763169638,139711914,8108422689,3823634793,3452860778,2828769702,1665063594,2610027179,3,76038087,117702977,423061506,10,1765786090,1099465833,171336810,210871403,4002522282,491874597,671873322,4654434726,1831963242,1210960555,3,73127815,218310273,529287875,11,19232207320,4656763813,1088541733,2552890709,5008291172,305378661,11090253349,1250601067,3690891686,5964548587,268774058,6,203369856,19843137,51375682,102096005,143110406,79529347]
private theorem ok_15 : checkLeafNats false 21658 G_36 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,215757,8,121500969705504913609822,34605243787984719928336,30204013693165537389680,51166892426614593672274,1831548263755841483800,42588008103018547498514,83279823952931394208820,96263319116999529907356,18,128001,2,11968,64011,128018,2,11968,64015,1792036,7,138432,320007,256012,256016,64023,64024,128037,3379290,7,53568,332817,217620,268833,422438,38441,307242,704108,7,2752,72012,120016,56033,88038,8041,64042,307209,7,6336,19207,51213,12820,19222,19224,38442,2112073,7,26112,488013,8016,168033,264038,24041,192042,256050,5,5696,64007,128015,64023,64024,131,2,71,98,327685,7,25287,26317,17744,57942,15908,51941,5609,142,2,71,97,206,1,97,672038,7,576,72007,80012,32017,120022,216024,96037,256044,7,3392,16007,32012,32016,16022,16024,32042,434198,7,81863,33868,49105,41302,15908,55269,22249,307226,7,6336,19207,51217,12820,19222,19224,38442,883217,7,8256,288007,108813,89620,211223,57636,96037,2944052,7,32832,960007,320012,192016,704023,192036,320037,18,2390159820,1661227473,11707777496,169124326,587833833,12931912170,19039609573,12995085034,168215633,1326294296,723768618,2921711081,2236499492,3960522281,1118320933,1192565093,2216016233,6514420330,3,66642816,66029377,104485122,38,45057152,7,2752,72012,120016,56033,88038,8041,64042,6,643926167,1157680984,150399268,55441125,169756137,416248810,216271104,7,53568,332817,217620,268833,422438,38441,307242,6,298938449,175753364,112740695,8249316,194835430,261728106,45056065,7,2752,72012,120016,56033,88038,8041,64042,7,55159040,217575248,416492695,243128609,149139364,75480933,112247402,216268866,7,53568,332817,217620,268833,422438,38441,307242,7,22399040,552815179,155901069,692077457,91450519,796744344,149416357,135169154,7,26112,488013,8016,168033,264038,24041,192042,5,200863821,4596494,360172311,268030680,38350758,114688067,7,138432,320007,256012,256016,64023,64024,128037,7,122957376,664408523,73526735,16930000,217340823,105137188,28625701,8192068,2,11968,64015,7,102823808,494591367,190434123,148805012,484992087,262093400,82533733,385024133,7,41024,576012,448016,1216023,448036,832037,512038,7,93266240,172390541,289130897,191688150,24835492,264046693,27594153,16384259,5,5696,64007,128011,64023,64024,7,50642496,79887116,160218447,47670486,16480088,124229989,20288553,188416134,7,32832,960007,320012,192016,704023,192036,320037,7,16279680,1393315659,404047564,157150928,250823830,75460632,156880869,88064261,7,23232,224017,416023,336024,80034,80037,16038,7,109912960,169799820,127826064,160246422,296024664,28445793,17582826,16384262,5,5696,64007,128015,64023,64024,7,116797888,723637195,264857873,317320918,186143256,413069797,30310441,135168263,7,26112,488013,8016,168033,264038,24041,192042,5,74932871,210735885,978196375,118553444,104181546,385024520,7,41024,576012,448016,1216023,448036,832037,512038,2,239913623,9740709,216270857,7,53568,332817,217620,268833,422438,38441,307242,7,212631104,415551308,1412604366,17879441,666675415,1022758488,405184356,45057032,7,2752,72012,120016,56033,88038,8041,64042,4,311165504,399010577,51556180,175275607,65537034,7,17088,176013,304023,256024,48034,64037,16038,7,5502464,125858055,85339341,40104340,167427543,163932824,33584426,56526859,7,8256,288007,108813,89620,211223,57636,96037,2,6686168,67423397,135169036,7,26112,488013,8016,168033,264038,24041,192042,7,152885824,375633095,716534603,212064657,147650772,73561174,151394648,88064521,7,23232,224017,416023,336024,80034,80037,16038,2,108155271,141505367,1638474,2,2752,12823,7,73976384,18139467,52798476,1817617,105314583,1192216,173021413,577536141,7,36288,1312013,832020,1824023,672036,1248037,768038,3,64021261,363454098,32289510,16388617,5,5696,64007,128015,64023,64024,4,86737495,200160600,436997925,188490602,8199178,2,11968,64011,5,248303879,161825932,145701975,107737445,179540394,933888137,7,510912,320013,512020,5568023,768024,960038,2496042,6,874182791,112324299,353436567,891119128,121080484,520666853,577538058,7,36288,1312013,832020,1824023,672036,1248037,768038,7,6773440,3575565,96499988,40840663,60689944,176626529,26614313,933888264,7,510912,320013,512020,5568023,768024,960038,2496042,6,683087623,431577999,274756116,425034967,13176228,466880357,9220,2,71,98,4,215959303,330604235,131825701,130957801,135170062,7,26112,488013,8016,168033,264038,24041,192042,7,201996416,141568523,276618957,48067988,448986519,647599256,327238052,188420616,7,32832,960007,320012,192016,704023,192036,320037,2,632259215,40009367,65536271,7,17088,176013,304023,256024,48034,64037,16038,5,146223309,25219735,244563736,7591142,11526121,16385035,5,5696,64007,128011,64023,64024,3,254328145,384853784,50460138,27789318,7,81863,33868,49105,41302,15908,55269,22249,7,22462080,107027975,116202572,315990552,253762849,17828004,166304490,43009030,7,576,72007,80012,32017,120022,216024,96037,5,199764743,11510988,46460056,81114665,162936810,56524932,7,8256,288007,108813,89620,211223,57636,96037,7,60543296,47387399,9539788,23013584,252912022,27054948,158173669,45056144,7,2752,72012,120016,56033,88038,8041,64042,3,57150180,327817701,102806313,135168145,7,26112,488013,8016,168033,264038,24041,192042,1,97129770,20973571,7,25287,26317,17744,57942,15908,51941,5609,5,85197831,7356685,149801428,443758616,77165801,0,0,8,2118493655,11078141400,2042693098,9086998058,12949662054,324364650,683944361,1645148778,6,121861440,95495105,1035395,130983810,143390596,759219141,6,636400105,1137701354,22250386903,1131284010,2148309285,1451153830,5,120649734,31543360,319762497,107340866,560901252,10,464179991,3053655127,35279771095,6657689066,238687780,3598468649,934745642,1137949094,3557820841,95185322,5,49423814,63503107,94622786,224707911,285196357,8,1399588326,3337950756,4275222057,1051579946,1605998954,5544855974,614422954,2615581290,3,217017222,15979908,662804551,10,3716511191,9256035800,16036894182,2694141478,3702982185,12511667754,9374837098,1957357993,1515641449,2792827498,3,100764995,83718020,1295895751,15,900116965,7469614058,14222120023,10195227736,3892282469,2084668521,2971067498,29857065,854144298,5786117591,11757577752,4513080870,1601890729,3864705450,174340713,3,78312454,122557895,159143749,18,26908951014,61043417578,2065580774,2944721642,5641037,4511576937,4545426470,570057816,742995241,9518630186,1617090007,9413432856,5252613673,12878542378,2030516518,18345048426,3808541097,7419390570,3,139008518,179706119,925378629,13,39547978200,30102364645,14012294103,1509590122,677516585,1526789591,1093051928,9801115177,423994922,303581477,12799240549,5578303910,236820905,2,97764486,117448001,7,306344791,12137104856,14322980329,1461110308,6546134569,11999962666,7033497962,5,50707462,413750913,323975682,61166852,528750405,15,17492816331,1336230352,10886398424,38469898725,690832209,15549502423,1756402660,2248279142,749577321,8011867434,275154391,4355651032,3658339813,7786895717,937052778,2,33030592,4866819,10,3927355857,4462141908,4334745047,21807674840,5393507813,11507832361,3796277673,5962983850,6338734698,1635535530,4,28478848,53868482,45328004,713322245,6,6992683863,15001466328,3276150249,2021439012,358295082,3988306282,3,377368195,276011268,433824133,22,470204440,9722479052,13641175525,2106458896,8464548696,17422345066,12585571242,3781497894,652026985,1595327768,3615581655,7007946200,681375204,7262352869,5115561450,938575397,4790347305,13225982058,1556818345,7927277994,1425873514,2242607786,1,4280453,10,219931689,1653027927,1941399014,4379117094,78128681,3360388650,3928652198,4736436650,1949452905,2644462186,4,4886272,2724417,50928514,74232196,9,16857154008,212399210,2076448215,445228516,7581427177,3532360042,1547475366,3061828202,834489002,3,76547840,81742596,103236679]
private theorem ok_16 : checkLeafNats false 21658 G_37 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,8926,224027,6,98588793536700031456379,13171389287670376209429,71352898657464407925834,77368886817780138871891,1823947861168842908742,105565552506870983345286,17,384001,6,35648,76807,64013,12823,12837,12842,384018,6,35648,76807,64017,12823,12837,12842,1792036,6,166848,320007,256021,64023,64024,128037,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,384073,3,3904,128009,64013,768050,7,16576,345607,128017,217623,192024,25637,25642,512003,6,4032,96007,64020,96022,96024,64042,327685,7,25287,26317,17744,57942,15908,51941,5609,1536014,6,1984,384007,320009,64021,384022,192043,384078,5,192,96009,32013,32016,96043,1296038,7,23808,336007,56017,40021,408024,168037,120043,17024022,7,192832,2944007,1344017,640022,960036,2752037,1600043,384026,4,3904,192007,128009,64017,736052,7,12096,240007,32017,80021,176023,48036,80037,20,1653428693,33866813911,8608223704,9311502821,246927849,4505461227,1875411813,936461418,251204715,616359274,11197343209,15991231978,6343681572,10414519850,985270564,2146605349,538577193,1848351081,2149370539,750922475,2,93095872,25493185,37,24577152,3,3904,128009,64021,5,189452565,627668119,1090986008,341785252,15308395,24578304,3,3904,128009,64017,5,203799505,183489876,482484311,83746918,851754,24576065,3,3904,128009,64021,7,42450112,60413773,242357973,181226774,180405796,87355301,223183209,24576066,3,3904,128009,64017,7,49844864,509443655,127699209,225818001,297565012,481500056,120081515,24577154,3,3904,128009,64013,6,734270855,30570637,151505431,991630936,303966948,124328746,114688067,6,166848,320007,256021,64023,64024,128037,7,102705088,478571207,94042256,77694484,364661911,122553572,165893290,24576068,6,35648,76807,64017,12823,12837,12842,7,76934464,363126215,98058065,145242900,506723927,885059032,273017828,394035269,7,542144,864017,134436,153637,755238,83241,454442,4,318512647,485924,1691881,260606442,48128134,7,10624,16017,72021,152023,56036,104037,64038,7,82516928,87413703,112976525,373491537,334584470,328243352,442209189,393216259,7,136896,2880007,896013,128016,1728023,1344024,384042,7,76869184,180061193,322829709,17457617,664829912,44596900,106064043,47104135,7,12096,240007,32017,80021,176023,48036,80037,7,67985088,75941511,281697101,18487060,322839766,200583716,342863333,466944262,7,153792,1184017,160021,2016023,1536024,96038,480042,7,93954816,203681225,82631953,66293460,989330008,417984676,89907179,49152263,7,16576,345607,128017,217623,192024,25637,25642,7,60834176,444207175,112232461,412391764,283727958,1142397464,816382885,24576264,3,3904,128009,64013,7,299207049,2181901,170768980,312421719,186644132,74574566,67305130,48128521,7,10624,16017,72021,152023,56036,104037,64038,1,297904426,24578058,3,3904,128009,64017,7,273031552,785563721,11356561,400397717,1053298519,692605336,229875812,24577033,3,3904,128009,64021,7,189324416,742505417,558663889,601826516,960332759,1593733656,263648548,2491403,7,832,5645,1040,10775,8216,550,2602,5,676406343,213483223,243018264,100274598,129744043,216270860,7,54336,1152007,332813,217620,691223,345636,384042,3,465211671,30388452,230356139,24577037,3,3904,128009,64013,6,105606272,152806861,582130132,575620951,455082392,154158309,1638475,2,2752,12823,7,64836928,149317319,24546384,131918739,96756692,131479768,250226725,141312133,7,28608,248013,104020,360023,264036,168038,312042,4,55842061,358418770,29425124,143337,49156618,7,16576,345607,128017,217623,192024,25637,25642,5,27692423,603338775,340338456,375687333,2761322,24583179,6,35648,76807,64013,12823,12837,12842,4,667787207,302625943,114318116,255757478,73728138,7,6208,320009,128017,64020,384023,576024,192036,6,749977607,312605395,748764952,127628644,326653669,36601513,141314059,7,28608,248013,104020,360023,264036,168038,312042,4,448221703,590160457,191499544,65972459,73728265,7,6208,320009,128017,64020,384023,576024,192036,7,11757824,881521223,330923665,105587924,108201367,144105956,305625829,32769028,6,4032,96007,64020,96022,96024,64042,6,296510599,71654989,21838036,15714980,200435753,155343274,24578062,3,3904,128009,64013,7,146851648,69090759,514341453,215603029,591296663,140208228,104718954,47108617,7,12096,240007,32017,80021,176023,48036,80037,5,227081927,83113745,743907607,76115626,131908011,2490639,7,832,5645,1040,10775,8216,550,2602,3,23379221,14873636,107355689,393217036,7,136896,2880007,896013,128016,1728023,1344024,384042,3,541520327,28095575,165601323,1089538055,7,192832,2944007,1344017,640022,960036,2752037,1600043,5,1560265223,718476617,357562968,353330598,163276331,82945031,7,23808,336007,56017,40021,408024,168037,120043,6,174407239,485539977,147148312,237736420,69052390,287155435,216268932,7,54336,1152007,332813,217620,691223,345636,384042,7,57794624,394920077,121480464,9116823,92414309,4246122,377111979,24576144,3,3904,128009,64013,2,106518740,268053158,20973571,7,25287,26317,17744,57942,15908,51941,5609,5,595159495,42857744,18340184,16220329,303637034,0,0,4,3289474537,1034008043,1765860900,87836970,3,339048064,188135234,73264321,7,8025654743,5647369770,2093336869,1092774185,365639978,1498245542,193632873,6,62574211,206848,852449028,12491845,128122818,183786689,8,19790898647,5111907800,10706429414,9261897195,3666318884,1173968426,1519823531,725707499,3,208937732,122529797,376163842,9,6520177130,3601434084,14843504102,4286096873,3714586148,9003038249,284165675,261720362,611518891,1,1120550277,5,20967323096,19570161126,893957611,6378936747,51444459,2,195380736,901494533,19,10855825872,3033178580,5591417303,29893243365,512631396,21505053610,1390232663,801264740,1901315364,1163142506,43100304855,17748686315,140330532,1658365483,1940203818,2606143787,6147447147,5733165674,1384057515,0,18,1173897687,5603492324,29404041702,7484498765,3585266520,6854517798,635565156,11226776745,4641150232,3884127703,4267840996,17029531160,1347819050,201517348,4961159462,151279915,578664873,14782966186,1,413657029,15,9277170148,4669616617,5526012394,227591396,1068672362,7071237604,13654025702,2244191723,12846786084,2436871722,2883500325,1065060709,2040940966,1756166571,16300779,4,268800195,432777220,12883845,493325890,9,20229325290,35018420715,1402438763,1352001001,2701719018,1601373732,1383676586,7752538795,3308825323,3,74198464,86691460,94127042,19,246423595,18678567373,2211058133,35625107926,12521509348,37995700709,3233854059,9161577643,3745416554,3847824811,11688736228,12084659685,5030606372,1163073066,15305594411,5911890219,4063058282,227314027,484756074,3,34137156,77515461,248949121,14,51000807914,2100445675,4481979498,2362356843,506037419,414790954,940426539,21440611799,5746402776,1921816038,5421000171,2216011306,162249003,4562766506,2,120470464,230260804,6,2532581866,5247989225,2918098468,662214954,6240868715,2485693163,3,168703872,443317444,99789634,21,6754169297,31131800020,81129656792,74000896485,1028301291,3321590615,6057157655,10271102058,4854891812,19584293,524764459,13481379287,2336044504,39751615978,8738571813,9827448362,145999403,1201678628,2701064874,12329544363,2685512427,0,10,2090418641,8668541399,4620706276,6246031850,6420436055,3195376811,4347295210,2170783211,1544680996,3177073067,2,178378880,94745153,11,39215170008,10476392937,297902570,9564992343,2026660759,1678579172,1570059753,10026919466,2637604395,855193893,935934250,2,11088768,341492801]
private theorem ok_17 : checkLeafNats false 21658 G_39 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,142966,4,90411469031671804988443,59941433446173532861461,40693073101954599568405,126157661191572383909014,20,66561,7,6336,7687,7693,5142,2602,2603,2604,268818,6,25536,48007,3212,41617,9642,9644,358436,5,33856,64007,64021,12842,12844,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384044,4,3904,192007,128009,64021,1536009,6,12608,384007,448009,64020,384022,192043,384073,3,3904,128009,64013,80050,7,1536,16007,8012,16017,24024,8043,8044,512003,6,4032,96007,64020,96022,96024,64042,1464325,7,6208,81941,558102,33316,110121,166443,202284,142,2,71,97,206,1,97,1536038,7,2112,288007,256012,64021,288022,288024,192042,376982,7,37191,45836,25425,86486,12644,19241,55276,384026,4,3904,192007,128009,64017,7872017,7,217536,1152007,352013,640020,480036,480043,1056044,2624052,7,55872,384007,320012,224021,160036,160043,352044,27648116,7,595776,128012,3776021,384023,2112036,3840038,4992044,96010,6,6208,24007,32009,16017,24022,24024,22,8166203399,1620144169,14438076873,23900621,10360287701,112849380,2660889068,2924114729,619365162,1727435564,1746375788,1966986601,7002723756,231061036,764356905,116115754,93260075,3464464809,2580306539,2997381804,1206545131,3494996716,1,126249984,42,24577152,3,3904,128009,64021,2,391877208,86849124,24578304,3,3904,128009,64017,5,248789959,665354385,7307348,209778219,149539180,24576065,3,3904,128009,64021,7,343778121,340972236,321286413,472401813,292261860,91873321,74966635,24576066,3,3904,128009,64017,7,14301952,497655881,27653581,498896081,381291158,860518552,66866148,24577154,3,3904,128009,64013,2,202082520,302722923,22937667,5,33856,64007,64021,12842,12844,7,166312256,560575367,3942925,17617361,35812324,265457642,56222635,17203268,6,25536,48007,3212,41617,9642,9644,7,150122496,268439111,146564108,170596500,143101912,105792234,99462123,83558469,7,118848,166417,12820,153638,38441,38442,76844,4,90496263,183206285,5110802,57176169,1769472134,7,595776,128012,3776021,384023,2112036,3840038,4992044,7,924511692,1132675405,342938449,399207000,29995366,43716073,227696876,68608259,7,41152,256007,24017,232024,80042,152043,8044,7,10430400,60862857,83363597,148011988,380800152,145780001,173909348,167936135,7,55872,384007,320012,224021,160036,160043,352044,7,118577600,983468551,13819084,185164760,125074017,213506985,120066284,933888262,7,321984,320012,2048017,4032023,3072024,192038,960042,7,97941888,74725388,115353109,432436502,251437272,22003881,279003884,5120263,7,1536,16007,8012,16017,24024,8043,8044,7,103681728,633944583,41966228,565451414,83413924,338582122,65015851,24576264,3,3904,128009,64013,7,55297856,176071561,261329,179306132,441455255,86083684,67120937,1769472521,7,595776,128012,3776021,384023,2112036,3840038,4992044,2,15191209,82473708,24578058,3,3904,128009,64017,7,294210432,107130825,471185685,726124631,68304408,174769385,332959531,24577033,3,3904,128009,64021,6,283833792,1126217,529764044,275473617,332032938,419759339,339969035,7,169024,160013,128021,800024,512038,544042,672043,4,196653329,138141522,151515046,86164588,503810060,7,217536,1152007,352013,640020,480036,480043,1056044,2,447049290,90232216,24577037,3,3904,128009,64013,7,170932608,198424977,428680406,184328344,57290145,69764388,140312043,933888522,7,321984,320012,2048017,4032023,3072024,192038,960042,2,42136681,72783724,1638475,2,2752,12823,7,81541952,359991495,117538764,37395665,71094360,83671145,81604906,5685248133,7,1949632,8832020,4288036,9984038,6080041,11456043,10432044,5,106238535,1520909,80726996,14970154,16968043,5124618,7,1536,16007,8012,16017,24024,8043,8044,4,21557511,381777301,81301528,455142252,4267019,7,6336,7687,7693,5142,2602,2603,2604,5,149478730,153282007,783763224,227181604,126742950,6144138,5,128,40009,24012,8017,24043,7,11722816,312074631,101436173,134584209,1332167192,335434916,344500332,5685250059,7,1949632,8832020,4288036,9984038,6080041,11456043,10432044,6,272240007,149083729,1042388,10918820,25188201,130127340,6144265,5,128,40009,24012,8017,24043,7,32021120,376042439,283808209,111153748,214569048,13542699,299068268,32769028,6,4032,96007,64020,96022,96024,64042,4,411800007,4067596,89674345,62752364,24578062,3,3904,128009,64013,7,244720320,354281159,67343948,771972366,94602852,28036585,231438636,167940617,7,55872,384007,320012,224021,160036,160043,352044,4,239832455,82943633,605912,310322988,339968271,7,169024,160013,128021,800024,512038,544042,672043,4,348298055,98699928,223664297,187404395,68609036,7,41152,256007,24017,232024,80042,152043,8044,2,289653511,1001233,24127495,7,37191,45836,25425,86486,12644,19241,55276,4,208552839,229792585,14081752,11302244,98305031,7,2112,288007,256012,64021,288022,288024,192042,4,630709639,144796041,12087640,216139809,503808132,7,217536,1152007,352013,640020,480036,480043,1056044,7,6254912,426177543,81653781,145743849,51577258,144671211,32199788,24576144,3,3904,128009,64021,5,15496519,159581973,68161892,136839337,108645547,24576145,3,3904,128009,64013,2,84131878,12247145,93718531,7,6208,81941,558102,33316,110121,166443,202284,4,291793159,9184268,97046485,132171177,32768530,6,4032,96007,64020,96022,96024,64042,1,17520664,1769472083,7,595776,128012,3776021,384023,2112036,3840038,4992044,2,25513449,58649964,147463177,6,141376,512009,128012,192021,768022,192036,2,12879121,39779884,0,0,8,1644782033,13343167596,8263071064,6158226980,3019352358,4021692841,4428609963,5730913068,2,324858625,389120448,11,12227519832,9637234028,11238213144,10992834089,26339804715,1159812652,505674026,1813928358,1045969513,3876436587,300755756,2,122611200,53713538,5,6249120216,6112756204,1739773414,4555438502,350513579,3,375902851,231523457,126105602,13,1950831083,286822892,27983398424,13581620772,6259099177,3758508326,77969706,848541996,6443403686,1461078635,537524971,3362650860,197016364,3,104291907,327053184,120574786,7,5407855081,1839273508,297952806,10217346603,776984676,4608203174,769088236,2,496544067,54899713,19,14032441833,31880974826,5708829163,23085056492,307823704,875730025,7818347628,6638572824,4753454377,101340652,4898133542,16281421354,2362915114,119003436,18483366316,1064188521,8313829994,4869282475,4749617900,1,230359554,14,966074837,4972945892,1844486764,7667172201,12317705304,8671974500,2619655337,1181021355,670418468,2473900330,951728555,2878528105,2219362923,1612819179,2,183325379,312871426,14,31944761816,17266991593,13310902764,2318931307,928593260,9685513752,7971325481,1185928748,10851658150,4368964201,5591272043,75782891,2081807084,9302690604,3,200636931,49822529,144565442,4,5331902929,2482524652,799492394,1308539179,3,197010945,80167232,21489794,18,3579658700,2554249685,6342296024,15844467177,19663290860,1913271057,932926545,1387738209,2903151721,7110325612,920192489,1175717400,256214569,3079493162,2079070508,4571187820,6928730860,1324452652,2,99858371,146742402,13,27424190929,12644688362,156496977,10572293228,4414874793,2516129068,964027736,4650149222,1695548952,15772587564,3002890534,10371361190,5126789804,3,355358275,3187521,165346690,6,2681557484,1543538212,4436502060,547760555,675015276,2353662764,2,227830016,301104578,16,24849043921,12975100372,19342012905,10922275306,641950805,6915392600,8047617129,8821777516,6931080361,10063492268,8405558828,5708150889,380500260,2853161,187959724,421231209,1,32592065,11,769450473,14815722,5414482412,1117725355,388813905,14380700844,2309036326,11336550822,2849532331,398715497,5732395756,2,161977985,269655424,18,14440841688,11361542633,3553726955,236024300,4828005028,525353764,1777304363,2299381077,1334625641,816571755,1242887532,4554610217,2394768939,915577129,592026022,1379035753,255277675,2652539692,2,137700355,44636544]
private theorem ok_18 : checkLeafNats false 21658 G_41 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,133958,4,68104530814004485143659,110607573080273134044311,149379689699227762275393,31704615139637522250866,18,14336001,7,1398464,3776007,704020,896041,1472042,1792043,1216044,3712018,7,339904,640007,64012,640017,128037,128042,64043,1036836,7,95424,153607,25612,140821,38424,76837,19243,23424090,7,374208,3392017,512020,768036,3072038,384041,2688044,44416108,7,756928,6976021,1280036,5632038,1152041,768043,5504044,5248044,7,109248,832007,256012,704021,128036,128043,768044,6092809,7,152384,1382407,512020,12836,371241,755243,1190444,10400073,7,204736,856020,976038,1016041,32042,1544043,2040044,5952050,7,70464,1440007,1024012,1120017,1248024,480042,864043,448003,5,7872,192007,32020,128042,96044,28677,6,576,12807,1048,5673,554,3627,6720014,7,26688,2592007,416012,704017,864024,1056041,1440044,14688078,7,27456,1520012,752017,528038,1968041,1152042,4224044,6720038,7,68928,2592007,896012,224017,2304024,576041,480042,1408022,7,8256,448007,96012,160017,32036,128037,128041,15744026,7,304704,2496007,256012,3136017,384036,384043,2304044,3072017,7,58944,384007,128017,320020,192036,384037,384043,3072052,7,34752,384007,640012,64021,192036,384037,384043,21,2813399047,789725225,8620147148,3591066068,8781169111,2168656356,12542435820,1972810857,890226005,3158730084,3496527209,3040978283,2295399972,3104831785,2699925803,1410562348,1702439269,1194793323,523119017,835099243,2951305836,2,50663872,35114945,39,2842625152,7,756928,6976021,1280036,5632038,1152041,768043,5504044,3,605314453,37074455,146117867,1499138304,7,374208,3392017,512020,768036,3072038,384041,2688044,5,563763089,260447384,101394086,9135147,110773612,2842624065,7,756928,6976021,1280036,5632038,1152041,768043,5504044,7,56219200,247502485,211646743,101009188,55210089,42954027,140460972,1499136066,7,374208,3392017,512020,768036,3072038,384041,2688044,7,78988800,834592015,192145,110588948,75120344,171834987,223439980,665601154,7,204736,856020,976038,1016041,32042,1544043,2040044,3,23220820,98812777,192962220,66355267,7,95424,153607,25612,140821,38424,76837,19243,7,182532992,19792788,59441060,200628325,39146665,156395499,75941420,237568068,7,339904,640007,64012,640017,128037,128042,64043,7,178979648,106717255,55222476,114625745,32056356,143463915,102546604,394035269,7,542144,864017,134436,153637,755238,83241,454442,6,51363015,3129236,33662500,45653097,236162218,44290667,192512134,7,45376,64012,224021,608023,224036,416037,256038,7,310542599,41217809,983529748,843443733,258461656,311219749,58770921,380928259,7,225216,1440007,32012,128017,1248024,480042,864043,5,308156615,109381009,120795352,68283562,13403371,196608135,7,34752,384007,640012,64021,192036,384037,384043,7,81852672,594752135,78195732,73016356,728399333,57371371,654220076,933888262,7,321984,320012,2048017,4032023,3072024,192038,960042,7,137433472,100178193,106374677,44338148,8860838,8045097,159367404,380928263,7,70464,1440007,1024012,1120017,1248024,480042,864043,7,52545216,696160007,373441748,475686296,956194789,49010027,328285612,665600264,7,204736,856020,976038,1016041,32042,1544043,2040044,7,46320064,227349580,45866193,35428440,132726309,223622886,320607915,192512521,7,45376,64012,224021,608023,224036,416037,256038,4,109157975,19023460,32279913,105208106,1499138058,7,374208,3392017,512020,768036,3072038,384041,2688044,7,247211136,220429589,669287639,61067620,238619753,314074667,217897772,2842625033,7,756928,6976021,1280036,5632038,1152041,768043,5504044,7,229240000,269680780,758958676,388886679,32923556,48615973,16166571,44237835,6,24128,128024,64038,12841,64042,102443,6,246944519,215975825,34951128,40376874,141127211,304415660,196610060,7,58944,384007,128017,320020,192036,384037,384043,3,30154325,80463255,20786469,665601037,7,204736,856020,976038,1016041,32042,1544043,2040044,6,189430336,135647303,184325204,131141988,248145451,43117228,933888522,7,321984,320012,2048017,4032023,3072024,192038,960042,2,138840920,154720746,1638475,2,2752,12823,7,70414016,100358599,159469260,96426196,117294296,148951269,39720233,8683520133,7,2559552,9792020,16320036,16512038,2432041,20864042,12928043,3,55930647,72657816,83796779,380932618,7,70464,1440007,1024012,1120017,1248024,480042,864043,3,184702741,20665815,169692453,917511179,7,1398464,3776007,704020,896041,1472042,1792043,1216044,2,246141964,264066647,1241088138,7,300096,3808012,1216017,960036,3360038,4128043,2400044,7,9560384,632691655,423623820,29626389,460799000,409465061,363351595,8683522059,7,2559552,9792020,16320036,16512038,2432041,20864042,12928043,7,27377728,134602311,37861976,29626532,94877225,130838187,173803052,1241088265,7,300096,3808012,1216017,960036,3360038,4128043,2400044,5,765427655,995988239,635309783,92845988,260353514,28673028,5,7872,192007,32020,128042,96044,6,437428807,64122388,191902121,33460778,93108267,147919276,665602062,7,204736,856020,976038,1016041,32042,1544043,2040044,7,263477568,424021194,9536213,36885988,5304617,256388971,46059244,196612617,7,34752,384007,640012,64021,192036,384037,384043,3,235708945,122334423,39369642,44237071,6,24128,128024,64038,12841,64042,102443,4,104062889,73013354,217190507,17552364,380929036,7,225216,1440007,32012,128017,1248024,480042,864043,4,203815559,34812108,30606929,40164631,90114055,7,8256,448007,96012,160017,32036,128037,128041,4,359616519,103221418,15996843,28315948,430081031,7,68928,2592007,896012,224017,2304024,576041,480042,4,303182343,128018065,44327396,72092972,196608132,7,58944,384007,128017,320020,192036,384037,384043,6,114996423,28939285,19963236,68085609,112299243,4308076,2842624144,7,756928,6976021,1280036,5632038,1152041,768043,5504044,3,164814244,150049449,74924012,665600145,7,204736,856020,976038,1016041,32042,1544043,2040044,5,3852928,392406679,44627736,60149993,287594155,1837059,6,576,12807,1048,5673,554,3627,5,486270855,20465553,26374872,302426538,345954348,0,0,8,390522411,288303401,1011239210,3071584681,6798301611,779782764,580152043,7212874476,2,499043842,546403777,5,3820831209,9549432298,704509481,4124391722,2898188710,3,297626882,606319488,240091779,7,20778755543,439641636,717527462,798055020,828222122,202046188,4244646700,3,23639874,161584320,87848579,13,476664298,178877926,9238783467,4166510116,2217174569,1668700458,493963627,3515369894,466803305,735816298,1496476267,1476991659,431098668,2,438679424,30758979,9,4003033578,10480076262,4742936044,4137653796,2421369254,1185135212,4498680490,1495923371,2079652587,3,271101506,98540672,205506561,18,5011419608,3991683557,20462510569,3923882475,125998377,8057202026,4448257508,1365194276,214415653,1472551210,743069995,944548202,186501483,1721862761,5298956906,3827726956,3643808427,869477099,2,61727234,259046208,18,263217641,42950935020,1382216809,9464366232,4697531689,20671194412,3202024806,14844904998,44058093100,16408033644,779180459,1425992297,17249495658,23901207148,3413846698,22276971179,3017865900,14319209196,2,54485312,373538627,14,11901776341,6289052120,3491828201,5903914346,4139484644,2622752297,521770538,7848425829,1418930537,2042558827,8954325414,524647017,657353323,2234890923,2,153515968,11183619,7,5291991530,6189200873,3201173931,1835727276,908995244,1899608811,737499884,3,15563842,145710144,230437763,15,18412401109,3973157336,7031804389,12675469801,8210817515,320758545,136193105,69022808,5018719594,9984648663,3287930340,4758156842,4815128869,5377575274,3105544875,0,10,2925801937,45937689066,1909015530,1721836649,26888521176,9210041834,2033326699,3414932076,7720712874,1489836780,4,147121602,44490240,9365185,25116227,5,2331279850,12724291052,540173860,658646571,991005289,2,368613762,237315843,20,15375909324,10205180367,4771742185,40504562154,13418414890,2070004523,2290795480,3958871145,3606721642,3991180395,963237161,13795517912,14989342181,1585534443,2458818084,4331652650,1459153193,2305444197,3559807596,7229397674,1,59615362,14,3162571236,13802783210,4287038570,1191163236,2917418347,2228749862,60557609,1190029611,4611197350,4167309929,4809841259,465308268,397523626,3249007276,1,123597184,14,11582022104,3487949289,13867069930,1087996395,1596564267,2326893803,618800484,515102057,750982507,1618736682,1927969065,2343672108,1874585963,1771244202,2,53628162,22183681]
private theorem ok_19 : checkLeafNats false 21658 G_42 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,209539,10,82009025846313591139432,81683075467683381541930,2709683602758221143068,109232145129232160603156,101099926946927066793452,66999451121652166659381,67617297489751498081904,60191382460474541501859,106818986179896235050107,85532321585322078801044,19,13248001,7,1265856,1856013,128020,768034,864037,672038,384039,2688018,7,252736,512017,64024,64034,192037,128038,64039,3801636,7,367296,83212,505621,153624,288037,172838,76839,384108,3,3904,128009,64021,384090,3,3904,128009,64017,6400006,7,435904,448017,1664033,192034,1344035,384037,1152038,17664044,7,406592,2560009,2624021,3840033,192036,1920038,1536039,6912009,7,130368,1408013,64020,2304033,192036,384038,768039,384073,3,3904,128009,64013,3456050,6,110784,64012,640017,768024,576037,384039,144003,6,1152,8017,8020,24024,48034,24038,332805,7,1344,51213,12821,51233,12836,51237,38438,2448014,7,14784,32012,104017,96024,1368033,432038,120039,206,1,97,144038,6,1152,8012,8017,24024,48035,24038,2496022,7,9408,128012,320017,384033,96036,384037,288038,9792010,7,774336,544017,1024020,1824024,5184033,864038,1056039,8064120,6,248896,2624009,320012,2112023,192036,576039,36480048,7,4287552,1280012,704017,6336023,768036,4224037,4416039,19,9067434597,177103640,5993108261,5223256870,7259665253,2261566310,1462739815,2646152280,683799909,2495694182,56624613,5496272417,2369812004,186693157,613963878,6205614247,813459750,4649032037,1085774246,4,262302656,6802817,9572546,65740867,43,24577152,3,3904,128009,64021,4,258304910,346661461,354573079,156722852,24578304,3,3904,128009,64017,7,349010313,430881169,282663892,163278357,559734167,272931416,81141287,24576065,3,3904,128009,64021,7,16922496,264577101,437164949,187853207,119235681,147464804,15575269,24576066,3,3904,128009,64017,6,343809233,174863316,569031448,108315489,24955430,74545255,24577154,3,3904,128009,64013,6,235031437,270534926,497277335,3411876,92829349,158169575,847873155,7,1265856,1856013,128020,768034,864037,672038,384039,4,308881,85911316,64005925,12868903,847874308,7,1265856,1856013,128020,768034,864037,672038,384039,4,49308877,190433176,129861473,89014118,243302468,7,367296,83212,505621,153624,288037,172838,76839,7,166138560,101484749,17200273,6921623,30056740,330527141,101074599,172032067,7,252736,512017,64024,64034,192037,128038,64039,7,171420608,54412301,52429780,85652440,243317989,105254950,86311783,516096069,6,248896,2624009,320012,2112023,192036,576039,1,15213350,98304070,6,107968,320009,256017,192023,192034,192037,2,158671122,4376866,110592135,7,17216,256009,64012,96021,480023,96036,288037,7,114420288,93403468,537418066,36226837,81068055,118395608,26870375,251904260,7,143168,496013,752024,176034,624037,16038,464039,7,14328320,129782029,116999697,3139108,14021669,50516582,16141991,155648136,7,62016,192012,128021,64023,192036,448037,192039,7,94862720,35310801,255838932,151878360,330203301,238055910,26156071,671744263,7,123584,1088017,2816023,1472034,2624035,128037,640039,7,113185408,29373201,59254036,160179224,197319717,51216998,4171687,221184264,6,110784,64012,640017,768024,576037,384039,7,149321280,93744333,79626580,277331416,260607265,207814821,332821094,24576265,3,3904,128009,64013,7,79067721,27123404,226420813,121285844,502921111,11715556,357287,110592522,7,17216,256009,64012,96021,480023,96036,288037,3,91254946,165866277,10887014,24578059,3,3904,128009,64017,7,324290688,111995085,401281365,232136215,182770788,396583077,193892007,24577034,3,3904,128009,64021,7,293706368,397114961,220942100,238218583,297731288,177119013,113079271,270337036,7,60864,704013,64021,1344023,960024,384034,192037,6,29903057,38502484,9946081,546786,30791205,23804006,466946061,7,146112,640013,832020,192023,576036,1344037,576039,4,1899850,261783948,11279972,3812583,24577038,3,3904,128009,64013,7,184037504,17531853,261117713,443325144,372881313,149874468,265121062,671744523,7,123584,1088017,2816023,1472034,2624035,128037,640039,3,33965326,203006357,93476837,1638476,2,2752,12823,7,106502400,52586769,53949012,29927639,100887448,5987297,44195045,221188619,6,110784,64012,640017,768024,576037,384039,4,187647829,183086231,19384664,332189797,847879180,7,1265856,1856013,128020,768034,864037,672038,384039,5,19107658,107191061,545431,5592676,14012199,516096139,6,248896,2624009,320012,2112023,192036,576039,6,275131790,120958229,410347416,510798821,96120870,222828903,6858764,7,10377,13901,16530,6420,29783,5988,17893,5,86983629,140692759,30633636,80411941,11634791,516096266,6,248896,2624009,320012,2112023,192036,576039,7,20644032,217244689,230961684,117280023,28529892,425202597,120782375,9217027,6,1152,8017,8020,24024,48034,24038,1,8089574,24578063,3,3904,128009,64013,7,259582784,170371145,162868557,187744917,102461911,39451300,50039015,155652618,7,62016,192012,128021,64023,192036,448037,192039,5,229120785,18317272,201340261,56224678,50284711,251905037,7,143168,496013,752024,176034,624037,16038,464039,4,125071434,51189708,30819541,35679527,159746056,7,9408,128012,320017,384033,96036,384037,288038,6,73005838,120740757,49124312,156161505,60688293,122514022,9217032,6,1152,8012,8017,24024,48035,24038,5,77248273,196665953,6253412,10930214,97035239,466944131,7,146112,640013,832020,192023,576036,1344037,576039,7,33856461,126745108,122962327,155913112,12516514,31538917,22547431,110592080,7,17216,256009,64012,96021,480023,96036,288037,1,98454949,21301252,7,1344,51213,12821,51233,12836,51237,38438,2,387847694,55216421,21299345,7,1344,51213,12821,51233,12836,51237,38438,4,86184649,82753485,14287054,5229860,8274,1,97,1,158377953,2334720077,7,4287552,1280012,704017,6336023,768036,4224037,4416039,3,88680010,13520341,44041638,565255178,7,695744,1792009,512021,2688033,576036,1344038,192039,1,25834385,0,0,7,87540325,4615218278,4715087320,5133387303,12489738341,447649959,5259753831,6,26077184,664943041,750210,325677380,352845573,361965894,7,2724914657,12741752358,3721111079,52500583,282024294,2499754343,9491306918,3,144627650,324536645,366966023,9,6323660247,4998768088,4170495461,2956576292,903767591,6928487,2787809637,4648147303,6410496422,6,241848264,74977921,149140034,118873988,45098377,55554694,5,4140971489,3758278180,828118567,1743931751,1504016806,7,406567240,84690881,264841539,561284,363295621,434475143,27986185,8,5901309476,8885519909,6545643617,2794526820,2942093413,1436162150,1292695911,1543588262,5,510713608,67465024,331303172,374777031,201986502,11,3519513688,101065829,1038501412,16940545573,3987981862,6731303,7310960805,1243859302,6146107751,5530274214,115603943,6,83598152,73579521,210143044,157262791,285652297,123537670,15,27303690853,4110037799,6827463521,6857819221,1165194340,5757858918,13679420581,293545496,219645479,2516269158,1037588583,1917856037,156014886,2062960999,1953200550,3,337373576,403093122,407412809,11,5368894360,11198546853,1411224929,2728723928,19457509,1038779940,5380798561,1539180837,7537953125,6717409639,3973364134,5,55916168,341162369,76901635,109979780,4782535,5,1663083621,1352857126,5989140583,167815527,684546471,5,282620288,58724355,1218162949,144733321,25713926,5,6841157989,4847618406,4395727207,2491603366,1362999719,6,218271105,9456770,111219587,50307716,108615877,69363719,15,1736958807,11001480280,15061455973,1608942694,5936723095,1487734242,33170359845,95049254,3879024167,2925934757,2795264167,5159180647,2315307430,2674739623,130738663,6,91266504,21868736,41564802,577603972,60696585,429458054,5,522831205,20952593889,1408813413,399993190,133593510,3,138345216,115996226,98024777,14,373125797,1975386917,6397322328,3506676837,1448436838,2216875489,12454770213,4864198182,2581476903,5454272678,2838550695,3155540327,8414521766,1268345255,3,392881216,208680196,30853702,10,1395200855,3708847188,2126820450,780604518,3755078949,2213184994,713037989,1747597670,452905319,2160556454,2,3040128,190694915,12,11724755861,959660965,746853,8828773734,6837503525,1366370404,733272167,1116559654,1153636709,6910331238,227273063,453364134,3,95280640,109246851,564145478]
private theorem ok_20 : checkLeafNats false 21658 G_43 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,12859,0,217066,4,105197793067505540973632,35730370075560473289754,70586822148501010433246,87069519196354502765678,17,5952001,7,555072,832013,256020,384023,384024,288037,480038,3968018,7,365248,768017,64020,256023,256024,192037,320038,2995236,7,296768,128012,12823,896024,524837,89638,294440,384090,3,3904,128009,64017,187628,7,30857,27212,80398,3671,9752,2471,3688,6528009,7,102848,896013,960020,1856024,640033,384038,832040,384073,3,3904,128009,64013,297650,7,7296,68817,1620,105623,105624,4837,57638,144003,6,1152,8017,8020,24024,48034,24038,3008005,7,41152,224013,400014,80036,272037,432038,160039,6528014,7,20416,576017,128020,1216024,3008033,1152038,320040,206,1,97,4752038,7,51072,536012,392017,1896024,288037,648038,240039,16128022,7,105408,1504012,1888017,480036,1152037,2112038,960039,6528010,7,453568,832017,1152020,3328024,2048033,576038,704040,768120,7,20032,128009,32017,64020,288023,192024,96040,20864116,7,368576,1024012,2176014,7104023,3008037,640039,1536040,19,667459622,2858722072,954929958,3983348519,1817113445,3409683544,3343545831,2693199397,1778017831,4892026408,6150195302,877885734,692746598,334162279,1583139176,774613414,409831848,1531206120,1816013352,3,90863360,119369729,13247810,40,12002432,7,30857,27212,80398,3671,9752,2471,3688,6,187655182,251699415,509316440,386756453,72759527,394748392,24578304,3,3904,128009,64017,6,218256977,267500434,100464340,436593815,244242584,266623144,12001345,7,30857,27212,80398,3671,9752,2471,3688,7,103886784,88355529,129792205,493201303,626285848,243319271,439008744,24576066,3,3904,128009,64017,5,718271249,576731474,1062206104,150165218,13235175,24577154,3,3904,128009,64013,5,141503049,102261645,405263959,639201560,109688360,380930307,7,555072,832013,256020,384023,384024,288037,480038,5,85044160,137287437,405708056,48504165,89567078,191692867,7,296768,128012,12823,896024,524837,89638,294440,7,78955008,67454925,180269848,49203684,263131621,16004710,69151336,253952068,7,365248,768017,64020,256023,256024,192037,320038,7,132705408,39913485,4373649,471440919,189962072,228630693,302138086,1335296133,7,368576,1024012,2176014,7104023,3008037,640039,1536040,7,106323520,9075020,193184852,17277207,265044760,33909862,94627304,7618819,7,3264,12173,8340,42263,42264,1957,23078,5,184322065,99380948,218984215,131955237,18095271,53248134,7,25664,64012,256023,32024,96037,128038,64040,7,56683328,123157265,183574036,7249825,93805412,241697893,208493670,67584261,7,15936,16012,160017,336023,240024,96034,48037,7,132194624,2324045,44208721,85721752,12483301,27757542,71701223,19046662,7,7296,68817,1620,105623,105624,4837,57638,7,187543808,78169421,391669400,276732449,65120994,141741989,309698534,24576263,3,3904,128009,64013,6,538073933,872404439,45426520,13048741,200881446,11856488,1335296520,7,368576,1024012,2176014,7104023,3008037,640039,1536040,3,168600847,257793175,36368229,24578057,3,3904,128009,64017,7,331112128,91656524,474969239,1287891352,474071588,383809061,32845926,12002312,7,30857,27212,80398,3671,9752,2471,3688,7,225360320,423117644,1085635860,764132055,1146684696,136558246,197307496,581633034,7,147008,1536013,2944023,2304024,512034,448037,64039,5,164523857,324274322,41138900,4630679,5837592,462030859,7,139584,588813,857620,2227223,345636,384037,1152038,4,132571980,333094801,231109592,70113768,24577036,3,3904,128009,64013,7,156655104,7050381,318450001,215925729,53579556,117087269,326174630,67584521,7,15936,16012,160017,336023,240024,96034,48037,3,387874519,245127192,237644453,1638474,2,2752,12823,7,109118400,14512845,244212376,66525732,159933477,8440038,3643815,19051017,7,7296,68817,1620,105623,105624,4837,57638,4,273432024,353915941,410727,163510632,380935178,7,555072,832013,256020,384023,384024,288037,480038,2,70532247,22568088,49152137,7,20032,128009,32017,64020,288023,192024,96040,6,60682573,1092123735,768439000,254841573,646557222,24013992,389122058,7,22208,864013,576020,2144023,352036,416037,256039,3,4354449,2266535,29967528,49152264,7,20032,128009,32017,64020,288023,192024,96040,6,524694927,408852564,299195031,182706328,308678373,88753062,9217028,6,1152,8017,8020,24024,48034,24038,2,121788753,214757414,24578061,3,3904,128009,64013,7,197543040,403615501,6907729,190458583,669786712,397747364,233316389,53252616,7,25664,64012,256023,32024,96037,128038,64040,2,274527951,160179685,7619595,7,3264,12173,8340,42263,42264,1957,23078,4,155960716,813457,279761560,36973224,1032194054,7,105408,1504012,1888017,480036,1152037,2112038,960039,7,54222656,181156689,115410516,724850328,250277409,70550629,108108390,304129030,7,51072,536012,392017,1896024,288037,648038,240039,5,163477065,63993809,81773271,35869784,84993832,462028932,7,139584,588813,857620,2227223,345636,384037,1152038,5,185718797,171437396,172548066,81419045,109201702,1335296078,7,368576,1024012,2176014,7104023,3008037,640039,1536040,1,149973413,192514051,7,41152,224013,400014,80036,272037,432038,160039,4,22506880,246385368,615335,149738728,192512143,7,41152,224013,400014,80036,272037,432038,160039,3,80063320,30994407,53612328,122880075,7,206784,160017,64020,1056023,384024,384038,96040,3,161917080,11159591,73191912,98304077,7,140608,512009,32017,64020,288023,576024,96040,1,16290216,417792080,7,453568,832017,1152020,3328024,2048033,576038,704040,1,38475608,0,0,9,2463380581,16119133286,17722815959,16290338264,8115885544,1864644120,4894365224,1135012327,95087144,1,1048716739,12,2221507416,484615271,28344444376,2469606887,14300792344,15287723557,35324319270,12320053606,2101578087,4338469224,6441101734,1972930984,1,99413505,11,137130663,201020072,29540263383,12739786200,7222592997,3658974696,1987761702,618375271,4650617189,5535365542,3425642984,3,209560384,17511105,129462978,12,18275599256,8064517591,1736521192,2193843736,1319118373,2145900070,7524046375,8979588648,578386279,4890945958,3805653415,148249063,3,253949568,53763009,257898370,12,15187490263,7899809240,629421543,9036543464,3405485592,5817071141,2327541287,19898041896,3978602918,336538087,5758532072,5215394344,3,173787392,375421570,31869635,17,397255463,5630997335,3017024613,431846502,8590652887,2711971352,7206192677,5557728806,2558907943,3130144296,4471429477,3335424358,5371787686,632859047,361703911,3017968104,938887720,2,198097984,78356994,19,11287831143,3095716705,5335585768,1769710679,4791501925,4862948454,9316775016,52106347672,2751735080,5622101463,15558911457,3654374888,19380905496,9242048033,2003764774,13436241448,1045817445,22285002854,3655272872,1,785487680,17,23600104024,3104203607,6667580248,3119108967,89281384,2765628887,4444325352,16008996376,1798997537,165426727,8600286760,7005100200,965941606,401033575,3373058408,7041501606,35690983,4,168381312,95749953,517102274,124434947,7,2953175896,10664748504,9611326951,9450882536,3043026471,223884840,3167705510,2,220672128,1024361283,15,5464891992,218845975,4325909605,3733525606,463357222,6577841624,2795259366,586749415,642668008,3307824664,7792076328,7265655141,7968024936,6851762598,67144167,4,200741888,94848641,339182210,48365059,12,4347662952,5635490584,5805458520,10328179813,3647706214,1430861094,5675623895,1026504152,16581522981,2612258919,8187365798,1835882984,2,381895810,47503363,10,7253136216,7888266727,777614824,243901976,2282161701,3627333159,2504952165,2956294502,1597720998,277989864,1,178650240,20,6164673127,2268115560,2818860005,14769296472,8007369830,3963905127,2571576791,2798577125,5738509800,11362608677,2033718822,2613319207,1825322536,112478311,8229730408,3524200805,3911002470,5736389030,493779432,1313557032,1,137469826,6,21588882968,172533286,9741862440,844110183,4871453094,79116711,1,19715393,18,4290253655,6626939736,1428771687,224392040,25822765976,11305018279,25558545320,1945785832,12816807448,17457796645,5982795302,111339878,985065831,873478504,6472255910,189917607,322185703,500423144,1,34224513]
private theorem ok_21 : checkLeafNats false 21658 G_45 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,24874,2398,264993,7,125192508038644186006612,59987967504178876138519,130119061694431352511533,94849067315789835220056,135031063215812938103904,55028937064314069478511,70643103055930938909745,17,1776001,7,172224,256013,16020,144023,24037,168038,48040,473618,7,44736,6412,83217,38423,6437,44838,12840,710436,7,67392,16012,112021,57623,9637,67238,19240,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384009,4,3904,192007,128009,64013,384073,3,3904,128009,64013,1920050,7,48768,16012,424017,696023,624024,384038,24040,1305603,7,22592,12813,153620,166424,102433,192038,128040,32256005,7,358464,3968013,1600021,960036,2304037,4224038,1920039,142,2,71,97,206,1,97,6528038,7,73024,1024012,320021,832024,512033,960038,640040,16128022,7,105408,1504012,1888017,480036,1152037,2112038,960039,384010,7,25152,192007,96009,32017,32020,96024,96033,1152120,7,6208,320009,128017,64020,384023,576024,192036,3840012,7,291904,1280009,128012,192021,768033,192036,768038,19,3186421798,1292853862,4385124967,3084260198,1186480999,439624792,2953249896,1024697624,2657269094,535934311,2454427111,1461659112,1553884708,8933574183,4116105318,424384806,2810956071,3170437477,300096040,3,27911680,87708225,178084162,39,24577152,3,3904,128009,64021,6,416028622,458313749,44494487,181173220,119705637,116192166,24578304,3,3904,128009,64017,5,425761351,355353297,816097746,325090199,138428312,24576065,3,3904,128009,64021,7,47292352,292770249,1383373,251808917,193443351,102433572,13594277,24576066,3,3904,128009,64017,7,28444288,420820689,112838932,67464855,739254424,43409700,34140006,24577154,3,3904,128009,64013,6,41721353,14891277,634504014,68963351,5028184,39501988,113666307,7,172224,256013,16020,144023,24037,168038,48040,2,156937869,149827750,45465667,7,67392,16012,112021,57623,9637,67238,19240,7,163057472,87406797,80793748,317495639,38288997,298207462,11902632,30310468,7,44736,6412,83217,38423,6437,44838,12840,7,158675968,721591559,202043789,13941908,498649751,19652376,98404389,1167360133,7,266304,448012,1312021,6432023,1056036,1248037,768039,7,105668352,128482573,4363092,248066648,30605153,6200997,43142502,983040259,7,447552,1600013,832020,5568023,4992024,3072038,192040,6,13389760,150581649,214595221,25810277,41096423,43053288,770048134,7,295872,1024012,576021,3712023,576036,640037,1920038,7,75561984,778797319,240923917,330448913,235869921,59571300,402595685,24576261,6,8256,16012,40017,120023,48024,24040,7,90220032,51411148,165404372,54560471,203496225,27546148,109516965,122880262,7,48768,16012,424017,696023,624024,384038,24040,7,167854208,37570188,335739864,131979685,466499558,62965799,79943016,24576263,3,3904,128009,64013,6,88012621,632134482,811904471,581032536,163891108,114379878,1167360520,7,266304,448012,1312021,6432023,1056036,1248037,768039,2,217198545,162795031,24578057,3,3904,128009,64017,7,264155776,294640519,139974729,334343821,633608405,430772375,108845604,24577032,3,3904,128009,64021,7,256448960,242420935,210414737,554059924,469581015,457869656,37747109,65537034,6,15808,192013,64021,320023,128024,64040,5,72043977,238597842,1978327,9930776,33685352,462030859,7,139584,588813,857620,2227223,345636,384037,1152038,1,748708234,24577036,3,3904,128009,64013,7,182333760,115666257,247207380,232897879,248081112,23150756,488849382,24576521,6,8256,16012,40017,120023,48024,24040,6,41527500,183713557,432986135,193923800,38667045,189655654,1638474,2,2752,12823,7,81471680,78981841,66686868,34895383,563673240,159380644,204046501,122884617,7,48768,16012,424017,696023,624024,384038,24040,3,317924119,263101413,106443622,113671178,7,172224,256013,16020,144023,24037,168038,48040,2,29338583,29572580,73728137,7,6208,320009,128017,64020,384023,576024,192036,7,35709837,198807502,129765333,688852759,570375576,165973861,520349030,389122058,7,22208,864013,576020,2144023,352036,416037,256039,4,82240329,53817489,44226130,3741796,73728264,7,6208,320009,128017,64020,384023,576024,192036,7,5429120,375442577,159271828,450035479,14827172,290708965,179205222,83559428,7,22592,12813,153620,166424,102433,192038,128040,4,14026533,247180326,25483111,50491240,24578061,3,3904,128009,64013,7,993763143,1450744908,1817606797,81226708,929890263,369806488,74003044,770052616,7,295872,1024012,576021,3712023,576036,640037,1920038,4,506243351,33372069,303502054,126338408,983041035,7,447552,1600013,832020,5568023,4992024,3072038,192040,4,28615687,578875082,834833,25153240,1032194054,7,105408,1504012,1888017,480036,1152037,2112038,960039,5,62313865,262605976,281673505,294080230,47463655,417793030,7,73024,1024012,320021,832024,512033,960038,640040,6,304296201,2680205,25337810,14945508,166919974,18273383,462028932,7,139584,588813,857620,2227223,345636,384037,1152038,6,77312141,372267090,42176225,251219110,64535591,92001512,1167360078,7,266304,448012,1312021,6432023,1056036,1248037,768039,2,15110935,107106597,2064386051,7,358464,3968013,1600021,960036,2304037,4224038,1920039,5,38355278,209502295,420899544,122508133,49813734,2064384143,7,358464,3968013,1600021,960036,2304037,4224038,1920039,3,281808137,38130726,48834215,1638475,3,2752,12807,12823,3,143472202,52712920,97299558,24576080,6,8256,16012,40017,120023,48024,24040,1,52889896,0,0,5,2566378087,21305893990,7874500055,1678403032,1013438760,4,94679232,287474371,34608130,380500548,10,2333581928,1818784424,336999781,4452742502,1552745832,8550917656,21292291622,763311656,621222183,9646066086,2,549034369,49736261,9,2143666791,23419380375,471376663,27510054,34643596759,12828706278,575223332,7872072102,2066258344,3,193350208,164444166,29039681,7,1108153688,7724705318,5687129639,968132710,1528920360,6321424806,2217507239,4,162035206,51257283,17241281,311685,7,15346217559,6372718040,3084895780,3677038119,5196114342,1184995751,3331299752,5,268732038,101569027,76473409,27816450,54979524,13,1300243047,2891338534,1784169256,93492135,6002431080,3204408808,5395531301,6700496422,8335885863,2529892648,4488702310,8390609318,381692328,6,113625408,172439299,302454849,242025666,452292,19492997,16,19731718616,1084969559,1025880679,4692685416,33460519575,11501429400,5651665810,5640127573,10426016870,4174173351,9332901335,3287401944,14331749912,1173858407,947165608,47548903,2,180126912,302510657,13,6290252711,5012878679,405562712,246510951,5333677527,5190186529,773228068,1155909928,1914083685,6383638886,671844711,7889852838,3809470887,5,87077504,97584902,343772673,328026370,79679236,7,499700518,10143303128,8843408865,360531430,480540968,153717158,43968999,5,189715328,418142209,472319042,93562884,60638405,16,4311052968,3259872023,9669092439,8169526374,1479959704,5464692197,3432900132,1548654885,1168533798,211822887,935971112,1767774565,5987793254,7068039590,2650368423,116910567,5,203445568,215009347,296434241,627312194,92979524,16,3096101670,6602134615,1475814501,5581960294,4547224680,2639750311,2233242920,5258114519,2041136616,1142642212,9853503013,96389222,12356708774,827701671,9547946408,1372138024,3,267344192,47086598,29919300,5,9637914072,6122382823,3524798822,1088633254,547318183,4,215294464,37270659,156410370,151667077,14,3022746085,5343826711,10403173158,307881062,6680556648,12194268645,176039398,15305664037,2608391719,271390248,5675571558,12483930534,7881079208,566966824,5,182499840,1887814,145233027,58480834,27732484,10,166142822,394847313,10654389330,1483207768,912102872,124155428,366057767,7758317990,2119928231,854452648,4,101062406,183555843,69437634,8540676,11,2271888277,531952535,4214310246,838858087,6487680487,6687225381,7207872038,1528186407,6381214054,5400697254,1919482279,4,70751558,29846339,614942146,69395333]
private theorem ok_22 : checkLeafNats false 21658 G_46 L_22 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ (11335 : ℚ) / 100000)
    (heA4 : ((edgesOf false).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf false).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf false).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (hG : ∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hExcl : True) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_1.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨80, 0, 0, 1000, -2000, 0, 0⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨-2195, 2000, 3000, 2000, 2000, 2000, 3000⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨1255, -1000, 1000, -3000, -2000, -2000, -1000⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-170, 1000, 0, 0, -1000, 0, 0⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-1110, 2000, 0, -1000, 2000, 2000, 2000⟩ G_9 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_0 ok_0)
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_12 hG0 hG L_1 ok_1))
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_10 hG0 hG L_2 ok_2))
        (fun _ hG0 hG => split_step ⟨-125, 1000, 0, 1000, -1000, 0, -2000⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-285, 1000, -1000, 0, -2000, 2000, 1000⟩ G_13 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_3 ok_3)
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_16 hG0 hG L_4 ok_4))
          (fun _ hG0 hG => split_step ⟨-1220, 3000, -1000, 0, 0, 2000, 2000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_5 ok_5)
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_18 hG0 hG L_6 ok_6))))
      (fun _ hG0 hG => split_step ⟨-1360, 2000, 2000, 2000, -1000, 1000, 1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_7 ok_7)
        (fun _ hG0 hG => split_step ⟨1200, -1000, 1000, -3000, -1000, -3000, 0⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_8 ok_8)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_9 ok_9))))
    (fun _ hG0 hG => split_step ⟨-2400, 3000, 2000, 3000, 2000, 2000, 2000⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨500, 0, -1000, 0, -1000, -1000, -1000⟩ G_23 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_25 hG0 hG L_10 ok_10)
        (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, 0, -1000⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_27 hG0 hG L_11 ok_11)
          (fun _ hG0 hG => split_step ⟨1180, -1000, -1000, 1000, -2000, -2000, -3000⟩ G_28 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨120, 0, 2000, -1000, -1000, -1000, 0⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨-235, 2000, -2000, 0, -1000, 1000, 0⟩ G_31 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_33 hG0 hG L_12 ok_12)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_34 hG0 hG L_13 ok_13))
              (fun _ hG0 hG => split_step ⟨-1345, 3000, 0, 0, 0, 2000, 2000⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_35 hG0 hG L_14 ok_14)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_36 hG0 hG L_15 ok_15)))
            (fun _ hG0 hG => split_step ⟨825, 0, 0, -1000, -3000, -1000, -1000⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_16 ok_16)
              (fun _ hG0 hG => split_step ⟨-240, 2000, -2000, -1000, 0, 0, 1000⟩ G_38 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_17 ok_17)
                (fun _ hG0 hG => split_step ⟨-155, 0, 0, 0, 2000, -1000, 0⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_18 ok_18)
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_19 ok_19)))))))
      (fun _ hG0 hG => split_step ⟨1955, -2000, -1000, 0, -3000, -3000, -4000⟩ G_24 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_43 hG0 hG L_20 ok_20)
        (fun _ hG0 hG => split_step ⟨940, 0, 1000, -2000, -3000, -2000, -1000⟩ G_44 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_21 ok_21)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_46 hG0 hG L_22 ok_22))))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
