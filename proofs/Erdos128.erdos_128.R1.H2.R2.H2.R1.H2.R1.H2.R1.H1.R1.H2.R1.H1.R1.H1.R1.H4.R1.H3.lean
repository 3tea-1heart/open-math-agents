import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_Proof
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
  baseFacets ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, 0⟩, ⟨500, -1000, 0, 0, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, 0, -1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩, ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩, ⟨-500, 0, 0, 1000, 0, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩, ⟨-500, 0, 0, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩]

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
       (0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 - 2 * a 2))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       ¬ (0 ≤ -19 * N + 200 * c 3 ∧ 0 ≤ -3 * N - 16 * c 1 + 8 * c 2 + 8 * a 1 - 8 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 ∧ 0 ≤ 7 * N - 50 * c 3))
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
      ¬ (0 ≤ evalLin ⟨-95, 0, 0, 0, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-375, 0, -2000, 1000, 0, 1000, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨140, 0, 0, 0, -1000, 0, 0⟩ z0 z1 z2 z3 z4 z5) →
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · rw [hhp_iff]; dsimp only; linarith only [hi12]
      · rw [hhp_iff]; dsimp only; linarith only [hi13]
      · rw [hhp_iff]; dsimp only; linarith only [hi14]
      · rw [hhp_iff]; dsimp only; linarith only [hi15]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨-95, 0, 0, 0, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-375, 0, -2000, 1000, 0, 1000, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨140, 0, 0, 0, -1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (19 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨-95, 0, 0, 0, 1000, 0, 0⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨-95, 0, 0, 0, 1000, 0, 0⟩]
private def G_3 : List V7 := G_1 ++ [⟨375, 0, 2000, -1000, 0, -1000, 1000⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨375, 0, 2000, -1000, 0, -1000, 1000⟩]
private def G_5 : List V7 := G_3 ++ [⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_7 : List V7 := G_6 ++ [⟨1070, -1000, 0, 1000, -3000, -3000, -1000⟩]
private def G_8 : List V7 := G_6 ++ [negV7 ⟨1070, -1000, 0, 1000, -3000, -3000, -1000⟩]
private def G_9 : List V7 := G_7 ++ [⟨-70, 0, 1000, 0, 0, 0, 0⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨-70, 0, 1000, 0, 0, 0, 0⟩]
private def G_11 : List V7 := G_9 ++ [⟨-2250, 3000, 2000, 2000, 2000, 2000, 3000⟩]
private def G_12 : List V7 := G_9 ++ [negV7 ⟨-2250, 3000, 2000, 2000, 2000, 2000, 3000⟩]
private def G_13 : List V7 := G_10 ++ [⟨-500, 1000, 0, 0, 0, 1000, 0⟩]
private def G_14 : List V7 := G_10 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 0⟩]
private def G_15 : List V7 := G_13 ++ [⟨-2225, 3000, 2000, 2000, 2000, 2000, 2000⟩]
private def G_16 : List V7 := G_13 ++ [negV7 ⟨-2225, 3000, 2000, 2000, 2000, 2000, 2000⟩]
private def G_17 : List V7 := G_16 ++ [⟨-860, 2000, 0, -1000, 3000, 1000, 2000⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨-860, 2000, 0, -1000, 3000, 1000, 2000⟩]
private def G_19 : List V7 := G_8 ++ [⟨-280, 1000, 0, 0, 0, 0, 0⟩]
private def G_20 : List V7 := G_8 ++ [negV7 ⟨-280, 1000, 0, 0, 0, 0, 0⟩]
private def G_21 : List V7 := G_19 ++ [⟨-2270, 2000, 3000, 3000, 2000, 2000, 1000⟩]
private def G_22 : List V7 := G_19 ++ [negV7 ⟨-2270, 2000, 3000, 3000, 2000, 2000, 1000⟩]
private def G_23 : List V7 := G_22 ++ [⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_24 : List V7 := G_22 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_25 : List V7 := G_20 ++ [⟨-265, 0, 0, 1000, 0, 0, 0⟩]
private def G_26 : List V7 := G_20 ++ [negV7 ⟨-265, 0, 0, 1000, 0, 0, 0⟩]
private def G_27 : List V7 := G_25 ++ [⟨645, 1000, -3000, -1000, 0, -2000, -1000⟩]
private def G_28 : List V7 := G_25 ++ [negV7 ⟨645, 1000, -3000, -1000, 0, -2000, -1000⟩]
private def G_29 : List V7 := G_26 ++ [⟨-2290, 3000, 3000, 2000, 0, 3000, 3000⟩]
private def G_30 : List V7 := G_26 ++ [negV7 ⟨-2290, 3000, 3000, 2000, 0, 3000, 3000⟩]
private def G_31 : List V7 := G_4 ++ [⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_32 : List V7 := G_4 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_33 : List V7 := G_32 ++ [⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_85 : List V7 := G_2 ++ [⟨400, 1000, 2000, -1000, -1000, -2000, 1000⟩]
private def G_86 : List V7 := G_2 ++ [negV7 ⟨400, 1000, 2000, -1000, -1000, -2000, 1000⟩]
private def G_87 : List V7 := G_86 ++ [⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_88 : List V7 := G_86 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, 0⟩]

private def L_0 : List Nat := [1000000,0,143396,3148,6,133013945072082445452648,87727509270844739208442,149372167261396669543491,70582341591977116616014,127807384383810069538063,82594776240936076756262,24,192001,5,14784,32007,32016,32020,32043,179203,6,11584,12820,38422,12835,38440,76843,1536004,7,149568,64012,102421,345622,115236,153642,345643,102406,5,6208,12812,38422,12836,38443,576009,7,8128,32009,32020,96022,96034,192040,96042,250,1,92,384090,3,3904,128009,64017,384026,4,3904,192007,128009,64017,142,2,70,103,768044,7,11712,64021,64028,64034,256039,128040,128042,384108,3,3904,128009,64021,384012,5,10048,64009,64022,128039,64042,203,1,99,3017,6,649,336,340,290,419,170,139,2,70,104,768050,7,58176,192007,64012,64017,192023,192040,192043,384036,4,36672,64007,64021,64043,6438,3,448,3239,3243,384018,4,36672,64007,64017,64043,6514,3,448,3228,3243,169,2,71,98,384033,7,25536,96007,64016,32020,96023,96040,96043,25712,2,2752,12823,2816120,7,34752,256007,64021,256023,1344028,576034,384042,24,103432209,6280085544,4635341283,7763911140,11374055911,4283847463,812761896,7550022443,1048605713,47363470379,4474627156,2821907543,2701161572,2101101674,53486027883,897045795,962024935,11319191336,8565041323,103680232,2588915946,12809341227,15667005995,1860762347,1,25226624,43,8448,1,92,7,499605644,334407248,66567316,152495191,613645148,130197416,155009130,24578304,3,3904,128009,64017,6,135776913,332089042,379190676,429515095,129812264,475206059,24577025,3,3904,128009,64021,7,419269063,27238473,1187140172,1184271760,1026689940,465022679,107415722,36866305,5,17344,128009,32020,192028,96042,3,97532807,100338577,35338987,8258,1,92,2,38129225,73138647,180224067,7,34752,256007,64021,256023,1344028,576034,384042,7,9221952,374474695,104901137,52472148,251522455,178889770,871711723,9219,1,98,5,490792910,940794403,983641256,361575786,92322475,36871171,7,8128,32009,32020,96022,96034,192040,96042,2,90140135,108921323,409860,3,448,3228,3243,7,64938688,190329735,29253516,89773781,221490071,44800938,727792555,12288261,5,14784,32007,32016,32020,32043,4,186097545,14562339,466064740,220998632,12290310,5,14784,32007,32016,32020,32043,3,79697635,310975786,38149867,24576262,7,25536,96007,64016,32020,96023,96040,96043,7,96983040,302557063,68485329,28373972,44806487,367479464,864942955,2459911,5,2368,12809,6416,6420,19243,3,27242823,192521896,362494699,1638472,2,2752,12823,7,82151040,122582535,69074764,162487189,145322083,19888296,89756779,12295176,5,14784,32007,32016,32020,32043,6,213724810,99341461,176147300,96169703,116496106,144727019,49152073,6,58176,64017,64020,192023,192036,192043,7,26796096,232667399,154544848,329867476,213923799,7627178,577585067,24576074,4,36672,64007,64017,64043,7,128165312,95740561,114707925,53070103,932051176,281173802,451446955,11475979,6,11584,12820,38422,12835,38440,76843,1,62122856,12289162,5,14784,32007,32016,32020,32043,5,116021959,36633303,376673512,125419434,514806635,11469834,6,11584,12820,38422,12835,38440,76843,2,11018135,189867371,24577036,4,36672,64007,64021,64043,5,11834580,85265251,329361448,58162282,457412203,24577165,4,36672,64007,64021,64043,4,18758727,33806933,126301271,125003114,24578317,4,36672,64007,64017,64043,3,63705173,185317674,120179819,49152269,7,58176,192007,64012,64017,192023,192040,192043,7,66501952,185484112,511645524,114047964,255283172,939669351,1178796907,98311182,7,149568,64012,102421,345622,115236,153642,345643,4,96958801,112850851,16464938,298129131,1638670,2,2752,12823,7,529254288,503034641,132987412,11556054,680747240,429643050,326210027,10242318,6,16576,16020,64023,32036,16042,16043,2,290189219,25857066,188687,6,649,336,340,290,419,170,4,13853271,548458339,643660136,322746858,189584,6,649,336,340,290,419,170,4,615790807,931381603,581004712,410971434,189457,6,649,336,340,290,419,170,7,127417216,732415180,188723601,55893847,1602126312,827281898,2481422187,190738,6,649,336,340,290,419,170,5,50459986,372676759,71287587,185086890,328242475,36864275,7,8128,32009,32020,96022,96034,192040,96042,1,85667175,36864081,5,17344,128009,32020,192028,96042,1,308781992,24576080,3,3904,128009,64017,7,138679488,227217478,149851408,203087444,151816804,614785319,553594091,409675,3,448,3228,3243,2,1651473,125737195,24576082,3,3904,128009,64021,6,96660617,12043854,165389653,323583255,59714920,25048106,410644,3,448,3236,3243,1,16525845,24576070,4,36672,64007,64021,64043,7,83685504,3364688,18560853,140512855,377509352,97899754,265170283,49153156,6,58176,64016,64021,192023,192036,192043,2,20000292,553686823,9237,1,100,1,5803562,8278,2,70,103,1,9456810,3073028,5,2112,8012,8021,24035,24043,1,76738538,6553687,5,6208,12812,38422,12836,38443,1,71323619,0,0,14,13767504362,20788761195,13008560811,195105896,13611841000,9981007338,45547906539,7917909803,12215703780,15317162215,1722903082,55401536043,249182890,11676433067,3,122925888,75649217,211277058,7,14654350443,12806911447,7040280042,27901429227,169269802,31752985131,51677981419,3,172199809,95839874,568578243,11,4761387495,19419218411,297505898,7583012311,19696330211,1101437155,938948840,711866666,2920483306,8318106283,46827371243,4,71811648,10723716,220896002,179703107,5,6697076202,17892194795,7047629355,86940330,5199985387,3,38389185,117338180,699505986,15,5681672599,10527285738,113308584,1193903191,3617313899,10805323112,1313801578,1599395299,15303591403,9055508968,18211621354,25301137960,7120869930,3266923179,1850039019,2,172508225,108578179,19,1321177128,3070640171,21419819472,7003828692,8772125143,27218010600,38021898731,1060037416,14014276395,23269041256,12191847530,3341554795,9308226983,7309313512,3218335915,8023579111,12212402730,4498594475,13032151787,2,176556097,181706564,14,63596769891,5888582760,1284531683,7274182122,4119996586,10497018083,9708525802,175175972,12295621095,2091055658,74158451243,1392409258,8571411115,53529230059,3,123679680,19743044,128098181,14,82170346,28948689387,6066881123,9890968227,4576408235,2273092715,12348917207,3081618915,22229214692,8820203,1220441899,14378682599,5036005866,3531307562,3,52603009,81269698,212489923,14,6864413137,33632862679,33959035371,2203808680,4124124266,17800885355,2659743191,51864819179,8914905315,6691092712,19359353128,2264001066,25916647979,10445462187,2,412734849,3456130,14,3291005352,6028509672,514925034,6871081451,8223102059,3707520424,2830677476,17595590887,17247750632,14839802346,23555267051,7107725866,18163063467,15618349803,4,24361857,105549957,123848962,13412739,14,16717595048,22940516840,77100868075,5548450603,575092008,6193325527,19628721635,7949006314,535214312,6578710762,8623262187,13043288619,2860890794,99664718571,3,135692548,53498693,30493571,3,13236053475,7791716584,10390366955,4,73669505,96428356,239644290,108877955,18,3015585835,514904529,1432941012,46922047971,2106900970,67261182443,8377938728,30041169,32831530091,3202880874,33496233323,1349404071,23964784043,36217829864,11801225706,3780938282,27774380587,38319500011,3,26665793,85045316,15081794,11,42111160811,2431464235,1354314858,1729271267,3143640554,1948072170,34985748971,12259850792,12699785770,13139684011,36277021419,2,93417346,159942595,14,427295210,7406490535,1555088740,10804344291,8804861416,18103203307,4165978343,5135726824,1131657511,25361472040,23304292906,11220367915,3398494890,10971478699,3,38671296,521403589,127229187]
private theorem ok_0 : checkLeafNats false 21658 G_5 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,74541,6904,5,112229130359005625275524,128573616275133860726043,117216881283270952748144,127887363210670771319854,112709742655590149178593,21,25638,3,1216,12839,12841,6528108,7,97344,128016,1472021,1152035,384043,384044,768046,48036,4,4224,8007,8021,8041,48018,4,4224,8007,8017,8041,5504090,7,126528,576017,512035,512039,128040,384044,896046,203,1,99,11136073,7,115008,1856016,832020,2880035,192042,768044,1152046,10246,5,448,1292,3862,1316,3881,142,2,70,103,206,1,100,139,2,70,104,480009,6,9024,64016,32020,96022,48035,48044,128001,2,11968,64011,179203,6,8128,12820,38422,12835,38440,76841,288016,7,35136,8007,8012,16017,80041,24042,24044,25648,3,2752,12807,12823,6528050,7,412992,1024012,256017,192023,1920040,3456041,576044,204844,6,4928,38421,25622,12839,25643,12844,307233,7,20928,12811,38416,12823,89640,153641,25644,10752122,7,55488,1088012,320017,2112023,3840040,576044,1728046,2752105,7,4288,448016,704023,704035,480040,160044,128046,21,869896232,1361617324,2091758033,16467878375,2817286638,3323212497,7830696675,17303024611,482120684,4289836013,4056507432,1611105571,1789551976,18523564,5201552872,3439945964,6353717737,644196844,14062426665,1502771754,2010626604,1,55447680,37,712705024,7,115008,1856016,832020,2880035,192042,768044,1152046,7,170864064,213554508,601330451,545017110,1858877097,404380460,75989869,3072065,4,4224,8007,8017,8041,7,129934208,265557575,7386833,73942804,19332887,177811688,129885737,352256066,7,126528,576017,512035,512039,128040,384044,896046,7,159989952,200629777,22174740,12698711,148755688,466959977,11013676,417792067,7,97344,128016,1472021,1152035,384043,384044,768046,6,21008972,372536021,223632743,125770090,500742509,132842990,3072068,4,4224,8007,8021,8041,7,116146624,1608528,24757908,285118632,628414761,105496490,123750188,3073029,4,4224,8007,8021,8041,3,98578068,125976873,172107373,417792262,7,412992,1024012,256017,192023,1920040,3456041,576044,7,58361856,430282054,376700295,925599947,27673681,506620391,734462825,176129031,7,4288,448016,704023,704035,480040,160044,128046,7,1129626635,109770068,180341975,35497448,755277611,86163309,195340462,1638472,2,2752,12823,7,85955072,22530183,41270865,29179924,90228905,23656682,17789612,19661833,7,20928,12811,38416,12823,89640,153641,25644,4,56700629,320124263,57582381,21694382,1638666,2,2752,12823,7,46473088,556784267,78473872,181184854,178988899,27668330,72613868,8199176,2,11968,64011,4,213847443,72183460,153197933,150921966,15360267,7,13824,16012,16017,72023,72040,72041,24046,7,62979712,167058828,55114581,288030871,394976361,66082666,45977518,688128268,7,55488,1088012,320017,2112023,3840040,576044,1728046,7,81900992,281949836,393647253,388693207,137345192,179818156,289827054,688128269,7,460608,64016,928021,2592023,1536040,1440044,1632046,4,97823303,579935503,621380841,254034413,10510,1,99,3,74464151,204799267,45446248,8463,1,99,2,537939491,652349805,9218,1,99,3,75719447,41880995,120179368,712704272,7,115008,1856016,832020,2880035,192042,768044,1152046,5,17232518,19953105,59551956,85051939,5752364,712706307,7,115008,1856016,832020,2880035,192042,768044,1152046,5,84905414,132632847,99369644,789654637,111117870,11264081,6,13632,24017,16023,16035,40041,16046,7,13933056,152157639,148797904,132094612,33472982,318975017,58738986,417793037,7,97344,128016,1472021,1152035,384043,384044,768046,7,267794176,37462676,35183383,280528552,630832105,206479596,382761581,270337169,7,229056,832016,704020,384023,384035,960041,384046,2,131066831,171093032,184321034,7,209856,128016,416021,192023,192040,672041,384046,7,2480832,164171526,137026572,11581777,102595862,97478761,12483114,3073158,4,4224,8007,8021,8041,5,50775052,11546703,100732435,11388393,14473770,11469825,6,8128,12820,38422,12835,38440,76841,3,826182569,95497964,304772077,49159178,7,67008,32012,51221,172822,57636,172841,76842,2,47585871,122645993,1639430,3,1216,12839,12841,2,34280723,86792046,417793164,7,97344,128016,1472021,1152035,384043,384044,768046,3,61353685,48787943,44184302,19661060,7,20928,12811,38416,12823,89640,153641,25644,7,15963072,253041351,45769292,2195093,19444904,643875881,44373868,8194308,2,11968,64011,5,75971728,240174998,145056803,12881832,316819565,352256274,7,126528,576017,512035,512039,128040,384044,896046,5,78140166,279318283,310076643,98739753,279624429,352258316,7,126528,576017,512035,512039,128040,384044,896046,6,43268678,450184399,58411601,187571348,220325091,2888942,8192275,2,11968,64011,3,268624035,168502628,19868520,3072276,4,4224,8007,8017,8041,2,178322221,43271214,656404,5,448,1292,3862,1316,3881,4,37672851,7888612,325007783,368037613,21505032,7,16512,56016,16020,120023,72035,48040,96041,7,225007115,134067148,235753811,105404439,6632808,50812201,15258476,0,0,13,3726095055,6683788072,30955115471,25926820841,19758085352,10841642349,3925849559,29798979815,102267176,6255229481,12816923182,1615633262,6554409902,3,141866433,30421698,520520771,7,3318633966,575805672,4587047148,3183999534,2599565933,3598023470,8538442670,4,42044481,331172292,377621955,171421824,14,17042802152,6014117357,5863994862,557119715,22544103656,5273168110,1004673517,4662069804,6887504429,3912116782,6310365801,4155497262,6865750894,4986903470,4,237153409,82825346,80137476,55309699,6,13003920749,2319693293,20853570093,1354877742,43742006125,491494318,4,78188098,8145476,274117699,72160512,13,12068606440,887468844,7614976977,4553315287,33045246947,3781059564,1333920849,5220279784,4192164332,15187438121,2038184492,310090285,865270574,2,74444418,88014916,18,34633069033,605848533,10162365412,2121892963,1070765166,14595359977,60097832,11499247063,16617407976,5374649838,1546864867,6069967080,11179194921,5575199276,3109108269,11006413417,1373100845,2140547886,1,100822017,14,2854826734,11487163367,743196008,39925097,19932681709,15077447918,14658374121,438454824,13698304553,3566438958,29742512749,4563847790,136641326,22053890925,1,125602240,14,1361311063,605422952,12142368109,701158871,8012322280,17135318510,3935901923,526281004,16146651689,23643077165,8923694,18996095597,1274821422,3840592749,4,89707073,57729282,62631427,83174272,14,2370421160,10274877903,5768749865,36109468623,9634362604,517158183,9948743127,492013037,6637041960,5759728105,2849348138,1266403884,18970729325,2050411374,1,92028032,16,1881687012,15542060007,480756712,993506606,910185955,5869958632,19345401325,4173633006,2058598636,3810294060,24593426989,11939523182,314465069,2133490478,422472557,2014170030,2,11783809,216675011,14,631341480,6523565352,449168727,14808180205,7840655592,6963026156,33163508269,16777538094,24017021545,2113522477,4118276910,26147818349,19788180334,16187919278,4,115426945,7674946,24734916,141911040,6,4993230317,7654643939,34484697645,309205806,53922421613,6617824110,4,57115586,60391684,40171587,179730048,14,5926281959,21361861609,17262699753,27291764205,5002078446,8570218985,16419650029,7224478252,939358765,530852652,2245331757,9471290158,2437725038,3077831598,1,53537922,13,9106576365,1871905902,3445433577,3385206254,2475542755,10841188584,3815209196,10238573037,15041919533,5202958953,6376721005,1041783598,1157876654,3,91033410,46544835,40644608,17,5892682152,619958755,14980592104,1058763496,2249155374,12368778211,10817143780,3568899052,464327761,1075324007,5937559021,5103842798,9964468457,8799074857,2500844140,4445547117,5772516205,4,40267265,164197956,50165379,234857344]
private theorem ok_1 : checkLeafNats false 21658 G_11 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,242264,0,6,24865366465394060774427,102240770033044416414881,65497261945638218692127,135789929548573694387424,90212253079413163527332,118094752337407806326036,22,25638,3,1216,12839,12841,5760108,7,32064,512016,704021,1152023,384035,1920036,384044,1344036,6,120384,96006,32012,224021,192041,96046,1344018,6,120384,96006,32012,224017,192041,96046,46170,7,576,3601,2068,9239,3107,15396,3116,203,1,99,12544073,7,215872,1152016,1536023,6592035,128036,1216042,512044,896006,6,46784,192006,64012,448036,384041,192046,142,2,70,103,206,1,100,5184011,7,7104,32016,352020,1536035,1344036,96044,1152046,14720009,7,118848,2816016,2432020,4224036,64042,1344044,1664046,224001,6,17344,16006,32016,32020,32041,16046,896003,6,46784,64020,256035,192036,384041,192046,2752016,7,342336,288017,32020,416023,32041,320042,224046,13056048,7,1510464,704012,320017,4800023,384042,192044,2112046,320050,7,22848,32012,32017,64023,64040,64041,32046,8448044,7,202944,512016,704021,384036,2496039,384042,576044,480033,7,33216,64016,32020,96023,96040,96041,48046,17786,7,3658,1676,337,4823,4643,2536,812,1344004,6,120384,768006,32012,224021,192041,96046,4800105,7,5568,704016,128021,1344023,1728035,480040,288044,21,2077298723,1723048337,100049324,1229083054,2684257059,2297136100,495358956,4600616041,954053741,919807086,12454810915,4519052777,2906704100,7269595370,753113324,451991790,2228394286,12083898921,580610668,576777006,456047534,3,41946688,31945025,20667266,35,802817024,7,215872,1152016,1536023,6592035,128036,1216042,512044,7,263195392,440776390,51936138,145931532,112108885,997202537,221243244,86016065,6,120384,96006,32012,224017,192041,96046,7,148153792,58444880,217451411,126750548,68648744,358271081,44520684,2949186,7,576,3601,2068,9239,3107,15396,3116,7,129176128,263754700,86549525,394484067,162580904,922455785,214177516,368640067,7,32064,512016,704021,1152023,384035,1920036,384044,7,5822720,128417350,133347402,68757136,389756501,79507428,35268649,86016068,6,120384,96006,32012,224021,192041,96046,7,157179584,130550352,94352724,84020451,298764393,8257834,65097324,86017029,6,120384,96006,32012,224021,192041,96046,5,60117263,2988436,63680553,160676973,4068718,20480262,7,22848,32012,32017,64023,64040,64041,32046,7,61951296,747648966,209947980,58795861,688421923,988481705,577976750,307201031,7,5568,704016,128021,1344023,1728035,480040,288044,7,21414784,91539536,82183188,459408867,145642473,109027948,124061230,1638472,2,2752,12823,6,55573888,530197578,132532368,196684521,90172650,31148780,30721033,7,33216,64016,32020,96023,96040,96041,48046,4,16068435,101238244,44276007,2355886,1638666,2,2752,12823,7,84328576,791874758,17846160,26506965,434549480,267031017,137063022,14343176,6,17344,16006,32016,32020,32041,16046,6,63624396,8132757,43222820,49785513,14324010,213504301,86016267,7,73152,160012,64017,480023,288035,192040,384041,7,23336256,105231692,106774805,406736599,166878756,400162601,199978730,1130764,7,3658,1676,337,4823,4643,2536,812,7,65807744,15724236,174775637,676645527,705130532,79353386,108467436,184320269,7,106944,32016,224021,1152023,384035,480036,384044,4,581521807,619785001,19966186,432303341,10510,1,99,2,663188579,368707629,8463,1,99,2,227935139,723286317,802816272,7,215872,1152016,1536023,6592035,128036,1216042,512044,6,392626255,27183764,20383383,244342499,173480297,47826798,802818307,7,215872,1152016,1536023,6592035,128036,1216042,512044,6,159460369,77931543,156752739,132203044,10544876,1389678893,24576081,6,24768,32017,32020,96023,96036,96041,7,36719424,24051078,112595536,237841620,283055720,395606505,3354796,368641037,7,32064,512016,704021,1152023,384035,1920036,384044,7,229375488,69410512,32919508,63579683,689677545,273327404,23301869,24577034,6,24768,32016,32021,96023,96036,96041,6,7765196,31854737,63216932,14011626,20500268,252114157,86017158,6,120384,96006,32012,224021,192041,96046,4,27642188,145296873,30409642,37398958,57345025,6,46784,64020,256035,192036,384041,192046,3,44656335,56975209,99735405,86023178,6,120384,768006,32012,224021,192041,96046,4,229028963,297590121,21315885,20736814,368641164,7,32064,512016,704021,1152023,384035,1920036,384044,3,49139989,148430628,478128749,30720260,7,33216,64016,32020,96023,96040,96041,48046,7,1545472,53748304,70918804,63729367,71085736,304649257,18981932,14338308,6,17344,16006,32016,32020,32041,16046,6,144078854,160360931,96190116,30725417,83249069,33639534,2949394,7,576,3601,2068,9239,3107,15396,3116,5,739293190,462001443,612556137,347123181,274783918,2951436,7,576,3601,2068,9239,3107,15396,3116,5,329996625,129527572,328578915,119559145,5289133,14336275,6,17344,16006,32016,32020,32041,16046,3,7857571,183405412,138671918,1130580,7,3658,1676,337,4823,4643,2536,812,2,18958929,167504855,86016277,6,120384,96006,32012,224017,192041,96046,3,164921891,89036580,487248813,57345045,6,46784,192006,64012,448036,384041,192046,3,146340243,170920356,73105578,21505032,7,16512,56016,16020,120023,72035,48040,96041,6,27164870,64934223,51242275,83550756,249428585,92884590,0,0,16,23476937134,171369251,3492152302,4720899171,404342125,8127186409,37716310244,355469546,609401068,2286483694,28233607469,449694316,26649250413,1031760494,18927315821,2799451054,2,596522048,463095107,9,3763541091,3019285975,9540335085,19887093987,9869519084,7315306733,11692329577,7266798190,5139295150,4,141718080,22388740,118478723,432638978,12,5237645742,8274920547,381535341,11653285335,31743661539,2038879721,14459614701,29583206627,3610290412,3061971246,4708014702,151088046,5,278197701,91425472,186080324,176171841,137129923,8,7265575331,21222729069,5969704407,14702134765,985397475,1871276589,2576992878,204745646,3,407896128,95915652,127419715,17,2948157864,8075576099,623534892,13033538531,3403670609,2244277335,4118979683,849986664,22660552163,4986963436,5140228333,698255660,5901384172,76417644,22074083949,5027441262,4806261614,4,91769029,301330372,164391681,209386242,13,252129710,2296468437,5210301539,3155109165,2622903767,25903196397,8367466798,15391246953,9197808237,15122209390,4202826414,515341165,4546132910,3,87466181,170605699,143740418,13,2496799534,1522582894,2055206377,13576652269,21828438244,56115591405,8671988009,7131363630,21801437673,8787122729,45016300141,35626351469,21069507438,0,16,3807379875,3921237091,1001747556,20341515735,26215777763,4479378916,35733006564,483870954,50588117229,1708841260,10943867182,3013470761,514021996,6729988717,19849206637,11638123374,2,71505600,171380353,15,8567509411,3080417710,15483857,4326454382,8615364835,36603082980,49670600941,12570761454,1811343660,19590056238,2386848297,38589577773,4923345516,69421935469,7513004974,3,25793092,141085251,27739394,16,19951944099,276132268,4382003630,3319895533,4595505386,2524944620,18793060589,111593772,9483393326,6596229737,12711340653,3624446574,1691589294,17836305261,7040371566,4152658862,2,31187520,86306241,14,59466135,4085485998,2192839657,1785869411,8673424877,11998394595,8143591660,44752906477,3134704173,28521228905,16875985518,1002523310,1858210605,5970647982,2,61103492,345934913,4,1379399127,14471452899,40036587757,19727293293,3,23828804,266886273,72429443,15,7814525347,12848935332,8549265838,6594831342,8700925027,5393437929,1501959661,31833147629,6855362861,16392132910,11714792041,26690312814,6072089389,9949105005,10050317230,2,49582595,37523714,12,934544483,7232808174,3097822679,3951298025,2370274797,3177302252,4103661805,2134063406,9582328425,7368022637,399727214,1029393070,1,272268929,16,1229427118,27289592803,2993607662,3281290349,5254247917,19622930665,2425428202,12597520621,4052035822,10371553576,1024178476,7714171437,701794924,28694059629,4534549102,2635385774,4,19679424,241807876,677625665,29109699]
private theorem ok_2 : checkLeafNats false 21658 G_12 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,74854,64566,8,149388194850051306536001,43359451637617936065680,65238639387380855772197,75892815365020560491662,50633970121896546860401,71767403852330879206452,122346940822179816070258,30417222008149186250090,21,48036,4,4224,8007,8021,8041,192038,5,10176,32007,32021,32041,96045,896073,4,12096,192013,256043,128047,576003,7,27456,32013,32020,96022,96040,192041,96045,48001,4,4224,8007,8013,8041,2688108,5,42048,128016,320021,768043,384047,139,2,70,104,816044,7,17856,16012,160021,120022,24040,120043,48044,206,2,70,110,2688090,5,42048,320017,128020,768043,384047,142,3,70,71,110,2176009,7,57152,256013,64016,320022,64040,320043,128044,224006,5,8768,32012,112022,80041,16047,203,1,99,174,2,71,110,48018,4,4224,8007,8017,8041,6528050,7,412992,1024012,256017,192023,1920040,3456041,576044,6528033,7,442944,64013,832016,192023,1920040,3456041,576044,288016,7,35136,8007,8012,16017,80041,24042,24044,1920122,7,14784,140812,102417,192023,537640,115244,345647,9600105,7,14016,896013,1088016,960023,2688040,576044,1728047,22,815444012,584434089,7249637805,2372837859,8505221608,13626450414,674177836,50404180845,12263896035,2522325992,68785260,54851982445,846619886,57068131693,837363116,6877529581,13495772654,125512234,1538923116,1475394220,3422046893,686906159,2,935616,118720257,34,172032064,5,42048,320017,128020,768043,384047,7,98099200,228185869,106878801,946683671,805935851,100370668,1598842669,57345025,4,12096,192013,256043,128047,7,188222720,1326010319,246283088,88554837,272458153,28842474,126298348,3073154,4,4224,8007,8021,8041,5,125296972,85883599,88010257,109957162,9568175,172033027,5,42048,128016,320021,768043,384047,7,255140864,630754887,217282449,249943573,571566505,35414826,110019116,122880260,7,14784,140812,102417,192023,537640,115244,345647,7,110702336,273142417,479327573,189445463,81758122,112205612,395655599,36865029,7,27456,32013,32020,96022,96040,192041,96045,6,214652875,132328087,136619427,167945384,1073935721,187264876,21505030,5,25536,16016,40021,72041,48047,7,74292032,10659025,52680276,13374826,11394988,9398574,120218543,21504071,5,25536,40017,16020,72041,48047,7,31006976,142285837,414657550,160066193,5865303,99388777,88200429,417793032,7,442944,64013,832016,192023,1920040,3456041,576044,5,164916423,73131596,239663507,137659242,539100398,3072073,4,4224,8007,8021,8041,7,5938432,77807372,71247248,299082902,681115497,117288428,186988397,344065034,7,289728,640013,448016,1344023,1344040,1536041,576047,6,26218576,20288791,15330536,30376809,10151214,22821295,1638667,3,1856,12823,12845,7,46806336,70274769,79248917,213628247,525183913,53719594,21097004,614401036,7,14016,896013,1088016,960023,2688040,576044,1728047,4,105586445,233030800,14578730,116157484,3073037,4,4224,8007,8021,8041,5,327341963,51631255,659031907,618433961,131256876,1638474,2,2752,12823,7,44825536,37561741,931717775,284475728,168332201,104726954,28845420,286720078,7,485184,128017,320020,896023,320041,448042,512047,2,106372840,259324014,3072069,4,4224,8007,8017,8041,7,78724288,584857415,95129552,71195156,81830614,393971561,153271469,409600076,7,293056,64016,384021,960023,448040,896044,1088047,4,46341639,358735119,464728809,26381356,417792258,7,412992,1024012,256017,192023,1920040,3456041,576044,7,88523520,308555655,602641,93998676,474275798,301842473,402591085,129026307,7,108096,32017,80020,168042,312043,168044,408047,2,298469801,215462765,417792265,7,442944,64013,832016,192023,1920040,3456041,576044,7,100037248,18067790,56787221,100796886,244458792,346343785,81504109,3074313,4,4224,8007,8013,8041,5,75030156,72372051,16733015,89971433,140199658,57346319,4,12096,192013,256043,128047,5,400807947,18372877,153401495,50096617,152575530,57344272,4,12096,192013,256043,128047,3,68247703,36619171,36596780,614400271,7,14016,896013,1088016,960023,2688040,576044,1728047,3,937829155,51042602,52026860,172032273,5,42048,320017,128020,768043,384047,5,81324999,971919435,196846185,324633386,515034669,172034308,5,42048,320017,128020,768043,384047,5,220791046,95112401,28062700,611461485,7723375,8274,1,110,2,213498286,87120687,3072275,4,4224,8007,8013,8041,5,361107078,122340331,64113324,272930093,113318126,1638662,2,2752,12823,7,16090816,251828999,134121613,26487249,46599017,73789418,7932524,172032079,5,42048,128016,320021,768043,384047,6,12131856,269524693,36405655,168373994,189874604,277941423,1638669,3,2752,12807,12823,1,42261420,12289026,5,10176,32007,32021,32041,96045,4,664356819,258593111,30423016,10144622,14337044,5,8768,32012,112022,80041,16047,2,147520106,287866926,0,0,14,3633734060,13088203756,3397153891,12881712343,3371345129,686322988,9920706029,885684458,2856122607,6192364074,17408879212,12313852717,4370053997,2278808559,4,373201858,54951745,731441091,79919172,7,1349653612,2106263023,334567978,121183020,5063768877,4617808687,10948885487,7,245251653,113286082,188566592,75170822,922083649,31912131,46152452,10,651559724,1881413091,252859884,1491831023,519584303,14352616109,2988276526,7412005679,4175997871,8870407151,5,41899909,149590208,37891398,355666051,143984196,2,23493292,784190447,7,134998085,74530434,327946624,80109510,58054145,104075587,19611972,17,1600656618,7513732579,4639065576,2888312302,7927367916,49497344237,9200773359,2398685740,9299143215,55360244334,3496893228,28218301229,7051901742,11419212591,22450031469,19864243055,13139049455,3,172785797,112630150,329006721,15,2900242858,756343596,198296556,5103146211,1417799127,9936193000,3586606574,10142488047,3449366762,7528389228,714394284,19650644653,5221489455,2862943151,6102256623,4,7737670,509508611,150403332,240550599,16,7741718991,3713237482,353760042,2469090092,37324329939,2114348012,27117429993,627586282,5373482220,1738958316,902166766,9930127599,3766327916,630848170,1429387948,281258991,2,48256132,319874119,11,3271787756,485697004,7954277870,12378392047,3427936490,3800169002,688552495,5136137006,3438291759,4859382637,8196164463,4,215092165,26566720,6266886,271207425,17,9368732652,3549754477,4160210156,3596346670,5629957591,12743140841,4106229226,2552858862,156715562,5662444079,3522464364,26869787246,1732164207,2117089965,9145137965,4117277550,10975767407,2,124537926,411022535,17,1038644119,741258284,4601763050,844801263,1570440682,1468958190,5769799151,12154898665,1185216748,5102520874,1114110511,1568598636,5215529582,445446828,5361375917,5766732590,647940911,4,208440069,132265792,188618049,202758279,9,4029871575,1020290540,19347683,1479653614,2136169133,1453689518,2283289390,4631276335,9580444655,4,186045506,193206531,56110212,388327943,3,1762433578,64850479,2082601644,6,24492229,71363776,267113670,7470017,95772547,397140231,16,1409302956,16739631597,323961964,4020057559,6299645411,4360300008,2627078378,6768675055,712084010,7975103084,104405676,3160279725,315869870,6535617325,3323013935,7977229295,3,6613314,636129475,19754756,12,8249865175,7407756781,244770287,1454328042,1735936554,7410362985,5457869485,1855150767,76737325,1791425326,2879757103,4287654895,3,43499973,170531778,269839104,18,1247064494,8245318115,8000561640,920924972,1510442220,3207280087,928548332,6016689647,9411238125,481110573,1271741036,267516586,150157995,8541764270,2745723695,12865538927,21960338350,180202479,3,9541506,115446720,53255105]
private theorem ok_3 : checkLeafNats false 21658 G_15 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,76943,69826,4,98702275402244009981177,131422127512361361222675,1813468986138731791397,87262526289467012072495,20,2688036,5,245568,64012,448021,384041,192047,5376038,7,249408,544012,448021,2016040,576041,288047,672048,4096073,7,74816,128013,896014,384023,1728035,320042,128044,5376003,7,264384,352013,448020,2016040,576041,288047,672048,896001,4,85184,128013,128041,64047,8320108,7,154176,1920014,192021,768023,640042,256044,3456046,6912011,7,80576,256006,192017,2752035,128044,1088046,1536047,1344044,7,46656,32016,128021,96042,96044,576046,192047,206,2,70,110,3200090,7,47296,512017,384023,896035,320042,128044,832046,2848014,7,22976,1488006,176012,16042,48044,1616046,640047,1728009,7,56512,320006,192016,416035,160044,64046,192047,1792006,7,129472,128006,64017,64035,576046,384047,256048,203,1,99,2688018,5,245568,64012,448017,384041,192047,5376050,7,373824,640012,448017,1344023,1344040,1152041,576047,5376033,7,403776,256013,448016,1344023,1344040,1152041,576047,640016,5,80832,64017,128023,64042,64047,6400122,7,63808,576017,1792023,448035,640040,384044,1856046,400105,7,704,64016,112023,128035,40040,24044,16046,22,1051283503,35758952877,5743215406,5797389165,675423214,56345681,482743407,63579661613,67877873005,1514841455,1301173616,687715818,22580405742,430810607,1268565488,970660399,1587862064,1478925103,720509744,6854703981,2339752816,12235701167,1,46092288,33,204800064,7,47296,512017,384023,896035,320042,128044,832046,7,798743053,953017873,750363541,212863703,252745768,435474153,94937452,262145025,7,74816,128013,896014,384023,1728035,320042,128044,7,371379665,1290340628,1568610197,3831127,70102568,1320430377,100125484,172033154,5,245568,64012,448021,384041,192047,4,41184977,24749930,38133807,78734768,532481027,7,154176,1920014,192021,768023,640042,256044,3456046,7,381431046,1511499855,419658512,1451418004,1774309781,311817239,162343724,409600260,7,63808,576017,1792023,448035,640040,384044,1856046,7,60734720,407906060,246615573,974369687,798394083,206849322,45318188,344065029,7,264384,352013,448020,2016040,576041,288047,672048,6,218966740,258903127,253536227,527597225,17193578,158964463,18433030,6,20736,32016,8021,72023,48046,24048,6,103732614,2308500,22513187,97406121,50478829,17126895,73728071,6,85056,128017,32020,288023,192035,96048,7,26714176,58373581,96811349,278864035,510561769,22990122,154684076,344065032,7,403776,256013,448016,1344023,1344040,1152041,576047,5,272895511,180675562,15427500,706571054,260891503,172032073,5,245568,64012,448021,384041,192047,7,886292422,279145996,212964368,51607011,650263464,792639145,152058604,86017034,7,73152,64013,160016,480023,288035,192040,384041,4,28689571,179286057,22326570,81106607,1638667,3,1856,12823,12845,7,33318656,265800262,173948108,256837326,165689047,676483433,28257258,25601036,7,704,64016,112023,128035,40040,24044,16046,5,35292941,383056654,431678819,86008684,169848367,172033037,5,245568,64012,448021,384041,192047,5,106053972,58092375,377194851,465771433,38267887,1638474,2,2752,12823,7,81425280,142073606,135266380,285124686,19873251,240632105,35916013,172032069,5,245568,64012,448017,384041,192047,7,45800320,507740486,241143501,1455701523,446469417,239549100,1196265645,278528076,7,190912,256014,1536023,320035,192042,512044,1152046,5,265661583,566718999,23796461,332843823,167008112,344064258,7,373824,640012,448017,1344023,1344040,1152041,576047,7,992018758,562060368,709829777,360018325,529776424,699411881,129391535,409602307,7,296384,448017,1536023,1984035,1280042,512044,1728046,1,269681197,344064265,7,403776,256013,448016,1344023,1344040,1152041,576047,7,58674944,40613264,152891797,126669475,830793513,181035692,218285869,57346313,4,85184,128013,128041,64047,6,8513996,118279827,165935447,95771885,75383279,148572144,262146318,7,74816,128013,896014,384023,1728035,320042,128044,4,51165965,3493226,17258348,211026479,262144271,7,74816,128013,896014,384023,1728035,320042,128044,3,197404311,87344234,94800748,25600270,7,704,64016,112023,128035,40040,24044,16046,3,449607758,887341475,239199274,204800272,7,47296,512017,384023,896035,320042,128044,832046,5,94414605,619981027,268467690,270735663,83420848,204802308,7,47296,512017,384023,896035,320042,128044,832046,5,108650769,138407572,70275689,1117484397,12690288,8273,1,110,2,101667946,762592558,57344274,4,85184,128013,128041,64047,6,369019526,417925987,126590634,41123244,557597614,237409583,1638662,2,2752,12823,7,72739968,240036742,156340432,47625108,75300204,104042925,60492271,532480078,7,154176,1920014,192021,768023,640042,256044,3456046,5,72283221,290540439,143672362,14192364,46847407,40960269,7,74048,44812,6421,288023,6440,12844,121647,2,29600682,29144492,114689043,7,129472,128006,64017,64035,576046,384047,256048,4,55836174,252940695,99956458,342313326,344065026,7,249408,544012,448021,2016040,576041,288047,672048,3,36320163,53363756,238109231,0,0,14,62443948,1268425815,3118244963,986604652,19834009047,3119371754,5307192816,1188542701,6334556398,562718959,7414794480,859200108,1233398447,1988856624,3,63077057,29925442,57553536,8,15567885783,2113738220,1030199530,4282935532,381065902,562027312,9717562351,1409014768,4,345711299,74407233,375031554,232079616,11,2413703575,1712957667,5412391148,1532381808,600054442,3392383662,912554798,5152070511,14236593135,11301923824,2625420336,3,83389699,100884929,17560066,5,9014646250,2399897068,944040620,606878383,2669345775,4,104956803,90053377,9002498,16558656,17,26669646253,10394956206,2081702691,470299695,103978092,5261657390,15558092247,51741529571,5003945450,4335801836,14022846702,11419171055,10132724397,574491437,507943726,1197009712,1463036911,3,96561603,189318146,550076480,17,710517552,70411370,764650608,396133731,2075145699,1172457706,951548140,2446248175,8159701615,113674924,4802198190,5098711919,8500824944,2668215215,14001974255,9316031472,1922366512,4,7932675,39157953,11906178,14337472,17,7684129583,4194808816,452105327,14125983191,24714659311,8963016176,5707852010,25748793582,3567913644,6453815981,10940426926,1818655534,4248320879,2391350128,8793418735,9406368752,809393200,4,73847491,642497,56425666,520487744,14,8320103895,298382826,9229714926,4317890787,7507798252,222100010,4808792686,724150956,4244122286,4297611951,265956144,5623159727,2697247727,2684705776,4,28431619,53226241,12624834,40582144,15,7674467287,226911344,13327316439,26974414317,471238127,889992688,17687054563,28977084654,9701206255,223292076,16660843181,171334318,1711041328,2700303216,14582197167,3,161933635,79726977,157537792,18,8176734639,13374256,464458604,476906967,2130879978,3264955884,16827917806,9877113059,9334696172,2640439535,1970879084,1086188204,6530083502,3057646255,3337812848,11095772079,2241387440,3674508271,2,151545283,57676482,15,650838446,2369041495,2829427951,1925387735,22460646889,5728232938,8262198767,800000227,1616414956,1454803628,4973619886,3690941296,13179206639,12211178480,3419835440,3,24759235,421888130,80931200,8,3022980588,6831192291,906848490,2225617132,1849850542,1691995055,446315503,421878768,3,317588163,487859137,79544512,14,677581230,351966255,1634948567,5709800940,2598582895,441674410,335284908,5333502638,521866030,3431394160,3135384495,11408620527,7742176240,680094768,1,473288130,12,2381317207,1234626026,3199538672,2078968042,2986055916,11041454703,3352119920,12556044974,218196780,25429384110,988670959,241581040,2,109871937,79495042,20,2735190819,6547121070,461669295,3054564272,3784492079,284836972,16545998295,27322783203,1476675050,6520579564,70682861,13500520686,15403264239,4206819568,438590124,12280806062,537422511,5984230190,700082992,26772458414,1,312829634]
private theorem ok_4 : checkLeafNats false 21658 G_17 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,122868,0,4,1821670478675914216501,78362662887279001476180,77306296252401245537427,108506538498592386018600,20,2688036,5,245568,64012,448021,384041,192047,2688038,6,151488,64012,448021,384041,1344045,192047,4096073,7,74816,128013,896014,384023,1728035,320042,128044,896003,5,53824,128013,128041,448045,64047,896001,4,85184,128013,128041,64047,8320108,7,154176,1920014,192021,768023,640042,256044,3456046,6912011,7,80576,256006,192017,2752035,128044,1088046,1536047,10048044,7,382272,1024021,896042,416044,4256046,1408047,320048,206,2,70,110,3200090,7,47296,512017,384023,896035,320042,128044,832046,2848014,7,22976,1488006,176012,16042,48044,1616046,640047,1344009,7,56256,480006,96016,128035,32046,96047,160048,2688006,7,151488,1344006,64012,448021,384041,1344045,192047,203,1,99,2688018,5,245568,64012,448017,384041,192047,8064050,7,603072,1408012,448017,4416041,1344045,192047,1344048,4032033,7,340032,416016,32021,2208041,672045,96047,672048,640016,5,80832,64017,128023,64042,64047,1536122,6,23616,192017,384023,64035,448046,128048,1536105,6,19392,192016,384023,448035,64046,128048,22,3862814765,1919053871,655745425,3491103152,1807782703,2366940013,17951798254,1259316271,171062371,2062636397,7057655278,3118921199,4478097642,2513397999,2940635757,7078603374,12151408,1569491629,433756848,3435305839,964995952,1044421616,1,179587456,33,204800064,7,47296,512017,384023,896035,320042,128044,832046,7,151040192,124741196,80458452,301349911,528404457,74019564,284338989,262145025,7,74816,128013,896014,384023,1728035,320042,128044,7,212351104,395903948,112547601,26104855,1279817065,232370794,161510892,172033154,5,245568,64012,448021,384041,192047,4,131842729,135213418,454271341,206941359,532481027,7,154176,1920014,192021,768023,640042,256044,3456046,7,251928064,242154385,562972629,910295145,213966762,178128044,272022383,98304260,6,23616,192017,384023,64035,448046,128048,7,72337856,708908998,220629324,465272846,934599575,60200620,436500654,57345029,5,53824,128013,128041,448045,64047,6,425610246,46833169,4730327,1164404521,86528106,339128112,24577030,6,27072,32016,64023,128041,32042,160046,7,60521681,96054868,129138773,486704035,331293737,65594797,86890544,32768071,7,35392,128006,64017,128023,64035,128041,64046,7,568704,493440334,470904724,221844439,253101993,56508138,438782446,258049032,7,340032,416016,32021,2208041,672045,96047,672048,4,17846732,23339411,41060138,268798894,172032073,5,245568,64012,448021,384041,192047,7,64235200,378492366,79323536,34974292,154984298,792767661,94051503,28673034,7,26304,64016,128023,128035,192041,32045,32048,5,228058822,386598441,9620586,208234478,76229679,1638667,3,1856,12823,12845,7,8751360,652628047,199993488,677206355,264963351,150578921,88450666,98305036,6,19392,192016,384023,448035,64046,128048,7,4513152,141035984,7393941,532543075,12715881,39719855,175623856,172033037,5,245568,64012,448021,384041,192047,6,351895558,10402708,11716951,155370019,779828009,56234032,1638474,2,2752,12823,7,79016640,8395664,714707539,117929257,13898730,77348844,67239535,172032069,5,245568,64012,448017,384041,192047,7,111962752,110337808,114442133,239385961,86583338,718467693,295379567,278528076,7,190912,256014,1536023,320035,192042,512044,1152046,4,566325903,99562007,466479785,86976943,516096258,7,603072,1408012,448017,4416041,1344045,192047,1344048,7,117916032,10394448,94118357,123867049,250694058,1226197997,62762287,258048265,7,340032,416016,32021,2208041,672045,96047,672048,7,26784576,63277260,729398286,216684113,640205673,130613354,1063795437,57346313,4,85184,128013,128041,64047,6,137983630,2395856,654741,283336087,235264426,172940080,262146318,7,74816,128013,896014,384023,1728035,320042,128044,5,80158733,231147561,189017770,37636335,76315056,262144271,7,74816,128013,896014,384023,1728035,320042,128044,3,644324195,96814895,63668464,98304270,6,19392,192016,384023,448035,64046,128048,4,144977296,456743011,225004650,44240880,204800272,7,47296,512017,384023,896035,320042,128044,832046,4,391834758,478128745,137705386,646800943,204802308,7,47296,512017,384023,896035,320042,128044,832046,5,270489041,250104791,972669027,186031662,58528752,8273,1,110,2,181977130,585049006,57344274,4,85184,128013,128041,64047,6,34206668,106827091,97687594,374866605,318062958,220543471,1638662,2,2752,12823,7,75831104,21153677,86817999,27799060,11765801,265631338,262968685,1640710,3,2752,12806,12823,1,207422307,532480078,7,154176,1920014,192021,768023,640042,256044,3456046,5,397415127,125337898,24427500,267208110,112630576,69632269,7,126464,80012,8021,488023,16044,208047,8048,2,39630634,127209072,172033043,7,151488,1344006,64012,448021,384041,1344045,192047,4,18560270,26321040,158822954,378983150,172033026,6,151488,64012,448021,384041,1344045,192047,4,2550096,238137687,247773353,113349552,0,0,14,25126367661,1564603735,330757591,22570722793,15247357422,2277972202,3910035693,47039510766,13589912175,7497939568,692325038,18704010093,8614759280,870046704,1,211891585,7,20250592727,9221866990,1045924463,2800405162,1207044784,6489037744,3966028783,4,377375746,423933504,46657601,145547843,18,1933603882,1667249251,9224221806,14266299875,9221301738,6076528110,1218124010,7014734064,3526998633,765348458,13239773805,16653711983,4458465966,2563078832,3032071021,14448802736,9595939823,588250160,2,607774144,482327363,9,1810720215,39695850,3307148782,10584004835,851516074,5296487086,1803123376,9704631149,515328944,3,215567552,97175169,96387075,17,3520557457,53884338583,55516152227,992223661,7472034903,15936980067,5701276782,52546938327,99233342947,45687436782,7740941808,22311000301,22854461678,25556077165,3181595248,20287888238,14745471920,3,393323010,146559809,55270723,15,8693567913,823387619,10121917930,13512824302,7933917418,10940467440,12549331565,2401958510,15034038895,2931882608,5904464560,4768140141,8268835695,10546310064,9360817135,2,55483074,413513219,14,79001768366,791598122,580990442,2521990640,15455566051,14320212202,17263499882,32410929774,9671342703,3094317680,6192843434,7376870064,14216711088,4332006383,2,200303554,609554113,16,2096653354,6466651184,5009187939,10187363799,28045997539,4287018474,23654233582,9585187050,7956027628,48920520942,11783866986,21662001774,4618480240,15023717038,788949680,9137191856,3,199256066,109300352,252238275,16,12143362467,9881428397,17610674606,1407743085,4144031088,1652757987,21930079721,14621849833,557164778,18427062890,50211867246,15537592944,1703787183,2198751920,29670284142,3948354479,2,275476290,752087617,18,6554362800,11431359470,8954242531,521201130,13122700782,17493510371,2558429418,2129873136,8265132650,3869846127,4010781296,20424891053,6120647342,2562034352,49753291629,7556389807,5958446000,4912864239,2,121988992,98845507,14,2911102062,1375225315,10227533290,22302320867,12011903210,17595480304,19825158761,13937258,10904390255,1371503274,4324940464,2519665582,5828168687,635092016,2,12871104,259170499,7,13275649507,4106360298,5904419050,2595621104,1193695856,2321590960,16521415533,4,210205698,192017536,556411265,161708355,13,609199466,1488229847,1079629283,2633050352,22517570153,12742429290,32422103662,29397551727,730180270,7267855024,7653317551,980974512,8605965295,2,69714176,310723075,11,180941801,10336499177,21842630125,5645023466,27838634601,6428162666,17987717743,13137095341,1419033262,842123951,4291824623,2,76112512,115265219,18,1948463918,971932528,1417946160,13839213678,852653527,12154541545,8498832877,515556846,4797192419,31224625385,501000431,9566091882,4486785648,1410054829,4304894638,91261615,2902530736,17065372590,3,17737154,333358208,119022787]
private theorem ok_5 : checkLeafNats false 21658 G_18 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,318580,43055,6,123120274189510468672872,29291808717153791044977,57065930429433832412366,130864669660743885917290,39375817919971584402753,37999458801848236074145,23,128036,2,11968,64019,25638,3,1216,12839,12841,384108,3,3904,128009,64021,384090,3,3904,128009,64017,179218,7,15168,12812,25617,12822,12840,25641,25646,203,1,99,9984073,7,173248,128009,896016,1152023,5184035,960042,384044,896001,7,84416,64016,64022,128035,64040,128041,256046,768004,7,67008,32012,51221,172822,57636,172841,76842,10246,5,448,1292,3862,1316,3881,15434,4,1856,2569,2572,7715,206,1,100,142,3,100,103,110,174,1,103,640009,6,17728,64016,128022,128035,64044,64046,120203,7,1809,28310,23011,21288,3564,7021,8878,25635,3,1216,12840,12841,192003,7,10816,32022,32035,32040,64041,32045,32046,1920076,6,38592,384009,64016,64021,576036,192042,204844,6,4928,38421,25622,12839,25643,12844,1344012,7,38464,128021,320022,288036,64039,128042,96044,25714,3,1856,12823,12845,26618,7,2762,3788,7383,8227,2984,1516,685,22,1874587693,1282469934,375706412,16261739309,943420451,4783518756,1007461485,383509740,6487840110,2114454947,1546126765,8367453614,2658248931,24869353700,12559071469,44302362862,3889580328,1906436654,1118235244,11170323053,4500241069,8878316270,2,95430592,6146625,37,24576064,3,3904,128009,64017,7,207442688,440527052,267957009,89414120,778948841,87150252,1440722798,638977025,7,173248,128009,896016,1152023,5184035,960042,384044,7,327878592,92361292,174771153,207806551,256720361,163980778,17751084,11468866,7,15168,12812,25617,12822,12840,25641,25646,7,121985728,56876432,97645846,176500195,191148004,922516263,934310889,8192067,2,11968,64019,7,162345216,268036368,69481557,145141348,40211946,155675819,1080786029,24576068,3,3904,128009,64021,5,137429710,64286933,347357335,61743658,46149420,8193029,2,11968,64019,7,1157248,78387798,452611939,94108388,127370153,75334317,240630126,8193158,2,11968,64019,4,21196688,428653459,7744617,738304494,1696007,7,2762,3788,7383,8227,2984,1516,685,7,15356160,50285265,386352085,353142167,364255337,227994090,143558892,24577159,3,3904,128009,64021,3,93371299,235343146,91578604,24578311,3,3904,128009,64017,4,1539198179,344514980,63626349,406034222,1695816,7,2762,3788,7383,8227,2984,1516,685,4,294930199,680208739,6108778,45297132,135169160,7,832,128009,320016,576023,576035,288040,96044,4,130679319,1130664803,133365162,155378412,147456073,7,81728,544009,64012,96021,672023,96040,192044,6,16330316,151612627,164257239,109158313,192346733,50085934,135169033,7,832,128009,320016,576023,576035,288040,96044,4,690256078,9806807,146774442,90609838,10506,1,110,2,42671573,29792487,86017035,7,103104,128016,32021,192023,480040,288041,288046,1,16430637,1638476,2,2752,12823,7,40611136,184762513,1160878867,8503254,72505641,145911274,199931310,57351180,7,84416,64016,64022,128035,64040,128041,256046,1,33718638,98304077,7,150848,256009,128017,384023,192035,384041,192042,3,24254184,22615788,242438701,12801,1,110,4,75452236,5643413,83546263,3555244,1638670,3,1856,12823,12845,5,281996940,62084757,214697764,827128937,92435949,57345036,7,49728,128016,320023,256035,128040,256041,64046,3,113169251,43602025,27552941,24577039,6,24768,32016,32021,96023,96036,96041,7,25296640,129454033,151068950,118906211,10035304,342998185,358393198,122881040,6,38592,384009,64016,64021,576036,192042,1,50097710,1638671,2,2752,12823,7,55697344,183068617,198204752,47278359,179994211,30708330,111889196,98306319,7,150848,256009,128017,384023,192035,384041,192042,3,3949347,28571114,277471214,147456273,7,81728,544009,64012,96021,672023,96040,192044,3,127635852,1101394605,752108206,1639442,3,1216,12840,12841,1,219856750,12288083,4,11072,64009,32017,96041,7,20573184,208056464,115899094,676145827,1141640169,167657130,306204076,1638484,3,1856,12823,12845,4,78812439,544821219,33728492,32993262,24577041,3,3904,128009,64021,7,209060672,94664145,741069845,45517219,6403688,417250473,187077165,12289026,7,10816,32022,32035,32040,64041,32045,32046,6,15020622,264404503,524203747,67119658,47049132,700065966,24577171,7,27072,32016,64023,192035,128041,32042,32046,1,65622382,40960277,6,17728,64016,128022,128035,64044,64046,3,39879715,48641260,315590894,57344278,7,84416,64016,64022,128035,64040,128041,256046,5,61441942,57186340,65326634,106380205,156483310,417792262,7,412992,1024012,256017,192023,1920040,3456041,576044,7,58906816,103403340,95584597,540014038,1014263721,33338666,164551468,86016259,7,103104,128016,32021,192023,480040,288041,288046,5,346574103,12559907,4272106,5757100,252513006,0,0,13,10258789143,1456309354,12150023406,33139246446,2061125098,34561353956,11219757290,4421540076,4924717676,31259478638,4177283756,15752784558,151305292654,3,51160385,72029506,530104835,6,3257173038,9557673431,37981119971,25970169325,1851881708,13820115182,3,237144129,781428740,784439811,12,6405662179,24258861283,3599526116,5948066026,1860462828,10287323438,1361930792,17713855021,23267203694,4453292718,13048620,79446113134,3,104438018,912721860,103858499,10,397272535,14701270499,1853765100,12497762531,19588471022,470502058,79104812,24713022317,115620764526,9739668398,2,178147521,328659843,18,22495343395,1154053228,7144686702,60241065443,6564546028,3254965741,25301628398,14417209577,23756708074,44577716461,14788176110,6121785644,646957738,1087970093,310389550,26014858093,12970314606,6139194286,2,203670209,482721475,17,4125766888,28653769965,41600263406,526390636,7625483694,10854000087,7533241827,8114034915,8848353514,27108661550,5325896174,10160040489,7200774701,1346308716,8377936558,19930540909,83345595246,3,283195458,764536068,12947395,15,34867430317,5700682798,21757613422,34952336867,14606673384,653207020,5845226990,3804211436,12163369197,187419244,3950803629,23104015022,19625364205,1786198829,6366247854,2,518051140,502745795,19,4615852067,19281949475,365241452,2017256803,14540141998,19066373603,3998021100,25541731821,75864279268,12384159979,4634732781,7871097132,10643499310,2188593646,17701939757,20293053166,5265578797,17644870509,75307580270,2,262208,211523201,17,2526999319,2815324972,3377955875,52339818,10815395054,199447916,1417254254,658413015,1490511340,7049877731,4512487722,13686630702,4585810540,1489885806,62913194,1296165548,9486379694,4,50486144,184027649,97351106,176945155,17,1064694551,15111910632,33915364590,8865326510,1357325799,12051453421,9366825187,18270574820,3221043434,3796371756,12533086510,15405205998,256596520,8269097517,1082235500,10999753390,60911000430,4,33122113,60777922,192420228,146450691,15,13570581742,3238888878,13652051415,20231587309,7478397155,16251369700,12402612458,64149740,2565966124,21529954798,20266932781,326834858,21661244269,1509145454,40191548334,4,80372805,78951233,570332290,279365955,8,41632216547,598259180,16248670435,1541044460,13968025837,51104651502,558766764,63703210926,3,7029441,276106498,552668163,13,32313763054,3003905517,10426058979,12934015204,12570294506,26518096366,11570117165,2159213228,24093473454,56990508,7835396973,66002856814,14098406318,4,99134272,156750658,422462212,163770371,12,12012561198,20797957358,13518509421,42194867693,4236327146,2112182824,24843446894,850578093,268581550,302328620,52075740014,33086000046,3,16220229,123492225,142627843,15,1424675748,216384429,2190218606,9755850199,4971644396,9837975780,3163588841,5530982634,17116256493,7451842798,692984106,2064951916,1636403882,411011756,164109102,3,135872005,11502464,122576193]
private theorem ok_6 : checkLeafNats false 21658 G_14 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,0,7,64242379777303780430911,20840234598558319801380,115403729209654115302504,40459346591357587112998,19755525734760963284029,109047387585546217469042,124837079938375769207882,19,480003,7,25152,96007,16013,64020,96040,48041,48044,18816090,7,261696,3008017,512020,3072036,384042,3840043,1920046,48001,4,4224,8007,8013,8041,142,2,70,103,240038,7,11136,48007,32017,40021,48040,24041,24044,384009,4,9792,64007,64013,128043,752748,7,12864,5136,104981,122916,15402,153643,76846,48018,4,4224,8007,8017,8041,576105,6,7488,32013,32016,96040,96043,96046,6272073,7,85312,1088013,128020,1024036,128042,1280043,640046,139,2,70,104,18938,7,3985,1813,407,615,2920,3115,3118,1232082,7,96704,248017,40020,32023,48042,104044,136046,25648,3,2752,12807,12823,1689606,7,95424,192007,243217,140821,384022,38442,192044,384044,4,9792,64007,64021,128043,203,1,99,206,1,100,48036,4,4224,8007,8021,8041,21,2968695185,4495987118,296772076,12271956461,8601449197,14951166947,1106781165,89965649,1498256483,457897070,7352936682,2373875950,91433452,417106474,3520494124,8035048045,781105836,1610689197,1521867500,644479788,1254529966,1,111329152,31,48169984,7,12864,5136,104981,122916,15402,153643,76846,7,194225472,481863565,1075249871,678974867,690112407,47680682,543639659,24576257,7,24768,96007,32013,32016,96023,96040,96041,7,57762624,4624142,99443415,14086371,525975656,829099113,260058922,1204482,7,3985,1813,407,615,2920,3115,3118,7,68356160,329524177,359690965,885122391,67609514,894480363,149861356,1638467,2,2752,12823,7,33339776,88992785,180030869,139349988,90299882,163182891,183524078,401409028,7,85312,1088013,128020,1024036,128042,1280043,640046,7,238719110,571336461,2631990799,528809749,817547623,495569897,254276522,454656261,7,457536,1024017,128021,3072023,1440040,576044,96046,7,80654528,181663953,194058837,318018153,120179882,104170220,49731374,1204226306,7,261696,3008017,512020,3072036,384042,3840043,1920046,7,24860672,387999825,22013012,187237923,118670762,41793323,218926126,3072070,4,4224,8007,8017,8041,7,104591488,37483022,40286676,69245783,620417896,764054313,221120362,401410311,7,85312,1088013,128020,1024036,128042,1280043,640046,7,170623693,85998484,270939479,54783400,179765354,331321579,148347374,3072264,4,4224,8007,8017,8041,5,14593670,166336163,258750440,172600746,21869228,49152265,7,46656,192007,128017,64021,192023,192040,192041,7,101074112,177516295,105269969,97061525,150644950,567293929,50842218,1638666,2,2752,12823,7,37449728,212153037,127329172,328155815,458913128,26773481,272719594,3072267,4,4224,8007,8013,8041,5,26129094,24276003,300694628,349671787,25738092,24576076,4,9792,64007,64021,128043,1,2843308,15361033,7,11136,48007,32017,40021,48040,24041,24044,4,203865863,204947475,63540586,202078125,48170114,7,12864,5136,104981,122916,15402,153643,76846,6,302336533,144600426,251362667,22673196,573142381,77435054,8269,1,100,1,44826221,327936,3,192,2583,2603,5,218635079,526633999,16670231,805418153,55494954,327758,3,192,2583,2603,1,197527239,78848079,7,96704,248017,40020,32023,48042,104044,136046,7,16569287,251528333,508670095,371077715,107863319,62016681,4889450,76801167,7,96576,152013,80020,24041,48042,96044,144046,4,51313099,53661839,4723240,46397678,3073040,4,4224,8007,8021,8041,6,247289542,86221455,17171220,128129763,62121256,22897772,473089034,7,617664,256017,992021,192023,288042,624044,816046,6,279669775,93957715,106128279,39902889,42315882,85527980,36865038,6,7488,32013,32016,96040,96043,96046,7,226606221,87275600,76280593,199569770,992242795,120922796,276342126,24577041,7,24768,96007,32013,32016,96023,96040,96041,4,240956551,71250407,9661420,3112301,3079171,4,4224,8007,8013,8041,7,953088,566108559,300300245,202655722,27077676,110624877,104901358,3072065,4,4224,8007,8021,8041,7,47159168,384297607,461632718,145022868,298594839,264393257,37211434,9217027,6,9792,8013,8016,24040,48041,24046,7,5617536,505589455,181280724,639724968,47020137,137005226,166024684,1204224082,7,261696,3008017,512020,3072036,384042,3840043,1920046,7,108263616,165284237,776887823,87503120,199485206,131568040,79452332,401409170,7,85312,1088013,128020,1024036,128042,1280043,640046,4,271501895,675816459,137948008,434837934,48169031,7,12864,5136,104981,122916,15402,153643,76846,6,63822037,123862378,320600683,59487532,119772589,44076142,0,0,11,2157716561,834630762,1150203246,5034771944,5557474795,33221162,3460012588,24098200109,3621051054,27971804014,3961199534,4,217489985,230067138,304530883,2058564,8,29307192301,8955954285,1740315178,11086380,753044142,49933102,39184505710,377711534,4,232887041,165087682,795602115,69403268,11,4133904874,4837503468,1645783278,4462897709,734444078,1607826090,4034292396,35273235181,2279488238,10308287342,5287676846,5,98836609,140312514,42694403,81652164,282114944,5,2356291053,847977002,4388866734,8916786030,2174163886,5,51675393,74640962,453187267,108553924,86192896,15,8017298388,6542148590,970221032,1919952366,6387001578,1912367658,396839468,639326892,7985146541,4963326700,60206054125,1756003117,1149971246,34896460653,12950276974,5,12532357,70038785,55474626,56526915,428407488,17,23207059915,2772476371,10922639849,4903784940,55259792105,3546317775,2631804136,2793223404,6653830632,1848223212,1271433769,414218794,5194209838,242219625,1753827948,1047636652,3153746733,3,75619713,55279299,195754944,15,36468240847,1311519191,44113543661,19502011117,51808646125,23058122990,1306667500,744806954,1186032172,20934064685,64857143917,1597053614,10760870636,1347734254,395467564,3,331681409,39180486,96909124,14,7920800493,5583971309,1647698926,2425283665,4270482926,10452207850,2877839914,10235570732,29750475309,35691711085,5507066540,3875953454,6484859758,989748142,5,26733253,171194497,152528770,22244100,161763200,18,20775449039,14992552407,1061380586,42454745581,14377722798,20357317591,816014444,2085078250,13864461802,11008251373,11861010670,3784813098,8875014762,42991626861,3870735084,3593718510,1658211118,5413714862,4,288594118,17728386,27197187,192951104,20,102191149,2258100707,2896876397,1238942691,1314612460,3044488430,10057090349,1888556373,2174543340,24544617965,4481366250,9469974765,22158354989,4358134381,353184426,880573099,318872236,2891332270,184576814,1201322926,2,200030401,9405188,11,12534682063,13790781929,8977959146,8918563054,5238438442,1730402988,715360942,8121719534,4295732013,1156373294,6536268653,5,460785729,134907654,75803010,266932996,85381632,3,3811907822,2182732330,2473360173,3,19646210,80898308,445852480,14,16901984745,3873395180,8698667756,11174298349,2583999703,36547564777,4356298986,1953536554,772475436,502192748,824732333,562240174,274078510,9835797358,3,465317185,120005446,26660612,8,7695860142,1240552426,4275741806,3015268586,4286576878,3063372460,5419363117,2494495534,4,109633990,127412418,45836419,187083716,17,13910205422,1176028241,1911395434,5516244206,21516297704,11647129070,58783980,12942989549,354577066,3163273899,1773742765,8954006190,3542338284,27519638253,2456345390,17094929261,10174667630,3,85775813,186245057,36272962]
private theorem ok_7 : checkLeafNats false 21658 G_21 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,32511,0,0,18,243203,7,15808,76823,83235,64040,25644,44846,70447,6490,4,192,3235,6445,3247,13056001,7,1335232,832016,1728035,1280040,512044,128046,4672047,76814,6,1088,6435,32043,6444,19245,12846,272038,7,16128,16021,96023,80040,32044,48045,56046,2057,4,64,547,1064,554,16108,3,256,8014,8045,3218,4,256,3223,1635,1646,13289,7,2958,848,4311,3171,2344,2027,1199,384073,7,5952,32016,64023,192035,32042,64043,32047,64011,6,576,19235,12840,6443,6446,6447,51322,6,704,12823,12835,12840,38445,12847,32082,7,2496,19223,19235,3244,22445,6446,16047,480036,7,43904,88021,72023,40040,16044,40046,56047,460878,7,448,166435,38442,102443,51244,230445,25646,203,1,99,742444,7,18112,128021,64023,89640,25642,243243,51246,128006,6,10304,12823,12835,12844,25645,25646,27,12767195171,9921191976,5917388844,13336698925,305831982,22433878063,2248504238,16204616744,3307934767,2784118125,51523790307,126008321512,5185222127,46456453347,59661584616,520812780,24399730926,19153565935,6195444266,435485228,56238717486,6196751086,232221484,16238345005,5309958959,19299801967,88472494,0,28,1025024,3,256,8014,8045,6,283086400,843451287,1610841960,664256170,378487212,47323118,307200257,7,395712,320016,224021,1056023,1920040,288044,1728047,7,37875008,104255767,234863779,980729832,404921516,1917094125,2605483375,3277058,6,704,12823,12835,12840,38445,12847,7,107476608,904896206,373333,605253271,37715370,2085356,1216469933,1638467,2,2752,12823,7,112659904,93591061,171178583,6558058,50457836,38879662,173737455,24577028,7,5952,32016,64023,192035,32042,64043,32047,7,291147392,587483811,704720296,307001644,976728557,137955182,1254335535,12288261,7,10944,204823,76835,32040,12844,25645,57646,7,74141376,63263509,468612759,107043304,196036652,1317301741,1144017711,411906,4,192,3235,6445,3247,5,2860266723,1307015912,525362092,3968698733,3237517935,204870,4,256,3223,1635,1646,7,100059648,127985557,130614679,232092072,257167468,206081262,612634159,24578311,7,5952,32016,64023,192035,32042,64043,32047,3,148819479,493816163,482711471,205064,4,256,3223,1635,1646,3,5891946,4221100,84630319,24576265,7,26304,396823,76835,128040,12844,25645,153646,7,90913600,668562455,896882531,494260008,317669804,510729390,944304303,1638666,2,2752,12823,7,90132032,115463120,25538709,522034723,24327272,91116074,166244718,835584267,7,1335232,832016,1728035,1280040,512044,128046,4672047,1,55642926,47513676,7,18112,128021,64023,89640,25642,243243,51246,1,156628205,17409033,7,16128,16021,96023,80040,32044,48045,56046,5,641533397,1479978,116027692,58853933,214851694,1025154,3,256,8014,8045,1,196937903,409677,4,192,3235,6445,3247,7,218740544,40161424,389940759,210670248,50643244,183633134,1137166575,30721161,7,43904,88021,72023,40040,16044,40046,56047,6,379075671,506808483,588271272,32639724,1657738669,1686457775,15565830,7,15808,76823,83235,64040,25644,44846,70447,7,31170240,375478805,515647959,2286293859,336895784,258183597,3131488239,30720065,7,43904,88021,72023,40040,16044,40046,56047,7,131546624,174588880,820534691,223576040,168580460,152881390,177936111,307201038,7,395712,320016,224021,1056023,1920040,288044,1728047,5,258835029,1634455,34027434,62987883,2738797,30721039,7,43904,88021,72023,40040,16044,40046,56047,7,3133568,364188622,71808151,783568163,3223272,22041836,748440367,327936,3,192,2583,2603,7,875072,83381845,64657559,1270517672,585144364,4118626349,3675317423,835585158,7,1335232,832016,1728035,1280040,512044,128046,4672047,5,106351075,559405800,127245676,1966933613,75300398,2048080,7,2496,19223,19235,3244,22445,6446,16047,7,47076160,134309264,26940695,351638051,88349096,72910764,306292719,24577165,7,5952,32016,64023,192035,32042,64043,32047,2,282383319,754005743,204801027,7,204224,384016,1472023,768035,640040,256044,704047,5,5615779,137174312,52796204,946197485,687877871,844817,7,2958,848,4311,3171,2344,2027,1199,7,7489472,261775696,92673877,143259927,1284966307,147719786,521324587,6,107980268247279,96319831415343,117936627227439,725995462478701,2085042470427503,1052099309972463,0,13,12317791151,15906481623,2098968035,2699179496,3541198317,1677883626,2961484011,20914219245,1712437487,2459437608,12091714093,15759530543,4494093103,0,11,17962141143,67692501229,13230262828,12498729517,9811561006,7227132716,58873719597,40691850031,102343584621,185011118,16088394671,0,13,4705735727,10907391447,21553314344,10383452716,78299220525,71851280943,4175440684,2748037933,3753573166,28387367727,50372094829,2341903278,18668960687,0,19,3438171607,4821050851,21866354157,19973031407,31482652899,109086800109,104944429295,16863615528,10005613100,114258942509,1649932846,57559534127,370821932,27090295597,1181854511,158637079405,189111466863,769457070,29761854447,0,20,143922659,15316863203,15664453864,16468494572,152123386093,85468227823,12052597288,17692477996,95919163949,253196846,60247939631,4780436268,52060531501,37450230575,83243359085,6010915694,63805696879,1890814894,4227648431,37540826095,0,19,3605783907,6623765987,5830354408,66017785325,3248486636,58690599149,27950225647,15843940904,16219064876,101125437997,103408642607,4639107884,29144501037,2977647406,46645230383,117687868269,180387089263,3689384878,83080526831,0,19,59590112173,223911699375,48781329891,15041775080,7233533420,3720361453,1475872239,31764007139,19694057706,41278826731,5226822186,26703108651,4638255788,29356202669,18732735212,147249203949,142238362351,113638234991,68645465071,0,20,318496815,2700469615,14399608279,16435611875,7660701928,13097261292,83001366765,7872649454,41206979112,24680557100,277788277293,127881828911,2849479468,76682263341,1201703726,30850599727,437195328365,250063726,442233535343,14642772911,0,19,14303991267,4277667311,21527554275,12871973096,5669607660,94593390829,82851436783,30146898472,20109670956,224513145389,126503819823,2287119148,83638283053,28367002415,279395908461,12898061166,356938668911,2399517614,35204901871,0,21,15051810159,166364349933,20979411171,7971997932,67321604333,13614893294,15274977832,7506901548,87618243117,13155007022,54300219951,5482056363,5643520747,52828842735,19353463597,4182162222,23769115439,96696294254,56210447215,96291758,26161937327,0,18,3780593007,18405045731,17069786605,30307272175,36402862315,159765625069,85570964008,71597959724,337177213485,4390730286,273237723695,16401947436,135508392749,106233715503,452328356717,440366549871,2691795886,159565589487,0,14,7374026211,88563378403,76667840749,158262872303,1843223080,7967115820,59542813231,2523978540,34342210349,32209050415,16116411246,175008686,8761858991,75639692271,0,20,5850412399,4094780899,34025453039,3646580963,2049968362,23250573547,144725121261,69871966760,57607666220,220678646317,10221898286,184020945455,11014503212,68779305773,4832099118,51831384879,121374403437,11623865198,3092327342,19590663087,0,13,44078478829,100853528803,8190073068,140421150957,10850773230,169196697839,382888488,2114554412,3659242030,1099725359,1170307885,13343783789,18719132655,0,21,4182300136,32434161133,45648664047,38291417315,38377277672,15585822956,262472227053,1265395950,175403067631,29863193128,18058951212,213199026733,94777317935,10591144683,1172777772,46495882029,1930095407,352863587181,256383867759,1837468590,44700007407,0]
private theorem ok_8 : checkLeafNats false 21658 G_23 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,3018,52936,39366,8,1818936250448585245773,65695880849058602808324,91644321381052355918957,1791519441762066077113,31898978587972265264178,1785402275761317367039,79098795536826165738733,21601179373443570140594,21,768003,7,42816,32013,80020,192040,144041,48044,48046,13274,7,3217,215,3042,1827,1642,235,3247,48001,4,4224,8007,8013,8041,38414,5,576,6406,6443,6446,12847,4134,7,192,529,789,1064,809,300,302,384009,4,9792,64007,64013,128043,1152108,6,15552,64021,256034,128042,128045,384047,48018,4,4224,8007,8017,8041,233,1,98,4169,4,64,1058,1571,554,960011,7,3648,32013,32020,192035,192040,96043,96046,71418,7,9489,469,21463,5666,8616,12907,12911,256065,7,19264,40973,5140,66583,43555,12842,20524,3840082,7,287808,665617,51220,998423,652835,192042,307244,25648,3,2752,12807,12823,48036,4,4224,8007,8021,8041,206,2,70,111,203,1,99,384044,4,9792,64007,64021,128043,33710,7,1041,3477,7336,2283,4269,3694,5935,4070406,7,320064,236817,51221,57642,384044,576046,480047,21,980529644,13708124653,7329035215,4079518691,590333015,1261139049,195122412,5007471853,368182755,16852444648,4488627692,7163774445,25601518,7640545513,1599363310,475200042,1812163116,8770861614,7353121389,1439320749,1349618478,1,128980992,34,73729024,6,15552,64021,256034,128042,128045,384047,7,330830023,245727885,1813013392,1833132817,603061335,161669608,141266345,24576257,7,24768,96007,32013,32016,96023,96040,96041,7,771553808,496798481,206726228,94895720,439777321,20002794,200855278,4563202,7,9489,469,21463,5666,8616,12907,12911,7,748758982,626054416,521989201,286995349,1205699863,959962539,107660844,1638467,2,2752,12823,7,82768209,496387412,607590421,181394146,44408489,66954474,376876,263172,4,64,1058,1571,554,7,1317754695,865099405,811969297,600553109,822276073,127474922,82397484,76800261,7,78144,160017,8021,552023,240040,96044,24047,7,170035601,451808340,687200597,220747031,229701097,118951786,73815596,846082,7,3217,215,3042,1827,1642,235,3247,6,167811217,265941780,151941911,67011683,86508904,21872364,3072070,4,4224,8007,8017,8041,7,493691472,557072849,144287957,581871592,712503721,259881770,40600942,264455,4,64,1058,1571,554,5,187611277,42254487,161325154,244983784,295191530,3072264,4,4224,8007,8017,8041,6,94091469,350695139,390520040,195899626,41227500,7740846,49152265,7,46656,192007,128017,64021,192023,192040,192041,7,446920775,284998033,554828116,705419541,735848,350554665,83581164,1638666,2,2752,12823,7,75999302,501929104,284911697,225431380,122525224,85979946,96859054,3072267,4,4224,8007,8013,8041,6,82377734,102700817,82327139,12210924,750166637,16695150,24577164,4,9792,64007,64021,128043,1,18673128,24576077,4,9792,64007,64021,128043,3,8256528,29311016,72844586,263177,7,192,529,789,1064,809,300,302,5,20693779,164963351,163746536,2544236,403676525,73729154,6,15552,64021,256034,128042,128045,384047,4,223700757,251547242,211262763,952618285,8270,2,70,111,1,382457453,843855,7,3217,215,3042,1827,1642,235,3247,7,352829254,349748177,676243604,841211733,492317928,616330089,83853674,3073161,4,4224,8007,8021,8041,5,83351127,147522985,32838826,8335020,155190830,49153030,7,42816,32013,80020,192040,144041,48044,48046,3,223956047,4864788,98064855,3072065,4,4224,8007,8021,8041,7,135873159,343458125,198557457,298319957,186452439,10151913,39070122,24577040,7,24768,96007,32013,32016,96023,96040,96041,6,59495687,57324947,110464853,21752215,17650728,313988973,3073041,4,4224,8007,8021,8041,4,122635,103207700,151956643,113281385,327936,3,192,2583,2603,4,377170127,787507927,467250345,337839854,3073158,4,4224,8007,8013,8041,3,638931851,3661012,13447459,245760082,7,287808,665617,51220,998423,652835,192042,307244,7,144784205,69262863,61217680,123897681,61142423,119800808,219770729,16385043,7,19264,40973,5140,66583,43555,12842,20524,5,61828131,111488168,530593133,64400174,161106415,3079171,4,4224,8007,8013,8041,3,221199319,54221610,121509293,263311,4,64,1058,1571,554,5,285684494,814865239,317669219,70241130,134693803,221185027,7,208704,512013,128016,1536023,96034,672040,288044,5,482555595,16587855,428322345,71757866,93434926,9236,1,98,6,172166158,241184599,358305955,6446184,491956907,118532847,260512773,7,320064,236817,51221,57642,384044,576046,480047,2,32569642,22917804,260506632,7,320064,236817,51221,57642,384044,576046,480047,4,112087888,166769367,50885800,189086890,0,0,13,465413603,6338663914,1999906283,18386077167,3035568682,2087496302,54631084,2245204653,23305804525,2350451502,12632001389,22311009135,3620600750,5,33297409,227340608,147383170,127600707,225034180,5,848700906,51026200045,6978697774,38842841965,2011163566,6,195568832,155512770,126484483,110672453,46795782,49228612,10,695367146,15133541867,1440937453,3427228200,7123827245,169364140,17362516717,1891662638,13407157103,5159799726,6,150722753,141837696,152284994,123149827,22651269,38725318,5,1054823895,1471428074,1604246317,49085078381,445737902,4,19382081,181286784,22242309,78071108,18,855544727,5944312749,1017742312,4859712983,8657335779,6231172584,1720960492,4339009007,7152912620,49858865389,8772339950,2991524392,5337881132,3643439662,201718442,746523308,433826477,37104204525,4,74156993,11379968,16307843,333840455,15,83653482,5144257516,7810470894,7826457832,658019688,20101269741,3031411242,2376210988,1434946094,4710312558,497773356,1235995437,498141998,17468631917,2312838062,5,69088066,56509059,97271173,99988358,12105799,13,46337610733,1434801384,22043886830,2059343338,15066682862,880892140,7246391533,2878319144,390703660,5632740076,924437295,258706286,8625675182,4,17869248,55052099,63480709,60766918,13,963060844,2160682093,8233850344,15194019309,5341332975,767707370,2459593260,12729793069,2154609324,116947692,1480882990,24978434925,6762310574,5,3494592,81039554,1355523,129234181,69275911,15,21492433896,23676270051,12852655592,2242794986,12484199915,3654493678,4233304300,2362550826,2185861676,7733766702,1683135151,4830989036,7385783085,7845718894,5216684974,5,21656705,511592770,181175877,396773572,21255175,14,194151532,203756654,2244249064,1782098154,471718126,1271274026,3148950061,3437423150,555371180,2989353774,8069987181,1492642670,15744801647,5139856302,6,46251073,112574016,30812354,33660549,135440644,11350727,13,317760748,22394729955,16905471466,484320748,16000271853,12429854191,1767803434,6846446190,1984264876,333744940,1869306669,457145134,4838103982,4,121245761,47001600,544030981,50948484,4,14357247459,1863285290,1372666669,1435638574,5,159653633,192618624,90394498,110519172,211360135,14,5703373550,121447276,1731044205,18170373608,6840699117,1356589610,2648615468,10963032621,18864613934,10420275822,11639868077,48098092,2205989678,5120183214,5,46549761,123517056,6187266,278116293,11236742,8,627667438,5964006378,480166999,716711404,8794863085,834263592,1601772204,643996334,3,33848130,305246981,25643206,17,2414986071,9313596333,2787755031,4777473256,432538989,17755747799,6081517027,6741145064,3101772010,4838709484,8262662382,3656092200,3346954796,3694631470,16190433965,8140135149,31030586223,2,71180225,32387584]
private theorem ok_9 : checkLeafNats false 21658 G_24 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,397367,11010,3,149371767827420975997981,66186059333664481146016,85473777804995421324570,22,6401,2,704,3245,192003,7,14272,6406,32035,19240,6444,108845,25647,332804,7,34752,12806,32007,54439,48042,28844,3247,332806,7,23616,89606,57607,48039,3242,35244,22447,2057,4,64,547,1064,554,139,2,70,104,384108,3,3904,128009,64021,174,1,103,256122,7,1216,64009,64023,32040,32043,32046,32047,1280090,6,15552,320006,448009,64042,448046,192047,960076,6,20288,160009,96014,32021,288036,96042,384044,4,9792,64007,64021,128043,142,2,70,103,64073,3,1088,32009,32045,76850,6,6464,12807,25623,12840,12845,12847,128036,2,11968,64019,2432038,7,155584,192007,320019,128021,384040,192044,256047,89618,6,9024,12806,6442,19245,25646,19247,640088,5,26944,256009,128042,256046,64047,203,1,99,307282,7,23488,121606,134423,70435,6444,32045,44847,512012,6,15168,128006,64014,192039,64042,64043,25,9893998627,18790084653,4629463087,34536763782,2787918250,1779769772,116159517102,7555240367,14834165219,40491038189,48749041134,9990564077,25129691437,1281390895,7570319853,9906321966,1803098794,1952504492,1667041967,23032122093,79887148,473840430,1584622383,12143864751,85335023,0,37,16384256,7,1216,64009,64023,32040,32043,32046,32047,7,38776896,276723337,291545493,718158423,89242346,42315884,104499567,81922304,6,15552,320006,448009,64042,448046,192047,5,2101925987,1697030122,438971052,4552232686,1692156783,24577025,3,3904,128009,64021,7,279292224,378940743,414765326,575591763,336527914,136236332,1060836078,8193154,3,1088,64014,64046,2,823027171,152599534,327747,3,192,2583,2603,6,138523923,457805399,128633386,1335788,1053368941,281023599,138243,4,64,547,1064,554,2,81620423,35192789,14745860,6,17856,76823,12835,12844,64046,25647,7,21286272,302613705,266826069,189377559,210745194,106603372,146765871,663553156,7,816448,896009,576014,1024021,2304023,192042,960044,1,85807343,21306372,7,23616,89606,57607,48039,3242,35244,22447,3,7014151,85560597,6563111,1638661,2,2752,12823,7,114962496,578729350,87325127,28618538,1051227949,454515630,103989231,410758,2,704,3245,3,12315818,618213293,453550382,1638471,3,2752,12806,12823,2,37014248,53066987,409864,2,704,3245,3,247927975,100398956,109058157,411913,2,704,3245,7,8863296,549927110,295298472,122644458,183206189,637258990,55075439,8193162,5,10944,32019,32023,32040,64045,1,371984877,245761163,7,327616,128014,1152023,1344035,320042,256044,1408045,3,41232426,169832621,142389807,416780,2,704,3245,5,323910549,62741655,94265386,1340332,161350127,1638476,2,2752,12823,7,63010560,260393678,58683989,87538519,215165796,40573482,66700331,4915469,6,6464,12807,25623,12840,12845,12847,7,1850109254,309088419,868699112,16570347,424308013,436752814,186080751,8193165,2,11968,64019,2,207718983,55725781,155649037,7,155584,192007,320019,128021,384040,192044,256047,2,90883178,76368749,5736717,6,9024,12806,6442,19245,25646,19247,7,30825280,535158485,797392279,3230378,39676844,2341180525,396049263,4096270,3,1088,32009,32045,3,143957155,80769770,23927468,4097167,3,1088,32009,32045,2,315950698,380572142,4097040,3,1088,32009,32045,7,313958144,581990867,263563690,33922092,835285805,1117383790,311186863,4098321,3,1088,32009,32045,6,548967814,378782499,309131882,52720620,592446317,1305938414,155648082,7,155584,192007,320019,128021,384040,192044,256047,1,45678186,40960080,5,26944,256009,128042,256046,64047,2,209668653,289444975,19660875,7,23488,121606,134423,70435,6444,32045,44847,7,70250176,174211526,250785834,137623724,1226031597,964566126,51942511,13109523,7,26432,12807,12823,38442,25645,64046,25647,1,5502444,1638675,3,2752,12807,12823,1,111839786,24576084,4,9792,64007,64021,128043,1,22091115,8193043,2,11968,64019,4,21447852,74127277,169618542,90615215,14745685,6,17856,76823,12835,12844,64046,25647,4,42020394,74554093,544143534,117020911,81920079,6,15552,320006,448009,64042,448046,192047,7,156440256,393957269,85056104,1861199019,195027692,3750238957,75482991,8192073,2,11968,64019,7,175818304,6267605,341273751,520054627,30933292,1477075629,194926831,5734470,6,9024,12806,6442,19245,25646,19247,7,181783488,217398534,8586219,74212844,372741101,116615022,279719023,0,0,20,2492772772,1693983148,12930834922,1096258159,6760715183,15023719662,257639786,22171686253,3549529454,6883911127,6624007658,13495887342,25144367661,203184810,14857861805,3334834924,5500103405,15169690351,10215824173,2559118255,1,285705024,11,17651275223,4667094508,970222252,7762123437,14257773291,41709632237,133819180,153877404525,20997323631,16573885358,6216866799,1,91162561,13,271762922,5834025644,24083516077,38616119982,271141551,1877777196,33617689389,30685301550,1646492463,77773798253,57539259247,142263958446,11333544943,1,1718186560,10,3158959466,26078025966,251923114,823868075,22265756334,6473259821,3652660014,6306921327,32987302830,3010931695,1,439376320,18,4014863852,59350972643,25196370154,59257735403,59042048237,27898140910,402819626,14732597931,970590892,17229310637,4827986607,8085224171,5866195694,9845476141,4958079791,79404788589,19266464687,1501051887,1,131670080,17,25188766123,2275021292,58887291373,14984184303,46903919853,11016791533,7058516202,678382063,9526655530,17916189357,1625475758,3443727023,28446759725,3984464687,15044574063,13984693166,4439247855,2,144086209,1385868608,18,1890320812,41246278893,19638056175,11215070698,67069769197,19304273391,4471671020,2389285546,26557377197,4992666286,6235507375,1943943916,2300582701,4104477486,91854170989,63264803695,55484595118,10067450863,1,3840640,18,5766816172,36870533549,5083283887,1598031342,10743564589,1463155178,4321589802,11773135531,4241922732,2555566767,718056172,2030099245,3753048878,2554604335,95232269165,18578893679,14903016367,3445758959,2,209582849,409702336,20,22443708909,44056207854,4830278127,22611547374,3231433967,1942504919,38715872750,10291103215,8973461731,1972492516,7295670507,1133795882,12718492333,10039724718,562326191,15374207725,69434156,27564800878,38323370863,6240689135,1,85146497,17,2844459477,1780543983,4594296170,2199778667,3594717674,1535064618,2167986859,2217323180,6459976366,2755451628,642382575,572914476,75165944685,18869160814,20745407343,3854650286,9646402479,3,92278849,18178626,485075264,17,4613895639,6524589548,8310334957,7278495215,1141274851,7511906986,5257718444,8983321261,39803075246,1192290991,854915884,1234897709,1475238703,108403526509,85455702895,37146205102,8699935727,1,37919424,9,6374537902,21994159,2288597739,36318366445,472386351,32605440877,10796612463,41104108462,2247511023,1,94937537,18,53518393837,15243809706,13789824237,713041259,2023831786,1033750767,14789319149,1171843626,644287147,18438511277,5999356590,1192602347,14504102701,359332655,82818624367,7584791470,382553007,5405891567,2,104621889,285164928,15,5239297386,8341419503,2550557226,1429297836,9428261549,16166234798,1330264751,1336052525,645552942,91674286957,32569387886,35975125871,16537660334,575966127,2621516783,2,92563841,517045248,20,8077955115,56547926435,19018920365,26473780715,21531965667,20063934698,68518619371,50889046254,18078255,740547242,35281152683,9542699694,7187970796,177699171053,17253935855,33655958382,37829024623,11604102062,16904084399,746175471,2,137355713,1107657794]
private theorem ok_10 : checkLeafNats false 21658 G_27 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,338553,0,5,43118862591278025903544,74440046169888621905076,56916563733241894532322,140236691016827271169576,149371591466845191660563,18,6401,2,704,3245,1088003,7,71744,64006,32007,128017,256040,96044,480045,2816004,7,291776,64006,288007,32017,480039,416042,256044,2816006,7,183872,448006,608007,224017,544039,96042,384044,288009,7,9408,48006,64007,16017,48040,32043,48047,139,2,70,104,320108,7,3904,48021,64023,16035,64036,64043,16047,174,1,103,48122,6,128,8012,8023,8035,8043,16046,1024090,7,10816,192017,192023,64035,192036,192043,64047,142,2,70,103,1024073,7,28352,64017,64023,192035,64036,64043,192047,384050,7,24768,96007,32012,32017,96023,96040,96041,48036,4,4224,8007,8021,8041,480038,7,25152,96007,64012,16021,96040,48041,48044,48018,4,4224,8007,8017,8041,384044,4,9792,64007,64021,128043,203,1,99,23,916709393,5747617837,2674688046,7745733009,4552372650,12475274211,30531363816,8073614417,3571803235,9797706857,5097493613,9832113263,9297421795,23080859117,9713845742,1787259114,33326684461,953469484,1201023661,15569529581,626735918,16974060399,12425194415,1,102122496,33,3072256,6,128,8012,8023,8035,8043,16046,7,19367040,459843530,275969356,563118039,37223146,22147564,201151535,65538304,7,10816,192017,192023,64035,192036,192043,64047,5,743159942,739070033,380651626,268358892,2616468718,20481025,7,3904,48021,64023,16035,64036,64043,16047,7,185687552,618849223,291838476,159476113,742095511,100131624,592100649,16385154,5,4416,32021,32035,128046,32047,1,10316143,327747,3,192,2583,2603,6,482179271,358314383,280703255,401332905,34344938,149489453,18439171,7,9408,48006,64007,16017,48040,32043,48047,1,72104647,147456260,7,151872,64012,256017,960023,384040,192044,192046,7,37950144,13607564,153862095,478550355,203012375,38843434,64408236,498074756,7,631872,832021,2048023,691236,64042,614444,294447,1,9634474,1638661,2,2752,12823,7,92506048,162276294,295448017,333103335,127557098,1084556461,199655727,410758,2,704,3245,3,2310826,519485741,61082094,1466368071,7,2416064,4288017,7616023,1088036,1984042,1280044,2816047,2,139535079,250335275,409864,2,704,3245,4,285331623,104114408,89014636,62922095,411913,2,704,3245,5,348533254,186294506,33799916,270873133,537938798,416778,2,704,3245,7,7385984,331906444,49811477,172928151,22660580,49549674,146727851,1638474,2,2752,12823,7,22027008,241747980,28774741,139575191,25579050,115376300,180399087,24576267,7,24768,96007,32012,32017,96023,96040,96041,7,85770752,726896015,125070035,31398884,763033832,258639402,267397740,3073163,4,4224,8007,8021,8041,2,245233927,93100627,30721035,7,25152,96007,64012,16021,96040,48041,48044,1,41820074,3074315,4,4224,8007,8017,8041,3,179325399,146375146,329423533,65536268,7,28352,64017,64023,192035,64036,64043,192047,5,816169252,24195242,592401963,1694364014,408265199,65537165,7,28352,64017,64023,192035,64036,64043,192047,2,424061358,342148207,65537038,7,28352,64017,64023,192035,64036,64043,192047,7,38521856,2477172620,403325457,595950889,396774058,122578476,5228737581,65538319,7,28352,64017,64023,192035,64036,64043,192047,5,739071503,366161,588461527,312890090,1154901677,54272080,7,62912,224017,184023,8035,24036,80044,88047,7,66404992,277771985,457669353,34072618,637483437,20743726,238619439,3072070,4,4224,8007,8017,8041,7,153347072,330764423,99920785,42617365,481423785,61584554,569077550,3073041,4,4224,8007,8021,8041,3,35031249,40607715,126054189,3072073,4,4224,8007,8021,8041,7,174081088,85414855,141698065,452531991,164102952,134009961,788011309,65536077,7,10816,192017,192023,64035,192036,192043,64047,7,182240448,356167430,1215574919,343002408,235817705,240710444,318139119,5122321,6,9664,16007,8017,16023,8042,8045,3,4674467,12704292,35294635,20480079,7,3904,48021,64023,16035,64036,64043,16047,7,12794944,349109895,229435797,164583722,472273195,115008492,509648559,498074629,7,631872,832021,2048023,691236,64042,614444,294447,7,6539136,64537740,48622353,30646951,92372076,97939821,54600622,16385027,5,4416,32021,32035,128046,32047,7,2830272,406870371,400601060,764206059,77959916,631832430,378164847,11469834,7,13248,51223,38440,38441,12844,25646,25647,7,91674124,153506639,15351587,121399784,1968684,864846893,32710830,0,0,15,9846690285,10729525742,53603087149,5907456977,27580212206,5034472685,1862792559,6302705133,3954579692,81168684,6532938218,2295593514,9268210412,3331496751,12910509039,4,796309889,291648450,204630659,553201220,9,21364650477,5663069676,19257722350,599197996,199502508,677952174,3802540719,974330671,1108138991,4,536191169,187629762,338282564,206422144,11,1616191918,12958155885,4607669740,7707678191,3651422892,13073078957,18554342062,20818590510,4226849583,103596665774,3789183919,3,71114946,685089988,530981952,11,16225993134,976098414,1724409194,3275355628,1193810474,315505324,12251359918,12060809965,2632395567,40396884910,6525127663,3,539366401,800252100,69076480,18,177005027,18403947502,357250156,2486236387,393975151,4698101219,11188656623,2998524458,6568995374,599972399,264383148,879676077,458312492,5925686061,5667666734,32852040557,13216041902,2908978159,2,11445506,386072324,19,6659985453,2698310059,2104766895,31614288335,2721886698,9827004908,13668635117,13477208877,494556271,30282937581,101119340,672766442,3775228458,37506923117,973871788,19728845485,1156188972,105194589038,20880116654,2,451135940,178854592,16,17819272557,5952873964,24660743661,35417585891,39512303855,3929049388,1931180586,1140009644,7201327789,8360712878,10271910575,22433417964,8638192430,1665583919,1150217135,528276463,2,658179,775946496,14,42485154221,38604104173,2500346671,3114882519,28904228334,1704052207,4870953514,2324564652,2718866095,2297731820,5616552750,1974438703,131570541,20690148270,2,283440836,180542144,17,17527480744,41290748398,1140466478,14912304237,2184984803,1033197800,15580256492,5442922735,37037889837,3293890863,1348856364,15195470572,160308505325,4158524143,9944075054,3778190127,3196382191,4,302935105,694209218,62217091,64267584,21,1613664679,10169569704,14428864999,10063102445,2025657315,61613138925,3332281327,1440695406,111223919,260888810,4389632492,11370047981,4850424362,11028290093,812989100,2699381422,3164043951,1756392172,689359660,5111184173,34066611118,1,337182852,12,19308196270,759710380,16591975533,2343674990,1128740311,546227690,1368352236,18823912109,10086664878,6551923436,59952692142,411941871,3,84046594,57610116,461794112,3,7782737005,3363461868,7660624686,3,219974529,9481604,96387008,14,13506167208,13234962924,13463323117,7141397293,25389565037,550061418,41210268141,4132788778,560655020,5477616301,1692846767,9522670317,1621355308,27901914030,3,65241154,280392068,140452288,16,29679362541,729228077,29660718061,8874538094,1776747631,7272105453,2873476590,3297462506,207612204,5134862890,2333072043,4628187822,12090031,46979884,45786086254,44530633646,2,158667202,199415876,19,17261068712,14941610413,9676718767,7331029807,3209753711,5324375396,787809775,1406482669,14671092008,3299236140,1060919786,3410922026,1069447723,1492638380,2671221423,27239459565,5275331311,53257853805,32198417326,2,23943619,492771204]
private theorem ok_11 : checkLeafNats false 21658 G_28 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,789,259279,1383,3,149370582059480808260712,112633982278130026257460,110408081540755782419634,22,6401,2,704,3245,1088003,7,71744,96007,128017,64035,192040,96044,480045,1664006,6,113984,576007,128017,256036,192044,192046,2057,4,64,547,1064,554,139,2,71,99,716890,7,13504,128017,51223,38435,51240,12842,76847,6528122,6,17088,448012,640017,1920023,1920040,576047,384026,4,9792,64007,64017,128043,142,2,71,100,174,1,103,435308,5,9664,64021,25623,25640,51247,204873,7,5824,25623,38435,25640,12842,76845,25647,7296100,7,606016,832021,1728023,64042,640044,512045,320047,2176105,6,26944,128021,704023,704040,1088045,320047,128018,2,11968,64015,64050,5,4416,32015,16019,16023,16040,2432082,7,183104,448017,640023,448035,128042,192044,64045,128036,2,11968,64019,320038,7,17344,32007,32012,32015,64019,64040,32044,80016,6,9664,16007,8017,16023,8042,8045,384044,4,9792,64007,64021,128043,288067,7,15552,24017,56023,96035,8040,32044,104045,23,2295599121,9365958701,6439363043,17479545832,3419845615,6768522321,7639770199,10405876835,1856627818,395646060,37997401197,12543583597,9339741655,6767453667,15138043368,1009108460,20664449261,3817728552,525871660,174131948,436755181,1362524973,3692735343,0,37,417792256,6,17088,448012,640017,1920023,1920040,576047,7,45903744,127969292,74071189,760684951,106312548,146426600,399892267,27853952,5,9664,64021,25623,25640,51247,3,187361365,2796458,1099161262,45877504,7,13504,128017,51223,38435,51240,12842,76847,4,118797135,1200184465,76666071,151852012,327937,3,192,2583,2603,5,39011975,907213071,242082647,665448109,60629870,327746,3,192,2583,2603,5,407597523,339615063,13996204,39659949,384562286,2506752259,7,2540736,512012,4928017,18048023,8256040,3264044,192047,7,23614592,268825425,562378131,451138839,84827946,53917612,577499117,1638660,2,2752,12823,7,102236416,56247441,253409763,360065511,231936298,63427308,539088237,411909,2,704,3245,5,274043601,71216035,4408940,678076653,281287086,8192261,5,10944,32019,32023,32040,64045,5,109422933,301619799,326310184,3474092,12644143,1638470,2,3008,12846,2,61963435,105880623,3606791,7,4928,16663,16675,3882,3884,24365,1327,1,153061933,416776,2,704,3245,3,97693911,2153517,72900782,622592073,7,1041088,896017,3712023,2112035,1472042,384044,128045,1,14688680,8192069,2,11968,64019,7,183704960,182093777,237563475,19568023,13837160,4740396,1202330157,8192074,2,11968,64015,6,160770816,566956111,149536791,509278952,159185386,80574316,410762,2,704,3245,2,22969194,178914926,8194315,2,11968,64015,5,303185231,163657239,60236458,133111661,241512942,69633034,7,71744,96007,128017,64035,192040,96044,480045,3,150656087,15425258,314854701,4096267,5,4416,32015,16019,16023,16040,7,103946688,375723023,44626133,6933015,70476840,100742188,611115181,24576076,4,9792,64007,64017,128043,1,342881901,8192269,2,11968,64015,5,140377351,74997649,287950120,256243693,34131182,13109518,7,5824,25623,38435,25640,12842,76845,25647,6,329710543,631178003,129967511,304108458,6724076,932201453,13107471,7,5824,25623,38435,25640,12842,76845,25647,7,4011776,332091857,192264279,227724195,64372520,34330219,295588845,24576080,4,9792,64007,64021,128043,5,6534407,334545,41319255,1927402,35086571,13108369,7,5824,25623,38435,25640,12842,76845,25647,5,236320727,738154,363522347,332168557,117284911,139264270,6,26944,128021,704023,704040,1088045,320047,7,92805841,331149399,500919011,34515114,461929067,1159325485,393067759,13108242,7,5824,25623,38435,25640,12842,76845,25647,7,232851584,1202215495,153559441,654194583,20798762,179537132,329307117,10515,1,99,1,220241389,27853825,5,9664,64021,25623,25640,51247,7,174323264,120699148,119201681,554290007,102775592,561859755,531957165,1638472,2,2752,12823,6,83392448,112746257,471431635,48012567,18833450,29373227,27852878,5,9664,64021,25623,25640,51247,7,50345088,35178325,671862615,174916515,611503208,211661354,570227501,155648084,7,183104,448017,640023,448035,128042,192044,64045,7,75278144,228721495,120081507,67783146,56167339,81415788,1050316013,835585032,7,962112,384021,6464023,3200040,1088044,7616045,960047,2,42466887,14598190,45875281,7,13504,128017,51223,38435,51240,12842,76847,7,165385088,288603797,374373399,57997738,249830955,2838558381,315010735,466945028,7,606016,832021,1728023,64042,640044,512045,320047,5,344593,156700375,175236451,383725933,17043439,8193163,2,11968,64019,5,141383303,17130901,217328663,11218154,540245550,24577045,4,9792,64007,64021,128043,1,350190317,2,48539795450413,85015154985837,0,11,3397755693,2505684077,12595230167,5122213352,10179442920,2785409580,4793297453,52664879,4449241837,833997743,472452079,2,611291328,1008065,13,8210154861,18042140119,3831436780,14220093992,4253076011,12466428461,20282251822,7207635503,2197990189,196526545773,41388518254,57909468015,7286664175,1,97252929,13,1589113324,29103678573,1597171180,6901257709,1983732266,20725856811,10967476782,316791468,13136206637,41100565357,71608331118,50196093870,2272963567,2,224399040,79860481,11,1354420716,30957270509,8249886191,5548148973,29243944,35013671469,23662959150,236038703,150477613,6667578223,32137558958,3,67309570,462201856,167459457,13,10087154775,4107760749,13762098647,25703376355,1687012844,46283490797,42511681773,30530092,11064916526,17691753197,186390588269,48128387951,4557200367,2,174933760,44894273,18,10097934799,4244902376,2648920556,47598686701,6488687086,17151804367,416338920,16767939693,1100273128,204998124,1925699821,17893562861,4396210730,9748011566,13588282029,9844534061,31360211886,1162165231,2,130904704,49143105,17,7253639631,22167299054,598742125,33184929133,7748511208,35655710189,8461919726,2425886191,14686255343,8139946536,5188954668,8832268973,7965484,4782213933,6535363374,24532310895,2662247407,0,17,2908152300,3214553581,3976246061,32310383597,223806575,10608985454,736777687,2354161132,28680292845,1648052776,2189818411,31817828910,338352812,15766006445,6400408365,316148526,53355756462,2,64044096,35665025,11,6851634280,8151987565,3832481239,436845098,4615006766,883198511,7311969005,2684607214,26666609518,15610272623,1653849071,2,29840706,167970240,18,3556159980,3104428525,326767697,11449173101,54404332,9749443950,2703771107,4584121836,2271765999,10202540259,1023912488,24061536814,1954773551,3832347309,9288387309,2622954285,3468573486,15113903022,2,32356736,17021697,14,9322369837,5157962833,19509503085,10940724695,2536351203,2852722156,9200686573,7767807471,1518418472,11548871211,1292180141,20604082927,9363745710,2126007279,1,15498369,8,2469795287,12299281901,5469190381,6106073646,1427069487,441518893,8527444847,2049293295,1,186871104,18,26653655503,5898109420,16235676141,13778383342,12911313709,9815176143,86650311661,1823532113,1010250856,4038335016,4478306859,6754859565,31519291950,620653228,4576529133,330193709,21324594094,1304124399,2,173887808,224471297,15,214831596,7652467501,13294506989,407544913,29589869806,2565637612,4290828523,2274748968,34137483822,125340332,1993652909,2332588845,375712558,22420892590,54770671,1,93839810,19,514634220,714932717,13050184174,8468173775,31378572269,3564213335,1420530792,407627115,14545372631,8793146856,4048025071,2952431848,13259528429,1840712234,1057704492,4176579119,334273260,2840808237,909900783,1,152326594]
private theorem ok_12 : checkLeafNats false 21658 G_29 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,189291,22238,4,118973528196065030882443,113843072674822166719664,76761246279821406975193,149359375766681001766002,19,6401,2,704,3245,192003,7,13632,32006,57635,19240,6444,6445,25647,864006,7,60544,216006,48017,216039,72044,112046,40047,2057,4,64,547,1064,554,139,2,70,104,384090,3,3904,128009,64017,250,1,92,142,2,70,103,1664044,7,42688,256021,128039,64040,64042,640043,64047,384108,3,3904,128009,64021,64073,3,1088,32009,32045,256105,6,64,64009,64014,64023,64040,64045,144018,4,13952,24017,8046,8047,1280050,4,98624,64012,448028,192047,6656036,6,636224,1088021,192039,128042,64044,384047,2432082,7,183104,448017,640023,448035,128042,192044,64045,1843238,7,112704,166412,51221,268839,192040,153644,115247,25604,2,3008,12846,203,1,99,22,972714019,851673135,6571008401,1139618607,1291408465,7468844131,3134395496,526394476,6021157997,1041695855,749073879,4085409251,1224762863,9659107562,3354732780,5443234029,3214883372,560208430,470866607,7551331055,1373616943,18991209390,2,4507904,140884097,36,8448,1,92,7,41460352,1039840137,59958097,382805525,408886103,58414314,49770476,24577152,3,3904,128009,64021,4,54701333,711506455,869028075,1038426862,24578304,3,3904,128009,64017,5,56934342,734962897,236480471,418636131,8661994,327937,3,192,2583,2603,6,212709073,348641367,64965482,41900396,550860269,170040495,327746,3,192,2583,2603,6,121744972,107732119,19769575,2970347,227202798,59137583,696320259,7,681536,512017,3136023,3136028,832035,768044,704047,7,53656384,98597516,61745621,423224599,142829930,126118124,97180079,1638660,2,2752,12823,7,98763200,420839558,49316942,28096145,105246440,170173995,536952621,411909,2,704,3245,5,52134051,24089000,63186347,166975213,318331310,409862,2,704,3245,4,207239249,10374122,38211630,53597423,10240261,6,13376,48014,32023,32040,32045,16047,7,96745664,8595654,230650382,2516693,74421034,40997164,103778989,1638470,2,3008,12846,1,45069547,416775,2,704,3245,2,53321495,308958638,245761160,7,327616,128014,1152023,1344035,320042,256044,1408045,1,20886701,425984069,6,636224,1088021,192039,128042,64044,384047,7,106041856,34877269,86229207,173007464,36313324,281804013,5984879,9216073,4,13952,24017,8046,8047,7,104520960,616100236,59258837,48393687,121953448,55886700,1883847149,410761,2,704,3245,5,49150231,14979818,170416363,35810669,40233839,9218314,4,13952,24017,8046,8047,6,120178950,78471907,99577962,59429292,280369901,375859694,12289033,7,13632,32006,57635,19240,6444,6445,25647,3,87901783,4602410,269630125,81920266,4,98624,64012,448028,192047,7,121364096,27688780,230224145,55034967,21711082,110374251,386562927,9216267,4,13952,24017,8046,8047,6,135063177,470326030,24604757,182377251,201893163,157557102,4098316,3,1088,32009,32045,4,9301847,148631402,307419949,84938094,4096269,3,1088,32009,32045,2,134628049,63487447,4097166,3,1088,32009,32045,5,483856471,350733667,76319402,251062443,1227519789,16384268,6,64,64009,64014,64023,64040,64045,6,72587278,334106007,577638819,110188330,510488875,625462509,106496079,7,42688,256021,128039,64040,64042,640043,64047,3,4039400,64570155,20003055,4097040,3,1088,32009,32045,7,236524800,467511692,349869966,61883671,74044330,243755051,97363311,16385169,6,64,64009,64014,64023,64040,64045,1,8102691,1638471,2,2752,12823,7,104083520,40301836,96009237,101324439,22330792,10599980,25123695,24577025,3,3904,128009,64021,7,277091840,141202833,98583063,73956586,13557804,708060653,15057583,155648072,7,183104,448017,640023,448035,128042,192044,64045,7,7860416,896751822,425954449,190445719,19423400,10429676,820518125,425985042,6,636224,1088021,192039,128042,64044,384047,5,14629585,19504931,31168426,15491371,134598445,24576078,3,3904,128009,64017,7,182171520,24974865,3770007,84514858,18272812,981874285,220243759,24576076,3,3904,128009,64021,6,203908373,347450263,99324840,23735786,134993771,5965101,28672274,7,48448,16021,152023,48028,24042,152043,72047,3,2211029,78702807,33781932,61441031,7,66624,192014,448023,96035,160040,64044,352045,4,5895276,29503469,74792110,37723759,86018322,7,163264,128017,160023,64028,160040,224042,64047,1,51061675,0,0,15,1562821736,15083512941,110195823,13034046935,28606133742,29357304045,10708846830,1013995759,13718993454,2523126447,830561004,75565807,2238282605,87196396398,15717112687,2,368751682,793144899,12,16358471127,6453601763,87004652,803965482,8907627051,609298991,557943531,7567223535,94902041453,22860458862,1754491823,4331682799,1,434831873,14,3093697635,10484532590,7647155671,4791498211,821556716,16363694638,1394711212,9259346667,4464421677,5498575726,2886568815,33632152494,19220609967,2096376815,2,462418754,228054659,8,12543583598,3811444183,2679899626,3527858415,1490491946,18609678894,3805854255,2773511087,2,252547138,542742787,17,625185873,11997344855,2019021923,2280465519,14570153431,19211224547,32202696173,2493203951,5231020271,3504646698,21781842478,1362815660,363985583,916736748,3828108015,89492384621,17244142510,2,780833538,196847747,17,250798511,16942191,9589327213,4000544227,5198517741,14067288299,7995103471,2977929770,1843821099,8752904749,29536959022,2104355563,2893159151,6704565101,39482305454,17569745839,4025773039,2,372423618,107826051,17,475259695,5885367213,4617090413,999667054,63881885163,111946843629,10108892654,113228012,8298437103,2248743468,6594370222,286497516,13878758126,23732472559,6040435501,26785606575,539245551,1,898042177,16,162215023,3535820141,4721829335,3220973027,11654129133,1091906090,1008429615,420350636,315861677,500878060,12819897069,577411822,1047313135,35993115502,12256111534,203770863,2,152228802,223488835,13,74442095,7533626856,29047289325,11643173091,68518222061,9831483887,1140001322,7056214574,5859584685,15221783277,3819186927,24106269549,10885577647,3,331065730,31849859,165965697,16,86910051,78451816,7398155630,205084140,8554350827,1501657327,1989392879,2029292074,1754270251,1162574383,58133164,10764827373,2082048751,1572125486,13696318318,2741582767,3,45574912,178533186,218861955,14,3326514542,5030991319,1923397091,512878058,6988604908,34658231789,5033588971,1913301741,9043675950,853228335,1712753517,8442735534,17207638959,4903320559,3,156563330,14928131,172543617,4,1151465706,7172389101,778525226,10992667567,3,675553026,16952643,57939201,17,557097773,2014352483,9270514792,134521965,9330366699,16644381165,771779114,8687811115,27981830702,1779915500,1724132141,875457326,667773743,107629423,31311256494,12517198767,4731075567,2,77599618,202210947,12,1280119907,7572972910,424482284,1414661614,1958427182,385358508,3666770605,1065106155,4390886253,9433058158,3052260207,199363503,3,82865154,180999235,33577409,17,3018429539,1185850472,2583757933,3352216942,1351120343,4621186531,7916279275,8326433000,6141171947,5187029229,3432384751,2697222698,10208266795,33856371246,321653484,13776370543,31054179246,3,35311232,97239490,215967683]
private theorem ok_13 : checkLeafNats false 21658 G_30 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,355761,1757,5,67843971269258195191071,1823663025665543986245,50310619299920707824973,80026370886188681481283,78181768536214388685890,22,128036,2,11968,64019,640038,6,30272,64012,192019,128022,128041,64042,768073,5,10688,256009,64016,192035,192043,512003,6,32064,128022,64035,128041,64042,128043,384108,3,3904,128009,64021,1536001,7,148672,128016,128022,192035,128041,64042,512043,203,1,99,206,1,100,384090,3,3904,128009,64017,142,3,100,103,107,174,1,103,384076,5,3904,128009,64021,192036,192043,139,3,99,103,107,128018,2,11968,64015,11532,7,3849,3914,1941,3926,1892,1895,7659,384044,5,3904,128009,64021,192039,192043,1152009,7,16832,448009,64016,192022,192039,192040,576043,3840050,7,316224,832012,64021,384023,384040,576042,1728043,1920033,7,168768,224016,128021,192023,192040,288042,864043,250,1,92,10246,5,448,1292,3862,1316,3881,768004,7,66624,32012,128021,96022,288036,96041,384043,23,13948923940,5065023530,29164486699,40749285988,27112772202,39268774507,8063370026,3384578986,4950549540,4044211287,14801327203,3512718441,14280713323,209192292,20568618404,10838173098,7375328739,52443785451,10163767592,3389753833,41660115435,9878055466,13239925354,1,159810624,40,24576064,3,3904,128009,64017,7,219270592,124800464,244141078,131814755,220780841,451651882,2237927403,49153025,5,10688,256009,64016,192035,192043,7,168427328,1223908812,507868368,262991254,493646756,164821929,191000810,40961026,6,30272,64012,192019,128022,128041,64042,5,149741769,75275735,77807267,142279140,16506794,24577027,3,3904,128009,64021,7,90300361,1462454672,1652425745,607935509,116668054,156476644,1487894635,32769028,6,32064,128022,64035,128041,64042,128043,5,164390543,294202660,170649063,103611882,346153963,8453,1,92,5,347724617,206360849,17459240,180531434,346456235,8193030,2,11968,64019,5,25507089,299712995,86047527,106840296,112697899,122881031,7,168768,224016,128021,192023,192040,288042,864043,1,76715239,8192072,2,11968,64019,7,1155687952,1074538065,160577302,309153379,295644073,146634858,901839083,98305156,7,148672,128016,128022,192035,128041,64042,512043,2,30669521,207150628,1638473,2,2752,12823,7,32564617,296576208,380133521,554374997,35956886,514505956,75229162,1638474,4,2752,12823,12836,12843,3,44236369,126623847,832868843,8192068,2,11968,64015,7,169660736,18284368,78167125,164314454,494043491,374802089,169186090,245760075,7,316224,832012,64021,384023,384040,576042,1728043,1,1258722731,8194306,2,11968,64015,6,257478030,24157584,39390549,28975831,295561130,2161932331,245760258,7,316224,832012,64021,384023,384040,576042,1728043,7,35555712,170994700,157590677,157021334,646196900,110781417,139078250,1638668,2,2752,12823,7,155839305,520525584,550441297,253850275,48890084,1618729,430086699,1640716,4,2752,12823,12836,12843,1,32338084,24577036,6,24768,32016,32021,96023,96036,96041,7,29344192,46860105,14584592,106295381,6856086,138253800,23457002,49159180,7,66624,32012,128021,96022,288036,96041,384043,5,161262487,425835940,142089833,84097770,787881899,24576259,5,3904,128009,64021,192028,192043,3,3956905,83047978,376925803,33037,6,73,206,151,99,168,107,3,350812873,545186979,401303595,245760078,7,272832,64012,256017,1344023,192036,576041,384042,6,73412305,474440791,56538019,804019556,392876906,1509090155,12288079,4,11072,64009,32017,96041,7,36508352,1029478030,102625361,99116501,6326550,190811236,602252715,49153167,6,47168,256009,64016,192035,384041,192043,1,56636714,24576077,3,3904,128009,64021,2,70422025,245160919,122880264,7,168768,224016,128021,192023,192040,288042,864043,3,152890126,51085155,447093867,245760272,7,272832,64012,256017,1344023,192036,576041,384042,7,12493184,133391569,262431317,78221092,13995431,397944873,217711531,98306312,7,148672,128016,128022,192035,128041,64042,512043,4,10660631,347625,1318634,33898987,49152273,5,10688,256009,64016,192035,192043,3,182261399,253374947,1242177707,24576274,3,3904,128009,64017,1,110238634,24578309,3,3904,128009,64017,6,610866257,407165335,420924707,1641698724,44105450,998521323,49154317,5,10688,256009,64016,192035,192043,2,34570446,479690019,98304275,7,148672,128016,128022,192035,128041,64042,512043,4,366238031,259109924,31231849,59012586,33812,6,73,206,151,99,168,107,4,167035977,544471011,60920104,1386859179,49153152,5,10688,256009,64016,192035,192043,3,751712521,412672675,1459967467,8193154,2,11968,64019,6,454939983,991421459,908206308,64910953,124743658,1186511147,49153034,6,47168,256009,64016,192035,384041,192043,5,28048355,23084132,66007721,25793962,494959083,24576084,5,3904,128009,64021,192028,192043,6,272374668,81829903,36242259,466398889,81569002,712488043,8277,1,92,4,271633353,683410574,265450517,367085015,0,0,14,983638955,5808334186,250824100,36463134123,2748818903,34821404900,16450050340,58811205928,6975416810,51999201771,633010729,12282042922,9367099947,9316571883,1,131004801,7,13402047531,9210123499,4486690219,21741381079,93465258,25049762475,92850318059,2,496471298,259366849,13,862061155,2869605162,6115550307,13097018579,10304992490,116180432107,17618957783,8438883812,6299839082,33932712555,6798391978,66400959147,75372341995,3,216275395,152373825,222439552,7,9832075875,2481583575,19245136170,25345935659,4275657322,7081806506,22339173035,2,155865089,475000000,16,12799058513,1172599383,12273713764,8825348715,1093252177,1050080355,45495402,2244273259,930579939,11786991083,3179522282,21500217640,12260743658,7892437546,38175115947,70767131371,2,232208642,69285505,16,3271619603,708424740,2903950378,313074731,13887333475,30316266730,172593874155,5188847018,8193086891,4060039399,6156228904,2209655337,8532105835,4863736490,71960554155,92573567723,4,115568515,378074370,55737729,704282304,14,8097686103,22869045859,8786633514,21854069668,14003848107,4234294506,9924969834,30952146403,18974086635,58915563747,459847976,3392239914,83052529963,4924307945,2,59009537,433925440,13,38824133219,27274838691,2255242026,2694276074,14367024107,1127748707,9567774167,421221859,1895503332,5044693290,37323761963,5330061930,3679345323,3,159831426,39169220,410642880,19,25489486435,233845418,4896822058,15520916387,4046570539,4369962084,3322967145,8206321002,20726715819,4544144874,61756238051,20698044648,25626302699,4671461674,55376120107,7131953639,6423996968,6685629035,15572282027,2,101494722,90469248,15,25866183267,7376691987,2210231081,255079210,8046478547,1824994665,7472813483,4581594583,12208260580,3717121513,1369786664,35431704875,23149296235,2419215019,9242524395,4,55283715,119343938,44150657,625652416,14,20208829027,19237884516,7448753130,9899222250,47355655403,1425593815,4110288361,6689782058,85997205803,1473948138,4366338539,1449925290,34682731179,123902077675,4,151705219,162820354,74538689,462744896,6,6032335459,811226583,23008458979,43886434603,703789738,6213098155,1,295697344,16,17188504484,890180651,4357485667,21913445587,6739514602,81421153515,9016104363,651187671,17720867044,5203085610,105040378155,5589097001,1405074026,2513279658,50747267755,149171866347,2,55076673,526529280,14,2658513706,2390324202,449828074,17832502507,2813543765,4534367716,7962187241,2869418211,4829735210,88773867819,5426158186,20756961899,17065613995,81286560491,3,72285634,41587393,807660480,18,7609614921,3612570211,1399165544,2436547242,2124927786,99963163627,4338394155,1739154531,2425341290,25067730283,11059410347,1623082455,11163146468,9309202724,4019345898,4163672616,8590776939,6134258347,2,297369282,111179841]
private theorem ok_14 : checkLeafNats false 21658 G_31 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,32927,2841,10,1822175674751974388780,44851327490991191137619,102747509060611699158412,87729658320513799341232,111379843675760502031488,1809741287170205103641,99737550601852818291863,93987101763871629642939,80535191861378969150891,53034476251651063727187,19,25638,7,1472,2567,2572,2581,5142,2602,7724,1920003,7,120384,192007,128013,128020,384022,192042,576044,384036,4,36672,64007,64021,64044,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384073,3,3904,128009,64013,139,2,70,104,142,3,70,71,107,384001,4,36672,64007,64013,64044,384044,4,3904,192007,128009,64021,102406,6,6208,12806,12812,38422,12843,38444,384009,4,3904,192007,128009,64013,384018,4,36672,64007,64017,64044,1920050,7,153408,832007,64012,128017,576023,192042,256044,384026,4,3904,192007,128009,64017,6435,3,448,3240,3244,233,1,98,203,1,99,69900,7,11714,23238,23239,19401,3916,7765,11734,22,449212423,3894976556,9306845356,8881922438,17966489991,755593617,2584379796,9116983722,4167561676,111886801,2188919250,9974411754,930493201,174596906,369464405,3696260203,13427049580,11397186924,3968947690,2483697836,21722884332,4253751852,1,207483136,33,24577024,3,3904,128009,64013,7,105104192,626590662,817178119,445207761,543209877,8660522,528614060,24577025,3,3904,128009,64021,7,198936640,319976706,136576134,563610439,117954061,12395348,58413228,24576066,3,3904,128009,64017,7,134219968,457591170,46512524,381057169,2902742,228107880,924630508,24576067,4,36672,64007,64021,64044,7,118558400,38897229,29946064,108095318,45507491,45960938,294076780,24576068,4,36672,64007,64017,64044,7,124506944,349664194,312016647,14844816,91719893,90789098,966439340,122880261,7,153408,832007,64012,128017,576023,192042,256044,7,106295040,390016002,90515783,37467340,21674580,390022358,227371564,1638662,2,2752,12823,7,59371456,162712450,856220870,115960334,32351842,483124904,23310444,1638471,2,2752,12823,7,86006336,11567106,240784838,43806285,215352533,84936040,62845996,8456,1,92,7,385508866,437059721,678911116,271513554,72412503,532348194,516624300,24576073,4,30784,128009,64017,192044,6,298322498,44783185,465117650,17459797,283366934,231536098,9226,1,98,5,78960391,248615497,207524429,217965198,57673192,12288267,6,15168,16017,64023,16042,16043,32044,7,50133056,514056322,11052358,157185543,175676876,110189973,1450692204,24578316,3,3904,128009,64013,5,196274370,147953798,143091847,101460105,135290829,24576269,3,3904,128009,64013,4,132545798,238968850,124558935,132387875,49152259,7,58176,192007,64013,64016,192023,192040,192044,7,6697728,523466114,336196486,220955212,212670030,325632850,280340200,24578307,4,36672,64007,64013,64044,6,64912770,187603782,172460807,168058766,23413397,544537132,147456270,7,154944,256013,256016,768023,192035,192042,384044,3,215453959,1093739,236732332,24577154,3,3904,128009,64013,2,362792141,776138839,8460,1,98,3,24692489,65723597,2854167,8449,2,66,92,7,1107008,497806274,435624839,86645393,87254292,134825687,815817644,8266,2,66,92,5,58890695,74145804,25454993,88269207,97881260,24576271,4,3904,192002,128009,64017,1,7637482,6554640,6,6208,12806,12812,38422,12843,38444,3,80161218,136182726,2740231,24577160,3,3904,128009,64021,3,371007302,337867477,563757655,24576076,3,3904,128009,64021,6,378230918,119516935,30464650,55480524,190589205,274806359,24583175,4,36672,64007,64013,64044,6,254586438,226680455,57662476,26607189,262974103,52631596,24577156,4,36672,64007,64013,64044,5,157665159,23236813,51578644,86842216,191946924,24577030,4,30784,128009,64021,192044,4,113772039,50012116,6315927,102288748,24578312,3,3904,128009,64017,6,614437766,10120711,107590029,174908244,306869352,30426156,24578309,4,36672,64007,64017,64044,5,19649666,93620166,145436423,91957385,40520394,24577041,4,36672,64007,64021,64044,4,228290567,25535885,4683988,289605484,24583174,5,36672,192006,64007,64021,64044,4,84429190,21335636,203318551,87608492,12288082,6,15168,16017,64023,16042,16043,32044,5,281194951,90170577,95473623,33483370,513824108,0,0,14,4725854380,4814209421,4657914275,4704096680,3887919532,3142193617,2277102187,15703356067,6846153580,3333817260,12694078819,2542786026,40182023659,18122209515,3,11805505,809954562,428361984,4,10645091436,947164631,9488078316,30053382956,6,94024769,94115586,5128256,12703043,149949700,639877061,5,2133950924,13412016619,71964385772,26642990572,28494695212,6,22394118,60702791,619779464,100730433,97274944,191869060,4,2209895532,4079372972,2290043628,8092511020,5,14435911,33466689,330072130,310490688,1265668,17,860733610,8176017,4637061546,8287879658,7883264675,17287017128,11907515223,2032247658,3110773844,5937189996,46699902124,830727528,5699233239,1805485544,6942828012,5871327787,15747906092,1,570000645,19,8786960428,31964815532,1128120725,14137876907,1752642001,1575268821,21324280278,4687032808,1665847786,29821657580,1357755153,228844330,8342516524,1046537301,18917025068,1606350186,30694623788,1880758955,45146647340,3,322296264,39038464,92299779,16,1973551497,14500848023,11947606435,31177925068,4277039595,35574067692,11827630691,18555818604,725181271,8492979307,4788233324,17210586263,449324503,4220835299,5722774187,36111817452,4,30605449,140423240,42661761,264949315,14,1814802603,16803381667,1108525521,1441423850,17386418668,1843847767,5347570540,10753627051,3449656675,28942333399,9285785067,16727639532,15243020844,4056754988,3,172091393,16744384,88326147,16,302899370,2346873258,4270424492,4738007500,10942763473,22614368747,44835906028,2732470890,197583658,242689386,5411575267,55440874,3806943459,6295898344,4729121452,7158299436,4,18285577,85429120,514602115,139588036,14,4518347171,7562715560,458072491,5254754772,11108286952,942375402,29873459692,1511052369,1457607767,316929128,762242220,2042672599,29696136684,3065870892,4,37444166,273915842,91319232,108962244,10,9259016618,2532323756,4109820394,19197600236,3503800919,2225103660,11820778860,16249599459,14381811180,58685344556,5,126477001,192282184,61051009,110453888,168504580,4,1016754641,8485360748,872589996,861661996,5,71059017,115641921,33977856,20459459,124536836,18,14345674924,4795490730,27878420907,17315893676,16695861713,2766807509,10410344918,15719637484,599782184,1688048426,563856209,2336691052,8327492707,442901608,11634697516,4452455852,2060606123,8555277100,1,483401605,6,1349804458,2609779153,37084467692,676803948,37416732140,5641100076,5,131383112,295381698,75835712,42923779,238847173,15,19956310435,11524178344,645231057,94351843,12515340778,1419764394,3586921324,5864866732,3776636008,5116847459,262235607,11456468460,5704792299,3404552875,3376888620,5,148787017,83718216,102630082,233859332,461921477]
private theorem ok_15 : checkLeafNats false 21658 G_33 L_15 = true := by decide +kernel
private def L_42 : List Nat := [1000000,0,158241,10529,10,94324179088620239504654,36644913303204527969326,113589949126271174493439,92027871096291633186153,37975774343398458180753,149354302394055133674661,1773575783436154283505,46377081320446330193395,37771982826532642684305,94851730096778159611019,21,384001,3,32704,64008,64013,768003,5,14144,128008,64020,192022,192038,128038,4,2496,32008,32037,32039,768033,6,46272,192008,64013,64016,192023,192040,142,2,70,103,448009,6,15808,64013,32022,96040,64041,32042,2176073,7,43584,192013,384014,256023,768035,128041,128042,640108,6,11328,128014,64021,128023,128036,128041,1920090,7,41408,256017,384023,384035,256036,320041,64042,139,2,70,104,2688105,7,18624,128013,320016,960023,576035,384040,576041,203,1,99,206,1,100,384018,3,32704,64008,64017,768050,6,46272,192008,64012,64017,192023,192040,102406,6,832,25604,12806,12812,38422,12837,2688122,7,18624,320012,128017,960023,576035,384040,576041,1152044,7,37056,32016,128021,192039,192040,96041,96042,384036,3,32704,64008,64021,115212,7,4288,6416,19222,12836,19239,6441,12842,174,1,103,20,5177242025,16439566820,2618683879,6541312552,463430185,15573840617,3602686735,11301845,8363541463,240112612,2936054757,6988874728,1483551831,1328174313,12810536420,8110900713,206567658,1797740842,1772239402,2080627306,3,17693376,47359041,194900098,38,172032256,7,18624,320012,128017,960023,576035,384040,576041,7,9516813,802812304,955334929,814597399,789604196,160444201,281130,40961025,6,11328,128014,64021,128023,128036,128041,7,259085440,81591368,42240525,56757908,444579159,178563688,11400746,139265026,7,43584,192013,384014,256023,768035,128041,128042,7,97131328,282881476,1769074888,155079116,158517649,325989911,93500202,122880259,7,41408,256017,384023,384035,256036,320041,64042,7,140455430,1141912203,558865807,109335253,458855766,24989156,27765034,24583172,3,32704,64008,64013,3,395380307,99597207,40861354,49152261,5,31296,64012,64017,192023,192038,7,411238800,483836561,116588245,47433495,231511780,43524265,60265962,24577158,3,32704,64008,64021,2,235937171,33765290,49153031,5,14144,128008,64020,192022,192038,5,102085192,621776139,69535055,48154135,17799530,49152264,6,46272,192008,64013,64016,192023,192040,6,137499078,308807752,77003339,181439955,60624662,374264803,172033033,6,74688,64013,256016,384023,1152037,192042,5,241632838,219321803,254450003,98862615,15259818,6554634,6,832,25604,12806,12812,38422,12837,3,146637318,74959185,100829604,24577035,3,32704,64008,64021,3,473576971,93428756,135953321,49153036,6,46272,192008,64013,64016,192023,192040,4,98850316,74831573,220267428,12182954,24577159,3,32704,64008,64013,4,147388935,15803723,270058775,11676714,40960077,6,11328,128014,64021,128023,128036,128041,5,5828492,13505683,252103061,51477097,74801834,24576071,3,32704,64008,64017,7,219609479,80115976,655139597,649866833,556584917,18683492,63346214,139266317,7,43584,192013,384014,256023,768035,128041,128042,3,319749131,321937879,71799722,172032269,7,18624,128013,320016,960023,576035,384040,576041,4,27191181,336024791,294042531,122622378,49152262,6,46272,192008,64012,64017,192023,192040,7,508661256,1949389,218857876,179978517,17344919,156418341,29266024,24578310,3,32704,64008,64017,5,242935174,158824519,251422539,423377555,17641194,1638468,2,2752,12823,7,231063430,56930184,372599820,309714893,31260373,92990615,25193638,1638665,2,2752,12823,7,318561988,79272710,149831752,166363853,240091600,291312081,58695207,139264270,7,43584,192013,384014,256023,768035,128041,128042,4,547320611,14388644,162040425,92939882,24576266,3,32704,64008,64017,4,2806854,7186068,260856611,28656425,204879,3,192,1623,1641,2,88503688,14819690,205057,3,192,1623,1641,3,119067144,551060239,45014762,49152080,7,43968,192004,64006,64021,192022,64037,64042,3,27938182,47255977,1277290,21504081,6,5952,16017,64020,48023,144037,24042,7,63049030,209645960,171679693,141868496,147889617,163572375,27113189,24576072,3,32704,64008,64021,7,123244800,306672648,161694925,37756945,367450071,155333289,31276394,122880082,7,41408,256017,384023,384035,256036,320041,64042,7,96365184,58752520,111818124,176807249,819893399,125695141,48701546,49152083,5,31296,64012,64017,192023,192038,1,207794903,49153028,5,31296,64013,64016,192023,192038,6,84927494,471501259,258131791,131752084,154480023,110357027,8193030,4,2496,32008,32037,32039,5,45675336,22987851,446278739,208788311,32275626,40961152,6,11328,128014,64021,128023,128036,128041,4,249846613,631575,32846889,150962346,139265170,7,43584,192013,384014,256023,768035,128041,128042,5,223207629,413550295,1014605603,447320809,182632170,11468884,6,10432,12813,25620,51223,64037,25642,1,146993171,57345044,6,11072,256013,64020,128023,384037,64042,4,56149132,115525141,163796580,113506345,172033039,7,18624,128013,320016,960023,576035,384040,576041,6,87608781,256348112,232577111,19164131,69076328,475505705,0,0,10,385401235,1783591336,1038656207,2531709731,3747214185,256837091,8681428452,675948772,18751740137,449862186,3,148873472,500052354,296155651,7,8908124579,399987689,19422295511,45337613795,3754666218,11700472425,1254673002,6,168766596,69941761,88566661,182154246,243807367,300747976,11,6108259113,620979305,4912248042,17674020311,25688167907,2600125924,9022756329,25256663273,3165080105,19323890281,309037738,4,235970630,11418823,208710146,329972035,5,1906160873,258598371,8124196324,3300845802,6537386281,7,57994688,245552772,143395905,5342533,169190406,652129410,4042499,19,5844746787,4866806500,2138227491,11068769065,8114733924,2556916817,8693474391,377861226,1285006691,4221273449,29006280151,83750524387,37644297705,221607402,23619234025,3055384810,14060652841,10338183785,2838227562,2,425352706,183460808,12,16905286057,602313833,6740022743,25313957347,11530429924,8744371689,4029220330,301328611,2934880484,14639200489,2997606954,243587690,6,25699264,107907652,222065286,48545287,314557314,139364291,13,4013638121,4211761705,389632740,4702258133,4794315748,44328510441,643781610,3941610729,4848457187,8009324771,8494008616,4625508905,321079978,4,37413769,1977251462,42858887,97020872,16,9189769257,6327898852,964104983,6477124713,14016296407,11566056931,2758669796,8951453159,16239625705,2277001443,15176292585,5472717034,6994815272,3428772137,11060992553,2181216874,3,158866697,134882181,3773959,16,5489619369,31335838249,1634882252,2566296343,33997243343,4476109801,3272573930,5257336023,826455511,66467304,25113884899,4106483940,10165831913,16406882601,1279490473,599042602,1,929156678,14,10020303273,3478102500,169079523,4428223460,6749115369,53269610,1358939369,4946609623,3173516772,5438506473,4477970666,1135516138,976546346,120719978,6,122593481,15308356,70534977,119907590,66508423,46387394,11,5829698665,14926587351,21094528483,19665618404,4419991017,8161572330,21142190313,6043613418,2641299754,6007257705,2255043178,6,57696649,83011776,144850948,53889089,506437254,203587843,3,5310059991,1861797347,5130201315,3,97758404,410283330,314058627,15,11624067497,7756899027,2702177194,121140586,22960313815,12877403619,27490678244,22010705385,6365496810,4093458660,15957203177,4370798826,6016420137,2280581418,6768962154,3,511267910,12931655,138939010,8,297567081,1074943063,5148132823,12495250915,1561822697,12649826537,1470552298,3778189929,5,71025024,6499329,278455750,93074375,23121155,15,18661405097,2744750871,6057091881,4614280535,3178661225,566453610,12233205207,21215000036,9554511337,2374141418,3100801258,6780422441,42862890,289032746,1754901098,4,140336452,52821889,197785670,32781443]
private theorem ok_42 : checkLeafNats false 21658 G_85 L_42 = true := by decide +kernel
private def L_43 : List Nat := [1000000,0,824543,0,0,21,96001,6,9728,8016,16036,8041,8042,48043,640003,7,42944,64015,128019,256036,128041,128042,448043,80038,7,3904,24015,48019,16036,8041,8042,8043,224033,7,21184,8016,32021,32023,72041,40042,128043,384009,6,20672,32016,64036,224041,32042,192043,96073,7,1984,32014,16023,32035,16036,16041,32043,640108,6,11328,128014,64021,128023,128036,128041,512090,7,11072,64017,128023,64035,128036,128041,64043,160011,7,3136,16015,32019,64036,112041,32042,112043,896105,7,14528,128016,320023,192035,384041,64042,128043,203,1,99,206,1,100,128018,2,11968,64015,640014,7,832,192015,384019,448036,384041,64042,384043,5376050,7,430272,1600012,64021,768023,1728041,960042,3072043,80006,7,3904,24015,48019,56036,8041,8042,48043,896122,7,15936,64012,64017,320023,64035,384041,64042,32044,3,1472,16019,16041,128036,2,11968,64019,32012,5,1472,16019,16036,16041,16043,640046,7,832,192015,384019,128036,384041,64042,64043,25,10156363817,21093220395,6765003561,32142848811,4120679375,94054081508,13833235,58166752292,2446984233,36489040938,12974814251,29936485476,41563395178,44299875539,30646502628,6337471850,4568102378,1561445867,27680057636,18132977961,983005482,362183273,4930284138,15305108075,10462726827,0,37,57344256,7,15936,64012,64017,320023,64035,384041,64042,4,527854679,415532003,98561705,9123947,40961025,6,11328,128014,64021,128023,128036,128041,7,143347904,656616076,871878485,567083876,30496361,138085226,2007064811,6145026,7,1984,32014,16023,32035,16036,16041,32043,7,90021632,2283493644,1190559952,376302231,727338724,527326825,2725435499,32768259,7,11072,64017,128023,64035,128036,128041,64043,5,67094737,733887588,712067753,369598314,1713350251,147456260,7,153024,64012,384015,64017,960023,192036,192042,5,172567244,109731349,15097751,77383012,658192683,8193157,2,11968,64019,6,221094284,131143697,143192855,104004009,88708906,461343275,40961030,7,42944,64015,128019,256036,128041,128042,448043,5,172129232,92432149,880549801,54376874,939791019,14336263,7,21184,8016,32021,32023,72041,40042,128043,5,240172823,105476515,48567977,55135466,558891115,34817032,7,30016,48016,224019,240023,304036,32042,192043,7,381925136,280010065,227754071,62041763,734568356,197369066,1299509739,5121033,7,3904,24015,48019,56036,8041,8042,48043,3,106341199,251703441,451493739,8193034,2,11968,64019,7,288122448,149530385,53908439,731137059,97499300,385074857,952756587,14337035,7,21184,8016,32021,32023,72041,40042,128043,1,357122707,6145158,6,9728,8016,16036,8041,8042,48043,5,36831313,469522391,93709924,2598250,407391723,40960076,6,11328,128014,64021,128023,128036,128041,3,59343127,651462371,804785259,8192070,2,11968,64015,7,3177796047,1071807120,970029091,713129956,198828713,142162602,129650539,6146316,7,1984,32014,16023,32035,16036,16041,32043,5,67081934,261449251,244351145,44362474,485277611,57344268,7,14528,128016,320023,192035,384041,64042,128043,1,385947819,344064261,7,430272,1600012,64021,768023,1728041,960042,3072043,4,375107411,676299108,104397162,1159648939,8194309,2,11968,64015,5,190028623,74321124,462924713,172176746,425250859,1638477,2,2752,12823,4,167968462,144397712,471013077,123411876,1638664,2,2752,12823,7,532376528,627689681,95802325,206546007,264289572,9078313,19458347,6144270,7,1984,32014,16023,32035,16036,16041,32043,2,947326755,46901739,204879,3,192,1623,1641,4,752793103,29365331,69084010,289679595,205057,3,192,1623,1641,2,75770282,46961387,8192080,4,11968,64019,64036,64043,7,16834368,521981711,340640976,22668757,48239076,176519849,95821802,28672081,6,30016,128015,192023,256036,32042,192043,5,712613328,182636689,228496983,161198179,165165348,8192071,2,11968,64019,7,1956673423,572066000,73768529,799615716,417436969,133500778,550509611,32768082,7,11072,64017,128023,64035,128036,128041,64043,7,695578124,3917302606,792431696,1219944593,233244004,406633898,3168960619,147456083,7,153024,64012,384015,64017,960023,192036,192042,6,398133969,486556247,794929188,652805609,287240682,1345809771,81921037,7,80192,192016,512023,192035,128036,128042,320043,4,317375075,175932004,14396649,279150635,5121029,7,3904,24015,48019,16036,8041,8042,8043,6,176383312,433873,766493397,560203236,140738538,1350918059,40961152,6,11328,128014,64021,128023,128036,128041,2,357800526,303159145,6145170,7,1984,32014,16023,32035,16036,16041,32043,2,2002154531,1739904299,1638484,4,2752,12823,12836,12843,3,1091424015,19032420,522150635,81921044,7,80192,192016,512023,192035,768036,128042,960043,2,62044048,201758059,57345039,7,14528,128016,320023,192035,384041,64042,128043,4,298281943,853260323,83371556,184257833,32770304,7,11072,64017,128023,64035,128036,128041,64043,4,631493265,279590423,996864868,417995563,5,192735290878249,499744890366251,423928527444587,74303577922219,573534555323115,0,16,10450477099,19027297193,3745498026,532370449,17684370468,20442735657,4585681962,16147465259,19954324585,845464939,57867954409,336697578,50614823204,18976631081,15000537386,49320151339,0,11,5086536747,3761886289,2817115242,45340587479,31601456617,3572606442,13840480489,30447261931,23877245545,5217540714,5309852331,0,15,12157002852,3570103401,12639786090,26327401579,2678834411,50039846359,33129563619,84857062889,3330360810,7524944105,20809832745,68000537193,18073061994,3926637226,4490521259,0,10,23453074903,36970391011,24208782825,30164538859,56572508387,2219292964,15130982699,29819517545,1855933034,5704915627,0,19,2001489956,7001195300,13015479081,16041726929,3945292778,13487174692,43417293867,10604160083,60396381412,30419268969,27360073066,40489829847,2531509731,29242586601,36677683427,20377114922,3022686826,6399249066,56096758443,0,17,13524902699,17934529487,24243594218,152257641,4818740458,1624442217,52180923863,33600108003,82444875241,1048372715,8163203299,11494607081,1896188196,31862848105,1977789034,378895018,1958636203,0,16,8128484388,14013588521,12786410539,11253020010,7004890475,2440246743,3131626986,16000488939,160703060195,5569063145,106333137131,34251106596,7074933033,4052175146,7066069609,11555506859,0,21,9531920425,10713277219,8069763882,2060821291,2061759504,5542953,7636022371,19487126635,11324880233,1560225130,1921078743,3546531299,19253573092,14817617385,6227940842,21766911467,47289485545,20994070820,4109617449,6668601961,4271073963,0,22,971280426,136332241,13935477796,13566870569,5484733482,4143354923,854226001,5279815017,366151018,6994761193,5463004650,21298767339,99741636835,27740354788,26503526633,7416617194,132447668459,48481896740,20814768425,15342340394,20582590763,1531759274,0,18,4003169066,3446359056,7513973796,6047269929,3644466283,4203693267,876995946,15174952425,4653237738,8901473771,22160156900,12581148905,3115387172,6417574185,3955923243,10521717353,6865345131,6791027371,0,17,600392490,28123730731,347268074,555385937,1475343465,4157674859,18698180055,908244451,30843987433,23879600361,6649145636,24745986665,1371720298,27043142251,2375735978,25453570731,55396088555,0,11,7871767657,7644489175,4283766243,10138158569,13065844203,22386940131,24750393636,7929620777,1294891625,960105066,1237498538,0,15,8663704361,42387252011,12623553451,2649998442,247346537,16941143511,48430302697,1959568874,12444211492,28117260585,29143153257,52072483435,386443946,14484269739,49483287275,0,17,318436138,2362233961,14549886059,12587562195,7566218602,10472596843,68633232867,24576017892,24505612516,46007982372,53992249641,10134878506,48239307051,43002960489,16716466794,2905590443,21903715051,0,20,3662569508,1574298391,38309872526,25159316452,30069795,21242987607,32156071017,22892090475,3587839203,8103503204,19577202025,13096392151,30664091113,27412596964,17294919972,21006072105,16452962921,44244888171,1114737322,3638803115,0]
private theorem ok_43 : checkLeafNats false 21658 G_87 L_43 = true := by decide +kernel
private def L_44 : List Nat := [1000000,0,246489,28249,10,1815153929288526204082,75706326250220519335211,78850479829697832207692,51577985153903563491014,132036739382039365600445,75593694540947970278402,75602736064864296199443,87111230494074767692947,71584164462945338561821,3029456540542878922439,21,384001,3,32704,64008,64013,1920003,7,95936,192006,320008,64013,128020,192022,192042,1920038,7,75968,192006,320008,256012,192021,192022,192042,2304033,7,148672,960007,64008,256013,192016,768023,192042,142,3,70,71,107,384009,4,15552,64007,64013,128041,201,2,66,99,236,2,66,107,512090,7,11072,128006,64017,128023,64035,128041,64043,2304011,7,8256,256007,64013,192020,384022,704041,192042,2688105,7,37824,256013,256016,960023,192035,1152041,192042,203,1,99,206,2,70,107,384018,3,32704,64008,64017,2304050,7,158656,960007,64008,128012,192017,768023,192042,1920006,7,75968,1152006,320008,256012,192021,192022,192042,1344122,7,27456,32012,128017,480023,576041,96042,96043,384044,4,15552,64007,64021,128041,384036,3,32704,64008,64021,768012,7,13632,192002,192006,64012,64021,192022,192041,174,2,71,107,22,84488234,3564933290,14862901639,8048193935,3099713942,17978065323,10659742185,7079182827,12080558633,5797978666,1469653739,2286654249,1064747818,247120849,2664735715,9662985257,346166353,1018144105,17059399145,1596188138,1365826154,1897519787,1,429056768,39,86016256,7,27456,32012,128017,480023,576041,96042,96043,7,672736066,494692934,648799948,148536592,685924055,713794147,13834538,9217,2,66,107,7,164883840,554401986,106282822,759441160,3628300,251855765,235250135,9218,2,66,99,7,116282368,346477895,1602148491,713077196,194360081,185060438,17207018,32768259,7,11072,128006,64017,128023,64035,128041,64043,6,156695110,578296967,863449611,514846227,328975702,953194,24583172,3,32704,64008,64013,4,503574918,81783893,420345559,42495851,15360261,6,15744,24006,16012,16017,96023,24042,7,11857408,137681218,378489990,181612104,219399308,177816661,205207703,24577158,3,32704,64008,64021,5,249433670,75560711,157588367,358137619,44783447,122881031,7,95936,192006,320008,64013,128020,192022,192042,5,9307394,28854855,286639307,61558163,295300567,147456264,7,148672,960007,64008,256013,192016,768023,192042,6,180551170,90166278,93090503,66372171,91586387,5459881,61441033,6,55104,576006,32016,224021,384023,96042,6,524930694,9891016,222314955,94809231,104786711,95722026,122881034,7,75968,1152006,320008,256012,192021,192022,192042,2,43586771,37335529,24577035,3,32704,64008,64021,4,195087883,26124045,107683540,29673257,147457036,7,148672,960007,64008,256013,192016,768023,192042,4,41949510,52508236,143988757,102142571,24577159,3,32704,64008,64013,3,206603463,166061515,176218511,8269,2,66,107,4,592035206,169458453,208091607,138591337,24576071,3,32704,64008,64017,7,124702912,72135688,33920400,146894868,163166614,7470889,25742570,10509,2,66,99,3,218153350,108775821,113941609,172032269,7,37824,256013,256016,960023,192035,1152041,192042,5,157851782,117737741,157968087,134670051,388534889,147456262,7,158656,960007,64008,128012,192017,768023,192042,7,27671360,161885064,883090315,75772241,138357655,369843433,84413034,24578310,3,32704,64008,64017,6,522082630,45756428,153526991,705765907,154496471,63949161,1638468,2,2752,12823,7,35348096,344248710,351160776,32094860,75019605,308610583,7847018,1638665,2,2752,12823,7,80428480,209988870,17367879,472123467,24605388,30904592,86987543,8462,2,66,99,5,673914630,77961101,670890839,94016483,208812201,204879,3,192,1623,1641,2,90981063,298977615,205057,3,192,1623,1641,3,180437319,275055887,131058135,24576080,4,32704,192006,64008,64021,3,68529478,149293199,35601577,15360081,6,15744,144006,16012,16017,96023,24042,6,9125440,88994893,539172110,256363924,114775383,3050346,24576072,3,32704,64008,64021,7,140197440,94138567,79497864,224341581,35103313,107725079,75536554,32768082,7,11072,128006,64017,128023,64035,128041,64043,7,1007835654,294333384,406999116,384654928,7836437,651522455,91317866,15360083,6,15744,24006,16012,16017,96023,24042,4,110880655,22881169,230108777,61711210,10241028,6,9664,16006,16013,16016,64023,16042,6,169861894,154338315,198953743,9076756,42599913,48072682,122881030,7,75968,192006,320008,256012,192021,192022,192042,5,92190914,35851270,499730067,77727447,10361705,9344,2,66,107,4,57284870,208807573,408634903,788024041,9362,2,66,99,4,52251718,325279373,511367255,309329641,1638484,3,2752,12806,12823,2,171608211,22435499,10241044,6,9664,96006,16013,16016,64023,16042,2,115629063,456344211,172033039,7,37824,256013,256016,960023,192035,1152041,192042,5,201527750,130600589,459248526,355933463,286877801,32770304,7,11072,128006,64017,128023,64035,128041,64043,6,1205558918,379558737,177382548,1037029975,650962729,283491434,122887187,7,95936,192006,320008,64013,128020,192022,192042,1,10452778,0,0,12,13384450455,22754996643,33312653737,15414153643,41168536271,17242211555,5993760087,5338523095,3126420969,3704223211,8240511593,21388589675,4,337641345,430457410,281279427,109780164,3,23149663703,4624815594,1538984553,2,1136272066,111235843,8,38251819433,7228981675,7262848471,44001940963,369804779,18187094249,4982925929,11491830378,6,28337221,33155014,552298112,22738691,268519111,674031812,1,4743045547,7,100983621,47402374,254072256,9128584,160121351,236193993,375267844,17,27804000657,44386107817,11489329578,40076608297,55343072235,876979241,29829215319,4477642027,44501210583,38273652195,51830724073,9527375338,21563495915,23837632745,1171400938,8864467562,7901604523,3,74410624,546729672,484540297,13,42300830095,4616106385,38466671017,9467457962,2876826473,5765321706,10409948394,5378586071,7204185571,14298109417,8746821099,5615704297,1183595114,4,277304962,62813187,302151177,243736580,7,538694033,1103856042,3728946025,405840853,1217504745,3194755305,10593380969,5,66504774,103060808,73226371,39525895,1683999753,18,14184775721,12322066831,25794503081,3207655850,11288388011,9185628650,4456842025,13235319723,2811868138,6754018409,14870529449,17086571991,41583150563,25683883499,6533089513,16805345515,8275405418,2551786219,4,239496384,433167752,111502722,272282372,17,5091860880,4524659113,3148591530,1928298923,26608820777,402715497,3214672747,13701694423,9379050539,11393565801,173991018,22967903447,2224178583,8702006697,1432606186,14047692267,995060330,4,95489669,485152641,468065864,845609161,13,10067857807,12112576919,23418925481,3220283818,3797152233,4801937898,13011231465,228516759,17864250345,1332872170,17011267031,16878790115,3216808554,5,94611973,219870336,273956360,335359689,286544452,11,37712437655,28446871971,25853923753,5135770026,3963499625,500253993,24510571991,34972243435,27838048489,14905109097,8326650474,6,393616645,15931328,396815688,259804231,377742921,87629828,4,6160249705,1498306026,23124201,7099652713,5,23216838,192379072,424007240,24025475,285012553,12,21772116367,16154411415,9006969257,4625715626,4938756815,4704215915,9187066858,27423147479,10520495593,4028921323,1259899498,10930956907,3,346372992,93368008,548045641,13,5743694225,34036552087,3003490723,38554804649,860651946,5008213079,16336168407,34201572841,10433119722,5556398313,40322042473,6581766762,12317571691,1,330595913,16,4322046349,5934305681,29060923817,19620463018,45088408107,4621128471,3461882667,4654982187,1357534505,3326399831,4499740073,10433881559,25670026731,134912618,53275794027,10631260843,4,520090501,81702145,153839176,708657417]
private theorem ok_44 : checkLeafNats false 21658 G_88 L_44 = true := by decide +kernel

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
    (hExcl : ¬ (0 ≤ evalLin ⟨-95, 0, 0, 0, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-375, 0, -2000, 1000, 0, 1000, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨140, 0, 0, 0, -1000, 0, 0⟩ z0 z1 z2 z3 z4 z5)) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-95, 0, 0, 0, 1000, 0, 0⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun he0 hG0 hG => split_step ⟨375, 0, 2000, -1000, 0, -1000, 1000⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-140, 0, 0, 0, 1000, 0, 0⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_5 hG0 hG L_0 ok_0)
        (fun _ hG0 hG => split_step ⟨1070, -1000, 0, 1000, -3000, -3000, -1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-70, 0, 1000, 0, 0, 0, 0⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-2250, 3000, 2000, 2000, 2000, 2000, 3000⟩ G_9 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_1 ok_1)
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_12 hG0 hG L_2 ok_2))
            (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 0⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨-2225, 3000, 2000, 2000, 2000, 2000, 2000⟩ G_13 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_3 ok_3)
                (fun _ hG0 hG => split_step ⟨-860, 2000, 0, -1000, 3000, 1000, 2000⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_4 ok_4)
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_18 hG0 hG L_5 ok_5)))
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_14 hG0 hG L_6 ok_6)))
          (fun _ hG0 hG => split_step ⟨-280, 1000, 0, 0, 0, 0, 0⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-2270, 2000, 3000, 3000, 2000, 2000, 1000⟩ G_19 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_7 ok_7)
              (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, 0⟩ G_22 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_8 ok_8)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_24 hG0 hG L_9 ok_9)))
            (fun _ hG0 hG => split_step ⟨-265, 0, 0, 1000, 0, 0, 0⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨645, 1000, -3000, -1000, 0, -2000, -1000⟩ G_25 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_27 hG0 hG L_10 ok_10)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_28 hG0 hG L_11 ok_11))
              (fun _ hG0 hG => split_step ⟨-2290, 3000, 3000, 2000, 0, 3000, 3000⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_29 hG0 hG L_12 ok_12)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_30 hG0 hG L_13 ok_13))))))
      (fun he1 hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_14 ok_14)
        (fun he2 hG0 hG => split_step ⟨-140, 0, 0, 0, 1000, 0, 0⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_33 hG0 hG L_15 ok_15)
          (fun he3 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3⟩)))))
    (fun _ hG0 hG => split_step ⟨400, 1000, 2000, -1000, -1000, -2000, 1000⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_85 hG0 hG L_42 ok_42)
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, 0⟩ G_86 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_87 hG0 hG L_43 ok_43)
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_88 hG0 hG L_44 ok_44)))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
