import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H2_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨500, -1000, -1000, 0, -1000, 0, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       ¬ (0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * a 0 - 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * a 0))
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
      ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩ z0 z1 z2 z3 z4 z5) →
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
    rcases hIncl with ⟨hi0, hi1⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    rw [hhp_iff] at h4; dsimp only at h4
    rw [hhp_iff] at h5; dsimp only at h5
    rw [hhp_iff] at h6; dsimp only at h6
    rw [hhp_iff] at h7; dsimp only at h7
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4], by linarith only [h5], by linarith only [h6], by linarith only [h7]⟩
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

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩]
private def G_3 : List V7 := G_1 ++ [⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_5 : List V7 := G_3 ++ [⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_7 : List V7 := G_5 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_9 : List V7 := G_8 ++ [⟨500, -1000, -1000, 0, -1000, 0, -1000⟩]
private def G_10 : List V7 := G_8 ++ [negV7 ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩]
private def G_11 : List V7 := G_10 ++ [⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_13 : List V7 := G_11 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_14 : List V7 := G_11 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_15 : List V7 := G_13 ++ [⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_55 : List V7 := G_2 ++ [⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_56 : List V7 := G_2 ++ [negV7 ⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_57 : List V7 := G_55 ++ [⟨500, 0, -1000, -1000, 0, 0, 0⟩]
private def G_58 : List V7 := G_55 ++ [negV7 ⟨500, 0, -1000, -1000, 0, 0, 0⟩]
private def G_59 : List V7 := G_57 ++ [⟨-500, 1000, 0, 1000, 1000, 0, 0⟩]
private def G_60 : List V7 := G_57 ++ [negV7 ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩]
private def G_61 : List V7 := G_59 ++ [⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]
private def G_62 : List V7 := G_59 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]
private def G_63 : List V7 := G_61 ++ [⟨500, -1000, -1000, 0, -1000, 0, -1000⟩]
private def G_64 : List V7 := G_61 ++ [negV7 ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩]
private def G_65 : List V7 := G_64 ++ [⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_66 : List V7 := G_64 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_67 : List V7 := G_60 ++ [⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_68 : List V7 := G_60 ++ [negV7 ⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_69 : List V7 := G_68 ++ [⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_70 : List V7 := G_68 ++ [negV7 ⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_71 : List V7 := G_69 ++ [⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_72 : List V7 := G_69 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_73 : List V7 := G_71 ++ [⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]
private def G_74 : List V7 := G_71 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]
private def G_75 : List V7 := G_72 ++ [⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_76 : List V7 := G_72 ++ [negV7 ⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_77 : List V7 := G_58 ++ [⟨-500, 1000, 0, 1000, 1000, 0, 0⟩]
private def G_78 : List V7 := G_58 ++ [negV7 ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩]
private def G_79 : List V7 := G_77 ++ [⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_80 : List V7 := G_77 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_81 : List V7 := G_79 ++ [⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]
private def G_82 : List V7 := G_79 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]

private def L_0 : List Nat := [1000000,21502,208546,345510,8,117630134384210391024794,120431048970065502225523,42317839293991156321327,149356248194579287536679,22105143733675942552598,42021057409413806628121,119104396026102616638570,124855386404571393770657,25,384042,3,3904,128009,64017,18757,7,2123,3022,11479,2137,9372,7261,13599,198,1,92,384025,3,3904,128009,64013,163,1,93,32076,3,64,16010,16014,139,1,91,178,1,94,896098,7,35136,192010,64017,256023,192025,64028,256029,128081,6,4928,32011,32014,32023,32025,32029,640003,5,27712,64013,128027,192028,192029,256005,7,7488,64011,128023,128028,64029,64030,256031,134,3,92,94,95,192040,5,22592,64009,32017,96023,96031,128056,5,1856,64009,64023,64030,64031,25668,4,2752,12823,12828,12831,128100,5,7488,64015,128023,64028,128031,32012,5,64,16010,16014,16030,16031,25648,4,2752,12823,12830,12831,128034,2,11968,64015,141,1,95,514,4,64,155,156,158,25712,2,2752,12823,128017,2,11968,64011,32010,5,1024,16009,8027,8028,8030,21,6864064543,28123419228,13797696203,8968323803,6987444959,4139619151,13844312919,9398125404,10395800471,67681473439,486347732,9075074142,21457171934,14490117852,16715765470,46961194719,20288456476,31984498462,296662815,77914552223,14175725535,3,2359232,49068225,55251330,46,8192256,6,4928,32011,32014,32023,32025,32029,7,150614208,331087371,961594391,1108856860,357124253,751616606,1084644511,24577025,3,3904,128009,64017,7,97584384,173439307,951185943,250546780,426369245,518536926,505342111,24578050,3,3904,128009,64013,2,754141518,306435359,57344259,7,35136,192010,64017,256023,192025,64028,256029,5,72234315,376159255,31424091,151942941,423011935,2049028,3,64,16010,16014,7,220015232,180586057,322828618,358891278,72766231,41038172,665468062,8261,1,94,7,105706112,166614283,183811607,84674009,469225436,101781213,313805791,8193030,5,7488,64015,128023,64028,128031,3,121775181,4623255,166069535,16384133,6,7488,64011,128023,64029,64030,128031,7,113515328,1153462859,1555927823,1994715351,1734661468,304538974,1653939871,2048071,3,64,16010,16014,6,1090226313,391140622,781253719,1463988508,567488350,938347103,24576264,3,3904,128009,64013,2,139915409,101430046,24576265,3,3904,128009,64017,4,170501835,397870733,352538332,183017695,8192266,3,1856,64009,64023,7,21516800,5650061,465362583,271502297,67654492,12062941,402471455,8192139,3,1856,64009,64023,7,32700032,16244681,131039758,197066775,19928924,155106398,28546271,1638662,2,2752,12823,7,88891712,163241801,112397322,463728207,320120092,333376158,15924447,1642758,4,2752,12823,12830,12831,4,74729611,62007124,2082590,176264287,8192076,3,1856,64009,64023,7,100566144,213064713,16079754,89026388,563972439,85775772,55772958,8192129,5,1856,64009,64023,64030,64031,2,75720663,4472540,16384514,6,7488,64011,128023,64029,64030,128031,3,146389457,353214868,306992990,1196556,6,2123,3022,11479,2137,7261,4255,5,511021643,387028503,200974684,7557214,425621983,9293,1,92,3,89684109,36138459,278355804,1196551,7,2123,3022,11479,2137,9372,7261,13599,3,346851991,585741404,534481951,1640579,4,2752,12823,12828,12831,3,118806743,568782940,293395103,8705,1,94,3,357154827,47402703,264043548,1639488,4,2752,12823,12828,12831,5,60032973,79953614,15340508,122367774,234268319,8270,1,92,3,152816137,113442322,6229214,24577103,3,3904,128009,64017,4,470400969,384601290,127203473,334145116,24576144,3,3904,128009,64013,4,550404491,464156813,841429271,505357468,24578191,3,3904,128009,64013,1,910604447,8194181,2,11968,64011,5,362255945,57672778,44612561,396883227,415826911,8194193,6,4928,32011,32014,32023,32025,32029,3,620697687,737242716,600353503,12562,1,91,2,242537161,145737116,24580371,3,3904,128009,64013,7,173511104,202667211,149987597,978223063,202417817,1162567708,1439539167,9221,1,93,4,72497613,45527001,123566171,177906012,39956,4,64,155,156,158,2,469436375,457684575,16386196,5,29888,64014,64023,64025,64030,2,319870174,197654559,1638548,2,2752,12823,6,19031872,320089417,373480267,217752151,104359577,221561501,57345044,7,35136,192010,64017,256023,192025,64028,256029,4,32582349,68236823,487488924,67874719,15381,1,95,2,182898633,4402588,8342,1,95,1,249495049,2050199,3,64,16010,16014,7,78935488,20048141,358325582,529664983,95849372,225547038,1007948895,12308,1,94,7,207168971,127680017,290890135,1193284572,141978077,137197726,557628831,8196355,2,11968,64015,7,148225728,278833418,392680663,240491612,135570461,217431966,855276959,24580375,3,3904,128009,64017,6,822908938,228599505,792440599,554254812,942118238,1682765087,8196352,2,11968,64011,7,259877257,235428490,38397073,769941975,64461021,530416862,1511790367,8192131,5,7488,64015,128023,64028,128031,5,261806345,680231319,267506460,265696734,532257567,1196312,6,2123,3022,11479,2137,7261,4255,1,422864651,2,212317124773340,207136309155615,0,17,93334581847,1142891097,49507316316,146957668959,21585445532,10520683167,5324268379,578528539,39269127639,27845711321,14564369884,54533084639,17630013020,21138703967,40854353692,143521658655,53405112287,3,158182914,83643779,111237828,7,4432429660,14916330079,821400657,28165211,43782915543,5886138076,2138965791,2,160832770,156434947,9,28323832412,30708806239,7311545183,13224326236,578778587,17761208028,10320328476,18045900574,14973757343,4,19443525,13855168,101251330,366784259,13,54110671447,35631882844,102711919199,4825166548,12770186196,7197864926,5721629855,2759144724,4685203036,22165067484,24699045599,22429271836,63572256543,2,205666690,77059267,14,83678978763,118788965079,43210621660,4152283871,10563535703,18957607772,57838592863,25985062359,4819797465,22377715167,409794270,14417966877,8709601054,1367586783,3,2471366,7459906,165247875,8,312652383,26583540639,9280099420,54324065753,12601660892,24609797727,38785152796,143394589,2,295174978,425251523,14,37956919903,32252084892,26605806283,593646423,3893080927,16176489375,650220820,11043853783,48265364956,46231348828,1440847582,10774640412,132572247839,15532165023,2,1244510021,424956098,7,46006010463,6108382111,9094002135,6953592281,1230132831,34094331612,16054318879,1,14355205,13,35249947292,31908242139,5167715167,13739553745,27033285595,9448793180,7034602655,25395242459,17889572316,26448881372,8448919262,13547218655,8473303007,3,266035141,326037315,136417860,11,3868553884,36276634315,11134829399,4483916639,7876416415,1018557915,37753857500,17796818524,5370504799,52180952860,27382331167,2,77852545,108520962,9,1003250268,6070379164,3296461905,103142492,33696318935,4774286812,6525449823,10298758876,5633431327,1,102917379,12,18431239004,23437882207,72792114647,10671465945,90856867292,69062231519,11492460127,7882839772,964331230,1431135967,41899964188,1794438941,3,8470464,99603522,28807427,12,10846507615,39695561419,13146968796,12254339927,17628205919,2351092692,24200431324,20461663966,5160240924,1647187741,9084909343,17855059935,2,13144192,63838082,14,772370460,82996794079,5245088599,32767124444,26792575967,67388700119,106065032668,105799493087,7367182043,48903243548,2868143901,10793932574,151842703135,46716778463,3,305999493,6281664,201046851,16,9082303065,10424873567,48262275740,19264611025,13671363423,14438233041,56274375643,2690724956,16280155295,54206006747,2380772959,25353619164,7658690270,37567002335,30782879516,6132741919,3,23553029,8247559,268314627]
private theorem ok_0 : checkLeafNats true 21578 G_7 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,0,505043,0,20,128042,6,2112,32007,32009,32010,32031,32032,128069,4,3904,64011,128019,64032,198,1,92,384025,3,3904,128009,64013,128035,6,3904,64007,64011,128019,64031,128032,384076,3,3904,128009,64021,384011,5,3904,128009,64013,192028,192032,178,2,71,95,128098,4,11968,64019,64031,64032,51281,6,3648,12811,12816,12819,25631,25632,128005,5,3904,64007,64011,128019,64032,134,2,71,92,192040,6,22592,96007,64009,32021,96023,96032,128056,4,1856,64007,64009,64023,128068,2,11968,64019,128100,5,5696,64007,128019,64023,64032,384012,4,3904,192007,128009,64021,25648,3,2752,12807,12823,128034,5,11968,64007,64019,64031,64032,128017,2,11968,64011,24,625741831,7155474460,5503324191,239915040,11846492617,26104959435,35242627534,50238472668,28417757664,20610949705,20847174236,21230539360,35729240779,8789345111,9587843932,2885686111,12837192544,32615666591,1120351455,6682768863,11845613340,22351931167,32213665568,20626933728,0,41,3277056,6,3648,12811,12816,12819,25631,25632,5,518065735,235718925,78778908,13778271,77220576,8193025,6,2112,32007,32009,32010,32031,32032,7,221789056,1070545863,400811147,159853456,729379283,1266317335,217469020,24578050,3,3904,128009,64013,2,33537984,1481575903,8192259,4,11968,64019,64031,64032,4,285332295,389690780,367806111,305716896,24577028,3,3904,128009,64021,6,401149319,810346954,342168213,627098007,299110108,244613152,8261,2,71,95,4,67962887,103856781,143145631,371216352,8193030,5,5696,64007,128019,64023,64032,5,279532679,3257481,51575181,259414620,173726752,8192133,6,5696,64007,64011,64019,64023,64032,7,110634624,911922503,1560157899,2018411539,365275548,976840415,378022752,24576071,3,3904,128009,64021,3,838556362,515270869,254590684,24576264,3,3904,128009,64013,3,183788937,347020191,190158240,8192265,6,2112,32007,32009,32010,32031,32032,4,125756555,157514445,7616592,276388064,8192138,3,1856,64009,64023,7,9970112,267699595,351829328,162139859,1187055767,419978204,1265297888,1638662,2,2752,12823,7,125301632,75511501,190575758,471386071,70862428,122114143,259134560,1642758,3,2752,12807,12823,6,571965831,29085067,248533075,37459863,239437852,202851808,8192075,3,1856,64009,64023,7,224522368,1031678855,681433738,1682881870,1018638611,1611889751,1384825376,8192129,4,1856,64007,64009,64023,6,416828103,426368457,1003261198,13064661,686451223,333441824,8192514,6,5696,64007,64011,64019,64023,64032,6,1172682695,1355081291,623918359,1052222492,124834911,609339360,8192523,5,5696,64011,64019,64023,64032,4,469055239,217581399,538186076,227229856,9292,1,92,3,173382407,284584412,230928032,8192519,4,3904,64011,128019,64032,3,260816583,236375959,322506140,12289090,6,22592,96007,64009,32021,96023,96032,4,483382215,36706773,89394204,693966240,8194179,2,11968,64019,6,158214208,519371143,516655563,938498131,287343127,611543903,8705,2,71,95,4,530619979,54638035,561426332,214386208,8193088,2,11968,64019,2,45472199,223350669,8269,1,92,6,14207943,73804816,159447123,213165717,179826967,163689504,8193102,6,2112,32007,32009,32010,32031,32032,5,589950855,1049992201,981608412,1213383903,921601760,24576143,3,3904,128009,64013,5,223361351,600430027,1487153367,1676305500,389144928,24578190,3,3904,128009,64013,7,81781504,1252430471,445951947,1095123987,181242519,512537628,915967968,8194181,2,11968,64011,7,85475584,763101639,980209481,120254154,167420311,778834463,445381664,3278992,6,3648,12811,12816,12819,25631,25632,6,508673671,61448651,811803283,137005335,382863964,596347104,24580369,5,3904,128009,64013,192028,192032,2,61692807,632708169,24580370,3,3904,128009,64013,3,574468877,45725983,133661024,8193029,6,3904,64007,64011,128019,64031,128032,3,35890375,305769161,231529632,8714,1,95,5,544545867,133236307,819270295,357483996,408751072,8272,1,95,7,112244096,558081161,606046347,1398031315,154201047,96866204,682645344,24578195,3,3904,128009,64021,7,141689984,636457223,733966923,37697555,845472279,1431320284,776908256,8192131,5,5696,64007,128019,64023,64032,4,86852169,70598154,31449815,269602976,8196371,6,2112,32007,32009,32010,32031,32032,6,11188928,1228771591,246934217,187585941,260369436,757394143,8196352,2,11968,64011,7,26897536,1038411015,190210637,1699857363,1343920023,1519765020,1367297376,8199174,3,11968,64007,64019,6,211724935,135424905,559588042,118433564,152339743,30039584,8193024,4,3904,64011,128019,64032,6,297589639,159294601,232443274,241643159,3016351,452431072,4,344015254503904,125657491080672,114029773604832,183806763178016,0,16,2753708064,15904014797,2487636448,23591338569,92618592846,112760566359,90058396256,57155969678,718303888,19920245408,3556025685,13962646871,78003172823,55387764192,23702415132,2213263392,0,10,20434014684,1849004511,3004576329,67732697695,50290917984,7996424928,18855445975,10110969628,22014322464,59059017760,0,14,2364809248,38956298699,23323927004,9337516639,778560203,6830314208,5696062285,54173217696,2892817436,11755242711,21921945047,12964390364,27637695968,8050136864,0,15,8313303497,8875114957,81979228639,29979206112,29036098121,6306493023,24691659360,4025484127,24171184992,14478243164,10970342871,9324836319,25049143072,35592374239,38558275552,0,19,58245131,4255989788,2448183328,28092129738,90773082579,32306496092,12718408287,22693712540,61825671883,54423614163,828896080,90257327004,6624666527,24461268000,108446143699,6682768855,64997598684,45032204064,57659504672,0,8,12324577756,45432160928,203166624,47383160028,19792934240,36658271703,36735137248,17897547552,0,19,213366456779,118782218707,134762144215,101544223196,46484537824,118282224331,134906352339,131251991255,46901924572,134522344160,51253208092,43494106323,396721706199,322121250012,258097198304,43664303580,73136207648,92053546975,137714456544,0,7,17431798219,560796127,6047834719,57542230752,22251013024,18057897436,7243565023,0,20,2920718345,4414664714,1882644503,533680156,94104105417,51263037911,22579958239,76280484430,106817184343,36197573258,1138991836,56284439263,6479651664,7563412371,60503360412,77431223200,8349013343,58316473815,54871463388,52425910240,0,5,6532031071,3317183136,58411995851,11402650972,43021735903,0,10,25048273367,20380684764,16909103584,4264329823,13550097248,6931621212,6124389847,27008182048,25606653919,35369105440,0,10,4371956183,55487754719,38925124064,29129818697,14653399648,41847693984,3808101197,20546409943,3404941084,34490574816,0,15,154329120,55829221843,12325671383,52412608988,28770726368,31369532107,36713444064,15410799648,58290312407,67016680668,50774164704,3407762903,36804085216,456185628,43084080928,0,18,872182222,52888433111,72963985884,27024941535,62002254431,9513022155,29382484695,57156895452,20195554016,40893772704,9180771356,1049203923,307866592471,294742205660,130658960864,4265867036,156919486240,95083763679,0,18,373657623,8025047068,6448255433,614678989,6496616919,3469677151,47723000416,59658957515,100948312800,989250381,21761778527,25113711516,3594814485,11816908119,28229338588,43823502816,15534778140,13179385823,0]
private theorem ok_1 : checkLeafNats true 21578 G_9 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,308894,0,23,384042,3,3904,128009,64017,197,4,88,92,98,99,198,1,92,128025,5,2112,32009,32018,32034,32035,163,4,88,91,95,99,384076,3,3904,128009,64021,139,1,91,384050,5,3904,128009,64017,192031,192035,1378,6,64,408,155,284,543,162,1361,7,64,408,155,284,543,802,675,1283,7,64,408,795,284,543,162,675,1280005,7,59712,64021,384024,256027,128028,64034,704035,384006,5,3904,128009,64017,192028,192035,128068,2,11968,64019,768100,6,31296,64012,64021,192023,192024,192035,192048,5,22592,64009,32017,96023,96035,128034,2,11968,64015,384012,4,10688,256009,64012,192035,64017,7,6016,8018,8024,8027,16031,16034,32035,128009,6,10048,32009,32024,32027,32034,32035,147,3,91,95,99,64010,4,2112,32009,32018,32028,241,4,88,95,98,99,23,438169624,6804008987,10122289947,4123288355,17672745935,57590743,20322231256,11189257187,15622276312,2483332437,43455948247,2319803864,31401686491,58619799004,28080211427,8431879711,14794364450,15362328099,19916715740,3495491298,23303317219,17827534620,20899739427,0,48,82176,7,64,408,155,284,543,802,675,7,181590400,250228106,10695313,549583255,209970136,570420124,236524707,24577025,3,3904,128009,64017,7,252889088,577857303,314003288,548714523,532816863,532885858,1255639523,8194050,5,2112,32009,32018,32034,32035,6,174421952,241950473,3411984719,632015189,555630935,1273324643,82179,6,64,408,155,284,543,162,7,148034368,802722441,887313482,258204689,129369500,389104287,457997347,24577028,3,3904,128009,64021,7,240900160,75304019,297157016,185607067,817435807,401832930,596957539,24576069,5,3904,128009,64017,192031,192035,7,177358272,86296853,374612824,27762395,1008783775,300346018,823235747,49153030,6,31296,64012,64021,192023,192024,192035,5,304016650,198169361,8837336,497181019,127759324,24576133,7,14016,128018,64023,128024,64031,64034,192035,7,132159040,149711689,445986698,194266705,183201880,345989019,602509343,24576071,3,3904,128009,64021,7,182280576,423795026,54884440,530423131,278485535,35515938,232786979,8192264,5,2112,32009,32018,32034,32035,6,938506761,96954779,907725660,413248223,655591650,716562979,24576265,3,3904,128009,64017,4,801701961,206121495,513485471,178528611,8192266,3,1856,64009,64023,3,138571157,65190936,67091228,8192139,3,1856,64009,64023,7,64219520,368157449,297523535,47483157,291435479,146264223,31413347,1638662,2,2752,12823,7,63891648,610990488,211136667,31204572,1295933343,278370914,1193777059,12292358,5,22592,64009,32017,96023,96035,3,785600265,267579786,29809699,8192076,3,1856,64009,64023,6,518214025,60925130,139701521,40210199,3437464,454443871,6144129,5,2368,80009,16017,48023,48035,1,817095139,24576514,7,14016,128018,64023,128024,64031,64034,192035,3,10525327,288741969,127407640,8716,4,88,95,98,99,4,291566991,1075612823,125656152,679265948,8711,4,88,92,98,99,4,43131861,14635032,34919836,233072227,4916290,6,6976,51209,6417,19223,19224,19235,2,40065368,6949155,8194179,2,11968,64019,3,42005016,94033819,254379491,24576513,5,3904,128009,64017,192031,192035,4,1128449431,36050712,936669531,432600803,8193088,2,11968,64019,6,167734345,231660309,153008984,109914587,241965474,510803235,24577101,3,3904,128009,64017,5,383603529,45616778,481026129,566930204,183168415,8192142,5,2112,32009,32018,32034,32035,3,88114837,16888344,588419426,8194189,5,2112,32009,32018,32034,32035,3,576003721,183891992,338399011,4098181,7,6016,8018,8024,8027,16031,16034,32035,3,500131355,105670559,286612003,12559,1,91,3,128818185,42170634,8689563,8196368,5,2112,32009,32018,32034,32035,6,105145297,587183698,1585949975,1192032216,786751515,1003167843,8715,1,95,6,295959183,1087665943,136446552,618966299,460240156,884903779,8273,1,95,6,4980172,112510613,270035800,232099291,141486236,29687203,24578194,3,3904,128009,64021,4,699854793,269610709,46467355,110946659,49152131,6,31296,64012,64021,192023,192024,192035,7,14159680,587020111,188276888,86753947,287013852,392434914,485584419,8467,1,95,4,168843599,85243164,57661855,429560035,24580370,3,3904,128009,64017,5,354499081,344332881,64397778,109995487,748476387,4100352,7,6016,8018,8024,8027,16031,16034,32035,4,347023369,363169169,151540123,500953635,990214,4,1856,2569,2572,7715,3,150246857,77874075,717967843,8193093,2,11968,64015,6,647612883,42937237,359701912,482187611,425970466,863913635,10252,1,98,5,995989577,425660946,404404123,867425954,844603619,24578068,3,3904,128009,64021,4,162362453,819177367,133673244,59979043,8464,1,98,6,224617929,37090901,38283672,8288603,470473058,1293447651,24576064,5,3904,128009,64021,192031,192035,4,94856521,3549144,161674715,160904354,8337,4,88,95,98,99,6,315228243,117168919,131439384,108996572,400538530,651914595,8469,4,88,95,98,99,4,103107544,114202267,94215842,201580067,6144066,5,2368,80009,16017,48023,48035,3,9358872,113029090,765775779,24576534,5,3904,128009,64017,192028,192035,3,263221143,462268059,456043939,24578054,5,3904,128009,64021,192031,192035,5,63358802,8845207,118712920,211020315,80844895,2,98093584517283,169856066152675,0,12,38983996002,17564742293,13072786075,2368230171,6523552739,10218374307,4973008213,22372214107,8625382947,33001846491,19132548835,2732247202,0,11,755094609,7442511195,19134264859,4469831196,1481909794,27879266011,39369066211,24115324899,33166264482,47050549411,48504207587,0,13,5226943049,528409187,45958558671,4962509919,29141124195,16538449059,10439738843,5283235547,6414788319,12939917084,15191983907,6735628255,10035460067,0,15,862270025,207061589,35260941283,4783961169,4064499029,33336575447,528242136,27431364059,35650078179,2054690335,4279997987,18689197787,1922602716,26185750243,17689241827,0,16,36569821769,2676982371,32932942811,16918676643,8207676642,44038698455,78588610011,37238969820,299484696,19218495003,27219789531,55165822684,3524314914,41520363491,21978900642,43750512803,0,9,15032665179,6315943452,2575427107,24627844827,47607482083,6546151196,29076719778,23619717283,4786092259,0,16,969986083,26012292059,21843858403,9964725329,5160698979,25122350551,52079597016,26793051611,8997660184,20197074459,14474212892,67090060835,6974547683,28343846690,63630423843,32964769763,0,9,21062578761,6294623573,8922506587,6508184931,254748184,4734322203,1919436323,23814928099,15375743138,0,13,21590774345,24126755426,57320112739,30248797347,13377721815,105466271195,22330693091,2941625891,89006159579,26076489436,4332603106,60867786467,1782999202,0,15,4068897563,19708584919,1273725915,5568791893,3935589731,110977959383,11804354008,61373593051,44478436828,6088459800,15985423899,11082081827,42985666268,9408530204,13786220515,0,8,3124180049,6055155163,10554549787,4880610851,13228529371,17000724195,10335090850,29588367523,0,8,2372883811,14864070115,598967836,7470458403,3251267291,1392559839,284362466,9154721954,0,22,2057986083,1632195544,106563994595,59429946839,83134506456,126107977179,97735980508,44490032610,6701360664,66268706331,35339351580,48856544803,41712584411,69423109852,16522143458,7415289571,38744913692,21973862178,70369204003,22550386850,119067392163,24722585827,0,9,12993393250,15547552419,21933994972,33105999075,7533151707,803792412,1584879324,2664064796,7680653474,0,14,27506430537,12877509219,17077334683,11148096465,119849354203,33553802327,15269831779,3396699607,28504835619,5272843996,35921540831,15995770595,11156502300,24319703267,0]
private theorem ok_2 : checkLeafNats true 21578 G_15 L_2 = true := by decide +kernel
private def L_23 : List Nat := [1000000,104777,7289,542786,3,137013279762133190505504,52352076284486088842270,83429142130408896381976,25,32042,3,64,16010,16018,197,1,90,198,2,89,98,384025,3,3904,128009,64013,163,2,88,97,384076,3,3904,128009,64021,139,1,91,384050,5,3904,128009,64013,192031,192034,1378,6,64,408,281,155,543,162,1152081,7,46656,192013,128023,128024,256025,192026,192031,1283,7,64,152,282,411,159,417,162,128005,7,3264,12813,25616,25624,12826,25627,64034,384006,5,3904,128009,64021,192033,192034,1920068,6,169152,64016,256021,192026,192031,192034,768100,6,31296,64016,64021,192023,192024,192034,192048,5,22592,64009,32013,96023,96034,64034,6,6016,8018,8024,8027,16031,16034,384012,4,10688,256009,64016,192034,320017,5,27712,64013,32026,32031,32034,384009,6,25152,96009,32013,32016,96024,96027,147,1,97,64010,4,2112,32009,32010,32033,166,1,98,384072,5,42048,192009,64023,64024,128025,384088,4,10688,256009,64016,192031,22,12254494747,6739501090,50947076699,17994437218,425026264,4256236365,3556660059,4738466658,2140504983,1369625623,15111988251,12054795298,11610334551,1968637273,7830537754,2314106395,4166604321,345114146,5926377049,13764384479,42550699746,8146642914,1,189510784,48,73728256,7,46656,192013,128023,128024,256025,192026,192031,7,70047744,785871113,698813771,486017550,167784919,221363864,32722713,2049025,3,64,16010,16018,7,274804864,147989833,225757133,237093712,486539543,158569240,112904226,24578050,3,3904,128009,64013,7,429820032,192342665,22740685,138068952,166799131,499118943,274265378,82179,6,64,408,281,155,543,162,7,63113792,161605513,638992330,436042510,29039577,243150431,351954338,24577028,3,3904,128009,64021,7,856050121,268431630,928021779,103079768,109889881,586403162,156250971,24576069,5,3904,128009,64013,192031,192034,7,158672000,93178889,475781134,22751893,107747031,235310617,62537946,49153030,6,31296,64016,64021,192023,192024,192034,6,87049801,204471114,185076693,23675417,310744411,715593890,4096133,5,2368,16013,16023,16024,16034,7,277347392,232480594,514430359,383706584,70646943,376797537,257531234,24576071,3,3904,128009,64021,5,993039370,107850453,275399384,400729563,28137442,24576264,3,3904,128009,64013,6,301181193,502918538,450495895,55612504,85442843,295676770,2048265,3,64,16010,16018,3,425992201,239045134,183208546,8192266,3,1856,64009,64023,3,31109833,520400714,32796693,8192139,3,1856,64009,64023,7,47299008,131572105,141127757,87941264,257608663,83351711,238397858,1638662,2,2752,12823,5,1373768971,658533911,327859736,30149338,344214689,12292358,5,22592,64009,32013,96023,96034,5,743964105,298381194,152025689,232388443,731652386,6146177,6,3648,96009,16013,16016,48031,48034,3,89932493,8530576,4213729,8192076,3,1856,64009,64023,5,228021705,58621785,26419675,287425439,14034849,6144129,5,2368,80009,16013,48023,48034,5,6539536,71649561,37176538,155498721,261832034,4096514,5,2368,16013,16023,16024,16034,4,1369877207,9002393,1495994011,1337592354,2875916,7,4813,21463,10136,1049,8090,3291,4833,4,490118039,94607193,78031322,152582370,8711,1,90,4,572433751,6071768,414373083,439939234,4916290,6,6976,51209,6413,19223,19224,19234,4,236577175,43465432,93402011,386320610,122882179,6,169152,64016,256021,192026,192031,192034,7,68684032,128774345,215627725,6667544,856386139,138367903,956160354,24576513,5,3904,128009,64013,192031,192034,2,173072656,87841697,122881088,6,169152,64016,256021,192026,192031,192034,2,289031450,203233435,2049101,3,64,16010,16018,6,205541641,128538186,985155735,1489064987,658680287,1115479970,24576142,3,3904,128009,64013,1,794899150,24578189,3,3904,128009,64013,5,147474057,60261901,240679191,418020120,424896482,20482181,5,27712,64013,32026,32031,32034,6,12078601,18304846,177826073,1054989019,295583265,640187426,12559,1,91,3,762027785,192952795,29238626,24580368,3,3904,128009,64013,3,971910861,579708952,276032994,9221,2,88,97,4,205478666,87939733,229213913,337875234,8715,1,95,6,51992393,165291021,61557330,322955479,56623512,75750498,8273,1,95,6,101941195,105763031,363321306,83136795,274123169,430152610,24578194,3,3904,128009,64021,7,103352768,293368329,353663570,423447831,28301272,131318111,941840674,49152131,6,31296,64016,64021,192023,192024,192034,6,55387200,92773643,19701912,349864410,78012315,232547679,8467,1,95,4,129865111,144732889,105590555,288291234,2052370,3,64,16010,16018,7,41273344,902917641,330414413,95767312,418403419,700589407,1564334754,20484352,5,27712,64013,32026,32031,32034,6,405656279,85810393,140187162,488273371,100669345,1266995426,990214,4,1856,2569,2576,7714,6,179532491,8775181,432518551,166167387,219452641,265354082,9216,1,90,3,297782731,121240667,311987938,254016,5,265,3214,272,2015,2018,6,61539072,258613897,161186381,283221013,40468760,223317017,24578068,3,3904,128009,64021,6,127432960,74688265,12856717,332179280,108443352,320826969,2875669,7,4813,21463,10136,1049,8090,3291,4833,3,156447627,101678554,160792930,73728534,7,46656,192013,128023,128024,256025,192026,192031,1,153295501,9303,1,98,1,80583309,2875537,7,4813,21463,10136,1049,8090,3291,4833,5,47390096,159030681,179488218,150088097,40815394,8280,1,98,2,63982221,101857058,1,162395467446434,0,8,3266638423,12818690651,8124900066,5660640155,4150388251,690546395,34301503202,4554102882,1,112059456,12,11400426071,72448152155,69287006818,31075930786,1877893965,7177880731,2338579800,278472217,2458596891,12387816994,16878085858,1385908194,3,545572289,377353856,15213506,8,3217252962,2064422231,11307205977,11612730841,6646818274,2999223897,22008956514,10347603675,1,301549889,12,41963496027,1782813851,13570524322,2385515861,34880943579,50959668706,6117008923,834377249,25876960987,123353749218,8833587170,49433000098,2,44135233,316549632,10,66571358818,5816894160,1844462426,677876578,9667822747,3830080674,14411576795,2600257051,12118251042,14472570587,3,8400193,429972288,69913474,8,11527602786,4751254349,43020309666,3920184792,4980717026,540091938,1082840795,7926663330,2,301138881,173734464,10,4267569997,24976040802,20285600923,19901367458,27089847768,15724967387,6677091810,2849105435,2754618913,6583293474,3,351384257,267854720,66389762,8,7358006114,44448322715,28076873179,39634114018,7062504994,39978088162,15626557538,26523801762,3,93339969,356008320,23663234,15,202072098,6068404827,8327295821,26111431515,4188255074,6735487899,39316501975,10148156888,55389595099,49063638498,429037080,26313295387,9725474393,16976140002,12049717346,1,100620225,9,18650464859,5208306509,5564707675,13100245858,15626179490,12369397467,45586269922,233801826,25802045602,3,13967169,409614144,151007042,10,48253284955,44551516770,848799065,3296064987,4711515618,1682302491,799692321,17638364706,23548094171,16097380066,1,411644992,10,11064099415,987144792,18096476763,1708716642,3324474189,11788280667,8974787426,322106905,15370905307,21324429026,0,11,26214863451,6138778210,1066451789,5966717787,21093655458,15475471703,7303955801,10648266082,18882979291,6236526306,14719748258,2,275082497,25903170,16,56776131223,41914151579,51050050210,10106832216,28926739929,16663123419,21882338,882640418,3772278361,24580327003,35983566434,15590000347,33076995810,12601276386,1066608737,11346110626,2,235679937,24793728,11,974942235,28706173531,14239814370,3387999053,14237119319,47278396251,31942607714,34689353179,31509493275,3128141535,13270238946,3,94459905,153202048,9190658]
private theorem ok_23 : checkLeafNats true 21578 G_14 L_23 = true := by decide +kernel
private def L_24 : List Nat := [1000000,0,0,193435,7,94042023723130803088602,60777615730509265046719,50134466951086079380538,149381349243448757834912,36345922915127470447820,52273100315327416544274,121104784802118941502505,21,384042,3,3904,128009,64017,197,1,90,198,1,92,384025,3,3904,128009,64013,163,1,93,768076,5,10688,256009,64016,192028,192033,139,1,91,178,2,71,95,64098,5,2368,16017,16023,16025,16026,512081,6,23232,64013,128023,128025,64026,64029,640003,5,27712,64013,128027,192028,192029,133,2,71,90,134,2,71,92,836,5,64,154,156,160,161,64100,3,2496,32008,32033,772,6,64,391,154,156,160,161,25648,3,2752,12807,12823,384034,3,32704,64008,64017,32012,6,256,8007,8009,8022,8032,8033,384017,3,32704,64008,64013,1280009,6,115136,192013,64026,512027,64029,512033,20,1259626507,535650774,16193675739,4309357131,40228352719,4531057367,4971688665,13085020890,9959195357,6585574224,375907351,1802904601,7362737626,8644277724,16404751841,578684513,12982613665,16527972060,13694920417,2072577825,2,104402944,109716161,46,32768256,6,23232,64013,128023,128025,64026,64029,7,146521664,423491015,474620872,236706125,106259726,133627552,333397793,24577025,3,3904,128009,64017,7,170701632,65630472,419812173,292220695,32885209,46019994,190829149,24578050,3,3904,128009,64013,5,214312711,165644361,206142929,112076118,212834143,4096259,5,2368,16017,16023,16025,16026,7,100498752,354288007,53635080,699365326,382054039,41059225,297021853,49153028,5,10688,256009,64016,192028,192033,7,150742400,364000199,251250824,91375309,228662926,36798487,63260769,8261,2,71,95,7,85821312,580683783,184244297,66145355,967067918,456297047,642693213,4097030,3,2496,32008,32033,6,128228871,95939209,154681617,46953756,125956319,18017377,12288133,5,2496,96008,32013,32020,96033,7,130320640,627311048,170996685,121646809,171654299,186210653,57917535,49152071,5,10688,256009,64016,192028,192033,5,301898695,18263945,56232209,357567132,250303329,24576264,3,3904,128009,64013,2,155487887,320214673,24576265,3,3904,128009,64017,4,66891527,106592654,150055184,234537312,8192266,3,1856,64009,64023,5,17825165,238248407,118391065,71608475,267280929,8192139,3,1856,64009,64023,6,32557256,298535243,443245591,218559834,32498332,109451613,1638662,2,2752,12823,7,67708928,113950664,199607243,465355663,158335575,42819357,250980961,1642758,3,2752,12807,12823,4,373087815,39394699,112626765,108303899,8192076,3,1856,64009,64023,7,119828544,58215047,119871497,74742603,3961047,171943514,131802013,8192129,4,1856,64007,64009,64023,1,19446100,12288514,5,2496,96008,32013,32020,96033,3,270836689,295873236,12884319,5120524,7,64,8013,40023,16026,8027,16029,8033,6,53126216,707978763,66250071,35675866,280794396,4896417,8711,1,90,2,221572623,92479580,984130,4,1856,2569,2580,7713,2,126086364,125663073,51331,5,64,154,156,160,161,4,220597831,34088720,219103388,1928160,8705,2,71,95,2,5803015,366675403,50240,5,64,154,156,160,161,5,70133831,270338187,241352668,80966496,39947041,24577101,3,3904,128009,64017,3,226319697,7025887,50464545,24576142,3,3904,128009,64013,2,74479703,500582689,24578189,3,3904,128009,64013,6,2013433419,185753229,208105623,415368217,21797275,194276513,15375,1,91,2,310855836,31616225,24578181,3,32704,64008,64013,4,161767191,260742363,340274204,173760801,12560,1,91,2,144513435,100654817,24580369,3,3904,128009,64013,7,26213760,501558407,478592392,1212525070,80436822,168422236,278742689,9221,1,93,3,126850962,63552283,86491105,8715,1,95,6,53870215,159378248,354080395,238857423,302145815,115398748,8274,1,95,7,40541056,149382792,193297295,141634647,31456346,240855580,122455521,49154195,5,10688,256009,64016,192028,192033,7,94823872,111938503,420488265,40858127,366931479,223726623,410069344,4096131,3,2496,32008,32033,7,39198784,99173319,304279560,96276942,63278934,2061145,136594593,8468,1,95,2,21806039,247914204,24580371,3,3904,128009,64017,5,1046645831,267867223,219837276,695737183,29258144,24580352,3,32704,64008,64013,5,248504007,41260762,93379228,27222813,311586401,9216,1,90,6,111928071,13835784,84482507,40273559,74492636,272907233,24580355,3,32704,64008,64017,4,251400327,2992660,25200923,248926108,8467,3,91,95,97,6,42636487,685213385,312819217,307716700,22432735,551293985,8339,1,97,6,293527177,456044110,69849433,141688027,395198364,480761825,10246,1,96,7,19709056,56619655,109189193,392033743,163330073,93980831,82276705,5120146,7,64,8013,40023,16026,8027,16029,8033,4,365354120,297090778,147119708,168014113,8192066,4,1856,64007,64009,64023,5,227171655,102120777,122533774,104932508,321754721,0,0,8,6993199579,39770882657,20274475931,11345000155,6930720476,11036718817,13621286689,28070275169,0,8,7408304737,45715067595,8458912865,19537794780,3578013409,25027688223,14758295521,14909032545,4,59866242,226046659,92733828,124875585,11,678056411,14137881499,1692062747,3716920348,8160470427,7614576087,1324537308,27098293985,842250012,5640165153,10568636513,3,20818050,130393027,217049601,12,18546143707,4796416604,9474851425,306283601,2530522587,48690780,19923547873,9387927324,5758408479,9945696033,34458834913,28159150177,3,103035203,101442309,51916868,15,19639083471,1441047004,6517801947,4297401425,9364046939,8628335708,10806695009,4756899547,17087268572,21107877599,21947176673,19138275100,6830323489,7668836321,5170407521,5,1099264,5633734,9612226,193774275,29986244,5,21599151575,8119650017,14194861852,46960801569,6326642785,5,3843136,57098754,123255747,99292036,432555841,10,11084645079,4120265569,5080486863,13775754268,1917429207,14257661402,1347843809,964019996,27549947681,10344024033,7,57625088,8462278,371370242,40435459,2867269,435933380,152663553,5,9636353633,10245531361,401872671,21896071137,28441782369,4,35667650,107825539,151262597,21661892,14,12434940380,24093925857,5246448225,1431606171,1365840801,28904412111,2066875484,11373925851,2170111708,7466108640,22668437217,21664048924,65034114849,17091303521,4,10529536,17098626,60405443,475680513,9,8683491809,29247496919,15233737628,6800630689,7932855767,3916547676,37617305372,22464141089,5647775841,4,53615424,95414978,248400643,34096580,7,4335285339,1064703707,8105166556,527234844,18926798625,7911970785,22929971297,2,63068290,198593795,8,669819355,4796555867,3340244059,6276458204,354748127,17379804956,73851676449,20096419937,2,109924546,111766147,8,1134937169,7353201825,3983795676,4589159905,10584200929,4487517980,17800980449,8676595809,3,68892546,38127555,56694593,13,1423061585,3658683088,18263061212,25063633884,2689950811,3066909980,6231377369,8792983004,4822160865,9403246300,2498217759,19323725793,5720877153,3,363957760,113479426,68652419,16,1848045595,14961619403,2400141783,7860216285,8858513947,745096027,5393966036,184525921,3673629972,6601303452,10788607451,172914267,538146525,6616827617,31133673244,1423435873,2,162970240,41085446]
private theorem ok_24 : checkLeafNats true 21578 G_12 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,39306,429454,377042,6,83293907208601382249756,112331880817716736023564,102297031332735700792404,120888107620334480960545,41488322998171778337933,29561123131443844484115,24,15362,4,1856,2569,2580,7708,51203,6,3648,12811,12815,12820,25628,25630,25604,5,2752,25607,12823,12828,12830,128005,7,5696,128007,64011,64015,64023,64028,128030,134,2,71,92,15369,4,1856,2569,2580,7710,384010,4,10688,256009,64020,192028,3979,5,265,3218,276,2012,2014,141,2,71,94,205,1,94,32012,4,64,16007,16010,16014,32076,3,64,16010,16014,384042,3,3904,128009,64017,192040,6,22592,96007,64009,32017,96023,96030,64081,6,4416,32011,16015,16023,16025,16030,128049,6,5696,64007,64011,64015,64023,64030,128069,7,5696,64007,64011,64015,64023,64028,128030,25668,5,2752,12807,12823,12828,12830,64098,5,4416,48015,16023,16025,16030,128034,2,11968,64015,128100,6,7488,128007,64015,128023,64028,128030,384025,3,3904,128009,64013,32099,6,192,16011,40015,8023,8025,24030,128113,5,5696,64011,64015,64023,64030,22,3508363275,10361217054,31054389707,17427542479,3520356820,1222758987,558609101,9019712209,13384729310,13475644252,7578825566,12637475732,66391954383,5922542551,4907308124,12325946462,13654426780,795850007,3868517854,5940729628,21358720798,3004762014,1,213287424,36,15360,2,71,94,4,62821255,784290825,452966492,180593054,8192257,3,1856,64009,64023,6,49084288,203419465,199659018,733235470,8101527,160944089,2055169,4,64,16007,16010,16014,3,131585865,90793682,87472220,261122,5,265,3218,276,2012,2014,3,268043209,123366812,8258142,8192131,3,1856,64009,64023,5,693774407,55407241,430240650,820595095,76697758,8192068,3,1856,64009,64023,6,1005857543,517809545,419692750,1410607255,428401052,675244894,8192516,5,5696,64011,64015,64023,64030,6,665083207,290491599,82663249,544310039,294478300,564578718,990212,4,1856,2569,2580,7710,5,137587399,54605585,338016727,466621340,208912990,15365,2,71,92,2,17206669,19681436,8192262,5,5696,64011,64015,64023,64030,2,508377355,4658319,1638663,2,2752,12823,7,113239488,805829895,2815307,524208463,132996183,245972508,425843678,8193031,6,7488,128007,64015,128023,64028,128030,4,250147593,54035857,107403868,130994718,1640584,4,2752,12807,12823,12825,2,45167569,7503186,1638536,2,2752,12823,6,506692871,539707529,151143697,1018465938,139540124,551982046,1638537,3,2752,12807,12823,6,1244288327,240697037,260298702,1267243735,1203285084,556520862,4097032,5,4416,48015,16023,16025,16030,5,658428615,398598475,1299929431,1315523164,936637598,4097098,5,4416,48015,16023,16025,16030,2,89278089,43928913,8193099,2,11968,64015,7,160232192,299309639,41357705,843155467,809750031,360685079,1049090846,4098186,6,4416,32011,16015,16023,16025,16030,5,1207441991,799777995,1282111383,1285057436,545009054,8196364,2,11968,64011,7,74422208,2430582983,1404441035,1612992463,2665362647,1561557404,2110835422,4096268,6,4416,32011,16015,16023,16025,16030,7,19233088,482646599,1812346761,320874573,304568081,1261442140,911168478,8193036,7,5696,64007,64011,64015,64023,64028,128030,4,995087751,1274131543,888253916,1185818846,9293,1,92,3,96521167,272437972,12249175,24576270,3,3904,128009,64017,7,69571328,150994249,766569034,372702734,247320535,207486873,176924510,2048143,3,64,16010,16014,7,343141888,74139015,251147017,216804045,212094097,1254573788,748193118,24577040,3,3904,128009,64017,5,1283558343,1237310539,2496436623,337214487,248305436,24578193,3,3904,128009,64013,4,363980615,639151117,84487639,1024492574,24576274,3,3904,128009,64013,1,86008649,24580371,3,3904,128009,64013,7,235456576,1548799495,497806027,295770255,1877593175,1045050396,908411550,24576148,3,3904,128009,64013,4,284519122,148936601,411957468,485075358,8196373,2,11968,64015,5,878687559,1247073419,1582387727,770709916,1247851166,1640597,5,2752,12807,12823,12828,12830,4,210808201,264515406,196148439,345944732,4096277,5,4416,48015,16023,16025,16030,7,37059520,22426313,60610378,307526478,616710359,54795929,237435230,8192149,6,7488,128007,64015,128023,64028,128030,5,731304647,318938825,600254231,475224348,163769694,8192278,5,1856,128007,64009,64023,64025,1,66222475,2048151,4,64,16007,16010,16014,2,57202055,6542814,4,328700117020,31138398684,918569653340,72628911298334,0,21,6547660828,25173549515,9214894541,22977151447,142322557404,34902016478,18145649225,859128401,66348458583,76364907100,10306863710,8256766615,2065134413,27684500316,9230259038,22066910110,30968177756,26910807511,124657932060,105370670878,25445021598,0,12,91736027593,28012229074,90654568924,65045439063,43557360220,99458753118,44278948508,65343468190,4297208924,14293943774,5952157278,29526538142,2,155358785,531662978,13,8316715473,38623551959,77724602844,71576195550,2622878295,15957754460,4025447006,4039549773,7326147420,810128478,23826838686,1937516318,3921934238,2,172035843,19163970,18,5605142989,3659387348,11563631068,739693022,27151061596,4477522526,12399813271,468017873,16031871700,45360591708,957604702,23351391183,48969704540,39066891422,11569513943,11276637662,71901906716,54373857054,2,24786884,16684677,23,3324743708,12290625566,27889471945,5482521037,39030796754,15457276377,12770726364,7975105097,72445637198,23024394957,42660549340,9919435486,27435684687,10680456023,71559685010,16311120796,9283515486,86904689815,7591265756,32248591838,22221866590,11912734492,56800958366,0,7,14531215836,25336541788,10742821470,5736674125,6130500444,15231411292,18875283228,1,463227778,13,37518684617,25895080412,22696059358,14113301195,14633898711,27121427164,4753138526,19941028823,1622787164,12026299671,49330882007,21739857372,40479163870,1,192848898,10,24058671708,20735029854,14577755036,41641067422,3217896529,28881671639,24070251996,35763422686,37054576412,50822199070,1,20082052,15,49131550,49693786570,1885426126,215684821463,68352754140,32562721246,12094251614,52113056412,41733636766,15231697884,4719043665,35313071198,147899430359,147564545500,103776540126,1,540385730,10,31933985244,65130791518,6260360028,19369644894,16387478487,9774175390,559900119,15541351902,13707458332,38513198878,3,159513089,149702787,16554690,13,71778013641,25380094418,9812910684,27435524702,2527712077,3940258652,4097385553,20984161751,21805905372,24722298334,6419158620,45835663134,51422562206,1,14790274,17,4127780894,5872800207,6434267601,31037514199,32972251614,30871790174,5406659405,19650437980,4048958302,82810463196,13538743390,61029291479,66833126876,63928034782,11934406236,31893227292,85875869470,2,73334403,372418,13,98754588,52635341257,32193249746,23959126494,5145421,1323295825,10125866076,1665283166,24251106462,3718669591,7028573655,20483212764,3732883228,2,117133123,179422658,18,1852583964,7616077854,187627770313,18391183825,41504514514,53371404764,91508482526,43655549527,36956054108,107271725662,27797557916,1638404941,18695006,536761438,28996961751,19317077468,23153808862,29589817118,1,346561282,20,742420493,9140072466,11942203420,4632899614,44941394379,18300051924,29054534110,112041312841,18037133901,2316178002,29087117916,96803787486,3716957005,4479284046,38480212823,18032649052,20228588638,15599207575,32623842782,30274013086,3,9164164,256502850,144236416]
private theorem ok_25 : checkLeafNats true 21578 G_6 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,0,0,133649,4,47394776862542333984003,54330610074676484850758,130519680566348138759292,79213868751242842424541,22,192001,5,27968,64011,32024,32026,32027,256002,6,35136,32015,32020,32027,96028,32029,320003,5,10304,64020,96026,64027,96028,192004,7,18496,96007,32008,32024,32026,32028,64029,133,2,71,90,134,2,71,92,384106,7,1216,128015,192023,128024,256027,64028,192029,320042,6,11072,160015,32020,96024,96027,192029,320025,6,11072,160011,32020,96024,96027,192029,384089,7,1216,128011,192023,64024,64026,256027,192029,139,1,91,128012,5,6976,32007,32022,32024,64029,128010,4,11968,64015,64027,64029,1356,6,64,408,154,283,156,797,96098,6,5312,16015,48023,16024,32027,32028,198,1,92,128034,2,11968,64015,192068,6,18496,32008,32024,32026,32028,64029,384113,6,1216,128011,192023,64024,64026,64027,197,1,90,512081,7,26944,192011,256023,128026,192027,64028,64029,128017,2,11968,64011,26,5383921679,1820971030,12203618331,3740131356,1313484829,2309358031,1034428886,16627147227,2805912028,11697979919,26710258198,9254715931,1663701532,58035143197,9820873432,12738040791,5598233560,36710208475,6201553884,5558600982,10485786006,38571709853,6988670491,2714691100,17255368221,4545074973,0,40,10368,1,93,6,485073867,308092055,393845592,63781018,478672411,522756189,9281,2,88,93,7,19893824,255966215,756632523,281783380,756954456,4701467,1545662813,9218,2,88,93,7,232299456,420505799,20423496,173528143,813337304,2048168028,407638237,10242,1,93,7,230150912,909589191,650706760,164940367,759085912,1031222364,493814365,8199170,5,6976,32007,32022,32024,64029,1,3020573,24578179,7,1216,128011,192023,64024,64026,256027,192029,1,40889501,15363,1,91,2,603660763,328281885,24577028,7,1216,128015,192023,128024,256027,64028,192029,7,54532224,121300551,492833039,27005590,208927192,15577627,2329965917,24576517,6,1216,128011,192023,64024,64026,64027,7,226076672,726234699,74517332,14591446,547099736,695692763,1543867741,24578053,7,1216,128011,192023,64024,64026,256027,192029,5,205854983,286818635,367089295,19372756,132228632,8199173,5,11968,64011,64024,64027,64029,2,51765979,599465117,8192262,2,11968,64011,6,36846471,1072515595,40797142,676236440,773369051,864561501,12289095,6,18496,32008,32024,32026,32028,64029,7,90703040,253482696,45108950,380436120,208527706,289385883,488397532,12290184,6,18496,32008,32024,32026,32028,64029,7,88813824,446652439,404943128,188680282,595149851,397550172,45419613,8196359,2,11968,64011,4,103154327,471435672,584225180,841651933,8192265,2,11968,64015,2,317745743,106838555,1642762,3,2752,12807,12823,6,383805959,231646415,233970966,418712216,240222108,661618077,1638666,2,2752,12823,7,3672576,291485448,129422475,298936724,229429207,351247963,248247004,12295178,7,18496,96007,32008,32024,32026,32028,64029,6,994314315,503174031,12639828,460237527,112784216,283750109,24576139,6,1216,128011,192023,64024,64026,64027,7,144605888,435831947,448814039,428180952,66091738,1727332507,76717149,24576268,6,1216,128011,192023,64024,64026,64027,5,84206667,676860119,434441688,453710170,318056349,6144077,7,448,32007,16015,16020,32023,32028,16029,7,300226880,1451726152,55652811,206168918,248301656,244507930,860066011,8193102,5,6976,32007,32022,32024,64029,1,15019869,20481103,5,42304,64020,192024,32027,224029,4,347920399,118421656,268144796,681972381,20480270,6,11072,160011,32020,96024,96027,192029,6,225177672,743187343,50173335,185011224,80342492,622053661,20484368,6,11072,160011,32020,96024,96027,192029,7,255373760,1151308427,387576214,546880152,1031085850,918080027,186534493,20482193,6,11072,160011,32020,96024,96027,192029,1,746324125,8192146,5,6976,32007,32022,32024,64029,5,735989583,173682007,170730968,199772892,711825757,32768079,6,34368,64007,128020,64023,192024,384029,5,205656583,998932811,1252827919,427829147,194591197,8192274,4,11968,64015,64027,64029,1,464011933,20482195,5,42304,64020,32024,32027,224029,1,549993483,20480276,6,11072,160015,32020,96024,96027,192029,2,500457560,359285979,20484373,6,11072,160015,32020,96024,96027,192029,4,884207563,2271330127,55568212,497056349,20481105,6,11072,160015,32020,96024,96027,192029,2,927370011,568456285,6144264,6,5312,16015,48023,16024,32027,32028,7,34226688,8122376,578550603,52951055,10155671,138506651,673141277,8196360,2,11968,64015,3,297880903,15498123,28454806,32768263,7,26944,192011,256023,128026,192027,64028,64029,6,81471239,1580186507,2026221391,234431195,36742940,957106013,24576277,7,1216,128015,192023,128024,256027,64028,192029,7,207525568,1904522447,245225303,1106987352,543763675,762664348,1171109469,20481043,6,11072,160015,32020,96024,96027,192029,7,103123584,573620871,2089146120,1398671883,467957972,162862039,2064066973,10248,1,92,5,1443096455,416882827,928794639,552672348,454112349,3,277969070601757,535193509246685,403279976605533,0,10,33010475483,2605982237,27387794136,10019685083,9749345691,21898528412,23197025949,22824388317,5860689692,11767465757,1,237129728,13,75087721163,120729199576,53015983067,41515832285,20945688024,8447829468,16777942493,81791682072,140256744987,57577129500,57927329309,30915188443,22534887133,2,474553793,172349312,11,17716650967,39169553368,26199040987,15948792797,13997126936,3163096349,22779794903,26837915163,93408335389,41047561949,85398828893,1,44721730,11,794431960,70419464733,18860249816,23076451035,18498118620,32023545240,84501783965,16454178332,220116509,30828914333,33111607003,2,190553985,176929922,15,4831318557,25303618251,4763669464,31018877915,18660664731,619746717,4494992858,475829724,59183506968,82371044891,55295743516,35637229085,21488981661,41223239387,23519389405,2,209401601,176625920,9,36308493019,28480111325,2292794328,21534639517,13596759512,707679772,5663626909,6169863899,332588828,3,183286209,552484224,100847170,15,4942553117,14363423197,19894973131,22155920088,56069416408,25247622619,85396379101,16442013210,25518396955,24995444252,22683555357,56909350557,5133076188,25933481756,27054946141,2,265162944,62126018,11,18824679899,47149982680,50164884443,19114288541,17388643804,3419354648,1541183003,21836060188,74965964317,17969465051,16921016093,1,391927489,15,1074242008,9326486219,31289307864,33347715803,97719263965,13237146583,8450835867,35857944,10569360923,35684038173,16691119770,21042849435,51700807325,15849211611,4234643228,2,262478529,29558144,13,52922860248,21798249178,59037201368,74099258331,8482264349,14051558871,2266269144,30620136925,32816211480,105659282973,27584734939,7137064668,31036831581,2,209505601,20120770,11,5396816411,38945423901,9524892632,4514584024,170567636445,60549223960,97123632668,26152736285,19725624987,79037134557,11788281628,2,790005249,18955264,11,52759437853,23224210123,14384394971,40625771229,69781009367,18233451483,4827710749,6937343451,29511067165,14047368925,11897472796,1,100356673,21,25153765917,45334209240,14011314906,20125487837,35845800919,54601618392,30797259739,417719576,16996009371,6819329496,16161019356,4746671581,47764276763,38844208669,8279754394,20745713308,9792698013,11088803547,26446882524,35526489821,108676892,1,169847680,16,18704916955,10053694168,5120807645,10935129046,31849485276,9588282648,29767267739,75183646168,80998962653,88254150171,12069017117,2964375195,52975474333,7298426588,91707012829,2556712732,2,196555137,335947904,19,6412067291,35720847899,25248428573,4856955606,32111346392,32120988380,36610745303,12130939864,35902907355,44133873051,10044491224,22164604381,26054759963,9461790236,5240116765,21207172762,2062190236,10744989404,22280701725,2,89913923,167733056]
private theorem ok_26 : checkLeafNats true 21578 G_4 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,438,0,329054,0,22,134,1,94,128098,4,11968,64019,64031,64033,128035,6,5696,64011,64019,64023,64030,128033,768011,6,3904,128009,64013,192025,192030,384033,384012,5,3904,128009,64021,192028,192030,128069,4,3904,64011,128019,64033,128042,7,2112,32009,32010,32028,32030,32031,32033,384076,3,3904,128009,64021,25634,4,2752,12823,12830,12833,128005,6,3904,64011,128019,64028,64030,64033,384025,3,3904,128009,64013,1536002,7,195904,128009,64013,192025,576030,384031,384033,128017,2,11968,64011,128068,2,11968,64019,384066,6,43968,64019,128025,64030,128031,128033,64081,6,4416,32011,16019,16023,16025,16033,76803,7,5568,38411,25619,12825,25630,12831,51233,178,3,92,94,95,15369,4,1856,2569,2576,7713,128100,6,5696,128019,64023,64028,64030,64033,25648,4,2752,12823,12828,12830,217,2,89,92,21,4856188958,2195787807,1036341281,25171919433,12079301212,46842069598,27521581663,7098974817,8429818526,45355713227,2289066844,4462744415,14036009825,424440735,8408867870,5659251745,5185905879,17568650713,16127055644,16127055647,19676710689,0,45,10240,2,89,92,6,946405705,129672717,131493593,768613406,80630687,1084424929,24576257,3,3904,128009,64013,1,220419681,24577026,3,3904,128009,64021,6,29332800,278537171,107336729,387346910,20705247,430210401,8193027,6,5696,128019,64023,64028,64030,64033,6,209908681,15111498,154086037,85317276,5141790,16400161,8260,1,95,7,72908480,454894859,548239694,581458323,584580252,634384926,544685409,8193029,7,2112,32009,32010,32028,32030,32031,32033,7,154923264,1345072907,2839452691,383482711,1053653276,937729758,717259617,8193030,4,3904,64011,128019,64033,1,9396115,8193031,6,5696,64011,64019,64023,64030,128033,4,2500693,412277340,730037342,55590433,8263,3,92,94,95,6,563813642,558911511,30652572,479712670,39346207,15798753,8456,2,89,92,4,1202806731,193828892,96753950,628998175,8193094,2,11968,64019,4,114072139,245676883,571777118,70962591,24577033,7,2112,64009,128010,64023,64025,64031,128033,5,327944073,937936412,840805918,594069279,140938977,8192266,4,11968,64019,64031,64033,5,14672009,163223836,281193310,208580767,166787297,12555,1,92,3,3060467292,118695582,540094687,8196364,7,2112,32009,32010,32028,32030,32031,32033,4,142265993,774828892,817942366,42754527,8193101,7,2112,32009,32010,32028,32030,32031,32033,6,1726982473,119666122,25701916,458641822,1438082655,172923233,8462,1,92,1,563663903,8192271,7,2112,32009,32010,32028,32030,32031,32033,2,176658957,84701854,8192132,5,5696,64011,64019,64023,64033,7,9032704,276262409,273805,1338027351,196718364,721461214,347474273,1638659,2,2752,12823,7,133208448,256158667,377577555,133490967,663961692,99035870,75716129,1642755,4,2752,12823,12828,12830,4,1922125,553646558,287701087,434665441,8333,1,92,7,20182400,727867723,1116688659,826700313,2585295454,433256543,1224153249,8192272,3,1856,64009,64023,5,107362505,253233557,88048857,523320414,308862241,8192137,3,1856,64009,64023,6,5380800,156882251,528907795,953632599,601479196,77317857,24578188,3,3904,128009,64021,7,101124544,151179401,978146699,1328552663,102395612,1218165598,618811809,8192133,5,1856,64009,64023,64028,64030,4,30178825,252434317,1980249,236671071,24577096,3,3904,128009,64021,2,852310602,322953749,24576081,3,3904,128009,64021,2,298203401,177916682,8713,1,95,6,921391883,83611152,933362259,73546777,236535006,225145057,8709,3,92,94,95,3,46938846,488434527,30399073,8192529,4,3904,64011,128019,64033,4,87021013,44279198,6336799,43767649,8466,1,95,1,78089369,8194183,2,11968,64011,7,104967872,397146825,801450826,69242393,499705822,996889119,340462945,8192135,7,5696,64011,64019,64023,64028,64030,64033,7,79073856,422836619,608513037,1938274259,226315996,360455134,1269394657,4096262,6,4416,32011,16019,16023,16025,16033,7,70180672,787798923,50323408,1182489043,444806044,532034078,888880161,8196358,2,11968,64011,4,755502679,279569372,875794910,193030177,8192138,6,5696,128019,64023,64028,64030,64033,5,16496073,207957212,593176478,183017823,468313441,8194186,2,11968,64019,7,199831936,262834058,463903511,42302748,12969758,229982943,239700833,24578189,3,3904,128009,64013,6,1265342859,606546195,1022441879,2079234718,66364191,453823905,24576147,3,3904,128009,64013,6,668177097,1569133139,39771095,517489241,1154331868,1167798177,8199171,4,11968,64019,64028,64030,1,150200222,8192064,3,1856,64009,64023,3,953500810,881190037,228501729,24576268,7,2112,64009,128010,64023,64025,64031,128033,3,128687177,547166111,527135137,49156372,6,3904,128009,64013,192025,192030,384033,3,315531273,135000286,119353439,8192149,6,5696,128019,64023,128028,128030,64033,2,137390859,11258398,5,10104273580766,35633199863710,236956701669281,131674793756641,153795267393633,0,20,554250249,1789354017,7759135309,92718338638,17411490387,70518055511,57337094748,13549343329,2171175577,17035829919,2466612060,53459927902,18353628001,66360264478,47326623519,64566478625,55305852830,44756531105,40055257055,3917903969,0,15,17043444297,16270811740,50972877407,26641810017,27922404001,16566223582,9039905630,13099980129,216109909790,78417159967,73810831137,85405566878,133736847263,30720210911,48556902369,0,16,574836769,1106883167,21723144862,4753248971,14748603105,446001997,1369305951,77194199967,25562166494,102028768727,98684589534,117870761441,10975979422,59951843231,42259376033,29697378401,0,13,24902341193,5178876510,11961287265,67599807201,8014426974,4876649377,4522845406,21473568215,12981384671,32527976222,101433083681,16886298527,60663277537,0,18,1668743198,33654014537,17337987676,56130540127,121330762337,62032147100,103411569310,1870373535,9894568651,17000735457,5406454622,88914388449,1601234529,2555975452,48196491038,28557985567,22989567967,35157383265,0,9,16893682398,4772758430,6720619742,43361781089,4677023519,56059344798,96858888097,25927538655,34452355169,0,18,27004383839,30431953567,88423465675,76331258579,163748713175,153927987934,141527208673,297935365335,257611527390,138728342753,34335323607,64588121566,222024242657,32664905503,19198392222,162510796705,91036067807,97998825569,0,10,51297407713,309580638,30051681751,16077620702,19897235230,2830223135,101189801761,3975407519,8290531295,65600145377,0,19,1796624417,12316185161,32569766485,61691810393,41119224414,55116948124,32410030815,63237124833,5875622733,98691831007,2153805151,43522868830,48470771295,71881500257,2236339996,52723124126,75456329631,83108435873,5741230177,0,10,52876468939,30319576275,4102005975,9165178209,49156236766,37584954847,40170644961,613213980,12901427102,5807261663,0,6,24392168033,455013025,9221035358,3692570209,14368880415,7198422942,0,11,23106732617,47748354655,43835155041,6087619405,521679710,8926258081,27589133662,18046658014,5880649313,75665041182,7638620129,0,16,77668205259,49835291347,454427351,55583961822,63392453345,83130688723,8682853601,5560952158,11422377441,1453143838,349980447,10664339233,20904531870,16180029345,1311324127,11457026145,0,18,4577583137,30191723100,33585025631,24614777505,1117999819,3452850910,7932040031,180343493847,65833211102,10284037591,36751586782,90003744225,15413143324,76897605407,11865671583,13258074017,89952049119,7836764129,0,16,4635140681,41157407324,3700503201,31303131870,31202509535,7452103501,9276244828,7951201182,16458876383,37385487841,642094684,1109771871,31760258657,36540253982,33832445727,68256487201,0]
private theorem ok_27 : checkLeafNats true 21578 G_63 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,0,252319,2,55537522412970893128905,69214597282784493071487,20,134,1,94,1280098,7,58304,64012,192024,192025,192029,384031,64032,163,1,93,139,1,91,384012,6,15936,32012,32021,96022,96028,96034,197,1,90,2688042,7,63168,128012,320017,384027,384028,384032,384034,896076,6,19136,192021,128027,128028,128032,128034,384034,3,32704,64008,64017,133,3,90,93,98,336025,7,3456,56016,40020,48027,48028,48032,48034,96002,5,10752,8017,8020,24025,24030,1937,4,128,328,336,340,384068,3,32704,64008,64021,384081,6,12096,32016,64020,96023,96025,96026,1536003,7,24768,64016,128020,192022,384025,576029,192030,384050,6,2496,96008,32017,32020,96031,96034,240009,6,21504,16016,16021,24024,96027,72028,1152100,6,25664,320008,128021,192023,384024,192034,288048,6,30784,64008,32020,96023,48024,96034,21,4334481435,4126081563,4554588885,516186841,9980699354,6336758492,4317209371,3202479068,321115152,11468924187,3566294370,777946713,3487864410,3541047006,5485082335,12340463330,4560160540,4283332381,1240143839,4452907042,3301554338,1,23011904,46,10240,2,89,92,6,144287040,313422280,193330764,271530448,166540951,145442786,21504257,7,3456,56016,40020,48027,48028,48032,48034,1,458096987,57345026,6,19136,192021,128027,128028,128032,128034,6,57743168,175227400,837441099,134109777,17567126,5686242,73729027,6,25664,320008,128021,192023,384024,192034,7,87655680,3863244,274522900,98447255,248490648,558006688,317714850,8260,1,95,7,65750912,12206856,16696336,26167636,150760344,114911200,29102882,172033029,7,63168,128012,320017,384027,384028,384032,384034,7,311453376,1761582664,331869136,429893589,3246358,1169489564,339839074,9222,1,90,6,221118984,92458891,321735567,22123998,54216351,65103010,9223,1,93,7,66598400,111301643,310079953,434572059,288769244,256356575,225560610,24576071,6,2496,96008,32017,32020,96031,96034,7,1417920,61971144,163572304,401475668,251029017,152831134,72777250,8456,2,89,92,7,1389504,236330696,48329484,190737747,79951833,213857438,224960159,24577094,3,32704,64008,64021,2,461796939,37522274,9225,1,96,5,57044044,280224593,199581339,135824288,167668898,81920266,7,58304,64012,192024,192025,192029,384031,64032,7,74770432,911214216,38503760,45520468,82346006,230581656,323436386,12555,1,92,3,507701835,101851227,128890527,172036364,7,63168,128012,320017,384027,384028,384032,384034,5,45057611,484497423,38734876,295588639,330046114,172033101,7,63168,128012,320017,384027,384028,384032,384034,4,15897625,472571163,1025298911,789833890,172032270,7,63168,128012,320017,384027,384028,384032,384034,5,69164555,162843919,487707035,159325276,49846882,2883716,7,907,3024,18647,3929,4826,7836,13853,2,58279691,17397519,1638659,2,2752,12823,7,9961920,30045201,171376404,83359384,83992859,257101728,135935138,18436355,6,30784,64008,32020,96023,48024,96034,3,114733786,124197148,255039330,8333,1,92,7,96221376,5470860,583293329,397947543,123724056,301807840,425138786,32768271,6,15552,32016,160023,96028,192032,96034,4,349885387,308816019,97225818,18727964,32768137,6,15552,32016,160023,96028,192032,96034,6,277966411,56439120,268131283,102119447,482777,67734170,57346188,6,19136,192021,128027,128028,128032,128034,7,44091328,172226184,54153100,155488144,71551831,162544537,180994210,57345096,6,19136,192021,128027,128028,128032,128034,7,105020672,94929936,202197717,195434455,226015256,351843040,480572194,57344080,6,19136,192021,128027,128028,128032,128034,1,77900632,8713,1,95,7,3265536,416940552,23577996,525557337,222237018,38552027,117235038,24576517,6,2496,96008,32017,32020,96031,96034,3,369797259,228820639,214383010,8720,1,90,3,70162636,1365139,17424482,8465,1,95,2,246613079,132837337,125063,4,128,328,336,340,7,97444416,146907660,74948241,6965655,5244696,276554656,138752034,4096135,3,2496,32008,32028,7,1801216,859083976,208696011,174401488,281318614,36867097,219158554,24576262,6,12096,32016,64020,96023,96025,96026,7,85537152,1057664072,248512216,522765210,121902364,97239070,420984418,127238,4,128,328,336,340,4,3136076,81311255,228214624,320329570,73728138,6,25664,320008,128021,192023,384024,192034,7,33233664,134388808,126581324,156641104,133241240,148855193,132621982,24578186,3,32704,64008,64021,1,220587746,21506189,7,3456,56016,40020,48027,48028,48032,48034,6,790622411,147942992,12911571,248862103,160340762,241490652,21504146,7,3456,56016,40020,48027,48028,48032,48034,5,583947275,48474128,296469271,177022554,37334620,49159171,6,68288,128008,64016,192024,192030,192034,3,287210952,25265880,158123166,32768064,6,15552,32016,160023,96028,192032,96034,6,137358284,7344465,294703643,235150364,164287712,9730338,8460,1,96,5,276966929,174248859,272058716,61397343,316843746,12563,1,91,2,84845467,313677792,12288,1,92,7,132574400,451612168,169274380,29780183,78152152,254565146,90964128,21508360,7,3456,56016,40020,48027,48028,48032,48034,3,654568219,745920412,57615263,24578051,6,2496,96008,32016,32021,96031,96034,7,125030336,34018440,209416785,173540187,188478942,357669407,164264736,24576514,6,2496,96008,32016,32021,96031,96034,3,483858703,201765788,45786978,0,0,9,11271095003,11900998619,3750040917,11413689689,7370556770,35956848348,10423428834,38257760031,21179320098,1,211746561,10,19850449871,14638572507,3549156433,2610377945,1888650711,12473591515,8740431580,29342181151,11860621344,3876919458,2,48937664,35531137,11,25095783131,65930142428,3434472226,6707328098,8576497241,4108764898,30693054238,9636595487,1882793762,5653059616,2673293474,1,199946689,10,19773362891,6931821346,12302742495,10425226585,2036602210,271885783,1073432098,30956328668,9735136994,15585699615,2,20539200,172740289,12,54902194891,14239638491,659534812,3998200913,15886857307,111375458,13139863259,4445300444,1211385570,22411982623,21684500258,5529700514,0,10,10392736459,7104246492,6622111191,4776171227,39444862684,14592919266,27071047452,29913724703,24094467874,9575733410,2,3772672,44585473,17,35209495243,6811697882,22176965341,7596037087,4562879959,7427544540,17050854946,798762586,13373199963,9526466140,2984904411,46835767004,3054233314,18823931679,4006872864,15539152674,1113856162,2,182853120,57783361,10,1274266402,2416518355,3171505623,629327449,8571836130,16323057436,8912516895,836441890,4933019682,1974851746,2,19663744,54671745,9,18547139275,6394536667,26970420175,36004553947,16134591714,21071210204,14150891234,8791512860,10067130530,0,11,43496149723,5929596258,6252352983,1570645538,6880204377,3109009115,8414136028,4715276002,21367899932,18396837666,5879265442,2,138772608,132773761,10,43069649871,3741971810,12789065435,6571054812,3117377247,1387583202,7239657244,21247960863,23232833314,3375679650,1,26598721,7,10506691291,759349980,787215906,20875716315,17827759836,30708393698,16581490466,1,57652864,14,16290661067,13085033181,14728258270,377820111,16912065503,1242187097,49421297116,5905114592,5966485026,18633844313,1371625122,36590016220,97777439,849905506,2,58877120,569409,19,21620871714,15838639072,264459234,102609936,6828708891,2222236767,2691405147,21492274652,15586031138,18040440411,4533327452,5022267099,68703966940,3351861020,10077275936,2434217762,6972073826,12666206114,11257214943,1,180974720,14,3583754780,62487458523,7592882908,12978734031,3641943004,10172098011,1974515170,10123159259,9559451357,1438357215,23176374044,28465436447,14657906466,3750840482,1,129176001]
private theorem ok_28 : checkLeafNats true 21578 G_65 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,0,0,0,9,46386247083526665923609,149355383532238949831729,112286528764947105100961,51917957692220298300552,86650229191364895347814,1813425063413090190379,41210026688036141473137,93888307275328876846088,70350012969235991446707,22,134,1,94,896098,5,58304,64012,192031,64032,192034,163,3,92,94,98,139,1,91,384012,5,3904,128009,64021,192028,192030,197,1,90,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384034,3,32704,64008,64017,133,3,90,92,94,384025,3,3904,128009,64013,96002,5,10752,8017,8020,24025,24030,384017,3,32704,64008,64013,384068,3,32704,64008,64021,640066,6,59712,64017,256025,64030,64031,64034,640081,7,35776,64013,64016,64023,64025,64031,128034,640003,5,27712,64013,128027,192030,192034,178,3,92,94,95,23049,6,1856,2569,2576,3864,7707,3868,228,2,88,97,185,1,92,212,1,97,19,6044263003,1855918805,2680615638,13769200346,22326649564,1708122971,2517079002,11479024604,700240927,3352069346,1314399646,486061538,259515999,4422969051,21483173596,17812637406,12086036191,6792107807,65411042,2,23748608,2719425,48,10240,2,89,92,7,56820160,567309129,348794701,827013146,487466268,523063326,369246945,24576257,3,3904,128009,64013,6,308845131,44646733,148216726,396223835,524333084,416273374,24577026,3,3904,128009,64021,5,135265344,338041608,103044506,374019036,78802654,9219,2,88,97,7,467211337,37304076,148174673,88592152,94202972,250811999,39035105,8260,1,95,7,107222144,195687945,133768012,93210832,220690327,33167704,63615394,24577029,3,3904,128009,64017,7,158143360,671995912,71104012,365148432,500236636,82982366,243036193,9222,1,90,6,21701516,97913167,108852883,317957335,21941148,192723678,9223,3,92,94,98,7,554845960,639555977,56890961,34485531,451243932,328651294,308514591,8263,3,92,94,95,6,232004235,82031437,41282516,26479323,210512478,169420767,8456,2,89,92,7,23817600,261616521,92515532,33713425,465688215,32165535,27550178,24577094,3,32704,64008,64021,5,398988363,154855251,131071447,150035932,251649758,9225,1,96,6,38025609,63894154,79841745,180843739,110165086,91180511,57344266,5,58304,64012,192031,64032,192034,7,64851136,181621192,107051277,32366097,161054294,69338264,270783201,12555,1,92,1,170517143,24580364,3,3904,128009,64017,5,427968713,404117340,427323678,467672351,43816993,24577101,3,3904,128009,64017,6,492642057,30206346,42235153,165579932,380546142,459228127,8462,1,92,1,427699403,24576271,3,3904,128009,64017,3,6496077,96908572,49959710,16384132,6,2496,32013,96023,32024,32026,32034,5,752597128,56101899,47320847,80957020,91366754,1638659,2,2752,12823,6,84194688,126443144,32025997,122821265,44288348,45405089,24580355,5,32704,64008,64017,192028,192033,5,29368584,170096587,139630803,8293335,39379422,8333,1,92,7,2626944,238872713,523302794,318857937,792088732,618403102,503899615,8192272,3,1856,64009,64023,6,147513673,67705486,90978069,15647702,276461340,151767710,8192137,3,1856,64009,64023,7,7592896,574131848,42160845,60620048,340871063,37820121,36413858,24578188,3,3904,128009,64021,7,44249280,435573449,6185804,132029392,315905815,103517657,222349022,24576133,5,3904,128009,64017,192028,192033,3,2432781,22135388,741726,24577096,3,3904,128009,64021,4,307642825,87367180,65802262,459463777,24576081,3,3904,128009,64021,5,208651724,79789840,168992026,309482268,121203361,8713,1,95,7,26502208,84805640,56764173,198083353,175577050,23793051,276557793,8709,3,92,94,95,2,52374477,77168415,8721,1,90,3,71002124,25623635,60246293,8466,1,95,5,37411925,152790487,17647577,23957980,89009760,24578183,3,32704,64008,64013,7,30388992,119346505,199547404,489569490,136343259,57753822,232242719,4096135,3,2496,32008,32028,7,28289472,596797704,71223052,321597264,143162006,7477209,52914782,40960262,7,35776,64013,64016,64023,64025,64031,128034,7,57353664,360926664,50039436,578604758,289680282,701561308,523896993,24580358,3,32704,64008,64013,4,185370570,57714583,146363996,114558878,8330,2,88,97,7,65922368,64759949,54471632,202523288,17435995,370007326,69571170,24578189,3,3904,128009,64013,3,182252883,521476887,233291618,24576147,3,3904,128009,64013,5,599202827,386603792,70249883,141014492,198521890,9223171,7,10752,8016,8021,24024,48028,72030,24033,2,112672412,247339294,8192064,3,1856,64009,64023,7,402837832,434335625,33704908,7363856,26587992,20531483,50794527,8460,1,96,5,163082,345394961,207474076,26257759,13936160,12288,1,92,7,10080128,307503816,41724109,255712336,642549078,635936988,98801438,10243,1,97,7,22109376,256040649,37293709,182226385,187930263,118499679,82786274,24576148,3,32704,64008,64021,2,36123102,58116447,12308,1,94,5,380305355,166161871,65378779,101458270,188293471,16384512,6,2496,32013,96023,32024,32026,32034,4,247273480,75202443,100538844,24121250,10261,1,91,4,39109705,21659419,29775388,201307040,0,0,7,5571060443,5752407132,3802846549,6857467225,9421559263,1271531230,12769818399,2,274989762,233434307,5,11614582233,4999837403,13824730910,3408340959,1258395616,5,227930052,275966341,324694721,87774787,205758022,9,4323492443,1648796956,8371725783,7989241433,2045482715,22105409244,13282342622,8836728604,4366989087,2,115695111,73484421,11,17706349259,13074342607,26844295900,3764568802,601121634,37185983452,21224408031,2023732956,13287442142,9096275742,3908060962,5,63963586,210461700,17137861,130514883,149779974,11,20202140363,2070213404,5624820700,13947126750,11704775771,7476815579,4127217372,9642039008,5507782430,784279330,2471122847,4,194660356,53880325,207347073,197784134,5,13607514844,6859752284,1273857365,1028810524,11626305311,4,257307202,104503045,374739651,598075142,9,9419428559,12334895836,1624593243,8169915359,6086538335,3687577307,7320762140,18780825375,1746810850,5,228404482,243103744,123889796,36007688,878212998,5,1345635669,462968153,2153535198,4290148124,9494239007,4,66459911,143581636,10298881,52946822,8,7554605851,18546250715,11901699291,21338269147,14329452252,12300543772,4987922210,12061329314,3,75012228,803930373,100664449,6,4047922460,717387223,6738777567,5196715740,13286762268,2745763615,4,128900738,76050820,152289733,179570307,1,3516634911,2,117363333,231751873,6,10966401884,4468229403,20658800348,10322290398,15253350111,853440287,3,72884354,17244032,327370629,12,6544007883,7694717659,115442530,7485314012,9355359449,1273341269,2839741911,4055172827,7520143132,13464667935,2685618078,5400467426,4,83866882,167016708,59540997,12515969,12,12956336735,3010839644,1683420373,4386993374,54592853,162035033,521213529,6515312347,3027044126,1291962270,8038332384,4189374496,2,480986562,135585349,11,7510544988,22298559195,481629020,3866055647,2526545563,1096054491,1794967266,15476811548,3175876382,6711740191,2155198367,5,19653954,174737604,4247048,71666305,11825219]
private theorem ok_29 : checkLeafNats true 21578 G_66 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,6054,0,432946,8,105856749379320919284767,77832884644842440715544,1799007194464056386636,149411148192308942064653,114444478463948451454006,111579351303472940008574,101245612082277235246217,130091889504206182106290,22,9602,5,1088,1609,3217,4825,4832,15364,4,1856,2569,2572,7712,256005,5,11968,64019,64024,64027,128032,2438,7,73,2250,145,217,1051,1055,2464,640009,7,59712,64021,64024,64025,256027,256028,64032,384042,3,3904,128009,64017,384076,3,3904,128009,64021,16024,4,1024,16009,8031,8032,48025,7,1024,16009,8025,8027,16028,8031,16032,217,2,89,92,139,1,91,25617,4,2752,12823,12827,12832,128034,2,11968,64015,128068,2,11968,64019,197,3,88,89,96,15473,6,192,12823,5144,2585,7707,7712,384084,5,3904,128009,64021,192031,192032,163,4,88,91,95,96,256098,5,11968,64015,64024,64025,64031,768100,6,31296,64012,64021,192023,192024,192032,192010,5,3904,128009,64017,96025,96032,384012,4,10688,256009,64012,192032,22,137162773,2253651992,439717915,2092982304,12867437152,19451134619,536613653,8973542172,1079702304,801350741,3807732827,2846123224,7780525273,3554043352,2013705691,4704921112,5313951257,4108146207,16633026080,6663784032,18785433308,5494134496,3,17529280,157857089,313114882,39,12544,1,92,5,277083857,564561371,719213532,215344479,148535200,10369,2,89,92,2,218238937,597971680,8192130,3,1856,64009,64023,7,944064,319283657,25964565,286053912,373045465,84685851,453116892,8706,1,95,7,74994944,393096649,603840275,361623767,82708376,231564825,882228896,12295170,5,3904,128009,64017,96025,96032,1,79492064,8192067,3,1856,64009,64023,7,148086784,2127372,122203285,418125527,19244504,541620188,511625248,983555,6,192,12823,5144,2585,7707,7712,6,133345359,1023486931,89292312,362562523,879128351,391970592,10243,2,89,92,4,45922003,73341657,538032219,43874911,12291,1,92,7,126923904,1572128915,328233239,86931992,450103385,149861279,1167427680,8452,1,95,5,231603913,37463449,17131036,341509151,58075360,1642757,4,2752,12823,12827,12832,2,17666705,382896544,1640582,4,2752,12823,12827,12832,7,107996928,864666570,50441489,42767064,94655708,490017119,525272032,614661,6,576,6423,1624,3225,4827,4832,7,190632512,402160586,328683919,214250131,169663961,81894303,312339360,8193093,2,11968,64019,6,328887759,410820183,186327960,470461595,278674140,746556832,10375,3,88,89,96,2,69053083,2619360,8194184,2,11968,64019,5,730929866,116005900,77883481,191847643,390276000,8196360,2,11968,64015,7,156499456,472527370,245795859,631629143,18044888,119618204,419950176,8192265,2,11968,64015,4,151796307,59529433,665395035,339638368,12292362,5,22592,64009,32017,96023,96032,6,722149898,90327564,205338261,441945755,55365276,994643552,24578187,3,3904,128009,64021,4,209619157,212546201,750083932,349074016,49152136,6,31296,64012,64021,192023,192024,192032,6,496557655,187454552,206040153,463832859,165407519,355449504,24577100,3,3904,128009,64021,7,252288448,233714249,69344268,312514067,333438553,4383199,370559200,1638666,2,2752,12823,7,126980736,273354569,453963983,3955096,205293147,638630620,733627039,24577101,3,3904,128009,64017,5,2060218441,633158481,68258268,1259896031,1521037536,24580363,3,3904,128009,64017,3,206213905,26286491,22976992,1026190,4,1024,16009,8031,8032,1,5495708,12288271,5,3904,128009,64017,96025,96032,2,139283867,29036512,6144142,5,2368,80009,16017,48023,48032,6,568436375,200709144,302326169,4747739,226287711,738615072,24576080,3,3904,128009,64017,2,16573897,61951633,24577038,3,3904,128009,64017,5,279522752,1342965523,327152215,73272344,20707744,1028369,4,1024,16009,8031,8032,4,103772819,179582935,47750169,26966876,3072274,7,1024,16009,8025,8027,16028,8031,16032,7,150637824,371742921,711857999,122208787,346518428,4165535,285165408,3076364,7,1024,16009,8025,8027,16028,8031,16032,1,483220768,3072147,7,1024,16009,8025,8027,16028,8031,16032,5,427290378,357783057,765740699,694550108,1190674016,3074189,7,1024,16009,8025,8027,16028,8031,16032,7,204224,585124243,703445975,160417240,919969561,299859868,207285664,983316,6,192,12823,5144,2585,7707,7712,4,190016151,122523288,88127388,398462496,3281172,7,2752,12823,12824,12827,12828,12831,25632,2,13936539,273145696,983189,6,192,12823,5144,2585,7707,7712,5,614107799,4709016,22375513,588496987,354803168,3276934,7,2752,12823,12824,12827,12828,12831,25632,7,115418240,987902287,825301267,258928984,437786395,473003103,121066464,2,6560789976864,199571044378656,0,13,51288777305,38496432732,47395099611,1047041115,4802639449,27353380444,8286832347,33919395551,61354632928,33363494684,27966900000,54087501792,5420058656,2,227635138,635336067,12,14307172956,36457783904,19635798811,4520576081,37288461403,8699769952,23953692192,74218751708,62025012960,430024476,945784607,295175968,3,27942212,1298115650,421872515,12,16824005391,344875807,13336458331,2369684576,6133585247,5421577760,12791645915,3549746908,59607336672,822351644,29461997344,65808947168,3,38776640,39425157,8103937,13,10680373851,47888237211,19123495904,17499620443,1960297820,247768608,28227368540,69787293404,54992352991,57006499552,1014925084,28502259488,14597347296,5,75553152,50073990,41408577,1246646146,365629379,22,2058489888,5768069723,7512310364,23132807776,34237498012,1066386523,67370759379,2790495445,21063292121,43532141792,204469591,677221721,2912560476,9205220825,13644428832,17225414233,6535149148,31373571680,1313273563,44386350812,4319819488,23481886752,0,6,33898738331,9045448025,19019605536,23719483100,39332366048,6396327712,3,237634944,293884033,305458690,14,38114460251,5687734939,34946990752,9052177489,2712814688,11144189401,6830503449,10379679264,579479132,16074499804,14781945567,2981557984,51907544863,29662172960,3,539980608,65249990,387491458,10,7801987675,97677920,25152565915,195261521,9999807699,6699496661,7971239136,12891903580,10876450527,26314659552,4,29316,158847296,55176837,360416322,11,130150432,31259132512,2738041504,58160800719,8788735072,30607705436,27746756188,16873780955,5579204380,46074709792,2189318111,2,110883136,63232579,10,71540195995,14946637143,12131784032,3115177504,18836461145,23766287964,35103938267,64654915296,32212141856,8096638943,4,16364164,290867392,14946305,11388866,11,21787800155,41896706715,32275907232,1299391244,24197297243,2402546784,84706905,26035615452,70773434080,6948689695,16066885664,2,650959426,80569923,10,27113353820,3558433376,39007642267,24006922912,1399022940,9499743705,56569402972,9391584991,5749753823,13487851488,2,673028,816481026,17,502296608,18382717536,1758839576,6468834075,125707221,1869149269,42499343575,18527155416,3673437655,2802976216,6525388249,853263896,38573708832,47626933856,277726943,250251039,46846359584,2,76506048,166334721,14,7753896539,6270853900,110764815,7719011104,870368351,34374145248,2264184149,6956123481,7066948955,4028896800,1382835803,29442106972,23210379036,2949187360,3,120705409,123750786,15367175,17,16520733275,23849693788,7174435601,1825710879,53784163295,16611972064,2920322129,7328638043,19294909664,2332628511,17479857696,21352089307,37137381084,45646624479,17554097888,8616658716,16082749472,1,88833729]
private theorem ok_30 : checkLeafNats true 21578 G_62 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,81995,319545,0,0,22,384042,3,3904,128009,64017,163,1,93,64034,5,5184,8017,8023,8029,8030,141,1,95,51281,6,2752,12823,25625,12828,12829,12832,768098,6,31296,64012,64017,192023,192025,192029,128025,6,2112,32009,32018,32025,32028,32032,217,2,89,92,384076,3,3904,128009,64021,512017,7,46016,128018,64023,128025,64028,64029,192032,25648,4,2752,12823,12828,12830,139,1,91,768100,6,31296,64012,64021,192023,192024,192032,134,1,94,128002,7,13248,8017,32018,8023,32025,8029,40030,128068,2,11968,64019,640005,5,27712,64021,192029,128031,192032,768010,6,16576,320009,64017,192018,192025,192030,96113,7,64,8021,40023,24025,32028,40029,16032,384012,4,10688,256009,64012,192032,197,3,88,89,96,128003,7,4032,16018,32025,16027,48029,16030,16032,23,287309855,1158590496,26998288970,4944937561,168415835,2622337631,60371878496,193582346890,36589486745,58307937047,41693160219,7346647837,69662266144,34870666191,28214932435,29971735647,7178421723,115447263,12668884448,4121114206,24414463583,1769518816,40857786336,0,37,32772352,7,46016,128018,64023,128025,64028,64029,192032,3,264821770,589866463,446045216,24577025,3,3904,128009,64021,6,84537984,302133201,395333650,966918039,559818845,567664670,8450,2,89,92,7,152035520,673206153,372985555,457002391,502227737,279559516,822482016,49153027,6,31296,64012,64017,192023,192025,192029,5,215984777,237687882,131558225,414208539,280351966,24576260,3,3904,128009,64017,7,68149696,257879372,500204687,612768471,7173340,232867677,305050656,8192261,6,2112,32009,32018,32025,32028,32032,7,19391616,292901009,109637399,18696728,57001436,515356701,321775198,49152262,6,31296,64012,64017,192023,192025,192029,7,156183680,359304521,297469516,21849233,254327518,55969247,482579040,4096263,5,5184,8017,8023,8029,8030,6,372276873,262769815,465673177,105442076,494757215,429075104,9224,1,93,5,1189238615,197461531,195043549,149774623,380249568,24580353,7,14016,320009,128018,192023,64025,128030,128032,1,32400921,24578185,3,3904,128009,64021,3,358756489,200290201,315809120,8193088,2,11968,64019,7,107237184,541907081,837885711,690593235,355064215,18150040,447529760,24577090,3,3904,128009,64021,7,55585088,2251000905,1916809491,771189975,516111193,68829278,1542978976,12554,1,91,1,260236955,1638667,2,2752,12823,7,46044288,636562063,318329874,685031959,253671641,116631069,901135456,990219,4,1856,2569,2572,7712,3,252984393,180002590,21720032,49153035,6,31296,64012,64021,192023,192024,192032,6,577114511,89640081,573125207,278660761,347253467,216864608,9228,1,91,3,163562572,2592857,24970336,6145101,5,5952,48009,32023,32024,16025,1,19321376,12558,1,92,1,112402720,8335,1,92,6,3536704,440701138,571595799,308687515,297479069,384169822,8192144,3,1856,64009,64023,7,6277568,167417929,314999761,707570450,1108230167,527943193,593676446,6144525,7,64,8021,40023,24025,32028,40029,16032,6,470653655,3969113,129518107,176085981,83171423,496146912,6144273,7,64,8021,40023,24025,32028,40029,16032,1,56435401,49152274,6,16576,320009,64017,192018,192025,192030,3,425690903,518231003,536502688,6144147,7,64,8021,40023,24025,32028,40029,16032,6,476078679,506725465,205715739,32101277,197437663,125549024,3276936,5,2752,12823,12828,12829,12832,7,85334720,709373065,986395279,357164690,275745820,177234013,759096286,24578196,7,14016,320009,128018,192023,64025,128030,128032,3,35381071,44049435,45303328,1638531,2,2752,12823,7,104448064,132273804,495885459,170847703,89730648,144539677,575536096,8192277,3,1856,64009,64023,5,204788873,15416405,150229337,353696543,170728928,8199171,7,13248,8017,32018,8023,32025,8029,40030,4,62242634,42567255,163282713,261215392,32770184,7,46016,128018,64023,128025,64028,64029,192032,1,175602329,4097096,5,5184,8017,8023,8029,8030,5,351770124,348569745,435155927,780907097,1079752352,8192140,6,2112,32009,32018,32025,32028,32032,6,348077516,681955545,241611099,76647390,653777439,610844128,8194191,6,2112,32009,32018,32025,32028,32032,5,979721481,62205906,1446639639,175587678,1015404000,24577103,3,3904,128009,64017,7,42261696,839470281,307022481,140958487,249706648,629150366,431440288,3277056,6,2752,12823,25625,12828,12829,12832,7,97845568,547867474,742617367,363394265,240741405,519415262,78546976,4,20517515296,254950660294240,61604361443104,204094074181664,0,18,25622671945,19191046745,58174259863,84769362585,51591848923,20601619679,25633985760,14701761887,83967129049,26267366879,18965685728,26758632992,47804286553,100660405855,45321799264,21585372891,101946791903,5252061216,0,16,14651855433,44128076379,35107983964,34822320736,750293655,30537204379,4457387104,20231316953,110244337119,29322753625,33903457884,20521813599,17033570011,5090227934,20301670112,75872946143,0,17,39887991369,3493323353,24592872031,232378976,4188697241,13356737312,2655822937,11022247008,4282242207,1209177561,44985296347,10514187868,17728386779,10633799391,5261588255,20428031904,22291658720,0,19,3734819417,8052384351,94727226319,138533573591,144725406683,110312252384,15808996443,38662976672,7149397337,19117667799,24865932761,47043896795,17023567328,14910850592,13398382169,44515055199,14532458080,24816309979,21775554527,0,18,815489056,47786328649,19971617369,12739342940,39826285152,63412716188,6234899423,10380511,6853498201,32150083033,15537944031,10051118560,3461314137,11230914143,2893993568,10968381147,3142919902,26687133472,0,12,7830304089,54340883927,36504675801,44193940959,189044256,42156795481,58998105695,11463255771,7492515612,9878964000,48885536735,17466922976,0,10,20787618907,25008792672,29981812185,9090819551,24789296729,77736978015,6607451744,12193699547,46091011871,1192290144,0,13,13592470176,4739212256,10944353625,4819924439,33735542233,10390713888,33514382943,21637219936,10959652571,3713537759,26579171104,1174288288,13723170783,0,17,6675276375,65928327769,26747613788,27895861856,13619716767,39020655579,7620187232,10113029599,41008518745,15668192860,55006586463,65917085408,24095897372,13356881696,5940504479,14936328160,16348968992,0,15,4256142105,41395950553,2306634847,143026337239,125824296411,22190302687,108417467872,2539042393,4783547995,5975561822,16561653344,37287048923,14405342943,27002423136,9378506784,0,11,2683916873,1908445977,22494356431,1629070432,14423746011,18381125088,8265209433,25844897371,13165745760,4170635040,7969572704,0,13,34833904283,1030173467,50085000287,5111526496,7910602201,4228826713,43251758683,49087788639,9266439903,55793338080,43964135196,47512012768,6099626016,0,24,3927330831,8290549792,11273638483,18061648652,97732994007,80347722713,14858224604,65467360221,57935717472,35101373587,74069411033,22776128731,51906966748,169200526560,16629380567,32046101977,44325537245,24590542304,3861280280,6400525849,10785961504,1756575325,7211767645,17216006176,0,20,29978649,1039253536,26791371337,26294800970,19351167577,46404645472,4922356512,28013806559,1436095577,6940693599,23701157339,8188290528,5626271259,3602400860,12898403934,19139257951,5453956827,8051373789,3313968992,3705284512,0,16,8067191369,11491148362,8491020889,15382766239,5435020059,94330614747,16149165147,1746568793,26014205531,11403814492,39498733151,24820975328,6764496672,953194400,36835817439,8462575584,0]
private theorem ok_31 : checkLeafNats true 21578 G_67 L_31 = true := by decide +kernel
private def L_32 : List Nat := [100000,0,24347,0,0,20,448042,7,11712,64017,64027,32028,64032,64034,32035,163,1,93,384034,3,32704,64008,64017,141,1,95,896081,7,39488,192011,64020,192023,256025,192026,64028,768098,6,31296,64012,64017,192023,192025,192029,384025,6,11968,64011,64025,64027,128028,64034,217,2,89,92,1792076,7,58304,64012,448025,256031,64032,256034,448035,128017,2,11968,64011,139,1,91,64100,3,2496,32008,32035,96002,5,10752,8017,8020,24025,24030,128068,2,11968,64019,64005,3,2496,32008,32031,134,1,94,512003,7,10304,64020,96025,96026,64027,96029,96030,6322,7,907,3023,532,1751,729,1054,1442,197,1,90,64049,3,2496,32008,32028,21,1112904215,614621727,1974608599,2330432217,3895104223,534176729,229766364,7087328,61105379,182474210,15558235,625964638,302634591,616597090,818570911,1150396319,900982754,169424930,14010530,1008474275,128682211,0,45,8196352,2,11968,64011,6,94570195,14605911,15640793,48564383,23470050,33059683,114689025,7,58304,64012,448025,256031,64032,256034,448035,7,31144320,74532232,60349451,36901201,41282907,13341535,37371426,8450,2,89,92,7,11794176,9318796,67366425,54063770,8708763,35746978,31389027,49153027,6,31296,64012,64017,192023,192025,192029,7,8419456,71946073,25461916,40950303,11725024,29731170,12565923,28672260,7,11712,64017,64027,32028,64032,64034,32035,6,40013704,58385803,25126547,3466711,13690585,8705818,24576261,6,11968,64011,64025,64027,128028,64034,6,2427403,81533391,28060244,1205467,19318879,3372578,49152262,6,31296,64012,64017,192023,192025,192029,7,86472200,66254603,15262039,68415705,13119839,30870818,45370147,24576263,3,32704,64008,64017,6,28686103,7113049,13073179,27003359,6509920,30702626,9224,1,93,5,841291,136507215,26495641,38959643,14449570,114690185,7,58304,64012,448025,256031,64032,256034,448035,6,30971083,18915535,8302361,11508379,39443998,40572962,8193088,2,11968,64019,6,38618952,68733839,11907603,5342,52479839,14947746,114689090,7,58304,64012,448025,256031,64032,256034,448035,7,159488,9422347,43048531,67123095,56528345,75938274,44670435,1638666,2,2752,12823,7,4013952,7381905,27662548,41428382,2861983,58065504,13757090,49159178,5,83264,320008,64012,192031,192034,1,40485775,4097034,3,2496,32008,32035,6,16533896,81570507,6831123,1720087,3616665,11793562,9227,1,91,5,2931676,21145375,30208352,49220450,27913699,12556,1,92,3,19163415,57691,503388,8333,1,92,7,8009216,36043857,69857179,19385436,10170719,51883042,1678819,2621582,7,1472,12823,5145,10268,10272,7714,2595,3,10258315,33800087,3007065,2884111,7,907,3028,18647,3929,13850,7836,4829,6,16975048,51736395,28423443,7263255,3342041,23841250,4096136,3,2496,32008,32028,7,8339328,72004040,6873811,21025431,40896794,24660898,33435107,73730179,6,150848,128008,64020,384023,384025,192034,2,15605719,20845730,1638531,2,2752,12823,7,6101376,32864328,6267665,32704219,6828828,14525214,22304479,2621712,7,1472,12823,5145,10268,10272,7714,2595,3,62703243,27038231,1213666,6151171,5,10752,8017,8020,24025,24030,3,42380051,14276185,4952863,8194184,2,11968,64011,4,14880267,31434063,44616089,2089947,24577096,3,32704,64008,64017,6,77722187,106302543,39012631,14564953,12587035,31068450,24576139,6,11968,64011,64025,64027,128028,64034,3,31750475,32837401,48612511,24578189,6,11968,64011,64025,64027,128028,64034,5,60270408,107006859,17179539,33432087,11733209,28673101,7,11712,64017,64027,32028,64032,64034,32035,6,9180043,107331279,103567575,64292313,65330011,63059682,57344256,7,39488,192011,64020,192023,256025,192026,64028,7,12645760,104500808,778572,42259284,45679575,2964313,67340898,405507,7,907,3023,532,1751,729,1054,1442,5,3860352,28383897,35802202,49402402,24004643,8457,1,96,7,3685824,53833105,56906715,3820956,6053216,60279010,27402019,12305,1,95,4,3456076,40983904,40897122,38686563,4096134,3,2496,32008,32035,6,50330955,131777619,113876759,11421785,43866783,35726114,8194182,2,11968,64019,3,68226127,41054299,21476382,28673042,7,11712,64017,64027,32028,64032,64034,32035,7,10476352,229080648,20998609,32945884,26350751,88880930,76408227,2621519,7,1472,12823,5145,10268,10272,7714,2595,7,2479040,40638472,6704273,16282519,1253145,14421084,11266979,9216,1,90,7,3821824,45836311,37709721,76038363,10003996,9778336,13786594,10247,1,94,3,32920467,56054103,21988642,24580358,3,32704,64008,64017,5,13478024,7152715,127938959,67891991,83017311,49154183,5,83264,320008,64012,192031,192034,2,60173531,25860642,10255,2,89,92,5,8880843,8239311,77563420,54188319,40002850,8329,1,99,7,676672,8479311,99601875,4976217,57905567,64112288,40817762,114688147,7,58304,64012,448025,256031,64032,256034,448035,4,74663243,83680983,2243737,32504027,0,0,10,2671465689,1460995545,875107935,777475682,2441447011,680318690,562739170,526239715,583772322,4146829539,0,10,1018258135,987784663,324298204,737748450,844269145,6586418783,700225248,2960893919,2060683296,899979426,0,15,2503459531,310347227,219051484,133436895,369391074,1432503903,2525836898,37189219,1003575003,2059089628,169576162,1748838178,2325247970,2661431331,656496867,0,10,1706411481,1392326107,4101457375,737207897,3741988447,1334060642,5524101087,59422690,1054886050,2395175075,0,13,1077707746,86906073,247842263,158402009,4910933599,3259172571,2371102432,867530530,722753503,2649421856,439670946,208292003,1009047779,0,10,1132856011,1559086551,1094096348,1595680226,3294352985,1090766431,1174349410,892925666,2222335772,291100639,0,15,348529160,4436611787,276653154,1180300759,1914287577,3419133407,818194015,386815587,2141955803,774153951,4218050274,1377978143,149874722,771885218,1311848611,0,8,2444489939,2482910681,607639007,545068639,284595810,1793967842,16545698,766773215,0,13,1213162187,4375066071,3944809945,5507507679,1497937378,1389938265,4226709087,690984546,1357207259,3144926946,2203916255,3285034978,949381347,0,14,2740077259,168486105,840070615,8685151,739018338,3155675,4301149916,168408799,3017352930,1940576034,747681826,213432482,1956362403,14158051,0,8,3438368217,1044710879,2234467929,7308076639,2193688543,18962402,1950976162,1335339171,0,13,2574770891,1828148695,1042236889,2311349727,2747553250,965064163,2229945954,241817187,1934542555,412452572,4804597532,272107490,1063426211,0,16,1053356552,1695732235,1901970142,2902627539,302327006,926512354,79058393,2417911259,1931142626,176129625,1586886242,717244127,334440415,2550360034,419809442,273414307,0,17,1450910411,1118835417,3446039263,251212578,449012827,950408403,3928229343,2309768672,90551779,161936994,1585940187,906290908,2794219487,255498272,795645986,627460258,155945123,0,14,1968562905,1369653979,3093193439,873939929,894858210,3459429587,712733918,380573276,1252763355,1292543714,135071522,938821602,611067938,77461666,0]
private theorem ok_32 : checkLeafNats true 21578 G_73 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,527835,796320,232582,0,19,448042,7,11712,64017,32028,64031,128032,64034,32035,163,2,88,99,128034,2,11968,64015,141,1,95,51281,6,2752,12823,12825,12826,12828,12835,64098,5,2368,16017,16023,16025,16026,1817,7,64,409,796,287,160,290,419,217,2,89,92,448076,7,11712,64021,32025,32028,64031,96032,64034,102417,6,9152,12823,25626,25628,12834,38435,139,3,95,96,99,256100,7,5696,64015,64019,64023,64024,64026,64034,128068,2,11968,64019,133,4,88,90,98,99,27014,7,3916,9615,7507,2138,5727,7842,13539,896012,5,58304,64012,256031,64032,256034,640003,7,27712,64017,128024,128025,64026,128031,320035,256050,5,5696,128015,64023,64034,64035,197,1,90,21,4943106079,5747036192,1780801570,4688843554,7011410723,30522151903,30543242463,17202169058,15734732003,10865612249,17911670239,14326277600,6976927202,3474802147,1829139993,6658451034,12892116572,25912694371,6341215904,1470482464,2298730658,0,42,6557952,6,9152,12823,25626,25628,12834,38435,5,521238423,180330137,235416287,115222946,44566755,28673025,7,11712,64021,32025,32028,64031,96032,64034,6,289545344,1907230031,264266327,81777434,1107343516,1131412259,8450,2,89,92,6,302948928,550815063,288967960,1383745625,617333276,735292514,4097027,5,2368,16017,16023,16025,16026,4,92955738,140544863,333102432,515236642,28672260,7,11712,64017,32028,64031,128032,64034,32035,4,135867607,24548640,277310946,323116963,114949,7,64,409,796,287,160,290,419,6,97766720,732692431,691279831,733630936,625150362,479341090,4096262,5,2368,16017,16023,16025,16026,5,245320015,298708759,18807192,184415452,36813920,8192263,2,11968,64015,5,502016,638437465,558857631,414132896,469070050,9224,2,88,99,7,331388352,89571340,1275577487,12142487,176735448,208217818,77532130,28674185,7,11712,64021,32025,32028,64031,96032,64034,5,550308823,1029050713,977486879,461811234,45457443,8193088,2,11968,64019,5,377674176,304790287,55608339,72974108,60635811,28673090,7,11712,64021,32025,32028,64031,96032,64034,6,61024000,673034067,1631694103,181031193,1276980186,1627904994,1638666,2,2752,12823,6,15419072,171591697,70558040,211974364,254138530,441617891,8199178,4,11968,64015,64026,64034,3,37762327,79564000,1264930,16385034,7,5696,64015,64019,64023,64024,64026,64034,4,148287567,297666389,140872282,161353699,9227,3,95,96,99,5,112982481,829427292,921500192,172424674,334387363,8332,1,92,6,66480896,40355093,60179480,847049116,482692704,254586530,131072141,7,69312,64021,640023,192025,576028,576032,384034,1,67155031,1966606,7,192,12823,2584,10266,7708,2592,7715,2,39345378,180391011,1966223,7,192,12823,2584,10266,7708,2592,7715,3,241783007,71304738,296654243,16384136,7,5696,128015,64023,128026,128028,64034,64035,2,133489495,73965849,6555779,5,14656,38423,25625,12834,12835,4,118350848,235957263,178824348,34127778,1638531,2,2752,12823,5,135403788,144149715,193127257,44550751,59664547,131072272,7,69312,64021,640023,192025,576028,576032,384034,3,190368479,10659424,16160226,21511171,7,43008,32012,32017,48025,24031,24034,120035,5,13284800,142794519,143273433,177894682,377956000,6555784,6,9152,12823,25626,25628,12834,38435,3,167665943,110327839,44516002,8193096,2,11968,64015,7,35416192,82259665,568186647,185266970,163939292,875048674,629379619,114827,7,64,409,796,287,160,290,419,6,865465619,1374626391,186210969,449387743,592570210,718378083,116876,7,64,409,796,287,160,290,419,6,363181836,158150481,1926814367,281136608,475789538,2145611939,28673100,7,11712,64017,32028,64031,128032,64034,32035,6,149021888,641320977,328041242,666276764,279127202,221438307,3277056,6,2752,12823,12825,12826,12828,12835,2,68497239,260427363,16388099,5,5696,128015,64023,64034,64035,5,258532437,140484511,200546272,609008674,89923043,8457,1,96,3,106765343,154840866,822381859,12305,1,95,7,1120960,746142220,1448194841,976701919,682716000,439519650,1253030371,16384134,7,5696,64015,64019,64023,64024,64026,64034,4,707807827,817267863,794620575,277878819,8194182,2,11968,64019,4,142191567,611761043,277719767,705420771,28673042,7,11712,64017,32028,64031,128032,64034,32035,4,122119936,423465431,310236440,206522458,131072078,7,69312,64021,640023,192025,576028,576032,384034,3,22017305,45871647,27924834,9216,1,90,7,10628288,148869143,251182041,138541210,947900572,93352994,710399843,1730567,7,3916,9615,7507,2138,5727,7842,13539,4,8899855,439842391,21075362,141325795,8196358,2,11968,64015,5,2087509903,1112399187,2186856535,2658212703,1694743267,8194183,4,11968,64015,64026,64034,2,93480800,272352419,17,531794190371,121686652818655,442515813762519,448825938355807,234713795171938,161314857166435,623400884205343,46913485674274,270571116951331,238930243655650,252222504683491,46751497173024,67877100918818,67907309762595,80711431276706,97938639227043,176842099587299,0,15,8015906,9440817187,14884090655,1004458976,146386039779,45197542617,5251646935,12601497049,6313424351,5208557145,20352460576,26904614944,2243758114,7055992867,1217816738,0,15,21857821475,5728703459,3715490911,9021654114,68312724697,41327035615,6280500700,461387354,51553060640,5881145122,9169954595,3092338659,12249966624,38047840291,1777727650,0,13,13132075039,5115630562,11856929763,6336738393,55073957091,674850146,70293673440,78427682,6345389663,7330383456,709023711,59908044768,13141649443,0,14,9053667363,137586758627,8776889439,2643231840,55899448537,29644047711,2523321820,4146800098,1331979807,4469995043,3703674466,8809244450,19452471328,1214494947,0,16,410084313,4568691682,7682610147,72236864729,918234463,36903941591,31193400799,11289507298,4892902946,73385371424,18531063587,1636796383,22461356064,3063760930,43758741539,1886140578,0,15,2082676767,2362733343,100854642135,120798369241,171768554975,58536871392,65634264546,126187148771,49321133657,92329227871,14327420514,53396907619,49127159583,5380999202,2022906018,0,11,2393559071,1255490521,19215443039,470119900,9185600991,12747327011,3116418656,31024203551,40813791008,11228886818,8236894240,0,16,6283087903,18040099615,50237629407,67749503970,33070822371,44625798361,11058820569,21143131615,39554610658,44342445855,47209871138,26320771042,62713518112,47061375011,4434483362,26062940323,0,14,13987599135,17888126178,66835138137,1901622876,9819084383,676222560,28241389215,51899664160,76791613218,102321702691,74749937632,1583323168,22745094307,6573611235,0,12,4868354083,15560463135,4143170530,414594143,39820350691,236815705,9794467289,13872195040,16324470367,16243373667,1111410464,4202137763,0,16,5714128931,23050187875,63883101401,4207343071,1935730207,4964390489,132616750880,24170751778,39795914531,3417675744,13050279907,61807298592,30773487650,137754949667,3449518242,11974432931,0,13,11294240799,15781245922,108630779353,20125504991,4247471584,22462432738,39109424729,40514352735,5051176546,5202826851,33012439074,62020417571,31087171811,0,15,5238206495,4319748131,2905953241,11870467423,2841978211,1118082528,2265470435,24209188444,4096112224,16551773859,17483151135,14774249248,5157468130,13291735074,5788063906,0,19,24678425,4409446431,2555564067,3762537241,2013217753,24798024675,5776336089,6984181090,9971619171,1851209177,2386388448,6097937891,3414689315,20661593888,29537806114,2545518624,435067042,16810264739,10631645411,0,9,5200278883,18345309655,5663503833,15642289631,1881560665,2578413152,34726213408,2966202402,18635409443,0]
private theorem ok_33 : checkLeafNats true 21578 G_74 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,51421,97399,0,24,384042,3,3904,128009,64017,163,3,92,94,98,128034,2,11968,64015,141,1,95,256081,5,14016,128014,64023,64034,64035,448098,7,24768,32012,32017,64023,64025,32033,96034,128025,5,2112,32009,32014,32028,32035,217,2,89,92,384076,3,3904,128009,64021,128017,4,11968,64019,64028,64035,139,3,95,96,99,57602,6,6976,3209,6417,9625,9630,9635,128068,2,11968,64019,256005,7,3904,192019,192028,128030,64031,64034,64035,134,1,94,576010,6,16192,320009,64017,96025,96030,96035,384012,5,3904,128009,64021,192028,192030,960003,7,59712,64017,96025,64030,256031,224034,320035,128100,4,3904,64015,128019,64028,178,1,97,256069,6,3904,192019,64028,64031,64034,64035,185,1,92,256113,6,5696,128019,64023,128028,64034,64035,25712,2,2752,12823,22,1440509983,449208355,10411782943,7768793891,27689952159,25851732899,22016439266,4373918931,52255925463,29421216991,8467748066,2151490905,14975182297,7921894879,27996796386,11716519395,3183081054,7504344671,5438752540,32628701154,7147304995,22959020195,0,47,8196352,4,11968,64019,64028,64035,3,60923721,117055134,186279841,24577025,3,3904,128009,64021,7,166537792,695834195,149700695,936370204,532869342,299888994,263176291,8450,2,89,92,7,618220558,227571411,57006745,266873310,891785951,194300834,153004963,28673027,7,24768,32012,32017,64023,64025,32033,96034,6,228549257,160852247,586591513,132105436,339659423,62033504,24576260,3,3904,128009,64017,4,188578441,206771726,36136537,498774691,8192261,5,2112,32009,32014,32028,32035,7,18845440,24213457,422886684,80735518,495706145,263353058,360533347,28672262,7,24768,32012,32017,64023,64025,32033,96034,7,347862538,114387662,4777749,264242007,25659929,86012382,36489250,8192263,2,11968,64015,3,50048213,15132375,16303449,9224,3,92,94,98,7,39317120,821280343,986474588,1160682718,143612448,435490722,181600547,24578185,3,3904,128009,64021,4,327582734,421705749,502405527,301022174,8193088,2,11968,64019,6,296333583,760374995,683963863,255659102,948796639,54133923,24577090,3,3904,128009,64021,5,593542793,189049550,30594967,652343137,8501987,1638666,2,2752,12823,7,91192448,119795089,354078419,440491228,278861470,265248033,177034850,8199178,4,11968,64019,64028,64030,2,24180384,116326755,8193034,4,3904,64015,128019,64028,5,365047823,67165395,201594455,102845406,317988963,12555,1,92,4,366724188,340171102,156058655,300155875,8332,1,92,7,13213184,413660553,95103754,224158033,99202844,627413407,289692962,8192141,3,1856,64009,64023,6,930155223,133754905,243403423,11295904,129136226,255318435,16384526,6,5696,128019,64023,128028,64034,64035,6,531447439,400610451,1306159063,319701534,367627679,885948323,16384271,6,5696,128019,64023,128028,64034,64035,3,314776151,414621151,420514083,16384144,6,5696,128019,64023,128028,64034,64035,5,381800911,607611607,13798942,94930783,466769443,16384136,7,3904,192019,256028,64030,64033,64034,64035,7,112119424,103239118,687310035,243861148,222712670,26563234,363272675,16386179,5,29888,64014,64023,64025,64033,5,257851081,81288023,260368281,455051292,141267875,1638531,2,2752,12823,7,928295695,1535953811,1495930071,847950174,1832697567,346093473,562349923,8192273,3,1856,64009,64023,5,28151241,164158414,64154071,211006681,496607132,8194184,4,11968,64019,64028,64035,4,579723913,89910161,145421020,336438563,8193096,2,11968,64015,4,149678798,231737621,180228887,289805283,8192146,5,2112,32009,32014,32028,32035,7,33355840,156188361,178195353,184898462,691730401,268247010,85664995,8194188,5,2112,32009,32014,32028,32035,6,651110862,635649491,959094871,612930335,46016290,327415139,24577100,3,3904,128009,64017,6,1161719945,58364302,1070542044,515081182,491131361,601759907,16384256,5,14016,128014,64023,64034,64035,7,141737536,122125260,49457039,939761431,664594718,699928223,156005474,12291,1,97,6,231537097,156757977,314631582,339338591,856110432,527617059,8457,1,96,3,48709193,304574097,78989283,12307,1,95,4,63015689,93158542,192358169,143813534,8192134,4,3904,64015,128019,64028,7,125129472,459926921,43351434,129254937,206155742,222161503,102479906,8194182,2,11968,64019,4,23713301,22872727,58773662,108842211,24577044,3,3904,128009,64017,7,151453888,225427087,543651219,1828660887,1012837534,717753951,455331042,8192078,3,1856,64009,64023,7,203770048,56706389,804331223,111791454,286846879,73278626,449057315,16385024,6,3904,192019,64028,64031,64034,64035,6,41936905,127758745,201823452,123396319,134474272,212723555,10247,1,94,5,256549455,114599825,231901079,140824609,281575395,8196358,2,11968,64015,3,390531151,50897566,139256671,15360277,7,21504,16012,16017,96025,24033,24034,24035,3,2220753,200822748,263613347,16384531,6,3904,192019,64028,64031,64034,64035,1,71288021,8726,1,94,1,151279263,8192149,2,11968,64019,2,200944924,543324131,8343,1,95,1,36159198,9221,1,95,3,31980313,21414878,55018463,4,9849001510371,312573647722467,225872046243,173541062396131,0,10,444437081,47479411683,13754332255,27417388503,9908999964,12736702239,32191723299,14069307359,21100242912,6845712611,0,13,5187244617,93812752988,508273443,195748945,3177096284,872052067,81375679959,102069745119,101644645859,4058285657,10361325340,57668782047,76861147107,0,11,41256493641,16542249571,8481886883,18435142879,8777327971,1831605727,16867751395,5727430233,9186805532,20672726816,11157817246,0,15,47374828105,6486053475,40079950799,10073383895,25422361567,8870257756,24100181091,8880621015,36628456927,3513861916,45468284707,6457907103,15532025763,20048230367,13939271907,0,21,5122794076,2436514467,3434955543,5145953231,62477661395,162651092183,117751641311,74897990883,13349205343,1984939486,11162244575,84259898851,16488030,3803428447,44671813404,3487024928,765527970,12862605219,28111448031,58949937123,6426982563,0,5,2438321123,27678316316,10734405411,19519035359,2157574371,0,15,8266593055,3208184783,3444683735,84868424919,47733155039,4804867298,40423879907,71192683991,46952445407,36246943202,76127438307,860747555,19520690146,28611340451,8625588451,0,6,23968801763,25587455187,1574331615,19845440995,2947647260,1578117347,0,13,6494999129,8396194911,17953543395,1445909982,11662669279,19546564067,3778541152,6939440926,25063298847,1447708578,15941298083,2010138592,4851496930,0,11,5550433491,28978906335,50315269347,17578030551,6146405858,45416998371,19539756828,24401336223,4170905567,8814094499,12542474467,0,8,5239030865,15840351,2384847971,636552663,17643104028,32330921763,26586662879,9745536992,0,8,2126082633,7952728668,32723264099,43593172191,35854231007,14669293475,37766674399,14774724707,0,20,103511372751,69768078291,218352534487,206975542239,1787724770,121924531171,62750151891,157907109079,176775206111,9332876514,222124704995,133315577303,226894530015,14673544674,39204242915,124599035683,99707176927,6713722850,8940710051,31140960483,0,15,22809965129,42335576739,20387578777,1939801169,26902103263,16231732567,19753084255,30152496599,21560866265,69424498143,10064610905,23925491488,22258751267,33287083999,517154787,0,16,487965265,530588451,28040483811,5476402257,4753613916,4676183137,17338217695,8387499363,14494873055,29062972899,15037474403,7227516700,19114903455,14177753055,3575654432,14058862691,0]
private theorem ok_34 : checkLeafNats true 21578 G_75 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,58958,35990,6,89106582477296781141015,18003167807634865427502,83706748533359682733115,98230317748893311876181,107457544865560355357763,99853270938688406819918,24,384042,3,3904,128009,64017,384035,6,2496,96008,32017,32020,96031,96034,384034,3,32704,64008,64017,141,1,95,1233,7,64,72,141,80,215,217,226,448098,7,24768,32012,32017,64023,64025,32033,96034,384025,3,3904,128009,64013,217,2,89,92,384076,3,3904,128009,64021,384017,3,32704,64008,64013,139,1,91,96002,5,10752,8017,8020,24025,24030,384068,3,32704,64008,64021,64005,3,2496,32008,32031,134,1,94,192010,6,3648,96009,16017,16020,48025,48030,768012,7,10688,256009,64016,192030,192031,192033,192035,640003,5,27712,64013,128027,192030,192034,64100,3,2496,32008,32035,178,1,97,384069,6,2496,96008,32016,32021,96031,96034,185,1,92,192113,6,3392,32008,16016,48023,48028,48034,25712,2,2752,12823,21,13791421145,1830609627,5753164508,7974875871,2030473954,2267116386,1771431123,995964121,4713694431,1466025431,12410877401,1579349471,8128136674,5708875358,14505145951,2133808862,296646369,66320162,6643459999,13008922528,3239991394,1,56187904,49,24580352,3,32704,64008,64013,6,196923854,110812949,270428759,507495518,202677983,320130595,24577025,3,3904,128009,64021,7,181448064,123406280,422750413,278587153,307628311,73336028,333313566,8450,2,89,92,7,3085248,167512521,76962764,490503504,198394715,500652894,53204511,28673027,7,24768,32012,32017,64023,64025,32033,96034,6,94266121,461099854,96021527,131382233,320774750,231893859,24576260,3,3904,128009,64017,5,183711437,25619726,480444247,617059742,136806175,24576261,3,3904,128009,64013,7,24219264,36824072,257903819,833811727,396467356,84672223,512224417,28672262,7,24768,32012,32017,64023,64025,32033,96034,7,62483840,275016776,32601356,202237648,33990039,184765409,43147235,24576263,3,32704,64008,64017,4,94720649,86392077,72546203,126412508,24577032,6,2496,96008,32017,32020,96031,96034,7,9008384,34564233,20015308,57099793,90244638,46329632,94450465,24578185,3,3904,128009,64021,5,695000974,284138583,25215449,28221470,555497121,24577088,3,32704,64008,64021,6,41115915,47291408,10048147,363658199,241634206,206383455,24577090,3,3904,128009,64021,6,114840649,276034766,353623063,173870873,632785950,432911779,1638666,2,2752,12823,7,70457472,146872905,559679435,196478801,25373721,325223134,109275618,49159178,7,68288,128008,64016,192030,192031,192033,192035,4,78131849,43116369,82862494,36769505,4097034,3,2496,32008,32035,5,45410121,17763351,27812128,168652385,235199779,12555,1,92,3,249342859,22256852,9367839,8332,1,92,7,70451089,109933716,252277851,150200348,382676318,58745823,12598690,8192141,3,1856,64009,64023,6,325191115,59905423,514234391,82805788,135736927,219103202,12288526,6,3392,32008,16016,48023,48028,48034,5,300724303,28941587,325154839,75006873,8531998,12288271,6,3392,32008,16016,48023,48028,48034,5,155263688,194431115,78323987,115299351,12127714,12288144,6,3392,32008,16016,48023,48028,48034,4,424258120,88020427,104423183,37741591,4096136,3,2496,32008,32028,7,131428736,252858440,150330893,168198229,168991769,265944606,218856098,4917379,6,8768,6409,6416,19223,19225,19233,6,15031248,99018451,88944725,53753559,81503838,32860703,1638531,2,2752,12823,7,64711104,53411405,223757788,239374686,24506080,132834785,108495586,8192273,3,1856,64009,64023,6,194783883,529994455,45733529,136316572,62171295,32942434,24578184,3,32704,64008,64013,5,59654033,52354779,121936862,116629024,2576353,24577096,3,32704,64008,64017,3,94813143,158457305,340711073,24576146,3,3904,128009,64013,7,10429568,63566600,69572749,56932633,103160475,200486689,29027874,24578188,3,3904,128009,64013,6,336937168,135367765,181953303,57680153,285510748,227026466,24577100,3,3904,128009,64017,6,294744457,152745354,95597201,80230816,595109089,64044515,73984,7,64,72,141,80,215,217,226,7,144990144,205649608,698346123,187844945,82426716,19405407,34393250,12291,1,97,6,194028105,49735374,91019479,196065497,272668446,342381219,8457,1,96,5,604458377,46985738,394457041,2003422,12546144,12307,1,95,5,128566857,73400078,241795353,133899550,66858783,4096134,3,2496,32008,32035,7,54399936,3248712,46017035,326590227,100832855,260770844,165554142,24578182,3,32704,64008,64021,4,213275087,82919513,88069979,125859486,24577044,3,3904,128009,64017,7,179637120,177681032,237404624,89895189,209559127,65096345,11649506,8192078,3,1856,64009,64023,7,161037504,313137288,29092364,56096977,337000220,167412831,21065058,24577024,6,2496,96008,32016,32021,96031,96034,4,45710871,66305118,178061153,27142947,10247,1,94,5,76050699,67344151,49500252,111366046,96895071,24580358,3,32704,64008,64017,5,468845007,232638867,96727582,81647519,20418531,6148373,5,10752,8017,8020,24025,24030,1,86068827,8726,1,94,1,80174025,24576149,3,32704,64008,64021,3,86230793,42719193,77351199,8343,1,95,2,117131102,132280867,8264,1,97,2,436014475,53360734,9233,1,99,2,239583833,288765791,9291,1,99,1,188623971,8329,1,99,4,328242121,393618905,203190494,416155811,0,0,11,8606045406,9767228761,4613162455,1325520353,16962455134,15363544671,19917489763,6072616671,1264916386,4789422047,24571898083,1,183458816,6,1513448529,19803362521,1210930659,16859686495,2585831327,16371238879,3,427825473,340915586,39677568,11,4004532825,1148023564,939176739,4380750687,3999421667,750364249,2778396255,17348585059,1610020572,186460067,3719677919,3,126923457,7607171,249608130,5,27806418137,3724514659,7433709017,18886407775,6171207647,2,68797380,122230272,11,1164813003,312550103,2219500383,4198827089,3616916764,3940738519,1759753817,7447078499,1359443871,3363506083,1049241698,3,228812161,186160514,121686592,6,3694346972,2634986317,2125087580,1930634079,26631198167,1400641113,4,165937281,21602692,416133314,39550016,8,2973463260,2778530910,10877347031,12836435415,7619237337,4358616546,22351296095,5476857823,3,40778436,509037314,20177088,4,2639467861,4685276894,1056458656,129705891,4,13045825,42111620,17673410,132819136,12,11597582943,6377337691,2664690527,2693542863,24316969950,15781880991,9337312857,12914882139,22364460636,2927793759,2462308258,5394733025,2,49074562,96007296,7,8304825035,8407733199,984683479,8954418647,18424837602,7058191966,9039689500,3,5942337,549355010,2041728,7,8055612367,4020778078,1964357079,2318124512,329066073,1782343263,5795977119,3,112230337,27997188,59102274,8,1924236109,1349514073,8397919071,2301834719,4641547865,4987762267,3522287198,10533132257,2,98223233,29834370,9,4334347233,3769472211,24418440407,19868402910,6574499287,9614267870,941843939,9307461215,3922057122,2,90648001,86837632,16,3820417627,16972944095,1969292062,7609242521,10182378462,20954703059,643175769,1326269911,3711460825,2501858905,4411860575,4729255523,530425564,1154217890,1410406367,1907697634,2,63763201,26644610,13,834077276,22559937243,4997481311,3688285265,289817694,1774822875,1414800987,6005241566,18879514396,1032517536,7020595106,5204936737,4717234275,2,37990661,99009024]
private theorem ok_35 : checkLeafNats true 21578 G_76 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,75331,266355,129007,5,134219401265748649254016,117117009460820008815768,109886858560844366507152,88418271193097570096247,61783010216630193929339,22,384042,3,3904,128009,64017,128035,4,3904,64011,128015,64033,128034,2,11968,64015,141,3,92,94,97,64081,6,4416,32011,16015,16023,16025,16033,64098,5,4416,48015,16023,16025,16033,384025,3,3904,128009,64013,217,2,89,92,32076,3,64,16010,16014,128017,2,11968,64011,139,1,91,128100,6,7488,64015,128023,64028,128030,128033,134,1,94,96002,5,10752,8017,8020,24025,24030,25668,4,2752,12823,12830,12833,128005,7,5696,64011,64015,64023,64028,128030,128033,192010,6,3648,96009,16017,16020,48025,48030,32012,5,64,16010,16014,16028,16030,384003,7,19776,192011,256015,64025,64027,64030,128033,128069,6,5696,64011,64015,64023,64030,128033,128049,7,5696,64011,64015,64023,64028,64030,64033,234,1,96,21,9997082657,9370747466,18606903904,21920899681,27549307550,3629744801,492352205,2655023964,10279863383,22957745246,5149095009,4479407579,26704205280,7712265697,885229148,28263724638,22384313953,778598108,20101347038,39213500190,20860602273,2,68398016,25778753,44,8196352,2,11968,64011,5,179176905,1420200791,980375644,1907497438,675773729,2049025,3,64,16010,16014,7,84626560,563244299,984166095,443242839,54864473,1081291870,28786401,8450,2,89,92,7,17019584,524462347,1617220174,426777239,2356313,861463006,455806241,4097027,5,4416,48015,16023,16025,16033,6,266638793,195825806,572875287,51205913,1089524062,276605857,24576260,3,3904,128009,64017,7,103202816,42088587,239387855,574209431,47498073,1028130782,764753569,24576261,3,3904,128009,64013,7,90690048,617430281,1056448783,244264980,1197534039,98211292,1386340894,4096262,5,4416,48015,16023,16025,16033,7,125633344,127464907,696711567,431832791,15645017,665169502,728710433,8192263,2,11968,64015,6,691613513,68975053,595287762,22021724,418223006,533892257,8193032,4,3904,64011,128015,64033,5,90384593,248325079,346980953,471840,12628769,2050185,3,64,16010,16014,7,69376320,245749577,469573770,875521742,252925847,139065884,167682398,1639488,4,2752,12823,12830,12833,3,113352337,201407191,288152670,2049090,3,64,16010,16014,6,1464910409,257968462,1463738519,66518553,1018374366,1766869089,1638666,2,2752,12823,6,81723328,53432969,87302353,162347092,427574615,36355801,8193034,6,7488,64015,128023,64028,128030,128033,4,91811085,129601623,256696350,195949025,9227,1,91,2,120953886,188234657,16385100,6,29888,64010,64023,64028,64032,64033,4,234557833,88948174,772397399,30474398,12557,1,92,3,50100621,173783902,252087649,8334,1,92,2,74218445,82646812,8192143,3,1856,64009,64023,6,10624013,497491026,48410388,851148119,113184924,857071262,24577036,5,31296,64017,64020,192023,384033,2,25460825,474724766,8192524,5,5696,64011,64015,64023,64033,4,333602639,290106516,174927447,68250969,8192272,5,5696,64011,64015,64023,64033,2,73849291,160690711,8192145,5,5696,64011,64015,64023,64033,4,283107979,300457623,2972313,331013793,8192136,7,5696,64011,64015,64023,64028,64030,64033,7,133075648,877550283,1419125967,391365463,23526617,1218366110,861371041,49154179,6,86464,128009,64013,384023,192025,192030,2,162831703,308914590,1638531,2,2752,12823,6,111597632,33291209,5953549,139291995,31083868,147475041,8192274,3,1856,64009,64023,7,50298368,90160907,28800974,251234135,84137308,77828382,667255841,6151171,5,10752,8017,8020,24025,24030,1,151725217,8194184,2,11968,64011,5,82292689,439326871,161386713,254885790,493885089,8193096,2,11968,64015,3,124421015,23897118,54119009,24576139,3,3904,128009,64013,4,824124747,69607183,325093655,319224286,24578190,3,3904,128009,64013,5,30467401,52601421,237197262,306065948,1542176929,24577102,3,3904,128009,64017,4,369470025,484307978,511931601,311248033,4096256,6,4416,32011,16015,16023,16025,16033,7,225196288,544888267,91728593,150556059,216371740,425354782,762155233,8192134,6,7488,64015,128023,64028,128030,128033,3,126339217,660108062,1003224481,24577043,3,3904,128009,64017,5,1534414923,1766028759,643342684,1718540830,1293808545,1640582,4,2752,12823,12830,12833,4,17774603,146051407,78737559,188062,8193024,6,5696,64011,64015,64023,64030,128033,6,73771145,65056142,310482071,41818713,430364510,424300321,2048148,3,64,16010,16014,5,410434955,482483919,114934420,29333977,30047707,8196358,2,11968,64015,6,92788363,192157901,1790071383,891660572,1612360862,878220833,8192135,6,7488,64015,128023,128028,192030,128033,1,14294233,9231,1,96,3,782106249,303195153,137124510,1640583,5,2752,12823,12828,25630,12833,1,15812057,8193045,7,5696,64011,64015,64023,64028,128030,128033,1,30617929,3,319385051157982,222405365311390,150564383102881,0,16,6849138718,20260844105,35177157207,54202692193,34987471511,19996918430,29185352353,10488816345,37635359710,6377846238,80182531553,41342553,61697976030,37558224673,97929901985,130451708001,2,77445570,248065,13,3457770078,7591830113,4475355863,20977455959,5085856606,65815778209,98080683479,106034300385,4344260188,5950920478,25975138081,37263894433,27720063073,2,279892096,58647233,14,426611289,20757394014,30264902241,1132139361,3463181406,66463716513,33588762071,24347911646,52254295521,366241372,35820521057,44262061790,2478393118,13069916065,2,138624832,99786945,16,98628183,841228894,94256398945,8046240459,16252535508,13769724751,97452667809,19046355932,3048105111,3569538324,31391384862,8716809691,3642082908,13236442718,3740391134,2041296993,3,114728898,15110851,70571396,20,3666952907,14282244813,60860162775,1873167065,93597463262,33058042711,21461508961,79907623838,78751609761,162399193,120966772183,11722601945,137696163294,109896340961,3343509083,5967218268,16285574753,21506873118,56087697310,87082162081,1,115215360,7,2423140961,5362307937,18064966750,18257860055,15819679201,18588546657,12576593630,2,172746242,724074752,11,75406885473,34114466507,11108336343,37168767710,7646622561,44895380446,3398653399,9501693406,68699309537,15642281886,106097350561,1,268191554,6,28518269918,12989380055,74308400609,2389850014,84798199713,75783153761,1,22309120,16,58257195617,14773498573,31753986782,915764045,9770939227,89588167646,941343831,114018493601,4707595742,13468181984,33525044705,89990748,13185410657,3390592798,40918886305,45477005345,2,180131586,2165889,12,36713894603,38627324631,40149607134,15667028833,29099062231,4996432862,3340186785,55535404503,24358700513,23408576094,7975794590,23903786913,2,56558594,42222916,6,5907821662,4529288478,31491126743,298751585,4206728990,39469229985,1,31845952,8,3580822238,1511277406,10177078113,73416197281,40572556769,41668073057,5650949918,27870255009,2,468962944,98222657,14,4266791627,60383765207,28392452830,612873037,17126507361,30006846423,41920971742,64125179351,16491455961,41093219806,72518907361,30995764830,10383574625,40871118753,1,50467140,16,6853988385,20775338569,9348379225,8114557534,9632449121,7026066268,8496767838,7893291873,24198861729,2632877527,19315508705,12548794078,24270665502,53350852385,12744705950,79029675937,2,42623680,13998593,21,27702108745,7678710350,18515329623,742253148,23798112862,55538578017,1797214937,1691337566,1911006049,31321314209,17926656985,31493666263,7007843801,37293831649,204035673,13298042462,3750008539,30514398942,12265522974,23428040481,31546128289,0]
private theorem ok_36 : checkLeafNats true 21578 G_70 L_36 = true := by decide +kernel
private def L_37 : List Nat := [100000,0,0,0,0,20,128034,2,11968,64015,128068,2,11968,64019,163,1,93,320042,6,11072,32012,160015,96027,96030,96032,197,1,90,139,1,91,128012,4,6976,32022,32032,32033,256076,5,6976,32022,64025,32032,96033,512098,6,26304,64012,64025,128029,64030,128031,256025,5,11968,64011,64027,64030,64032,133,3,90,93,96,128017,2,11968,64011,192081,6,11968,64011,32025,32026,32030,32031,64100,3,2496,32008,32033,768004,6,68288,128008,64012,192026,192029,384032,640010,6,42304,64012,352027,32030,160031,192032,128049,4,3904,128011,64015,64033,64003,3,2496,32008,32027,160106,6,1152,32012,56027,56030,40031,16032,256050,5,3904,64011,128015,64031,64032,23,377270283,49741850,134651934,2770051606,2680193562,2068087326,146150092,738079449,819069659,1708303073,592344281,1067091162,4399674592,339326365,1103807902,1327400602,2734343838,832317088,1259394721,1447417568,259163998,942364512,19228705,0,37,32768256,6,11968,64011,128025,64027,192030,64032,5,40101771,56771987,13839065,26337503,80926432,8321,3,93,94,96,7,6553280,25942027,97807247,2514075,28157214,35911839,47616224,16385026,5,6976,32022,64025,32032,96033,7,29288128,170490248,26216971,28215510,93277,66453216,20739169,9219,1,90,6,255473160,39349199,45014611,109341150,54103264,30986849,20481028,6,11072,32012,160015,96027,96030,96032,7,16655104,83881224,95698123,18768982,136671002,113104736,73689185,4097029,3,2496,32008,32033,7,19008896,14821579,185746639,67790875,66374494,26629791,53152416,8262,1,95,7,11652736,11849288,40840659,39375449,36598174,16154015,48053792,9223,1,93,3,11590912,5985499,45568735,8193095,2,11968,64015,7,5308416,44721803,95163151,84025947,78848414,21987615,85573216,16384264,5,11968,64011,64027,64030,64032,6,11087819,93860367,113933595,79217565,68280478,57798944,32768265,6,26304,64012,64025,128029,64030,128031,7,6136448,69568712,43118411,44440207,32527517,30954848,25167521,10241034,6,1152,32012,56027,56030,40031,16032,7,10518720,11963023,47438299,88883293,76180830,97875679,118113888,3072261,6,5248,16008,16030,16031,8032,8033,7,4936832,16529992,5896844,25477593,13554398,6519135,44024096,1642757,5,3392,12808,12815,12830,12832,5,51451659,53573263,30793179,2706654,1906079,12288259,6,11968,64011,32025,32026,32030,32031,7,15953600,59764424,11053259,15187471,33872349,3241952,30638433,8196355,2,11968,64011,2,47034579,42648160,81920258,7,122304,64012,320025,192027,512030,320031,512032,1,45998027,8193091,2,11968,64019,3,5954649,61509851,16075230,20484363,6,11072,32012,160015,96027,96030,96032,6,19140812,112821327,54702747,50292126,116629983,82729504,8192132,4,11968,64015,64030,64032,2,54312331,4893344,16386187,5,6976,32022,64025,32032,96033,5,8882571,55691027,1776089,13002718,20298656,8714,1,95,7,8929408,30298312,18070732,65686,23824857,3972703,29295200,8194188,4,6976,32022,32032,32033,1,7645664,4096134,3,2496,32008,32030,4,38384651,26089171,12380766,16053600,16384516,5,3904,64011,128015,64031,64032,4,6263624,46437203,7462170,4322464,8192135,4,3904,128011,64015,64033,7,1185152,47885064,14313484,11632022,5443353,86920602,10027104,4096137,3,2496,32008,32033,5,79183624,60469971,26400154,37320670,59958240,16386177,5,11968,64011,64027,64030,64032,7,4901632,134817352,78538323,29905561,81954206,40935327,92166560,16384141,5,11968,64011,64027,64030,64032,6,53339403,8512982,43772506,55322267,36285917,36366817,8194183,2,11968,64011,3,25052939,11663390,352735,8334,1,94,7,15556032,13605067,79212187,41931421,76194078,23529183,32952224,4097103,3,2496,32008,32033,1,39999840,16384144,5,6976,32022,64025,32032,96033,5,6800268,25076633,16293595,49762910,26187104,9233,1,97,7,2860736,45030600,10077771,168582611,18906457,112421022,99027104,8192274,2,11968,64011,1,54155104,16384071,5,3904,64011,128015,64031,64032,4,139526920,5468364,20864921,30502174,16384083,5,6976,32022,64025,32032,96033,7,18703424,1993416,1419787,21931983,24355294,15711583,47747808,8,10492490892254,625160586846,366367766238,14220062504672,18062863230878,33492602529696,70762657697,12328289392672,0,9,5315342880,6941422287,1891775899,2242848158,679708249,866473568,1969575646,633649056,2351044640,0,15,3197587998,2022830624,9872847563,5281780435,599954206,7414560,6998905807,355505115,668423392,1336534622,251065951,2327897825,301234143,1045297120,873388064,0,20,375054366,2186002976,4732576475,1550127891,382210841,491537182,1781703456,3979920352,10495968475,3304203678,220714585,101246555,1771931230,828737119,724317792,587454110,1011332831,1298155232,1261848478,3445549023,0,17,1388302878,533230112,1238287051,1402696406,131175193,1224176414,492159776,975971545,583357659,337798558,246445657,523134560,3046942366,1477277344,1549584094,1698248415,1960269662,0,22,7826227742,1792991776,8870925003,7287132886,1638777562,643453661,60273438,6998905807,984413147,293094368,2481665248,5182113183,2039047584,97724001,1056786080,2164344539,8660723425,1412413278,2039256991,3692758945,589244385,3446954017,0,12,1832702667,1048457950,1451148000,715903966,1802155739,5838071518,1766995680,2129467294,4540618655,1049126816,82032607,26597408,0,16,1307603467,219128606,2155418400,1549485017,3510240219,748155871,3827119072,3029341398,5321922267,7546545886,3921835744,1120823198,1733781407,1535535008,1096173535,178419680,0,11,26276382,1043682078,967643936,3445343195,7907787987,860935776,3898648222,570144416,4253345499,246446047,2696362017,0,14,6488096,4692406814,554938912,2031559382,147305178,2264974291,11538367707,83703387,3326793310,1146173024,758433440,2332542688,2099726241,2512324641,0,13,187851467,378999518,794280926,2606695643,234137184,4312401630,1693521632,383456993,1331885982,184391583,892245920,1872168992,213788705,0,15,1904239136,6243451611,3922883294,656286432,922674127,800793567,1559315675,63845790,137160283,1257363038,1324951136,1854269088,80242395,485246943,2122713120,0,11,1933316638,1203081947,4279210720,631006939,820213471,1846847200,2903033759,1265633184,23168929,213391328,267290656,0,18,324547083,1762161355,127963934,381301536,6095307727,2947666910,8873350112,3694478547,3781133531,830608794,2293290401,1004607130,2616026846,2823272160,677181343,1326335905,200124383,868284449,0,18,478265371,2815042078,3764355616,913687243,597918491,2066903840,3054068687,2735096795,3535316179,1885259158,1621218976,1773483739,5211551454,434874079,379758432,684349407,864372769,449009761,0,14,3996652059,1276138187,3368207055,3885019870,873849814,299422683,3139826653,3766535134,43492320,3104535771,1071760800,3098883806,1255458654,1290360734,0]
private theorem ok_37 : checkLeafNats true 21578 G_81 L_37 = true := by decide +kernel
private def L_38 : List Nat := [100000,0,0,0,0,16,128034,2,11968,64015,128068,2,11968,64019,163,2,88,97,320042,6,11072,32012,160015,96027,96030,96032,197,1,90,139,1,91,153612,7,7232,12812,38422,12824,12826,25630,64032,320076,6,11072,32012,160019,96027,96030,96032,2018,5,128,328,652,990,993,128025,5,6976,32022,64030,32032,32033,133,4,88,90,96,97,192017,7,18496,32008,32024,32026,64030,64032,96033,128081,4,11968,64019,64030,64033,384100,7,11584,160008,32012,96019,96024,96030,96032,1536004,7,140096,512008,64012,192022,192024,192026,576032,640010,6,46912,192012,256027,256030,256032,320033,24,2114912275,580259866,48545822,2168590368,6206132755,3298644502,1530749467,5392581150,6308176417,2626478878,2853659425,142525658,2086323424,1047053720,373593498,2274604446,659309985,2098853400,992429598,4803057310,3957778080,4779771616,4337440481,2067740769,0,32,20480256,7,11072,32012,160019,96027,256030,96032,160033,6,138966792,350569103,456450323,416471774,260057184,106718497,8321,4,88,94,96,97,7,81292680,15087756,241409295,198441491,3700952,351911198,214324256,20481026,6,11072,32012,160019,96027,96030,96032,7,15261376,66358664,166449359,59939734,12405208,147263134,81776160,9219,1,90,6,129612616,351212111,433891603,327386206,267229792,27287777,20481028,6,11072,32012,160015,96027,96030,96032,7,6617152,25987144,348610904,251360474,160647262,361723616,359084961,24577029,7,11584,160008,32012,96019,96024,96030,96032,7,36785216,8490700,410548047,57324760,202880283,146979038,273047584,41030,7,200,268,207,211,670,352,673,7,26558656,134479432,172761683,32405466,90568670,115717088,145357025,9223,2,88,97,6,9444800,304666504,28067222,97250458,59997790,235186720,8193095,2,11968,64015,6,10733312,47018828,35021523,18211222,55914011,76018014,8192264,5,6976,32022,64030,32032,32033,7,3391936,229491464,29659468,46601944,43837594,125259611,159541792,123145,5,128,328,652,990,993,4,28270232,25012126,2465312,4903073,5121034,6,1152,32012,16027,56030,16032,40033,7,19947264,36331976,24002188,297864015,283700638,237252192,230073505,12288261,6,20288,128008,64012,192030,96032,96033,6,23952844,80419407,217870739,73527326,58811104,158934625,1642757,5,3392,12808,12815,12830,12832,3,113018974,36972832,34780705,8192259,4,11968,64019,64030,64033,6,1380544,39472399,112627096,170108507,92013536,78545249,12292355,7,18496,32008,32024,32026,64030,64032,96033,4,148851219,46778718,10840416,17673121,40960258,7,69056,256012,320019,128027,768030,448032,640033,4,33963734,3317406,28074144,61014113,8193091,2,11968,64019,7,9093568,102193032,143163603,3387866,63481502,151518112,96278945,20484363,6,11072,32012,160015,96027,96030,96032,7,1398784,29577672,185674764,19064783,307405790,282546144,369524833,8192132,4,11968,64015,64030,64032,4,88791560,26461391,160759059,52604256,20482187,6,11072,32012,160019,96027,96030,96032,7,12218304,24827720,23533708,283011923,97334558,122754592,2334177,41482,7,200,268,207,211,670,352,673,5,9812364,94248787,49483803,79990174,18669857,9832588,7,7232,12812,38422,12824,12826,25630,64032,3,23511318,4766744,26285920,4096134,3,2496,32008,32030,4,31979670,58639832,58730398,30226145,3072516,7,1024,16008,8012,24015,24030,24032,24033,4,146551507,100680990,36008544,155554081,24576137,7,11584,160008,32012,96019,96024,96030,96032,3,212723400,80375123,129384800,8194177,5,6976,32022,64030,32032,32033,6,79258060,55698451,124717019,132935390,72603744,281086113,8192141,5,6976,32022,64030,32032,32033,6,53451731,97690646,49267160,111590170,100217054,227939424,12290183,7,18496,32008,32024,32026,64030,64032,96033,5,74109768,5672911,57642334,157694496,68462049,8334,1,94,7,18983744,147433672,56301331,284130843,30071390,150260448,49802721,24577103,7,11584,160008,32012,96019,96024,96030,96032,2,14397022,25304672,8194185,2,11968,64019,2,31389854,47772705,12,21481754656,1110848041758,657135949024,1658873886238,506003150496,1358343055070,64499413067678,72965620529056,125132855764897,19324277299232,8531854149665,3182926600289,0,16,6503481886,302068499,3330692047,3232388062,7452914656,14641017825,5007090907,3728688534,955340186,10814449057,7530718750,6478771745,18243278558,5109888736,1593960161,8809756769,0,15,7189230110,12641714721,963429132,91562779,1350628320,9147237601,2752480672,2778936862,885736993,5541254814,4482090715,2992805600,8371234720,1734653984,6351267873,0,15,2313728539,3187753758,2591929120,7902122785,4543181787,8036324577,5982975515,9060382430,12760999648,7408293601,2669049760,2250467233,1519478816,9257556001,17641039969,0,17,6241964574,1897783840,2187154188,65205011,7948129054,1965982496,1954226977,1935668182,10657244129,11925738707,6318073056,13886047457,680138136,3027170720,2267428576,1643358110,5870889057,0,20,8385499670,5268521496,1588347418,14664462878,12242891296,7384740822,3623699670,5585880478,15601862048,5323638177,10019304990,3021166113,305071770,10454947486,6269310624,14447998625,5052860318,20809897888,3466455072,52598881,0,10,436769310,2378588958,9315210464,3363767521,851494294,2209015201,7549277854,1945827232,3050354720,8221743137,0,18,3858588193,3692368670,7916630991,1971315678,15425356768,9802937313,1470948563,4089312662,4259186206,4276418081,2743342746,2580190939,2322327262,300619488,2504165278,5803358112,3594352672,8916473889,0,15,1040028446,923472672,2554356513,5770540243,2167022817,282047902,1194464672,2800907806,3751163424,447485600,1600575195,6613452510,1378244321,201762849,8962390113,0,16,3817275934,4441190945,1788166942,3263038415,1741182166,2559309022,8502715617,2373162390,1869485467,5037479328,512239131,694142496,1491609243,3712452510,7978334241,1083709537,0,11,2794287648,6423372574,738095904,713188129,6982742995,2885465057,7312147678,4164748512,1749374358,909297054,2004690846,0,7,2778350366,11489391841,698099094,1554339360,4425529056,2841003745,3295012961,0,15,114311198,9459999518,4176454432,5608252367,19245446107,3822629856,5555336161,6652978395,3670927070,5594990304,9897387745,7936071582,13716445089,16216016929,3073235041,0,17,7609807384,3168465438,8190489120,12781277729,2237125406,3514172193,5302232015,4655514582,1215435736,14896747745,5438010782,1720411552,1929086488,3495564830,4604810784,7517980705,7859972193,0,26,2138120,277909519,81170456,298111006,390520864,36429857,964833800,467214867,1186566678,3511223055,4054700819,4958249755,7970992926,5648638927,6482281432,1299977179,6507365344,7933040022,8209044888,2491840027,10073859614,5310215712,471905825,6924977822,1439057632,4318779296,0,21,46202912,4141240851,10589434398,5924733472,3140334113,3343389466,1328157470,2226025248,7854330657,5376017363,8127640787,15335167198,12330829024,11323712737,2304976283,2328253854,2342024731,1783719840,1837369376,9837451297,14206662753,0]
private theorem ok_38 : checkLeafNats true 21578 G_82 L_38 = true := by decide +kernel
private def L_39 : List Nat := [1000000,0,0,88649,12,88559038257017376425011,149388124119293316443270,84507057048434631261229,72111169291354195792930,66029920951848265464946,75953243329003198774321,83776393045035818992676,72851956535796149328978,79342401053652112012303,74772363476561699628094,78903606334972755610653,76837281921809860084772,22,384034,3,32704,64008,64017,384068,3,32704,64008,64021,163,2,71,96,384042,3,3904,128009,64017,197,1,90,139,1,91,384012,4,3904,192007,128009,64021,384076,3,3904,128009,64021,3840098,7,250944,320012,128017,192025,192030,768031,768032,384025,3,3904,128009,64013,133,2,71,90,384017,3,32704,64008,64013,640081,7,35776,64013,64016,64023,64025,64031,128032,768100,6,10688,192007,128008,128021,192023,192024,384004,4,32704,192007,64008,64021,384010,5,3904,192007,128009,64017,192025,178,2,71,95,576003,6,14144,128008,64020,192022,96025,96032,242,1,95,185,2,71,94,25712,2,2752,12823,64002,3,6976,32022,32031,21,995033547,8949146063,12875080155,5588533726,3203375584,2359386654,1918345936,6118675155,1908417237,2003530455,21581972190,6314906590,550564880,1905853651,16345699543,1596290399,456422814,4218324448,122005087,9014322911,3043792799,1,34996480,45,49152256,5,3904,128009,64013,192025,192030,7,165468167,34665864,479380617,135747917,103706960,55271575,40698463,8321,2,71,94,6,327795465,100117457,539587794,5635227,304832414,481894495,24577026,3,3904,128009,64021,7,1197729479,1252091656,1413688841,177621453,26892183,501743263,315652576,9219,1,90,6,210691911,34005708,74986895,290254675,244084247,55032671,24577028,3,3904,128009,64017,7,58467456,939364167,536900744,372691148,690449104,265754522,249201566,49153029,6,10688,192007,128008,128021,192023,192024,6,222714247,87561481,183826378,4900181,6818585,18297119,8262,1,95,7,164769472,239379272,80831052,51831696,107138904,83128153,235289183,9223,2,71,96,6,545462599,527347850,90503244,42533585,9274134,212398559,24577095,3,32704,64008,64017,4,85384007,167198861,162337246,126120415,24576264,3,3904,128009,64013,6,166683207,427048648,126997132,398165455,192289366,60116191,245760265,7,250944,320012,128017,192025,192030,768031,768032,7,62719616,55428935,71257800,22504973,39429584,74564054,78539743,312330,7,73,2250,145,217,1051,1246,1055,6,95899143,211225801,253920081,497300434,151575902,328907295,1638661,2,2752,12823,7,78488256,43351624,60689932,15351889,156125719,87368543,86656864,1642757,3,2752,12807,12823,4,40876616,212450891,47088211,29031062,40960259,7,35776,64013,64016,64023,64025,64031,128032,7,84184448,368720455,359121416,182798541,4185041,137337686,87217368,24580355,3,32704,64008,64013,4,226098567,77998092,136959253,60818327,24577091,3,32704,64008,64021,5,148432647,372910219,203642579,13211095,13320607,24580363,3,3904,128009,64017,7,303787271,50772616,459345097,144634058,45177681,226103767,287731487,8192138,3,1856,64009,64023,7,2248768,175594567,585764680,146774603,105856784,33919831,261424671,24578187,3,3904,128009,64021,6,308592263,470766409,477562446,237990037,207362775,510508063,8714,1,95,7,101200968,184926217,388941835,152356695,387063833,67986842,130308640,24578188,4,3904,192007,128009,64021,1,50240007,16384134,6,2496,32013,96023,32024,32026,32032,6,128821831,353130312,66113688,117239066,14391774,97850016,8708,2,71,95,2,5031053,293125023,49152135,6,10688,192007,128008,128013,192023,192024,6,394969927,237382664,703244043,1162867923,418066838,41707423,49152137,6,10688,192007,128008,128021,192023,192024,7,65259008,726917831,321274888,178753994,14829520,235449945,263855962,24578177,3,3904,128009,64013,4,650170631,22487501,290789520,457317983,24576141,3,3904,128009,64013,5,640461259,548116691,91496478,31575263,214871008,24578183,3,32704,64008,64013,7,84542656,257208969,37738380,96195153,165921950,291334239,73933344,8334,1,94,7,52428672,402696713,56422028,36476112,375050327,46874778,240945307,49153103,6,10688,192007,128008,128021,192023,192024,1,3419998,24578185,3,32704,64008,64021,3,8869519,68637019,186420767,24576080,3,3904,128009,64021,4,349652743,9292361,426584650,268016095,24577088,3,3904,128009,64021,2,330692885,49610199,8720,1,90,2,50857868,74060767,8192273,3,1856,64009,64023,5,148951751,42643982,68490517,171744278,115271454,8722,2,71,90,2,208620757,110159262,24577089,3,3904,128009,64017,5,737905607,456056905,143128330,120137435,997376735,8196369,4,1856,64007,64009,64023,1,99784199,24576082,4,3904,192007,128009,64021,2,264804103,97972254,4100371,3,6976,32022,32031,1,20632839,24583173,4,32704,192007,64008,64021,7,14359488,128639559,129248713,162133962,85797905,21298776,273999647,8468,1,91,1,189469275,8469,1,94,6,111811272,87763407,334944403,117025623,169027358,214085535,12565,2,71,94,4,320885063,102097165,156159195,120266782,0,0,10,16446366153,3048804813,2788872667,7638090389,3884540574,14174012127,9714635995,6500537685,960701790,20063750111,2,28545665,41817090,8,19727266334,3765383883,21723141087,2237764689,39956997331,8725173470,10257336031,6491797407,4,18235201,24433347,64902788,388938949,9,10310148555,15665091035,8095810270,1135461275,2673419294,133465435,15157945951,371820447,13057009631,4,421038657,79161798,110561924,111245447,16,760631761,7640359380,13123019227,6496567774,67064869579,42048586447,2286924507,53482270,1944781647,6318023636,16904086494,21169607647,6133298398,5007541471,784918046,291321823,1,47820744,20,33509833,1574662605,15452328402,26180657627,16333050334,62172852939,27190932190,26131366739,1853190998,22433280987,19613819870,1611809873,2125272347,196904222,5907060063,28867945887,622605855,14333855451,27521205982,22931187615,2,327205249,36847561,6,12673192651,17509614302,5181330655,4824360862,6863255455,1352558559,4,16555978,211607425,378743812,418245381,7,847733465,14419301086,27530068959,863560734,6316995806,3081913567,5014734751,3,231060424,572595785,19844229,3,1543394515,910718293,159618975,3,71233226,9286980,178756741,16,8432124363,12724261325,27603923407,1003848150,11788763608,9020936672,19528450654,21999620827,537400141,13256106846,4552000539,12103144606,29894001883,1771656603,11717560030,6661871519,3,25353410,331499012,278872523,8,12853522910,9696162398,3055715035,785019742,6730044639,19932788638,15724406687,9778874335,3,90488394,232168129,142177029,6,8159851483,1375310929,1770931291,7950230623,6730946267,18127533983,2,132689537,4392391,5,17438482910,2866336603,3245679966,124135135,17132631967,4,152700673,10787779,73614601,182024068,15,545472975,20282474975,7600767519,4717404889,2578133723,7166960351,17142223774,5840241615,3405657051,4774581215,4108665875,5909755093,4748535001,1208325470,3129317278,2,336803777,11851141,12,11168006623,1688265292,2386965130,18619519710,5783765979,3436803163,2894763103,1001231701,11246781854,6773802590,1638704859,13570725855,3,460747201,7608966,55056708,17,14432252361,11767013841,9513787858,9821512155,1520165342,51064676831,21803176667,2917806814,1954648863,26875003870,11424584799,12854916315,6830863646,4383905179,8598963867,21402630046,22294374367,1,49999494]
private theorem ok_39 : checkLeafNats true 21578 G_80 L_39 = true := by decide +kernel
private def L_40 : List Nat := [1000000,0,89405,114246,15,60459204131052189914142,149399356381743346566168,1807221024402321288284,149364772976126934701087,79639601753340991175866,149369567785056563577909,75554513927609578722530,104337607839006937007323,77945131400667562630208,59794147718835520392288,113780407876390446449836,68165383277306631621752,80205460198932963712148,114592050230951174599909,75601963404015466312711,24,384034,3,32704,64008,64017,1315,6,840,79,209,347,350,351,1349,6,840,83,213,347,350,351,384076,3,3904,128009,64021,384068,3,32704,64008,64021,139,1,91,141,1,95,384042,3,3904,128009,64017,768098,6,37696,256008,64012,128017,192025,192030,384025,3,3904,128009,64013,140,2,65,95,138,2,65,91,384017,3,32704,64008,64013,25648,3,2752,12807,12823,64003,3,2496,32008,32027,64005,3,2496,32008,32031,96100,5,3392,32008,16012,48023,48031,384004,4,32704,192007,64008,64021,192002,7,11712,48001,48008,16017,16020,48022,48025,768089,5,3904,128009,64013,192025,192030,153681,5,9536,51208,12813,38425,38430,25712,2,2752,12823,192080,6,18496,48001,16008,16013,48023,48025,185,2,71,94,16,4217790932,9173266907,1013768670,2761785823,15342084638,4061369039,540652251,6541202142,7971414751,3187766239,3747480787,1569318103,10844890590,10358736351,7449106014,3550373471,4,41494400,43566337,153998402,17932995,47,49152256,5,3904,128009,64013,192025,192030,7,8537152,557414857,161731600,61078229,198602263,294992665,66722398,24577025,3,3904,128009,64021,7,116475904,191998529,579279112,53366157,136901396,211750747,195713758,24577026,3,3904,128009,64017,7,113391040,125074241,256774088,24745677,137150615,205929753,302937567,82947,6,840,79,209,347,350,351,6,86316673,24990919,336211663,45813137,67078743,175785561,8324,2,71,94,6,302781641,30103569,1089839826,175013655,237432985,25283294,6145029,5,3392,32008,16012,48023,48031,7,266624,175320001,57414791,193725519,4214161,12351572,67806742,49153030,6,37696,256008,64012,128017,192025,192030,7,23299968,68039489,208252041,27308624,84717011,15758614,57458075,82951,6,840,83,213,347,350,351,4,202136263,136403023,268703059,303163671,24577095,3,32704,64008,64021,5,388336327,36349064,81970195,45800791,266312473,24576264,3,3904,128009,64013,6,46702983,3491212,1229560143,13705425,76841942,128175641,49152265,6,37696,256008,64012,128017,192025,192030,7,53190272,125158081,285942920,47223053,133429073,14577814,20847391,4096138,3,2496,32008,32030,2,432204232,102616587,24578179,3,32704,64008,64013,7,18269696,38604353,124797641,73266122,38555217,81271318,58109531,4096267,3,2496,32008,32030,2,153103880,173157451,6144131,5,3392,32008,16020,48023,48031,7,66504640,83267457,723870408,35502732,99528400,95346775,107352539,24580364,3,3904,128009,64017,7,593432065,76043207,120126600,28988109,412585809,31852375,221909343,12557,1,91,1,62605145,9832586,5,9536,51208,12813,38425,38430,1,5571481,1642757,3,2752,12807,12823,6,553089543,3448456,22061647,106404115,67653911,289951129,9830663,5,9536,51208,12813,38425,38430,7,121630464,307806024,87349709,35348881,13701403,36539486,314829087,8462,2,65,94,7,138729409,87061127,81122504,6733773,146974995,174823831,87210783,8335,2,65,94,7,3106624,230719937,501190088,63412557,55089492,63892185,12603678,8322,3,65,71,94,1,29596441,24578188,3,3904,128009,64021,6,461261825,264773897,206714702,47180373,258275799,66138777,24577088,3,3904,128009,64021,5,298869249,261911495,189966030,189638549,50547927,24578185,3,32704,64008,64021,5,144540871,83275720,163617035,379447055,109261593,6144137,5,3392,32008,16012,48023,48031,7,69006336,19896833,12373260,27193747,70076245,28223319,22969823,12290182,6,18496,48001,16008,16013,48023,48025,3,108577995,40885652,67130647,1638534,2,2752,12823,7,39075264,32991937,33453640,16726541,86290837,14084951,153971935,12295174,7,11712,48001,48008,16017,16020,48022,48025,5,77499201,332152903,423770771,109506519,125969177,24577091,3,32704,64008,64017,6,727704327,7285960,109049739,181969295,525446871,444086105,1638661,2,2752,12823,7,67933632,210264328,1575498,149000081,24740823,141937246,128615583,24576144,3,3904,128009,64013,5,417850760,96813579,301376531,189777241,166061662,24577092,3,3904,128009,64017,4,163292353,154703561,186362513,333725463,8337,1,94,7,182726273,244026568,188708940,68842128,223203735,241621790,74558751,8466,1,94,4,34517767,60508813,40218836,30963799,15377,1,91,1,99501595,24578180,3,3904,128009,64013,5,57503181,179071056,245356503,146455641,25183838,24576275,3,32704,64008,64017,4,83964807,23997517,78036752,111110303,24580352,3,3904,128009,64013,6,1154012615,161076296,497272203,121604752,181579863,224602783,24576276,3,3904,128009,64017,3,293160907,68328144,23393753,9224,1,95,2,82865941,27333785,8341,1,95,1,74954901,24580359,3,32704,64008,64013,7,186320321,216675079,147970504,105493260,177733011,186140247,77813855,10390,1,95,1,100485983,15378,1,95,1,110302687,24576151,3,32704,64008,64021,2,24635085,227422,0,0,9,7058002393,8179565139,3056571029,12912530329,5274199381,2502448473,4228330846,187168217,7607769055,4,22484100,87591877,42679552,62126662,4,10041541847,413246807,130991577,1383605983,10,4851335,58251016,70743429,89808000,16273161,23290634,72869835,10364300,691740290,65081606,8,10670334427,491733727,7620027737,6072923737,12270044766,9117267551,1570154207,2656610206,6,21837069,38683205,89670542,101994689,12891532,19768386,14,2265711055,1076609492,16080929243,45519667915,66807464655,34998059983,450749396,2047222751,1982952663,5288244441,6664168670,2752488735,2799498711,1915455199,4,13286404,47088136,37284864,375979522,15,2064736729,718172703,27778306763,16671158992,31136785107,675029727,7318709209,13516485598,10369225747,19060073689,7529039071,10503845337,8194848351,5696071390,3962931167,5,41270089,31153354,174161099,253615938,60228358,0,9,21086021,97043470,9630528,74682505,117457153,235719628,274171842,205736070,13333891,3,32014058711,1527063897,7947560542,6,190495816,249469198,37582528,595979,217349633,131695884,3,2690646491,10060883155,6999967193,6,34254472,32126158,54260745,51622539,82002817,473942786,12,6505267678,7312663007,8014127710,7938810463,3274666829,1236022110,230024031,773034961,28480947358,9480394009,4228593115,11393410782,3,100990283,187467084,129212163,5,2302988767,3482105043,8102888665,6311613913,3580053215,6,44790340,313842120,72484608,68290945,46725580,25953475,1,3487454814,5,66385289,210959307,445293506,41073094,62112451,5,823874399,7197213983,648758751,2101487199,4522952607,4,124677573,2892171,182871500,83073602,9,1349174295,2262959129,8769127635,2970526935,5386065113,3623028057,1911694809,12145366622,2872878687,7,107418756,6148297,23080778,48575371,189736577,10742470,49789443,11,12532347355,4719309389,3962364503,876716638,535311006,2041607007,3046278489,3461944670,15554586073,18682521307,3351951071,4,4975559,13789130,91911564,259830018,18,2434895899,116945357,7688995284,15754453531,7103054430,10730484319,7338828447,3021337371,11518186587,3017303134,4202304607,9227195538,5698794971,9548584670,14072444639,7574374302,5226330015,11381598175,1,45631877]
private theorem ok_40 : checkLeafNats true 21578 G_78 L_40 = true := by decide +kernel
private def L_41 : List Nat := [100000,0,0,48647,3,49015893593956280124516,75136092508269844577545,35184110141394741431439,23,192001,5,27968,64011,32024,32026,32027,128002,4,11968,64007,64015,64025,64003,3,2496,32008,32027,128004,6,11968,32007,64008,32022,32024,64029,133,2,71,90,128010,4,11968,64015,64027,64029,139,1,91,185,1,92,25624,5,2752,12807,12823,12827,12829,96081,5,4416,48011,16023,16024,32025,48042,6,1984,32015,8024,16027,8028,24029,256025,5,11968,64011,64027,64028,64029,128056,4,11968,64015,64028,64029,128068,4,11968,64015,64026,64029,236,2,88,93,192076,5,6976,32022,64024,32025,96029,128034,2,11968,64015,64100,4,2496,32008,32024,32029,128050,4,3904,64011,128015,64029,96098,5,4416,48015,16023,16024,32025,197,1,90,128017,2,11968,64011,64049,3,2496,32008,32028,24,382365711,1228832791,1095843864,1405112347,1101107229,59167195,978866653,374071831,2434621981,8656602072,1898804185,275277207,1652078041,1470682586,670524892,4563731933,607372824,2465617433,3302688284,6960621085,160458332,571954842,1200871132,1753319133,1,24190592,39,10368,1,93,5,65044751,74317974,48883674,19952219,103780829,12545,1,92,7,7300928,31110727,59271243,44139087,38562263,11913883,29291485,6144258,7,5312,16015,48023,16024,32027,16028,48029,1,3303514,9218,2,88,93,7,26075328,62540552,36245199,53371991,2582360,58299932,144925469,10242,1,93,5,98923847,89736520,183627735,17837080,10056538,15363,1,91,4,29327951,388759,5254040,49436123,6144132,7,5312,16015,48023,16024,32027,16028,48029,7,324800,46607624,33597967,8188439,35263256,23240731,4625628,8199172,4,11968,64015,64027,64029,1,14946013,688389,6,4811,4183,3032,1241,602,603,1,727837,1638662,2,2752,12823,7,9949504,51281095,34878408,46635403,2268111,37341660,37997213,8196359,4,11968,64007,64015,64025,1,8581339,10376,1,90,2,17520216,11613020,8192263,3,11968,64015,64025,3,1454923,57425884,28409757,3072265,6,1984,32015,8024,16027,8028,24029,2,100090139,85771484,8193098,4,11968,64015,64026,64029,2,19803734,41196508,8192135,4,11968,64015,64026,64029,3,11281752,30434586,4112413,6144267,5,4416,48015,16023,16024,32025,7,19735680,118474568,162494159,64699222,77130648,42052697,186825117,8332,1,90,1,11177627,3073101,6,1984,32015,8024,16027,8028,24029,7,2189248,307564751,149987223,102662040,125767963,25125468,210930845,8193102,4,11968,64007,64015,64025,2,4246095,28335837,8192142,2,11968,64011,4,6189839,9968025,12129115,29018653,8194191,2,11968,64011,3,17853135,40117015,1929499,8464,2,89,92,7,16474432,105827083,5573527,41556890,16141339,68020124,110895517,16388368,5,11968,64011,64027,64028,64029,6,23805576,68909263,38530070,84951192,37861338,128983197,16384145,5,11968,64011,64027,64028,64029,3,21031322,2039259,22039709,16386189,5,11968,64011,64027,64028,64029,3,18607511,45720860,3653597,12288082,5,6976,32022,64024,32025,96029,7,2002944,101194375,44136968,41222027,55041430,115659800,147480605,12289104,5,6976,32022,64024,32025,96029,6,47028239,136079255,84741336,90198809,98863835,50654301,16384275,5,11968,64011,64027,64028,64029,7,6023296,44401096,43979915,3376151,33660696,17433049,22314651,1640596,5,2752,12807,12823,12827,12829,5,45702219,33278618,13787035,13332444,73587677,8192079,4,3904,64011,128015,64029,7,9188544,67158280,45659151,27404694,62908312,32517657,2180765,6144266,5,4416,48011,16023,16024,32025,5,243449039,20173721,156187610,2684443,134148957,8196362,2,11968,64011,7,5697792,13762955,76014159,50725015,93201499,31898076,19925597,4096143,3,2496,32008,32028,6,29196800,20534088,7217227,37713999,5300505,5895004,4096074,3,2496,32008,32029,7,11642368,14592775,142228296,52857368,25997210,57145563,111062813,3076373,6,1984,32015,8024,16027,8028,24029,7,4270976,46657159,69451656,98680847,11112151,9815192,165042205,3073044,6,1984,32015,8024,16027,8028,24029,7,33245120,99148872,177610123,106746383,37523734,13660057,66187869,12288150,5,6976,32022,64024,32025,96029,2,40999319,18525020,8192532,4,3904,64011,128015,64029,4,153404744,63161547,8266383,109367197,4,6768972187165,13541363431069,50286513092317,46947981338461,0,15,493101788,1351742427,1543963613,6724842907,2017269272,337839642,1864840731,4387337757,1289115229,1335842458,91399835,3840435933,242407196,2041399069,3365537629,1,82038657,14,1275134493,3299549914,5628642264,3800245211,334591386,254797213,726054359,30205403,281175516,5661320731,3580163613,4359849626,4381599389,330811099,1,11224578,13,48844829,1081345496,2953790938,209876443,2160772573,31041048,117442075,210044445,6524180123,2969638556,2908419804,132413212,2639476509,1,96496705,9,5904499677,3207640475,160343511,2037503450,1284888028,6524519901,255116827,192325212,1392486107,1,20063810,17,2187043291,13352505883,2267333149,4616643290,756233175,795349979,4293919708,3420542363,9311644,45217181,79058456,4887234075,937821725,2977506970,1359754908,2128787101,7413991133,2,9968578,12600577,14,559125195,2687943386,1162973916,2118263771,3527480733,636704215,475157978,3169961499,3509610139,5038675613,3009009371,2128410333,4071806748,6612674333,0,15,3396457163,1840886490,2283217629,2516526045,187749847,1304446424,226747868,3564250589,221160989,579499612,1481496218,1663952539,917173980,4048684765,2121967389,1,50742977,14,116090327,3962062296,2521945562,16378283485,1326261786,249447963,4067616285,4281472605,2155869850,4225037979,1409787548,175023835,1638143708,3544311581,1,20755265,13,927007195,2350752283,387498716,6738404314,2295895451,908424605,1193842202,2212210203,4093781533,787973725,3081385627,3673372381,1927358236,1,1760002,18,564650699,911143644,3434193629,2019238874,299627991,4396115418,1117038043,629278172,1012217309,6182237722,115242523,3012187677,11548620443,3140105947,4343338716,574338781,346511132,175003421,2,8281154,9606401,14,25059357,913998299,1154949597,6536856093,44950231,843100892,456594141,818775511,742274587,6356100762,8675186333,5141989084,611280669,1732171613,1,10164546,9,15635930,567002589,131384856,62334491,1071293981,626063002,753948379,3675883228,1199187741,1,2148738,18,2262843869,435712536,429253147,3083227677,1764037338,517739227,2241336028,6053811160,2757829597,4275762650,632280539,3229672924,3309770205,4013491741,887899740,128079514,3266070171,3764627164,2,10716226,34499393,17,49156125,1109979677,1327993547,1581540058,1520710364,4199982040,288555995,8247600093,562906525,126948826,452978140,337540635,1071081053,852039322,610719387,1627661980,5503485725,1,2395458,21,1087397915,557162525,2873303515,2345787931,124273181,620929756,2544018141,4803617754,631997852,1412814296,3090548186,1085740509,608192024,5740922394,940910107,3544090141,12707825307,2905822876,1593472669,435742428,748775133,2,9562050,13007105]
private theorem ok_41 : checkLeafNats true 21578 G_56 L_41 = true := by decide +kernel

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
    (hExcl : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩ z0 z1 z2 z3 z4 z5)) :
    (21578 : ℚ) / 100000 ≤
      ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun he0 hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun he1 hG0 hG => split_step ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun he2 hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_7 hG0 hG L_0 ok_0)
          (fun he3 hG0 hG => split_step ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_1 ok_1)
            (fun he4 hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun he5 hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_11 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun he6 hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ G_13 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_2 ok_2)
                  (fun he7 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3, he4, he5, he6, he7⟩)))
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_14 hG0 hG L_23 ok_23))
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_12 hG0 hG L_24 ok_24))))
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_6 hG0 hG L_25 ok_25))
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_4 hG0 hG L_26 ok_26))
    (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, 0, 0, 0⟩ G_55 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ G_57 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩ G_59 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩ G_61 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_63 hG0 hG L_27 ok_27)
              (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, 0⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_28 ok_28)
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_66 hG0 hG L_29 ok_29)))
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_62 hG0 hG L_30 ok_30))
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ G_60 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_67 hG0 hG L_31 ok_31)
            (fun _ hG0 hG => split_step ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ G_68 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, 0⟩ G_69 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩ G_71 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_32 ok_32)
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_74 hG0 hG L_33 ok_33))
                (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ G_72 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_75 hG0 hG L_34 ok_34)
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_76 hG0 hG L_35 ok_35)))
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_70 hG0 hG L_36 ok_36))))
        (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ G_58 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, 0⟩ G_77 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩ G_79 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_81 hG0 hG L_37 ok_37)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_82 hG0 hG L_38 ok_38))
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_80 hG0 hG L_39 ok_39))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_78 hG0 hG L_40 ok_40)))
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_56 hG0 hG L_41 ok_41))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H2_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H2_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
