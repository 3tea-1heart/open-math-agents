import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H2_R1_H1_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨500, -1000, -1000, 0, -1000, 0, 0⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩, ⟨500, -1000, -1000, 0, 0, 0, -1000⟩, ⟨500, 0, -1000, 0, 0, -1000, -1000⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩, ⟨500, -1000, -1000, 0, 0, -1000, 0⟩, ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩, ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * a 0 - 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * a 0))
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (20 leaves) and Proof of `OMA.solution` -/

private def G_16 : List V7 := initFacets
private def G_17 : List V7 := G_16 ++ [⟨-305, 1000, 1000, 1000, -2000, 0, 0⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨-305, 1000, 1000, 1000, -2000, 0, 0⟩]
private def G_19 : List V7 := G_17 ++ [⟨2430, -1000, -2000, -4000, -3000, -2000, -2000⟩]
private def G_20 : List V7 := G_17 ++ [negV7 ⟨2430, -1000, -2000, -4000, -3000, -2000, -2000⟩]
private def G_21 : List V7 := G_20 ++ [⟨30, 2000, -1000, 0, 0, -2000, 1000⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨30, 2000, -1000, 0, 0, -2000, 1000⟩]
private def G_23 : List V7 := G_21 ++ [⟨-1540, 3000, 0, 3000, 0, 1000, 1000⟩]
private def G_24 : List V7 := G_21 ++ [negV7 ⟨-1540, 3000, 0, 3000, 0, 1000, 1000⟩]
private def G_25 : List V7 := G_24 ++ [⟨-105, 0, 0, 0, 0, 0, 1000⟩]
private def G_26 : List V7 := G_24 ++ [negV7 ⟨-105, 0, 0, 0, 0, 0, 1000⟩]
private def G_27 : List V7 := G_25 ++ [⟨-2140, 2000, 3000, 2000, 3000, 1000, 2000⟩]
private def G_28 : List V7 := G_25 ++ [negV7 ⟨-2140, 2000, 3000, 2000, 3000, 1000, 2000⟩]
private def G_29 : List V7 := G_22 ++ [⟨-160, 0, 0, 0, 0, 1000, 0⟩]
private def G_30 : List V7 := G_22 ++ [negV7 ⟨-160, 0, 0, 0, 0, 1000, 0⟩]
private def G_31 : List V7 := G_29 ++ [⟨500, 0, 0, -1000, -1000, 0, -1000⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨500, 0, 0, -1000, -1000, 0, -1000⟩]
private def G_33 : List V7 := G_30 ++ [⟨1110, -1000, 0, -2000, -1000, 0, -3000⟩]
private def G_34 : List V7 := G_30 ++ [negV7 ⟨1110, -1000, 0, -2000, -1000, 0, -3000⟩]
private def G_35 : List V7 := G_33 ++ [⟨-135, 1000, 0, 0, 0, 0, 0⟩]
private def G_36 : List V7 := G_33 ++ [negV7 ⟨-135, 1000, 0, 0, 0, 0, 0⟩]
private def G_37 : List V7 := G_35 ++ [⟨20, 1000, 1000, -1000, 2000, -2000, -1000⟩]
private def G_38 : List V7 := G_35 ++ [negV7 ⟨20, 1000, 1000, -1000, 2000, -2000, -1000⟩]
private def G_39 : List V7 := G_18 ++ [⟨230, 2000, -2000, 0, 0, -2000, 1000⟩]
private def G_40 : List V7 := G_18 ++ [negV7 ⟨230, 2000, -2000, 0, 0, -2000, 1000⟩]
private def G_41 : List V7 := G_40 ++ [⟨1260, 0, 1000, -3000, -1000, -3000, -1000⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨1260, 0, 1000, -3000, -1000, -3000, -1000⟩]
private def G_43 : List V7 := G_41 ++ [⟨-125, 1000, 0, 0, 0, 0, 0⟩]
private def G_44 : List V7 := G_41 ++ [negV7 ⟨-125, 1000, 0, 0, 0, 0, 0⟩]
private def G_45 : List V7 := G_43 ++ [⟨2230, -1000, -3000, -2000, -4000, -1000, -3000⟩]
private def G_46 : List V7 := G_43 ++ [negV7 ⟨2230, -1000, -3000, -2000, -4000, -1000, -3000⟩]
private def G_47 : List V7 := G_46 ++ [⟨-930, 1000, 2000, 1000, -1000, 1000, 2000⟩]
private def G_48 : List V7 := G_46 ++ [negV7 ⟨-930, 1000, 2000, 1000, -1000, 1000, 2000⟩]
private def G_49 : List V7 := G_42 ++ [⟨205, 1000, -2000, 0, 0, -1000, 2000⟩]
private def G_50 : List V7 := G_42 ++ [negV7 ⟨205, 1000, -2000, 0, 0, -1000, 2000⟩]
private def G_51 : List V7 := G_49 ++ [⟨660, 0, -1000, 1000, -1000, -2000, -3000⟩]
private def G_52 : List V7 := G_49 ++ [negV7 ⟨660, 0, -1000, 1000, -1000, -2000, -3000⟩]
private def G_53 : List V7 := G_52 ++ [⟨-935, 1000, 2000, 1000, -1000, 1000, 2000⟩]
private def G_54 : List V7 := G_52 ++ [negV7 ⟨-935, 1000, 2000, 1000, -1000, 1000, 2000⟩]

private def L_3 : List Nat := [1000000,0,0,366078,8,71547905489482847044626,46929408128962937410790,96492765793049458025590,52998287945107023662224,58128997115794362389720,60506204054455939779659,1797008856266233611932,149365972146920792704057,26,230442,4,4416,38417,25622,25636,197,1,90,198,1,92,230425,4,4416,38413,25622,25636,163,2,88,97,230476,4,4416,38421,25622,25636,139,1,91,640050,5,3776,64008,64020,256031,64037,640098,5,27712,64017,192026,192031,128035,640081,5,27712,64013,192026,192031,128034,640003,5,27712,64017,192026,128027,192033,56837,6,1229,4692,3672,31898,3681,7141,1920006,7,6976,256008,64017,192022,576028,192033,192037,384068,3,32704,64008,64021,3456100,7,74048,704008,64016,384021,768023,960024,192037,1728048,7,188864,128008,64013,128020,768023,96024,192037,384034,3,32704,64008,64017,10368012,7,378048,384016,576021,1472022,576024,896036,1152037,384017,3,32704,64008,64013,768009,7,55488,64013,64016,64022,192024,192027,64036,147,1,97,11520010,7,741312,704017,2560027,3136028,2112033,2048036,512037,17329,7,256,3528,3213,660,3863,4824,997,217,1,98,234,1,99,4608104,7,408896,192021,640023,1152024,576034,576035,512036,22,326475796,191631387,2712064033,2970473169,1775371099,136045588,3218252887,194237540,2188211478,110077212,8022676769,1219863844,620614949,8640099745,994002395,10071975451,854963745,375494372,7088809701,14848317539,544778340,117897573,2,126412416,15962049,56,40960256,5,27712,64013,192026,192031,128034,7,156082176,812676939,85896209,174082392,55855387,12399204,2922405,14746625,4,4416,38417,25622,25636,7,231191680,2892453003,246078421,371083095,369777688,119256804,97189157,14747650,4,4416,38413,25622,25636,6,256645120,382515656,442810001,357110039,289976031,287114021,40960259,5,27712,64017,192026,192031,128035,7,140823424,184228616,70109520,124703127,252161820,203451425,121584805,14746628,4,4416,38421,25622,25636,7,182588608,568391560,52871629,29009044,15300248,134600804,118264421,40960069,5,3776,64008,64020,256031,64037,7,158013952,94271496,309283725,215192977,36319068,91286943,87170146,221185030,7,74048,704008,64016,384021,768023,960024,192037,6,67977105,13397972,102767767,78678872,24677156,31426533,1106053,7,256,3528,3213,660,3863,4824,997,7,166840000,600082824,44881931,105514833,457053915,198841884,12122149,14745671,4,4416,38421,25622,25636,7,9353600,58024204,58531792,264109719,105343640,57257252,98547429,14745864,4,4416,38413,25622,25636,4,233546522,158140635,58188252,475792353,14745865,4,4416,38417,25622,25636,2,48675864,58672613,4915466,3,3008,25623,12836,2,88532435,36249431,4915339,3,3008,25623,12836,7,23863872,353135499,103288272,341796951,37317340,32188260,24626597,1638662,2,2752,12823,7,81465024,388075784,22728461,9328209,89455510,104962136,21761317,110596358,7,188864,128008,64013,128020,768023,96024,192037,6,136596235,59445135,16122836,163232152,318277025,53226597,4915276,3,3008,25623,12836,7,184433096,61604236,43899856,414083543,335576860,11506207,32419045,33177729,7,23488,19213,38420,156823,28824,73636,57637,2,8068641,8541604,1106434,7,256,3528,3213,660,3863,4824,997,2,152388239,99354897,5456396,7,6605,1044,35543,19800,15770,12705,7138,6,30316296,300702479,250611347,174775511,27434456,26423525,8711,1,90,2,56366805,5778648,24578179,3,32704,64008,64021,5,132162319,195323352,86418204,70804577,103012261,40960513,5,3776,64008,64020,256031,64037,3,176021259,152055319,9526305,24577088,3,32704,64008,64021,3,587697163,360124947,45915493,14746701,4,4416,38417,25622,25636,4,123734993,282117340,238020771,14680356,14745742,4,4416,38413,25622,25636,5,454303499,3015437,102976400,71418072,339615906,14747789,4,4416,38413,25622,25636,2,125808907,27938967,12559,1,91,2,124583899,262476900,14749968,4,4416,38413,25622,25636,5,794155851,306255181,905931159,868996056,269752101,8715,1,95,6,24806984,477973643,306324755,119303255,57136284,36428581,8273,1,95,6,314606536,15555339,397966675,132346007,58147484,15114597,14747794,4,4416,38421,25622,25636,6,338677064,77576529,159517143,299646108,271021473,321544292,221184131,7,74048,704008,64016,384021,768023,960024,192037,7,27811968,117800456,27968524,43531025,27263320,181210780,222059810,8467,1,95,2,35906447,28682076,14749970,4,4416,38417,25622,25636,6,27965655,4634908,1216555039,448237729,13712356,372861541,24580352,3,32704,64008,64013,3,70979416,381748508,127415077,19667974,5,31424,51208,12821,38426,38437,1,16164069,24577093,3,32704,64008,64017,5,25394448,11797207,248334106,63699809,124365026,10252,1,98,6,370772685,72700048,232195288,346095003,110617058,74227812,14747668,4,4416,38421,25622,25636,2,220871616,109254373,8464,1,98,6,6530635,186187344,49456538,22525979,30275361,63743397,16465984,7,17096,42896,8533,25943,25948,77023,25765,7,11661376,12808717,32515921,197328535,30173336,104987492,10592037,5456017,7,6605,1044,35543,19800,15770,12705,7138,6,317747336,33985099,194660883,112511319,81699480,18589349,5456149,7,6605,1044,35543,19800,15770,12705,7138,2,41282891,69921303,33177666,7,23488,19213,38420,156823,28824,73636,57637,5,6429265,286842711,264535128,225696923,68634276,16467974,7,17096,42896,8533,25943,25948,77023,25765,6,33439040,39731601,98917143,21604056,53530337,125880100,14745750,4,4416,38421,25622,25636,6,498544072,145572428,247882768,55558616,138495332,82549285,9227,1,99,6,88685260,154746449,238025435,47690204,128639460,78750885,10245,1,97,2,234905560,608746076,8466,1,99,3,324425553,173635544,4921317,14746626,5,4416,38413,25622,115224,25636,4,130591180,21670415,38182161,120494935,24576279,3,32704,64008,64017,4,60365325,102253908,130788507,15150757,122882071,7,6976,256008,64017,192022,576028,192033,192037,1,44465125,24576280,3,32704,64008,64013,2,28934107,5038181,132714772,7,235328,38413,76820,140823,576024,320036,115237,1,39187352,294912276,7,408896,192021,640023,1152024,576034,576035,512036,1,53222564,8473,1,97,1,7672868,0,0,6,3894777173,14430852567,12159833572,3604985368,6150960667,5135693541,5,25325634,81870467,68613188,114142149,163697222,2,13492991516,8579409637,7,52479298,172606272,426503559,100596291,41394625,330922949,743423558,10,2364445989,21225248215,5857039836,10228024859,408720924,390845988,1988183716,209639141,7197132572,95213925,5,30894082,234899139,74458372,238998981,163679430,6,4899521764,6349260119,11123926492,2621658596,4307756571,3321689628,5,25841026,163832768,151069895,44926787,470518533,7,209961829,19451053019,1683412196,1696724443,10443400731,1871767077,328722725,5,394062855,50178819,92995329,822195525,73622854,3,645973028,1023624728,3999618789,5,36495874,620969223,259903683,189258884,183342853,6,1463632741,2736915797,3215496663,8749991384,7376955109,3844094244,4,43356802,209832583,136784451,53233729,3,3077223765,186856933,1197082917,3,4957954,138426048,378462151,10,5544362725,1525240664,12131545947,3452138340,1560630308,4661278181,7886861851,1729738276,2495362597,2521622235,4,48982338,629061319,147518851,201381124,6,2484568920,173630805,2151208407,6389298648,4838909669,203360613,3,1993410,371660163,70448004,7,2435130203,413144536,585954843,9890768417,1276978724,10544686811,2241533668,2,141975367,133464964,8,1790788632,2316653668,5520831771,4056208924,838420001,2205832740,51779109,5550872292,3,386530695,133530756,98908033,9,461116133,1842029400,893514776,5574296919,1110828503,2637354468,3894724130,1795008229,719489316,5,149044928,375219719,93024196,137553729,263935558,14,1886937879,1723253733,1302533201,9133327452,2406061399,1316418916,671249892,1635960344,63993381,1513350881,3104134885,2467845921,1053251748,26568996,3,34372994,130514375,154378052,11,18055238363,6970295013,2824320228,31991060,3129222424,5822579995,1676965348,1283343905,93095461,156878501,655783649,5,45318978,89192135,204828611,7199876,94526213]
private theorem ok_3 : checkLeafNats true 21578 G_19 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,401983,2,102982660185662473298995,58193081986445515637862,21,230442,4,4416,38417,25622,25636,197,1,90,198,1,92,230425,4,4416,38413,25622,25636,163,2,88,97,230476,4,4416,38421,25622,25636,139,1,91,2304050,7,23488,384007,448008,192017,128020,384023,192038,1996898,7,138432,192008,204812,166417,76823,230437,38438,9984081,7,722112,960008,640013,832016,384023,1152037,192038,3072003,7,131136,256017,64020,768022,576026,768033,192037,133,2,71,90,134,2,71,92,384068,3,32704,64008,64021,768100,6,10688,192007,128008,128021,192023,192024,25648,3,2752,12807,12823,384034,3,32704,64008,64017,230412,5,4416,115207,38421,25622,25636,384017,3,32704,64008,64013,147,1,97,2304084,7,13504,384007,448008,192016,256021,384023,192038,19,1891348943,47888527835,5895709148,456606177,3160162790,827605479,14582510283,22244397784,1548464858,4882703311,4186354663,2343699734,670221595,6897399192,6228461019,3153114648,920733210,1536669412,3077531367,2,10970240,39859201,50,638976256,7,722112,960008,640013,832016,384023,1152037,192038,7,93895872,420209863,329809992,193010701,204689296,386465752,46451622,14746625,4,4416,38417,25622,25636,7,3371354695,979497864,1362682507,1075570832,820261587,851173655,841813464,14747650,4,4416,38413,25622,25636,7,102874688,1877489543,1764040776,553171084,50463377,1000945751,67278374,127795459,7,138432,192008,204812,166417,76823,230437,38438,7,63426368,390095624,215980941,204394768,453632150,1217497816,375569958,14746628,4,4416,38421,25622,25636,7,203409728,242688327,242840456,393188174,119672219,20668321,68468774,147456069,7,23488,384007,448008,192017,128020,384023,192038,7,129139904,97120072,854642699,410365006,542645531,63775525,97257702,49153030,6,10688,192007,128008,128021,192023,192024,7,74039360,62139021,101091600,43444758,399416280,169577060,73210278,49152133,6,10688,192007,128008,128013,192023,192024,7,175084160,697564232,53705613,281886673,85340502,81817563,75974310,14745671,4,4416,38421,25622,25636,5,266233877,235415,701596632,62976804,192422758,14745864,4,4416,38413,25622,25636,4,2991382,174817624,383242459,32998620,14745865,4,4416,38417,25622,25636,4,895913432,646975003,317762844,23040997,4915466,3,3008,25623,12836,2,28644501,21087704,4915339,3,3008,25623,12836,6,2906696,526018187,737769811,100342103,43602776,60016613,1638662,2,2752,12823,6,450039624,50311053,233724433,173087894,7589281,25064806,1642758,3,2752,12807,12823,2,20400711,408105675,4915276,3,3008,25623,12836,6,458380879,78324115,323362711,116802008,250997596,2538407,4915329,4,3008,38407,25623,12836,1,23950612,49152514,6,10688,192007,128008,128013,192023,192024,4,272312711,373905615,99273815,54658968,221184524,7,30784,448008,384013,128016,960023,768024,192037,4,407028687,483500947,141899671,1439960,8711,1,90,1,71753752,1967170,5,3392,7687,2583,7704,5156,1,27781967,24578179,3,32704,64008,64021,5,634769991,705202131,259717847,314040920,156885926,147456513,7,23488,384007,448008,192017,128020,384023,192038,2,223494923,381782743,24577088,3,32704,64008,64021,3,46230407,81198923,70311443,14746701,4,4416,38417,25622,25636,4,139461327,120716120,460739612,188656359,14745742,4,4416,38413,25622,25636,2,366140823,75041125,14747789,4,4416,38413,25622,25636,4,371969869,141317136,1918936,106874532,24578181,3,32704,64008,64013,5,19716309,82104342,145470042,124331803,319998300,12559,1,91,1,136560868,14749968,4,4416,38413,25622,25636,6,551633287,236740685,59823568,604634967,578648280,19751076,127795723,7,11584,294408,25612,166417,384023,153637,192038,4,676975435,549323795,82120855,28851813,127795281,7,11584,294408,25612,166417,384023,153637,192038,7,104366540,567394703,517901459,50949206,35846756,56833062,17777959,14747794,4,4416,38421,25622,25636,6,728618759,10095376,320486805,830132567,265407960,154144868,49152131,6,10688,192007,128008,128021,192023,192024,5,90634571,2808020,50777304,26468129,73769125,14749970,4,4416,38417,25622,25636,6,1163359495,798125335,326992600,36864420,595567846,112267047,24580352,3,32704,64008,64013,4,118023303,180874956,42955100,10329190,24583174,4,32704,192007,64008,64021,3,165746887,39213517,97775316,24577093,3,32704,64008,64017,4,34697229,25431632,257786200,57736283,1855490060,7,194496,1792013,3040016,2208027,2976036,2304037,768039,7,75566157,508122838,68553688,22869723,218500961,528820836,164223205,14747667,4,4416,38421,25622,25636,7,1158476679,2297391752,74557581,195984208,551356379,607707364,146739494,1855488272,7,194496,1792013,3040016,2208027,2976036,2304037,768039,4,549072071,63585293,175808336,46255766,147456064,7,13504,384007,448008,192016,256021,384023,192038,7,10841728,214778951,51276488,113460181,230485207,13581848,32420186,221184145,7,30784,448008,384013,128016,960023,768024,192037,6,243074059,39668688,146431251,200514007,37072984,38249253,4915266,4,3008,38407,25623,12836,3,35777172,173084312,119839387,147458054,7,13504,384007,448008,192016,256021,384023,192038,7,46289664,97680525,135666836,13935318,440751256,126770788,127273510,1855489035,7,194496,3040012,1792017,2208027,2976036,2304037,768039,7,11552192,57315911,55632461,818295889,561616027,327140196,48991654,10245,1,97,1,210587352,49152531,6,10688,192007,128008,128021,192023,192024,3,6281228,59114328,17195943,10260,1,91,2,49613781,195645336,9216,1,90,1,67882406,0,0,14,1014457047,6256571364,6701003815,3320116324,10418742613,94434648,2173773159,10707178967,6079731173,2291521051,7836587556,470976039,2817623780,2113661223,1,125105984,7,56940241611,12811424728,2191066087,19724764711,1087490342,2267748775,1843386855,0,15,6722081511,440124260,422540327,7396799699,3507459303,3955946904,10863424983,7725172199,3878028824,11036722716,2024216103,19018028828,2420853028,2120792422,232020327,2,11738368,130229057,6,2904588775,2160514259,2703218005,1788851750,1554303270,623630759,2,152726592,203504705,18,11247051212,2753511896,2304516572,656060903,18312290983,77634908875,7135457997,9052787543,66949153755,834175972,3409536277,1356739943,3428648359,4597560859,12711872039,13195327195,2225297702,292481319,1,137143553,10,2364003149,330834788,30654731224,19365037272,1010726359,6504871397,1800480294,81234214,2413128038,301509031,2,646663296,367353921,13,2167456216,2881888997,5968728,18155422739,5554521317,6343222743,17071949272,6233839077,8007435800,2585463076,195811622,3070896423,736987559,1,326039808,6,3366883796,1983173095,7275602895,7839761621,226776806,89594279,1,120123584,18,2002993608,35826897359,25173365207,2809950694,18444980964,2803729229,32190530520,177456164,4594578471,34181047512,5656356312,8312079910,13248460507,3672663772,3102111457,1512232678,4156459431,2106378727,1,707739840,9,1726927591,797557607,2194473947,3233666259,334812455,7914169815,5583791588,2955687,433256935,1,428064128,5,37108130776,3689817638,3458356775,3327596251,1620903655,2,28891072,316630145,9,4642226891,1447793485,2805609435,1328248344,5126661671,682252006,2671888103,395032868,4669090279,0,12,12891992534,2473275864,1616032592,1514881875,640689112,738264080,640693607,5652571620,3777062620,2848134886,401635751,474868199,2,63453696,145480065,16,10146915087,1291137895,13691810771,13919761372,4572660710,2314360023,111859045,397202903,5161653720,527168997,1655670247,3798591013,2778375974,2063149351,1063672231,1315781095,1,33409856,17,31742149067,3847946708,10052501976,1012261339,2123678180,10448327143,551158500,6666670936,1733133156,7622038503,5438530651,1545799079,22224659940,1019786790,3216226011,7272683303,439593383,2,490635136,350612417]
private theorem ok_4 : checkLeafNats true 21578 G_23 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,513742,2,114064294793543853005851,114242498722241185891358,20,198,1,92,512069,5,2624,64021,64022,64037,64039,139,1,91,230476,4,4416,38421,25622,25636,9088035,7,19008,1600017,128020,1024027,256033,960037,1280039,230442,4,4416,38417,25622,25636,2176034,7,191424,448017,64028,64037,64038,128039,64041,230425,4,4416,38413,25622,25636,13248050,7,227904,1952017,1088020,1248023,1632038,1056039,960041,2048005,5,48192,64021,320022,64037,320039,3904006,7,1472,96012,288017,704022,896028,384038,416039,76416017,7,6946752,9088013,2368020,3456037,3264038,5376039,1152041,38208081,7,2968128,4384013,1952021,4896037,1440038,1248039,1632041,13696068,7,1265728,320012,1536021,1152028,64038,512039,768041,15552084,7,457024,1248021,608023,256036,2016038,1440039,1728041,6912012,7,130368,576012,192021,1472022,1472036,576038,1152039,147,1,97,2304098,6,172608,128012,320017,192028,192037,192041,6912048,7,702272,576017,384020,2752023,704036,576038,1152039,16512089,7,82368,2240013,1216021,576027,2112036,1536037,1536040,24,1196982292,3142610971,645689812,766530022,6889198292,6020645844,289575908,3310355429,2724279393,1871062118,11216164123,2173490468,2591470887,2270705051,15211521563,553543205,10553517796,11938408166,8264443623,2568075364,1616132198,1756649829,1580898663,156006822,0,42,14747648,4,4416,38413,25622,25636,7,63651776,403035533,7312742488,760960545,2664616550,385197927,2015849,14746625,4,4416,38417,25622,25636,7,319014464,1205165003,406636440,636692452,381082470,694676775,622196073,92161026,7,37312,144012,96021,416023,144024,16036,144039,7,54017024,22070485,450927576,272926372,271911717,307746662,358391335,139265091,7,191424,448017,64028,64037,64038,128039,64041,4,126317455,40550936,39920988,426410856,14746628,4,4416,38421,25622,25636,7,185507968,2088020043,398217749,1636426008,313733028,411364262,47528999,847872067,7,227904,1952017,1088020,1248023,1632038,1056039,960041,7,190431808,651999755,184723089,471776534,171210085,104731046,39058983,2445312261,7,2968128,4384013,1952021,4896037,1440038,1248039,1632041,7,144857088,308601611,718103512,189847073,6636516,198737638,151521895,14749958,4,4416,38413,25622,25636,6,940987335,180374925,302025684,1376546391,497083492,297045031,147456263,6,172608,128012,320017,192028,192037,192041,7,146713856,214579155,115422358,351489496,84643617,224385254,88219239,14745672,4,4416,38421,25622,25636,7,37558592,70373013,373484055,111254616,464375268,54311845,322700455,32769029,5,2624,64021,64022,64037,64039,3,49725063,17774246,69165415,124355593,7,5952,221452,133137,172827,234276,184357,30758,7,1090708618,175996817,332951828,40900440,195397019,88123556,32015461,1056770058,7,82368,2240013,1216021,576027,2112036,1536037,1536040,6,466387789,197165147,903589156,240116133,762237223,2592720232,442372354,7,702272,576017,384020,2752023,704036,576038,1152039,1,215329492,1638658,2,2752,12823,6,221102351,161082071,325420060,142188449,1925414,83103463,14749963,4,4416,38417,25622,25636,6,768947911,963718415,129481041,50597012,219989463,378591526,14745868,4,4416,38417,25622,25636,3,191907160,458452123,102147557,14746701,4,4416,38417,25622,25636,2,184595932,36903398,14745678,4,4416,38417,25622,25636,3,62722380,237995281,29867877,442375170,7,679872,576012,192021,320022,320036,576038,1152039,1,150362900,995330050,7,457024,1248021,608023,256036,2016038,1440039,1728041,7,63246208,155021837,135111255,367353624,14239716,1692261,97495782,294912131,6,117184,624020,1328023,256036,144037,720039,6,241441792,129661905,311433563,172870492,333681441,94535206,36864143,6,11264,24020,184023,32036,72037,72039,5,15503396,31094373,69459879,207627752,106368681,4915337,3,3008,25623,12836,6,122678925,118514340,80222886,161259943,301649960,183889641,36864522,6,11264,24020,184023,32036,72037,72039,6,38791820,575758095,66869148,2661798,111578791,207914281,442368129,7,229952,576017,384020,1600023,1856036,576038,1152039,2,163873869,77732329,24453641,7,4992,62737,7060,19237,39398,8679,70121,5,186229524,271385495,13551142,136615399,168498857,14747664,4,4416,38421,25622,25636,7,169790144,281595722,345275857,350958614,146284068,172216678,194080423,10243,1,97,3,35756388,102550181,672502568,4890626179,7,6946752,9088013,2368020,3456037,3264038,5376039,1152041,4,533225816,90559387,59695077,77447655,4915274,3,3008,25623,12836,6,810137359,305432792,357882076,19356198,5661735,289912937,14747787,4,4416,38421,25622,25636,6,50257557,254360792,100075556,306091302,109627943,219336617,442368064,7,229952,576017,384020,1600023,1856036,576038,1152039,3,139930712,120828196,49962085,92160135,7,37312,144012,96021,416023,144024,16036,144039,7,56376384,387466186,11602904,56302564,95505189,22689318,153258727,14745873,4,4416,38413,25622,25636,5,440845208,231546587,386545829,544013991,1931290664,876545093,7,1265728,320012,1536021,1152028,64038,512039,768041,3,182549647,76800855,91569254,12562,1,91,1,354562724,1155073024,7,414528,2240013,128020,7872024,1920027,2304036,768039,3,58486604,222214479,45965016,442370195,7,679872,576012,192021,320022,320036,576038,1152039,3,20071526,17800679,2218537,24453199,7,4992,62737,7060,19237,39398,8679,70121,6,51218188,128953107,192262108,58440934,87771495,113042921,139264275,7,191424,448017,64028,64037,64038,128039,64041,4,137444487,2851853,93741844,34674343,995328069,7,457024,1248021,608023,256036,2016038,1440039,1728041,6,54998976,177402890,30715156,273703460,290705895,769176296,0,0,18,93704997,2985771876,2605610087,2466456868,5939676520,3193587049,10488387096,2726082085,1859364391,291247835,1963726567,920758564,4002933029,91011366,4679317801,8916019688,13462399528,369363561,1,411408000,11,772445031,17961379352,1390975270,1506924903,910031209,1805842919,23941069288,3406256617,7616428584,11764017705,11250793065,1,32243072,15,3733050212,15004623848,909419625,2554439145,6337373720,9446197032,3471485220,2481576229,2115406121,126335334,2505046377,2226358695,1826462121,14128495080,475507305,2,313382528,103243393,8,615973709,4391379815,562275878,303502888,73300260,873167207,104507881,9488349737,2,355738688,370703041,18,1623966541,904483684,6415508326,10888180583,17863615337,4530226712,5695419941,8470477092,6535944486,8372758823,5342976297,457615783,4296133033,8539589096,4572752361,3984005672,7814744617,7900248681,1,164671425,6,17793176536,2020518180,821025062,5794666793,4137216358,669686377,2,107824256,578725889,13,9321739817,1069979364,1085343847,939055396,2460731685,1358858534,2243348776,526653801,918661607,958654952,315963881,19980020264,6403500649,1,219113856,9,12279702889,799241958,2316032296,158918953,483604838,1323997608,74996199,294205929,488675881,2,197417728,282709697,18,3940233703,3274892069,5406880612,4260082534,21511947217,4120020262,9467422246,4269844199,9574016745,7151327524,4333099302,1044240679,29511719208,670820649,3766770022,3381397929,34211207656,197329754664,1,405123457,11,20132606440,3376751593,3188303384,1613887013,11347281449,1644001063,2133526820,443726118,501172583,1759422952,7027448425,1,285257792,9,9991222232,1230673188,10738787877,4596639270,9947875044,1904036132,1614268710,3983858089,1123490279,1,180690881,11,8667559462,3351550244,12044093736,7504959785,3015002470,370534760,2700388839,14070495721,38417500712,44083407401,7198693993,1,377580545,18,3614024167,2119664104,935330637,190030692,1449055207,10239747176,1622033700,312988965,513611047,2996139557,4266190377,3467409124,1408817444,521373989,2121202087,3630311848,519653863,6276057705,1,74955904,12,155734822,9135141865,2237830248,364881447,3957114409,297285348,3385308904,485071144,99678565,469334377,1756367335,4714756713,2,11870656,112015937,17,5488173542,19072328168,4390597479,1557497188,9682486760,1244304933,1502574310,6655105316,2973362470,5987408167,2588256552,6193678633,2841954665,4917778856,99232231,2154633705,1382799977,1,113706240]
private theorem ok_5 : checkLeafNats true 21578 G_27 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,512507,2,51138829633439081219093,120005229857764906839060,24,198,1,92,17280069,7,90432,512016,2240021,768028,2496037,2304039,1536041,476171,7,576,28176,1301,7716,80677,80680,165161,11904076,7,247104,256016,2176021,1152036,192037,192040,960041,3456035,7,19776,524817,25620,153633,499237,460839,307241,112512042,7,2812608,2048012,13760017,10752036,2304037,384038,9984041,33792034,7,2913216,704012,6464017,576023,1728037,1536038,2496039,2976025,7,63936,448013,112016,288036,48037,48040,240041,2816050,7,45248,384017,176020,496023,80037,384038,272039,1728005,7,40896,64016,64021,96028,96037,288039,192041,10272006,7,96576,16012,400017,3552028,768038,1008039,1056041,1689617,7,153024,204813,41620,28823,86437,76838,124839,67584081,7,5205312,3520013,4672016,3264023,9792037,3072038,2880039,1408068,7,122944,64012,200021,24023,72037,64038,104039,4224084,7,89088,128016,440021,744023,120037,576038,408039,14784012,7,475968,128012,1760021,2208036,864038,1728039,2208041,147,1,97,742403,7,46528,115228,140833,115237,51239,12840,153641,4608049,6,117184,624020,1328023,256036,144037,720039,1440100,7,37312,144012,96021,416023,144024,16036,144039,6912048,7,702272,576017,384020,2752023,704036,576038,1152039,25712,2,2752,12823,13516898,7,945216,1548812,1318417,652823,1958437,614438,576039,11251306,7,58944,1331212,505617,1363236,1497637,249638,864041,22,428212263,1442697257,912532199,1103999823,1657607009,272282470,7439795049,3741529573,9540351529,868599908,2253277477,1673972007,2069956904,3191085353,815933798,3312101735,183146919,2441882024,2967595433,793668071,1338104296,2332990057,1,3037504,46,190466048,7,63936,448013,112016,288036,48037,48040,240041,7,136848640,293038935,4179913176,208728540,830254433,1570097382,304317607,7200769025,7,2812608,2048012,13760017,10752036,2304037,384038,9984041,6,235326528,1966311383,65213400,1603085985,652604772,634432807,92161026,7,37312,144012,96021,416023,144024,16036,144039,6,27565901,65319764,201933783,189540376,112507556,45212837,2162689091,7,2913216,704012,6464017,576023,1728037,1536038,2496039,5,34693075,109708380,89381093,158584039,305669288,761857028,7,247104,256016,2176021,1152036,192037,192040,960041,7,227000704,51850827,193821968,562741975,427248792,410521956,283784935,180224067,7,45248,384017,176020,496023,80037,384038,272039,7,232005184,171515597,162549140,48481688,37523813,13341863,64725928,4325376261,7,5205312,3520013,4672016,3264023,9792037,3072038,2880039,7,116595392,219132119,147497880,449643868,170760484,42031397,168533223,190468358,7,63936,448013,112016,288036,48037,48040,240041,6,210125517,1729651543,196558104,557756836,704829479,575891689,865075463,7,945216,1548812,1318417,652823,1958437,614438,576039,7,92874688,863924248,83099556,292999398,131245031,837040296,131110249,761856072,7,247104,256016,2176021,1152036,192037,192040,960041,5,191422101,464927255,597886360,243631076,60977063,1105921029,7,90432,512016,2240021,768028,2496037,2304039,1536041,5,107358103,76954340,114396774,325422823,39199081,720077833,7,58944,1331212,505617,1363236,1497637,249638,864041,6,390946764,91036817,97012196,143592421,7205926,634560105,1523714058,7,199872,1472013,1856016,3072036,2496037,2496040,576041,6,554816717,578945444,204459173,338571687,1359472872,365104681,442372354,7,702272,576017,384020,2752023,704036,576038,1152039,2,11470117,198053481,1638658,2,2752,12823,7,41627840,607137751,281454552,280220188,750687777,110146278,304753127,7200772363,7,2812608,2048012,13760017,10752036,2304037,384038,9984041,5,1922242007,643767512,559092198,238301223,584450601,7200768268,7,2812608,2048012,13760017,10752036,2304037,384038,9984041,6,69797272,238520860,155270565,221838247,1033455144,670091177,7200769101,7,2812608,2048012,13760017,10752036,2304037,384038,9984041,2,22742436,140546085,7200768078,7,2812608,2048012,13760017,10752036,2304037,384038,9984041,4,187323276,268718289,94513253,57484902,270338050,7,89088,128016,440021,744023,120037,576038,408039,6,9039125,312055704,97391716,75729190,14548903,45137385,294912131,6,117184,624020,1328023,256036,144037,720039,7,234059648,83494924,228577873,238583704,298689313,5396708,58210981,36864143,6,11264,24020,184023,32036,72037,72039,3,77082131,29386149,44304551,4915337,3,3008,25623,12836,6,30047309,155120464,170433943,92347685,161094758,113310311,36864522,6,11264,24020,184023,32036,72037,72039,5,546752591,228449043,358795991,25266982,93620839,442368129,7,229952,576017,384020,1600023,1856036,576038,1152039,2,9793357,18741861,294912512,6,117184,624020,1328023,256036,144037,720039,4,46610508,23584275,75332887,37010968,1441792521,7,151488,704012,2368017,4672023,2752037,3072038,1472039,5,156726925,788036503,7124645,161961831,260283112,761858064,7,247104,256016,2176021,1152036,192037,192040,960041,5,196140416,600493336,383952220,163826470,250981225,4915473,3,3008,25623,12836,2,80341284,27370533,92160528,7,37312,144012,96021,416023,144024,16036,144039,1,15490584,10243,1,97,2,123066323,156028632,108136579,7,153024,204813,41620,28823,86437,76838,124839,3,67029532,16480741,293045224,4915274,3,3008,25623,12836,6,844248463,527404563,187191063,178044632,79176166,142180199,761858187,7,247104,256016,2176021,1152036,192037,192040,960041,4,72386837,58360612,335492262,167146471,442368064,7,229952,576017,384020,1600023,1856036,576038,1152039,2,76729572,81558821,92160135,7,37312,144012,96021,416023,144024,16036,144039,7,89105792,226063948,20067216,229551639,116168740,119638181,16497190,90114183,7,122944,64012,200021,24023,72037,64038,104039,6,133004175,21929876,301460065,43775334,132785703,68566441,761856146,7,247104,256016,2176021,1152036,192037,192040,960041,2,112790485,8160743,270336069,7,89088,128016,440021,744023,120037,576038,408039,7,106767872,272147339,87473559,10482532,6006758,70509927,226181608,190466189,7,63936,448013,112016,288036,48037,48040,240041,3,5178707,221949413,111347239,190464147,7,63936,448013,112016,288036,48037,48040,240041,3,46324624,145730519,755794920,30478612,7,576,28176,1301,7716,80677,80680,165161,1,294903396,30474517,7,576,28176,1301,7716,80677,80680,165161,1,9544809,190464278,7,63936,448013,112016,288036,48037,48040,240041,7,21808000,90236045,198389969,186045861,107439782,289721447,946371304,1441792079,7,151488,704012,2368017,4672023,2752037,3072038,1472039,5,64878927,187983763,292753180,20998822,65546599,108134679,7,153024,204813,41620,28823,86437,76838,124839,3,41434469,13172390,287305193,0,0,14,1013846889,1732801877,4584166757,968852964,7451534872,893860132,1715423526,1598761318,1819703655,5196331369,392472999,3431643625,2334149160,4979100265,2,171179585,306258752,9,1627857766,497739237,3608430104,3975329316,2551839079,2996079079,11680917992,1399638568,7854164585,1,463816768,16,2713285591,2356126695,11082286291,2883929445,464737756,1890014693,7942710758,1622246889,4959897112,6583654692,498710821,626633001,2081859942,291989926,2054850983,4020550121,1,422195136,12,84423977,3737523543,1691518309,23049283048,1535800870,2478078244,602048870,2774468967,9142430056,535578985,314292647,1263348137,2,101458433,531114304,15,13764616935,7059096422,12322276200,2177287639,11724735972,5976757784,17281431081,680343655,515909924,1305991461,1523235110,161278310,383404391,2383833575,29589936616,2,150811585,905038656,8,2382149079,1445643750,8456705560,3266165029,1685231910,636229990,1570544105,1107393064,2,796471873,29420608,13,852091750,2210161513,5339489751,9772893656,1205523941,966846756,1122785574,2076367207,3293104551,3871271399,8032512488,37909862952,2635831913,2,248918465,32366976,11,19184149715,981841193,4968170839,2629412390,2811935013,1636538662,780577126,3991325031,1309186473,76995047,3800369769,1,877545409,15,1783014245,35244479336,29290828759,28860384216,14265496809,12698150359,36472477144,2279003686,6040279333,579680550,528017765,4377459047,14141200744,2760481257,9804724776,1,1228144001,8,118068073,3964511206,22773433815,1211500006,524089636,574421285,2169239849,3131009641,2,53210753,167264832,9,3137680233,4429759785,711804376,1852048870,1070872868,7806089509,3269597478,7256639785,14992968168,2,176983105,481608000,11,3905852647,2518250793,259462633,452199974,132598052,5228943653,4611029289,994208102,11965143400,2153077097,3050375593,2,325148737,105096640,11,9612325607,2810676197,10299376855,5614691799,8058406373,4058281447,4013450728,876009764,816527718,1835772263,1712028135,2,129384065,106177728,15,1142887191,27689766,1220813669,5150041045,359334872,1889088549,427509013,3032683863,11551438296,24380966,1775008036,10422565,803785061,325364071,1713035752,1,127310657,18,18747773669,4552463079,1949151976,5777171303,13168309544,2971055401,8051623400,5165467113,330528292,2565465638,1429354278,10549606,1180522855,10066409896,3046881705,2961279464,5592517097,773204585,1,297524033]
private theorem ok_6 : checkLeafNats true 21578 G_28 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,333510,9,117344424859781313275429,53462690552215647599761,48559329042625110001222,54455675534797725064218,96821571493474743666098,33646005371676689441862,73306646231391133265224,69927246879464063446159,40015204900996532997238,18,512069,5,2624,64021,64022,64037,64039,198,1,92,230476,4,4416,38421,25622,25636,230425,4,4416,38413,25622,25636,1689617,7,153024,204813,41620,28823,86437,76838,124839,139,1,91,230442,4,4416,38417,25622,25636,4224084,7,89088,128016,440021,744023,120037,576038,408039,2048005,5,48192,64021,320022,64037,320039,33792034,7,2913216,704012,6464017,576023,1728037,1536038,2496039,1408068,7,122944,64012,200021,24023,72037,64038,104039,48576089,7,268608,2560013,4768016,4320027,5856036,4608037,768038,3904006,7,1472,96012,288017,704022,896028,384038,416039,6912004,7,679872,576012,192021,320022,320036,576038,1152039,6912012,7,130368,576012,192021,1472022,1472036,576038,1152039,9088035,7,19008,1600017,128020,1024027,256033,960037,1280039,147,1,97,2816050,7,45248,384017,176020,496023,80037,384038,272039,19,5835440984,2850427739,4015346535,121254760,2668291109,8446027035,650569061,4347983588,1208616680,1284130913,4097222758,40141240424,513685799,142489957,848853350,294791527,107088294,522365416,9171606056,2,73662208,61354177,38,14746624,4,4416,38417,25622,25636,7,364547328,332469837,64058065,728906967,124478244,148642854,87096871,14747649,4,4416,38413,25622,25636,7,355526592,209772428,398749841,201559972,73409637,222885222,291142056,294912130,6,117184,624020,1328023,256036,144037,720039,7,176661120,259588177,44200344,299058651,530696412,22298212,207190503,90114179,7,122944,64012,200021,24023,72037,64038,104039,3,461290204,11460198,370215400,14747780,4,4416,38421,25622,25636,7,17683520,215408332,380999696,16879140,82936741,272689574,1275820008,10242,1,97,5,294270427,16662172,28922660,48590821,12915750,92161029,7,37312,144012,96021,416023,144024,16036,144039,7,48211584,375312013,230635537,334923355,84223396,17500325,33304422,270338053,7,89088,128016,440021,744023,120037,576038,408039,7,136171328,114355725,925628047,119124887,186010532,80427941,85907942,90113094,7,122944,64012,200021,24023,72037,64038,104039,6,6887824,234455699,127865367,13021029,64755942,92334823,14745671,4,4416,38417,25622,25636,6,307643978,45909452,196412945,21358550,205828710,688989800,4915336,3,3008,25623,12836,4,21511883,248044773,285290790,420263591,1441792520,7,151488,704012,2368017,4672023,2752037,3072038,1472039,6,472461003,315253911,241078501,106809766,209922407,62127976,184320128,7,131392,192020,224023,640036,288038,288039,864040,1,241643467,14749961,4,4416,38413,25622,25636,6,399567495,323387853,267995995,31964516,127281511,929914216,14747786,4,4416,38413,25622,25636,7,35039552,30507025,138640596,472385943,188360037,24912358,195519783,2162688267,7,2913216,704012,6464017,576023,1728037,1536038,2496039,2,38070886,43228327,4915276,3,3008,25623,12836,6,592428111,26137880,622186012,140160165,53789415,989191400,36864524,6,11264,24020,184023,32036,72037,72039,6,708419548,235753697,7028261,118869926,69946151,1341851432,3108866189,7,268608,2560013,4768016,4320027,5856036,4608037,768038,4,189596941,241438480,165731803,377468772,180224066,7,45248,384017,176020,496023,80037,384038,272039,7,199324416,180458061,111948048,310210966,292313313,220300709,66566503,36864142,6,11264,24020,184023,32036,72037,72039,5,311387155,473180,303901413,179598886,190914407,524295182,7,413504,576017,2432022,320028,1728033,896037,384039,1,27744612,1441792078,7,151488,704012,2368017,4672023,2752037,3072038,1472039,6,266509900,4316246,152379612,97932582,61227303,97678184,865075459,7,945216,1548812,1318417,652823,1958437,614438,576039,7,154321152,19346640,332540563,63054884,136486246,125414503,859343080,14746639,4,4416,38421,25622,25636,6,217448384,31460749,78058512,188392663,148943140,333528615,270336527,7,89088,128016,440021,744023,120037,576038,408039,2,88232102,75055400,4325376262,7,5205312,3520013,4672016,3264023,9792037,3072038,2880039,7,103672384,451439120,476648915,864606486,284651937,243616806,1713008232,108138758,7,153024,204813,41620,28823,86437,76838,124839,3,66447004,21871846,838744232,14749956,4,4416,38417,25622,25636,6,176632839,65267725,797081313,256487590,75649639,1041070888,124354820,7,5952,221452,133137,172827,234276,184357,30758,5,1295851402,111578833,396771227,188809444,30331366,1638661,2,2752,12823,7,15473536,22825489,254707542,537160737,39802724,8450789,1136177128,331776272,7,511552,96012,192021,512023,1152024,928036,288037,2,63237156,7587557,14747664,4,4416,38421,25622,25636,7,143731200,408899852,134691280,46829912,213837147,119688229,57173735,14745681,4,4416,38421,25622,25636,2,30154406,207889639,92160131,7,37312,144012,96021,416023,144024,16036,144039,7,23414848,7171405,45149264,388917339,83712996,173133926,245611559,32769030,5,2624,64021,64022,64037,64039,3,150011163,22731941,39751398,14746697,4,4416,38421,25622,25636,5,1709776,116632725,234592484,152715878,690326184,581633026,7,19008,1600017,128020,1024027,256033,960037,1280039,5,21225101,66126992,416007003,38868516,125807973,0,0,16,1522606929,3533058918,1278243878,4670334180,2758911317,7146944230,5023463143,28541732584,6762018596,500803878,3275647271,953391400,1867147621,1416087911,8375957864,2455177768,2,222435136,1374339202,6,6270350565,2945119974,8438277924,1938852199,1578092967,33679378984,3,247982723,1170742660,410706309,11,2785469158,1544676200,2376148071,1975694692,7242528488,5207472230,20725172328,1900022053,2459875685,2694863206,6213675432,6,42137222,162352007,235201600,1784383618,149154433,221706373,10,5245465956,244328165,2890663656,31551441000,548276517,1004321126,3400341863,798284198,3162663336,1443391976,4,202993155,617982852,3081015426,239687809,16,61530981,910767141,1319670865,22306763867,243479654,9509844072,981374376,1293850331,13861226216,573675304,2333485350,2811865445,3925797222,4331215207,900307366,2812529064,4,231337667,43574216,199179588,78053249,7,2501395301,24488383464,1550829285,194042149,2473830757,154626470,1061153191,2,293120195,504775745,12,845853532,22571619557,2991838564,1122993894,22329648872,17038972708,5914175780,2014644518,3619031397,3531528550,2408155495,5670660456,4,502039494,264826496,342760648,75911748,7,12553278692,2544469542,4616976102,69804181224,1422825766,1593424231,74455464,4,17683331,328875204,207332162,791734145,17,1861046312,20484784616,3214140198,23327810344,1892688997,998745190,3874538917,58955716072,2446448166,694613733,51632551656,9660233508,3247359782,22706870376,1793583397,393673062,7124711848,3,48587076,1080868802,808675329,8,1710875496,3311404328,2760754918,9018058856,445667622,4049639782,8260143464,12772104616,3,422232262,523987712,72415176,8,648729445,3477264091,14461662952,3171313958,1478363494,1759562087,385370534,291875240,4,275913859,311175752,853035266,40091521,11,7459918696,46126171,2624214758,21680228072,4185892644,3627489573,842488102,16132421928,1224304998,4243171687,12681365928,2,142652224,917058760,16,3700921115,157942608,382075733,2959168357,1335919463,8326095720,3835728805,1060247269,4450334438,29296305896,1605441318,336083237,666421543,1405172069,257202535,2810264040,2,315046340,123456641,15,4631827228,1413497637,2853819174,917734184,106780005,2018706790,6057875228,2886821670,46602561320,2303650149,3210213734,8217020776,3574561190,13579274664,8824187432,5,203061184,150006408,146566020,340449538,39070917,15,16376894118,3390432038,7549961256,7327294886,61855139240,15675352801,2289514215,82339043048,8556353320,2402113829,106346853,2889439591,551893414,26194164136,13228161512,5,387247747,885422592,408603396,117278018,474764417]
private theorem ok_7 : checkLeafNats true 21578 G_26 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,33996,349556,4,138168081431626288192618,136469841745973356364952,149382640587084129072141,72919787531165790946315,24,960003,7,38976,192008,32017,32020,384022,96033,96037,32004,5,2368,8008,8022,8032,8040,14085,7,5704,3787,1104,275,3542,3559,3560,134,3,92,97,104,230409,5,22848,38413,25622,25636,115239,516202,7,82257,29141,21142,60700,81828,49381,11367,230442,4,4416,38417,25622,25636,230476,4,4416,38421,25622,25636,230425,4,4416,38413,25622,25636,1440089,7,3648,48013,144016,80022,144033,224036,144037,6144040,7,739392,160017,352020,576036,480037,96039,2496040,89099,7,81,84,15510,43809,14756,229,43623,768012,5,11328,256022,192032,64036,192040,92209,7,1088,35848,12813,7700,7703,7717,38440,198,1,92,307281,6,21056,12808,25613,12816,38432,38437,384068,3,32704,64008,64021,384017,3,32704,64008,64013,192098,6,12224,12808,32017,19221,19231,19237,384034,3,32704,64008,64017,384069,4,3008,128008,64016,192039,147,1,97,178,3,95,97,104,384035,4,3008,128008,64020,192039,18,26424636107,4860920855,3164210268,6669730913,16632530135,722093541,13665363431,21012162337,5597824804,17140504360,3290228705,13755291748,21121173607,19528120424,3539487015,13264558376,33582635496,2585016872,4,33701376,12154049,95143810,97708995,50,4915456,3,3008,25623,12836,2,30113444,156421671,33031233,7,82257,29141,21142,60700,81828,49381,11367,2,304554577,207983976,92162177,7,3648,48013,144016,80022,144033,224036,144037,1,168763996,5708801,7,81,84,15510,43809,14756,229,43623,2,134209820,261810020,4915330,3,3008,25623,12836,7,1690240,298991112,187607885,60049167,99298711,585347744,8535144,8706,1,95,5,574185739,703973271,173882588,38706785,204676391,73728515,6,12224,320008,128013,192023,192037,384040,5,27534543,686751511,415347233,313367463,194389800,92162051,7,3648,48013,144016,80022,144033,224036,144037,7,91510976,410174925,135626064,931657569,441346212,891394023,520461352,8452,1,95,1,34881815,24576261,3,32704,64008,64013,3,664503137,196262116,357566695,24580358,3,32704,64008,64013,5,17631112,171149775,492822684,213956071,295761384,19661062,6,21056,12808,25613,12816,38432,38437,7,86334976,1167567304,261282573,54474384,199073888,123018660,630695912,24577095,3,32704,64008,64017,5,5373713,150448535,14601572,119852263,118524328,2049093,5,2368,8008,8022,8032,8040,1,84037032,24578184,3,32704,64008,64021,6,269300296,226782091,152665939,84309719,138041116,292194472,24576265,3,32704,64008,64017,3,319535115,119031137,209120680,24580360,3,32704,64008,64017,4,133648267,235750099,356738524,380952616,12288264,6,12224,12808,32017,19221,19231,19237,7,149651392,73593489,150815062,47741536,300793697,40508964,57809317,9290,1,92,2,44472476,76795300,9834763,6,13376,12808,25620,38423,38432,38440,1,45348839,1638667,2,2752,12823,7,73407552,503315272,176424397,205385617,44695766,29671911,161919784,2055179,5,2368,8008,8022,8032,8040,3,481883169,8335847,268371688,36865035,7,11072,224008,16017,64021,48023,48037,240040,6,56802824,13970640,36050774,56530716,97630436,72961512,73728140,6,12224,320008,128013,192023,192037,384040,4,350586059,225118163,24952791,205921384,5898375,7,1088,35848,12813,7700,7703,7717,38440,6,192731264,642537608,66820177,333787542,162830433,119620709,14745741,4,4416,38421,25622,25636,1,188647056,393217102,7,739392,160017,352020,576036,480037,96039,2496040,3,171284503,296658716,281330984,14745871,4,4416,38417,25622,25636,5,46261073,1015212449,53563172,47483303,282102440,14746704,4,4416,38417,25622,25636,4,21111185,328928540,164045791,101019745,14747792,4,4416,38413,25622,25636,6,417982349,135084560,879271255,89623332,141094245,47830439,14749969,4,4416,38417,25622,25636,5,505555420,825077855,470181281,125388004,957835496,14745874,4,4416,38413,25622,25636,6,200619798,77198684,1175069537,114184164,248572135,408086440,14749971,4,4416,38413,25622,25636,7,754780872,854690059,233310608,287974999,172569764,959409255,874593576,14746644,4,4416,38417,25622,25636,7,112422976,1914734408,422864080,254508052,617335844,147523109,807527336,5898766,7,1088,35848,12813,7700,7703,7717,38440,4,611539087,19346455,255149281,256894504,36864533,7,11072,224008,16017,64021,48023,48037,240040,3,23289367,102443484,77155492,14745686,4,4416,38421,25622,25636,2,11251031,75376543,14747793,4,4416,38421,25622,25636,7,1476108936,36568977,475041436,160639007,522738596,181860711,501295912,14747669,4,4416,38421,25622,25636,6,153847104,311482632,259491213,336770788,169254631,182630184,14746707,4,4416,38421,25622,25636,3,505763420,131736676,361650664,8268,1,95,7,9708416,200464648,741464011,1234261532,140493217,481411943,615940648,8263,3,95,97,104,7,131760768,280965133,19720144,82197910,253975327,67087972,74801445,14746647,4,4416,38421,25622,25636,7,2049705032,74960912,233895828,407355030,630785380,14240293,124584040,4915267,3,3008,25623,12836,6,183979791,5715793,126015447,358098719,180571553,228439911,10251,1,96,7,6319424,5403597,47720145,201433503,204491300,199069735,78404072,147456078,6,54464,384020,256023,576032,320036,576040,5,103436241,91649367,271498849,164781028,478075111,8262,1,96,6,197971403,34805136,255070995,92966428,115498016,167232872,14747662,4,4416,38413,25622,25636,6,185772872,1236064527,1186167639,1456276892,1759307809,2703015848,10247,1,97,3,34627676,46372,310631911,24578183,3,32704,64008,64013,1,452308252,0,0,15,7524311780,1722942308,28981363740,2060641316,3453318492,4950345063,20496590295,5605234140,5868340708,395331367,733165672,96532775,5140191528,10556565991,38878992872,2,41136386,355837827,10,16010932961,5595477095,3061929064,1819706839,9596167975,11968231399,25672743016,548833572,11701877032,2337270248,3,207334912,38375169,18557826,12,645268444,1394443345,1439327336,11275445719,40555091420,14637758236,33706940199,8105265256,1079052580,6178101544,8351554023,27051321832,2,75402306,69131971,12,2039534948,4051051996,47670756,539669991,9097234204,1998255908,9212856103,29136320609,15501039719,24433027176,7733590312,27719195112,3,29392576,177727554,247481667,17,83552781003,16311845591,5572449244,2567611415,631362652,5949195367,5974496609,7644267991,12849006369,34793187112,2295969892,23100135527,26637260904,6690658599,3596777768,6374771175,18345081384,3,98058944,10337730,83003779,4,17610057500,32231397159,11412387937,38044604904,2,477396482,291920643,10,45428232919,7868998497,4313990172,19523847383,16364541399,48066467303,6753089316,8356849956,2660571431,132332072,2,146568832,67162114,4,2027460071,11813488737,2687166760,3607996968,1,76459715,14,4391994343,250729564,2204312804,51003946465,15224882660,24359998951,25098147617,830088996,21347198759,9915471656,12352866273,13694892007,15882672225,20188907623,2,1074207106,17537539,8,29805024727,8266028517,4445546268,25635235623,4286674728,3756345636,3225143592,9715821032,2,135928384,98476547,10,353055825,10324173927,7434491351,8306050532,13685921575,5529065447,19223500903,25886726248,2761431332,6651509031,2,176257856,66771522,10,853189655,12073219559,23465051932,51892352807,7736354791,12030589025,11227244644,4569323812,19374721319,7838288360,1,385007872,9,5634569239,4907349084,385308004,7335187937,16595899879,10072622876,6805911332,27538983016,20617066984,2,216501058,241666819,13,36497503196,457675880,6201697564,7377716695,14111155676,2279794148,25957283303,1165965096,13193488484,348465256,3014867236,1783560488,1575320104,2,90715072,58896194,19,1994789729,4154016612,3439788903,11932062568,242136145,13627778140,13314667809,2024330532,19036009768,7454066145,24590620135,3797267944,1581828196,22328760423,151046436,10924001575,4172282152,4125940072,32496740840,1,624495811]
private theorem ok_8 : checkLeafNats true 21578 G_31 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,0,624332,2,87622735507897754535014,145618865453556844131409,24,3840003,7,203584,448008,192017,128020,1152022,192038,1152040,384004,4,32704,192007,64008,64021,59013,7,25863,11336,6480,1237,3670,9308,6502,134,2,71,92,2432106,7,3136,320012,192017,64031,448036,128038,704040,230442,4,4416,38417,25622,25636,230476,4,4416,38421,25622,25636,230425,4,4416,38413,25622,25636,3840089,7,37184,128013,320016,64023,704036,192038,1152040,37259,6,17479,212,6678,6116,18087,18088,230412,5,4416,115207,38421,25622,25636,230449,7,4928,76807,32008,19213,6420,76823,19238,198,1,92,3840081,7,299584,128013,320016,704023,64036,192038,1152040,384068,3,32704,64008,64021,384017,3,32704,64008,64013,364898,7,23232,41612,12817,105631,9636,28838,67240,384034,3,32704,64008,64017,512069,5,1216,64008,64016,128028,64038,896100,6,1728,192007,128012,192023,320032,128038,96035,7,16712,17103,3921,6420,9622,9638,9640,178,2,71,95,147,2,71,104,242,1,95,18,1414942760,14993150407,3857031633,8713351652,27553669607,17325605352,3268440936,4900615119,16971269095,4899013736,13994820823,13966456279,25614304743,11872929256,5278623524,14163998503,9026975784,491280680,2,76979648,37150209,49,4915456,3,3008,25623,12836,3,11302343,137650268,103815012,155649089,7,3136,320012,192017,64031,448036,128038,704040,2,249520273,204422948,245762177,7,37184,128013,320016,64023,704036,192038,1152040,1,56877092,2391041,6,17479,212,6678,6116,18087,18088,2,243879716,115911975,4915330,3,3008,25623,12836,7,8980288,171647367,633516040,179147851,6890198,81371487,250480800,8706,1,95,4,14624263,686561035,581459799,43498727,30720515,6,11072,32008,32013,192023,48038,48040,3,133154639,129213585,752438743,245762051,7,37184,128013,320016,64023,704036,192038,1152040,5,547159239,475974862,85451600,96422806,132023528,24576260,3,32704,64008,64013,2,79598919,41797652,24580357,3,32704,64008,64013,3,124586247,170760083,142454871,245760261,7,299584,128013,320016,704023,64036,192038,1152040,7,108646400,51941896,136228043,19061392,112780694,89517158,152565480,24577094,3,32704,64008,64017,4,173781639,136780427,276256103,60139048,24578183,3,32704,64008,64021,4,288019911,41784400,129134293,13664996,24576264,3,32704,64008,64017,4,23535693,93666324,294922007,41719272,24580359,3,32704,64008,64017,5,127761544,524719755,332139539,52440343,112566312,57344135,6,1728,192007,128012,192023,320032,128038,7,96223552,119674129,53679703,202579484,13065636,23425062,110275048,23347463,7,23232,41612,12817,105631,9636,28838,67240,7,10258624,165789708,113752017,550815766,263167008,119414052,102136680,57344136,6,1728,640007,128012,192023,320032,128038,1,75160551,1642761,3,2752,12807,12823,3,325770567,92051175,105820584,1638665,2,2752,12823,7,95275719,1259111560,37949648,80632852,42155095,226262756,46293670,24583177,4,32704,192007,64008,64021,2,59143132,15178472,57345033,6,1728,192007,128012,192023,320032,128038,5,592328007,106139025,317756252,40958756,20422183,30720138,6,11072,32008,32013,192023,48038,48040,6,342923975,363535432,86105547,124850643,218381527,9264743,14745734,7,4928,76807,32008,19213,6420,76823,19238,7,211048640,85172817,242143510,743213596,112597476,158305446,345720552,14745739,4,4416,38421,25622,25636,2,360422876,149039524,88474700,7,147008,460807,76812,38417,217623,243236,115238,4,99740812,33648655,88537495,134086428,14745869,4,4416,38417,25622,25636,5,936415367,344577293,452793367,220269924,33339623,14746702,4,4416,38417,25622,25636,5,248427159,381329884,203347487,20160676,150317544,14747790,4,4416,38413,25622,25636,2,13505739,339275917,14749967,4,4416,38417,25622,25636,6,897282503,222765004,355440271,54129937,777484764,136080295,14745872,4,4416,38413,25622,25636,6,922141831,496887375,93968727,286190172,508476575,334283496,14749969,4,4416,38413,25622,25636,6,1538577415,434288080,223429655,260413220,151318886,460039847,14746642,4,4416,38417,25622,25636,7,221414400,633743432,32273421,65290512,163018647,17058790,106844712,14746124,7,4928,76807,32008,19213,6420,76823,19238,3,268201489,292261655,35741415,14747660,4,4416,38413,25622,25636,6,51574400,467383687,3327374664,162498257,959570020,146932646,10246,2,71,104,6,125907400,102811531,19033683,999665692,149464807,16293416,14745747,4,4416,38413,25622,25636,4,234312589,136678864,966817111,1005179367,8261,1,96,7,72697664,139889479,125164109,49072591,193253024,160485540,66471718,10249,1,96,7,3209984,469194311,84267976,102822031,339692892,147605215,45590376,14746644,4,4416,38421,25622,25636,6,198565312,595818759,155009168,197086935,28422436,110876454,8262,2,71,95,7,249692992,218365383,57267912,228285709,26818767,138002838,55777318,14746705,4,4416,38421,25622,25636,3,104152647,10482323,359404375,14745685,4,4416,38421,25622,25636,4,87993484,106411859,183206677,266219175,14747791,4,4416,38421,25622,25636,2,258599767,552613792,14747670,4,4416,38421,25622,25636,7,134172288,728744199,22866321,318882591,321250084,92338598,246157864,14745687,5,4416,115207,38421,25622,25636,2,88168903,272544083,57344534,6,1728,192007,128012,192023,320032,128038,3,51553548,84659556,182284007,32769029,5,1216,64008,64016,128028,64038,3,825018439,327899027,318832919,3777540,7,25863,11336,6480,1237,3670,9308,6502,2,137933451,310023655,0,0,19,3537068497,10678149604,7547957736,1427362588,21577687975,5151261732,6420194344,18262652132,4903032149,3819058519,169919844,9186526567,5503264104,2338088359,1842177495,8091002660,30002870055,8836299047,14456383975,2,94920128,265956545,9,17146438100,2478440935,18119983819,4120405095,270714660,3987466532,8285903143,2579958247,4452002344,2,67652800,278645697,12,19110281679,62775034343,44668428776,9992692584,11048428508,1528210468,5005383127,22948750812,924206876,32153790247,458291492,14046284263,1,158411968,10,3292578260,17651741159,9858617832,14942548683,1965057365,881632612,4893103592,665274148,28469905191,7656425767,2,206281024,87128193,20,32966877647,30613512668,18130964964,11396915687,68025631435,1773089576,24622289896,925041745,19759195239,10482152732,2904733143,12082640360,33694213924,24492918567,24191903528,3070740772,15316224295,1680976168,809949671,12195989992,1,36183104,8,32046764519,21064073960,1618707277,485270631,5697238487,3303872284,20697241383,2899261732,1,191657536,16,23512297960,6426030807,7502738152,648455004,2833396759,8540849180,2724172840,678675556,4280681575,11466372311,46879815127,64464831975,12119287272,2386974503,5964482852,521435431,1,166129857,3,7518373351,7050413863,2616154404,1,244436545,20,325754919,12232425941,17636245980,1981465060,47835869671,41455108839,6740529896,7157232461,6999061348,36815803343,1058341847,44678333415,3457651748,511546408,12148294743,11315987688,16350098919,4699646244,20559460647,20820232680,0,9,24736694759,11673022952,4875080424,8670303580,69037688279,29530785255,15385011688,32862975783,4484385060,2,81302272,129848897,6,6146249192,4853564519,729807140,5487810855,5815212328,4783970792,1,376040129,11,1968755403,5275231053,1251046423,2598536551,7934068199,7112234791,2678913063,5252663588,1244166439,3908819240,262715944,1,11016705,7,28508332519,3392340813,25054573783,13961917927,12446483944,2739009828,3969931559,1,162849024,16,2495619537,36459868636,10244788708,347796324,38038504412,2083361832,831440164,2320332119,1657226600,19014727127,48964150748,8685958631,4022253860,17091299623,5610666280,266344936,1,56329025,19,2521039309,7486857684,50360545764,138671366631,92128633320,3636830740,4258632724,2302014545,441287780,7648715879,6726886504,2944374044,904783335,13520680740,9692600612,21813594407,19182385448,69764413928,19480705576,1,63759680]
private theorem ok_9 : checkLeafNats true 21578 G_32 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,0,137235,2,69801633164444455504896,149386646254145583610926,22,230476,4,4416,38421,25622,25636,17664069,7,125632,2112016,5312028,832033,128037,2560038,512042,198,1,92,230425,4,4416,38413,25622,25636,72576049,7,2977344,7168013,5440020,5568037,192038,8640040,4992042,139,1,91,1824081,7,140352,64013,160016,96033,240037,96039,48042,230442,4,4416,38417,25622,25636,1024005,7,15296,64016,384022,64028,64033,128038,128042,147,1,97,134,2,71,92,13248034,7,1196992,2304017,896028,832033,128037,352038,512042,470498,7,34752,36812,46417,28828,62437,19241,14442,9936068,7,918336,136016,1240021,1296028,96037,264038,384042,72576100,7,3057216,4928012,6656021,5568037,192038,8640040,4992042,230412,5,4416,115207,38421,25622,25636,2208035,7,19904,288017,112028,656033,16037,320038,64042,1824084,7,30336,56016,200021,192028,24037,648039,96042,39744017,7,3676224,4832013,608016,5184033,384037,1056038,1536042,2880106,7,7872,224012,256017,160027,256028,416036,256037,133248040,7,16327872,6848017,2048020,22656036,960037,2112038,13248040,1536004,7,151872,115207,12812,128021,422422,38440,153642,24,3270795297,459079717,34825060,1278993,1699476517,1732092970,1516274780,4483073121,2108126625,1102865829,25614108,2089998117,27641001769,1142413098,7324428385,4160149604,5998098534,495384868,636938598,1872742761,3014064490,74783142,59783592,864856746,1,25414208,43,2543618176,7,3676224,4832013,608016,5184033,384037,1056038,1536042,3,770107740,8554725,83597736,14746625,4,4416,38417,25622,25636,7,353976320,666123339,134436816,90310108,21564773,714309033,318135274,14747650,4,4416,38413,25622,25636,7,233695680,86464460,614103889,55285412,20502373,103172710,477318634,4644864131,7,3057216,4928012,6656021,5568037,192038,8640040,4992042,7,273014796,185502544,59917908,49991382,482841889,47002020,103899754,14745732,4,4416,38421,25622,25636,7,63775872,50721484,61107600,486738652,327769828,106466469,286803754,116738053,7,30336,56016,200021,192028,24037,648039,96042,7,20498828,8739664,1103145499,98656293,242925414,1823236393,291265770,4644865029,7,3057216,4928012,6656021,5568037,192038,8640040,4992042,6,12980365,176282068,26642532,4213925,47872678,9167080,14745862,4,4416,38417,25622,25636,4,135301639,125798797,676094689,95573540,116736263,7,140352,64013,160016,96033,240037,96039,48042,7,1511004426,708998992,794182996,188468310,953245724,228492902,371416426,184321032,7,7872,224012,256017,160027,256028,416036,256037,5,152232716,484367451,278355548,347386532,150317288,14747657,4,4416,38421,25622,25636,7,269365376,211468748,24420560,182487524,13688037,7772454,72833194,974848066,7,754496,1088007,128017,1152020,3392036,384040,1536042,2,87408420,150250341,4644864514,7,2977344,7168013,5440020,5568037,192038,8640040,4992042,3,120990223,107639441,17886120,2228224074,7,1391552,512012,640017,8768036,3264037,192040,4032042,7,16951488,123183242,408711567,5105750,504419804,128782950,261873514,2228224136,7,1391552,512012,640017,8768036,3264037,192040,4032042,6,318767179,124077200,270716641,172784933,15986534,175656490,1028096522,7,529344,1088013,576036,2944037,128038,1440040,1440042,6,304339663,243645340,12841829,95614502,18555816,217533674,30105859,7,34752,36812,46417,28828,62437,19241,14442,7,1102264714,71221073,509212694,959427036,15626469,666810470,3536218215,14749963,4,4416,38413,25622,25636,6,62272397,64625060,73429413,52765158,485502760,176282922,14745868,4,4416,38413,25622,25636,3,370893718,28162715,927654881,14747789,4,4416,38413,25622,25636,1,304229095,14745742,4,4416,38413,25622,25636,5,205112781,81808848,300146276,398983205,227500970,57344520,6,5312,64017,128033,128037,384041,64042,6,104499600,72032604,286156257,216615973,80679334,245920234,57344079,6,5312,64017,128033,128037,384041,64042,7,5385472,1667413578,346290960,896195297,85429605,274095654,83358378,552960267,7,35136,256013,928016,480027,768033,1248036,768037,7,6324928,387071504,60324372,780347035,238201124,96821478,92421866,1028096143,7,529344,1088013,576036,2944037,128038,1440040,1440042,5,11598736,44413845,27665253,34351014,144923626,141313024,7,19904,288017,112028,656033,16037,320038,64042,3,177921889,23880549,5070826,4456448261,7,7569216,1536012,1920017,8896036,9792037,576040,12096042,7,74405136,458197076,55922966,1375439388,479208164,354900902,492730858,393220357,7,739776,128017,512020,576036,192037,192040,960042,3,85876615,537011099,80775713,4644864128,7,2977344,7168013,5440020,5568037,192038,8640040,4992042,7,156992704,555112845,360817937,143230166,813758108,167569508,179948262,847873088,7,1196992,2304017,896028,832033,128037,352038,512042,1,75471589,14746640,4,4416,38421,25622,25636,7,193864896,57687825,1553066075,127967972,143287398,19521832,541289322,14746699,4,4416,38421,25622,25636,6,555972371,210193316,20662181,49380520,121788009,107619946,635906179,7,918336,136016,1240021,1296028,96037,264038,384042,3,59957910,235470171,56212392,14745681,4,4416,38417,25622,25636,6,290002321,130423524,105486565,23893288,846941225,1788906,143360064,7,37056,352017,256033,32037,672039,96041,128042,6,1077439306,15952272,897037857,302048422,1748295719,79216426,116736071,7,30336,56016,200021,192028,24037,648039,96042,7,232832,23428880,48840214,4968540,4263521,1206246,132820650,552962058,7,35136,256013,928016,480027,768033,1248036,768037,7,65939712,192649424,1127915297,545633636,27195493,107896294,80766826,184320274,7,7872,224012,256017,160027,256028,416036,256037,5,314969927,375980369,5390436,22969896,875586345,65537043,7,15296,64016,384022,64028,64033,128038,128042,3,218112391,155649947,28324065,8708,1,92,1,33657700,162202626,7,101568,38413,192020,89622,320036,345638,115240,5,88093260,98840657,5810332,34533477,413081321,12564,1,97,1,94961764,184321109,7,7872,224012,256017,160027,256028,416036,256037,2,27638737,72846053,0,0,11,1810723881,574424166,10938774756,4565132629,1098000165,1293506854,2361735466,3061041513,1099491690,3771517353,503073320,1,304364224,12,533672682,6861726762,3277063272,824321381,1360217828,1497655076,4126070565,671209764,2432923944,6306031974,1753942442,890579626,1,518388801,13,1846920228,13259880,2597782884,1302951273,1065854683,2221796,8086292261,5381744744,3769837860,6313371942,2992318821,812161449,1924692650,1,600826560,14,691090773,794449258,4188165541,1625478890,11503273764,9366517541,40588015401,2740754218,35828582497,2011301990,13029300328,4253473060,3834906920,1650534760,2,82897217,491989952,16,7751410538,2371351633,16414704731,3865113704,2081551653,1375946469,27583547498,1580120356,616343845,1821915430,1899063592,457714021,722577766,3970304360,3543484969,1047947946,2,239497857,195098624,8,1586594920,2155542300,1852114725,2661472548,877910312,367683944,476653930,1577879978,2,863867905,783026176,13,3994145572,1480987685,1586914346,304182372,2123384149,634255462,71989352,5014784292,207362405,321300842,3154983337,4019284394,1054677674,1,147603265,7,331670884,1036584293,7474448106,2881440036,2207787304,167127398,1314486698,1,68927873,13,3315794765,1204761444,3721106277,484574054,1156809764,290252072,1644856741,3693373156,12599469797,17353656042,4809414948,594127208,1745001000,1,483103233,8,23757666011,5796722789,159856744,25602340,1938753893,7490476394,591673898,1545513642,2,76976705,202405952,8,120681553,13588866779,8433469544,5314267428,851507493,826628394,3659086182,708635177,1,58428416,11,2727199786,7675860068,1077278037,2897356516,12978038565,4391598184,3652155684,4238784805,28527017,2737269162,640551594,2,669588993,346752384,14,2272559974,2849190760,747160618,265975077,909329702,3210913124,3101423908,639641893,2327435558,1742530917,2452351336,420911466,1316948392,1295411626,1,449981376,17,679449681,12460852316,942568801,727676260,46642538,10359252769,6714193700,14611941162,961149032,3039770916,2708674853,12649457961,1714096426,295631205,5483624809,3018127913,2183535146,1,20089281,18,664408909,223769636,2571379798,8980886619,7118517340,1610568808,1962218779,520275233,2876732772,8086939044,2738689445,10856167146,15201368161,5566744678,4120442984,1647020326,1166326122,3930757546,1,265569472]
private theorem ok_10 : checkLeafNats true 21578 G_37 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,233790,2,149387000329429411079250,71721824099127272672271,19,230476,4,4416,38421,25622,25636,10496069,7,44352,1472016,3392028,960033,384037,1024038,768040,198,1,92,230425,4,4416,38413,25622,25636,16896049,7,629952,1664013,320020,3456023,3648033,576037,2880040,65675,6,3271,1940,6422,9057,676,9066,640081,6,47552,64011,64016,64023,64033,64037,230442,4,4416,38417,25622,25636,11520005,7,149824,1472016,1664022,2240028,3264033,512038,2048040,147,1,97,134,2,71,92,128034,2,11968,64015,16896098,7,1228608,832012,1792017,1920023,2496028,1728037,192040,128068,2,11968,64019,1920100,7,78272,64019,128021,384023,384028,64037,320040,230412,5,4416,115207,38421,25622,25636,5248035,7,49088,576017,384028,1792033,192037,512038,384040,128017,2,11968,64011,25712,2,2752,12823,22,1334558753,30624047585,8812090059,8541975255,2347844325,4421554977,3081118556,2311869477,1128412200,2850374753,880067878,3084617002,2753836518,5486634789,2353174312,1600391268,2187397222,1314842730,742750568,1450543527,1809406376,497293866,0,41,8194176,2,11968,64011,3,39959827,662465756,12686504,14746625,4,4416,38417,25622,25636,7,6314837387,994382924,489127312,132501526,40132956,428706856,1517734377,14747650,4,4416,38413,25622,25636,7,120203648,380470732,420517585,524084252,295452518,1966668775,228861992,122880131,7,78272,64019,128021,384023,384028,64037,320040,6,405237132,145209808,289923425,17078373,84566502,822490215,14745732,4,4416,38421,25622,25636,7,35140544,220298576,437825751,68580,143917478,1057816617,17805482,61442053,7,8256,64016,64021,96023,240028,432039,48040,7,7812224,169653137,344067868,166811553,28402086,30284712,537972329,122881029,7,78272,64019,128021,384023,384028,64037,320040,6,137160719,62043284,87251159,285441569,250724007,146234280,14745862,4,4416,38417,25622,25636,4,398016591,525785308,401427816,392309162,40960263,6,47552,64011,64016,64023,64033,64037,7,136767744,739048711,30175184,554357596,25426721,301818022,872071719,1597441032,7,114624,1568012,2432017,2592028,3552036,2112037,480042,7,31503879,2051985423,249403542,471457124,226651048,280611049,282842666,14747657,4,4416,38421,25622,25636,7,271945600,242038668,164514276,119822181,646445863,199819944,26181610,8527873090,7,16327872,6848017,2048020,22656036,960037,2112038,13248040,5,346032535,278677980,17895141,76493672,65765097,368640066,7,256064,384020,256023,896036,1728039,576040,576041,4,245083556,65295717,32769896,52935466,1081344514,7,629952,1664013,320020,3456023,3648033,576037,2880040,5,365599505,31321812,655093985,112302951,448806505,4915274,3,3008,25623,12836,6,28561548,401815951,302185116,25800933,5648680,24364394,4915336,3,3008,25623,12836,7,304727755,23660048,727602195,372232535,419402081,267347047,199848,204800522,7,87232,704011,64016,704023,64033,384037,320040,2,38204764,205671208,1081344259,7,1228608,832012,1792017,1920023,2496028,1728037,192040,7,113612096,647561223,94913869,51008913,596528988,209318182,655415911,14749963,4,4416,38413,25622,25636,5,551138695,134632461,77418596,339434856,100402154,14745868,4,4416,38413,25622,25636,4,100690512,94176348,443834465,122517866,14747789,4,4416,38413,25622,25636,2,1111808587,137074024,14745742,4,4416,38413,25622,25636,4,126662541,6990288,680229143,178944741,1647112,7,1937,7767,3228,4577,1317,1255,5225,6,141118475,696762131,134847383,48307932,120050021,248231079,1646671,7,1937,7767,3228,4577,1317,1255,5225,7,127419471,124176919,1407398044,16442916,397298534,1536050663,208227304,1064960267,7,85696,576013,1728016,1728033,2368036,1408037,320042,7,27146304,358161104,164227415,38619740,15924838,64378152,12311465,204800143,7,87232,704011,64016,704023,64033,384037,320040,3,232615955,270239319,59047717,335873024,7,49088,576017,384028,1792033,192037,512038,384040,1,35800165,1638661,2,2752,12823,7,92694272,7231949,73712847,48136407,34082596,54723814,72886376,15364357,6,27072,8017,8020,48023,96039,24040,5,24628743,26795277,500169633,59435048,7756522,1081344128,7,629952,1664013,320020,3456023,3648033,576037,2880040,7,198417344,529811335,605350671,449211859,486990241,214702182,385666279,8193088,2,11968,64015,3,45606049,53030949,69256359,14746640,4,4416,38421,25622,25636,7,201093504,232506893,279722511,30686550,77500004,61342120,21823594,14746699,4,4416,38421,25622,25636,5,97222549,52082972,134578216,357567081,4002282,14749969,4,4416,38417,25622,25636,5,179500815,679603927,25513884,1157375073,2136919849,81920064,7,11456,192017,128023,128028,192033,576039,64040,6,78784000,429518049,291824804,278741990,1637821351,321976426,61440071,7,8256,64016,64021,96023,240028,432039,48040,7,20973632,3217873,209047379,37291428,170185702,866556903,25276968,10243,1,92,3,22843036,41769768,27868330,8194179,2,11968,64019,4,49973703,97543446,146903593,59016042,8708,1,92,2,139709717,79362345,1064962058,7,85696,576013,1728016,1728033,2368036,1408037,320042,7,61253376,127928461,305152161,241819236,204427237,33484134,782422183,4202770,6,3271,1940,6422,9057,676,9066,4,139920164,19236837,500144809,123461546,0,0,14,2659078952,200426469,1424319592,3228169557,35750241769,2273777445,3627763496,7124170849,2096642405,921155944,6313150825,1085372968,2033637930,24644266,1,40953280,10,2629850212,1067443304,1773401445,1023268968,4852934952,4847073577,1839831338,10760084009,49663732329,17324800618,2,53254080,1045467009,13,3417715684,2354123882,3530999013,1094346024,32145049052,12479440357,7330371365,14457308969,11363870817,4365289833,5773543912,32707050089,32410282,1,743579009,12,567329253,21579420385,1730466536,10760504161,12287477212,1914828266,6270273321,11805911137,4861368424,822761832,23777319529,2033240682,0,16,4532199905,5467460301,3696862029,899462053,11701773284,7750054890,559182953,3553576042,3076814952,2032806181,3466942760,81844584,456653162,1603193386,19239713385,805395114,1,1393741505,6,2836558952,723699809,1398319396,267327845,120134122,218147368,2,590656896,544761281,15,3374265057,1173762908,4220023836,68052005,27054544083,5104289125,2881045980,6238766565,2645145384,7824451681,10036381800,21397424425,5985597738,2198288936,12051802665,1,233170880,11,2904782167,386659685,2401224164,9280804328,1083180522,10761578593,5030410344,1196792100,371546472,1505192488,4963068521,2,80143744,13642305,16,2111824717,331826020,5341328353,10401616872,532460580,554468394,8739411365,14798124513,5316179434,1032910629,1218840680,981076260,2713966890,1152665960,2861464042,1778129448,2,217254464,232526913,9,1788289893,6018217171,13087905889,9301526632,3853764900,3135363369,175962410,2449934695,110574250,1,42393216,6,1619686500,13583304168,8791230568,64190762,1165867370,6916528681,2,168848384,969533569,10,3939845220,1079104618,2680992979,282563882,5764503658,2045114660,1951344938,174938664,6928108073,8947436138,2,509881088,214270721,12,2815668944,1968808805,6213440360,153265189,1290230052,1860143397,168147240,2375325994,1856428389,2798664040,3127429672,883698281,2,6243776,260871553,18,252453738,17820763100,1042146280,6352131049,14337322,17171375580,931927525,5359748897,730285864,319985768,2090346788,4814027045,1485764906,953100645,8042994154,28826152,781109802,34131421801,0,21,698912808,148000810,9847697871,8964268497,854876645,660976104,1210110817,2789028714,6359991272,142685270,2289763420,16040080673,3182019882,7693015140,16498595944,5338941736,3094972714,479140202,746228138,11923442217,1921198634,1,336000769]
private theorem ok_11 : checkLeafNats true 21578 G_38 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,438307,4,115145585737272370560367,1820846962751521958916,109970572641297312666758,93856174141695017393260,21,281669,7,4928,25616,12821,76828,12837,25640,102441,230476,4,4416,38421,25622,25636,3648098,7,258624,256012,256017,288028,480031,384037,96040,1408035,7,27456,192017,128028,256033,64037,128040,512041,139,1,91,198,1,92,230442,4,4416,38417,25622,25636,134,2,71,92,288025,5,192,48016,48020,32022,32036,2816005,7,57792,320016,384022,576028,576033,512040,512041,230412,5,4416,115207,38421,25622,25636,16896017,7,1305792,2432016,1600020,1152023,4032033,192037,960040,16896081,7,1200576,2176016,320020,1920023,2496033,1728037,192040,128068,2,11968,64019,1536084,7,5952,128016,128021,288028,192031,672039,96040,1536113,7,30912,128016,64020,384023,192033,192037,192040,242,1,95,2816003,7,178112,192017,512022,320028,576033,128037,768041,384100,6,13504,89619,25621,76831,12837,64040,9728034,7,854592,1344017,832028,768031,1088033,128037,640040,16896049,7,445248,1664016,1984020,3456023,3648033,576037,2880040,23,3689414697,26437419489,8733315556,5452460841,763376679,18232529961,9118127201,10571015527,2279523745,764179927,8049010140,30437877225,25767495393,6696310556,28365559591,13566474025,10273249384,221235496,19284986215,244033896,3941353833,40621820391,2500303401,2,45339968,130268609,37,14746624,4,4416,38417,25622,25636,7,201016832,94566736,142698972,55980901,3545348967,495256616,2706427433,622593089,7,854592,1344017,832028,768031,1088033,128037,640040,7,31668288,537460944,318551508,793856604,105531045,202302184,883505257,18432258,5,192,48016,48020,32022,32036,7,120755648,75543825,32131223,355568988,77303140,470981863,237212328,14746627,4,4416,38421,25622,25636,7,108736512,6654668,305484497,223483862,176384100,630044263,69887016,24577028,6,13504,89619,25621,76831,12837,64040,7,19059776,589334983,295618449,52047894,335570460,297631268,12198184,18434053,5,192,48016,48020,32022,32036,7,294475648,200852497,238278870,231922908,522377185,194640040,492034281,8192065,7,1088,16017,8028,16031,16033,56039,8040,7,185488832,1248442703,230792662,494683684,45288037,588228135,181453417,18023430,7,4928,25616,12821,76828,12837,25640,102441,5,756426899,165451221,39179287,1221351271,83345128,110594055,7,1344,236816,51220,96027,153633,249636,153637,7,9334272,627666638,29717591,333460772,720762727,172772648,490796265,1081344262,7,1200576,2176016,320020,1920023,2496033,1728037,192040,7,164814592,49858129,309988374,449770588,176082596,235237352,697421673,233472264,7,258624,256012,256017,288028,480031,384037,96040,7,74760576,54561937,37708636,193410783,590979745,215376424,8641833,1638660,2,2752,12823,7,106719872,39156753,512178652,1276005,1073663271,191181416,893987881,184321033,7,7872,224012,256017,160027,256028,416036,256037,5,243422087,458519377,293851291,14976732,457600036,98304138,7,30912,128016,64020,384023,192033,192037,192040,5,650333907,20243093,437298583,260845479,22547752,14749963,4,4416,38417,25622,25636,3,602104209,615510108,1517423591,14745868,4,4416,38417,25622,25636,4,168579847,133090084,69059880,659220137,14746701,4,4416,38417,25622,25636,3,144271057,790078684,44691301,14745678,4,4416,38417,25622,25636,2,122704023,607243940,14745743,5,4416,115207,38421,25622,25636,1,51029703,14747787,4,4416,38421,25622,25636,7,112403392,313040012,822713550,306054039,356731868,167293735,2055080,14745680,5,4416,115207,38421,25622,25636,5,15961935,59342039,15577436,94746791,88621288,4915473,3,3008,25623,12836,6,78150092,93165269,93600092,156883876,29144229,32004713,4915337,3,3008,25623,12836,6,792064211,148118359,165715484,1023525863,216643304,879701929,61440128,7,42688,32017,32020,32023,160036,384039,96040,3,95054871,366076129,43576805,4694017093,7,8999232,3392017,896020,2112027,12288036,1344037,8832040,6,23916687,61903121,397415644,8025701,189633000,363559401,4915271,3,3008,25623,12836,6,166186572,154572247,300383708,79142756,482598759,11421480,98304519,7,30912,128016,64020,384023,192033,192037,192040,5,51631180,640922575,301668951,175094876,54159845,1081344517,7,445248,1664016,1984020,3456023,3648033,576037,2880040,4,159716945,121669911,78738020,618908903,1081344129,7,445248,1664016,1984020,3456023,3648033,576037,2880040,7,78276352,49753425,29619996,591937377,32924773,65864615,106431848,8194184,2,11968,64019,3,81141969,117217185,293517991,24576136,6,13504,89619,25621,76831,12837,64040,7,62108928,45864528,321495062,284748380,34028577,115146533,118491368,18432146,5,192,48016,48020,32022,32036,4,267278544,326222692,272057383,1364432361,18434189,5,192,48016,48020,32022,32036,1,352335639,8713,1,95,6,315604883,304243415,838555804,1401362983,116766184,1009548649,110592275,7,1344,236816,51220,96027,153633,249636,153637,6,659770503,57032784,117823012,1612680871,20254440,1614189929,98304070,7,5952,128016,128021,288028,192031,672039,96040,6,275771527,38469846,162895580,537475617,836471975,674196841,14745748,4,4416,38421,25622,25636,2,946407,621940841,0,0,14,23111225825,25197654505,21475136615,1345815657,13737444580,2371081564,2279388517,2112546536,32953190121,34538813225,55629756519,20980508967,3943369000,1910901033,1,227075328,10,2705687633,154105321,4638824168,5404817188,2458953512,54673192745,31167780967,424016168,90526390761,40860396137,3,261407298,281586433,307587587,15,2118738385,712107112,4624786788,95253861,3383948772,7958717925,10697758492,2546997029,2467960929,8063785063,1067870500,27580712,5319448873,4761209191,58444384873,1,58858563,12,2699862497,17029206505,5721666657,1931298536,27100223273,34311927911,2888456296,2245822756,2774436136,19783354855,107758041577,107949218409,3,52821504,93558465,56330499,19,15851147748,11898597863,20647302185,602686545,20390241371,711828580,499922204,2879440225,6685046249,308434660,30440072993,10534332196,59946768167,3089361000,5818837289,1716451689,137705257447,272864401897,74843175529,3,406950338,74272001,370767299,10,5795726812,3944703461,7278098204,1429325605,3503372580,24287942951,15773124905,153753957,95062735337,28823198313,2,218179073,246823875,14,4383072745,96011364,2884171093,13481239900,26801141207,2693977564,17205298661,10312742692,85972973353,789567592,7111883044,1757141481,7191546409,53100874345,2,167896642,54161411,9,1918465365,1100035433,6298764764,480257829,6636972135,1300207908,3171572008,3511732777,39902005865,2,7206402,180378177,19,14953755084,2286752207,6345179621,17714692584,18681283049,24746984545,8880743529,5407647201,9975166692,45889795815,891975400,6304839401,24737118308,71853242471,9986881640,97508051049,7532808484,15387031849,51531745897,1,797713921,7,244651044,592614756,643041384,544696612,21030086953,12026763623,26622020201,2,509368896,152341953,5,1774339556,1762830440,2517719332,19317754153,11929663977,3,190326722,366789761,61692931,10,4185539684,4634654180,2294138980,346376296,3106400548,30777125159,28177951017,83272092137,5909338665,64631319145,2,138621314,194547457,15,8733958609,1969304033,2903864425,1441920343,704116068,24687154535,4426970596,13523953129,10480617255,13525071977,4962281764,977086760,48201869799,104896264681,63971301993,1,115934275,17,1746555369,4042118225,4368991323,8074830940,530961764,1266980199,4425111004,2651751908,5844825573,3179308776,2477549348,51353716519,43451041897,1047132452,16591739175,11255372135,20691405417,2,50411650,396409667,20,15055065548,4822946257,44171440603,3335148004,3674837477,37597172199,3979236433,10010932315,1817249060,15593645353,26426328796,1733056232,6091270241,21479647335,27374688361,3839445284,3789117735,24077359401,66404915689,39634401897,1,116188672]
private theorem ok_12 : checkLeafNats true 21578 G_36 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,255809,2,114315293390494119281684,128881744745821903328380,23,512069,5,1216,64008,64016,128028,64038,230476,4,4416,38421,25622,25636,147,1,97,230425,4,4416,38413,25622,25636,198,1,92,139,1,91,768100,6,10688,192007,128008,128021,192023,192024,230442,4,4416,38417,25622,25636,384084,4,1984,64008,64021,192039,59013,7,25863,11336,6480,1237,3670,9308,6502,66624089,7,572352,4160013,4832016,8544036,4032037,2208038,4320040,384034,3,32704,64008,64017,230449,7,4928,76807,32008,19213,6420,76823,19238,384017,3,32704,64008,64013,512035,5,2624,64008,64017,128033,64038,8064081,7,576832,832008,512013,640016,576023,768037,192040,134,2,71,92,230412,5,4416,115207,38421,25622,25636,1612898,7,109376,166408,166412,140817,115223,153637,38440,384050,4,1984,64008,64017,192039,25648,3,2752,12807,12823,25712,2,2752,12823,7488104,6,746432,672012,1216023,1376036,288037,576038,22,12400333255,589677012,15084868059,5873938920,6062428687,7475085857,1093796513,6284997327,5915190231,3831423964,398177253,1406428257,5204469019,5592225244,3543250401,143619558,1734264551,6141446244,836929638,264943720,2471143847,665111080,1,116211584,49,14746624,4,4416,38417,25622,25636,7,206561152,128375047,762704712,60466133,632253144,314021222,2420740135,14745729,7,4928,76807,32008,19213,6420,76823,19238,7,196615808,535860872,255602577,216025686,37898534,126031015,88662760,14747650,4,4416,38421,25622,25636,6,181101184,664521226,127642321,87761686,108366040,846587751,10243,1,92,4,314921159,277526543,107115411,109112663,14747652,4,4416,38413,25622,25636,7,73226432,914048968,194343754,240890001,370185366,1203849624,1973691239,49153029,6,10688,192007,128008,128021,192023,192024,7,98885383,136415055,339668,86223515,95428516,41789094,321576487,14745734,4,4416,38413,25622,25636,6,172786509,81052048,242971799,78928996,119227685,58069350,24578053,4,1984,64008,64021,192039,6,82679431,3930253,38589396,43381092,92117863,6465576,516096263,7,576832,832008,512013,640016,576023,768037,192040,7,124807552,135008648,125456147,309233430,86927128,46046886,211294311,10241,1,97,5,31859852,1017109,234049046,93190108,45440934,10248,1,91,3,181493653,21437540,109004262,2347009033,7,119232,4064012,2816017,2208027,4512036,3072037,768040,7,9425856,18568458,133199697,165051990,227099428,4251110,10977128,24576266,3,32704,64008,64017,1,38097108,24580355,3,32704,64008,64017,5,65640455,72733067,17564304,148068819,2066662,24576512,4,1984,64008,64017,192039,4,250226187,204192215,60769383,17128296,4915337,3,3008,25623,12836,5,886809803,759033875,339421015,4858149,25209064,24576065,4,1984,64008,64017,192039,7,111778176,579064331,210968913,419315094,103780836,82272934,121076008,14746699,4,4416,38421,25622,25636,4,570421575,648684055,20852260,110577830,14745740,4,4416,38421,25622,25636,6,161137671,15270864,290656405,55875492,491420135,63722536,14747789,4,4416,38421,25622,25636,1,113588836,14746638,4,4416,38421,25622,25636,7,173838528,306990919,579726536,343481742,369692892,213045796,38111526,1970434,5,3392,7687,2583,7704,5156,1,12334052,1967172,5,3392,7687,2583,7704,5156,3,30024268,13944151,82144796,14745672,4,4416,38417,25622,25636,6,87551372,654228047,68542545,112006999,95137436,117199463,14749965,4,4416,38417,25622,25636,6,387233735,54392529,511977628,240875684,1048587175,43038632,14745871,4,4416,38417,25622,25636,3,11111623,99803355,70975585,2347008269,7,119232,4064012,2816017,2208027,4512036,3072037,768040,5,83526535,11096844,474386961,83027804,2443492,4915280,3,3008,25623,12836,7,33034880,94510796,50038801,211839127,269288920,28138660,122010087,1642757,3,2752,12807,12823,6,201469831,32612235,91749583,45955604,233133281,10330790,1638661,2,2752,12823,7,57027200,440818120,21332748,16290256,240781272,2021669,221766247,3719249,7,4616,6289,20503,5980,1697,4327,4328,7,807109704,269617738,397033294,19613973,231503831,91485720,224658471,49152131,6,10688,192007,128008,128021,192023,192024,7,35274496,486016327,340500296,214844300,105505424,32633446,96440488,4259985,6,1344,7688,5133,23063,2597,5158,5,573070216,131126355,45551511,2454309,45570022,14745874,4,4416,38413,25622,25636,6,234814983,39048785,201888726,83361884,35071844,263036712,103219459,7,109376,166408,166412,140817,115223,153637,38440,7,120042816,40423816,62964172,4227024,239552662,183709863,15694824,24576071,4,1984,64008,64021,192039,7,65748096,272794567,131271816,141267664,90445208,2360422,123130919,14746116,7,4928,76807,32008,19213,6420,76823,19238,5,6720776,360166671,121458199,97883612,28801638,3719689,7,4616,6289,20503,5980,1697,4327,4328,5,45843208,299005451,456159891,9805847,42373989,24577089,3,32704,64008,64017,4,53691920,79679955,31857628,27818728,14749963,4,4416,38413,25622,25636,6,1702512455,212908432,1097205527,69243556,355939046,113361319,32769031,5,1216,64008,64016,128028,64038,6,461754119,115507592,205842251,144492435,222855703,338535,14745683,4,4416,38421,25622,25636,1,350805781,4263938064,7,572352,4160013,4832016,8544036,4032037,2208038,4320040,7,716529419,244275664,329418006,408192292,77873062,473514151,99879080,4263936267,7,572352,4160013,4832016,8544036,4032037,2208038,4320040,6,293082056,34436048,192636566,12068124,39147041,180458343,12564,1,91,1,48638308,8469,1,91,1,136089700,8710,1,97,2,48188757,20400936,8470,1,97,1,20427112,4260368,6,1344,7688,5133,23063,2597,5158,4,98450120,393416719,93762835,266305367,0,0,15,1208488614,1746097192,2305430760,5828822357,1331365221,339436902,1041851814,8260244951,10937636324,1646766372,2464049445,1141532966,327555494,3218029032,731712040,1,255742401,8,3131499302,902075494,12610102504,11396138455,2567636452,2432017893,925014310,2301217192,2,205870209,618000960,17,796185356,1783272220,1776755560,4747375567,4880208860,18366792919,248280293,348829029,13218121175,1906005468,2874566117,5525362152,17419896604,1195484966,2193582372,1549003111,88988200,1,102868929,5,24085689057,1998710101,286029288,770877734,415127975,2,37859137,464854528,14,22516978123,13261119951,6339629537,2852094438,1079546703,5085754199,8656233428,35465552859,872359014,1889699297,5686974172,3638466278,4187305764,3378174376,2,75296385,357164672,6,1952928589,5706478436,13337640,8859362775,276231652,1631238438,1,376399873,13,1393001500,452944996,18370512083,4986053862,633054568,11611616727,525710820,1659643365,1593267686,328886054,4605749540,142027045,2311801128,2,336548545,119706112,5,19026985935,8795210963,1447195989,1203452196,151845287,2,39341121,244308928,16,12871279051,15260574163,12733235671,2009244134,2472088397,1947611995,1871831908,666792806,72205845455,5981963291,1638307291,297429284,1433692454,127584552,1806821799,86399528,2,167833025,87134656,8,247460708,3270825431,7485519332,641402344,1397692708,1293687078,201284006,1055586856,1,275080001,5,1129198436,2797229007,1730409574,554247910,1555401128,1,335096896,4,3559646029,5836673892,56523046,316095016,1,301975936,13,267473704,1210454884,13396300764,1145607270,513893670,9869338071,1393477093,1885062630,200164904,875857692,630286628,1251404070,45328742,2,2485057,260175296,14,2899358166,1849590235,683364828,422224358,2069762831,5055939351,10307228623,16359052252,5695047127,409269732,1868195304,478230820,852781349,1843386664,1,171057856,14,4575203784,1735446987,1559237089,4730003942,5822145243,20815856591,584156124,14285554657,1669006632,5606438630,3544766561,29464868,60524838,1069345190,0]
private theorem ok_13 : checkLeafNats true 21578 G_34 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,191051,9,140565080325636875201665,25034069602974400026202,115623361344717919818824,92160819505411954420767,15100130807724081366133,82907020750319912565940,98859812886438972202010,84522591063302156008639,44909472321906012915035,25,384042,3,3904,128009,64017,197,1,90,198,1,92,384025,3,3904,128009,64013,224163,7,30420,45592,20954,17115,3810,24739,28516,384076,3,3904,128009,64021,139,1,91,2016050,7,39488,432007,144017,96020,544023,112036,144037,38498,4,2624,6423,19235,6436,38481,4,2624,6423,19234,6436,2048003,6,133184,64020,640027,192034,192035,384036,288005,6,2688,72007,48016,40022,72024,32036,8064006,7,48192,1728007,576012,384021,1408022,896036,576037,1152068,4,109376,192021,64023,64036,2304100,6,54592,576007,384021,704023,576024,128036,1152034,4,109376,192017,64023,64036,384012,4,3904,192007,128009,64021,1152017,4,109376,192013,64023,64036,384009,6,25152,96009,32013,32016,96024,96027,147,1,97,537610,6,34624,128009,25612,12817,153627,38437,2304049,6,54592,576007,384013,704023,576024,128036,2016084,7,24512,432007,192016,240021,544023,112036,144037,128056,4,1856,64007,64009,64023,217,1,98,22,2414149659,1755668516,26254176731,8019571172,202412836,836731725,2139149140,5271462744,63571025,930550884,890299493,747467931,667653396,15512855,3178640856,1419560411,6995355108,7797872155,327243297,167646756,2102716133,188209444,2,19552832,216572353,52,2457856,4,2624,6423,19234,6436,7,178974336,280118151,90789897,52148172,82688016,43769431,106934808,24577025,3,3904,128009,64017,7,118497920,1232405959,530522381,519359824,900696919,445576856,291644388,24578050,3,3904,128009,64013,6,256246400,276864327,72227596,396739537,348206679,87109285,2457859,4,2624,6423,19235,6436,7,146725568,94052487,178867913,111737548,53381520,35773783,31736805,24577028,3,3904,128009,64021,7,176331968,62960905,253630992,114161300,129820566,39659672,75936994,129024069,7,39488,432007,144017,96020,544023,112036,144037,7,143135168,208338957,116122257,368761179,242976738,219242340,32083173,147457030,6,54592,576007,384021,704023,576024,128036,7,42309127,422554377,12799185,25877906,16362260,311038679,15460197,147456133,6,54592,576007,384013,704023,576024,128036,7,183141760,189184077,159800017,17056731,238624035,151441316,90040805,24576071,3,3904,128009,64021,7,13256576,221343177,159805388,187913232,82974871,94970264,259679843,24576264,3,3904,128009,64013,5,37977165,93349847,88394082,159202404,5667045,24576265,3,3904,128009,64017,6,28664903,195112841,24864077,40539922,348143704,171547547,8192266,3,1856,64009,64023,5,59848661,106260759,28618524,9679650,164901,8192139,3,1856,64009,64023,7,19598720,59949383,108959821,225169488,460139799,97115556,68774309,1638662,2,2752,12823,7,57755648,292513095,103694604,127447568,237298519,61872920,125275556,1642758,3,2752,12807,12823,5,47647367,181800788,41701720,235389787,62424100,8192076,3,1856,64009,64023,7,26856512,231983564,48377300,310625623,153422872,95548323,126972068,147456514,6,54592,576007,384013,704023,576024,128036,3,46637905,1751896,136967460,958988,7,717,1108,5975,2136,3290,2146,612,4,185181255,95116561,637645975,157593188,73730179,4,109376,192021,64023,64036,2,126093319,14472165,129024513,7,39488,432007,144017,96020,544023,112036,144037,3,80272077,3959703,100567204,73729088,4,109376,192021,64023,64036,3,381429639,237003342,168001124,24577101,3,3904,128009,64017,5,107644044,112114903,644657379,224938340,24156965,24576142,3,3904,128009,64013,4,26625293,134865808,534952290,107004260,24578189,3,3904,128009,64013,2,63205399,11125924,73730181,4,109376,192013,64023,64036,5,40766732,59137301,208736152,240865371,30424868,24580367,3,3904,128009,64013,5,1050887239,312383245,49976912,554396951,791727192,589824523,7,41152,192020,3200023,576033,2304035,896036,576037,3,41072781,510800471,173560804,589824080,7,41152,192020,3200023,576033,2304035,896036,576037,7,54726016,91433232,139872725,37463254,9942744,158893283,188154212,24578193,3,3904,128009,64021,6,37017536,487673159,225881100,146070096,425127383,13331685,147456131,6,54592,576007,384021,704023,576024,128036,6,39995840,130500172,87342288,10005782,97375268,31202021,589824274,7,41152,192020,3200023,576033,2304035,896036,576037,3,199315095,82181092,2409957,24580369,3,3904,128009,64017,6,832463303,127081673,30009418,37816273,584164375,341687205,73732352,4,109376,192013,64023,64036,4,11091349,323798,125236772,4267045,73735174,5,109376,576007,192021,64023,64036,2,150615367,7303441,73729093,4,109376,192017,64023,64036,3,66837013,5441179,60462044,10252,1,98,4,134701133,233558862,125851106,8351205,24578067,3,3904,128009,64021,3,124363008,311826247,79306340,8463,1,98,5,214687881,141521741,704812302,129195483,18001381,129024064,7,24512,432007,192016,240021,544023,112036,144037,7,504896,26157063,178947721,19772816,114282901,205316823,2816869,958608,7,717,1108,5975,2136,3290,2146,612,7,2896320,103695376,68776085,114670166,80855512,141941978,149416164,958740,7,717,1108,5975,2136,3290,2146,612,3,34401485,153994327,110500708,8192066,4,1856,64007,64009,64023,4,21597457,29865362,8701844,99979288,129026054,7,24512,432007,192016,240021,544023,112036,144037,5,470795209,131444113,29318546,254744151,20843237,24576149,3,3904,128009,64021,5,9554569,25546572,13263889,108380887,8132645,9227,1,99,4,695524681,423133642,361374417,25985829,8465,1,99,3,149012241,178358872,204375387,10262,1,91,3,123323541,2231832,48966619,10243,1,92,4,194495239,72148625,434779,195462436,24577026,4,3904,128009,64013,192024,4,54724556,38757911,16248164,6426789,8279,1,92,1,10290533,73732355,4,109376,192017,64023,64036,6,75243591,74278605,164622990,30056982,152594008,124392100,73728280,4,109376,192017,64023,64036,2,3304788,25320612,0,0,11,9651294683,6659826715,5880378709,1138742619,7814260183,16450475544,9044485659,132286180,22490794147,2021308581,1120815397,2,73255490,255983555,7,10675450724,462410840,2032166360,3751351832,1482262244,182692132,999405861,4,23834436,96136704,168956547,926181441,7,570106980,3178509595,688969045,4505998821,275044059,3165550885,15604069,7,116048834,83624773,93004422,160287492,16629376,52762819,421327041,6,410702683,814261092,4102739285,710112728,7146616283,725059300,4,63944198,426407492,8102080,297399747,11,955986532,4895433499,7217288023,15397119140,14370325979,13759039003,4593018405,5195437796,2889271013,1067677860,680634661,4,347468422,138250884,143228544,394515203,6,2745971800,472192472,4128212504,8714192420,9402861284,57956644,3,408369796,79246016,200591491,6,1226957656,663196516,1352721749,14760961496,1026643493,1170073317,4,139912322,177159238,80685952,533537921,5,3023967573,882243035,117278180,1125271064,1130411556,3,317624324,82842496,87796609,15,7685419480,5192602075,5470831074,2553693019,8970175515,12249175127,473949284,847521060,12058944987,171709925,2106631717,946939620,752023269,511514853,1363208485,3,247994756,183237888,251790595,6,3738879063,1664566613,41020257751,2699208152,229180965,93018405,3,21421895,78292613,279863238,3,5303002651,3604842021,1608857307,2,84710786,125237248,5,4804719451,2603926884,788805083,3290072613,2772309733,3,108025666,60401540,166451968,5,5841433432,6478586788,2520884695,1060152792,2320741858,5,46434882,144671750,243381764,50473216,20145539,10,3942187685,709038884,543404837,38077525,555148388,13884478947,176358946,618997285,1632880357,1731041572,2,241592004,217579649,14,4063781339,1142534628,1176163160,1444418404,1109591124,423044197,5461861531,605545748,4641142052,14466123227,615872036,1024509669,519612708,377190757,6,3023362,138401158,91854340,4514112,25519816,163814913]
private theorem ok_14 : checkLeafNats true 21578 G_39 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,393901,2,137285615140797845832804,116733966264838503056456,23,80076,4,1088,16021,16034,8040,10752069,7,149184,224016,1280021,672027,1632034,1632036,768037,198,1,92,7168035,7,85824,320017,704020,448027,1088035,1088036,512037,960042,5,20928,32017,32020,192035,96040,5376098,7,338496,64012,64021,1344031,1920035,576036,192037,139,1,91,448006,7,5056,16016,160028,48033,48036,16038,64040,1920025,5,28992,256013,64016,384034,192040,69888005,7,2136768,11776016,64021,384027,14592036,4992037,10176040,1034,3,64,539,551,1152017,4,109376,192013,64023,64036,2304050,6,23232,256017,64020,576031,384033,192038,1152034,4,109376,192017,64023,64036,49920004,7,5537088,2048016,4160021,6528036,384037,2688038,5184040,147,1,97,24960012,7,793536,3376016,2080021,816036,48037,336038,5328040,2688081,7,155712,64013,160016,672031,960034,288036,96037,4480009,7,382272,96013,224016,960027,704034,320037,352040,7296049,7,266816,320013,896020,1600023,448036,576037,384038,7296100,7,266816,896012,320021,1600023,448036,576037,384038,217,1,98,25712,2,2752,12823,24,4340477979,340258852,465645605,7122227995,244851492,1840128845,1216762725,533013352,3463963675,2892526679,638817556,3277526305,926848293,995878372,2184824549,2194335462,6980196072,4543182820,10426656872,7637825700,2410871076,830224677,289843557,915106150,1,44325504,48,147456064,6,23232,256017,64020,576031,384033,192038,7,156640384,268959131,289826401,307000034,274150883,67376292,5996837,61441025,5,20928,32017,32020,192035,96040,7,362499264,124715725,541077399,1034958242,370226852,26510501,7097830,122882050,5,28992,256013,64016,384034,192040,7,298579712,128277325,401948625,479064279,247536292,96016485,149260902,5121027,4,1088,16021,16034,8040,6,117652352,107907276,144179856,28082658,159627109,814092199,688129028,7,149184,224016,1280021,672027,1632034,1632036,768037,2,8892045,1891236,122880261,5,28992,256013,64016,384034,192040,5,43884753,611416668,86462115,73237607,213048360,466945030,7,266816,896012,320021,1600023,448036,576037,384038,6,16000081,83176980,3810651,22464100,5921445,102281896,458753024,7,85824,320017,704020,448027,1088035,1088036,512037,5,4938709,162673627,237025372,212132066,19535780,10247,1,98,5,694537614,56585371,414506786,13366117,241872616,147458054,6,19008,256016,64021,384028,576031,192038,6,21059281,98660187,59101539,93225828,99365,79145192,344064264,7,338496,64012,64021,1344031,1920035,576036,192037,7,174305216,178335884,68100759,65323236,12079333,36823846,23842984,7537730,7,13248,24343,13474,13475,8997,3878,19880,6,45395596,66068497,189969123,14585956,220325,16666792,18841737,7,4416,92823,78434,78435,3237,22438,17640,7,26643840,4311437,336188686,422951127,269574050,272279652,88141927,73732356,4,109376,192013,64023,64036,5,35211025,476113687,143969508,65942821,188887912,147456266,7,23872,192013,96016,320023,864031,32036,288037,2,173591063,39700708,466944514,7,266816,320013,896020,1600023,448036,576037,384038,4,337864401,193272803,18953060,20121509,147456519,7,23872,192013,96016,320023,864031,32036,288037,2,536060055,189851044,172032260,7,155712,64013,160016,672031,960034,288036,96037,7,176493760,18301261,355223952,146943643,103472484,20414309,206836200,5122187,4,1088,16021,16034,8040,4,141132352,111810254,308730403,47220776,5120076,4,1088,16021,16034,8040,3,101534997,11193637,93951592,5121101,4,1088,16021,16034,8040,4,251288279,13749922,24200355,94670376,9294,1,99,3,57066396,51925543,165038568,8459,1,99,5,197486609,242797271,119937503,99677283,305386536,7541007,7,13248,24343,13474,13475,8997,3878,19880,2,7876261,9726376,8713,1,95,6,65373901,37309392,571495703,167546402,211796132,17796261,147456144,7,23872,192013,96016,320023,864031,32036,288037,4,9859735,111214756,40384549,57622438,2801668358,7,4954304,2112017,3648020,12544023,448036,576037,4032038,5,73932049,37339092,165316439,132031323,179493608,466944128,7,266816,320013,896020,1600023,448036,576037,384038,6,246477312,105590993,248888604,62663327,131819812,57524133,61440273,5,20928,32017,32020,192035,96040,6,513488215,712140513,331690660,165854566,737701863,320561192,18841671,7,4416,92823,78434,78435,3237,22438,17640,7,43377280,77981518,326960407,90577762,19011363,211854628,153388647,73730176,4,109376,192013,64023,64036,3,196808731,53226396,119276900,8466,1,95,3,4642903,86970148,99861415,466944136,7,266816,896012,320021,1600023,448036,576037,384038,7,11344384,171126096,178004059,256336668,175570527,15108772,23048805,73730184,4,109376,192021,64023,64036,5,71346581,7941788,169413412,10010021,174018152,5120147,4,1088,16021,16034,8040,4,76103053,3652900,19730981,15146406,9225,1,99,1,51863332,122880148,5,28992,256013,64016,384034,192040,5,481209805,165526864,488818519,54418978,107295141,10240,1,97,4,189755733,112482331,7071398,49263720,5122063,4,1088,16021,16034,8040,6,99111040,266736844,301672526,130142167,39263269,66880806,8272,1,95,7,27515968,176032014,69542997,183313751,207156004,33586853,71907110,1638662,2,2752,12823,7,100002304,58178188,92473111,649384866,377949156,24542693,156250662,3194882197,7,5537088,2048016,4160021,6528036,384037,2688038,5184040,3,121197025,5992166,102432424,122884365,5,28992,256013,64016,384034,192040,6,505542413,132280212,334271959,161007716,236677605,128371686,147456068,6,19008,256016,64021,384028,576031,192038,6,1934976,98340432,388434395,250160156,22848033,30724326,73728277,4,109376,192017,64023,64036,2,211872845,47982757,8461,1,98,4,16189582,111784469,24240550,74185384,73729092,4,109376,192021,64023,64036,3,24822177,123661284,22192550,8470,1,91,2,254528475,429131363,0,0,13,526349093,1629594971,15250408919,10358343138,13686298083,2702956325,2198743203,3703732451,319748325,1246431524,626075941,196262245,1973131624,1,123044544,10,4069950308,3709125736,1849787746,6144718295,836429279,2370270691,100615910,1736362086,4753765,3318848040,2,54754688,618795521,16,264774997,1932674405,2701596123,2295776737,18122249699,5018281447,431343332,1565832933,4758963944,12313851676,148830305,1379186788,14120675559,2156759332,2109229416,266488360,2,155373376,135404737,12,3503776612,78701413,1119704353,4616709461,2994583009,3326449127,2757600998,9096321124,2088196264,2460674340,802928933,252455270,2,75225856,392066113,14,3498890084,462193510,26084443,2414003675,19699422690,1534887653,4548024420,2901944549,1934121254,1333340456,488425831,1898228072,836250022,942946856,2,182576576,261908097,7,1636668887,5032994532,705349352,140011301,1758791972,583154022,374724968,2,235646720,566908609,11,9638683492,372769640,531682340,5448447447,1267205862,2242103016,1686796069,11922430056,7739599140,923871525,142666086,1,452968960,9,387027812,3245245781,629273957,3293374180,3009808104,6070659172,4315699492,56162662,372517416,1,8232768,11,1993495397,2019296104,16552461339,4017624164,1268635366,710506597,2439674148,469842216,68381030,257104232,876726696,2,156144896,1144016385,10,228508516,1091941224,2067326293,29212415447,3230725860,935003878,7208240872,1942624356,943437928,1091029284,1,276070272,7,3841517032,14973384411,316651237,6240548584,5385193576,1560205539,609982758,2,42693312,359293313,8,1372890021,357839909,691488215,12726216168,11633620699,10819225320,26761381,1668180520,0,10,1485112165,2176992102,23332196,399173093,3806328296,771647260,1959917860,745085285,1621969254,1755257384,1,78420289,15,803890213,12683854940,5012046947,557978971,1028117860,13102151132,29778318819,1396848354,1517410085,5704611624,1282947299,2298317092,153135397,28502374,1517586984,0,19,193917777,3446522715,2939958115,230527844,1380463461,2179601256,2695578721,1401562404,1950082344,5891413476,2985428456,9269913316,1329657573,1462318822,909244136,11046606948,526338341,194222437,85420392,1,61454400]
private theorem ok_15 : checkLeafNats true 21578 G_45 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,221647,2,124451621837431900142730,80447164460546297742401,26,20966476,7,324288,1254412,1753621,1305622,76837,537638,2918441,3225669,6,57408,268821,563222,128036,230437,345640,198,1,92,23296035,7,345024,2944017,1472020,2816027,2176036,1664037,1088040,104832042,7,959808,23744017,2432020,6528022,384037,2688038,14592041,6498,5,448,332,977,1315,1000,139,1,91,6918,7,593,1046,795,2460,353,356,742,104832025,7,1242048,11200013,8704020,6528022,384037,2688038,14592041,10944005,7,307392,480013,480021,2464022,1280036,864037,576038,1034,3,64,539,551,99840017,7,9490368,13504013,3136020,3264036,192037,1344038,3648040,2304050,6,23232,256017,64020,576031,384033,192038,1152034,4,109376,192017,64023,64036,3648004,7,383808,176012,128021,576022,240036,48037,336038,242,1,95,17472012,7,358848,1088012,704017,4896022,288037,2016038,2208041,640081,4,51264,64020,128040,64041,16128009,7,1320384,448013,1024020,2112022,1344027,1152037,2112041,1612884,7,32064,371228,211231,25633,198438,134440,115241,3328003,6,232768,128017,64020,1280027,384036,192040,147,1,97,104832040,7,10330176,21952017,3520020,7104023,8832037,9408038,21120041,99840068,7,9490368,3136012,13504021,3264036,192037,1344038,3648040,7056100,7,259136,1176012,1000023,208036,576037,504038,360040,10944036,7,585152,912012,960017,64023,784036,1008037,1584038,24,1107464219,10803258203,251474789,33256296,3879011419,205419620,2328880293,1370047912,3157792220,1908999653,1412011748,3519092454,11325675299,6894004323,103938278,2495355111,91121897,3153115432,279279973,1420691816,807213417,1588857256,1563200041,1180547689,0,48,147456064,6,23232,256017,64020,576031,384033,192038,7,121059776,9646093,91858641,187232347,94734239,297886817,14115365,6709249025,7,959808,23744017,2432020,6528022,384037,2688038,14592041,7,247147456,234248973,1520758559,299461668,204936549,162378406,317313257,6709250050,7,1242048,11200013,8704020,6528022,384037,2688038,14592041,6,147285632,159622925,333414929,360583903,241111905,22608039,1341850627,7,324288,1254412,1753621,1305622,76837,537638,2918441,4,136908096,13647653,108904934,266127784,206439428,6,57408,268821,563222,128036,230437,345640,6,20777812,341122775,109857636,54759909,196661350,75272552,6709248261,7,1242048,11200013,8704020,6528022,384037,2688038,14592041,7,83613952,384751057,257877463,92991576,169742692,163873253,198955238,451585030,7,259136,1176012,1000023,208036,576037,504038,360040,7,105886976,299668500,112538839,504837987,42245541,46242214,51325353,1490945024,7,345024,2944017,1472020,2816027,2176036,1664037,1088040,4,104282460,21704294,113863912,46421865,32770055,4,64,64020,64040,128041,6,207912213,2149143,91598757,187874406,271623528,18230185,103221254,7,32064,371228,211231,25633,198438,134440,115241,7,122107968,85138637,307106385,138785687,5382117,34591847,72888105,409864,5,448,332,977,1315,1000,7,184899520,64884044,39148753,46961494,156281372,51895268,161386086,6709249090,7,10330176,21952017,3520020,7104023,8832037,9408038,21120041,2,32900497,106467748,1118208137,7,336192,1568017,608020,7104023,96037,672038,3648041,7,21673856,61421197,292401810,289266007,74603172,44470757,59771624,6389764356,7,9490368,13504013,3136020,3264036,192037,1344038,3648040,2,143713185,45209956,71680266,6,31296,96020,320023,80037,112040,16041,2,43403748,14551464,451584514,7,259136,1176020,1000023,208036,576037,504038,360040,3,3121172,75444388,24239782,838656129,7,342528,1736017,1520020,2472023,240037,1680038,2568041,3,11184269,31689254,43398120,71680519,6,31296,96020,320023,80037,112040,16041,5,331488209,74069271,97118244,2262949,105850472,40960260,4,51264,64020,128040,64041,7,186621120,575041802,237289828,25824421,125076582,8575208,167255465,1341851787,7,324288,1254412,1753621,1305622,76837,537638,2918441,3,145564966,60210344,36870889,1341849676,7,324288,1254412,1753621,1305622,76837,537638,2918441,4,160603724,122596380,31091428,81599400,1341850701,7,324288,1254412,1753621,1305622,76837,537638,2918441,6,158495232,128397,213571671,33564838,45255079,248921321,9294,1,99,1,167127953,1118208079,7,358848,1088012,704017,4896022,288037,2016038,2208041,2,14668452,71846630,8459,1,99,3,338101841,141932135,171743593,8713,1,95,4,75367441,57130196,52766679,243857512,147456513,6,23232,256017,64020,576031,384033,192038,5,67043789,69642644,54613732,17680422,42461800,71680144,6,31296,96020,320023,80037,112040,16041,6,192612251,126718500,101051045,33176038,102561320,34414057,2801668358,7,4954304,2112017,3648020,12544023,448036,576037,4032038,7,2839680,54232717,186579860,98508759,70095585,21571748,29263014,451584128,7,259136,1176020,1000023,208036,576037,504038,360040,7,221786304,113938065,54107414,349486753,49736932,67787622,208794215,6709248273,7,959808,23744017,2432020,6528022,384037,2688038,14592041,6,517070354,490171035,220488993,216248038,312790631,14450665,1118208071,7,336192,1568017,608020,7104023,96037,672038,3648041,7,103706304,70633036,161998289,186917399,45363748,38480549,24728424,6389762176,7,9490368,13504013,3136020,3264036,192037,1344038,3648040,3,186943387,246761884,159565731,8466,1,95,1,34218212,451584136,7,259136,1176012,1000023,208036,576037,504038,360040,7,21675392,80900172,40307029,71447894,99328228,4650341,60206758,6709248083,7,959808,23744017,2432020,6528022,384037,2688038,14592041,5,109818380,203892241,207190492,83222179,695545319,32768269,4,64,64020,64040,128041,7,517361485,89676502,350294811,103738596,25356325,97528230,335435433,73729088,4,109376,192017,64023,64036,3,8512960,126387803,75406437,103219268,7,32064,371228,211231,25633,198438,134440,115241,4,51618705,61984164,45930725,173364774,8272,1,95,7,81137472,194248396,212670500,13019173,92281446,260444776,197628201,1118208276,7,336192,1568017,608020,7104023,96037,672038,3648041,4,45348565,1414118,20866536,151289577,1341851669,7,324288,1254412,1753621,1305622,76837,537638,2918441,7,51137856,54779719,31086929,29274710,113811163,28025767,104645353,451584533,7,259136,1176012,1000023,208036,576037,504038,360040,3,42180949,12247909,91940649,838656066,7,342528,1736017,1520020,2472023,240037,1680038,2568041,3,58215181,263908882,42605413,12566,1,97,1,29191209,6709250199,7,1242048,11200013,8704020,6528022,384037,2688038,14592041,2,118494605,87675689,6709248152,7,1242048,11200013,8704020,6528022,384037,2688038,14592041,3,14728037,114776232,129239465,32768153,4,64,64020,64040,128041,1,111829542,0,0,14,3204580005,833000229,1858045029,2041443669,5401380188,308082135,2456421862,3191855334,1800161639,1039554984,2164533673,2693618152,350116393,1843522153,2,752777280,173618113,14,5067699041,5689492324,4897260390,485160017,180819236,2965374693,1433663847,532212073,28350886,2729523624,1785321897,9738844712,4177537577,2850302569,1,379681664,15,16298764,2069869335,2264876132,13622994396,6962963944,7681910497,1139795686,4535216225,8041502952,5128010020,995223847,2994157927,1036704105,1046886888,1276410408,2,521760384,258017985,10,1998713677,1646076772,820565268,2075723113,476051173,41777253,155830694,942950824,2201790889,4976069225,2,95535232,4315649,13,6187053911,7511700326,20599043236,159638804,4311000548,913020390,748128357,10042570856,969378151,2315671976,4200839720,5303540265,582122089,1,527912832,10,848077670,2987443940,1717896997,88090916,1588828453,1332435303,615213478,1262332329,428640808,5958531689,2,127276032,488769537,9,8419246945,53916516,2445587942,759839013,4133517608,1206589800,192207272,633903656,3217402473,1,589837952,11,727188837,955954536,4180997857,186673445,122370406,449067368,5117462952,5742442921,3472038440,5941922345,7634709097,1,13366721,13,2517373773,3921085275,1125651300,7217788645,1383671526,7802885864,16143869673,4089866344,1972517157,2543987046,434571816,4315028009,7656794729,1,16792449,5,3590738779,9714259675,297675046,2261510440,499296553,1,567197376,7,1925551835,458688233,3760097061,1890469672,954489126,301013351,5512161768,1,363095296,12,2239705933,5239235419,5618734440,734361318,3104122661,1080633637,454183208,1813272934,1497352552,1568447016,5180525097,1291463273,1,435021825,17,2093695844,3229660456,1154241879,11162334679,4789069285,1066575336,2647696873,3135481574,1981831269,2650028324,2521999654,2193647912,834419048,966130086,1311701416,1730529705,1118566952,1,390347521,14,1268069137,747197539,1265628263,484000872,3088516265,20573783527,448755430,4189787881,360892520,582736164,220088678,959629671,222296425,670882217,2,215609024,222939009,17,3277865435,1024152422,67478609,698623060,24757348,3126355236,5615044068,721102310,3060782811,4137563873,3748136676,332674790,3988629604,184736101,164272488,914094504,720665001,1,386795457]
private theorem ok_16 : checkLeafNats true 21578 G_47 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,279061,2,149349753087639297897529,106750140572486095070335,22,384076,3,3904,128009,64021,3225669,6,57408,268821,563222,128036,230437,345640,198,1,92,5824035,7,69696,368013,1104017,704027,544036,416037,272040,384042,3,3904,128009,64017,6498,5,448,332,977,1315,1000,139,1,91,65670,7,4817,15062,22364,5281,740,5286,1385,384025,3,3904,128009,64013,10944005,7,307392,480013,480021,2464022,1280036,864037,576038,1034,3,64,539,551,79360017,7,7780032,12704013,544036,32037,224038,2176040,3136041,1152050,6,10176,32013,160017,288031,192033,96038,1920034,5,187968,16012,304017,48040,96041,242,1,95,14592012,7,255936,4416009,704012,512021,3264022,192037,1344038,320081,5,24896,32013,16034,48035,48040,53769,7,4288,12809,2573,3862,7707,3874,3877,2880084,7,57024,160013,128021,384028,192038,864039,288040,34784100,7,1320896,5936012,3760023,2848037,2544038,2352040,832041,147,1,97,416003,6,28736,8013,24017,160027,48036,24040,24,1253269531,1024819240,15250113115,3363967835,749818984,1143145813,5548696930,486622567,6407644635,5634893285,2372474344,3040462565,233182950,14698649379,10517260387,918030440,1901856930,1518463141,2540304614,16650791143,1100130600,23730533,199473512,1666378152,1,39519424,45,73728064,6,10176,32013,160017,288031,192033,96038,6,132830016,97595671,415013921,27337765,40347816,35625385,24577025,3,3904,128009,64017,7,357318976,888652823,176905121,366269026,139397092,22589222,170898983,24578050,3,3904,128009,64013,7,300659264,78352397,344208529,617120087,177657185,416680034,51867941,24577027,3,3904,128009,64021,5,130566336,227745698,7148581,61059174,30989096,206439428,6,57408,268821,563222,128036,230437,345640,2,81091238,49430696,24576261,3,3904,128009,64013,7,50043648,53084621,333640593,175381655,185357925,142326438,116301481,2226177030,7,1320896,5936012,3760023,2848037,2544038,2352040,832041,7,42257344,141758609,520614738,63875543,237422431,25328421,7308585,372737024,7,69696,368013,1104017,704027,544036,416037,272040,5,32686549,69715675,46993443,84400039,100062952,10247,1,98,3,199425621,42644455,98365480,184322054,7,57024,160013,128021,384028,192038,864039,288040,7,48017536,471192265,11641681,481038546,326679135,17980578,3799909,409864,5,448,332,977,1315,1000,7,168247040,26967690,235608590,16205654,173116452,84084710,216421671,58369090,6,85696,440009,112017,144023,72037,48038,2,110598435,71146089,8192137,3,1856,64009,64023,7,27917824,142713229,473425,255983703,24660706,17242597,59725544,5079044356,7,7780032,12704013,544036,32037,224038,2176040,3136041,5,24957333,38125157,12560166,40423656,126441705,71680266,7,27328,88013,88017,320023,32034,80037,104040,1,90150505,106496514,7,64832,256013,128017,320023,128037,64038,128041,4,55895946,26063953,145039143,239637993,93388929,7,26176,684809,121613,192017,403223,19237,134438,3,870029,51663336,41278505,71680519,7,27328,88013,88017,320023,32034,80037,104040,4,290360163,4985125,118817576,255676137,20480260,5,24896,32013,16034,48035,48040,7,184197696,379342666,497498702,205984164,59770277,59280294,444391399,24578187,3,3904,128009,64021,7,59936640,95471502,103862748,126790433,373999522,79651750,14367912,24576076,3,3904,128009,64021,3,103783836,122040931,110505129,24577101,3,3904,128009,64021,6,66380992,195752725,250270039,104171621,5302118,693350439,933888078,7,255936,4416009,704012,512021,3264022,192037,1344038,3,39170189,25414886,89543337,8459,1,99,5,110538377,302950161,128494299,327315043,282201447,8713,1,95,5,138515223,117218529,140742371,1532903,64288040,73728513,6,10176,32013,160017,288031,192033,96038,4,228123725,44669862,122886696,38590889,71680143,7,27328,88013,88017,320023,32034,80037,104040,5,520979675,12174372,80493541,115506854,245404648,479236358,7,829248,608013,928017,2112023,96037,672038,96041,7,62756416,111779917,31744209,76259743,27778149,3049574,30751529,106496128,7,64832,256013,128017,320023,128037,64038,128041,7,236325376,370144778,66201751,274661532,26307557,58775974,432480681,24576272,3,3904,128009,64017,6,437632274,157888987,334762785,208658918,399587175,3289769,8192071,3,1856,64009,64023,7,91280320,108920593,111989727,14629601,17449508,54869541,156520105,5079042176,7,7780032,12704013,544036,32037,224038,2176040,3136041,5,79122517,311982811,44787618,201770147,307014183,8465,1,95,1,142103081,2226176136,7,1320896,5936012,3760023,2848037,2544038,2352040,832041,7,55880640,530359114,843278,1371158,192072868,15524966,146078567,24576082,3,3904,128009,64017,4,558305482,242132241,490983911,68065257,8461,1,98,6,211603085,109716110,727748699,449769122,69118757,262172070,122881088,5,187968,16012,304017,48040,96041,2,378319579,193864034,24576147,3,3904,128009,64013,6,260227597,86630039,481902178,69600101,140774054,132584744,184320068,7,57024,160013,128021,384028,192038,864039,288040,7,6077952,134367118,99867734,242132897,4573604,51141221,78959974,8271,1,95,7,79948416,258904341,33606879,68632420,57930405,2887846,112586664,24578068,3,3904,128009,64021,7,13316864,631913289,38432586,175161173,234631964,216629731,45912229,93388866,7,26176,684809,121613,192017,403223,19237,134438,4,15988045,7209298,9535205,11004902,8192277,3,1856,64009,64023,4,93626901,39592855,14887717,11503462,2226176532,7,1320896,5936012,3760023,2848037,2544038,2352040,832041,1,41490389,679936276,7,835264,128021,704023,1472034,6016035,896037,960038,1,15055077,0,0,11,4012762453,1113466587,7595140841,2317912230,54102183,9403537577,1943570661,746039526,603199847,62065064,6249691624,1,589427137,11,3507046,3722810217,4697031849,3283617257,618616997,3609245923,184420712,1162721702,2273716648,2590177767,9392306728,1,382094272,16,1157628565,2024277083,1682249045,12975551843,1792447976,7325652713,6340761372,8752973603,6129243945,4298115237,11501975779,5592885480,12282812905,1638304296,4433938985,2209606249,1,558363585,9,2258846541,11823805289,7119041705,191235413,1565255397,19392927465,4935452838,615328104,7722494569,1,70708161,17,12042650267,2260337495,564314982,3419226984,2305201062,15973008553,4837373416,1011771109,12269623015,9580238569,643479656,1868159335,2243226022,1764657576,12577159656,2374363688,745110121,2,127672833,271405696,11,8824055143,2569852392,1910363881,9454245667,1286240421,4021946600,987920742,290179432,566172070,313842216,3760298601,2,329583169,539849472,11,653902669,2696000347,19814900905,11463169513,3109557979,18537629410,2127837285,3272952168,254650792,4759435816,2787543657,2,534553601,38744640,12,8150848667,789230933,1526015335,10995807963,3387004646,10735220457,7079278758,11442535,230762856,59578920,85154345,7999998569,1,9455936,13,42471855003,8077071529,880293211,894998235,967026405,2124179174,282179304,1604208998,881379687,2023364969,1577499049,216435240,4737833577,1,438457600,9,1229452137,1749865813,9915483625,11500504795,2219194086,1146616168,1894451752,1043900969,1937271401,1,513265985,6,5411296411,633358043,1147295459,568878821,442014118,478329384,1,331448065,11,4911104859,794071976,6024328552,8463185371,19172198114,2167494821,2076416227,1207773542,505260391,1395591592,1998527016,2,332328385,14497280,12,2784641893,749626214,220959592,3377890472,5166437847,1897190885,1093752296,10287003431,6320519333,707496294,130808230,3208809001,2,202414337,257691968,12,7191700137,1749926821,871519593,3267028699,1008699107,1232848613,244893481,2682431653,6269532387,17175226599,10276165865,9173842407,1,240663681,18,3652727629,5804467026,2246443863,1124447077,4626584745,645756389,1275946470,3233502696,4234937833,490473179,3923543783,7406597865,1364342889,3153713317,3869153446,799254758,515504486,2432027241,0]
private theorem ok_17 : checkLeafNats true 21578 G_48 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,10107,316358,7,118635783388192970491280,1818791472646657899610,126951465921339591515162,53570223373274042623080,43795025438348210931161,79647794545852584551541,149378782429686437356565,22,384042,3,3904,128009,64017,10752069,7,149184,224016,1280021,672027,1632034,1632036,768037,7168035,7,85824,320017,704020,448027,1088035,1088036,512037,384076,3,3904,128009,64021,198,1,92,5376098,7,338496,64012,64021,1344031,1920035,576036,192037,139,1,91,384025,3,3904,128009,64013,1152034,4,109376,192017,64023,64036,2304050,6,23232,256017,64020,576031,384033,192038,6912006,7,9024,128012,512017,2304027,2496028,576036,960038,8064012,7,151488,1152009,704012,512021,3264027,192037,1344038,153610,5,5696,102409,12817,38428,38433,2048003,6,133184,64020,640027,192034,192035,384036,89856005,7,2793792,1088016,4928021,29568027,14400036,7872037,10176038,128120,3,1856,64009,64023,1152017,4,109376,192013,64023,64036,2304084,6,19008,256016,64021,384028,576031,192038,25712,2,2752,12823,147,1,97,7296100,7,266816,896012,320021,1600023,448036,576037,384038,1152068,4,109376,192021,64023,64036,21,668676119,126156833,523534375,3281629985,2026623847,5931365399,11888452647,7168820321,22601471452,2303567332,2578728673,1848698652,2695542566,3817478113,3176081382,25598597095,1298880612,4301703332,3309328679,2869447015,9643817383,2,177867968,202300865,39,688129024,7,149184,224016,1280021,672027,1632034,1632036,768037,5,1153933,22103127,131301025,43754726,159870951,24577025,3,3904,128009,64017,7,253644032,175082061,10263824,375364567,222809316,77209637,212701030,24577026,3,3904,128009,64021,7,262387776,495581769,89069777,9421468,220321439,142306465,140728166,73729091,4,109376,192017,64023,64036,6,100920846,35697307,153029345,274629346,20246694,222787111,24578052,3,3904,128009,64013,5,311932992,4159821,49872785,448388375,160820068,24576261,3,3904,128009,64013,7,52335744,194308941,411591697,46177495,25671908,79263141,72059430,1638662,2,2752,12823,7,81327296,797795593,213066957,365390289,358116516,6771173,132964198,147456067,6,23232,256017,64020,576031,384033,192038,7,176132288,70610962,92731479,179763618,341949475,192061284,33124069,344064263,7,338496,64012,64021,1344031,1920035,576036,192037,7,169575168,11483533,52392529,10827671,172467108,47257573,95740774,8456,1,98,7,3402496,815448969,253163277,162551056,68452900,42464357,130771814,24576073,3,3904,128009,64021,7,108448448,103893641,282318090,161150871,147393314,69712997,67141542,41780292,7,59968,147209,25617,38420,230435,57637,76838,3,86204492,8485271,54926372,466944516,7,266816,320013,896020,1600023,448036,576037,384038,5,359814673,1095575,89759388,45822564,41761126,147456522,7,23872,192013,96016,320023,864031,32036,288037,5,10488785,488484375,329153567,93402212,52531494,147456139,7,23872,192013,96016,320023,864031,32036,288037,5,797121047,729832476,42086180,111833254,809297511,147456268,7,23872,192013,96016,320023,864031,32036,288037,3,128856151,40106406,376137383,172032256,7,155712,64013,160016,672031,960034,288036,96037,7,214791424,61052681,14931724,49724816,171071964,50581407,16701414,73732352,4,109376,192013,64023,64036,5,488030026,9106769,99498980,170226726,602570727,663552068,7,212288,3328009,1216020,1920023,2112035,192037,1344038,3,68089041,249357714,125791078,8192269,3,1856,64009,64023,5,174658965,223566679,167460764,80015842,83308963,8192142,3,1856,64009,64023,7,29901824,159086989,109381457,100854551,109826468,26340773,67339302,663552129,7,212288,3328009,1216020,1920023,2112035,192037,1344038,3,149031959,61616417,141093735,5122177,6,4992,48009,16031,16033,8034,8038,1,134964519,8718,1,95,7,141120,328559628,181354896,545255967,71956004,3789797,177213414,147456513,6,23232,256017,64020,576031,384033,192038,3,245317133,357060513,280310823,5750784143,7,2793792,1088016,4928021,29568027,14400036,7872037,10176038,1,28154534,24580368,3,3904,128009,64017,6,218175249,218665180,266988575,556893793,1080047971,414350502,24576081,3,3904,128009,64017,4,340835402,134279697,318114779,491242275,8466,1,91,1,19365091,9230,1,99,5,154333130,168647569,223740891,48052060,159444387,466944131,7,266816,320013,896020,1600023,448036,576037,384038,7,205515072,6859276,252545553,21868567,107168932,37137829,19526118,466944135,7,266816,896012,320021,1600023,448036,576037,384038,7,706734601,169000782,239938645,12901403,233135780,3139173,48778470,24578192,3,3904,128009,64021,6,205444752,161993109,216417879,108373474,26585702,181910567,73730183,4,109376,192021,64023,64036,5,147210961,43363474,99625819,166687839,99863649,24578067,3,3904,128009,64021,7,33743040,432741129,53742541,308825553,338054620,300010847,67705830,24576148,3,3904,128009,64013,5,97983184,159843233,526214690,150649254,279528743,24578197,3,3904,128009,64013,3,535801687,74367462,977781479,10243,1,97,1,71997781,73730179,4,109376,192013,64023,64036,5,225481,8937162,111215451,331436380,9526563,0,0,14,63904002663,2858816609,1718826086,8812442790,8316278101,11129525723,2899269090,1748154084,26458871591,6468155489,8290928743,3682584743,1261574374,22711777511,3,54861696,139847170,241826883,15,1186276390,5834253351,5541844049,1449182683,16535479777,9865721318,19306481127,1543350050,10305255206,19105814311,5843630177,62806689895,2703522214,7413914023,29489338855,2,5573572,170359041,13,2941157991,2483668070,6212670567,46543004839,13810755031,14006744540,25777849826,14325171683,329156380,23903713059,5820680294,504891555,1906825639,6,62464448,210392453,160977474,91369604,53874625,123062531,14,8438821985,7224038566,7815660711,13084119,3958130140,1347810790,2096514790,5762406119,756942620,11102361697,6872889446,25042184295,602101926,12053481959,3,138393474,3098884,77152577,18,12205867943,16455910433,14335636562,17390965851,27614594203,4749665633,6544598487,32567973345,2605585894,20314941147,7949207329,7028570214,53923821671,14385764518,53069166759,4154837414,13351401895,6624942567,2,33237188,282148161,8,6431434076,442209756,1363040028,12071687971,111425638,28839888999,193554854,16348428711,5,83940800,422785986,172386052,778405313,81431171,15,5016195879,12317508636,4656944210,7170597985,17023890535,823330135,16702047703,72096151004,39053575655,15456323362,1231402790,71708751655,2790545702,3454581031,23538309543,5,513435712,52937413,230995138,815116996,110359361,8,3035641173,523654631,2879850214,2423891750,17679226663,1287616609,1905256550,28225726951,2,94260802,28706625,12,881243233,1163654244,1583273062,11986682983,2499917537,1752168166,2239190759,34072275047,2807126310,299260326,21242100135,19706780135,4,22787776,225574598,35708930,429317569,5,1213543765,3387602268,143038182,14291539746,9523374503,4,123849792,319138434,210392900,574421827,4,21368063719,19765766247,31366842535,450705830,1,146297857,8,1156511206,8905021212,3151329062,16368650343,886692135,905013670,14352030119,7086594535,2,26927872,233300737,13,4543505499,1728910689,7729300956,4482479590,16731895580,8921392934,34485049127,2148497510,13530675303,486160678,1134545318,23854516647,23995734503,3,49193344,351437380,113692417,16,881013655,7422760028,4800476259,5916435799,2693576038,17782912359,2480887260,97039842,2848327142,992818977,7208830756,4929468198,3737216807,2827905190,5106911399,8117692839,2,138881794,175940676,16,1587225681,730194,5064299611,6374323297,21709059218,31393682587,1121137825,8431154465,29973190119,511792870,781584166,26954024743,3351128166,2683775142,13257062567,5181720999,2,53269765,310083139]
private theorem ok_18 : checkLeafNats true 21578 G_44 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,342147,0,22,384042,3,3904,128009,64017,43776069,7,795072,4032016,3648021,512022,4672036,2880037,1728038,198,1,92,384025,3,3904,128009,64013,21888035,7,345408,1824013,3456017,256022,2336036,1440037,864038,384076,3,3904,128009,64021,139,1,91,6912050,7,174528,729607,51212,281621,844836,576039,1574440,54144098,7,4320064,5664012,12320023,3104036,5184038,864039,2304040,6528081,7,467904,544013,832016,1824023,288036,576038,96039,39168003,7,2661312,3264013,1536017,6464022,3904036,3456038,576039,8064005,7,187584,2304007,576016,384021,832022,896036,576037,6912006,7,7872,2304007,576012,384021,448022,704036,576039,1152068,4,109376,192021,64023,64036,2016100,7,62784,163207,54412,515221,249636,144037,412840,47744034,7,4595904,1088012,5952017,3328036,384038,64039,2176040,384012,4,3904,192007,128009,64021,1152017,4,109376,192013,64023,64036,147,1,97,576010,6,33856,176009,16012,32017,96027,48039,34560084,7,2496,3648007,5504016,7424021,4224036,2880039,7872040,18048114,7,175552,672012,6560023,1184036,768038,1632039,1344040,22,247746596,1271095761,30792970715,4788441572,611717606,2537427431,4446892689,984048461,2455704421,567948134,1136833572,220791889,3586253910,84034663,1121432932,3624682920,2279024932,1051109669,6293453096,728988071,1325939112,180738535,0,47,417792256,7,467904,544013,832016,1824023,288036,576038,96039,7,58749056,730890823,241035084,427950352,334996759,102804900,111561701,24577025,3,3904,128009,64017,7,232487680,924856007,86736909,1694848462,1289545943,251648420,129192997,24578050,3,3904,128009,64013,5,300231424,673295111,328674252,44456471,30291877,3465216259,7,4320064,5664012,12320023,3104036,5184038,864039,2304040,7,54395968,417027207,296451276,415143120,142861924,50979751,389214568,24577028,3,3904,128009,64021,7,147985344,1353678599,345189642,257068624,754318103,28580068,76365157,442368069,7,174528,729607,51212,281621,844836,576039,1574440,7,98855104,62338314,238083856,4496150,422889892,62943206,26888551,129025030,7,62784,163207,54412,515221,249636,144037,412840,7,112167680,315233929,122968525,209198734,9572837,70457062,268768744,322560133,7,198336,408007,256013,448016,624036,360037,1032040,7,268658112,239702215,263310794,131330385,82679574,290992036,4226341,24576071,3,3904,128009,64021,5,85853196,488657365,49645028,157346085,413812904,24576264,3,3904,128009,64013,4,167255367,311249051,163085799,78119592,24576265,3,3904,128009,64017,3,275389383,208782542,27580709,246026,5,64,329,661,994,1000,3,38256910,12008277,9362342,245899,5,64,329,661,994,1000,5,294700304,22190293,397516439,168095524,116903142,1638662,2,2752,12823,6,11419847,256909,303320347,540644,35766439,328964584,40964358,6,67776,128007,64016,64021,64036,192040,4,21965767,22894349,264714212,36175461,245836,5,64,329,661,994,1000,7,59027840,316336202,67412561,259622628,71234277,294566,291089384,24576129,6,9792,96007,96009,32016,32021,96040,3,92218893,48001188,23518439,322560514,7,198336,408007,256013,448016,624036,360037,1032040,4,66776780,56378833,105594340,201738152,1400832524,7,607424,1824013,192016,9472023,1120036,1440037,864038,4,264781540,123862118,35561831,289124072,21505090,7,33024,48007,120009,16012,16021,24037,48040,2,52279756,29719844,73730179,4,109376,192021,64023,64036,5,88059847,7545485,262708388,47088037,38111464,442368513,7,174528,729607,51212,281621,844836,576039,1574440,3,299646669,110917079,40402340,73729088,4,109376,192021,64023,64036,6,212349255,82682380,59038609,303669220,98140519,4339432,24577101,3,3904,128009,64017,7,21540544,147549575,794039818,49421905,198509284,158399975,521233704,24576142,3,3904,128009,64013,6,100414797,1849089806,47752534,74659428,39551845,160495782,24578189,3,3904,128009,64013,3,822809879,242510500,533980776,24580367,3,3904,128009,64013,4,920505991,163565348,265981925,21224232,1155072523,7,175552,672012,6560023,1184036,768038,1632039,1344040,5,41416397,565701911,177895524,42861030,30241063,1155072080,7,175552,672012,6560023,1184036,768038,1632039,1344040,7,82075264,359310282,136247374,170674390,26775332,78986661,94411431,24578193,3,3904,128009,64021,6,117979022,152509776,338368917,294317079,116488679,261644904,129024131,7,62784,163207,54412,515221,249636,144037,412840,7,65216768,168523143,630353866,600476110,31575,80829212,46225895,24580369,3,3904,128009,64017,3,79199175,187605863,83351336,73732352,4,109376,192013,64023,64036,1,219322984,3055617093,7,4595904,1088012,5952017,3328036,384038,64039,2176040,6,361233737,114967882,21837467,63759782,103737959,54624232,10252,1,98,7,8522688,775045769,12313421,1416151950,95155878,105620263,98258664,24578066,3,3904,128009,64021,7,81228160,1024760263,350166924,510761870,212636260,56438503,291938472,8463,1,98,4,305114951,193717385,448936462,16517992,2211840064,7,2496,3648007,5504016,7424021,4224036,2880039,7872040,7,16757440,129237831,318429769,565870218,399948432,38496549,75040488,1400832144,7,607424,1824013,192016,9472023,1120036,1440037,864038,6,321411342,65806805,228943131,292918436,35479653,33454758,1400832275,7,607424,1824013,192016,9472023,1120036,1440037,864038,1,1842277,24576066,6,9792,96007,96009,32016,32021,96040,3,17180516,22733093,48410342,2211842054,7,2496,3648007,5504016,7424021,4224036,2880039,7872040,7,113501376,172882441,115191565,57788886,64652262,74973735,276334696,19809291,7,59337,30346,7756,31765,35750,5991,47656,6,114076999,453136074,144884049,599021339,1213863,309328296,19808529,7,59337,30346,7756,31765,35750,5991,47656,3,180164871,341519050,231573723,10260,1,91,3,171565258,47313381,58062822,516096533,7,187584,2304007,576016,384021,832022,896036,576037,1,23609061,10245,1,97,6,423729737,286511003,221493858,53731685,66140198,126244200,0,0,14,4141646299,4592059045,703083368,166777894,1815585832,1247556709,14409639253,5760673126,2517210583,3236554459,978085605,603461989,2581170536,483998118,0,5,1971098468,906545445,1419327911,637196712,4438977064,0,15,833594124,7577903908,1566319398,664630119,2530739541,12726846807,1109988710,7046882775,4533130727,4787071268,1287432486,1794672935,1915226408,398326120,475847078,0,12,4220637672,4134327117,4054381412,3805996373,2458482408,4959901988,2077014310,1442011432,303360357,169056614,691755430,1196464616,0,16,19862671818,367731153,11739374043,44469203611,3132199757,5489874001,11926398043,18730464987,3460183783,6654437096,5974092068,4941887784,776968551,133245351,2555931048,2487314920,0,9,7453778765,7483184614,1750566629,2973534500,263006503,2558892328,1280357,1065318760,770820518,0,16,27070534120,5523190628,1237574502,27426743767,9273218532,1245189605,3826357734,5710632680,1213450406,7747721508,3130312997,130386279,455666086,700381607,1843329448,355355176,0,10,5813604840,399406421,758642150,4926060836,1885428006,1200875816,1567077,528976294,305793447,499136999,0,17,3574374860,3669881316,916394470,1618199141,6403838797,63428690843,3320505425,11073107419,12316358370,132384486,3742533924,8000936232,266037605,2055977320,501602727,1678399912,3299191336,0,9,996537190,3031700328,910435669,45708391895,1627412774,1541966119,1044203878,3868592552,5248432680,0,8,9765979867,9668142824,622365031,506972582,789166503,4961421736,3607673320,9965996584,0,11,2816029517,17592911579,121517797,22576699112,2312943782,496187751,678701478,280381863,2573556136,1302637032,8787397160,0,10,1606329189,4443309079,1435964776,8045487575,2806860068,1539807528,732281189,2240887144,41388455,300874152,0,17,726070052,991413031,2820039464,78500710,10383480279,1165600230,3423917543,2867062248,6553974491,79275815,5658351400,652925220,1621784999,4379052456,1089194471,3119426024,671308328,0,19,6920487377,31752036827,1509769702,7082947047,180839245,7688295272,870208593,317031515,4253099748,132744935,2325632744,475228260,4905437476,442517798,249329959,2642426152,283797864,961943976,911780327,0]
private theorem ok_19 : checkLeafNats true 21578 G_51 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,338946,0,24,896042,4,10816,128007,192017,128041,10176069,7,198336,896016,800021,1056036,672037,384038,96040,198,1,92,2688025,5,38208,384007,320013,128020,384041,10176035,7,198336,800017,896020,1056036,672037,384038,96040,2688076,5,38208,384007,128012,320021,384041,139,1,91,276530,7,2752,92167,23057,7700,104983,12836,23079,6528098,7,512832,544012,256017,1824023,288036,576038,96039,6528081,7,467904,544013,832016,1824023,288036,576038,96039,14323203,7,1021632,185617,2163220,825636,921638,153639,1939240,20160005,7,614976,7008007,1024016,544021,1824036,1440037,1248040,6912006,7,29376,2572807,665612,204821,614436,576039,268840,1152068,4,109376,192021,64023,64036,8064100,7,198848,2304007,768012,960021,2752023,448036,576037,1152034,4,109376,192017,64023,64036,2688012,5,38208,1728007,128012,320021,384041,1152017,4,109376,192013,64023,64036,147,1,97,4032010,7,244032,528007,112012,400017,672027,336039,528041,8064049,7,258752,2304007,576013,384020,2752023,448036,576037,6912084,7,8896,2304007,576016,960021,2624023,320036,576039,21888113,7,607424,1824013,192016,9472023,1120036,1440037,864038,9792114,6,74176,672017,4448023,416036,288038,864039,22,252178468,2655199693,864334309,754282982,14042395112,1667375884,2129822564,1092842341,508343333,471323729,2942678116,3654333783,1246823784,19038217687,5203473892,782996965,17018471912,328870180,607009062,163641639,23787879,3587697192,0,49,417792256,7,467904,544013,832016,1824023,288036,576038,96039,7,156747328,344378247,82537868,299787214,246340695,8702052,3192805,57345025,4,10816,128007,192017,128041,7,176742912,1247885127,60705933,1259928078,871066519,447708132,42567973,172034050,5,38208,384007,320013,128020,384041,5,178035776,1021677575,437433996,58456344,170295012,417792259,7,512832,544012,256017,1824023,288036,576038,96039,7,147432448,220704647,422854026,71128592,214716503,51887332,4020519,172033028,5,38208,384007,128012,320021,384041,7,225680000,521065223,79805258,52926030,37008213,500725207,34045669,17694789,7,2752,92167,23057,7700,104983,12836,23079,7,196643008,105094551,535230305,45321508,66318885,19110438,74152680,516097030,7,198848,2304007,768012,960021,2752023,448036,576037,5,85869703,60294417,202497170,42976087,132847913,516096133,7,258752,2304007,576013,384020,2752023,448036,576037,7,250659712,166520977,90964052,140450148,16102,11733927,93075816,172032071,5,38208,384007,128012,320021,384041,7,49939200,239185799,142821580,290299605,373558295,143563224,180709929,172032264,5,38208,384007,320013,128020,384041,7,12130688,219192721,41097879,166702753,34716836,51629478,165128423,57344265,4,10816,128007,192017,128041,4,11199943,76140241,98564901,58938982,57344266,5,15552,192007,64017,448023,192041,5,82032138,109804501,8270629,8785320,13418409,57344139,5,15552,192007,64017,448023,192041,7,23364672,50226183,9902861,10371984,614353623,150539620,6855015,1638662,2,2752,12823,7,85742528,211241351,60324049,20351124,371835799,48972833,106139556,1642758,3,2752,12807,12823,6,296256647,48703693,60511380,37789275,94862372,23052646,57344076,5,15552,192007,64017,448023,192041,7,44441280,86195079,163359818,63328785,563954711,101906404,2503719,57344129,5,15552,640007,64017,448023,192041,2,182963661,11623908,516096514,7,258752,2304007,576013,384020,2752023,448036,576037,4,266946449,3117476,7722981,7181670,1400832524,7,607424,1824013,192016,9472023,1120036,1440037,864038,3,89100753,580497751,251140196,73730179,4,109376,192021,64023,64036,3,295206279,248396068,39710119,17695233,7,2752,92167,23057,7700,104983,12836,23079,3,226811021,33336087,66780068,73729088,4,109376,192021,64023,64036,4,420986823,11739600,180679511,175599204,57345101,4,10816,128007,192017,128041,6,122876743,543885642,18235660,262249489,667471127,120825895,172032142,5,38208,384007,320013,128020,384041,4,45162384,58274725,186431080,193974185,172034189,5,38208,384007,320013,128020,384041,4,321821709,6305744,899413079,47513896,73730181,4,109376,192013,64023,64036,4,4860324,27299622,9520423,48880232,172036367,5,38208,384007,320013,128020,384041,4,1555771207,160768533,974971415,263514405,626688523,6,74176,672017,4448023,416036,288038,864039,4,59514381,654877847,187168228,30500390,626688080,6,74176,672017,4448023,416036,288038,864039,7,5280768,180798983,193516876,278779536,16408471,51620888,141618276,172034193,5,38208,384007,128012,320021,384041,3,164849159,378416215,28294119,516096131,7,198848,2304007,768012,960021,2752023,448036,576037,7,23503296,175209607,620403786,514697486,66306519,4579239,74556329,57348369,4,10816,128007,192017,128041,5,979217031,6073557,578778775,257445223,153082345,73732352,4,109376,192013,64023,64036,3,35134476,40165669,85454696,73729093,4,109376,192017,64023,64036,6,20853836,12715861,26539607,27421926,18199207,64574057,1204226060,7,53568,2048013,704016,3072023,1152038,192039,2880041,4,175902151,233726413,8039400,284898857,172034066,5,38208,384007,128012,320021,384041,7,152029504,347994055,44087884,44977873,113638807,60535780,8922791,1204224271,7,53568,2048013,704016,3072023,1152038,192039,2880041,6,367423431,202613325,48945691,11770087,163882920,212484073,442368064,7,8896,2304007,576016,960021,2624023,320036,576039,6,12643008,50373575,404399498,744521358,65304855,70650648,1400832144,7,607424,1824013,192016,9472023,1120036,1440037,864038,6,74526279,18844876,166361813,47325079,175307684,15392741,1400832275,7,607424,1824013,192016,9472023,1120036,1440037,864038,3,23320717,81382999,31726628,57344066,5,15552,640007,64017,448023,192041,3,45425492,95439268,40073125,442370054,7,8896,2304007,576016,960021,2624023,320036,576039,5,112643143,110611665,137188818,5285351,141938729,172032148,5,38208,384007,128012,320021,384041,3,653617742,150488597,52828137,6956043,7,10570,3020,13201,18455,6950,1191,15209,5,231399623,157235530,333379089,39197800,298075497,6955281,7,10570,3020,13201,18455,6950,1191,15209,5,44492487,85268177,30853147,8673509,45558824,10261,1,91,5,34991882,84934284,435477,43802853,26567208,172032150,5,38208,1728007,128012,320021,384041,1,3389927,1290240535,7,614976,7008007,1024016,544021,1824036,1440037,1248040,3,1218532,1919717,1595686,651265024,7,198336,896016,800021,1056036,672037,384038,96040,2,24688164,14636197,0,0,18,599941161,18992447976,6242689701,13462086312,4627010345,6799836201,8283280725,100095319,4491294056,7925003735,2679457255,3446715881,359065957,1512237481,1193081320,1475688937,4892854824,1551399529,0,7,4904457060,5498647633,4962874839,1134056932,666741028,10615143,66374184,0,12,1129124328,2671502092,4209402660,46117670,1934566500,37376714199,4872029671,15471810024,245626345,3835554084,1031321895,76720487,0,8,1685017421,326333284,6319068520,823080424,1926768932,81979685,165996904,2596219497,0,16,4739736021,211513831,4548825577,10537636695,8036709220,3785237585,3121644635,1503003750,1427645543,907126120,7163385316,19405159,406161768,14514537,837417513,3465316969,0,7,6223516493,130290788,9594295767,1410729446,133294373,1297832230,3946183273,0,11,5339427684,159585573,35838629335,3814372836,4443108837,1411847654,30546855400,4624120100,669235493,88562021,8412465704,0,5,4601034088,2062080292,62015848,363059752,2666105449,0,15,3691467210,2796589528,581861861,4609479145,7186379597,1474405221,1929188201,173794342,1781146709,12368319963,1893239076,713074982,8792423,627034536,7106689641,0,12,996565837,3481572712,56681989591,5459650020,5560411622,2238712102,255502696,559208870,57256359,45787623,2032740904,693303849,0,6,5047993425,357569639,508765655,12335463,72145318,692443688,0,7,3848438605,8151848407,4732241384,1572313384,311839080,734087720,1105402473,0,13,191308260,8500249064,2671092557,4301218647,2779779941,12613694935,2664904164,1667003877,7642392040,2225867044,1372789029,35137893,692763241,0,17,295821800,6144365033,2208318220,181502759,1089586257,3805021287,3381462487,4840109542,2021332455,3241027048,1789102375,1627941160,34392486,235022759,106256871,948156968,5596494441,0,21,2096746961,2090893787,2522890727,2323272169,283980625,3097445,783778728,1059497044,232432737,176764007,2660156692,1734018342,1020274024,443323877,738858472,3282663716,1778551078,528955687,17062311,143583719,772090409,0]
private theorem ok_20 : checkLeafNats true 21578 G_53 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,251973,0,24,384042,3,3904,128009,64017,18048069,7,380736,2240016,1472021,1152037,960038,768040,2112041,4224070,7,13632,128012,608021,192038,384039,96040,480041,384025,3,3904,128009,64013,65664035,7,1897536,2816013,4096017,6144027,4224037,3264038,9792041,384076,3,3904,128009,64021,139,1,91,403250,7,5952,110407,11213,36817,134423,33639,24041,94080098,7,7748544,8704012,640017,24576023,9216038,1536039,5184041,94080081,7,6760128,6976013,15040016,24576023,9216038,1536039,5184041,44096003,7,3569984,2528013,8992027,2880038,480039,2688040,5952041,9408005,7,334656,2784007,640016,112021,672037,1008040,912041,16128006,7,179136,5184007,1280012,512021,1344039,1344040,1536041,47040068,7,4452288,1376016,8384021,1536023,576038,96039,3264041,112100,7,3456,24007,8012,16021,32023,8037,8041,94080034,7,9382848,1088012,11840017,3072023,1152038,192039,6528041,384012,4,3904,192007,128009,64021,31360017,7,2984512,4864013,1280016,1024023,384038,64039,2176041,44096019,7,234944,6368013,1440027,1952038,4000039,352040,5504041,576010,6,33856,176009,16012,32017,96027,48039,2688049,7,100032,576007,320013,64017,768023,192037,192041,16128084,7,68544,4416007,1664016,2240021,5376023,1344039,960041,14976113,7,420288,1088013,704016,6144023,960037,768038,960041,47040114,7,528576,416012,1760017,20544023,1824038,4224039,2496041,22,2572271657,20317147611,1185890790,4283372008,1682559465,21169844874,2447532711,1046168361,561881933,848180072,1837323304,45818983,254084201,1021400422,9465361879,9722189288,3603617257,44534119,531446183,756136424,170936809,1074977385,0,48,6021120256,7,6760128,6976013,15040016,24576023,9216038,1536039,5184041,7,152820864,463631303,563373642,943781774,174081431,1171751,245716009,24577025,3,3904,128009,64017,7,183360704,942051271,288507466,619821456,729613975,60631205,283360553,24578050,3,3904,128009,64013,5,202964928,970605577,397715210,28513319,742403305,6021120259,7,7748544,8704012,640017,24576023,9216038,1536039,5184041,7,139445440,110470151,615550282,777467982,4343397,29289319,270629353,24577028,3,3904,128009,64021,7,223313280,11751753,109940044,970982414,35964887,26727589,205391977,25804869,7,5952,110407,11213,36817,134423,33639,24041,7,147134272,138417869,47901015,140570854,57882919,141992872,171588841,7169030,7,3456,24007,8012,16021,32023,8037,8041,4,59884871,585391561,16507735,1885607,172032133,7,100032,576007,320013,64017,768023,192037,192041,7,258736320,36130701,225987473,20441637,6185254,121756903,271924265,24576071,3,3904,128009,64021,7,135236160,191711372,221790357,32071255,71366373,6821926,19052585,24576264,3,3904,128009,64013,6,44684105,30138506,277554833,88735779,4693478,99676327,24576265,3,3904,128009,64017,4,107706119,63188621,251505294,45713317,8192266,3,1856,64009,64023,5,181833865,126024405,95845271,34502306,13341605,8192139,3,1856,64009,64023,6,118341325,67367888,669386967,41406373,37533606,51779817,1638662,2,2752,12823,7,109856128,55645516,169118807,3404261,25585062,31565544,64300073,1642758,3,2752,12807,12823,5,124224903,87004173,113553106,51542107,205731241,8192076,3,1856,64009,64023,7,118581568,13658567,114310860,44342032,165681175,81206373,132875881,8192129,4,1856,64007,64009,64023,1,80944845,172032514,7,100032,576007,320013,64017,768023,192037,192041,3,61546321,65484774,336853801,958464524,7,420288,1088013,704016,6144023,960037,768038,960041,4,144865687,10889702,10486311,175299689,3010562179,7,4452288,1376016,8384021,1536023,576038,96039,3264041,4,86963341,43146215,30684328,301208425,25805313,7,5952,110407,11213,36817,134423,33639,24041,4,278236685,200524631,14739816,138278761,3010561088,7,4452288,1376016,8384021,1536023,576038,96039,3264041,3,174850002,61805847,316568105,24577101,3,3904,128009,64017,6,50014727,315848906,496777489,556634455,151112231,62308905,24576142,3,3904,128009,64013,3,39772709,13852838,125092520,24578189,3,3904,128009,64013,5,337043021,1131024663,35899558,285171368,14605609,2007042181,7,2984512,4864013,1280016,1024023,384038,64039,2176041,6,46034377,107018779,99414178,2142630,2837607,66337320,24580367,3,3904,128009,64013,6,1588145031,395934473,272267662,43242005,868878231,205184421,3010560523,7,528576,416012,1760017,20544023,1824038,4224039,2496041,6,124454157,550369111,42503718,16677415,83093288,208977577,3010560080,7,528576,416012,1760017,20544023,1824038,4224039,2496041,7,52533184,224388812,334224144,257453591,14001957,38427046,172002857,24578193,3,3904,128009,64021,5,216581959,88909833,523745486,361435671,63237479,7168131,7,3456,24007,8012,16021,32023,8037,8041,7,37840576,192638855,765056394,409184142,54098907,22282149,28665383,24580369,3,3904,128009,64017,4,561914311,102119753,277319319,181929767,2007044352,7,2984512,4864013,1280016,1024023,384038,64039,2176041,6,72587338,52251925,20443429,13105638,103314984,12445481,6021121093,7,9382848,1088012,11840017,3072023,1152038,192039,6528041,3,61324105,225712842,7012456,10252,1,98,4,70840329,512123854,166387426,19797096,24578066,3,3904,128009,64021,7,40738496,345612295,55933900,48019861,195459479,40040999,90398633,8463,1,98,4,92787015,232408717,26567079,142101160,1032192064,7,68544,4416007,1664016,2240021,5376023,1344039,960041,6,334543943,353886409,247681870,150683093,168467095,32418917,958464144,7,420288,1088013,704016,6144023,960037,768038,960041,5,137179541,384442839,46772773,246283496,199673513,958464275,7,420288,1088013,704016,6144023,960037,768038,960041,3,64628173,89105879,117892137,8192066,4,1856,64007,64009,64023,3,39459173,7610790,97793193,1032194054,7,68544,4416007,1664016,2240021,5376023,1344039,960041,5,495372809,34832273,357915474,104741079,28957799,24576148,3,3904,128009,64021,1,33516565,9227,1,99,3,387290121,247757585,1724763,8465,1,99,5,64792969,130118666,127482705,21619302,5442919,10261,1,91,3,100022410,63629013,66820005,24576150,4,3904,192007,128009,64021,1,31728781,602112535,7,334656,2784007,640016,112021,672037,1008040,912041,1,1092390,0,0,13,1081401829,11647865320,363184741,5167620773,4305416872,4526675285,2717295976,11055310295,473418085,1223105000,2258172456,2860022313,1817344617,0,11,596149097,9734018088,494498918,37374399959,24151295464,2532948137,851540328,1371179430,1397062057,1677380136,71260713,0,19,5763236490,11247432360,4472120105,333018453,178214246,2306938216,7163868521,40476075479,6267274726,3420026343,6774654440,115709417,221751655,498637222,321841575,4025084329,372443624,3153074665,7151262313,0,10,844800845,4423099241,901588071,351036776,626050535,125389160,93301097,2311334313,1148221992,5408565865,0,17,23391179419,1139454797,6890718039,4251779944,557273961,24834974632,1627321425,20543329371,328033769,1388246758,1275156648,337492327,174307688,1043716518,154360231,999180713,1723284073,0,10,4388119373,27588654551,3136218598,2294269417,35621223,1171569000,691083625,376187302,2596137385,5538687593,0,15,2895344461,3011085143,803300197,669606758,6887437161,3974329384,34074281431,1360848357,3886056934,33277474280,8470463977,1934530921,8014666280,2613021225,7505812073,0,8,4389357032,96315814,337357223,2103929257,53553639,1864432168,1641110057,5951576681,0,18,7235535319,1743221221,220819942,17878094440,13120107146,7451857577,5461762893,2129630043,944042853,4421928041,23595099611,10266920680,303827303,631245223,1165355433,1795308009,248740392,4187884137,0,10,1100436301,10082596200,26620397015,133658086,8264582633,1062181224,558266790,204601767,330664423,676493929,0,11,958136999,571343529,3005416529,258958438,514565606,4496287208,64698727,430799270,493783529,5422877224,168524329,0,5,5608555341,74499543,113752423,348236328,2001615401,0,13,3827589608,2722517837,4461871959,2939347813,8195450327,1833342434,2922083813,1847346662,2625471976,94386535,817346921,2469644841,4560837225,0,15,21820039818,4724400807,1012081321,440574888,375743829,651330920,3793257943,7326696934,3509814759,1127680423,452794855,3133626857,1927678504,1581062697,4388002409,0,16,1820545481,470536657,2986037735,313922151,701346919,8500470930,771568807,22602929321,1653957992,6117778920,1151579625,13286565595,1255745896,643676647,3081947688,1566415465,0]
private theorem ok_21 : checkLeafNats true 21578 G_54 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,0,149232,4,11575706325061585552528,20683361988962442882115,98479312761733566336048,102910265185426923121752,26,384042,3,3904,128009,64017,3264069,7,61248,368016,272021,208022,368036,192038,240039,198,1,92,384025,3,3904,128009,64013,3264035,7,76224,176017,272020,208022,368036,192038,240039,384076,3,3904,128009,64021,139,1,91,178,2,71,95,8064098,7,598592,672012,160023,2304031,160036,576038,288039,1728081,7,118592,144013,240016,352023,144031,64036,144038,2304003,7,161088,64013,64020,384022,192033,192036,192038,1728005,7,46272,288007,144016,48021,368022,208036,144039,134,2,71,92,1152068,4,109376,192021,64023,64036,768100,6,24256,96012,32023,192032,32036,96039,1152034,4,109376,192017,64023,64036,384012,4,3904,192007,128009,64021,1152017,4,109376,192013,64023,64036,576009,6,49088,112009,16013,32016,192027,48039,147,1,97,153610,5,5696,102409,12817,38428,38433,768049,7,19264,32013,128020,32023,192032,32036,96039,212,1,96,19584113,7,623552,1632013,576016,7456023,1120036,1152038,1440039,242,1,95,217,1,98,20,2300682276,17351121,6474228180,19744928219,86745572,2236592614,3406885476,349860646,604509028,1424298855,552854609,491693158,978113831,1646847462,2542921436,1332717350,7020808164,3345287204,2058479911,31353319,2,23734016,20730561,52,110592256,7,118592,144013,240016,352023,144031,64036,144038,7,149408448,67773703,32303886,115324054,321402016,62296932,112265255,24577025,3,3904,128009,64017,7,172233152,236758791,155864777,419217165,294095191,298633760,86721255,24578050,3,3904,128009,64013,6,131640512,82106759,644132753,493656151,214322208,102458852,516096259,7,598592,672012,160023,2304031,160036,576038,288039,7,105321920,284589959,305188233,180853706,945247,451370784,160546721,24577028,3,3904,128009,64021,7,156008384,92452039,137561612,146954775,415619936,65585252,117670311,8261,2,71,95,7,45718528,110157833,106104909,95495312,238819615,182807713,66984678,49153030,6,24256,96012,32023,192032,32036,96039,4,169241993,82380945,323030802,49520855,49152133,7,19264,32013,128020,32023,192032,32036,96039,6,258492416,211760711,200470609,251470812,170887777,22223844,24576071,3,3904,128009,64021,4,706792522,44961173,232930391,55129511,24576264,3,3904,128009,64013,3,357214033,23866779,273508572,24576265,3,3904,128009,64017,3,448027655,248211278,228028951,8192266,3,1856,64009,64023,2,45411726,19002146,8192139,3,1856,64009,64023,7,53673344,56929485,83319888,485686423,45658908,110796004,24449574,1638662,2,2752,12823,7,80737152,64897293,17227217,235950751,39794144,70542628,72256295,1642758,3,2752,12807,12823,5,307371015,29318417,73291228,50834271,14342241,8192076,3,1856,64009,64023,7,12094208,296814023,32464969,178306764,173410704,471850655,107650215,49152514,7,19264,32013,128020,32023,192032,32036,96039,3,9168540,25530719,156261924,1253376524,7,623552,1632013,576016,7456023,1120036,1152038,1440039,5,91199175,288414609,610506775,18102559,37389476,3687490,7,5632,9607,27209,1612,3217,9623,4839,3,6887820,60037220,6458471,73730179,4,109376,192021,64023,64036,6,100932359,49003404,18232277,65683991,161543140,22936551,8705,2,71,95,2,84194637,117982423,73729088,4,109376,192021,64023,64036,3,309124039,34061344,184827684,24577101,3,3904,128009,64017,5,63010826,103873873,286415767,598405660,57341670,24576142,3,3904,128009,64013,3,32249485,540868375,106784422,24578189,3,3904,128009,64013,4,206338893,373949904,39754593,86592740,73730181,4,109376,192013,64023,64036,3,82710934,189734492,5599012,24580367,3,3904,128009,64013,4,908849671,174854157,398267223,211987239,8715,1,95,6,114838864,622357591,31447708,321413473,189654372,45640038,8272,1,95,7,95091648,303092172,264613584,15358615,290507876,10410470,70478695,24578193,3,3904,128009,64021,7,11436608,170964615,60105225,76335757,105361489,825871712,68758439,49152131,6,24256,96012,32023,192032,32036,96039,7,66563648,115807177,38355212,624081,212006422,7018337,4085094,8466,1,95,3,2125004,2299812,25265063,24580369,3,3904,128009,64017,6,937978695,149741065,651155850,91215900,283302239,186884256,73732352,4,109376,192013,64023,64036,5,142278791,4778188,17635031,45178596,14596903,73729093,4,109376,192017,64023,64036,3,170979163,13564572,6283809,10252,1,98,6,315296137,22499661,366583310,63737559,8596321,105282146,24578067,3,3904,128009,64021,4,146520896,185616396,23305680,8742550,8463,1,98,7,18233088,137473607,64602505,927733454,240247574,230416929,13700135,8256,1,96,7,35560320,410933577,25837197,151884368,17081889,30295908,36806758,1253376144,7,623552,1632013,576016,7456023,1120036,1152038,1440039,6,20318925,125785936,35903063,219069988,27455846,66215143,1253376276,7,623552,1632013,576016,7456023,1120036,1152038,1440039,3,140418519,158958052,9823719,8192066,4,1856,64007,64009,64023,3,400487442,42280294,16012967,10246,1,96,6,30657671,329360009,690961,197316434,111155359,80114337,24576149,3,3904,128009,64021,3,293996489,54486310,3093351,9227,1,99,3,131311185,89380643,29352102,8465,1,99,2,314050641,39307346,10262,1,91,3,88572565,41686054,53438759,110594192,7,118592,144013,240016,352023,144031,64036,144038,2,12020454,2377959,24576151,4,3904,192007,128009,64021,1,88787079,10245,1,97,3,367726858,60886998,25381734,110592536,7,46272,288007,144016,48021,368022,208036,144039,2,67395020,4931047,73728281,4,109376,192017,64023,64036,4,32405079,9401121,163335588,19389223,0,0,14,10422698459,6465823204,900997606,5369938535,241255061,1076560999,45962407,4991739221,1908778342,15598822871,2241652194,888383207,6351648540,256489764,2,105295106,75682947,8,2095887142,1405870948,6422812119,765347622,310003815,387680548,1539209510,470829351,2,40837250,507791104,12,3008791324,2183787302,25875556,933930342,17924560343,28579386844,2058421734,10093094684,9344313124,757487399,1720301862,242629031,3,139064130,67194944,152012353,13,5766062541,2015859174,724915021,1843962724,1598002199,4768060757,896574948,1634375399,342308647,3554957412,187742311,601671974,89557415,2,134445250,94856896,17,2360345062,7812510363,7365894939,4247556941,4686316375,10699821921,485213028,220484647,3987792987,783283302,1355039910,8119686625,3342554854,1891399783,207386788,99084583,751810983,3,97496131,236236224,194152705,3,171652196,8051291607,2611423004,3,420065730,342284288,49182273,10,2689106388,1843864230,3953959780,2641360213,758789591,2469869028,3124188647,4427286503,5077784868,114112935,3,172258626,355080835,14683009,4,100553190,1879065941,489035095,357861670,1,96492162,16,3852702160,3522585045,9974669783,2295656932,2299417063,6528336487,4580606797,2342781774,6925443931,27913372571,72602651,9718412388,10553566372,2442544295,2046007399,174254502,1,276992192,5,1477436070,509658279,36136383959,3293791719,38963623,3,368555778,431012611,77421953,1,1260500070,3,251749187,339312640,75368257,5,1122234983,96944806,72065959,2775221604,1812027684,2,51431427,60720256,11,2701001188,4251505318,508740429,770827111,1911981223,1494275367,1864173030,4964627943,623356007,2686404900,576240039,4,57813698,54915331,54848448,63473089,11,12466922135,289424213,1353773991,2567902289,6099489884,2690041185,281974118,15478986204,88110566,6809421604,548153447,3,113406338,166238659,2026112,16,6455443917,6312210903,11919557089,2117403108,156541414,1055372135,10719147105,211256422,8659465371,1251452070,3771495708,2641642971,1868682724,1992722529,476297508,69810663,3,2696386,17724675,363363136]
private theorem ok_22 : checkLeafNats true 21578 G_50 L_22 = true := by decide +kernel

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
  have hG0 : G_16.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-305, 1000, 1000, 1000, -2000, 0, 0⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨2430, -1000, -2000, -4000, -3000, -2000, -2000⟩ G_17 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_3 ok_3)
      (fun _ hG0 hG => split_step ⟨30, 2000, -1000, 0, 0, -2000, 1000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-1540, 3000, 0, 3000, 0, 1000, 1000⟩ G_21 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_4 ok_4)
          (fun _ hG0 hG => split_step ⟨-105, 0, 0, 0, 0, 0, 1000⟩ G_24 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-2140, 2000, 3000, 2000, 3000, 1000, 2000⟩ G_25 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_27 hG0 hG L_5 ok_5)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_28 hG0 hG L_6 ok_6))
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_26 hG0 hG L_7 ok_7)))
        (fun _ hG0 hG => split_step ⟨-160, 0, 0, 0, 0, 1000, 0⟩ G_22 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, 0, -1000⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_8 ok_8)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_32 hG0 hG L_9 ok_9))
          (fun _ hG0 hG => split_step ⟨1110, -1000, 0, -2000, -1000, 0, -3000⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-135, 1000, 0, 0, 0, 0, 0⟩ G_33 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨20, 1000, 1000, -1000, 2000, -2000, -1000⟩ G_35 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_10 ok_10)
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_38 hG0 hG L_11 ok_11))
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_36 hG0 hG L_12 ok_12))
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_34 hG0 hG L_13 ok_13)))))
    (fun _ hG0 hG => split_step ⟨230, 2000, -2000, 0, 0, -2000, 1000⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_14 ok_14)
      (fun _ hG0 hG => split_step ⟨1260, 0, 1000, -3000, -1000, -3000, -1000⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-125, 1000, 0, 0, 0, 0, 0⟩ G_41 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨2230, -1000, -3000, -2000, -4000, -1000, -3000⟩ G_43 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_15 ok_15)
            (fun _ hG0 hG => split_step ⟨-930, 1000, 2000, 1000, -1000, 1000, 2000⟩ G_46 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_16 ok_16)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_48 hG0 hG L_17 ok_17)))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_44 hG0 hG L_18 ok_18))
        (fun _ hG0 hG => split_step ⟨205, 1000, -2000, 0, 0, -1000, 2000⟩ G_42 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨660, 0, -1000, 1000, -1000, -2000, -3000⟩ G_49 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_51 hG0 hG L_19 ok_19)
            (fun _ hG0 hG => split_step ⟨-935, 1000, 2000, 1000, -1000, 1000, 2000⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_53 hG0 hG L_20 ok_20)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_54 hG0 hG L_21 ok_21)))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_50 hG0 hG L_22 ok_22))))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H2_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H2_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
