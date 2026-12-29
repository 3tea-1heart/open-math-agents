import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨500, -1000, -1000, 0, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩, ⟨500, 0, -1000, -1000, 0, -1000, 0⟩]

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
             0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1)
    (hExcl_int : let N : ℤ := Fintype.card V
                 let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
                 let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
                 ¬ (0 ≤ N - 2 * c 0 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1))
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
      ¬ (0 ≤ evalLin ⟨500, -1000, 0, -1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 0, 1000, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5) →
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
      · rw [hhp_iff]; dsimp only; linarith only [hi4]
      · rw [hhp_iff]; dsimp only; linarith only [hi5]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨500, -1000, 0, -1000, 0, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 0, 1000, 1000, 1000, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3, h4⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    rw [hhp_iff] at h4; dsimp only at h4
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4]⟩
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (24 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_3 : List V7 := G_1 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_5 : List V7 := G_3 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_7 : List V7 := G_5 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_9 : List V7 := G_8 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_10 : List V7 := G_8 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_11 : List V7 := G_6 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_12 : List V7 := G_6 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_13 : List V7 := G_12 ++ [⟨1080, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_14 : List V7 := G_12 ++ [negV7 ⟨1080, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_15 : List V7 := G_13 ++ [⟨910, -1000, -1000, 1000, -3000, -1000, -2000⟩]
private def G_16 : List V7 := G_13 ++ [negV7 ⟨910, -1000, -1000, 1000, -3000, -1000, -2000⟩]
private def G_17 : List V7 := G_15 ++ [⟨990, -1000, 1000, -1000, -2000, -3000, -2000⟩]
private def G_18 : List V7 := G_15 ++ [negV7 ⟨990, -1000, 1000, -1000, -2000, -3000, -2000⟩]
private def G_19 : List V7 := G_18 ++ [⟨-2525, 3000, 3000, 3000, 2000, 2000, 2000⟩]
private def G_20 : List V7 := G_18 ++ [negV7 ⟨-2525, 3000, 3000, 3000, 2000, 2000, 2000⟩]
private def G_21 : List V7 := G_19 ++ [⟨-95, 0, 0, 0, 1000, 0, 0⟩]
private def G_22 : List V7 := G_19 ++ [negV7 ⟨-95, 0, 0, 0, 1000, 0, 0⟩]
private def G_23 : List V7 := G_16 ++ [⟨-2095, 2000, 2000, 3000, 2000, 2000, 2000⟩]
private def G_24 : List V7 := G_16 ++ [negV7 ⟨-2095, 2000, 2000, 3000, 2000, 2000, 2000⟩]
private def G_25 : List V7 := G_14 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_26 : List V7 := G_14 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_27 : List V7 := G_26 ++ [⟨-325, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_28 : List V7 := G_26 ++ [negV7 ⟨-325, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_29 : List V7 := G_27 ++ [⟨1210, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_30 : List V7 := G_27 ++ [negV7 ⟨1210, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_31 : List V7 := G_29 ++ [⟨-2385, 2000, 3000, 3000, 2000, 3000, 2000⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨-2385, 2000, 3000, 3000, 2000, 3000, 2000⟩]
private def G_33 : List V7 := G_30 ++ [⟨-2060, 2000, 2000, 2000, 3000, 2000, 2000⟩]
private def G_34 : List V7 := G_30 ++ [negV7 ⟨-2060, 2000, 2000, 2000, 3000, 2000, 2000⟩]
private def G_35 : List V7 := G_28 ++ [⟨1810, -1000, -1000, -1000, -4000, -3000, -3000⟩]
private def G_36 : List V7 := G_28 ++ [negV7 ⟨1810, -1000, -1000, -1000, -4000, -3000, -3000⟩]
private def G_37 : List V7 := G_35 ++ [⟨-2350, 3000, 3000, 2000, 2000, 2000, 2000⟩]
private def G_38 : List V7 := G_35 ++ [negV7 ⟨-2350, 3000, 3000, 2000, 2000, 2000, 2000⟩]
private def G_39 : List V7 := G_36 ++ [⟨-1020, 1000, 3000, -1000, 2000, -1000, 3000⟩]
private def G_40 : List V7 := G_36 ++ [negV7 ⟨-1020, 1000, 3000, -1000, 2000, -1000, 3000⟩]
private def G_41 : List V7 := G_4 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_42 : List V7 := G_4 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_43 : List V7 := G_2 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_44 : List V7 := G_2 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_45 : List V7 := G_44 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_46 : List V7 := G_44 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_47 : List V7 := G_46 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_48 : List V7 := G_46 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]

private def L_0 : List Nat := [1000000,0,0,0,9,79433012625517476619421,106151875106821738906925,46778613836074919861477,58661540408912003177693,64743423565054636584037,28734622532548201385104,62610072825115799766232,91741591244615443428498,108819591539066233230448,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1152009,7,25792,128009,192013,128020,192022,192024,384034,230450,7,3136,64008,38417,12820,38423,76824,38434,1152026,7,25792,128009,192017,128020,192022,192024,384034,230433,7,3136,64008,38413,12820,38423,76824,38434,131,1,91,133,1,95,104846,7,2956,5649,35542,9816,2718,24033,16930,206,1,97,384017,6,2496,96008,32013,32020,96029,96034,166,2,88,94,230444,6,9152,25609,12821,38422,38424,76834,150,1,94,288048,6,30784,64008,32020,96023,48024,96034,71154,7,1036,6609,35543,12696,15771,5598,7137,21,313151522,9614496289,839746273,11677614999,11633320911,6357365713,2525197272,371885025,1247482903,1880040534,7959921752,4459775330,10483049880,3617473954,783537631,920536600,5882877467,7806953186,5889931170,18643666914,9420744802,2,98982208,83732033,48,24577152,3,3904,128009,64021,4,582290062,1204673815,34565793,544601570,24578304,3,3904,128009,64017,6,647749777,694096402,52238036,936209623,1000204248,549704674,24576065,3,3904,128009,64021,7,24272768,105795912,57535637,329627101,165822750,386410207,603495202,24576066,3,3904,128009,64017,4,135577039,258214609,30992468,151577688,24577154,3,3904,128009,64013,5,56760329,486834061,983739479,54752856,112376354,24577155,3,32704,64008,64013,3,231233054,55283359,63545953,24578308,3,32704,64008,64013,4,104365080,18591449,408931295,99153505,24576068,3,32704,64008,64021,7,319427912,96944205,409644756,35611031,607240280,696082201,366240546,24576067,3,32704,64008,64017,7,52565440,312762056,119098573,219645844,340907607,508472280,167275298,24578309,3,32704,64008,64017,6,21458240,446607432,246195021,224219861,85454614,124950361,8326,1,89,7,154415296,40214796,41107604,358029979,33140637,75679391,128692961,14745860,7,3136,64008,38413,12820,38423,76824,38434,4,22468032,177863885,137620880,95923617,8192133,4,2496,32008,32025,32034,5,195603225,15300254,42111583,58305057,218485218,4546822,7,1036,6609,35543,12696,15771,5598,7137,7,93931136,165998540,36620565,381990358,319426009,293391451,4041889,14745861,7,3136,64008,38417,12820,38423,76824,38434,3,26722637,20943064,300186971,24576263,3,3904,128009,64013,4,661632722,643244247,77344280,185864034,81920072,7,58304,64016,256024,576025,128027,64029,256033,2,57749272,103400674,24576265,3,3904,128009,64017,1,228722200,8714,1,89,3,143401359,332233559,192802465,24578059,3,3904,128009,64017,6,372614208,257514312,63822541,642620560,239566167,384821154,24577034,3,3904,128009,64021,6,437740480,282209489,133196884,393707543,364142360,99828770,9228,2,88,93,7,52763520,47877584,626053332,96431191,20959001,80598811,328179169,24578061,6,2496,96008,32013,32020,96029,96034,6,64936527,258392657,332155478,148362328,317628769,152360546,9221,2,88,94,7,41789056,152951497,288437329,6115029,111184598,159729752,252562210,24576142,3,3904,128009,64021,3,122669456,206234655,699593313,24577039,3,3904,128009,64013,7,107519936,158605832,259606475,21629201,818090198,491237912,901624866,4547083,7,1036,6609,35543,12696,15771,5598,7137,4,14379912,333915091,303643031,75594334,1638476,2,2752,12823,7,2474816,51505615,21887380,447834969,363875803,99298847,333165729,36865163,6,56128,224009,32020,96023,192024,96034,2,139527192,62628066,8336,1,93,2,105324695,121669400,14750219,7,3136,64008,38417,12820,38423,76824,38434,5,41574096,305628499,312266581,23849367,78138840,24583180,3,32704,64008,64013,6,111733260,87150543,4991185,303656599,580724056,570635490,36864139,6,21824,160009,64020,192023,96024,192034,5,252903816,375881235,255944151,58895326,235901855,10252,1,93,7,3151232,597587464,269697613,218895953,191678935,499854749,443548450,18432077,6,30784,64008,32020,96023,48024,96034,4,91826321,117106456,1197729,225061282,36864266,6,21824,160009,64020,192023,96024,192034,4,449392011,790200911,44799188,431267486,9219,1,91,4,68101779,157113246,8978401,97979746,24578065,3,3904,128009,64013,7,133113472,51737741,198438672,326847255,287676377,1499201691,1057925858,14750225,7,3136,64008,38413,12820,38423,76824,38434,2,11995606,238114338,8196618,4,2496,32008,32025,32034,2,299441807,86618331,8721,2,88,93,2,173511832,4060129,8274,1,97,3,185685080,505723233,426778594,8456,2,88,93,1,311576215,10245,1,94,5,18201408,340798857,268708369,37194777,142348322,12809,1,94,1,517615503,10244,1,95,5,230657624,228307097,100355547,158255198,257614815,73728275,7,25792,128009,192013,128020,192022,192024,384034,4,492880530,85429972,249470552,35744162,24576131,6,2496,96008,32013,32020,96029,96034,4,132610199,63363611,273089565,344873439,0,0,6,5595821537,2592658968,4617053729,8919569954,11734132833,6439450786,3,59067650,153232579,722330497,9,2652906071,19544753313,439825879,6606075352,49288623585,5115729378,2921690648,12733531682,5532010658,5,95600516,11326981,656718662,534978498,90480003,13,16271925847,92123992,332915663,40672510946,263648280,11181524439,10729362904,10805880289,2130904600,22342153762,2844817314,2857027682,3135830178,5,137254725,322665542,13569415,236465731,503303553,8,5062587480,41523209687,15362631137,41108415970,2636453406,3466135074,13017237474,344954978,1,967620614,8,4350390871,1195189144,8503186903,4409849313,9675355681,9796711970,19987802209,25974573154,3,3420999,10579267,473019649,9,44691186658,2592670936,9391236322,13338793432,9138128353,4567578082,16445011490,1686108257,1264396450,3,96140037,445488262,213838531,14,6369821665,65406788578,11856495699,3239294049,24110462168,2129851810,11595310552,12790511073,16971437592,37506332190,27573184034,23667124130,7612967010,7346935970,2,168084741,229903495,12,10543727191,18128511585,9475044194,12805498017,308430168,2161993175,5947303384,18481952226,16493987353,18534381089,6269916706,28679211106,5,38969928,206260928,35981893,19340294,455210882,2,11957466657,4975745186,3,149981957,323478022,11053063,12,2220630615,10422559586,3032081496,51324765345,3074586071,13941020120,2527208930,28656563745,12013844002,12882028386,493656034,19412400226,3,60777280,20775750,257951874,13,44915532375,5962671191,1658557538,35632919714,6653269336,2606486999,44151399896,8300529121,21687895522,723985944,18313553442,11535415393,17436993634,4,199504517,80877767,474827267,562254017,4,30468543969,1709995553,9200146402,15985240162,4,82861444,191916613,442534727,62278915,16,225837655,9642472033,4356612952,8211661666,10165625751,27078276063,21023208609,5108602146,27642435031,12952659416,42172954081,49405892066,1783297565,7137351202,1252189922,19217336418,4,30642244,154375877,117396743,158930435,16,3582243415,45237093327,8464327643,2842178644,10709795928,2947757147,37694825623,402613528,1156773346,8338519576,3305371170,5875422946,10566068130,9991907298,1755228257,11576858722,2,115223175,148339650,14,10567877207,4552078168,3567617048,4269757601,1586922785,11576735191,13248558552,26651403746,28553123359,7848146530,1248569247,21985957794,34765162466,17763014754,4,310989248,121455239,266350018,344610435]
private theorem ok_0 : checkLeafNats false 21658 G_7 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,0,74961,6,88420598028973705147444,133233355108944054522976,76971448023612303553751,63488863906110867502423,33865574319618349591946,22170559745847100804538,19,768001,5,68288,128008,64016,192034,192035,384018,3,32704,64008,64017,384036,3,32704,64008,64021,320073,7,5952,96014,64023,32024,96033,96034,160035,32108,3,64,16010,16014,448090,7,7232,64017,128023,64024,192033,32034,160035,2688044,7,85056,256012,448021,192022,576024,384033,1152035,64009,7,3008,6414,6422,12824,6433,6434,32035,230450,7,3136,64008,12812,38417,38423,76824,38435,2688026,7,85056,256012,448017,192022,576024,384033,1152035,576033,7,14272,160008,32016,96023,192024,96034,192035,131,4,88,94,98,99,133,1,95,142,4,88,94,97,99,307217,7,6848,51208,12817,76823,76831,38434,115235,166,2,88,94,150,1,94,384052,6,2496,96008,32012,32021,96025,96035,206,1,97,19,523710488,7963697939,3222237987,574411672,21998879715,3502621784,836838499,11002021089,685159765,1996334552,2826167775,1684444641,9439892962,1940723224,8141039138,10718045731,4586023011,320108706,3007531235,2,420613376,94143233,44,2049152,3,64,16010,16014,4,262996885,957395415,43986271,262618017,28674304,7,7232,64017,128023,64024,192033,32034,160035,4,49448337,76052952,50845538,433488355,2048065,3,64,16010,16014,7,51901952,359369800,245692624,211384085,46791127,36633,773124899,28672066,7,7232,64017,128023,64024,192033,32034,160035,7,68644096,970049102,771283281,240280855,705271256,167801506,561488995,20481154,7,5952,96014,64023,32024,96033,96034,160035,7,1043028622,50711313,826316631,83078040,366118945,180134370,495122531,24577155,3,32704,64008,64021,6,99871887,68528342,340158744,257439518,394614690,74605987,49153156,5,68288,128008,64016,192034,192035,3,53014168,208845281,278801443,49154309,5,68288,128008,64016,192034,192035,5,9202376,48194899,152748888,270907234,466580451,24576069,3,32704,64008,64021,7,136040000,251243528,51867345,140935061,310959001,133721247,118992098,24576068,3,32704,64008,64017,7,150100032,233001416,62045644,106939856,104394711,161936473,186464803,24578307,3,32704,64008,64017,4,33809999,316597208,89717793,51972962,81920070,7,78656,192017,128023,256025,128033,320034,64035,2,27581720,13057763,8327,1,89,7,118655488,104712716,101938965,102477846,232527711,26020961,329518754,36864261,7,14272,160008,32016,96023,192024,96034,192035,3,8466131,93226519,131556504,24576131,6,2496,96008,32012,32021,96025,96035,7,73893056,543159112,63531797,98346585,351459038,52813535,520018339,14745863,7,1856,12808,12812,25617,76823,38424,38434,7,138263104,108582926,74817041,5567061,44445463,31443417,43003683,14745859,7,3136,64008,12812,38417,38423,76824,38435,6,32715520,190924424,105791505,25950486,354752415,323924963,20480264,7,5952,96014,64023,32024,96033,96034,160035,5,42525648,786917207,85925592,196036578,486175651,30720073,7,28608,16016,64021,48023,96025,48033,96034,1,140291491,28672266,7,7232,64017,128023,64024,192033,32034,160035,2,364059985,384335330,8715,1,89,3,406148623,487611095,190888290,28674060,7,7232,64017,128023,64024,192033,32034,160035,5,249069120,158435016,93948364,346869399,240015641,2049035,3,64,16010,16014,4,275459968,195098705,68520665,168125346,7373837,7,1216,6408,12816,38423,19224,38434,19235,7,585192590,214100369,368653207,414865944,153170977,290201122,387631587,2048142,3,64,16010,16014,5,72960142,247299221,28398303,708260897,486692003,20481039,7,5952,96014,64023,32024,96033,96034,160035,7,220046272,751064776,349548497,259929622,261865816,109282594,481197859,14746124,7,1856,12808,12812,25617,76823,38424,38434,6,167113032,198015951,236865683,117251671,122892312,255523490,1638477,2,2752,12823,7,50627072,428087880,113657164,11535377,208102425,18631134,129634722,8326,3,89,98,99,3,90890207,192451938,250892387,14750220,7,3136,64008,12812,38417,38423,76824,38435,2,181072727,227684383,49159181,5,68288,128008,64016,192034,192035,3,174461964,3321747,31006551,8192140,6,5824,32010,64023,32024,32033,64035,6,337888392,1569021459,337613079,189305880,660552162,300727843,10253,3,89,98,99,7,6295808,224639626,398873422,12248849,36090007,17197784,175217378,8192267,6,5824,32010,64023,32024,32033,64035,4,84861000,748715855,287404951,133957730,9220,4,88,94,98,99,5,645050120,46112339,270741975,14525080,480671330,20482064,7,5952,96014,64023,32024,96033,96034,160035,7,203072064,429046344,135523788,80933265,282978647,103751448,875545571,12817,4,88,94,98,99,3,94361367,471451810,119008291,36868624,7,14272,160008,32016,96023,192024,96034,192035,3,75423116,69827672,497940579,24580619,6,2496,96008,32012,32021,96025,96035,4,617714319,153813463,156278616,200365027,7373328,7,1216,6408,12816,38423,19224,38434,19235,4,297105,139198296,376126753,390911523,7373065,7,1216,6408,12816,38423,19224,38434,19235,3,100187167,12394658,234429027,36865042,7,14272,160008,32016,96023,192024,96034,192035,2,35613208,175636833,10243,1,94,1,57920674,12303,1,99,5,227483724,41846737,24810007,226139032,378242339,0,0,6,17142994401,39880239011,21525166177,11491174562,81983309987,40083175651,2,867050498,367973057,11,3076432993,606926243,5568480737,52201149922,1159743007,22669792802,19742967905,75856410722,45254998115,51690469539,9066035427,2,45847747,615324932,12,845731160,5733086562,26796197335,374568479,8786335265,2230347299,12768315299,13626284003,13502404705,15386122338,39178500195,7593023651,2,127040322,398999365,10,15480980577,14581351843,8804156888,5017519586,5713589790,14854190625,21654484515,13683242979,49323415715,26510780643,4,115180099,579790528,491252868,63737601,8,8196162531,4090631639,20567479768,8834184674,5962159646,9361380899,1739946146,3264096419,3,115226432,298510660,220942981,15,8548057891,1921479586,2243405154,1521083863,21264369112,26951693794,3414095385,8666867233,16712959523,27602847651,5784483810,804210785,4575086690,5410461795,23936219299,5,157004288,136853506,106718852,762687749,132535425,17,1651409441,622531340,7731704591,36339549267,60528178392,1003607265,1330931107,5604996567,2695206370,3362149919,10620261923,6400296929,21246380003,1131354210,11705215138,24643131555,2430699747,2,5128130,162952069,16,14300758935,21178242275,2344826199,7562929496,7720764770,16846595543,24719807969,3808953881,2814440991,24450623009,31899362851,7960942563,6554720353,23859243106,21379770467,9915914403,3,270601219,105368324,699785861,7,17884710369,6521062942,3811259939,5774362722,3877140642,19904854179,18833492195,1,62647296,13,12737352482,5815669539,9866867683,13678736856,4431717857,12790670879,14236218913,19262182946,44868081187,31484721059,26793257058,14629390435,1072072867,5,121372867,27248832,190195650,88162308,636269637,15,4790612515,7148680152,10623542243,1188271191,15585055842,12313605591,14472353249,83789282,9011099166,5675763234,25274521123,24224393123,15259273313,9019144354,29958867107,3,244789120,362938370,55123780,6,35469940194,7153337890,22283806243,37720242338,42301728931,8537704675,2,16629699,612474437,12,505725719,37997188067,18972996706,3288851928,10391266847,21399545378,47725516323,30970464163,8160917601,2836146274,5044369571,12197775587,3,218194370,276359301,63976193,13,28700435416,39186084834,2839618531,32437523681,2655999447,9572300248,2917225953,3618231838,2947765794,50774693411,84917483427,13086824610,5319198883,4,412662784,520134338,52826948,865968261,13,1185756066,5022172120,8622310371,2689267107,20380571106,967706142,40870053411,2758166433,52297078691,3726915682,5894871202,26620483747,25041037539,3,375673920,154894661,333907265]
private theorem ok_1 : checkLeafNats false 21658 G_9 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,0,0,21,19201,7,1792,1613,1619,3227,1629,1631,1634,128018,2,11968,64015,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,89,91,96,19244,5,1088,1609,3221,4832,4834,19209,5,1088,1609,3213,4832,4834,153610,7,13632,19209,12817,12820,38424,57632,19234,128012,6,10048,32009,32025,32031,64032,32034,102450,7,3648,12812,12815,12819,25626,25627,25634,19226,5,1088,1609,3217,4832,4834,48082,6,1024,16009,16026,8027,8029,16030,80033,7,3392,8013,24019,16023,8024,24027,16034,131,1,91,133,1,95,142,1,96,166,2,88,94,17969,7,4819,4183,5403,3037,1822,607,7202,150,1,94,25,2150551583,2110873634,3243115096,3414209119,3079431010,3235275672,20795405215,6283936923,33301718178,409974111,2402133344,13462959458,3334542745,1135785373,1627395486,348321311,2298328608,1193219618,14741493343,815326882,3503236827,1877813150,11317512096,253917090,68057120,0,42,24577152,3,3904,128009,64021,6,558597641,155497290,358062613,904415897,173560094,853426914,24578304,3,3904,128009,64017,5,449555273,289333521,491807767,587337368,402994722,24576065,3,3904,128009,64021,7,86787085,255997012,553158101,684781917,87254878,872172960,124509666,24578305,3,3904,128009,64013,3,38418775,480447960,772865309,24576066,3,3904,128009,64017,7,80363520,46702989,297923025,344245848,310112670,105721696,267051746,24577154,3,3904,128009,64013,6,115005897,247596238,381585303,131071832,685914461,658564194,8193155,2,11968,64019,3,31869336,203043871,242330018,1229956,7,1792,1613,1619,3227,1629,1631,1634,6,312787415,527355867,204070685,113903006,150629343,265021602,1231109,7,1792,1613,1619,3227,1629,1631,1634,5,412032727,102879512,225307355,587715167,183788642,8192069,2,11968,64019,7,118862656,143634253,47556241,443190675,61657048,318934877,181567074,8192068,2,11968,64015,7,212932556,596568205,1106725007,439994773,138327575,91271385,147914082,8194307,2,11968,64015,6,82630221,468726483,118099417,292033947,164568286,169101346,12288070,5,12992,64009,16012,48023,48034,4,153741399,363578520,744048990,341067362,24577159,5,3904,128009,64013,192025,192027,1,4032155,8328,1,89,7,1650752,1874431438,961218705,244138773,95257690,298931291,566712159,8265,1,89,1,172142231,5120261,7,3392,8013,24019,16023,8024,24027,16034,5,43543761,104856914,112739611,16263008,87674978,16384131,5,11968,64019,64025,64030,64034,5,111895959,92688792,328038619,372310878,88493730,8266,1,90,3,106462097,228124562,61161115,8456,1,90,6,94865280,156057289,56641105,248655957,151554072,99525082,6553859,7,3648,12812,12815,12819,25626,25627,25634,6,631817868,553251853,76867477,347227675,91753887,78846370,24576267,3,3904,128009,64013,3,416689353,10192786,591046178,24576076,5,3904,128009,64021,192025,192027,2,62007640,16784610,1228877,5,1088,1609,3221,4832,4834,1,191773,24576270,3,3904,128009,64017,1,365973073,8719,1,89,7,215531537,331104468,208362581,64097497,146585562,661488735,89748898,24577039,3,3904,128009,64021,7,265561536,469484425,186456909,372049620,131648792,533641689,690052123,24578064,3,3904,128009,64017,6,351338944,68209301,293472539,539997853,658408990,135794594,1235985,7,1792,1613,1619,3227,1629,1631,1634,7,6912000,460501777,1269658322,1051312917,142136858,301573789,27493090,24577042,3,3904,128009,64013,7,1531907533,1474536655,1008793233,1540370901,40328984,571324064,97385122,10243,1,94,2,114881472,33787808,9219,2,88,94,5,7497101,13452878,76625173,149022809,123665823,12307,1,96,3,11663561,161498702,8028952,1150993,7,4819,4183,5403,3037,1822,607,7202,6,24545997,37525144,252507355,78413405,77152095,141279714,24578068,3,3904,128009,64013,7,321065024,45536204,8526933,292773595,258700638,369125088,659119842,12289168,6,21568,80009,8012,24023,48024,24034,3,235830936,16201309,339282207,8720,1,90,7,85116941,534794772,862468757,9967832,43337881,85935771,293698402,6558224,7,3648,12812,12815,12819,25626,25627,25634,3,117536341,7634392,458133785,12288144,5,12992,64009,16012,48023,48034,4,106293528,54625693,280852895,285683170,9837584,7,13632,19209,12817,12820,38424,57632,19234,2,307569998,20735138,12811,1,95,3,90539282,30264923,11605282,12288271,5,12992,64009,16012,48023,48034,6,361683159,769583771,178907229,795318046,98798431,536715810,0,0,12,6076109397,4636300578,2549638485,3512898903,10377848152,2602214937,258586143,13898585634,2411824802,17276696283,5071328994,5481547938,0,7,577803345,29210797599,1198929442,15637886882,35401111519,18403268578,15848040610,0,15,1371476002,14690226761,13249028894,5014897506,859043157,2648208734,1300190562,3390551518,5464466968,6240179742,9552533024,2307483170,23202604642,16101689376,11826210978,0,10,70422562,21975818825,5964149346,2963063906,5105223000,182109538,850605600,3251443234,6304081570,15828879074,0,10,21210841673,3508851298,11579405406,784110882,1877325337,3526743581,13840885279,5413869410,4476913570,196274208,0,12,35344400969,6119744074,18455483018,7937708962,1456195031,5977974301,12850017890,7197521757,4933400418,5973452702,2634729376,3899840674,0,15,7193232024,16495592222,3031925845,1096324194,4847326552,4966937950,12156757410,12749350366,20685227544,52588738078,325211680,6046369314,57871562654,22501242786,5240125602,0,17,22173360713,39986688670,1450984287,3065926559,132572503,836441432,308774359,18602431961,12090320350,6009992728,11329586719,1745331746,1677240162,12808628126,33140226015,17310492642,6259407010,0,16,12043809353,4466905678,12044345954,3112452962,5317591950,22295757727,1217377361,16523105426,2388321570,593655125,20567487906,368973342,8067851995,9114560479,462690336,390150306,0,15,38346101321,1825337944,8533201504,2852954722,4385100693,3190215761,3124053083,775841119,3052602722,20069750231,5721069016,10273617503,490559074,256927394,1925384034,0,21,27626123849,25042256535,15983932056,1220899666,1344267106,505402453,7810929752,11173917785,4459652190,46644597906,20536439958,41497732255,8162567458,2347693474,21418800599,21160535512,4546659864,26131396315,15780853470,33452500703,7322281698,0,14,18133070409,37158670926,10041451103,10058138210,16979432290,1663165336,368874590,7951000731,267703639,268944856,4474463768,414025250,5982037723,21420328994,0,16,333582370,60420530761,2200330909,6897693343,1626645282,5066543966,24909001634,19438564510,3049202978,1467209047,1226241368,19438581207,4458731033,1784776290,256927394,13480986592,0,21,15201198665,2682475096,14959150162,565154903,17265489042,6994130072,19992204448,2798966114,7523509654,2432963995,14276789719,18665207262,4196820509,1955673819,5703685854,1105733346,379971426,2106218398,20309051295,4416710562,1591683042,0,23,845332514,26895041097,5011346006,5579846496,322560866,18386388128,22185301,3459913048,22346331487,4704310626,613832096,8700425687,5099210264,10882745945,2806531746,27971380958,511313758,662808418,5405644703,8263804895,4002047968,6086485986,4692666402,0]
private theorem ok_2 : checkLeafNats false 21658 G_11 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,0,0,11,44451843953575982845055,26155092881592943728010,104357094741563246056518,62529283802702433797622,79649859301819721762069,137119850616413569842410,63310108107349584633300,109941741495615083449567,40942232750902183249225,106084055066970604819490,63046914151383633624203,21,640001,5,59712,64013,64027,64031,64033,1920018,6,169152,64012,256017,192027,192030,192033,320036,5,27712,64021,32027,32030,32033,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,576006,7,15936,32012,32021,96022,96027,96030,96034,230409,6,7488,41613,3216,38432,9635,19236,131,1,91,133,1,95,142,1,96,166,2,88,94,150,1,94,198,1,98,768017,7,23744,64020,64029,32030,96031,192033,32035,240033,6,10752,8013,8016,48024,24027,72033,3456120,6,175552,896009,128012,960023,192036,192037,209,1,93,225,2,88,93,177,1,97,6144010,7,443328,64017,256020,192027,1536032,1344034,960036,17,668639269,5169635937,13129376417,1311339365,2902336549,2525004897,426316900,643835160,6477223326,1450247639,5063239137,8695178782,9435215391,4470433701,98457637,2606450853,421574885,4,123366336,38266433,93330370,70131011,51,24577152,3,3904,128009,64021,4,181820297,411800270,30397335,289445529,24578304,3,3904,128009,64017,6,33314505,260704010,262177681,812364183,62459160,269037476,24576065,3,3904,128009,64021,7,35007309,60947215,309590164,644603925,176802007,166529314,147040867,24578305,3,3904,128009,64013,7,152800137,81769292,58965777,93056596,67707802,516104221,151651108,24576066,3,3904,128009,64017,7,1650880,475280651,615097615,100757845,269491158,342554210,79652197,24577154,3,3904,128009,64013,6,63401033,344452813,547866574,575695447,117296920,78379749,20481155,5,27712,64021,32027,32030,32033,1,78625886,40961156,5,59712,64013,64027,64031,64033,5,237916879,81115547,176952542,220000929,2468324,40962309,5,59712,64013,64027,64031,64033,4,44239893,24158425,113464351,3033953,20480069,5,27712,64021,32027,32030,32033,7,125614592,127519693,72204625,80847641,82613338,56337947,460769185,122880068,6,169152,64012,256017,192027,192030,192033,7,580265227,7518413,570552212,589119445,371293914,69644381,119519205,122882307,6,169152,64012,256017,192027,192030,192033,6,26285440,144901323,29804624,54120597,93563158,74764571,221184070,6,175552,896009,128012,960023,192036,192037,2,111842072,42526821,8327,1,89,7,111758144,368627915,79199249,25697811,62129945,75652382,210151842,15360261,6,10752,8013,8016,48024,24027,72033,3,187922637,163095438,15488229,58982531,7,24768,51212,89621,76825,153630,230433,38435,5,134616143,41283414,336148510,142269025,33928933,8455,1,90,7,138923136,64498763,975376,74098837,241948951,65256034,9260707,70656259,7,20736,208012,16017,144026,264027,264033,48036,6,1282229515,240778892,308530069,203867681,120849058,7290083,8712,1,89,6,76071569,41733908,325156503,98002456,174018139,135083105,24577032,3,3904,128009,64021,6,358156160,61222033,74982484,522601953,34384291,79118949,24578057,3,3904,128009,64017,3,301430528,266711565,68978404,40967178,5,59712,64013,64027,64031,64033,7,9248384,76890889,53125516,3608405,297952,296724834,69936549,24577035,3,3904,128009,64013,7,126744384,641988299,1018218895,170458901,255451552,57319139,85690084,10243,1,94,2,66523456,27677476,9219,2,88,94,5,108638794,117798545,79249752,15627808,5912866,12298,1,97,7,31671488,116150921,61797900,34528084,73980640,8511012,274405,24578060,3,3904,128009,64013,7,168165312,4169169,345365205,607368539,73824670,72494561,222825573,8713,1,90,6,104529175,245042584,248209691,72258462,178286111,162210209,70660617,7,20736,208012,16017,144026,264027,264033,48036,6,92968080,257982037,140082839,94326047,64786785,9884773,221184137,6,175552,896009,128012,960023,192036,192037,6,682278167,374663320,189299867,751229918,230077471,18906081,221184264,6,175552,896009,128012,960023,192036,192037,6,299150287,243040791,333195291,219055453,448531614,227472033,1638474,2,2752,12823,7,77381760,55776977,73516437,58474713,179044314,112512091,87547362,9226,2,88,93,3,74964877,5637667,24744612,8717,1,97,1,403437898,58987016,7,24768,51212,89621,76825,153630,230433,38435,5,101374673,103175892,97686551,101626520,96382369,10250,1,93,4,7943680,113825491,115864095,64609569,9220,1,91,6,73175820,206302543,89695633,114158102,56363608,61861474,36871175,7,15936,32012,32021,96022,96027,96030,96034,2,100492318,118814944,10245,1,95,6,77090389,252886040,54384409,167805022,178634975,210393121,49156619,7,23744,64020,64029,32030,96031,192033,32035,2,227271320,106037541,24576142,3,3904,128009,64021,3,406276745,283533781,242206693,24576271,3,3904,128009,64017,4,398602634,246851089,67384983,196713432,8336,1,95,6,305732617,281165,60959502,12103702,184436959,6375845,8716,2,88,93,3,11557001,64635217,31519012,8721,2,88,94,2,61207256,81397797,8722,1,94,1,32922084,49152132,7,23744,64020,64029,32030,96031,192033,32035,1,14767713,15364620,6,10752,8013,8016,48024,24027,72033,3,83336792,94946144,88675941,12814,2,88,94,1,18921304,8723,1,98,1,9796836,8276,1,89,2,26467982,14057381,0,0,3,10201593374,2587293215,3037988389,5,72567940,124981440,376734533,1476270534,986036419,0,4,45991879,349689544,132297666,1639210883,10,602858277,240272485,12350141656,267969880,253580644,9801913815,12793271838,6683096613,5717153701,616847653,3,224359945,424211718,99216131,2,6850061854,177420453,5,54192519,22887424,42278657,240939842,61383747,6,2714321495,765522533,1227085285,2314778143,3253208608,939604133,4,547185668,53636362,136764933,1010312,11,1113055817,3354133074,10981024919,970515928,6406350305,2431309341,6553003551,14972449,3703768613,3567515365,1926228065,6,484500292,8270791,278343681,385841606,2909826,236838915,11,1866605336,5877150805,3261518942,6162277912,1516828192,9557796389,14123382688,6569461668,15476651941,2271000548,4185155685,3,119166983,578972993,319245832,16,18774827593,12723679831,4319601240,4137427797,1360520293,7314167128,5908190559,2446456161,4873590231,5307409893,3575232032,3094496803,1459775013,4870424543,3402315877,664090981,3,373106377,43817991,56092738,3,71136357,2117350949,2297915429,5,14077257,56057991,345905217,602474566,152635458,10,4387897929,29690524306,49251237,344777809,1957692824,20088669726,582862367,1322399265,143037989,20605285,7,190374215,32134976,180436421,72530369,40923208,962177222,59299842,11,14624567881,2962879077,5625553745,3259368274,9642152920,2647704673,6722983383,32728549,16205952545,3255064548,179186021,6,218235913,17776256,206147973,67000193,557763334,48457411,2,1763632677,3457177637,6,149230532,21789898,14693056,183610949,393518913,255773510,13,17838539337,4928561765,16275931790,2335924887,279736997,1012606296,2324632933,469857752,299697632,5442201113,8197940767,1160463909,1215572133,4,42067845,193537601,558247238,409110787,9,3573359697,487253076,13862073435,1035965861,15833052696,40497563166,8250873377,5210863141,480872485,6,10243913,198236420,117910848,66861061,141592520,1005868102,13,154268233,2361529239,12360389848,18526491871,5949961559,17804174687,1931461985,218560024,9969395230,15269725727,3551475685,149067813,384047269,5,32492681,304099204,761382534,246800386,40729795]
private theorem ok_3 : checkLeafNats false 21658 G_17 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,0,10,61482376282938691566661,95440351442238969206041,81238605474965909830698,63884589294395069074463,142778699246265801710772,1822720805875184989235,96481571259997457794120,43333995485964823153708,9962114126602886241881,127474395171346570069283,22,384108,3,3904,128009,64021,131,1,91,133,1,95,384090,3,3904,128009,64017,320036,5,27712,64021,32027,32030,32033,166,2,88,94,142,1,96,230409,6,7488,41613,3216,38432,9635,19236,384073,3,3904,128009,64013,1920018,6,169152,64012,256017,192027,192030,192033,150,1,94,1344052,7,38592,128012,128021,96030,288033,96035,192039,4992006,7,226752,128012,320021,768022,192027,1344030,384037,921644,6,30528,25616,140821,153632,38435,76836,2304116,7,15424,128012,192021,128023,192035,256038,896039,1305650,7,36288,256012,64017,76827,537633,76836,115237,2688017,7,90048,64013,256020,192031,576033,192035,384039,640001,5,59712,64013,64027,64031,64033,25712,2,2752,12823,240033,6,10752,8013,8016,48024,24027,72033,8832097,7,133056,352013,640016,768024,3360033,960037,1248038,143480,7,7616,5132,2581,20503,7715,15396,20518,24,751816734,136986657,232742947,6302593814,1556087649,7931040673,2299610147,6851572830,9312044193,382624981,11814454503,2447226206,3099649375,1226466659,828605859,1380185508,4290110945,3240015780,1520342950,2229454948,3916212325,917555427,2157996263,40155428,0,47,122880064,6,169152,64012,256017,192027,192030,192033,7,552714316,466220944,1343027794,571075862,454692513,17024931,1012182311,24577025,3,3904,128009,64021,6,370229888,56104337,416471828,532066711,375452385,69551655,24578050,3,3904,128009,64017,6,332019392,334030229,219056470,73531299,200816612,1728715239,20480067,5,27712,64021,32027,32030,32033,7,142101568,173825616,182179860,193644182,37224600,77834465,472477543,24576068,3,3904,128009,64017,7,537279180,656501901,635803793,116795555,187386148,22806246,579471719,24577029,3,3904,128009,64013,7,233113792,344059148,203131088,436456993,119112675,56480100,73378982,565249030,7,133056,352013,640016,768024,3360033,960037,1248038,6,63861263,59302097,46733588,386636577,56474148,26617701,116736263,7,17088,64012,208017,624023,240024,192033,144037,7,136331200,94615121,177494165,147952480,52947299,80895141,244316583,147456135,7,15424,128012,192021,128023,192035,256038,896039,7,164933376,25898445,48825108,107193120,10409060,13085477,116036839,86016136,7,38592,128012,128021,96030,288033,96035,192039,7,182110860,298973837,18560272,388589534,108199649,10737700,50949093,24576073,3,3904,128009,64021,7,324451980,248534093,306623253,260767459,22567396,56236709,105301094,24578058,3,3904,128009,64013,6,263040512,172876053,720625558,474098270,99418529,88215204,24576139,3,3904,128009,64013,6,148267277,11954254,128830943,568565601,85102947,388701798,9224,2,88,94,7,7726848,78695500,45879889,445275222,333461857,20766883,290136743,23962754,7,40256,25609,9616,32021,48036,14437,57638,3,81029397,265879832,112112295,1638470,2,2752,12823,7,23639808,49685452,55272725,72791704,350306014,4399589,269976231,9175170,7,7616,5132,2581,20503,7715,15396,20518,4,54493973,274741471,205060193,379398247,9175116,7,7616,5132,2581,20503,7715,15396,20518,1,47693025,83563010,7,36288,256012,64017,76827,537633,76836,115237,4,265579221,384683937,66097891,187678375,9175297,7,7616,5132,2581,20503,7715,15396,20518,6,491788943,129905684,123383126,523080030,421578785,401846247,40967174,5,59712,64013,64027,64031,64033,7,29747520,277019217,415327381,180959395,124315492,208999397,280971174,29491341,7,1088,51213,38420,25623,38435,51238,179239,5,152461517,23519828,356990049,9302692,151507493,83558664,7,36288,256012,64017,76827,537633,76836,115237,7,74261760,33073037,168197774,35423505,52853283,110621284,375790887,122882312,6,169152,64012,256017,192027,192030,192033,6,376275987,219988950,313555294,83335967,151038369,2590435,15360259,6,10752,8013,8016,48024,24027,72033,5,41514963,38408341,14807327,343199521,165342311,8718,1,91,2,193889,5448932,24578313,3,3904,128009,64013,5,129618514,596887265,54935908,38978213,343934118,24576271,3,3904,128009,64013,2,293046285,86955749,40961152,5,59712,64013,64027,64031,64033,2,178177633,25462884,147456513,7,15424,128012,192021,128023,192035,256038,896039,4,106247569,97145748,102895137,808947431,9216,1,91,3,495868882,136759265,98060518,172032128,7,90048,64013,256020,192031,576033,192035,384039,3,57084753,31283875,27992036,10243,1,95,6,10791056,12832149,4582680,44908127,146971681,110375527,172036613,7,90048,64013,256020,192031,576033,192035,384039,3,64899872,20835811,79638948,24576144,3,3904,128009,64021,3,186818659,76923492,256591398,24577169,3,3904,128009,64021,3,554844757,54580513,44490467,147463169,6,177344,256009,128016,64021,768032,192035,2,62216081,59508961,8274,1,96,2,1095396,57796902,116736514,7,17088,64012,208017,624023,240024,192033,144037,5,7568269,94990488,83318177,61050085,128682599,24578321,3,3904,128009,64017,4,191902858,12138833,323270884,287726310,24576275,3,3904,128009,64017,2,72821137,169197989,15364618,6,10752,8013,8016,48024,24027,72033,4,16145612,88482336,56348131,115893220,8724,1,94,4,34842898,109831780,5197989,4513382,23961674,7,40256,25609,9616,32021,48036,14437,57638,2,31659411,53178785,12815,1,95,1,53724006,29493254,7,1088,51213,38420,25623,38435,51238,179239,7,11585984,73393488,108931668,189753697,46927843,64309220,28004262,8341,1,95,2,102561699,69812582,0,0,11,2341024612,8226694502,2625217953,890070563,8134596519,251250721,1159080036,818890981,2473867557,13088962855,1960319398,5,48610432,98202433,17337922,252289923,257594564,3,7653999718,3871295011,150198630,6,114141952,1186280325,149066114,15991747,152743238,54557255,5,775755299,5774985124,1447110691,890062945,2267793830,3,221352386,52847430,432661959,5,1175323747,410600548,1407150309,2008537382,2752653734,3,9224069,320806406,74095559,7,1850365475,93464484,5196060773,1317787876,205240614,7756364071,1771014566,6,528106629,183246977,293408003,236852038,233416388,60946184,11,1108714785,1310672167,1470387617,1290220966,13822879143,12193634273,13368141921,8829745253,23753922663,1541601508,86481125,4,347789121,156318146,57211014,398355272,11,18463941589,1088853348,1115698533,4578047518,4816631841,4802136103,1416804451,966101092,1914083556,501938405,2973665575,4,301840005,449420610,132463942,1509744776,16,14079689382,600642339,1746514726,5263598488,196650086,8035792223,287786343,5377697315,7240537638,2550294435,2584852455,2260658275,239392999,1178016036,22849830,4045355430,4,152099842,207648835,192902918,159708295,6,895988836,1672406563,12400605217,751560932,155191588,136423846,4,183257344,91128966,53079943,503339976,16,22743327399,1612440405,1782125412,2033767505,11324830884,1364555040,3916821857,508532070,1285903907,2296297374,5056890851,15003289633,495630565,543242471,457271589,2975209894,3,26416640,139234881,140183111,11,19075158694,7455400929,4647052385,903218276,299050086,81012644,10028939364,146131173,778254566,11790514471,4331301286,5,207124681,182687045,516727937,56861378,401945351,1,1240885606,5,211134592,49810757,96129857,102112066,8562311,11,33573626529,1883198247,23110500,5724136807,445486627,646428644,3865950308,982558949,1834051814,8438798631,5815253414,3,205469573,326920641,322496071,15,1274970980,1044956196,1511490641,1245389925,2842936423,5383828886,10467984929,3749082659,999044644,11469252513,2535159841,1615067429,478333222,2576529703,1831381414,4,76124737,652156931,226324999,195750280,13,2664219299,6176400294,2502858069,17199195487,6453089639,670357022,408204837,5258594212,3184601190,434219236,1970862310,2105989414,6806288806,3,143816065,154968007,98076360]
private theorem ok_4 : checkLeafNats false 21658 G_21 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,0,6,107291947538774257266056,134020359043549624763410,115883616850314908451933,86616055877834784162909,56667545993489456413711,83669545725155164079304,22,640001,5,59712,64013,64027,64031,64033,131,1,91,133,1,95,4992006,7,226752,128012,320021,768022,192027,1344030,384037,768009,7,30528,104013,8016,96022,24035,48036,96039,6912012,7,573504,128012,704021,768022,960035,768037,2304039,6912090,7,127296,1024017,64020,192035,384037,768038,1920039,6912108,7,117312,128016,1088021,192035,384037,768038,1920039,1728073,7,28608,304013,16016,48035,96037,192038,480039,41472088,7,4371264,2176017,1216020,3648035,384037,7680038,8832039,72206,7,844,3733,10966,2904,22494,5605,36327,150,1,94,1920018,6,169152,64012,256017,192027,192030,192033,320036,5,27712,64021,32027,32030,32033,921652,7,24768,51212,89621,76825,153630,230433,38435,1305650,7,36288,256012,64017,76827,537633,76836,115237,256026,7,9344,8012,40017,32022,8035,16036,32039,2736104,7,300672,80016,224021,336036,120037,480038,192039,166,2,88,94,6144044,7,221376,128012,1088021,768022,192035,384036,768039,240033,6,10752,8013,8016,48024,24027,72033,244,1,89,21,1499082785,8790055,11692651361,1363956583,158893159,2476917987,412882209,2589459807,720229731,8637957599,27727201761,2280875555,4546471783,6328792990,7140394979,7437514726,2199644135,6839564387,13420136549,24615180391,4594522343,2,5207808,19921985,49,442369152,7,117312,128016,1088021,192035,384037,768038,1920039,3,429991893,267693409,77439459,442370304,7,127296,1024017,64020,192035,384037,768038,1920039,6,390430353,31870168,374483041,226655780,15516581,277325798,4627456,7,844,3733,10966,2904,22494,5605,36327,2,403048998,424502567,9175297,7,7616,5132,2581,20503,7715,15396,20518,5,41393425,150206996,613219934,634856353,67940389,8705,1,89,4,19098078,101874657,25893027,190380326,442369025,7,117312,128016,1088021,192035,384037,768038,1920039,7,1992213644,2169701965,828035473,610410904,917523805,45422436,48071973,58987009,7,24768,51212,89621,76825,153630,230433,38435,5,174691409,40870356,346236769,62137381,132291942,9175170,7,7616,5132,2581,20503,7715,15396,20518,6,163387472,194444693,255863512,229987103,209053281,89594406,116736514,7,17088,64012,208017,624023,240024,192033,144037,5,107598935,71056984,328808737,142905445,56985894,242689026,7,66048,248012,200021,24024,672036,576037,432038,4,74904016,90906328,48862751,92756321,442370050,7,127296,1024017,64020,192035,384037,768038,1920039,7,1722182093,1986947985,2101793429,139138649,627558431,686449953,28143715,83563010,7,36288,256012,64017,76827,537633,76836,115237,5,247905365,49698911,66667937,58990819,84337190,12803,1,97,3,2699276,9528213,65888679,49159171,7,30528,104013,8016,96022,24035,48036,96039,1,58797671,8324,1,89,7,52514576,267750484,819681750,1683590489,34421347,320998756,320924069,15365,1,91,1,29508966,40962310,5,59712,64013,64027,64031,64033,5,162376984,304852319,247678817,18008165,49426406,40961159,5,59712,64013,64027,64031,64033,4,109093652,622017249,32810723,77510374,122882312,6,169152,64012,256017,192027,192030,192033,7,187759829,192745110,314519448,444254302,283680799,454720609,60914469,8265,2,88,94,1,1760295,20481160,5,27712,64021,32027,32030,32033,3,40750104,679067681,215696423,83558664,7,36288,256012,64017,76827,537633,76836,115237,4,174189516,118438477,165529236,86122917,116736069,7,17088,64012,208017,624023,240024,192033,144037,1,15790053,116736260,7,17088,64012,208017,624023,240024,192033,144037,7,716832588,648255501,1058200850,402220373,36221142,64592419,89627109,9224,2,88,94,5,366269267,298383126,461888414,115089441,73200551,319495172,7,226752,128012,320021,768022,192027,1344030,384037,1,93994471,1638474,2,2752,12823,6,52252684,63929943,226832792,350482974,149972833,40112293,175104075,7,300672,80016,224021,336036,120037,480038,192039,1,9678881,110594316,7,28608,304013,16016,48035,96037,192038,480039,4,143154253,18401552,481196511,19070119,40967178,5,59712,64013,64027,64031,64033,7,703831436,467792144,396672404,318330519,137047715,129112293,213695655,110593165,7,28608,304013,16016,48035,96037,192038,480039,4,393039309,40292436,5263011,410898599,110592142,7,28608,304013,16016,48035,96037,192038,480039,3,391149857,17287011,269312230,15364619,6,10752,8013,8016,48024,24027,72033,4,35495116,9174037,10629022,84869927,110592271,7,28608,304013,16016,48035,96037,192038,480039,2,1051817377,456419302,565248272,7,133056,352013,640016,768024,3360033,960037,1248038,4,7017746,68369236,82980833,36407781,122880071,6,169152,64012,256017,192027,192030,192033,7,78497933,769043860,869865045,180039005,216832030,413449889,137952869,442368077,7,127296,1024017,64020,192035,384037,768038,1920039,7,885520011,432152780,427297425,215500694,279000216,559316577,127134757,20480070,5,27712,64021,32027,32030,32033,7,426415500,454894736,599215636,429390103,126692376,65977881,552892127,442368076,7,117312,128016,1088021,192035,384037,768038,1920039,7,384989968,276787217,386309077,162799703,112674910,269011939,17278693,8273,1,94,1,181858023,110593042,7,28608,304013,16016,48035,96037,192038,480039,6,1900789196,1372989133,105363860,453651031,3192737,163591460,10248,1,94,3,553643030,204344734,362801441,26624083,7,23232,64017,16023,48025,48029,32037,16038,3,44349729,14817125,80576614,12820,1,94,3,69495761,61553637,34125927,49156626,7,23744,64020,64029,32030,96031,192033,32035,2,32264280,34055518,110594059,7,28608,304013,16016,48035,96037,192038,480039,7,902777163,659937037,1214044497,1165411797,1003439447,35211619,180830692,58982536,7,24768,51212,89621,76825,153630,230433,38435,5,206349324,151847700,27833752,89573086,436196767,15360262,6,10752,8013,8016,48024,24027,72033,5,85742232,52671137,48713892,53838822,92176679,49152149,7,30528,104013,8016,96022,24035,48036,96039,2,10440405,35571686,0,0,5,2518340965,3285190561,44669048807,3589748837,788150631,3,104859394,924063744,358488065,6,7341040742,1268725279,3006961761,329107814,3978942887,3038996967,3,152306179,28866305,699076,12,16053621985,1550865950,19432991,772269989,18510084071,23121946721,472795364,121379045,4546001127,4075628966,15516961191,24978999783,2,183249090,171835204,9,8413664359,581047653,97073251,676411621,793172198,6686087527,6686333350,14236887463,20143933927,2,74143298,249722371,10,1612649255,266937445,25233663335,1699497447,4959774243,34334037927,1901135973,6577555687,6007794086,16531847591,5,8715906,138482371,147196101,105357568,291790017,15,63177830,6618494177,1051743519,957334885,2536486433,7012104097,60097955809,17044981733,23462955105,1752713317,1207425253,5240277223,1225812326,4091214246,14245730727,2,161145218,136391300,16,22568215329,1831531366,7895938005,821326947,8816321889,2324063589,14328845854,25856403358,2752108449,32748218279,8543164390,512886759,16575637607,378669413,158939558,2873670119,2,1324258114,394981060,15,794088673,963921240,1243784549,6449251686,11533153823,378525219,11315402657,17263765414,12167587815,7028631649,6030686307,8306305383,9496930726,13471504807,44203076071,3,143848195,161378117,116284800,9,1831138401,665908771,8631568289,898783143,1285797862,1195227237,17497520231,2576316647,5259282855,2,285026051,513556609,15,2359300897,3102921575,3137266769,53343334,1217054053,2531714529,2246850079,41638647713,2740791205,902195175,14414706785,1834657891,8523331943,874113446,19833711079,1,1952896,15,3889947430,478274385,6213563239,1847325791,1001350241,3497215462,1762338726,11378223079,20310235233,13727172709,915961959,701552870,2263578981,4918761894,8279841191,3,331549570,197892480,29941636,5,891037607,1765615717,14617217127,3616590055,288541030,4,69798978,82327936,400666689,52614916,12,11634291559,2680095911,4332655960,254203238,6758938142,7292073889,1845647590,9551055079,9832114535,2703559078,4675897767,15838444007,2,12165634,285756352,17,6108869478,2085073871,3475297246,9216971745,3021419604,2635220069,5261927591,686482977,42662778785,1853888420,18068883553,581048421,125257957,240372070,4617554279,1783454118,9100360167,2,246762178,51372033,16,7029244774,21823861971,3820078305,420025688,13219181919,718169441,448772001,959256547,3996653542,14414845927,2408011875,1086126438,8057071975,7029115302,21614045607,32682715623,2,66056128,70787649]
private theorem ok_5 : checkLeafNats false 21658 G_22 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,70222,8,125955253385930448030724,12384881436066796389695,115157691423801373236274,149390902811139058320563,48945895828402380785279,59154155518526150984836,130817653470353835476030,113559052083956879330703,25,2432001,7,233664,288013,64029,128031,288033,64037,96038,3648018,7,338496,64012,544017,288030,480033,96037,96038,2432036,7,222784,32012,384021,192025,224033,64037,160038,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,128006,7,6336,10252,5141,7710,10275,23077,12838,230409,6,7488,41613,3216,38432,9635,19236,5184003,7,48064,192013,288020,896033,128036,736037,544038,133,1,95,142,1,96,4416038,7,3648,608012,320021,384024,576033,480037,480038,150,1,94,432070,7,5312,16009,24012,8021,72025,48035,120037,921644,6,30528,25616,140821,153632,38435,76836,4608026,6,162624,640017,64020,768032,192035,384036,1536017,6,49984,64020,384029,256033,64035,128038,8832033,7,427584,512013,128016,1920024,2880033,192037,192038,4608120,7,207296,1024009,128012,64021,1536023,192035,384036,608097,7,4032,80013,32016,208023,80024,64033,48037,2304012,6,177344,256009,128016,64021,768032,192035,691210,7,62912,25609,25617,12820,192032,76836,38437,1824114,7,17088,64012,208017,624023,240024,192033,144037,209,1,93,177,1,97,22,703270945,1203397409,13425201958,4885058391,2062185316,5056914278,1850123297,1502766115,4379644966,23204402342,968852772,1774036323,2757076515,3953714785,2061301604,5240948705,4959930339,1519585377,3362822245,453011685,977987814,3319916838,2,9117312,198308481,52,24577152,3,3904,128009,64021,4,448266773,134440407,135462243,8251492,24578304,3,3904,128009,64017,6,44635657,431939402,535394449,379361047,241730980,111807269,24576065,3,3904,128009,64021,7,63709837,99530516,584314517,200176861,167705118,245231137,77176547,24578305,3,3904,128009,64013,6,257043213,331490002,196341335,354939681,110197412,8526309,24576066,3,3904,128009,64017,7,92683072,516492,56201428,41030493,147946654,207347041,47488613,24577154,3,3904,128009,64013,6,47817865,398442509,385391502,169208545,92743587,17698468,155649155,7,222784,32012,384021,192025,224033,64037,160038,5,264160268,222491604,4330719,114706531,98088806,155649156,7,233664,288013,64029,128031,288033,64037,96038,3,71517841,378820065,15849893,155650309,7,233664,288013,64029,128031,288033,64037,96038,6,22202445,84156046,86384400,179521823,315848737,14720293,155648069,7,222784,32012,384021,192025,224033,64037,160038,7,110283584,4952652,308105873,288881304,892630431,199003617,75322660,233472068,7,338496,64012,544017,288030,480033,96037,96038,7,165052237,994106964,1021550997,176891870,18005923,50411813,196879206,233474307,7,338496,64012,544017,288030,480033,96037,96038,7,29336141,168866640,30086865,412127457,30082019,147525861,100674470,294912070,7,207296,1024009,128012,64021,1536023,192035,384036,3,20997004,13894116,60451814,8327,1,89,7,118750656,75718348,29898641,58233560,245144669,46419749,144027174,786563,7,320,1036,533,3097,2081,547,1062,5,61609036,118999760,178716055,574083425,219976933,116736263,7,17088,64012,208017,624023,240024,192033,144037,7,177655564,761844560,669430097,16765079,39513752,177122783,122917473,188416259,7,99264,320012,448017,640024,960033,64037,64038,5,41797696,153368912,471035358,148118112,49967969,8712,1,89,5,24533137,137090964,535581911,99969373,20514917,24577032,3,3904,128009,64021,6,210224393,126578636,2684524820,2124769109,479578775,42708068,24578057,3,3904,128009,64017,6,1849264652,1892867597,160471760,169740381,682484257,47808293,155655178,7,233664,288013,64029,128031,288033,64037,96038,2,6458313,49671460,24577035,3,3904,128009,64013,7,182035328,715468748,57782804,262626391,76223064,249925345,42202212,10243,1,94,2,2495437,105266595,282625027,7,3648,608012,320021,384024,576033,480037,480038,4,48506192,64835156,332794456,8238688,12298,1,97,5,101812745,411901770,15270368,60343907,75848484,24578060,3,3904,128009,64013,7,4043017,2147466060,1371099085,93731280,122652000,73972132,46332645,116736521,7,17088,64012,208017,624023,240024,192033,144037,6,92796240,44726613,437779671,21356632,215330849,91976549,188420617,7,99264,320012,448017,640024,960033,64037,64038,4,287027541,142288535,8757859,69482790,294912137,7,207296,1024009,128012,64021,1536023,192035,384036,6,424797971,42807637,288288599,243153631,706089377,138676901,294912264,7,207296,1024009,128012,64021,1536023,192035,384036,6,103961812,127830045,454639326,793286305,101875045,79325414,1638474,2,2752,12823,7,54349440,88670861,238004241,935712083,367068701,12193251,98948005,38913034,7,4032,80013,32016,208023,80024,64033,48037,5,208885898,25806485,118209560,10947616,11785252,8717,1,97,4,656779658,43965411,82351332,43012582,791048,7,320,1036,533,3097,2081,547,1062,5,212630609,29569876,33623831,173745505,43112997,10250,1,93,5,221668425,129134733,77598926,38114017,37761699,8334,1,93,1,28634214,38912271,7,4032,80013,32016,208023,80024,64033,48037,1,1940710,331777028,7,48064,192013,288020,896033,128036,736037,544038,3,147682001,299032599,17107108,10245,1,95,6,332755401,71688330,138720149,197307672,183132704,54689893,24576144,3,3904,128009,64021,3,398299337,130628874,84131363,24576273,3,3904,128009,64017,1,103137380,8338,1,95,1,26875043,38912524,7,4032,80013,32016,208023,80024,64033,48037,3,8746313,42763683,17262564,8723,1,94,1,14621412,116736084,7,17088,64012,208017,624023,240024,192033,144037,3,196437330,49479457,29108069,73729033,7,10944,192009,64012,64021,192023,192036,192037,1,67245973,8277,1,89,1,46755726,8726,1,95,2,20262429,24866403,98304132,6,49984,64020,384029,256033,64035,128038,6,78476176,12651092,185800225,8668131,95267557,17795302,9235,1,96,1,4146915,10263,1,96,3,13431768,123707809,17664484,8196632,7,6336,10252,5141,7710,10275,23077,12838,1,52043364,0,0,7,744912868,1349331045,6250330214,1041623269,1088334117,1280117094,1151293862,4,328558338,554953856,200995203,199149124,6,59745381,2666702177,1352840677,212367459,2087655654,1716062501,3,202810114,342218501,313116164,7,3369394775,26395224,9885545111,18880103895,1557149926,1418365221,6367414694,3,226388610,79836229,662474884,8,3187299,403670487,1409578467,2030364195,76789286,1277855973,54323558,5377575334,2,524016901,159530881,9,1267381349,1555522662,2368079333,1086555683,1002960868,3430914149,1460418790,502331685,3482569126,5,1068418,54842752,86842053,224682371,130072708,10,1792090977,9623688097,269177955,3777177121,7237978022,2268158049,9219336294,885000421,1199778022,1986955686,6,125665538,144764677,3112643,30356097,478649092,48048646,6,28213076646,5938222165,1209259107,3563119974,518719718,495823270,3,361203779,50084673,777868038,13,1449763401,1748730469,5921268565,5020263317,1309922213,1081423199,2753107297,2774472153,3968607715,254453283,3331582051,4248938598,1278970085,4,304280834,17699136,63121479,984310404,5,668230231,374919841,3312420323,3110156389,602827046,4,213832576,178400195,75679041,180440838,8,3361469093,567825489,311051366,4219475425,18028643,10882386022,396683494,1006803237,4,223053570,220171456,53631815,487760452,16,2255180361,1852019537,1493201764,519562333,10639262817,152495206,6475723922,3568317605,2116838885,1296476004,7938127969,97155172,1145022565,214898790,536578277,999295398,3,134069378,314073667,1056468932,3,271028833,596190693,208271587,4,144868802,210759488,158978243,28646790,10,6513861262,994341535,135943012,810227043,2003772899,635065891,5049575521,7912503398,553855269,1393641894,5,180724674,165116288,117082243,123398721,600961156,13,2521572433,5577217121,534520932,4863038565,5387273318,1373267428,7101634021,3843581414,7320819809,2275735654,131434726,2267449637,2422401446,4,84211522,445955712,12381767,29290692,15,215863881,293413475,2528707235,1788318606,2030138389,1024279893,13076374879,3253896675,1149670943,357336996,1026111460,162330851,436947172,1376069925,4063971750,4,285504192,147843973,76748609,29211590]
private theorem ok_6 : checkLeafNats false 21658 G_20 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,69783,10,108198817771585601924301,71721833087107678116915,149371655502275330337869,42436315503798208777804,114570935739086777926763,30510290178304920044948,107003168914900526103797,23941869446847801640492,93755757333759846038562,100178527200411392197873,19,640001,5,59712,64013,64027,64031,64033,1920018,6,169152,64012,256017,192027,192030,192033,320036,5,27712,64021,32027,32030,32033,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,2304006,7,93504,256012,64021,192022,576027,384032,192036,230444,6,6208,12809,12812,115224,38432,38435,1152009,7,11072,64009,128013,192020,576024,192032,192035,480050,6,14016,64012,64017,96024,48027,144033,131,1,91,133,1,95,142,1,96,166,2,88,94,177,1,97,150,1,94,947270,7,31296,64017,179224,12827,281632,166436,128037,144026,7,1024,8009,32017,16020,72024,24032,24035,2304010,7,147392,256009,256017,320020,1152024,768032,192035,25,3130486817,121569315,5075030616,2226242147,6210052758,6153040545,1494291219,569516822,3605648161,1576350499,1005720356,476599128,4073747491,12873360480,2584593623,1057101141,73807201,2314167652,4977055201,4229907992,31251199520,26371619,8249727011,296069220,185522403,0,45,24577152,3,3904,128009,64021,4,503590293,397249048,426608419,417726245,24578304,3,3904,128009,64017,6,632219017,127423690,638610321,225231256,638016225,127878117,24576065,3,3904,128009,64021,7,53246784,8755145,10581069,361362645,209373015,27629912,169288995,24578305,3,3904,128009,64013,4,251382793,495232978,109055000,792102305,24576066,3,3904,128009,64017,7,55527360,364825097,20601548,302277713,388963224,405045664,592956641,24577154,3,3904,128009,64013,5,532993422,275159064,213279649,260838499,359029797,20481155,5,27712,64021,32027,32030,32033,3,45109201,24538395,102897825,40961156,5,59712,64013,64027,64031,64033,5,273354063,46810129,49231510,46087776,237860513,40962309,5,59712,64013,64027,64031,64033,6,210136918,264359000,3527391,72256097,50883107,2222180,20480069,5,27712,64021,32027,32030,32033,7,177287616,102369293,37302288,34678935,381027297,9074531,76670116,122880068,6,169152,64012,256017,192027,192030,192033,7,165912576,49068749,8409173,100486747,48576351,393383713,67878116,122882307,6,169152,64012,256017,192027,192030,192033,5,17656461,164687510,274939096,51305953,87513187,24576070,4,10688,256009,64012,192033,2,20970456,95799265,466944071,7,527808,1216017,448023,256024,192027,512036,832037,2,44501462,86413477,294912136,6,55488,128012,320021,1536023,192035,384036,7,135351104,11826700,46082580,212257559,119655579,175384289,31936548,229376131,7,109504,384012,320021,256030,1024033,192035,128036,7,20244672,272648844,49781457,493531222,225745947,663083809,161590756,116736264,7,15552,304017,640023,496024,144027,80036,16037,7,135707392,86804748,31367825,136832342,148672856,1515745,48804516,30720259,6,14016,64012,64017,96024,48027,144033,7,108562240,22455116,41505173,465996310,182293208,301750497,184999460,24576265,3,3904,128009,64013,4,336466697,1972493,296544097,105591525,294912522,6,55488,128012,320021,1536023,192035,384036,6,59026509,23544216,140196059,100173409,137336612,22149925,24577034,3,3904,128009,64021,7,313257856,403342093,732388177,277910680,255811995,390171041,39034789,24578059,3,3904,128009,64017,7,301902400,246622096,104470357,11897054,627914209,29758563,109650532,40967180,5,59712,64013,64027,64031,64033,3,123205193,80348113,202692824,24577037,3,3904,128009,64013,7,195788480,366590860,686867035,201799008,510102689,47465059,10190436,12302,1,96,2,29733777,9070304,12300,1,97,3,507659468,70102240,34881828,24578063,3,3904,128009,64013,5,301919296,119439372,46966609,499242904,137466275,116736523,7,15552,304017,640023,496024,144027,80036,16037,5,103505612,130877783,122212184,97286625,190562340,30724619,6,14016,64012,64017,96024,48027,144033,4,262855253,17626840,341467681,43167844,24576139,4,10688,256009,64012,192033,7,187394316,9726229,256799958,516229848,187765662,885490785,161006692,24576266,4,10688,256009,64012,192033,6,921086735,58914646,172607576,62725531,232453793,109951716,1638476,2,2752,12823,7,61469376,36792529,86040917,19803483,450489118,201453153,27701348,38503436,7,15936,38413,12816,147224,147233,32036,102437,7,14697920,207474377,485932042,132043921,50778647,243318936,264497697,8720,1,97,2,161388554,22585432,229380618,7,109504,384012,320021,256030,1024033,192035,128036,4,330489105,384335329,35170916,42131365,294914060,6,5568,640013,448020,1536023,192035,384036,7,6263488,1088321482,246771533,49623888,5386339,5245796,16162725,294912135,6,5568,640013,448020,1536023,192035,384036,5,130066957,84160912,76492376,5138591,89784097,38502673,7,15936,38413,12816,147224,147233,32036,102437,5,64517965,3015190,4141791,190798369,67505892,9220,1,91,3,22307793,88109729,1330723,147463176,7,93504,256012,64021,192022,576027,384032,192036,2,166519456,7891107,10245,1,95,6,99966281,193976142,51410070,37710432,31414563,43867172,49152079,5,70976,448009,64012,192024,192033,1,6531936,12809,1,95,2,37984355,146934757,147463179,7,147392,256009,256017,320020,1152024,768032,192035,2,72010264,4063716,294912082,6,55488,128012,320021,1536023,192035,384036,1,31025316,0,0,6,2364245336,2198926693,8273831329,5105636899,1810774049,2502125797,4,532782848,949592129,678242050,519262979,8,3819955301,16106894872,1432577569,4878399011,14430852644,1836558369,2264152163,3207461092,4,102547076,343883141,153322566,502147079,7,6703805528,2698237472,3276047907,1092917347,600086628,138279205,774306149,5,37386312,187254468,518656257,722482055,242707458,7,2225857121,2672485720,4074898968,3417458211,2576779363,4906805349,60721509,2,23659268,596742149,5,2823349795,4090791461,3744675937,5190809701,2524289381,3,179483721,133996096,296968839,10,3216659297,7250711972,13629343841,1126873187,6101551204,5244184677,316004579,4183574757,1592572196,5257238885,6,255563977,184788868,83217733,61613382,43025095,315439555,11,4805538401,1938096740,24505975779,2348274773,15293338712,670008419,21640685080,447637025,10813503011,3616966688,2785175845,4,689296708,109258694,92616962,166159875,13,7085105752,11790459493,25258656417,329491812,8423982437,5740311960,14734964256,2279061027,6058112548,568825889,3211843812,909113573,6684174693,4,362060808,132919748,606513733,316244353,2,19107072033,1526798629,4,118709380,65958277,5728454,1664184515,12,4642845285,17623438113,54313955,16545359073,1263605283,8846161444,5072078753,22400784417,1689327653,5189449825,3489863779,3007363300,6,375090632,71075333,513176897,586673479,21152130,784369795,12,22637564581,2827690789,1481614433,3546936420,899765349,9689711905,639010209,10766259685,3178800675,3868149284,6777210593,1068771428,4,434984969,73125504,474033410,199263683,4,1626666531,7672031265,5541537893,6220609893,4,63001352,245136454,80331649,208234946,15,748982883,51845034638,2705973912,23022461601,21575856805,7713227553,1426318433,190940260,3071333731,1343211043,9190844449,1319831587,1031469092,485210212,242747619,6,71410376,3398464,251531393,389076807,418694402,487688899,15,3038548961,2125337681,4781753428,5408781400,3243205723,5572654177,2786042981,503322019,220124696,1422538277,13471033057,6524672097,69961955,195979492,870517093,3,41650441,131389120,964663299,15,9485840993,225346339,359588757,14523548580,4998333667,1139303766,14572447064,3830990176,5102716259,1527661924,3096897048,671495712,225884067,12932941857,212707555,2,471045191,982765443]
private theorem ok_7 : checkLeafNats false 21658 G_23 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,86496,8,100247268688260158340297,104978115113823823606885,141155360209477231762664,78610487275126468435481,45970183844221499491700,34162515544320284202123,91544188133936388424874,32143343893040096689613,18,2624001,7,249536,352013,32024,224027,256033,64036,96037,8832018,7,789696,352012,1408017,864027,864033,192036,288037,3008036,7,290112,96012,352021,288024,288033,128036,192037,384073,3,3904,128009,64013,384090,3,3904,128009,64017,384108,3,3904,128009,64021,7872006,7,332736,704012,224021,2112027,1824032,672036,96037,2304009,7,39488,640009,256013,320020,768024,192035,384037,131,1,91,46080005,7,143808,7552013,1856021,768022,192035,4992036,6912037,142,1,96,258598,7,27788,14545,97112,29851,2400,21348,30821,177,1,97,14976022,7,76992,560012,1904017,192032,48035,1632036,2304037,537670,7,12736,128009,64017,153624,38427,76832,115236,230444,6,6208,12809,12812,115224,38432,38435,2304026,7,33728,640009,512017,192020,768024,192035,384037,1152010,7,82368,384009,128017,128020,384024,192032,192037,25,2806796312,163573793,854315044,3335667749,2626994785,5656117924,5080761175,1094374232,2184123233,907891557,7923184545,2099717028,8437203877,22635758543,6861288536,4531844187,1815410020,8668718561,3906745828,929109539,2846611493,375883875,4609411172,142702820,743155941,1,27428160,43,24577152,3,3904,128009,64021,6,204293961,126189322,611613653,23447959,149794008,132784675,24578304,3,3904,128009,64017,6,376255177,342804874,694160721,321471704,387115681,66819365,24576065,3,3904,128009,64021,7,36201216,156410125,312818261,242754199,75043553,229887651,110842468,24578305,3,3904,128009,64013,6,904767369,93291981,419825815,465020504,1042686817,40368804,24576066,3,3904,128009,64017,7,117639241,662930698,282336081,151294356,21918039,645783192,388114209,24577154,3,3904,128009,64013,6,239545805,654860366,139930977,78757283,95309156,11741349,192513155,7,290112,96012,352021,288024,288033,128036,192037,4,87480329,148961554,338781281,145935781,167938308,7,249536,352013,32024,224027,256033,64036,96037,3,176441422,32668120,89481253,192512068,7,290112,96012,352021,288024,288033,128036,192037,7,179336128,91545997,48174613,14068568,331593179,141923361,113066724,565248069,7,789696,352012,1408017,864027,864033,192036,288037,7,155200768,61682444,52921429,658054299,147763169,42624099,98340452,565250307,7,789696,352012,1408017,864027,864033,192036,288037,7,22592832,264957326,104162453,106474392,147658843,396378016,606550433,24576070,4,10688,256009,64012,192033,2,12559960,133814053,294912135,6,55488,128012,320021,1536023,192035,384036,7,141754304,174821897,16566285,129258001,17922839,172731544,17155364,335872260,7,249536,352013,1344024,224027,1568033,64036,96037,2,437292321,9839907,1441792131,7,725184,2944012,1600021,6400033,1216035,1152036,512037,7,467490511,173819861,275028950,83023064,240907419,160411233,197432484,122880263,7,15552,320017,32020,672023,576024,96027,96036,7,126362112,57062988,34967640,285603355,103962657,45675684,48797733,30720259,6,14016,64012,64017,96024,48027,144033,7,50154240,234945103,88790171,127163232,29770403,237447652,140850277,294912520,6,55488,128012,320021,1536023,192035,384036,5,22948431,102980891,442836449,78413668,11361765,24577032,3,3904,128009,64021,7,284588992,528802961,449533140,183923031,1152506904,211663905,194747939,24578057,3,3904,128009,64017,7,414394944,702071566,309837269,74415387,609964577,37605091,2055652,167943178,7,249536,352013,32024,224027,256033,64036,96037,6,27465545,419557322,398397784,32750305,79700963,27061029,24577035,3,3904,128009,64013,7,170985920,340118284,494995217,636784214,99895256,92170779,75610659,16548867,7,27788,14545,97112,29851,2400,21348,30821,2,46136529,126567000,12300,1,96,2,30691593,118476320,12298,1,97,3,379685578,46366883,141048613,24578061,3,3904,128009,64013,7,194425792,241539082,1223907983,93817873,475364504,532903840,136975971,122880521,7,15552,320017,32020,672023,576024,96027,96036,6,37277461,319092375,348334040,138917281,257452068,159863973,30724617,6,14016,64012,64017,96024,48027,144033,3,145762965,202606168,159319841,24576137,4,10688,256009,64012,192033,6,97202894,1043382680,1021186465,136018339,327314724,15138277,24576264,4,10688,256009,64012,192033,6,280539473,116827412,346654488,64163035,624388961,268912548,1638474,2,2752,12823,7,89324736,255149578,87888913,167597784,54960475,240590817,121597604,122881034,7,15552,320013,32020,672023,576024,96027,96036,5,2760896,226380233,50057169,199766740,115896161,8718,1,97,2,473438730,112247973,1441796616,7,725184,2944012,1600021,6400033,1216035,1152036,512037,4,267254545,67710228,99660440,61900516,294914058,6,5568,640013,448020,1536023,192035,384036,6,758720,181927886,138493524,30808024,130240161,37068707,294912143,6,5568,640013,448020,1536023,192035,384036,2,16835917,35802916,122880272,7,15552,320013,32020,672023,576024,96027,96036,4,14056461,9504603,32962145,61549220,9221,1,91,4,41250065,12970913,5093732,72171621,2949122052,7,143808,7552013,1856021,768022,192035,4992036,6912037,6,86944393,155886734,20886933,108369112,2303012,143621925,147463176,6,171584,256009,128013,192021,768032,192035,3,53872529,30315092,122468769,147458312,6,206272,896009,128017,64020,384023,192035,1,40803041,865075333,7,508992,486413,1292820,3840033,729635,691236,307237,5,125212818,13094356,45757976,490864673,17055716,294912081,6,55488,128012,320021,1536023,192035,384036,1,42367268,0,0,6,15168741988,11775018081,10359243937,1517679781,2457814488,6963680803,5,389595329,195976320,413601090,607006275,113051332,8,9069180449,2822956579,2759087652,5914670629,3809073252,4290787429,8528349477,9071352165,2,54980033,597065925,8,3357950537,4999722072,16892069335,13009208856,2922948129,1476974692,204376292,2174048613,3,236053249,641535171,138255492,4,12020749860,10712438309,1734285412,77183269,3,829790086,390659075,113359620,7,9842311753,5095207511,4344833176,4116764193,3788183075,3414800484,677738853,5,225400448,328107974,4539013,430220099,61752388,14,12467925577,977187681,546088037,272741796,6933448216,15681742363,2312287777,4593104420,6839182885,20044736225,2441443044,1995069732,4203788581,1864608101,4,69102721,235615558,898440771,157517380,12,26630074968,27050373732,53278245528,9179706017,3452224597,4249166947,13908304997,813487640,19851191841,9711035941,1941563429,3621730597,3,403391169,489246853,113778115,12,3936850505,548389717,7649149860,4996281880,2191222304,6475945508,11891185189,10087266404,18165799013,2017339684,5104466213,1848453477,4,41171846,277958085,280948611,146752644,3,9325565345,785589796,6153762917,3,25886785,215402370,279462021,13,24525402697,1374909009,14544835154,5497066129,487466083,164021400,1782847011,7859664420,1843820069,647522021,6348511332,16988469349,4335339813,3,18440966,164866821,316259271,14,42619298377,200393316,3909547096,8335610977,4350026852,1594520740,5755536549,1241531863,20195001816,1540699620,17770063393,1769244195,1882486308,4840851556,4,272682816,170283778,53686915,11390404,5,17578325537,9957505057,3556264036,12689717349,1376532837,4,71622657,240632258,20040516,54889927,14,19387081289,4658762381,2564657828,1630950488,1261687909,18300024280,20352628257,4823356963,1513498148,2997143269,7282686052,20817025125,6259104037,2385967461,4,55241921,283675648,84430978,282635143,16,326279753,8424518232,920982116,5825676261,3810079825,3212649556,8338523224,42505307,564233492,300123680,10779186725,4230547556,4592445541,615860452,2546628901,6048913765,1,139913664,17,3307475555,1566200481,2115281765,8155354005,1627706276,464401505,349857109,3257722211,2169193944,16822658593,10410591780,13888255525,9095776357,387623139,2935814372,3207461157,7595743589,4,44830406,130646850,73320515,77736964]
private theorem ok_8 : checkLeafNats false 21658 G_24 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,0,0,2,68673881604394584163536,53364484638550381825234,17,2816001,7,266176,256013,64020,128022,384031,384033,64035,8448018,7,777024,1280017,64021,384022,1152030,1152033,192035,140836,7,12736,25621,6422,16030,3231,19233,3235,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,38406,6,1856,3225,9630,6431,9632,3235,2304009,7,59584,128009,640013,192020,384032,192035,1152036,640050,7,24256,128017,64021,64032,256033,64035,64036,672033,7,33984,40013,40016,48022,240033,72035,96036,352003,7,1792,32020,80022,24030,40031,64033,40035,133,1,95,142,1,96,244262,7,12625,39253,47062,56286,37665,32867,18660,177,1,97,150,1,94,512097,7,7872,48013,48016,128023,32029,32033,48035,21,7241068575,36013789791,9008960097,1020019551,995582820,6551704607,3905467555,2964882718,148915491,105166177,232506774,20942366110,4498277795,22559831460,77289374,838739873,20895352801,3307972579,8388368356,666372324,3893594404,1,159859776,48,24577152,3,3904,128009,64021,6,708370633,537304654,104831957,180406103,811500825,844208612,24578304,3,3904,128009,64017,5,288869265,131586900,387521559,242643681,318442595,24576065,3,3904,128009,64021,6,371635977,189164693,548231454,687699615,18210976,15992548,24578305,3,3904,128009,64013,2,283162717,353254625,24576066,3,3904,128009,64017,5,1213705,283912273,313748126,173556963,429087524,24577154,3,3904,128009,64013,5,291494537,432518797,167286606,457121303,290631201,9012355,7,12736,25621,6422,16030,3231,19233,3235,1,11297310,180225156,7,266176,256013,64020,128022,384031,384033,64035,3,221216415,92164065,13100323,180226309,7,266176,256013,64020,128022,384031,384033,64035,5,100548822,625322271,72116512,156864355,103377700,9011269,7,12736,25621,6422,16030,3231,19233,3235,7,107753216,79837072,194793172,310816409,125305823,359182433,26804771,540672068,7,777024,1280017,64021,384022,1152030,1152033,192035,7,122486272,86473041,26893140,6993814,315916703,366358241,92320547,540674307,7,777024,1280017,64021,384022,1152030,1152033,192035,6,247959313,475853909,357207830,486112799,196376289,84083939,90112070,7,64832,640009,64017,256023,320033,64035,384036,1,114453731,8327,1,89,7,801687181,470101263,573408401,646410645,52698137,470140830,90618275,43008261,7,33984,40013,40016,48022,240033,72035,96036,7,131009929,306216397,7893908,306093721,87423517,81543838,230080740,57344131,6,27712,64021,128025,192030,192033,128036,2,99550551,74522585,1048839,7,320,2065,533,4119,1049,1057,1571,7,115310336,149856849,190179221,412173846,256596189,319645407,129735651,40960259,7,24256,128017,64021,64032,256033,64035,64036,4,205130896,219524692,137690973,322423649,24576264,3,3904,128009,64013,3,366492873,147705303,252478685,24576265,3,3904,128009,64017,4,80057600,446610441,56359843,826141732,8714,1,89,4,194932169,271646990,12559961,110776797,24577034,3,3904,128009,64021,7,187346320,2924949204,2329792597,267206432,652590753,271494307,276091044,24578059,3,3904,128009,64017,5,484919616,351945233,231191061,364934807,508921764,180231180,7,266176,256013,64020,128022,384031,384033,64035,6,66543561,588981841,414715221,289159645,80280096,258139620,24577037,3,3904,128009,64013,7,199436992,188384721,141288021,900851670,122466207,305732705,520154468,10243,1,94,4,70372992,527937037,657581214,37576675,12302,1,96,2,36608288,44148580,12300,1,97,6,108918861,1457903310,164045268,106232278,321106595,1123425764,24578063,3,3904,128009,64013,6,236011328,16195472,10660885,44768863,382650721,271740196,1049099,7,320,2065,533,4119,1049,1057,1571,6,190302032,57462613,591278423,338647647,35819873,72510244,40964619,7,24256,128017,64021,64032,256033,64035,64036,4,172482517,171655127,91401379,508953636,90112139,7,64832,640009,64017,256023,320033,64035,384036,6,9706766,196360853,55520921,409670943,317432801,13441891,90112266,7,64832,640009,64017,256023,320033,64035,384036,6,126772820,129364509,1255988766,100099039,799466209,55846307,1638476,2,2752,12823,7,20385920,21539401,59234704,57246612,192357849,230051870,31610467,8199178,5,10048,32009,32031,32032,32036,1,125834273,32769036,7,7872,48013,48016,128023,32029,32033,48035,5,39499136,143135049,245211405,147740185,108409955,57348618,6,27712,64021,128025,192030,192033,128036,3,109082193,114160660,90249761,10252,1,93,4,164532237,44436241,275232085,127681633,8717,1,93,3,43578654,65944095,86283235,36871179,7,49088,64009,32013,96020,192032,96035,288036,5,560737422,192968351,215055073,24243683,153749412,114692621,7,46912,192020,256029,64030,320031,384033,256036,1,164850084,22529028,7,1792,32020,80022,24030,40031,64033,40035,3,14868,292478109,27041182,2464775,6,1856,3225,9630,6431,9632,3235,2,45510691,653395684,114688132,7,46912,192020,256029,64030,320031,384033,256036,6,88145367,319290077,285060958,72105183,223524129,87624547,8720,1,94,3,15664337,68041120,131660260,270336079,7,459328,2240009,128016,192023,768033,576035,1344036,1,115534564,32768527,7,7872,48013,48016,128023,32029,32033,48035,5,7613841,1214934,15039070,132910115,247911588,15631363,7,12625,39253,47062,56286,37665,32867,18660,7,161218516,123661461,37554077,303362718,188700383,218822177,170316707,0,0,10,7544713815,4143333987,19576361572,15063876964,3559638499,17774257636,12124395107,3718051428,4160202657,3570284772,2,429367296,409959361,5,16409462751,1601796065,2376165347,6743103460,1089525987,1,23193473,13,14764692041,42218426967,11203560542,11351897559,30035486180,4716209763,5262939748,3048388510,10274719651,11072075684,294160611,2219567332,3740948772,2,15024064,458635649,8,4192252503,3889944023,37124629988,8097818211,7342065571,30359996324,434378979,8837224676,1,227965377,13,2855248465,50587157079,1244471907,5916988004,5454500515,7461663825,812270691,8566363607,4584908259,32814392932,5735024547,17968809892,3984570596,2,3072832,270604353,10,80811103,7171630692,10134165406,4056938403,36091135908,35202439137,6805735395,945895651,16234555620,16647145764,1,293330241,11,21330248350,11128833118,3849782372,37916100068,2039134110,12700473251,100697520036,19769210980,5054859491,35112855780,51972364580,2,97917440,30180609,17,22666613321,7730270819,46475965028,20073689751,45539283854,11842151327,5092389795,5064303703,411063651,4761855454,3832170084,1416312676,14038452191,13992982500,3081873443,1675921635,7905503460,2,2961536,271836737,10,2486886985,17368470103,2820899921,14549652964,2023069283,420407201,7378581411,2934855907,7289600228,12512684324,2,221645760,7968193,15,5017981527,7786677092,8045880225,3451216977,746734686,2239726756,607401379,20945749860,5346215838,19353761759,6656428001,3287398371,5053085795,17776490596,1046411491,0,14,76675109463,8318100573,1155753055,875738209,2848032099,3445212631,20804199907,96509752804,6782244451,12285396580,12399458206,18103195553,1102108643,1400154340,2,86773440,596376833,6,821388771,6141683299,6291269539,3731564771,16195709156,33523202340,1,296446784,19,35407426135,7750394468,9436848996,14261904292,842961887,24999544222,5141616087,7799641571,61932447204,5166196323,12480935838,12818298783,16997353377,33653225441,10830403555,16406550627,41945790564,2116094179,1135626468,1,166674432,15,2372940881,126461025,25279153313,3087582623,5841089955,7928133079,23994328993,109881251,25498609631,9695033315,60810360804,5722216547,5141690595,27782031588,29444593956,2,93117184,195781569,18,13968667209,12706087511,777134947,3668472727,19289281444,120014167,16959243737,16687707748,7444326302,24257533855,20573124513,46472001503,6226388961,38638012387,89868089316,4089710691,3009255651,9863706852,2,78146368,10815169]
private theorem ok_9 : checkLeafNats false 21658 G_25 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,0,39154,10,103042540053119133805589,12897027901284463207527,90095338796718599318587,149389990827691882701891,127257035740023651091635,53987541304166334907662,60296808508379893186021,2703484063621286573340,47993075414954391160329,80125398414697057797336,20,2816001,7,266176,256013,64020,128022,384031,384033,64035,6144018,7,571584,864017,224022,960030,800033,128035,32037,128036,2,11968,64019,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384073,3,3904,128009,64013,1280006,7,64832,64021,384030,128031,256032,64035,128036,960044,7,20544,32016,128021,96022,96032,96037,96038,640009,6,12736,128013,64022,64032,64037,64038,364850,7,16512,27212,17617,76830,115233,14435,28837,352003,7,1792,32020,80022,24030,40031,64033,40035,133,1,95,30886,7,2444,9811,5590,4190,2593,2979,357,177,1,97,142,1,96,150,1,94,960026,7,20544,128017,32020,96022,96032,96037,96038,921652,7,19776,51212,89621,76825,153630,230433,38438,640070,6,12992,64021,320030,128032,192036,128039,1024104,6,113344,128009,64021,128037,64038,128039,20,4216778782,2215632929,15555785374,7401210529,6168556310,3750298398,2379776799,1946837857,2775950369,2962564182,1952633951,1799586915,6729282910,2229736869,4366828966,3301349285,11098454049,576915555,1619159141,508074211,4,7678656,73809921,114505730,27606659,45,24577152,3,3904,128009,64021,4,323805653,28109153,185030118,270754023,24578304,3,3904,128009,64017,4,328332113,478474962,227498785,163140327,24576065,3,3904,128009,64021,7,219467980,273949200,313647893,68773213,201180254,82199329,191276134,24578305,3,3904,128009,64013,5,117164244,350009185,33973285,143109158,61439079,24576066,3,3904,128009,64017,7,514954700,877815695,454283536,528130772,37529760,208564901,36438054,24577154,3,3904,128009,64013,5,140768589,36111054,391624097,113872678,268895463,180226307,7,266176,256013,64020,128022,384031,384033,64035,4,209449614,82246869,114643999,973414,8192067,2,11968,64019,7,150562880,262855951,89788692,181432089,348287519,184100641,23866659,393216068,7,571584,864017,224022,960030,800033,128035,32037,7,158790016,61235537,19894101,88541590,288246686,221841953,17207331,393218309,7,571584,864017,224022,960030,800033,128035,32037,4,43065872,52504597,65876065,16157031,137216070,7,81984,80012,48017,336023,272037,320038,288039,3,127065120,134632417,14162021,49152071,6,48064,128017,128025,64030,128036,64039,6,114463309,19025428,26969110,159567647,25157025,125073700,8328,1,89,7,162776256,3516301,109501583,25204885,6198169,369395172,53833446,43008259,7,32832,8013,56016,64022,256033,40035,16037,5,63888084,210977942,3856159,25630369,107463396,58982533,7,19776,51212,89621,76825,153630,230433,38438,7,5307392,262597132,151601745,886390495,9882272,190596389,37530022,13107464,7,4288,6412,19217,51223,12825,12833,19235,7,117882496,164877260,24844629,19863638,57578849,75108005,6744102,23347461,7,16512,27212,17617,76830,115233,14435,28837,7,93298624,50157909,330904534,517460510,639286239,222583201,155991907,24576265,3,3904,128009,64013,4,44372941,85813401,305061921,332426535,8714,1,89,6,20164381,855512350,11914911,36459233,302817060,240369639,24577034,3,3904,128009,64021,7,330663168,446588241,149941716,394029271,201635297,56642083,143622437,24578059,3,3904,128009,64017,7,221115072,84945101,112034197,699783385,154413985,51698789,3424998,24577036,3,3904,128009,64013,7,208020416,606929356,216545873,828035478,18967262,719290721,54077667,12301,1,96,2,104778377,128180326,12302,1,97,2,698852234,21525792,24578063,3,3904,128009,64013,5,262731264,247146572,35644949,144997157,67305894,13107723,7,4288,6412,19217,51223,12825,12833,19235,6,191238092,69851733,330368215,206720609,89256355,2860197,23351819,7,16512,27212,17617,76830,115233,14435,28837,6,219024597,83533529,241271390,283993823,72258337,15689190,137216139,7,81984,80012,48017,336023,272037,320038,288039,7,5577536,188454989,102964240,497940376,134951065,553737822,291601505,137216266,7,81984,80012,48017,336023,272037,320038,288039,5,160870671,55834641,456125982,558905185,329556132,1638478,2,2752,12823,7,22729472,39475340,47870672,81618905,658816926,203560225,89691363,147463178,6,152384,256009,128016,64021,768032,192038,2,60386513,14245601,139265038,7,53952,192016,64023,256029,448033,192035,192039,7,48200000,70185165,57249809,59473761,123026917,146505126,233850855,58987018,7,19776,51212,89621,76825,153630,230433,38438,3,107902353,168205470,507622881,8327,1,93,5,204467602,43851105,56587493,17724454,54955943,139264272,7,53952,192016,64023,256029,448033,192035,192039,2,416958497,35957732,22529028,7,1792,32020,80022,24030,40031,64033,40035,6,132130769,165756702,488477793,44627555,15477092,18434471,81927176,7,64832,64021,384030,128031,256032,64035,128036,1,67817248,139264527,7,53952,192016,64023,256029,448033,192035,192039,6,3609806,1598741,277465814,55540769,3189797,21548518,8721,1,100,1,198341799,24576132,7,9792,32020,32029,16030,48031,96033,16038,4,208920030,190037087,557124449,102999908,10254,1,93,7,20344128,460264265,115206800,47295317,497833821,19546083,98400485,8722,1,97,3,129705482,4159648,63471589,180231182,7,266176,256013,64020,128022,384031,384033,64035,4,210541388,127092245,44294629,42657894,8193157,2,11968,64019,5,73946900,9747926,134977950,229599,213011489,8275,1,94,1,9999846,0,0,6,16234382433,3928246177,9086937061,4537358435,731519270,1070950823,6,164765380,570357185,65359554,50942213,111932806,61240963,3,805414241,7491082145,1165289831,4,258788609,325110599,10026498,74836805,3,3002295646,399485286,3846748647,5,584338820,217549442,78202181,67036742,43808707,6,377058405,991238053,1545017447,1095559398,572528998,1183570343,4,79823361,106319623,78491458,1572654728,8,861553767,454104549,330737573,5711673444,1553520741,4148959335,314149094,1834076647,2,354463105,939645384,11,5052805991,88479070,1552438627,933935011,3533289381,9150019553,1600309223,9127041121,9895147623,1333528999,3848452583,5,32760772,36548167,2917250,557228806,133399171,15,7011672734,4253618974,3181704542,146011488,2649568613,11489961886,5477558182,37218277,1283639328,6906259493,5027825765,4100614246,89409831,347072870,5573601767,1,686532932,11,22767252135,976102750,6748341599,3218572641,840050020,264738151,5273515937,2045368422,425244902,544291175,3700365799,5,247780996,137220423,179717890,394516677,381410568,6,1965393895,4972894241,364341349,377960678,346028389,7464118759,4,180680256,139972292,227064449,37657350,12,2182042275,984822439,11434246945,4244129121,21172336545,1656510373,626984933,1851398179,4246972513,4893812838,271591654,2765412839,7,146586372,39714945,39084679,149951429,496463302,113424131,250677320,9,2921825374,15053608031,5363127393,6615077988,2745022053,1551808417,4559636389,5858621540,3092937063,6,79268416,673082948,118554945,277738502,98683459,2214882120,4,4426503655,33532261,684591527,522922471,5,43753792,99792708,265511681,67455621,172237830,13,8019743391,26581496481,25048945319,1258771797,257680734,983922017,3420239775,18097772449,14613161957,17102669857,710211686,4016916903,3696409063,4,138955968,16726471,681840582,204196035,13,2932200086,1836946529,7763403876,2005492903,17215752094,485922720,29581445025,8447018917,16457910369,972044389,674715877,1375041829,3338271207,3,210708161,2125831,315104454,11,3622253909,12047471967,4516287841,1728615782,1399429025,240932774,605235173,4615751783,471320935,31893927,8317233639,6,29000585,233958724,18167751,4493314,41283459,37295432]
private theorem ok_10 : checkLeafNats false 21658 G_31 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,53213,6,100316673327931763782735,60114205369613326484652,149378760353689482251389,48034460523535758496817,78700918991923498648671,57992516256527915467989,21,7680001,7,734016,896013,128020,960031,768033,192035,192039,921618,7,87488,128017,25629,89630,76833,25635,38439,81956,7,7616,12821,5145,5151,5153,2595,5159,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384073,3,3904,128009,64013,1280006,7,64832,64021,384030,128031,256032,64035,128036,640009,6,12736,128013,64022,64032,64037,64038,1632050,7,74496,190412,123217,499233,100835,48037,76839,2720033,7,134976,136013,248016,832033,168035,80037,128039,1536003,6,17472,128013,128020,192031,192035,192039,133,1,95,64038,5,1024,8021,8030,8035,8039,177,1,97,142,1,96,150,1,94,63744044,7,1402944,4352016,6464021,11520032,6144037,5952038,1152039,160120,5,6208,32009,48023,16037,16038,198,3,89,96,100,2304012,6,152384,256009,128016,64021,768032,192038,209,1,93,24,9057600097,9833206561,792019815,6016435233,116712547,1556145252,6672667937,504988965,16527316263,706520405,5038986591,17127421287,2508072359,9346155999,9683858913,2066384355,1052522341,4255188966,17155213412,2195916902,339081446,531781925,2072070503,530282919,3,80156096,44567361,52328770,45,24577152,3,3904,128009,64021,5,395049033,478169045,336799831,9894361,215955302,24578304,3,3904,128009,64017,3,632745233,283629733,31623142,24576065,3,3904,128009,64021,5,126361738,258249237,161123095,156857126,44426663,24578305,3,3904,128009,64013,5,46810189,581985746,516211425,329797540,11589541,24576066,3,3904,128009,64017,7,85156608,88009421,136736337,58591961,419352798,436307617,42133795,24577154,3,3904,128009,64013,5,782448329,3123602,984433121,38105253,93365862,491522307,7,734016,896013,128020,960031,768033,192035,192039,5,36231629,214862606,123245535,31567910,118873063,5242947,7,7616,12821,5145,5151,5153,2595,5159,7,161711040,7276625,74848596,511547423,262708449,68980643,81729893,58982468,7,87488,128017,25629,89630,76833,25635,38439,7,131428928,27522060,137432913,857472991,176767265,3502051,217101605,58984709,7,87488,128017,25629,89630,76833,25635,38439,5,8764032,652106975,107043489,153928869,91619430,10240070,5,6208,32009,48023,16037,16038,3,56103818,27949093,111252071,8327,1,89,7,134233600,12352141,44608852,66142550,232949278,150716193,45304867,174080259,7,134976,136013,248016,832033,168035,80037,128039,6,6968340,222451799,56161561,63494430,53687969,12143587,19660933,7,7488,10252,17941,76825,46113,7718,30759,7,326014733,315089553,691656659,128860766,67540320,32259747,17794533,13107463,7,4288,6412,19217,51223,12825,12833,19235,7,91540224,242350476,31935248,585339551,26919329,157279013,93551654,104448261,7,74496,190412,123217,499233,100835,48037,76839,5,251586964,687252568,486885913,561149022,315855711,24576264,3,3904,128009,64013,1,177476233,24576265,3,3904,128009,64017,2,533486345,260484897,8714,1,89,6,39496393,379267543,13854297,163288413,163230238,470089636,24577034,3,3904,128009,64021,7,362167872,165360461,285611601,108597085,182734494,751544225,119227235,24578059,3,3904,128009,64017,7,453195536,1751022548,1584486165,593817245,52716321,114114981,94220134,24577036,3,3904,128009,64013,7,247661120,109257740,344758101,55586262,55703845,63349350,59801575,10245,1,94,4,120589196,127880533,12589601,25121062,12301,1,96,4,31622410,63966357,42613214,114476896,12302,1,97,6,287825737,95998282,107926869,79434149,63953190,30202215,24578063,3,3904,128009,64013,7,232362816,369315733,477361686,255296222,376028577,2205349,45343846,13107723,7,4288,6412,19217,51223,12825,12833,19235,7,146384718,220596821,366703191,151316121,390273697,14720677,21365158,104452619,7,74496,190412,123217,499233,100835,48037,76839,3,121247829,183344153,70579359,10240139,5,6208,32009,48023,16037,16038,6,132957205,147259993,48748318,328853727,502714529,171093859,10240266,5,6208,32009,48023,16037,16038,6,110270481,15510740,43558557,700626142,862943713,453594852,1638478,2,2752,12823,7,93848704,34237644,54054033,286171417,291252831,79942817,38676899,32769038,7,7872,48013,48016,128023,32029,32033,48035,7,3607232,132968009,167963857,109706901,16637335,69503205,16762470,19665418,7,7488,10252,17941,76825,46113,7718,30759,4,108813009,165988254,277426785,31152487,8336,1,93,4,242664914,278259620,20284261,87662823,98305028,6,17472,128013,128020,192031,192035,192039,7,24328977,601635794,4605333,157682457,213365663,237374881,5330534,32768527,7,7872,48013,48016,128023,32029,32033,48035,2,47474469,16701671,8337,1,95,3,52829513,115926687,7487206,163840132,7,65728,128013,64020,640029,384033,64038,256039,4,10369617,186426519,468916638,426941601,4097029,5,1024,8021,8030,8035,8039,7,5899264,13318541,252885537,203960740,4060773,13339174,315458087,10254,1,93,6,121574921,69585294,132616277,52098209,33340709,56427686,8722,1,97,3,125406858,5052069,188480103,368641035,6,189248,1408009,256012,192032,384035,576037,1,84992865,737287179,7,1024448,256009,128013,960020,4224032,1152037,192038,2,159947349,3834273,13107283,7,4288,6412,19217,51223,12825,12833,19235,3,1567825,19470167,306932196,10260,1,96,1,22585381,0,0,5,154109025,602232935,4767353125,19854854439,2384320999,3,512779586,272563971,17083460,2,6028543969,5978470375,4,89393536,414070981,303243905,4461059,9,15963325001,4284461655,38537491927,409765861,4614658023,56178787,716589157,814270695,4106770919,6,111101568,139998085,63804865,339948930,26545475,60460164,6,17155932745,11473241559,1507641444,482195686,1780582631,1733548519,3,127777541,20558785,322525186,7,14668870231,283416421,2313750437,8950962273,19873224804,311052646,2275592679,4,16382661,13655425,360412482,52652931,11,174782369,4794017703,6492993503,15346214881,2784823268,1276172263,18745403489,938178791,2431338788,2708134183,2975611367,4,150958784,136768709,349659074,43846467,10,63153201764,22890836647,10798165,4600710497,3532121443,3879265639,14668072407,1624733669,167012581,521345383,4,310176704,16402757,64386434,22141572,13,10822984265,4744360853,1164792853,5520500063,2996266337,1643382116,3203925463,11158144991,6564067297,10246334567,1390635238,1135388966,4537387495,4,150352709,112300161,372651523,88447876,6,362218081,267490783,1812039585,123660519,1267284326,353306983,4,129487424,66490501,434818049,29482500,10,1236526161,602887269,4946281637,3171771743,201790820,368285155,516429735,943978790,5601637,3717269991,5,42397184,85015109,101504833,169646979,33454788,18,15435948617,1731998807,7442187361,3402282455,5454743009,3107534437,9254991783,630912997,11256850407,2347456609,6010792035,2681321573,11083339879,665848039,8754612516,16709126439,717220198,4072417767,3,174898624,142476229,676301890,4,6440743511,1488295911,639682663,694323430,1,316079360,13,5196325449,2049094997,2909115745,615724389,6972343779,3998685157,9233991655,192907363,1999325287,562665699,3589372135,9028270375,6563916263,2,235420288,107087618,15,10656289874,4770288737,5633979492,1315931237,8742548711,688396133,11904653223,3574818791,2153666657,1833359459,15387502692,11293149287,124872935,1025280358,243345895,3,118844994,196972867,202275524,12,8665031241,584479319,4345288021,457786713,10721715551,5552629089,2073421223,2533250981,534149093,11405301735,2338158823,2879564263,5,1670528,11671237,156628801,59414210,125583812]
private theorem ok_11 : checkLeafNats false 21658 G_32 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,130529,7,1838774131655365174346,22086444784584142625796,36365543180292005579859,85791250119597576689052,36664596780005803388008,118769565947001449792829,120622263791615943427239,20,2816001,7,274496,256013,64020,128022,384031,384033,64038,6144018,7,588224,864017,224022,960030,800033,32037,128038,281636,7,26304,51221,12822,32030,6431,38433,6438,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,2688006,7,167872,64021,768030,384031,576032,192038,64039,384044,5,3904,128009,64021,192032,192033,384009,5,3904,128009,64013,192032,192033,2688033,7,152128,32013,224016,256022,1024033,64037,160038,1408003,7,27968,128020,320022,96030,160031,256033,160038,133,1,95,2816038,7,34496,256012,320021,640022,512030,512033,320038,142,1,96,150,1,94,384026,5,3904,128009,64017,192032,192033,32012,6,1024,16009,8025,8031,24032,16033,5376070,7,248512,64021,768030,384031,1920032,192038,1408039,180,3,89,96,97,2304074,6,179392,896009,128017,64020,384032,192038,24,1292398630,4289589862,53971456798,11391984417,52171981662,736404320,7275955041,1876321126,6628508705,1999647845,2696553574,10587731232,1073014110,15383385440,4783723934,7558084005,221226593,7688767078,3306813280,770000805,567113697,1780865121,6244452454,1340844390,1,94244032,45,24577152,3,3904,128009,64021,4,267302089,294779669,276044121,28755615,24578304,3,3904,128009,64017,3,554473041,156883858,59738343,24576065,3,3904,128009,64021,6,1048547337,474368661,687389214,153629727,227399776,620017057,24578305,3,3904,128009,64013,7,389687881,24364748,33715856,140871508,325332765,241394977,49466277,24576066,3,3904,128009,64017,7,314392713,661897548,358021968,683834964,219693408,572541793,120941029,24577154,3,3904,128009,64013,6,249066121,53810381,104048208,712667617,60941350,103112487,180225155,7,274496,256013,64020,128022,384031,384033,64038,1,153294433,180226308,7,274496,256013,64020,128022,384031,384033,64038,6,264997717,211773278,76166495,52411680,51209062,43995367,18022468,7,26304,51221,12822,32030,6431,38433,6438,7,100992204,844080784,953408849,89683485,451041887,331235041,151405222,393216067,7,588224,864017,224022,960030,800033,32037,128038,7,330407441,909293972,1040119253,543779679,246037601,75927653,138438566,393218309,7,588224,864017,224022,960030,800033,32037,128038,2,39024777,73310823,24576070,4,10688,256009,64012,192033,2,165607649,22466853,24576071,3,31552,64017,64039,4,118796937,194558413,124339094,265239967,8328,1,89,7,686342860,605194320,733546516,369853855,811745,110443622,104075175,172032260,7,152128,32013,224016,256022,1024033,64037,160038,7,385329097,95194506,71528845,246325268,353261398,157887263,309997537,8325,3,89,96,97,7,22575241,266708813,696188369,497937877,527988310,46404383,353602721,73728264,7,39872,64012,96017,288023,96033,96038,32039,7,388165005,661429649,582231381,94882015,54383712,232771297,21094310,93389061,7,73536,108812,70417,307230,460833,115237,57638,7,99665856,209446092,11419669,1217870943,658705632,868094369,272049062,24576265,3,3904,128009,64017,1,161756070,8714,1,89,6,4907669,94696798,180092831,67199009,48031846,222580967,24577034,3,3904,128009,64021,7,100711561,1737211981,2096202449,1674399957,146204575,1013337697,15743335,24578059,3,3904,128009,64017,7,7727753,1474506893,1246419089,1479061781,175113248,82323813,302333031,24577036,3,3904,128009,64013,7,308106185,1200749325,1547370705,1332243669,218110553,840575392,625994657,12301,1,97,5,466520778,266891669,37073374,163328160,488435169,24578062,3,3904,128009,64013,7,262050697,1327223820,1076319757,264065557,723992598,67255833,649442145,73728523,7,39872,64012,96017,288023,96033,96038,32039,5,633387530,117890769,854024545,9152614,37512103,93393419,7,73536,108812,70417,307230,460833,115237,57638,4,338074901,532969119,2261409,117854823,24576139,4,10688,256009,64012,192033,7,276605132,225958416,125376660,14876502,216802143,156756577,86266854,24576266,4,10688,256009,64012,192033,7,133120588,300046929,193784542,562226399,627572833,121386854,84442535,1638477,2,2752,12823,7,542682252,82039248,259028244,77589213,485626783,143773281,75331430,589825037,7,340288,640013,768016,1920033,576037,192038,1600039,7,840317514,790806158,51222033,217040658,70070495,62280544,415476129,12810,3,89,96,97,4,231162257,337254046,260653345,37006247,8327,1,93,4,31025426,112383201,13629605,52759462,990219,6,1344,1289,1300,6432,1313,1317,4,9629006,119051733,36943903,174557025,589824271,7,340288,640013,768016,1920033,576037,192038,1600039,3,26395103,132179489,2040806,90113027,7,27968,128020,320022,96030,160031,256033,160038,5,92965897,171669905,3491223,271205601,22705959,172039176,7,167872,64021,768030,384031,576032,192038,64039,1,84870880,589824526,7,340288,640013,768016,1920033,576037,192038,1600039,2,34758921,178219158,73728080,7,39872,64012,96017,288023,96033,96038,32039,2,15285137,56665126,49152131,6,10688,256009,64020,192030,192031,384033,3,80920406,252694686,212499487,180225029,7,34496,256012,320021,640022,512030,512033,320038,3,284859858,236751966,104103328,10253,1,93,7,685849737,33994260,175168341,410819294,24683999,124172448,751698017,8721,1,97,1,82100362,12288530,7,1216,6413,19220,19222,19231,19238,25639,1,92164455,8467,1,97,1,106658837,0,0,9,4559123047,9666744999,6406640929,102294887,33895913377,23886420065,1121314918,32610662,307804582,4,470294016,130580481,71654850,47268803,2,10535002727,24062311,4,10347908,13567109,342117825,476827906,6,7302005321,9814336103,16873113505,11326081126,6590236775,1421056487,5,278597574,66586624,46355717,177079553,290479363,5,652924837,5552179169,1540315233,3702052967,993393127,6,132483014,14725060,138872768,213633,32013186,205184643,12,6562271817,5098619493,6501487457,2159502502,16754132385,15534217120,7254615974,14970382305,6686976097,7522056294,334903655,386275751,3,236355206,128892736,215111682,14,20282499687,437920853,1977922655,5597795615,339555686,24552355742,8568244129,5271074726,16212719585,4977932262,5232928865,7296944230,16426252391,290494951,3,80764868,86101825,27172355,10,8015549030,24578978462,1858782118,2590159957,6475687265,333940069,800748902,23333611552,25815222305,2359715942,2,444001350,34895621,9,23989039689,2823173479,10829428199,7614330785,4022450145,706353126,974133350,5110159463,1510701543,4,139516998,85765957,9916225,110421058,8,6176167006,561603878,15725328286,15752796065,2858575782,143202277,2098727014,1306380775,4,37716100,115147840,156162178,90805443,13,4453298791,10211140241,13408728417,2646164838,9786668958,24212735904,50792920993,7758632929,4604803104,521062437,18393221217,7888672870,284653925,5,320340870,10372676,51975173,105820482,14421699,13,14073954919,1048146599,2322949214,6837417055,75060326,2177614951,44159981473,12484442022,4948637665,11943491681,21728385126,4707154023,3008522599,4,266900294,83549760,213955201,716509699,4,12566094439,156714918,784074849,5868763238,3,208700800,74075393,101683971,16,12282147495,16777921631,14671136097,38523549086,7175955872,9358018462,8479561631,59144398753,8217831334,11531126753,12082210789,14080145441,5688756262,32899389537,18389252198,786553190,4,36459204,89501184,155885825,203768131,12,777126993,1638745184,2003506278,13640619425,40313943968,40738703265,1854048165,3138725920,57231397,13091039329,3926394982,261065061,2,294957184,144774146,16,11249242697,3365691985,2706911847,3157173152,1877894485,12761998687,326174049,807687526,1992394661,1107576801,324184037,575100902,1040484389,7047088225,1532368998,4937308263,4,208224902,158717504,110027586,235387523]
private theorem ok_12 : checkLeafNats false 21658 G_33 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,88747,6,129670379099235536413727,124456593259473072604302,149346669921642697561093,50652177891559157536257,29954233333514585040068,52577661958268311881048,19,6912001,7,676672,640013,192020,1152031,768033,192038,128039,6912018,7,670912,896017,64020,1152030,768033,192038,128039,6912036,7,655168,1216021,768030,384031,768033,192038,128039,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1280006,7,73152,64021,384030,128031,256032,128036,64038,384044,4,11968,64009,64021,64039,384009,4,11968,64009,64013,64039,2304033,6,130624,256013,192021,768033,192038,128039,6912003,7,153152,832020,384030,1920031,384033,960038,640039,133,1,95,1728038,7,41792,224021,528030,48031,96033,240038,160039,177,1,97,142,1,96,150,1,94,384120,4,13632,128009,192023,64039,192012,6,10176,64009,48025,48031,48032,32039,198,3,89,96,100,24,6752555038,1993211942,101146663,1916404326,2544681758,7360652063,7909245729,873100070,11972137825,358617959,1161917734,1027155294,3778512223,7064581473,1647564135,151999911,4981446118,31182829409,5642430373,19711612961,6025373797,992651622,1333991783,334297511,1,74039616,43,24577152,3,3904,128009,64021,4,153130953,417102677,467128729,142040743,24578304,3,3904,128009,64017,5,462563657,591178065,215684247,147199841,105394022,24576065,3,3904,128009,64021,6,465560073,148798485,609761497,113296606,194825311,171500007,24578305,3,3904,128009,64013,5,778881289,113225293,266118610,821740705,84514214,24576066,3,3904,128009,64017,7,315398668,641381908,509231061,643689750,338069789,630862433,90932966,24577154,3,3904,128009,64013,4,48393229,310647645,99133087,564876961,442369155,7,676672,640013,192020,1152031,768033,192038,128039,2,290982561,37684646,442370308,7,676672,640013,192020,1152031,768033,192038,128039,7,81301969,315575637,99510617,49833822,203156895,130695136,45383974,442368068,7,655168,1216021,768030,384031,768033,192038,128039,7,109987520,179300300,23737301,169619551,405505377,623599780,151076775,442368067,7,670912,896017,64020,1152030,768033,192038,128039,7,396802060,867812948,706845845,793525791,267294625,82668965,119351334,442370309,7,670912,896017,64020,1152030,768033,192038,128039,3,49739799,141739617,7192998,24576070,4,13632,128009,192023,64039,2,42934822,130099047,1228871,5,1088,1609,3217,4825,4836,5,110338569,153123789,267649042,268517407,13345190,8328,1,89,7,123125184,195865229,69951765,471389790,187367201,479012388,37814821,147456260,6,130624,256013,192021,768033,192038,128039,6,48683853,858344082,17559069,380896351,347733985,57329382,73728133,6,20032,64021,384025,192030,192033,128039,7,467842380,318404493,118665876,229741278,250612065,101144420,86425831,6553864,7,3392,3212,9617,25623,6425,6433,9638,7,855133452,626089421,53783061,46466910,168761697,98149,9503910,18432261,6,14912,40012,24017,96033,24038,16039,7,1034177229,381318225,803012501,1464025950,169054689,273333606,125810599,24576265,3,3904,128009,64017,2,67903717,21095590,8714,1,89,4,243749079,315474653,341673054,98909734,24577034,3,3904,128009,64021,7,9783241,273744849,2289664340,2215546325,440373981,645568609,97470373,24578059,3,3904,128009,64017,6,1267186381,872878545,949867925,338681305,222451873,57152357,24577036,3,3904,128009,64013,7,2080990604,1731568717,7476753,105267737,219042720,27559717,30001254,12301,1,96,1,27364903,12302,1,97,4,670855242,78791509,176028001,50509159,24578063,3,3904,128009,64013,7,209901905,1330555476,1836983893,74009374,625893856,276312033,39328358,6554123,7,3392,3212,9617,25623,6425,6433,9638,6,92192716,20864213,133070679,99796958,378716065,62952422,18436619,6,14912,40012,24017,96033,24038,16039,4,334599253,276457625,237837022,98829535,24576139,4,13632,128009,192023,64039,7,131738061,211036433,389925013,325982173,230254753,259612452,57378341,24576266,4,13632,128009,192023,64039,7,200621841,15200980,4301077,285105501,669536606,814237601,137005030,1638478,2,2752,12823,7,691168268,602876045,76880981,280629021,238718814,6928097,20408678,131073038,7,47808,384013,192021,512023,128029,128033,192038,6,333166346,66439829,342375585,12834533,30092710,66498599,73732618,6,20032,64021,384025,192030,192033,128039,5,42259537,35499223,15867037,249281182,38639718,8327,1,93,5,78013769,116869202,127033366,5290079,70199654,36871179,6,52416,32009,48020,192032,48037,16039,5,62408718,4934805,42049951,93095073,35328422,442369027,7,153152,832020,384030,1920031,384033,960038,640039,5,96566481,32104724,79480029,5750629,14992166,131072527,7,47808,384013,192021,512023,128029,128033,192038,3,269679054,1055398,20692903,8336,1,95,3,109531529,136491486,18311584,6553681,7,3392,3212,9617,25623,6425,6433,9638,2,22778913,54454054,147456131,7,42944,64020,768029,192030,192031,384033,256039,4,49336094,143019935,286098465,56675111,110593029,7,41792,224021,528030,48031,96033,240038,160039,5,302188882,271925022,38869471,97158497,48544231,10254,1,93,6,45363273,63489294,31880533,69008729,21191711,21266279,8722,1,97,4,153453642,52071509,156331934,19926439,0,0,10,1036538441,1647878822,4852208735,164488289,3570722081,1722000742,8879933342,38412265377,13835765857,4781185127,4,192790209,202474498,542252739,111865536,4,2129679713,1993258470,5117663143,8076220383,4,12730692,272486083,138046080,1316209029,7,18697630281,11294885791,329291681,1952073639,1256622055,8200845414,3688462823,4,740417857,98002306,883944643,20104320,3,3249379239,3377989601,1069987814,4,216380673,46276,756628931,74716160,11,4745483105,1625506918,1123046561,3078010022,2438338406,675870567,1802004390,7545767847,1800042593,5515270246,3332102247,4,159159361,209983106,290051779,28274688,14,983467361,355448166,6122387046,616715879,2937919327,28439668638,24987789217,5965920166,2456876967,9826650079,16592234465,12760766561,12658612326,3422509159,3,119446145,5129220,697856451,11,5648507494,34072892065,3408995105,4594463654,9455367518,3919336806,5429265767,2906929057,13061248935,1054918631,760306087,3,493350209,201938243,1119805445,15,28377768521,3798635110,20127540110,1064743829,5074637727,1751995745,2027410903,5962192345,638862822,1880733286,20182116257,575489959,8862034017,537704550,2052504039,1,107612736,10,2257789533,4568113759,1226503262,10618935201,1559205798,5922805671,11231291425,4163164262,5389932647,23763366,3,8880644,336960706,126723200,10,53831009,6507611622,1246860903,37511813025,8500017063,761178079,21322508385,5517994086,8088615015,2725734823,5,165222593,61183554,308983555,142379136,252065989,11,4703138911,3742840094,8534259174,8058832743,17083033502,69554190241,12301993894,19403982817,18466850913,17470343270,152717734,4,776552385,65260164,1313861379,178483525,4,11562222153,208496102,5278247014,189385126,3,86881473,294109058,18214016,14,17425592905,11494311007,4276532577,1296876902,1736095334,2377897831,4550154143,41028110241,8492214182,5905483745,11629639655,8866535521,17954465894,5177288807,4,52411268,19052930,775755011,73538688,12,365884497,1455707238,2064717665,4073260903,8597194654,10686674849,2946975654,9989490599,1782884321,18632067169,5841430630,219019687,4,268088642,45407363,178619392,88715141,13,7355318857,2608870293,9641862046,19410015135,4857599317,8104674655,3229500769,1490412903,19086567329,466802662,409741287,5890410598,522263015,2,439176899,129246464]
private theorem ok_13 : checkLeafNats false 21658 G_34 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,25561,4,146032992368403523845181,108301411353050720396351,29772270567207842300935,63147520257937125721365,18,2816001,7,266176,256013,64020,128022,384031,384033,64035,14976018,7,1388992,2112017,512022,2304030,1920033,384035,64038,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,1152044,6,30016,32009,64016,128021,192032,96038,288009,5,6784,8009,64013,48032,24038,111410,7,4416,10892,7057,13470,34593,11555,5798,352003,7,1792,32020,80022,24030,40031,64033,40035,133,1,95,1536038,6,3136,576019,128022,384030,192035,64038,142,1,96,150,1,94,1152026,6,30016,32009,128017,64020,192032,96038,13120052,7,342848,1984012,1088021,3776033,1088037,288038,32039,1664070,7,60352,96012,32017,384032,288035,256037,192039,6208112,7,672832,432012,240017,2496033,240035,64038,1440039,23,1379922526,5955650208,1886274326,1320543008,4951733150,2068878310,3393164374,2143818848,1181217889,1977291875,1552569638,8767374686,2101749093,674678118,355890595,3158418854,4366087710,1892833318,2618091559,2643626083,710260963,937842918,206334374,1,184059648,41,24577152,3,3904,128009,64021,5,226923982,376750485,60352037,143486054,31292263,24578304,3,3904,128009,64017,6,368210449,658470482,368024929,230894307,300426022,237684263,24576065,3,3904,128009,64021,7,109934029,145083284,579351701,52531872,217843493,243913638,250608807,24578305,3,3904,128009,64013,6,875839433,76474509,105723086,991031969,50498403,5397095,24576066,3,3904,128009,64017,7,434965132,5984400,503978068,601523992,268334560,12601957,25342950,24577154,3,3904,128009,64013,6,185189065,132922317,121187538,528573473,29484773,274858535,8193155,2,11968,64019,4,5655701,788384,31095973,79554406,180225156,7,266176,256013,64020,128022,384031,384033,64035,1,27466214,180226309,7,266176,256013,64020,128022,384031,384033,64035,3,59496205,75992214,23737189,8192069,2,11968,64019,7,1142022348,1192659341,19307600,78711768,226438241,52440995,119466981,958464068,7,1388992,2112017,512022,2304030,1920033,384035,64038,7,155395648,4286797,332512915,129191956,281673889,78996579,18432677,958466307,7,1388992,2112017,512022,2304030,1920033,384035,64038,6,199050835,362528598,48104286,95692961,42915555,60851301,565248070,7,644544,1600017,64020,768033,768035,576037,1152039,5,39104653,25390158,17688737,85480357,24935015,376832135,7,53568,768012,320021,1664033,192035,512037,1024039,7,64033609,1126643660,1079640397,28585809,66009827,162057957,69442215,839680131,7,342848,1984012,1088021,3776033,1088037,288038,32039,7,246918028,12402385,74524180,517756566,597305313,220038819,89955429,75366663,7,27456,105612,124817,352033,131235,6437,160039,7,47507465,155369996,895724500,901647637,34544790,126391267,20764070,7127299,7,4416,10892,7057,13470,34593,11555,5798,7,478983053,591550545,595950549,406140758,526394337,71726243,128637221,24576264,3,3904,128009,64013,2,142820553,80566115,376832521,7,53568,768012,320021,1664033,192035,512037,1024039,5,5906069,321917985,128522595,187483685,159526695,24577033,3,3904,128009,64021,7,289602048,1108072905,337369612,628518289,1570706849,1237333220,84976037,24578058,3,3904,128009,64017,7,1221207177,1474991052,1217307920,774499284,1675186913,253847203,585493093,24577035,3,3904,128009,64013,7,205087424,255092812,21464660,1000043360,1040073633,40777507,139403173,12300,1,97,7,891264,390437962,279959628,38828305,73853477,144770470,113427623,24578061,3,3904,128009,64013,5,276973324,1642544532,1753285141,292697558,140555814,75366922,7,27456,105612,124817,352033,131235,6437,160039,6,4260117,319589406,272676129,103802915,87148133,79602279,7131658,7,4416,10892,7057,13470,34593,11555,5798,5,375794261,377940001,47769443,5809189,30631143,397312138,7,291648,96017,160020,800033,256035,896038,1536039,6,6214928,405855509,68586584,472958049,256573731,198347045,397312265,7,291648,96017,160020,800033,256035,896038,1536039,6,1114916111,165309270,81257822,540085601,63654243,138818917,397312076,7,672832,432012,240017,2496033,240035,64038,1440039,7,45423232,177163596,25700565,184736288,168054433,126965155,119495013,1130497036,7,491712,1360013,1072016,5280033,1968035,96037,2400039,7,66706752,251801937,101113749,74580129,21405347,91918566,118982439,839684617,7,342848,1984012,1088021,3776033,1088037,288038,32039,4,144150033,99404190,245918753,97312611,1130496134,7,210624,640013,1984020,4992033,576035,1536037,3072039,4,174480589,6905170,329472929,58826275,1130496270,7,491712,1360013,1072016,5280033,1968035,96037,2400039,3,481902625,74384163,31216487,22529028,7,1792,32020,80022,24030,40031,64033,40035,6,136606417,20772756,58114774,62579361,42193507,45231333,1130496525,7,491712,1360013,1072016,5280033,1968035,96037,2400039,3,55176905,57584525,63037518,8719,1,100,1,2256995,1130498060,7,210624,640013,1984020,4992033,576035,1536037,3072039,7,236167817,585087628,658635662,196981012,311523745,20538979,64926437,10245,1,95,7,266410441,391667786,327517262,45809108,288779224,358906273,8348582,8720,1,97,2,27393292,41304614,22535175,7,19264,16021,32022,96030,48032,32035,16037,1,24755232,8273,1,96,1,114961639,0,0,6,17725564001,2100676707,162052323,3666680038,2892847462,5566925287,3,190970049,704884480,281116418,7,14263944545,2822821985,142981222,720959717,182151398,4098746599,5223090534,2,170016769,510671043,9,1690227489,27399526,9578841630,4336089120,2146523235,671234151,234731750,346761639,5496773095,2,215034305,139240770,10,4166395936,1863886883,3429312609,355907685,1755687015,1579317477,2809723110,2212993382,1785403751,3699096039,2,465621251,132834242,9,2223281510,8423405665,7988303971,2941753572,3593877733,853661927,1553475942,3457780135,5279574503,2,154447491,98771136,18,9992602215,3355353959,1568863143,905540696,7266673893,169518369,5071140190,1009730983,397731358,4969535461,8196540513,6343993443,7575095396,2309072997,1834518755,3054258405,1964341605,1676638631,1,256613058,14,6935433889,733524774,17278096291,3675272277,1042871397,22587716838,3646535203,3090397088,7930714022,2919413797,2180065382,7725574247,274700518,62056679,2,546087937,386247682,13,779928163,1005434197,1572312417,7681383,36873766,3536205859,4611905633,472307813,5475620967,2063821030,402053351,76589415,9710803431,3,336667969,267137603,18953344,8,1907516263,7095174055,1641642085,650160355,435665125,1371830503,480733542,3262167399,3,161807105,363206144,35495234,14,20224361249,4743226147,1271649126,289797219,1104045159,9772827870,4091983201,12347443102,5403068448,4921698406,160032995,1794554086,280484263,3718502887,2,7915585,210037635,14,9675719335,4776956705,2453763169,3011130533,134866278,208315751,6014273441,10462697569,14029817955,2591906019,1917511909,5553678567,8026233255,10919647719,3,224881473,50362624,245806274,7,425386855,828495189,787134567,493410531,1070102759,588933479,100190630,3,135572993,339078656,102399810,16,2837451544,11178701601,5215601575,1809249368,3762373729,904422501,18599527646,10215499681,10331269027,14664361893,970536997,2742978657,156502246,676452710,2029787559,7551424999,0,12,546017891,2733868116,1940120662,3849438305,2520495250,8258852003,8240788894,1469847457,642377955,1516103910,503273703,1672202727,4,78408321,102457667,158653184,72835138,18,1230803559,2090083238,3571278869,1691903317,74462550,954426721,4518712677,259790182,8441648664,3007219750,1521469537,4149143651,1257338981,81037542,91982182,937019751,632732071,3371538919,1,8465347]
private theorem ok_14 : checkLeafNats false 21658 G_37 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,86613,2,26562469821719700825228,107781011408625940915261,16,5888001,7,587968,720013,48016,544033,176035,224037,288039,17664018,7,1664064,784012,2800017,1632033,528035,672037,864039,70656036,7,6630336,2560012,12352021,6528033,2112035,2688037,3456039,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,1152044,6,30016,32009,64016,128021,192032,96038,288009,5,6784,8009,64013,48032,24038,6208050,7,259264,864012,480017,1888033,480035,128038,224039,2368003,7,41408,240013,144017,32022,272035,128037,320039,2368005,7,10496,8013,232016,80022,88035,320037,208039,34944038,7,364224,4288012,3712021,384032,4032035,1920037,4800039,142,1,96,150,1,94,288026,6,6784,8009,16013,48017,48032,24038,11648006,7,657216,1152012,128021,2624032,1344035,1472037,768039,24,698146849,732495907,4001476647,2131149411,5583606375,37225237,2032268065,1617056549,2473497383,206402593,6808724579,1303872614,364311655,592012454,1229620565,1436980579,4409976289,2323211751,22856693860,1112664165,1706371300,67074277,102140326,2395298215,1,108429248,38,24577152,3,3904,128009,64021,5,617218121,396084821,447369559,307459557,251087910,24578304,3,3904,128009,64017,6,458976401,727808338,86409313,179013603,33532646,96463463,24576065,3,3904,128009,64021,7,99329548,56286544,271951509,28683745,34233507,5742437,104703399,24578305,3,3904,128009,64013,4,44912589,581717458,710510497,150018915,24576066,3,3904,128009,64017,7,62738688,65981197,272398929,238988439,71162529,238524131,309581350,24577154,3,3904,128009,64013,7,711835401,50133325,234400654,14479760,856000993,72585573,20220262,4521985155,7,6630336,2560012,12352021,6528033,2112035,2688037,3456039,7,5724672,62088785,71895841,34628515,142886180,6127461,384016167,376833156,7,587968,720013,48016,544033,176035,224037,288039,3,81828433,147941537,149143399,376834309,7,587968,720013,48016,544033,176035,224037,288039,5,3889941,226577889,24414115,38225061,24823335,4521984069,7,6630336,2560012,12352021,6528033,2112035,2688037,3456039,7,191221696,190010317,57076821,191699233,85903011,49257893,210003879,1130496068,7,1664064,784012,2800017,1632033,528035,672037,864039,7,183852736,46827277,19156757,364066209,153752995,93493797,251729703,1130498307,7,1664064,784012,2800017,1632033,528035,672037,864039,6,348332302,67820757,116674657,131508197,67537382,189056039,15360070,6,15808,32009,40017,48023,24035,24037,2,165101257,19892260,737280135,7,60224,256009,640012,960021,4224023,192035,1152037,7,141794496,14480204,5455701,135444054,73664481,110860515,69050277,184320131,7,75072,432012,240021,16023,816033,240037,64038,7,31524480,167004553,145404684,113666256,80664599,124687331,171008357,68813063,7,23872,51212,89617,320023,64033,102435,12837,7,127154496,160928204,1628753,8470494,161129441,117794532,41161445,397312259,7,259264,864012,480017,1888033,480035,128038,224039,7,101995904,208229324,17754705,73026583,86182625,218901731,163092517,24576264,3,3904,128009,64013,2,619843529,189081639,737280521,7,60224,256009,640012,960021,4224023,192035,1152037,6,104258577,171009431,308287777,43872675,332925092,136211109,24577033,3,3904,128009,64021,7,403722816,7226701,173323089,304462359,786826145,165972899,64380197,24578058,3,3904,128009,64017,7,292952768,7440137,283856272,577930069,816500503,57054307,201828773,24577035,3,3904,128009,64013,7,210695808,355559756,158245776,459906784,581921633,34370659,5262565,12300,1,97,4,210539081,160530442,175393687,95387110,24578061,3,3904,128009,64013,7,247416320,205921420,135675088,864283168,483384993,97102819,53667430,68813322,7,23872,51212,89617,320023,64033,102435,12837,6,92771022,151810581,149080343,488988449,179970787,46024805,397316618,7,259264,864012,480017,1888033,480035,128038,224039,3,287069205,144298465,87046117,12288138,4,7872,48009,64023,16038,6,74766480,258958549,809616097,255964771,227618021,264204519,12288265,4,7872,48009,64023,16038,5,485085777,647999137,115216931,179284837,150356455,1638476,2,2752,12823,7,101729984,151453836,29536656,186121505,141939171,166319461,144616999,344065036,7,89408,640013,448016,1600023,320033,512035,64037,6,4102473,388489866,33472405,157654295,1903715,44147046,184324617,7,75072,432012,240021,16023,816033,240037,64038,4,246328273,47341655,383957793,44207331,7381126,7,18125,6225,7378,41431,865,5732,10597,6,37273545,24469005,19573074,60136865,255915172,3072101,344064270,7,89408,640013,448016,1600023,320033,512035,64037,1,2249827,151553028,7,41408,240013,144017,32022,272035,128037,320039,6,228068105,28543505,28805271,5725539,195672996,31028197,344064525,7,89408,640013,448016,1600023,320033,512035,64037,2,46856265,14138211,7383052,7,18125,6225,7378,41431,865,5732,10597,6,424801929,77440906,103132629,176712151,35267685,84787494,151554053,7,10496,8013,232016,80022,88035,320037,208039,5,179464334,66231317,172145760,43012835,22013221,12815,1,97,2,417579594,1678374,0,0,8,638124645,775566433,5534831717,3533231445,5769357409,2163058787,2004429031,795019622,1,80000641,7,5583082849,1087530343,721979493,1923311846,161802597,1786693990,2151319911,2,468017153,613302272,10,4208063049,661861461,1417397413,142153057,842409318,3073426918,20797266017,257366373,1283074407,7522064871,1,255525825,12,2978534026,4823409318,975725925,3720476006,6524757463,5451139169,2125330533,1039366373,791750886,2328910055,2814310759,7600650727,1,484591808,12,996405845,31961702,1105183381,1853404259,267437159,2552231075,10868316257,19440023652,1093777636,339060965,8427288935,8881666535,0,17,9875186529,420381795,341611621,4441384099,79529125,13898213287,13072816225,6711859300,2402469989,14688057447,3016247524,1676544229,5585258727,5276530980,7681038629,3691493735,3563022823,2,195674049,166247616,18,5822554721,9085899363,19778523748,16593048165,15156032149,3334345377,3978031783,5380313894,9469346723,6993347669,2439771237,6314530151,9760798177,3091617254,981870629,1737095207,1409857893,990095718,1,539826305,16,23467987529,33838064215,1325019747,1162425166,304288677,1197032485,4738278753,927167847,16640996823,6802040933,1528039653,3651814,1236941031,1606912357,1613719911,2170157543,2,163657025,254555328,10,4198191703,11697721953,5326197347,4033286757,546059109,1899705507,7682988324,782563621,484546917,1305135591,2,216422401,129759552,15,9048498851,58164323,89191777,2198975845,3066942823,998594017,2228712934,10113664935,652666982,561957093,58579174,4772661479,577464677,4650821991,7166343655,2,206160705,245553088,19,8530678345,5510358113,964920419,524178533,2357769319,9229878435,17088312484,11016733861,10376535,14796604887,649815526,7158188131,3700979815,7090120996,2204875045,20334459175,1498253669,7518546279,6789179879,1,360790529,4,1471042215,354366563,609363427,618518885,1,249024897,14,4108341833,4723049109,125969189,1169482851,2576835925,9702877095,8800921697,4066826339,1052252263,796666085,64153830,4711717095,3749276007,4634814951,1,215574657,16,21510304329,4029957201,1153860690,3150292065,4870313059,949675108,3794261095,9822811282,3373335717,5070104487,1427228769,1303996515,11303229540,559442147,188258535,4338092519,1,87768768,18,6450336329,2487145059,8806437781,21087232919,2678051745,3900851109,4030854485,5750801765,1572054374,4014228839,1375377440,670218277,2537961511,4331749,2360797415,544323941,3130706279,5155465703,1,167039936]
private theorem ok_15 : checkLeafNats false 21658 G_38 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,34887,6,72897908068731007845549,85104859587921771422822,122096551857145889473692,134540733804630363880691,39372505663183553965217,94059724927949995736323,16,1920001,5,190784,192013,256022,384033,64038,4224018,7,389952,32012,608017,192022,576030,576033,96035,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,5376006,7,290624,384012,192021,1408022,1152030,192035,256038,384044,5,3904,128009,64021,192032,192033,384009,5,3904,128009,64013,192032,192033,672050,7,22656,88012,88017,48022,96024,240033,24035,5184003,7,50624,384020,1600022,288030,1248033,480035,160038,776965,7,57744,38419,255126,34718,161569,41702,44263,13734,7,1036,4243,1878,1630,992,1633,1443,142,1,96,150,1,94,384026,5,3904,128009,64017,192032,192033,24,3303657502,2157187104,4133904417,86065190,1705243488,212661158,11728217057,153707601,5030057046,788153443,736122087,3163051297,2329900326,8543081880,1566840289,5401892326,11356001822,1624135206,1699526567,5405218855,59734113,1875728483,2410764390,372804007,2,22966592,618619649,39,24577152,3,3904,128009,64021,4,188605001,665119957,553748577,161381287,24578304,3,3904,128009,64017,6,231584201,238800906,672153937,149783,766390561,209696739,24576065,3,3904,128009,64021,6,885291977,627563146,236565397,650092256,889046369,142198823,24578305,3,3904,128009,64013,7,18856576,198194701,73182292,607345815,225600289,6461158,39556455,24576066,3,3904,128009,64017,7,107866889,1756328778,500805005,269388753,460945942,235564440,400117921,24577154,3,3904,128009,64013,7,4844352,707950473,102577808,123395541,20064096,314185633,6487655,8193155,2,11968,64019,3,90452626,318670998,50028711,122881156,5,190784,192013,256022,384033,64038,3,292758998,7992673,9117030,122882309,5,190784,192013,256022,384033,64038,5,139857878,5835416,63757472,9948003,30329382,8192069,2,11968,64019,7,179795072,50640653,37158224,165084375,517965089,91140326,3274343,270336068,7,389952,32012,608017,192022,576030,576033,96035,7,168991744,122959756,59007892,19363799,652059361,130799782,6437607,270338307,7,389952,32012,608017,192022,576030,576033,96035,3,4641613,125857238,25512993,24576070,4,10688,256009,64012,192033,2,387785568,469083425,1228871,5,1472,1609,3217,3223,1638,4,60224781,11415246,160569302,18618791,491520136,7,118848,448012,640021,1984023,384033,224038,480039,7,169219008,22607436,20881744,33653783,268694433,66237478,3318631,196608131,7,84672,448012,256021,192022,192032,1152033,192039,7,39101376,651142287,79970325,264708758,90663576,441215137,133910438,368640264,7,134208,288012,480017,1664023,384033,480035,64038,7,129198976,58068364,496284111,65716053,134587224,83559521,63479142,43008259,7,22656,88012,88017,48022,96024,240033,24035,7,82123648,216491856,46257685,150827030,354687384,840497630,293840353,24576265,3,3904,128009,64013,1,20649894,491520522,7,118848,448012,640021,1984023,384033,224038,480039,4,17894358,92895968,208970918,20663655,24577034,3,3904,128009,64021,7,1593683020,1195687760,2065652948,118735447,479392600,657824481,16893987,24578059,3,3904,128009,64017,7,228314816,859908810,2441510990,376802129,309292374,1219150497,163700711,24577036,3,3904,128009,64013,7,160602176,285745613,256205902,495064657,167567448,373317024,889675745,12301,1,97,7,25095744,315817676,96230417,75160670,2680352,4545697,5975719,24578062,3,3904,128009,64013,6,240755520,49823184,49442902,97678936,773360096,761050721,368640523,7,134208,288012,480017,1664023,384033,480035,64038,6,75566732,44444563,366749150,432962657,79286243,116371110,43012619,7,22656,88012,88017,48022,96024,240033,24035,3,312681493,284837089,32669479,24576139,4,10688,256009,64012,192033,7,6909376,128402383,44151248,279370901,271416664,635544929,200884902,24576266,4,10688,256009,64012,192033,6,280185425,80256534,295059550,468862049,147153958,15667879,1638477,2,2752,12823,7,90785536,477488394,66152268,44960592,65368087,84730406,19313767,368641037,7,104256,672013,480016,1664023,384033,480035,64038,6,540894474,32079628,177932817,237419096,262551456,580987297,196612618,7,84672,448012,256021,192022,192032,1152033,192039,5,10888975,418170065,767848545,11221411,4782438,491520135,7,88896,832013,640020,1984023,384033,224038,480039,5,163834509,47883798,390133345,82220771,6097894,368640271,7,104256,672013,480016,1664023,384033,480035,64038,4,99186898,39800084,377040801,22928742,331777028,7,50624,384020,1600022,288030,1248033,480035,160038,3,222701969,129535890,208098977,491522061,7,88896,832013,640020,1984023,384033,224038,480039,7,14326656,460282314,314884878,17392405,246434656,200743777,48431143,1228879,5,1472,1609,3221,3223,1638,2,272070422,33759270,49727493,7,57744,38419,255126,34718,161569,41702,44263,7,2217920,155686089,150716810,236321173,535462624,514895137,51436519,24583179,7,25152,96009,32017,32020,96024,192032,96033,1,21947745,0,0,8,30704230,25179738790,28708050017,567157863,1595856419,3001505889,4888959075,10692741222,3,140067138,1053422083,183542916,9,7678276169,1455841891,8270811811,4839989926,19399947617,470779238,4523718115,7504013345,337307879,4,3349829,790056128,635223044,85983937,6,14756078153,1303716641,1556665891,19549235232,16316753953,2843564131,2,173735490,240484608,9,6824817225,143462986,302039655,494851416,391783975,3739527265,3866470502,1879230567,796027111,4,184066693,37449539,57502208,14525697,7,25758184009,51238240,918251559,3285551201,1079093347,6686001254,1316063463,3,192538949,295427587,234822080,18,450175832,1407869926,202736743,8734786774,14696113377,6946690465,12793345446,10790995870,565962663,38049671200,54113282081,8159938598,44529440865,24561834086,543348839,1505085670,2808613286,22600167,4,99719554,16925760,54103684,137681025,8,12622611046,6127330389,2916938919,4646430243,23119419424,6307092513,33757223,723974375,2,126373378,120897216,16,6120317513,150184522,100119121,2212491875,3526754918,2161287846,37237134561,1445701091,4754961894,3375920615,11168331681,1703077921,8986171494,6527477863,1193773287,610060711,3,254611973,365689216,251567812,8,11284910665,1169166951,95249763,15007037473,419703014,713222375,301144486,49224103,2,475657156,913252161,15,450970406,381027111,846267495,45151790305,8023110998,13592450464,12174624673,9549965344,41149274145,5152376867,2342033446,12868626529,5268801638,2843953255,168995047,4,145364290,236020549,116631744,18283844,11,16233435721,1159492198,6597276263,13247640673,1800893542,7488779430,2327274979,8308758625,12486441062,2358503654,249264359,4,298943234,300918147,203264896,157824004,8,6565503561,532976231,1677952483,7365441057,15664679,7796389985,2140174435,36374759,3,94003459,852110852,338037377,16,3855766119,3642856214,2094994214,3478889557,1265857624,1178666087,11352032480,1915229409,2027349408,77259708321,11926018080,19221022753,19882121313,12083472483,125085923,65591783,3,87909765,566057155,536405124,13,75387465,12592230986,1034646115,11201229793,2573141073,9902031954,11156903009,2105164899,2277295267,28663915937,22294132833,8781989990,9717991,1,556723139,18,12526514761,18464457290,7728378467,9872855655,17644106645,1881113511,4552045909,7232582998,7802598753,2771027303,2866931105,3437488160,17467967521,1528911911,4677892198,5422475367,144980195,811358695,1,121261445]
private theorem ok_16 : checkLeafNats false 21658 G_39 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,81949,8,66455780505780634856620,127848658250078558930055,149375159615120856302892,60430679848345816710237,55518228770378564291741,72116036323077705338326,1821611281723447415989,67806980583803763223851,18,5248001,6,511168,576013,640033,512037,64038,384039,1184018,7,109888,144017,16020,224030,128033,16035,16039,13568036,7,1229888,2496021,1408030,1536033,192035,640037,512039,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,5376006,7,290624,384012,192021,1408022,1152030,192035,256038,384044,5,3904,128009,64021,192032,192033,384009,5,3904,128009,64013,192032,192033,1776050,7,71808,224012,128017,120030,576033,72035,72039,832003,7,9664,64020,32030,64033,160037,48038,176039,360197,7,19920,10133,68182,50913,48997,11942,14247,27136038,7,68928,3776021,9088030,1280033,1856035,1664037,2688039,142,1,96,150,1,94,384026,5,3904,128009,64017,192032,192033,192052,7,3904,16009,32012,16021,16032,80033,16037,384012,6,21696,160009,32021,224032,160033,32037,23,3877822494,161103910,624480870,2586841878,2410095390,461517606,592048935,3030197334,6329984096,1909458022,993338654,1409656161,11633407454,3310790118,2268456865,2808686503,57268257,6130669669,3316123750,4833757287,303413479,391772517,107256295,1,477240640,41,24577152,3,3904,128009,64021,4,392776137,482518037,402800289,205730725,24578304,3,3904,128009,64017,3,358674185,479371345,25765542,24576065,3,3904,128009,64021,6,641567497,793163722,306107477,353781472,548761185,233130405,24578305,3,3904,128009,64013,6,18971712,530347465,44956176,208531410,839080097,951205,24576066,3,3904,128009,64017,7,75226240,207065737,141613965,448768145,286515223,197832353,223421799,24577154,3,3904,128009,64013,7,16220480,203115209,132686989,82544656,299680151,143617057,49989861,868353155,7,1229888,2496021,1408030,1536033,192035,640037,512039,5,32280145,14950482,92867670,124737696,29413989,335873156,6,511168,576013,640033,512037,64038,384039,3,113685641,142537121,40852261,335874309,6,511168,576013,640033,512037,64038,384039,4,78613974,145839200,82377249,76429605,868352069,7,1229888,2496021,1408030,1536033,192035,640037,512039,7,203445760,55104333,27430736,20943767,333580513,26647139,78053990,75776068,7,109888,144017,16020,224030,128033,16035,16039,7,168334400,112744524,113976916,89663390,273875425,99918115,80423973,75778307,7,109888,144017,16020,224030,128033,16035,16039,5,37029461,92838294,211635297,102632037,23508134,24576070,4,10688,256009,64012,192033,3,254189152,360494049,29369127,1228871,5,1472,1609,3217,3223,1638,6,21310669,148480142,229868438,70590049,17526629,29461542,147456136,7,16192,32009,128012,192021,832023,192037,32038,7,165486784,47472909,42313425,91912097,52518501,79703206,64423143,12288131,7,3904,16009,32012,16021,16032,80033,16037,7,60428096,87120460,7682000,313171678,307562721,55961379,43176871,368640264,7,134208,288012,480017,1664023,384033,480035,64038,7,121591616,150982412,16790865,24081559,319561889,11497189,3495718,113664259,7,71808,224012,128017,120030,576033,72035,72039,7,59912704,184924621,269397776,1137824734,16501920,62189094,200589863,24576265,3,3904,128009,64013,3,223057225,20411537,111079334,147456522,7,16192,32009,128012,192021,832023,192037,32038,5,196776012,25917205,62648033,168199206,7836647,24577034,3,3904,128009,64021,7,291192768,598011593,444347468,380717012,292564695,1344556833,210863463,24578059,3,3904,128009,64017,7,274973120,34840585,387137868,379773520,626090007,847835617,142086565,24577036,3,3904,128009,64013,7,176249920,662516553,372137804,207043857,533678678,768843105,37013735,12301,1,97,5,399970826,190609100,77475934,36571936,55574437,24578062,3,3904,128009,64013,5,244462848,176938572,372686496,32796961,33345125,368640523,7,134208,288012,480017,1664023,384033,480035,64038,5,65914449,153759390,169945953,85238694,43770663,113668619,7,71808,224012,128017,120030,576033,72035,72039,4,109402131,395263061,492336545,52457445,24576139,4,10688,256009,64012,192033,7,2732032,133020688,356027733,59511639,480464353,121767331,79304230,24576266,4,10688,256009,64012,192033,6,402547153,250821718,31344542,664865953,166597029,187518758,1638477,2,2752,12823,7,104610048,22416073,158733388,24680209,51832032,34380197,47253670,24583178,6,21696,160009,32021,224032,160033,32037,1,69233297,368641037,7,104256,672013,480016,1664023,384033,480035,64038,6,78131786,198755276,80544785,46433687,257693921,105785447,12292618,7,3904,16009,32012,16021,16032,80033,16037,3,244443473,592166561,78947046,147456135,7,6208,32009,256013,192020,832023,192037,32038,4,50535501,308941153,68977894,68332711,368640271,7,104256,672013,480016,1664023,384033,480035,64038,4,138247890,13161750,264285089,20981222,53249028,7,9664,64020,32030,64033,160037,48038,176039,6,116459729,45095698,42334870,68145824,129972321,60650535,147456528,6,5312,64009,128013,192020,192035,192038,2,11498214,11104167,147458061,7,6208,32009,256013,192020,832023,192037,32038,5,428672713,189538510,260057621,444013601,121279013,1228879,5,1472,1609,3221,3223,1638,2,26496534,19002214,23054341,7,19920,10133,68182,50913,48997,11942,14247,4,78136330,45084821,277607840,26115557,368640081,7,134208,288012,480017,1664023,384033,480035,64038,2,51835729,65315110,0,0,8,2743288422,9498383014,30864798817,844026982,5429622881,353204326,4121106535,317872551,5,13590401,532986946,13403843,527687236,23484293,7,3833709158,15011607206,10363839841,1403971681,1089099877,7560714342,72005991,5,23514433,370689219,966071360,82042820,438123462,4,7348531785,5206738849,18823821345,3282974822,5,203398081,170770690,158278467,127647172,634262149,7,1867543113,6754743713,3053398055,4186425445,3349403750,663751014,2065561959,5,189434311,439489986,175221440,87537668,170501061,7,6480814665,24054391370,10425791905,4574537830,1894799463,2338847079,184134055,5,12713223,343593986,377283971,1182240512,185416645,15,5522379553,1382323285,4594250977,272586081,978003302,2710410599,11641468833,13955626917,343099302,3460442144,3604138022,6506186854,6402349159,777873766,2931612007,5,36834305,118558791,29791491,1026780676,457382021,10,637080137,16225501798,1533895271,8529195681,4872668245,2831578471,16699979808,10379253793,1127237669,352446823,2,241741377,266794179,13,3830538825,1618420298,9556562534,1972834982,156362069,8408028513,6314034593,2772026854,7334910049,14150731877,5758904422,4159887718,2937936231,5,99705857,313359043,576310592,75866950,145342661,8,6810513993,13714520097,1804072999,2476071013,2104203366,526129510,1053747559,545372582,5,72680455,18539971,200202880,716409348,317686277,15,3974185638,4919784103,2277053214,3380126805,46810359009,2913678678,8556684638,2076054886,2724058471,15433586593,26059651105,1637107750,9182287911,3030960230,1028041063,4,6922119,321059587,718554752,214582916,8,29030048329,11501376609,3649946726,15815681953,6797781094,5958604903,1742604647,2972071,6,148569153,367239,379818818,55535875,49762758,390032709,5,22694019657,1883280486,7326664737,1028102247,638839143,4,64606657,3069763,683151168,97646214,17,178516645,13664158486,3642954529,8707687206,5455705173,7396447454,23599498464,320558439,4580095902,6387861408,81784121249,2239809447,1512691745,5103257639,5564209254,12459657319,403093863,2,607630914,133134854,18,4181623369,2963870801,2728043606,5418234977,2087433318,316212327,2774062246,2680935591,597972263,26952390049,4961494945,4762728480,17055410273,7742756966,1161074791,225003942,828426663,136735207,1,476414592,11,18660729417,16988095063,5121700757,2021528917,3320677729,4237550949,691189153,4260456481,7780829285,1528576102,1023297893,2,66933954,463868421]
private theorem ok_17 : checkLeafNats false 21658 G_40 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,0,0,18,64001,3,6976,32022,32032,128018,2,11968,64015,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384006,5,3904,128009,64021,192027,192030,230444,6,9152,25609,12821,38422,38424,76833,32009,5,64,16014,16018,16027,16033,48050,5,1984,32015,16024,8032,8033,76826,6,1984,12817,25618,12822,12824,25633,96033,6,4032,16014,16024,48027,32032,32033,131,1,91,76810,7,5568,12809,12817,12818,25622,25624,12833,1536012,7,112192,512009,64021,384022,192030,192031,384033,166,2,88,94,133,1,95,150,1,94,22,2611073048,8190276182,4355646040,14979297889,16124596894,1585320608,931656470,4895130392,10365551569,10274677846,3663217752,5406479456,4073674078,11238004120,2145133984,19864880545,4978816539,7978366494,5941552865,14256482206,13416077281,13391829025,0,42,24577152,3,3904,128009,64021,5,1036557897,145973002,624771541,782845664,547385505,24576065,3,3904,128009,64021,7,51929728,169650894,122135250,415431838,472197727,126075680,358619233,2050305,3,64,16014,16018,5,55264960,48462857,15325777,495930464,459838049,24576066,3,3904,128009,64017,7,38584704,438153745,97809490,332374422,686785560,72343963,253915169,2049154,3,64,16014,16018,6,633876361,608142542,849286550,74112344,1189445856,166434145,8193155,2,11968,64019,6,80071497,63650250,122932881,228400214,49944,136392161,4097156,3,6976,32022,32032,5,68528529,674974870,86638616,480827808,66450977,8192069,2,11968,64019,7,184058112,12137356,72248271,191218515,68705432,29830235,176536672,8192068,2,11968,64015,7,146577472,186015953,365290195,145496411,140780575,258157536,11838369,8194307,2,11968,64015,7,35385728,314163150,79302997,9447576,402235675,216398367,464183073,9216070,6,8512,56009,16017,24024,48032,48033,3,213755798,62259160,78466593,2055174,5,64,16014,16018,16027,16033,2,116250264,140510689,24576071,6,10688,256009,64012,192027,192030,192032,1,116425056,24576136,5,3904,128009,64021,192030,192032,7,95101568,883049938,159673045,392218776,568187934,129756063,150228001,6144261,6,4032,16014,16024,48027,32032,32033,2,503932118,355168480,16384131,5,11968,64019,64030,64032,64033,7,12357440,45873676,44681809,612992731,90129567,640759904,142057313,2728200,7,14217,7820,3217,9624,11739,9630,21344,7,111580032,462085769,210762517,567760091,258673630,92393567,68534752,3072259,5,1984,32015,16024,8032,8033,6,161065993,529832408,298489947,648470302,262041247,326827360,2048265,3,64,16014,16018,4,920891218,354352856,81433051,22956449,12288074,6,3904,128009,64021,96027,96030,96032,3,209749718,31965407,260437984,24576267,3,3904,128009,64017,5,793521097,891652753,848879640,871931040,409733601,24576524,5,3904,128009,64021,192030,192032,4,243087305,332480906,41797137,505903262,8461,1,96,7,94317449,181800593,552164245,146680856,337952411,294716958,768339488,8334,1,96,7,15622336,230535825,1447149586,215337301,216461720,297047456,159088865,8710,1,96,7,70448960,582216457,310299340,68951061,387490334,420688928,142746209,24576135,5,3904,128009,64017,192031,192032,3,202498134,100664095,239019360,24576527,5,3904,128009,64017,192031,192032,3,10868629,78115224,173772897,3076624,5,1984,32015,16024,8032,8033,4,374992469,1362526,345876512,139208225,4922384,7,5568,12809,12817,12818,25622,25624,12833,2,66878293,37630368,9216144,6,8512,56009,16017,24024,48032,48033,6,630684694,531291352,492672734,348352095,1124224160,193497953,2728464,7,14217,7820,3217,9624,11739,9630,21344,6,141903753,169454677,543252760,874513630,159749535,176207136,9216268,6,8512,56009,16017,24024,48032,48033,5,814260495,1108543318,141212504,601373598,1304915424,24578064,3,3904,128009,64017,7,445006016,488817548,234670865,1133472082,712163608,1296322528,637944033,10245,1,95,7,31550016,35349262,85826709,120127894,343564824,349020447,214233953,24577036,3,3904,128009,64021,7,429606272,293483217,27588882,142848728,287386267,275083040,269057249,24576266,5,3904,128009,64021,192027,192032,3,56153673,383107478,466809888,2050065,3,64,16014,16018,5,262777472,208067852,259508561,358962392,263669472,6148625,6,4032,16014,16024,48027,32032,32033,4,65360145,48423704,40496926,87554401,9220,1,91,7,219333129,231484042,54164812,315708113,272958168,186826784,117186145,2049039,3,64,16014,16018,7,174007808,638478673,1315090835,225309851,9373471,85226016,146266337,16388620,5,11968,64019,64030,64032,64033,5,322102609,295225432,141864795,285332254,525245728,14745681,6,24896,102409,12817,76824,38432,38433,2,112645142,33638369,0,0,10,5711372873,11493843553,8795538069,1516774741,30462510486,46761125280,3559179800,5212628512,12162799648,2093193313,0,11,16941285961,1996309080,6508819089,4713948241,23920924054,38686295456,41401107873,920622616,139044384,10515191840,29854504993,0,14,3541688905,48893801098,5898351253,5671228190,18058548318,8615732320,9985373281,12859233686,23830267416,38338455070,6714238496,20221523489,11259783070,2163935329,0,12,12087226977,73798914698,5946913432,16417936033,6977471576,1798079585,3977921877,22588216726,11484091800,20070770080,5054518689,2939319838,0,12,15218561609,15083291224,6540923489,15081644682,5352465489,4202464344,1739576472,32303555990,20524434848,4734461470,6669895200,3452147233,0,15,7449715273,3804222048,7369097888,3562361953,13268600152,1012438368,3517068694,638981528,15292151199,19409511966,7177360927,8536634913,43287017374,14071646112,810854497,0,16,3628601929,108474196566,38012645984,13294138337,3867432024,47049131414,11126322592,5190006177,10750109208,48553674270,6244881952,29904012833,57768900510,65852438433,3352946721,16605886561,0,13,18084782665,19515200074,2728264277,10006487640,11453592160,3956343393,685462624,4328105301,11809162591,31884068246,43600934296,26004030880,22539655135,0,12,26153534025,1206473302,13212586592,860754584,5011547480,18069824918,24734791072,3330098593,7521113633,13105493918,11064334368,10057279585,0,17,20421497417,2830078552,6236607121,215008152,3574133854,4555523169,11537728673,1612174680,5621171552,3716965782,10674726296,39257687457,7553250840,19457054241,1730349088,42134120481,1757038689,0,11,35359318601,27277439585,4245443665,36002522198,6174676118,1064899928,49252791702,21342746142,16937629216,47419176864,13992028257,0,7,2371117641,10908283478,18954958230,11255915936,6079444512,6134712222,1985833057,0,20,42384712265,12622090848,14899270241,5860901525,2188543062,9978213471,2702148704,1165173857,28830999712,20241700001,512959704,601797976,10540959126,11036296728,20845086238,17660679712,19730617889,6906701726,13612169249,7399127137,0,21,692809752,4098220617,3241067104,11288818326,20620054,18854228945,26044404696,3310744657,11815613526,5944390747,2364240992,14406796448,4578313432,18653754776,4505736608,24885867937,8322147864,4366214688,4012500513,3600721633,16052213793,0,17,20301550153,5449233749,15129765215,1106740576,36715931032,35906450846,6805906848,15446930849,6132471320,22550545951,18348008992,1911838241,5978036127,4594972576,2802632672,5703354401,1390245985,0]
private theorem ok_18 : checkLeafNats false 21658 G_41 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,25002,10,111623410554649776479260,99982242462254917878997,1812596644772656198815,39410628006325660892220,1809340542432649718785,57229566598510366737669,78536653039878694386703,129331655340191733826653,63429663924036378063902,66654860187581695585288,18,64001,3,6976,32022,32032,128018,2,11968,64015,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384006,6,15936,32012,32021,96022,96030,96033,384044,4,3904,192007,128009,64021,32009,4,64,16007,16014,16018,153612,6,5696,76807,102409,12821,38430,38431,153650,7,5184,38407,12812,38415,12817,38424,38432,384026,4,3904,192007,128009,64017,128033,5,6976,32007,32022,32024,64032,131,2,71,97,96010,6,6208,24007,32009,16017,24022,24024,133,1,95,150,1,94,166,2,88,94,25,1447141391,948039697,1708253203,8563486742,1911402520,4975755294,6843625932,9177448928,6422999521,11628094040,16298832478,430306065,4323050259,1558496024,9713914656,2215641889,9758679969,645973073,5175452758,6593422424,6343570529,13019153816,2812544542,8044803617,14887196705,3,84859456,50124801,113750274,41,24577152,3,3904,128009,64021,2,371760265,246883285,24576065,3,3904,128009,64021,6,1289629383,1425714249,539644949,631058078,1017090655,916308960,2050305,3,64,16014,16018,6,717926343,716457609,15189137,332329106,406350687,540275552,24576066,3,3904,128009,64017,7,47495232,534108551,380642252,50609041,1275773778,584327576,35653600,2049154,3,64,16014,16018,7,480307015,105515273,90963660,1008404690,300208149,46843160,434746464,8193155,2,11968,64019,6,33208135,296867274,78383052,34462865,362553558,20066206,4097156,3,6976,32022,32032,3,239220054,17540256,4431841,4098309,3,6976,32022,32032,1,424161686,8192069,2,11968,64019,7,162738816,596561799,105229580,77180754,169879134,471216096,289318817,8192068,2,11968,64015,7,193617152,397375815,83990418,213293662,10393119,118942752,154926753,8194307,2,11968,64015,3,13050823,169463126,70440408,24576070,5,10688,192007,256009,64012,192032,2,370358151,136588638,24576071,7,25152,96009,32012,32017,96030,96032,96033,6,31829321,195562834,172620182,22611999,352300704,13826977,8193159,5,10048,32009,32031,32032,32033,2,304268374,93212705,24576136,5,3904,128009,64021,192030,192032,7,283855111,583031057,1315975954,593465557,560430168,1009963871,444428448,8192261,5,6976,32007,32022,32024,64032,5,67271445,139569240,223000862,157177119,17740001,24576131,6,3904,192007,128009,64021,192030,192032,7,92056320,482708999,147767314,384017822,99959007,194216160,371374369,73728073,7,26432,64009,192012,128017,192024,384032,192033,2,30439697,86207000,73728264,7,26432,64009,192012,128017,192024,384032,192033,7,128652672,103461449,128859340,64613973,345361302,205871262,128745057,9830659,7,5184,38407,12812,38415,12817,38424,38432,7,521226631,234314961,708861784,314079838,1013572127,423502048,233336289,2048266,3,64,16014,16018,1,302268042,16384075,6,15808,64009,64021,64030,64032,64033,6,68135433,428750,87437910,152553119,39885280,7244769,24576268,3,3904,128009,64017,3,654250321,501249362,379417112,24576525,5,3904,128009,64021,192030,192032,5,106395849,148092373,187101078,381845278,317185121,8462,1,96,7,12107776,133149004,251565845,106538136,57506782,422407072,38334497,8329,1,96,7,7594695,712565137,960920658,561165717,415281496,697452127,370390752,8710,1,96,7,21714240,2938247,194266761,230550156,153062545,174869336,476992928,24576135,5,3904,128009,64017,192031,192032,6,83244947,31546325,28042590,152063775,137747552,34900193,9835023,7,5184,38407,12812,38415,12817,38424,38432,5,215224775,77227923,10506974,259155039,510359840,6151183,6,6208,24007,32009,16017,24022,24024,2,92952597,100797536,24576143,5,10688,192007,256009,64012,192032,6,476824467,192625045,361763990,29132504,80416479,830331616,73728527,7,26432,64009,192012,128017,192024,384032,192033,6,735950730,244675157,238973270,214125272,471543390,188532193,24576269,5,10688,192007,256009,64012,192032,7,4087040,775260495,62769813,418993558,163349464,404044766,801556128,24578063,3,3904,128009,64017,7,415209472,347939591,77127753,352533585,133159510,293677208,721529312,10245,1,95,5,883283,272755029,2012886,872671,129814816,24577037,3,3904,128009,64021,7,317363968,276045575,45715977,570211793,41736021,247177432,167831584,6144267,5,4032,16014,16024,32032,16033,6,45649737,443222034,165674902,118276127,336852384,56367521,2050064,3,64,16014,16018,7,675036295,2829456206,1410646801,136577941,819272408,1315924447,516682400,9220,2,71,97,5,133612999,652538447,186558872,161780894,105143392,2049041,3,64,16014,16018,7,250935616,685028039,98768209,178126290,4475352,99509664,437563553,24580621,6,3904,192007,128009,64021,192030,192032,3,678983439,32780945,312840032,0,0,6,5147906633,27352187552,15917859934,2812413272,5319947806,4975097375,4,2266880,303854273,236961603,45099204,6,9784021600,18149663329,804582741,16328140118,194364830,3014964640,3,140021184,1123703746,233755013,10,772235734,22393188937,15862096480,11985597077,4670477078,1979876438,632431960,3648075158,5142095262,7454898208,6,1025798,188300039,28634304,220182915,19169540,114071685,5,1163556181,1643189590,510752160,12082902558,4853225376,5,177917063,177795201,86712643,42672516,932447429,5,4018373208,3835888726,7504993,13024757142,8408253984,3,44319808,159443713,82040836,18,9932333534,832344673,34180723360,13396722654,4132926549,3425879382,2082510168,943703393,511399318,12129265048,71607055774,21403694497,9091601950,14794020383,8079640478,27328288672,785643489,2178263137,2,276659776,208260610,5,1548087905,20106650262,44347187872,2089362518,14107866518,3,155037255,199000832,24355332,10,12537442889,26610729568,453010773,7184184662,7147668831,30083577246,3680692127,39333291936,7406233567,10146584608,4,246128711,400401344,119418689,18579525,8,13173338720,499643032,4701967126,4709016657,174457944,16124798368,1241044510,936859681,4,246803456,124923841,155095426,85499971,16,1548911062,21921530334,1740706401,4971258506,15947006616,3685806753,1042142293,10023441622,3111069016,7131333982,13963117974,34749535640,35341567390,23331276192,11638296,11931977630,2,171184768,342900674,7,54322393673,20109218400,18489574486,20110316950,731174302,16977692190,3098019872,6,121130822,34837896,162427713,3187778,240979203,68907652,5,19936772681,26782724704,2415268449,11850278304,6386739233,4,133849408,259541505,95604356,273551749,17,2761560534,3732623832,21199811038,449864161,38756106825,32466424479,44719481504,2230404181,2333930591,12438557792,8698545366,12554888408,3038844257,12050503064,37172336030,11906770336,12955682334,3,188312192,186847809,243999874,15,148197841,19696407113,7498396312,7931892384,2775393048,4887213009,40185344982,3427918936,3604005982,4972406166,9909040536,9570071966,16750818720,343639457,3918149144,4,12703878,214780935,240316865,115467460,12,6781198806,12112675294,5890847305,16489632330,1048887896,6354003285,705647958,4196742495,5615650208,445609502,3875579423,2771982240,1,23680201]
private theorem ok_19 : checkLeafNats false 21658 G_42 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,0,2,149381279167712152122475,50798693859634847931484,19,128001,2,11968,64011,1536018,7,149824,64020,128023,256027,576030,320031,128032,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,768090,5,10688,256009,64020,192030,192031,384006,5,3904,128009,64021,192027,192030,1536044,7,78656,256009,320021,384022,192030,192031,384032,153609,5,9152,25609,12813,38422,38432,384012,7,28224,192009,32016,32021,96022,192030,96032,704033,7,30656,64016,96019,160023,32024,288027,160032,131,1,91,64010,3,6976,32022,32031,166,2,88,94,15364,4,1856,2569,2576,7710,150,1,94,61466,7,3776,10249,2580,15382,23070,23071,15392,209,1,93,384076,4,10688,256009,64016,192030,26,99983376,6774472726,10496053272,16514064414,1738244128,8250405464,10001159008,121013150,4476662809,5012309019,2365027359,17564542110,3047482528,8212366549,24637658326,4098757973,11185366363,12482913631,7875028320,8167187862,20213183902,11516147104,14357567003,7694620191,27390379935,15460222944,1,9681856,46,24577152,3,3904,128009,64021,7,1280057865,677541140,823657429,831101209,627779230,602834527,950308000,49154304,5,10688,256009,64020,192030,192031,4,813338642,91059741,1224511262,309397088,24576065,3,3904,128009,64021,4,545224149,219032534,1007328798,59456543,24578305,3,3904,128009,64013,2,202794781,520937120,49152066,5,10688,256009,64020,192030,192031,7,177440640,1013097993,557471629,17083728,1474042008,1617160542,246466080,24577154,3,3904,128009,64013,3,28338121,455044622,110363232,8193155,2,11968,64019,3,38513293,572599381,865606046,8193156,2,11968,64011,7,238272,115675152,344926678,1314100632,114055323,1665204190,74451104,8194309,2,11968,64011,2,151233481,30483222,8192069,2,11968,64019,6,51228621,88784210,101352598,211667995,448942686,187559648,98304068,7,149824,64020,128023,256027,576030,320031,128032,7,5499136,49379733,213659291,201158493,471427870,172836639,314478176,98306307,7,149824,64020,128023,256027,576030,320031,128032,2,54138441,220537503,8192070,5,10048,32009,32025,32031,32032,2,50029214,81967391,49152071,7,10688,256009,64020,384025,384027,192030,192031,3,14052630,281315422,178953887,8328,1,89,7,223328973,684441108,650971797,573399127,432866968,990665950,60415904,49154312,7,10688,256009,64020,384025,384027,192030,192031,1,208761438,45056261,7,30656,64016,96019,160023,32024,288027,160032,7,159317120,194771083,372885205,54698457,151195739,385223134,32241952,16384131,5,11968,64019,64025,64030,64032,6,9425792,476892500,291379158,872700763,11440030,229519008,8265,3,89,91,95,2,168165019,417153565,8456,3,89,91,95,7,352769993,135076493,366413076,780217109,469257494,172722011,598032543,3277059,7,2752,12823,12824,12827,25630,12831,12832,7,5792457,61876365,770865428,1233634069,340716187,107375517,336861918,49152266,5,10688,256009,64020,192030,192031,2,312000536,3731614,8715,1,89,7,13893888,517433609,203287316,590028701,585473054,450336095,155373088,10508,1,93,1,151231257,8327,1,93,7,591251337,48301069,1335050130,552369941,315755479,607177435,609139742,8717,1,93,6,753803209,463952536,320441755,596706781,926028254,358208735,16388621,5,11968,64011,64029,64030,64032,3,131995611,73815389,454575968,16384132,5,11968,64011,64029,64030,64032,7,62217664,614249933,66811150,38810646,905816,494560735,212141472,8270,1,95,5,2855189,675506072,1959102750,810134495,305899232,8448,1,95,7,269507209,339122384,485699284,31442709,311172632,767371801,73776160,24577037,3,3904,128009,64013,7,144488704,1328667275,850731668,712525271,2060770200,3371734878,826194464,8192267,5,10048,32009,32025,32031,32032,5,217372379,13869085,559224030,454911519,265554528,9353,2,88,93,5,87942795,224582675,113225560,64338713,418693915,45060623,7,30656,64016,96019,160023,32024,288027,160032,6,390684873,89275981,436121934,55029334,164222750,505501408,983119,4,1856,2569,2576,7711,2,94610773,57215640,8464,2,88,93,6,89169815,149265368,318849881,71983771,197207773,121250912,8719,2,88,93,5,925202638,280858585,503478683,284023965,314645470,24577035,3,3904,128009,64021,7,335620736,508279373,782866901,853659223,1531422811,1255798942,319790496,16388619,5,11968,64019,64025,64030,64032,3,776455067,686780190,166101664,9219,2,88,94,5,10948224,261848534,256783128,180205087,66578528,24578063,3,3904,128009,64013,7,185712960,1564045459,861654548,747276630,805198494,848988063,397800096,24583176,5,3904,128009,64021,192027,192030,3,259609302,85642462,165669279,24577160,5,3904,128009,64021,192025,192027,1,99480726,8721,2,88,94,2,1025659849,109975520,12806,3,89,91,96,5,278087511,1151160792,196525977,2283836382,502569824,8338,3,89,91,96,1,237665561,0,0,7,2030985801,2193883737,76032590431,1863423520,12374968032,5027997535,14415071135,2,255467201,609961152,7,7718757983,32167774,7318239071,37200725919,21296859040,22430504927,14051407904,1,433566464,13,19508982357,31977173599,16019797334,9312478558,7975671190,7874541086,329840160,13508822622,10691581791,38417139614,41843058591,3500148704,4955617312,1,359466753,14,3772170840,61193327199,5927957088,10668148053,18940101974,20078478686,7004906847,949024096,13778650527,14385743392,21504366495,5497255840,15159715807,1046751200,1,1143752768,13,176718425,2404209696,1580369302,2890651032,6942586400,536295007,3768813152,2770437983,2671613792,42714945438,68284491679,6001813471,7060961312,0,9,15983940169,14129423582,2933134688,16601826719,31992575518,5713184350,1958970976,64421717918,12267014111,2,185582081,66835328,8,1393984095,2258400598,681387552,8697013984,18982352798,50357700511,20232693727,6850197472,1,161763521,20,81458979401,20191326802,48878641757,102210998878,25458344543,23418880608,19564672160,59483166112,23017412189,18819167838,20803450463,35178276448,963606365,7335540574,3290883935,82538973086,44997420959,33197397920,28245010400,22219540512,0,12,9052631647,32244990879,1580209182,8018797976,16461383134,28178888222,7689205280,16825189982,28675466976,2344568672,16191678431,12390729760,1,414516352,12,19683799647,11315794656,4634457497,9241376286,359912992,12022802015,10586629854,26398287584,31585957790,15505450912,4005869535,17144268832,1,112585153,19,3897139232,12242698847,32353141472,43988837535,6263989600,5420955030,6567736728,67668649374,72845428127,7961347488,13902939678,13841368608,10050778843,570406749,18707134366,25964238751,44737050528,4900018143,10862573600,1,1674056640,8,3930874453,362455903,10516718496,24266671263,12191286688,6029256224,4615292640,3549501342,2,99685121,25414912,11,11853812297,7421870943,5068858272,15825441951,2829411673,1163539805,6988612960,9484727711,9848071584,8997033822,6888302624,1,903281472,19,44290835039,5221360224,3004421470,55324145047,10185663896,71299872155,25109595550,15141905824,1315239448,77281285662,23562438175,11961484832,18914387679,560441056,4091049823,150993557406,63986739103,10411755424,4948862943,2,720633089,591695296,19,1790341717,29203313241,3232051807,929358432,5394809695,26065224608,1593705822,759199072,4358014358,28980905368,32408675742,31479518623,12227634718,17958659615,686032480,6623774431,22685452190,14292875168,6107658272,2,11505473,686226240]
private theorem ok_20 : checkLeafNats false 21658 G_43 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,0,5,1807005341069139278904,100059861061526479899694,81095814518795055119445,89580920475238833155158,91053994275137132698722,17,64001,3,6976,32022,32033,48018,7,4032,8007,16018,8024,24030,8031,8033,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,128090,5,2112,32009,32018,32030,32031,192006,5,6976,32022,32024,64030,32032,384044,4,3904,192007,128009,64021,32009,4,64,16007,16014,16018,64012,5,2112,32007,32009,32014,32030,128033,5,6976,32007,32022,32024,64033,7427,7,850,7574,1816,2782,2911,992,6625,166,2,88,94,32004,3,4032,16014,16030,150,1,94,128026,6,2112,64007,32009,32018,32030,32031,64010,3,6976,32022,32031,24,20452896790,10655543327,7819661344,1337409569,4993675744,10563510879,6059549590,13445280671,8489284512,10717283487,19772785825,18736190688,1304446358,2463364504,2778322456,31860454942,2851845664,9031644705,31456937886,4034070431,24998049697,5986523104,10715080737,10887420001,1,878786624,44,24577152,3,3904,128009,64021,6,1102938567,2126995209,190280085,1013874462,549181279,452474849,8194304,5,2112,32009,32018,32030,32031,6,84193554,1747010134,424964894,1011422175,74282656,1338371745,24576065,3,3904,128009,64021,4,560289929,382757013,936748446,32361567,2050305,3,64,16014,16018,5,481810889,25140178,1880085782,200177630,2176842529,8192066,5,2112,32009,32018,32030,32031,7,103355456,1135184903,220159182,749272018,285970264,1042303712,123502433,2049154,3,64,16014,16018,6,505494151,1172393865,63409170,396416286,487335199,288280993,8193155,2,11968,64019,4,103196800,18504007,678565266,84975894,4097156,3,6976,32022,32033,7,79979584,37784967,3220181,1148889494,1251537176,1476823838,1040206049,4098309,3,6976,32022,32033,5,50718089,284644626,498409430,357526942,371048863,3072068,7,4032,8007,16018,8024,24030,8031,8033,6,267531015,112071113,79757202,308000350,57374239,91657953,3074307,7,4032,8007,16018,8024,24030,8031,8033,4,65723465,246876758,13602782,277077280,9830470,7,5696,76807,102409,12821,38430,38431,76833,3,21100694,74912414,48027231,4096071,6,4032,16018,16030,16031,16032,16033,7,26235776,5328841,176846350,208891602,17426326,18331032,130331422,8193159,6,7104,32014,32018,32022,32032,64033,5,208764873,420922962,339462742,65024736,66784737,24576136,5,3904,128009,64021,192030,192033,7,165008192,45732174,624562450,282049240,691858078,198471584,409151841,8192261,5,6976,32007,32022,32024,64033,7,144458240,689216014,151465554,209868182,736259160,1293554590,349122081,24576131,6,3904,192007,128009,64021,192030,192033,6,26656640,344711830,463767640,987398238,91742752,316992545,8192073,7,4032,16018,32024,48030,48031,16032,48033,2,35328991,16722849,8192264,7,4032,16018,32024,48030,48031,16032,48033,6,76923840,70866567,12083986,378856470,371474136,225598622,6144259,7,4032,32007,16018,32024,48030,32031,32033,7,510825479,466767561,600922258,95946838,384591896,405741342,185958751,8192266,5,2112,32009,32018,32030,32031,4,797383625,296295890,157331094,345486942,24576523,5,3904,128009,64021,192030,192033,6,276253321,74575186,656331742,497972319,345929248,277939681,2048135,5,64,16014,16018,16030,16033,4,167305287,194754326,358111902,392622879,2048524,5,64,16014,16018,16030,16033,2,191959966,1013502175,2052620,6,64,16007,16014,16018,16030,16033,4,68944647,28054165,828484382,266537759,2048132,6,64,16007,16014,16018,16030,16033,4,1024053769,218023058,45575712,469012897,8269,1,95,6,1047295894,256518680,658794974,650659679,305866976,693351713,8448,1,95,7,804750727,1706648201,1259884114,892615317,1717590302,302554335,1758324385,2049036,3,64,16014,16018,7,313944704,473041159,161956629,2512155350,397389464,2020953246,2516696161,9830667,7,5696,76807,102409,12821,38430,38431,76833,6,77660487,552430419,2196326934,200615454,1253817183,2048969825,8196622,5,6976,32007,32022,32024,64033,3,87435911,87464206,416441630,2048078,3,4032,16014,16031,2,298792711,233606230,16384271,7,7104,32014,32018,32022,64024,32032,128033,4,84397449,250343126,108691744,488724001,16384526,7,7104,32014,32018,32022,64024,32032,128033,3,833396617,98377440,722039713,24577035,3,3904,128009,64021,7,454695616,402234183,231684245,986097686,350880792,1122072798,1615965473,24580619,6,3904,192007,128009,64021,192030,192033,4,822946518,218196120,1450015582,1123903137,1026315,5,1024,8007,16009,8030,8033,3,438321246,362236319,100738913,9219,2,88,94,4,480556437,430529176,532068382,300598879,2050062,3,64,16014,16018,5,692041863,1412950537,1132162326,644565918,1129357601,1229960,5,1088,1609,3221,4832,4833,2,14112265,26334037,8464,1,97,4,215815893,977476895,294352416,644530017,8710,1,97,7,2245184,21037319,1066828558,392039509,2017911702,1811588190,2196033121,8329,1,97,7,1325982215,209834574,234091858,53996822,8538008,598797216,677339233,12806,2,71,97,2,290976839,43230357,1,500242765791,0,10,1478509151,1301808287,1660658849,86878840214,43831182750,210710877601,27986515871,89408210849,6370330593,140552378465,1,5681601,5,66027221599,5716211102,13860541857,89840404383,15061780447,2,1651529152,43701698,14,1529164246,2715058782,26648642143,4235342433,7012909983,633804117,25646261598,16447198614,5115184542,7091144095,41311008670,84642617247,843884448,48098772961,1,320334912,10,19795771998,13409273173,36234327390,15819986271,15182149023,9258919838,27691898783,37840811937,40248469471,17679120481,3,2947139,400153920,2262212,7,8399570334,18056017822,9573771167,736376736,11084064673,4837627937,11989096545,1,730367936,15,2316521950,33527321174,28385092193,9536103646,3852055894,13413537118,3971024225,17228416406,7452341662,20716553631,26430023582,33830274975,7347517408,22877009889,823228449,1,164057984,9,84296348246,147691070047,63517381217,1217914015,41677706655,5564282273,12803454878,117525321631,95798867937,2,703066048,2374468,14,47018914377,14363406933,110686175838,84257768031,25885332065,20054787422,54036501910,145820923295,40172758433,88090490782,114863904671,68971693985,614651872,98216146913,0,11,4701323742,14567543382,75562537567,14793667169,112909604062,28965176735,18630706593,43269937054,76165072799,44698388385,30639314911,1,1304159232,18,4143079881,18928927190,8562946526,19481039327,5962830304,39821275742,886981217,50916070302,1187349663,23705797974,16865506654,2825061728,9020609889,996677023,63291570078,46602856353,12336789473,2744899617,1,41685633,16,6811595337,12319035999,30377227423,189754172822,297237996958,210801300895,271818593697,783189534,30009636766,145885521823,4241561504,169879938977,9081858016,138982467553,33578698785,115062872161,1,88295937,12,11227013705,14355120735,87202755990,2681902494,26082760095,146980738465,16402802590,23127173023,4431222689,48709228511,1564993569,31060002913,1,29036673,12,53508583894,14542582239,4409139806,14457435038,993330518,89928230302,520656287,103608468897,2186381216,117970061217,56793192417,64946382945,2,109935680,56501761,18,65246028254,35716080095,17077240288,9488782495,105933092054,41310639326,292109104534,121882174878,148184794527,426442913185,131647039006,8037713439,22399387169,114865489822,119375693729,72020334561,6327744545,145229371489,2,1856316096,75347137,14,15417324117,70609216095,8483537505,14594417566,4906050463,2966943061,2483168662,40023049630,68706629023,17001084832,38659139489,2060273632,91095951329,15600236577,0]
private theorem ok_21 : checkLeafNats false 21658 G_45 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,0,0,3,1797508328624258587758,92633892654440719772812,1798158131097055849576,16,384001,3,32704,64008,64013,768018,5,68288,128008,64020,192030,192031,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,768090,5,10688,256009,64020,192030,192031,46124,6,1856,2569,2576,7704,7713,15394,256009,5,9664,64013,64022,64031,64034,30732,6,1856,2569,2576,7709,15393,7714,230433,7,3136,64008,38413,12820,38423,76824,38434,131,1,91,166,2,88,94,15364,4,1856,2569,2576,7710,150,1,94,142,1,97,768100,5,31296,64016,64021,192023,192032,22,27964674635,117322324,17066852957,17432142430,21724734047,1196171874,2299904850,7339463510,750416734,6637429663,8964506530,1959023762,3805930654,7135225185,734684573,23030396318,12247164830,1771505568,6062225376,21775865825,1106999330,5254490210,0,45,24577152,3,3904,128009,64021,6,647836361,951474713,43023709,1089610398,499932383,503023970,49154304,5,10688,256009,64020,192030,192031,6,232729620,359227739,473617565,471914142,181706655,144587360,24576065,3,3904,128009,64021,4,290827657,254013781,242333855,311357602,24578305,3,3904,128009,64013,5,797866379,141486605,271847063,930844765,191675423,49152066,5,10688,256009,64020,192030,192031,7,189498184,132339792,690976404,496160981,114413719,355010072,203997538,24577154,3,3904,128009,64013,5,243798667,25724116,31514462,310609311,45913314,24577155,3,32704,64008,64021,5,81331648,188503560,83609485,155226708,177968792,24577156,3,32704,64008,64013,6,62695432,187254029,161698324,692586263,404808280,215318690,24578309,3,32704,64008,64013,4,95974472,189384915,89933591,106311970,49152068,5,68288,128008,64020,192030,192031,6,20447575,175738651,89508957,542849438,100670239,177922464,32768070,6,21824,64020,128023,64030,64031,128032,2,36684189,5148703,8327,1,89,7,133583552,146790472,150596365,46425749,25156823,161550944,73887330,32770311,6,21824,64020,128023,64030,64031,128032,2,47634334,71094690,14745861,7,3136,64008,38413,12820,38423,76824,38434,7,230203272,128675981,501184596,522321621,261503511,105421019,33360992,8192131,4,2496,32008,32025,32034,2,372674647,99556130,3072072,6,64,8008,16023,8027,16031,8032,1,20500573,3072263,6,64,8008,16023,8027,16031,8032,7,108223048,134601872,884738132,871536853,155266784,313564961,34566754,4096259,3,2496,32008,32031,5,17930697,18559445,247611231,14286816,63568737,49152265,5,10688,256009,64020,192030,192031,5,123872393,423812174,410857823,26307040,161079905,8714,1,89,5,267579465,26481877,290412126,83070495,33504482,8326,1,93,4,46577629,119160414,167969567,67950242,8715,1,93,1,118491677,24580619,6,2496,96008,32013,32020,96029,96034,5,301079763,130497174,47323608,140140382,281458082,24576132,6,2496,96008,32013,32020,96029,96034,5,35088384,361156877,83924564,255070680,179479202,8268,1,95,5,88566615,55130776,653230302,595817631,159685344,8448,1,95,7,868013833,161642637,747980436,986289429,509354071,338366048,780818466,24577035,3,3904,128009,64013,7,141882432,570586312,187004308,428820894,616503583,165106081,272595874,24576266,6,22592,64009,32013,96023,96031,96034,5,231971848,1311176203,38521175,659799070,730718431,14750221,7,3136,64008,38413,12820,38423,76824,38434,4,678714574,67276310,26374680,468011554,8717,2,88,93,4,139035083,370075213,40819166,127693664,24577034,3,3904,128009,64021,7,363373376,756111432,234083917,232561556,338146904,258911645,223465762,8196618,4,2496,32008,32025,32034,5,587505611,74035348,297694493,635755358,93276383,9219,2,88,94,7,73337160,53882381,288016660,205278229,269834647,333141976,332324642,24578061,3,3904,128009,64013,7,19352960,288648649,32466005,773771542,173943390,259517407,530989410,8199175,4,2496,32008,32032,32033,2,78150869,2814370,1638478,2,2752,12823,6,48696595,65917847,108094424,114609177,288292190,83115743,24583182,3,32704,64008,64013,7,143120256,70616969,8649877,83145879,253501151,179175520,78097378,9230,2,88,93,6,469128211,17985813,76721753,32395422,364743007,70706656,10254,1,93,5,60912917,90952537,35444254,104094431,35501280,24576069,3,32704,64008,64021,4,153712795,277330909,458228702,163526751,16385167,5,9664,64013,64022,64031,64034,4,40434197,66397526,31202017,119403234,9220,1,91,3,954724555,18902421,294475607,12809,1,94,3,644147806,449949535,177127521,10243,1,94,7,219877640,606806932,549107733,269803038,447805087,63134049,168315490,15360,1,97,2,470424462,270949154,0,0,8,2458694217,44985954911,3426317653,22140908895,3975464290,6704100953,9124632159,30652024735,2,154749376,182718785,7,32858374751,2003084894,12130182751,31222499231,970991522,23495628767,4512495584,1,27077249,13,4477874761,7654942046,467875169,2176800098,3712644702,10963916383,3619047261,17550870430,86579103,6910777311,4236040162,3345750113,2904795298,2,162246016,36812481,15,11352531529,5017301593,7947321951,3094046037,4159313246,16592332127,4931990882,4384630367,4128106082,2529482654,15313737631,9921816481,1438963618,7101769695,2021468194,2,14766848,137751361,10,12143383129,10166428255,9216005026,4442776930,26091022238,44235265951,5932521377,2539468770,3797362722,3307350114,1,39655616,13,10108588893,10032173983,9053537502,1670178018,2533696862,1595499871,1073571223,209311326,17544296350,1408198559,410654626,5766821857,76101602,1,112315136,11,1599959586,36140794594,26547852510,8881620318,4226340191,1456306013,33739007902,88910579615,16962545570,29771364319,28394055650,1,164239233,17,16851493449,17077588574,1817281119,5569471074,244921186,7770514338,9729807961,36325074526,7872964191,5907232605,7363323746,7212500894,34302842783,2492676002,8143706079,5732329440,4520450210,2,93891584,72839937,10,4411261518,1358668373,14472204889,1754407519,1129809246,10247190110,58338690975,23936976863,1168218081,2107156642,2,35761152,386793473,13,4867801694,6233727714,9419985762,13990900638,6110221663,6458238557,7583553118,2963740509,21980268382,18657671071,6198151135,6261651424,7975323810,2,104525888,120100161,15,5329691209,12974027359,10847757021,6342235490,8333436382,9225582050,5327345241,1728616031,8120661602,1013469,27064075998,11253716830,7859771294,18762094495,8283178975,2,95843392,103967425,5,12854366809,36886102623,964244834,36029343647,1080358946,2,116517696,421364289,14,10349331039,53837873886,986567518,1142911842,15469134754,2017768482,3656815902,7169779094,5603472866,4827051609,18271803230,7236245407,8732063714,4467857570,1,94566402,16,36563112478,32318673611,26199892702,2609165026,581346207,4115870751,18155042003,16123397346,3845719448,9347020254,488715746,5084919320,17379087906,12174636639,9016575710,38923671455,2,286167104,218363457,15,7162663774,4650566814,15468332258,1285432661,12066768278,2431899106,6838179417,2195121759,3409409634,1104869213,10331625310,6787385246,14241879970,10429278175,4702549984,1,114695040]
private theorem ok_22 : checkLeafNats false 21658 G_47 L_22 = true := by decide +kernel
private def L_23 : List Nat := [100000,0,0,0,12,1805199943233932229790,48439673190728304798744,13242578565057032013312,28495582698059681852637,13745706227831908605036,117651399824764913632447,1804449597198579506612,115065169467619930715151,87832636983375636940056,132384283413316028665038,100287240257989566334022,22768109635101277957135,19,384001,3,32704,64008,64013,768018,5,68288,128008,64020,192030,192031,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,768090,5,10688,256009,64020,192030,192031,768006,6,32704,64008,64021,192030,192033,192034,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,384012,5,10688,192007,256009,64016,192030,768033,6,10688,192007,128008,128013,192023,192024,131,2,71,98,166,2,88,94,15364,4,1856,2569,2576,7710,150,1,94,768026,6,10688,384007,256009,64020,192030,192031,142,1,97,30802,7,1856,2569,2580,7705,7710,7711,7714,180,2,71,89,19,876077538,124322338,3310477899,44376789,132612825,724308706,62911326,468194207,357344286,147182808,417461538,482928030,1432442338,285382174,435533346,1024349791,111171421,57374559,158517218,3,16148672,2542081,15670274,49,24577152,3,3904,128009,64021,6,101265159,115420297,3444117,116973785,45257758,19280991,49154304,5,10688,256009,64020,192030,192031,6,46735563,17417876,14301142,35267550,32465887,4211170,24576065,3,3904,128009,64021,3,28778517,35665055,677089,24578305,3,3904,128009,64013,3,16017165,48202461,7381151,49152066,5,10688,256009,64020,192030,192031,7,19101952,19079111,10477582,13996247,1191384,4044057,230113,24577154,3,3904,128009,64013,5,55341447,27154445,11642126,60174173,33643039,24577155,3,32704,64008,64021,5,5455296,21871572,11291544,25400729,7973407,24577156,3,32704,64008,64013,7,7174272,22444743,34788936,456149,14679127,30454616,31306141,24578309,3,32704,64008,64013,3,8671373,2120093,6951266,49152068,5,68288,128008,64020,192030,192031,4,4769735,25946910,6429407,1015841,49154307,5,68288,128008,64020,192030,192031,5,6226247,47738761,3026713,384349,1374047,8192070,4,1856,64007,64009,64023,1,23037127,1966151,7,1856,2569,2580,7705,7710,7711,7714,5,32851083,7742356,10300950,6107550,7142690,1967239,5,1856,2569,2576,7709,7714,3,6103773,17828703,2641826,8328,1,89,7,15702784,18419400,2110933,16030877,24261342,15182943,20151650,1968392,7,1856,2569,2580,7705,7710,7711,7714,3,22928777,5212558,605793,49152261,6,10688,192007,128008,128013,192023,192024,7,11338496,4283783,37045064,2634381,27728,369558,25656024,8323,2,71,89,4,1294592,37448072,15894869,25904097,40960073,7,14272,64008,192023,64024,128030,192031,128034,2,987031,9199391,40960264,7,14272,64008,192023,64024,128030,192031,128034,7,7095808,36672264,18035736,19229273,483935,13608993,271586,4096259,3,2496,32008,32031,5,63557192,24510987,1323923,1757847,20499746,49152266,5,10688,256009,64020,192030,192031,4,9266263,11721181,9064927,23731618,8715,1,89,7,6648392,8469195,11627863,25607325,27621342,28028063,29550754,8327,1,93,5,16605576,910999,48626014,43099487,10155682,8716,1,93,3,1685853,29078302,14029151,12812,2,71,93,4,8740679,127957,11074910,27545823,8324,2,71,93,3,1268480,4938701,467413,8269,1,95,6,1097416,26620107,13260887,25480798,25524767,26111650,8448,1,95,7,3576512,52064391,105030985,447573,151986265,61725983,55878305,24577036,3,3904,128009,64013,7,11246400,26259079,51093704,15941396,43749337,8980959,51858977,8192267,4,1856,64007,64009,64023,6,34423880,85067339,37084951,10101662,31064287,12270626,49156622,6,10688,192007,128008,128013,192023,192024,2,18775303,2373518,14745871,7,1856,12808,25613,12816,76823,38424,38434,2,3018143,626018,14746126,7,1856,12808,25613,12816,76823,38424,38434,2,8037577,13465294,24577035,3,3904,128009,64021,7,24961024,14617863,34253064,19283021,7408020,23136989,16228703,12811,2,71,89,3,776007,10226455,71287198,24578315,5,10688,192007,256009,64020,192025,2,8013399,17971678,9219,2,88,94,5,42844231,17332745,2843341,10245079,25659032,24578062,3,3904,128009,64013,5,70646407,38385225,2631833,14558237,5969566,49159176,6,32704,64008,64021,192030,192033,192034,4,1427593,7944853,21515678,4281569,1638480,2,2752,12823,7,6483328,15053576,3464013,6223120,6664150,16997145,14075554,24583184,3,32704,64008,64013,7,994688,17039303,32525769,12875664,4697429,21082905,20257,14746640,7,1856,12808,25613,12816,76823,38424,38434,5,5383943,7475669,2416281,21361694,9308191,10256,1,93,6,5762311,9280328,7167307,4688215,3877854,29390815,24576081,4,3904,192007,128009,64021,2,1792327,96661,24576069,3,32704,64008,64021,5,11163911,4086667,1747223,25525725,49358046,9220,2,71,98,4,12507400,2263064,12114397,1926562,12810,1,94,1,55093833,8722,1,98,2,6910621,9511714,0,0,6,3886289503,552006494,639886687,2358024095,70236127,1859712993,4,5015939,1158532,65175493,21931014,4,4288251487,63829919,100149215,741746658,4,1783111,42045637,32187073,61751490,9,487641566,708887070,1480491615,920577246,803243550,1312958047,610269023,1077000095,323344351,4,29030725,1689160,7444998,29078913,6,10728031,1204962526,127833439,159344030,1687987807,522782687,6,812611,19012997,14689800,15373574,4155585,5022729,8,838140383,1385951831,1198076511,540149151,136971745,190736226,654018462,1774409631,3,28795968,3817286,3859401,11,362013214,45605471,1603875550,4621677790,194135391,251737442,190772766,886556255,844216223,140625826,836466655,6,4287043,423300,10696261,19784390,9572865,6186178,12,3949085150,1170137682,5882452,3343946335,191980961,1020913113,1871439454,607467357,864905055,1174390686,5495056287,1767458783,5,3276483,916170,18589701,72782144,3522,11,296776270,2254910174,312423455,219432285,4529722846,285353439,178988633,4809684575,5418587999,2568853406,2022352866,4,1622148,2237573,46902022,70061249,12,647569951,178733661,1419060125,1085031646,1043883295,2187015775,665327455,2345199518,2276816799,426284962,903903199,1248651234,5,4722883,10544203,30520133,5439489,15345225,14,531603913,1501401566,234099167,2126688863,326665119,382084307,1311798494,677250398,313238999,586397145,543770078,259614557,33584991,600328095,4,138,414405,30424518,704897,11,868860383,3044717086,1191588447,2469208798,652178647,298239198,2810766943,538404703,1485432735,1040746402,990660575,6,14581003,8584069,21174784,44621128,62222150,5254337,2,1540347807,781699039,3,30905605,50319174,4711241,13,688558561,464187874,1239679518,559002325,3245314782,122434271,206644063,817091806,90830173,15996258,869709273,1269380959,1603848098,2,1533575,72603654,10,147042782,3364229662,3759923934,318010719,1215612446,1076913759,2749388703,874108834,197363679,772802530,7,1142795,7056324,22058624,13918088,4789062,9152193,16269570,6,893641305,1817334366,814510942,2982004319,1050355679,18823138,6,7695619,368074,8204420,48408840,109894,23129026]
private theorem ok_23 : checkLeafNats false 21658 G_48 L_23 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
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
    (hExcl : ¬ (0 ≤ evalLin ⟨500, -1000, 0, -1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 0, 1000, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5)) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun he0 hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun he1 hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun he2 hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_7 hG0 hG L_0 ok_0)
          (fun he3 hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_1 ok_1)
            (fun he4 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3, he4⟩))))
        (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_2 ok_2)
          (fun _ hG0 hG => split_step ⟨1080, -1000, 1000, -2000, -2000, -3000, 0⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨910, -1000, -1000, 1000, -3000, -1000, -2000⟩ G_13 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨990, -1000, 1000, -1000, -2000, -3000, -2000⟩ G_15 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_3 ok_3)
                (fun _ hG0 hG => split_step ⟨-2525, 3000, 3000, 3000, 2000, 2000, 2000⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => split_step ⟨-95, 0, 0, 0, 1000, 0, 0⟩ G_19 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_4 ok_4)
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_5 ok_5))
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_20 hG0 hG L_6 ok_6)))
              (fun _ hG0 hG => split_step ⟨-2095, 2000, 2000, 3000, 2000, 2000, 2000⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_7 ok_7)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_24 hG0 hG L_8 ok_8)))
            (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_25 hG0 hG L_9 ok_9)
              (fun _ hG0 hG => split_step ⟨-325, 1000, -1000, 2000, -1000, 1000, -2000⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => split_step ⟨1210, -1000, 1000, -2000, -2000, -3000, 0⟩ G_27 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => split_step ⟨-2385, 2000, 3000, 3000, 2000, 3000, 2000⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_10 ok_10)
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_32 hG0 hG L_11 ok_11))
                  (fun _ hG0 hG => split_step ⟨-2060, 2000, 2000, 2000, 3000, 2000, 2000⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_33 hG0 hG L_12 ok_12)
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_34 hG0 hG L_13 ok_13)))
                (fun _ hG0 hG => split_step ⟨1810, -1000, -1000, -1000, -4000, -3000, -3000⟩ G_28 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => split_step ⟨-2350, 3000, 3000, 2000, 2000, 2000, 2000⟩ G_35 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_14 ok_14)
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_38 hG0 hG L_15 ok_15))
                  (fun _ hG0 hG => split_step ⟨-1020, 1000, 3000, -1000, 2000, -1000, 3000⟩ G_36 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_16 ok_16)
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_40 hG0 hG L_17 ok_17))))))))
      (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_18 ok_18)
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_19 ok_19)))
    (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_43 hG0 hG L_20 ok_20)
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ G_44 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_21 ok_21)
        (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_46 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_22 ok_22)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_48 hG0 hG L_23 ok_23))))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
