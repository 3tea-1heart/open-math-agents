import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H1_Proof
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
  baseFacets ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩]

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
             0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3)
    (hExcl_int : let N : ℤ := Fintype.card V
                 let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
                 let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
                 ¬ (0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1))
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
      ¬ (0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, 0, 0, -1000, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩ z0 z1 z2 z3 z4 z5) →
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
    
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · subst hg; rw [hhp_iff]; dsimp only; linarith only [hIncl]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, 0, 0, -1000, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    rw [hhp_iff] at h4; dsimp only at h4
    rw [hhp_iff] at h5; dsimp only at h5
    rw [hhp_iff] at h6; dsimp only at h6
    rw [hhp_iff] at h7; dsimp only at h7
    rw [hhp_iff] at h8; dsimp only at h8
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4], by linarith only [h5], by linarith only [h6], by linarith only [h7], by linarith only [h8]⟩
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (11 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_3 : List V7 := G_2 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_4 : List V7 := G_2 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_5 : List V7 := G_4 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_6 : List V7 := G_4 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_7 : List V7 := G_5 ++ [⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_9 : List V7 := G_8 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_10 : List V7 := G_8 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_11 : List V7 := G_10 ++ [⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_13 : List V7 := G_12 ++ [⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_14 : List V7 := G_12 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_15 : List V7 := G_14 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_16 : List V7 := G_14 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_17 : List V7 := G_16 ++ [⟨500, 0, -1000, -1000, 0, -1000, 0⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨500, 0, -1000, -1000, 0, -1000, 0⟩]
private def G_19 : List V7 := G_6 ++ [⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_20 : List V7 := G_6 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_21 : List V7 := G_20 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]

private def L_0 : List Nat := [1000000,0,1000000,0,8,149404919555229802150975,88204864216283998111039,149400992732868172358740,149416988816250451409948,143367249675615755375635,149414900201357088105522,149411801495496873593910,149416448348964849828897,17,768001,6,68288,192004,128008,64016,192025,192026,384018,3,32704,64008,64017,384036,3,32704,64008,64021,96050,5,3392,32008,16012,48023,48025,768073,6,10688,192004,256009,64016,192025,192026,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,2,68,89,76844,6,4544,12808,12812,25621,38425,38426,384009,5,32704,64008,64021,192025,192026,384082,4,3904,192004,128009,64017,1946,5,128,328,652,985,986,384002,6,41664,64004,64006,64017,64022,128024,384034,4,32704,64008,64017,192024,217,1,90,209,2,68,90,23,1469411349,7512912153,18833113493,26190832025,15419351573,9105810003,4593517200,55231603347,1109218072,7053165337,2447782810,6331192341,13291525145,6167933978,22670283992,8347796823,1606649177,221390170,7505978777,24944375256,22541841945,4343186970,6148118170,1,14646656,27,24577152,3,3904,128009,64021,3,191294092,233032277,1641753178,24578304,3,3904,128009,64017,4,276137732,875316937,161697617,128540378,24576065,3,3904,128009,64021,7,8796672,205616838,874315720,241588172,558986197,60374808,95255257,24576066,3,3904,128009,64017,7,235916992,566741124,222093510,1481854536,589409873,528799960,1233486170,49153154,6,10688,192004,256009,64016,192025,192026,6,355539782,452018377,1593064336,1254013841,344763672,107422874,49152259,6,10688,192004,256009,64016,192025,192026,1,141070361,24577156,3,32704,64008,64021,5,331168708,756395272,567012499,625998873,528887514,49153157,6,68288,192004,128008,64016,192025,192026,5,86164484,69279688,176912723,336414809,358310106,6144262,5,3392,32008,16016,48023,48025,2,374418713,70485850,24576070,3,32704,64008,64021,6,128337984,588810884,3842248,165979984,243317461,74977368,24576069,3,32704,64008,64017,7,5719172,246738694,384071176,1024879248,841764369,339514517,226532760,24578308,3,32704,64008,64017,7,605294980,133786440,707987279,9371601,57664024,351124185,184308378,1638663,2,2752,12823,6,1129417476,376691974,187761545,158441998,91557717,639344470,1640711,3,2752,12806,12823,7,174372812,1044500047,38015952,1471520019,664285463,958880793,1121591770,24577032,3,3904,128009,64021,7,355943624,2705698704,2842584529,412181269,279330008,379022553,552925018,24576073,4,3904,192004,128009,64017,7,113008452,557839174,62292492,228170639,371744720,68104465,299897496,24578314,4,3904,192004,128009,64017,1,289334345,49153161,6,10688,576004,256009,64016,192025,192026,3,11512392,1049278223,10024083,24578315,5,32704,64008,64021,192025,192026,7,271600844,392364303,153024272,32088403,146884440,10478809,476410458,49154316,6,10688,576004,256009,64016,192025,192026,2,28233241,55377626,10509,1,90,5,1110642692,281145990,73631689,24700750,606701530,8462,1,90,2,110641162,273705688,8322,1,90,7,33683456,559292300,1576926159,188071952,302210712,384418649,1818606042,8329,2,68,90,6,444137412,797884166,350273232,243789393,305988373,561206168,24578319,6,41664,64004,64006,64017,64022,128024,2,229408521,393220565,24576271,4,32704,64008,64017,192024,3,3831178,17384533,2532441,985360,4,1856,2569,2572,7705,5,295480842,19663511,88848920,11403097,334974490,3,23117733913,45543080985,1641626473817,0,11,673763601,6339023129,30562906521,18772468249,153725301402,7698039577,1535415385,147634918611,768394581,13848048986,25766688346,2,290949249,417697986,12,11264180810,54329937,45006377610,421418065,4651246682,16505963865,2267477466,8689874456,2068497945,16787457625,50147440218,14882064026,4,114507905,18618179,225732,59215682,18,41941909786,9088795034,41674302039,69406671449,86071960154,12537455244,23542624911,5046121107,27757634199,59773330074,11372938009,14776079445,455177302,28218176601,23522497946,14531532312,6780814937,37017896538,1,459042117,15,68129049,29766115737,11520315985,4108030551,6650974809,12475716241,41896403609,145120031386,4000113434,34396349781,4172875097,16433608026,9753621914,8506439128,15661901466,1,98422210,17,17750393113,66075971993,11264180810,54329937,81732186,45006377610,1194341146,20942492697,304706586,421418065,792560729,3843339354,3173176729,2267477466,8689874456,6291310105,14882064026,4,114507905,18618179,225732,59215682,17,15443992853,25163399449,7071998234,61030330777,15837487514,9847808531,50641588826,32709595802,24134325014,4998644687,15412884435,125858774,9826669593,22184670618,9413154329,20208985689,16738424410,3,234499393,89877702,10772162,11,23873385049,1818989146,14239068825,9532867226,10986620249,1503700314,993297945,14194476570,39762851417,34043651674,46585030298,1,52343874,20,2463453193,1188032522,17098014985,2515575193,202117712,81697477207,11446399576,46009623129,81419219546,12040118924,19042812565,8440447638,77789520537,40321606298,4970513749,20674848089,28511901018,28289901977,92257691034,10459059737,1,548315783,9,94867227033,3322687898,17640100441,10285617818,5670138905,6685615193,8398177689,39232366105,49907717786,1,52343874,15,37667549465,5066920218,5217603993,13672366665,24833610394,6906749718,10903110425,31940309967,62898480083,14848340950,58803352787,8382854489,19137820054,18142533017,37216916890,2,17481025,57867076,23,6126657804,4092182801,52669825551,63324275226,1288442639,12416635671,11476505370,146866635731,28287165400,46031287319,11176006681,27885839386,23639340113,30417794135,2707047513,65429664858,18410386777,10703648215,17049478616,25148581401,14733825562,26557113946,78213117594,0,15,31238144273,480637207,22012502298,42114171289,498881050,11991978773,15022146522,1713812505,434816345,2531415450,518055384,12679108057,10896340504,23560812122,15987639962,2,10279108,76331586,12,21859262873,7049535898,6683710025,2146226778,869696281,34374685647,21536457945,231007573,4191487321,9332266520,31402427994,10124572314,2,3716161,93474306,20,42455179537,41754083607,41605288217,7350485393,71723639193,35090256282,8514863624,19737498137,14833558106,1235833625,4574266263,22579278799,21539525658,3756831825,20960736345,57832862810,15452055001,22972454425,39177528858,24845649562,2,235089025,97963264,24,5672583191,3102822425,4707225626,6126657804,4092182801,20661027097,73402876313,12495786394,41952326159,12996940311,50060079642,18861437593,16836109082,8140612560,150731965395,18702476313,23639340113,9800082519,19429323866,12416636247,27753125336,37933258202,22821479961,63479293594,0]
private theorem ok_0 : checkLeafNats false 21658 G_1 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,1000000,690503,0,15,25601,5,2752,12804,12823,12825,12827,128018,2,11968,64015,25636,4,2752,12823,12826,12827,128050,5,5696,128015,64023,64024,64027,256073,7,2112,64004,64009,128018,64023,64024,128027,256108,7,2112,64004,64009,128010,64023,64024,128027,384090,3,3904,128009,64017,139,1,89,131,2,68,89,64044,6,4928,32010,32015,32023,32024,64027,32026,5,2368,16017,16023,16024,32027,166,1,90,384006,6,3904,192004,128009,64017,192026,192027,256065,7,2112,192004,64009,128018,64023,64024,128027,384082,4,3904,192004,128009,64017,27,1965584384,11727060996,25753866249,5885792280,50647891993,35666645018,20411674651,161545425167,18292613393,47081992472,9084694810,118158410011,46932890191,22042206810,333767314,58144944793,116710785690,23783457751,6415414353,4129285207,47269422169,93687862363,58783102107,18211894743,47405651481,31159588378,62281995803,0,32,16385152,7,2112,64004,64009,128010,64023,64024,128027,3,645354186,328556570,742393371,24578304,3,3904,128009,64017,4,302322756,701855249,1326499223,549311833,16384065,7,2112,64004,64009,128010,64023,64024,128027,6,3076271306,48612305,6872848215,2289114649,5437737754,4660246107,16386305,7,2112,64004,64009,128018,64023,64024,128027,7,353479104,1664055428,571947657,875757650,764501975,851939416,4385544667,24576066,3,3904,128009,64017,7,452022016,4407507652,1415063881,624275729,139156760,5016285849,3582552475,16385154,7,2112,64004,64009,128018,64023,64024,128027,4,2157184777,740254936,2500743449,37163547,16384259,7,2112,64004,64009,128018,64023,64024,128027,2,100114649,156111899,1639556,4,2752,12823,12826,12827,4,270968969,515512216,789417946,550780571,1639557,5,2752,12804,12823,12825,12827,4,322803652,270694360,1053948889,1673315675,1640710,5,2752,12804,12823,12825,12827,3,575997641,104251162,455442075,8192262,7,7488,64004,64015,128023,64024,64025,128027,1,589589657,1638470,4,2752,12823,12826,12827,7,143351040,1336504004,235600591,611858065,480512855,1828380248,1545235546,8192069,2,11968,64015,7,491543168,1900708484,907859785,31764625,493113368,1831835033,1322904410,8192260,5,5696,128015,64023,64024,64027,2,1766197017,44318875,8194308,2,11968,64015,6,1203842692,1669807055,3270118423,1574756121,739695194,2507608603,1638663,2,2752,12823,4,1632305924,3399137047,669221337,875340379,12290311,6,22592,96004,64009,32017,96023,96027,3,1344915082,561888081,687267801,2055175,4,4032,16004,16010,16027,5,3338718084,2835059666,4070250711,1998314585,4763507291,16385031,7,2112,192004,64009,128010,64023,64024,128027,4,1967158922,423623057,5497784346,3246890395,4096264,5,5824,32010,64023,32025,32027,3,149867204,1973579801,482371035,16385032,7,2112,64004,64009,128010,64023,64024,128027,7,666500544,199467529,872332433,4385505367,2010669848,846206105,1204139803,24576073,4,3904,192004,128009,64017,4,21327561,1003840522,628290392,444745051,16385161,7,2112,192004,64009,128018,64023,64024,128027,3,969346308,1219765783,455939929,16386314,7,2112,192004,64009,128018,64023,64024,128027,3,290258577,89480985,506317402,16384074,7,2112,192004,64009,128010,64023,64024,128027,1,2992267483,12288075,5,22592,64009,32017,96023,96027,6,675517700,2275615055,2990383703,19448985,2275615066,3100082587,4096076,5,5824,32010,64023,32025,32027,2,347416473,23158363,16385035,7,2112,64004,64009,128018,64023,64024,128027,7,585356288,739495690,484818321,566482775,443986136,566482778,436026587,9220,1,90,7,447396800,941887178,4514433295,720726487,973113048,1183609945,2726952347,4097165,6,4928,32010,32015,32023,32024,64027,7,38529216,1184418820,1389538511,2569155095,684092057,633852570,3186979867,4096078,6,4928,32010,32015,32023,32024,64027,7,254171136,472417732,1798318034,215809367,432802776,1094692697,2621339739,2055176,3,4032,16010,16027,3,149867204,938281241,486854235,4,914234056656345,693674300560923,420847058077273,1989510430463707,0,12,29801697561,2751693400,85433832091,39723029465,11610313817,88328406107,100550280665,76002698714,32783877656,284514440731,81340040794,20119922331,0,9,4794487385,17229661273,7764112475,440359744983,420142597594,485911975387,103246153306,96317294171,49072068251,0,20,6025453833,26153566474,48447451416,42838671641,115055358234,22427525721,31661326993,29197628057,703902520282,30916453457,171751445591,51894551641,250566734939,50220123607,643872572890,285879363035,11465864731,245368653402,133902870170,590623659675,0,14,59003695689,75859006040,260922815127,88608695385,97450386523,271042737623,82550765016,453768697305,128914752986,92539516379,102883857944,408007943707,18729690713,187883067034,0,12,161202203,81458012441,5449818395,146433430169,7154946715,6345909339,440359744983,420142597594,484429845979,83371775513,66257442394,44817454747,0,17,125949305114,62433186377,52860502679,177741804185,125933327322,23984833617,48211342423,37568250969,330041087067,155599156379,217765725657,144355440090,40597853721,394249852443,333135799898,65814779546,353016157915,0,9,49021637193,111995138649,15689532505,16157885595,7079663063,41158608411,38699828825,138645493339,27002893978,0,26,23614529545,566648842,14476509201,41998393368,3815182362,65590267931,15014269201,162819154194,114364133655,73909035289,88149901903,46110089809,37747262090,225818071703,137711805080,467482444762,36415841361,71139578969,321419568219,63620498578,432810362007,179654481048,304422241754,119055574553,62889514522,249961510427,0,11,2055377179,49021637193,30730494553,190188839577,9684997209,3824432219,7079663063,2342299099,62848243225,38816306715,27002893978,0,12,321885733851,33229718617,20928439387,138150303191,146064307673,164469753306,106189694427,16354842137,139125175835,233278871130,92081096346,63094466267,0,23,8630444050,6795825175,2441703449,31351136283,88661307665,7451308306,6900531479,45760708888,9816150601,32976204370,103701848727,90201142233,5325685841,18130576466,70638425175,23293953113,154319058011,33567106202,158925603995,64500930007,55909361177,108571031067,107096307290,0,13,3640414489,673829147,15380001353,12421554777,21695058583,39248606171,204327031961,16671163863,7107200475,24687969817,43642906139,27002893978,18122118811,0,18,71235277081,9730433609,46389949016,69933228695,11884245659,143367279577,3037897809,781558874,125332059227,54795752603,120708060631,216398894553,160496162266,4579345883,160198817307,71558940249,214320502362,67084687002,0,18,49589571865,10465919259,19761308233,26340176522,7403111065,20244603546,58976363473,136728646617,304177140699,62586504279,108016768090,36095865947,122377733593,275703498202,44070102491,59727087129,215876990618,307583288987,0,24,9685250066,5039243287,6561824793,31498788891,16680329481,74121117969,55460258074,94411145499,9816150601,10598134354,18556392082,109839344279,122337219225,125275390619,141276853207,5325685841,6941541458,111615128667,22060610711,73316668571,18070529499,32156927513,25999574555,153238980186,0]
private theorem ok_1 : checkLeafNats false 21658 G_3 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,365214,795840,17671,0,18,128001,2,11968,64011,128018,5,11968,64004,64011,64028,64029,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,128090,6,2112,32004,32009,32018,32028,32029,139,1,89,131,2,68,89,51244,6,3648,12811,12816,12819,25628,25629,166,3,68,88,93,384006,6,3904,384004,128009,64021,192025,192029,384065,4,3904,192004,128009,64013,128082,6,2112,96004,32009,32018,32028,32029,15364,5,1856,7684,2569,2576,7709,76809,6,5184,38411,12813,12816,38428,38429,250,1,92,128033,4,3904,128011,64019,64028,384076,5,10688,192004,256009,64016,192029,25,29955788814,440909848,11893981209,368971805,41484456196,2452934928,31725777176,29668421913,43100918045,5510509131,2341175888,11669246547,16181068375,13315719773,22830838606,10648376153,2130928477,62290195347,32861729949,9768199385,6373295448,27170317849,30484145692,19259459101,11452151389,0,34,24577152,3,3904,128009,64021,7,126540992,263438148,1549485139,805034325,1390757975,396251484,1878338013,8194304,6,2112,32004,32009,32018,32028,32029,7,162351616,2687939588,1198385353,99832141,884850960,2170601623,2362424157,24578305,3,3904,128009,64013,3,212906825,99998350,431906393,8192066,6,2112,32004,32009,32018,32028,32029,3,1280970697,311690318,716046809,24577154,3,3904,128009,64013,7,113534976,1334024201,1867177933,259135568,1863514967,764140505,1424696157,8193155,2,11968,64019,5,232656656,323634963,43766805,587134679,746101917,8193156,2,11968,64011,6,158835520,635859851,507316877,402279061,84119064,187449436,8194309,2,11968,64011,5,556486532,253746381,15229138,207675289,77846493,8192261,4,3904,128011,64019,64028,7,93854464,389029188,41084361,24947085,178150288,555634967,1047142109,8192069,2,11968,64019,5,440449412,828404179,39482647,375079640,185253789,8192068,5,11968,64004,64011,64028,64029,4,315287945,338910360,305423129,10197725,8192259,6,3904,64004,128011,64019,128028,64029,1,63326365,8194307,5,11968,64004,64011,64028,64029,4,67242372,306832087,167569880,675498845,1638662,2,2752,12823,6,1716221641,495131725,131112462,1801814167,2132054425,1325162397,12290310,6,22592,96004,64009,32013,96023,96029,5,2539301956,356218384,103992915,379386200,1505443933,990214,5,1856,7684,2569,2576,7709,6,14812105,1170947597,58241678,2034070999,719834649,973695709,24577030,4,3904,192004,128009,64021,6,1246954692,569349261,1639756878,1253008,403225175,3567636061,24577031,3,3904,128009,64021,7,250966464,1975969668,51852873,671903637,969443672,2015924633,642961564,8192072,6,2112,96004,32009,32018,32028,32029,7,77728128,468021956,1047304267,306768,727493523,338297879,573398429,24577160,4,3904,192004,128009,64013,5,1076836932,917880331,1145818967,667399129,1246221085,12288073,5,22592,64009,32013,96023,96029,6,1386078916,692904779,95201427,1207726743,440399064,1856701533,24576074,6,31296,64013,64016,192023,192028,192029,5,8182276,85624407,167894232,134828633,39989533,24577033,3,3904,128009,64013,7,299186624,957468932,843081163,2955039251,984113559,617013212,1310481245,9219,3,68,88,93,7,499733376,111494468,1673663435,1984419283,75238936,671327961,746211228,3277963,6,3648,12811,12816,12819,25628,25629,5,587296651,949959757,61379536,1453856727,1133794333,3276876,6,3648,12811,12816,12819,25628,25629,5,53812036,748507145,290342413,204128786,533507417,8448,1,92,6,1562780292,172655753,561689421,424086229,1229282841,1419426973,8269,1,92,3,503768137,601049756,37387613,8462,2,68,92,4,293947268,784491863,87028380,252236445,8192271,2,11968,64011,3,405778968,120707932,616461277,8192272,6,2112,32004,32009,32018,32028,32029,6,41802880,312095108,296397902,1080277074,562593301,1925471257,4922378,6,5184,38411,12813,12816,38428,38429,6,193417348,427261451,17168464,342618131,207013592,86380253,8193169,4,3904,128011,64019,64028,1,347737757,24583182,6,3904,384004,128009,64021,192025,192029,2,165282116,94265757,3,1287042289693,229963175859741,165662058129245,0,10,49155666201,81559540317,146433102553,5320336270,53128696728,6710387741,5138597335,23899641304,22984836701,33210615645,0,8,7710909001,6593115165,40570373277,69761455575,9223386584,80354956761,18019919325,36785780313,0,17,15889191177,137441423640,3645002009,42134262345,20054921817,585388893,38866686873,3750323216,51654218775,1504052248,16261444953,7691298141,3731699159,46249981464,39325902361,64340166173,21327193949,0,14,143292150045,25573605961,6551503758,52018279320,11650253848,59811513373,17919497560,31596512605,56352851415,130573575640,92513953241,39299474968,73459488345,215001212701,0,10,5858566749,23089054557,3158016919,8834298776,18631611549,68924397015,10585114136,37943776793,18656413273,68284827421,0,14,3505618973,6932992585,29882958551,40880030557,9365681038,18619778071,7936029721,1595679773,11864044889,89240413655,58693101017,32953857561,6660109917,73962841885,0,20,2838372381,29190955288,79411720777,15409410638,64045576793,19832116057,23744684953,27643863964,23823520791,13248836637,54845199576,124416173277,58159687127,36287489496,51611239897,85409912285,42732693016,76705154589,18494977625,27383568221,0,26,9342332937,3741851661,6754349077,16072437784,14038384669,9349984525,100275224856,67090051353,35737665820,9360257616,36570047058,13034492504,12823966297,70794322524,34226946653,6406189901,57511293783,16644612952,5432214544,17740555293,4708513109,43277620569,15260448092,15284946391,48257652248,73545258585,0,15,9119322397,84639982153,137475830361,10095186777,19495011225,26365527063,56782775645,45780977111,30166971864,2167813593,85174015512,73551881757,38114920025,15298311773,62866503453,0,18,36884635918,37662781721,63461892811,81835320016,110680470231,66298057437,36668592984,110334038877,31784514456,2526004243,57668498455,50425115865,44516455773,91385796055,14764168665,120794420701,21410952729,63313450845,0,24,15138709513,15042048014,5592866840,11841232921,10357125149,12705112329,8584487189,10394456348,34724803145,4563153488,30868476501,61652894295,24966030040,2709128013,5751305040,27179971421,5770171408,26228188185,21938709720,17006118237,10652636632,13923550681,6330414616,15950607964,0,15,26001166601,21907980873,72028414552,77350392413,18706305881,119926313879,1583149976,41656869785,6863791120,23009432605,24244495709,45780977111,45835425245,31123740184,28620928541,0,12,44536316189,14237897424,37291713241,578184024,11511718749,17086305303,14977610781,505156825,9001731543,19585078749,4919719449,35286931293,0,17,36321083659,40123937048,135707873561,47729369373,30668186185,18012787292,36098884189,28630594259,11044348823,105051444435,9277531485,43284125144,65665435097,18825037336,227212375577,35924870685,123411101277,0,18,21991596041,46601306382,24545120536,77923512605,8439935561,2178892365,13122507344,29686202968,41581761116,77034005085,8609317710,46467703694,5756650393,21180933469,24436090392,62564640281,106260145757,7453042461,0]
private theorem ok_2 : checkLeafNats false 21658 G_7 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,213929,0,9,1843213168700254147684,149414855731226981776414,78229579600714153530418,94985779610806342200521,121196765471414637032572,80221143413831971931207,76379284701059922211970,107611531094335849614529,92465352010988053773433,20,64001,3,6976,32022,32030,128018,2,11968,64015,128036,2,11968,64019,128073,6,2112,32006,32009,32014,32025,32030,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,4,70,89,90,94,384044,4,3904,192007,128009,64021,166,1,90,134,2,70,90,128065,7,2112,96006,32009,32014,32025,64026,96030,384082,6,3904,192006,128009,64017,192026,192030,128004,3,11968,64006,64019,128009,7,2112,32006,64007,32009,32014,32025,32030,384012,5,3904,192006,192007,128009,64021,64033,6,4032,16007,16014,16025,16026,32030,15370,4,1856,2569,2572,7705,384076,4,3904,192006,128009,64021,384120,5,10688,192007,256009,64012,192030,26,1579630607,2458832918,15407034393,6774810,5871124510,61609005455,17311670675,5917675926,11661377945,9257386454,5922783706,1521140190,36249588310,13038936670,35642888847,17681670942,33791984527,7947543505,29483037658,18578875481,8952849502,28313298138,5083075926,13642073689,9753130586,25544611422,0,48,24577152,3,3904,128009,64021,4,449838471,357638729,263914709,172636190,24578304,3,3904,128009,64017,4,659069126,135322761,384821713,216275225,24576065,3,3904,128009,64021,6,850368902,540742535,134369417,46619790,456022229,510971038,8194305,6,2112,32006,32009,32014,32025,32030,4,666855366,469366215,390532745,110929361,24576066,3,3904,128009,64017,7,174258688,809841414,15488327,499245839,1164961881,474183962,797189982,8193154,6,2112,32006,32009,32014,32025,32030,5,447313350,934924231,554277897,552817689,990602782,8193155,2,11968,64019,5,276577606,74686284,102740751,386072147,63935518,4097156,3,6976,32022,32030,2,203164167,18433433,4098309,3,6976,32022,32030,3,154196742,156900502,186656414,4096261,6,4032,16007,16014,16025,16026,32030,5,46049294,235647829,132243158,376029529,147066462,8192069,2,11968,64019,7,144700992,853687622,107079239,163441745,517033561,397267034,697446302,8192068,2,11968,64015,7,115341760,620334406,96158599,256585617,788808921,406736602,515863710,73728259,7,68928,192007,256012,64017,384025,192026,576030,7,1057358214,502487943,62251150,82101846,235921689,712612698,560294174,8194307,2,11968,64015,6,31189383,58191631,376256275,249718294,73964633,434744222,983302,4,1856,2569,2572,7710,4,213811975,214427338,105772433,427365598,985350,5,1856,7686,2569,2572,7710,5,5913735,38452051,82802965,446288985,140858910,8199174,3,11968,64006,64019,7,72392960,664281414,667341582,303414289,448479385,215218458,830475294,24577030,6,3904,192006,128009,64021,192026,192030,6,59969606,130060999,31899721,225570510,90282713,117594910,24577031,3,3904,128009,64021,7,215355584,91957318,11390919,164915089,53961493,52509465,199182298,24576072,6,3904,192006,128009,64017,192026,192030,7,7677376,691383046,250953671,465840846,179424597,337116186,579313758,8193160,7,2112,96006,32009,32014,32025,64026,96030,3,267410310,4778321,48756318,24576073,6,10688,192006,192007,256009,64012,192030,3,7959815,214980879,335821790,24576074,5,10688,192007,256009,64012,192030,5,155289862,641460111,524177363,200932502,9371230,8193033,6,2112,32006,32009,32014,32025,32030,7,174883648,1181474438,482022471,299806476,113846549,749468954,866564062,9219,1,90,4,184471751,24172940,88738643,110149278,24577163,4,3904,192007,128009,64021,2,23512345,186825182,24576076,4,3904,192007,128009,64021,5,51958662,143271111,160543574,202350233,456709470,254208,5,265,3210,268,2009,2014,4,871062857,702605841,534475353,248509214,254029,5,265,3210,268,2009,2014,6,181020359,293257299,748539797,897172758,501352601,1804598622,24576270,5,3904,128009,64017,192026,192030,6,173677382,125174799,217645715,312777494,335257242,292397406,24576079,5,3904,128009,64017,192026,192030,7,21970624,37756358,111876105,159796753,187034137,11841050,168955678,24576272,3,3904,128009,64017,1,501462558,8199178,7,2112,32006,64007,32009,32014,32025,32030,3,1373511,36043468,83677971,8193167,7,2112,32006,32009,32014,32025,64026,96030,1,58486302,8465,1,94,5,142071686,95593417,418531406,69861401,330265246,8714,1,94,6,351972231,341401873,391293845,273383897,341039962,314731806,8713,2,70,94,4,67393351,3337738,1485580,87483806,12809,3,70,71,94,2,83791564,32584990,24576263,5,10688,192007,256009,64012,192030,4,20376582,240088975,302331094,100805470,24578311,6,10688,192006,192007,256009,64012,192030,1,82460894,24577034,5,3904,128009,64021,192025,192030,7,6841286,360144263,168404297,685433998,144368273,132888345,123366750,24576257,5,3904,128009,64021,192025,192030,4,613648198,527761097,942693337,939157278,9220,4,70,89,90,94,6,232416775,133609427,62955349,379954902,298416345,439826270,24583175,5,3904,192006,192007,128009,64021,1,299685447,9234,3,89,90,94,2,68584967,214051038,8335,1,94,7,28527488,413240007,131124620,105289745,4175833,338963610,285899870,15375,4,70,89,90,94,2,268760025,50579486,8467,4,70,89,90,94,1,286593886,2,92856063395422,120459834357662,0,7,1137226121,3078758809,21934846366,9458262494,9405396062,1074861397,3011368345,2,125785920,18432129,5,19096760905,382132817,9975846238,25908389278,25109743518,4,470121472,43431042,106511937,76015875,8,31300731465,61551891038,4878357278,598402129,9593549913,14564885598,15147984478,32403134366,1,357567427,7,6967951753,13977432458,22825984409,23195259294,9130648158,551936798,6708667998,2,203257409,179354243,10,12374155657,1575899530,3288355217,41522504089,40351764894,7823679946,18113864342,26533000281,6918984798,12535080537,2,433415296,132018244,14,14553518486,5554819481,24123761110,29518008798,7209865822,9827005214,35605476238,20557558681,5241861075,61208548310,6970983518,7580030163,27876050134,8233682326,4,20007237,26555010,95184897,243523203,9,10795340169,5046403481,27417395614,12070359625,32083743321,19936543326,4819207379,7771375193,12145235870,1,404030081,11,7849419214,10921771477,1031819734,8762831321,775443225,17198699294,49044390873,75109012446,6507349081,7281804958,5212714910,3,189785472,89775681,44113731,14,3895849361,9117061534,9261765193,1820750417,42526974553,27050562142,13017834133,24516440726,10997842585,4297654938,3257713438,3956466777,14082737246,989546073,2,950406,140508801,13,20338925971,170127765,15592546713,2305429914,3378356638,375898581,3267007049,2571547230,2029048606,8192640094,20716578003,4210521301,6428738966,3,46851392,26916930,25566407,12,49338020234,19105272209,55591023001,34350211486,22213210697,7956443742,15182431001,6950785822,155886673,24513217625,9521837150,29837215326,4,2067202,45209224,326597377,246532867,6,16935436873,3456660057,2622092382,46437004889,58894448222,1755621022,1,146850561,16,20508889493,12423786963,11890934345,23994712654,11848074014,85227844566,52769391582,71319057619,16985363670,1946006869,5698549086,11787974038,3089733017,21936858526,12664571486,6359111326,2,86341056,30468360,17,13978149327,5302403539,1754100182,5922783706,5420941790,1210413713,69899363283,67220669398,42054267865,91479204830,5267756113,43192489171,13627880662,32761095574,43411453342,2965890649,17956800414,0,16,6691754385,21514920345,9196548510,1736958425,9659814473,16273117770,1665372753,12065477214,10691138186,7407211157,48773874329,5644321561,7828542553,18812060766,16110331230,21764777566,1,16802118]
private theorem ok_3 : checkLeafNats false 21658 G_9 L_3 = true := by decide +kernel
private def L_4 : List Nat := [100000,13202,31139,14743,4,113434001713152778030116,116591592704040071382223,114169457547285017613337,119037992859428985852958,19,128001,2,11968,64011,128018,5,11968,64007,64011,64028,64031,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,128090,6,2112,32007,32009,32018,32028,32031,139,1,89,128003,6,3904,128011,64019,64025,64028,64031,384044,4,3904,192007,128009,64021,128038,6,3904,64011,128019,64025,64028,64031,128006,4,11968,64019,64025,64031,15364,5,1856,7687,2569,2576,7711,137,2,66,89,384012,5,10688,384007,256009,64016,192031,250,1,92,128033,4,3904,128011,64019,64028,384014,6,3904,192007,128009,64021,192025,192031,128082,4,11968,64011,64028,64031,128114,5,3904,128011,64019,128028,64031,21,818511897,870236319,1882235347,1950536149,6137623001,5172978140,2630058463,1643164252,716346071,9506722521,1148674783,175579996,1183220885,6068556953,943211679,2658686167,386983257,6728418775,8851277273,1168623071,4189546076,1,159296,41,24577152,3,3904,128009,64021,6,178643527,49922953,41017237,1260121,42763420,96028447,8194304,6,2112,32007,32009,32018,32028,32031,6,95878217,14718733,68742542,88262679,167253593,72068127,24576065,3,3904,128009,64021,3,3140295,23271445,56860060,24578305,3,3904,128009,64013,2,11855949,104994137,8192066,6,2112,32007,32009,32018,32028,32031,7,19167616,56476226,78714503,60394514,17804693,24774103,68170719,24577154,3,3904,128009,64013,6,101891591,101393801,37257101,83778514,110347671,99777119,8193155,2,11968,64019,7,16308610,250478791,156509773,103710035,148565,271658076,115213151,8193156,2,11968,64011,7,11670336,48632653,31521749,69864919,122421593,32010588,96325471,8194309,2,11968,64011,5,135873419,171970387,210083159,239912217,128322975,8192261,4,3904,128011,64019,64028,6,80263303,8773193,15798221,10681746,19710553,4626847,8192069,2,11968,64019,5,36902599,4119819,8775699,12313559,18410777,8192068,5,11968,64007,64011,64028,64031,2,49444359,8890445,8192259,6,3904,64007,128011,64019,128028,64031,3,143536531,76289815,53296351,8194307,5,11968,64007,64011,64028,64031,2,22147335,32246409,1638662,2,2752,12823,7,3270144,9000333,4878992,26747731,49332439,14002649,68078943,990214,5,1856,7687,2569,2576,7711,3,70566471,13329997,2557663,3277830,6,3648,12811,12816,12819,25628,25631,5,76613127,62080585,36911501,16119058,64927455,24577031,3,3904,128009,64021,7,21681280,68163467,31971789,49930706,74905751,24014937,2392543,8192072,4,11968,64011,64028,64031,1,5863885,4916360,6,5184,38411,12813,12816,38428,38431,5,60036427,83933203,98825623,52020441,51643167,8192073,7,2112,64002,32007,32009,32018,32028,32031,1,9155935,8266,2,66,92,3,82809863,5347465,16382751,24577033,3,3904,128009,64013,7,5406592,127247815,155939915,11670285,130642259,36340759,9246495,8193027,6,3904,64011,128019,64025,64028,64031,6,18272514,83699847,885773,165855758,82155735,99914463,8448,1,92,7,8043328,3296130,3299975,67829641,11456405,20981020,64661727,8267,1,92,3,28120007,37340183,10970399,8192268,5,3904,128011,64019,128028,64031,7,6632192,82944839,88224843,16976082,230242201,66966236,38112287,8192077,5,3904,128011,64019,128028,64031,2,36281431,49889567,8192270,2,11968,64011,6,101621063,40794441,6609941,11470489,31389148,53370975,8192271,6,2112,32007,32009,32018,32028,32031,6,128667079,74161739,97560659,137450903,207663193,98013919,15370,2,66,89,1,23689159,1638480,2,2752,12823,7,1752128,40428877,99148179,6616661,40348825,93125660,40143967,8199184,2,11968,64011,6,190811783,74576073,94899726,3227029,81785175,165939039,16385040,6,2112,320011,64016,64019,256028,128031,4,36013703,10170765,14783698,18142489,8455,2,66,92,7,3932162,16771143,110490059,51243923,55248919,53290332,61428831,24583175,5,10688,384007,256009,64016,192031,1,6148767,3277964,6,3648,12811,12816,12819,25628,25631,5,10667399,31158357,5240727,13457756,122319519,24576081,4,3904,192007,128009,64021,3,66729735,27918025,27955103,8199180,4,11968,64019,64025,64031,3,16545287,12964489,47044127,8193028,6,3904,128011,64019,64025,64028,64031,6,145582599,18740489,2386509,43763602,21794969,11763743,8466,2,66,89,5,21884875,4282253,43022359,35851417,58431263,3,24221309544031,29024122500895,964267829215,0,11,9715761623,17960640985,52073049,2532069983,1599648599,4298953561,3248354143,7171351705,362263903,6654014937,5057120223,2,41987009,17219904,9,3664761305,2671210975,4623004249,373748575,2236052639,1351714263,5856720479,4257203996,590174175,0,12,4347625939,1656426965,6358503897,4019622367,2951926495,1592009561,165438679,1299530975,757908951,55035359,89142879,1774344159,2,3497281,11886144,10,2893783507,370377173,641438297,179532380,3328562079,1430479903,43304287,132077015,1815967199,7241959391,1,9802561,10,5531181215,8599224793,2077471321,7455855196,221406039,4662494105,80929823,2114655705,9361692255,3040008159,0,20,345161751,2631397401,2547138591,3625287833,15132955091,6040273367,7887712729,5063242455,38507401945,3114066771,3850498911,74277916,3923473555,1532843159,9821549791,518403413,6408828375,26903737948,6109009503,2325370655,1,14837633,18,3207504025,358482381,684724686,650703321,2866627145,7394210386,1939583580,3874341471,3552641879,5012845401,2970211167,391041943,1916314521,2999727129,741282847,11917276761,2286499423,2561648607,1,15749569,13,2573185183,216130000,2764435923,916881877,7795061207,19271664089,3856007769,296350303,1947738969,266482841,745612631,567449049,1877514207,2,16488512,28019522,16,851357855,16597287379,6045811159,5579923929,5975003612,9266508377,3350454876,5478237084,369726495,3656942745,899327199,355431772,5553452503,3807401433,4052260319,314238943,2,15908609,34417858,22,361893902,56049685,6602043534,470741145,6729887903,838611401,4458054094,307368402,1318957529,2272186953,975000144,2613949023,5721907925,3544884063,3569349657,2352079903,1498883285,2464785751,1396245852,3590334041,5923186271,2867247071,0,12,175886367,8805736907,18879717843,12217160151,10756420057,8212697567,1411744471,3049489119,2225660761,123770071,708043999,299423191,1,49039424,7,949703129,1196397148,3598910297,264033119,2909914015,427194143,2861479903,2,39413633,4314816,19,1408229535,7099138515,9637155287,7137657305,2329272924,1380917971,11821909,865248092,3690607513,2845594524,10961159379,3363673303,4753433943,2556835161,3070129503,5069211100,2948969951,568305241,1531684444,1,15462595,15,516911135,1387622559,7765447115,946545107,934699479,884396747,3281359583,485970777,780497939,2263897119,3123782871,37234007,1203910103,5214168543,5507209183,1,14653184,11,1733894611,3638997463,4501869017,3177321049,3036611164,1815651161,957616991,145601567,449119385,345163353,882673631,1,26790080]
private theorem ok_4 : checkLeafNats false 21658 G_11 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,60566,121572,0,5,119462007607307122750688,48011342036893392456771,15744200506367229811892,59546968662719670969508,43166436761817278626945,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,2,68,89,576044,6,10944,64012,64021,96022,192031,96032,134,4,68,89,90,96,166,1,90,153604,6,14912,38404,12808,12821,38422,38432,576009,6,15936,32013,32020,96022,192031,96032,250,1,92,128033,4,2496,32008,32029,32031,142,3,89,90,96,384082,4,3904,192004,128009,64017,242,2,68,92,144012,6,9216,8012,8021,48022,24031,48032,25712,2,2752,12823,51320,5,2752,12823,12828,12831,12832,23,6446379033,7730327831,2593476892,14327607584,15787364809,3833631246,1314083349,4276896331,14598660695,15061746272,2438742734,4299416463,6095426464,3891655644,5113631957,93500761,2579727776,8063378905,2645276122,9961887325,4216968799,10967709280,1005512736,0,43,24577152,3,3904,128009,64021,6,400113991,76743823,1131413331,165050905,537983068,690864096,24578304,3,3904,128009,64017,3,366613252,1035995346,565887520,24576065,3,3904,128009,64021,5,303422604,288469843,139139353,170535900,291361184,24578305,3,3904,128009,64013,6,355322317,43018194,54345492,532805271,366968217,400476704,24576066,3,3904,128009,64017,7,168088132,192233096,755125197,927527185,830525141,418889431,77124000,24577154,3,3904,128009,64013,5,938371019,179180239,123308436,664022103,285245088,24577155,3,32704,64008,64021,7,8133504,553947208,186134033,180751700,288385241,46663711,602472672,24577156,3,32704,64008,64013,5,348787844,44639885,11173264,172075158,236843993,24578309,3,32704,64008,64013,2,126635531,70263897,8192261,4,2496,32008,32029,32031,2,397453131,400748303,24576069,3,32704,64008,64021,6,499495236,99146121,114625550,204540630,21807385,86399578,24576068,3,32704,64008,64017,7,54788356,239523656,132553680,413812308,252128533,124229591,58948320,14745859,7,3136,64008,12812,38417,38423,38424,38431,2,932425,310624729,24578307,3,32704,64008,64017,5,304476943,399912659,24413335,230335257,61821148,1638662,2,2752,12823,6,230046286,39525648,92946197,531225753,45213084,686076064,4917510,6,8768,19204,6409,6420,19223,19232,5,598781896,118532819,503621975,572290585,228969242,9837574,6,14912,38404,12808,12821,38422,38432,5,362538180,111184331,129439245,190287129,293414496,24577030,4,3904,192004,128009,64021,6,24889673,338129933,48695310,151234649,599972060,147311453,24577031,3,3904,128009,64021,7,219939200,1023702920,88647245,7343060,191106519,253368733,604972768,24576072,4,3904,192004,128009,64017,7,486710660,24406217,66640845,65817678,122936144,101735510,590464089,3276873,5,2752,12823,12828,12831,12832,2,89653519,283034647,24577034,3,3904,128009,64013,7,182765632,144647367,193286348,58005136,486729686,302678041,76690848,9219,1,90,7,59004352,452264264,214780684,448465552,430790231,61256735,166222688,8448,1,92,7,267906057,225074444,440939028,818181397,128491352,319885785,164647263,8267,1,92,2,26875780,576270482,8460,2,68,92,7,462771460,589617483,8431245,360114705,255360469,521785943,500419744,24576269,3,32704,64008,64013,4,573271827,591380055,204161561,64754400,24576270,3,3904,128009,64017,4,34114764,110442767,80603155,664293145,36871177,6,15936,32013,32020,96022,192031,96032,5,269158088,223121999,598939667,114791513,241554592,1638479,2,2752,12823,5,105029444,155964297,12646485,540026842,301695264,24583183,3,32704,64008,64013,7,23676288,130878092,461306639,49763413,677046039,483001951,591482784,9231,1,93,7,10478016,177245956,451611527,383266701,36296020,207316438,129833624,3277063,5,2752,12823,12828,12831,12832,4,918707211,673756815,371674903,19016928,36864080,6,10944,64012,64021,96022,192031,96032,7,31967625,202848077,134130896,448650135,369479129,78615903,180874912,15372,4,68,89,90,96,2,95452757,271821591,9220,2,68,89,6,218051020,100406671,26644691,316538393,19375962,401468128,36864273,6,15936,32013,32020,96022,192031,96032,4,115409359,216862995,156771417,79206112,9830477,6,14912,38404,12808,12821,38422,38432,3,292850639,9135324,23856224,8464,1,95,6,17326340,215125449,107785230,8764185,60415642,2065440,15378,2,68,89,1,106628375,15371,1,89,5,364116302,14543376,630361431,722082201,210065120,8467,1,89,2,322243211,36688153,8468,2,68,89,2,379003467,289147799,0,0,5,235545184,29248856992,7194383968,33794787104,11758798880,2,528394432,84771713,6,5131547740,796718556,8673646169,18672825952,24780035868,24880457504,2,72174017,538237826,13,33475654240,8514167577,9469809692,25393153184,23846851799,4222764252,8557139287,32545396188,10353370713,55274583644,2252645984,150316831,11251230496,1,892438146,6,1902446039,3794810336,14652425817,16681674336,8607287072,7938295840,3,126793472,23963139,426536770,11,14858793564,11053318752,20951478944,12164232537,2504975712,1913546205,1874196058,48629716576,1186350876,8063354656,7668815904,2,19928960,392944386,15,2045190664,10967163488,5522911951,629396179,7764095705,837600089,1955513180,3710452640,11411956687,13263115223,444179737,9464378841,23568201305,17914705504,14627424032,2,352368256,438935425,12,14258491673,13238416092,135918428,12915925856,40330789843,1062999129,60595725465,17919509664,36529964503,53081613785,42370495968,17873860192,2,231643649,100530370,15,30955774560,18987516697,3488801628,16186893212,7327601568,1603650777,3546809685,29497345495,12187518425,37815772636,21759333856,7036302880,16745772636,2026473248,8288716640,1,47233217,10,4411961952,5849142105,8943276892,18989388640,435873052,9883284951,398583257,11395696096,21846480480,5138806624,2,208433217,520433986,17,84873801,4347880032,587858711,1203954517,10280280974,14087906201,22272132047,213853139,19981464791,3858798044,4933482016,15755712089,59283379802,20891489952,4026369820,5921421088,4463519584,2,30476928,87316292,13,24668815959,24303010400,432837465,11861443488,5161395151,9180324819,12939260953,1109603420,27091994074,1879909856,35673179737,27224786716,32914945824,3,6914435,220466497,293926338,8,10579112544,867308375,13380014937,5085991840,39906395609,31311738457,23890040416,1399342880,2,104200064,421015809,12,9861620320,40694129363,86663959,1624294236,10579149728,9845343443,6844470489,11424921052,21461853785,18419115610,5986526816,6263273248,3,89910016,61660292,145668866,17,13429973273,23175123232,15559217615,8546361864,30375911955,4549993049,4621222492,3124728663,15697359767,13927424975,2287334489,6955169239,21819143648,14389171801,33828869722,55080564320,794093344,3,105752128,32290691,29138306,21,3430256672,36275343961,9395372828,635077453,4951602007,15747552089,9358758798,3695113248,1285157971,33721595031,5194249436,13620221209,28061730080,14594774487,5251687904,30719346208,22084834905,10947577434,1560753948,12761896928,26977896480,1,82073410]
private theorem ok_5 : checkLeafNats false 21658 G_13 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,301279,0,9,141779914325376823493810,87553071187528834401674,88715219695926677880017,111597849786136522012100,1816957131623938677981,85798013503627701517412,36752969617536867845126,103834267282429413774528,46755073886828395471939,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,2,70,96,19244,5,1088,1609,3221,4830,4833,134,2,70,90,166,1,90,384004,4,32704,192006,64008,64021,19209,5,1088,1609,3213,4830,4833,19212,6,1088,9606,1609,3221,4830,4833,1152033,6,68288,128008,64016,192029,192032,192033,142,1,94,384082,4,3904,192004,128009,64017,242,2,68,92,250,1,92,384068,5,3904,192004,192006,128009,64021,22,4989440025,614780961,20745961753,7827652897,31439548825,1335968161,3471385167,9855693398,11767833185,6110995166,3730088793,5912818575,6299382873,441443425,8325399765,4248356182,2420122976,7540487521,5629285790,7927932377,29682538081,8869783456,1,53212800,43,24577152,3,3904,128009,64021,4,1016812358,361839820,363964885,762819937,24578304,3,3904,128009,64017,6,174436548,530441478,337701327,176746257,212292180,317365273,24576065,3,3904,128009,64021,4,32186825,616128202,321529301,430945,24578305,3,3904,128009,64013,6,634866310,52614793,391361421,663248210,293252055,464510305,24576066,3,3904,128009,64017,7,149229440,87723081,4927117,277114645,61375702,223334560,169900449,24577154,3,3904,128009,64013,5,117218310,321578251,103174925,155559188,315446231,24577155,3,32704,64008,64021,7,300338630,211413135,16376977,571724179,117523862,15455326,303095713,24577156,3,32704,64008,64013,4,143607428,31891720,81771091,109596897,24578309,3,32704,64008,64013,2,9190031,76924640,73728261,6,68288,128008,64016,192029,192032,192033,5,218024196,58529224,148766159,81111126,66281248,24576069,3,32704,64008,64021,7,46861696,341811396,80396998,25414281,435054989,250035153,6545942,24576068,3,32704,64008,64017,7,604808068,45885254,70445580,129514704,437602132,162552982,242340129,491779,7,448,648,972,657,983,1952,993,4,12168460,52847827,23267477,224942366,24578307,3,32704,64008,64017,7,39664448,327227332,76762508,11442832,298354390,155048736,163309025,1638662,2,2752,12823,7,65889856,275094660,21385670,47273869,10078608,282696982,14822625,1640710,3,2752,12806,12823,2,73777417,134177505,24583174,4,32704,192006,64008,64021,5,188015300,79654982,396822155,123302415,65712340,24577030,4,3904,192004,128009,64021,6,87721542,311446473,278364618,5719829,174479966,236374881,24577031,3,3904,128009,64021,7,618420932,1437681036,1828754061,31054033,120056215,109911516,70922081,24576072,4,3904,192004,128009,64017,7,59498816,102288388,164210502,141483465,167677197,73206165,16594199,12288073,5,12992,64009,16012,48023,48033,4,84257604,121086662,162563023,113480471,24577034,3,3904,128009,64013,7,220239552,147722694,479191432,248425740,52843796,6842649,169706913,9219,1,90,7,49621632,171902084,114986246,17368265,81694032,106844757,398583127,8448,1,92,7,563181894,598005452,346083405,282083344,159420631,610830556,127487585,8267,1,92,2,92787913,3071201,8460,2,68,92,7,287768900,265395526,42592908,198209359,85842067,246349911,45533985,8269,2,68,92,5,3774476,107069263,28771731,53645143,21919584,24576270,3,3904,128009,64017,2,96444817,112377367,1235977,5,1088,1609,3213,4830,4833,4,98983308,18065167,339607955,65468055,1638479,2,2752,12823,5,274267786,9263308,198660437,5908894,221654881,24583183,3,32704,64008,64013,7,404313158,307714185,206557708,471350480,337788369,215006295,176344161,9231,1,93,7,6802816,152917380,215713222,91536584,13595213,7941392,166935072,12288263,5,12992,64009,16012,48023,48033,4,362245188,211965894,334480847,175178401,1235975,6,1088,9606,1609,3221,4830,4833,3,121299211,147683791,51034657,1228880,5,1088,1609,3221,4830,4833,5,74943942,130790029,45859282,21743897,248909985,9220,2,70,96,7,22322116,379027592,225709965,247109521,222599061,58755936,355417185,1229073,5,1088,1609,3213,4830,4833,4,47160521,84910286,63039381,2241502,24576082,4,32704,192006,64008,64021,3,146558282,102064021,93967905,22118672,7,14784,44816,6421,76825,57628,19232,96033,4,151660233,183594830,25201945,34486817,8339,1,97,1,16900833,12810,3,68,70,97,4,288239558,306245580,194511317,15354593,15371,1,89,3,194356489,277801550,279760609,12303,2,68,97,6,245599947,30456719,23970772,2030809,17368032,24510561,0,0,5,2887618977,1195762529,1306903641,1082500385,1353508181,5,11822017,93913090,313677251,158050948,237772613,4,2295272009,19936215639,2371937751,124392924,3,100270785,293289222,369671300,10,9660637769,3481158241,4682531605,13174383511,3673846881,3323122849,6065825249,3774207577,1191851809,4887570465,7,48178369,3254343,70230472,37492550,247357571,110958788,156896581,3,3657118281,3055871317,884102497,2,125432390,19690820,12,3818561943,6323761564,8671277641,25308234393,5196190489,9442132823,7408407457,8798847951,1102513497,486094177,3130054105,7410190241,4,23514888,127371526,90120324,88297733,10,1807274400,10246672801,6749991497,21590356705,316572513,965817566,2589820249,4754232737,2328909273,2722719329,4,260715778,125837766,231965635,267269125,7,6192800033,13222732361,1279693394,3901797153,2860885143,4658382177,7269123553,3,29558791,437961670,60612612,18,26692108682,4899852702,252727881,16460907090,35829416535,10632344153,769577564,2748297869,13915521697,9201173281,1235223381,1434190741,6233453921,6869657052,2748999257,2144351841,4478367649,1245206625,2,98896132,118225925,16,9173471639,13664850337,5869322839,8550462223,2910728985,6066119456,2686563105,7507702735,7133610963,1453351905,34666538209,159003993,11189216727,14651905505,1466369632,3772856417,3,12353280,4205768,195956038,8,5377102231,253383072,2520433057,2583061079,2853274401,13990462433,34035295457,10228213207,3,88100161,72671875,79493764,11,4660855193,6098153889,36978389577,849269537,1306924121,663094418,4018222305,825034081,3658421719,12082882465,3513583713,4,36315393,19879494,204122115,77347845,3,15882220105,769971801,6406989409,4,2880065,228056966,252449219,174103365,9,2858480012,13963669,23420883529,3248726669,18176951265,6904386785,177665441,210085465,2456844193,4,8051008,2936136,610583491,96384517,15,9063170319,16257667361,4270743961,12220547489,2296295951,970899987,28070032097,59116958675,40821535713,164750423,70517896403,8081438041,14879602081,9788380633,6870525985,3,116675586,65481542,610699715,22,10343002401,4090356105,1419182477,23000994209,18032329289,2433438286,5402944085,9458848343,16194052759,13393601177,4335321760,1318626073,12362429217,1867354974,2702492513,2027357077,616744025,6136268129,8243414497,10932065886,150865824,13673969761,1,17587904]
private theorem ok_6 : checkLeafNats false 21658 G_15 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,135655,49309,68484,6,149372282698600916444186,38974145468736554976494,78955920147886532330640,15014964716981132504183,44159018914664694707286,45751276412686397789292,23,128001,2,11968,64011,512018,7,46016,128018,64023,64028,64031,64032,256034,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,128090,5,2112,32009,32018,32028,32034,139,1,89,128003,7,2368,12813,12818,12825,38432,12833,25634,384044,5,3904,128009,64021,192031,192034,3456006,7,169152,64016,256021,768025,192032,768033,1152034,1152038,7,19136,192021,128025,128028,320032,128033,320034,15364,4,1856,2569,2576,7714,137,2,66,89,384012,6,3904,192002,128009,64021,192025,192034,250,1,92,161,2,66,96,384014,5,3904,128009,64021,192025,192034,150,1,98,15464,4,1856,2569,2576,7708,192097,7,1472,16009,24013,16016,72023,48032,24033,169,1,95,198,1,97,44882,7,1984,16018,12823,3228,3232,9633,9634,21,13624070169,5462913613,25981674066,9598779991,12636430943,7511167584,38233715298,2524308193,6310847321,55223137,10109465493,6749979548,413414425,3564844066,1768760674,7947531737,16252376545,6666147424,12201137761,3430586337,12105459810,1,209736960,47,24577152,3,3904,128009,64021,6,919622153,230137493,428778455,304381468,1136741407,1968011298,8194304,5,2112,32009,32018,32028,32034,5,284267853,623127122,1055973079,1340708633,1013368802,24576065,3,3904,128009,64021,4,448800009,124539989,312576348,448441634,24578305,3,3904,128009,64013,2,505686349,607396690,8192066,5,2112,32009,32018,32028,32034,7,162645632,771699275,42507157,117581593,119094815,153632544,30433122,24577154,3,3904,128009,64013,6,58371405,336358610,244290327,76469209,467944991,586625634,8193155,2,11968,64019,7,160349888,142539085,167305554,220281433,396968991,196224928,664487266,8193156,2,11968,64011,7,54923072,427741250,591780050,222994327,213415071,424418080,111008546,8194309,2,11968,64011,6,10592973,42183632,85084825,16007520,15293729,635127458,8453,2,66,96,7,131423616,373371917,13355792,312968025,292729888,26223265,301144930,8192069,2,11968,64019,4,49850765,69140631,96851743,71981922,32768068,7,46016,128018,64023,64028,64031,64032,256034,3,246166670,391550041,379433250,3277059,6,2752,12823,12828,12831,12832,25634,7,2760256,568874135,772411673,430108,51044960,132707937,116784418,32770307,7,46016,128018,64023,64028,64031,64032,256034,2,89579996,669528162,1638662,2,2752,12823,7,225714242,171246992,466130393,75534111,197354976,4163297,451081570,12290310,6,13888,64002,64018,64023,32033,32034,3,170842509,195829847,49351839,990214,4,1856,2569,2576,7714,4,19242381,383817298,161114135,372034018,49153030,5,31296,64016,64021,192023,192033,4,6966541,31243424,41695137,23817186,24577031,3,3904,128009,64021,7,188621696,692443074,161632525,100389138,126638873,539141856,237200994,2867272,7,1984,16018,12823,3228,3232,9633,9634,6,137399309,135563790,18342416,122014425,33289569,318976098,4097160,4,2368,16013,16023,16033,3,82172685,161049056,424574050,8265,2,66,92,2,77610327,77688735,24577034,3,3904,128009,64013,7,155315264,297708098,272579927,469185561,140457887,76432032,236870754,73729027,7,19136,192021,128025,128028,320032,128033,320034,6,24390914,102919689,6069005,405606871,48806943,8836642,8448,1,92,7,98476096,1507569481,31631248,431457877,544326617,188517852,55063201,8267,1,92,2,688708119,842592930,57344268,7,20928,64018,320023,192028,192032,128033,128034,7,9965504,576075394,3154965,115586455,151730272,260847201,169430882,57344077,7,20928,64018,320023,192028,192032,128033,128034,4,512242199,180421657,110888480,51616482,8192270,2,11968,64011,4,3685529,607012636,80365087,461452770,8192271,5,2112,32009,32018,32028,32034,6,511714121,254638165,96186265,376396380,49293793,351229474,15369,2,66,89,3,91712085,127335583,316444002,1638480,2,2752,12823,7,74072064,258956482,33395797,62342169,223401244,137649953,171307042,8199184,2,11968,64011,3,181680597,75432599,196470882,12289040,7,1472,16009,24013,16016,72023,48032,24033,5,112351632,23558867,3859285,116934751,124648482,8455,2,66,92,6,831799435,1088876695,359383321,17949151,106843296,967329954,49153164,5,31296,64016,64021,192023,192033,3,200765141,96620124,59892898,8193028,7,2368,12813,12818,12825,38432,12833,25634,7,248585090,122302857,813901,4670864,175259543,154195103,261737824,983121,4,1856,2569,2576,7708,1,13795849,8274,1,98,1,48548937,24578065,3,3904,128009,64013,3,222241549,578699095,188598434,12288529,7,1472,16009,24013,16016,72023,48032,24033,4,13094797,166471822,191282585,83355490,10243,1,98,2,487390601,303775511,8723,1,98,3,524087049,144037913,164927266,12305,1,95,5,6588425,244726541,370334546,414071959,195494751,12308,1,98,5,686896201,158550869,163070556,30501921,85672290,8277,4,66,92,95,98,2,7408981,9881122,10518,2,66,89,2,51331861,2833689,4,180706173090,7545943746018,2960916953186,80528630405282,0,13,12638736983,40868577884,15057625,10176279447,815911961,27146249442,28814398946,3878585945,3231774304,21957502562,1879258908,1197869026,5691709474,3,22285889,284482,551706624,6,5129695836,14439449,283104857,32443672162,35433264924,18604758818,3,343199041,5616194,42370563,8,10866778697,10337374812,2384983074,3093300450,39474759132,31574365785,30539462242,1572149282,3,2078018,57987011,115391488,3,9382294882,12037395938,10400401186,2,33890499,580837312,5,1379185239,19149088217,37554628185,25525983010,24801384610,2,38023872,16526532,13,61758690009,15742170007,2637370274,4022895648,3702543394,4256752793,6501074272,4272465250,5315864153,5441570399,14795331168,16352536162,14411446306,1,171618049,15,23250838105,746865559,20337996697,3608073120,8002852051,5501683031,6964708704,14802928994,16223086047,12014278233,9731589729,29949859618,5379794911,36518320098,35117095074,1,19810434,13,2679009865,8788329052,4128752482,13497594905,2827723810,5381366997,2539414869,1317836258,5654484569,666052191,4311795484,7804073761,27432187938,3,3811521,45058755,48749184,9,4452020825,3676087129,9564149090,1408132567,7490152025,2952877666,32683579170,10120534050,18800412834,4,20428289,55943362,301638784,52934596,18,9478988361,6998917724,212320981,7015727833,11804185500,11556525267,23432119513,21811115231,2620900704,17659553122,6689416793,2915939935,3650000480,6409844322,13956159266,4893640738,1691617378,23631648930,1,2746757,13,764342871,33353790169,28263535330,4267094876,10187641756,4346217698,27666748889,14496929250,10582021721,2972030559,6852392544,45212448802,17397893282,4,48705665,5151237,158251331,71153344,8,17417531996,19021579097,236749849,9697219938,116823522,33979340578,8564525090,13428525218,3,23110529,273243523,20040128,13,15898518229,70293213913,5953266713,1183298592,11974444066,8894416083,3195610329,1455551839,9099318745,18264323680,2902431330,41817335842,37275965602,2,21621249,126162627,13,6942654498,45108855513,3698373344,56587287,7114990626,17746433239,23721022688,11669534169,2127410655,34348643810,10205148767,7813425186,2461632610,3,222488257,13955203,75324928,17,11626889801,6419980887,22204367577,19887936226,8659039065,6904316770,122033177,784700759,2046629216,14099146204,27461531106,21221594713,4334224991,16026556002,4938094369,7130114082,8611956898,2,134448961,8846658]
private theorem ok_7 : checkLeafNats false 21658 G_17 L_7 = true := by decide +kernel
private def L_8 : List Nat := [100000,0,0,0,0,19,25601,4,2752,12823,12825,12828,25618,6,2752,12823,12825,12827,12828,12829,25636,5,2752,12823,12824,12828,12829,25650,7,1856,38423,12824,25625,12827,25628,25629,32073,3,64,16014,16018,32108,4,64,32014,16027,16029,128090,5,2112,32009,32018,32027,32029,139,1,89,131,3,89,91,92,64044,7,5824,32014,64023,32024,32025,32028,64029,64009,6,5824,32014,64023,64025,32028,32029,166,4,88,91,92,93,48006,7,1024,16009,16024,8025,40027,48028,32029,32065,5,64,16014,16018,16027,16028,48014,7,1024,16009,16024,8025,16027,24028,32029,133,1,92,32104,7,3968,8009,8014,16023,8024,8025,8029,242,1,91,128082,6,2112,32009,32018,96027,64028,32029,26,3462425640960,76965432057870,17175828582424,22394890637339,7808903852060,18929480601629,112703134884439,16621475074651,168019630928476,160747982033501,120635682411406,83572252267410,219129162126231,39553714041752,148458941281177,17223081026711,30910041207960,51049319531673,65092602631640,87480265057820,58479741355549,32160194799197,840574703324,183641331476252,72912414377757,31274562512733,0,35,2049152,4,64,32014,16027,16029,7,19412265600,6988734833102,4736735385047,2400253672024,3417479190875,1158636817500,5862487813149,8194304,5,2112,32009,32018,32027,32029,7,214227598848,3823691693070,875520332626,3459516050968,1401952328027,2705108315356,1928326494557,2048065,4,64,32014,16027,16029,3,663582586521,2028100981980,19236195997,2050305,3,64,16014,16018,1,482488161816,8192066,5,2112,32009,32018,32027,32029,4,1550643439945,1537967400215,399142777948,1089291032413,2049154,3,64,16014,16018,7,26088607040,2169953650254,1049585136594,5455631664663,4458724047001,3316369631260,1181708303965,2048259,3,64,16014,16018,1,351815686360,1639556,5,2752,12823,12824,12828,12829,7,98151807488,1602338808014,2323130722775,476840836632,117501139163,2141607453276,614138874013,1639557,4,2752,12823,12825,12828,6,3980604600142,3960211447319,414843355992,2530190087193,2343235053916,1563751359965,1640710,4,2752,12823,12825,12828,4,512266518807,207808190808,270167163100,1030758937117,1638662,6,1856,38423,12824,25625,25628,12829,4,1768854871447,227301697432,2495490518041,678689440540,1638470,5,2752,12823,12824,12828,12829,5,1611089187607,886972740696,172974875545,187193688220,235648270749,1638469,6,2752,12823,12825,12827,12828,12829,5,1942376910231,905285009688,427032268569,337643908700,1617212181597,1640708,6,2752,12823,12825,12827,12828,12829,4,404003346825,1292710523662,586093398871,1466723281693,2050311,7,3968,8009,8018,16023,8027,16028,8029,2,1947036743641,658542018780,2055175,5,4032,16014,16027,16028,16029,2,836286222615,206286249947,2049031,5,64,32014,32027,16028,16029,2,1901312310729,170475996174,2049032,4,64,32014,16027,16029,7,333111871936,946234854866,4128053917463,2828851875609,1694276980443,6542821775708,3621038603997,8192073,6,2112,32009,32018,96027,64028,32029,1,119619644827,2049161,5,64,16014,16018,16027,16028,1,97347068697,2049162,5,64,32014,32027,16028,16029,1,270914295453,8192075,5,14016,64014,64018,64023,64029,3,486949942999,663670699288,969131973917,2049035,3,64,16014,16018,7,191153179456,5672947659287,1636887631640,2087235307353,1916348625755,4575021936860,4219253163229,4103180,6,5824,32014,64023,64025,32028,32029,5,242658825097,1454055045390,1043782454551,343497994968,647312011037,9220,4,88,91,92,93,7,448926737536,26413355529,4419409491928,545675570649,1580306015195,3604038680604,2136396066397,4097165,7,5824,32014,64023,32024,32025,32028,64029,6,2471002176,140384320777,372093510482,827843928599,1449907751833,121266903389,1645582,4,2752,12823,12825,12828,7,1090562272329,693329997966,443409819095,790214795608,1745061229403,2458288545564,1737674671133,2049167,7,3968,8009,8014,16023,8024,8025,8029,3,1539201550,91615168279,6297188569,12803,1,92,4,385746093961,532529919182,1138947742552,693991051805,9360,1,92,5,1122984334423,512448959961,1225230395739,2567645533404,990296826909,8194314,6,2112,32009,32018,96027,64028,32029,2,491000582295,96090869145,4096273,6,5824,32014,64023,64025,32028,32029,6,10943302016,1266488956681,886259262286,807453732631,669872596312,669144281437,4098322,6,5824,32014,64023,64025,32028,32029,7,123438232832,637668462281,76436122327,1257810426392,435034070683,2569736977884,1006333572637,9221,3,89,91,92,7,520371443968,6628444521687,146612568152,5302975478489,3862184702683,7077225653084,3998042594333,8719,1,91,3,5876951387,5876951388,106282429917,10,76460494566679453,1915644333658695127,1261219859563754969,3048998907581343196,3601204552208668125,369376589467555357,696812182711514716,1144094547622983261,2183422320245282589,828901225630660445,0,15,821640163353,74443595371095,88707662078552,3033260040793,228467491459677,8984596530062,293721766327769,12188639704540,69808183866904,133406684699,284182100354649,349449426667100,133795650115165,184817325045532,36138063001437,0,12,25047330882135,2605543109518,173816087447,6049825743773,18349781832857,179880540960215,16688413578712,368251248801241,4046038799961,156078953670237,3125424719644,6425950627677,0,19,175191365825111,143553455325785,94474696282716,55972293550685,392227664792,271622034329,149747688293527,157564425700509,6129049277911,838353893279192,4038758430169,24417786844635,506927874049561,314799380465180,378108940903965,96343552054876,16640253798107,21256490546908,94666721326941,0,15,22557966168093,190093520176279,256734298645975,802409913308632,524700462241241,431221484414428,304727199266328,372121181144601,395060583011867,764897915373084,576511518254621,465106342790745,450127381739100,36746132051677,262428756510492,0,14,199644250141,14357589832281,3080176894862,31836767511447,50094661768343,3992192001177,180256665843159,41735744460248,317993759266265,18997505144285,31982073509465,27559909828188,163231447922269,3125424719644,0,13,7220943577693,25535151596440,717703120405976,102098302211547,47017144088028,346642582128153,292206325605916,285821495854621,41724809897561,41407360812635,16379771446877,31153551587037,42517424392029,0,16,126413778469785,229762066834904,4184422499801,45231792023003,86343745025500,76729997329885,81283322160664,110307681977881,124954385573403,316110234232348,280122464994845,98484338775644,163192287479517,124394277353244,215555322459933,208513636562781,0,24,22996765446153,12373794385934,32310437802007,26019438534680,35871806148636,27501647376413,100683288748631,30964075508316,173848737534557,483343644230551,519233877742489,108589687710619,108252321538972,66331086283677,35297408963736,33765802878424,161280558093787,53883179992540,167034118772252,44543693751837,73313810736731,47474889041501,184782320379676,45198971344669,0,13,29880478888521,53637237117518,111481601045079,202131449299545,24480495862670,22681359528857,11166833051160,80080588060189,139305054922332,38858666907357,139770516498204,48057453963037,98699722917725,0,13,28406904459864,30997973172825,63251043074653,322972227101591,268513594622873,118508442022813,117008144152024,3644217873883,76935304889881,244461959927324,51125241808473,151814070519389,212285948864284,0,19,6872427495449,22779777417816,57719086559835,201615088223131,6139445146776,390786521912791,133967314429400,699733613508057,252838022424027,450643246020060,226340622497245,159656503178777,5325672121884,146806244537945,53217428133467,347989274605148,209703948912221,27893478139613,54023662528284,0,17,1616740586057,150161706766935,68043633021528,230538008814173,228842469118862,34713085551512,39485304755353,43879566329309,42949406176792,39305460221465,204823248135709,181269233264220,2663986935515,78987504658140,104852609419036,134329846617885,150090543880029,0,16,61316344959575,59185153528409,7461444125277,101426810540952,18752896582557,177754606241240,20046261515737,93298367530459,10769863144984,220007903307289,94771374294556,79662125876765,75842754573915,101824753362524,101236255127133,16459570308957,0,22,3319766151197,525924348618199,697929392330200,1054292075886041,830572321568219,2026629533947356,731701924488669,245854343763480,430995874125337,389984087303707,967744719939100,662116683687453,515681098839641,659733171742299,1785120402646620,727256480609885,238039263479515,1254090635732700,619126186292957,1578082007471900,1485044459804445,362821481686877,0,22,12997405306889,9049437560857,3237956947995,51710317154889,149588828369496,71225426915932,130096111760279,203999944823705,173860081771419,23765910586523,65378296620189,89136414574041,327780591207899,5456936695260,83996888147421,6207074514456,60559277696540,34100552652317,203703641450075,10992863938140,108730586711645,50136660715228,0]
private theorem ok_8 : checkLeafNats false 21658 G_19 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,336227,0,0,17,230401,7,21568,12817,12818,25625,76828,51229,25630,128018,2,11968,64015,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,3,89,91,92,76844,7,4032,19209,12812,12821,19225,19228,19230,166,1,90,384006,5,3904,128009,64017,192026,192028,384065,5,3904,128009,64017,192028,192029,3982,5,265,3210,268,2009,2012,133,1,92,256050,5,11968,64015,64026,64027,64030,128009,5,10048,32009,32025,32028,32030,242,1,91,21,2922172441,1694237257,2687251018,3607626321,36661527129,21726851676,1435791966,29899203228,97940247,20851532889,3677857109,11041441113,3626595676,4982896154,4120143390,892454489,52366386780,21375583838,378214042,16066144028,568112926,0,42,24577152,3,3904,128009,64021,4,404473737,86038154,240372821,120420382,24578304,3,3904,128009,64017,5,819901777,504824594,1008792151,550341913,918655772,24576065,3,3904,128009,64021,7,1009789066,220034705,819240210,672846805,567349847,1216121244,571040350,2050305,3,64,16014,16018,6,1371290377,390632721,284667218,835774103,1600984668,613069854,24576066,3,3904,128009,64017,7,150413376,235609811,200741589,237224344,313165785,301622620,69549406,2049154,3,64,16014,16018,7,85599744,69959697,96358610,1029717785,432428828,533677981,84733982,8193155,2,11968,64019,7,46825152,13959049,236363916,102796753,253198487,103471836,236361950,14746756,7,21568,12817,12818,25625,76828,51229,25630,5,319090135,71146840,8115737,248068316,12611166,14747909,7,21568,12817,12818,25625,76828,51229,25630,2,179943066,157400860,57344261,7,43968,64015,64025,192026,128028,320029,256030,6,259388425,202155666,224139927,428779353,390638108,21349278,8192069,2,11968,64019,7,80817088,45550860,142831374,1066917650,360741208,675230044,136716510,8192068,2,11968,64015,7,144169280,481300370,2581397,120443352,235434969,310582748,261443038,16384259,5,11968,64015,64026,64027,64030,1,14695001,8194307,2,11968,64015,7,403682513,197661906,759241752,152416985,1308600860,120688413,139429982,1638662,2,2752,12823,7,23075392,3447249,119320471,209848986,179548252,237669021,85299102,12290310,5,22592,64009,32017,96023,96028,3,877760783,100496665,444991324,990214,4,1856,2569,2572,7708,6,212298697,174968658,1315269143,1093919065,811453788,222132446,24577030,5,3904,128009,64021,192027,192028,6,412562057,1214358410,142108757,324905881,925574172,2928478,12288263,5,12992,64009,16012,48023,48030,5,402272655,915934039,416952089,451516060,80931806,24577031,3,3904,128009,64021,7,317883072,440368399,496397778,38031383,407101148,198615069,191390814,24576072,5,3904,128009,64017,192027,192028,6,131642385,387062418,1042740631,1002087321,266709979,1479531996,24577160,5,3904,128009,64017,192028,192029,1,4711580,24576073,7,29888,256009,32012,64017,96023,192028,96030,2,142232154,31326942,12288074,5,12992,64009,16012,48023,48030,5,637414415,803949591,382365273,65458010,402515036,2049033,3,64,16014,16018,7,119484224,947958729,456394956,396372945,141606231,1104017756,221585885,8199178,5,10048,32009,32025,32028,32030,4,51886282,145641813,68140569,223657054,9219,1,90,6,95002252,283474835,562347287,159373722,1051179996,139159070,4916363,7,4032,19209,12812,12821,19225,19228,19230,1,14655068,1638476,2,2752,12823,7,65287936,221768081,687945874,657202069,231092313,205560284,21387038,14752780,7,21568,12817,12818,25625,76828,51229,25630,5,110871626,28545868,41461527,253613084,19462558,12289165,6,21568,80009,8012,24023,48024,24030,4,256164169,79655829,353805276,97539742,990221,4,1856,2569,2572,7705,3,96685897,6891601,218737945,16388621,5,11968,64015,64026,64027,64030,5,72896585,105217234,666589783,336695257,312083036,12814,1,92,2,351394700,79275797,12288141,5,12992,64009,16012,48023,48030,7,71875392,67702545,242616274,146091417,271172698,212534044,38345566,8463,1,91,7,96525393,45077522,878139543,374764697,236986203,216482844,53648862,24578319,5,3904,128009,64017,192027,192028,3,419809289,634851274,273942677,8192272,5,10048,32009,32025,32028,32030,7,199435537,87628117,70300631,234084890,497341148,90398045,139680414,9220,3,89,91,92,7,17584128,396506956,302571215,59797721,100415578,195099164,48770462,8717,1,91,6,851269129,226609868,354534421,672765015,221717850,873861404,8720,1,92,5,16581385,932974871,99188889,291094172,23930910,9228,1,93,6,269005135,941817367,579168921,66849498,551177500,108340574,0,0,9,566432350,1418375838,2184873041,20371850329,2292208990,716731870,5774739033,12634289756,1001285214,0,8,2945160094,212129116,7356400990,18174375513,67425142364,35296536348,7229679390,5456037790,0,17,1137750601,224526942,56475841182,11918369548,2005500697,2631914457,96625042396,7855105365,2577540446,44357866972,3942205017,16566871642,84623763036,16243955294,51019581212,25858139934,5544388510,0,10,32340730441,13626790492,3372053086,9678439326,12936815705,7220733269,3519231324,280388958,990307806,2226874270,0,11,1040364113,1699325009,92952143319,79692244441,152531727836,2503702046,92224034396,18671367774,76026496796,2858604318,3526166430,0,15,3993829961,29707342489,534188825,4895744796,33445430238,5197767761,367363166,13540304217,2337023324,30660949463,24952554974,16509568606,4733265562,23834707740,37141604126,0,10,23129285193,77255623255,114612077145,72651846236,6505259614,12926686684,22636803550,37248964185,3275126364,3053479710,0,18,7541383753,4431839826,9595167319,8668340889,16026268316,3172016908,689595161,2525709086,11773875157,2404214105,3550762330,21258823004,1205568862,6313715159,13804029401,28493309404,23251527134,2537011102,0,12,23705535049,14715929180,42590687838,2653016844,12367213918,37513356761,143365596,30130267614,29349365337,17095296796,16534148894,3657648030,0,12,41878995609,1600492625,325833817,3494425941,445523292,2484634974,9808983513,26255582686,1313424926,42586179164,8066496284,7859734430,0,21,50791600729,30515082191,48875799511,54827279324,26436928478,1189971025,3707733079,16567252060,23087613081,34326316503,24286721497,96022562268,15942219230,19464541785,205349873244,61585524318,17567418010,8239675038,104152602396,44728755998,3434518430,0,11,66754183753,51653882460,20945392222,16243401817,12736640350,71928292823,73856538073,24358749660,33830475353,4534380126,2169907102,0,12,14241817161,31546397468,2278859550,5094917201,1573348702,10023232985,9258198617,55002351196,17426556510,1674446492,51224852252,5669283742,0,21,48194982863,57755685847,18034619354,50379035612,18547233758,17649169497,11984372889,79220065751,136676955609,20821513690,116756366812,40508511710,53357545049,52939216476,1632859742,28631856794,52441073308,34352903838,28532991772,35671267102,10064484254,0,20,9512682057,7663473226,9030996561,11417748106,5795427214,60595987420,20446020574,16130327710,5888533845,8760816985,2660025817,46467622366,13812364891,930203228,16028481117,44331873886,8431150748,11720263452,38779029277,54734722846,0]
private theorem ok_9 : checkLeafNats false 21658 G_21 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,70495,425201,63399,10,1806315669667890508898,1778769720612160933083,1827295669423931327672,27006926172289599470790,1815322360101063654452,38222542270159544536345,1806250568109790934068,61922440821335201315961,82729612657890550692909,74168559915360489112680,18,25601,4,2752,12823,12825,12828,128018,2,11968,64015,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,25859,7,9039,1234,11735,5144,15641,12956,3934,384044,4,3904,192007,128009,64021,134,2,71,94,166,1,90,512065,7,10048,64014,320018,192023,128024,256028,64030,3982,5,265,3210,268,2009,2012,133,1,92,256050,5,5696,64007,128015,64023,64024,256104,5,21952,64007,128009,64023,64024,32009,4,64,16007,16014,16018,25970,6,9039,1234,11735,5144,2713,3934,19,7278751769,14256722377,4848550350,4996792789,11961319897,204755420,1225036254,699626065,8636916375,39130739356,5905662743,8257712924,19168261081,9680893017,5804979545,282981724,10968679897,19316909660,11267864348,3,57666368,283281089,90287746,42,24577152,3,3904,128009,64021,4,805133959,904894281,340199125,899543,24578304,3,3904,128009,64017,5,314260681,533658129,39845266,634764697,119473758,24576065,3,3904,128009,64021,7,19612416,181586247,529271946,90112661,501622039,21114714,629379740,2050305,3,64,16014,16018,7,958833991,294800457,1024300110,1427836242,424641047,17772761,295911516,24576066,3,3904,128009,64017,7,92689536,572069383,912992399,820083154,1051465111,565589080,1347857308,2049154,3,64,16014,16018,6,213498695,1131845833,50655950,786214167,829905305,1029146204,8193155,2,11968,64019,7,2850048,345337671,29709577,32329297,656455703,230097561,169432860,1639556,4,2752,12823,12825,12828,3,315671319,405761497,176548380,1640709,4,2752,12823,12825,12828,1,254543260,3277061,6,1856,12807,38423,12824,25625,25628,6,39535825,75991442,553099543,451374681,126552604,128588318,8192069,2,11968,64019,7,144731392,149667975,550902158,512998802,326502167,775492953,532564828,8192068,2,11968,64015,7,169024128,238062279,56239823,84679634,109942807,81299480,116747868,16384259,5,5696,64007,128015,64023,64024,4,423438799,474565081,233206042,249292252,8194307,2,11968,64015,7,54196288,176378183,508400919,62874584,213349785,263449434,690323932,1638662,2,2752,12823,7,33825984,443188745,73216590,251145490,29949016,633280217,838612828,12290310,5,22592,64009,32017,96023,96028,6,111241351,101824908,293101647,337629011,262341015,115652892,990214,4,1856,2569,2572,7708,4,205707657,616642711,580869913,433674204,11265030,7,7296,24014,16021,48023,8024,16028,40030,6,112411727,350753303,164443417,10272666,241830428,19068894,8192263,4,1856,64007,64009,64023,6,874685199,99726739,959240343,335589017,67975898,257089628,24577031,3,3904,128009,64021,7,123720192,355324167,622891471,635753810,703957783,417013784,756226204,8192072,5,4928,32015,32018,32023,32030,7,115024071,59763278,835583570,307400343,264592856,214660057,903964060,32769160,7,10048,64014,320018,192023,128024,256028,64030,2,103647703,38505500,8192073,4,1856,64007,64009,64023,5,180984327,48348105,54323093,17517465,313807452,2049034,3,64,16014,16018,7,155349632,255547591,1353651663,155566229,625826711,246358746,465655516,2055177,4,64,16007,16014,16018,2,71914183,5899857,9219,1,90,4,49057868,96250259,32394517,201552028,24577163,4,3904,192007,128009,64021,2,2885719,76373084,1638476,2,2752,12823,7,673025735,92232588,635566606,173329041,486756439,63164696,320607134,1645580,4,2752,12823,12825,12828,2,30661831,54304394,16385165,5,21952,64007,128009,64023,64024,1,281648841,990221,4,1856,2569,2572,7705,3,210738583,339929,134141468,16388621,5,5696,64007,128015,64023,64024,4,136249427,120651029,55197335,131599321,12814,1,92,4,106969804,94843535,457874963,103512663,8192141,4,1856,64007,64009,64023,6,244260103,696672009,251406802,1044196439,1053913369,942015580,9359,1,92,3,117855500,67176847,145406044,1655056,6,9039,1234,11735,5144,2713,3934,6,16117964,792812687,809973779,809730839,137613340,135964446,8194320,5,4928,32015,32018,32023,32030,2,359938889,11510026,2048273,4,64,16007,16014,16018,1,37653909,1655812,7,9039,1234,11735,5144,15641,12956,3934,6,138335367,50816332,66756943,48120531,162760151,133050841,1655309,6,9039,1234,11735,5144,2713,3934,4,211620361,405385687,237009820,155299230,8721,1,92,4,39518407,14422348,223018319,6528723,386060,7,718,914,5143,1624,2841,3036,734,3,16135431,16990741,226918108,0,0,9,11197645399,24464663191,9732522777,17207567321,74642027484,18587968599,12897858649,2334414428,8074807068,3,323774594,631506435,229883268,3,12373223001,21814367836,9192580892,5,436478400,76213505,270675970,29178179,223255429,9,1881428441,9877193497,24866120476,4372972508,753902677,10841810009,29957436636,90832754268,46729676572,4,279766022,75346247,758130240,490528645,7,943919769,19892437785,735007833,10397128028,17227322969,58097153628,16602220316,3,337556928,122013250,62150851,10,14250242698,22861329369,24954688732,3502064988,50378122711,58523702745,38344144348,10059265625,3306260058,39737288284,4,111002631,850291008,125788098,40718467,14,14418940377,953770460,474042846,559202967,20761997980,2471789337,11857691420,33913062361,543728732,18609943897,13087663577,293184990,71550793308,35899844380,4,220861889,224876482,33838019,167177541,18,35401077207,15569642057,4705247825,33860141655,2189484638,53736764055,99261919897,2032309017,17554760476,10987185109,1538528345,5762798812,2647618906,9162081628,1666856286,2572887644,304469598,7491499676,2,234021638,1620747077,11,12230615513,16514195932,2773205577,7844905625,60328702620,501469980,13073257561,7112291676,3911333337,35802437212,30470485788,5,263621894,26092487,189666176,60520385,155973315,9,2617275161,4979598297,4624630871,12876276825,1618011226,4461757788,15878161879,6706243033,16001726044,5,1730816,172889729,73944515,171049668,1396336901,11,4221342167,21635334617,2615779918,3104318037,6152925788,7994405977,8061756569,9588262236,39536514521,27177686617,51805652572,6,8832840,8790537,28935495,19338881,120184066,31278852,13,45219021273,28424450524,53902070748,16843857,9864848473,398173335,28893811932,25521472983,90827384281,48275965404,30733518425,65181279836,27776333596,3,235592,96183815,844649665,5,2689196828,16290739673,17621235289,16722536028,2886526558,4,92915591,89519362,200891715,148138501,13,1831051733,1464623577,18849436311,10617221916,81426105305,35401847772,137200734,43202823385,800499031,14771394009,772470364,29380716188,3568486172,4,18297670,663364929,186568707,26402628,11,28108607961,3417113551,2514879449,12169999324,10525946969,25278276828,22905923033,18675271132,16620926553,40413165148,2105296540,7,11668872,19157824,81769217,93571970,84759107,978692,205753477,17,1434644505,16399573465,7635804636,3858682441,28274311754,13937578583,39002718,114823964,5020930969,54782862489,33843229916,1575642453,19278939607,20230251993,10763679196,3492767257,24709019228,4,38938377,108908800,8794434,39669955]
private theorem ok_10 : checkLeafNats false 21658 G_22 L_10 = true := by decide +kernel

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
    (hExcl : ¬ (0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, 0, 0, -1000, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩ z0 z1 z2 z3 z4 z5)) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_1 hG0 hG L_0 ok_0)
    (fun he0 hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_3 hG0 hG L_1 ok_1)
      (fun he1 hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun he2 hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_7 hG0 hG L_2 ok_2)
          (fun he3 hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_3 ok_3)
            (fun he4 hG0 hG => split_step ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_4 ok_4)
              (fun he5 hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_5 ok_5)
                (fun he6 hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_6 ok_6)
                  (fun he7 hG0 hG => split_step ⟨500, 0, -1000, -1000, 0, -1000, 0⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_7 ok_7)
                    (fun he8 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8⟩))))))))
        (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_8 ok_8)
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_9 ok_9)
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_10 ok_10)))))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
