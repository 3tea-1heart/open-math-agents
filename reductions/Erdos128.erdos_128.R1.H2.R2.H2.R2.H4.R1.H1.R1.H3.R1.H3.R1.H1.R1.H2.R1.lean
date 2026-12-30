import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
In the complete five-block case, unpacking a four-coloring and sorting its color
classes splits into two tighter regimes using exact color-class pair and triple
cuts: either the two middle classes together have at most half the vertices
(`29 * n^2 < 250 * e`, `125 * |R| < 67 * n`, `1000 * |C_0| < 355 * n`,
`29 * n < 200 * |C_3|`), or they exceed half (`11196 * n^2 < 100000 * e`,
`6250 * |R| < 3451 * n`, `n < 4 * |C_1|`, `n < 8 * |C_2|`, and the cubic
`C_3` density floor).
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-- Case 4B: sorted four-coloring with middle classes at most half, forcing `29 * n^2 < 250 * e`. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v) (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3))
  (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let K := Fin 2 ⊕ Fin 3
  let p : V → K := fun x => if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
   else .inr (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩)
  let F := fun i => univ.filter (p · = i)
  let bE := fun i j => ∑ x ∈ F i, #((F j).filter (G.Adj x))
  let Fq := fun z i => univ.filter (fun x => (p x, decide (G.Adj z x)) = i)
  let bEq := fun z i j => ∑ x ∈ Fq z i, #((Fq z j).filter (G.Adj x))
  let a := fun i => #(univ.filter (c4 · = i))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n ^ 2 < 250 * e → 8 * e ≤ n ^ 2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n ^ 2 < 50 * E R → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
  (∀ i, 8 * #(F i) < 3 * n ∧ 1000 * (∑ j, bE i j) ≤ 312 * n * #(F i)) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ z (w : K × Bool → ℚ), (∀ k, 0 ≤ w k ∧ w k ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ k, #(Fq z k) * w k →
   (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEq z i j * w i * w j) →
  a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 2 * (a 1 + a 2) ≤ n ∧ 4 * a 2 ≤ n ∧
   50 * a 0 ^ 2 + 4 * n ^ 2 < 29 * a 0 * n ∧ 1000 * a 0 < 355 * n ∧ 29 * n < 200 * a 3 →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Case 4A: sorted four-coloring with middle classes over half, forcing `11196 * n^2 < 100000 * e`. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v) (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3))
  (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let K := Fin 2 ⊕ Fin 3
  let p : V → K := fun x => if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
   else .inr (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩)
  let F := fun i => univ.filter (p · = i)
  let bE := fun i j => ∑ x ∈ F i, #((F j).filter (G.Adj x))
  let Fq := fun z i => univ.filter (fun x => (p x, decide (G.Adj z x)) = i)
  let bEq := fun z i j => ∑ x ∈ Fq z i, #((Fq z j).filter (G.Adj x))
  let a := fun i => #(univ.filter (c4 · = i))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 11196 * n ^ 2 < 100000 * e → 8 * e ≤ n ^ 2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 6250 * R.ncard < 3451 * n →
  n ^ 2 < 50 * E R → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
  (∀ i, 8 * #(F i) < 3 * n ∧ 1000 * (∑ j, bE i j) ≤ 312 * n * #(F i)) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ z (w : K × Bool → ℚ), (∀ k, 0 ≤ w k ∧ w k ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ k, #(Fq z k) * w k →
   (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEq z i j * w i * w j) →
  a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 0 < a 3 ∧ 4 * a 3 < n ∧ n < 4 * a 1 ∧ n < 8 * a 2 ∧
   n < 2 * (a 1 + a 2) ∧ 3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

section Helpers

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma col_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) = ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  have hpart : (∑ v : V, w (c v)) = ∑ i : Fin k, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) = w i :=
    fun v hv => congrArg w (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma col_quad_sum {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (w : Fin k → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, w i * w j *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : Fin k, w i * w j *
        (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        (if G.Adj u v then w (c u) * w (c v) else 0) =
        if G.Adj u v then w i * w j else 0 := fun v hv => by rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; congr 1
  dsimp [crossEdges]; push_cast; rfl

private lemma col_pair_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j : Fin k} (hij : i ≠ j)
    (hai : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (haj : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ))
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ)) *
      (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                    ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i) / a j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) haj.le
  have hr1 : r ≤ 1 := (div_le_one haj).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i then 1 else if p = j then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij]
      · by_cases hpj : p = j <;> simp [hpi, hpj, hij.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have haj' : a j ≠ 0 := haj.ne'
    rw [hCi, hCj]; dsimp [r]; field_simp [haj']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) = 2 * r * E i j := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * r * E i j
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then r * E i j else 0) + (if p1 = j then r * E j i else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + r * E p1 j) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij]
          · by_cases h2j : p2 = j <;> simp [h2i, h2j, hij.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin r (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i]
        · rw [hin 0 (by dsimp [w]; simp [h1i, h1j])]; simp [h1i, h1j]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * E i j) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt haj
  have haj' : a j ≠ 0 := haj.ne'
  have hs : 25 * (2 * r * E i j) * a j = 50 * (1 / 2 - a i) * E i j := by
    dsimp [r]; field_simp [haj']; ring
  change (n : ℚ) ^ 2 * a j < 50 * (1 / 2 - a i) * E i j
  rw [← hs]; exact hmul

private lemma col_triple_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j t : Fin k} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hat : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ))
    (hle : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) ≤ 1 / 2)
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) +
      (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) -
        (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) *
        ((crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) +
         (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = j))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ))) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i - a j) / a t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hat.le
  have hr1 : r ≤ 1 := (div_le_one hat).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i ∨ p = j then 1 else if p = t then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then (#(C p) : ℚ) else 0) +
        (if p = t then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij, hit]
      · by_cases hpj : p = j
        · subst hpj; simp [hpi, hjt]
        · by_cases hpt : p = t <;> simp [hpi, hpj, hpt, hit.symm, hjt.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hat' : a t ≠ 0 := hat.ne'
    rw [hCi, hCj, hCt]; dsimp [r]; field_simp [hat']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * (E i j + r * (E i t + E j t)) := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * (E i j + r * (E i t + E j t))
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then E i j + r * E i t else 0) +
        (if p1 = j then E j i + r * E j t else 0) +
        (if p1 = t then r * E t i + r * E t j else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + E p1 j + r * E p1 t) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * E p1 p2 else 0) +
            (if p2 = t then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij, hit]
          · by_cases h2j : p2 = j
            · subst h2j; simp [h2i, hjt]
            · by_cases h2t : p2 = t <;> simp [h2i, h2j, h2t, hit.symm, hjt.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij, hit]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin 1 (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i, hjt]
        · by_cases h1t : p1 = t
          · subst h1t; rw [hin r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]; simp [h1i, h1j]; ring
          · rw [hin 0 (by dsimp [w]; simp [h1i, h1j, h1t])]; simp [h1i, h1j, h1t]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i, hsym t i, hsym t j]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * (E i j + r * (E i t + E j t))) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt hat
  have hat' : a t ≠ 0 := hat.ne'
  have hs : 25 * (2 * (E i j + r * (E i t + E j t))) * a t =
      50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t)) := by
    dsimp [r]; field_simp [hat']; ring
  change (n : ℚ) ^ 2 * a t < 50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t))
  rw [← hs]; exact hmul

private lemma titu_three' {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hsum : 0 < x + y + z := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y + 1 / z) * (x + y + z) - 9 =
      (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    positivity
  linarith

set_option maxHeartbeats 1000000 in
private lemma sorted_four_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (h4 : G.Colorable 4) (hnot3 : ¬ G.Colorable 3) :
    ∃ c4 : G.Coloring (Fin 4),
      let a : Fin 4 → ℕ := fun i => #(Finset.univ.filter (fun v => c4 v = i))
      let n := Fintype.card V
      a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 0 < a 3 ∧
      ((2 * (a 1 + a 2) ≤ n ∧ 29 * n ^ 2 < 250 * G.edgeSet.ncard ∧
        n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * G.edgeSet.ncard) ∨
       (n < 2 * (a 1 + a 2) ∧ 11196 * n ^ 2 < 100000 * G.edgeSet.ncard ∧
        3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * G.edgeSet.ncard)) := by
  obtain ⟨c0⟩ := h4
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let sz0 : Fin 4 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let Cf : Fin 4 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 4, #(Cf i) = sz0 (ord i) := by
    intro i; dsimp [Cf, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 4, i ≤ j → #(Cf j) ≤ #(Cf i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 4 => OrderDual.toDual (sz0 t)) hij
  have hC3_pos : 0 < #(Cf 3) := by
    by_contra h0; push Not at h0
    apply hnot3
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
    · have hne3 : c v ≠ 3 := fun hv3 => by
        have hmem : v ∈ Cf 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      have := (c v).isLt; omega
    · intro u v huv heq; exact c.valid huv (Fin.ext (Fin.mk.inj heq))
  have hC_lt_half : ∀ i : Fin 4, 2 * #(Cf i) < n := fun i => by
    have hind : G.IsIndepSet (Cf i : Set V) := fun u hu v hv _ huv =>
      c.valid huv ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)
    have h := hα (Cf i : Set V) hind
    rw [Set.ncard_coe_finset] at h
    omega
  let a : Fin 4 → ℚ := fun i => (#(Cf i) : ℚ) / (n : ℚ)
  have ha_mono : a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 2 3 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le⟩
  have ha3_pos : 0 < a 3 := div_pos (by exact_mod_cast hC3_pos) hn_pos
  have ha2_pos : 0 < a 2 := lt_of_lt_of_le ha3_pos ha_mono.1
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.2.1
  have ha0_pos : 0 < a 0 := lt_of_lt_of_le ha1_pos ha_mono.2.2
  have ha_lt_half : ∀ i : Fin 4, a i < 1 / 2 := fun i => by
    dsimp [a]; rw [div_lt_iff₀ hn_pos]
    have : (2 * #(Cf i) : ℚ) < (n : ℚ) := by exact_mod_cast hC_lt_half i
    linarith
  have hcard : #(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) = n := by
    have h := col_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have : ((#(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hsum_a : a 0 + a 1 + a 2 + a 3 = 1 := by
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(Cf 0) : ℚ) + (#(Cf 1) : ℚ) + (#(Cf 2) : ℚ) + (#(Cf 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (Cf i) (Cf j) : ℚ)
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast crossEdges_comm G (Cf i) (Cf j)
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (Cf i) (Cf i) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact_mod_cast this
  have htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = (G.edgeSet.ncard : ℚ) := by
    have hq := col_quad_sum G c (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_four] at hq
    have hL : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq
    change 2 * (G.edgeSet.ncard : ℚ) =
      (E 0 0 + E 0 1 + E 0 2 + E 0 3) + (E 1 0 + E 1 1 + E 1 2 + E 1 3) +
      (E 2 0 + E 2 1 + E 2 2 + E 2 3) + (E 3 0 + E 3 1 + E 3 2 + E 3 3) at hq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_diag 3,
      hE_symm 1 0, hE_symm 2 0, hE_symm 2 1, hE_symm 3 0, hE_symm 3 1, hE_symm 3 2] at hq
    linarith
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r → (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  refine ⟨c, hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide), hC3_pos, ?_⟩
  by_cases h4B : 2 * (#(Cf 1) + #(Cf 2)) ≤ n
  · have ha12_le : a 1 + a 2 ≤ 1 / 2 := by
      dsimp [a]; rw [← add_div, div_le_iff₀ hn_pos]
      have : (2 * (#(Cf 1) + #(Cf 2)) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h4B
      linarith
    have h03 : 1 / 2 ≤ a 0 + a 3 := by linarith
    have h02 : 1 / 2 ≤ a 0 + a 2 := by linarith [ha_mono.1]
    have h01 : 1 / 2 ≤ a 0 + a 1 := by linarith [ha_mono.2.1]
    have hp01 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos h01
    have hp02 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos h02
    have hp03 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (ha_lt_half 0) ha3_pos h03
    have h123 : 1 / 2 ≤ a 1 + a 2 + a 3 := by linarith [ha_lt_half 0]
    have ht3 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (by decide) (by decide) ha3_pos ha12_le h123
    have ht2 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos (by linarith [ha_mono.1]) (by linarith)
    have ht1 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos (by linarith [ha_mono.1, ha_mono.2.1]) (by linarith)
    change (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 at hp01
    change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 at hp02
    change (n : ℚ) ^ 2 * a 3 < 50 * (1 / 2 - a 0) * E 0 3 at hp03
    change (n : ℚ) ^ 2 * a 3 < 50 * (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) at ht3
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht2
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht1
    rw [hE_symm 3 2] at ht2; rw [hE_symm 2 1, hE_symm 3 1] at ht1
    have hx0 : 0 < 1 / 2 - a 0 := by linarith [ha_lt_half 0]
    have hsum0 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * (1 / 2 - a 0) * (E 0 1 + E 0 2 + E 0 3) := by
      have h123' : a 1 + a 2 + a 3 = 1 - a 0 := by linarith
      nlinarith only [hp01, hp02, hp03, h123']
    have hsum1 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * a 0 * (E 1 2 + E 1 3 + E 2 3) := by
      have ha1_eq : a 1 = 1 - a 0 - a 2 - a 3 := by linarith
      have hL : (n : ℚ) ^ 2 * a 3 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 1 = (n : ℚ) ^ 2 * (1 - a 0) := by rw [ha1_eq]; ring
      have hR : (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          a 0 * (E 1 2 + E 1 3 + E 2 3) := by rw [ha1_eq]; ring
      linarith
    have hdiv0 := hdiv_step hx0 hsum0
    have hdiv1 := hdiv_step ha0_pos hsum1
    have hsum_all : (n : ℚ) ^ 2 * ((1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0) < 50 * (G.edgeSet.ncard : ℚ) := by
      rw [← htotE]; linarith
    have hcoeff : (29 / 5 : ℚ) ≤ (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 := by
      have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
      have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
        have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
        have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
        rw [eq_div_iff hden.ne']
        linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
      rw [hid, le_div_iff₀ hden]
      nlinarith only [sq_nonneg (58 * a 0 - 17)]
    have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
    have he29q : 29 * (n : ℚ) ^ 2 < 250 * (G.edgeSet.ncard : ℚ) := by
      nlinarith only [hsum_all, hcoeff, hn2]
    have he29 : 29 * n ^ 2 < 250 * G.edgeSet.ncard := by exact_mod_cast he29q
    have h4B_exact : n ^ 3 * (n - #(Cf 0)) < 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard := by
      have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
      have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
        have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
        have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
        rw [eq_div_iff hden.ne']
        linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
      rw [hid] at hsum_all
      have hmul := mul_lt_mul_of_pos_right hsum_all hden
      have hL : (n : ℚ) ^ 2 * ((1 - a 0) / (2 * a 0 * (1 / 2 - a 0))) * (2 * a 0 * (1 / 2 - a 0)) =
          (n : ℚ) ^ 2 * (1 - a 0) := by
        have := div_mul_cancel₀ (1 - a 0) hden.ne'
        linear_combination (n : ℚ) ^ 2 * this
      rw [hL] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul hn2
      have ha0n : a 0 * (n : ℚ) = (#(Cf 0) : ℚ) := div_mul_cancel₀ _ hn_pos.ne'
      have hL2 : (n : ℚ) ^ 2 * (1 - a 0) * (n : ℚ) ^ 2 = (n : ℚ) ^ 3 * ((n : ℚ) - (#(Cf 0) : ℚ)) := by
        linear_combination -((n : ℚ) ^ 3) * ha0n
      have hR2 : 50 * (G.edgeSet.ncard : ℚ) * (2 * a 0 * (1 / 2 - a 0)) * (n : ℚ) ^ 2 =
          50 * (#(Cf 0) : ℚ) * ((n : ℚ) - 2 * (#(Cf 0) : ℚ)) * (G.edgeSet.ncard : ℚ) := by
        linear_combination (50 * (G.edgeSet.ncard : ℚ) * ((n : ℚ) - 2 * (a 0 * (n : ℚ) + (#(Cf 0) : ℚ)))) * ha0n
      rw [hL2, hR2] at hmul2
      have hle1 : #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
      have hle2 : 2 * #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
      have hcast : ((n ^ 3 * (n - #(Cf 0)) : ℕ) : ℚ) <
          ((50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; exact hmul2
      exact_mod_cast hcast
    exact Or.inl ⟨h4B, he29, h4B_exact⟩
  · push Not at h4B
    have h4A_strict : 1 / 2 < a 1 + a 2 := by
      dsimp [a]; rw [← add_div, lt_div_iff₀ hn_pos]
      have : (n : ℚ) < 2 * ((#(Cf 1) : ℚ) + (#(Cf 2) : ℚ)) := by exact_mod_cast h4B
      linarith
    have h03 : a 0 + a 3 ≤ 1 / 2 := by linarith
    have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.2]
    have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.1]
    have ht01 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h03 (by linarith [ha_lt_half 2])
    have ht02 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h03 (by linarith [ha_lt_half 1])
    have ht10 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h13 (by linarith [ha_lt_half 2])
    have ht12 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h13 (by linarith [ha_lt_half 0])
    have ht20 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h23 (by linarith [ha_lt_half 1])
    have ht21 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h23 (by linarith [ha_lt_half 0])
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 3 1)) at ht01
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 3 2)) at ht02
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 0 + E 3 0)) at ht10
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht12
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 0 + E 3 0)) at ht20
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht21
    rw [hE_symm 3 1] at ht01; rw [hE_symm 3 2] at ht02
    rw [hE_symm 1 0, hE_symm 3 0] at ht10; rw [hE_symm 3 2] at ht12
    rw [hE_symm 2 0, hE_symm 3 0] at ht20; rw [hE_symm 2 1, hE_symm 3 1] at ht21
    let x0 : ℚ := 1 / 2 - a 0
    let x1 : ℚ := 1 / 2 - a 1
    let x2 : ℚ := 1 / 2 - a 2
    have hx0 : 0 < x0 := by dsimp [x0]; linarith [ha_lt_half 0]
    have hx1 : 0 < x1 := by dsimp [x1]; linarith [ha_lt_half 1]
    have hx2 : 0 < x2 := by dsimp [x2]; linarith [ha_lt_half 2]
    have hp01_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos (by linarith [ha_mono.1, ha_mono.2.2]))
    have hp01_2 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 0 by decide) (ha_lt_half 1) ha0_pos (by linarith [ha_mono.1, ha_mono.2.2]))
    have hp02_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos (by linarith [ha_mono.2.1]))
    have hp02_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 0 by decide) (ha_lt_half 2) ha0_pos (by linarith [ha_mono.2.1]))
    have hp12_1 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (ha_lt_half 1) ha2_pos h4A_strict.le)
    have hp12_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 1 by decide) (ha_lt_half 2) ha1_pos (by linarith))
    change (n : ℚ) ^ 2 * (a 1 / x0) < 50 * E 0 1 at hp01_1
    change (n : ℚ) ^ 2 * (a 0 / x1) < 50 * E 1 0 at hp01_2
    change (n : ℚ) ^ 2 * (a 2 / x0) < 50 * E 0 2 at hp02_1
    change (n : ℚ) ^ 2 * (a 0 / x2) < 50 * E 2 0 at hp02_2
    change (n : ℚ) ^ 2 * (a 2 / x1) < 50 * E 1 2 at hp12_1
    change (n : ℚ) ^ 2 * (a 1 / x2) < 50 * E 2 1 at hp12_2
    rw [hE_symm 1 0] at hp01_2; rw [hE_symm 2 0] at hp02_2; rw [hE_symm 2 1] at hp12_2
    have ha0_eq : a 0 = 1 - a 1 - a 2 - a 3 := by linarith
    have htri_sum : (n : ℚ) ^ 2 * (2 * (a 0 + a 1 + a 2)) <
        50 * ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) := by
      have hL : (n : ℚ) ^ 2 * a 1 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 +
          (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 + (n : ℚ) ^ 2 * a 1 =
          (n : ℚ) ^ 2 * (2 * (a 0 + a 1 + a 2)) := by ring
      have hR : (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 1 3)) +
          (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 2 3)) +
          (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 0 1 + E 0 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 0 2 + E 0 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          (1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2 := by rw [ha0_eq]; ring
      linarith
    have hp01 : (n : ℚ) ^ 2 * ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2) < 50 * ((a 0 + a 1) * E 0 1) := by
      have hp : 0 < a 0 + a 1 := by linarith
      nlinarith only [hp01_1, hp01_2, hp]
    have hp02 : (n : ℚ) ^ 2 * ((a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2) < 50 * ((a 0 + a 2) * E 0 2) := by
      have hp : 0 < a 0 + a 2 := by linarith
      nlinarith only [hp02_1, hp02_2, hp]
    have hp12 : (n : ℚ) ^ 2 * ((a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2) < 50 * ((a 1 + a 2) * E 1 2) := by
      have hp : 0 < a 1 + a 2 := by linarith
      nlinarith only [hp12_1, hp12_2, hp]
    let s : ℚ := a 0 + a 1 + a 2
    have hs_eq : s = 1 - a 3 := by dsimp [s]; linarith
    have hcomb : (n : ℚ) ^ 2 * (2 * s +
        ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
         (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
         (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2)) <
        50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
      have hR : ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) +
          (a 0 + a 1) * E 0 1 + (a 0 + a 2) * E 0 2 + (a 1 + a 2) * E 1 2 =
          (1 - 2 * a 3) * (E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3) := by rw [ha0_eq]; ring
      rw [← htotE, mul_assoc (50 : ℚ), ← hR]
      dsimp only [s]
      linarith only [htri_sum, hp01, hp02, hp12]
    have hN0 : (s ^ 2 - a 0 ^ 2) / 4 ≤ ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 1 - a 2)]
    have hN1 : (s ^ 2 - a 1 ^ 2) / 4 ≤ ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 2)]
    have hN2 : (s ^ 2 - a 2 ^ 2) / 4 ≤ ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 1)]
    have hSp_ge : ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 ≤
        (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
        (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
        (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
      have h0 := div_le_div_of_nonneg_right hN0 hx0.le
      have h1 := div_le_div_of_nonneg_right hN1 hx1.le
      have h2 := div_le_div_of_nonneg_right hN2 hx2.le
      have hid : ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 / x0 +
          ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 / x1 +
          ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 / x2 =
          (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
          (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
          (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
        field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
      have hdiv4 : ∀ u v : ℚ, u / 4 / v = (u / v) / 4 := fun _ _ => by ring
      rw [hdiv4] at h0 h1 h2; linarith
    have hdecomp : ∀ t x : ℚ, x = 1 / 2 - t → 0 < x → (s ^ 2 - t ^ 2) / x = (t + 1 / 2) + (s ^ 2 - 1 / 4) / x := by
      intro t x hxt hx; rw [div_eq_iff hx.ne', add_mul, div_mul_cancel₀ _ hx.ne', hxt]; ring
    have hSp_eq : 2 * s + ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 =
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
      rw [hdecomp (a 0) x0 rfl hx0, hdecomp (a 1) x1 rfl hx1, hdecomp (a 2) x2 rfl hx2, hs_eq]
      have h0eq : a 0 = 1 - a 3 - a 1 - a 2 := by linarith
      rw [h0eq]; simp only [div_eq_mul_inv]; ring
    have hinv_lt : (n : ℚ) ^ 2 * ((9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 *
        (1 / x0 + 1 / x1 + 1 / x2)) < 50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
      have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      rw [← hSp_eq]; nlinarith only [hcomb, hSp_ge, hn2]
    have hxs : x0 + x1 + x2 = 1 / 2 + a 3 := by dsimp [x0, x1, x2]; linarith
    have hxsum_pos : 0 < 1 / 2 + a 3 := by linarith
    have hs2_nn : 0 ≤ (1 - a 3) ^ 2 - 1 / 4 := by nlinarith only [ha_lt_half 3]
    have htitu := titu_three' hx0 hx1 hx2
    rw [hxs] at htitu
    have hmain_lt : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) <
        50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
      have hstep1 : 3 * (1 - a 3) / (1 / 2 + a 3) =
          (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (9 / (1 / 2 + a 3)) := by
        have h1 : (9 / (1 / 2 + a 3) : ℚ) * (1 / 2 + a 3) = 9 := div_mul_cancel₀ 9 hxsum_pos.ne'
        rw [div_eq_iff hxsum_pos.ne']
        linear_combination -(((1 - a 3) ^ 2 - 1 / 4) / 4) * h1
      have h1 : 3 * (1 - a 3) / (1 / 2 + a 3) ≤
          (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
        rw [hstep1]; nlinarith only [htitu, hs2_nn]
      have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      nlinarith only [hinv_lt, h1, hn2]
    have he11196 : 11196 * n ^ 2 < 100000 * G.edgeSet.ncard := by
      have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
      have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
          (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
        have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
          div_mul_cancel₀ _ hxsum_pos.ne'
        linear_combination (n : ℚ) ^ 2 * h1
      rw [hcancel] at hmul
      have hpoly : (2799 / 500 : ℚ) * (1 / 2 + a 3) * (1 - 2 * a 3) < 3 * (1 - a 3) := by
        nlinarith only [sq_nonneg (5598 * a 3 - 750)]
      have he_nn : (0 : ℚ) ≤ (G.edgeSet.ncard : ℚ) := Nat.cast_nonneg _
      have h1m : 0 < 1 - a 3 := by linarith [ha_lt_half 3]
      have hq : (11196 : ℚ) * (n : ℚ) ^ 2 < 100000 * (G.edgeSet.ncard : ℚ) := by
        have h1 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
            (50 * (G.edgeSet.ncard : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) := by linarith
        have h2 : (50 * (G.edgeSet.ncard : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) ≤
            (50 * (G.edgeSet.ncard : ℚ)) * (3 * (1 - a 3) / (2799 / 500)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        have h3 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
            (50 * (G.edgeSet.ncard : ℚ) / (2799 / 500)) * (3 * (1 - a 3)) := by linarith
        have h4 := lt_of_mul_lt_mul_right h3 (by linarith)
        linarith
      have hcast : ((11196 * n ^ 2 : ℕ) : ℚ) < ((100000 * G.edgeSet.ncard : ℕ) : ℚ) := by
        push_cast; exact hq
      exact_mod_cast hcast
    have h4A_exact : 3 * n ^ 3 * (n - #(Cf 3)) <
        25 * (n - 2 * #(Cf 3)) * (n + 2 * #(Cf 3)) * G.edgeSet.ncard := by
      have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
      have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
          (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
        have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
          div_mul_cancel₀ _ hxsum_pos.ne'
        linear_combination (n : ℚ) ^ 2 * h1
      rw [hcancel] at hmul
      have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
      have hmul2 := mul_lt_mul_of_pos_right hmul hn2
      have ha3n : a 3 * (n : ℚ) = (#(Cf 3) : ℚ) := div_mul_cancel₀ _ hn_pos.ne'
      have hL2 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) * (n : ℚ) ^ 2 =
          3 * (n : ℚ) ^ 3 * ((n : ℚ) - (#(Cf 3) : ℚ)) := by
        linear_combination -(3 * (n : ℚ) ^ 3) * ha3n
      have hR2 : 50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) * (1 / 2 + a 3) * (n : ℚ) ^ 2 =
          25 * ((n : ℚ) - 2 * (#(Cf 3) : ℚ)) * ((n : ℚ) + 2 * (#(Cf 3) : ℚ)) * (G.edgeSet.ncard : ℚ) := by
        linear_combination (-100 * (G.edgeSet.ncard : ℚ) * (a 3 * (n : ℚ) + (#(Cf 3) : ℚ))) * ha3n
      rw [hL2, hR2] at hmul2
      have hle1 : #(Cf 3) ≤ n := by have := hC_lt_half 3; omega
      have hle2 : 2 * #(Cf 3) ≤ n := by have := hC_lt_half 3; omega
      have hcast : ((3 * n ^ 3 * (n - #(Cf 3)) : ℕ) : ℚ) <
          ((25 * (n - 2 * #(Cf 3)) * (n + 2 * #(Cf 3)) * G.edgeSet.ncard : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; exact hmul2
      exact_mod_cast hcast
    exact Or.inr ⟨h4B, he11196, h4A_exact⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro hH1 hH2 V _ _ G _ u v c n e N d E R K p F bE q Fq bEq
    hTF hn h4 hnot3 _he9 he8 hD hmom hα hdeg hmin hsum
    huv hduv h41 h4e hmax hsumR hR2 hER50 _hR59 hER47 hRnb hF hfull hrefine
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV =>
    Nat.lt_of_not_ge fun h => hno ⟨V', hV, h⟩
  have hn_pos : 0 < Fintype.card V := by omega
  obtain ⟨c4, h32, h21, h10, hC3_pos, hcases⟩ :=
    sorted_four_coloring G hn_pos hH hα h4 hnot3
  let a : Fin 4 → ℕ := fun i => #(Finset.univ.filter (fun v => c4 v = i))
  change a 3 ≤ a 2 at h32
  change a 2 ≤ a 1 at h21
  change a 1 ≤ a 0 at h10
  change 0 < a 3 at hC3_pos
  have ha_sum : a 0 + a 1 + a 2 + a 3 = n := by
    have h := col_sum_weight (fun x => c4 x) (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have hq : ((a 0 + a 1 + a 2 + a 3 : ℕ) : ℚ) = (n : ℚ) := by
      push_cast; dsimp [a]; linarith
    exact_mod_cast hq
  have ha_indep (i : Fin 4) : 8 * a i < 3 * n := by
    let Ci : Finset V := Finset.univ.filter (fun x => c4 x = i)
    have hind : G.IsIndepSet (Ci : Set V) := fun x hx y hy _ hxy =>
      c4.valid hxy ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)
    have h := hα (Ci : Set V) hind
    rw [Set.ncard_coe_finset] at h
    exact h
  have hsum_max (x y : V) (hxy : G.Adj x y) :
      2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v := ⟨hsum x y hxy, hmax x y hxy⟩
  rcases hcases with ⟨h4B, he29, h4B_exact⟩ | ⟨h4A, he11196, h4A_exact⟩
  · change 2 * (a 1 + a 2) ≤ n at h4B
    change n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e at h4B_exact
    have hC0_quad : 50 * a 0 ^ 2 + 4 * n ^ 2 < 29 * a 0 * n := by
      have hc0_lt : 2 * a 0 < n := by have := ha_indep 0; omega
      have h1 : 8 * n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * n ^ 2 := by
        calc 8 * n ^ 3 * (n - a 0) = 8 * (n ^ 3 * (n - a 0)) := by ring
          _ < 8 * (50 * a 0 * (n - 2 * a 0) * e) := Nat.mul_lt_mul_of_pos_left h4B_exact (by decide)
          _ = 50 * a 0 * (n - 2 * a 0) * (8 * e) := by ring
          _ ≤ 50 * a 0 * (n - 2 * a 0) * n ^ 2 := Nat.mul_le_mul_left _ he8
      have h2 : n ^ 2 * (8 * n * (n - a 0)) < n ^ 2 * (50 * a 0 * (n - 2 * a 0)) := by
        calc n ^ 2 * (8 * n * (n - a 0)) = 8 * n ^ 3 * (n - a 0) := by ring
          _ < 50 * a 0 * (n - 2 * a 0) * n ^ 2 := h1
          _ = n ^ 2 * (50 * a 0 * (n - 2 * a 0)) := by ring
      have h3 := Nat.lt_of_mul_lt_mul_left h2
      zify [show a 0 ≤ n by omega, show 2 * a 0 ≤ n by omega] at h3
      have hid : 8 * (n : ℤ) * ((n : ℤ) - (a 0 : ℤ)) - 50 * (a 0 : ℤ) * ((n : ℤ) - 2 * (a 0 : ℤ)) =
          2 * (50 * (a 0 : ℤ) ^ 2 + 4 * (n : ℤ) ^ 2 - 29 * (a 0 : ℤ) * (n : ℤ)) := by ring
      have h4z : 50 * (a 0 : ℤ) ^ 2 + 4 * (n : ℤ) ^ 2 < 29 * (a 0 : ℤ) * (n : ℤ) := by linarith
      exact_mod_cast h4z
    have hC0_355 : 1000 * a 0 < 355 * n := by
      by_contra hge; push Not at hge
      have hge_z : (355 : ℤ) * (n : ℤ) ≤ 1000 * (a 0 : ℤ) := by exact_mod_cast hge
      have hq_z : 50 * (a 0 : ℤ) ^ 2 + 4 * (n : ℤ) ^ 2 < 29 * (a 0 : ℤ) * (n : ℤ) := by exact_mod_cast hC0_quad
      have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
      have hprod_nn : (0 : ℤ) ≤ (1000 * (a 0 : ℤ) - 355 * (n : ℤ)) * (1000 * (a 0 : ℤ) - 225 * (n : ℤ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hprod_nn, hq_z, hn_z]
    have hC3_29 : 29 * n < 200 * a 3 := by omega
    have hC2_4 : 4 * a 2 ≤ n := by omega
    have hduv_58 : 58 * n < 125 * (d u + d v) := by
      have h1 : 29 * n ^ 2 < 250 * e := he29
      have h2 : 4 * 29 * n ^ 2 < 250 * (n * (d u + d v)) := by nlinarith
      nlinarith
    have hR_67 : 125 * R.ncard < 67 * n := by omega
    exact hno (hH1 V G u v c c4 hTF hn hnot3 he29 he8 hD hmom hα hdeg hmin hsum_max
      huv hduv h41 h4e hsumR hR2 hR_67 hER50 hER47 hRnb hF hfull hrefine
      ⟨h32, h21, h10, h4B, hC2_4, hC0_quad, hC0_355, hC3_29⟩)
  · change n < 2 * (a 1 + a 2) at h4A
    change 3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e at h4A_exact
    have hC3_4 : 4 * a 3 < n := by omega
    have hC1_4 : n < 4 * a 1 := by omega
    have hC2_8 : n < 8 * a 2 := by
      have := ha_indep 1
      omega
    have hduv_lo : 11196 * n < 25000 * (d u + d v) := by nlinarith
    have hR_3451 : 6250 * R.ncard < 3451 * n := by omega
    exact hno (hH2 V G u v c c4 hTF hn hnot3 he11196 he8 hD hmom hα hdeg hmin hsum_max
      huv hduv h41 h4e hsumR hR2 hR_3451 hER50 hER47 hRnb hF hfull hrefine
      ⟨h32, h21, h10, hC3_pos, hC3_4, hC1_4, hC2_8, h4A, h4A_exact⟩)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
