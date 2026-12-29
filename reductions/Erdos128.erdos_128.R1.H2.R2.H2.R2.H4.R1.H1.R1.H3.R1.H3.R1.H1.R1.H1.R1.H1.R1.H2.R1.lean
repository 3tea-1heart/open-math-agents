import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Erdős 128: sorted 4-coloring, `5 * d u > n` strengthening, and Case 4B / 4A split

Refines `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2`
by sorting the 4-coloring `q` (`a 3 ≤ a 2 ≤ a 1 ≤ a 0`), proving global sharpenings
(`11196 * n ^ 2 < 100000 * e`, `6250 * R.ncard < 3451 * n`, `n < 5 * d u`), and splitting along
`2 * (a 1 + a 2) ≤ n`:
- `H1`: Case 4B (`2 * (a 1 + a 2) ≤ n`) with `29 * n ^ 2 < 250 * e`, `125 * R.ncard < 67 * n`,
  `1000 * a 0 < 355 * n`, `29 * n < 200 * a 3`, and pair cuts from color `0`.
- `H2`: Case 4A (`n < 2 * (a 1 + a 2)`) where every vertex satisfies `d z + a (q z) < n / 2`.
- `H3`: Case 4A with a witness `z` satisfying `n / 2 ≤ d z + a (q z)` and the corresponding
  two-block cut between `N z` and `C (q z)`.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun i => Finset.univ.filter (fun x => q x = i)
    let a := fun i => (C i).card
    let Fs := fun z i => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
    let bEs := fun z i j => ∑ x ∈ Fs z i, ((Fs z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → n < 5 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x, G.Adj u x ↔ q x = q v) → (∀ x, G.Adj v x → q x = q u) →
    (∀ i, i ≠ q v → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    n ^ 2 < 75 * bEs v (q v, false) (q u, true) →
    a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
    29 * n ^ 2 < 250 * e → 125 * R.ncard < 67 * n → 2 * (a 1 + a 2) ≤ n →
    1000 * a 0 < 355 * n → 29 * n < 200 * a 3 →
    (∀ i : Fin 4, i ≠ 0 → n ≤ 2 * (a 0 + a i) →
      n ^ 2 < 50 * ∑ x ∈ C 0, ((C i).filter (G.Adj x)).card) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun i => Finset.univ.filter (fun x => q x = i)
    let a := fun i => (C i).card
    let Fs := fun z i => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
    let bEs := fun z i j => ∑ x ∈ Fs z i, ((Fs z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → n < 5 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x, G.Adj u x ↔ q x = q v) → (∀ x, G.Adj v x → q x = q u) →
    (∀ i, i ≠ q v → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    n ^ 2 < 75 * bEs v (q v, false) (q u, true) →
    a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
    11196 * n ^ 2 < 100000 * e → 6250 * R.ncard < 3451 * n → n < 2 * (a 1 + a 2) →
    (∀ z, d z + a (q z) < n / 2) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun i => Finset.univ.filter (fun x => q x = i)
    let a := fun i => (C i).card
    let Fs := fun z i => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
    let bEs := fun z i j => ∑ x ∈ Fs z i, ((Fs z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → n < 5 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x, G.Adj u x ↔ q x = q v) → (∀ x, G.Adj v x → q x = q u) →
    (∀ i, i ≠ q v → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    n ^ 2 < 75 * bEs v (q v, false) (q u, true) →
    a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
    11196 * n ^ 2 < 100000 * e → 6250 * R.ncard < 3451 * n → n < 2 * (a 1 + a 2) →
    (∃ z, n / 2 ≤ d z + a (q z) ∧
      n ^ 2 * a (q z) < 50 * (n / 2 - d z) *
        ∑ x ∈ Finset.univ.filter (G.Adj z), ((C (q z)).filter (G.Adj x)).card) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

section Helpers

open Finset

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

private lemma crossEdges_col_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → Fin 4) (A : Finset V) :
    ∑ j : Fin 4, crossEdges G A (Finset.univ.filter (fun x => q x = j)) =
      ∑ x ∈ A, (G.neighborSet x).ncard := by
  dsimp only [crossEdges]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => q y) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]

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
      intro p; dsimp [w]; by_cases hi : p = i
      · subst hi; simp [hij]
      · by_cases hj : p = j <;> simp [hi, hj, hij.symm, mul_comm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have haj' : a j ≠ 0 := haj.ne'
    have hrj : r * a j = 1 / 2 - a i := div_mul_cancel₀ _ haj'
    rw [hCi, hCj]; nlinarith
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
      intro p; dsimp [w]; by_cases hi : p = i
      · subst hi; simp [hij, hit]
      · by_cases hj : p = j
        · subst hj; simp [hi, hjt]
        · by_cases ht : p = t <;> simp [hi, hj, ht, hit.symm, hjt.symm, mul_comm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hat' : a t ≠ 0 := hat.ne'
    have hrt : r * a t = 1 / 2 - a i - a j := div_mul_cancel₀ _ hat'
    rw [hCi, hCj, hCt]; nlinarith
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
        (if p1 = t then r * (E t i + E t j) else 0) := by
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
          · subst h1t; rw [hin r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]; simp [h1i, h1j]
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

private lemma two_block_cut_q {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → Fin 4)
    (hTF : G.CliqueFree 3) (hn : 12 ≤ Fintype.card V)
    (hdeg : ∀ x, 1000 * (G.neighborSet x).ncard < 312 * Fintype.card V)
    (hq : ∀ x y, G.Adj x y → q x ≠ q y)
    (z : V)
    (hzsplit : ∀ w : Fin 4 × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤
        ∑ i, (#(Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)) : ℚ) * w i →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ i, ∑ j,
        (∑ x ∈ Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i),
          ((Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = j)).filter (G.Adj x)).card : ℚ) *
          w i * w j)
    (hle : Fintype.card V / 2 ≤
      (G.neighborSet z).ncard + #(Finset.univ.filter (fun x => q x = q z))) :
    Fintype.card V ^ 2 * #(Finset.univ.filter (fun x => q x = q z)) <
      50 * (Fintype.card V / 2 - (G.neighborSet z).ncard) *
        ∑ x ∈ Finset.univ.filter (G.Adj z),
          ((Finset.univ.filter (fun y => q y = q z)).filter (G.Adj x)).card := by
  set n := Fintype.card V
  let Nz := Finset.univ.filter (G.Adj z)
  let Cz := Finset.univ.filter (fun x => q x = q z)
  let Fs := fun i : Fin 4 × Bool => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
  let bEs := fun i j : Fin 4 × Bool => ∑ x ∈ Fs i, ((Fs j).filter (G.Adj x)).card
  have hdz_eq : (G.neighborSet z).ncard = #Nz := ncard_neighborSet_eq_card_filter G z
  have hdz_lt : (G.neighborSet z).ncard < n / 2 := by
    have h12 : 12 ≤ n := hn
    have hdz_312 : 1000 * (G.neighborSet z).ncard < 312 * n := hdeg z
    omega
  have hCz_pos : 0 < #Cz := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hCz_qpos : (0 : ℚ) < (#Cz : ℚ) := by exact_mod_cast hCz_pos
  have hrem_le : n / 2 - (G.neighborSet z).ncard ≤ #Cz := by change n / 2 ≤ (G.neighborSet z).ncard + #Cz at hle; omega
  let t : ℚ := ((n / 2 - (G.neighborSet z).ncard : ℕ) : ℚ) / (#Cz : ℚ)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hCz_qpos.le
  have ht1 : t ≤ 1 := (div_le_one hCz_qpos).mpr (by exact_mod_cast hrem_le)
  let w : Fin 4 × Bool → ℚ := fun k => if k.2 then 1 else if k.1 = q z then t else 0
  have hwbox : ∀ k, 0 ≤ w k ∧ w k ≤ 1 := fun k => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hFs_qz : Fs (q z, false) = Cz := by
    ext x; simp only [Fs, Cz, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, _⟩; exact hx
    · intro hx; exact ⟨hx, decide_eq_false (fun hadj => hq z x hadj hx.symm)⟩
  have hsum_true : (∑ i : Fin 4, #(Fs (i, true))) = #Nz := by
    have hp : #Nz = ∑ i : Fin 4, #(Nz.filter (fun x => q x = i)) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [Nz]
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
        exact hij ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext x
    simp only [Fs, Nz, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      decide_eq_true_eq, and_comm]
  have hwmass : ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (#(Fs i) : ℚ) * w i := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c : Fin 4,
        (∑ b : Bool, (#(Fs (c, b)) : ℚ) * w (c, b)) =
        (#(Fs (c, true)) : ℚ) + (if c = q z then (#Cz : ℚ) * t else 0) := by
      intro c
      rw [Fintype.sum_bool]
      dsimp [w]
      by_cases hc : c = q z
      · subst hc; simp [hFs_qz, add_comm]
      · simp [hc]
    simp_rw [hinner, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_q : (∑ c : Fin 4, (#(Fs (c, true)) : ℚ)) = (#Nz : ℚ) := by
      exact_mod_cast hsum_true
    rw [hsum_q, ← hdz_eq]
    have hct : (#Cz : ℚ) * t = ((n / 2 - (G.neighborSet z).ncard : ℕ) : ℚ) :=
      mul_div_cancel₀ _ hCz_qpos.ne'
    rw [hct]
    have hnat_eq : (G.neighborSet z).ncard + (n / 2 - (G.neighborSet z).ncard) = n / 2 := by omega
    have hq_eq : ((G.neighborSet z).ncard : ℚ) + ((n / 2 - (G.neighborSet z).ncard : ℕ) : ℚ) =
        ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hnat_eq
    linarith
  have hcut := hzsplit w hwbox hwmass
  have hb_tt : ∀ i1 i2 : Fin 4, bEs (i1, true) (i2, true) = 0 := fun i1 i2 => by
    dsimp [bEs]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hadj
    have hzx : G.Adj z x := decide_eq_true_iff.mp (congrArg Prod.snd (Finset.mem_filter.mp hx).2)
    have hzy : G.Adj z y := decide_eq_true_iff.mp (congrArg Prod.snd (Finset.mem_filter.mp hy).2)
    exact not_adj_of_cliqueFree_three hTF hzx hadj hzy
  have hb_ff : bEs (q z, false) (q z, false) = 0 := by
    dsimp [bEs]; rw [hFs_qz]
    exact crossEdges_indep_self G fun x hx y hy hadj =>
      hq x y hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hb_tf_sum : (∑ i : Fin 4, bEs (i, true) (q z, false)) = crossEdges G Nz Cz := by
    dsimp only [bEs, crossEdges]
    rw [hFs_qz]
    have hp : Nz = Finset.biUnion Finset.univ (fun i : Fin 4 => Fs (i, true)) := by
      ext x; simp only [Nz, Fs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · intro hx; exact ⟨q x, rfl, hx⟩
      · rintro ⟨_, _, hx⟩; exact hx
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) (fun i => Fs (i, true)) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
      have h1 := congrArg Prod.fst (Finset.mem_filter.mp hx1).2
      have h2 := congrArg Prod.fst (Finset.mem_filter.mp hx2).2
      exact hij (h1.symm.trans h2)
    conv_rhs => rw [hp, Finset.sum_biUnion hdisj]
  have hb_ft_sum : (∑ j : Fin 4, bEs (q z, false) (j, true)) = crossEdges G Cz Nz := by
    dsimp only [bEs, crossEdges]
    rw [hFs_qz]
    have hp : ∀ x ∈ Cz, #(Nz.filter (G.Adj x)) = ∑ j : Fin 4, #((Fs (j, true)).filter (G.Adj x)) := by
      intro x _
      rw [← Finset.card_biUnion]
      · congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Fs, Nz,
          Prod.mk.injEq, decide_eq_true_eq]
        constructor
        · rintro ⟨hy, hadj⟩; exact ⟨q y, ⟨rfl, hy⟩, hadj⟩
        · rintro ⟨_, ⟨_, hy⟩, hadj⟩; exact ⟨hy, hadj⟩
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro y hy1 hy2
        have h1 := congrArg Prod.fst (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2
        have h2 := congrArg Prod.fst (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2
        exact hij (h1.symm.trans h2)
    calc
      (∑ j : Fin 4, ∑ x ∈ Cz, #((Fs (j, true)).filter (G.Adj x)))
        = ∑ x ∈ Cz, ∑ j : Fin 4, #((Fs (j, true)).filter (G.Adj x)) := Finset.sum_comm
      _ = ∑ x ∈ Cz, #(Nz.filter (G.Adj x)) := Finset.sum_congr rfl fun x hx => (hp x hx).symm
  have hedge_sum : (∑ i, ∑ j, (bEs i j : ℚ) * w i * w j) =
      2 * t * (crossEdges G Nz Cz : ℚ) := by
    rw [Fintype.sum_prod_type]
    have hsplit_i : ∀ c1 : Fin 4,
        (∑ b1 : Bool, ∑ j : Fin 4 × Bool, (bEs (c1, b1) j : ℚ) * w (c1, b1) * w j) =
        (∑ j : Fin 4 × Bool, (bEs (c1, true) j : ℚ) * w (c1, true) * w j) +
        (∑ j : Fin 4 × Bool, (bEs (c1, false) j : ℚ) * w (c1, false) * w j) := by
      intro c1; rw [Fintype.sum_bool, add_comm]
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    have hT1 : (∑ c1 : Fin 4, ∑ j : Fin 4 × Bool, (bEs (c1, true) j : ℚ) * w (c1, true) * w j) =
        t * (crossEdges G Nz Cz : ℚ) := by
      have hi : ∀ c1 : Fin 4,
          (∑ j : Fin 4 × Bool, (bEs (c1, true) j : ℚ) * w (c1, true) * w j) =
          (bEs (c1, true) (q z, false) : ℚ) * t := by
        intro c1
        rw [Fintype.sum_prod_type]
        have hjb : ∀ c2 : Fin 4,
            (∑ b2 : Bool, (bEs (c1, true) (c2, b2) : ℚ) * w (c1, true) * w (c2, b2)) =
            (if c2 = q z then (bEs (c1, true) (q z, false) : ℚ) * t else 0) := by
          intro c2; rw [Fintype.sum_bool]
          have h0 := hb_tt c1 c2
          dsimp [w]
          by_cases hc2 : c2 = q z
          · subst hc2; simp [h0]
          · simp [h0, hc2]
        simp_rw [hjb]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hi, ← Finset.sum_mul]
      have hcast : (∑ c1 : Fin 4, (bEs (c1, true) (q z, false) : ℚ)) = (crossEdges G Nz Cz : ℚ) := by
        exact_mod_cast hb_tf_sum
      rw [hcast, mul_comm]
    have hT2 : (∑ c1 : Fin 4, ∑ j : Fin 4 × Bool, (bEs (c1, false) j : ℚ) * w (c1, false) * w j) =
        t * (crossEdges G Nz Cz : ℚ) := by
      have hi : ∀ c1 : Fin 4,
          (∑ j : Fin 4 × Bool, (bEs (c1, false) j : ℚ) * w (c1, false) * w j) =
          if c1 = q z then ∑ c2 : Fin 4, (bEs (q z, false) (c2, true) : ℚ) * t else 0 := by
        intro c1
        by_cases hc1 : c1 = q z
        · subst hc1; simp only [↓reduceIte]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c2 _ => ?_
          rw [Fintype.sum_bool]
          dsimp [w]
          by_cases hc2 : c2 = q z
          · subst hc2; simp [hb_ff]
          · simp [hc2]
        · simp only [hc1, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hw0 : w (c1, false) = 0 := by dsimp [w]; simp [hc1]
          rw [hw0, mul_zero, zero_mul]
      simp_rw [hi]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
      have hcast : (∑ c2 : Fin 4, (bEs (q z, false) (c2, true) : ℚ)) = (crossEdges G Cz Nz : ℚ) := by
        exact_mod_cast hb_ft_sum
      rw [hcast, crossEdges_comm G Cz Nz, mul_comm]
    rw [hT1, hT2]; ring
  have hlt : (n : ℚ) ^ 2 < 25 * (2 * t * (crossEdges G Nz Cz : ℚ)) := by
    have hcut' : (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, (bEs i j : ℚ) * w i * w j := by
      dsimp only [bEs, Fs]; push_cast; exact hcut
    rw [hedge_sum] at hcut'; exact hcut'
  have hmul := mul_lt_mul_of_pos_right hlt hCz_qpos
  have hhs : 25 * (2 * t * (crossEdges G Nz Cz : ℚ)) * (#Cz : ℚ) =
      50 * ((n / 2 - (G.neighborSet z).ncard : ℕ) : ℚ) * (crossEdges G Nz Cz : ℚ) := by
    dsimp [t]; field_simp [hCz_qpos.ne']; ring
  rw [hhs] at hmul
  exact_mod_cast hmul

private lemma poly_expr1 (c : ℚ) :
    50 * (1 / 2 - c) * (312 / 1000 * c - 2775808 / 100000000) < 1 - c := by
  have hsq : 0 ≤ (c - (26531 / 81250 : ℚ)) ^ 2 := sq_nonneg _
  have hid : 50 * (1 / 2 - c) * (312 / 1000 * c - 2775808 / 100000000) - (1 - c) =
      -(78 / 5 : ℚ) * (c - (26531 / 81250 : ℚ)) ^ 2 - (38843117 / 1269531250 : ℚ) := by ring
  linarith

private lemma poly_4B_iQ1 {c0 c1 : ℚ}
    (hc1 : 264 / 1000 ≤ c1) (h10 : c1 ≤ c0) (hc0 : c0 ≤ 355 / 1000) :
    (1 / 2 - c0) * (50 * (1 / 2 - c0) * (312 / 1000 * c1 - 29568 / 1000000) +
      50 * (c0 - c1) * (1 / 8) - 1 + c1) < (c0 - c1) * (1 - c0 - c1) := by
  let u0 : ℚ := c0 - c1
  let u1 : ℚ := c1 - 264 / 1000
  let u2 : ℚ := 355 / 1000 - c0
  have hu0 : 0 ≤ u0 := sub_nonneg.mpr h10
  have hu1 : 0 ≤ u1 := sub_nonneg.mpr hc1
  have hu2 : 0 ≤ u2 := sub_nonneg.mpr hc0
  have hsum : u0 + u1 + u2 = 91 / 1000 := by dsimp [u0, u1, u2]; ring
  have hs1 : (1000 / 91 : ℚ) * (u0 + u1 + u2) = 1 := by rw [hsum]; norm_num
  let rem : ℚ :=
    (2416250 / 753571 : ℚ) * u0 ^ 3 +
    (3723410 / 753571 : ℚ) * u0 ^ 2 * u1 +
    (8877650 / 753571 : ℚ) * u0 ^ 2 * u2 +
    (8479070 / 753571 : ℚ) * u0 * u1 ^ 2 +
    (16716626 / 753571 : ℚ) * u0 * u1 * u2 +
    (32119960 / 753571 : ℚ) * u0 * u2 ^ 2 +
    (7171910 / 753571 : ℚ) * u1 ^ 3 +
    (16119976 / 753571 : ℚ) * u1 ^ 2 * u2 +
    (114254592 / 3767855 : ℚ) * u1 * u2 ^ 2 +
    (25658560 / 753571 : ℚ) * u2 ^ 3
  have hpos : 0 ≤ rem := by positivity
  have hid : (1 / 2 - c0) * (50 * (1 / 2 - c0) * (312 / 1000 * c1 - 29568 / 1000000) +
      50 * (c0 - c1) * (1 / 8) - 1 + c1) - (c0 - c1) * (1 - c0 - c1) + (1 / 1000 : ℚ) = -rem := by
    have hc1e : c1 = 264 / 1000 * ((1000 / 91 : ℚ) * (u0 + u1 + u2)) + u1 := by
      rw [hs1]; dsimp [u1]; ring
    have hc0e : c0 = (264 / 1000 * ((1000 / 91 : ℚ) * (u0 + u1 + u2)) + u1) + u0 := by
      rw [hs1]; dsimp [u0, u1]; ring
    calc
      (1 / 2 - c0) * (50 * (1 / 2 - c0) * (312 / 1000 * c1 - 29568 / 1000000) +
          50 * (c0 - c1) * (1 / 8) - 1 + c1) - (c0 - c1) * (1 - c0 - c1) + (1 / 1000 : ℚ)
        = (1 / 2 * ((1000 / 91 : ℚ) * (u0 + u1 + u2)) - c0) *
            (50 * (1 / 2 * ((1000 / 91 : ℚ) * (u0 + u1 + u2)) - c0) *
              (312 / 1000 * c1 - 29568 / 1000000 * ((1000 / 91 : ℚ) * (u0 + u1 + u2))) +
              50 * (c0 - c1) * ((1000 / 91 : ℚ) * (u0 + u1 + u2)) * (1 / 8) -
              ((1000 / 91 : ℚ) * (u0 + u1 + u2)) ^ 2 + c1 * ((1000 / 91 : ℚ) * (u0 + u1 + u2))) -
            (c0 - c1) * (((1000 / 91 : ℚ) * (u0 + u1 + u2)) - c0 - c1) *
              ((1000 / 91 : ℚ) * (u0 + u1 + u2)) +
            (1 / 1000 : ℚ) * ((1000 / 91 : ℚ) * (u0 + u1 + u2)) ^ 3 := by
          simp only [hs1, mul_one, one_pow]
      _ = -rem := by rw [hc0e, hc1e]; dsimp [rem]; ring
  linarith

private lemma poly_4A_v0_a3 {c0 c1 c2 c3 : ℚ}
    (hc3lo : 849 / 6250 ≤ c3) (hc3hi : c3 ≤ 1 / 5)
    (hc0 : c0 ≤ 3 / 8) (h01 : c1 ≤ c0) (h12 : c2 ≤ c1) (h23 : c3 ≤ c2)
    (hsum12 : 1 / 2 ≤ c1 + c2) (htot : c0 + c1 + c2 + c3 = 1) :
    25 * ((1 / 2 - c0) * (39 / 125 * c0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c3))) - (c1 + c2) / 50) + 50 * (1 / 2 - c0 - c3) * (1 / 2 - c0) * (1 / 8) < (c1 + c2) * (1 / 2 - c0) := by
  have h1 : (0 : ℚ) ≤ c0 - c1 := sub_nonneg.mpr h01
  have h2 : (0 : ℚ) ≤ c1 - c2 := sub_nonneg.mpr h12
  have h3 : (0 : ℚ) ≤ c2 - c3 := sub_nonneg.mpr h23
  have h4 : (0 : ℚ) ≤ c1 + c2 - 1 / 2 := sub_nonneg.mpr hsum12
  have h5 : (0 : ℚ) ≤ 1 / 5 - c3 := sub_nonneg.mpr hc3hi
  have h6 : (0 : ℚ) ≤ c3 - 849 / 6250 := sub_nonneg.mpr hc3lo
  have h7 : (0 : ℚ) ≤ 3 / 8 - c0 := sub_nonneg.mpr hc0
  let rem : ℚ :=
    (118207 / 15000000 : ℚ) +
    (240221 / 3000000 : ℚ) * (c0 - c1) +
    (71599 / 750000 : ℚ) * (c1 - c2) +
    (6796667 / 6000000 : ℚ) * (1 / 5 - c3) +
    (17 / 20 : ℚ) * (c0 - c1) * (c0 - c1) +
    (17 / 40 : ℚ) * (c0 - c1) * (c1 - c2) +
    (17 / 80 : ℚ) * (c1 - c2) * (c3 - 849 / 6250) +
    (51 / 40 : ℚ) * (c2 - c3) * (3 / 8 - c0) +
    (17 / 80 : ℚ) * (1 / 5 - c3) * (c3 - 849 / 6250) +
    (1117 / 2000 : ℚ) * (1 / 5 - c3) * (3 / 8 - c0)
  have hpos : 0 ≤ rem := by positivity
  have hid : 25 * ((1 / 2 - c0) * (39 / 125 * c0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c3))) - (c1 + c2) / 50) + 50 * (1 / 2 - c0 - c3) * (1 / 2 - c0) * (1 / 8) - ((c1 + c2) * (1 / 2 - c0)) + (1 / 500 : ℚ) = -rem := by
    have hc3s : c3 = 1 - c0 - c1 - c2 := by linarith [htot]
    rw [hc3s]
    dsimp [rem]
    rw [hc3s]
    ring
  linarith

private lemma poly_4A_v1_a3 {c0 c1 c2 c3 : ℚ}
    (hc3lo : 849 / 6250 ≤ c3) (hc3hi : c3 ≤ 1 / 5)
    (hc0 : c0 ≤ 3 / 8) (h01 : c1 ≤ c0) (h12 : c2 ≤ c1) (h23 : c3 ≤ c2)
    (hsum12 : 1 / 2 ≤ c1 + c2) (htot : c0 + c1 + c2 + c3 = 1) :
    25 * ((1 / 2 - c1) * (39 / 125 * c1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c3))) - (c0 + c2) / 50) + 50 * (1 / 2 - c1 - c3) * (1 / 2 - c1) * (1 / 8) < (c0 + c2) * (1 / 2 - c1) := by
  have h1 : (0 : ℚ) ≤ c0 - c1 := sub_nonneg.mpr h01
  have h2 : (0 : ℚ) ≤ c1 - c2 := sub_nonneg.mpr h12
  have h3 : (0 : ℚ) ≤ c2 - c3 := sub_nonneg.mpr h23
  have h4 : (0 : ℚ) ≤ c1 + c2 - 1 / 2 := sub_nonneg.mpr hsum12
  have h5 : (0 : ℚ) ≤ 1 / 5 - c3 := sub_nonneg.mpr hc3hi
  have h6 : (0 : ℚ) ≤ c3 - 849 / 6250 := sub_nonneg.mpr hc3lo
  have h7 : (0 : ℚ) ≤ 3 / 8 - c0 := sub_nonneg.mpr hc0
  let rem : ℚ :=
    (863821 / 100000000 : ℚ) +
    (1168217 / 60000000 : ℚ) * (c0 - c1) +
    (2535177 / 20000000 : ℚ) * (c2 - c3) +
    (84885131 / 75000000 : ℚ) * (1 / 5 - c3) +
    (2723 / 6000 : ℚ) * (c0 - c1) * (c0 - c1) +
    (1023 / 2000 : ℚ) * (c0 - c1) * (c2 - c3) +
    (2377 / 6000 : ℚ) * (c1 - c2) * (c1 - c2) +
    (683 / 1200 : ℚ) * (c1 - c2) * (c3 - 849 / 6250) +
    (677 / 2000 : ℚ) * (c1 - c2) * (3 / 8 - c0) +
    (362 / 375 : ℚ) * (1 / 5 - c3) * (c3 - 849 / 6250)
  have hpos : 0 ≤ rem := by positivity
  have hid : 25 * ((1 / 2 - c1) * (39 / 125 * c1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c3))) - (c0 + c2) / 50) + 50 * (1 / 2 - c1 - c3) * (1 / 2 - c1) * (1 / 8) - ((c0 + c2) * (1 / 2 - c1)) + (1 / 500 : ℚ) = -rem := by
    have hc3s : c3 = 1 - c0 - c1 - c2 := by linarith [htot]
    rw [hc3s]
    dsimp [rem]
    rw [hc3s]
    ring
  linarith

private lemma poly_4A_v2_a3 {c0 c1 c2 c3 : ℚ}
    (hc3lo : 849 / 6250 ≤ c3) (hc3hi : c3 ≤ 1 / 5)
    (hc0 : c0 ≤ 3 / 8) (h01 : c1 ≤ c0) (h12 : c2 ≤ c1) (h23 : c3 ≤ c2)
    (hsum12 : 1 / 2 ≤ c1 + c2) (htot : c0 + c1 + c2 + c3 = 1) :
    (1 / 2 - c2) * (39 / 125 * c2 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c3)) - 1 / 75) < (c0 + c1) / 50 := by
  have h1 : (0 : ℚ) ≤ c0 - c1 := sub_nonneg.mpr h01
  have h2 : (0 : ℚ) ≤ c1 - c2 := sub_nonneg.mpr h12
  have h3 : (0 : ℚ) ≤ c2 - c3 := sub_nonneg.mpr h23
  have h4 : (0 : ℚ) ≤ c1 + c2 - 1 / 2 := sub_nonneg.mpr hsum12
  have h5 : (0 : ℚ) ≤ 1 / 5 - c3 := sub_nonneg.mpr hc3hi
  have h6 : (0 : ℚ) ≤ c3 - 849 / 6250 := sub_nonneg.mpr hc3lo
  have h7 : (0 : ℚ) ≤ 3 / 8 - c0 := sub_nonneg.mpr hc0
  let rem : ℚ :=
    (144591560579 / 6121856250000 : ℚ) * (c0 - c1) +
    (120309405929 / 3060928125000 : ℚ) * (c1 - c2) +
    (18048185519 / 204061875000 : ℚ) * (1 / 5 - c3) +
    (56302627 / 3060928125 : ℚ) * (c0 - c1) * (c0 - c1) +
    (374639152 / 3060928125 : ℚ) * (c0 - c1) * (c1 - c2) +
    (58787429 / 4897485000 : ℚ) * (c0 - c1) * (1 / 5 - c3) +
    (411996313 / 3060928125 : ℚ) * (c1 - c2) * (c1 - c2) +
    (592794433 / 12243712500 : ℚ) * (c1 - c2) * (1 / 5 - c3) +
    (21879067 / 326499000 : ℚ) * (c2 - c3) * (c3 - 849 / 6250) +
    (12452387 / 340103125 : ℚ) * (3 / 8 - c0) * (3 / 8 - c0)
  have hpos : 0 ≤ rem := by positivity
  have hid : (1 / 2 - c2) * (39 / 125 * c2 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c3)) - 1 / 75) - ((c0 + c1) / 50) + (1 / 8000 : ℚ) = -rem := by
    have hc3s : c3 = 1 - c0 - c1 - c2 := by linarith [htot]
    rw [hc3s]
    dsimp [rem]
    rw [hc3s]
    ring
  linarith

private lemma poly_4A_v0_a2 {c0 c1 c2 c3 : ℚ}
    (hc2lo : 849 / 6250 ≤ c2) (hc2hi : c2 ≤ 1 / 5)
    (hc0 : c0 ≤ 3 / 8) (h01 : c1 ≤ c0) (h12 : c2 ≤ c1) (h23 : c3 ≤ c2) (hc3nn : 0 ≤ c3)
    (hsum12 : 1 / 2 ≤ c1 + c2) (htot : c0 + c1 + c2 + c3 = 1) :
    25 * (1 / 2 - c1) * ((1 / 2 - c0) * (39 / 125 * c0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c2))) - (c1 + c2) / 50) + 50 * (1 / 2 - c0 - c3) * (1 / 2 - c0) * ((1 / 2 - c1) / 8 - c2 / 50) < (1 / 2 - c0) * (1 / 2 - c1) * (c1 + c2) := by
  have h1 : (0 : ℚ) ≤ c0 - c1 := sub_nonneg.mpr h01
  have h2 : (0 : ℚ) ≤ c1 - c2 := sub_nonneg.mpr h12
  have h3 : (0 : ℚ) ≤ c2 - c3 := sub_nonneg.mpr h23
  have h4 : (0 : ℚ) ≤ c3 := hc3nn
  have h5 : (0 : ℚ) ≤ c1 + c2 - 1 / 2 := sub_nonneg.mpr hsum12
  have h6 : (0 : ℚ) ≤ 1 / 5 - c2 := sub_nonneg.mpr hc2hi
  have h7 : (0 : ℚ) ≤ c2 - 849 / 6250 := sub_nonneg.mpr hc2lo
  have h8 : (0 : ℚ) ≤ 3 / 8 - c0 := sub_nonneg.mpr hc0
  let rem : ℚ :=
    (24255445041169465657 / 228161826700000000000 : ℚ) * (1 / 5 - c2) +
    (30518284139506007 / 146023569088000000 : ℚ) * (c0 - c1) * (c0 - c1) +
    (102007628533729 / 1140809133500000 : ℚ) * (c0 - c1) * (c1 - c2) +
    (113299951128869 / 285202283375000 : ℚ) * (c0 - c1) * (c2 - c3) +
    (1438112098100821 / 2281618267000000 : ℚ) * (c0 - c1) * (1 / 5 - c2) +
    (3819103918931367 / 36505892272000000 : ℚ) * (c2 - c3) * (c2 - c3) +
    (20499438088574311 / 36505892272000000 : ℚ) * (c3) * (1 / 5 - c2) +
    (62908195902068393 / 36505892272000000 : ℚ) * (1 / 5 - c2) * (c2 - 849 / 6250) +
    (627974728853901 / 1460235690880000 : ℚ) * (c0 - c1) * (c0 - c1) * (c0 - c1) +
    (81567104606843 / 3650589227200000 : ℚ) * (c0 - c1) * (c0 - c1) * (c1 - c2) +
    (13831293914869787 / 7301178454400000 : ℚ) * (c0 - c1) * (c0 - c1) * (c2 - c3) +
    (154110873379033 / 114080913350000 : ℚ) * (c1 - c2) * (1 / 5 - c2) * (1 / 5 - c2) +
    (3927955323016739 / 9126473068000000 : ℚ) * (c2 - c3) * (c2 - c3) * (c2 - c3) +
    (109897484123821 / 182529461360000 : ℚ) * (c2 - c3) * (c3) * (1 / 5 - c2) +
    (299134817619649 / 912647306800000 : ℚ) * (c2 - c3) * (1 / 5 - c2) * (3 / 8 - c0) +
    (5704455390304 / 7130057084375 : ℚ) * (3 / 8 - c0) * (3 / 8 - c0) * (3 / 8 - c0) +
    (708493891 / 182529461360 : ℚ) * (c0 - c1) * (c0 - c1) * (c0 - c1) * (c1 - c2) +
    (708493891 / 146023569088 : ℚ) * (c0 - c1) * (c0 - c1) * (c1 - c2) * (c1 - c2) +
    (11609302871241 / 91264730680000 : ℚ) * (c0 - c1) * (c0 - c1) * (c2 - c3) * (c3) +
    (2125481673 / 730117845440 : ℚ) * (c0 - c1) * (c0 - c1) * (3 / 8 - c0) * (3 / 8 - c0) +
    (708493891 / 182529461360 : ℚ) * (c0 - c1) * (c1 - c2) * (c1 - c2) * (c3) +
    (5993062764779331 / 9126473068000000 : ℚ) * (c0 - c1) * (c2 - c3) * (c2 - c3) * (c3) +
    (641426891123899 / 4563236534000000 : ℚ) * (c0 - c1) * (c2 - c3) * (c2 - c3) * (3 / 8 - c0) +
    (34675222608099 / 11408091335000 : ℚ) * (c0 - c1) * (c3) * (c3) * (c3) +
    (21963310621 / 182529461360 : ℚ) * (c1 - c2) * (c1 - c2) * (c3) * (1 / 5 - c2) +
    (10383142098599927 / 4563236534000000 : ℚ) * (c1 - c2) * (c2 - c3) * (c2 - c3) * (c3) +
    (2125481673 / 365058922720 : ℚ) * (c1 - c2) * (c2 - c3) * (c2 - c3) * (c2 - 849 / 6250) +
    (1766932483697999 / 2281618267000000 : ℚ) * (c1 - c2) * (c2 - c3) * (c2 - c3) * (3 / 8 - c0) +
    (7618238179779 / 5704045667500 : ℚ) * (c1 - c2) * (c2 - c3) * (c3) * (1 / 5 - c2) +
    (12317796762241 / 22816182670000 : ℚ) * (c1 - c2) * (c2 - c3) * (1 / 5 - c2) * (3 / 8 - c0) +
    (13808367831328477 / 9126473068000000 : ℚ) * (c2 - c3) * (c2 - c3) * (c2 - c3) * (c3) +
    (1685163985159197 / 4563236534000000 : ℚ) * (c2 - c3) * (c2 - c3) * (c2 - c3) * (3 / 8 - c0) +
    (1223787872629 / 5704045667500 : ℚ) * (c3) * (c3) * (c3) * (c3) +
    (7646326574557 / 1426011416875 : ℚ) * (c3) * (c3) * (c3) * (1 / 5 - c2) +
    (3518 / 625 : ℚ) * (c3) * (c3) * (c3) * (3 / 8 - c0)
  have hpos : 0 ≤ rem := by positivity
  have hid : 25 * (1 / 2 - c1) * ((1 / 2 - c0) * (39 / 125 * c0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c2))) - (c1 + c2) / 50) + 50 * (1 / 2 - c0 - c3) * (1 / 2 - c0) * ((1 / 2 - c1) / 8 - c2 / 50) - ((1 / 2 - c0) * (1 / 2 - c1) * (c1 + c2)) + (1 / 10000 : ℚ) = -rem := by
    have hc3s : c3 = 1 - c0 - c1 - c2 := by linarith [htot]
    rw [hc3s]
    dsimp [rem]
    rw [hc3s]
    ring
  linarith

private lemma poly_4A_v1_a2 {c0 c1 c2 c3 : ℚ}
    (hc2lo : 849 / 6250 ≤ c2) (hc2hi : c2 ≤ 1 / 5)
    (hc0 : c0 ≤ 3 / 8) (h01 : c1 ≤ c0) (h12 : c2 ≤ c1) (h23 : c3 ≤ c2) (hc3nn : 0 ≤ c3)
    (hsum12 : 1 / 2 ≤ c1 + c2) (htot : c0 + c1 + c2 + c3 = 1) :
    25 * (1 / 2 - c0) * ((1 / 2 - c1) * (39 / 125 * c1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c2))) - (c0 + c2) / 50) + 50 * (1 / 2 - c1 - c3) * (1 / 2 - c1) * ((1 / 2 - c0) / 8 - c2 / 50) < (1 / 2 - c1) * (1 / 2 - c0) * (c0 + c2) := by
  have h1 : (0 : ℚ) ≤ c0 - c1 := sub_nonneg.mpr h01
  have h2 : (0 : ℚ) ≤ c1 - c2 := sub_nonneg.mpr h12
  have h3 : (0 : ℚ) ≤ c2 - c3 := sub_nonneg.mpr h23
  have h4 : (0 : ℚ) ≤ c3 := hc3nn
  have h5 : (0 : ℚ) ≤ c1 + c2 - 1 / 2 := sub_nonneg.mpr hsum12
  have h6 : (0 : ℚ) ≤ 1 / 5 - c2 := sub_nonneg.mpr hc2hi
  have h7 : (0 : ℚ) ≤ c2 - 849 / 6250 := sub_nonneg.mpr hc2lo
  have h8 : (0 : ℚ) ≤ 3 / 8 - c0 := sub_nonneg.mpr hc0
  let rem : ℚ :=
    (2919574795853601889 / 44043623201250000000 : ℚ) * (1 / 5 - c2) +
    (268940064223 / 584016750000 : ℚ) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) +
    (304744450389823 / 220218116006250 : ℚ) * (1 / 5 - c2) * (c2 - 849 / 6250) +
    (707381230910333 / 352348985610000 : ℚ) * (1 / 5 - c2) * (3 / 8 - c0) +
    (2738298712690279 / 1761744928050000 : ℚ) * (c0 - c1) * (c1 - c2) * (1 / 5 - c2) +
    (10497678308 / 2433403125 : ℚ) * (c0 - c1) * (3 / 8 - c0) * (3 / 8 - c0) +
    (6593426004092543 / 4404362320125000 : ℚ) * (c1 - c2) * (c1 - c2) * (1 / 5 - c2) +
    (2379890466437549 / 1761744928050000 : ℚ) * (c1 - c2) * (c2 - c3) * (1 / 5 - c2) +
    (754129341113561 / 440436232012500 : ℚ) * (c3) * (c3) * (1 / 5 - c2) +
    (2583773831 / 5219984972 : ℚ) * (c3) * (1 / 5 - c2) * (c2 - 849 / 6250) +
    (62309783184521 / 73406038668750 : ℚ) * (c3) * (1 / 5 - c2) * (3 / 8 - c0) +
    (867892532 / 2433403125 : ℚ) * (c3) * (3 / 8 - c0) * (3 / 8 - c0) +
    (80772544997 / 24334031250 : ℚ) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) +
    (9128420353 / 8111343750 : ℚ) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) * (3 / 8 - c0) +
    (39671258264 / 7300209375 : ℚ) * (3 / 8 - c0) * (3 / 8 - c0) * (3 / 8 - c0) +
    (375156459347 / 58401675000 : ℚ) * (c0 - c1) * (c0 - c1) * (c0 - c1) * (c0 - c1) +
    (23173766341 / 7300209375 : ℚ) * (c0 - c1) * (c0 - c1) * (c0 - c1) * (c3) +
    (321246609529 / 7300209375 : ℚ) * (c0 - c1) * (c0 - c1) * (c0 - c1) * (3 / 8 - c0) +
    (67391 / 5625 : ℚ) * (c0 - c1) * (c0 - c1) * (c3) * (3 / 8 - c0) +
    (18723042533 / 7300209375 : ℚ) * (c0 - c1) * (c0 - c1) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) +
    (44788876027 / 2433403125 : ℚ) * (c0 - c1) * (c0 - c1) * (1 / 5 - c2) * (3 / 8 - c0) +
    (85180314416 / 1460041875 : ℚ) * (c0 - c1) * (c0 - c1) * (3 / 8 - c0) * (3 / 8 - c0) +
    (21977245994 / 7300209375 : ℚ) * (c0 - c1) * (c1 - c2) * (c1 - c2) * (1 / 5 - c2) +
    (1703287384 / 2433403125 : ℚ) * (c0 - c1) * (c1 - c2) * (c2 - c3) * (1 / 5 - c2) +
    (19922595917 / 14600418750 : ℚ) * (c0 - c1) * (c2 - c3) * (c2 - c3) * (c2 - c3) +
    (75332469256 / 7300209375 : ℚ) * (c0 - c1) * (c3) * (c3) * (1 / 5 - c2) +
    (6074553016 / 162226875 : ℚ) * (c0 - c1) * (c3) * (3 / 8 - c0) * (3 / 8 - c0) +
    (6389658386 / 2433403125 : ℚ) * (c1 - c2) * (c1 - c2) * (c3) * (1 / 5 - c2) +
    (832737982 / 811134375 : ℚ) * (c1 - c2) * (c1 - c2) * (1 / 5 - c2) * (1 / 5 - c2) +
    (79689518522 / 7300209375 : ℚ) * (c1 - c2) * (c3) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) +
    (1483978984 / 270378125 : ℚ) * (c1 - c2) * (c3) * (c1 + c2 - 1 / 2) * (1 / 5 - c2) +
    (41161499086 / 7300209375 : ℚ) * (c1 - c2) * (c1 + c2 - 1 / 2) * (c1 + c2 - 1 / 2) * (3 / 8 - c0) +
    (1375120301 / 11680335000 : ℚ) * (c2 - c3) * (c2 - c3) * (c2 - c3) * (c2 - c3) +
    (2000922649 / 1460041875 : ℚ) * (c2 - c3) * (c2 - c3) * (c2 - c3) * (1 / 5 - c2) +
    (3113155552 / 486680625 : ℚ) * (c3) * (c3) * (3 / 8 - c0) * (3 / 8 - c0)
  have hpos : 0 ≤ rem := by positivity
  have hid : 25 * (1 / 2 - c0) * ((1 / 2 - c1) * (39 / 125 * c1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c2))) - (c0 + c2) / 50) + 50 * (1 / 2 - c1 - c3) * (1 / 2 - c1) * ((1 / 2 - c0) / 8 - c2 / 50) - ((1 / 2 - c1) * (1 / 2 - c0) * (c0 + c2)) + (1 / 40000 : ℚ) = -rem := by
    have hc3s : c3 = 1 - c0 - c1 - c2 := by linarith [htot]
    rw [hc3s]
    dsimp [rem]
    rw [hc3s]
    ring
  linarith

set_option maxHeartbeats 1000000 in
private lemma sorted_four_coloring_perm {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (he8 : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (c0 : G.Coloring (Fin 4)) (hnot3 : ¬ G.Colorable 3) :
    ∃ ord : Equiv.Perm (Fin 4),
      let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
        (fun {_ _} huv h => c0.valid huv (ord.symm.injective h))
      let a : Fin 4 → ℕ := fun i => #(Finset.univ.filter (fun v => c v = i))
      let n := Fintype.card V
      a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 0 < a 3 ∧
      ((2 * (a 1 + a 2) ≤ n ∧ 29 * n ^ 2 < 250 * G.edgeSet.ncard ∧
        1000 * a 0 < 355 * n ∧ 29 * n < 200 * a 3) ∨
       (n < 2 * (a 1 + a 2) ∧ 11196 * n ^ 2 < 100000 * G.edgeSet.ncard)) := by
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
  refine ⟨ord, hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide), hC3_pos, ?_⟩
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
    have ha0_ub : 1000 * #(Cf 0) < 355 * n := by
      have hmul_e : 8 * (n ^ 3 * (n - #(Cf 0))) < 8 * (50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard) := by omega
      have hsub_n : 8 * (50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard) ≤
          50 * #(Cf 0) * (n - 2 * #(Cf 0)) * n ^ 2 := by
        calc 8 * (50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard)
            = 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * (8 * G.edgeSet.ncard) := by ring
          _ ≤ 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * n ^ 2 := Nat.mul_le_mul_left _ he8
      have h8lt : 8 * n ^ 3 * (n - #(Cf 0)) < 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * n ^ 2 := by
        calc 8 * n ^ 3 * (n - #(Cf 0))
            = 8 * (n ^ 3 * (n - #(Cf 0))) := by ring
          _ < 8 * (50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard) := hmul_e
          _ ≤ 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * n ^ 2 := hsub_n
      have h8q : (8 : ℚ) * (n : ℚ) * ((n : ℚ) - (#(Cf 0) : ℚ)) <
          50 * (#(Cf 0) : ℚ) * ((n : ℚ) - 2 * (#(Cf 0) : ℚ)) := by
        have hle1 : #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
        have hle2 : 2 * #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
        have h8q0 : ((8 * n ^ 3 * (n - #(Cf 0)) : ℕ) : ℚ) <
            ((50 * #(Cf 0) * (n - 2 * #(Cf 0)) * n ^ 2 : ℕ) : ℚ) := by exact_mod_cast h8lt
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2] at h8q0
        have h1 : (n : ℚ) ^ 2 * (8 * (n : ℚ) * ((n : ℚ) - (#(Cf 0) : ℚ))) <
            (n : ℚ) ^ 2 * (50 * (#(Cf 0) : ℚ) * ((n : ℚ) - 2 * (#(Cf 0) : ℚ))) := by linarith
        exact lt_of_mul_lt_mul_left h1 (sq_nonneg _)
      by_contra hge0; push Not at hge0
      have h71 : (71 : ℚ) * (n : ℚ) ≤ 200 * (#(Cf 0) : ℚ) := by
        have : 355 * n ≤ 1000 * #(Cf 0) := hge0
        have : (355 : ℚ) * (n : ℚ) ≤ 1000 * (#(Cf 0) : ℚ) := by exact_mod_cast this
        linarith
      have h45 : (45 : ℚ) * (n : ℚ) ≤ 200 * (#(Cf 0) : ℚ) := by linarith
      have hquad_pos : 0 ≤ (200 * (#(Cf 0) : ℚ) - 71 * (n : ℚ)) * (200 * (#(Cf 0) : ℚ) - 45 * (n : ℚ)) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : (200 * (#(Cf 0) : ℚ) - 71 * (n : ℚ)) * (200 * (#(Cf 0) : ℚ) - 45 * (n : ℚ)) +
          5 * (n : ℚ) ^ 2 = 800 * (50 * (#(Cf 0) : ℚ) ^ 2 - 29 * (n : ℚ) * (#(Cf 0) : ℚ) + 4 * (n : ℚ) ^ 2) := by
        ring
      have hquad_neg : 50 * (#(Cf 0) : ℚ) ^ 2 - 29 * (n : ℚ) * (#(Cf 0) : ℚ) + 4 * (n : ℚ) ^ 2 < 0 := by
        linarith
      nlinarith
    have ha3_lb : 29 * n < 200 * #(Cf 3) := by omega
    exact Or.inl ⟨h4B, he29, ha0_ub, ha3_lb⟩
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
      have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
      have hq : (11196 : ℚ) * (n : ℚ) ^ 2 < 100000 * (G.edgeSet.ncard : ℚ) := by
        have h1 : (n : ℚ) ^ 2 * ((2799 / 500 : ℚ) * (1 / 2 + a 3) * (1 - 2 * a 3)) <
            50 * (G.edgeSet.ncard : ℚ) * ((1 / 2 + a 3) * (1 - 2 * a 3)) := by
          have := mul_lt_mul_of_pos_left hpoly hn2
          linarith
        have h2p : 0 < (1 / 2 + a 3) * (1 - 2 * a 3) := mul_pos hxsum_pos (by linarith [ha_lt_half 3])
        have h3 : (n : ℚ) ^ 2 * (2799 / 500 : ℚ) < 50 * (G.edgeSet.ncard : ℚ) := by
          nlinarith only [h1, h2p]
        linarith
      exact_mod_cast hq
    exact Or.inr ⟨h4B, he11196⟩

set_option maxHeartbeats 2000000 in
private lemma five_mul_du_gt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (he8 : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hdeg : ∀ x, 1000 * (G.neighborSet x).ncard < 312 * Fintype.card V)
    (huv : G.Adj u v) (hduv : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard)
    (h4e : 4 * G.edgeSet.ncard ≤ Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hu : ∀ x, G.Adj u x ↔ q x = q v)
    (hv : ∀ x, G.Adj v x → q x = q u)
    (hq : ∀ x y, G.Adj x y → q x ≠ q y)
    (h75 : Fintype.card V ^ 2 < 75 *
      ∑ x ∈ Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q v, false)),
        ((Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q u, true))).filter (G.Adj x)).card)
    (hmono32 : #(Finset.univ.filter (fun x => q x = 3)) ≤ #(Finset.univ.filter (fun x => q x = 2)))
    (hmono21 : #(Finset.univ.filter (fun x => q x = 2)) ≤ #(Finset.univ.filter (fun x => q x = 1)))
    (hmono10 : #(Finset.univ.filter (fun x => q x = 1)) ≤ #(Finset.univ.filter (fun x => q x = 0)))
    (hpos3 : 0 < #(Finset.univ.filter (fun x => q x = 3)))
    (hsplit_case : (2 * (#(Finset.univ.filter (fun x => q x = 1)) +
        #(Finset.univ.filter (fun x => q x = 2))) ≤ Fintype.card V ∧
      29 * Fintype.card V ^ 2 < 250 * G.edgeSet.ncard ∧
      1000 * #(Finset.univ.filter (fun x => q x = 0)) < 355 * Fintype.card V ∧
      29 * Fintype.card V < 200 * #(Finset.univ.filter (fun x => q x = 3))) ∨
      (Fintype.card V < 2 * (#(Finset.univ.filter (fun x => q x = 1)) +
        #(Finset.univ.filter (fun x => q x = 2))) ∧
      11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard)) :
    Fintype.card V < 5 * (G.neighborSet u).ncard := by
  by_contra hle; push Not at hle
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
  let col : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk q (fun {x y} hxy => hq x y hxy)
  let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun x => q x = i)
  let a : Fin 4 → ℕ := fun i => #(C i)
  let c : Fin 4 → ℚ := fun i => (a i : ℚ) / (n : ℚ)
  let E : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (C i) (C j) : ℚ) / (n : ℚ) ^ 2
  let e_rat : ℚ := (G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; rw [crossEdges_comm G (C i) (C j)]
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G fun x hx y hy hxy =>
      hq x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    rw [this]; simp
  have hE_nn : ∀ i j : Fin 4, 0 ≤ E i j := fun i j => div_nonneg (Nat.cast_nonneg _) hn2_pos.le
  have hc_mono : c 3 ≤ c 2 ∧ c 2 ≤ c 1 ∧ c 1 ≤ c 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono32) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono21) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono10) hn_pos.le⟩
  have hc3_pos : 0 < c 3 := div_pos (by exact_mod_cast hpos3) hn_pos
  have hc2_pos : 0 < c 2 := lt_of_lt_of_le hc3_pos hc_mono.1
  have hc1_pos : 0 < c 1 := lt_of_lt_of_le hc2_pos hc_mono.2.1
  have hc0_pos : 0 < c 0 := lt_of_lt_of_le hc1_pos hc_mono.2.2
  have hc_lt_half : ∀ i : Fin 4, c i < 1 / 2 := fun i => by
    have hind : G.IsIndepSet (C i : Set V) := fun x hx y hy _ hxy =>
      hq x y hxy ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)
    have h := hα (C i : Set V) hind
    rw [Set.ncard_coe_finset] at h
    dsimp [c]; rw [div_lt_iff₀ hn_pos]
    have : (8 * a i : ℚ) < 3 * (n : ℚ) := by exact_mod_cast h
    linarith
  have hc0_38 : c 0 ≤ 3 / 8 := by
    have hind : G.IsIndepSet (C 0 : Set V) := fun x hx y hy _ hxy =>
      hq x y hxy ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)
    have h := hα (C 0 : Set V) hind
    rw [Set.ncard_coe_finset] at h
    dsimp [c]; rw [div_le_iff₀ hn_pos]
    have : (8 * a 0 : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast h.le
    linarith
  have hsum_c : c 0 + c 1 + c 2 + c 3 = 1 := by
    have h := col_sum_weight q (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    dsimp [c, a, C]
    field_simp [hn_pos.ne']; linarith
  have he_sum : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = e_rat := by
    have hq0 := col_quad_sum G col (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_four] at hq0
    have hL : (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have hnat : (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq0
    let F_nat : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (C i) (C j) : ℚ)
    have hFs : ∀ i j, F_nat i j = F_nat j i := fun i j => by
      dsimp [F_nat]; exact_mod_cast crossEdges_comm G (C i) (C j)
    have hFd : ∀ i, F_nat i i = 0 := fun i => by
      dsimp [F_nat]
      have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G fun x hx y hy hxy =>
        hq x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      rw [this]; simp
    have hq1 : 2 * (G.edgeSet.ncard : ℚ) =
        2 * (F_nat 0 1 + F_nat 0 2 + F_nat 0 3 + F_nat 1 2 + F_nat 1 3 + F_nat 2 3) := by
      change 2 * (G.edgeSet.ncard : ℚ) =
        (F_nat 0 0 + F_nat 0 1 + F_nat 0 2 + F_nat 0 3) +
        (F_nat 1 0 + F_nat 1 1 + F_nat 1 2 + F_nat 1 3) +
        (F_nat 2 0 + F_nat 2 1 + F_nat 2 2 + F_nat 2 3) +
        (F_nat 3 0 + F_nat 3 1 + F_nat 3 2 + F_nat 3 3) at hq0
      rw [hFd 0, hFd 1, hFd 2, hFd 3, hFs 1 0, hFs 2 0, hFs 2 1, hFs 3 0, hFs 3 1, hFs 3 2] at hq0
      linarith
    dsimp [E, e_rat]
    have hq2 : F_nat 0 1 + F_nat 0 2 + F_nat 0 3 + F_nat 1 2 + F_nat 1 3 + F_nat 2 3 =
        (G.edgeSet.ncard : ℚ) := by linarith
    calc (F_nat 0 1 / (n : ℚ) ^ 2 + F_nat 0 2 / (n : ℚ) ^ 2 + F_nat 0 3 / (n : ℚ) ^ 2 +
          F_nat 1 2 / (n : ℚ) ^ 2 + F_nat 1 3 / (n : ℚ) ^ 2 + F_nat 2 3 / (n : ℚ) ^ 2)
        = (F_nat 0 1 + F_nat 0 2 + F_nat 0 3 + F_nat 1 2 + F_nat 1 3 + F_nat 2 3) / (n : ℚ) ^ 2 := by ring
      _ = (G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2 := by rw [hq2]
  have he8_q : e_rat ≤ 1 / 8 := by
    dsimp [e_rat]; rw [div_le_iff₀ hn2_pos]
    have : (8 * G.edgeSet.ncard : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast he8
    linarith
  have hpair : ∀ {i j : Fin 4}, i ≠ j → 1 / 2 ≤ c i + c j →
      c j < 50 * (1 / 2 - c i) * E i j := by
    intro i j hij hge
    have hc_pos : 0 < c j := by fin_cases j <;> assumption
    have hraw := col_pair_cut G hH col hn_pos hij (hc_lt_half i) hc_pos hge
    have h3 : (n : ℚ) ^ 2 * c j < (n : ℚ) ^ 2 * (50 * (1 / 2 - c i) * E i j) := by
      calc (n : ℚ) ^ 2 * c j
          < 50 * (1 / 2 - c i) * (crossEdges G (C i) (C j) : ℚ) := hraw
        _ = (n : ℚ) ^ 2 * (50 * (1 / 2 - c i) * E i j) := by
            dsimp [E]; field_simp [hn2_pos.ne']
    exact lt_of_mul_lt_mul_left h3 hn2_pos.le
  have htriple : ∀ {i j t : Fin 4}, i ≠ j → i ≠ t → j ≠ t →
      c i + c j ≤ 1 / 2 → 1 / 2 ≤ c i + c j + c t →
      c t < 50 * (c t * E i j + (1 / 2 - c i - c j) * (E i t + E j t)) := by
    intro i j t hij hit hjt hle12 hge12
    have hct_pos : 0 < c t := by fin_cases t <;> assumption
    have hraw := col_triple_cut G hH col hn_pos hij hit hjt hct_pos hle12 hge12
    have hm : (n : ℚ) ^ 2 * c t < (n : ℚ) ^ 2 *
        (50 * (c t * E i j + (1 / 2 - c i - c j) * (E i t + E j t))) := by
      calc (n : ℚ) ^ 2 * c t
          < 50 * (c t * (crossEdges G (C i) (C j) : ℚ) +
              (1 / 2 - c i - c j) * ((crossEdges G (C i) (C t) : ℚ) + (crossEdges G (C j) (C t) : ℚ))) := hraw
        _ = (n : ℚ) ^ 2 * (50 * (c t * E i j + (1 / 2 - c i - c j) * (E i t + E j t))) := by
            dsimp [E]; field_simp [hn2_pos.ne']
    exact lt_of_mul_lt_mul_left hm hn2_pos.le
  obtain ⟨iP, hiP⟩ : ∃ iP : Fin 4, q v = iP := ⟨q v, rfl⟩
  obtain ⟨iQ, hiQ⟩ : ∃ iQ : Fin 4, q u = iQ := ⟨q u, rfl⟩
  have hPQ_ne : iQ ≠ iP := by rw [← hiQ, ← hiP]; exact hq u v huv
  have hdu_eq : (G.neighborSet u).ncard = a iP := by
    rw [ncard_neighborSet_eq_card_filter]; congr 1; ext x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, ← hiP]; exact hu x
  have hc_iP_eq : c iP = ((G.neighborSet u).ncard : ℚ) / (n : ℚ) := by
    dsimp [c]; rw [hdu_eq]
  have hc_iP_le : c iP ≤ 1 / 5 := by
    rw [hc_iP_eq, div_le_iff₀ hn_pos]
    have : (5 * (G.neighborSet u).ncard : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle
    linarith
  have hB_sub : Finset.univ.filter (G.Adj v) ⊆ C iQ := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hiQ]; exact hv x (Finset.mem_filter.mp hx).2⟩
  have hdv_le_aQ : (G.neighborSet v).ncard ≤ a iQ := by
    rw [ncard_neighborSet_eq_card_filter]; exact Finset.card_le_card hB_sub
  have hc_iQ_ge_dv : ((G.neighborSet v).ncard : ℚ) / (n : ℚ) ≤ c iQ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdv_le_aQ) hn_pos.le
  have hcap_Q : ∑ j : Fin 4, E iQ j ≤
      39 / 125 * c iQ - (39 / 125 - c iP) * (((G.neighborSet v).ncard : ℚ) / (n : ℚ)) := by
    let B := Finset.univ.filter (G.Adj v)
    have hB_card : #B = (G.neighborSet v).ncard := (ncard_neighborSet_eq_card_filter G v).symm
    have hsplit_sum : ∑ x ∈ C iQ, (G.neighborSet x).ncard =
        ∑ x ∈ C iQ \ B, (G.neighborSet x).ncard + ∑ x ∈ B, (G.neighborSet x).ncard := by
      rw [← Finset.sum_sdiff hB_sub]
    have hrem_bd : 1000 * ∑ x ∈ C iQ \ B, (G.neighborSet x).ncard ≤
        312 * n * (a iQ - (G.neighborSet v).ncard) := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ C iQ \ B, 1000 * (G.neighborSet x).ncard
          ≤ ∑ _x ∈ C iQ \ B, 312 * n := Finset.sum_le_sum fun x _ => (hdeg x).le
        _ = #(C iQ \ B) * (312 * n) := by simp only [Finset.sum_const, smul_eq_mul]
        _ = (a iQ - (G.neighborSet v).ncard) * (312 * n) := by
            rw [Finset.card_sdiff_of_subset hB_sub, hB_card]
        _ = 312 * n * (a iQ - (G.neighborSet v).ncard) := by ring
    have hB_bd : ∑ x ∈ B, (G.neighborSet x).ncard ≤
        (G.neighborSet u).ncard * (G.neighborSet v).ncard := by
      calc ∑ x ∈ B, (G.neighborSet x).ncard
          ≤ ∑ _x ∈ B, (G.neighborSet u).ncard := Finset.sum_le_sum fun x hx => by
            have := hmax v x (Finset.mem_filter.mp hx).2; omega
        _ = #B * (G.neighborSet u).ncard := by simp only [Finset.sum_const, smul_eq_mul]
        _ = (G.neighborSet u).ncard * (G.neighborSet v).ncard := by rw [hB_card, mul_comm]
    have htot_nat : 1000 * ∑ x ∈ C iQ, (G.neighborSet x).ncard ≤
        312 * n * (a iQ - (G.neighborSet v).ncard) +
          1000 * ((G.neighborSet u).ncard * (G.neighborSet v).ncard) := by
      omega
    have hcross_eq : ∑ j : Fin 4, crossEdges G (C iQ) (C j) =
        ∑ x ∈ C iQ, (G.neighborSet x).ncard := crossEdges_col_sum G q (C iQ)
    have htot_nat' : 1000 * ∑ j : Fin 4, crossEdges G (C iQ) (C j) ≤
        312 * n * (a iQ - (G.neighborSet v).ncard) +
          1000 * ((G.neighborSet u).ncard * (G.neighborSet v).ncard) := by
      rw [hcross_eq]; exact htot_nat
    have htot_q : 1000 * ((∑ j : Fin 4, crossEdges G (C iQ) (C j) : ℕ) : ℚ) ≤
        312 * (n : ℚ) * ((a iQ : ℚ) - ((G.neighborSet v).ncard : ℚ)) +
          1000 * ((G.neighborSet u).ncard : ℚ) * ((G.neighborSet v).ncard : ℚ) := by
      have h1 : ((1000 * ∑ j : Fin 4, crossEdges G (C iQ) (C j) : ℕ) : ℚ) ≤
          ((312 * n * (a iQ - (G.neighborSet v).ncard) +
            1000 * ((G.neighborSet u).ncard * (G.neighborSet v).ncard) : ℕ) : ℚ) :=
        by exact_mod_cast htot_nat'
      push_cast [Nat.cast_sub hdv_le_aQ] at h1 ⊢
      linarith [show (1000 : ℚ) * ((G.neighborSet u).ncard : ℚ) * ((G.neighborSet v).ncard : ℚ) = 1000 * (((G.neighborSet u).ncard : ℚ) * ((G.neighborSet v).ncard : ℚ)) by ring]
    have hdiv_n2 : (∑ j : Fin 4, E iQ j) =
        ((∑ j : Fin 4, crossEdges G (C iQ) (C j) : ℕ) : ℚ) / (n : ℚ) ^ 2 := by
      dsimp [E]; push_cast; rw [← Finset.sum_div]
    rw [hdiv_n2, div_le_iff₀ hn2_pos]
    have h_eq1 : (39 / 125 * c iQ - (39 / 125 - c iP) * (((G.neighborSet v).ncard : ℚ) / (n : ℚ))) * (n : ℚ) ^ 2 =
        (312 * (n : ℚ) * ((a iQ : ℚ) - ((G.neighborSet v).ncard : ℚ)) +
          1000 * ((G.neighborSet u).ncard : ℚ) * ((G.neighborSet v).ncard : ℚ)) / 1000 := by
      dsimp [c]; rw [hdu_eq]
      field_simp [hn_pos.ne']; ring
    rw [h_eq1]; linarith
  have h75_E : 1 / 75 < E iQ iP := by
    have hsub1 : Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q v, false)) ⊆ C iP := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hiP]; exact congrArg Prod.fst (Finset.mem_filter.mp hx).2⟩
    have hsub2 : Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q u, true)) ⊆ C iQ := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hiQ]; exact congrArg Prod.fst (Finset.mem_filter.mp hx).2⟩
    have hle_cross :
        ∑ x ∈ Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q v, false)),
          ((Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q u, true))).filter (G.Adj x)).card ≤
        crossEdges G (C iP) (C iQ) := by
      dsimp only [crossEdges]
      calc ∑ x ∈ Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q v, false)),
              ((Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q u, true))).filter (G.Adj x)).card
          ≤ ∑ x ∈ Finset.univ.filter (fun x => (q x, decide (G.Adj v x)) = (q v, false)),
              ((C iQ).filter (G.Adj x)).card :=
            Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hsub2)
        _ ≤ ∑ x ∈ C iP, ((C iQ).filter (G.Adj x)).card :=
            Finset.sum_le_sum_of_subset hsub1
    have hnat75 : n ^ 2 < 75 * crossEdges G (C iP) (C iQ) := lt_of_lt_of_le h75 (Nat.mul_le_mul_left 75 hle_cross)
    rw [crossEdges_comm] at hnat75
    have hq75 : (n : ℚ) ^ 2 < 75 * (crossEdges G (C iQ) (C iP) : ℚ) := by exact_mod_cast hnat75
    dsimp [E]; rw [lt_div_iff₀ hn2_pos]; linarith
  have h4e_q : 4 * e_rat ≤ c iP + ((G.neighborSet v).ncard : ℚ) / (n : ℚ) := by
    have hq4e : 4 * (G.edgeSet.ncard : ℚ) ≤
        (n : ℚ) * (((G.neighborSet u).ncard : ℚ) + ((G.neighborSet v).ncard : ℚ)) := by
      exact_mod_cast h4e
    have hmul : 4 * e_rat * (n : ℚ) ^ 2 ≤ (c iP + ((G.neighborSet v).ncard : ℚ) / (n : ℚ)) * (n : ℚ) ^ 2 := by
      calc 4 * e_rat * (n : ℚ) ^ 2
          = 4 * (G.edgeSet.ncard : ℚ) := by dsimp [e_rat]; field_simp [hn2_pos.ne']
        _ ≤ (n : ℚ) * (((G.neighborSet u).ncard : ℚ) + ((G.neighborSet v).ncard : ℚ)) := hq4e
        _ = (((G.neighborSet u).ncard : ℚ) / (n : ℚ) + ((G.neighborSet v).ncard : ℚ) / (n : ℚ)) * (n : ℚ) ^ 2 := by
            field_simp [hn_pos.ne']
        _ = (c iP + ((G.neighborSet v).ncard : ℚ) / (n : ℚ)) * (n : ℚ) ^ 2 := by rw [← hc_iP_eq]
    nlinarith only [hmul, hn2_pos]
  have hiP_cases : iP = 0 ∨ iP = 1 ∨ iP = 2 ∨ iP = 3 := by fin_cases iP <;> simp
  have hiQ_cases : iQ = 0 ∨ iQ = 1 ∨ iQ = 2 ∨ iQ = 3 := by fin_cases iQ <;> simp
  rcases hsplit_case with ⟨h4B, he29, ha0_ub, _ha3_lb⟩ | ⟨h4A, he11196⟩
  · -- Case 4B
    have he29_q : 29 / 250 < e_rat := by
      have : (29 * n ^ 2 : ℚ) < 250 * (G.edgeSet.ncard : ℚ) := by exact_mod_cast he29
      dsimp [e_rat]; rw [lt_div_iff₀ hn2_pos]; linarith
    have hc0_ub : c 0 ≤ 355 / 1000 := by
      have : (1000 * a 0 : ℚ) < 355 * (n : ℚ) := by exact_mod_cast ha0_ub
      dsimp [c]; rw [div_le_iff₀ hn_pos]; linarith
    have hc1_gt : 1 / 5 < c 1 := by linarith
    have hdv_264 : 264 / 1000 < ((G.neighborSet v).ncard : ℚ) / (n : ℚ) := by linarith
    have hcap_Q4B : ∑ j : Fin 4, E iQ j ≤ 312 / 1000 * c iQ - 29568 / 1000000 := by
      have h1 : (39 / 125 - c iP) * (264 / 1000) ≤ (39 / 125 - c iP) * (((G.neighborSet v).ncard : ℚ) / (n : ℚ)) :=
        mul_le_mul_of_nonneg_left hdv_264.le (by linarith)
      have h2 : (29568 / 1000000 : ℚ) ≤ (39 / 125 - c iP) * (264 / 1000) := by nlinarith
      linarith
    have hc12_le : c 1 + c 2 ≤ 1 / 2 := by
      have : (2 * (a 1 + a 2) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h4B
      dsimp [c]; rw [← add_div, div_le_iff₀ hn_pos]; linarith
    have hc2_le : c 2 ≤ 1 / 4 := by linarith [hc_mono.2.1]
    have h01 : 1 / 2 ≤ c 0 + c 1 := by linarith
    have h02 : 1 / 2 ≤ c 0 + c 2 := by linarith
    have h03 : 1 / 2 ≤ c 0 + c 3 := by linarith
    have h123 : 1 / 2 ≤ c 1 + c 2 + c 3 := by linarith [hc_lt_half 0]
    have h4B_Q : ∀ (hQ_gt : iQ = 0 ∨ iQ = 1), False := by
      rintro (rfl | rfl)
      · have hp01 := hpair (i := 0) (j := 1) (by decide) h01
        have hp02 := hpair (i := 0) (j := 2) (by decide) h02
        have hp03 := hpair (i := 0) (j := 3) (by decide) h03
        have hsum_cut : 1 - c 0 < 50 * (1 / 2 - c 0) * (E 0 1 + E 0 2 + E 0 3) := by
          have : c 1 + c 2 + c 3 = 1 - c 0 := by linarith
          linarith
        have hE0 : E 0 1 + E 0 2 + E 0 3 ≤ 312 / 1000 * c 0 - 2775808 / 100000000 := by
          change Finset.univ.sum (fun j => E 0 j) ≤ _ at hcap_Q4B
          rw [Fin.sum_univ_four, hE_diag 0, zero_add] at hcap_Q4B
          linarith
        have hpoly := poly_expr1 (c 0)
        have hx0 : 0 ≤ 1 / 2 - c 0 := by linarith [hc_lt_half 0]
        nlinarith only [hsum_cut, hE0, hpoly, hx0]
      · have hp10 := hpair (i := 1) (j := 0) (by decide) (by linarith)
        have hp02 := hpair (i := 0) (j := 2) (by decide) h02
        have hp03 := hpair (i := 0) (j := 3) (by decide) h03
        have ht3 := htriple (i := 1) (j := 2) (t := 3) (by decide) (by decide) (by decide) hc12_le h123
        have ht2 := htriple (i := 1) (j := 3) (t := 2) (by decide) (by decide) (by decide) (by linarith [hc_mono.1]) (by linarith)
        rw [hE_symm 3 2] at ht2; rw [hE_symm 1 0] at hp10
        have hc23_cut : c 2 + c 3 < 50 * ((1 / 2 - c 1) * (E 1 2 + E 1 3) + (c 0 - c 1) * E 2 3) := by
          have hid : (c 3 * E 1 2 + (1 / 2 - c 1 - c 2) * (E 1 3 + E 2 3)) +
              (c 2 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 1 2 + E 2 3)) =
              (1 / 2 - c 1) * (E 1 2 + E 1 3) + (c 0 - c 1) * E 2 3 := by
            have ha0_eq : c 0 = 1 - c 1 - c 2 - c 3 := by linarith
            rw [ha0_eq]; ring
          linarith
        have hE1_sum : E 0 1 + E 1 2 + E 1 3 ≤ 312 / 1000 * c 1 - 29568 / 1000000 := by
          change Finset.univ.sum (fun j => E 1 j) ≤ _ at hcap_Q4B
          rw [Fin.sum_univ_four, hE_symm 1 0, hE_diag 1] at hcap_Q4B
          linarith
        have h023_sum : c 2 + c 3 < 50 * (1 / 2 - c 0) * (E 0 2 + E 0 3) := by linarith
        have hx0 : 0 < 1 / 2 - c 0 := by linarith [hc_lt_half 0]
        have hdiff01 : 0 ≤ c 0 - c 1 := by linarith [hc_mono.2.2]
        have hcomb1 : (1 / 2 - c 0) * (1 - c 1) <
            50 * (1 / 2 - c 0) * ((1 / 2 - c 0) * (E 0 1 + E 1 2 + E 1 3) +
              (c 0 - c 1) * (E 0 1 + E 1 2 + E 1 3 + E 2 3)) := by
          have hid1 : 1 - c 1 = c 0 + (c 2 + c 3) := by linarith
          have hid2 : (1 / 2 - c 1) * (E 0 1 + E 1 2 + E 1 3) + (c 0 - c 1) * E 2 3 =
              (1 / 2 - c 0) * (E 0 1 + E 1 2 + E 1 3) +
              (c 0 - c 1) * (E 0 1 + E 1 2 + E 1 3 + E 2 3) := by ring
          have hraw : 1 - c 1 < 50 * ((1 / 2 - c 1) * (E 0 1 + E 1 2 + E 1 3) + (c 0 - c 1) * E 2 3) := by
            linarith
          rw [hid2] at hraw
          have hmul0 := mul_lt_mul_of_pos_left hraw hx0
          linarith
        have hcomb2 : (c 0 - c 1) * (1 - c 0 - c 1) ≤
            50 * (1 / 2 - c 0) * ((c 0 - c 1) * (E 0 2 + E 0 3)) := by
          have hid3 : 1 - c 0 - c 1 = c 2 + c 3 := by linarith
          rw [hid3]
          nlinarith only [h023_sum, hdiff01]
        have hcomb3 : (1 / 2 - c 0) * (1 - c 1) + (c 0 - c 1) * (1 - c 0 - c 1) <
            (1 / 2 - c 0) * (50 * (1 / 2 - c 0) * (312 / 1000 * c 1 - 29568 / 1000000) +
              50 * (c 0 - c 1) * (1 / 8)) := by
          have he_sub : E 0 1 + E 1 2 + E 1 3 + E 2 3 + (E 0 2 + E 0 3) ≤ 1 / 8 := by linarith
          have h1 : 50 * (1 / 2 - c 0) * ((1 / 2 - c 0) * (E 0 1 + E 1 2 + E 1 3) +
                (c 0 - c 1) * (E 0 1 + E 1 2 + E 1 3 + E 2 3 + (E 0 2 + E 0 3))) ≤
              (1 / 2 - c 0) * (50 * (1 / 2 - c 0) * (312 / 1000 * c 1 - 29568 / 1000000) +
                50 * (c 0 - c 1) * (1 / 8)) := by
            have hA : (1 / 2 - c 0) * (E 0 1 + E 1 2 + E 1 3) ≤
                (1 / 2 - c 0) * (312 / 1000 * c 1 - 29568 / 1000000) :=
              mul_le_mul_of_nonneg_left hE1_sum hx0.le
            have hB : (c 0 - c 1) * (E 0 1 + E 1 2 + E 1 3 + E 2 3 + (E 0 2 + E 0 3)) ≤
                (c 0 - c 1) * (1 / 8) :=
              mul_le_mul_of_nonneg_left he_sub hdiff01
            have hsumAB := add_le_add hA hB
            have hmul50 := mul_le_mul_of_nonneg_left hsumAB (by positivity : (0 : ℚ) ≤ 50 * (1 / 2 - c 0))
            linarith
          linarith
        have hpoly := poly_4B_iQ1 (show 264 / 1000 ≤ c 1 by linarith) hc_mono.2.2 hc0_ub
        linarith
    rcases hiQ_cases with rfl | rfl | rfl | rfl
    · exact h4B_Q (Or.inl rfl)
    · exact h4B_Q (Or.inr rfl)
    · linarith
    · linarith [hc_mono.1]
  · -- Case 4A
    have he11196_q : 11196 / 100000 < e_rat := by
      have : (11196 * n ^ 2 : ℚ) < 100000 * (G.edgeSet.ncard : ℚ) := by exact_mod_cast he11196
      dsimp [e_rat]; rw [lt_div_iff₀ hn2_pos]; linarith
    have hc12_gt : 1 / 2 < c 1 + c 2 := by
      have : (n : ℚ) < 2 * (a 1 + a 2 : ℚ) := by exact_mod_cast h4A
      dsimp [c]; rw [← add_div, lt_div_iff₀ hn_pos]; linarith
    have hc1_gt4 : 1 / 4 < c 1 := by linarith [hc_mono.2.1]
    have hc1_gt5 : 1 / 5 < c 1 := by linarith
    have hc0_gt5 : 1 / 5 < c 0 := by linarith [hc_mono.2.2]
    have hdv_lb : 2799 / 6250 - c iP < ((G.neighborSet v).ncard : ℚ) / (n : ℚ) := by linarith
    have hdv_24784 : 24784 / 100000 < ((G.neighborSet v).ncard : ℚ) / (n : ℚ) := by linarith
    have hdv_ub : ((G.neighborSet v).ncard : ℚ) / (n : ℚ) < 39 / 125 := by
      have : (1000 * (G.neighborSet v).ncard : ℚ) < 312 * (n : ℚ) := by exact_mod_cast hdeg v
      rw [div_lt_iff₀ hn_pos]; linarith
    have hcP_lb : 849 / 6250 < c iP := by linarith
    have hcap_Q4A : ∑ j : Fin 4, E iQ j ≤ 39 / 125 * c iQ -
        (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c iP)) := by
      have h1 : (39 / 125 - c iP) * (2799 / 6250 - c iP) ≤
          (39 / 125 - c iP) * (((G.neighborSet v).ncard : ℚ) / (n : ℚ)) :=
        mul_le_mul_of_nonneg_left hdv_lb.le (by linarith)
      have h2 : (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c iP) : ℚ) ≤
          (39 / 125 - c iP) * (2799 / 6250 - c iP) := by
        nlinarith only [sq_nonneg (1 / 5 - c iP)]
      linarith
    have h01 : 1 / 2 ≤ c 0 + c 1 := by linarith
    have h02 : 1 / 2 ≤ c 0 + c 2 := by linarith [hc_mono.2.2]
    have h12 : 1 / 2 ≤ c 1 + c 2 := hc12_gt.le
    have h03 : c 0 + c 3 ≤ 1 / 2 := by linarith
    have h13 : c 1 + c 3 ≤ 1 / 2 := by linarith [hc_mono.2.2]
    have h031 : 1 / 2 ≤ c 0 + c 3 + c 1 := by linarith [hc_lt_half 2]
    have h032 : 1 / 2 ≤ c 0 + c 3 + c 2 := by linarith [hc_lt_half 1]
    have h130 : 1 / 2 ≤ c 1 + c 3 + c 0 := by linarith [hc_lt_half 2]
    have h132 : 1 / 2 ≤ c 1 + c 3 + c 2 := by linarith [hc_lt_half 0]
    rcases hiP_cases with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · -- iP = 2
      rcases hiQ_cases with rfl | rfl | rfl | rfl
      · -- iP = 2, iQ = 0
        have hp01 := hpair (i := 0) (j := 1) (by decide) h01
        have hp02 := hpair (i := 0) (j := 2) (by decide) h02
        have hp12 := hpair (i := 1) (j := 2) (by decide) h12
        have ht031 := htriple (i := 0) (j := 3) (t := 1) (by decide) (by decide) (by decide) h03 h031
        have ht032 := htriple (i := 0) (j := 3) (t := 2) (by decide) (by decide) (by decide) h03 h032
        rw [hE_symm 3 1] at ht031; rw [hE_symm 3 2] at ht032
        have hE0_sum : E 0 1 + E 0 2 + E 0 3 ≤ 39 / 125 * c 0 -
            (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 2)) := by
          change Finset.univ.sum (fun j => E 0 j) ≤ _ at hcap_Q4A
          rw [Fin.sum_univ_four, hE_diag 0, zero_add] at hcap_Q4A
          exact hcap_Q4A
        have hx0 : 0 < 1 / 2 - c 0 := by linarith [hc_lt_half 0]
        have hx1 : 0 < 1 / 2 - c 1 := by linarith [hc_lt_half 1]
        have hcoef_nn : 0 ≤ 1 / 2 - c 0 - c 3 := by linarith
        have he_rem_ub : (1 / 2 - c 1) * (E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3) <
            (1 / 2 - c 1) / 8 - c 2 / 50 := by
          have h1 : E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3 ≤ 1 / 8 - E 1 2 := by linarith
          nlinarith only [hp12, h1, hx1]
        have htri_comb : (1 / 2 - c 1) * (c 1 + c 2) <
            25 * (1 / 2 - c 1) * E 0 3 +
            50 * (1 / 2 - c 0 - c 3) * ((1 / 2 - c 1) / 8 - c 2 / 50) := by
          have hid : (c 1 * E 0 3 + (1 / 2 - c 0 - c 3) * (E 0 1 + E 1 3)) +
              (c 2 * E 0 3 + (1 / 2 - c 0 - c 3) * (E 0 2 + E 2 3)) =
              1 / 2 * E 0 3 + (1 / 2 - c 0 - c 3) * (E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3) := by
            have h0eq : c 0 = 1 - c 1 - c 2 - c 3 := by linarith
            linear_combination (E 0 3) * h0eq
          have h50 : c 1 + c 2 < 50 * (1 / 2 * E 0 3 +
              (1 / 2 - c 0 - c 3) * (E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3)) := by linarith
          have h50_1 := mul_lt_mul_of_pos_left h50 hx1
          nlinarith only [h50_1, he_rem_ub, hcoef_nn]
        have hE03_lt : (1 / 2 - c 0) * E 0 3 <
            (1 / 2 - c 0) * (39 / 125 * c 0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 2))) -
              (c 1 + c 2) / 50 := by
          nlinarith only [hE0_sum, hp01, hp02, hx0]
        have hcomb : (1 / 2 - c 0) * (1 / 2 - c 1) * (c 1 + c 2) <
            25 * (1 / 2 - c 1) * ((1 / 2 - c 0) * (39 / 125 * c 0 -
              (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 2))) - (c 1 + c 2) / 50) +
            50 * (1 / 2 - c 0 - c 3) * (1 / 2 - c 0) * ((1 / 2 - c 1) / 8 - c 2 / 50) := by
          have h1 := mul_lt_mul_of_pos_left htri_comb hx0
          nlinarith only [h1, hE03_lt, hx1]
        have hpoly := poly_4A_v0_a2 hcP_lb.le hc_iP_le hc0_38 hc_mono.2.2 hc_mono.2.1 hc_mono.1 hc3_pos.le hc12_gt.le hsum_c
        linarith
      · -- iP = 2, iQ = 1
        have hp10 := hpair (i := 1) (j := 0) (by decide) (by linarith)
        have hp12 := hpair (i := 1) (j := 2) (by decide) h12
        have hp02 := hpair (i := 0) (j := 2) (by decide) h02
        have ht130 := htriple (i := 1) (j := 3) (t := 0) (by decide) (by decide) (by decide) h13 h130
        have ht132 := htriple (i := 1) (j := 3) (t := 2) (by decide) (by decide) (by decide) h13 h132
        rw [hE_symm 1 0] at hp10
        rw [hE_symm 3 0, hE_symm 1 0] at ht130
        rw [hE_symm 3 2] at ht132
        have hE1_sum : E 0 1 + E 1 2 + E 1 3 ≤ 39 / 125 * c 1 -
            (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 2)) := by
          change Finset.univ.sum (fun j => E 1 j) ≤ _ at hcap_Q4A
          rw [Fin.sum_univ_four, hE_symm 1 0, hE_diag 1] at hcap_Q4A
          linarith
        have hx0 : 0 < 1 / 2 - c 0 := by linarith [hc_lt_half 0]
        have hx1 : 0 < 1 / 2 - c 1 := by linarith [hc_lt_half 1]
        have hcoef_nn : 0 ≤ 1 / 2 - c 1 - c 3 := by linarith
        have he_rem_ub : (1 / 2 - c 0) * (E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3) <
            (1 / 2 - c 0) / 8 - c 2 / 50 := by
          have h1 : E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3 ≤ 1 / 8 - E 0 2 := by linarith
          nlinarith only [hp02, h1, hx0]
        have htri_comb : (1 / 2 - c 0) * (c 0 + c 2) <
            25 * (1 / 2 - c 0) * E 1 3 +
            50 * (1 / 2 - c 1 - c 3) * ((1 / 2 - c 0) / 8 - c 2 / 50) := by
          have hid : (c 0 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 0 1 + E 0 3)) +
              (c 2 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 1 2 + E 2 3)) =
              1 / 2 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3) := by
            have h1eq : c 1 = 1 - c 0 - c 2 - c 3 := by linarith
            linear_combination (E 1 3) * h1eq
          have h50 : c 0 + c 2 < 50 * (1 / 2 * E 1 3 +
              (1 / 2 - c 1 - c 3) * (E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3)) := by linarith
          have h50_0 := mul_lt_mul_of_pos_left h50 hx0
          nlinarith only [h50_0, he_rem_ub, hcoef_nn]
        have hE13_lt : (1 / 2 - c 1) * E 1 3 <
            (1 / 2 - c 1) * (39 / 125 * c 1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 2))) -
              (c 0 + c 2) / 50 := by nlinarith only [hE1_sum, hp10, hp12, hx1]
        have hcomb : (1 / 2 - c 1) * (1 / 2 - c 0) * (c 0 + c 2) <
            25 * (1 / 2 - c 0) * ((1 / 2 - c 1) * (39 / 125 * c 1 -
              (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 2))) - (c 0 + c 2) / 50) +
            50 * (1 / 2 - c 1 - c 3) * (1 / 2 - c 1) * ((1 / 2 - c 0) / 8 - c 2 / 50) := by
          have h1 := mul_lt_mul_of_pos_left htri_comb hx1
          nlinarith only [h1, hE13_lt, hx0]
        have hpoly := poly_4A_v1_a2 hcP_lb.le hc_iP_le hc0_38 hc_mono.2.2 hc_mono.2.1 hc_mono.1 hc3_pos.le hc12_gt.le hsum_c
        linarith
      · contradiction
      · linarith
    · -- iP = 3
      rcases hiQ_cases with rfl | rfl | rfl | rfl
      · -- iP = 3, iQ = 0
        have hp01 := hpair (i := 0) (j := 1) (by decide) h01
        have hp02 := hpair (i := 0) (j := 2) (by decide) h02
        have ht031 := htriple (i := 0) (j := 3) (t := 1) (by decide) (by decide) (by decide) h03 h031
        have ht032 := htriple (i := 0) (j := 3) (t := 2) (by decide) (by decide) (by decide) h03 h032
        rw [hE_symm 3 1] at ht031; rw [hE_symm 3 2] at ht032
        have hE0_sum : E 0 1 + E 0 2 + E 0 3 ≤ 39 / 125 * c 0 -
            (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3)) := by
          change Finset.univ.sum (fun j => E 0 j) ≤ _ at hcap_Q4A
          rw [Fin.sum_univ_four, hE_diag 0, zero_add] at hcap_Q4A
          exact hcap_Q4A
        have hx0 : 0 < 1 / 2 - c 0 := by linarith [hc_lt_half 0]
        have hcoef_nn : 0 ≤ 1 / 2 - c 0 - c 3 := by linarith
        have htri_comb : c 1 + c 2 < 25 * E 0 3 + 50 * (1 / 2 - c 0 - c 3) * (1 / 8) := by
          have hid : (c 1 * E 0 3 + (1 / 2 - c 0 - c 3) * (E 0 1 + E 1 3)) +
              (c 2 * E 0 3 + (1 / 2 - c 0 - c 3) * (E 0 2 + E 2 3)) =
              1 / 2 * E 0 3 + (1 / 2 - c 0 - c 3) * (E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3) := by
            have h0eq : c 0 = 1 - c 1 - c 2 - c 3 := by linarith
            linear_combination (E 0 3) * h0eq
          have h50 : c 1 + c 2 < 50 * (1 / 2 * E 0 3 +
              (1 / 2 - c 0 - c 3) * (E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3)) := by linarith
          have he8_rem : E 0 3 + E 0 1 + E 0 2 + E 1 3 + E 2 3 ≤ 1 / 8 := by
            linarith [hE_nn 1 2]
          nlinarith only [h50, he8_rem, hcoef_nn]
        have hE03_lt : (1 / 2 - c 0) * E 0 3 <
            (1 / 2 - c 0) * (39 / 125 * c 0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3))) -
              (c 1 + c 2) / 50 := by nlinarith only [hE0_sum, hp01, hp02, hx0]
        have hcomb : (1 / 2 - c 0) * (c 1 + c 2) <
            25 * ((1 / 2 - c 0) * (39 / 125 * c 0 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3))) -
              (c 1 + c 2) / 50) +
            50 * (1 / 2 - c 0 - c 3) * (1 / 2 - c 0) * (1 / 8) := by
          have := mul_lt_mul_of_pos_left htri_comb hx0
          nlinarith only [this, hE03_lt]
        have hpoly := poly_4A_v0_a3 hcP_lb.le hc_iP_le hc0_38 hc_mono.2.2 hc_mono.2.1 hc_mono.1 hc12_gt.le hsum_c
        linarith
      · -- iP = 3, iQ = 1
        have hp10 := hpair (i := 1) (j := 0) (by decide) (by linarith)
        have hp12 := hpair (i := 1) (j := 2) (by decide) h12
        have ht130 := htriple (i := 1) (j := 3) (t := 0) (by decide) (by decide) (by decide) h13 h130
        have ht132 := htriple (i := 1) (j := 3) (t := 2) (by decide) (by decide) (by decide) h13 h132
        rw [hE_symm 1 0] at hp10
        rw [hE_symm 3 0, hE_symm 1 0] at ht130
        rw [hE_symm 3 2] at ht132
        have hE1_sum : E 0 1 + E 1 2 + E 1 3 ≤ 39 / 125 * c 1 -
            (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3)) := by
          change Finset.univ.sum (fun j => E 1 j) ≤ _ at hcap_Q4A
          rw [Fin.sum_univ_four, hE_symm 1 0, hE_diag 1] at hcap_Q4A
          linarith
        have hx1 : 0 < 1 / 2 - c 1 := by linarith [hc_lt_half 1]
        have hcoef_nn : 0 ≤ 1 / 2 - c 1 - c 3 := by linarith
        have htri_comb : c 0 + c 2 < 25 * E 1 3 + 50 * (1 / 2 - c 1 - c 3) * (1 / 8) := by
          have hid : (c 0 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 0 1 + E 0 3)) +
              (c 2 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 1 2 + E 2 3)) =
              1 / 2 * E 1 3 + (1 / 2 - c 1 - c 3) * (E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3) := by
            have h1eq : c 1 = 1 - c 0 - c 2 - c 3 := by linarith
            linear_combination (E 1 3) * h1eq
          have h50 : c 0 + c 2 < 50 * (1 / 2 * E 1 3 +
              (1 / 2 - c 1 - c 3) * (E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3)) := by linarith
          have he8_rem : E 1 3 + E 0 1 + E 0 3 + E 1 2 + E 2 3 ≤ 1 / 8 := by
            linarith [hE_nn 0 2]
          nlinarith only [h50, he8_rem, hcoef_nn]
        have hE13_lt : (1 / 2 - c 1) * E 1 3 <
            (1 / 2 - c 1) * (39 / 125 * c 1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3))) -
              (c 0 + c 2) / 50 := by nlinarith only [hE1_sum, hp10, hp12, hx1]
        have hcomb : (1 / 2 - c 1) * (c 0 + c 2) <
            25 * ((1 / 2 - c 1) * (39 / 125 * c 1 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3))) -
              (c 0 + c 2) / 50) +
            50 * (1 / 2 - c 1 - c 3) * (1 / 2 - c 1) * (1 / 8) := by
          have := mul_lt_mul_of_pos_left htri_comb hx1
          nlinarith only [this, hE13_lt]
        have hpoly := poly_4A_v1_a3 hcP_lb.le hc_iP_le hc0_38 hc_mono.2.2 hc_mono.2.1 hc_mono.1 hc12_gt.le hsum_c
        linarith
      · -- iP = 3, iQ = 2
        have hp20 := hpair (i := 2) (j := 0) (by decide) (by linarith [hc_mono.2.2])
        have hp21 := hpair (i := 2) (j := 1) (by decide) (by linarith)
        rw [hE_symm 2 0] at hp20; rw [hE_symm 2 1] at hp21
        have hE2_sum : E 0 2 + E 1 2 + E 2 3 ≤ 39 / 125 * c 2 -
            (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3)) := by
          change Finset.univ.sum (fun j => E 2 j) ≤ _ at hcap_Q4A
          rw [Fin.sum_univ_four, hE_symm 2 0, hE_symm 2 1, hE_diag 2] at hcap_Q4A
          linarith
        have hx2 : 0 ≤ 1 / 2 - c 2 := by linarith [hc_lt_half 2]
        have hE23_ub : (1 / 2 - c 2) * E 2 3 <
            (1 / 2 - c 2) * (39 / 125 * c 2 - (173488 / 6250000 + 2249 / 6250 * (1 / 5 - c 3))) -
              (c 0 + c 1) / 50 := by
          have h1 : (1 / 2 - c 2) * (E 0 2 + E 1 2) > (c 0 + c 1) / 50 := by linarith
          nlinarith only [hE2_sum, h1, hx2]
        have h75_23 : (1 / 2 - c 2) * (1 / 75) ≤ (1 / 2 - c 2) * E 2 3 :=
          mul_le_mul_of_nonneg_left h75_E.le hx2
        have hpoly := poly_4A_v2_a3 hcP_lb.le hc_iP_le hc0_38 hc_mono.2.2 hc_mono.2.1 hc_mono.1 hc12_gt.le hsum_c
        linarith
      · contradiction

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ u v q n e N d E R Fs bEs
    hTF hn h4 hnot3 _he9 he8 hD hmom hα hdeg hmin hsum huv hduv _h41 h4e hmax
    hsumR hR2 hER50 _hR59 hER47 hRnb hu hv hpal hq hsplit h75
  by_cases hex : ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2
  · exact hex
  · have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * E V' > n ^ 2 := by
      intro V' hV'
      by_contra hle; push Not at hle
      exact hex ⟨V', by omega, hle⟩
    have hn_pos : 0 < n := by omega
    let c0 : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk q (fun {x y} hxy => hq x y hxy)
    obtain ⟨ord, hm32, hm21, hm10, hpos3, hcase⟩ :=
      sorted_four_coloring_perm G hn_pos hH hα he8 c0 hnot3
    let q' : V → Fin 4 := fun x => ord.symm (q x)
    let C' := fun i => Finset.univ.filter (fun x => q' x = i)
    let a' := fun i => (C' i).card
    let Fs' := fun z i => Finset.univ.filter (fun x => (q' x, decide (G.Adj z x)) = i)
    let bEs' := fun z i j => ∑ x ∈ Fs' z i, ((Fs' z j).filter (G.Adj x)).card
    have hu' : ∀ x, G.Adj u x ↔ q' x = q' v := fun x => by
      dsimp [q']; rw [Equiv.injective ord.symm |>.eq_iff]; exact hu x
    have hv' : ∀ x, G.Adj v x → q' x = q' u := fun x hx => by
      dsimp [q']; exact congrArg ord.symm (hv x hx)
    have hpal' : ∀ i, i ≠ q' v → ∃ x ∈ R, q' x = i := fun i hi => by
      have hi0 : ord i ≠ q v := fun he => hi (by dsimp [q']; exact (Equiv.symm_apply_eq ord).mpr he.symm |>.symm)
      obtain ⟨x, hxR, hqx⟩ := hpal (ord i) hi0
      exact ⟨x, hxR, by dsimp [q']; rw [hqx, Equiv.symm_apply_apply]⟩
    have hq' : ∀ x y, G.Adj x y → q' x ≠ q' y := fun x y hxy heq =>
      hq x y hxy (ord.symm.injective heq)
    let eB : Fin 4 × Bool ≃ Fin 4 × Bool := Equiv.prodCongr ord (Equiv.refl Bool)
    have hFs_eq : ∀ z i, Fs' z i = Fs z (eB i) := fun z i => by
      ext x
      simp only [Fs', Fs, q', eB, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.prodCongr_apply]
      constructor
      · rintro h; rw [Prod.mk.injEq] at h ⊢
        exact ⟨(Equiv.symm_apply_eq ord).mp h.1, h.2⟩
      · rintro h; rw [Prod.mk.injEq] at h ⊢
        exact ⟨(Equiv.symm_apply_eq ord).mpr h.1, h.2⟩
    have hbEs_eq : ∀ z i j, bEs' z i j = bEs z (eB i) (eB j) := fun z i j => by
      dsimp [bEs', bEs]; rw [hFs_eq z i, hFs_eq z j]
    have hsplit' : ∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
        ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs' z i).card * w i →
        (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs' z i j * w i * w j := by
      intro z w hw hm
      let w0 : Fin 4 × Bool → ℚ := fun k => w (eB.symm k)
      have hw0 : ∀ k, 0 ≤ w0 k ∧ w0 k ≤ 1 := fun k => hw (eB.symm k)
      have hm0 : ((n / 2 : ℕ) : ℚ) ≤ ∑ k, (Fs z k).card * w0 k := by
        calc ((n / 2 : ℕ) : ℚ)
            ≤ ∑ i, (Fs' z i).card * w i := hm
          _ = ∑ i, (Fs z (eB i)).card * w0 (eB i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hFs_eq z i]; simp [w0]
          _ = ∑ k, (Fs z k).card * w0 k := Equiv.sum_comp eB (fun k => ((Fs z k).card : ℚ) * w0 k)
      have hcut0 := hsplit z w0 hw0 hm0
      have hedge_eq : (∑ i, ∑ j, (bEs' z i j : ℚ) * w i * w j) =
          ∑ k1, ∑ k2, (bEs z k1 k2 : ℚ) * w0 k1 * w0 k2 := by
        calc (∑ i, ∑ j, (bEs' z i j : ℚ) * w i * w j)
            = ∑ i, ∑ j, (bEs z (eB i) (eB j) : ℚ) * w0 (eB i) * w0 (eB j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hbEs_eq z i j]; simp [w0]
          _ = ∑ i, ∑ k2, (bEs z (eB i) k2 : ℚ) * w0 (eB i) * w0 k2 := by
                refine Finset.sum_congr rfl fun i _ =>
                  Equiv.sum_comp eB (fun k2 => (bEs z (eB i) k2 : ℚ) * w0 (eB i) * w0 k2)
          _ = ∑ k1, ∑ k2, (bEs z k1 k2 : ℚ) * w0 k1 * w0 k2 :=
                Equiv.sum_comp eB (fun k1 => ∑ k2, (bEs z k1 k2 : ℚ) * w0 k1 * w0 k2)
      rw [hedge_eq]; exact hcut0
    have h75' : n ^ 2 < 75 * bEs' v (q' v, false) (q' u, true) := by
      rw [hbEs_eq]
      have h1 : eB (q' v, false) = (q v, false) := by
        dsimp [eB, q']; simp
      have h2 : eB (q' u, true) = (q u, true) := by
        dsimp [eB, q']; simp
      rw [h1, h2]; exact h75
    have hdu5 : n < 5 * d u :=
      five_mul_du_gt G u v q' hn_pos hH hα he8 hdeg huv hduv h4e hmax hu' hv' hq' h75'
        hm32 hm21 hm10 hpos3 hcase
    rcases hcase with ⟨h4B, he29, ha0_ub, ha3_lb⟩ | ⟨h4A, he11196⟩
    · have hR67 : 125 * R.ncard < 67 * n := by
        have h116 : n * (116 * n) < n * (250 * (d u + d v)) := by
          calc n * (116 * n) = 4 * (29 * n ^ 2) := by ring
            _ < 4 * (250 * e) := (Nat.mul_lt_mul_left (by decide)).mpr he29
            _ = 250 * (4 * e) := by ring
            _ ≤ 250 * (n * (d u + d v)) := Nat.mul_le_mul_left 250 h4e
            _ = n * (250 * (d u + d v)) := by ring
        have : 116 * n < 250 * (d u + d v) := Nat.lt_of_mul_lt_mul_left h116
        omega
      have hpair0 : ∀ i : Fin 4, i ≠ 0 → n ≤ 2 * (a' 0 + a' i) →
          n ^ 2 < 50 * ∑ x ∈ C' 0, ((C' i).filter (G.Adj x)).card := by
        intro i hi0 hge
        have hdisj : Disjoint (C' 0) (C' i) := by
          rw [Finset.disjoint_left]; intro x hx0 hxi
          exact hi0 ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hx0).2)
        let S : Finset V := C' 0 ∪ C' i
        have hScard : (S : Set V).ncard = a' 0 + a' i := by
          rw [Set.ncard_coe_finset]; exact Finset.card_union_of_disjoint hdisj
        have hE_eq : crossEdges G S S = 2 * crossEdges G (C' 0) (C' i) := by
          have h00 : crossEdges G (C' 0) (C' 0) = 0 := crossEdges_indep_self G fun x hx y hy hxy =>
            hq' x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
          have hii : crossEdges G (C' i) (C' i) = 0 := crossEdges_indep_self G fun x hx y hy hxy =>
            hq' x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
          dsimp [S]
          simp only [crossEdges, Finset.sum_union hdisj, Finset.filter_union]
          have hd0 : ∀ x, Disjoint ((C' 0).filter (G.Adj x)) ((C' i).filter (G.Adj x)) := fun x =>
            Finset.disjoint_left.mpr fun y hy1 hy2 =>
              Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1
          have heq0 : ∀ x, ((C' 0).filter (G.Adj x) ∪ (C' i).filter (G.Adj x)).card =
              ((C' 0).filter (G.Adj x)).card + ((C' i).filter (G.Adj x)).card := fun x =>
            Finset.card_union_of_disjoint (hd0 x)
          simp_rw [heq0, Finset.sum_add_distrib]
          have hcomm : crossEdges G (C' i) (C' 0) = crossEdges G (C' 0) (C' i) := crossEdges_comm G _ _
          dsimp only [crossEdges] at h00 hii hcomm
          linarith [h00, hii, hcomm]
        have h2mul : 2 * E (S : Set V) = crossEdges G S S := by
          dsimp [E]; exact two_mul_induce_edgeSet_ncard G S
        have hES : E (S : Set V) = crossEdges G (C' 0) (C' i) := by omega
        have hcut := hH (S : Set V) (by omega)
        rw [hES] at hcut
        exact hcut
      exact h1 V G u v q' hTF hn h4 hnot3 he8 hD hmom hα hdeg hmin hsum huv hduv hdu5
        h4e hmax hsumR hR2 hER50 hER47 hRnb hu' hv' hpal' hq' hsplit' h75'
        hm32 hm21 hm10 hpos3 he29 hR67 h4B ha0_ub ha3_lb hpair0
    · have hR3451 : 6250 * R.ncard < 3451 * n := by
        have h447 : n * (44784 * n) < n * (100000 * (d u + d v)) := by
          calc n * (44784 * n) = 4 * (11196 * n ^ 2) := by ring
            _ < 4 * (100000 * e) := (Nat.mul_lt_mul_left (by decide)).mpr he11196
            _ = 100000 * (4 * e) := by ring
            _ ≤ 100000 * (n * (d u + d v)) := Nat.mul_le_mul_left 100000 h4e
            _ = n * (100000 * (d u + d v)) := by ring
        have : 44784 * n < 100000 * (d u + d v) := Nat.lt_of_mul_lt_mul_left h447
        omega
      by_cases hall : ∀ z, d z + a' (q' z) < n / 2
      · exact h2 V G u v q' hTF hn h4 hnot3 he8 hD hmom hα hdeg hmin hsum huv hduv hdu5
          h4e hmax hsumR hR2 hER50 hER47 hRnb hu' hv' hpal' hq' hsplit' h75'
          hm32 hm21 hm10 hpos3 he11196 hR3451 h4A hall
      · push Not at hall
        obtain ⟨z, hz⟩ := hall
        have hzcut := two_block_cut_q G q' hTF hn hdeg hq' z (by simpa [n, Fs', bEs'] using hsplit' z) hz
        exact h3 V G u v q' hTF hn h4 hnot3 he8 hD hmom hα hdeg hmin hsum huv hduv hdu5
          h4e hmax hsumR hR2 hER50 hER47 hRnb hu' hv' hpal' hq' hsplit' h75'
          hm32 hm21 hm10 hpos3 he11196 hR3451 h4A ⟨z, hz, hzcut⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
