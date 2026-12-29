import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
Splitting the palette at the second endpoint gives a five-cell matrix.
The degree caps on its two neighborhood rows come from maximality of the
degree sum. Cauchy–Schwarz bounds the squared row sums by the degree moment.
The numerical step strengthens the lower bound on the edge count between
the neighborhoods. The remaining graph step uses this bound and retains
the cuts from splitting at arbitrary vertices.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

private def fiber {V K : Type} [Fintype V] [DecidableEq K] (p : V → K) (i : K) : Finset V :=
  Finset.univ.filter (fun x => p x = i)

/-- The entry counts ordered adjacent pairs from block `i` to block `j`. -/
private def blockEdges {V K : Type} [Fintype V] [DecidableEq K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → K) (i j : K) : ℕ :=
  ∑ x ∈ fiber p i, ((fiber p j).filter (G.Adj x)).card

/-- Every vector of block weights with enough mass has too many edges. -/
private def CutFloor {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) : Prop :=
  (∀ x y, G.Adj x y → p x ≠ p y) ∧
  ∀ w : K → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ i, (fiber p i).card * w i →
    (Fintype.card V : ℚ) ^ 2 < 25 * ∑ i, ∑ j, blockEdges G p i j * w i * w j

private lemma sum_blocks {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (p : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ fiber p i, f x :=
  (Finset.sum_fiberwise_of_maps_to (g := p) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private def CoreBounds {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Prop :=
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := remainder G u v
    G.CliqueFree 3 ∧ 12 ≤ n ∧ G.Colorable 4 ∧ ¬ G.Colorable 3 ∧
    n ^ 2 < 9 * e ∧ 8 * e ≤ n ^ 2 ∧
    2 * (∑ x, d x ^ 2) ≤ n * e ∧
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e ∧
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
    (∀ x, 1000 * d x < 312 * n) ∧ (∃ x, 4 * d x ≤ n) ∧
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) ∧
    G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
    d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
    9 * R.ncard < 5 * n ∧ 1000 * E R < 47 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2

private def SparseHalf {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private def splitColor {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → Fin 4) (z x : V) : Fin 4 × Bool :=
  (q x, decide (G.Adj z x))

private def Palette {V : Type} (G : SimpleGraph V) (a b : V) (q : V → Fin 4) : Prop :=
  (∀ x, G.Adj a x ↔ q x = q b) ∧
  (∀ x, G.Adj b x → q x = q a) ∧
  ∀ i, i ≠ q b → ∃ x ∈ remainder G a b, q x = i

private lemma row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i : K) :
    ∑ j, blockEdges G p i j = ∑ x ∈ fiber p i, (G.neighborSet x).ncard := by
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ncard_neighborSet_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact (sum_blocks p (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm

private lemma entry_bound {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i j : K) :
    blockEdges G p i j ≤ (fiber p i).card * (fiber p j).card := by
  unfold blockEdges
  simpa using Finset.sum_le_sum (s := fiber p i)
    (fun x _ => Finset.card_filter_le (fiber p j) (G.Adj x))

private lemma entry_symm {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i j : K) :
    blockEdges G p i j = blockEdges G p j i := by
  simp only [blockEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · exact by simp [h, show ¬ G.Adj y x from fun h' => h h'.symm]

private lemma fiberRestricted {V K : Type} [Fintype V] [DecidableEq K] (p : V → K)
    (T : Finset K) (i : K) (hi : i ∈ T) :
    (Finset.univ.filter (fun x => p x ∈ T)).filter (fun x => p x = i) = fiber p i := by
  ext x
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h ▸ hi, h⟩⟩

private lemma restrictedEdges {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (T : Finset K) :
    (∑ i ∈ T, ∑ j ∈ T, blockEdges G p i j) =
      2 * (G.induce {x | p x ∈ T}).edgeSet.ncard := by
  let S := Finset.univ.filter (fun x => p x ∈ T)
  have hS : (S : Set V) = {x | p x ∈ T} := by ext x; simp [S]
  rw [← hS, two_mul_induce_edgeSet_ncard]
  have split (f : V → ℕ) : (∑ x ∈ S, f x) = ∑ i ∈ T, ∑ x ∈ fiber p i, f x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (s := S) (t := T)
      (fun x hx => (Finset.mem_filter.mp hx).2) f]
    exact Finset.sum_congr rfl (fun i hi => by rw [fiberRestricted p T i hi])
  rw [split (fun x => (S.filter (G.Adj x)).card)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact (split (fun y => if G.Adj x y then 1 else 0)).symm

/-- A numerical lower bound for the edges between the two neighborhood cells. -/
def H1 : Prop :=
  ∀ (n e r m : ℕ) (cu cv : Fin 4)
    (a : Fin 4 × Bool → ℕ) (b : (Fin 4 × Bool) → (Fin 4 × Bool) → ℕ),
    let A := (cv, false)
    let B := (cu, true)
    let T := Finset.univ.filter (fun i : Fin 4 × Bool => i.1 ≠ cv ∧ i.2 = false)
    let row := fun i => ∑ j, b i j
    let er := ∑ i ∈ T, ∑ j ∈ T, b i j
    cu ≠ cv → 12 ≤ n → 41 * n < 250 * a A → a A ≤ a B →
    a A + a B + r = n → n ≤ 2 * r → 9 * r < 5 * n →
    (∑ i, a i) = n → (∀ i, i.2 = true → i.1 ≠ cu → a i = 0) →
    (∀ j, j ≠ cv → 0 < a (j, false)) →
    (∀ j, 8 * (a (j, false) + a (j, true)) < 3 * n) →
    (∀ i j, b i j = b j i ∧ b i j ≤ a i * a j) →
    (∀ i j, i.1 = j.1 → b i j = 0) →
    (∑ i, row i) = 2 * e → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    4 * e ≤ n * (a A + a B) →
    (∀ i, 1000 * row i ≤ 312 * n * a i) →
    row A ≤ a A * a B → row B ≤ a A * a B →
    n ^ 2 < 25 * er → 1000 * er < 94 * n ^ 2 →
    (∃ k : Fin 4 × Bool → ℕ, (∑ i, k i) = m ∧ ∀ i, row i ^ 2 ≤ a i * k i) →
    2 * m ≤ n * e → 11240 * m + 931 * n ^ 3 < 14163 * n * e →
    (∀ w : Fin 4 × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, a i * w i → (n : ℚ)^2 < 25 * ∑ i, ∑ j, b i j * w i * w j) →
    n ^ 2 < 75 * b A B

/-- Graph case with the strengthened density between the neighborhoods. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let Fs := fun z i => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
    let bEs := fun z i j => ∑ x ∈ Fs z i, ((Fs z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x, G.Adj u x ↔ q x = q v) → (∀ x, G.Adj v x → q x = q u) →
    (∀ i, i ≠ q v → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    n ^ 2 < 75 * bEs v (q v, false) (q u, true) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hnum hgraph V _ _ G _ u v q n e N d E R F bE Fs bEs
    hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum huv hduv h41 h4e hmax
    hsumR hR2 hER50 hR59 hER47 hRnb hu hv hpal hq _hf hsplit
  classical
  let p := splitColor G q v
  let a := fun i => (fiber p i).card
  let b := blockEdges G p
  let A : Fin 4 × Bool := (q v, false)
  let B : Fin 4 × Bool := (q u, true)
  let T := Finset.univ.filter (fun i : Fin 4 × Bool => i.1 ≠ q v ∧ i.2 = false)
  have hneq : q u ≠ q v := hq _ _ huv
  have hA (x : V) : p x = A ↔ G.Adj u x := by
    constructor
    · intro hx
      exact (hu x).mpr (congrArg Prod.fst hx)
    · intro hx
      have hnv : ¬ G.Adj v x := fun hh => not_adj_of_cliqueFree_three hTF huv hh hx
      simp [p, A, splitColor, (hu x).mp hx, hnv]
  have hB (x : V) : p x = B ↔ G.Adj v x := by
    constructor
    · intro hx
      simpa [p, B, splitColor] using congrArg Prod.snd hx
    · intro hx
      simp [p, B, splitColor, hv x hx, hx]
  have ha : a A = d u := by
    change (fiber p A).card = (G.neighborSet u).ncard
    rw [ncard_neighborSet_eq_card_filter]
    congr 1
    ext x
    simp [fiber, hA]
  have hb : a B = d v := by
    change (fiber p B).card = (G.neighborSet v).ncard
    rw [ncard_neighborSet_eq_card_filter]
    congr 1
    ext x
    simp [fiber, hB]
  have hT : {x | p x ∈ T} = R := by
    ext x
    simp [T, p, splitColor, R, N, SimpleGraph.mem_neighborSet, hu]
  have hs : ∀ z, CutFloor G (splitColor G q z) :=
    fun z => ⟨fun x y hxy h => hq x y hxy (congrArg Prod.fst h), hsplit z⟩
  have hnum' : n ^ 2 < 75 * b A B := by
    apply hnum n e R.ncard (∑ x, d x ^ 2) (q u) (q v) a b hneq hn
    · change 41 * n < 250 * a A
      rwa [ha]
    · change a A ≤ a B
      rwa [ha, hb]
    · change a A + a B + R.ncard = n
      rwa [ha, hb]
    · exact hR2
    · exact hR59
    · simpa [a, n] using (sum_blocks p (fun _ => (1 : ℕ))).symm
    · intro i hi hne
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      have hadj : G.Adj v x := by
        simpa [p, splitColor, hi] using congrArg Prod.snd hh
      exact hne ((congrArg Prod.fst hh).symm.trans (hv x hadj))
    · intro j hj
      obtain ⟨x, hx, hqj⟩ := hpal j hj
      have hmem : p x ∈ T := by
        rw [← hT] at hx
        exact hx
      have hnv : ¬ G.Adj v x := by
        simpa [p, splitColor] using (Finset.mem_filter.mp hmem).2.2
      apply Finset.card_pos.mpr
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [p, splitColor, hqj, hnv]
    · intro j
      let C := Finset.univ.filter (fun x => q x = j)
      have hC : G.IsIndepSet (C : Set V) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro x hx y hy _ hxy
        have hx' : q x = j := by simpa [C] using hx
        have hy' : q y = j := by simpa [C] using hy
        exact hq _ _ hxy (hx'.trans hy'.symm)
      have hsplitC : (fiber p (j, false)) ∪ (fiber p (j, true)) = C := by
        ext x
        by_cases hx : G.Adj v x <;> simp [fiber, p, splitColor, C, hx]
      have hdj : Disjoint (fiber p (j, false)) (fiber p (j, true)) := by
        apply Finset.disjoint_left.mpr
        intro x h1 h2
        have h := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        exact Bool.false_ne_true (congrArg Prod.snd h)
      have hc := hα (C : Set V) hC
      rw [Set.ncard_coe_finset, ← hsplitC, Finset.card_union_of_disjoint hdj] at hc
      exact hc
    · intro i j
      exact ⟨entry_symm G p i j, entry_bound G p i j⟩
    · intro i j hij
      unfold b blockEdges
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
      exact hq x y hxy ((congrArg Prod.fst (Finset.mem_filter.mp hx).2).trans
        (hij.trans (congrArg Prod.fst (Finset.mem_filter.mp hy).2).symm))
    · simp_rw [b, row_eq]
      rw [← sum_blocks, ← two_mul_edgeSet_ncard G]
    · exact he9
    · exact he8
    · change 4 * e ≤ n * (a A + a B)
      rwa [ha, hb]
    · intro i
      simp only [b, row_eq]
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _x ∈ fiber p i, 312 * n :=
          Finset.sum_le_sum fun x _ => (hdeg x).le
        _ = _ := by simp [a, mul_comm]
    · change (∑ j, b A j) ≤ a A * a B
      simp only [b, row_eq, hb]
      calc
        _ ≤ ∑ _x ∈ fiber p A, d v := Finset.sum_le_sum fun x hx => by
          change d x ≤ d v
          have h := hmax u x ((hA x).mp (Finset.mem_filter.mp hx).2)
          omega
        _ = _ := by simp [a]
    · change (∑ j, b B j) ≤ a A * a B
      simp only [b, row_eq, ha]
      calc
        _ ≤ ∑ _x ∈ fiber p B, d u := Finset.sum_le_sum fun x hx => by
          change d x ≤ d u
          have h := hmax v x ((hB x).mp (Finset.mem_filter.mp hx).2)
          omega
        _ = _ := by simp [a, mul_comm]
    · change n ^ 2 < 25 * (∑ i ∈ T, ∑ j ∈ T, b i j)
      rw [show b = blockEdges G p from rfl, restrictedEdges, hT]
      change n ^ 2 < 25 * (2 * E R)
      omega
    · change 1000 * (∑ i ∈ T, ∑ j ∈ T, b i j) < 94 * n ^ 2
      rw [show b = blockEdges G p from rfl, restrictedEdges, hT]
      change 1000 * (2 * E R) < 94 * n ^ 2
      omega
    · refine ⟨fun i => ∑ x ∈ fiber p i, d x ^ 2, (sum_blocks p _).symm, fun i => ?_⟩
      simp only [b, row_eq]
      exact sq_sum_le_card_mul_sum_sq
    · exact hD
    · exact hmom
    · exact (hs v).2
  exact hgraph V G u v q hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum huv hduv h41 h4e
    hmax hsumR hR2 hER50 hR59 hER47 hRnb hu hv hpal hq hsplit hnum'

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
