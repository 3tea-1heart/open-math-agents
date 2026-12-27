import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R1.H2.R1.H3.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R1.H2.R1.H3
-- Credit: @Aranduil

/-!
# Smaller graphs and maximal independent rows for the order-22 cut

Write a for the independence number, either six or seven here.
If a = 6, deleting closed neighbourhoods and summing the resulting
lower bounds on ordered edge counts forces a vertex of degree six.
For either value of a, whenever there is a vertex of degree a, take
its neighbours as the new independent set and set that vertex aside.
The remaining graph has just 15 or 14 vertices respectively. The third
case has seven independent vertices, maximum degree at most six and
no vertex to set aside.

Each hypothesis only uses a triangle-free graph on the residual set R
and a family of maximal independent subsets of R, indexed by A.
Saturation supplies the covering conditions. A vertex set aside is
adjacent to all rows and contributes one extra vote for color false.
Thus a fixed residual coloring costs the monochromatic edges in R plus
the sum of row minima. All costs in the statements count both directions.
No enumeration is assumed in the proof of the reduction.

The final step builds a full coloring and restricts it back to the
complement of the particular independent set supplied by the parent.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1

variable {W A K R : Finset (Fin 25)} {G : SimpleGraph (Fin 25)}

/-- Six rows on fifteen vertices, with one extra common neighbour. -/
def H1 : Prop :=
  ∀ (R A : Finset (Fin 25)), R.card = 15 → A.card = 6 → Disjoint R A →
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∀ row : Fin 25 → Finset (Fin 25),
    (∀ i ∈ A, row i ⊆ R ∧ 4 ≤ (row i).card + 1 ∧ (row i).card + 1 ≤ 6 ∧
      (∀ x ∈ row i, ∀ y ∈ row i, ¬ G.Adj x y) ∧
      (∀ x ∈ R, x ∉ row i → ∃ y ∈ row i, G.Adj x y)) →
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ G.Adj x y →
      (∃ z ∈ R, G.Adj x z ∧ G.Adj y z) ∨ (∃ i ∈ A, x ∈ row i ∧ y ∈ row i)) →
    (∀ x ∈ R,
      let d := (R.filter (G.Adj x)).card + (A.filter fun i => x ∈ row i).card
      4 ≤ d ∧ d ≤ 6) →
    (∀ U ⊆ R, (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) →
      U.card + 1 ≤ 6 ∧ U.card + (A.filter fun i => Disjoint U (row i)).card ≤ 6) →
    ∃ c : Fin 25 → Bool,
      (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min ((∑ y ∈ row i, if c y = false then 1 else (0 : ℕ)) + 1)
          (∑ y ∈ row i, if c y = true then 1 else (0 : ℕ))) ≤ 34

/-- Seven rows on fourteen vertices, with one extra common neighbour. -/
def H2 : Prop :=
  ∀ (R A : Finset (Fin 25)), R.card = 14 → A.card = 7 → Disjoint R A →
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∀ row : Fin 25 → Finset (Fin 25),
    (∀ i ∈ A, row i ⊆ R ∧ 4 ≤ (row i).card + 1 ∧ (row i).card + 1 ≤ 7 ∧
      (∀ x ∈ row i, ∀ y ∈ row i, ¬ G.Adj x y) ∧
      (∀ x ∈ R, x ∉ row i → ∃ y ∈ row i, G.Adj x y)) →
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ G.Adj x y →
      (∃ z ∈ R, G.Adj x z ∧ G.Adj y z) ∨ (∃ i ∈ A, x ∈ row i ∧ y ∈ row i)) →
    (∀ x ∈ R,
      let d := (R.filter (G.Adj x)).card + (A.filter fun i => x ∈ row i).card
      4 ≤ d ∧ d ≤ 7) →
    (∀ U ⊆ R, (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) →
      U.card + 1 ≤ 7 ∧ U.card + (A.filter fun i => Disjoint U (row i)).card ≤ 7) →
    ∃ c : Fin 25 → Bool,
      (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min ((∑ y ∈ row i, if c y = false then 1 else (0 : ℕ)) + 1)
          (∑ y ∈ row i, if c y = true then 1 else (0 : ℕ))) ≤ 34

/-- Seven pairwise intersecting rows on fifteen vertices, all degrees at most six. -/
def H3 : Prop :=
  ∀ (R A : Finset (Fin 25)), R.card = 15 → A.card = 7 → Disjoint R A →
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∀ row : Fin 25 → Finset (Fin 25),
    (∀ i ∈ A, row i ⊆ R ∧ 4 ≤ (row i).card ∧ (row i).card ≤ 6 ∧
      (∀ x ∈ row i, ∀ y ∈ row i, ¬ G.Adj x y) ∧
      (∀ x ∈ R, x ∉ row i → ∃ y ∈ row i, G.Adj x y)) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ y ∈ row i, y ∈ row j) →
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ G.Adj x y →
      (∃ z ∈ R, G.Adj x z ∧ G.Adj y z) ∨ (∃ i ∈ A, x ∈ row i ∧ y ∈ row i)) →
    (∀ x ∈ R,
      let d := (R.filter (G.Adj x)).card + (A.filter fun i => x ∈ row i).card
      4 ≤ d ∧ d ≤ 6) →
    (∀ U ⊆ R, (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) →
      U.card ≤ 7 ∧ U.card + (A.filter fun i => Disjoint U (row i)).card ≤ 7) →
    ∃ c : Fin 25 → Bool,
      (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min ((∑ y ∈ row i, if c y = false then 1 else (0 : ℕ)))
          (∑ y ∈ row i, if c y = true then 1 else (0 : ℕ))) ≤ 34

-- Compare the full-vertex version in the reduction by @mucoucah.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db71727b2c4e3af911597d09650842e49f664593/reductions/Erdos23.erdos_23.variants.n5.R1.lean#L655-L704
/-- Saturation in W forces a common neighbour, even though the graph
    outside W has been padded with three isolated vertices. -/
lemma common_in (ht : G.CliqueFree 3)
    (support : ∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W)
    (maximal : ∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = G)
    {x y : Fin 25} (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) (miss : ¬ G.Adj x y) :
    ∃ z ∈ W, G.Adj x z ∧ G.Adj y z := by
  by_contra absent
  let H := G ⊔ edge x y
  have wrong {z} (xz : H.Adj x z) (yz : H.Adj y z) : False := by
    have oldx : G.Adj x z := by
      simpa [H, edge_adj, ne, yz.ne, yz.ne.symm] using xz
    have oldy : G.Adj y z := by
      simpa [H, edge_adj, ne, Ne.symm ne, xz.ne, xz.ne.symm] using yz
    exact absent ⟨z, (support _ _ oldx).2, oldx, oldy⟩
  have old {a b c} (ab : H.Adj a b) (ac : H.Adj a c) (bc : H.Adj b c) : G.Adj a b := by
    simp only [H, sup_adj, edge_adj] at ab
    rcases ab with h | h
    · exact h
    rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (wrong ac bc).elim
    · exact (wrong bc ac).elim
  have free : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp h
    exact ht _ (is3Clique_triple_iff.mpr ⟨old ab ac bc, old ac ab bc.symm, old bc ab.symm ac.symm⟩)
  have supH (i j) (h : H.Adj i j) : i ∈ W ∧ j ∈ W := by
    simp only [H, sup_adj, edge_adj] at h
    rcases h with e|e
    · exact support _ _ e
    rcases e.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  have new : H.Adj x y := by simp [H, edge_adj, ne]
  rw [maximal H le_sup_left free supH] at new
  exact miss new

/-- Restrict an arbitrary full coloring to the complement of the originally
    specified independent set and reoptimize its rows. -/
lemma project (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (c : Fin 25 → Bool)
    (bound : (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else (0 : ℕ)) ≤ 34) :
    let B := W \ A
    ∃ S ∈ B.powerset,
      let b (i : Fin 25) := decide (i ∈ S)
      let count (i : Fin 25) (t : Bool) :=
        ∑ j ∈ B, if G.Adj i j ∧ b j = t then 1 else (0 : ℕ)
      (∑ i ∈ B, ∑ j ∈ B, if G.Adj i j ∧ b i = b j then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min (count i false) (count i true)) ≤ 34 := by
  intro B
  let S := B.filter fun i => c i = true
  refine ⟨S, mem_powerset.mpr (filter_subset _ _), ?_⟩
  intro b count
  have eq (i) (hi : i ∈ B) : b i = c i := by simp [b, S, hi]
  let f (i j : Fin 25) : ℕ := if G.Adj i j ∧ c i = c j then 1 else 0
  have sym (i j) : f i j = f j i := by simp only [f, G.adj_comm i j, eq_comm]
  have z : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 := by
    intro i hi j hj
    simp [f, ind i hi j hj]
  refine le_trans ?_ ((split_sum sub f sym z).symm.trans_le bound)
  apply Nat.add_le_add
  · apply le_of_eq
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [f, eq i hi, eq j hj]
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun i _ => ?_
  have h : (∑ j ∈ B, f i j) = count i (c i) := by
    unfold count
    refine sum_congr rfl fun j hj => ?_
    simp only [f, eq j hj, eq_comm]
  change _ ≤ ∑ j ∈ B, f i j
  rw [h]
  cases c i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The extra vertex, if present, is given color false. Its entire
    contribution appears as a single offset in each row. -/
lemma lift_cut (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (part : W \ A = R ∪ K) (dis : Disjoint R K)
    (link : ∀ z ∈ K, ∀ x ∈ W, G.Adj z x ↔ x ∈ A)
    (c : Fin 25 → Bool)
    (good : (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min ((∑ y ∈ R.filter (G.Adj i), if c y = false then 1 else (0 : ℕ)) + K.card)
          (∑ y ∈ R.filter (G.Adj i), if c y = true then 1 else (0 : ℕ))) ≤ 34) :
    ∃ b : Fin 25 → Bool,
      (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y ∧ b x = b y then 1 else (0 : ℕ)) ≤ 34 := by
  let f (x : Fin 25) := if x ∈ K then false else c x
  have fr (x) (hx : x ∈ R) : f x = c x := if_neg (disjoint_left.mp dis hx)
  have no (z) (hz : z ∈ K) (x) (hx : x ∈ R ∪ K) : ¬ G.Adj z x := by
    obtain ⟨hw,ha⟩ := mem_sdiff.mp (show x ∈ W \ A by rwa [part])
    exact fun e => ha ((link z hz x hw).mp e)
  let g (x y : Fin 25) := if G.Adj x y ∧ f x = f y then 1 else (0 : ℕ)
  have bulk : (∑ x ∈ R ∪ K, ∑ y ∈ R ∪ K, g x y) =
      (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) := by
    rw [sum_union dis, sum_eq_zero (s := K) (fun x hx =>
      sum_eq_zero fun y hy => by simp [g, no x hx y hy]), add_zero]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_union dis, sum_eq_zero (s := K) (fun y hy => by
      simp [g, show ¬ G.Adj x y from fun e => no y hy x (mem_union_left _ hx) e.symm]), add_zero]
    refine sum_congr rfl fun y hy => ?_
    simp only [g,fr x hx, fr y hy]
  have entry (i) (hi : i ∈ A) (t : Bool) :
      (∑ j ∈ R ∪ K, if G.Adj i j ∧ f j = t then 1 else (0 : ℕ)) =
      (∑ j ∈ R.filter (G.Adj i), if c j = t then 1 else (0 : ℕ)) +
        (if t then 0 else K.card) := by
    rw [sum_union dis, sum_filter]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun j hj => ?_
      simp only [fr j hj, ite_and]
    · have h (j) (hj : j ∈ K) : G.Adj i j := ((link j hj i (sub hi)).mpr hi).symm
      cases t
      · conv_rhs => rw [← mul_one K.card, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun j hj => by simp [h j hj,f,hj]
      · exact sum_eq_zero fun j hj => by simp [f,hj]
  obtain ⟨b,hb⟩ := optimal_extension sub ind f
  refine ⟨b, hb.trans_le ?_⟩
  rw [part, bulk]
  refine le_trans (Nat.add_le_add_left ?_ _) good
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun i hi => ?_
  simp only [entry i hi]
  simp

/-- Count the vertices of either other part that may join an
    independent set in the residual graph. -/
lemma enlarge (best : ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ A.card)
    {U V : Finset (Fin 25)} (su : U ⊆ W) (sv : V ⊆ W) (dis : Disjoint U V)
    (fu : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (fv : ∀ x ∈ V, ∀ y ∈ V, ¬ G.Adj x y)
    (sep : ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y) : U.card + V.card ≤ A.card := by
  rw [← card_union_of_disjoint dis]
  apply best _ (union_subset su sv)
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact fu _ hx _ hy
  · exact sep _ hx _ hy
  · exact fun edge => sep _ hy _ hx edge.symm
  · exact fv _ hx _ hy

lemma enlarged_bounds
    (best : ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ A.card)
    (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (part : W \ A = R ∪ K) (dis : Disjoint R K)
    (link : ∀ z ∈ K, ∀ x ∈ W, G.Adj z x ↔ x ∈ A)
    (U : Finset (Fin 25)) (su : U ⊆ R) (fu : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) :
    U.card + K.card ≤ A.card ∧
    U.card + (A.filter fun i => Disjoint U (R.filter (G.Adj i))).card ≤ A.card := by
  have sr : R ⊆ W \ A := by rw [part]; exact subset_union_left
  have sk : K ⊆ W \ A := by rw [part]; exact subset_union_right
  have uw := su.trans sr
  have sw : U ⊆ W := uw.trans sdiff_subset
  constructor
  · refine enlarge best sw (sk.trans sdiff_subset) (dis.mono_left su) ?_ ?_ ?_
    · exact fu
    · exact fun x hx y hy e => (mem_sdiff.mp (sk hy)).2
        ((link x hx y (mem_sdiff.mp (sk hy)).1).mp e)
    · exact fun x hx y hy e => (mem_sdiff.mp (uw hx)).2 ((link y hy x (sw hx)).mp e.symm)
  · refine enlarge best sw ((filter_subset _ _).trans sub) ?_ fu ?_ ?_
    · exact disjoint_left.mpr fun x hx h => (mem_sdiff.mp (uw hx)).2 (mem_filter.mp h).1
    · exact fun x hx y hy => ind x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    · exact fun x hx y hy e => disjoint_left.mp (mem_filter.mp hy).2 hx
        (mem_filter.mpr ⟨su hx, e.symm⟩)

lemma row_conditions
    (ht : G.CliqueFree 3)
    (support : ∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W)
    (maximal : ∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = G)
    (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (part : W \ A = R ∪ K) (dis : Disjoint R K)
    (link : ∀ z ∈ K, ∀ x ∈ W, G.Adj z x ↔ x ∈ A)
    {cap : ℕ} (degs : ∀ x ∈ W, 4 ≤ (W.filter (G.Adj x)).card ∧ (W.filter (G.Adj x)).card ≤ cap) :
    let row := fun i => R.filter (G.Adj i)
    (∀ i ∈ A, row i ⊆ R ∧ 4 ≤ (row i).card + K.card ∧ (row i).card + K.card ≤ cap ∧
      (∀ x ∈ row i, ∀ y ∈ row i, ¬ G.Adj x y) ∧
      (∀ x ∈ R, x ∉ row i → ∃ y ∈ row i, G.Adj x y)) ∧
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → K.card = 0 → ∃ y ∈ row i, y ∈ row j) ∧
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ G.Adj x y →
      (∃ z ∈ R, G.Adj x z ∧ G.Adj y z) ∨ (∃ i ∈ A, x ∈ row i ∧ y ∈ row i)) ∧
    (∀ x ∈ R,
      let d := (R.filter (G.Adj x)).card + (A.filter fun i => x ∈ row i).card
      4 ≤ d ∧ d ≤ cap) := by
  intro row
  have sr : R ⊆ W \ A := by rw [part]; exact subset_union_left
  have sk : K ⊆ W \ A := by rw [part]; exact subset_union_right
  have rs : R ⊆ W := sr.trans sdiff_subset
  have away (x) (hx : x ∈ R) : x ∉ A := (mem_sdiff.mp (sr hx)).2
  have none (x) (hx : x ∈ R) (z) (hz : z ∈ K) : ¬ G.Adj x z :=
    fun e => away x hx ((link z hz x (rs hx)).mp e.symm)
  have toR (x) (hx : x ∈ R) (z) (hz : z ∈ W) (na : z ∉ A) (e : G.Adj x z) : z ∈ R := by
    have mem : z ∈ R ∪ K := part ▸ (mem_sdiff.mpr ⟨hz,na⟩ : z ∈ W \ A)
    exact (mem_union.mp mem).resolve_right (fun hk => none x hx z hk e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have total : W.filter (G.Adj i) = row i ∪ K := by
      ext z
      simp only [mem_filter,row,mem_union]
      constructor
      · rintro ⟨hz,e⟩
        have mem : z ∈ W \ A := mem_sdiff.mpr ⟨hz, fun ha => ind i hi z ha e⟩
        rw [part] at mem
        exact (mem_union.mp mem).imp_left fun a => ⟨a,e⟩
      · rintro (⟨hz,e⟩|hz)
        · exact ⟨rs hz,e⟩
        · exact ⟨(mem_sdiff.mp (sk hz)).1, ((link z hz i (sub hi)).mpr hi).symm⟩
    have deg := degs i (sub hi)
    rw [total, card_union_of_disjoint (dis.mono_left (filter_subset _ _))] at deg
    refine ⟨filter_subset _ _, deg.1, deg.2, neighborhood_independent ht i, ?_⟩
    intro x hx miss
    have ne : i ≠ x := fun e => away x hx (e ▸ hi)
    have non : ¬ G.Adj i x := fun e => miss (mem_filter.mpr ⟨hx,e⟩)
    obtain ⟨z,hz,iz,xz⟩ := common_in ht support maximal (sub hi) (rs hx) ne non
    have zr := toR x hx z hz (fun h => ind i hi z h iz) xz
    exact ⟨z,mem_filter.mpr ⟨zr,iz⟩,xz⟩
  · intro i hi j hj ne empty
    obtain ⟨z,hz,iz,jz⟩ := common_in ht support maximal (sub hi) (sub hj) ne (ind i hi j hj)
    have zr : z ∈ W \ A := mem_sdiff.mpr ⟨hz,fun ha => ind i hi z ha iz⟩
    rw [part, card_eq_zero.mp empty, union_empty] at zr
    exact ⟨z,mem_filter.mpr ⟨zr,iz⟩,mem_filter.mpr ⟨zr,jz⟩⟩
  · intro x hx y hy ne miss
    obtain ⟨z,hz,xz,yz⟩ := common_in ht support maximal (rs hx) (rs hy) ne miss
    by_cases za : z ∈ A
    · exact .inr ⟨z,za,mem_filter.mpr ⟨hx,xz.symm⟩,mem_filter.mpr ⟨hy,yz.symm⟩⟩
    · exact .inl ⟨z,toR x hx z hz za xz,xz,yz⟩
  · intro x hx
    have total : W.filter (G.Adj x) = R.filter (G.Adj x) ∪ A.filter fun i => x ∈ row i := by
      ext z
      simp only [mem_filter,row,mem_union]
      constructor
      · rintro ⟨hz,e⟩
        by_cases za : z ∈ A
        · exact .inr ⟨za,hx,e.symm⟩
        · exact .inl ⟨toR x hx z hz za e,e⟩
      · rintro (⟨hz,e⟩|⟨hz,_,e⟩)
        · exact ⟨rs hz,e⟩
        · exact ⟨sub hz,e.symm⟩
    have deg := degs x (rs hx)
    have sep : Disjoint R A := disjoint_left.mpr away
    rw [total, card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))] at deg
    exact deg

lemma apply_rows
    (ht : G.CliqueFree 3)
    (support : ∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W)
    (maximal : ∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = G)
    (best : ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ A.card)
    (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (ks : K ⊆ W \ A)
    (link : ∀ z ∈ K, ∀ x ∈ W, G.Adj z x ↔ x ∈ A)
    {cap : ℕ} (degs : ∀ x ∈ W, 4 ≤ (W.filter (G.Adj x)).card ∧ (W.filter (G.Adj x)).card ≤ cap)
    (rsize asize hubs : ℕ)
    (size : W.card = 22) (na : A.card = asize) (nk : K.card = hubs)
    (nr : 22 - asize - hubs = rsize)
    (solve :
    ∀ (R A : Finset (Fin 25)), R.card = rsize → A.card = asize → Disjoint R A →
        ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∀ row : Fin 25 → Finset (Fin 25),
        (∀ i ∈ A, row i ⊆ R ∧ 4 ≤ (row i).card + hubs ∧ (row i).card + hubs ≤ cap ∧
          (∀ x ∈ row i, ∀ y ∈ row i, ¬ G.Adj x y) ∧
          (∀ x ∈ R, x ∉ row i → ∃ y ∈ row i, G.Adj x y)) →
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → hubs = 0 → ∃ y ∈ row i, y ∈ row j) →
        (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ G.Adj x y →
          (∃ z ∈ R, G.Adj x z ∧ G.Adj y z) ∨ (∃ i ∈ A, x ∈ row i ∧ y ∈ row i)) →
        (∀ x ∈ R,
          let d := (R.filter (G.Adj x)).card + (A.filter fun i => x ∈ row i).card
          4 ≤ d ∧ d ≤ cap) →
        (∀ U ⊆ R, (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) →
          U.card + hubs ≤ asize ∧ U.card + (A.filter fun i => Disjoint U (row i)).card ≤ asize) →
        ∃ c : Fin 25 → Bool,
          (∑ x ∈ R, ∑ y ∈ R, if G.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
            2 * (∑ i ∈ A, min ((∑ y ∈ row i, if c y = false then 1 else (0 : ℕ)) + hubs)
              (∑ y ∈ row i, if c y = true then 1 else (0 : ℕ))) ≤ 34
    ) :
    ∃ b : Fin 25 → Bool,
      (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y ∧ b x = b y then 1 else (0 : ℕ)) ≤ 34 := by
  let R := (W \ A) \ K
  have part : W \ A = R ∪ K := (sdiff_union_of_subset ks).symm
  have dis : Disjoint R K := sdiff_disjoint
  have card : R.card = rsize := by
    unfold R
    rw [card_sdiff_of_subset ks, card_sdiff_of_subset sub, size, na, nk, nr]
  have sep : Disjoint R A := Disjoint.mono_left sdiff_subset sdiff_disjoint
  have rows := row_conditions ht support maximal sub ind part dis link degs
  obtain ⟨one,two,three,four⟩ := rows
  have five := enlarged_bounds best sub ind part dis link
  rw [← nk, ← na] at solve
  obtain ⟨c,good⟩ := solve R A card rfl sep G ht _ one two three four five
  exact lift_cut sub ind part dis link c good
/- A triangle-free graph on 22 vertices with minimum degree four and
    independence number at most six has a vertex of degree six. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
theorem degree_six (ht : G.CliqueFree 3) (size : W.card = 22)
    (alpha : ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ 6)
    (mind : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card) :
    ∃ i ∈ W, (W.filter (G.Adj i)).card = 6 := by
  let bounded (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (k : ℕ) :=
    ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ k

  let deg (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (i : Fin 25) := (W.filter (G.Adj i)).card
  let arcs (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) := ∑ i ∈ W, deg G W i

  have independent {W : Finset (Fin 25)} (ht : G.CliqueFree 3) (v : Fin 25) :
      ∀ i ∈ W.filter (G.Adj v), ∀ j ∈ W.filter (G.Adj v), ¬ G.Adj i j := by
    intro i hi j hj hij
    exact G.isIndepSet_neighborSet_of_triangleFree ht v
      ((G.mem_neighborSet v i).mpr (mem_filter.mp hi).2)
      ((G.mem_neighborSet v j).mpr (mem_filter.mp hj).2) hij.ne hij

  have outside {W : Finset (Fin 25)} (k : ℕ) (h : bounded G W (k+1)) (v : Fin 25) (hv : v ∈ W) :
      bounded G (W \ insert v (W.filter (G.Adj v))) k := by
    intro U sub free
    have dis (i) (hi : i ∈ U) : i ≠ v ∧ ¬ G.Adj v i := by
      obtain ⟨him, hn⟩ := mem_sdiff.mp (sub hi)
      simp [him] at hn
      exact hn
    have out : v ∉ U := fun hh => (dis v hh).1 rfl
    have hh := h (insert v U)
      (insert_subset hv (sub.trans sdiff_subset)) (by
        intro i hi j hj
        rcases mem_insert.mp hi with rfl | hmi <;> rcases mem_insert.mp hj with rfl | hmj
        · simp
        · exact (dis _ hmj).2
        · exact fun a => (dis _ hmi).2 a.symm
        · exact free _ hmi _ hmj)
    rw [card_insert_of_notMem out] at hh
    omega

  have remove_free {G : SimpleGraph (Fin 25)} {A : Finset (Fin 25)} {W : Finset (Fin 25)} (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
      arcs G W = arcs G (W \ A) + 2 * ∑ i ∈ A, deg G W i := by
    let f (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    have fd (U : Finset (Fin 25)) (i : (Fin 25)) : deg G U i = ∑ j ∈ U, f i j := by simp [deg,f]
    have swap : (∑ i ∈ W \ A, ∑ j ∈ A, f i j) = ∑ j ∈ A, ∑ i ∈ W \ A, f j i := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [f,G.adj_comm i j]
    have eq (S : Finset (Fin 25)) :
        (∑ i ∈ S, ∑ j ∈ W, f i j) =
        (∑ i ∈ S, ∑ j ∈ W \ A, f i j) + ∑ i ∈ S, ∑ j ∈ A, f i j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (sum_sdiff sub).symm
    have z : (∑ i ∈ A, ∑ j ∈ A, f i j) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [f, ind i hi j hj]
    simp only [arcs,fd]
    rw [← sum_sdiff sub (f := fun i => ∑ j ∈ W, f i j), eq, eq A, swap, z]
    omega

  have remove_closed {W : Finset (Fin 25)} (ht : G.CliqueFree 3) (v : Fin 25) (hv : v ∈ W) :
      arcs G W = arcs G (W \ insert v (W.filter (G.Adj v))) +
        2 * ∑ i ∈ W.filter (G.Adj v), deg G W i := by
    let N := W.filter (G.Adj v)
    have vn : v ∈ W \ N := mem_sdiff.mpr ⟨hv, by simp [N]⟩
    have iso : deg G (W \ N) v = 0 := by
      simp only [deg,card_eq_zero]
      ext i
      simp [N]
      exact fun hi hn => hn hi
    have single : arcs G (W \ N) = arcs G ((W \ N) \ {v}) := by
      have e := remove_free (G := G) (singleton_subset_iff.mpr vn) (by simp)
      simpa [iso] using e
    have ss : (W \ N) \ {v} = W \ insert v N := by
      ext i
      simp
      tauto
    rw [remove_free (filter_subset (G.Adj v) W) (independent ht v),single,ss]

  let Stage (G : SimpleGraph (Fin 25)) (k : ℕ) (P : ℕ → ℕ → Prop) :=
    ∀ W : Finset (Fin 25), bounded G W k → P W.card (arcs G W)

  let Local (P : ℕ → ℕ → Prop) (n lo hi d e : ℕ) :=
    lo ≤ d ∧ d ≤ hi ∧ d < n ∧ P (n-(d+1)) e

  let Bound (P : ℕ → ℕ → Prop) (n lo hi D : ℕ) :=
    ∀ s t : ℕ, (∀ d e, Local P n lo hi d e → s*d+t ≤ e+2*(d*d)) →
      s*D+n*t ≤ n*D

  have shift {W : Finset (Fin 25)} {P : ℕ → ℕ → Prop} {k lo hi : ℕ} (ht : G.CliqueFree 3)
      (prev : Stage G k P) (h : bounded G W (k+1))
      (lim : ∀ v ∈ W, lo ≤ deg G W v ∧ deg G W v ≤ hi) :
      (0 < W.card → ∃ d e, Local P W.card lo hi d e) ∧
      Bound P W.card lo hi (arcs G W) := by
    let R (v) := W \ insert v (W.filter (G.Adj v))
    have ok (v : Fin 25) (hv : v ∈ W) : Local P W.card lo hi (deg G W v) (arcs G (R v)) := by
      have sub : insert v (W.filter (G.Adj v)) ⊆ W := insert_subset hv (filter_subset _ _)
      have len : (insert v (W.filter (G.Adj v))).card = deg G W v + 1 :=
        card_insert_of_notMem (by simp)
      have card : (R v).card = W.card - (deg G W v + 1) := by
        unfold R; rw [card_sdiff_of_subset sub,len]
      refine ⟨(lim v hv).1, (lim v hv).2, ?_, ?_⟩
      · have := card_le_card sub; omega
      · rw [← card]
        exact prev _ (outside k h v hv)
    constructor
    · intro hn
      obtain ⟨v,hv⟩ := card_pos.mp hn
      exact ⟨_,_,ok v hv⟩
    intro s t bound
    let d := deg G W
    have sq : (∑ v ∈ W, ∑ i ∈ W.filter (G.Adj v), d i) = ∑ i ∈ W, d i * d i := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [show ∀ v, G.Adj v i ↔ G.Adj i v from fun v => G.adj_comm v i]
      rw [← sum_filter, sum_const, smul_eq_mul]
    have add (v) (hv : v ∈ W) :
        (s*d v+t)+2*(∑ i ∈ W.filter (G.Adj v), d i) ≤ arcs G W+2*(d v*d v) := by
      have le := bound _ _ (ok v hv)
      have eq : arcs G W = arcs G (R v) + 2*(∑ i ∈ W.filter (G.Adj v), d i) :=
        remove_closed ht v hv
      change s*d v+t ≤ arcs G (R v)+2*(d v*d v) at le
      omega
    have all := sum_le_sum add
    simp only [sum_add_distrib, ← mul_sum, sq, sum_const, smul_eq_mul] at all
    exact Nat.le_of_add_le_add_right all

  have advance {P Q : ℕ → ℕ → Prop} {k : ℕ} (ht : G.CliqueFree 3)
      (prev : Stage G k P)
      (step : ∀ n D, (0 < n → ∃ d e, Local P n 0 (k+1) d e) →
        Bound P n 0 (k+1) D → Q n D) : Stage G (k+1) Q := by
    intro W h
    have lim (v) (_ : v ∈ W) : 0 ≤ deg G W v ∧ deg G W v ≤ k+1 :=
      ⟨Nat.zero_le _, h _ (filter_subset _ _) (independent ht v)⟩
    obtain ⟨a,b⟩ := shift ht prev h lim
    exact step _ _ a b

  -- Lower profiles are stated for ordered edges. Each pair (s,t) below
  -- certifies the inequality s*d + t ≤ e + 2*d² for every permitted degree
  -- and every residual ordered edge count e.
  let P0 (n _D : ℕ) := n = 0

  have zero : Stage G 0 P0 := by
    intro W h
    by_contra hn
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    have := h {i} (singleton_subset_iff.mpr hi) (by simp)
    simp at this

  let P1 (n D : ℕ) := n ≤ 2 ∧
    (n = 2 → 2 ≤ D)

  have stage1 (ht : G.CliqueFree 3) : Stage G 1 P1 := by
    refine advance (Q := P1) ht zero ?_
    intro n D possible bound
    unfold P1
    refine ⟨?_,?_⟩
    · by_contra! h
      obtain ⟨d,e,hd⟩ := possible (by omega)
      unfold Local P0 at hd
      omega
    · intro hn
      subst n
      have le := bound 0 2 (by
        intro d e hd
        unfold Local P0 at hd
        have hh : d ≤ 1 := hd.2.1
        interval_cases d <;> omega)
      omega

  let P2 (n D : ℕ) := n ≤ 5 ∧
    (n = 3 → 2 ≤ D) ∧
    (n = 4 → 4 ≤ D) ∧
    (n = 5 → 10 ≤ D)

  have stage2 (ht : G.CliqueFree 3) : Stage G 2 P2 := by
    refine advance (Q := P2) ht (stage1 ht) ?_
    intro n D possible bound
    unfold P2
    refine ⟨?_,?_ , ?_ , ?_⟩
    · by_contra! h
      obtain ⟨d,e,hd⟩ := possible (by omega)
      unfold Local P1 at hd
      omega
    · intro hn
      subst n
      have le := bound 0 2 (by
        intro d e hd
        unfold Local P1 at hd
        have hh : d ≤ 2 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 0 4 (by
        intro d e hd
        unfold Local P1 at hd
        have hh : d ≤ 2 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 0 10 (by
        intro d e hd
        unfold Local P1 at hd
        have hh : d ≤ 2 := hd.2.1
        interval_cases d <;> omega)
      omega

  let P3 (n D : ℕ) := n ≤ 9 ∧
    (n = 6 → 6 ≤ D) ∧
    (n = 7 → 12 ≤ D) ∧
    (n = 8 → 20 ≤ D) ∧
    (n = 9 → 28 ≤ D)

  have stage3 (ht : G.CliqueFree 3) : Stage G 3 P3 := by
    refine advance (Q := P3) ht (stage2 ht) ?_
    intro n D possible bound
    unfold P3
    refine ⟨?_,?_ , ?_ , ?_ , ?_⟩
    · by_contra! h
      obtain ⟨d,e,hd⟩ := possible (by omega)
      unfold Local P2 at hd
      omega
    · intro hn
      subst n
      have le := bound 0 6 (by
        intro d e hd
        unfold Local P2 at hd
        have hh : d ≤ 3 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 0 12 (by
        intro d e hd
        unfold Local P2 at hd
        have hh : d ≤ 3 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 4 10 (by
        intro d e hd
        unfold Local P2 at hd
        have hh : d ≤ 3 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 0 28 (by
        intro d e hd
        unfold Local P2 at hd
        have hh : d ≤ 3 := hd.2.1
        interval_cases d <;> omega)
      omega

  let P4 (n D : ℕ) := n ≤ 14 ∧
    (n = 10 → 20 ≤ D) ∧
    (n = 11 → 30 ≤ D) ∧
    (n = 12 → 40 ≤ D) ∧
    (n = 13 → 52 ≤ D) ∧
    (n = 14 → 60 ≤ D)

  have stage4 (ht : G.CliqueFree 3) : Stage G 4 P4 := by
    refine advance (Q := P4) ht (stage3 ht) ?_
    intro n D possible bound
    unfold P4
    refine ⟨?_,?_ , ?_ , ?_ , ?_ , ?_⟩
    · by_contra! h
      obtain ⟨d,e,hd⟩ := possible (by omega)
      unfold Local P3 at hd
      omega
    · intro hn
      subst n
      have le := bound 0 20 (by
        intro d e hd
        unfold Local P3 at hd
        have hh : d ≤ 4 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 2 24 (by
        intro d e hd
        unfold Local P3 at hd
        have hh : d ≤ 4 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 6 20 (by
        intro d e hd
        unfold Local P3 at hd
        have hh : d ≤ 4 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 7 24 (by
        intro d e hd
        unfold Local P3 at hd
        have hh : d ≤ 4 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 0 60 (by
        intro d e hd
        unfold Local P3 at hd
        have hh : d ≤ 4 := hd.2.1
        interval_cases d <;> omega)
      omega

  let P5 (n D : ℕ) := n ≤ 20 ∧
    (n = 16 → 62 ≤ D) ∧
    (n = 17 → 64 ≤ D)

  have stage5 (ht : G.CliqueFree 3) : Stage G 5 P5 := by
    refine advance (Q := P5) ht (stage4 ht) ?_
    intro n D possible bound
    unfold P5
    refine ⟨?_,?_ , ?_⟩
    · by_contra! h
      obtain ⟨d,e,hd⟩ := possible (by omega)
      unfold Local P4 at hd
      omega
    · intro hn
      subst n
      have le := bound 4 46 (by
        intro d e hd
        unfold Local P4 at hd
        have hh : d ≤ 5 := hd.2.1
        interval_cases d <;> omega)
      omega
    · intro hn
      subst n
      have le := bound 0 64 (by
        intro d e hd
        unfold Local P4 at hd
        have hh : d ≤ 5 := hd.2.1
        interval_cases d <;> omega)
      omega

  /- For the minimum degree four subproblem, an extremal independent set of
      size six can be chosen to be an open neighbourhood. -/

  change bounded G W 6 at alpha
  change ∀ i ∈ W, 4 ≤ deg G W i at mind
  change ∃ i ∈ W, deg G W i = 6
  by_contra! bad
  have lim (v) (hv : v ∈ W) : 4 ≤ deg G W v ∧ deg G W v ≤ 5 := by
    have hi : deg G W v ≤ 6 := alpha _ (filter_subset _ _) (independent ht v)
    exact ⟨mind v hv, by have := bad v hv; omega⟩
  have estimate := (shift ht (stage5 ht) alpha lim).2
  rw [size] at estimate
  have upper : arcs G W ≤ 22 * 5 := by
    have le := sum_le_sum (s := W) (fun v hv => (lim v hv).2)
    simpa only [arcs, sum_const, smul_eq_mul, size] using le
  have lower := estimate 18 22 (by
    intro d e hd
    unfold Local P5 at hd
    have h : d=4 ∨ d=5 := by omega
    rcases h with rfl | rfl <;> omega)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro six seven sparse W size G ht support maximal d D mind _ A sub ind best B lower upper
  have nA : A.card = 6 ∨ A.card = 7 := by
    have eq : B.card = 22 - A.card := by unfold B; rw [card_sdiff_of_subset sub, size]
    omega
  have cap (i) (hi : i ∈ W) : d i ≤ A.card :=
    (best _ (filter_subset _ _) (neighborhood_independent ht i)).1
  suffices ∃ b : Fin 25 → Bool,
      (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y ∧ b x = b y then 1 else (0 : ℕ)) ≤ 34 by
    obtain ⟨b,hb⟩ := this
    exact project sub ind b hb
  by_cases full : ∃ v ∈ W, d v = A.card
  · obtain ⟨v,hv,eq⟩ := full
    let N := W.filter (G.Adj v)
    have len : N.card = A.card := eq
    have maxN (U : Finset (Fin 25)) (su : U ⊆ W) (hu : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) : U.card ≤ N.card := by rw [len]; exact (best U su hu).1
    have ks : {v} ⊆ W \ N := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv, by simp [N]⟩)
    have link : ∀ z ∈ ({v} : Finset _), ∀ x ∈ W, G.Adj z x ↔ x ∈ N := by
      intro z hz x hx
      rw [mem_singleton.mp hz]
      simp [N,hx]
    rcases nA with h|h
    · have degs (x) (hx : x ∈ W) : 4 ≤ d x ∧ d x ≤ 6 := ⟨mind x hx,(cap x hx).trans_eq h⟩
      refine apply_rows ht support maximal maxN (filter_subset _ _)
        (neighborhood_independent ht v) ks link degs 15 6 1 size (len.trans h) rfl rfl ?_
      intro R A r a sep F tri row one _ three four five
      exact six R A r a sep F tri row one three four five
    · have degs (x) (hx : x ∈ W) : 4 ≤ d x ∧ d x ≤ 7 := ⟨mind x hx,(cap x hx).trans_eq h⟩
      refine apply_rows ht support maximal maxN (filter_subset _ _)
        (neighborhood_independent ht v) ks link degs 14 7 1 size (len.trans h) rfl rfl ?_
      intro R A r a sep F tri row one _ three four five
      exact seven R A r a sep F tri row one three four five
  · have card : A.card = 7 := by
      refine nA.resolve_left fun h => ?_
      have alpha : ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ 6 :=
        fun U su hu => (best U su hu).1.trans_eq h
      obtain ⟨v,hv,eq⟩ := degree_six ht size alpha mind
      exact full ⟨v,hv,eq.trans h.symm⟩
    have maxA (U : Finset (Fin 25)) (su : U ⊆ W) (hu : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) : U.card ≤ A.card := (best U su hu).1
    have degs (x) (hx : x ∈ W) : 4 ≤ d x ∧ d x ≤ 6 := by
      have lim := cap x hx
      have neq : d x ≠ A.card := fun e => full ⟨x,hx,e⟩
      exact ⟨mind x hx, by omega⟩
    refine apply_rows (K := ∅) ht support maximal maxA sub ind (empty_subset _)
      (by simp) degs 15 7 0 size card rfl rfl ?_
    intro R A r a sep F tri row one two three four five
    exact sparse R A r a sep F tri row one (fun i hi j hj ne => two i hi j hj ne rfl)
      three four five

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1_H3_R1
