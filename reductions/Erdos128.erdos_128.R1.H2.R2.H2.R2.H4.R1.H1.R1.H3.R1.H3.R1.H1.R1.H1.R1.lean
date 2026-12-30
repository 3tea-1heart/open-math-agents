import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-!
A four-coloring that is constant on the five original blocks has one whole
neighborhood as a color class. The other neighborhood shares its color with
the remainder. Each case also has a cut floor after splitting the four color
classes by any vertex neighborhood.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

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

private lemma blockEdges_weighted {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (p x) * w (p y) else 0) =
      ∑ i : K, ∑ j : K, blockEdges G p i j * w i * w j := by
  rw [sum_blocks p (fun x => ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [sum_blocks p (fun y => if G.Adj _ y then w (p _) * w (p y) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockEdges, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxi : p x = i := (Finset.mem_filter.mp hx).2
  have hyj (y : V) (hy : y ∈ fiber p j) : p y = j := (Finset.mem_filter.mp hy).2
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _y ∈ (fiber p j).filter (G.Adj x), w i * w j := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hxi, hyj y (Finset.mem_filter.mp hy).1]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma cutFloor_of_no_half {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y)
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) : CutFloor G p := by
  refine ⟨hp, ?_⟩
  intro w hw hmass
  have hmass' : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x : V, w (p x) := by
    rw [sum_blocks p (fun x => w (p x))]
    refine hmass.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2.symm
  by_contra! hcost
  rw [← blockEdges_weighted G p w] at hcost
  exact hno (fractional_sparse_half G (w ∘ p) (fun x => hw (p x)) hmass' hcost)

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
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) ∧
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 ∧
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

private lemma colorable_of_palette {V : Type} {G : SimpleGraph V} {q : V → Fin 4}
    (hq : ∀ x y, G.Adj x y → q x ≠ q y)
    {A : Finset (Fin 4)} (hA : ∀ x, q x ∈ A) {k : ℕ} (hk : A.card ≤ k) :
    G.Colorable k := by
  classical
  let c : G.Coloring A := SimpleGraph.Coloring.mk (fun x => ⟨q x, hA x⟩)
    (fun hxy h => hq _ _ hxy (congrArg Subtype.val h))
  exact SimpleGraph.Colorable.mono (by simpa using hk) c.colorable

private lemma palette_cases {V : Type} [Fintype V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) {q : V → Fin 4}
    (hq : ∀ x y, G.Adj x y → q x ≠ q y)
    (hnot3 : ¬ G.Colorable 3) (hnot2 : ¬ (G.induce (remainder G u v)).Colorable 2)
    (hu : ∀ x, G.Adj u x → q x = q v) (hv : ∀ x, G.Adj v x → q x = q u)
    (f : Fin 3 → Fin 4) (hf : ∀ x ∈ remainder G u v, ∃ i, q x = f i) :
    Palette G u v q ∨ Palette G v u q := by
  classical
  let R := remainder G u v
  let A : Finset (Fin 4) := Finset.univ.image (fun x : R => q x)
  have hA (i : Fin 4) : i ∈ A ↔ ∃ x ∈ R, q x = i := by
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]
  have hsmall : A.card ≤ 3 := by
    calc
      A.card ≤ (Finset.univ.image f).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨x, hx, rfl⟩ := (hA i).mp hi
        obtain ⟨j, hj⟩ := hf x hx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩
      _ ≤ 3 := Finset.card_image_le.trans (by simp)
  have hlarge : 3 ≤ A.card := by
    by_contra! h
    apply hnot2
    exact colorable_of_palette (q := fun x : R => q x)
      (fun x y hxy => hq x y hxy) (fun x => (hA (q x)).mpr ⟨x, x.property, rfl⟩)
      (by omega)
  have hmiss : ∃ i : Fin 4, i ∉ A := by
    by_contra! h
    have he : A = Finset.univ := Finset.eq_univ_of_forall h
    have : A.card = 4 := by simp [he]
    omega
  obtain ⟨i, hi⟩ := hmiss
  have hAe : A = Finset.univ.erase i := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), Finset.mem_univ _⟩
    · simpa using hlarge
  have honR (j : Fin 4) (hj : j ≠ i) : ∃ x ∈ R, q x = j := by
    apply (hA j).mp
    rw [hAe]
    simp [hj]
  have hsurj : ∃ x, q x = i := by
    by_contra! h
    apply hnot3
    exact colorable_of_palette hq (A := Finset.univ.erase i) (fun x => by simp [h x])
      (by simp)
  obtain ⟨x, hx⟩ := hsurj
  have hwhich : i = q v ∨ i = q u := by
    by_cases hux : G.Adj u x
    · exact Or.inl (hx.symm.trans (hu x hux))
    by_cases hvx : G.Adj v x
    · exact Or.inr (hx.symm.trans (hv x hvx))
    exact (hi ((hA i).mpr ⟨x, by simp [R, remainder, SimpleGraph.mem_neighborSet, hux, hvx], hx⟩)).elim
  have hRswap : remainder G v u = R := by simp [R, remainder, Set.union_comm]
  have hu' (h : i = q v) (x : V) (hx : q x = q v) : G.Adj u x := by
    by_contra hux
    have hvx : ¬ G.Adj v x := fun h' => hq u v huv ((hv x h').symm.trans hx)
    exact hi ((hA i).mpr ⟨x, by simp [R, remainder, SimpleGraph.mem_neighborSet, hux, hvx], hx.trans h.symm⟩)
  have hv' (h : i = q u) (x : V) (hx : q x = q u) : G.Adj v x := by
    by_contra hvx
    have hux : ¬ G.Adj u x := fun h' => hq u v huv (hx.symm.trans (hu x h'))
    exact hi ((hA i).mpr ⟨x, by simp [R, remainder, SimpleGraph.mem_neighborSet, hux, hvx], hx.trans h.symm⟩)
  rcases hwhich with h | h
  · exact Or.inl ⟨fun x => ⟨hu x, hu' h x⟩, hv, fun j hj => honR j (by simpa [h] using hj)⟩
  · exact Or.inr ⟨fun x => ⟨hv x, hv' h x⟩, hu, fun j hj => by
      rw [hRswap]
      exact honR j (by simpa [h] using hj)⟩

/-- The neighborhood of the lower-degree endpoint is a full color class. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let F : Fin 4 → Finset V := fun i => Finset.univ.filter (fun x => q x = i)
    let bE : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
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
    (∀ w : Fin 4 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bE i j * w i * w j) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The neighborhood of the higher-degree endpoint is a full color class. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let F : Fin 4 → Finset V := fun i => Finset.univ.filter (fun x => q x = i)
    let bE : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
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
    (∀ x, G.Adj v x ↔ q x = q u) → (∀ x, G.Adj u x → q x = q v) →
    (∀ i, i ≠ q u → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ w : Fin 4 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bE i j * w i * w j) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro ha hb V _ _ G _ u v c m n e N d E R p q F bE
    hTF hn h4 hnot3 he9 he8 hD hmom hα _hpair _hquad hdeg hmin hsum
    huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hq hfloor
  classical
  have hu (x : V) (hx : G.Adj u x) : q x = q v := by
    change m (p x) = m (p v)
    simp [p, hx, huv]
  have hv (x : V) (hx : G.Adj v x) : q x = q u := by
    have hux : ¬ G.Adj u x := fun h => not_adj_of_cliqueFree_three hTF huv hx h
    change m (p x) = m (p u)
    simp [p, hux, hx, huv.symm]
  have hf (x : V) (hx : x ∈ remainder G u v) : ∃ i : Fin 3, q x = m (.inr i) := by
    have hnbr : ¬ G.Adj u x ∧ ¬ G.Adj v x := by
      simpa [remainder, SimpleGraph.mem_neighborSet] using hx
    refine ⟨c ⟨x, hx⟩, ?_⟩
    change m (p x) = _
    simp [p, hnbr.1, hnbr.2]
  by_contra hno
  have hsplit (z : V) :=
    (cutFloor_of_no_half G (splitColor G q z) (fun x y hxy heq => hq x y hxy (congrArg Prod.fst heq)) hno).2
  rcases palette_cases huv hq hnot3 hRnb hu hv (fun i => m (.inr i)) hf with hp | hp
  · exact hno (ha V G u v q hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum
      huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hp.1 hp.2.1 hp.2.2 hq hfloor hsplit)
  · have hp22 : ∀ i, i ≠ q u → ∃ x ∈ R, q x = i := by
      simpa [R, N, remainder, Set.union_comm] using hp.2.2
    exact hno (hb V G u v q hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum
      huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hp.1 hp.2.1 hp22 hq hfloor hsplit)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
