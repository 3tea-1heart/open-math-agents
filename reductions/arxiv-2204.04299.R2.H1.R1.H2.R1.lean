import OMAReductions.R_arxiv_2204_04299_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2204_04299_R2_H1_R1_H2_R1

private noncomputable def Outside {U V : Type*} (W : SimpleGraph U) (f : V ↪ U) (v : V) : ℕ :=
  (W.neighborSet (f v) \ Set.range f).ncard

private def LocalStable {V : Type*} (k : ℕ) (D : V → ℕ) (Q : SimpleGraph V) : Prop :=
  ∀ x y, Q.Adj x y →
    k + 1 ≤ (Q.neighborSet y).ncard + D y +
      ({w | Q.Adj x w ∧ w ≠ y ∧ (Q.neighborSet w).ncard + D w = k}.ncard + D x)

private theorem split_range {U V : Type*} [Finite U] (f : V ↪ U) (S : Set U) :
    S.ncard = (f ⁻¹' S).ncard + (S \ Set.range f).ncard := by
  have hpre : (f ⁻¹' (S ∩ Set.range f)).ncard = (S ∩ Set.range f).ncard :=
    Set.ncard_preimage_of_injective_subset_range f.injective Set.inter_subset_right
  have hpre' : f ⁻¹' (S ∩ Set.range f) = f ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨And.left, fun hx => ⟨hx, ⟨x, rfl⟩⟩⟩
  rw [hpre'] at hpre
  rw [hpre, Set.ncard_inter_add_ncard_sdiff_eq_ncard]

theorem degree_split {U V : Type*} [Finite U] (W : SimpleGraph U) (f : V ↪ U) (v : V) :
    (W.neighborSet (f v)).ncard = ((W.comap f).neighborSet v).ncard + Outside W f v :=
  split_range f _

theorem localStable_of_le {U V : Type*} [Finite U] {W Q : SimpleGraph U}
    {k : ℕ} (hW : ∀ v, (W.neighborSet v).ncard = k) (hQ : Q ≤ W) (f : V ↪ U)
    (hs : ∀ x y, Q.Adj x y →
      k + 1 ≤ (Q.neighborSet y).ncard +
        {w | Q.Adj x w ∧ w ≠ y ∧ (Q.neighborSet w).ncard = k}.ncard) :
    LocalStable k (Outside W f) (Q.comap f) := by
  intro x y hxy
  have : Finite V := Finite.of_injective f f.injective
  have hd (v : V) : (Q.neighborSet (f v)).ncard ≤
      ((Q.comap f).neighborSet v).ncard + Outside W f v := by
    rw [degree_split Q f]
    exact Nat.add_le_add_left (Set.ncard_le_ncard (show Q.neighborSet (f v) \ Set.range f ⊆ W.neighborSet (f v) \ Set.range f from fun _ h => ⟨hQ h.1, h.2⟩)) _
  have hf (v : V) (hv : (Q.neighborSet (f v)).ncard = k) :
      ((Q.comap f).neighborSet v).ncard + Outside W f v = k := by
    have hsame : Q.neighborSet (f v) = W.neighborSet (f v) := by
      apply Set.eq_of_subset_of_ncard_le (fun _ h => hQ h)
      change (W.neighborSet (f v)).ncard ≤ (Q.neighborSet (f v)).ncard
      rw [hv, hW]
    have hsame' : (Q.comap f).neighborSet v = (W.comap f).neighborSet v := by
      change f ⁻¹' Q.neighborSet (f v) = f ⁻¹' W.neighborSet (f v)
      rw [hsame]
    rw [hsame', ← degree_split, hW]
  let A : Set U := {w | Q.Adj (f x) w ∧ w ≠ f y ∧ (Q.neighborSet w).ncard = k}
  let B : Set V := {w | (Q.comap f).Adj x w ∧ w ≠ y ∧
    ((Q.comap f).neighborSet w).ncard + Outside W f w = k}
  have h1 : (f ⁻¹' A).ncard ≤ B.ncard :=
    Set.ncard_le_ncard (fun z hz => ⟨hz.1, fun h => hz.2.1 (congrArg f h), hf z hz.2.2⟩)
  have h2 : (A \ Set.range f).ncard ≤ Outside W f x :=
    Set.ncard_le_ncard (fun _ h => ⟨hQ h.1.1, h.2⟩)
  have hA : A.ncard ≤ B.ncard + Outside W f x := by
    rw [split_range f A]
    exact Nat.add_le_add h1 h2
  exact (hs (f x) (f y) hxy).trans (Nat.add_le_add (hd y) hA)

open Finset

private def windowEmbedding (m r : ℕ) (hr : r ≤ m) : Fin (2 * r) ↪ Fin (2 * m) where
  toFun i := ⟨m - r + i, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change m - r + (i : ℕ) = m - r + (j : ℕ) at hh
    omega

@[simp] theorem window_val {m r : ℕ} {hr : r ≤ m} (x : Fin (2 * r)) :
    ((windowEmbedding m r hr x : Fin (2 * m)) : ℕ) = m - r + (x : ℕ) := rfl

theorem window_range {m r : ℕ} (hr : r ≤ m) (x : Fin (2 * m)) :
    x ∈ Set.range (windowEmbedding m r hr) ↔ m - r ≤ (x : ℕ) ∧ (x : ℕ) < m + r := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [window_val]
    have := i.isLt
    omega
  · rintro ⟨ha, hb⟩
    refine ⟨⟨(x : ℕ) - (m - r), by omega⟩, Fin.ext ?_⟩
    rw [window_val]
    change m - r + ((x : ℕ) - (m - r)) = x
    omega

private def WithinBand {n : ℕ} (k : ℕ) (x y : Fin n) : Prop :=
  (x : ℕ) + y + 1 ≤ n + 2 * k ∧ n ≤ (x : ℕ) + y + 1 + 2 * k

theorem window_band {m r k : ℕ} (hr : r ≤ m) (x y : Fin (2 * r)) :
    WithinBand k (windowEmbedding m r hr x) (windowEmbedding m r hr y) ↔ WithinBand k x y := by
  simp only [WithinBand, window_val]
  omega

theorem same_side_in_window {m k : ℕ} {x y : Fin (2 * m)}
    (h : WithinBand k x y) (hs : ((x : ℕ) < m ↔ (y : ℕ) < m)) :
    x ∈ Set.range (windowEmbedding m (min m (4 * k)) (min_le_left _ _)) := by
  rw [window_range]
  have hx := x.isLt
  have hy := y.isLt
  rcases h with ⟨h1, h2⟩
  by_cases hh : (x : ℕ) < m
  · have := hs.mp hh
    omega
  · have hyy : ¬ (y : ℕ) < m := fun hy => hh (hs.mpr hy)
    omega

theorem third_in_window {m k : ℕ} {x y z : Fin (2 * m)}
    (hxy : WithinBand k x y) (hyz : WithinBand k y z)
    (hs : ((x : ℕ) < m ↔ (y : ℕ) < m)) :
    z ∈ Set.range (windowEmbedding m (min m (4 * k)) (min_le_left _ _)) := by
  rw [window_range]
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  rcases hxy with ⟨h1, h2⟩
  rcases hyz with ⟨h3, h4⟩
  by_cases hh : (x : ℕ) < m
  · have := hs.mp hh
    omega
  · have hyy : ¬ (y : ℕ) < m := fun hy => hh (hs.mpr hy)
    omega

theorem near_center_neighbors {m r k : ℕ} (hr : r ≤ m) (x : Fin (2 * r))
    (hx : r = m ∨ (2 * k ≤ (x : ℕ) ∧ (x : ℕ) + 2 * k < 2 * r))
    {y : Fin (2 * m)} (hy : WithinBand k (windowEmbedding m r hr x) y) :
    y ∈ Set.range (windowEmbedding m r hr) := by
  rw [window_range]
  rcases hy with ⟨h1, h2⟩
  rw [window_val] at h1 h2
  have hy' := y.isLt
  omega

open Finset

private def crossCount {U : Type*} [Fintype U] [DecidableEq U]
    (W : SimpleGraph U) [DecidableRel W.Adj] (A B : Finset U) : ℕ :=
  ∑ x ∈ A, (W.neighborFinset x ∩ B).card

private theorem crossCount_symm {U : Type*} [Fintype U] [DecidableEq U]
    (W : SimpleGraph U) [DecidableRel W.Adj] (A B : Finset U) :
    crossCount W A B = crossCount W B A := by
  have hcount (x : U) (S : Finset U) :
      (W.neighborFinset x ∩ S).card = ∑ y ∈ S, if W.Adj x y then 1 else 0 := by
    have heq : W.neighborFinset x ∩ S = S.filter (W.Adj x) := by
      ext y
      simp only [mem_inter, mem_filter, W.mem_neighborFinset, and_comm]
    rw [heq, card_filter]
  simp only [crossCount, hcount]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr
    ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

private theorem crossCount_union {U : Type*} [Fintype U] [DecidableEq U]
    (W : SimpleGraph U) [DecidableRel W.Adj] (A B C : Finset U) (h : Disjoint B C) :
    crossCount W A (B ∪ C) = crossCount W A B + crossCount W A C := by
  unfold crossCount
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [inter_union_distrib_left, card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx hy => disjoint_left.mp h (mem_inter.mp hx).2 (mem_inter.mp hy).2

private theorem crossCount_regular {U : Type*} [Fintype U] [DecidableEq U]
    (W : SimpleGraph U) [DecidableRel W.Adj] (A B : Finset U) (k : ℕ)
    (hd : ∀ x, (W.neighborFinset x).card = k)
    (h : ∀ x ∈ A, W.neighborFinset x ⊆ B) :
    crossCount W A B = A.card * k := by
  unfold crossCount
  calc
    _ = ∑ _x ∈ A, k := sum_congr rfl fun x hx => by rw [inter_eq_left.mpr (h x hx), hd]
    _ = _ := by simp

theorem balanced_boundary {U V : Type*} [Fintype U] [Fintype V]
    (W : SimpleGraph U) (f : V ↪ U) (P : U → Prop) [DecidablePred P] {k : ℕ}
    (hW : ∀ v, (W.neighborSet v).ncard = k)
    (hcross : ∀ x y, x ∉ Set.range f → W.Adj x y → (P x ↔ ¬ P y))
    (hbal : {x | P x ∧ x ∉ Set.range f}.ncard = {x | ¬ P x ∧ x ∉ Set.range f}.ncard) :
    (∑ v ∈ univ.filter (fun v => P (f v)), (W.neighborSet (f v) \ Set.range f).ncard) =
      ∑ v ∈ univ.filter (fun v => ¬ P (f v)), (W.neighborSet (f v) \ Set.range f).ncard := by
  classical
  let L := univ.filter fun x => P x ∧ x ∉ Set.range f
  let R := univ.filter fun x => ¬ P x ∧ x ∉ Set.range f
  let I := (univ.filter fun v => P (f v)).map f
  let J := (univ.filter fun v => ¬ P (f v)).map f
  have hL (x : U) : x ∈ L ↔ P x ∧ x ∉ Set.range f := by simp [L]
  have hR (x : U) : x ∈ R ↔ ¬ P x ∧ x ∉ Set.range f := by simp [R]
  have hI (x : U) : x ∈ I ↔ P x ∧ x ∈ Set.range f := by
    simp only [I, mem_map, mem_filter, mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨h ▸ hy, y, h⟩, fun ⟨hx, y, h⟩ => ⟨y, h.symm ▸ hx, h⟩⟩
  have hJ (x : U) : x ∈ J ↔ ¬ P x ∧ x ∈ Set.range f := by
    simp only [J, mem_map, mem_filter, mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨h ▸ hy, y, h⟩, fun ⟨hx, y, h⟩ => ⟨y, h.symm ▸ hx, h⟩⟩
  have hLR : L.card = R.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    have h1 : (L : Set U) = {x | P x ∧ x ∉ Set.range f} := Set.ext hL
    have h2 : (R : Set U) = {x | ¬ P x ∧ x ∉ Set.range f} := Set.ext hR
    rw [h1, h2, hbal]
  have hd (v : U) : (W.neighborFinset v).card = k := by
    simpa only [W.neighborFinset_def, Set.ncard_eq_toFinset_card'] using hW v
  have hRL : ∀ x ∈ R, W.neighborFinset x ⊆ L ∪ I := by
    intro x hx y hy
    have hx' := (hR x).mp hx
    have hp : P y := by
      by_contra hn
      exact hx'.1 ((hcross x y hx'.2 ((W.mem_neighborFinset _ _).mp hy)).mpr hn)
    by_cases hm : y ∈ Set.range f
    · exact mem_union_right _ ((hI y).mpr ⟨hp, hm⟩)
    · exact mem_union_left _ ((hL y).mpr ⟨hp, hm⟩)
  have hLR' : ∀ x ∈ L, W.neighborFinset x ⊆ R ∪ J := by
    intro x hx y hy
    have hx' := (hL x).mp hx
    have hp := (hcross x y hx'.2 ((W.mem_neighborFinset _ _).mp hy)).mp hx'.1
    by_cases hm : y ∈ Set.range f
    · exact mem_union_right _ ((hJ y).mpr ⟨hp, hm⟩)
    · exact mem_union_left _ ((hR y).mpr ⟨hp, hm⟩)
  have hdisL : Disjoint L I :=
    disjoint_left.mpr fun x hx hy => (hL x).mp hx |>.2 ((hI x).mp hy).2
  have hdisR : Disjoint R J :=
    disjoint_left.mpr fun x hx hy => (hR x).mp hx |>.2 ((hJ x).mp hy).2
  have heq1 := crossCount_regular W R (L ∪ I) k hd hRL
  have heq2 := crossCount_regular W L (R ∪ J) k hd hLR'
  rw [crossCount_union W R L I hdisL, crossCount_symm W R L, crossCount_symm W R I] at heq1
  rw [crossCount_union W L R J hdisR, crossCount_symm W L J, hLR] at heq2
  have heq : crossCount W I R = crossCount W J L := by omega
  unfold crossCount at heq
  simp only [I, J, sum_map] at heq
  have hcountR (v : V) (hv : P (f v)) :
      (W.neighborFinset (f v) ∩ R).card = (W.neighborSet (f v) \ Set.range f).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [mem_coe, mem_inter, hR, W.mem_neighborFinset, Set.mem_sdiff]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    exact fun hpx => (hcross x (f v) h.2 h.1.symm).mp hpx hv
  have hcountL (v : V) (hv : ¬ P (f v)) :
      (W.neighborFinset (f v) ∩ L).card = (W.neighborSet (f v) \ Set.range f).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [mem_coe, mem_inter, hL, W.mem_neighborFinset, Set.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hcross x (f v) h.2 h.1.symm).mpr hv, h.2⟩⟩
  rw [← sum_congr rfl (fun v hv => hcountR v (mem_filter.mp hv).2),
      ← sum_congr rfl (fun v hv => hcountL v (mem_filter.mp hv).2)]
  exact heq

private def Ordered {V : Type*} [LinearOrder V] (W : SimpleGraph V) : Prop :=
  ∀ u v x y, u < v → x < y → u ≠ y → v ≠ x →
    W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x

private noncomputable def Prefix {V : Type*} [LinearOrder V] (W : SimpleGraph V) (u v t : V) : ℕ :=
  {x | W.Adj u x ∧ x ≠ v ∧ x ≤ t}.ncard

private noncomputable def ProfilePrefix {r : ℕ} (D : SimpleGraph (Fin (2 * r)))
    (b : Fin (2 * r) → ℕ) (u v t : Fin (2 * r)) : ℕ :=
  (if (u : ℕ) < r then 0 else b u) + Prefix D u v t

def H1 : Prop :=
  (∀ n k, 0 < k → ∀ W : SimpleGraph (Fin n),
    (∀ v, (W.neighborSet v).ncard = k) → Ordered W →
    ∀ x y, W.Adj x y → WithinBand k x y) ∧
  (∀ n k, ∀ W : SimpleGraph (Fin n),
    (∀ v, (W.neighborSet v).ncard = k) → Ordered W →
    ∀ u v, u < v → ∀ t, Prefix W u v t ≤ Prefix W v u t) ∧
  (∀ n k, Even n → ∀ W : SimpleGraph (Fin n),
    (∀ v, (W.neighborSet v).ncard = k) → Ordered W → ¬ W.Colorable 2 →
    ∃ x y z, W.Adj x y ∧ W.Adj y z ∧ W.Adj z x)

/- At fixed degree all inputs range over a finite space with at most eight times
   the degree many vertices. Boundary budgets replace the exterior, and the
   certificate uses the given midpoint cut, so no coloring search is needed. -/
def H2 : Prop :=
  ∀ r k, 4 ≤ k → k < r → r ≤ 4 * k →
    ∀ (D : SimpleGraph (Fin (2 * r))) (b : Fin (2 * r) → ℕ),
      Ordered D →
      (∀ x, (D.neighborSet x).ncard + b x = k) →
      (∀ x : Fin (2 * r), r < 4 * k ∨ (2 * k ≤ (x : ℕ) ∧ (x : ℕ) + 2 * k < 2 * r) → b x = 0) →
      (∀ x y, D.Adj x y → WithinBand k x y) →
      (∑ x ∈ univ.filter (fun x : Fin (2 * r) => (x : ℕ) < r), b x) =
        (∑ x ∈ univ.filter (fun x : Fin (2 * r) => ¬ (x : ℕ) < r), b x) →
      (∀ u v, u < v → ∀ t, ProfilePrefix D b u v t ≤ ProfilePrefix D b v u t) →
      (∃ x y z, D.Adj x y ∧ D.Adj y z ∧ D.Adj z x) →
      ∃ z, ∀ Q : SimpleGraph (Fin (2 * r)), Q ≤ D →
        (∀ v, ¬ Q.Adj z v) → LocalStable k b Q →
        ∀ x y, Q.Adj x y → ((x : ℕ) < r ↔ ¬ (y : ℕ) < r)

theorem ordered_comap {U V : Type*} [LinearOrder U] [LinearOrder V]
    {W : SimpleGraph U} (hW : Ordered W)
    (f : V ↪ U) (hf : StrictMono f) :
    Ordered (W.comap f) := by
  intro u v x y huv hxy huy hvx hux hvy
  exact hW (f u) (f v) (f x) (f y) (hf huv) (hf hxy)
    (fun h => huy (f.injective h)) (fun h => hvx (f.injective h)) hux hvy

private theorem window_prefix {m r : ℕ} (hr : r ≤ m) (W : SimpleGraph (Fin (2 * m)))
    (hcross : ∀ x y, x ∉ Set.range (windowEmbedding m r hr) → W.Adj x y →
      ((x : ℕ) < m ↔ ¬ (y : ℕ) < m))
    (u v t : Fin (2 * r)) :
    Prefix W (windowEmbedding m r hr u) (windowEmbedding m r hr v) (windowEmbedding m r hr t) =
      ProfilePrefix (W.comap (windowEmbedding m r hr)) (Outside W (windowEmbedding m r hr)) u v t := by
  let f := windowEmbedding m r hr
  let S := {x | W.Adj (f u) x ∧ x ≠ f v ∧ x ≤ f t}
  have hmono : StrictMono f := by
    intro i j h
    change m - r + (i : ℕ) < m - r + (j : ℕ)
    exact Nat.add_lt_add_left h _
  have hin : f ⁻¹' S = {x | (W.comap f).Adj u x ∧ x ≠ v ∧ x ≤ t} := by
    ext x
    change (W.Adj (f u) (f x) ∧ f x ≠ f v ∧ f x ≤ f t) ↔
      (W.Adj (f u) (f x) ∧ x ≠ v ∧ x ≤ t)
    rw [f.injective.ne_iff, hmono.le_iff_le]
  have hs (x : Fin (2 * m)) (hx : x ∉ Set.range f) (ha : W.Adj (f u) x) :
      x ≤ f t ↔ ¬ (u : ℕ) < r := by
    have hc := hcross x (f u) hx ha.symm
    change ((x : ℕ) < m ↔ ¬ m - r + (u : ℕ) < m) at hc
    rw [window_range hr] at hx
    change (x : ℕ) ≤ m - r + (t : ℕ) ↔ _
    have ht := t.isLt
    omega
  change S.ncard = _
  rw [split_range f, hin]
  unfold ProfilePrefix Prefix
  by_cases hu : (u : ℕ) < r
  · have he : S \ Set.range f = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hs x hx.2 hx.1.1).mp hx.1.2.2 hu
    simp [he, hu, f]
  · have he : S \ Set.range f = W.neighborSet (f u) \ Set.range f := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, fun e => h.2 ⟨v, e.symm⟩, (hs x h.2 h.1).mpr hu⟩, h.2⟩⟩
    rw [if_neg hu, add_comm, he]
    rfl

private theorem outside_eq_zero_of_neighbors {U V : Type*} {W : SimpleGraph U} (f : V ↪ U)
    {v : V} (h : ∀ y, W.Adj (f v) y → y ∈ Set.range f) : Outside W f v = 0 := by
  unfold Outside
  have hh : W.neighborSet (f v) ⊆ Set.range f := h
  rw [Set.sdiff_eq_empty.mpr hh, Set.ncard_empty]

private theorem crop_triangle {m k : ℕ} {W : SimpleGraph (Fin (2 * m))}
    (hb : ∀ x y, W.Adj x y → WithinBand k x y)
    (htri : ∃ x y z, W.Adj x y ∧ W.Adj y z ∧ W.Adj z x) :
    ∃ x y z, (W.comap (windowEmbedding m (min m (4 * k)) (min_le_left _ _))).Adj x y ∧
      (W.comap (windowEmbedding m (min m (4 * k)) (min_le_left _ _))).Adj y z ∧
      (W.comap (windowEmbedding m (min m (4 * k)) (min_le_left _ _))).Adj z x := by
  let T := W.comap (windowEmbedding m (min m (4 * k)) (min_le_left _ _))
  have same (a b c : Fin (2 * m)) (hab : W.Adj a b) (hbc : W.Adj b c) (hca : W.Adj c a)
      (hs : ((a : ℕ) < m ↔ (b : ℕ) < m)) :
      ∃ x y z, T.Adj x y ∧ T.Adj y z ∧ T.Adj z x := by
    obtain ⟨x, rfl⟩ := same_side_in_window (hb a b hab) hs
    obtain ⟨y, rfl⟩ := same_side_in_window (hb b _ hab.symm) hs.symm
    obtain ⟨z, rfl⟩ := third_in_window (hb _ _ hab) (hb _ c hbc) hs
    exact ⟨x, y, z, hab, hbc, hca⟩
  obtain ⟨x, y, z, hxy, hyz, hzx⟩ := htri
  by_cases h : ((x : ℕ) < m ↔ (y : ℕ) < m)
  · exact same x y z hxy hyz hzx h
  by_cases h' : ((y : ℕ) < m ↔ (z : ℕ) < m)
  · exact same y z x hyz hzx hxy h'
  exact same z x y hzx hxy hyz (by tauto)

private theorem outside_balance {m r : ℕ} (hr : r ≤ m) :
    {x : Fin (2 * m) | (x : ℕ) < m ∧ x ∉ Set.range (windowEmbedding m r hr)}.ncard =
      {x : Fin (2 * m) | ¬ (x : ℕ) < m ∧ x ∉ Set.range (windowEmbedding m r hr)}.ncard := by
  let lo : Fin (2 * m) → ℕ := Fin.val
  have heL : {x : Fin (2 * m) | (x : ℕ) < m ∧ x ∉ Set.range (windowEmbedding m r hr)} =
      lo ⁻¹' Set.Iio (m-r) := by
    ext x
    change ((x : ℕ) < m ∧ x ∉ Set.range (windowEmbedding m r hr)) ↔ (x : ℕ) < m-r
    rw [window_range hr]
    omega
  have heR : {x : Fin (2 * m) | ¬ (x : ℕ) < m ∧ x ∉ Set.range (windowEmbedding m r hr)} =
      lo ⁻¹' Set.Ico (m+r) (2*m) := by
    ext x
    change (¬ (x : ℕ) < m ∧ x ∉ Set.range (windowEmbedding m r hr)) ↔
      m+r ≤ (x : ℕ) ∧ (x : ℕ) < 2*m
    rw [window_range hr]
    have := x.isLt
    omega
  have hL : Set.Iio (m-r) ⊆ Set.range lo := by
    intro a ha
    exact ⟨⟨a, by change a < m-r at ha; omega⟩, rfl⟩
  have hR : Set.Ico (m+r) (2*m) ⊆ Set.range lo := fun a ha => ⟨⟨a, ha.2⟩, rfl⟩
  rw [heL, heR, Set.ncard_preimage_of_injective_subset_range Fin.val_injective hL,
    Set.ncard_preimage_of_injective_subset_range Fin.val_injective hR]
  simp only [← Finset.coe_Iio, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Iio, Nat.card_Ico]
  omega

private theorem midWindow
    (hgeom : H1) (hlocal : H2) {m k : ℕ}
    (hk : 4 ≤ k) (hm : k < m)
    (W : SimpleGraph (Fin (2 * m))) (hW : ∀ v, (W.neighborSet v).ncard = k)
    (hord : Ordered W) (hodd : ¬ W.Colorable 2) :
    ∃ z, ∀ Q : SimpleGraph (Fin (2 * m)), Q ≤ W →
      (∀ v, ¬ Q.Adj z v) → LocalStable k (fun _ => 0) Q →
      ∀ x y, Q.Adj x y → ((x : ℕ) < m ↔ ¬ (y : ℕ) < m) := by
  classical
  let r := min m (4*k)
  have hr : r ≤ m := min_le_left _ _
  have hrk : r ≤ 4*k := min_le_right _ _
  have hkr : k < r := by dsimp [r]; omega
  let f := windowEmbedding m r hr
  let D := W.comap f
  let b := Outside W f
  have hb : ∀ x y, W.Adj x y → WithinBand k x y :=
    hgeom.1 _ _ (by omega) W hW hord
  have hf : StrictMono f := by
    intro u v h
    change m - r + (u : ℕ) < m - r + (v : ℕ)
    exact Nat.add_lt_add_left h _
  have hside (v : Fin (2 * r)) : ((f v : Fin (2*m)) : ℕ) < m ↔ (v : ℕ) < r := by
    change m - r + (v : ℕ) < m ↔ _
    omega
  have hcross (x y : Fin (2*m)) (hx : x ∉ Set.range f) (hxy : W.Adj x y) :
      ((x : ℕ) < m ↔ ¬ (y : ℕ) < m) := by
    have hn : ¬ ((x : ℕ) < m ↔ (y : ℕ) < m) :=
      fun hh => hx (same_side_in_window (hb x y hxy) hh)
    tauto
  have hDreg (x : Fin (2*r)) : (D.neighborSet x).ncard + b x = k := by
    exact (degree_split W f x).symm.trans (hW (f x))
  have hnear (x : Fin (2*r))
      (hx : r < 4*k ∨ (2*k ≤ (x : ℕ) ∧ (x : ℕ) + 2*k < 2*r)) : b x = 0 := by
    apply outside_eq_zero_of_neighbors f
    intro y hy
    apply near_center_neighbors hr x _ (hb (f x) y hy)
    dsimp [r] at hx ⊢
    omega
  have hDb (x y : Fin (2*r)) (hxy : D.Adj x y) : WithinBand k x y :=
    (window_band hr x y).mp (hb (f x) (f y) hxy)
  have hbal := balanced_boundary W f (fun x => (x : ℕ) < m) hW hcross (outside_balance hr)
  have hbal' :
      (∑ x ∈ univ.filter (fun x : Fin (2*r) => (x : ℕ) < r), b x) =
        (∑ x ∈ univ.filter (fun x : Fin (2*r) => ¬ (x : ℕ) < r), b x) := by
    simpa only [hside, b, Outside] using hbal
  have hDp (u v : Fin (2*r)) (huv : u < v) (t : Fin (2*r)) :
      ProfilePrefix D b u v t ≤ ProfilePrefix D b v u t := by
    rw [← window_prefix hr W hcross u v t, ← window_prefix hr W hcross v u t]
    exact hgeom.2.1 _ _ W hW hord (f u) (f v) (hf huv) (f t)
  have hEven : Even (2*m) := ⟨m, by omega⟩
  have htri := crop_triangle hb (hgeom.2.2 _ _ hEven W hW hord hodd)
  obtain ⟨z, hz⟩ := hlocal r k hk hkr hrk D b (ordered_comap hord f hf)
    hDreg hnear hDb hbal' hDp htri
  refine ⟨f z, ?_⟩
  intro Q hQ hQz hqs x y hxy
  have hstop : ∀ v, ¬ (Q.comap f).Adj z v := fun v h => hQz (f v) h
  have hlocalQ : LocalStable k b (Q.comap f) :=
    localStable_of_le hW hQ f (by simpa only [LocalStable, Nat.add_zero] using hqs)
  have hcut := hz (Q.comap f) (fun _ _ h => hQ h) hstop hlocalQ
  by_contra hnot
  have hsame : ((x : ℕ) < m ↔ (y : ℕ) < m) := by tauto
  obtain ⟨a, rfl⟩ := same_side_in_window (hb x y (hQ hxy)) hsame
  obtain ⟨b', rfl⟩ := same_side_in_window (hb y _ (hQ hxy.symm)) hsame.symm
  apply hnot
  change ((f a : Fin (2*m)) : ℕ) < m ↔ ¬ ((f b' : Fin (2*m)) : ℕ) < m
  rw [hside, hside]
  exact hcut a b' hxy

private theorem outside_equiv {U V : Type*} (W : SimpleGraph U) (e : V ≃ U)
    (v : V) : Outside W e.toEmbedding v = 0 :=
  outside_eq_zero_of_neighbors _ (fun y _ => ⟨e.symm y, e.apply_symm_apply y⟩)

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R2_H1_R1.H2 := by
  intro hgeom hlocal n hn k hk hkn W e hW hodd ho
  classical
  obtain ⟨m, hm⟩ := hn
  rw [← two_mul] at hm
  subst n
  have hkm : k < m := by omega
  let G := W.comap e.symm
  have hreg (v : Fin (2*m)) : (G.neighborSet v).ncard = k := by
    have h := degree_split W e.symm.toEmbedding v
    rw [outside_equiv, Nat.add_zero] at h
    exact h.symm.trans (hW (e.symm v))
  have hord : Ordered G := by
    intro u v x y huv hxy huy hvx hux hvy
    exact ho (e.symm u) (e.symm v) (e.symm x) (e.symm y)
      (by simpa using huv) (by simpa using hxy)
      (fun h => huy (e.symm.injective h)) (fun h => hvx (e.symm.injective h)) hux hvy
  have hGodd : ¬ G.Colorable 2 := by
    intro h
    apply hodd
    exact h.of_hom ⟨e, fun {a b} hab => by simpa [G] using hab⟩
  obtain ⟨z, hz⟩ := midWindow hgeom hlocal hk hkm G hreg hord hGodd
  refine ⟨e.symm z, ?_⟩
  intro Q hQ hQz hs
  let R := Q.comap e.symm.toEmbedding
  have hR : R ≤ G := fun _ _ h => hQ h
  have hRz : ∀ v, ¬ R.Adj z v := fun v h => hQz (e.symm v) h
  have hRs : LocalStable k (fun _ => 0) R := by
    simpa only [R, LocalStable, outside_equiv] using localStable_of_le hW hQ e.symm.toEmbedding hs
  have hcut := hz R hR hRz hRs
  refine ⟨SimpleGraph.Coloring.mk (fun v => if (e v : ℕ) < m then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  have hRxy : R.Adj (e x) (e y) := by simpa [R, Equiv.coe_toEmbedding] using hxy
  have h := hcut (e x) (e y) hRxy
  by_cases hxl : (e x : ℕ) < m
  · have hyr := h.mp hxl
    simp [hxl, hyr]
  · have hyl : (e y : ℕ) < m := by by_contra hh; exact hxl (h.mpr hh)
    simp [hxl, hyl]

end OMA.R_arxiv_2204_04299_R2_H1_R1_H2_R1
