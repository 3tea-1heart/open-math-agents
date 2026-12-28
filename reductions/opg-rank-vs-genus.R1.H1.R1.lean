import OMAReductions.R_opg_rank_vs_genus_R1
import Mathlib

/-!
# Finite cuts and a two-colour splitting

Minimizing the time coordinate within each orbit produces a compact fundamental
region. The bound on matrix entries makes both the tests for membership and
the boundary identifications finite. Every point in the region lies strictly below the time cutoff.

The remaining geometric inputs concern a coloured tetrahedral presentation
of a finite gluing, recognition of just one of its two graph neighbourhoods,
and invariance of boundary genus. Interchanging the two colour pairs gives
the second neighbourhood. We identify the two boundaries as spaces before
matching the genera.
-/

open OMA.S_opg_rank_vs_genus OMA.R_opg_rank_vs_genus_R1
open Set Function Topology

namespace OMA.R_opg_rank_vs_genus_R1_H1_R1

private lemma height_cont : Continuous (fun x : HyperbolicSpace => x.val 0) :=
  (continuous_apply 0).comp continuous_subtype_val

private lemma move_cont (g : LinearSymmetry) :
    Continuous (fun x : HyperbolicSpace => act g x.val) :=
  Continuous.matrix_mulVec continuous_const continuous_subtype_val

private lemma tile_compact (R : ℝ) (S : Finset LinearSymmetry) :
    IsCompact ({x : HyperbolicSpace | x.val 0 ≤ R ∧ ∀ g ∈ S, x.val 0 ≤ act g x.val 0}) := by
  have hc : IsCompact {x : HyperbolicSpace | x.val 0 ≤ R} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    let b : LorentzSpace := fun _ => R
    have he : (Subtype.val '' {x : HyperbolicSpace | x.val 0 ≤ R}) =
        {x : LorentzSpace | lorentzForm x x = -1 ∧ 1 ≤ x 0 ∧ x 0 ≤ R} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property.1, one_le_time _ y.property, hy⟩
      · rintro ⟨h, hh, hr⟩
        exact ⟨⟨x, h, by linarith⟩, hr, rfl⟩
    rw [he]
    have hf : Continuous (fun x : LorentzSpace => lorentzForm x x) := by
      unfold lorentzForm
      fun_prop
    refine (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset
      ((isClosed_eq hf continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply 0)).inter
          (isClosed_le (continuous_apply 0) continuous_const))) ?_
    rintro x ⟨h, hh, hr⟩
    have hb (i : Fin 4) := abs_le.mp ((abs_coord_le x ⟨h, by linarith⟩ i).trans hr)
    exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
  refine hc.of_isClosed_subset ?_ (fun _ hx => hx.1)
  have he : {x : HyperbolicSpace | x.val 0 ≤ R ∧ ∀ g ∈ S, x.val 0 ≤ act g x.val 0} =
      {x : HyperbolicSpace | x.val 0 ≤ R} ∩
      ⋂ g ∈ S, {x : HyperbolicSpace | x.val 0 ≤ act g x.val 0} := by
    ext
    simp
  rw [he]
  exact (isClosed_le height_cont continuous_const).inter (isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_le height_cont ((continuous_apply 0).comp (move_cont g)))

private lemma bounded_reps {M : Type} [TopologicalSpace M] [CompactSpace M]
    (q : HyperbolicSpace → M) (ho : IsOpenMap q) (hs : Surjective q) :
    ∃ R : ℝ, 1 < R ∧ ∀ z, ∃ x : HyperbolicSpace, q x = z ∧ x.val 0 < R := by
  let U (n : ℕ) := q '' {x : HyperbolicSpace | x.val 0 < (n : ℝ)}
  have hU : ∀ n, IsOpen (U n) := fun _ => ho _ (isOpen_lt height_cont continuous_const)
  have hcov : univ ⊆ ⋃ n, U n := by
    intro z _
    obtain ⟨x, rfl⟩ := hs z
    obtain ⟨n, hn⟩ := exists_nat_gt (x.val 0)
    exact mem_iUnion.mpr ⟨n, x, hn, rfl⟩
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  refine ⟨((s.sup id : ℕ) : ℝ) + 2, by linarith [Nat.cast_nonneg (α := ℝ) (s.sup id)], fun z => ?_⟩
  obtain ⟨n, hn, x, hx, he⟩ := mem_iUnion₂.mp (h (mem_univ z))
  have hn' : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ s.sup id from Finset.le_sup (f := id) hn)
  change x.val 0 < (n : ℝ) at hx
  exact ⟨x, he, by linarith⟩

/-- Only the indicated finite set of matrices is needed on the entire slab,
including on all lower dimensional intersections of supporting planes. -/
theorem finite_window (Γ : Subgroup LinearSymmetry)
    (hi : ∀ g : Γ, (∀ x y, lorentzForm (act g.val x) (act g.val y) = lorentzForm x y) ∧
      ∀ x : HyperbolicSpace, act g.val x.val ∈ hyperboloid)
    (hd : ∀ g : Γ, 0 < g.val.val.det)
    (hf : ∀ g : Γ, g ≠ 1 → ∀ x : HyperbolicSpace, act g.val x.val ≠ x.val)
    (hb : ∀ C : ℝ, {g : Γ | ∀ i j, |g.val.val i j| ≤ C}.Finite)
    {M : Type} [TopologicalSpace M] [CompactSpace M]
    (q : HyperbolicSpace → M) (ho : IsOpenMap q) (hs : Surjective q)
    (hq : ∀ x y, q x = q y ↔ ∃ g : Γ, act g.val x.val = y.val) :
    ∃ (R : ℝ) (S : Finset LinearSymmetry),
    (let D := {x : HyperbolicSpace | x.val 0 ≤ R ∧ ∀ g ∈ S, x.val 0 ≤ act g x.val 0}
    1 < R ∧
    (∀ g ∈ S, 0 < g.val.det ∧
      (∀ x y, lorentzForm (act g x) (act g y) = lorentzForm x y) ∧
      (∀ x : HyperbolicSpace, act g x.val ∈ hyperboloid) ∧
      (g ≠ 1 → ∀ x : HyperbolicSpace, act g x.val ≠ x.val)) ∧
    (∀ x y : HyperbolicSpace, x.val 0 ≤ R → y.val 0 ≤ R →
      (q x = q y ↔ ∃ g ∈ S, act g x.val = y.val)) ∧
    IsCompact D ∧ (∀ x ∈ D, x.val 0 < R) ∧ q '' D = univ) := by
  classical
  obtain ⟨R, hR, hr⟩ := bounded_reps q ho hs
  let T := (hb (10 * R * R)).toFinset
  let S := T.image (fun g : Γ => g.val)
  have transi (x y : HyperbolicSpace) (hx : x.val 0 ≤ R) (hy : y.val 0 ≤ R) :
      q x = q y ↔ ∃ g ∈ S, act g x.val = y.val := by
    rw [hq]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g.val, Finset.mem_image.mpr ⟨g, ?_, rfl⟩, hg⟩
      refine (Set.Finite.mem_toFinset (hb (10 * R * R))).mpr ?_
      intro i j
      apply (entry_bound g.val (hi g).1 (hi g).2 x.val y.val x.property y.property hg i j).trans
      have hpos := y.property.2
      gcongr
    · rintro ⟨g, hg, he⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨a, he⟩
  refine ⟨R, S, hR, ?_, transi, tile_compact R S, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨hd a, (hi a).1, (hi a).2, fun h => hf a (fun e => h (congrArg Subtype.val e))⟩
  · intro x hx
    obtain ⟨y, hy, hyr⟩ := hr (q x)
    obtain ⟨g, hg, he⟩ := (transi x y hx.1 hyr.le).mp hy.symm
    have hmin := hx.2 g hg
    rw [he] at hmin
    exact hmin.trans_lt hyr
  · apply eq_univ_of_forall
    intro z
    obtain ⟨x, hx, hxr⟩ := hr z
    let F := S.filter (fun g => act g x.val 0 ≤ R)
    obtain ⟨a, ha, hae⟩ := (transi x x hxr.le hxr.le).mp rfl
    have hne : F.Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨ha, by rw [hae]; exact hxr.le⟩⟩
    obtain ⟨g, hg, hmin⟩ := F.exists_min_image (fun g => act g x.val 0) hne
    obtain ⟨hgs, hgr⟩ := Finset.mem_filter.mp hg
    obtain ⟨b, _, eb⟩ := Finset.mem_image.mp hgs
    let y : HyperbolicSpace := ⟨act g x.val, eb ▸ (hi b).2 x⟩
    have hy : q x = q y := (transi x y hxr.le hgr).mpr ⟨g, hgs, rfl⟩
    refine ⟨y, ⟨hgr, ?_⟩, hy.symm.trans hx⟩
    intro u hu
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
    let w : HyperbolicSpace := ⟨act c.val y.val, (hi c).2 y⟩
    change y.val 0 ≤ w.val 0
    by_cases hw : w.val 0 ≤ R
    · have hwq : q x = q w := hy.trans ((hq y w).mpr ⟨c, rfl⟩)
      obtain ⟨v, hv, he⟩ := (transi x w hxr.le hw).mp hwq
      have h := hmin v (Finset.mem_filter.mpr ⟨hv, by rw [he]; exact hw⟩)
      rw [he] at h
      exact h
    · exact le_trans hgr (le_of_not_ge hw)

/-- Each point has a neighbourhood parametrized injectively by an open
subset of the sheet, which is homeomorphic to real three-space. -/
theorem charts_of_window {M : Type} [TopologicalSpace M] {q : HyperbolicSpace → M}
    (hc : Continuous q) (ho : IsOpenMap q) {R : ℝ} {S : Finset LinearSymmetry}
    (h :
    (let D := {x : HyperbolicSpace | x.val 0 ≤ R ∧ ∀ g ∈ S, x.val 0 ≤ act g x.val 0}
    1 < R ∧
    (∀ g ∈ S, 0 < g.val.det ∧
      (∀ x y, lorentzForm (act g x) (act g y) = lorentzForm x y) ∧
      (∀ x : HyperbolicSpace, act g x.val ∈ hyperboloid) ∧
      (g ≠ 1 → ∀ x : HyperbolicSpace, act g x.val ≠ x.val)) ∧
    (∀ x y : HyperbolicSpace, x.val 0 ≤ R → y.val 0 ≤ R →
      (q x = q y ↔ ∃ g ∈ S, act g x.val = y.val)) ∧
    IsCompact D ∧ (∀ x ∈ D, x.val 0 < R) ∧ q '' D = univ)) :
    (∀ z : M, ∃ (f : HyperbolicSpace → M) (U : Set HyperbolicSpace),
      Continuous f ∧ IsOpenMap f ∧ IsOpen U ∧ z ∈ f '' U ∧ InjOn f U) := by
  classical
  obtain ⟨_, hmat, hrel, _, hstrict, hcover⟩ := h
  intro z
  obtain ⟨x, hx, rfl⟩ :=
    (show z ∈ q '' {x : HyperbolicSpace | x.val 0 ≤ R ∧ ∀ g ∈ S, x.val 0 ≤ act g x.val 0} by
      rw [hcover]; trivial)
  let W := ⋂ g ∈ S.erase 1, {w : HyperbolicSpace × HyperbolicSpace | act g w.1.val ≠ w.2.val}
  have hW : IsOpen W := isOpen_biInter_finset fun g _ =>
    isOpen_ne_fun ((move_cont g).comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  have hxW : (x, x) ∈ W := by
    apply mem_iInter₂.mpr
    intro g hg
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hg
    exact (hmat g hmem).2.2.2 hne x
  obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hxW)
  let B := interior (U ∩ V) ∩ {y : HyperbolicSpace | y.val 0 < R}
  have hB : IsOpen B := isOpen_interior.inter (isOpen_lt height_cont continuous_const)
  have hxB : x ∈ B := ⟨mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hu hv), hstrict x hx⟩
  refine ⟨q, B, hc, ho, hB, ⟨x, hxB, rfl⟩, ?_⟩
  intro a ha b hb hab
  obtain ⟨g, hg, he⟩ := (hrel a b (le_of_lt ha.2) (le_of_lt hb.2)).mp hab
  by_cases hg1 : g = 1
  · subst g
    exact Subtype.ext (by simpa [act] using he)
  have hp : (a, b) ∈ W := hsub ⟨(interior_subset ha.1).1, (interior_subset hb.1).2⟩
  exact False.elim (mem_iInter₂.mp hp g (Finset.mem_erase.mpr ⟨hg1, hg⟩) he)

/-- Triangulate the finite system of oriented identifications and colour
the barycentric subdivision by face dimension. The involution indexed by a
colour pairs opposite faces across which that coordinate vanishes. The sign
alternates across each face. On lower dimensional strata, the generated
equivalence relation records all possible successive identifications. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] (q : HyperbolicSpace → M),
    Continuous q → IsOpenMap q → ∀ (R : ℝ) (S : Finset LinearSymmetry),
    (let D := {x : HyperbolicSpace | x.val 0 ≤ R ∧ ∀ g ∈ S, x.val 0 ≤ act g x.val 0}
    1 < R ∧
    (∀ g ∈ S, 0 < g.val.det ∧
      (∀ x y, lorentzForm (act g x) (act g y) = lorentzForm x y) ∧
      (∀ x : HyperbolicSpace, act g x.val ∈ hyperboloid) ∧
      (g ≠ 1 → ∀ x : HyperbolicSpace, act g x.val ≠ x.val)) ∧
    (∀ x y : HyperbolicSpace, x.val 0 ≤ R → y.val 0 ≤ R →
      (q x = q y ↔ ∃ g ∈ S, act g x.val = y.val)) ∧
    IsCompact D ∧ (∀ x ∈ D, x.val 0 < R) ∧ q '' D = univ) →
      ∃ (m : ℕ) (f : Fin m → {t : Fin 4 → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} → M),
      ((∀ i, Continuous (f i)) ∧ (∀ z, ∃ i t, f i t = z) ∧
        ∃ (s : Fin 4 → Equiv.Perm (Fin m)) (sign : Fin m → Bool),
          (∀ a i, s a (s a i) = i ∧ sign (s a i) ≠ sign i) ∧
          ∀ i j t u, f i t = f j u ↔ t = u ∧
            Relation.EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s a k = l) i j)

/-- Recognition of a single graph neighbourhood with its marked boundary. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M],
    (∀ z : M, ∃ (f : HyperbolicSpace → M) (U : Set HyperbolicSpace),
      Continuous f ∧ IsOpenMap f ∧ IsOpen U ∧ z ∈ f '' U ∧ InjOn f U) →
    ∀ (m : ℕ) (f : Fin m → {t : Fin 4 → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} → M),
      ((∀ i, Continuous (f i)) ∧ (∀ z, ∃ i t, f i t = z) ∧
        ∃ (s : Fin 4 → Equiv.Perm (Fin m)) (sign : Fin m → Bool),
          (∀ a i, s a (s a i) = i ∧ sign (s a i) ≠ sign i) ∧
          ∀ i j t u, f i t = f j u ↔ t = u ∧
            Relation.EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s a k = l) i j) →
    ∀ A B : Finset (Fin 4), A.card = 2 → B.card = 2 → Disjoint A B →
      ∃ (g : ℕ) (e : ↥(handlebody g) ≃ₜ
          ↥({z : M | ∃ i t, f i t = z ∧ (∑ a ∈ B, t.val a) ≤ ∑ a ∈ A, t.val a})),
        (fun x => (e x).val) '' handlebodyBoundary g =
          {z : M | ∃ i t, f i t = z ∧ (∑ a ∈ B, t.val a) = ∑ a ∈ A, t.val a}

/-- The closed boundary surface determines the number of handles. -/
def H3 : Prop :=
  ∀ g h : ℕ, Nonempty (↥(handlebodyBoundary g) ≃ₜ ↥(handlebodyBoundary h)) → g = h

theorem halves {M : Type} [TopologicalSpace M] {m : ℕ}
    {f : Fin m → {t : Fin 4 → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} → M}
    (hf : ((∀ i, Continuous (f i)) ∧ (∀ z, ∃ i t, f i t = z) ∧
        ∃ (s : Fin 4 → Equiv.Perm (Fin m)) (sign : Fin m → Bool),
          (∀ a i, s a (s a i) = i ∧ sign (s a i) ≠ sign i) ∧
          ∀ i j t u, f i t = f j u ↔ t = u ∧
            Relation.EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s a k = l) i j)) (A B : Finset (Fin 4)) :
    let side := fun (A B : Finset (Fin 4)) =>
      {z : M | ∃ i t, f i t = z ∧ (∑ a ∈ B, t.val a) ≤ ∑ a ∈ A, t.val a}
    side A B ∪ side B A = univ ∧ side A B ∩ side B A =
      {z : M | ∃ i t, f i t = z ∧ (∑ a ∈ B, t.val a) = ∑ a ∈ A, t.val a} := by
  dsimp only
  obtain ⟨_, hsur, _, _, _, hglue⟩ := hf
  constructor
  · apply eq_univ_of_forall
    intro z
    obtain ⟨i, t, ht⟩ := hsur z
    rcases le_total (∑ a ∈ B, t.val a) (∑ a ∈ A, t.val a) with h | h
    · exact Or.inl ⟨i, t, ht, h⟩
    · exact Or.inr ⟨i, t, ht, h⟩
  · ext z
    constructor
    · rintro ⟨⟨i, t, ht, h⟩, j, u, hu, h'⟩
      have e := ((hglue i j t u).mp (ht.trans hu.symm)).1
      subst u
      exact ⟨i, t, ht, le_antisymm h h'⟩
    · rintro ⟨i, t, ht, h⟩
      exact ⟨⟨i, t, ht, h.le⟩, i, t, ht, h.ge⟩

private theorem boundary_image {M : Type} [TopologicalSpace M] {A D : Set M} {g : ℕ}
    (e : ↥(handlebody g) ≃ₜ ↥A)
    (he : (fun x => (e x).val) '' handlebodyBoundary g = D) :
    Nonempty (↥(handlebodyBoundary g) ≃ₜ ↥D) := by
  let f : ↥(handlebodyBoundary g) → M := fun x => (e x.val).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp IsEmbedding.subtypeVal)
  have hr : range f = D := (image_eq_range _ _).symm.trans he
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

theorem main : H1 → H2 → H3 → OMA.R_opg_rank_vs_genus_R1.H1 := by
  intro tri thick genus Γ hi hd hf hb M top hT hC q hc ho hs hq
  obtain ⟨R, S, hw⟩ := finite_window Γ hi hd hf hb q ho hs hq
  have := hyp_pathConnected
  have := hs.connectedSpace hc
  have hloc := charts_of_window hc ho hw
  obtain ⟨m, f, hcol⟩ := tri M q hc ho R S hw
  let A : Finset (Fin 4) := {0, 1}
  let B : Finset (Fin 4) := {2, 3}
  have ha : A.card = 2 := by decide
  have hbb : B.card = 2 := by decide
  have hab : Disjoint A B := by decide
  obtain ⟨g, l, hl⟩ := thick M hloc m f hcol A B ha hbb hab
  obtain ⟨h, r, hr⟩ := thick M hloc m f hcol B A hbb ha hab.symm
  obtain ⟨hu, he⟩ := halves hcol A B
  rw [← he] at hl
  rw [← (halves hcol B A).2, inter_comm] at hr
  obtain ⟨L⟩ := boundary_image l hl
  obtain ⟨P⟩ := boundary_image r hr
  have e := genus g h ⟨L.trans P.symm⟩
  subst h
  exact ⟨g, _, _, l, r, hu, hl, hr⟩

end OMA.R_opg_rank_vs_genus_R1_H1_R1
