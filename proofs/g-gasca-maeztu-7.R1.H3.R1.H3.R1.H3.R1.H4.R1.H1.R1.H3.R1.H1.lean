import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
# Parity in the face inequality

Equality in the face bound forces each quadrilateral chamber to have two
adjacent sides that receive a charge from triangles. Flipping either of
the other two signs preserves the pair of uncharged sides. Consequently
the quadrilaterals occur in blocks of four. Euler's count then gives even
total vertex valency. In a tight dual incidence bound every unmarked
vertex is ordinary, so the incidence count on the marked nodes is even.

The arrangement and face-count lemmas are adapted from @drdedge,
lefttosolve2/open-math-agents PR #354602 (Apache-2.0).
The degree-seven statement is by @thatoneguy006.
-/

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
noncomputable def traces (A : Finset Point) := A.powerset.filter (IsLine A)
noncomputable def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace GascaFaces
open Finset
def indicator (i r : ℕ) : ℕ := if r = i then 1 else 0
def penalty (r : ℕ) : ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
end GascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def valency (L : Finset (Finset Point)) (x : Point) : ℕ :=
  (L.filter fun l => x ∈ l).card
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace GascaArr
open Finset
open scoped Classical Matrix
abbrev Vec := Fin 3 → ℝ
noncomputable def pencil (L : Finset Vec) (x : Vec) : Finset Vec :=
  L.filter fun l => l ⬝ᵥ x = 0
noncomputable def vertices (L : Finset Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun S => 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x
structure Arrangement (L : Finset Vec) : Prop where
  nonempty : L.Nonempty
  ne_zero : ∀ l ∈ L, l ≠ 0
  distinct : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
  four : ∀ l ∈ L, 4 ≤ ((vertices L).filter fun S => l ∈ S).card
def FaceInequality : Prop :=
  ∀ L : Finset Vec, Arrangement L →
    (7 : ℤ) ≤ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ))
end GascaArr
end
section
namespace GascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L : Finset Vec) : Prop :=
  (∀ l ∈ L, l ≠ 0) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
lemma Good.mono {L M : Finset Vec} (h : Good M) (s : L ⊆ M) : Good L :=
  ⟨fun l hl => h.1 l (s hl), fun l hl m hm => h.2 l (s hl) m (s hm)⟩
def K (l : Vec) : Submodule ℝ Vec where
  carrier := {x | l ⬝ᵥ x = 0}
  add_mem' := by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [dotProduct_smul]
lemma mem_K {l x : Vec} : x ∈ K l ↔ l ⬝ᵥ x = 0 := Iff.rfl
abbrev cr (l m : Vec) : Vec := crossProduct l m
lemma cr_ne {l m : Vec} (h : LinearIndependent ℝ ![l, m]) : cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m : Vec) : l ⬝ᵥ cr l m = 0 := by
  simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]; ring
lemma right_cr (l m : Vec) : m ⬝ᵥ cr l m = 0 := dot_cross_self l m
lemma sq_pos {w : Vec} (h : w ≠ 0) : w ⬝ᵥ w ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)
lemma para {l m x : Vec} (h : LinearIndependent ℝ ![l, m]) (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) :
    ∃ c : ℝ, x = c • cr l m := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m), ?_⟩
  have key : (cr l m ⬝ᵥ cr l m) • x = (cr l m ⬝ᵥ x) • cr l m := by
    simp only [dotProduct, Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ w, one_smul]
lemma solve {l m : Vec} (h : LinearIndependent ℝ ![l, m]) (a b : ℝ) :
    ∃ v : Vec, l ⬝ᵥ v = a ∧ m ⬝ᵥ v = b := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l), ?_, ?_⟩ <;>
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ w]
    simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
lemma same {l m x y : Vec} (h : LinearIndependent ℝ ![l, m]) (hx : x ≠ 0)
    (lx : l ⬝ᵥ x = 0) (mx : m ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (my : m ⬝ᵥ y = 0) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨a, rfl⟩ := para h lx mx
  obtain ⟨b, rfl⟩ := para h ly my
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
lemma nudge (L : Finset Vec) (p v : Vec) :
    ∃ e : ℝ, 0 < e ∧ ∀ l ∈ L, ∀ s : ℝ, 0 < s * (l ⬝ᵥ p) → 0 < s * (l ⬝ᵥ (p + e • v)) := by
  have h : ∀ l ∈ L, ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p ≠ 0 → 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by
    intro l _
    by_cases z : l ⬝ᵥ p = 0
    · simp [z]
    have c : Continuous fun e : ℝ => (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by fun_prop
    have t := (c.tendsto 0).eventually (lt_mem_nhds (a := (0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨e, he, pos⟩ := (((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e, pos, fun l hl s hs => ?_⟩
  have z : l ⬝ᵥ p ≠ 0 := by rintro z; simp [z] at hs
  have q := mul_pos hs (he l hl z)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have sq : 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p) := mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C : Finset Vec) (l : Vec) : ℝ := if l ∈ C then 1 else -1
lemma sg_congr {C D : Finset Vec} {l : Vec} (h : l ∈ C ↔ l ∈ D) : sg C l = sg D l := by
  simp [sg, h]
lemma sg_mem {C : Finset Vec} {l : Vec} (h : l ∈ C) : sg C l = 1 := if_pos h
lemma sg_not {C : Finset Vec} {l : Vec} (h : l ∉ C) : sg C l = -1 := if_neg h
lemma sg_or (C : Finset Vec) (l : Vec) : sg C l = 1 ∨ sg C l = -1 := by
  unfold sg; split <;> simp
noncomputable def topes (L : Finset Vec) (U : Submodule ℝ Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
lemma mem_topes {L : Finset Vec} {U : Submodule ℝ Vec} {C : Finset Vec} :
    C ∈ topes L U ↔ C ⊆ L ∧ ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [topes]
theorem topes_insert {L : Finset Vec} {U : Submodule ℝ Vec} {m : Vec} (hm : m ∉ L)
    (hU : ∃ v ∈ U, m ⬝ᵥ v ≠ 0) :
    (topes (insert m L) U).card = (topes L U).card + (topes L (U ⊓ K m)).card := by
  let A : ℝ → Finset (Finset Vec) := fun s => L.powerset.filter fun C =>
    ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
  have memA (s C) : C ∈ A s ↔ C ⊆ L ∧ ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧
      ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by simp [A]
  have ne {l} (hl : l ∈ L) : l ≠ m := fun e => hm (e ▸ hl)
  have h1 : topes (insert m L) U = (A 1).image (insert m) ∪ A (-1) := by
    ext C
    simp only [mem_topes, mem_union, mem_image, memA, forall_mem_insert]
    constructor
    · rintro ⟨sub, x, hx, h0, h⟩
      by_cases c : m ∈ C
      · refine Or.inl ⟨C.erase m, ⟨by rwa [← subset_insert_iff], x, hx, ?_, fun l hl => ?_⟩,
          insert_erase c⟩
        · rwa [sg_mem c] at h0
        · rw [sg_congr (D := C) (by simp [ne hl])]; exact h l hl
      · exact Or.inr ⟨(subset_insert_iff_of_notMem c).1 sub, x, hx, by rwa [sg_not c] at h0, h⟩
    · rintro (⟨D, ⟨sub, x, hx, h0, h⟩, rfl⟩ | ⟨sub, x, hx, h0, h⟩)
      · refine ⟨insert_subset_insert _ sub, x, hx, by rwa [sg_mem (mem_insert_self _ _)],
          fun l hl => ?_⟩
        rw [sg_congr (D := D) (by simp [ne hl])]; exact h l hl
      · exact ⟨sub.trans (subset_insert _ _), x, hx, by rwa [sg_not fun c => hm (sub c)], h⟩
  have dis : Disjoint ((A 1).image (insert m)) (A (-1)) := by
    rw [disjoint_left]
    rintro _ h c
    obtain ⟨D, _, rfl⟩ := mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert m) (A 1 : Set (Finset Vec)) := by
    intro C hC D hD e
    have c : m ∉ C := fun h => hm (((memA _ _).1 hC).1 h)
    have d : m ∉ D := fun h => hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c, ← erase_insert d]
    exact congrArg (fun S => S.erase m) e
  have h2 : A 1 ∪ A (-1) = topes L U := by
    ext C
    simp only [mem_topes, mem_union, memA]
    constructor
    · rintro (⟨s, x, hx, _, h⟩ | ⟨s, x, hx, _, h⟩) <;> exact ⟨s, x, hx, h⟩
    · rintro ⟨s, x, hx, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      obtain ⟨e, pos, he⟩ := nudge (insert m L) x v
      have z : m ⬝ᵥ (x + e • v) ≠ 0 ∨ m ⬝ᵥ x ≠ 0 := by
        by_contra n
        push Not at n
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, n.2, zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y, hy, my, k⟩ : ∃ y ∈ U, m ⬝ᵥ y ≠ 0 ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        rcases z with z | z
        · exact ⟨_, U.add_mem hx (U.smul_mem e hv), z,
            fun l hl => he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x, hx, z, h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s, y, hy, by linarith, k⟩
      · exact Or.inl ⟨s, y, hy, by linarith, k⟩
  have h3 : A 1 ∩ A (-1) = topes L (U ⊓ K m) := by
    ext C
    simp only [mem_topes, mem_inter, memA, Submodule.mem_inf, mem_K]
    constructor
    · rintro ⟨⟨s, x, hx, mx, h⟩, _, y, hy, my, k⟩
      refine ⟨s, (-(m ⬝ᵥ y)) • x + (m ⬝ᵥ x) • y,
        ⟨U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy), ?_⟩, fun l hl => ?_⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have := h l hl; have := k l hl
        have a := mul_pos (by linarith : 0 < -(m ⬝ᵥ y)) (h l hl)
        have b := mul_pos (by linarith : 0 < m ⬝ᵥ x) (k l hl)
        linarith
    · rintro ⟨s, x, ⟨hx, mx⟩, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      have go (t : ℝ) (ht : t ≠ 0) : ∃ y ∈ U, 0 < t * (m ⬝ᵥ y) ∧
          ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        obtain ⟨e, pos, he⟩ := nudge L x ((t * (m ⬝ᵥ v)) • v)
        refine ⟨_, U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)), ?_, fun l hl => he l hl _ (h l hl)⟩
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, mx, zero_add]
        have : 0 < e * ((t * (m ⬝ᵥ v)) * (t * (m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s, go 1 (by norm_num)⟩, s, go (-1) (by norm_num)⟩
  rw [h1, card_union_of_disjoint dis, card_image_of_injOn inj, ← h2, ← h3,
    card_union_add_card_inter]
lemma mem_pencil {L : Finset Vec} {x k : Vec} : k ∈ pencil L x ↔ k ∈ L ∧ k ⬝ᵥ x = 0 := by
  simp [pencil]
noncomputable def pts (L : Finset Vec) (U : Submodule ℝ Vec) (c : ℕ) : Finset (Finset Vec) :=
  L.powerset.filter fun S => c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x
lemma mem_pts {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {S : Finset Vec} :
    S ∈ pts L U c ↔ c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x := by
  simp only [pts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, x, _, _, rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L : Finset Vec) : vertices L = pts L ⊤ 2 := by
  ext S; simp [vertices, pts]
lemma mem_vertices {L S : Finset Vec} :
    S ∈ vertices L ↔ 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x := by
  simp [vertices_eq, mem_pts]
lemma pencil_erase {L : Finset Vec} {m : Vec} (hm : m ∉ L) (x : Vec) :
    (pencil (insert m L) x).erase m = pencil L x := by
  ext k
  simp only [mem_erase, mem_pencil, mem_insert]
  constructor
  · rintro ⟨n, h | h, z⟩
    · exact absurd h n
    · exact ⟨h, z⟩
  · rintro ⟨h, z⟩
    exact ⟨fun e => hm (e ▸ h), Or.inr h, z⟩
lemma pencil_eq {l k x y : Vec} (h : LinearIndependent ℝ ![l, k]) (hx : x ≠ 0) (hy : y ≠ 0)
    (lx : l ⬝ᵥ x = 0) (kx : k ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (ky : k ⬝ᵥ y = 0) (M : Finset Vec) :
    pencil M x = pencil M y := by
  obtain ⟨c, rfl⟩ := same h hx lx kx ly ky
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  ext j; simp [mem_pencil, hc]
theorem pts_insert {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {m : Vec} (hm : m ∉ L)
    (rigid : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → pencil L x = pencil L y →
      c ≤ (pencil L x).card → pencil (insert m L) x = pencil (insert m L) y)
    (f : Finset Vec → ℕ) :
    ∑ S ∈ (pts (insert m L) U c).filter (fun S => c ≤ (S.erase m).card), f (S.erase m) =
      ∑ S ∈ pts L U c, f S := by
  refine sum_nbij (fun S => S.erase m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S h
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    exact mem_pts.2 ⟨n, x, hx, z, pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨k, _⟩ := mem_filter.1 k
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    obtain ⟨_, y, hy, w, rfl⟩ := mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    refine ⟨pencil (insert m L) x, ?_, pencil_erase hm x⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pts, pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le), x, hx, z, rfl⟩, n⟩
lemma topes_empty (U : Submodule ℝ Vec) : (topes ∅ U).card = 1 := by
  have : topes ∅ U = {∅} := by
    ext C; simp only [mem_topes, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, U.zero_mem, by simp⟩⟩
  rw [this, card_singleton]
lemma topes_single {U : Submodule ℝ Vec} {k : Vec} (h : ∃ v ∈ U, k ⬝ᵥ v ≠ 0) :
    (topes {k} U).card = 2 := by
  have := topes_insert (notMem_empty k) h
  rwa [topes_empty, topes_empty] at this
lemma topes_point {L : Finset Vec} (ne : L.Nonempty) {l m : Vec}
    (h : LinearIndependent ℝ ![l, m]) (off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0) :
    (topes L (K l ⊓ K m)).card = 2 := by
  have e : topes L (K l ⊓ K m) =
      {L.filter fun k => 0 < k ⬝ᵥ cr l m, L.filter fun k => k ⬝ᵥ cr l m < 0} := by
    ext C
    simp only [mem_topes, Submodule.mem_inf, mem_K, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, x, ⟨hl, hm⟩, hx⟩
      obtain ⟨c, rfl⟩ := para h hl hm
      simp only [dotProduct_smul, smul_eq_mul] at hx
      have c0 : c ≠ 0 := by
        obtain ⟨k, hk⟩ := ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
      · left
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
    · rintro (rfl | rfl)
      · refine ⟨filter_subset _ _, cr l m, ⟨left_cr l m, right_cr l m⟩, fun k hk => ?_⟩
        by_cases p : 0 < k ⬝ᵥ cr l m
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filter_subset _ _, -cr l m, ⟨by simp, by simp⟩, fun k hk => ?_⟩
        rw [dotProduct_neg]
        by_cases p : k ⬝ᵥ cr l m < 0
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e, card_pair]
  obtain ⟨k, hk⟩ := ne
  intro q
  have := congrArg (k ∈ ·) q
  simp only [mem_filter, hk, true_and, eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]
theorem line_topes {l : Vec} {L : Finset Vec} (ne : L.Nonempty) (hl : l ∉ L)
    (good : Good (insert l L)) : (topes L (K l)).card = 2 * (pts L (K l) 1).card := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind : LinearIndependent ℝ ![l, k] := good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_single ⟨v, a, by rw [b]; norm_num⟩]
    have : pts {k} (K l) 1 = {{k}} := by
      ext S
      rw [mem_pts, mem_singleton]
      constructor
      · rintro ⟨n, x, _, _, rfl⟩
        exact (subset_singleton_iff.1 (filter_subset _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp, cr l k, left_cr l k, cr_ne ind, ?_⟩
        ext j; simp only [mem_pencil, mem_singleton]
        exact ⟨fun h => ⟨h, h ▸ right_cr l j⟩, fun h => h.1⟩
    rw [this]; rfl
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have lm : l ≠ m := fun e => hl (by simp [e])
    have hl' : l ∉ L := fun e => hl (mem_insert_of_mem e)
    have ind : LinearIndependent ℝ ![l, m] := good.2 l (by simp) m (by simp) lm
    have good' : Good (insert l L) := good.mono (insert_subset_insert _ (subset_insert _ _))
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_insert hm ⟨v, a, by rw [b]; norm_num⟩, ih hl' good']
    have E := pts_insert (U := K l) (c := 1) hm (by
      intro x hx y hy x0 y0 e n
      obtain ⟨k, hk⟩ := card_pos.1 n
      have hk' := e ▸ hk
      rw [mem_pencil] at hk hk'
      exact pencil_eq (good'.2 l (by simp) k (by simp [hk.1]) (fun e => hl' (e ▸ hk.1)))
        x0 y0 hx hk.2 hy hk'.2 _) (fun _ => 1)
    rw [← card_eq_sum_ones, ← card_eq_sum_ones] at E
    rw [← E, ← card_filter_add_card_filter_not (s := pts (insert m L) (K l) 1)
      (fun S => 1 ≤ (S.erase m).card), mul_add]
    congr 1
    by_cases off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0
    · rw [topes_point ne ind off]
      have : (pts (insert m L) (K l) 1).filter (fun S => ¬ 1 ≤ (S.erase m).card) = {{m}} := by
        ext S
        rw [mem_filter, mem_singleton, mem_pts]
        constructor
        · rintro ⟨⟨n, _⟩, q⟩
          have : S.erase m = ∅ := by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp, cr l m, left_cr l m, cr_ne ind, ?_⟩, by simp⟩
          ext j
          simp only [mem_pencil, mem_singleton, mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, right_cr l j⟩
          · rintro ⟨h | h, z⟩
            · exact h
            · exact absurd z (off j h)
      rw [this]; rfl
    · push Not at off
      obtain ⟨k, hk, z⟩ := off
      rw [card_eq_zero.2, card_eq_zero.2]
      · rw [filter_eq_empty_iff]
        intro S hS q
        obtain ⟨n, x, hx, x0, rfl⟩ := mem_pts.1 hS
        rw [pencil_erase hm] at q
        have none : pencil L x = ∅ := by rw [← card_eq_zero]; omega
        obtain ⟨j, hj⟩ := card_pos.1 n
        rw [mem_pencil, mem_insert] at hj
        rcases hj with ⟨rfl | hj, jx⟩
        · obtain ⟨c, rfl⟩ := para ind hx jx
          have : k ∈ pencil L (c • cr l j) := mem_pencil.2 ⟨hk, by rw [dotProduct_smul, z, smul_zero]⟩
          rw [none] at this; exact notMem_empty _ this
        · have := mem_pencil.2 ⟨hj, jx⟩
          rw [none] at this; exact notMem_empty _ this
      · rw [eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_, x, ⟨hx, mx⟩, h⟩ := mem_topes.1 hC
        obtain ⟨c, rfl⟩ := para ind hx mx
        have := h k hk
        rw [dotProduct_smul, z] at this
        simp at this
lemma line_pts {l : Vec} {L : Finset Vec} (hl : l ∉ L) :
    ((vertices (insert l L)).filter (l ∈ ·)).card = (pts L (K l) 1).card := by
  refine card_nbij (fun S => S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h, m⟩ := mem_filter.1 h
    obtain ⟨n, x, z, rfl⟩ := mem_vertices.1 h
    refine mem_pts.2 ⟨?_, x, (mem_pencil.1 m).2, z, pencil_erase hl x⟩
    rw [card_erase_of_mem m]; omega
  · intro S h T k e
    rw [← insert_erase (mem_filter.1 h).2, ← insert_erase (mem_filter.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    have m : l ∈ pencil (insert l L) x := mem_pencil.2 ⟨mem_insert_self _ _, hx⟩
    refine ⟨pencil (insert l L) x, mem_filter.2 ⟨mem_vertices.2 ⟨?_, x, z, rfl⟩, m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl, card_erase_of_mem m] at n; omega
theorem euler {L : Finset Vec} (ne : L.Nonempty) (good : Good L) :
    (topes L ⊤).card = 2 + 2 * ∑ S ∈ vertices L, (S.card - 1) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0 := good.1 k (by simp)
    rw [topes_single ⟨k, Submodule.mem_top, sq_pos k0⟩, sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 hS
    have := card_le_card (filter_subset (fun l : Vec => l ⬝ᵥ x = 0) {k})
    rw [card_singleton] at this
    change 2 ≤ (filter (fun l : Vec => l ⬝ᵥ x = 0) {k}).card at n
    omega
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have good' := good.mono (subset_insert m L)
    rw [topes_insert hm ⟨m, Submodule.mem_top, sq_pos (good.1 m (by simp))⟩, ih good', top_inf_eq,
      line_topes ne hm good, ← line_pts hm]
    have E := pts_insert (U := ⊤) (c := 2) hm (by
      intro x _ y _ x0 y0 e n
      obtain ⟨j, hj, k, hk, jk⟩ := one_lt_card.1 n
      have hj' := e ▸ hj
      have hk' := e ▸ hk
      rw [mem_pencil] at hj hk hj' hk'
      exact pencil_eq (good'.2 j hj.1 k hk.1 jk) x0 y0 hj.2 hk.2 hj'.2 hk'.2 _)
      (fun S => S.card - 1)
    rw [← vertices_eq, ← vertices_eq, sum_filter] at E
    rw [← E, card_filter, add_assoc, ← mul_add, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun S hS => ?_
    have n := (mem_vertices.1 hS).1
    by_cases h : m ∈ S
    · rw [card_erase_of_mem h, if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h, if_neg h, if_pos n]; rfl
noncomputable def fl (C : Finset Vec) (l : Vec) : Finset Vec := symmDiff C {l}
lemma mem_fl {C : Finset Vec} {l k : Vec} : k ∈ fl C l ↔ (k ∈ C ∧ k ≠ l) ∨ (k = l ∧ k ∉ C) := by
  simp [fl, mem_symmDiff]
lemma fl_fl (C : Finset Vec) (l : Vec) : fl (fl C l) l = C := by
  simp [fl]
lemma sg_fl (C : Finset Vec) (l : Vec) : sg (fl C l) l = -sg C l := by
  by_cases h : l ∈ C <;> simp [sg, mem_fl, h]
lemma sg_fl_ne (C : Finset Vec) {l k : Vec} (h : k ≠ l) : sg (fl C l) k = sg C k :=
  sg_congr (by simp [mem_fl, h])
lemma sg_sq (C : Finset Vec) (l : Vec) : sg C l * sg C l = 1 := by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C : Finset Vec} {l : Vec} (h : C ⊆ L) (hl : l ∈ L) : fl C l ⊆ L := by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L : Finset Vec) : Finset (Finset Vec) := topes L ⊤
lemma mem_T {L C : Finset Vec} : C ∈ T L ↔ C ⊆ L ∧ ∃ x : Vec, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [T, mem_topes]
noncomputable def walls (L C : Finset Vec) : Finset Vec := L.filter fun l => fl C l ∈ T L
lemma mem_walls {L C : Finset Vec} {l : Vec} : l ∈ walls L C ↔ l ∈ L ∧ fl C l ∈ T L := by
  simp [walls]
theorem walls_suffice {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {z : Vec}
    (hz : ∀ l ∈ walls L C, 0 < sg C l * (l ⬝ᵥ z)) : ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ z) := by
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  let P : Finset (Finset Vec) := L.powerset.filter fun W =>
    ∀ y : Vec, (∀ l ∈ W, 0 < sg C l * (l ⬝ᵥ y)) → ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W, hW, min⟩ := P.exists_min_image card ⟨L, by simp [P]⟩
  obtain ⟨WL, suff⟩ := mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn => hz n (mem_walls.2 ⟨WL hn, ?_⟩)
  have bad : W.erase n ∉ P := fun h => by
    have := min _ h
    rw [card_erase_of_mem hn] at this
    have := card_pos.2 ⟨n, hn⟩
    omega
  simp only [P, mem_filter, mem_powerset, (erase_subset n W).trans WL, true_and, not_forall] at bad
  obtain ⟨y, hy, k, hk, nk⟩ := bad
  have ny : sg C n * (n ⬝ᵥ y) ≤ 0 := by
    by_contra q
    refine nk (suff y (fun l hl => ?_) k hk)
    by_cases e : l = n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e, hl⟩)
  have nx := hx n (WL hn)
  have ns := sg_sq C n
  set p : Vec := (-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np : n ⬝ᵥ p = 0 := by
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have wp : ∀ l ∈ W, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a := mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b := mul_pos nx (hy l (mem_erase.2 ⟨e, hl⟩))
    linarith
  have lp : ∀ l ∈ L, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    by_contra q
    obtain ⟨v, v1, v2⟩ := solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t, pos, ht⟩ := nudge W p v
    have := suff (p + t • v) (fun j hj => ?_) l hl
    · rw [dotProduct_add, dotProduct_smul, v2, smul_eq_mul] at this
      have := sg_sq C l
      nlinarith
    · by_cases e : j = n
      · subst e
        rw [dotProduct_add, dotProduct_smul, v1, np, smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t, pos, ht⟩ := nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn), p + t • (-x), fun l hl => ?_⟩
  by_cases e : l = n
  · subst e
    rw [sg_fl, dotProduct_add, dotProduct_smul, dotProduct_neg, np, smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B : Finset Vec} (h : B.card ≤ 2) : ∃ u : Vec, u ≠ 0 ∧ ∀ b ∈ B, b ⬝ᵥ u = 0 := by
  let f : Vec →ₗ[ℝ] (B → ℝ) := (Matrix.of fun b : B => (b : Vec)).mulVecLin
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨u, u0, fun b hb => congrFun (LinearMap.mem_ker.1 hu) ⟨b, hb⟩⟩
lemma _root_.GascaArr.Arrangement.good {L : Finset Vec} (h : Arrangement L) : Good L := ⟨h.ne_zero, h.distinct⟩
theorem blocked {L C A B : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L)
    (cA : A.card ≤ 2) (cB : B.card ≤ 2) (hW : ∀ l ∈ walls L C, l ∈ A ∨ l ∈ B)
    (hA : ∀ a ∈ A, a ∈ walls L C ∧ ∀ l ∈ walls L (fl C a), l = a ∨ l ∈ B) : False := by
  have good := arr.good
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  obtain ⟨u, u0, hu⟩ := common_zero cB
  have conc : ∀ k ∈ L, k ∉ A → k ⬝ᵥ u = 0 := by
    intro k hk kA
    by_contra ku
    obtain ⟨t, pos, ht⟩ := nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z := (-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz : 0 < -sg C k * (k ⬝ᵥ z) := by
      refine ht k hk _ ?_
      rw [dotProduct_smul, smul_eq_mul]
      nlinarith [sg_sq C k, mul_self_pos.2 ku]
    have van : ∀ l ∈ L, l ⬝ᵥ u = 0 → 0 < sg C l * (l ⬝ᵥ z) := by
      intro l hl e
      rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, e, smul_zero, zero_add, smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz : ∀ l ∈ L, l ⬝ᵥ z ≠ 0 := by
      intro l hl e
      by_cases q : l ⬝ᵥ u = 0
      · have := van l hl q; simp [e] at this
      · have := ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul, smul_eq_mul]
          have : sg C k ≠ 0 := fun h => by have := sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all : ∀ a ∈ A, 0 < sg C a * (a ⬝ᵥ z)
    · have := walls_suffice good hC (z := z) (fun l hl => (hW l hl).elim (all l)
        fun b => van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a, ha, na⟩ := all
      obtain ⟨wa, h⟩ := hA a ha
      obtain ⟨aL, aT⟩ := mem_walls.1 wa
      have na' : 0 < sg (fl C a) a * (a ⬝ᵥ z) := by
        rw [sg_fl]
        have : sg C a * (a ⬝ᵥ z) ≠ 0 := mul_ne_zero
          (fun h => by have := sg_sq C a; simp [h] at this) (nz a aL)
        have := lt_of_le_of_ne na this
        linarith
      have := walls_suffice good aT (z := z) (fun l hl => ?_) k hk
      · rw [sg_fl_ne C (fun e : k = a => kA (e.symm ▸ ha))] at this; linarith
      · by_cases e : l = a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m, hm, mA⟩ : ∃ m ∈ L, m ∈ A → L ⊆ A := by
    by_cases h : L ⊆ A
    · obtain ⟨m, hm⟩ := arr.nonempty; exact ⟨m, hm, fun _ => h⟩
    · obtain ⟨m, hm, n⟩ := not_subset.1 h; exact ⟨m, hm, fun q => absurd q n⟩
  have cover : (vertices L).filter (m ∈ ·) ⊆
      insert (pencil L u) (A.image fun k => pencil L (cr m k)) := by
    intro S hS
    obtain ⟨hS, mS⟩ := mem_filter.1 hS
    obtain ⟨n, y, y0, rfl⟩ := mem_vertices.1 hS
    obtain ⟨k, kS, km⟩ := exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind := good.2 m hm k kS.1 km.symm
    by_cases kA : k ∈ A
    · exact mem_insert_of_mem (mem_image.2 ⟨k, kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h => kA (mA h kS.1)) (conc k kS.1 kA) _
  have := arr.four m hm
  have := card_le_card cover
  have := card_insert_le (pencil L u) (A.image fun k => pencil L (cr m k))
  have := card_image_le (s := A) (f := fun k => pencil L (cr m k))
  omega
noncomputable def dbl (L C : Finset Vec) : Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)
lemma mem_dbl {L C S : Finset Vec} : S ∈ dbl L C ↔ S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x) := by
  simp only [dbl, mem_filter, mem_vertices, and_iff_right_iff_imp]
  rintro ⟨h, x, x0, e, _⟩
  exact ⟨h.ge, x, x0, e⟩
lemma dbl_tope {L C S : Finset Vec} (good : Good L) (sub : C ⊆ L) (h : S ∈ dbl L C) : C ∈ T L := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  obtain ⟨l, m, lm, e⟩ := card_eq_two.1 c
  have hl : l ∈ pencil L x := by simp [e]
  have hm : m ∈ pencil L x := by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v, v1, v2⟩ := solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t, pos, ht⟩ := nudge L x v
  refine mem_T.2 ⟨sub, x + t • v, fun k hk => ?_⟩
  by_cases z : k ⬝ᵥ x = 0
  · have : k ∈ ({l, m} : Finset Vec) := e ▸ mem_pencil.2 ⟨hk, z⟩
    rw [mem_insert, mem_singleton] at this
    rw [dotProduct_add, dotProduct_smul, z, smul_eq_mul]
    have := sg_sq C k
    rcases this with _
    rcases ‹k = l ∨ k = m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have := sg_sq C k; simp [h] at this
lemma dbl_fl {L C S : Finset Vec} {l : Vec} (h : S ∈ dbl L C) (hl : l ∈ S) : S ∈ dbl L (fl C l) := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  refine mem_dbl.2 ⟨c, x, x0, rfl, fun k hk => ?_⟩
  by_cases e : k = l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S : Finset Vec} (h : S ∈ dbl L C) : S ⊆ L := by
  obtain ⟨_, x, _, rfl, _⟩ := mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S : Finset Vec} (good : Good L) (hC : C ∈ T L) (h : S ∈ dbl L C) :
    S ⊆ walls L C := fun _ hl => mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C : Finset Vec) (l : Vec) : ℕ := ((dbl L C).filter (l ∈ ·)).card
lemma deg_fl (L C : Finset Vec) (l : Vec) : deg L (fl C l) l = deg L C l := by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter, and_congr_left_iff]
  exact fun hl => ⟨fun h => fl_fl C l ▸ dbl_fl h hl, fun h => dbl_fl h hl⟩
lemma dep {l x y z : Vec} (l0 : l ≠ 0) (hx : l ⬝ᵥ x = 0) (hy : l ⬝ᵥ y = 0) (hz : l ⬝ᵥ z = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ m : Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]
  have d : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨l, l0, by
    ext i; fin_cases i <;> simpa [M, Matrix.mulVec, dotProduct_comm] using by assumption⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0, v 1, v 2, ?_, fun m => ?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i := congrFun hv i
    simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2
lemma deg_le {L : Finset Vec} (good : Good L) (C : Finset Vec) {l : Vec} (hl : l ∈ L) :
    deg L C l ≤ 2 := by
  by_contra n
  obtain ⟨S₁, h₁, S₂, h₂, S₃, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card.1 (not_le.1 n)
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ (m x : Vec), m ∈ L ∧ l ⬝ᵥ x = 0 ∧ m ⬝ᵥ x = 0 ∧
      (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)) ∧ S = pencil L x ∧ S = {l, m} := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1 (by rw [card_erase_of_mem lS, c] : ((pencil L x).erase l).card = 1)
    have mS := mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m, x, mS.1, (mem_pencil.1 lS).2, mS.2, w, rfl, by rw [← hm, insert_erase lS]⟩
  obtain ⟨a, x, aL, lx, ax, wx, ex, e₁⟩ := get _ h₁
  obtain ⟨b, y, bL, ly, hby, wy, ey, e₂⟩ := get _ h₂
  obtain ⟨c, z, cL, lz, cz, wz, ez, e₃⟩ := get _ h₃
  have str : ∀ {S R : Finset Vec} {m w : Vec}, S ≠ R → S = {l, m} → R.card = 2 → S.card = 2 →
      l ∈ R → R = pencil L w → m ∈ L → (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ w)) →
      0 < sg C m * (m ⬝ᵥ w) := by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q => ne ?_))
    · intro h; have := sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e, insert_subset_iff, singleton_subset_iff]
      exact ⟨lR, eR ▸ mem_pencil.2 ⟨mL, q⟩⟩
  have c₁ := (mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂ := (mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃ := (mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁ := (mem_filter.1 h₁).2
  have l₂ := (mem_filter.1 h₂).2
  have l₃ := (mem_filter.1 h₃).2
  have ay := str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az := str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx := str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz := str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx := str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy := str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p, q, r, nz, rel⟩ := dep (good.1 l hl) lx ly lz
  have ra : q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z)) = 0 := by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb : p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z)) = 0 := by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc : p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y)) = 0 := by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two : ∀ {s t u v : ℝ}, 0 < u → 0 < v → s * u + t * v = 0 →
      (0 < s → t < 0) ∧ (s < 0 → 0 < t) ∧ (s = 0 → t = 0) := by
    intro s t u v hu hv h
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · by_contra n; nlinarith [mul_pos hs hu, mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu, mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A := two ay az ra
  have B := two bx bz rb
  have D := two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h, A.1 (D.2.1 h)]
  · simp [h, D.2.2 h, B.2.2 h] at nz
  · linarith [B.1 h, A.2.1 (D.1 h)]
lemma eight {L S : Finset Vec} (arr : Arrangement L) (hS : S ∈ vertices L) (c : S.card = 2) :
    8 ≤ ((T L).filter (S ∈ dbl L ·)).card := by
  have good := arr.good
  obtain ⟨_, x, x0, e⟩ := mem_vertices.1 hS
  obtain ⟨k, kL, kx⟩ : ∃ k ∈ L, k ⬝ᵥ x ≠ 0 := by
    by_contra n
    push Not at n
    have eq : S = L := by rw [e]; exact filter_true_of_mem n
    obtain ⟨l, hl⟩ := arr.nonempty
    have h : (vertices L).filter (l ∈ ·) ⊆ {S} := by
      intro R hR
      obtain ⟨n, y, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have := card_le_card h
    have := arr.four l hl
    simp at *; omega
  let F : Vec → Finset (Finset Vec) := fun y =>
    S.powerset.image fun R => (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
  have hF : ∀ y : Vec, y ≠ 0 → S = pencil L y →
      (F y).card = 4 ∧ F y ⊆ (T L).filter (S ∈ dbl L ·) := by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn, card_powerset, c]
      · rfl
      intro R hR Q hQ eq
      have key : ∀ R ∈ S.powerset, ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) ∩ S = R := by
        intro R hR
        ext j
        simp only [mem_inter, mem_union, mem_filter]
        constructor
        · rintro ⟨h | h, jS⟩
          · rw [ey, mem_pencil] at jS; linarith [h.2, jS.2]
          · exact h
        · exact fun h => ⟨Or.inr h, mem_powerset.1 hR h⟩
      rw [← key R hR, ← key Q hQ]
      exact congrArg (· ∩ S) eq
    · intro C hC
      obtain ⟨R, hR, rfl⟩ := mem_image.1 hC
      rw [mem_powerset] at hR
      have sub : (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R ⊆ L :=
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d : S ∈ dbl L ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) := by
        refine mem_dbl.2 ⟨c, y, y0, ey, fun j hj => ?_⟩
        by_cases h : j ∈ (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have := hR h; rw [ey, mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have : ¬ 0 < j ⬝ᵥ y := fun q => h (mem_union_left _ (mem_filter.2 ⟨hj, q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d, d⟩
  obtain ⟨a₁, b₁⟩ := hF x x0 e
  obtain ⟨a₂, b₂⟩ := hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis : Disjoint (F x) (F (-x)) := by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R, hR, rfl⟩ := mem_image.1 h
    obtain ⟨Q, hQ, eq⟩ := mem_image.1 h'
    have kS : ∀ R ∈ S.powerset, k ∉ R := fun R hR h => by
      have := mem_powerset.1 hR h; rw [e, mem_pencil] at this; exact kx this.2
    have := congrArg (k ∈ ·) eq
    simp only [mem_union, mem_filter, kL, true_and, kS R hR, kS Q hQ, or_false, dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have := card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis, a₁, a₂] at this
  exact this
lemma sides {L : Finset Vec} (arr : Arrangement L) {l : Vec} (hl : l ∈ L) :
    ((T L).filter (fl · l ∈ T L)).card ≤ 4 * ((vertices L).filter (l ∈ ·)).card := by
  have ne : (L.erase l).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at n
    have e : L = {l} := n.resolve_left (ne_empty_of_mem hl)
    have h := arr.four l hl
    obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < ((vertices L).filter (l ∈ ·)).card)
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hS).1
    have := card_le_card (filter_subset (fun k : Vec => k ⬝ᵥ x = 0) L)
    have c : L.card = 1 := by rw [e, card_singleton]
    change 2 ≤ (L.filter fun k : Vec => k ⬝ᵥ x = 0).card at n
    omega
  have h := line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L), insert_erase hl] at h
  have sub : (T L).filter (fl · l ∈ T L) ⊆
      topes (L.erase l) (K l) ∪ (topes (L.erase l) (K l)).image (insert l) := by
    intro C hC
    obtain ⟨hC, hD⟩ := mem_filter.1 hC
    obtain ⟨s, x, hx⟩ := mem_T.1 hC
    obtain ⟨_, y, hy⟩ := mem_T.1 hD
    have Z : C.erase l ∈ topes (L.erase l) (K l) := by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l * (l ⬝ᵥ y)) • x + (sg C l * (l ⬝ᵥ x)) • y, ?_, fun k hk => ?_⟩
      · rw [mem_K, sg_fl]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · obtain ⟨kl, kL⟩ := mem_erase.1 hk
        rw [sg_congr (D := C) (by simp [kl])]
        have a := mul_pos (hy l hl) (hx k kL)
        have b := hy k kL
        rw [sg_fl_ne C kl] at b
        have b := mul_pos (hx l hl) b
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    by_cases c : l ∈ C
    · exact mem_union_right _ (mem_image.2 ⟨_, Z, insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact mem_union_left _ Z
  have a := card_le_card sub
  have b := card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c := card_image_le (s := topes (L.erase l) (K l)) (f := insert l)
  omega
noncomputable def send (L C : Finset Vec) (l : Vec) : ℕ :=
  if (walls L C).card = 3 ∧ deg L C l = 2 then 1 else 0
lemma handshake {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) :
    ∑ l ∈ walls L C, deg L C l = 2 * (dbl L C).card := by
  simp only [deg, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C : Finset Vec} {l : Vec} (h : deg L C l = 2) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C := by
  obtain ⟨S, R, ne, e⟩ := card_eq_two.1 h
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ m, l ≠ m ∧ S = {l, m} ∧ {l, m} ∈ dbl L C := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1
      (by rw [card_erase_of_mem lS, (mem_dbl.1 h).1] : (S.erase l).card = 1)
    have eS : S = {l, m} := by rw [← hm, insert_erase lS]
    exact ⟨m, (mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm, eS, eS ▸ h⟩
  obtain ⟨m, lm, eS, hm⟩ := get S (by rw [e]; simp)
  obtain ⟨n, ln, eR, hn⟩ := get R (by rw [e]; simp)
  exact ⟨m, n, lm, ln, fun q => ne (by rw [eS, eR, q]), hm, hn⟩
lemma across {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {l : Vec} (hl : l ∈ walls L C)
    (h : send L (fl C l) l = 1) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C ∧
      m ∈ walls L C ∧ n ∈ walls L C ∧ walls L (fl C l) = {l, m, n} := by
  have q : (walls L (fl C l)).card = 3 ∧ deg L (fl C l) l = 2 := by
    by_contra n; simp [send, n] at h
  obtain ⟨m, n, lm, ln, mn, hm, hn⟩ := nbrs (deg_fl L C l ▸ q.2)
  have hD := (mem_walls.1 hl).2
  refine ⟨m, n, lm, ln, mn, hm, hn, dbl_walls good hC hm (by simp), dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a := dbl_walls good hD (dbl_fl hm (by simp : l ∈ ({l, m} : Finset Vec)))
    have b := dbl_walls good hD (dbl_fl hn (by simp : l ∈ ({l, n} : Finset Vec)))
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1, card_eq_three.2 ⟨l, m, n, lm, ln, mn, rfl⟩]
lemma adjacent {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) (four : (walls L C).card = 4)
    {a c : Vec} (ha : a ∈ walls L C) (hc : c ∈ walls L C) (ac : a ≠ c)
    (sa : send L (fl C a) a = 1) (sc : send L (fl C c) c = 1) : {a, c} ∈ dbl L C := by
  by_contra no
  have cB : (((walls L C).erase a).erase c).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm, hc⟩), card_erase_of_mem ha, four]
  refine blocked (A := {a, c}) (B := ((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl => ?_) fun b hb => ?_
  · simp only [mem_insert, mem_singleton, mem_erase]; tauto
  · have go : ∀ {a c : Vec}, a ∈ walls L C → send L (fl C a) a = 1 → {a, c} ∉ dbl L C →
        ∀ l ∈ walls L (fl C a), l = a ∨ (l ≠ a ∧ l ≠ c ∧ l ∈ walls L C) := by
      intro a c ha sa no l hl
      obtain ⟨m, n, am, an, _, hm, hn, wm, wn, e⟩ := across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm, fun q => no (q ▸ hm), wm⟩
      · exact Or.inr ⟨an.symm, fun q => no (q ▸ hn), wn⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha, fun l hl => (go ha sa no l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc, fun l hl => (go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
theorem cell {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) :
    (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14 ≤
      5 * (walls L C).card + ∑ l ∈ walls L C, send L C l := by
  have good := arr.good
  have three : 3 ≤ (walls L C).card := by
    by_contra n
    exact blocked (A := ∅) (B := walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H := handshake good hC
  have dl : ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv : ∀ l, send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R := sum_le_sum (s := walls L C) fun l _ => recv l
  have E₁ : ∑ l ∈ walls L C, deg L C l ≤
      ∑ l ∈ walls L C, (1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have := dl l hl; split_ifs <;> omega
  have E₂ : ∑ l ∈ walls L C, 2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l ∈ walls L C, deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃ : ∑ l ∈ walls L C, (if deg L C l = 2 then 1 else 0) ≤ ∑ _l ∈ walls L C, 1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib, ← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄ := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri : (walls L C).card = 3
  · have s : ∑ l ∈ walls L C, send L C l = ∑ l ∈ walls L C, if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send, tri]
    have r : ∑ l ∈ walls L C, send L (fl C l) l = 0 := by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one : send L (fl C l) l = 1 := by
        have := recv l; split_ifs at this <;> omega
      obtain ⟨m, k, lm, lk, mk, _, _, wm, wk, e⟩ := across good hC hl one
      refine blocked (A := {l}) (B := (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl, tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton, mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl, fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm, wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm, wk⟩)
    omega
  by_cases quad : (walls L C).card = 4
  · suffices (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l ≤ 6 by omega
    by_contra big
    have d4 : (dbl L C).card = 4 := by omega
    have card : ∑ l ∈ walls L C, send L (fl C l) l =
        ((walls L C).filter fun l => send L (fl C l) l = 1).card := by
      rw [card_filter]
      refine sum_congr rfl fun l _ => ?_
      have := recv l; split_ifs at * <;> omega
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1
      (by omega : 2 < ((walls L C).filter fun l => send L (fl C l) l = 1).card)
    rw [mem_filter] at ha hb hc
    have hab := adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac := adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc := adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S, hS, nS⟩ := exists_mem_notMem_of_card_lt_card
      (s := {{a, b}, {a, c}, {b, c}}) (t := dbl L C) (by
        have := card_le_three (a := ({a, b} : Finset Vec)) (b := {a, c}) (c := {b, c}); omega)
    simp only [mem_insert, mem_singleton, not_or] at nS
    have c2 := (mem_dbl.1 hS).1
    have full : ∀ {p q r : Vec}, p ∈ walls L C → q ≠ r → p ≠ q → p ≠ r → {p, q} ∈ dbl L C →
        {p, r} ∈ dbl L C → S ≠ {p, q} → S ≠ {p, r} → p ∉ S := by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have := dl p hp
      have : ({{p, q}, {p, r}, S} : Finset (Finset Vec)) ⊆ (dbl L C).filter (p ∈ ·) := by
        intro R hR
        simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have := card_le_card this
      rw [card_eq_three.2 ⟨_, _, _, fun h => ?_, n₁.symm, n₂.symm, rfl⟩] at this
      · unfold deg at *; omega
      · have : q ∈ ({p, r} : Finset Vec) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim pq.symm qr
    have na := full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb := full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc := full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub : S ⊆ (((walls L C).erase a).erase b).erase c := by
      intro k hk
      simp only [mem_erase]
      exact ⟨fun e => nc (e ▸ hk), fun e => nb (e ▸ hk), fun e => na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have := card_le_card sub
    rw [card_erase_of_mem (by simp [mem_erase, ac.symm, bc.symm, hc.1]),
      card_erase_of_mem (by simp [mem_erase, ab.symm, hb.1]), card_erase_of_mem ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix
theorem faceInequality : FaceInequality := by
  intro L arr
  have good := arr.good
  have loc := sum_le_sum fun C (hC : C ∈ T L) => cell arr hC
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap : ∑ C ∈ T L, ∑ l ∈ walls L C, send L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, send L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have E : (T L).card = _ := euler arr.nonempty good
  have W : ∑ C ∈ T L, (walls L C).card ≤ 4 * ∑ S ∈ vertices L, S.card := by
    calc _ = ∑ l ∈ L, ((T L).filter (fl · l ∈ T L)).card := by
          simp only [walls, card_filter]; exact sum_comm
      _ ≤ ∑ l ∈ L, 4 * ((vertices L).filter (l ∈ ·)).card := sum_le_sum fun l hl => sides arr hl
      _ = _ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨_, x, _, rfl⟩ := mem_vertices.1 hS
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x ⊆ L from filter_subset _ _)]
  have D : 8 * ((vertices L).filter (·.card = 2)).card ≤ ∑ C ∈ T L, (dbl L C).card := by
    calc _ = ∑ S ∈ (vertices L).filter (·.card = 2), 8 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (vertices L).filter (·.card = 2), ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum fun S hS => eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ vertices L, ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C ⊆ vertices L from filter_subset _ _)]
  have V : ∑ S ∈ vertices L, (S.card - 1) + (vertices L).card = ∑ S ∈ vertices L, S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun S hS => Nat.sub_add_cancel (by have := (mem_vertices.1 hS).1; omega)
  have key : ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) =
      7 * (vertices L).card - 2 * ((∑ S ∈ vertices L, S.card : ℕ) : ℤ)
        - 2 * (((vertices L).filter (·.card = 2)).card : ℤ) := by
    rw [card_filter, card_eq_sum_ones]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := (mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key]
  omega
end GascaArr
end
section
namespace GascaBudget
open Finset GascaArr GascaFaces
open scoped Classical Matrix
def Distinct (L : Finset Vec) : Prop :=
  ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
theorem zero_iff_cross {l m x : Vec} (ind : LinearIndependent ℝ ![l, m]) (nx : x ≠ 0)
    (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) (k : Vec) : k ⬝ᵥ x = 0 ↔ k ⬝ᵥ (l ⨯₃ m) = 0 := by
  have nc := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z : x ⨯₃ (l ⨯₃ m) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm x m, hl, hm, zero_smul, zero_smul,
      sub_zero]
  have e := cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z, map_zero, dotProduct_comm x k] at e
  have e := (sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h, zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc
theorem pencil_unique {L : Finset Vec} (dis : Distinct L) {x y l m : Vec} (nx : x ≠ 0)
    (ny : y ≠ 0) (ne : l ≠ m) (lx : l ∈ pencil L x) (mx : m ∈ pencil L x)
    (ly : l ∈ pencil L y) (my : m ∈ pencil L y) : pencil L x = pencil L y := by
  simp only [pencil, mem_filter] at lx mx ly my
  have ind := dis l lx.1 m mx.1 ne
  exact filter_congr fun k _ => (zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm
theorem pencil_vertex {L : Finset Vec} {x : Vec} (nx : x ≠ 0) (two : 2 ≤ (pencil L x).card) :
    pencil L x ∈ vertices L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), two, x, nx, rfl⟩
theorem joined {L : Finset Vec} (dis : Distinct L) {l m : Vec} (hl : l ∈ L) (hm : m ∈ L)
    (ne : l ≠ m) : ∃ S ∈ vertices L, l ∈ S ∧ m ∈ S := by
  have a : l ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hl, dot_self_cross l m⟩
  have b : m ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hm, dot_cross_self l m⟩
  exact ⟨_, pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l, a, m, b, ne⟩), a, b⟩
theorem pair_count {L : Finset Vec} (dis : Distinct L) :
    ∑ S ∈ vertices L, S.card * S.card ≤ L.card * L.card - L.card + ∑ S ∈ vertices L, S.card := by
  have d : (vertices L : Set (Finset Vec)).PairwiseDisjoint offDiag := by
    intro S hS T hT ne
    refine disjoint_left.mpr fun p ps pt => ne ?_
    obtain ⟨_, _, x, nx, rfl⟩ := mem_filter.mp hS
    obtain ⟨_, _, y, ny, rfl⟩ := mem_filter.mp hT
    rw [mem_offDiag] at ps pt
    exact pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub : (vertices L).biUnion offDiag ⊆ L.offDiag := by
    intro p hp
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hp
    have s := mem_powerset.mp (mem_filter.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1, s hp.2.1, hp.2.2⟩
  have c := card_le_card sub
  rw [card_biUnion d, offDiag_card] at c
  have e : ∑ S ∈ vertices L, S.card * S.card =
      ∑ S ∈ vertices L, S.offDiag.card + ∑ S ∈ vertices L, S.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ => by
      rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  omega
end GascaBudget
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical Matrix
def nodeForm (p : Point) : Vec := ![p.1, p.2, 1]
def lineForm (u : Equation) : Vec := ![u.1, u.2.1, u.2.2]
theorem nodeForm_ne (p : Point) : nodeForm p ≠ 0 := fun h => one_ne_zero (congrFun h 2)
theorem nodeForm_inj : Function.Injective nodeForm := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)
theorem lineForm_node (u : Equation) (p : Point) : lineForm u ⬝ᵥ nodeForm p = 0 ↔ through u p := by
  simp [lineForm, nodeForm, through, add_assoc]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace GascaBudget
open Finset GascaArr GascaFaces
open scoped Classical Matrix

def weight (r : ℕ) := penalty r + 74 * indicator 8 r

theorem weightedEight (face : FaceInequality) {L : Finset Vec} (dis : Distinct L)
    (big : 23 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8) :
    ∑ S ∈ vertices L, weight S.card + 14 + L.card ≤ L.card * L.card := by
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 8 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
  have arr : Arrangement L := by
    refine ⟨card_pos.mp (by omega), fun l hl => ?_, dis, fun l hl => ?_⟩
    · obtain ⟨m, hm, ne⟩ := exists_mem_ne (by omega : 1 < L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub : L.erase l ⊆ ((vertices L).filter fun S => l ∈ S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne, hm⟩ := mem_erase.mp hm
        obtain ⟨S, hS, ls, ms⟩ := joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS, ls⟩, mem_erase.mpr ⟨ne, ms⟩⟩
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := face L arr
  have e : 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) +
      ∑ S ∈ vertices L, (weight S.card : ℤ) + ∑ S ∈ vertices L, (S.card : ℤ) =
      ∑ S ∈ vertices L, (S.card : ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [weight, penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p, e, f]
theorem indexedEight {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j) :
    ∑ i ∈ I, weight (f i).card ≤ ∑ S ∈ V, weight S.card := by
  have e : ∑ i ∈ I, weight (f i).card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), weight (f i).card := by
    refine (sum_filter_of_ne fun i _ ne => ?_).symm
    by_contra lt
    have : (f i).card < 2 := not_le.mp lt
    generalize (f i).card = j at this ne
    interval_cases j <;> exact ne (by decide)
  have im : ∑ S ∈ (I.filter fun i => 2 ≤ (f i).card).image f, weight S.card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), weight (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e, ← im]
  refine sum_le_sum_of_subset fun S hS => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end GascaBudget
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical Matrix

theorem through_eight {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    (S : Finset (Finset Point))
    (good : ∀ l ∈ S, IsLine A l ∧ x ∈ l ∧ 5 ≤ l.card) :
    S.card ≤ 8 := by
  have dis : (S : Set (Finset Point)).PairwiseDisjoint (fun l => l.erase x) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro y hy gy
    have e := (good a ha).1.overlap (good b hb).1 ne
    exact (mem_erase.mp hy).1 ((card_le_one.mp e) y
      (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp gy).2⟩)
      x (mem_inter.mpr ⟨(good a ha).2.1,(good b hb).2.1⟩))
  have sub : (S.biUnion fun l => l.erase x) ⊆ A.erase x := by
    intro y hy
    obtain ⟨l,hl,hy⟩ := mem_biUnion.mp hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨ne,(good l hl).1.sub m⟩
  have k := card_le_card sub
  rw [card_biUnion dis, card_erase_of_mem hx, h.1] at k

  have low : ∀ l ∈ S, 4 ≤ (l.erase x).card := by
    intro l hl
    rw [card_erase_of_mem (good l hl).2.1]
    have := (good l hl).2.2
    omega
  have v := sum_le_sum low
  rw [sum_const,smul_eq_mul] at v
  omega

theorem dual_eight {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card) :
    (∀ p ∈ A, valency T p ≤ 8) ∧
    (∑ p ∈ A, weight (valency T p)) + 14 + T.card ≤ T.card * T.card := by
  have ex : ∀ l : Finset Point, ∃ v : Vec, l ∈ T → ∀ p ∈ A, v ⬝ᵥ nodeForm p = 0 ↔ p ∈ l := by
    intro l
    by_cases hl : l ∈ T
    · obtain ⟨u, _, e⟩ := (good l hl).1
      refine ⟨lineForm u, fun _ p hp => ?_⟩
      rw [lineForm_node, e, lineSet, mem_filter, and_iff_right hp]
    · exact ⟨0, fun k => absurd k hl⟩
  choose v hv using ex
  have ind : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → LinearIndependent ℝ ![v l, v k] := by
    intro l hl k hk ne
    have key : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → ∀ a b : ℝ, a • v l + b • v k = 0 → b = 0 := by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap := (good l hl).1.overlap (good k hk).1 ne
      have low := (good l hl).2
      have sub : l ⊆ l ∩ k := by
        intro p hp
        refine mem_inter.mpr ⟨hp, ?_⟩
        have pa := (good l hl).1.sub hp
        have s := congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, (hv l hl p pa).mpr hp,
          smul_zero, zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have := card_le_card sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z => ⟨key k hk l hl ne.symm b a (by rwa [add_comm]), key l hl k hk ne a b z⟩
  have inj : Set.InjOn v T := by
    intro l hl k hk e
    by_contra ne
    have i := ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  have dis : Distinct (T.image v) := by
    intro a ha b hb ne
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    exact ind l hl k hk fun e => ne (congrArg v e)
  have size : (T.image v).card = T.card := card_image_of_injOn inj
  have pen : ∀ x, (pencil (T.image v) x).card = (T.filter fun l => v l ⬝ᵥ x = 0).card := by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl => (mem_filter.mp hl).1)
  have node : ∀ p ∈ A, (pencil (T.image v) (nodeForm p)).card = valency T p := by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl => hv l hl p hp)
  have seven : ∀ p ∈ A, valency T p ≤ 8 := fun p hp => through_eight h hp _ fun l hl => by
    obtain ⟨hl, pl⟩ := mem_filter.mp hl
    exact ⟨(good l hl).1, pl, (good l hl).2⟩
  have w := weightedEight GascaArr.faceInequality dis (by omega) (by
    intro x nx
    by_cases d : ∃ l ∈ T, ∃ k ∈ T, l ≠ k ∧ v l ⬝ᵥ x = 0 ∧ v k ⬝ᵥ x = 0 ∧ ∃ p, p ∈ l ∧ p ∈ k
    · obtain ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩ := d
      have pa := (good l hl).1.sub pl
      have e : pencil (T.image v) x = pencil (T.image v) (nodeForm p) :=
        pencil_unique dis nx (nodeForm_ne p) (fun e => ne (inj hl hk e))
          (mem_filter.mpr ⟨mem_image_of_mem v hl, lx⟩) (mem_filter.mpr ⟨mem_image_of_mem v hk, kx⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hl, (hv l hl p pa).mpr pl⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hk, (hv k hk p pa).mpr pk⟩)
      rw [e, node p pa]
      exact seven p pa
    · have pd : ((T.filter fun l => v l ⬝ᵥ x = 0 : Finset _) :
          Set (Finset Point)).PairwiseDisjoint id := by
        intro l hl k hk ne
        obtain ⟨hl, lx⟩ := mem_filter.mp hl
        obtain ⟨hk, kx⟩ := mem_filter.mp hk
        exact disjoint_left.mpr fun p pl pk => d ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩
      have c := card_le_card (biUnion_subset.mpr fun l hl =>
        (good l (mem_filter.mp hl).1).1.sub : (T.filter fun l => v l ⬝ᵥ x = 0).biUnion id ⊆ A)
      rw [card_biUnion pd, h.1] at c
      have low := sum_le_sum (s := T.filter fun l => v l ⬝ᵥ x = 0)
        (fun l hl => (good l (mem_filter.mp hl).1).2)
      rw [sum_const, smul_eq_mul] at low
      rw [pen]
      simp only [id_eq] at c
      omega)
  have i := indexedEight (I := A) (f := fun p => pencil (T.image v) (nodeForm p))
    (V := vertices (T.image v)) (fun p _ two => pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e => by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l, hl, k, hk, lk⟩ := one_lt_card.mp two
      have other : ∀ m ∈ T, p ∈ m → q ∈ m := by
        intro m hm pm
        have a : v m ∈ pencil (T.image v) (nodeForm p) :=
          mem_filter.mpr ⟨mem_image_of_mem v hm, (hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mem_filter.mp a).2
      obtain ⟨hl, pl⟩ := mem_filter.mp hl
      obtain ⟨hk, pk⟩ := mem_filter.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mem_inter.mpr ⟨pl, pk⟩) q (mem_inter.mpr ⟨other l hl pl, other k hk pk⟩)))
  rw [sum_congr rfl fun p hp => by rw [node p hp]] at i
  rw [size] at w
  exact ⟨seven,by omega⟩

end OMA.S_g_gasca_maeztu_7
end

section
namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}
noncomputable def busy (L C : Finset Vec) :=
  (walls L C).filter fun a => send L (fl C a) a = 1
noncomputable def quiet (L C : Finset Vec) :=
  (walls L C).filter fun a => send L (fl C a) a ≠ 1

theorem busy_sum (L C : Finset Vec) :
    ∑ l ∈ walls L C, send L (fl C l) l = (busy L C).card := by
  unfold busy
  rw [card_filter]
  refine sum_congr rfl fun l _ => ?_
  unfold send
  split <;> simp

theorem no_three_receivers (arr : Arrangement L) (hc : C ∈ T L)
    (four : (walls L C).card = 4) : (busy L C).card ≤ 2 := by
  by_contra! big
  obtain ⟨a, ha, b, hb, c, hcc, ab, ac, bc⟩ := two_lt_card.mp big
  obtain ⟨ha, sa⟩ := mem_filter.mp ha
  obtain ⟨hb, sb⟩ := mem_filter.mp hb
  obtain ⟨hc', sc⟩ := mem_filter.mp hcc
  have mab := adjacent arr hc four ha hb ab sa sb
  have mac := adjacent arr hc four ha hc' ac sa sc
  have mbc := adjacent arr hc four hb hc' bc sb sc
  have less : ({a,b,c} : Finset Vec).card < (walls L C).card := by
    rw [four]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨k,hk,miss⟩ := exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at miss
  obtain ⟨ka,kb,kc⟩ := miss
  change k ≠ a at ka
  change k ≠ b at kb
  change k ≠ c at kc
  have ga := (mem_walls.mp ha).2
  have al := (mem_walls.mp ha).1
  have bl := (mem_walls.mp hb).1
  have cl := (mem_walls.mp hc').1
  obtain ⟨kl, gk⟩ := mem_walls.mp hk
  obtain ⟨_,z,hz⟩ := mem_T.mp gk
  obtain ⟨_,y,_,ey,hy⟩ := mem_dbl.mp mbc
  have by0 : b ⬝ᵥ y = 0 := (mem_pencil.mp (ey ▸ (show b ∈ ({b,c} : Finset Vec) by simp))).2
  have cy0 : c ⬝ᵥ y = 0 := (mem_pencil.mp (ey ▸ (show c ∈ ({b,c} : Finset Vec) by simp))).2
  have az := hz a al
  rw [sg_fl_ne C ka.symm] at az
  have ay : 0 < sg C a * (a ⬝ᵥ y) := by
    refine lt_of_le_of_ne (hy a al) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have := sg_sq C a
      simp [n] at this
    intro n
    have m : a ∈ pencil L y := mem_pencil.mpr ⟨al,n⟩
    simp [← ey,ab,ac] at m
  have cab := dbl_walls arr.good ga (dbl_fl mab (by simp : a ∈ ({a,b} : Finset Vec)))
  have cac := dbl_walls arr.good ga (dbl_fl mac (by simp : a ∈ ({a,c} : Finset Vec)))
  have eq : walls L (fl C a) = {a,b,c} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨cab (by simp), cab (by simp), cac (by simp)⟩
    · unfold send at sa
      split at sa
      · rename_i tmp
        rw [tmp.1,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]
      contradiction
  let t := (sg C a * (a ⬝ᵥ z) + 1) / (sg C a * (a ⬝ᵥ y))
  have pos : 0 < t := div_pos (by linarith) ay
  have s : t * (sg C a * (a ⬝ᵥ y)) = sg C a * (a ⬝ᵥ z) + 1 :=
    div_mul_cancel₀ _ ay.ne'
  have w := walls_suffice arr.good ga (z := z - t • y) (by
    intro l hl
    rw [eq] at hl
    simp only [mem_insert,mem_singleton] at hl
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases hl with rfl|rfl|rfl
    · rw [sg_fl]; linarith
    · rw [sg_fl_ne C ab.symm,by0,mul_zero,sub_zero,← sg_fl_ne C kb.symm]
      exact hz _ bl
    · rw [sg_fl_ne C ac.symm,cy0,mul_zero,sub_zero,← sg_fl_ne C kc.symm]
      exact hz _ cl) k kl
  rw [sg_fl_ne C ka,dotProduct_sub,dotProduct_smul,smul_eq_mul] at w
  have kz := hz k kl
  rw [sg_fl] at kz
  linarith [mul_nonneg pos.le (hy k kl)]

end GascaArr.Face
end

section
namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

def tight (L C : Finset Vec) : Prop :=
  (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14 =
    5 * (walls L C).card + ∑ l ∈ walls L C, send L C l

theorem shape (arr : Arrangement L) (hC : C ∈ T L) (eq : tight L C) :
    ((walls L C).card = 3 ∧ (∑ l ∈ walls L C, send L C l) ≤ 1) ∨
    ((walls L C).card = 4 ∧ (busy L C).card = 2 ∧
      ∀ l ∈ walls L C, deg L C l = 2) := by
  unfold tight at eq
  have good := arr.good
  have three : 3 ≤ (walls L C).card := by
    by_contra n
    exact blocked (A := ∅) (B := walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H := handshake good hC
  have dl : ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv : ∀ l, send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R := sum_le_sum (s := walls L C) fun l _ => recv l
  have E₁ : ∑ l ∈ walls L C, deg L C l ≤
      ∑ l ∈ walls L C, (1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have := dl l hl; split_ifs <;> omega
  have E₂ : ∑ l ∈ walls L C, 2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l ∈ walls L C, deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃ : ∑ l ∈ walls L C, (if deg L C l = 2 then 1 else 0) ≤ ∑ _l ∈ walls L C, 1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib, ← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄ := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri : (walls L C).card = 3
  · have s : ∑ l ∈ walls L C, send L C l = ∑ l ∈ walls L C, if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send, tri]
    have r : ∑ l ∈ walls L C, send L (fl C l) l = 0 := by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one : send L (fl C l) l = 1 := by
        have := recv l; split_ifs at this <;> omega
      obtain ⟨m, k, lm, lk, mk, _, _, wm, wk, e⟩ := across good hC hl one
      refine blocked (A := {l}) (B := (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl, tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton, mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl, fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm, wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm, wk⟩)
    exact Or.inl ⟨tri,by omega⟩
  right
  have four : (walls L C).card = 4 := by omega
  have lim := no_three_receivers arr hC four
  rw [busy_sum] at eq
  refine ⟨four,by omega,?_⟩
  intro l hl
  by_contra ne
  have s := sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sum_const,smul_eq_mul] at s
  omega

end GascaArr.Face
end

section
namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

theorem quad_data (arr : Arrangement L) (all : ∀ D ∈ T L, tight L D)
    (hc : C ∈ T L) (four : (walls L C).card = 4) :
    (quiet L C).card = 2 ∧ (quiet L C) ∈ dbl L C ∧
    ∀ a ∈ walls L C, deg L C a = 2 := by
  obtain ⟨_,small,degs⟩ := (shape arr hc (all C hc)).resolve_left (by omega)
  have sum : (busy L C).card + (quiet L C).card = 4 :=
    (card_filter_add_card_filter_not ..).trans four
  have q : (quiet L C).card = 2 := by omega
  refine ⟨q,?_,degs⟩
  have dd : (dbl L C).card = 4 := by
    have := handshake arr.good hc
    rw [sum_congr rfl degs,sum_const,smul_eq_mul,four] at this
    omega
  have both : busy L C ∈ dbl L C := by
    obtain ⟨a,b,ne,e⟩ := card_eq_two.mp small
    obtain ⟨ha,sa⟩ := mem_filter.mp (show a ∈ busy L C by rw [e];simp)
    obtain ⟨hb,sb⟩ := mem_filter.mp (show b ∈ busy L C by rw [e];simp)
    rw [e]
    exact adjacent arr hc four ha hb ne sa sb
  by_contra no
  have lower (S) (hs : S ∈ dbl L C) : 1 ≤ (S ∩ busy L C).card := by
    by_contra! zero
    apply no
    have sub : S ⊆ quiet L C := by
      intro l hl
      have w := dbl_walls arr.good hc hs hl
      exact mem_filter.mpr ⟨w,fun e => (not_lt_of_ge (card_pos.mpr
        ⟨l,mem_inter.mpr ⟨hl,mem_filter.mpr ⟨w,e⟩⟩⟩)) zero⟩
    rwa [← eq_of_subset_of_card_le sub (by rw [q,(mem_dbl.mp hs).1])]
  have v := sum_lt_sum lower ⟨_,both,by rw [inter_self,small]; decide⟩
  rw [sum_const,smul_eq_mul,mul_one,dd,← FourFam.occ] at v
  change 4 < ∑ l ∈ busy L C, deg L C l at v
  rw [sum_congr (show busy L C = busy L C from rfl) (g := fun _ => 2) fun l hl => degs l (mem_filter.mp hl).1,
    sum_const,smul_eq_mul,small] at v
  omega

theorem quiet_next (arr : Arrangement L) (all : ∀ D ∈ T L, tight L D)
    (hc : C ∈ T L) (four : (walls L C).card = 4)
    {l : Vec} (hl : l ∈ quiet L C) : fl C l ∈ T L ∧ (walls L (fl C l)).card = 4 := by
  obtain ⟨w,n⟩ := mem_filter.mp hl
  have d := (quad_data arr all hc four).2.2 l w
  have h := (mem_walls.mp w).2
  refine ⟨h,?_⟩
  rcases shape arr h (all _ h) with ⟨t,_⟩|⟨b,_⟩
  · exact False.elim (n (by simp [send,t,deg_fl,d]))
  exact b

theorem quiet_same (arr : Arrangement L) (all : ∀ D ∈ T L, tight L D)
    (hc : C ∈ T L) (four : (walls L C).card = 4)
    {l : Vec} (hl : l ∈ quiet L C) : quiet L C = quiet L (fl C l) := by
  obtain ⟨h,d⟩ := quiet_next arr all hc four hl
  obtain ⟨q,mem,_⟩ := quad_data arr all hc four
  obtain ⟨r,_,deg'⟩ := quad_data arr all h d
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro k hk
  have w := dbl_walls arr.good h (dbl_fl mem hl) hk
  refine mem_filter.mpr ⟨w,?_⟩
  intro sent
  by_cases kl : k = l
  · subst k
    simp [fl_fl,send,four] at sent
  let D := fl (fl C l) k
  have hd : D ∈ T L := (mem_walls.mp w).2
  have tri : (walls L D).card = 3 := by
    unfold send at sent
    split at sent
    · rename_i t
      exact t.1
    contradiction
  have wl : l ∈ walls L D := dbl_walls arr.good hd (dbl_fl (dbl_fl mem hl) hk) hl
  have wk : k ∈ walls L D := dbl_walls arr.good hd (dbl_fl (dbl_fl mem hl) hk) hk
  have comm : fl D l = fl C k := by
    unfold D
    ext i
    simp only [mem_fl]
    grind
  obtain ⟨g,b⟩ := quiet_next arr all hc four hk
  have dl := (quad_data arr all g b).2.2 l (by
    rw [← comm]
    exact mem_walls.mpr ⟨(mem_walls.mp wl).1,by rwa [fl_fl]⟩)
  rw [← comm,deg_fl] at dl
  have lsent : send L D l = 1 := by simp [send,tri,dl]
  have small := ((shape arr hd (all _ hd)).resolve_right (by omega)).2
  have inc : ({k,l} : Finset Vec) ⊆ walls L D := by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨wk,wl⟩
  have z := (sum_le_sum_of_subset (f := send L D) inc).trans small
  change send L D k = 1 at sent
  rw [sum_pair kl,sent,lsent] at z
  omega

end GascaArr.Face
end

section
namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

theorem flips (C : Finset Vec) (a b : Vec) : fl (fl C a) b = fl (fl C b) a := by
  ext i
  simp only [mem_fl]
  grind

theorem changes (C : Finset Vec) (a : Vec) : C ≠ fl C a := by
  intro eq
  have t := congrArg (a ∈ ·) eq
  simp [mem_fl] at t

theorem diff (C : Finset Vec) {a b : Vec} (ne : a ≠ b) : fl C a ≠ fl C b := by
  intro eq
  have t := congrArg (a ∈ ·) eq
  simp [mem_fl,ne] at t

theorem orbit_four (arr : Arrangement L) (all : ∀ D ∈ T L, tight L D)
    (U : Finset (Finset Vec)) (quads : ∀ D ∈ U, D ∈ T L ∧ (walls L D).card = 4)
    (stable : ∀ D ∈ U, ∀ a ∈ quiet L D, fl D a ∈ U) : 4 ∣ U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨C,hc⟩
    · simp
    obtain ⟨cc,four⟩ := quads C hc
    obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (quad_data arr all cc four).1
    have a0 : a ∈ quiet L C := by rw [e];simp
    have b0 : b ∈ quiet L C := by rw [e];simp
    have ca := stable C hc a a0
    have cb := stable C hc b b0
    have qa := (quiet_same arr all cc four a0).symm.trans e
    have qb := (quiet_same arr all cc four b0).symm.trans e
    have b1 : b ∈ quiet L (fl C a) := by rw [qa];simp
    have cab := stable _ ca b b1
    have qab := (quiet_same arr all (quads _ ca).1 (quads _ ca).2 b1).symm.trans qa
    let W := ({C,fl C a,fl C b,fl (fl C a) b} : Finset (Finset Vec))
    have sub : W ⊆ U := by
      simp only [W,insert_subset_iff,singleton_subset_iff]
      exact ⟨hc,ca,cb,cab⟩
    have ca' : C ≠ fl (fl C a) b := by
      intro eq
      have h := congrArg (fun D => fl D b) eq
      simp only [fl_fl] at h
      exact diff C ab h.symm
    have cb' : fl C b ≠ fl (fl C a) b := by
      rw [flips]
      exact changes (fl C b) a
    have size : W.card = 4 := by
      simp [W, changes, diff C ab, ca',cb']
    have closed : ∀ D ∈ W, ∀ k ∈ quiet L D, fl D k ∈ W := by
      intro D hd k hk
      simp only [W,mem_insert,mem_singleton] at hd
      rcases hd with h|h|h|h <;> subst D <;>
        simp only [e,qa,qb,qab,mem_insert,mem_singleton] at hk <;>
        rcases hk with v|v <;> subst k <;>
        simp only [W,mem_insert,mem_singleton] <;> grind [fl_fl,flips]
    have ss : U \ W ⊂ U := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h hc)).2 (by simp [W])
    have rest := ih (U \ W) ss (fun D h => quads D (mem_sdiff.mp h).1) (by
      intro D h k hk
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      refine mem_sdiff.mpr ⟨stable D m k hk,fun h' => n ?_⟩
      have f := quiet_same arr all (quads _ m).1 (quads _ m).2 hk
      have := closed _ h' k (f ▸ hk)
      rwa [fl_fl] at this)
    have := card_le_card sub
    rw [card_sdiff_of_subset sub] at rest
    omega

theorem quad_four (arr : Arrangement L) (all : ∀ D ∈ T L, tight L D) :
    4 ∣ ((T L).filter fun C => (walls L C).card = 4).card := by
  refine orbit_four arr all _ (fun _ h => mem_filter.mp h) ?_
  intro C h k hk
  obtain ⟨c,f⟩ := mem_filter.mp h
  exact mem_filter.mpr (quiet_next arr all c f hk)

end GascaArr.Face
end


section
namespace GascaArr
open Finset Face
open scoped Classical Matrix

theorem face_parity {L : Finset Vec} (arr : Arrangement L)
    (eq : (7 : ℤ) = ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ))) :
    2 ∣ ∑ S ∈ vertices L, S.card := by
  have good := arr.good
  have loc := sum_le_sum fun C (hC : C ∈ T L) => cell arr hC
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap : ∑ C ∈ T L, ∑ l ∈ walls L C, send L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, send L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have E : (T L).card = _ := euler arr.nonempty good
  have W : ∑ C ∈ T L, (walls L C).card ≤ 4 * ∑ S ∈ vertices L, S.card := by
    calc _ = ∑ l ∈ L, ((T L).filter (fl · l ∈ T L)).card := by
          simp only [walls, card_filter]; exact sum_comm
      _ ≤ ∑ l ∈ L, 4 * ((vertices L).filter (l ∈ ·)).card := sum_le_sum fun l hl => sides arr hl
      _ = _ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨_, x, _, rfl⟩ := mem_vertices.1 hS
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x ⊆ L from filter_subset _ _)]
  have D : 8 * ((vertices L).filter (·.card = 2)).card ≤ ∑ C ∈ T L, (dbl L C).card := by
    calc _ = ∑ S ∈ (vertices L).filter (·.card = 2), 8 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (vertices L).filter (·.card = 2), ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum fun S hS => eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ vertices L, ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C ⊆ vertices L from filter_subset _ _)]
  have V : ∑ S ∈ vertices L, (S.card - 1) + (vertices L).card = ∑ S ∈ vertices L, S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun S hS => Nat.sub_add_cancel (by have := (mem_vertices.1 hS).1; omega)
  have key : ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) =
      7 * (vertices L).card - 2 * ((∑ S ∈ vertices L, S.card : ℕ) : ℤ)
        - 2 * (((vertices L).filter (·.card = 2)).card : ℤ) := by
    rw [card_filter, card_eq_sum_ones]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := (mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key] at eq
  have all : ∀ C ∈ T L, tight L C := by
    intro C hc
    have le := cell arr hc
    unfold tight
    by_contra no
    have s := sum_lt_sum (fun C (hC : C ∈ T L) => cell arr hC)
      ⟨C,hc,lt_of_le_of_ne le no⟩
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at s
    omega
  have four := quad_four arr all
  have count : ∑ C ∈ T L, (walls L C).card =
      3 * (T L).card + ((T L).filter fun C => (walls L C).card = 4).card := by
    rw [card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun C hc => ?_
    have := shape arr hc (all C hc)
    split <;> omega
  omega

end GascaArr
end

section
namespace GascaBudget
open Finset GascaArr GascaFaces
open scoped Classical Matrix

theorem weighted_parity {L : Finset Vec} (dis : Distinct L)
    (big : 23 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8) :
    ∑ S ∈ vertices L, weight S.card + 14 + L.card ≤ L.card * L.card ∧
    (∑ S ∈ vertices L, weight S.card + 14 + L.card = L.card * L.card →
      2 ∣ ∑ S ∈ vertices L, S.card) := by
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 8 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
  have arr : Arrangement L := by
    refine ⟨card_pos.mp (by omega), fun l hl => ?_, dis, fun l hl => ?_⟩
    · obtain ⟨m, hm, ne⟩ := exists_mem_ne (by omega : 1 < L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub : L.erase l ⊆ ((vertices L).filter fun S => l ∈ S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne, hm⟩ := mem_erase.mp hm
        obtain ⟨S, hS, ls, ms⟩ := joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS, ls⟩, mem_erase.mpr ⟨ne, ms⟩⟩
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := faceInequality L arr
  have e : 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) +
      ∑ S ∈ vertices L, (weight S.card : ℤ) + ∑ S ∈ vertices L, (S.card : ℤ) =
      ∑ S ∈ vertices L, (S.card : ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [weight, penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  constructor
  · zify [q] at p ⊢
    linarith only [p, e, f]
  intro eq
  apply face_parity arr
  zify [q] at p eq
  linarith only [p, e, eq,f]
theorem indexed_parity {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j)
    (two : ∀ i ∈ I, 2 ≤ (f i).card)
    (lim : ∀ S ∈ V, 2 ≤ S.card ∧ S.card ≤ 8) :
    (∑ i ∈ I, weight (f i).card) ≤ ∑ S ∈ V, weight S.card ∧
    ((∑ i ∈ I, weight (f i).card) = ∑ S ∈ V, weight S.card →
      2 ∣ ∑ S ∈ V, S.card → 2 ∣ ∑ i ∈ I, (f i).card) := by
  have inc : I.image f ⊆ V := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem i hi (two i hi)
  have on : Set.InjOn f I := fun i hi j hj => inj i hi j hj (two i hi)
  have b := sum_sdiff inc (f := fun S => weight S.card)
  rw [sum_image on] at b
  refine ⟨by omega,?_⟩
  intro eq even
  have small : ∑ S ∈ V \ I.image f, weight S.card = 0 := by omega
  have all : ∀ S ∈ V \ I.image f, S.card = 2 := by
    intro S hs
    have z : weight S.card = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp small S hs
    obtain ⟨lo,hi⟩ := lim S (mem_sdiff.mp hs).1
    generalize S.card = n at lo hi z ⊢
    interval_cases n <;> first | rfl | contradiction
  have c := sum_sdiff inc (f := fun S => S.card)
  rw [sum_image on,sum_congr rfl all,sum_const,smul_eq_mul] at c
  omega
end GascaBudget
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical Matrix

theorem dual_exact {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card)
    (paid : T.card * T.card ≤ (∑ p ∈ A, weight (valency T p)) + 14 + T.card)
    (sat : ∀ p ∈ A, 2 ≤ valency T p) : 2 ∣ ∑ l ∈ T, l.card := by
  have ex : ∀ l : Finset Point, ∃ v : Vec, l ∈ T → ∀ p ∈ A, v ⬝ᵥ nodeForm p = 0 ↔ p ∈ l := by
    intro l
    by_cases hl : l ∈ T
    · obtain ⟨u, _, e⟩ := (good l hl).1
      refine ⟨lineForm u, fun _ p hp => ?_⟩
      rw [lineForm_node, e, lineSet, mem_filter, and_iff_right hp]
    · exact ⟨0, fun k => absurd k hl⟩
  choose v hv using ex
  have ind : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → LinearIndependent ℝ ![v l, v k] := by
    intro l hl k hk ne
    have key : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → ∀ a b : ℝ, a • v l + b • v k = 0 → b = 0 := by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap := (good l hl).1.overlap (good k hk).1 ne
      have low := (good l hl).2
      have sub : l ⊆ l ∩ k := by
        intro p hp
        refine mem_inter.mpr ⟨hp, ?_⟩
        have pa := (good l hl).1.sub hp
        have s := congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, (hv l hl p pa).mpr hp,
          smul_zero, zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have := card_le_card sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z => ⟨key k hk l hl ne.symm b a (by rwa [add_comm]), key l hl k hk ne a b z⟩
  have inj : Set.InjOn v T := by
    intro l hl k hk e
    by_contra ne
    have i := ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  have dis : Distinct (T.image v) := by
    intro a ha b hb ne
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    exact ind l hl k hk fun e => ne (congrArg v e)
  have size : (T.image v).card = T.card := card_image_of_injOn inj
  have pen : ∀ x, (pencil (T.image v) x).card = (T.filter fun l => v l ⬝ᵥ x = 0).card := by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl => (mem_filter.mp hl).1)
  have node : ∀ p ∈ A, (pencil (T.image v) (nodeForm p)).card = valency T p := by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl => hv l hl p hp)
  have seven : ∀ p ∈ A, valency T p ≤ 8 := fun p hp => through_eight h hp _ fun l hl => by
    obtain ⟨hl, pl⟩ := mem_filter.mp hl
    exact ⟨(good l hl).1, pl, (good l hl).2⟩
  have cap : ∀ x : Vec, x ≠ 0 → (pencil (T.image v) x).card ≤ 8 := by
    intro x nx
    by_cases d : ∃ l ∈ T, ∃ k ∈ T, l ≠ k ∧ v l ⬝ᵥ x = 0 ∧ v k ⬝ᵥ x = 0 ∧ ∃ p, p ∈ l ∧ p ∈ k
    · obtain ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩ := d
      have pa := (good l hl).1.sub pl
      have e : pencil (T.image v) x = pencil (T.image v) (nodeForm p) :=
        pencil_unique dis nx (nodeForm_ne p) (fun e => ne (inj hl hk e))
          (mem_filter.mpr ⟨mem_image_of_mem v hl, lx⟩) (mem_filter.mpr ⟨mem_image_of_mem v hk, kx⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hl, (hv l hl p pa).mpr pl⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hk, (hv k hk p pa).mpr pk⟩)
      rw [e, node p pa]
      exact seven p pa
    · have pd : ((T.filter fun l => v l ⬝ᵥ x = 0 : Finset _) :
          Set (Finset Point)).PairwiseDisjoint id := by
        intro l hl k hk ne
        obtain ⟨hl, lx⟩ := mem_filter.mp hl
        obtain ⟨hk, kx⟩ := mem_filter.mp hk
        exact disjoint_left.mpr fun p pl pk => d ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩
      have c := card_le_card (biUnion_subset.mpr fun l hl =>
        (good l (mem_filter.mp hl).1).1.sub : (T.filter fun l => v l ⬝ᵥ x = 0).biUnion id ⊆ A)
      rw [card_biUnion pd, h.1] at c
      have low := sum_le_sum (s := T.filter fun l => v l ⬝ᵥ x = 0)
        (fun l hl => (good l (mem_filter.mp hl).1).2)
      rw [sum_const, smul_eq_mul] at low
      rw [pen]
      simp only [id_eq] at c
      omega
  have w := weighted_parity dis (by omega) cap
  have i := indexed_parity (I := A) (f := fun p => pencil (T.image v) (nodeForm p))
    (V := vertices (T.image v)) (fun p _ two => pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e => by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l, hl, k, hk, lk⟩ := one_lt_card.mp two
      have other : ∀ m ∈ T, p ∈ m → q ∈ m := by
        intro m hm pm
        have a : v m ∈ pencil (T.image v) (nodeForm p) :=
          mem_filter.mpr ⟨mem_image_of_mem v hm, (hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mem_filter.mp a).2
      obtain ⟨hl, pl⟩ := mem_filter.mp hl
      obtain ⟨hk, pk⟩ := mem_filter.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mem_inter.mpr ⟨pl, pk⟩) q (mem_inter.mpr ⟨other l hl pl, other k hk pk⟩)))
    (fun p hp => by rw [node p hp]; have := sat p hp; omega)
    (fun S hs => by
      obtain ⟨_,two,x,nx,rfl⟩ := mem_filter.mp hs
      exact ⟨two,cap x nx⟩)
  have d : ∑ p ∈ A, valency T p = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ,sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)]
  have a : ∑ p ∈ A, weight (pencil (T.image v) (nodeForm p)).card =
      ∑ p ∈ A, weight (valency T p) := sum_congr rfl fun p hp => by rw [node p hp]
  have b : ∑ p ∈ A, (pencil (T.image v) (nodeForm p)).card = ∑ l ∈ T, l.card :=
    (sum_congr rfl node).trans d
  obtain ⟨ile,im⟩ := i
  obtain ⟨wle,wm⟩ := w
  rw [size] at wle wm
  have := im (by omega) (wm (by omega))
  rwa [b] at this

end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical

theorem strict_budget {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card) :
    (T.card = 26 → (∑ l ∈ T, l.card) ≤ 154) ∧
    (T.card = 32 → (∑ l ∈ T, l.card) ≤ 182) := by
  obtain ⟨cap,face⟩ := dual_eight h good many
  have total : ∑ x ∈ A, valency T x = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have b12 (p) (hp : p ∈ A) : 12 * valency T p ≤ 34 + weight (valency T p) := by
    have b := cap p hp
    generalize valency T p = j at b ⊢
    interval_cases j <;> decide
  have b14 (p) (hp : p ∈ A) : 14 * valency T p ≤ 44 + weight (valency T p) := by
    have b := cap p hp
    generalize valency T p = j at b ⊢
    interval_cases j <;> decide
  constructor
  · intro n
    have s := sum_le_sum b12
    rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at s
    rw [n] at face
    by_contra! big
    have par := dual_exact h good many (by rw [n]; omega) (by
      intro p hp
      by_contra! low
      have st : 12*valency T p < 34 + weight (valency T p) := by omega
      have strict := sum_lt_sum b12 ⟨p,hp,st⟩
      rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at strict
      omega)
    omega
  · intro n
    have s := sum_le_sum b14
    rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at s
    rw [n] at face
    by_contra! big
    have par := dual_exact h good many (by rw [n]; omega) (by
      intro p hp
      by_contra! low
      have st : 14*valency T p < 44 + weight (valency T p) := by omega
      have strict := sum_lt_sum b14 ⟨p,hp,st⟩
      rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at strict
      omega)
    omega

theorem select_rich {A : Finset Point} (h : IsGC 7 A)
    {C E F : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C)
    (size : 3 ≤ E.card + F.card) :
    let d := 20 + E.card + F.card
    let N := (∑ l ∈ C, l.card) + 6*E.card + 5*F.card
    (d = 26 → N ≤ 154) ∧ (d = 32 → N ≤ 182) := by
  intro d N
  have good : ∀ l ∈ C ∪ E ∪ F, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with h1|h1
    · rcases mem_union.mp h1 with h2|h2
      · exact car l h2
      · exact ⟨(six l h2).1,by rw [(six l h2).2.1]; decide⟩
    · exact ⟨(five l h1).1,(five l h1).2.1.ge⟩
  have ce : Disjoint C E := disjoint_left.mpr fun l hl el => (six l el).2.2 hl
  have cf : Disjoint (C ∪ E) F := by
    apply disjoint_left.mpr
    intro l hl fl
    rcases mem_union.mp hl with l1|l2
    · exact (five l fl).2.2 l1
    · have := (five l fl).2.1
      have := (six l l2).2.1
      omega
  have sn : (C ∪ E ∪ F).card = d := by
    rw [card_union_of_disjoint cf,card_union_of_disjoint ce,many]
  have ss : (∑ l ∈ C ∪ E ∪ F, l.card) = N := by
    have a : (∑ l ∈ E, l.card) = 6*E.card := by
      rw [sum_congr rfl (g := fun _ => 6) (fun l hl => (six l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    have b : (∑ l ∈ F, l.card) = 5*F.card := by
      rw [sum_congr rfl (g := fun _ => 5) (fun l hl => (five l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    rw [sum_union cf,sum_union ce,a,b]
  have r := strict_budget h good (by rw [sn]; unfold d; omega)
  rwa [sn,ss] at r

theorem sharp_profiles {A : Finset Point} (h : IsGC 7 A)
    {C E F : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C)
    {t : ℕ} (total : ∑ l ∈ C, l.card = 120+t) (few : E.card ≤ 5) :
    (5 ≤ t + E.card → E.card + F.card ≤ 5) ∧
    (3 ≤ t + E.card → E.card + F.card ≤ 11) := by
  have test (n : ℕ) (lo : 6 ≤ n) (big : n ≤ E.card + F.card) :
      (20+n = 26 → 120+t+E.card+5*n ≤ 154) ∧
      (20+n = 32 → 120+t+E.card+5*n ≤ 182) := by
    obtain ⟨V,v,vs⟩ := exists_subset_card_eq (show n-E.card ≤ F.card by omega)
    have r := select_rich h car many six (F := V) (fun l hl => five l (v hl)) (by omega)
    dsimp only at r
    rw [vs,total] at r
    omega
  constructor
  · intro large
    by_contra! big
    have := (test 6 (by decide) big).1 rfl
    omega
  · intro large
    by_contra! big
    have := (test 12 (by decide) big).2 rfl
    omega

end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset GascaBudget
open scoped Classical

theorem carrier_low {A : Finset Point}
    {G : Finset (Finset (Finset Point))} (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    : ∀ p ∈ A, 3 ≤ valency (G.biUnion id) p := by
  let v (p : Point) := (G.filter fun R => p ∈ R.biUnion id).card
  have car (p : Point) : v p ≤ valency (G.biUnion id) p := by
    unfold v valency
    rw [filter_biUnion,card_biUnion]
    · rw [card_filter]
      refine sum_le_sum fun R _ => ?_
      split
      · rename_i mem
        obtain ⟨l,hl,pl⟩ := mem_biUnion.mp mem
        exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,pl⟩⟩
      · exact Nat.zero_le _
    · intro R hr Q hq ne
      exact (sep R hr Q hq ne).mono (filter_subset ..) (filter_subset ..)
  have low (p) (hp : p ∈ A) : 3 ≤ v p := by
    let W := G.filter fun R => p ∉ R.biUnion id
    have cnt : v p + W.card = 4 := (card_filter_add_card_filter_not ..).trans g
    have miss (R) (hr : R ∈ W) : p ∈ A \ R.biUnion id := mem_sdiff.mpr ⟨hp,(mem_filter.mp hr).2⟩
    have s : W.card ≤ 1 := by
      refine card_le_one.mpr fun R hr Q hq => ?_
      by_contra ne
      exact disjoint_left.mp (apart R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 ne)
        (miss R hr) (miss Q hq)
    omega
  exact fun p hp => (low p hp).trans (car p)

theorem val_sum {A : Finset Point} {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) :
    ∑ x ∈ A, valency T x = ∑ l ∈ T, l.card := by
  unfold valency
  rw [FourFam.occ]
  exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)

theorem hit15 {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (size : T.card = 35)
    (total : ∑ l ∈ T, l.card = 197) (base : ∀ p ∈ A, 3 ≤ valency T p) :
    ∀ p ∈ A, valency T p = 5 ∨ valency T p = 6 := by
  obtain ⟨cap,face⟩ := dual_eight h good (by omega)
  have sum := (val_sum good).trans total
  have b (p) (hp : p ∈ A) : 14 * valency T p ≤ 44 + weight (valency T p) := by
    have a := cap p hp
    generalize valency T p = j at a ⊢
    interval_cases j <;> decide
  intro p hp
  by_contra! bad
  have strict : 14 * valency T p + 2 ≤ 44 + weight (valency T p) := by
    have a := cap p hp
    generalize valency T p = j at a bad ⊢
    interval_cases j <;> first | decide | omega
  have sm := sum_le_sum (s := A.erase p) (fun x hx => b x (mem_of_mem_erase hx))
  have s := Nat.add_le_add sm strict
  rw [← add_assoc,sum_erase_add _ (fun x => 14*valency T x) hp,
    sum_erase_add _ (fun x => 44 + weight (valency T x)) hp,
    sum_add_distrib,← mul_sum,sum_const,h.1,smul_eq_mul,sum] at s
  have par := dual_exact h good (by omega) (by rw [size]; omega)
    (fun x hx => le_trans (by decide : 2 ≤ 3) (base x hx))
  omega

theorem hit_union {A : Finset Point} {K F : Finset (Finset Point)}
    (good : ∀ l ∈ K, IsLine A l ∧ 5 ≤ l.card)
    (ex : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ K)
    (base : ∀ p ∈ A, 3 ≤ valency K p)
    (cost : (∑ l ∈ K, l.card) = 5*K.card+22) :
    (∀ l ∈ K ∪ F, IsLine A l ∧ 5 ≤ l.card) ∧
    (∀ p ∈ A, 3 ≤ valency (K ∪ F) p) ∧
    (K ∪ F).card = K.card + F.card ∧
    (∑ l ∈ K ∪ F, l.card) = 5*(K.card+F.card)+22 := by
  have dis : Disjoint K F := disjoint_left.mpr fun l hl fl => (ex l fl).2.2 hl
  refine ⟨?_,?_,card_union_of_disjoint dis,?_⟩
  · intro l hl
    rcases mem_union.mp hl with k|f
    · exact good _ k
    exact ⟨(ex _ f).1,(ex _ f).2.1.ge⟩
  · intro p hp
    exact (base p hp).trans (card_le_card (filter_subset_filter _ subset_union_left))
  · have sf : (∑ l ∈ F, l.card) = F.card*5 := by
      rw [sum_congr rfl (g := fun _ => 5) fun l hl => (ex l hl).2.1,
        sum_const,smul_eq_mul]
    rw [sum_union dis,cost,sf]
    omega

theorem hit16 {A : Finset Point} (h : IsGC 7 A) {K F : Finset (Finset Point)}
    (good : ∀ l ∈ K, IsLine A l ∧ 5 ≤ l.card)
    (ex : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ K)
    (base : ∀ p ∈ A, 3 ≤ valency K p)
    (cost : (∑ l ∈ K, l.card) = 5*K.card+22)
    (size : K.card + F.card = 36) (lim : K.card ≤ 22) : False := by
  obtain ⟨ga,_,_,total⟩ := hit_union good ex base cost
  have del (l) (hl : l ∈ F) : ∀ p ∈ A, 5 ≤ valency (K ∪ F.erase l) p := by
    obtain ⟨sub,b,eq,tot⟩ := hit_union good (F := F.erase l)
      (fun k hk => ex k (mem_of_mem_erase hk)) base cost
    rw [card_erase_of_mem hl] at eq tot
    intro p hp
    have := hit15 h sub (by omega) (by omega) b p hp
    omega
  have point (p) (hp : p ∈ A) : 15 ≤ valency K p + 2*valency (K ∪ F) p := by
    have b := base p hp
    by_cases z : ∃ l ∈ F, p ∈ l
    · obtain ⟨l,hl,pl⟩ := z
      have sub : (K ∪ F.erase l).filter (fun s => p ∈ s) ⊂
          (K ∪ F).filter (fun s => p ∈ s) := by
        refine ⟨filter_subset_filter _ (union_subset_union (Subset.refl K) (erase_subset ..)),?_⟩
        intro rev
        have m := rev (mem_filter.mpr ⟨mem_union_right K hl,pl⟩)
        exact (mem_erase.mp ((mem_union.mp (mem_filter.mp m).1).resolve_left (ex l hl).2.2)).1 rfl
      have lt : valency (K ∪ F.erase l) p < valency (K ∪ F) p := card_lt_card sub
      have := del l hl p hp
      omega
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < F.card by omega)
    have small : valency (K ∪ F.erase l) p ≤ valency K p := by
      apply card_le_card
      intro k hk
      obtain ⟨m,pk⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_union.mp m).resolve_right
        (fun r => z ⟨k,mem_of_mem_erase r,pk⟩),pk⟩
    have big : valency K p ≤ valency (K ∪ F) p :=
      card_le_card (filter_subset_filter _ subset_union_left)
    have := del l hl p hp
    omega
  have sm := sum_le_sum point
  rw [sum_const,smul_eq_mul,h.1,sum_add_distrib,← mul_sum,val_sum good,val_sum ga,cost,total] at sm
  omega

end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset GascaBudget
open scoped Classical

theorem hit7 {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (size : T.card = 27)
    (total : ∑ l ∈ T, l.card = 159) (base : ∀ p ∈ A, 3 ≤ valency T p) :
    (A.filter fun p => valency T p < 4 ∨ 5 < valency T p).card ≤ 1 := by
  obtain ⟨cap,_⟩ := dual_eight h good (by omega)
  have sum := (val_sum good).trans total
  have b (p) (hp : p ∈ A) :
      12 * valency T p + 2*(if valency T p < 4 ∨ 5 < valency T p then 1 else 0)
        ≤ 34 + weight (valency T p) := by
    have a := cap p hp
    generalize valency T p = j at a ⊢
    interval_cases j <;> decide
  have s := sum_le_sum b
  simp only [sum_add_distrib,← mul_sum,sum_const,h.1,smul_eq_mul,sum] at s
  by_contra! big
  rw [card_filter] at big
  have par := dual_exact h good (by omega) (by rw [size]; omega)
    (fun x hx => le_trans (by decide : 2 ≤ 3) (base x hx))
  omega

theorem hit10 {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (size : T.card = 30)
    (total : ∑ l ∈ T, l.card = 173) (base : ∀ p ∈ A, 3 ≤ valency T p) :
    (A.filter fun p => valency T p < 4 ∨ 5 < valency T p).card ≤ 1 := by
  obtain ⟨cap,_⟩ := dual_eight h good (by omega)
  have sum := (val_sum good).trans total
  have b (p) (hp : p ∈ A) :
      12 * valency T p + 2*(if valency T p < 4 ∨ 5 < valency T p then 1 else 0)
        ≤ 34 + weight (valency T p) := by
    have a := cap p hp
    generalize valency T p = j at a ⊢
    interval_cases j <;> decide
  have s := sum_le_sum b
  simp only [sum_add_distrib,← mul_sum,sum_const,h.1,smul_eq_mul,sum] at s
  by_contra! big
  rw [card_filter] at big
  have par := dual_exact h good (by omega) (by rw [size]; omega)
    (fun x hx => le_trans (by decide : 2 ≤ 3) (base x hx))
  omega

theorem hit11 {A : Finset Point} (h : IsGC 7 A) {K F : Finset (Finset Point)}
    (good : ∀ l ∈ K ∪ F, IsLine A l ∧ 5 ≤ l.card)
    (ex : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ K)
    (base : ∀ p ∈ A, 3 ≤ valency K p)
    (size : (K ∪ F).card = 31) (many : 8 ≤ F.card)
    (total : ∑ l ∈ K ∪ F, l.card = 178) :
    (A.filter fun p => valency (K ∪ F) p < 4 ∨ 5 < valency (K ∪ F) p).card ≤ 1 := by
  let T := K ∪ F
  obtain ⟨cap,face⟩ := dual_eight h good (by omega)
  have sum := (val_sum good).trans total
  have b (p) (hp : p ∈ A) : 12 * valency T p ≤ 34 + weight (valency T p) := by
    have a : valency T p ≤ 8 := cap p hp
    generalize valency T p = j at a ⊢
    interval_cases j <;> decide
  have dis : Disjoint K F := disjoint_left.mpr fun l hl fl => (ex l fl).2.2 hl
  have low (p) (hp : p ∈ A) : (F.filter fun l => p ∈ l).card ≤ 3 := by
    have six : valency T p ≤ 6 := by
      by_contra! bad
      have strict : 12 * valency T p + 6 ≤ 34 + weight (valency T p) := by
        have a : valency T p ≤ 8 := cap p hp
        generalize valency T p = j at a bad ⊢
        interval_cases j <;> decide
      have sm := sum_le_sum (s := A.erase p) (fun x hx => b x (mem_of_mem_erase hx))
      have s := Nat.add_le_add sm strict
      rw [← add_assoc,sum_erase_add _ (fun x => 12*valency T x) hp,
        sum_erase_add _ (fun x => 34 + weight (valency T x)) hp,
        sum_add_distrib,← mul_sum,sum_const,h.1,smul_eq_mul] at s
      unfold T at s
      rw [size] at face
      omega
    have d : valency T p = valency K p + (F.filter fun l => p ∈ l).card := by
      unfold valency T
      rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
    have := base p hp
    omega
  by_contra! big
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp big
  obtain ⟨pa,pb⟩ := mem_filter.mp hp
  obtain ⟨qa,qb⟩ := mem_filter.mp hq
  have few := (card_union_le _ _).trans (Nat.add_le_add (low p pa) (low q qa))
  obtain ⟨l,hl,n⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt few
    (show 3+3 < F.card by omega))
  have pl : p ∉ l := fun pl => n (mem_union_left _ (mem_filter.mpr ⟨hl,pl⟩))
  have ql : q ∉ l := fun ql => n (mem_union_right _ (mem_filter.mpr ⟨hl,ql⟩))
  have lt : l ∈ T := mem_union_right _ hl
  have ls := (ex l hl).2.1
  have sub : K ⊆ T.erase l := by
    intro k hk
    exact mem_erase.mpr ⟨fun e => (ex l hl).2.2 (e ▸ hk),mem_union_left _ hk⟩
  have t : ∑ a ∈ T.erase l, a.card = 173 := by
    have r := sum_erase_add T (fun a => a.card) lt
    change (∑ a ∈ T, a.card) = 178 at total
    omega
  have u := hit10 h (T := T.erase l) (fun a ha => good a (mem_of_mem_erase ha))
    (by rw [card_erase_of_mem lt]; unfold T; omega) t
    (fun x hx => (base x hx).trans (card_le_card (filter_subset_filter _ sub)))
  have same (x : Point) (xl : x ∉ l) : valency (T.erase l) x = valency (K ∪ F) x := by
    unfold valency T
    congr 1
    ext i
    simp only [mem_filter,mem_erase]
    grind
  exact ne (card_le_one.mp u p (mem_filter.mpr ⟨pa,by rwa [same p pl]⟩)
    q (mem_filter.mpr ⟨qa,by rwa [same q ql]⟩))

theorem edge_profiles {A : Finset Point} (h : IsGC 7 A)
    {C E F : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C)
    {t : ℕ} (total : ∑ l ∈ C, l.card = 120+t) (few : E.card ≤ 5)
    (core : ∀ p ∈ A, 3 ≤ valency C p) :
    let Y := C ∪ E ∪ F
    (5 ≤ t + E.card → E.card + F.card ≤ 5) ∧
    (3 ≤ t + E.card → E.card + F.card ≤ 11) ∧
    (2 ≤ t + E.card → E.card + F.card ≤ 15) ∧
    (t + E.card = 2 → E.card + F.card = 15 →
      ∀ p ∈ A, valency Y p = 5 ∨ valency Y p = 6) ∧
    ((t + E.card = 4 ∧ E.card + F.card = 7) ∨ (t + E.card = 3 ∧ 10 ≤ E.card + F.card) →
      (A.filter fun p => valency Y p < 4 ∨ 5 < valency Y p).card ≤ 1) := by
  intro Y
  obtain ⟨a,b⟩ := sharp_profiles h car many six five total few
  let K := C ∪ E
  have base (p) (hp : p ∈ A) : 3 ≤ valency K p :=
    (core p hp).trans (card_le_card (filter_subset_filter _ subset_union_left))
  have sub (l) (hl : l ∈ K) : IsLine A l ∧ 5 ≤ l.card := by
    rcases mem_union.mp hl with c|e
    · exact car _ c
    exact ⟨(six _ e).1, by rw [(six _ e).2.1]; decide⟩
  have ex (l) (hl : l ∈ F) : IsLine A l ∧ l.card = 5 ∧ l ∉ K := by
    refine ⟨(five _ hl).1,(five _ hl).2.1,?_⟩
    intro k
    have e := (mem_union.mp k).resolve_left (five _ hl).2.2
    have := (six _ e).2.1
    have := (five _ hl).2.1
    omega
  have dis : Disjoint C E := disjoint_left.mpr fun l hl el => (six l el).2.2 hl
  have ks : K.card = 20+E.card := by unfold K; rw [card_union_of_disjoint dis,many]
  have kc : (∑ l ∈ K, l.card) = 120+t+6*E.card := by
    unfold K
    rw [sum_union dis,total,sum_congr (show E = E from rfl) (g := fun _ => 6)
      (fun l hl => (six l hl).2.1),sum_const,smul_eq_mul,mul_comm E.card]
  have cost (eq : t+E.card=2) : (∑ l ∈ K, l.card) = 5*K.card+22 := by omega
  refine ⟨a,b,?_,?_,?_⟩
  · intro high
    by_contra! big
    have eq : t+E.card=2 := by omega
    obtain ⟨V,s,v⟩ := exists_subset_card_eq (show 16-E.card ≤ F.card by omega)
    exact hit16 h sub (F := V) (fun l hl => ex l (s hl)) base (cost eq)
      (by omega) (by omega)
  · intro eq m
    obtain ⟨g,r,z,t0⟩ := hit_union sub ex base (cost eq)
    exact hit15 h (T := K ∪ F) g (by omega) (by omega) r
  · intro range
    have dj : Disjoint K F := disjoint_left.mpr fun l kl fl => (ex l fl).2.2 kl
    have good (l) (hl : l ∈ K ∪ F) : IsLine A l ∧ 5 ≤ l.card := by
      rcases mem_union.mp hl with k|f
      · exact sub _ k
      exact ⟨(five _ f).1,(five _ f).2.1.ge⟩
    have size : (K ∪ F).card = 20 + E.card + F.card := by
      rw [card_union_of_disjoint dj,ks]
    have cost' : (∑ l ∈ K ∪ F, l.card) = 120+t+6*E.card+F.card*5 := by
      rw [sum_union dj,kc,sum_congr (show F = F from rfl) (g := fun _ => 5)
        (fun l hl => (five l hl).2.1),sum_const,smul_eq_mul]
    have low (p) (hp : p ∈ A) : 3 ≤ valency (K ∪ F) p :=
      (base p hp).trans (card_le_card (filter_subset_filter _ subset_union_left))
    rcases range with first|second
    · exact hit7 h (T := K ∪ F) good (by omega) (by omega) low
    by_cases small : E.card + F.card = 10
    · exact hit10 h (T := K ∪ F) good (by omega) (by omega) low
    exact hit11 h (K := K) (F := F) good ex base (by omega) (by omega) (by omega)

end OMA.S_g_gasca_maeztu_7
end

open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro X gc line G g good priv sep apart S E e m h d few
  let N := ∑ R ∈ G, ∑ l ∈ R, l.card
  have pd : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := sep
  have size : (G.biUnion id).card = 20 := by
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => 5) fun R hR => (good R hR).2.1,
      sum_const, smul_eq_mul, g]
  have low : 120 ≤ N := by
    have s := sum_le_sum (s := G) (f := fun _ => 30) (g := fun R => ∑ l ∈ R, l.card)
      (fun R hR => (good R hR).2.2.ge.trans card_biUnion_le)
    rw [sum_const, smul_eq_mul, g] at s
    exact s
  have car : ∀ l ∈ G.biUnion id, IsLine X l ∧ 5 ≤ l.card := by
    intro l hl
    obtain ⟨R,hR,r⟩ := mem_biUnion.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (card_le_card sdiff_subset)⟩
  have out (k : ℕ) : ∀ l ∈ linesOf X k \ G.biUnion id,
      IsLine X l ∧ l.card = k ∧ l ∉ G.biUnion id := by
    intro l hl
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hl
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,ne⟩
  have eq : ∑ l ∈ G.biUnion id, l.card = N := by rw [sum_biUnion pd]; rfl
  exact edge_profiles gc car size (out 6) (out 5) (t := N-120)
    (by rw [eq]; omega) few (carrier_low g sep apart)
