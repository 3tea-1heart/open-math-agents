import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Bounding the number of exterior lines

The weight at a node of valency r is 3r² + 11r − 50.
Two adjacent quadrilaterals cannot both receive a charge on
the wall opposite their shared wall, since this would put
all but three lines in a pencil. Counting the uncharged sides
of tight quadrilaterals bounds the excess over triangles by
twice the total deficit. This gives an aggregate upper bound
of 3n(n−1) − 50 on the weight for n selected lines.
Linear lower bounds at consecutive valencies give the result.

The degree-seven statement was adapted by @thatoneguy006.
The arrangement and face-count arguments adapt PRs #354602 and #385639
in lefttosolve2/open-math-agents (Apache-2.0), including work by @drdedge.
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

theorem quad_data (arr : Arrangement L) (all : tight L C)
    (hc : C ∈ T L) (four : (walls L C).card = 4) :
    (quiet L C).card = 2 ∧ (quiet L C) ∈ dbl L C ∧
    ∀ a ∈ walls L C, deg L C a = 2 := by
  obtain ⟨_,small,degs⟩ := (shape arr hc all).resolve_left (by omega)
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

end GascaArr.Face
end
namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b p q : Vec}

def Square (L C : Finset Vec) : Prop :=
  C ∈ T L ∧ (walls L C).card = 4 ∧ ∀ a ∈ walls L C, deg L C a = 2

lemma pair_ne (h : {a,b} ∈ dbl L C) : a ≠ b := by
  have := (mem_dbl.mp h).1
  rintro rfl
  simp at this

lemma next_unique (arr : Arrangement L) (h : {a,b} ∈ dbl L C)
    (hp : {a,p} ∈ dbl L C) (hq : {a,q} ∈ dbl L C)
    (pb : p ≠ b) (qb : q ≠ b) : p = q := by
  have d := deg_le arr.good C (dbl_sub h (show a ∈ ({a,b} : Finset Vec) by simp))
  by_contra v
  have e {c x y : Vec} (h : {c,x} ∈ dbl L C) (n : x ≠ y) :
      ({c,x} : Finset Vec) ≠ {c,y} := by
    intro z
    have w : x ∈ ({c,y} : Finset Vec) := by rw [← z];simp
    simp [n,(pair_ne h).symm] at w
  exact (not_lt.mpr d) (two_lt_card.mpr
    ⟨_,mem_filter.mpr ⟨h,by simp⟩,_,mem_filter.mpr ⟨hp,by simp⟩,_,mem_filter.mpr ⟨hq,by simp⟩,
      e h pb.symm,e h qb.symm,e hp v⟩)

end GascaArr.Face

namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b p q r : Vec}

def Sparse (L : Finset Vec) : Prop := ∀ u : Vec, u ≠ 0 → (pencil L u).card + 3 < L.card

lemma guarded (arr : Arrangement L) (hc : C ∈ T L)
    (pa : p ∈ walls L C) (sent : send L (fl C p) p = 1)

    {z : Vec} (nz : ∀ l ∈ L, l ⬝ᵥ z ≠ 0)
    (pos : ∀ l ∈ walls L C, l ≠ p → 0 < sg C l * (l ⬝ᵥ z)) :
    ∀ k ∈ L, k ≠ p → 0 < sg C k * (k ⬝ᵥ z) := by
  intro k hk kp
  have pl := (mem_walls.mp pa).1
  by_cases ps : 0 < sg C p * (p ⬝ᵥ z)
  · exact walls_suffice arr.good hc (fun l hl => by
      by_cases e : l = p
      · rwa [e]
      exact pos l hl e) k hk
  have pn : 0 < sg (fl C p) p * (p ⬝ᵥ z) := by
    rw [sg_fl]
    have e : sg C p * (p ⬝ᵥ z) ≠ 0 := mul_ne_zero
      (fun h => by have := sg_sq C p; simp [h] at this) (nz p pl)
    have := lt_of_le_of_ne (not_lt.mp ps) e
    linarith
  obtain ⟨m,n,pm,pn',mn,hm,hn,wm,wn,e⟩ := across arr.good hc pa sent
  rw [← sg_fl_ne C kp]
  refine walls_suffice arr.good (mem_walls.mp pa).2 (z := z) ?_ k hk
  intro l hl
  rw [e] at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · exact pn
  · rw [sg_fl_ne C pm.symm];exact pos _ wm pm.symm
  rw [sg_fl_ne C pn'.symm];exact pos _ wn pn'.symm

lemma wrap (arr : Arrangement L) (hc : C ∈ T L)
    (four : (walls L C).card = 4)
    (hm : {b,a} ∈ dbl L C) (hn : {b,q} ∈ dbl L C) (aq : a ≠ q)
    (pb : p ≠ b) (pa : p ∈ busy L C) (np : {b,p} ∉ dbl L C)
    {z : Vec} (nz : ∀ l ∈ L, l ⬝ᵥ z ≠ 0)
    (sb : 0 < sg C b * (b ⬝ᵥ z))
    (van : ∀ l ∈ ({a,q} : Finset Vec), 0 < sg C l * (l ⬝ᵥ z)) :
    ∀ k ∈ L, k ≠ p → 0 < sg C k * (k ⬝ᵥ z) := by
  obtain ⟨wp,sp⟩ := mem_filter.mp pa
  have ap : a ≠ p := by rintro rfl;exact np hm
  have qp : q ≠ p := by rintro rfl;exact np hn
  have list : walls L C = {a,q,b,p} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨dbl_walls arr.good hc hm (by simp),dbl_walls arr.good hc hn (by simp),
        dbl_walls arr.good hc hm (by simp),wp⟩
    simp [four,aq,ap,qp,pb.symm,(pair_ne hm).symm,(pair_ne hn).symm]
  apply guarded arr hc wp sp nz
  intro l hl ne
  rw [list] at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|e
  · exact van _ (by simp)
  · exact van _ (by simp)
  · exact sb
  exact False.elim (ne e)

theorem no_strip (arr : Arrangement L) (sparse : Sparse L) (hc : C ∈ T L)
    (four : (walls L C).card = 4) (other : (walls L (fl C b)).card = 4)
    (db : deg L C b = 2)
    (pb : p ≠ b) (pa : p ∈ busy L C) (np : {b,p} ∉ dbl L C)
    (rb : r ≠ b) (ra : r ∈ busy L (fl C b)) (nr : {b,r} ∉ dbl L (fl C b)) : False := by
  obtain ⟨a,q,ba,bq,aq,hm,hn⟩ := nbrs db
  obtain ⟨bl,bt⟩ := mem_walls.mp (dbl_walls arr.good hc hm (by simp : b ∈ ({b,a} : Finset Vec)))
  let A : Finset Vec := {b,p,r}
  let B : Finset Vec := {a,q}
  have cB : B.card ≤ 2 := card_le_two ..
  obtain ⟨sub, x, hx⟩ := mem_T.1 hc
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
    have keep : ∀ l ∈ B, 0 < sg C l * (l ⬝ᵥ z) := by
      intro l hl
      apply van _ _ (hu l hl)
      simp only [B,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact dbl_sub hm (by simp)
      exact dbl_sub hn (by simp)
    simp only [A,mem_insert,mem_singleton,not_or] at kA
    by_cases sb : 0 < sg C b * (b ⬝ᵥ z)
    · have := wrap arr hc four hm hn aq pb pa np nz sb keep k hk kA.2.1
      linarith
    have sb' : 0 < sg (fl C b) b * (b ⬝ᵥ z) := by
      rw [sg_fl]
      have v : sg C b * (b ⬝ᵥ z) ≠ 0 := mul_ne_zero
        (fun h => by have := sg_sq C b; simp [h] at this) (nz b bl)
      have := lt_of_le_of_ne (not_lt.mp sb) v
      linarith
    have keep' : ∀ l ∈ B, 0 < sg (fl C b) l * (l ⬝ᵥ z) := by
      intro l hl
      rw [sg_fl_ne C (show l ≠ b from by rintro rfl; simp [B,ba,bq] at hl)]
      exact keep _ hl
    have z' := wrap arr bt other (dbl_fl hm (by simp : b ∈ ({b,a} : Finset Vec)))
      (dbl_fl hn (by simp : b ∈ ({b,q} : Finset Vec))) aq rb ra nr nz sb' keep' k hk kA.2.2
    rw [sg_fl_ne C kA.1] at z'
    linarith
  have sub : L ⊆ pencil L u ∪ A := by
    intro k hk
    by_cases h : k ∈ A
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_pencil.mpr ⟨hk,conc k hk h⟩)
  have c := (card_le_card sub).trans (card_union_le ..)
  have small : A.card ≤ 3 := card_le_three ..
  have := sparse _ u0
  omega
end GascaArr.Face

namespace GascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b p q r : Vec}
noncomputable def loss (L C : Finset Vec) :=
  (5 * (walls L C).card + ∑ l ∈ walls L C, send L C l) -
    ((dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14)

lemma notight {L C : Finset Vec} (arr : Arrangement L) (hc : C ∈ T L) (n : ¬ tight L C) :
    0 < loss L C := Nat.sub_pos_of_lt (lt_of_le_of_ne (cell arr hc) n)
lemma three (arr : Arrangement L) (hc : C ∈ T L) : 3 ≤ (walls L C).card := by
  by_contra n
  exact blocked (A := ∅) (B := walls L C) arr hc (by simp) (by omega) (fun _ h => Or.inr h)
    (by simp)


lemma opposite (arr : Arrangement L) (sq : Square L C) (ok : tight L C) (hb : b ∈ quiet L C) :
    ∃ p, p ≠ b ∧ p ∈ busy L C ∧ {b,p} ∉ dbl L C := by
  obtain ⟨qc,qu,_⟩ := quad_data arr ok sq.1 sq.2.1
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (by omega : 1 < (quiet L C).card) b
  have ab' : {b,a} ∈ dbl L C := by
    have eq : ({b,a} : Finset Vec) = quiet L C :=
      eq_of_subset_of_card_le (by rw [insert_subset_iff,singleton_subset_iff];exact ⟨hb,ha⟩) (by rw [card_pair ab.symm,qc])
    rwa [eq]
  have bc := ((shape arr sq.1 ok).resolve_left (fun h => by have := sq.2.1;omega)).2.1
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (by omega : 1 < (busy L C).card)
  have ne (u v) (hu : u ∈ busy L C) (hv : v ∈ quiet L C) : u ≠ v := by
    rintro rfl
    exact (mem_filter.mp hv).2 (mem_filter.mp hu).2
  by_cases h : {b,p} ∈ dbl L C
  · exact ⟨q,ne _ _ hq hb,hq,fun hh => pq (next_unique arr ab' h hh (ne _ _ hp ha) (ne _ _ hq ha))⟩
  exact ⟨p,ne _ _ hp hb,hp,h⟩

noncomputable def tip (L C : Finset Vec) (b : Vec) : ℕ :=
  if Square L C ∧ tight L C ∧ b ∈ quiet L C then 1 else 0

noncomputable def incoming (L C : Finset Vec) :=
  (walls L C).filter fun b => tip L (fl C b) b = 1

lemma arrives (h : b ∈ incoming L C) : Square L (fl C b) ∧ tight L (fl C b) ∧ b ∈ quiet L (fl C b) := by
  simpa [tip] using (mem_filter.mp h).2

lemma arrivals_quiet : incoming L C ⊆ quiet L C := by
  intro b hb
  exact mem_filter.mpr ⟨(mem_filter.mp hb).1,by simp [send,(arrives hb).1.2.1]⟩

lemma arrival_not_tri (hb : b ∈ incoming L C) : (walls L C).card ≠ 3 := by
  obtain ⟨sq,_,q⟩ := arrives hb
  obtain ⟨w,n⟩ := mem_filter.mp q
  have d := sq.2.2 b w
  rw [deg_fl] at d
  intro e
  exact n (by simp [fl_fl,send,e,d])

lemma near_busy (arr : Arrangement L) (sparse : Sparse L) (hc : C ∈ T L)
    (four : (walls L C).card = 4) (hb : b ∈ incoming L C) (hp : p ∈ busy L C) :
    {b,p} ∈ dbl L C := by
  obtain ⟨sq,ok,h⟩ := arrives hb
  obtain ⟨r,rb,ra,nr⟩ := opposite arr sq ok h
  have db := sq.2.2 b (mem_filter.mp h).1
  rw [deg_fl] at db
  have pb : p ≠ b := by
    rintro rfl
    exact (mem_filter.mp (arrivals_quiet hb)).2 (mem_filter.mp hp).2
  by_contra np
  exact no_strip arr sparse hc four sq.2.1 db pb hp np rb ra nr

lemma near_le (arr : Arrangement L) (sparse : Sparse L) (hc : C ∈ T L)
    (four : (walls L C).card = 4) (hp : p ∈ busy L C) : (incoming L C).card ≤ 2 := by
  let f := fun b => ({b,p} : Finset Vec)
  have sub : (incoming L C).image f ⊆ (dbl L C).filter (p ∈ ·) := by
    intro d hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨near_busy arr sparse hc four hb hp,by simp [f]⟩
  have inj : Set.InjOn f (incoming L C) := by
    intro b hb c _ e
    have m : b ∈ f c := e ▸ (show b ∈ f b by simp [f])
    simpa [f,pair_ne (near_busy arr sparse hc four hb hp)] using m
  have b := card_le_card sub
  rw [card_image_of_injOn inj] at b
  exact b.trans (deg_le arr.good C (mem_walls.mp (mem_filter.mp hp).1).1)

theorem local_double (arr : Arrangement L) (sparse : Sparse L) (hc : C ∈ T L) :
    2 * (walls L C).card + (∑ b ∈ walls L C, tip L (fl C b) b) ≤
      6 + 4 * loss L C + ∑ b ∈ walls L C, tip L C b := by
  have sum : (∑ b ∈ walls L C, tip L (fl C b) b) = (incoming L C).card := by
    rw [incoming,card_filter]
    refine sum_congr rfl fun b _ => ?_
    unfold tip; split <;> simp
  rw [sum]
  have n := three arr hc
  by_cases tri : (walls L C).card = 3
  · have z : incoming L C = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => arrival_not_tri h tri
    rw [z,card_empty]
    omega
  have h := card_le_card (show incoming L C ⊆ quiet L C from arrivals_quiet)
  have q : (busy L C).card + (quiet L C).card = (walls L C).card :=
    card_filter_add_card_filter_not ..
  have dl (l) (hl : l ∈ walls L C) := deg_le arr.good C (mem_walls.mp hl).1
  have d := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul,handshake arr.good hc] at d
  have non : loss L C + ((dbl L C).card + (busy L C).card + 14) = 5 * (walls L C).card := by
    have e := Nat.sub_add_cancel (cell arr hc)
    have zero : ∑ l ∈ walls L C, send L C l = 0 := sum_eq_zero fun _ _ => by simp [send,tri]
    unfold loss; rw [← busy_sum,e,zero,add_zero]
  by_cases ok : tight L C
  · obtain ⟨four,_,deg⟩ := (shape arr hc ok).resolve_left (fun h => tri h.1)
    have sq : Square L C := ⟨hc,four,deg⟩
    have empty : incoming L C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨p,_,hp,np⟩ := opposite arr sq ok (arrivals_quiet hb)
      exact np (near_busy arr sparse hc four hb hp)
    have two : (∑ b ∈ walls L C, tip L C b) = 2 := by
      simp only [tip,sq,ok,true_and,← card_filter]
      rw [filter_mem_eq_inter,inter_eq_right.mpr (show quiet L C ⊆ walls L C from filter_subset ..)]
      exact (quad_data arr ok hc four).1
    rw [empty,card_empty,two]
    omega
  have pos := notight arr hc ok
  by_cases four : (walls L C).card = 4
  · by_cases busy : (GascaArr.Face.busy L C).Nonempty
    · obtain ⟨p,hp⟩ := busy
      have := near_le arr sparse hc four hp
      omega
    have e : (GascaArr.Face.busy L C).card = 0 := by rw [not_nonempty_iff_eq_empty.mp busy,card_empty]
    omega
  omega

lemma total_double (arr : Arrangement L) (sparse : Sparse L) :
    (∑ C ∈ T L, (walls L C).card) ≤ 3 * (T L).card + 2 * ∑ C ∈ T L, loss L C := by
  have loc := sum_le_sum fun C (hc : C ∈ T L) => local_double arr sparse hc
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap : ∑ C ∈ T L, ∑ l ∈ walls L C, tip L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, tip L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  omega
theorem strengthened (arr : Arrangement L) (sparse : Sparse L) :
    50 + 14 * (∑ S ∈ vertices L, S.card) +
      16 * ((vertices L).filter (·.card = 2)).card ≤ 50 * (vertices L).card := by
  have good := arr.good
  have loc := sum_congr (show T L = T L from rfl) fun C hc =>
    Nat.sub_add_cancel (cell arr hc)
  change (∑ C ∈ T L, (loss L C + ((dbl L C).card +
    ∑ l ∈ walls L C, send L (fl C l) l + 14))) =
    ∑ C ∈ T L, (5 * (walls L C).card + ∑ l ∈ walls L C, send L C l) at loc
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
  have S := total_double arr sparse
  omega

end GascaArr.Face

namespace GascaBudget
open Finset GascaArr GascaArr.Face GascaFaces
open scoped Classical Matrix

def burden (r : ℕ) := 3 * (r * r) + 11 * r - 50

theorem forced {L : Finset Vec} (dis : Distinct L)
    (big : L.card = 25) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8)
    (paid : 1752 ≤ ∑ S ∈ vertices L, burden S.card) : False := by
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
  have s := strengthened arr (fun u h => by have := cap u h; omega)
  have b := pair_count dis
  rw [big] at b
  have e : (∑ S ∈ vertices L, burden S.card) + 50 * (vertices L).card =
      3 * (∑ S ∈ vertices L, S.card * S.card) + 11 * (∑ S ∈ vertices L, S.card) +
      16 * ((vertices L).filter (·.card = 2)).card := by
    rw [card_filter,mul_comm 50,← smul_eq_mul,← sum_const,← sum_add_distrib,
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun S hs => ?_
    obtain ⟨lo,hi⟩ := size S hs
    generalize S.card = j at lo hi ⊢
    interval_cases j <;> decide
  omega

end GascaBudget

namespace OMA.S_g_gasca_maeztu_7
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical Matrix

theorem dual_refined {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : T.card = 25)
    (minval : ∀ p ∈ A, 3 ≤ valency T p)
    (paid : 1752 ≤ ∑ p ∈ A, burden (valency T p)) : False := by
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
  let f := fun p => pencil (T.image v) (nodeForm p)
  have fi : Set.InjOn f A := by
    intro p hp q hq e
    have two : 2 ≤ (pencil (T.image v) (nodeForm p)).card := by
      rw [node p hp];exact le_trans (by decide) (minval p hp)
    unfold f at e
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
      p (mem_inter.mpr ⟨pl, pk⟩) q (mem_inter.mpr ⟨other l hl pl, other k hk pk⟩))
  have sub : A.image f ⊆ vertices (T.image v) := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    apply pencil_vertex (nodeForm_ne p)
    rw [node p hp]; exact le_trans (by decide) (minval p hp)
  have pay := sum_le_sum_of_subset (f := fun s => burden s.card) sub
  rw [sum_image fi] at pay
  unfold f at pay
  rw [sum_congr rfl fun p hp => by rw [node p hp]] at pay
  exact forced dis (size.trans many) cap (paid.trans pay)

end OMA.S_g_gasca_maeztu_7

namespace FamilyGrid
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]
abbrev Line (α : Type) := Finset α
abbrev Lines (α : Type) := Finset (Line α)
abbrev Fam (α : Type) := Finset (Lines α)
open Finset OMA.S_g_gasca_maeztu_7 GascaBudget
open scoped Classical
variable {G : Fam Point} {C E L : Lines Point} {X Z : Line Point}

lemma core_valency (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧
      Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (core : Z = X \ G.biUnion fun R => X \ R.biUnion id) :
    ∀ p ∈ X, 3 + (if p ∈ Z then 1 else 0) ≤ valency (G.biUnion id) p := by
  intro p hp
  let H := G.filter fun R => p ∈ R.biUnion id
  have lower : 3 + (if p ∈ Z then 1 else 0) ≤ H.card := by
    by_cases z : p ∈ Z
    · rw [if_pos z]
      have eq : H = G := by
        apply filter_true_of_mem
        intro R hr
        by_contra miss
        rw [core] at z
        exact (mem_sdiff.mp z).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨hp,miss⟩⟩)
      rw [eq,g]
    rw [if_neg z]
    have bound : (G.filter fun R => p ∉ R.biUnion id).card ≤ 1 := by
      apply card_le_one.mpr
      intro R hr Q hq
      obtain ⟨hr,mr⟩ := mem_filter.mp hr
      obtain ⟨hq,mq⟩ := mem_filter.mp hq
      by_contra n
      exact disjoint_left.mp (sep R hr Q hq n).2 (mem_sdiff.mpr ⟨hp,mr⟩) (mem_sdiff.mpr ⟨hp,mq⟩)
    have e : H.card + (G.filter fun R => p ∉ R.biUnion id).card = G.card :=
      card_filter_add_card_filter_not ..
    omega
  have pick (R : Lines Point) (h : R ∈ H) : ∃ a ∈ R, p ∈ a :=
    mem_biUnion.mp (mem_filter.mp h).2
  choose! f hf pf using pick
  have inj : Set.InjOn f H := by
    intro R hr Q hq e
    by_contra n
    exact disjoint_left.mp (sep R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 n).1
      (hf _ hr) (e.symm ▸ hf _ hq)
  have sub : H.image f ⊆ (G.biUnion id).filter fun a => p ∈ a := by
    intro a ha
    obtain ⟨R,hr,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨R,(mem_filter.mp hr).1,hf R hr⟩,pf R hr⟩
  have v := card_le_card sub
  rw [card_image_of_injOn inj] at v
  exact lower.trans v

lemma burden_lower {c v r : ℕ} (hc : c ≤ 1) (hv : v ≤ 5) (hr : 3+c+v ≤ r) :
    10+32*c+38*v+6*c*v ≤ burden r + 6*(if 0 < v then 1 else 0) := by
  have b := Nat.mul_self_le_mul_self hr
  unfold burden
  interval_cases c <;> interval_cases v <;> norm_num at * <;> omega

lemma incidence_upper (gc : IsGC 7 X) (nc : C.card = 20) (ne : E.card = 5)
    (carrier : ∀ l ∈ C, IsLine X l ∧ 5 ≤ l.card)
    (external : ∀ t ∈ E, IsLine X t ∧ t.card = 6)
    (ce : Disjoint C E)
    (val : ∀ p ∈ X, 3 + (if p ∈ Z then 1 else 0) ≤ valency C p)
    (zx : Z ⊆ X) (zs : Z.card = 12)
    (q : (E.biUnion id).card ≤ 22 + ∑ t ∈ E, (t ∩ Z).card) : False := by
  have good : ∀ l ∈ C ∪ E, IsLine X l ∧ 5 ≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with h|h
    · exact carrier l h
    obtain ⟨a,b⟩ := external l h
    exact ⟨a,by omega⟩
  have many : (C ∪ E).card = 25 := by rw [card_union_of_disjoint ce,nc,ne]
  have plus (p) (hp : p ∈ X) :
      3 + (if p ∈ Z then 1 else 0) + valency E p ≤ valency (C ∪ E) p := by
    unfold valency
    rw [filter_union,card_union_of_disjoint (ce.mono (filter_subset ..) (filter_subset ..))]
    exact Nat.add_le_add_right (val p hp) _
  refine dual_refined gc good many (fun p hp => by have := plus _ hp;omega) ?_
  have bound (p) (hp : p ∈ X) :
      10 + 32 * (if p ∈ Z then 1 else 0) + 38 * valency E p +
        6 * (if p ∈ Z then valency E p else 0) ≤
      burden (valency (C ∪ E) p) + 6 * (if p ∈ E.biUnion id then 1 else 0) := by
    have hv : valency E p ≤ 5 := (card_filter_le ..).trans ne.le
    have h := burden_lower (by split <;> decide) hv (plus p hp)
    have hit_iff : 0 < valency E p ↔ p ∈ E.biUnion id := by
      simp [valency,card_pos,filter_nonempty_iff]
    rw [if_congr hit_iff rfl rfl] at h
    split_ifs at * <;> omega
  have z := sum_le_sum bound
  have ez : X.filter (· ∈ Z) = Z := by rw [filter_mem_eq_inter,inter_eq_right.mpr zx]
  have ux : E.biUnion id ⊆ X := biUnion_subset.mpr fun t ht => (external t ht).1.sub
  have eu : X.filter (· ∈ E.biUnion id) = E.biUnion id := by rw [filter_mem_eq_inter,inter_eq_right.mpr ux]
  have all : ∑ p ∈ X, valency E p = 30 := by
    unfold valency
    rw [FourFam.occ,sum_congr rfl (g := fun _ => 6) (fun t ht => by
      rw [inter_eq_left.mpr (external t ht).1.sub,(external t ht).2]),sum_const,smul_eq_mul,ne]
  have hits : (E.biUnion id).card ≤ 22 + ∑ p ∈ Z, valency E p := by unfold valency; rwa [FourFam.occ]
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at z
  rw [← sum_filter,ez,eu,zs,gc.1,all] at z
  omega

end FamilyGrid
namespace GascaBudget
open Finset GascaArr GascaArr.Face GascaFaces
open scoped Classical Matrix

theorem global_profile {L : Finset Vec} (dis : Distinct L)
    (big : 23 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8)
    : (∑ S ∈ vertices L, burden S.card) + 50 + 3 * L.card ≤ 3 * (L.card * L.card) := by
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
  have s := strengthened arr (fun u h => by have := cap u h; omega)
  have b := pair_count dis
  have := Nat.le_mul_self L.card
  have e : (∑ S ∈ vertices L, burden S.card) + 50 * (vertices L).card =
      3 * (∑ S ∈ vertices L, S.card * S.card) + 11 * (∑ S ∈ vertices L, S.card) +
      16 * ((vertices L).filter (·.card = 2)).card := by
    rw [card_filter,mul_comm 50,← smul_eq_mul,← sum_const,← sum_add_distrib,
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun S hs => ?_
    obtain ⟨lo,hi⟩ := size S hs
    generalize S.card = j at lo hi ⊢
    interval_cases j <;> decide
  omega

end GascaBudget

namespace OMA.S_g_gasca_maeztu_7
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical Matrix

theorem dual_profile {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card)
    (minval : ∀ p ∈ A, 3 ≤ valency T p)
    : (∑ p ∈ A, burden (valency T p)) + 50 + 3 * T.card ≤ 3 * (T.card * T.card) := by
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
  let f := fun p => pencil (T.image v) (nodeForm p)
  have fi : Set.InjOn f A := by
    intro p hp q hq e
    have two : 2 ≤ (pencil (T.image v) (nodeForm p)).card := by
      rw [node p hp];exact le_trans (by decide) (minval p hp)
    unfold f at e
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
      p (mem_inter.mpr ⟨pl, pk⟩) q (mem_inter.mpr ⟨other l hl pl, other k hk pk⟩))
  have sub : A.image f ⊆ vertices (T.image v) := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    apply pencil_vertex (nodeForm_ne p)
    rw [node p hp]; exact le_trans (by decide) (minval p hp)
  have pay := sum_le_sum_of_subset (f := fun s => burden s.card) sub
  rw [sum_image fi] at pay
  unfold f at pay
  rw [sum_congr rfl fun p hp => by rw [node p hp]] at pay
  have s := global_profile dis (by omega) cap
  rw [size] at s
  omega

end OMA.S_g_gasca_maeztu_7

namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7 GascaBudget
open scoped Classical
variable {X : Line Point} {T C E F : Lines Point}

noncomputable def Dispersion (X : Line Point) (T : Lines Point) (k : ℕ) :=
  (X.filter fun p => valency T p < k ∨ k+1 < valency T p).card

lemma far (gc : IsGC 7 X) (good : ∀ l ∈ T, IsLine X l ∧ 5 ≤ l.card)
    (many : 23 ≤ T.card) (minval : ∀ p ∈ X, 3 ≤ valency T p) (k : ℕ) :
    (6*k+14)*(∑ l ∈ T, l.card) + 6*Dispersion X T k + 50 + 3*T.card ≤
      3*(T.card*T.card) + 36*(3*k*(k+1)+50) := by
  have per (p) (hp : p ∈ X) :
      (6*k+14)*valency T p + 6*(if valency T p < k ∨ k+1 < valency T p then 1 else 0) ≤
        burden (valency T p) + (3*k*(k+1)+50) := by
    have u : 50 ≤ 3*(valency T p * valency T p) + 11*(valency T p) := by
      have a := minval p hp
      nlinarith
    generalize valency T p = r at u ⊢
    unfold burden
    rw [add_comm (3*k*(k+1)),← add_assoc,Nat.sub_add_cancel u]
    split
    · rename_i h
      rcases h with h|h
      · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ k from h)
        nlinarith
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ r from h)
      nlinarith
    rename_i h
    have : r=k ∨ r=k+1 := by omega
    rcases this with rfl|rfl <;> nlinarith
  have cards : ∑ p ∈ X, valency T p = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have b := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,sum_add_distrib,sum_const,smul_eq_mul,
    cards,gc.1] at b
  have z := dual_profile gc good many minval
  unfold Dispersion
  omega

lemma range_numeric {m h d f : ℕ} (lo : 4 ≤ m) (up : m ≤ 14)
    (b : 38*(120+5*m+h)+6*d+50+3*(20+m) ≤ 3*((20+m)*(20+m))+3960)
    (c : 44*(120+5*m+h)+6*f+50+3*(20+m) ≤ 3*((20+m)*(20+m))+5040) :
    m ≤ 13 ∧ (1≤h → m ≤ 12) ∧ (2≤h → m ≤ 9) ∧ (3≤h → m ≤ 7) ∧ (4≤h → m ≤ 6) ∧
    (h=1 → m=12 → f=0) ∧ (h=2 → m=9 → d=0) ∧
    (h=3 → m=7 → d≤2) ∧ (h=4 → m=6 → d≤1) := by
  interval_cases m <;> omega

lemma range_bound (gc : IsGC 7 X) (good : ∀ l ∈ T, IsLine X l ∧ 5 ≤ l.card)
    (minval : ∀ p ∈ X, 3 ≤ valency T p) {m h : ℕ}
    (lo : 4 ≤ m) (up : m ≤ 14) (size : T.card = 20+m)
    (mass : (∑ l ∈ T,l.card) = 120+5*m+h) :
    m ≤ 13 ∧ (1≤h → m ≤ 12) ∧ (2≤h → m ≤ 9) ∧ (3≤h → m ≤ 7) ∧ (4≤h → m ≤ 6) ∧
    (h=1 → m=12 → Dispersion X T 5 = 0) ∧ (h=2 → m=9 → Dispersion X T 4 = 0) ∧
    (h=3 → m=7 → Dispersion X T 4 ≤ 2) ∧ (h=4 → m=6 → Dispersion X T 4 ≤ 1) := by
  have b := far gc good (by omega) minval 4
  have c := far gc good (by omega) minval 5
  rw [size,mass] at b c
  exact range_numeric lo up b c
end FamilyGrid

namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7 GascaBudget
open scoped Classical
variable {X : Line Point} {T C E F : Lines Point}

theorem profile (gc : IsGC 7 X) (nc : C.card=20)
    (cg : ∀ l ∈ C, IsLine X l ∧ 5 ≤ l.card)
    (low : ∀ p ∈ X,3 ≤ valency C p)
    (eg : ∀ l ∈ E, IsLine X l ∧ l.card=6)
    (fg : ∀ l ∈ F, IsLine X l ∧ l.card=5)
    (ce : Disjoint C E) (cf : Disjoint C F)
    (minsum : 120 ≤ ∑ l ∈ C,l.card)
    (four : E.card ≤ 4) (many : 4 ≤ E.card+F.card) :
    let m := E.card+F.card
    let h := (∑ l ∈ C,l.card)-120+E.card
    let U := C ∪ E ∪ F
    m ≤ 13 ∧ (1≤h → m ≤ 12) ∧ (2≤h → m ≤ 9) ∧ (3≤h → m ≤ 7) ∧ (4≤h → m ≤ 6) ∧
    (h=1 → m=12 → Dispersion X U 5 = 0) ∧ (h=2 → m=9 → Dispersion X U 4 = 0) ∧
    (h=3 → m=7 → Dispersion X U 4 ≤ 2) ∧ (h=4 → m=6 → Dispersion X U 4 ≤ 1) := by
  intro m h U
  have test (D : Lines Point) (sub : D ⊆ F) (lo : 4 ≤ E.card+D.card) (up : E.card+D.card ≤ 14) :
      let k := E.card+D.card
      let V := C ∪ E ∪ D
      k ≤ 13 ∧ (1≤h → k ≤ 12) ∧ (2≤h → k ≤ 9) ∧ (3≤h → k ≤ 7) ∧ (4≤h → k ≤ 6) ∧
      (h=1 → k=12 → Dispersion X V 5 = 0) ∧ (h=2 → k=9 → Dispersion X V 4 = 0) ∧
      (h=3 → k=7 → Dispersion X V 4 ≤ 2) ∧ (h=4 → k=6 → Dispersion X V 4 ≤ 1) := by
    have sep : Disjoint (C ∪ E) D := by
      apply disjoint_left.mpr
      intro l hl hd
      rcases mem_union.mp hl with a|b
      · exact disjoint_left.mp cf a (sub hd)
      have := (eg _ b).2
      have := (fg _ (sub hd)).2
      omega
    refine range_bound (T:= C ∪ E ∪ D) (h:=h) gc ?_ ?_ lo up ?_ ?_
    · intro l hl
      rcases mem_union.mp hl with a|a
      · rcases mem_union.mp a with c|e
        · exact cg l c
        exact ⟨(eg l e).1,by rw [(eg l e).2]; decide⟩
      exact ⟨(fg _ (sub a)).1,(fg _ (sub a)).2.ge⟩
    · intro p hp
      exact (low p hp).trans (card_le_card (filter_subset_filter _
        (Subset.trans subset_union_left subset_union_left)))
    · rw [card_union_of_disjoint sep,card_union_of_disjoint ce,nc,add_assoc]
    · rw [sum_union sep,sum_union ce,sum_congr (show E=E from rfl)
         (g:=fun _ => 6) (fun l hl => (eg l hl).2),
         sum_congr (show D=D from rfl) (g:=fun _ => 5) (fun l hl => (fg _ (sub hl)).2),
         sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      unfold h
      omega
  by_cases up : m ≤ 14
  · exact test F Subset.rfl many up
  unfold m at up
  obtain ⟨D,sub,eq⟩ := exists_subset_card_eq (show 14-E.card ≤ F.card by omega)
  have := (test D sub (by omega) (by omega)).1
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {X a : Line Point} {T R : Lines Point} {G : Fam Point}

lemma row_bound (good : ∀ l ∈ T, IsLine X l) (sub : R ⊆ T)
    (count : R.card = 5) (mass : (R.biUnion id).card = 30) (ar : a ∈ R) :
    (∑ p ∈ a, valency T p) + 35 ≤ T.card + a.card + ∑ l ∈ R,l.card := by
  have cover : R.biUnion id \ a ⊆ R.biUnion (fun l => l \ a) := by
    intro p hp
    obtain ⟨u,np⟩ := mem_sdiff.mp hp
    obtain ⟨l,lr,pl⟩ := mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨l,lr,mem_sdiff.mpr ⟨pl,np⟩⟩
  have excess := (card_le_card cover).trans card_biUnion_le
  have incl : a ⊆ R.biUnion id := fun p hp => mem_biUnion.mpr ⟨a,ar,hp⟩
  rw [card_sdiff_of_subset incl,mass] at excess
  have split : (∑ l ∈ R,(l \ a).card) + ∑ l ∈ R,(l ∩ a).card = ∑ l ∈ R,l.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => card_sdiff_add_card_inter l a
  have miss (l) (hl : l ∈ T \ R) : (l ∩ a).card ≤ 1 :=
    (good l (mem_sdiff.mp hl).1).overlap (good a (sub ar))
      (fun e => (mem_sdiff.mp hl).2 (e.symm ▸ ar))
  have t := sum_le_sum miss
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,count] at t
  have b := card_le_card sub
  rw [count] at b
  unfold valency
  rw [FourFam.occ,← sum_sdiff sub]
  omega

lemma five_floor (good : ∀ l ∈ T, IsLine X l) (sub : R ⊆ T)
    (count : R.card = 5) (mass : (R.biUnion id).card = 30)
    (d : Dispersion X T 5 = 0) (ar : a ∈ R) (sev : a.card = 7) :
    63 ≤ T.card + ∑ l ∈ R,l.card := by
  have v (p) (hp : p ∈ a) : 5 ≤ valency T p := by
    by_contra! n
    have pos : 0 < Dispersion X T 5 := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨(good _ (sub ar)).sub hp,Or.inl n⟩⟩
    omega
  have w := sum_le_sum v
  rw [sum_const,smul_eq_mul,sev] at w
  have := row_bound good sub count mass ar
  omega

lemma four_floor (good : ∀ l ∈ T, IsLine X l) (sub : R ⊆ T)
    (count : R.card = 5) (mass : (R.biUnion id).card = 30)
    (d : Dispersion X T 4 = 0) (ar : a ∈ R) (sev : a.card = 7) :
    63 ≤ T.card + (∑ l ∈ R,l.card) + (a.filter fun p => valency T p = 4).card := by
  have v (p) (hp : p ∈ a) :
      5 ≤ valency T p + (if valency T p = 4 then 1 else 0) := by
    have ge : 4 ≤ valency T p := by
      by_contra! n
      have pos : 0 < Dispersion X T 4 := card_pos.mpr
        ⟨p,mem_filter.mpr ⟨(good _ (sub ar)).sub hp,Or.inl n⟩⟩
      omega
    split_ifs <;> omega
  have w := sum_le_sum v
  rw [sum_const,smul_eq_mul,sev,sum_add_distrib,← card_filter] at w
  have := row_bound good sub count mass ar
  omega

theorem dense_twelve (good : ∀ l ∈ T, IsLine X l) (sub : G.biUnion id ⊆ T)
    (g : G.card=4) (count : ∀ R ∈ G,R.card=5 ∧ (R.biUnion id).card=30)
    (size : T.card=32) (d : Dispersion X T 5=0) {e : ℕ}
    (h : (∑ R ∈ G, ∑ l ∈ R,l.card)-120+e=1)
    (lim : ∀ R ∈ G,(((G.biUnion id).filter fun l => l.card=7) ∩ R).card ≤ 2) :
    let L := (G.biUnion id).filter fun l => l.card=7
    L.Nonempty → e=0 ∧ L.card ≤ 2 ∧ ∃ R ∈ G,L ⊆ R ∧ (∑ l ∈ R,l.card)=31 := by
  intro L n
  have bound (a) (ha : a ∈ L) (R) (hr : R ∈ G) (ar : a ∈ R) : 31 ≤ ∑ l ∈ R,l.card := by
    have inc : R ⊆ T := fun l hl => sub (mem_biUnion.mpr ⟨R,hr,hl⟩)
    have z := five_floor good inc (count R hr).1 (count R hr).2 d ar (mem_filter.mp ha).2
    omega
  obtain ⟨a,ha⟩ := n
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_filter.mp ha).1
  have b := bound a ha R hr ar
  have floor (Q) (hq : Q ∈ G.erase R) : 30 ≤ ∑ l ∈ Q,l.card :=
    (count _ (mem_erase.mp hq).2).2.ge.trans card_biUnion_le
  have lo := sum_le_sum floor
  rw [sum_const,smul_eq_mul,card_erase_of_mem hr,g] at lo
  rw [← add_sum_erase _ _ hr] at h
  have incl : L ⊆ R := by
    intro c hc
    obtain ⟨Q,hq,cq⟩ := mem_biUnion.mp (mem_filter.mp hc).1
    by_cases eq : Q=R
    · rwa [← eq]
    have qe := mem_erase.mpr ⟨eq,hq⟩
    have big := sum_lt_sum floor ⟨Q,qe,bound c hc Q hq cq⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem hr,g] at big
    omega
  have atmost : (L ∩ R).card ≤ 2 := lim R hr
  rw [inter_eq_left.mpr incl] at atmost
  exact ⟨by omega,atmost,R,hr,incl,by omega⟩
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem exterior_profile : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e m h d nv budget geometry ne known many
  let C := G.biUnion id
  have size : ∀ R ∈ G, R.card = 5 := fun R hr => ((fam R).mp hr).2.1
  have nc : C.card = 20 := by
    unfold C
    rw [card_biUnion (show (G : Set (Lines Point)).PairwiseDisjoint id from
      fun R hr Q hq n => (sep R hr Q hq n).1)]
    change ∑ R ∈ G, R.card = 20
    rw [sum_congr rfl size,sum_const,smul_eq_mul,g]
  have carrier : ∀ l ∈ C, IsLine X l ∧ 5 ≤ l.card := by
    intro l hl
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
    exact ⟨((fam R).mp hr).1 l lr,(priv R hr l lr).trans (card_le_card sdiff_subset)⟩
  have extL : ∀ t ∈ E 6, IsLine X t ∧ t.card = 6 := by
    intro t ht
    obtain ⟨ht,s⟩ := mem_filter.mp (mem_sdiff.mp ht).1
    exact ⟨(mem_filter.mp ht).2,s⟩
  have ce : Disjoint C (E 6) := disjoint_left.mpr fun _ hc he => (mem_sdiff.mp he).2 hc
  have vi := core_valency (X := X) (Z := Z) g sep rfl
  have extF : ∀ t ∈ E 5, IsLine X t ∧ t.card = 5 := by
    intro t ht
    obtain ⟨ht,s⟩ := mem_filter.mp (mem_sdiff.mp ht).1
    exact ⟨(mem_filter.mp ht).2,s⟩
  have cf : Disjoint C (E 5) := disjoint_left.mpr fun _ hc he => (mem_sdiff.mp he).2 hc
  have ds : (G : Set (Lines Point)).PairwiseDisjoint id :=
    fun R hr Q hq n => (sep R hr Q hq n).1
  have eq : (∑ l ∈ C,l.card) = ∑ R ∈ G, ∑ l ∈ R,l.card := by
    unfold C
    rw [sum_biUnion ds]
    rfl
  have mass : 120 ≤ ∑ l ∈ C,l.card := by
    rw [eq]
    have row (R) (hr : R ∈ G) : 30 ≤ ∑ l ∈ R,l.card :=
      ((fam R).mp hr).2.2.ge.trans card_biUnion_le
    have z := sum_le_sum row
    rwa [sum_const,smul_eq_mul,g] at z
  have v := profile gc nc carrier (fun p hp => le_trans (Nat.le_add_right ..) (vi p hp))
    extL extF ce cf mass ne many
  rw [eq] at v
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,
    v.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2.2,?_⟩
  intro h1 m12
  have good : ∀ l ∈ C ∪ E 6 ∪ E 5,IsLine X l := by
    intro l hl
    rcases mem_union.mp hl with a|a
    · rcases mem_union.mp a with b|b
      · exact (carrier _ b).1
      exact (extL _ b).1
    exact (extF _ a).1
  have dis : Disjoint (C ∪ E 6) (E 5) := by
    refine disjoint_left.mpr ?_
    intro l hl lf
    rcases mem_union.mp hl with a|a
    · exact disjoint_left.mp cf a lf
    have := (extL _ a).2
    have := (extF _ lf).2
    omega
  have count : (C ∪ E 6 ∪ E 5).card=32 := by
    rw [card_union_of_disjoint dis,card_union_of_disjoint ce,nc,add_assoc]
    change 20+m=32
    omega
  exact dense_twelve good (Subset.trans subset_union_left subset_union_left) g
    (fun R hr => ((fam R).mp hr).2) count (v.2.2.2.2.2.1 h1 m12) h1 geometry.2
end FamilyGrid
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := FamilyGrid.exterior_profile
