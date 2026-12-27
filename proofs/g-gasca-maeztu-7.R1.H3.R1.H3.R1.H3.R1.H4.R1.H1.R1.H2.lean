import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @remuonageru
/-!
# Seven-node traces in four families

For a trace A, consider the nodes off A without a separator of degree six.
A minimal cover by other lines of its family has three or four members.
If three seven-node traces pass through a core node y, each such set
contains at least eight of the eleven other core nodes. A common node
then supplies a separator for y on the three traces. Interpolation on
the six holes of the fourth family would turn this into a separator
away from y, impossible by successively factoring out the three lines.

Within one family, the incidence budget and transitivity of missing
intersections rule out three seven-node traces.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)
-- The following lemmas through MissEq.trans_gc7 are from @drdedge.
/-!
The interpolation and missing-intersection lemmas are taken from
@drdedge's proof of g-gasca-maeztu-7.R1.H3.R1.H2.R1.H1. The transitivity
argument adapts Lemma 2.7 of Qiyue Tang, The Gasca–Maeztu conjecture in
degree six (https://aixiv.online/pdf/2611.01237). The original statement
was adapted by @thatoneguy006.
-/

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj : Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem irreducible_crossing {u : Equation} {p q : Point}
    (hp : through u p) (hq : ¬ through u q) : Irreducible (form u) := by
  have e : (form u).totalDegree = 1 := by
    have a := (form_through _ _).mpr hp
    have b := mt (form_through _ _).mp hq
    have d := form_degree u
    by_contra hn
    have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt, aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f : form u = 0 := by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
    (g : ι → Curve) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j, mem_insert_of_mem hj, h⟩
private theorem cp_through {u v : Equation} (d : form u ∣ form v) {p : Point}
    (h : through u p) : through v p := by
  have a := (form_through _ _).mpr h
  have b := map_dvd (valAt p) d
  rw [a, zero_dvd_iff] at b
  exact (form_through _ _).mp b
theorem trace_factor {X : Finset Point} {u : Equation} {x : Point}
    (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
    {n : ℕ} {L : Fin n → Equation} (hL : ∀ j, ¬ through (L j) x)
    (d : form u ∣ ∏ j, form (L j)) :
    ∃ j, lineSet X (L j) = lineSet X u := by
  obtain ⟨y,hy⟩ := hu
  have hy' := (mem_filter.mp hy).2
  have hu' := irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
  have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i, ?_⟩
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩
noncomputable def offCarriers {s : ℕ} (X : Finset Point) (Q : Fin s → Equation) :=
  X \ univ.biUnion (fun i => lineSet X (Q i))
theorem mem_offCarriers {s : ℕ} {X : Finset Point} {Q : Fin s → Equation} {x : Point} :
    x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
  simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
    not_exists]
  apply and_congr_right
  intro h
  simp [h]
theorem remove_trace_factors {s n : ℕ} {X : Finset Point} {Q : Fin s → Equation}
    (hdis : Function.Injective fun i => lineSet X (Q i))
    {x : Point} {L : Fin n → Equation} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
    (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
    (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
    ∃ R : Fin (n-s) → Equation, (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
      ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
  choose f hf using hh
  have inj : Function.Injective f := by
    intro i j eq
    exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
  let U := (univ.image f)ᶜ
  have cardU : U.card = n-s := by
    simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq cardU).symm
  refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
  intro y hy
  have h := (mem_offCarriers.mp hy)
  constructor
  · rintro ⟨i,hi⟩
    exact (cover y h.1).mp ⟨_,hi⟩
  intro ne
  obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
  have mem : j ∈ U := by
    apply mem_compl.mpr
    intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hh' : y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
    rw [hf i] at hh'
    exact h.2 i (mem_filter.mp hh').2
  obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
  exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem gc_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
    (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
  have nz : valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e : y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e : y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
def CanSep (d : ℕ) (Y : Finset Point) (x : Point) : Prop :=
  ∃ G, Separates d Y x G
theorem interpolate_users {Y : Finset Point} {d : ℕ} (g : ↥Y → ℝ)
    (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G : DSpace d, samples Y d G = g := by
  have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e : g x = 0
    · exact ⟨0, fun y => by simp [e]⟩
    obtain ⟨P, hp, hx, hz⟩ := h x e
    refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x, G x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp
theorem exists_nonuser {Y : Finset Point} {d : ℕ}
    (hcard : (d+2)*(d+1)/2 < Y.card) : ∃ x ∈ Y, ¬ CanSep d Y x := by
  by_contra! hh
  have hs : Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have : Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide : 0 < 2)
    nlinarith)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
  exact hcard.not_ge le
theorem second_nonuser {Y : Finset Point} {d : ℕ} {x : Point}
    (hx : x ∈ Y) (hn : ¬ CanSep d Y x) {G : Curve} (hd : G.totalDegree ≤ d)
    (hxG : valAt x G ≠ 0) :
    ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
  by_contra! hc
  let g : ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y : ↥Y) (hy : g y ≠ 0) : CanSep d Y y.val := by
    by_cases he : y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩ := interpolate_users g hc'
  have e (y : Point) (hy : y ∈ Y) : valAt y F.val = if y = x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
theorem pair_curve {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q : Point} (hp : p ∈ Y) (hq : q ∈ Y) (ne : q ≠ p)
    (hu : ¬ CanSep d Y q) :
    ∃ T : Curve, T.totalDegree ≤ d ∧ valAt p T ≠ 0 ∧
      ∀ z ∈ Y, z ≠ p → z ≠ q → valAt z T = 0 := by
  have hsize : ((Y.erase p).erase q).card < (d+2)*(d+1)/2 := by
    have qq := mem_erase.mpr ⟨ne,hq⟩
    have pos := card_pos.mpr ⟨q,qq⟩
    rw [card_erase_of_mem hp] at pos
    rw [card_erase_of_mem qq, card_erase_of_mem hp]
    omega
  obtain ⟨T, hn, hd, hz⟩ := small_vanishing d _ hsize
  have zT (z : Point) (hzy : z ∈ Y) (np : z ≠ p) (nq : z ≠ q) : valAt z T = 0 :=
    hz z (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨np,hzy⟩⟩)
  refine ⟨T,hd,?_,zT⟩
  intro ep
  have eq : valAt q T = 0 := by
    by_contra eq
    apply hu
    refine ⟨T,hd,eq,?_⟩
    intro z hzy nq
    by_cases np : z = p
    · subst z; exact ep
    exact zT z hzy np nq
  apply mul_ne_zero nf hn
  apply vanishing_zero h
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left hd _).trans df)
  intro z hzx
  rw [map_mul]
  by_cases e : valAt z F = 0
  · rw [e,zero_mul]
  apply mul_eq_zero_of_right
  by_cases np : z = p
  · subst z; exact ep
  by_cases nq : z = q
  · subst z; exact eq
  exact zT z ((hy z).mpr ⟨hzx,e⟩) np nq
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem line_separates_two {p q : Point} (ne : q ≠ p) :
    ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq : q.1 = p.1
  · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
theorem divisor_of_pair {X : Finset Point} {n : ℕ} {Z A B G : Curve} {p q : Point}
    (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
    (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
    (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
    Z ∣ G := by
  let c := valAt p G / valAt p A
  have dg' : (G - C c * A).totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
  have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
    intro y hy nq
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases np : y = p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
  have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus
private theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h
theorem common_linear_factor {X Y : Finset Point} {n d : ℕ} {F Z : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1) (dz : Z.totalDegree = 1)
    (common : ∀ x ∈ Y, ¬ CanSep d Y x → ∃ A, Separates n X x A ∧ Z ∣ A) :
    Z ∣ F := by
  by_contra nd
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := d) (by omega)
  obtain ⟨q,hq,ne,nq,_⟩ := second_nonuser hp np (G := 1) (by simp) (by simp)
  obtain ⟨A,hA,dA⟩ := common p hp np
  obtain ⟨B,hB,dB⟩ := common q hq nq
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne nq
  have dft : (F*T).totalDegree ≤ n :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
  have zft (y : Point) (yx : y ∈ X) (np' : y ≠ p) (nq' : y ≠ q) :
      valAt y (F*T) = 0 := by
    rw [map_mul]
    by_cases e : valAt y F = 0
    · rw [e,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,e⟩) np' nq',mul_zero]
  have div := divisor_of_pair h hA hB dA dB dft zft
  obtain ⟨U,rfl⟩ := ((lin_prime dz).dvd_mul.mp div).resolve_left nd
  have nz : Z*U ≠ 0 := fun e => nt (by rw [e,map_zero])
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dz] at dt
  obtain ⟨L,dl,ql,pl⟩ := line_separates_two ne
  have deg : (L*U).totalDegree ≤ d := (totalDegree_mul ..).trans
    ((Nat.add_le_add_right dl _).trans dt)
  rw [map_mul] at nt
  have pn : valAt p (L*U) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero pl (right_ne_zero_of_mul nt)
  obtain ⟨r,hr,rp,nr,rl⟩ := second_nonuser hp np deg pn
  have rq : r ≠ q := by
    rintro rfl
    exact rl (by rw [map_mul,ql,zero_mul])
  obtain ⟨D,hD,dD⟩ := common r hr nr
  have ez := zt r hr rp rq
  rw [map_mul] at ez rl
  have zr := (mul_eq_zero.mp ez).resolve_right (right_ne_zero_of_mul rl)
  have zD := map_dvd (valAt r) dD
  rw [zr, zero_dvd_iff] at zD
  exact hD.2.1 zD
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def jet (u : Equation) (z : Point) (P : Curve) : ℝ :=
  u.2.1 * valAt z (pderiv 0 P) - u.1 * valAt z (pderiv 1 P)
theorem jet_mul (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P*Q) = jet u z P * valAt z Q + valAt z P * jet u z Q := by
  unfold jet
  simp only [pderiv_mul,map_add,map_mul]
  ring
theorem jet_sub (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P-Q) = jet u z P - jet u z Q := by
  unfold jet
  simp only [map_sub]
  ring
theorem jet_form (u v : Equation) (z : Point) :
    jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
  simp [jet,form,pderiv_X,valAt]
theorem jet_scalar (u : Equation) (z : Point) (c : ℝ) (P : Curve) :
    jet u z (C c * P) = c * jet u z P := by
  simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
  ring
theorem line_dvd_form {u v : Equation} {z : Point}
    (hg : proper u) (hu : through u z) (hv : through v z)
    (hd : u.2.1 * v.1 - u.1 * v.2.1 = 0) :
    form u ∣ form v := by
  have ex : ∃ c : ℝ, v.1 = c*u.1 ∧ v.2.1 = c*u.2.1 := by
    rcases hg with h|h
    · refine ⟨v.1/u.1,(div_mul_cancel₀ _ h).symm,?_⟩
      field_simp
      nlinarith
    refine ⟨v.2.1/u.2.1,?_,(div_mul_cancel₀ _ h).symm⟩
    field_simp
    nlinarith
  obtain ⟨c,a,b⟩ := ex
  have e : v.2.2 = c*u.2.2 := by
    unfold through at hu hv
    rw [a,b] at hv
    linear_combination hv - c*hu
  refine ⟨C c, ?_⟩
  unfold form
  rw [a,b,e,map_mul,map_mul,map_mul]
  ring
theorem nonuser_jet {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q z : Point} {u : Equation} {A B : Curve}
    (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) (np : ¬ CanSep d Y p) (nq : ¬ CanSep d Y q)
    (ha : Separates n X p A) (hb : Separates n X q B)
    (fz : valAt z F = 0) (jf : jet u z F = 0) (ja : jet u z A = 0) :
    jet u z B = 0 := by
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne.symm nq
  let a := valAt p (F*T) / valAt p A
  let G := F*T - C a*A
  have gd : G.totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have gz (y : Point) (yx : y ∈ X) (n : y ≠ q) : valAt y G = 0 := by
    unfold G
    rw [map_sub,map_mul (valAt y) (C a),show valAt y (C a) = a by simp [valAt]]
    by_cases e : y = p
    · subst y; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [ha.2.2 y yx e,mul_zero,sub_zero,map_mul]
    by_cases yy : valAt y F = 0
    · rw [yy,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,yy⟩) e n,mul_zero]
  have ng : valAt q G ≠ 0 := by
    unfold G
    rw [map_sub,map_mul (valAt q) (C a),ha.2.2 _ ((hy q).mp hq).1 ne.symm,mul_zero,
      sub_zero,map_mul]
    apply mul_ne_zero ((hy q).mp hq).2
    intro eq
    apply np
    refine ⟨T,dt,nt,?_⟩
    intro y yy ee
    by_cases e : y = q
    · subst y; exact eq
    exact zt y yy ee e
  let b := valAt q B / valAt q G
  have eq : B = C b * G := by
    refine sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)
    · refine (totalDegree_sub ..).trans (max_le hb.1 ?_)
      exact (totalDegree_mul ..).trans (by simpa using gd)
    intro y yx
    rw [map_sub,map_mul,show valAt y (C b) = b by simp [valAt]]
    by_cases yy : y = q
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ng).symm
    rw [hb.2.2 y yx yy,gz y yx yy,mul_zero,sub_self]
  rw [eq,jet_scalar]
  unfold G
  rw [jet_sub,jet_mul,jet_scalar,jf,fz,ja]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem sep_of_cover {Y : Finset Point} {n : ℕ} {p : Point} (hp : p ∈ Y)
    (L : Fin n → Equation) (cov : ∀ y ∈ Y, (∃ i, through (L i) y) ↔ y ≠ p) :
    Separates n Y p (∏ i, form (L i)) := by
  refine ⟨(totalDegree_finsetProd univ (fun i => form (L i))).trans ?_,?_,?_⟩
  · simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact ((cov p hp).mp ⟨i,(form_through ..).mp e⟩) rfl
  intro y hy ne
  obtain ⟨i,hi⟩ := (cov y hy).mpr ne
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
theorem simple_hits {X : Finset Point} {u : Equation} {p : Point}
    (g : proper u) (hu : (lineSet X u).card = 7) (hp : ¬ through u p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p)
    (nom : ∀ j, lineSet X (L j) ≠ lineSet X u) :
    (∀ j, ∃ y ∈ lineSet X u, through (L j) y) ∧
    ∀ z ∈ lineSet X u, ∃! j, through (L j) z := by
  let S := lineSet X u
  have sel (y : ↥S) : ∃ j, through (L j) y.val := by
    obtain ⟨hy,huy⟩ := mem_filter.mp y.property
    apply (cover y.val hy).mpr
    rintro he
    exact hp (he ▸ huy)
  choose f hf using sel
  have one (j : Fin 7) (x y : ↥S) (a : through (L j) x.val) (b : through (L j) y.val) :
      x = y := by
    have h1 : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
    have h2 : IsLine X S := ⟨_,g,rfl⟩
    have h := h1.overlap h2 (nom j)
    apply Subtype.ext
    exact card_le_one.mp h x.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x.property).1,a⟩,x.property⟩) y.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp y.property).1,b⟩,y.property⟩)
  have inj : Function.Injective f := by
    intro x y hxy
    exact one (f x) x y (hf x) (by rw [hxy];exact hf y)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa [S] using hu⟩).2
  constructor
  · intro j
    obtain ⟨x,rfl⟩ := sur j
    exact ⟨x.val,x.property,hf x⟩
  intro z hz
  let t : ↥S := ⟨z,hz⟩
  refine ⟨f t,hf t,?_⟩
  intro j hj
  obtain ⟨x,rfl⟩ := sur j
  exact congrArg f (one (f x) x t (hf x) hj)
theorem nonuser_omits_carriers {X : Finset Point} (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {p : Point} (hp : p ∈ offCarriers X Q)
    (hn : ¬ CanSep 4 (offCarriers X Q) p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p) :
    ∀ i j, lineSet X (L j) ≠ lineSet X (Q i) := by
  let used (i : Fin 3) := ∃ j, lineSet X (L j) = lineSet X (Q i)
  have force (i k : Fin 3) (d : Disjoint (lineSet X (Q i)) (lineSet X (Q k)))
      (hk : used k) : used i := by
    by_contra hu
    have hits := (simple_hits (properQ i) (rich i) ((mem_offCarriers.mp hp).2 i)
      good cover (not_exists.mp hu)).1
    obtain ⟨j,hj⟩ := hk
    obtain ⟨y,hy,ly⟩ := hits j
    apply disjoint_left.mp d hy
    rw [← hj]
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,ly⟩
  intro i j he
  have h1 : used 1 := by
    by_cases e : i = 1
    · subst i; exact ⟨j,he⟩
    exact force 1 i (missing i e).symm ⟨j,he⟩
  have allused (k : Fin 3) : used k := by
    by_cases e : k = 1
    · subst k; exact h1
    exact force k 1 (missing k e) h1
  obtain ⟨R,_,cov⟩ := remove_trace_factors inj good cover allused
  exact hn ⟨_,sep_of_cover hp R cov⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem nonuser_tangent {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (hz : z ∈ lineSet X (Q 0)) {p : Point}
    (hp : p ∈ offCarriers X Q) (np : ¬ CanSep 4 (offCarriers X Q) p) :
    ∃ (u : Equation) (R : Curve), proper u ∧ through u z ∧
      (∀ i, lineSet X u ≠ lineSet X (Q i)) ∧ valAt z R ≠ 0 ∧
        Separates 7 X p (form u * R) := by
  obtain ⟨hpX,hpQ⟩ := mem_offCarriers.mp hp
  obtain ⟨L,good,cov⟩ := h.2 p hpX
  have nom := nonuser_omits_carriers Q properQ rich inj missing hp np good cov
  have uniq := (simple_hits (properQ 0) (rich 0) (hpQ 0) good cov (nom 0)).2 z hz
  obtain ⟨i,hi,hu⟩ := uniq
  let R := ∏ j ∈ univ.erase i, form (L j)
  refine ⟨L i,R,good i,hi,fun k => nom k i,?_,?_⟩
  · unfold R
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj e
    exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
  unfold R
  rw [mul_prod_erase _ (fun j => form (L j)) (mem_univ i)]
  exact sep_of_cover hpX L cov
theorem off_three_card {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (h0 : z ∈ lineSet X (Q 0)) (h2 : z ∈ lineSet X (Q 2)) :
    (offCarriers X Q).card = 16 := by
  let A := lineSet X (Q 0)
  let B := lineSet X (Q 1)
  let D := lineSet X (Q 2)
  have U : univ.biUnion (fun i => lineSet X (Q i)) = (A ∪ D) ∪ B := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hy⟩
      fin_cases i
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
    rintro ((ha|hd)|hb)
    · exact ⟨0,ha⟩
    · exact ⟨2,hd⟩
    · exact ⟨1,hb⟩
  have sub : (A ∪ D) ∪ B ⊆ X := by
    rw [← U]
    intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hj).1
  have di : Disjoint (A ∪ D) B := disjoint_union_left.mpr
    ⟨missing 0 (by decide),missing 2 (by decide)⟩
  have ha : IsLine X A := ⟨_,properQ 0,rfl⟩
  have hd : IsLine X D := ⟨_,properQ 2,rfl⟩
  have i : (A ∩ D).card = 1 :=
    Nat.le_antisymm (ha.overlap hd (fun e => (by decide : (0:Fin 3) ≠ 2) (inj e)))
      (card_pos.mpr ⟨z,mem_inter.mpr ⟨h0,h2⟩⟩)
  have tot := card_union_add_card_inter A D
  have aq : A.card = 7 := rich 0
  have bq : B.card = 7 := rich 1
  have dq : D.card = 7 := rich 2
  unfold offCarriers
  rw [U,card_sdiff_of_subset sub,card_union_of_disjoint di,h.1]
  omega
theorem missing_transitive {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1))) :
    Disjoint (lineSet X (Q 0)) (lineSet X (Q 2)) := by
  apply disjoint_left.mpr
  intro z h0 h2
  let Y := offCarriers X Q
  let F := ∏ i, form (Q i)
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => form_ne_zero (properQ i))
  have df : F.totalDegree + 4 ≤ 7 := by
    have deg : F.totalDegree ≤ 3 := by
      refine (totalDegree_finsetProd univ (fun i => form (Q i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => form_degree (Q i)))
    omega
  have hy (y : Point) : y ∈ Y ↔ y ∈ X ∧ valAt y F ≠ 0 := by
    simp [Y,F,mem_offCarriers,map_prod,prod_ne_zero_iff,form_through]
  have hc : Y.card = (4+2)*(4+1)/2 + 1 :=
    off_three_card h Q properQ rich inj missing h0 h2
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := 4) (by omega)
  obtain ⟨u,R,g,hz,miss,nz,sep⟩ := nonuser_tangent h Q properQ rich inj missing h0 hp np
  have u0 := (form_through _ _).mpr hz
  have z0 := (form_through _ _).mpr (mem_filter.mp h0).2
  have z2 := (form_through _ _).mpr (mem_filter.mp h2).2
  have fz : valAt z F = 0 := by unfold F;rw [Fin.prod_univ_three,map_mul,map_mul,z0];ring
  have jf : jet u z F = 0 := by
    unfold F
    rw [Fin.prod_univ_three,jet_mul,jet_mul,map_mul,z0,z2]
    ring
  have ju : jet u z (form u * R) = 0 := by
    rw [jet_mul,jet_form,u0]
    ring
  have nup : valAt p (form u) ≠ 0 := by
    have hn := sep.2.1
    rw [map_mul] at hn
    exact left_ne_zero_of_mul hn
  have du : (form u).totalDegree = 1 := by
    have d := form_degree u
    by_contra ne
    have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply nup
    rw [e] at u0 ⊢
    simpa only [valAt,aeval_C] using u0
  have dv : form u ∣ F := by
    apply common_linear_factor h nf df hy hc du
    intro q hq nq
    by_cases eq : p = q
    · subst q; exact ⟨_,sep,dvd_mul_right ..⟩
    obtain ⟨v,S,_,vz,_,ns,sq⟩ := nonuser_tangent h Q properQ rich inj missing h0 hq nq
    have jv := nonuser_jet h nf df hy hc hp hq eq np nq sep sq fz jf ju
    rw [jet_mul,jet_form,(form_through _ _).mpr vz,zero_mul,add_zero] at jv
    have d := line_dvd_form g hz vz ((mul_eq_zero.mp jv).resolve_right ns)
    exact ⟨_,sq,dvd_mul_of_dvd_left d _⟩
  have uu : (lineSet X u).Nonempty := ⟨z,mem_filter.mpr ⟨(mem_filter.mp h0).1,hz⟩⟩
  obtain ⟨i,e⟩ := trace_factor uu (mt (form_through ..).mpr nup)
    (mem_offCarriers.mp hp).2 dv
  exact miss i e.symm
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
def SevenTrace (X A : Finset Point) : Prop := IsLine X A ∧ A.card = 7
def MissEq (A B : Finset Point) : Prop := A = B ∨ Disjoint A B
theorem MissEq.trans_gc7 {X A B D : Finset Point} (h : IsGC 7 X)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hd : SevenTrace X D)
    (ea : MissEq A B) (ed : MissEq B D) : MissEq A D := by
  by_cases ab : A = B
  · subst B; exact ed
  by_cases bd : B = D
  · subst D; exact ea
  by_cases ad : A = D
  · exact Or.inl ad
  have dab := ea.resolve_left ab
  have dbd := ed.resolve_left bd
  obtain ⟨⟨a,ga,ta⟩,ca⟩ := ha
  obtain ⟨⟨b,gb,tb⟩,cb⟩ := hb
  obtain ⟨⟨d,gd,td⟩,cd⟩ := hd
  let Q : Fin 3 → Equation := ![a,b,d]
  have qa : lineSet X (Q 0) = A := ta.symm
  have qb : lineSet X (Q 1) = B := tb.symm
  have qd : lineSet X (Q 2) = D := td.symm
  have g (i : Fin 3) : proper (Q i) := by fin_cases i <;> assumption
  have seven (i : Fin 3) : (lineSet X (Q i)).card = 7 := by
    fin_cases i
    · exact (congrArg Finset.card qa).trans ca
    · exact (congrArg Finset.card qb).trans cb
    · exact (congrArg Finset.card qd).trans cd
  have inj : Function.Injective fun i => lineSet X (Q i) := by
    intro i j e
    change lineSet X (Q i) = lineSet X (Q j) at e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ab (qa.symm.trans (e.trans qb)))
      | exact False.elim (ab (qa.symm.trans (e.symm.trans qb)))
      | exact False.elim (bd (qb.symm.trans (e.trans qd)))
      | exact False.elim (bd (qb.symm.trans (e.symm.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.symm.trans qd)))
  have missing (i : Fin 3) (ne : i ≠ 1) :
      Disjoint (lineSet X (Q i)) (lineSet X (Q 1)) := by
    rw [qb]
    fin_cases i
    · exact qa.symm ▸ dab
    · exact (ne rfl).elim
    · exact qd.symm ▸ dbd.symm
  have m := missing_transitive h Q g seven inj missing
  rw [qa,qd] at m
  exact Or.inr m
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
abbrev Nodes := Finset Point
abbrev Fam := Finset Nodes
def holes (X : Nodes) (R : Fam) := X \ R.biUnion id
def core (X : Nodes) (G : Finset Fam) := X \ G.biUnion (holes X)
def bad (X A : Nodes) := (X \ A).filter fun p => ¬ CanSep 6 (X \ A) p
structure Data7 (X : Nodes) (G : Finset Fam) : Prop where
  gc : IsGC 7 X
  cap : ∀ l, IsLine X l → l.card ≤ 7
  apart : ∀ a b c, IsLine X a → IsLine X b → IsLine X c → a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c
  four : G.card = 4
  fam : ∀ R ∈ G, (∀ l ∈ R, IsLine X l) ∧ R.card=5 ∧ (R.biUnion id).card=30
  priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card
  sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (holes X R) (holes X Q)
  small : ∀ R ∈ G, IsGC 2 (holes X R)
  twelve : (core X G).card=12
  budget : ∀ l, IsLine X l → (l ∩ core X G).card + (G.filter fun R => l ∉ R).card * (l.card-5) ≤ l.card
  total : ∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 31
end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

-- Each addition meeting an earlier line loses at least one node.
private lemma family_loss {S : Fam} {a b : Nodes} (ha : a ∈ S) (hb : b ∈ S)
    (ab : a ≠ b) (meet : ¬ Disjoint a b) :
    (S.biUnion id).card < b.card + ((S.erase b).biUnion id).card := by
  have sub : a ⊆ (S.erase b).biUnion id := by
    intro x hx
    exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨ab, ha⟩, hx⟩
  have eq : S.biUnion id = b ∪ (S.erase b).biUnion id := by
    conv => lhs; rw [← insert_erase hb, biUnion_insert]
    rfl
  rw [eq]
  apply lt_of_le_of_ne (card_union_le _ _)
  intro same
  exact meet ((card_union_eq_card_add_card.mp same).symm.mono_left sub)

theorem family_bound {X : Nodes} {G : Finset Fam} (D : Data7 X G) {R : Fam} (hr : R ∈ G) :
    (R.filter fun l => l.card = 7).card ≤ 2 := by
  obtain ⟨lines, _, full⟩ := D.fam R hr
  have budget := D.total R hr
  -- Two overlaps sharing a line would consume more than the one available loss.
  have isolated {a b c : Nodes} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (meet : ¬ Disjoint a b) : Disjoint a c := by
    by_contra both
    have cb : c ∈ R.erase b := mem_erase.mpr ⟨bc.symm, hc⟩
    have first := family_loss ha hb ab meet
    have second := family_loss (mem_erase.mpr ⟨ab, ha⟩) cb ac both
    have bound : (((R.erase b).erase c).biUnion id).card ≤
        ∑ l ∈ (R.erase b).erase c, l.card := card_biUnion_le
    have one := sum_erase_add R (fun l => l.card) hb
    have two := sum_erase_add (R.erase b) (fun l => l.card) cb
    omega
  have separate {a b c : Nodes} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ca : a.card = 7) (cb : b.card = 7) (cc : c.card = 7)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Disjoint a b := by
    by_contra meet
    have left := isolated ha hb hc ab ac bc meet
    have right := isolated hb ha hc ab.symm bc ac (fun h => meet h.symm)
    exact meet ((MissEq.trans_gc7 D.gc ⟨lines a ha, ca⟩ ⟨lines c hc, cc⟩ ⟨lines b hb, cb⟩
      (Or.inr left) (Or.inr right.symm)).resolve_left ab)
  by_contra! many
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp many
  obtain ⟨ra, ca⟩ := mem_filter.mp ha
  obtain ⟨rb, cb⟩ := mem_filter.mp hb
  obtain ⟨rc, cc⟩ := mem_filter.mp hc
  exact D.apart a b c (lines a ra) (lines b rb) (lines c rc) ca cb cc
    (separate ra rb rc ca cb cc ab ac bc)
    (separate ra rc rb ca cc cb ac ab bc.symm)
    (separate rb rc ra cb cc ca bc ab.symm ac.symm)

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

-- Two members through the same node cannot account for two different hits.
theorem different_owners {X A B C : Nodes} {G : Finset Fam} (D : Data7 X G) {R : Fam}
    (hr : R ∈ G) (ar : A ∈ R) (br : B ∈ R) (ab : A ≠ B) (hc : SevenTrace X C)
    (cr : C ∉ R) {y : Point} (ya : y ∈ A) (yb : y ∈ B) (yc : y ∈ C)
    (two : (C ∩ holes X R).card = 2) : False := by
  obtain ⟨lines, size, _⟩ := D.fam R hr
  have cap (l : Nodes) (hl : l ∈ R) : (C ∩ l).card ≤ 1 :=
    hc.1.overlap (lines l hl) (fun e => cr (e.symm ▸ hl))
  have sub : C ⊆ X := by
    obtain ⟨u, _, e⟩ := hc.1
    rw [e]
    exact filter_subset _ _
  let U := (R.erase B).biUnion fun l => C ∩ l
  have bound : U.card ≤ 4 := by
    calc
      U.card ≤ ∑ l ∈ R.erase B, (C ∩ l).card := card_biUnion_le
      _ ≤ ∑ _l ∈ R.erase B, 1 :=
        sum_le_sum fun l hl => cap l (mem_erase.mp hl).2
      _ = 4 := by simp [card_erase_of_mem br, size]
  have cov : C ⊆ (C ∩ holes X R) ∪ U := by
    intro x hx
    by_cases hit : x ∈ R.biUnion id
    · apply mem_union_right
      obtain ⟨l, hl, xl⟩ := mem_biUnion.mp hit
      by_cases e : l = B
      · subst l
        have eq : x = y :=
          card_le_one.mp (cap B br) x (mem_inter.mpr ⟨hx, xl⟩) y (mem_inter.mpr ⟨yc, yb⟩)
        exact mem_biUnion.mpr ⟨A, mem_erase.mpr ⟨ab, ar⟩, mem_inter.mpr ⟨hx, eq.symm ▸ ya⟩⟩
      · exact mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨e, hl⟩, mem_inter.mpr ⟨hx, xl⟩⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨sub hx, hit⟩⟩)
  have le := (card_le_card cov).trans (card_union_le _ _)
  rw [hc.2, two] at le
  omega

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

private theorem holes_on_trace {X A : Nodes} {G : Finset Fam} (D : Data7 X G)
    (ha : SevenTrace X A) {R : Fam} (hr : R ∈ G) (ar : A ∈ R)
    {y : Point} (hy : y ∈ core X G) (ya : y ∈ A) :
    (A ∩ core X G).card = 1 ∧ ∀ Q ∈ G.erase R, (A ∩ holes X Q).card = 2 := by
  let E := G.erase R
  let F := fun Q => A ∩ holes X Q
  have ec : E.card = 3 := by simp [E, card_erase_of_mem hr, D.four]
  have sub : A ⊆ X := by
    obtain ⟨v, _, h⟩ := ha.1
    rw [h]
    exact filter_subset _ _
  -- Five distinct traces in another family meet A in at most five points.
  have low (Q : Fam) (hq : Q ∈ E) : 2 ≤ (F Q).card := by
    obtain ⟨ne, qg⟩ := mem_erase.mp hq
    have na : A ∉ Q := disjoint_left.mp (D.sep R hr Q qg ne.symm).1 ar
    obtain ⟨lines, size, _⟩ := D.fam Q qg
    have hits : (A ∩ Q.biUnion id).card ≤ 5 := by
      rw [inter_biUnion]
      refine (card_biUnion_le_card_mul Q (fun b => A ∩ b) 1 ?_).trans (by simp [size])
      intro b hb
      exact ha.1.overlap (lines b hb) (fun e => na (e.symm ▸ hb))
    have eq : F Q = A \ Q.biUnion id := by
      ext z
      simp only [F, holes, mem_inter, mem_sdiff]
      exact and_congr_right fun za => and_iff_right (sub za)
    rw [eq]
    have count := card_sdiff_add_card_inter A (Q.biUnion id)
    rw [ha.2] at count
    omega
  -- The three sets of holes and the core are disjoint inside A.
  have pair : (E : Set Fam).PairwiseDisjoint F := by
    intro Q hq P hp ne
    exact Disjoint.mono inter_subset_right inter_subset_right
      (D.sep Q (mem_erase.mp hq).2 P (mem_erase.mp hp).2 ne).2
  have disj : Disjoint (A ∩ core X G) (E.biUnion F) := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨Q, hq, zq⟩ := mem_biUnion.mp he
    exact (mem_sdiff.mp (mem_inter.mp hz).2).2
      (mem_biUnion.mpr ⟨Q, (mem_erase.mp hq).2, (mem_inter.mp zq).2⟩)
  have total : (A ∩ core X G).card + (∑ Q ∈ E, (F Q).card) ≤ 7 := by
    rw [← card_biUnion pair, ← card_union_of_disjoint disj, ← ha.2]
    apply card_le_card
    refine union_subset inter_subset_left ?_
    intro z hz
    obtain ⟨Q, _, zq⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp zq).1
  have pos : 0 < (A ∩ core X G).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨ya, hy⟩⟩
  have six : (∑ _ ∈ E, (2 : ℕ)) = 6 := by simp [ec]
  have minsum : (∑ _ ∈ E, (2 : ℕ)) ≤ ∑ Q ∈ E, (F Q).card := sum_le_sum low
  refine ⟨by omega, ?_⟩
  intro Q hq
  change (F Q).card = 2
  by_contra ne
  have strict : (∑ _ ∈ E, (2 : ℕ)) < ∑ P ∈ E, (F P).card :=
    sum_lt_sum low ⟨Q, hq, lt_of_le_of_ne (low Q hq) (Ne.symm ne)⟩
  omega

theorem two_holes {X A : Nodes} {G : Finset Fam} (D : Data7 X G) (ha : SevenTrace X A)
    {R : Fam} (hr : R ∈ G) (ar : A ∈ R) {y : Point} (hy : y ∈ core X G)
    (ya : y ∈ A) {Q : Fam} (hq : Q ∈ G) (ne : R ≠ Q) :
    (A ∩ holes X Q).card = 2 :=
  (holes_on_trace D ha hr ar hy ya).2 Q (mem_erase.mpr ⟨ne.symm, hq⟩)

theorem one_core {X A : Nodes} {G : Finset Fam} (D : Data7 X G) (ha : SevenTrace X A)
    {R : Fam} (hr : R ∈ G) (ar : A ∈ R) {y : Point} (hy : y ∈ core X G)
    (ya : y ∈ A) : (A ∩ core X G).card = 1 :=
  (holes_on_trace D ha hr ar hy ya).1

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

theorem few_nodes {X A B C : Nodes} {G : Finset Fam} (D : Data7 X G)
    {R : Fam} (hr : R ∈ G) (ar : A ∈ R)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hc : SevenTrace X C)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    {y : Point} (hy : y ∈ core X G) (ya : y ∈ A) (yb : y ∈ B) (yc : y ∈ C)
    (oa : (A ∩ core X G).card = 1) (ob : (B ∩ core X G).card = 1)
    (oc : (C ∩ core X G).card = 1)
    (tb : (B ∩ holes X R).card = 2) (tc : (C ∩ holes X R).card = 2)
    (cov : bad X A ⊆ (R.erase A).biUnion id) :
    (bad X A \ (core X G ∪ B ∪ C)).card ≤ 4 := by
  let U := R.biUnion id
  let K := core X G
  have ku : K ⊆ U := by
    intro p hp
    obtain ⟨px,away⟩ := mem_sdiff.mp hp
    by_contra outside
    exact away (mem_biUnion.mpr ⟨R, hr, mem_sdiff.mpr ⟨px,outside⟩⟩)
  have size : (U \ K).card = 18 := by
    rw [card_sdiff_of_subset ku, (D.fam R hr).2.2, D.twelve]
  let W (l : Nodes) := (l \ K) ∩ U
  have countA : (W A).card = 6 := by
    have sub : A \ K ⊆ U := fun _ h => mem_biUnion.mpr ⟨A,ar,(mem_sdiff.mp h).1⟩
    have eq := card_sdiff_add_card_inter A (core X G)
    rw [oa,ha.2] at eq
    unfold W
    rw [inter_eq_left.mpr sub]
    unfold K
    omega
  have count (l : Nodes) (line : SevenTrace X l) (o : (l ∩ core X G).card = 1)
      (t : (l ∩ holes X R).card = 2) : 4 ≤ (W l).card := by
    have sub : (l \ K) \ U ⊆ l ∩ holes X R := by
      intro p hp
      obtain ⟨pl,pu⟩ := mem_sdiff.mp hp
      have h := (mem_sdiff.mp pl).1
      obtain ⟨u,_,e⟩ := line.1
      refine mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨?_,pu⟩⟩
      rw [e] at h
      exact (mem_filter.mp h).1
    have loss := (card_le_card sub).trans t.le
    have left := card_sdiff_add_card_inter l K
    rw [line.2,o] at left
    have right := card_sdiff_add_card_inter (l \ K) U
    unfold W
    omega
  have separate {l m : Nodes} (ll : SevenTrace X l) (lm : SevenTrace X m)
      (ne : l ≠ m) (yl : y ∈ l) (ym : y ∈ m) : Disjoint (W l) (W m) := by
    apply disjoint_left.mpr
    intro p pl pm
    obtain ⟨inl,out⟩ := mem_sdiff.mp (mem_inter.mp pl).1
    have inm := (mem_sdiff.mp (mem_inter.mp pm).1).1
    have eq := card_le_one.mp (ll.1.overlap lm.1 ne) p (mem_inter.mpr ⟨inl,inm⟩)
      y (mem_inter.mpr ⟨yl,ym⟩)
    exact out (eq.symm ▸ hy)
  have used : 14 ≤ (W A ∪ W B ∪ W C).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨separate ha hc ac ya yc, separate hb hc bc yb yc⟩),
      card_union_of_disjoint (separate ha hb ab ya yb), countA]
    have b := count B hb ob tb
    have c := count C hc oc tc
    omega
  have inside (l : Nodes) : W l ⊆ U \ K := by
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_inter.mp hp).2,(mem_sdiff.mp (mem_inter.mp hp).1).2⟩
  have sub : W A ∪ W B ∪ W C ⊆ U \ K :=
    union_subset (union_subset (inside A) (inside B)) (inside C)
  have rest : bad X A \ (core X G ∪ B ∪ C) ⊆ (U \ K) \ (W A ∪ W B ∪ W C) := by
    intro p hp
    obtain ⟨pb,out⟩ := mem_sdiff.mp hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (cov pb)
    have pu : p ∈ U := mem_biUnion.mpr ⟨l,(mem_erase.mp hl).2,pl⟩
    have pa := (mem_sdiff.mp (mem_filter.mp pb).1).2
    simp only [mem_union, not_or] at out
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pu,out.1.1⟩, ?_⟩
    simp only [W,mem_union,mem_inter,mem_sdiff]
    tauto
  refine (card_le_card rest).trans ?_
  rw [card_sdiff_of_subset sub,size]
  omega

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

-- At a hole, multiply the quadratic separator by the other four carriers.
theorem bad_cover {X A : Nodes} {G : Finset Fam} (D : Data7 X G)
    {R : Fam} (hr : R ∈ G) (ar : A ∈ R) :
    bad X A ⊆ (R.erase A).biUnion id := by
  obtain ⟨lines, count, _⟩ := D.fam R hr
  let u : Nodes → Equation := fun l => if h : IsLine X l then h.choose else (0, 0, 0)
  have equation (l : Nodes) (hl : l ∈ R) : l = lineSet X (u l) := by
    have g := lines l hl
    simp only [u, dif_pos g]
    exact g.choose_spec.2
  let F := ∏ l ∈ R.erase A, form (u l)
  have deg : F.totalDegree ≤ 4 := by
    apply (MvPolynomial.totalDegree_finsetProd (R.erase A) (fun l => form (u l))).trans
    apply (sum_le_sum (s := R.erase A) (fun l _ => form_degree (u l))).trans
    simp [card_erase_of_mem ar, count]
  have van (p : Point) (hp : p ∈ X) : valAt p F = 0 ↔ p ∈ (R.erase A).biUnion id := by
    unfold F
    rw [map_prod, prod_eq_zero_iff, mem_biUnion]
    constructor
    · rintro ⟨l, hl, z⟩
      refine ⟨l, hl, ?_⟩
      change p ∈ l
      rw [equation l (mem_erase.mp hl).2]
      exact mem_filter.mpr ⟨hp, (form_through _ _).mp z⟩
    · rintro ⟨l, hl, pl⟩
      change p ∈ l at pl
      rw [equation l (mem_erase.mp hl).2] at pl
      exact ⟨l, hl, (form_through _ _).mpr (mem_filter.mp pl).2⟩
  have hole (p : Point) (hp : p ∈ X \ A) (outside : p ∉ (R.erase A).biUnion id) :
      p ∈ holes X R := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, ?_⟩
    intro h
    obtain ⟨l, hl, pl⟩ := mem_biUnion.mp h
    by_cases la : l = A
    · subst l
      exact (mem_sdiff.mp hp).2 pl
    · exact outside (mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨la, hl⟩, pl⟩)
  intro p hp
  obtain ⟨px, no⟩ := mem_filter.mp hp
  by_contra out
  have ph := hole p px out
  obtain ⟨L, _, cov⟩ := (D.small R hr).2 p ph
  obtain ⟨d, non, z⟩ := sep_of_cover ph L cov
  apply no
  refine ⟨F * ∏ i, form (L i), (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add deg d),
    ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (mt (van p (mem_sdiff.mp px).1).mp out) non
  · intro y hy yp
    rw [map_mul]
    by_cases inside : y ∈ (R.erase A).biUnion id
    · exact mul_eq_zero_of_left ((van y (mem_sdiff.mp hy).1).mpr inside) _
    · exact mul_eq_zero_of_right _ (z y (hole y hy inside) yp)

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

theorem private_lower {X A : Nodes} {T : Fam} (hl : ∀ l ∈ T, IsLine X l)
    (cov : bad X A ⊆ T.biUnion id) {l : Nodes} (h : l ∈ T)
    (ne : ¬ bad X A ⊆ (T.erase l).biUnion id) :
    9 ≤ ((bad X A ∩ l) \ (T.erase l).biUnion id).card + T.card := by
  let D := (bad X A ∩ l) \ (T.erase l).biUnion id
  have region (y : Point) (hy : y ∈ bad X A) (out : y ∉ (T.erase l).biUnion id) :
      y ∈ D := by
    obtain ⟨r, hr, yr⟩ := mem_biUnion.mp (cov hy)
    have eq : r = l := by
      by_contra diff
      exact out (mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨diff, hr⟩, yr⟩)
    subst r
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy, yr⟩, out⟩
  obtain ⟨x, hx, out⟩ := Finset.not_subset.mp ne
  have dx := region x hx out
  obtain ⟨xm, xn⟩ := mem_filter.mp hx
  -- One linear factor per remaining line and per other private point.
  let U : Fam := T.erase l ∪ (D.erase x).image (fun y => {y})
  have factors (r : Nodes) (hr : r ∈ U) :
      ∃ f : Curve, f.totalDegree ≤ 1 ∧ valAt x f ≠ 0 ∧ ∀ y ∈ r, valAt y f = 0 := by
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨u, _, er⟩ := hl r (mem_erase.mp hr).2
      refine ⟨form u, form_degree u, ?_, ?_⟩
      · intro e
        apply out
        refine mem_biUnion.mpr ⟨r, hr, ?_⟩
        rw [id_eq, er]
        exact mem_filter.mpr ⟨(mem_sdiff.mp xm).1, (form_through _ _).mp e⟩
      · intro y hy
        rw [er] at hy
        exact (form_through _ _).mpr (mem_filter.mp hy).2
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
      obtain ⟨f, df, zy, nx⟩ := line_separates_two (mem_erase.mp hy).1
      exact ⟨f, df, nx, by simpa using zy⟩
  choose! f hf using factors
  let F := ∏ r ∈ U, f r
  have nx : valAt x F ≠ 0 := by
    unfold F
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun r hr => (hf r hr).2.1
  change 9 ≤ D.card + T.card
  by_contra! small
  have df : F.totalDegree ≤ 6 := by
    have bound : U.card ≤ (T.erase l).card + (D.erase x).card :=
      (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
    rw [card_erase_of_mem h, card_erase_of_mem dx] at bound
    have posT := card_pos.mpr ⟨l, h⟩
    have posD := card_pos.mpr ⟨x, dx⟩
    have deg : F.totalDegree ≤ U.card := by
      refine (MvPolynomial.totalDegree_finsetProd U f).trans ?_
      simpa using sum_le_sum (s := U) (fun r hr => (hf r hr).1)
    omega
  obtain ⟨y, ym, yx, yn, ny⟩ := second_nonuser xm xn df nx
  have covered : y ∈ U.biUnion id := by
    by_cases yr : y ∈ (T.erase l).biUnion id
    · obtain ⟨r, hr, hy⟩ := mem_biUnion.mp yr
      exact mem_biUnion.mpr ⟨r, mem_union_left _ hr, hy⟩
    · have dy := region y (mem_filter.mpr ⟨ym, yn⟩) yr
      exact mem_biUnion.mpr ⟨{y}, mem_union_right _
        (mem_image_of_mem _ (mem_erase.mpr ⟨yx, dy⟩)), mem_singleton_self _⟩
  obtain ⟨r, hr, hy⟩ := mem_biUnion.mp covered
  apply ny
  unfold F
  rw [map_prod]
  exact prod_eq_zero hr ((hf r hr).2.2 y hy)

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

theorem min_three {X A : Nodes} {G : Finset Fam} (D : Data7 X G) (ha : SevenTrace X A)
    {T : Fam} (nt : T.Nonempty) (hl : ∀ l ∈ T, IsLine X l ∧ l ≠ A)
    (hp : ∀ l ∈ T, 9 ≤ ((bad X A ∩ l) \ (T.erase l).biUnion id).card + T.card) :
    3 ≤ T.card := by
  by_contra small
  -- At most two traces force all seven points of each trace to be private.
  have full (l : Nodes) (h : l ∈ T) :
      T.card = 2 ∧ l.card = 7 ∧ Disjoint A l ∧ Disjoint l ((T.erase l).biUnion id) := by
    let P := (bad X A ∩ l) \ (T.erase l).biUnion id
    have sub : P ⊆ l := fun _ hx => (mem_inter.mp (mem_sdiff.mp hx).1).2
    have lo : 9 ≤ P.card + T.card := hp l h
    have le := card_le_card sub
    have cap := D.cap l (hl l h).1
    have eq : P = l := eq_of_subset_of_card_le sub (by omega)
    refine ⟨by omega, by omega, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
    · intro x xa xl
      have xp : x ∈ P := by rwa [eq]
      have xb := (mem_inter.mp (mem_sdiff.mp xp).1).1
      exact (mem_sdiff.mp (mem_filter.mp xb).1).2 xa
    · intro x xl
      have xp : x ∈ P := by rwa [eq]
      exact (mem_sdiff.mp xp).2
  obtain ⟨u, hu⟩ := nt
  have two := (full u hu).1
  obtain ⟨l, h, r, k, ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨_, cl, al, off⟩ := full l h
  obtain ⟨_, cr, ar, _⟩ := full r k
  apply D.apart A l r ha.1 (hl l h).1 (hl r k).1 ha.2 cl cr al ar
  refine disjoint_left.mpr fun x xl xr => disjoint_left.mp off xl ?_
  exact mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨ne.symm, k⟩, xr⟩

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

theorem support_bound {X A B C Z : Nodes} {T : Fam}
    (hT : 3 ≤ T.card ∧ T.card ≤ 4)
    (hl : ∀ l ∈ T, IsLine X l ∧ l ≠ B ∧ l ≠ C)
    (hb : IsLine X B) (hc : IsLine X C)
    (hp : ∀ l ∈ T, 9 ≤ ((bad X A ∩ l) \ (T.erase l).biUnion id).card + T.card)
    (few : (bad X A \ (Z ∪ B ∪ C)).card ≤ 4) :
    8 ≤ (bad X A ∩ Z).card := by
  let P (l : Nodes) := (bad X A ∩ l) \ (T.erase l).biUnion id
  let R (l : Nodes) := P l \ (B ∪ C)
  have size (l : Nodes) (h : l ∈ T) : 7 - T.card ≤ (R l).card := by
    obtain ⟨line, nb, nc⟩ := hl l h
    have loss : (P l ∩ (B ∪ C)).card ≤ 2 := by
      refine (card_le_card (t := (l ∩ B) ∪ (l ∩ C)) ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add (line.overlap hb nb) (line.overlap hc nc)))
      intro p hmem
      obtain ⟨hp', hc'⟩ := mem_inter.mp hmem
      have hpl := (mem_inter.mp (mem_sdiff.mp hp').1).2
      exact mem_union.mpr ((mem_union.mp hc').imp (fun b => mem_inter.mpr ⟨hpl,b⟩)
        (fun c => mem_inter.mpr ⟨hpl,c⟩))
    have count : 9 ≤ (P l).card + T.card := hp l h
    have split := card_sdiff_add_card_inter (P l) (B ∪ C)
    unfold R
    omega
  have dis : (T : Set Nodes).PairwiseDisjoint R := by
    intro l _ m hm ne
    apply disjoint_left.mpr
    intro p hpl hpm
    have pm := (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hpm).1).1).2
    exact (mem_sdiff.mp (mem_sdiff.mp hpl).1).2
      (mem_biUnion.mpr ⟨m, mem_erase.mpr ⟨ne.symm,hm⟩, pm⟩)
  have many : 12 ≤ (T.biUnion R).card := by
    rw [card_biUnion dis]
    refine le_trans ?_ (sum_le_sum size)
    rw [sum_const, smul_eq_mul]
    rcases (show T.card = 3 ∨ T.card = 4 by omega) with h | h <;> rw [h]
  have sub : T.biUnion R ⊆ (bad X A ∩ Z) ∪ (bad X A \ (Z ∪ B ∪ C)) := by
    intro p h
    obtain ⟨l, _, hr⟩ := mem_biUnion.mp h
    obtain ⟨hp', out⟩ := mem_sdiff.mp hr
    have hbad := (mem_inter.mp (mem_sdiff.mp hp').1).1
    by_cases hz : p ∈ Z
    · exact mem_union_left _ (mem_inter.mpr ⟨hbad,hz⟩)
    apply mem_union_right
    exact mem_sdiff.mpr ⟨hbad, by simp only [mem_union] at out ⊢; tauto⟩
  have bound := many.trans ((card_le_card sub).trans (card_union_le _ _))
  omega

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

-- A cover after deletion of one of seven factors gives a separator of degree six.
private theorem center_erase {Y : Nodes} {x : Point} (hx : x ∈ Y)
    (L : Fin 7 → Equation) (j : Fin 7)
    (cov : ∀ q ∈ Y, (∃ i, i ≠ j ∧ through (L i) q) ↔ q ≠ x) : CanSep 6 Y x := by
  let U := (univ : Finset (Fin 7)).erase j
  have hU : U.card = 6 := by simp [U]
  let e := (Finset.equivFinOfCardEq hU).symm
  refine ⟨_,sep_of_cover hx (fun i : Fin 6 => L (e i)) ?_⟩
  intro q hq
  rw [← cov q hq]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,(mem_erase.mp (e i).property).1,hi⟩
  · rintro ⟨i,hne,hi⟩
    obtain ⟨k,hk⟩ := e.surjective ⟨i,mem_erase.mpr ⟨hne,mem_univ _⟩⟩
    exact ⟨k,by rw [hk]; exact hi⟩

theorem center_sep {X A B C : Nodes} {G : Finset Fam} (D : Data7 X G)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hc : SevenTrace X C)
    {y : Point} (ya : y ∈ A) (yb : y ∈ B) (yc : y ∈ C)
    {p : Point} (pa : p ∈ bad X A) (pb : p ∈ bad X B) (pc : p ∈ bad X C) :
    CanSep 6 (A ∪ B ∪ C) y := by
  have hp := mem_sdiff.mp (mem_filter.mp pa).1
  obtain ⟨L,good,cover⟩ := D.gc.2 p hp.1
  -- A factor equal to a forbidden trace would separate p off that trace.
  have avoids {R : Nodes} (pr : p ∈ bad X R) (j : Fin 7) : lineSet X (L j) ≠ R := by
    intro he
    apply (mem_filter.mp pr).2
    apply center_erase (mem_filter.mp pr).1 L j
    intro q hq
    obtain ⟨qx,qr⟩ := mem_sdiff.mp hq
    constructor
    · rintro ⟨i,_,hi⟩
      exact (cover q qx).mp ⟨i,hi⟩
    intro hne
    obtain ⟨i,hi⟩ := (cover q qx).mpr hne
    refine ⟨i,?_,hi⟩
    rintro rfl
    apply qr
    rw [← he]
    exact mem_filter.mpr ⟨qx,hi⟩
  obtain ⟨⟨u,hu,eq⟩,size⟩ := ha
  have hy : y ∈ lineSet X u := eq ▸ ya
  have hyX := (mem_filter.mp hy).1
  have off : ¬through u p := fun h => hp.2 (eq.symm ▸ mem_filter.mpr ⟨hp.1,h⟩)
  have hit := simple_hits hu (eq ▸ size) off good cover
    (fun j he => avoids pa j (he.trans eq.symm))
  obtain ⟨j,hj,unique⟩ := hit.2 y hy
  -- The removed factor meets each trace only at the common center.
  have remaining {R : Nodes} (hr : SevenTrace X R) (yr : y ∈ R) (pr : p ∈ bad X R)
      {q : Point} (qr : q ∈ R) (hne : q ≠ y) : ∃ i, i ≠ j ∧ through (L i) q := by
    have qx : q ∈ X := by
      obtain ⟨v,_,hv⟩ := hr.1
      rw [hv] at qr
      exact (mem_filter.mp qr).1
    have qp : q ≠ p := fun h => (mem_sdiff.mp (mem_filter.mp pr).1).2 (h ▸ qr)
    obtain ⟨i,hi⟩ := (cover q qx).mpr qp
    refine ⟨i,?_,hi⟩
    intro hij
    subst i
    have hl : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
    exact hne (card_le_one.mp (hl.overlap hr.1 (avoids pr j)) q
      (mem_inter.mpr ⟨mem_filter.mpr ⟨qx,hi⟩,qr⟩) y
      (mem_inter.mpr ⟨mem_filter.mpr ⟨hyX,hj⟩,yr⟩))
  apply center_erase (mem_union.mpr (.inr yc)) L j
  intro q hq
  constructor
  · rintro ⟨i,hne,hi⟩ rfl
    exact hne (unique i hi)
  intro hne
  rcases mem_union.mp hq with hab | h
  · rcases mem_union.mp hab with h | h
    · exact remaining ⟨⟨u,hu,eq⟩,size⟩ ya pa h hne
    · exact remaining hb yb pb h hne
  · exact remaining hc yc pc h hne

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

theorem residual_product {X : Nodes} {F : Fam} {x : Point}
    (lines : ∀ l ∈ F, IsLine X l) (hx : x ∈ X) (nx : x ∉ F.biUnion id) :
    ∃ P : Curve, P.totalDegree ≤ F.card ∧ valAt x P ≠ 0 ∧
      ∀ p ∈ F.biUnion id, valAt p P = 0 := by
  have sel (l : ↥F) : ∃ u : Equation, l.val = lineSet X u := by
    obtain ⟨u, _, hu⟩ := lines l.val l.property
    exact ⟨u, hu⟩
  choose u hu using sel
  refine ⟨∏ l : ↥F, form (u l), ?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd univ (fun l => form (u l))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset ↥F)) (fun l _ => form_degree (u l)))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro l _ he
    apply nx
    refine mem_biUnion.mpr ⟨l.val, l.property, ?_⟩
    change x ∈ l.val
    rw [hu l]
    exact mem_filter.mpr ⟨hx, (form_through ..).mp he⟩
  · intro p hp
    obtain ⟨l, hl, hpl⟩ := mem_biUnion.mp hp
    have ht : p ∈ lineSet X (u ⟨l, hl⟩) := by
      rw [← hu]
      exact hpl
    rw [map_prod]
    exact prod_eq_zero (mem_univ (⟨l, hl⟩ : ↥F)) ((form_through ..).mpr (mem_filter.mp ht).2)

theorem residual_sep {X A B C : Nodes} {G : Finset Fam} (D : Data7 X G)
    {W : Fam} (hw : W ∈ G) (aw : A ∉ W) (bw : B ∉ W) (cw : C ∉ W)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hc : SevenTrace X C)
    {y : Point} (hy : y ∈ core X G) (ya : y ∈ A) (yb : y ∈ B) (yc : y ∈ C)
    {x : Point} (hx : x ∈ holes X W) (sy : CanSep 6 (A ∪ B ∪ C) y) :
    CanSep 6 (A ∪ B ∪ C) x := by
  let T : Fam := {A, B, C}
  have unionT : T.biUnion id = A ∪ B ∪ C := by simp [T, union_assoc]
  have traces (t : Nodes) (ht : t ∈ T) : IsLine X t ∧ t ∉ W ∧ y ∈ t := by
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨ha.1, aw, ya⟩
    · exact ⟨hb.1, bw, yb⟩
    · exact ⟨hc.1, cw, yc⟩
  obtain ⟨hxX, nx⟩ := mem_sdiff.mp hx
  by_cases hxT : x ∈ A ∪ B ∪ C
  case neg =>
    obtain ⟨P, dp, xp, zp⟩ := residual_product (F := T) (fun t ht => (traces t ht).1)
      hxX (by rw [unionT]; exact hxT)
    have small : T.card ≤ 6 := by
      have h1 := card_insert_le A ({B, C} : Fam)
      have h2 := card_insert_le B ({C} : Fam)
      rw [card_singleton] at h2
      unfold T
      omega
    rw [unionT] at zp
    exact ⟨P, dp.trans small, xp, fun p hp _ => zp p hp⟩
  have hcov : y ∈ W.biUnion id := by
    by_contra hn
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨W, hw, mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hn⟩⟩)
  obtain ⟨l, hl, hyl⟩ := mem_biUnion.mp hcov
  obtain ⟨lines, size, _⟩ := D.fam W hw
  have nx' : x ∉ (W.erase l).biUnion id := by
    intro h
    obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp h
    exact nx (mem_biUnion.mpr ⟨t, (mem_erase.mp ht).2, hxt⟩)
  obtain ⟨P, dp, xp, zp⟩ := residual_product (fun t ht => lines t (mem_erase.mp ht).2) hxX nx'
  obtain ⟨L, _, cov⟩ := (D.small W hw).2 x hx
  obtain ⟨Q, dq, xq, zq⟩ : CanSep 2 (holes X W) x := ⟨_, sep_of_cover hx L cov⟩
  have deg : (P * Q).totalDegree ≤ 6 := by
    rw [card_erase_of_mem hl, size] at dp
    exact (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add dp dq)
  by_contra badx
  obtain ⟨z, hz, zx, badz, nz⟩ := second_nonuser hxT badx deg
    (by rw [map_mul]; exact mul_ne_zero xp xq)
  rw [map_mul] at nz
  rw [← unionT] at hz
  obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
  obtain ⟨line, nt, hyt⟩ := traces t ht
  have zX : z ∈ X := by
    obtain ⟨u, _, e⟩ := line
    exact (mem_filter.mp (show z ∈ lineSet X u from e ▸ hzt)).1
  have zl : z ∉ l := by
    intro hzl
    have ne : t ≠ l := fun e => nt (e.symm ▸ hl)
    have zy := card_le_one.mp (line.overlap (lines l hl) ne) z (mem_inter.mpr ⟨hzt, hzl⟩)
      y (mem_inter.mpr ⟨hyt, hyl⟩)
    exact badz (zy.symm ▸ sy)
  have zh : z ∈ holes X W := by
    refine mem_sdiff.mpr ⟨zX, ?_⟩
    intro h
    obtain ⟨r, hr, hzr⟩ := mem_biUnion.mp h
    have ne : r ≠ l := fun e => zl (e ▸ hzr)
    exact left_ne_zero_of_mul nz (zp z (mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨ne, hr⟩, hzr⟩))
  exact right_ne_zero_of_mul nz (zq z zh zx)

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

theorem eight_core {X A B C : Nodes} {G : Finset Fam} (D : Data7 X G)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hc : SevenTrace X C)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) {y : Point} (hy : y ∈ core X G)
    (ya : y ∈ A) (yb : y ∈ B) (yc : y ∈ C) {R S U : Fam} (hr : R ∈ G) (ar : A ∈ R)
    (hs : S ∈ G) (bs : B ∈ S) (hu : U ∈ G) (cu : C ∈ U) :
    8 ≤ (bad X A ∩ core X G).card := by
  have notBoth (br : B ∈ R) (cr : C ∈ R) : False :=
    (family_bound D hr).not_gt (two_lt_card_iff.mpr
      ⟨A, B, C, mem_filter.mpr ⟨ar, ha.2⟩, mem_filter.mpr ⟨br, hb.2⟩,
        mem_filter.mpr ⟨cr, hc.2⟩, ab, ac, bc⟩)
  have outB : B ∉ R := by
    intro br
    have cr : C ∉ R := notBoth br
    exact different_owners D hr ar br ab hc cr ya yb yc
      (two_holes D hc hu cu hy yc hr (fun e => cr (e ▸ cu)))
  have twoB := two_holes D hb hs bs hy yb hr (fun e => outB (e ▸ bs))
  have outC : C ∉ R := fun cr => different_owners D hr ar cr ac hb outB ya yc yb twoB
  have twoC := two_holes D hc hu cu hy yc hr (fun e => outC (e ▸ cu))
  have cov := bad_cover D hr ar
  have few := few_nodes D hr ar ha hb hc ab ac bc hy ya yb yc
    (one_core D ha hr ar hy ya) (one_core D hb hs bs hy yb) (one_core D hc hu cu hy yc)
    twoB twoC cov
  -- Minimize the number of carriers of the nonusers so that every
  -- remaining carrier has a private point.
  let choices := (R.erase A).powerset.filter fun T => bad X A ⊆ T.biUnion id
  have choice : choices.Nonempty :=
    ⟨R.erase A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), cov⟩⟩
  obtain ⟨T, hT, least⟩ := exists_min_image choices Finset.card choice
  obtain ⟨ts, covers⟩ := mem_filter.mp hT
  have sub : T ⊆ R.erase A := mem_powerset.mp ts
  have lines (l : Nodes) (hl : l ∈ T) : IsLine X l :=
    (D.fam R hr).1 l (mem_erase.mp (sub hl)).2
  have priv (l : Nodes) (hl : l ∈ T) :
      9 ≤ ((bad X A ∩ l) \ (T.erase l).biUnion id).card + T.card := by
    apply private_lower lines covers hl
    intro small
    have le := least (T.erase l)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset l T).trans sub), small⟩)
    exact (card_erase_lt_of_mem hl).not_ge le
  have nt : T.Nonempty := by
    have count : (6+2)*(6+1)/2 < (X \ A).card := by
      have low := card_sdiff_add_card_inter X A
      have le : (X ∩ A).card ≤ 7 := (card_le_card inter_subset_right).trans_eq ha.2
      have size : X.card = 36 := D.gc.1
      omega
    obtain ⟨p, hp, no⟩ := exists_nonuser (d := 6) count
    obtain ⟨l, h, _⟩ := mem_biUnion.mp (covers (mem_filter.mpr ⟨hp, no⟩))
    exact ⟨l, h⟩
  have lower := min_three D ha nt
    (fun l hl => ⟨lines l hl, (mem_erase.mp (sub hl)).1⟩) priv
  have upper : T.card ≤ 4 := by
    have le := card_le_card sub
    rw [card_erase_of_mem ar, (D.fam R hr).2.1] at le
    exact le
  refine support_bound ⟨lower, upper⟩ ?_ hb.1 hc.1 priv few
  intro l hl
  have inR := (mem_erase.mp (sub hl)).2
  exact ⟨lines l hl, fun e => outB (e ▸ inR), fun e => outC (e ▸ inR)⟩

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
noncomputable section

-- A product of one linear polynomial per other node separates a given node.
private theorem separator_onto {S : Nodes} {d : ℕ} (hc : S.card = d + 1) :
    Function.Surjective (samples S d) := by
  intro g
  apply interpolate_users g
  intro x _
  let U := S.erase x.val
  have hu : U.card = d := by
    rw [show U = S.erase x.val from rfl, card_erase_of_mem x.property, hc, Nat.add_sub_cancel]
  have pick (p : ↥U) : ∃ L : Curve,
      L.totalDegree ≤ 1 ∧ valAt p.val L = 0 ∧ valAt x.val L ≠ 0 :=
    line_separates_two (mem_erase.mp p.property).1
  choose L hL using pick
  refine ⟨∏ p, L p, (totalDegree_finsetProd univ L).trans ?_, ?_, ?_⟩
  · simpa [hu] using (sum_le_sum (s := (univ : Finset ↥U)) (fun p _ => (hL p).1))
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p _ => (hL p).2.2
  · intro p hp ne
    rw [map_prod]
    let y : ↥U := ⟨p, mem_erase.mpr ⟨ne,hp⟩⟩
    exact prod_eq_zero (mem_univ y) (hL y).2.1

-- The multiples of the line equation form the whole kernel of evaluation
-- at d+2 distinct points on the line, by inclusion and equality of dimensions.
private theorem separator_factor {S : Nodes} {d : ℕ} {u : Equation}
    (hu : proper u) (hs : ∀ p ∈ S, through u p) (hc : S.card = d + 2)
    {F : Curve} (hf : F.totalDegree ≤ d + 1) (hz : ∀ p ∈ S, valAt p F = 0) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ F = form u * G := by
  let T : DSpace d →ₗ[ℝ] DSpace (d+1) := {
    toFun := fun G => ⟨form u * G.val, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul _ _).trans ((Nat.add_le_add (form_degree u)
        ((mem_restrictTotalDegree _ _ _).mp G.property)).trans_eq (Nat.add_comm 1 d)))⟩
    map_add' := fun G H => Subtype.ext (mul_add (form u) G.val H.val)
    map_smul' := fun a G => Subtype.ext (mul_smul_comm a (form u) G.val)
  }
  have inj : Function.Injective T := by
    intro G H eq
    exact Subtype.ext (mul_left_cancel₀ (form_ne_zero hu) (congrArg Subtype.val eq))
  have sub : LinearMap.range T ≤ LinearMap.ker (samples S (d+1)) := by
    rintro _ ⟨G,rfl⟩
    rw [LinearMap.mem_ker]
    funext p
    change valAt p.val (form u * G.val) = 0
    rw [map_mul, (form_through u p.val).mpr (hs p.val p.property), zero_mul]
  have finite : Module.Finite ℝ (DSpace (d+1)) :=
    Module.finite_of_finrank_pos (by
      rw [dim_space]
      apply Nat.div_pos _ (by decide : 0 < 2)
      nlinarith)
  have sur : Function.Surjective (samples S (d+1)) := separator_onto hc
  have dim : Module.finrank ℝ (DSpace (d+1)) = Module.finrank ℝ (DSpace d) + (d+2) := by
    rw [dim_space, dim_space,
      show (d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2) by ring]
    omega
  have rank := (samples S (d+1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_pi,
    Fintype.card_coe, hc, dim] at rank
  have exactness : LinearMap.range T = LinearMap.ker (samples S (d+1)) := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    rw [LinearMap.finrank_range_of_inj inj]
    omega
  let P : DSpace (d+1) := ⟨F, (mem_restrictTotalDegree _ _ _).mpr hf⟩
  have hP : P ∈ LinearMap.range T := by
    rw [exactness, LinearMap.mem_ker]
    exact funext fun p => hz p.val p.property
  obtain ⟨G, hG⟩ := hP
  exact ⟨G.val, (mem_restrictTotalDegree _ _ _).mp G.property, congrArg Subtype.val hG.symm⟩

private theorem separator_away {X S T : Nodes} {u : Equation} {p y : Point}
    (hs : IsLine X S) (ht : IsLine X T) (st : S ≠ T) (us : S = lineSet X u)
    (ys : y ∈ S) (yt : y ∈ T) (pt : p ∈ T) (hne : p ≠ y) : valAt p (form u) ≠ 0 := by
  intro zero
  have px : p ∈ X := by
    obtain ⟨v, _, rfl⟩ := ht
    exact (mem_filter.mp pt).1
  have ps : p ∈ S := by
    rw [us]
    exact mem_filter.mpr ⟨px, (form_through u p).mp zero⟩
  exact hne (card_le_one.mp (hs.overlap ht st) p (mem_inter.mpr ⟨ps,pt⟩)
    y (mem_inter.mpr ⟨ys,yt⟩))

theorem no_separator {X A B C : Nodes} {y : Point}
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hc : SevenTrace X C)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (ya : y ∈ A) (yb : y ∈ B) (yc : y ∈ C)
    {x : Point} (xc : x ∈ C) (ne : x ≠ y) : ¬ CanSep 6 (A ∪ B ∪ C) x := by
  rintro ⟨F, hf, nx, hz⟩
  obtain ⟨u, pu, au⟩ := ha.1
  obtain ⟨v, pv, bv⟩ := hb.1
  obtain ⟨w, pw, cw⟩ := hc.1
  have onA (p : Point) (hp : p ∈ A) : through u p :=
    (mem_filter.mp (au ▸ hp : p ∈ lineSet X u)).2
  have onB (p : Point) (hp : p ∈ B) : through v p :=
    (mem_filter.mp (bv ▸ hp : p ∈ lineSet X v)).2
  have onC (p : Point) (hp : p ∈ C) : through w p :=
    (mem_filter.mp (cw ▸ hp : p ∈ lineSet X w)).2
  have xa : x ∉ A := fun hx => ne (card_le_one.mp (ha.1.overlap hc.1 ac)
    x (mem_inter.mpr ⟨hx,xc⟩) y (mem_inter.mpr ⟨ya,yc⟩))
  have xb : x ∉ B := fun hx => ne (card_le_one.mp (hb.1.overlap hc.1 bc)
    x (mem_inter.mpr ⟨hx,xc⟩) y (mem_inter.mpr ⟨yb,yc⟩))
  have za (p : Point) (hp : p ∈ A) : valAt p F = 0 :=
    hz p (mem_union_left _ (mem_union_left _ hp)) (fun eq => xa (eq ▸ hp))
  obtain ⟨G,hg,eqg⟩ := separator_factor (d := 5) pu onA ha.2 hf za
  have zb (p : Point) (hp : p ∈ B.erase y) : valAt p G = 0 := by
    obtain ⟨py,pb⟩ := mem_erase.mp hp
    have nz := separator_away ha.1 hb.1 ab au ya yb pb py
    have h := hz p (mem_union_left _ (mem_union_right _ pb)) (fun eq => xb (eq ▸ pb))
    rw [eqg, map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left nz
  have db : (B.erase y).card = 6 := by rw [card_erase_of_mem yb, hb.2]
  obtain ⟨H,hh,eqh⟩ := separator_factor (d := 4) pv
    (fun p hp => onB p (mem_erase.mp hp).2) db hg zb
  have zc (p : Point) (hp : p ∈ (C.erase y).erase x) : valAt p H = 0 := by
    obtain ⟨px,rest⟩ := mem_erase.mp hp
    obtain ⟨py,pc⟩ := mem_erase.mp rest
    have nu := separator_away ha.1 hc.1 ac au ya yc pc py
    have nv := separator_away hb.1 hc.1 bc bv yb yc pc py
    have h := hz p (mem_union_right _ pc) px
    rw [eqg, eqh, map_mul, map_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nu)).resolve_left nv
  have dc : ((C.erase y).erase x).card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,xc⟩), card_erase_of_mem yc, hc.2]
  obtain ⟨K,_,eqk⟩ := separator_factor (d := 3) pw
    (fun p hp => onC p (mem_erase.mp (mem_erase.mp hp).2).2) dc hh zc
  apply nx
  rw [eqg, eqh, eqk, map_mul, map_mul, map_mul, (form_through w x).mpr (onC x xc),
    zero_mul, mul_zero, mul_zero]
end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section

private theorem common_bad {A B C Z : Nodes} {y : Point} (hy : y ∈ Z)
    (na : y ∉ A) (nb : y ∉ B) (nc : y ∉ C) (hz : Z.card = 12)
    (a : 8 ≤ (A ∩ Z).card) (b : 8 ≤ (B ∩ Z).card) (c : 8 ≤ (C ∩ Z).card) :
    ∃ p ∈ A, p ∈ B ∧ p ∈ C := by
  have le (U V : Nodes) (hu : U ⊆ Z) (hv : V ⊆ Z) (nu : y ∉ U) (nv : y ∉ V) :
      U.card + V.card ≤ 11 + (U ∩ V).card := by
    have sub : U ∪ V ⊆ Z.erase y := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_erase.mpr ⟨fun e => nu (e ▸ h),hu h⟩
      · exact mem_erase.mpr ⟨fun e => nv (e ▸ h),hv h⟩
    have l := card_le_card sub
    rw [card_erase_of_mem hy, hz] at l
    have := card_union_add_card_inter U V
    omega
  have aa : y ∉ A ∩ Z := fun h => na (mem_inter.mp h).1
  have l := le (A ∩ Z) (B ∩ Z) inter_subset_right inter_subset_right aa
    (fun h => nb (mem_inter.mp h).1)
  have m := le ((A ∩ Z) ∩ (B ∩ Z)) (C ∩ Z) (inter_subset_left.trans inter_subset_right)
    inter_subset_right (fun h => aa (mem_inter.mp h).1) (fun h => nc (mem_inter.mp h).1)
  have pos : 0 < (((A ∩ Z) ∩ (B ∩ Z)) ∩ (C ∩ Z)).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  simp only [mem_inter] at hp
  exact ⟨p,hp.1.1.1,hp.1.2.1,hp.2.1⟩

private theorem center_bound {X : Nodes} {G : Finset Fam} (D : Data7 X G)
    {y : Point} (hy : y ∈ core X G) :
    (((G.biUnion id).filter fun l => l.card = 7).filter fun t => y ∈ t).card ≤ 2 := by
  by_contra! many
  obtain ⟨A,B,C,hA,hB,hC,ab,ac,bc⟩ := two_lt_card_iff.mp many
  simp only [mem_filter,mem_biUnion,id_eq] at hA hB hC
  obtain ⟨⟨⟨R,hr,ar⟩,ca⟩,ya⟩ := hA
  obtain ⟨⟨⟨S,hs,bs⟩,cb⟩,yb⟩ := hB
  obtain ⟨⟨⟨U,hu,cu⟩,cc⟩,yc⟩ := hC
  have ha : SevenTrace X A := ⟨(D.fam R hr).1 A ar,ca⟩
  have hb : SevenTrace X B := ⟨(D.fam S hs).1 B bs,cb⟩
  have hc : SevenTrace X C := ⟨(D.fam U hu).1 C cu,cc⟩
  have out (l : Nodes) (h : y ∈ l) : y ∉ bad X l :=
    fun e => (mem_sdiff.mp (mem_filter.mp e).1).2 h
  obtain ⟨p,pa,pb,pc⟩ := common_bad hy (out A ya) (out B yb) (out C yc) D.twelve
    (eight_core D ha hb hc ab ac bc hy ya yb yc hr ar hs bs hu cu)
    (eight_core D hb ha hc ab.symm bc ac hy yb ya yc hs bs hr ar hu cu)
    (eight_core D hc ha hb ac.symm bc.symm ab hy yc ya yb hu cu hr ar hs bs)
  have sy := center_sep D ha hb hc ya yb yc pa pb pc
  have ex : ∃ W ∈ G, W ∉ ({R,S,U} : Finset Fam) := by
    by_contra! h
    have sub : G ⊆ ({R,S,U} : Finset Fam) := h
    have lim := card_le_card sub
    have u := card_insert_le R ({S,U} : Finset Fam)
    have v := card_insert_le S ({U} : Finset Fam)
    rw [card_singleton] at v
    rw [D.four] at lim
    omega
  obtain ⟨W,hw,ne⟩ := ex
  simp only [mem_insert,mem_singleton,not_or] at ne
  have tw := two_holes D hc hu cu hy yc hw (Ne.symm ne.2.2)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C ∩ holes X W).card by omega)
  obtain ⟨xc,xw⟩ := mem_inter.mp hx
  have xy : x ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨W,hw,xw⟩)
  apply no_separator ha hb hc ab ac bc ya yb yc xc xy
  exact residual_sep D hw
    (disjoint_left.mp (D.sep R hr W hw (Ne.symm ne.1)).1 ar)
    (disjoint_left.mp (D.sep S hs W hw (Ne.symm ne.2.1)).1 bs)
    (disjoint_left.mp (D.sep U hu W hw (Ne.symm ne.2.2)).1 cu)
    ha hb hc hy ya yb yc xw sy

end
end OMA.S_g_gasca_maeztu_7

open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro X gc line cap apart _ M G four fam priv sep small Z twelve budget _ _ total L _
  have D : Data7 X G :=
    ⟨gc,cap,apart,four,fun R hr => (fam R).mp hr,priv,sep,
      fun R hr => (small R hr).1,twelve,budget,total⟩
  refine ⟨fun _ hy => center_bound D hy, ?_⟩
  intro R hr
  refine le_trans (card_le_card ?_) (family_bound D hr)
  intro l hl
  obtain ⟨h,hR⟩ := mem_inter.mp hl
  exact mem_filter.mpr ⟨hR,(mem_filter.mp h).2⟩
