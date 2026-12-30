import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# A rowwise bound for usage of exterior lines

Delete one row from the five, leaving a quartic product. Multiplying
it by a cubic through the six complementary nodes and all private
nonusers gives a septic supported on the private users. Interpolation
forces the exterior line to divide the cubic. But at the complementary
nodes on that line we can impose vanishing of the transverse derivative,
so its quadratic quotient vanishes on the entire GC₂ complement.
At equality, dropping one derivative gives a quadratic vanishing on
all but one complement point, forcing an extra incidence condition.
The degree-seven statement was adapted by @thatoneguy006. Interpolation
and missing-intersection arguments adapt @drdedge's proof in
lefttosolve2/open-math-agents PR #354602 (Apache-2.0), drawing on
Qiyue Tang, The Gasca–Maeztu conjecture in degree six, Lemmas 2.2 and 2.7.
The irreducibility argument follows @nikcron's Green69 revision in
lefttosolve2/open-math-agents PR #286368 (Apache-2.0).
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

def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k

lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _

lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g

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

theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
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

end
end OMA.S_g_gasca_maeztu_7
end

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

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0

theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h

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

theorem jet_form (u v : Equation) (z : Point) :
    jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
  simp [jet,form,pderiv_X,valAt]

theorem jet_scalar (u : Equation) (z : Point) (c : ℝ) (P : Curve) :
    jet u z (C c * P) = c * jet u z P := by
  simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
  ring

end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

abbrev Carrier := Finset Point
abbrev Family := Finset Carrier

def At (X : Carrier) (x : Point) (S : Family) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine X l) ∧ S.biUnion id = X.erase x

variable {X : Carrier} {x y : Point} {S R T : Family} {r t v : Carrier}

theorem At.avoid (h : At X x S) (hv : v ∈ S) : x ∉ v := by
  intro e
  have hmem : x ∈ S.biUnion id := mem_biUnion.mpr ⟨v,hv,e⟩
  rw [h.2.2] at hmem
  exact notMem_erase _ _ hmem
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical

noncomputable section
def derivSamples (A : Carrier) (u : Equation) : DSpace 3 →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := jet u p.val f.val
  map_add' f g := by
    ext p
    change jet u p.val (f.val + g.val) = jet u p.val f.val + jet u p.val g.val
    unfold jet
    simp only [map_add]
    ring
  map_smul' a f := by
    ext p
    change jet u p.val (a • f.val) = a • jet u p.val f.val
    simpa only [smul_eq_C_mul,smul_eq_mul] using jet_scalar u p.val a f.val

theorem normalJet (u : Equation) (good : proper u) :
    ∃ v : Equation, ∀ p, jet v p (form u) ≠ 0 := by
  rcases good with a|a
  · exact ⟨(0,1,0),fun p => by simp [jet_form,a]⟩
  exact ⟨(1,0,0),fun p => by simp [jet_form,a]⟩

theorem cubic {M A : Carrier} (gc : IsGC 2 M) (u : Equation) (good : proper u)
    (degree : (form u).totalDegree = 1)
    (bound : A.card + (lineSet M u).card ≤ 3) :
    ∃ f : Curve, f.totalDegree ≤ 3 ∧ (∀ p ∈ M, valAt p f = 0) ∧
      (∀ p ∈ A, valAt p f = 0) ∧ ¬ form u ∣ f := by
  obtain ⟨v,j⟩ := normalJet u good
  let L := (samples (M ∪ A) 3).prod (derivSamples (lineSet M u) v)
  by_contra fail
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f e
    have z (p) (hp : p ∈ M ∪ A) : valAt p f.val = 0 := by
      exact congrFun (congrArg Prod.fst e) ⟨p,hp⟩
    have dj (p) (hp : p ∈ lineSet M u) : jet v p f.val = 0 :=
      congrFun (congrArg Prod.snd e) ⟨p,hp⟩
    have deg : f.val.totalDegree ≤ 3 := (mem_restrictTotalDegree _ _ _).mp f.property
    have div : form u ∣ f.val := by
      by_contra no
      exact fail ⟨f.val,deg,(fun p hp => z p (mem_union_left _ hp)),
        (fun p hp => z p (mem_union_right _ hp)),no⟩
    obtain ⟨Q,d⟩ := div
    by_cases zero : Q = 0
    · exact Subtype.ext (show f.val = 0 by rw [d,zero,mul_zero])
    rw [d,totalDegree_mul_of_isDomain (form_ne_zero good) zero,degree] at deg
    exfalso
    apply zero
    apply vanishing_zero gc _ (by omega)
    intro p hp
    by_cases t : through u p
    · have h := dj p (mem_filter.mpr ⟨hp,t⟩)
      rw [d,jet_mul,(form_through _ _).mpr t,zero_mul,add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (j p)
    have h := z p (mem_union_left _ hp)
    rw [d,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mt (form_through _ _).mp t)
  have card := LinearMap.finrank_le_finrank_of_injective inj
  rw [dim_space, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe] at card
  have size : M.card = 6 := gc.1
  have := card_union_le M A
  omega
end
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X B r l : Carrier} {R T : Family} {u : Equation} {x : Point}

theorem support_common (gc : IsGC 7 X) {Z : Curve}
    (use : ∀ p ∈ B, ∃ f, Separates 7 X p f ∧ Z ∣ f)
    (F : Curve) (deg : F.totalDegree ≤ 7)
    (van : ∀ p ∈ X, p ∉ B → valAt p F = 0) : Z ∣ F := by
  induction B using Finset.induction_on generalizing F with
  | empty =>
    rw [vanishing_zero gc F deg (fun p hp => van p hp (notMem_empty p))]
    exact dvd_zero Z
  | @insert a B ha ih =>
    obtain ⟨f,hf,df⟩ := use a (mem_insert_self ..)
    let c := valAt a F / valAt a f
    have dg : (F - C c * f).totalDegree ≤ 7 := by
      refine (totalDegree_sub ..).trans (max_le deg ?_)
      exact (totalDegree_mul ..).trans (by simpa using hf.1)
    have div : Z ∣ F - C c * f := by
      apply ih (fun p h => use p (mem_insert_of_mem h)) _ dg
      intro p hp np
      rw [map_sub,map_mul,show valAt p (C c) = c by simp [valAt]]
      by_cases ap : p = a
      · subst p; exact sub_eq_zero.mpr (div_mul_cancel₀ _ hf.2.1).symm
      rw [van p hp (by simp [ap,np]),hf.2.2 _ hp ap,mul_zero,sub_self]
    convert dvd_add div (dvd_mul_of_dvd_right df (C c)) using 1
    exact (sub_add_cancel ..).symm

theorem usage (cover : At X x T) (hx : x ∈ X) (ht : lineSet X u ∈ T) :
    ∃ f, Separates 7 X x f ∧ form u ∣ f := by
  choose! w hw ew using cover.2.1
  let t := lineSet X u
  let v := fun l => if l = t then u else w l
  have iden (l) (h : l ∈ T) : l = lineSet X (v l) := by
    unfold v; split
    · exact ‹l = t›
    exact ew _ h
  refine ⟨∏ l ∈ T, form (v l),⟨?_,?_,?_⟩,?_⟩
  · apply (totalDegree_finsetProd ..).trans
    simpa [cover.1] using sum_le_sum (s:=T) (fun l _ => form_degree (v l))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro l hl e
    apply cover.avoid hl
    rw [iden l hl]
    exact mem_filter.mpr ⟨hx,(form_through ..).mp e⟩
  · intro p hp ne
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (show p ∈ T.biUnion id from
      cover.2.2.symm ▸ mem_erase.mpr ⟨ne,hp⟩)
    rw [iden l hl] at pl
    rw [map_prod]
    exact prod_eq_zero hl ((form_through ..).mpr (mem_filter.mp pl).2)
  · have hit : t ∈ T := ht
    have a : form u = form (v t) := by simp [v]
    exact a ▸ dvd_prod_of_mem (fun l => form (v l)) hit

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical

noncomputable section
theorem saturated {M A X a b : Carrier} {x y : Point} (gc : IsGC 2 M) (u : Equation) (good : proper u)
    (degree : (form u).totalDegree = 1)
    (bound : A.card + (lineSet M u).card ≤ 4)
    (hx : x ∈ lineSet M u) (hy : y ∈ A) (yx : y ∈ X)
    (la : IsLine X a) (lb : IsLine X b) (hits : M.erase x ⊆ a ∪ b)
    (miss : y ∉ lineSet X u ∪ a ∪ b) :
    ∃ f : Curve, f.totalDegree ≤ 3 ∧ (∀ p ∈ M, valAt p f = 0) ∧
      (∀ p ∈ A, valAt p f = 0) ∧ ¬ form u ∣ f := by
  obtain ⟨v,j⟩ := normalJet u good
  obtain ⟨r,_,rfl⟩ := la
  obtain ⟨s,_,rfl⟩ := lb
  let B := (lineSet M u).erase x
  let L := (samples (M ∪ A) 3).prod (derivSamples B v)
  by_contra fail
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f e
    have z (p) (hp : p ∈ M ∪ A) : valAt p f.val = 0 := by
      exact congrFun (congrArg Prod.fst e) ⟨p,hp⟩
    have dj (p) (hp : p ∈ B) : jet v p f.val = 0 :=
      congrFun (congrArg Prod.snd e) ⟨p,hp⟩
    have deg : f.val.totalDegree ≤ 3 := (mem_restrictTotalDegree _ _ _).mp f.property
    have div : form u ∣ f.val := by
      by_contra no
      exact fail ⟨f.val,deg,(fun p hp => z p (mem_union_left _ hp)),
        (fun p hp => z p (mem_union_right _ hp)),no⟩
    obtain ⟨Q,d⟩ := div
    by_cases zero : Q = 0
    · exact Subtype.ext (show f.val = 0 by rw [d,zero,mul_zero])
    rw [d,totalDegree_mul_of_isDomain (form_ne_zero good) zero,degree] at deg
    exfalso
    have vanish (p) (hp : p ∈ M) (ne : p ≠ x) : valAt p Q = 0 := by
      by_cases t : through u p
      · have h := dj p (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hp,t⟩⟩)
        rw [d,jet_mul,(form_through _ _).mpr t,zero_mul,add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (j p)
      have h := z p (mem_union_left _ hp)
      rw [d,map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (mt (form_through _ _).mp t)
    have divq : Q ∣ form r * form s := by
      apply gc_separator_multiple gc
        ((totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _)))
        (by omega) zero _ vanish
      intro p hp ne
      rw [map_mul]
      rcases mem_union.mp (hits (mem_erase.mpr ⟨ne,hp⟩)) with h|h
      · exact mul_eq_zero_of_left ((form_through ..).mpr (mem_filter.mp h).2) _
      exact mul_eq_zero_of_right _ ((form_through ..).mpr (mem_filter.mp h).2)
    have h := z y (mem_union_right _ hy)
    rw [d,map_mul] at h
    apply miss
    rcases mul_eq_zero.mp h with h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨yx,(form_through ..).mp h⟩))
    have dv := map_dvd (valAt y) divq
    rw [h,zero_dvd_iff,map_mul] at dv
    rcases mul_eq_zero.mp dv with t|t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yx,(form_through ..).mp t⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨yx,(form_through ..).mp t⟩)
  have sizeB : B.card = (lineSet M u).card - 1 := card_erase_of_mem hx
  have pos := card_pos.mpr (show (lineSet M u).Nonempty from ⟨x,hx⟩)
  have card := LinearMap.finrank_le_finrank_of_injective inj
  rw [dim_space, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe] at card
  have size : M.card = 6 := gc.1
  have := card_union_le M A
  omega
end
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X V r l : Carrier} {R T : Family} {u : Equation} {x : Point}

theorem generic_bound (gc : IsGC 7 X) (sub : ∀ r ∈ R, IsLine X r)
    (five : R.card = 5) (small : IsGC 2 (X \ R.biUnion id)) (hr : r ∈ R)
    (hl : IsLine X l) (out : l ∉ R) (non : 2 ≤ l.card) :
    let V := r \ (R.erase r).biUnion id
    let A := V.filter fun y => ∀ T, At X y T → l ∉ T
    let M := X \ R.biUnion id
    let t := (l ∩ M).card + A.card
    4 ≤ t ∧
      (t = 4 → ∀ p ∈ l ∩ M, ∀ a b, IsLine X a → IsLine X b → M.erase p ⊆ a ∪ b → A ⊆ l ∪ a ∪ b) := by
  obtain ⟨u,gu,rfl⟩ := hl
  let l := lineSet X u
  change 2 ≤ l.card at non
  change l ∉ R at out
  let M := X \ R.biUnion id
  let A := (r \ (R.erase r).biUnion id).filter fun y => ∀ T, At X y T → l ∉ T
  change 4 ≤ (l ∩ M).card + A.card ∧
    ((l ∩ M).card + A.card = 4 → ∀ p ∈ l ∩ M, ∀ a b, IsLine X a → IsLine X b →
      M.erase p ⊆ a ∪ b → A ⊆ l ∪ a ∪ b)
  by_contra fail
  have nz : (form u).totalDegree = 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < l.card by omega)
    have van := (form_through _ _).mpr (mem_filter.mp hx).2
    have a := form_degree u
    by_contra h
    have b := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    rw [b] at van
    simp [valAt] at van
    exact form_ne_zero gu (by rw [b,van,map_zero])
  have comp : lineSet M u ⊆ l ∩ M := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp a).1,b⟩,a⟩
  choose! v gv ev using (show ∀ a ∈ R, IsLine X a from sub)
  let D := R.erase r
  let P := ∏ a ∈ D, form (v a)
  have dp : P.totalDegree ≤ 4 := by
    apply (totalDegree_finsetProd ..).trans
    simpa [D,card_erase_of_mem hr,five] using sum_le_sum (s:=D) (fun l _ => form_degree (v l))
  have available : ∃ f : Curve, f.totalDegree ≤ 3 ∧ (∀ p ∈ M, valAt p f = 0) ∧
      (∀ p ∈ A, valAt p f = 0) ∧ ¬ form u ∣ f := by
    by_cases k : 4 ≤ (l ∩ M).card + A.card
    · by_contra no
      apply fail
      refine ⟨k,?_⟩
      intro eq x hx a b la lb hits y hy
      by_contra miss
      have xm : x ∈ lineSet M u :=
        mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
      have yx := (sub _ hr).sub (mem_sdiff.mp (mem_filter.mp hy).1).1
      have count := card_le_card comp
      exact no (saturated small u gu nz (by change A.card + (lineSet M u).card ≤ 4; omega)
        xm hy yx la lb hits miss)
    have b := card_le_card comp
    exact cubic small u gu nz (by change A.card + (lineSet M u).card ≤ 3; omega)
  obtain ⟨f,d,z,w,div⟩ := available
  let B := (r \ D.biUnion id) \ A
  have fdiv : form u ∣ P*f := by
    apply support_common (B:=B) gc _ _ ((totalDegree_mul ..).trans (by omega))
    · intro y hy notB
      rw [map_mul]
      by_cases e : y ∈ D.biUnion id
      · obtain ⟨a,ha,ya⟩ := mem_biUnion.mp e
        apply mul_eq_zero_of_left
        rw [ev a (mem_of_mem_erase ha)] at ya
        unfold P
        rw [map_prod]
        exact prod_eq_zero ha ((form_through ..).mpr (mem_filter.mp ya).2)
      apply mul_eq_zero_of_right
      by_cases g : y ∈ R.biUnion id
      · obtain ⟨a,ha,ya⟩ := mem_biUnion.mp g
        have same : a = r := by
          by_contra ne
          exact e (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨ne,ha⟩,ya⟩)
        apply w
        by_contra no
        exact notB (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨same ▸ ya,e⟩,no⟩)
      exact z y (mem_sdiff.mpr ⟨hy,g⟩)
    · intro y hy
      obtain ⟨yr,na⟩ := mem_sdiff.mp hy
      have ex : ∃ T, At X y T ∧ l ∈ T := by
        by_contra! no
        exact na (mem_filter.mpr ⟨yr,no⟩)
      obtain ⟨T,c,h⟩ := ex
      exact usage c ((sub _ hr).sub (mem_sdiff.mp yr).1) h
  have q := ((lin_prime nz).dvd_mul.mp fdiv).resolve_right div
  obtain ⟨a,ha,va⟩ := cp_factor (lin_prime nz) D (fun l => form (v l)) q
  have ar := mem_of_mem_erase ha
  have inc : l ⊆ a := by
    intro y hy
    obtain ⟨yx,h⟩ := mem_filter.mp hy
    rw [ev _ ar]
    apply mem_filter.mpr
    have dvd := map_dvd (valAt y) va
    rw [(form_through _ _).mpr h,zero_dvd_iff] at dvd
    exact ⟨yx,(form_through ..).mp dvd⟩
  have ne : l ≠ a := fun e => out (by rw [e]; exact ar)
  have lim := (show IsLine X l from ⟨u,gu,rfl⟩).overlap (sub _ ar) ne
  rw [inter_eq_left.mpr inc] at lim
  change 2 ≤ l.card at non
  omega

end OMA.S_g_gasca_maeztu_7.Paired

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro X gc line cover R sub five small r hr l hl out non
  exact OMA.S_g_gasca_maeztu_7.Paired.generic_bound gc sub five small hr hl out non
