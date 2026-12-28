import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# A quintic divisible by common support factors

With fourteen nodes on two lines, the other twenty-two impose too
many conditions on quintics. Omit two nodes to find a nonzero quintic,
then multiply by the two lines. A zero at either omitted node would
give a septic supported only at the other. Its separator would contain
both lines, contrary to disjointness of that support from the pair.
The product of all the common factors divides both separators, so
also divides our septic by interpolation. Cancelling the two lines
gives the assertion.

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

lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _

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

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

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
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

abbrev Carrier := Finset Point
abbrev Family := Finset Carrier

def At (X : Carrier) (x : Point) (S : Family) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine X l) ∧ S.biUnion id = X.erase x

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {X l t : Carrier} {K T V : Family} {y z : Point}

def eqn (X l : Carrier) : Equation :=
  if h : IsLine X l then Classical.choose h else (0,0,0)
def lin (X l : Carrier) := form (eqn X l)
def pencil (X : Carrier) (T : Family) := ∏ l ∈ T, lin X l

theorem linInfo (h : IsLine X l) : proper (eqn X l) ∧ l = lineSet X (eqn X l) := by
  rw [eqn,dif_pos h]
  exact Classical.choose_spec h

theorem linValue (h : IsLine X l) (hy : y ∈ X) : valAt y (lin X l) = 0 ↔ y ∈ l := by
  rw [lin, form_through]
  exact (show y ∈ l ↔ through (eqn X l) y from calc
    y ∈ l ↔ y ∈ lineSet X (eqn X l) := by rw [←(linInfo h).2]
    _ ↔ through (eqn X l) y := by simp [lineSet,hy]).symm

theorem linDegree (h : IsLine X l) : (lin X l).totalDegree = 1 := by
  let u := eqn X l
  have g : u.1 ≠ 0 ∨ u.2.1 ≠ 0 := (linInfo h).1
  change (form u).totalDegree = 1
  have d := form_degree u
  by_contra no
  have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have equal (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [c]
    simp [valAt]
  have e := equal (1,0)
  have f := equal (0,1)
  simp [valAt,form] at e f
  rcases g with g|g
  · exact g (by linarith)
  exact g (by linarith)

theorem linEq (h : IsLine X l) (g : IsLine X t) (dvd : lin X l ∣ lin X t) :
    l = t := by
  have back := (lin_prime (linDegree h)).irreducible.dvd_symm
    (lin_prime (linDegree g)).irreducible dvd
  ext p
  constructor
  · intro pl
    have px := h.sub pl
    apply (linValue g px).mp
    have e := map_dvd (valAt p) dvd
    rwa [(linValue h px).mpr pl,zero_dvd_iff] at e
  intro pt
  have px := g.sub pt
  apply (linValue h px).mp
  have e := map_dvd (valAt p) back
  rwa [(linValue g px).mpr pt,zero_dvd_iff] at e

theorem pencilNonzero (h : ∀ l ∈ T, IsLine X l) : pencil X T ≠ 0 :=
  prod_ne_zero_iff.mpr (fun l hl => form_ne_zero (linInfo (h l hl)).1)

theorem pencilDegree (h : ∀ l ∈ T, IsLine X l) : (pencil X T).totalDegree = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [pencil]
  | @insert a T ha ih =>
    have g : ∀ l ∈ T, IsLine X l := fun l hl => h l (mem_insert_of_mem hl)
    have ka := h a (mem_insert_self ..)
    have nz : lin X a ≠ 0 := form_ne_zero (linInfo ka).1
    rw [show pencil X (insert a T) = lin X a * pencil X T from prod_insert ha,
      totalDegree_mul_of_isDomain nz (pencilNonzero g),linDegree ka,ih g,card_insert_of_notMem ha]
    omega

theorem pencilZero (h : ∀ l ∈ T, IsLine X l) (hy : y ∈ X) :
    valAt y (pencil X T) = 0 ↔ y ∈ T.biUnion id := by
  rw [pencil,map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨l,hl,zero⟩
    exact ⟨l,hl,(linValue (h _ hl) hy).mp zero⟩
  rintro ⟨l,hl,hit⟩
  exact ⟨l,hl,(linValue (h _ hl) hy).mpr hit⟩

theorem pencilSeparates (cov : At X y T) (hy : y ∈ X) :
    Separates 7 X y (pencil X T) := by
  refine ⟨(pencilDegree cov.2.1).le.trans cov.1.le,?_,?_⟩
  · rw [Ne, pencilZero cov.2.1 hy,cov.2.2]
    exact notMem_erase _ _
  intro p hp ne
  rw [pencilZero cov.2.1 hp,cov.2.2]
  exact mem_erase.mpr ⟨ne,hp⟩

theorem avoidFactor (h : ∀ l ∈ K, IsLine X l) (g : ∀ l ∈ T, IsLine X l)
    (away : Disjoint K T) {a : Carrier} (ak : a ∈ K) : ¬ lin X a ∣ pencil X T := by
  intro dvd
  obtain ⟨t,ht,dt⟩ := cp_factor (lin_prime (linDegree (h a ak))) T (lin X) dvd
  exact disjoint_left.mp away ak ((linEq (h _ ak) (g _ ht) dt).symm ▸ ht)

theorem cancelPencil (h : ∀ l ∈ K, IsLine X l) (g : ∀ l ∈ T, IsLine X l)
    (away : Disjoint K T) (G : Curve) (d : pencil X K ∣ pencil X T * G) :
    pencil X K ∣ G := by
  induction K using Finset.induction_on generalizing G with
  | empty => simp [pencil]
  | @insert a K ha ih =>
    have hk : ∀ l ∈ K, IsLine X l := fun l hl => h l (mem_insert_of_mem hl)
    have sub : Disjoint K T := away.mono_left (subset_insert ..)
    rw [show pencil X (insert a K) = lin X a * pencil X K from prod_insert ha] at d ⊢
    have hp := lin_prime (linDegree (h a (mem_insert_self ..)))
    have left := (dvd_mul_right (lin X a) (pencil X K)).trans d
    obtain ⟨F,rfl⟩ := (hp.dvd_mul.mp left).resolve_left
      (avoidFactor h g away (mem_insert_self ..))
    rw [mul_left_comm] at d
    exact mul_dvd_mul_left _ (ih hk sub F ((mul_dvd_mul_iff_left hp.ne_zero).mp d))

end
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X : Carrier} {K T V : Family} {y z : Point}

theorem supportSubset (h : K ⊆ T) : pencil X K ∣ pencil X T := by
  have e := prod_sdiff h (f:=lin X)
  exact ⟨∏ l ∈ T \ K, lin X l, (mul_comm _ _).trans e |>.symm⟩

theorem noPencil (gc : IsGC 7 X) (kk : K.card = 2) (ls : ∀ l ∈ K, IsLine X l)
    (cx : At X y T) (hx : y ∈ X) (away : Disjoint T K) (G : Curve)
    (nz : G ≠ 0) (d : (pencil X K * G).totalDegree ≤ 7)
    (z : ∀ p ∈ X, p ≠ y → valAt p (pencil X K * G) = 0) : False := by
  have s := pencilSeparates cx hx
  have dv := gc_separator_multiple gc s.1 d (mul_ne_zero (pencilNonzero ls) nz) s.2.2 z
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
  exact avoidFactor ls cx.2.1 away.symm ha
    ((dvd_prod_of_mem (lin X) ha).trans ((dvd_mul_right _ G).trans dv))

theorem sharedFactors (gc : IsGC 7 X) (kk : K.card = 2) (fourteen : (K.biUnion id).card = 14)
    (ls : ∀ l ∈ K, IsLine X l) (yx : y ∈ X) (zx : z ∈ X) (yz : y ≠ z)
    (yd : y ∉ K.biUnion id) (zd : z ∉ K.biUnion id)
    (ct : At X y T) (cv : At X z V)
    (ta : Disjoint T K) (va : Disjoint V K) :
    let I := T ∩ V
    let N := X \ (K.biUnion id ∪ {y,z})
    ∃ F : Curve, F.totalDegree + I.card ≤ 5 ∧
      valAt y F ≠ 0 ∧ valAt z F ≠ 0 ∧ ∀ p ∈ N \ I.biUnion id, valAt p F = 0 := by
  let D := K.biUnion id
  let N := X \ (D ∪ {y,z})
  let I := T ∩ V
  have il : ∀ l ∈ I, IsLine X l := fun l hl => ct.2.1 _ (mem_inter.mp hl).1
  have sub : D ⊆ X := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    exact (ls _ hl).sub pl
  have n : N.card < (5+2)*(5+1)/2 := by
    have s : D ∪ {y,z} ⊆ X := union_subset sub (insert_subset yx (singleton_subset_iff.mpr zx))
    have t : Disjoint D {y,z} := by
      simp only [disjoint_insert_right,disjoint_singleton_right]
      exact ⟨yd,zd⟩
    rw [show N = X \ (D ∪ {y,z}) from rfl,card_sdiff_of_subset s,card_union_of_disjoint t,
      show D.card = 14 from fourteen,card_pair yz, gc.1]
    decide
  obtain ⟨G,nz,dg,van⟩ := small_vanishing 5 N n
  have d : (pencil X K * G).totalDegree ≤ 7 :=
    (totalDegree_mul ..).trans (by rw [pencilDegree ls,kk]; omega)
  have v (p) (px : p ∈ X) (py : p ≠ y) (pz : p ≠ z) : valAt p (pencil X K * G) = 0 := by
    rw [map_mul]
    by_cases pd : p ∈ D
    · exact mul_eq_zero_of_left ((pencilZero ls px).mpr pd) _
    exact mul_eq_zero_of_right _ (van p (mem_sdiff.mpr ⟨px,by simp [pd,py,pz]⟩))
  have ndy : valAt y G ≠ 0 := by
    intro h
    apply noPencil gc kk ls cv zx va G nz d
    intro p hp pz
    by_cases py : p = y
    · subst p; rw [map_mul,h,mul_zero]
    exact v p hp py pz
  have ndz : valAt z G ≠ 0 := by
    intro h
    apply noPencil gc kk ls ct yx ta G nz d
    intro p hp py
    by_cases pz : p = z
    · subst p; rw [map_mul,h,mul_zero]
    exact v p hp py pz
  have dvd := divisor_of_pair gc (pencilSeparates ct yx) (pencilSeparates cv zx)
    (supportSubset (show I ⊆ T from inter_subset_left))
    (supportSubset (show I ⊆ V from inter_subset_right)) d v
  obtain ⟨F,rfl⟩ := cancelPencil il ls (ta.mono_left inter_subset_left) G dvd
  rw [map_mul] at ndy ndz
  rw [totalDegree_mul_of_isDomain (pencilNonzero il) (right_ne_zero_of_mul nz),pencilDegree il] at dg
  refine ⟨F, by change F.totalDegree + I.card ≤ 5; omega, right_ne_zero_of_mul ndy,
    right_ne_zero_of_mul ndz,?_⟩
  intro p hp
  obtain ⟨pn,no⟩ := mem_sdiff.mp hp
  have v' := van p pn
  rw [map_mul] at v'
  exact (mul_eq_zero.mp v').resolve_left (mt (pencilZero il (mem_sdiff.mp pn).1).mp no)

end OMA.S_g_gasca_maeztu_7.Paired
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro X gc L c K kk full ls y yx z zx yz yd zd T V ct cv ta va
  exact OMA.S_g_gasca_maeztu_7.Paired.sharedFactors gc kk full ls yx zx yz yd zd ct cv ta va
