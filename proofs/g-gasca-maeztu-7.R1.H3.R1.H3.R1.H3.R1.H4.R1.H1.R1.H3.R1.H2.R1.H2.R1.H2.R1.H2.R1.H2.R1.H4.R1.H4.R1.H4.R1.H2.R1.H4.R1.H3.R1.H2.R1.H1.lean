import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Projective bounds for exterior lines

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
-/

section
/-!
# Bounds on additional rich lines in the four-family case

The face inequality and line arrangement lemmas are adapted from the
public proof by @drdedge in lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The degree-seven statement is by @thatoneguy006.
-/

section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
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
noncomputable def traces (A : Finset Point) := A.powerset.filter (IsLine A)
noncomputable def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7.XM
end

/-!
# Covers in a nearly complete pair of five-line families

Interpolation and rectangular rank arguments adapted from @drdedge,
lefttosolve2/open-math-agents PR #354602, Apache-2.0. This allows
different line sizes and coincident nodes in the original families.
-/

section
namespace OMA.S_g_gasca_maeztu_7.XM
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
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

private def fives_lin {Z : Finset Point} (F G : Curve)
    (f : F.totalDegree ≤ 5) (g : G.totalDegree ≤ 5)
    (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 2) →ₗ[ℝ] ↥(I Z 7) where
  toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

/-- The common nodes of two sets of five distinct lines cannot fill a whole
rectangle. The evaluation kernel would contain independent summands of
dimensions six and six. -/
theorem fives_bound {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : D.card = 5) (e : E.card = 5)
    (dl : ∀ l ∈ D, IsLine A l) (el : ∀ l ∈ E, IsLine A l)
    (se : Disjoint D E) : (D.biUnion id ∩ E.biUnion id).card ≤ 24 := by
  let Z := D.biUnion id ∩ E.biUnion id
  have za : Z ⊆ A := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    exact (dl l hl).sub xl
  obtain ⟨u,hu⟩ := eqs_exist A
  let F := lp u D
  let G := lp u E
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr fun l hl => form_ne_zero (hu l (dl l hl)).1
  have df : F.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := D) (fun t _ => form_degree (u t))).trans (by simp [d])
  have dg : G.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := E) (fun t _ => form_degree (u t))).trans (by simp [e])
  have fz (p) (hp : p ∈ Z) := (hu.zero dl (za hp)).mpr (mem_inter.mp hp).1
  have gz (p) (hp : p ∈ Z) := (hu.zero el (za hp)).mpr (mem_inter.mp hp).2
  let M := fives_lin F G df dg fz gz
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z : F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z : ↥(I Z 7) => z.val.val) eq
    have dv (l) (hl : l ∈ D) : form (u l) ∣ q.2.val := by
      have m : form (u l) ∣ F := dvd_prod_of_mem _ hl
      have n : form (u l) ∣ G*q.2.val := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
      exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
        (fun g => disjoint_left.mp se hl (hu.dvd el (dl l hl) g))
    have a : q.2.val = 0 := by
      by_contra nz
      obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      obtain ⟨w,hw⟩ := dv l hl
      have p := (hu l (dl l hl)).1
      have r := (hu m (dl m hm)).1
      have nw : w ≠ 0 := fun n => nz (by rw [hw,n,mul_zero])
      have mg := dv m hm
      rw [hw] at mg
      obtain ⟨t,ht⟩ := ((form_prime r).dvd_mul.mp mg).resolve_left
        (fun ml => ne (hu.same (dl m hm) (dl l hl) ml).symm)
      have nt : t ≠ 0 := fun n => nw (by rw [ht,n,mul_zero])
      have rem : (D \ {l,m}).Nonempty := by
        apply card_pos.mp
        have := card_sdiff_add_card_inter D {l,m}
        have b0 := card_le_card (inter_subset_right (s₁ := D) (s₂ := {l,m}))
        rw [card_pair ne] at b0
        omega
      obtain ⟨k,hk⟩ := rem
      obtain ⟨kd,notin⟩ := mem_sdiff.mp hk
      simp only [mem_insert,mem_singleton,not_or] at notin
      have qk := dv k kd
      rw [hw,ht] at qk
      have pk := (hu k (dl k kd)).1
      have kt := ((form_prime pk).dvd_mul.mp qk).resolve_left
        (fun kl => notin.1 (hu.same (dl k kd) (dl l hl) kl))
      obtain ⟨z,hz⟩ := ((form_prime pk).dvd_mul.mp kt).resolve_left
        (fun km => notin.2 (hu.same (dl k kd) (dl m hm) km))
      have nz' : z ≠ 0 := fun n => nt (by rw [hz,n,mul_zero])
      have bd := (mem_restrictTotalDegree _ _ _).mp q.2.property
      rw [hw,totalDegree_mul_of_isDomain (form_ne_zero p) nw,form_deg p,ht,
        totalDegree_mul_of_isDomain (form_ne_zero r) nt,form_deg r,hz,
        totalDegree_mul_of_isDomain (form_ne_zero pk) nz',form_deg pk] at bd
      omega
    rw [a,mul_zero,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space] at big
  have sur : Function.Surjective (samples Z 7) := by
    intro g
    obtain ⟨q,hq⟩ := interpolation_onto h (fun p => if hp : p.val ∈ Z then g ⟨p.val,hp⟩ else 0)
    refine ⟨q,?_⟩
    ext p
    have m := congrFun hq ⟨p.val,za p.property⟩
    simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,dif_pos p.property] using m
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 7)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  change Z.card ≤ 24
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
section
namespace XMGascaFaces
open Finset
def indicator (i r : ℕ) : ℕ := if r = i then 1 else 0
def penalty (r : ℕ) : ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
lemma penalty_bound (r : ℕ) (le : r ≤ 7) : r*r + 3*r ≤ 14 + penalty r := by
  interval_cases r <;> decide
variable {β : Type*} (X : Finset β) (r : β → ℕ)
def number (i : ℕ) := (X.filter (fun x => r x = i)).card
lemma sum_indicator (i : ℕ) :
    (∑ x ∈ X, indicator i (r x)) = number X r i := by
  simp [indicator,number]
lemma sum_penalty :
    (∑ x ∈ X, penalty (r x)) = 4*number X r 3 + 14*number X r 4 + 26*number X r 5 +
       40*number X r 6 + 56*number X r 7 := by
  simp only [penalty,sum_add_distrib,← mul_sum,sum_indicator]
lemma second_moment {t : ℕ} (size : X.card = 36) (total : ∑ x ∈ X, r x = 6*t) :
    t*t ≤ ∑ x ∈ X, r x*r x := by
  have h : ∀ x ∈ X, 12*t*r x ≤ 36*(r x*r x) + t*t := by
    intro x _
    have hx : (12:ℤ)*t*r x ≤ 36*((r x : ℤ)*r x) + (t : ℤ)*t := by
      nlinarith only [sq_nonneg ((6:ℤ)*(r x)-t)]
    exact_mod_cast hx
  have le := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,total] at le
  nlinarith only [le]
end XMGascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
def valency (L : Finset (Finset Point)) (x : Point) : ℕ :=
  (L.filter fun l => x ∈ l).card
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaArr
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
end XMGascaArr
end
section
namespace XMGascaArr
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
lemma _root_.XMGascaArr.Arrangement.good {L : Finset Vec} (h : Arrangement L) : Good L := ⟨h.ne_zero, h.distinct⟩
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
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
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
    exact XMGascaBudget.pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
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
theorem weighted (face : FaceInequality) {L : Finset Vec} (dis : Distinct L)
    (big : 20 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 7) :
    ∑ S ∈ vertices L, penalty S.card + 14 + L.card ≤ L.card * L.card := by
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 7 := by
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
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 6 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := face L arr
  have e : 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) +
      ∑ S ∈ vertices L, (penalty S.card : ℤ) + ∑ S ∈ vertices L, (S.card : ℤ) =
      ∑ S ∈ vertices L, (S.card : ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p, e, f]
theorem indexed {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j) :
    ∑ i ∈ I, penalty (f i).card ≤ ∑ S ∈ V, penalty S.card := by
  have e : ∑ i ∈ I, penalty (f i).card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card := by
    refine (sum_filter_of_ne fun i _ ne => ?_).symm
    by_contra lt
    have : (f i).card < 2 := not_le.mp lt
    generalize (f i).card = j at this ne
    interval_cases j <;> exact ne (by decide)
  have im : ∑ S ∈ (I.filter fun i => 2 ≤ (f i).card).image f, penalty S.card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e, ← im]
  refine sum_le_sum_of_subset fun S hS => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
def nodeForm (p : Point) : Vec := ![p.1, p.2, 1]
def lineForm (u : Equation) : Vec := ![u.1, u.2.1, u.2.2]
theorem nodeForm_ne (p : Point) : nodeForm p ≠ 0 := fun h => one_ne_zero (congrFun h 2)
theorem nodeForm_inj : Function.Injective nodeForm := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)
theorem lineForm_node (u : Equation) (p : Point) : lineForm u ⬝ᵥ nodeForm p = 0 ↔ through u p := by
  simp [lineForm, nodeForm, through, add_assoc]
theorem nodes_distinct (A : Finset Point) : Distinct (A.image nodeForm) := by
  intro l hl m hm ne
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  obtain ⟨q, _, rfl⟩ := mem_image.mp hm
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 : a * p.1 + b * q.1 = 0 := by simpa [nodeForm] using congrFun h 0
  have h1 : a * p.2 + b * q.2 = 0 := by simpa [nodeForm] using congrFun h 1
  have h2 : a + b = 0 := by simpa [nodeForm] using congrFun h 2
  have hb : b = -a := by linarith only [h2]
  subst hb
  have a0 : a = 0 := by
    by_contra na
    refine ne (congrArg nodeForm (Prod.ext ?_ ?_))
    · exact mul_left_cancel₀ na (by linarith only [h0])
    · exact mul_left_cancel₀ na (by linarith only [h1])
  simp [a0]
theorem node_pencil (A : Finset Point) (u : Equation) :
    pencil (A.image nodeForm) (lineForm u) = (lineSet A u).image nodeForm := by
  unfold pencil lineSet
  rw [filter_image]
  congr 1
  exact filter_congr fun p _ => by rw [dotProduct_comm, lineForm_node]
theorem incidence_budget_seven (face : FaceInequality) {A : Finset Point} (h : IsGC 7 A)
    (cap : Capped A 7) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card + 28*(linesOf A 7).card ≤ 623 := by
  have size : (A.image nodeForm).card = 36 := by
    rw [card_image_of_injective _ nodeForm_inj, h.1]
  have w := weighted face (nodes_distinct A) (by omega) (by
    intro x nx
    have ex : x = lineForm (x 0, x 1, x 2) := by
      ext i; fin_cases i <;> rfl
    rw [ex, node_pencil, card_image_of_injective _ nodeForm_inj]
    by_cases g : proper (x 0, x 1, x 2)
    · exact cap _ g
    · obtain ⟨a, b⟩ := not_or.mp g
      have a : x 0 = 0 := not_not.mp a
      have b : x 1 = 0 := not_not.mp b
      have c : x 2 ≠ 0 := fun c => nx (by ext i; fin_cases i <;> assumption)
      have em : lineSet A (x 0, x 1, x 2) = ∅ :=
        filter_eq_empty_iff.mpr fun p _ t => c (by simpa [through, a, b] using t)
      rw [em]; decide)
  have i := indexed (I := traces A) (f := fun l => l.image nodeForm) (V := vertices (A.image nodeForm))
    (fun l hl two => by
      obtain ⟨u, g, rfl⟩ := trace_mem.mp hl
      rw [← node_pencil] at two ⊢
      refine pencil_vertex (fun z => ?_) two
      rcases g with g | g
      · exact g (congrFun z 0)
      · exact g (congrFun z 1))
    (fun l _ m _ _ e => image_injective nodeForm_inj e)
  simp only [card_image_of_injective _ nodeForm_inj] at i
  rw [sum_penalty] at i
  change 4*(linesOf A 3).card + 14*(linesOf A 4).card + 26*(linesOf A 5).card +
    40*(linesOf A 6).card + 56*(linesOf A 7).card ≤ _ at i
  rw [size] at w
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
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
end XMGascaBudget
end


section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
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
  have w := weightedEight XMGascaArr.faceInequality dis (by omega) (by
    intro x nx
    by_cases d : ∃ l ∈ T, ∃ k ∈ T, l ≠ k ∧ v l ⬝ᵥ x = 0 ∧ v k ⬝ᵥ x = 0 ∧ ∃ p, p ∈ l ∧ p ∈ k
    · obtain ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩ := d
      have pa := (good l hl).1.sub pl
      have e : pencil (T.image v) x = pencil (T.image v) (nodeForm p) :=
        XMGascaBudget.pencil_unique dis nx (nodeForm_ne p) (fun e => ne (inj hl hk e))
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

end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem tangent_twelve {A : Finset Point} (h : IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card) :
    12 * (∑ l ∈ T, l.card) + 14 + T.card ≤ T.card * T.card + 1224 ∧
    (12 * (∑ l ∈ T, l.card) + 14 + T.card = T.card * T.card + 1224 →
      ∀ p ∈ A, valency T p = 4 ∨ valency T p = 5) := by
  obtain ⟨cap,face⟩ := dual_eight h good many
  have total : ∑ x ∈ A, valency T x = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have bound (p) (hp : p ∈ A) : 12 * valency T p ≤ 34 + weight (valency T p) := by
    have b := cap p hp
    generalize valency T p = j at *
    interval_cases j <;> decide
  constructor
  · have s := sum_le_sum bound
    rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at s
    omega
  · intro e p hp
    by_contra! bad
    have strict : 12 * valency T p < 34 + weight (valency T p) := by
      have b := cap p hp
      generalize valency T p = j at bad b ⊢
      interval_cases j <;> first | decide | omega
    have s := sum_lt_sum bound ⟨p,hp,strict⟩
    rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at s
    omega

theorem extend_rich {A : Finset Point} (h : IsGC 7 A)
    {C E F : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C)
    (size : 3 ≤ E.card + F.card) :
    let d := 20 + E.card + F.card
    let N := (∑ l ∈ C, l.card) + 6*E.card + 5*F.card
    12*N + 14 + d ≤ d*d + 1224 ∧
    (12*N + 14 + d = d*d + 1224 →
      ∀ p ∈ A, valency (C ∪ E ∪ F) p = 4 ∨ valency (C ∪ E ∪ F) p = 5) := by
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
  have r := tangent_twelve h good (by rw [sn]; unfold d; omega)
  rwa [sn,ss] at r

theorem rich_profiles {A : Finset Point} (h : IsGC 7 A)
    {C E F : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C)
    {t : ℕ} (total : ∑ l ∈ C, l.card = 120+t) (small : t ≤ 3) :
    E.card ≤ 5 ∧ t + E.card ≤ 6 ∧
    (6 ≤ t + E.card → E.card + F.card ≤ 4) ∧
    (5 ≤ t + E.card → E.card + F.card ≤ 6) ∧
    (4 ≤ t + E.card → E.card + F.card ≤ 7) ∧
    (t + E.card = 5 → E.card + F.card = 6 →
      ∀ p ∈ A, valency (C ∪ E ∪ F) p = 4 ∨ valency (C ∪ E ∪ F) p = 5) := by
  have run (i j : ℕ) (le : i ≤ E.card) (lf : j ≤ F.card) (lo : 3 ≤ i+j) :
      12*(120+t+6*i+5*j) + 14 + (20+i+j) ≤ (20+i+j)*(20+i+j) + 1224 := by
    obtain ⟨U,u,us⟩ := exists_subset_card_eq le
    obtain ⟨V,v,vs⟩ := exists_subset_card_eq lf
    have a := (extend_rich h car many (E := U) (F := V)
      (fun l hl => six l (u hl)) (fun l hl => five l (v hl)) (by omega)).1
    rwa [us,vs,total] at a
  have test (n : ℕ) (lo : 3 ≤ n) (len : E.card ≤ n) (le : n ≤ E.card + F.card) :
      12*(120+t+E.card+5*n)+14+(20+n) ≤ (20+n)*(20+n)+1224 := by
    have a := run E.card (n-E.card) le_rfl (by omega) (by omega)
    rw [show 20 + E.card + (n-E.card) = 20+n by omega] at a
    omega
  have m : E.card ≤ 5 := by
    by_contra! no
    have := run 6 0 (by omega) (by omega) (by decide)
    omega
  have s : t + E.card ≤ 6 := by
    by_contra! no
    by_cases e : E.card = 5
    · have := run 5 0 (by omega) (by omega) (by decide)
      omega
    have := run 4 0 (by omega) (by omega) (by decide)
    omega
  refine ⟨m,s,?_,?_,?_,?_⟩
  · intro big
    by_contra! no
    have := test 5 (by decide) m no
    omega
  · intro big
    by_contra! no
    have := test 7 (by decide) (by omega) no
    omega
  · intro big
    by_contra! no
    have := test 8 (by decide) (by omega) no
    omega
  · intro paid size
    apply (extend_rich h car many six five (by omega)).2
    rw [total,show 20+E.card+F.card = 26 by omega]
    omega

end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem inc_paid (c b : ℕ) (cap : c+b ≤ 8) (lo : 3 ≤ c)
    (Z U : Prop) [Decidable Z] [Decidable U] (z : Z → 4 ≤ c) (u : b ≠ 0 → U) :
    12*(c+b) + 2*(4 + if Z then b else 0) ≤
      34 + weight (c+b) + 2*c + 2*(if U then 1 else 0) := by
  have w : 12*(c+b)+2*((4-(c+b))+((c+b)-5)) ≤ 34+weight (c+b) := by
    generalize c+b = d at cap ⊢
    interval_cases d <;> decide
  split_ifs <;> grind

theorem inc_lower {A Z : Finset Point} (h : IsGC 7 A)
    {C E : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20) (cost : ∑ l ∈ C, l.card = 120)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (size : E.card = 5) (za : Z ⊆ A)
    (base : ∀ p ∈ A, 3 ≤ valency C p) (core : ∀ p ∈ Z, 4 ≤ valency C p) :
    19 + (∑ l ∈ E, (l ∩ Z).card) ≤ (E.biUnion id).card := by
  have good : ∀ l ∈ C ∪ E, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with m|m
    · exact car l m
    exact ⟨(six l m).1,by rw [(six l m).2.1];decide⟩
  have dis : Disjoint C E := disjoint_left.mpr fun l hl kl => (six l kl).2.2 hl
  have sz : (C ∪ E).card = 25 := by rw [card_union_of_disjoint dis,many,size]
  obtain ⟨cap,face⟩ := dual_eight h good (by omega)
  have aux (p : Point) : valency (C ∪ E) p = valency C p + valency E p := by
    unfold valency
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
  let U := E.biUnion id
  have ua : U ⊆ A := biUnion_subset.mpr fun l hl => (six l hl).1.sub
  have paid (p : Point) (hp : p ∈ A) :
      12*valency (C ∪ E) p + 2*(4 + if p ∈ Z then valency E p else 0) ≤
      34 + weight (valency (C ∪ E) p) + 2*valency C p + 2*(if p ∈ U then 1 else 0) := by
    have k := cap p hp
    rw [aux] at k ⊢
    refine inc_paid _ _ k (base p hp) _ _ (core p) ?_
    intro non
    obtain ⟨l,m⟩ := card_pos.mp (Nat.pos_of_ne_zero non)
    exact mem_biUnion.mpr ⟨l,mem_filter.mp m⟩
  have sums (T : Finset (Finset Point)) (t : T ⊆ C ∪ E) :
      ∑ x ∈ A, valency T x = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l (t hl)).1.sub)
  have vz : ∑ x ∈ A, (if x ∈ Z then valency E x else 0) = ∑ l ∈ E, (l ∩ Z).card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr za]
    exact FourFam.occ E Z
  have vu : ∑ x ∈ A, (if x ∈ U then 1 else 0) = U.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ua,sum_const,smul_eq_mul,mul_one]
  have ec : ∑ l ∈ E, l.card = 30 := by
    rw [sum_congr rfl (g := fun _ => 6) fun l hl => (six l hl).2.1,sum_const,smul_eq_mul,size]
  have s := sum_le_sum paid
  simp only [sum_add_distrib,← mul_sum,vz,vu,sum_const,smul_eq_mul,h.1,
    sums (C ∪ E) (Subset.refl _),sums C subset_union_left,sum_union dis,cost,ec] at s
  rw [sz] at face
  change 19 + _ ≤ U.card
  omega

end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical

theorem inc_family_bound {A U : Finset Point}
    {G : Finset (Finset (Finset Point))} (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ua : U ⊆ A) (grid : ∀ R ∈ G, (R.biUnion id ∩ U).card ≤ 24) :
    let Z := A \ G.biUnion fun R => A \ R.biUnion id
    (∀ p ∈ A, 3 ≤ valency (G.biUnion id) p) ∧
    (∀ p ∈ Z, 4 ≤ valency (G.biUnion id) p) ∧
    3*U.card + (U ∩ Z).card ≤ 96 := by
  intro Z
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
  have low (p) (hp : p ∈ A) : 3 + (if p ∈ Z then 1 else 0) ≤ v p := by
    let W := G.filter fun R => p ∉ R.biUnion id
    have cnt : v p + W.card = 4 := (card_filter_add_card_filter_not ..).trans g
    have miss (R) (hr : R ∈ W) : p ∈ A \ R.biUnion id := mem_sdiff.mpr ⟨hp,(mem_filter.mp hr).2⟩
    split
    · rename_i pz
      have e : W = ∅ := eq_empty_of_forall_notMem fun R hr =>
        (mem_sdiff.mp pz).2 (mem_biUnion.mpr ⟨R,(mem_filter.mp hr).1,miss R hr⟩)
      rw [e,card_empty] at cnt
      omega
    have s : W.card ≤ 1 := by
      refine card_le_one.mpr fun R hr Q hq => ?_
      by_contra ne
      exact disjoint_left.mp (apart R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 ne)
        (miss R hr) (miss Q hq)
    omega
  refine ⟨fun p hp => le_trans (by have := low p hp; omega : 3 ≤ v p) (car p),?_,?_⟩
  · intro p hp
    have := low p (mem_sdiff.mp hp).1
    rw [if_pos hp] at this
    exact this.trans (car p)
  · have bound := sum_le_sum fun p hp => low p (ua hp)
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter] at bound
    have all : ∑ p ∈ U, v p = ∑ R ∈ G, (R.biUnion id ∩ U).card := by
      unfold v
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [← sum_filter]
      rw [filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,inter_comm]
    simp only [sum_const,smul_eq_mul,mul_one,all] at bound
    have total := sum_le_sum grid
    rw [sum_const,smul_eq_mul,g] at total
    omega

theorem inc_tight {A Z : Finset Point} (gc : IsGC 7 A)
    {C E F : Finset (Finset Point)} (car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card)
    (many : C.card = 20) (cost : ∑ l ∈ C, l.card = 120)
    (six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C)
    (five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C)
    (size : E.card = 5) (za : Z ⊆ A)
    (base : ∀ p ∈ A, 3 ≤ valency C p) (core : ∀ p ∈ Z, 4 ≤ valency C p)
    (grid : 3*(E.biUnion id).card + (E.biUnion id ∩ Z).card ≤ 96)
    (full : 10 ≤ ∑ l ∈ E, (l ∩ Z).card) :
    (E.biUnion id).card = 29 ∧ (E.biUnion id ∩ Z).card = 9 ∧ F = ∅ := by
  let U := E.biUnion id
  have lower := inc_lower gc car many cost six size za base core
  have ext : U \ Z ⊆ E.biUnion fun l => l \ Z := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨pl,miss⟩⟩
  have low := (card_le_card ext).trans card_biUnion_le
  have total : (∑ l ∈ E, (l \ Z).card) + (∑ l ∈ E, (l ∩ Z).card) = 30 := by
    rw [← sum_add_distrib,sum_congr rfl (g := fun _ => 6) fun l hl =>
      (card_sdiff_add_card_inter l Z).trans (six l hl).2.1,sum_const,smul_eq_mul,size]
  have bal := card_sdiff_add_card_inter U Z
  change 3*U.card + (U ∩ Z).card ≤ 96 at grid
  change 19 + _ ≤ U.card at lower
  have count : (U ∩ Z).card = 9 := by omega
  refine ⟨show U.card = 29 by omega,count,?_⟩
  by_contra nz
  obtain ⟨_,_,_,lim,_,sat⟩ := rich_profiles gc car many six five (t := 0) cost (by decide)
  have m : E.card + F.card = 6 := by
    have := lim (by omega)
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr nz)
    omega
  have dis : Disjoint C E := disjoint_left.mpr fun l hl kl => (six l kl).2.2 hl
  have cap (p : Point) (hp : p ∈ Z) : valency E p ≤ if p ∈ U then 1 else 0 := by
    split
    · have w := core p hp
      have s := sat (by omega) m p (za hp)
      have i : valency C p + valency E p ≤ valency (C ∪ E ∪ F) p := by
        unfold valency
        rw [← card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..)),← filter_union]
        exact card_le_card (filter_subset_filter _ subset_union_left)
      omega
    · rename_i miss
      by_contra! pos
      obtain ⟨l,m⟩ := card_pos.mp pos
      exact miss (mem_biUnion.mpr ⟨l,mem_filter.mp m⟩)
  have r := sum_le_sum cap
  unfold valency at r
  rw [FourFam.occ,← sum_filter,filter_mem_eq_inter,inter_comm Z U,sum_const,smul_eq_mul,mul_one] at r
  omega

end OMA.S_g_gasca_maeztu_7.XM
end


section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical

/-- If five exterior sixes each meet the core twice, they cover precisely
29 nodes, of which nine lie in the core. There are then no exterior fives. -/
theorem inc_rigidity {A : Finset Point} (gc : IsGC 7 A)
    {G : Finset (Finset (Finset Point))} (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top : (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 123) :
    let Z := A \ G.biUnion fun R => A \ R.biUnion id
    let E := linesOf A 6 \ G.biUnion id
    E.card = 5 → 10 ≤ ∑ l ∈ E, (l ∩ Z).card →
    (E.biUnion id).card = 29 ∧ (E.biUnion id ∩ Z).card = 9 ∧
    linesOf A 5 \ G.biUnion id = ∅ := by
  intro Z E size full
  let N := ∑ R ∈ G, ∑ l ∈ R, l.card
  have pd : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := sep
  have many : (G.biUnion id).card = 20 := by
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => 5) fun R hR => (good R hR).2.1,
      sum_const, smul_eq_mul, g]
  have low : 120 ≤ N := by
    have s := sum_le_sum (s := G) (f := fun _ => 30) (g := fun R => ∑ l ∈ R, l.card)
      (fun R hR => (good R hR).2.2.ge.trans card_biUnion_le)
    rw [sum_const, smul_eq_mul, g] at s
    exact s
  have car : ∀ l ∈ G.biUnion id, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    obtain ⟨R,hR,r⟩ := mem_biUnion.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (card_le_card sdiff_subset)⟩
  have out (k : ℕ) : ∀ l ∈ linesOf A k \ G.biUnion id,
      IsLine A l ∧ l.card = k ∧ l ∉ G.biUnion id := by
    intro l hl
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hl
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,ne⟩
  have eq : ∑ l ∈ G.biUnion id, l.card = N := by rw [sum_biUnion pd]; rfl
  change N ≤ 123 at top
  have cost : ∑ l ∈ G.biUnion id, l.card = 120 := by
    have lim := (rich_profiles gc car many (out 6) (out 5) (t := N-120)
      (by rw [eq]; omega) (by omega)).2.2.1
    change 6 ≤ N-120+E.card → E.card + _ ≤ 4 at lim
    omega
  have sub : E.biUnion id ⊆ A := biUnion_subset.mpr fun l hl => (out 6 l hl).1.sub
  obtain ⟨base,core,grid⟩ := inc_family_bound g sep apart sub (by
    intro R hr
    exact fives_bound gc (good R hr).2.1 size (good R hr).1 (fun l hl => (out 6 l hl).1)
      (disjoint_left.mpr fun l lr le => (out 6 l le).2.2 (mem_biUnion.mpr ⟨R,hr,lr⟩)))
  exact inc_tight gc car many cost (out 6) (out 5) size (Z := Z)
    sdiff_subset base core grid full

end OMA.S_g_gasca_maeztu_7.XM
end
end

section
section
namespace XMGascaArr.Face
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

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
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

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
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

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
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

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

theorem opp_sign (C : Finset Vec) {k : Vec} (hk : k ∈ L) :
    sg (L \ C) k = -sg C k := by
  by_cases ck : k ∈ C <;> simp [sg, hk, ck]

theorem opp_opp (sub : C ⊆ L) : L \ (L \ C) = C := by
  ext k
  by_cases ck : k ∈ C
  · simp [ck, sub ck]
  · simp [ck]

theorem opp_mem (hC : C ∈ T L) : L \ C ∈ T L := by
  obtain ⟨_,x,hx⟩ := mem_T.mp hC
  refine mem_T.mpr ⟨sdiff_subset,-x,?_⟩
  intro k hk
  rw [opp_sign C hk, dotProduct_neg, neg_mul_neg]
  exact hx k hk

theorem opp_fl (C : Finset Vec) {l : Vec} (hl : l ∈ L) :
    fl (L \ C) l = L \ fl C l := by
  ext k
  by_cases e : k = l
  · subst k
    simp [mem_fl, hl]
  · simp [mem_fl, e]

theorem opp_walls (sub : C ⊆ L) : walls L (L \ C) = walls L C := by
  ext l
  rw [mem_walls,mem_walls]
  refine and_congr_right fun hl => ?_
  rw [opp_fl C hl]
  exact ⟨fun h => by
    have z := opp_mem h
    rwa [opp_opp (fl_sub sub hl)] at z, opp_mem⟩

theorem opp_dbl_sub (L C : Finset Vec) : dbl L C ⊆ dbl L (L \ C) := by
  intro S hs
  obtain ⟨two,x,nx,rfl,hx⟩ := mem_dbl.mp hs
  refine mem_dbl.mpr ⟨two,-x,neg_ne_zero.mpr nx,?_,?_⟩
  · ext k
    simp only [mem_pencil, dotProduct_neg, neg_eq_zero]
  · intro k hk
    rw [opp_sign C hk, dotProduct_neg, neg_mul_neg]
    exact hx k hk

theorem opp_dbl (sub : C ⊆ L) : dbl L (L \ C) = dbl L C := by
  refine Subset.antisymm ?_ (opp_dbl_sub L C)
  have h := opp_dbl_sub L (L \ C)
  rwa [opp_opp sub] at h

theorem opp_send (sub : C ⊆ L) (l : Vec) : send L (L \ C) l = send L C l := by
  unfold send deg
  rw [opp_walls sub, opp_dbl sub]

theorem opp_quiet (sub : C ⊆ L) : quiet L (L \ C) = quiet L C := by
  unfold quiet
  rw [opp_walls sub]
  refine filter_congr fun l hl => ?_
  have m := (mem_walls.mp hl).1
  rw [opp_fl C m, opp_send (fl_sub sub m)]

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L : Finset Vec}

/-- Choose one line outside the two quiet walls, depending only on their
unordered pair. Its sign is constant under either quiet flip, but opposite
at the antipodal tope. The two halves therefore have equal size and one
half is itself a union of four-element orbits. -/
theorem quad_eight (arr : Arrangement L) (all : ∀ D ∈ T L, tight L D)
    (big : 3 ≤ L.card) :
    8 ∣ ((T L).filter fun C => (walls L C).card = 4).card := by
  have pick (Q : Finset Vec) : ∃ l : Vec, Q.card = 2 → l ∈ L ∧ l ∉ Q := by
    by_cases q : Q.card = 2
    · have n : ¬ L ⊆ Q := fun h => by have := card_le_card h; omega
      obtain ⟨l,m,u⟩ := not_subset.mp n
      exact ⟨l,fun _ => ⟨m,u⟩⟩
    · exact ⟨0,fun w => absurd w q⟩
  choose k hk using pick
  let U := (T L).filter fun C => (walls L C).card = 4
  let P (C : Finset Vec) := k (quiet L C) ∈ C
  have rep (C) (hC : C ∈ U) : k (quiet L C) ∈ L ∧ k (quiet L C) ∉ quiet L C := by
    obtain ⟨c,f⟩ := mem_filter.mp hC
    exact hk _ (quad_data arr all c f).1
  have stable : ∀ C ∈ U.filter P, ∀ a ∈ quiet L C, fl C a ∈ U.filter P := by
    intro C hc a ha
    obtain ⟨u,p⟩ := mem_filter.mp hc
    obtain ⟨c,f⟩ := mem_filter.mp u
    refine mem_filter.mpr ⟨mem_filter.mpr (quiet_next arr all c f ha),?_⟩
    unfold P
    rw [← quiet_same arr all c f ha]
    exact mem_fl.mpr (Or.inl ⟨p,fun e => (rep C u).2 (e.symm ▸ ha)⟩)
  have four : 4 ∣ (U.filter P).card :=
    orbit_four arr all _ (fun _ h => mem_filter.mp (mem_filter.mp h).1) stable
  have sub (C) (hc : C ∈ U) : C ⊆ L := (mem_T.mp (mem_filter.mp hc).1).1
  have opp (C) (hc : C ∈ U) : L \ C ∈ U ∧ (P (L \ C) ↔ ¬ P C) := by
    obtain ⟨c,f⟩ := mem_filter.mp hc
    refine ⟨mem_filter.mpr ⟨opp_mem c,(congrArg card (opp_walls (sub C hc))).trans f⟩,?_⟩
    unfold P
    rw [opp_quiet (sub C hc),mem_sdiff,and_iff_right (rep C hc).1]
  have eq : (U.filter P).card = (U.filter fun C => ¬ P C).card := by
    rw [card_eq_sum_ones,card_eq_sum_ones]
    refine sum_nbij' (L \ ·) (L \ ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro C hc
      obtain ⟨m,p⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨(opp C m).1,fun h => (opp C m).2.mp h p⟩
    · intro C hc
      obtain ⟨m,p⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨(opp C m).1,(opp C m).2.mpr p⟩
    · exact fun C h => opp_opp (sub C (mem_filter.mp h).1)
    · exact fun C h => opp_opp (sub C (mem_filter.mp h).1)
  change 8 ∣ U.card
  have n := card_filter_add_card_filter_not (s := U) P
  omega

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr
open Finset Face
open scoped Classical Matrix

theorem face_quad {L : Finset Vec} (arr : Arrangement L) (big : 3 ≤ L.card)
    (eq : (7 : ℤ) = ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ))) :
    7 * (vertices L).card = 7 + 2 * (∑ S ∈ vertices L, S.card) +
        2 * ((vertices L).filter (·.card = 2)).card ∧
      8 ∣ (2 * ((vertices L).filter (·.card = 2)).card + 1 - (vertices L).card) := by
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
  have four := quad_eight arr all big
  have count : ∑ C ∈ T L, (walls L C).card =
      3 * (T L).card + ((T L).filter fun C => (walls L C).card = 4).card := by
    rw [card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun C hc => ?_
    have := shape arr hc (all C hc)
    split <;> omega
  constructor <;> omega

end XMGascaArr
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix

theorem weighted_quad {L : Finset Vec} (dis : Distinct L)
    (big : 23 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8) :
    ∑ S ∈ vertices L, weight S.card + 14 + L.card ≤ L.card * L.card ∧
    (∑ S ∈ vertices L, weight S.card + 14 + L.card = L.card * L.card →
      7 * (vertices L).card = 7 + 2 * (∑ S ∈ vertices L, S.card) +
        2 * ((vertices L).filter (·.card = 2)).card ∧
      8 ∣ (2 * ((vertices L).filter (·.card = 2)).card + 1 - (vertices L).card)) := by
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
  apply face_quad arr (by omega)
  zify [q] at p eq
  linarith only [p, e, eq,f]

end XMGascaBudget
end
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}

/-- The chambers that can be accounted for by a defect in C.
A quadrilateral with four ordinary vertices is acceptable across the
diagonal, even if its two receiving sides are not both present. -/
noncomputable def debt (L C : Finset Vec) : Finset (Finset Vec) :=
  if tight L C then ∅ else
    (if 4 ≤ (walls L C).card then (quiet L C).image (fl C) else ∅) ∪
    (if ((walls L C).card ≠ 4 ∨ (dbl L C).card ≠ 4) ∧
        (busy L C).card + 2 ≤ (dbl L C).card then
      (dbl L C).image (symmDiff C) else ∅)

theorem sizeFacts (arr : Arrangement L) (hc : C ∈ T L) :
    3 ≤ (walls L C).card ∧ (dbl L C).card ≤ (walls L C).card ∧
    ((walls L C).card = (dbl L C).card → ∀ a ∈ walls L C, deg L C a = 2) := by
  have H := handshake arr.good hc
  have dl : ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le arr.good C (mem_walls.1 hl).1
  have hi := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul, H] at hi
  refine ⟨?_,by omega,?_⟩
  · by_contra h
    exact blocked (A := ∅) (B := walls L C) arr hc (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  intro eq l hl
  by_contra ne
  have s := sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sum_const,smul_eq_mul] at s
  omega

theorem debtPrice (arr : Arrangement L) (hc : C ∈ T L) :
    (walls L C).card + (debt L C).card +
      5 * ((dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14) ≤
    3 + (if tight L C ∧ (walls L C).card = 4 then 1 else 0) +
      5 * (5 * (walls L C).card + ∑ l ∈ walls L C, send L C l) := by
  obtain ⟨three,dl,_⟩ := sizeFacts arr hc
  have bd : (busy L C).card + (quiet L C).card = (walls L C).card :=
    card_filter_add_card_filter_not ..
  have pay := cell arr hc
  by_cases tc : tight L C
  · have s := shape arr hc tc
    rw [debt,if_pos tc,card_empty]
    by_cases four : (walls L C).card = 4
    · rw [if_pos ⟨tc,four⟩]; omega
    rw [if_neg (fun h => four h.2)]
    have : (walls L C).card = 3 := (s.resolve_right (fun h => four h.1)).1
    omega
  have ne := tc
  unfold tight at ne
  rw [busy_sum] at ne pay ⊢
  rw [debt, if_neg tc]
  have wu := card_image_le (s := quiet L C) (f := fl C)
  have du := card_image_le (s := dbl L C) (f := symmDiff C)
  have bc : (walls L C).card = 4 → (busy L C).card ≤ 2 := no_three_receivers arr hc
  split_ifs <;> apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (card_union_le ..) _) _) <;>
    (try simp only [card_empty]) <;> omega

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}


theorem extraDouble (arr : Arrangement L) (hc : C ∈ T L)
    {a b : Vec} (ab : a ≠ b) (wa : a ∈ quiet L C) (wb : b ∈ quiet L C)
    (da : deg L C a = 2) (db : deg L C b = 2) :
    (busy L C).card + 2 ≤ (dbl L C).card := by
  let R := insert a (insert b (busy L C))
  have nb : b ∉ busy L C := fun h => (mem_filter.mp wb).2 (mem_filter.mp h).2
  have na : a ∉ busy L C := fun h => (mem_filter.mp wa).2 (mem_filter.mp h).2
  have r : R.card = (busy L C).card + 2 := by
    unfold R
    rw [card_insert_of_notMem (by simp [ab,na]),card_insert_of_notMem nb]
  have sub : R ⊆ walls L C := by
    simp only [R,insert_subset_iff]
    exact ⟨(mem_filter.mp wa).1,(mem_filter.mp wb).1,filter_subset _ _⟩
  have d : ∀ l ∈ R, deg L C l = 2 := by
    intro l hl
    simp only [R,mem_insert] at hl
    rcases hl with rfl|rfl|h
    · exact da
    · exact db
    have := (mem_filter.mp h).2
    unfold send at this
    rw [deg_fl] at this
    split at this
    · rename_i hy; exact hy.2
    contradiction
  have sum := sum_le_sum_of_subset (f := deg L C) sub
  rw [sum_congr rfl d, sum_const, smul_eq_mul, r, handshake arr.good hc] at sum
  omega

theorem nearDebt (arr : Arrangement L) (hc : C ∈ T L) (four : (walls L C).card = 4)
    {a : Vec} (ha : a ∈ quiet L C) (da : deg L C a = 2)
    (n : ¬ tight L (fl C a)) : C ∈ debt L (fl C a) := by
  obtain ⟨wa,ns⟩ := mem_filter.mp ha
  obtain ⟨al,ht⟩ := mem_walls.mp wa
  have low := (sizeFacts arr ht).1
  have big : 4 ≤ (walls L (fl C a)).card := by
    by_contra! small
    exact ns (by simp [send,deg_fl,da,show (walls L (fl C a)).card = 3 by omega])
  rw [debt,if_neg n,if_pos big]
  refine mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_walls.mpr ⟨al,?_⟩,?_⟩,fl_fl ..⟩)
  · rwa [fl_fl]
  simp [fl_fl,send,four]

theorem farDebt (arr : Arrangement L) (hp : P ∈ T L)
    {a b : Vec} (ab : a ≠ b) (pair : ({a,b} : Finset Vec) ∈ dbl L P)
    (fa : (walls L (fl P a)).card = 4)
    (fb : (walls L (fl P b)).card = 4)
    (da : deg L P a = 2) (db : deg L P b = 2)
    (bad : ¬ ((walls L P).card = 4 ∧ ∀ l ∈ walls L P, deg L P l = 2)) :
    fl (fl P a) b ∈ debt L P := by
  have wa := dbl_walls arr.good hp pair (show a ∈ ({a,b} : Finset Vec) by simp)
  have wb := dbl_walls arr.good hp pair (show b ∈ ({a,b} : Finset Vec) by simp)
  have nt : ¬ tight L P := by
    intro t
    rcases shape arr hp t with ⟨tri,small⟩|⟨f,_,d⟩
    · have sub : ({a,b} : Finset Vec) ⊆ walls L P := by
        simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨wa,wb⟩
      have le := (sum_le_sum_of_subset (f := send L P) sub).trans small
      simp [sum_pair ab,send,tri,da,db] at le
    exact bad ⟨f,d⟩
  have nf : (walls L P).card ≠ 4 ∨ (dbl L P).card ≠ 4 := by
    by_contra! h
    exact bad ⟨h.1,(sizeFacts arr hp).2.2 (h.1.trans h.2.symm)⟩
  have e := extraDouble arr hp ab
    (mem_filter.mpr ⟨wa,by simp [send,fa]⟩)
    (mem_filter.mpr ⟨wb,by simp [send,fb]⟩) da db
  rw [debt,if_neg nt,if_pos (And.intro nf e)]
  refine mem_union_right _ (mem_image.mpr ⟨_,pair,?_⟩)
  ext k
  simp only [mem_symmDiff,mem_insert,mem_singleton,mem_fl]
  grind

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}

theorem thisQuad (arr : Arrangement L) (t : tight L C)
    (hc : C ∈ T L) (four : (walls L C).card = 4) :
    (quiet L C).card = 2 ∧ (quiet L C) ∈ dbl L C ∧
    ∀ a ∈ walls L C, deg L C a = 2 := by
  obtain ⟨_,small,degs⟩ := (shape arr hc t).resolve_left (by omega)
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

theorem quietStrong (arr : Arrangement L) (_hc : C ∈ T L)
    {a : Vec} (ha : a ∈ quiet L C) (da : deg L C a = 2)
    (t : tight L (fl C a)) :
    (walls L (fl C a)).card = 4 ∧ ∀ l ∈ walls L (fl C a), deg L (fl C a) l = 2 := by
  obtain ⟨wa,ns⟩ := mem_filter.mp ha
  rcases shape arr (mem_walls.mp wa).2 t with ⟨tri,_⟩|⟨four,_,degs⟩
  · exact False.elim (ns (by simp [send,deg_fl,da,tri]))
  exact ⟨four,degs⟩

theorem tightAccount (arr : Arrangement L) (hc : C ∈ T L)
    (tc : tight L C) (four : (walls L C).card = 4)
    (none : ¬ (∃ C a b, C ∈ T L ∧ ({a,b} : Finset Vec) ∈ dbl L C ∧
    (walls L C).card = 4 ∧ tight L C ∧
    (walls L (fl C a)).card = 4 ∧ tight L (fl C a) ∧
    (walls L (fl C b)).card = 4 ∧ tight L (fl C b) ∧
    (walls L (fl (fl C a) b)).card = 4 ∧
    ∀ l ∈ walls L (fl (fl C a) b), deg L (fl (fl C a) b) l = 2)) :
    C ∈ (T L).biUnion (debt L) := by
  obtain ⟨q,mem,deg0⟩ := thisQuad arr tc hc four
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp q
  have ha : a ∈ quiet L C := by rw [eq]; simp
  have hb : b ∈ quiet L C := by rw [eq]; simp
  have wa := (mem_filter.mp ha).1
  have wb := (mem_filter.mp hb).1
  have ta := (mem_walls.mp wa).2
  have tb := (mem_walls.mp wb).2
  by_cases qa : tight L (fl C a)
  case neg => exact mem_biUnion.mpr ⟨_,ta,nearDebt arr hc four ha (deg0 _ wa) qa⟩
  by_cases qb : tight L (fl C b)
  case neg => exact mem_biUnion.mpr ⟨_,tb,nearDebt arr hc four hb (deg0 _ wb) qb⟩
  obtain ⟨fa,da⟩ := quietStrong arr hc ha (deg0 _ wa) qa
  obtain ⟨fb,db⟩ := quietStrong arr hc hb (deg0 _ wb) qb
  let P := fl (fl C a) b
  have pa : fl P a = fl C b := by
    unfold P
    rw [flips C a b,fl_fl]
  have pb : fl P b = fl C a := fl_fl ..
  have cp : fl (fl P a) b = C := by rw [pa,fl_fl]
  have ma := dbl_fl mem ha
  have mb := dbl_fl mem hb
  have wba := dbl_walls arr.good ta ma hb
  have wab := dbl_walls arr.good tb mb ha
  have hp : P ∈ T L := (mem_walls.mp wba).2
  have pair : ({a,b} : Finset Vec) ∈ dbl L P := by rw [← eq]; exact dbl_fl ma hb
  have na : deg L P a = 2 := by rw [← deg_fl L P a,pa]; exact db _ wab
  have nb : deg L P b = 2 := by rw [← deg_fl L P b,pb]; exact da _ wba
  have bad : ¬ ((walls L P).card = 4 ∧ ∀ l ∈ walls L P, deg L P l = 2) := by
    intro h
    exact none ⟨C,a,b,hc,eq ▸ mem,four,tc,fa,qa,fb,qb,h⟩
  exact mem_biUnion.mpr ⟨P,hp,cp ▸ farDebt arr hp ab pair (by rwa [pa]) (by rwa [pb]) na nb bad⟩

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

noncomputable def activeQ (L C : Finset Vec) := (quiet L C).filter (fun a => deg L C a = 2)
noncomputable def finerDebt (L C : Finset Vec) : Finset (Finset Vec) :=
  if tight L C ∨ ((walls L C).card = 4 ∧ (dbl L C).card = 4) then ∅ else
    (if 4 ≤ (walls L C).card then (activeQ L C).image (fl C) else ∅) ∪
    (((dbl L C).filter (fun S => S ⊆ activeQ L C)).image (symmDiff C))

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}


def ordinaryFour (L C : Finset Vec) : Prop :=
  (walls L C).card = 4 ∧ ∀ l ∈ walls L C, deg L C l = 2

theorem nearFine (arr : Arrangement L) (hc : C ∈ T L) (four : (walls L C).card = 4)
    {a : Vec} (ha : a ∈ quiet L C) (da : deg L C a = 2)
    (n : ¬ ordinaryFour L (fl C a)) : C ∈ finerDebt L (fl C a) := by
  have nt : ¬ tight L (fl C a) := fun t => n (quietStrong arr hc ha da t)
  obtain ⟨wa,ns⟩ := mem_filter.mp ha
  obtain ⟨al,ht⟩ := mem_walls.mp wa
  have low := (sizeFacts arr ht).1
  have big : 4 ≤ (walls L (fl C a)).card := by
    by_contra! small
    exact ns (by simp [send,deg_fl,da,show (walls L (fl C a)).card = 3 by omega])
  have no : ¬ ((walls L (fl C a)).card = 4 ∧ (dbl L (fl C a)).card = 4) :=
    fun h => n ⟨h.1,(sizeFacts arr ht).2.2 (h.1.trans h.2.symm)⟩
  rw [finerDebt,if_neg (not_or.mpr ⟨nt,no⟩),if_pos big]
  refine mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_walls.mpr
    ⟨al,?_⟩,?_⟩,?_⟩,fl_fl ..⟩)
  · rwa [fl_fl]
  · simp [fl_fl,send,four]
  rwa [deg_fl]

theorem farFine (arr : Arrangement L) (hp : P ∈ T L)
    {a b : Vec} (ab : a ≠ b) (pair : ({a,b} : Finset Vec) ∈ dbl L P)
    (fa : (walls L (fl P a)).card = 4)
    (fb : (walls L (fl P b)).card = 4)
    (da : deg L P a = 2) (db : deg L P b = 2)
    (bad : ¬ ((walls L P).card = 4 ∧ ∀ l ∈ walls L P, deg L P l = 2)) :
    fl (fl P a) b ∈ finerDebt L P := by
  have wa := dbl_walls arr.good hp pair (show a ∈ ({a,b} : Finset Vec) by simp)
  have wb := dbl_walls arr.good hp pair (show b ∈ ({a,b} : Finset Vec) by simp)
  have nt : ¬ tight L P := by
    intro t
    rcases shape arr hp t with ⟨tri,small⟩|⟨f,_,d⟩
    · have sub : ({a,b} : Finset Vec) ⊆ walls L P := by
        simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨wa,wb⟩
      have le := (sum_le_sum_of_subset (f := send L P) sub).trans small
      simp [sum_pair ab,send,tri,da,db] at le
    exact bad ⟨f,d⟩
  have nf : (walls L P).card ≠ 4 ∨ (dbl L P).card ≠ 4 := by
    by_contra! h
    exact bad ⟨h.1,(sizeFacts arr hp).2.2 (h.1.trans h.2.symm)⟩
  have no : ¬ ((walls L P).card = 4 ∧ (dbl L P).card = 4) := by tauto
  rw [finerDebt,if_neg (not_or.mpr ⟨nt,no⟩)]
  have sub : ({a,b} : Finset Vec) ⊆ activeQ L P := by
    simp only [insert_subset_iff,singleton_subset_iff,activeQ,quiet,mem_filter]
    exact ⟨⟨⟨wa,by simp [send,fa]⟩,da⟩,⟨⟨wb,by simp [send,fb]⟩,db⟩⟩
  refine mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨pair,sub⟩,?_⟩)
  ext k
  simp only [mem_symmDiff,mem_insert,mem_singleton,mem_fl]
  grind

theorem fineAccount (arr : Arrangement L) (hc : C ∈ T L)
    (tc : tight L C) (four : (walls L C).card = 4)
    (none : ¬ (∃ C a b, C ∈ T L ∧ ({a,b} : Finset Vec) ∈ dbl L C ∧
    (walls L C).card = 4 ∧ (∀ l ∈ walls L C, deg L C l = 2) ∧
    (walls L (fl C a)).card = 4 ∧ (∀ l ∈ walls L (fl C a), deg L (fl C a) l = 2) ∧
    (walls L (fl C b)).card = 4 ∧ (∀ l ∈ walls L (fl C b), deg L (fl C b) l = 2) ∧
    (walls L (fl (fl C a) b)).card = 4 ∧
    ∀ l ∈ walls L (fl (fl C a) b), deg L (fl (fl C a) b) l = 2)) :
    C ∈ (T L).biUnion (finerDebt L) := by
  obtain ⟨q,mem,deg0⟩ := thisQuad arr tc hc four
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp q
  have ha : a ∈ quiet L C := by rw [eq]; simp
  have hb : b ∈ quiet L C := by rw [eq]; simp
  have wa := (mem_filter.mp ha).1
  have wb := (mem_filter.mp hb).1
  have ta := (mem_walls.mp wa).2
  have tb := (mem_walls.mp wb).2
  by_cases qa : ordinaryFour L (fl C a)
  case neg => exact mem_biUnion.mpr ⟨_,ta,nearFine arr hc four ha (deg0 _ wa) qa⟩
  by_cases qb : ordinaryFour L (fl C b)
  case neg => exact mem_biUnion.mpr ⟨_,tb,nearFine arr hc four hb (deg0 _ wb) qb⟩
  obtain ⟨fa,da⟩ := qa
  obtain ⟨fb,db⟩ := qb
  let P := fl (fl C a) b
  have pa : fl P a = fl C b := by
    unfold P
    rw [flips C a b,fl_fl]
  have pb : fl P b = fl C a := fl_fl ..
  have cp : fl (fl P a) b = C := by rw [pa,fl_fl]
  have ma := dbl_fl mem ha
  have mb := dbl_fl mem hb
  have wba := dbl_walls arr.good ta ma hb
  have wab := dbl_walls arr.good tb mb ha
  have hp : P ∈ T L := (mem_walls.mp wba).2
  have pair : ({a,b} : Finset Vec) ∈ dbl L P := by rw [← eq]; exact dbl_fl ma hb
  have na : deg L P a = 2 := by rw [← deg_fl L P a,pa]; exact db _ wab
  have nb : deg L P b = 2 := by rw [← deg_fl L P b,pb]; exact da _ wba
  have bad : ¬ ((walls L P).card = 4 ∧ ∀ l ∈ walls L P, deg L P l = 2) := by
    intro h
    exact none ⟨C,a,b,hc,eq ▸ mem,four,deg0,fa,da,fb,db,h⟩
  exact mem_biUnion.mpr ⟨P,hp,cp ▸ farFine arr hp ab pair (by rwa [pa]) (by rwa [pb]) na nb bad⟩

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}


noncomputable def targets (L P : Finset Vec) :=
  (dbl L P).filter fun S => S ⊆ activeQ L P ∧
    (∀ a ∈ S, ordinaryFour L (fl P a)) ∧ (walls L (symmDiff P S)).card = 4

noncomputable def reducedDebt (L P : Finset Vec) :=
  (finerDebt L P).filter fun C =>
    (walls L P).card = 3 → C ∈ (targets L P).image (symmDiff P)

theorem backFlip {a b : Vec} (ab : a ≠ b) :
    symmDiff P ({a,b} : Finset Vec) = fl (fl P a) b := by
  ext k
  simp only [mem_symmDiff,mem_insert,mem_singleton,mem_fl]
  grind

theorem nearReduce (arr : Arrangement L) (hc : C ∈ T L) (four : (walls L C).card = 4)
    {a : Vec} (ha : a ∈ quiet L C) (da : deg L C a = 2)
    (n : ¬ ordinaryFour L (fl C a)) : C ∈ reducedDebt L (fl C a) := by
  refine mem_filter.mpr ⟨nearFine arr hc four ha da n,fun tri => ?_⟩
  exact False.elim ((mem_filter.mp ha).2 (by simp [send,tri,deg_fl,da]))

theorem reducedAccount (arr : Arrangement L) (hc : C ∈ T L)
    (tc : tight L C) (four : (walls L C).card = 4)
    (none : ¬ (∃ C a b, C ∈ T L ∧ ({a,b} : Finset Vec) ∈ dbl L C ∧
    (walls L C).card = 4 ∧ (∀ l ∈ walls L C, deg L C l = 2) ∧
    (walls L (fl C a)).card = 4 ∧ (∀ l ∈ walls L (fl C a), deg L (fl C a) l = 2) ∧
    (walls L (fl C b)).card = 4 ∧ (∀ l ∈ walls L (fl C b), deg L (fl C b) l = 2) ∧
    (walls L (fl (fl C a) b)).card = 4 ∧
    ∀ l ∈ walls L (fl (fl C a) b), deg L (fl (fl C a) b) l = 2)) :
    C ∈ (T L).biUnion (reducedDebt L) := by
  obtain ⟨q,mem,deg0⟩ := thisQuad arr tc hc four
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp q
  have ha : a ∈ quiet L C := by rw [eq]; simp
  have hb : b ∈ quiet L C := by rw [eq]; simp
  have wa := (mem_filter.mp ha).1
  have wb := (mem_filter.mp hb).1
  have ta := (mem_walls.mp wa).2
  have tb := (mem_walls.mp wb).2
  by_cases qa : ordinaryFour L (fl C a)
  case neg => exact mem_biUnion.mpr ⟨_,ta,nearReduce arr hc four ha (deg0 _ wa) qa⟩
  by_cases qb : ordinaryFour L (fl C b)
  case neg => exact mem_biUnion.mpr ⟨_,tb,nearReduce arr hc four hb (deg0 _ wb) qb⟩
  obtain ⟨fa,da⟩ := qa
  obtain ⟨fb,db⟩ := qb
  let P := fl (fl C a) b
  have pa : fl P a = fl C b := by
    unfold P
    rw [flips C a b,fl_fl]
  have pb : fl P b = fl C a := fl_fl ..
  have cp : fl (fl P a) b = C := by rw [pa,fl_fl]
  have ma := dbl_fl mem ha
  have mb := dbl_fl mem hb
  have wba := dbl_walls arr.good ta ma hb
  have wab := dbl_walls arr.good tb mb ha
  have hp : P ∈ T L := (mem_walls.mp wba).2
  have pair : ({a,b} : Finset Vec) ∈ dbl L P := by rw [← eq]; exact dbl_fl ma hb
  have na : deg L P a = 2 := by rw [← deg_fl L P a,pa]; exact db _ wab
  have nb : deg L P b = 2 := by rw [← deg_fl L P b,pb]; exact da _ wba
  have bad : ¬ ((walls L P).card = 4 ∧ ∀ l ∈ walls L P, deg L P l = 2) := by
    intro h
    exact none ⟨C,a,b,hc,eq ▸ mem,four,deg0,fa,da,fb,db,h⟩
  refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨cp ▸ farFine arr hp ab pair
    (by rwa [pa]) (by rwa [pb]) na nb bad,fun _ => ?_⟩⟩
  have sc : symmDiff P ({a,b} : Finset Vec) = C := (backFlip ab).trans cp
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨pair,?_,?_,by rwa [sc]⟩,sc⟩
  · have pa' := dbl_walls arr.good hp pair (show a ∈ ({a,b} : Finset Vec) by simp)
    have pb' := dbl_walls arr.good hp pair (show b ∈ ({a,b} : Finset Vec) by simp)
    simp only [insert_subset_iff,singleton_subset_iff,activeQ,quiet,mem_filter]
    exact ⟨⟨⟨pa',by simp [send,pa,fb]⟩,na⟩,⟨⟨pb',by simp [send,pb,fa]⟩,nb⟩⟩
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · rw [pa]; exact ⟨fb,db⟩
  rw [pb]; exact ⟨fa,da⟩

end XMGascaArr.Face
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L P : Finset Vec}

theorem triOpp (arr : Arrangement L) (hp : P ∈ T L) (tri : (walls L P).card = 3)
    {a b c : Vec} (h : walls L P = {a,b,c}) (_full : (dbl L P).card = 3)
    (t : tight L (fl P a)) (f : (walls L (fl P a)).card = 4) :
    (walls L (fl (fl P a) b)).card = 3 ∨ (walls L (fl (fl P a) c)).card = 3 := by
  obtain ⟨al,hq⟩ := mem_walls.mp (show a ∈ walls L P by rw [h]; simp)
  obtain ⟨_,size,degs⟩ := (shape arr hq t).resolve_left (by omega)
  have wa : a ∈ walls L (fl P a) := mem_walls.mpr ⟨al, by rwa [fl_fl]⟩
  have da := degs a wa
  rw [deg_fl] at da
  have sa : send L (fl (fl P a) a) a = 1 := by simp [fl_fl,send,tri,da]
  obtain ⟨d,hd,ne⟩ := exists_mem_ne (show 1 < (busy L (fl P a)).card by omega) a
  obtain ⟨wd,sd⟩ := mem_filter.mp hd
  have ad := adjacent arr hq f wa wd ne.symm sa sd
  have flip := dbl_fl ad (show a ∈ ({a,d} : Finset Vec) by simp)
  rw [fl_fl] at flip
  have dp : d ∈ walls L P := dbl_walls arr.good hp flip (by simp)
  rw [h,mem_insert,mem_insert,mem_singleton] at dp
  have sz : (walls L (fl (fl P a) d)).card = 3 := by
    unfold send at sd
    split at sd
    · rename_i hit; exact hit.1
    contradiction
  rcases dp.resolve_left ne with e|e
  · exact Or.inl (e ▸ sz)
  · exact Or.inr (e ▸ sz)

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b x y z : Vec}

lemma qg_diff (ab : ({a,b} : Finset Vec) ∈ dbl L C) : a ≠ b := by
  intro e
  have h := (mem_dbl.mp ab).1
  simp [e] at h

lemma qg_symm (ab : ({a,b} : Finset Vec) ∈ dbl L C) :
    ({b,a} : Finset Vec) ∈ dbl L C := by rwa [pair_comm]

lemma qg_degree (arr : Arrangement L) (hc : C ∈ T L)
    (f : (walls L C).card = 4) (t : tight L C) :
    ∀ l ∈ walls L C, deg L C l = 2 :=
  ((shape arr hc t).resolve_left (by omega)).2.2

lemma qg_corner (arr : Arrangement L) (hc : C ∈ T L)
    (f : (walls L C).card = 4) (t : tight L C)
    (ab : ({a,b} : Finset Vec) ∈ dbl L C) :
    ∃ c, b ≠ c ∧ ({a,c} : Finset Vec) ∈ dbl L C := by
  obtain ⟨m,n,_,_,mn,am,an⟩ := nbrs (qg_degree arr hc f t a (dbl_walls arr.good hc ab (by simp)))
  by_cases bm : b = m
  · exact ⟨n,bm.symm ▸ mn,an⟩
  exact ⟨m,bm,am⟩

lemma qg_two (ab : ({a,b} : Finset Vec) ∈ dbl L C)
    (ax : ({a,x} : Finset Vec) ∈ dbl L C) (bx : b ≠ x)
    (d : deg L C a = 2) (ay : ({a,y} : Finset Vec) ∈ dbl L C) :
    y = b ∨ y = x := by
  have ne : ({a,b} : Finset Vec) ≠ {a,x} := by
    intro h
    have m : b ∈ ({a,b} : Finset Vec) := by simp
    rw [h] at m
    simp [bx,(qg_diff ab).symm] at m
  have eq : (dbl L C).filter (a ∈ ·) = {{a,b},{a,x}} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨ab,by simp⟩,ax,by simp⟩
    · rw [card_pair ne]
      exact d.le
  have hy : ({a,y} : Finset Vec) ∈ (dbl L C).filter (a ∈ ·) :=
    mem_filter.mpr ⟨ay,by simp⟩
  have m : y ∈ ({a,y} : Finset Vec) := by simp
  rw [eq,mem_insert,mem_singleton] at hy
  rcases hy with h|h
  · rw [h] at m
    exact Or.inl ((mem_insert.mp m).resolve_left (qg_diff ay).symm |> mem_singleton.mp)
  · rw [h] at m
    exact Or.inr ((mem_insert.mp m).resolve_left (qg_diff ay).symm |> mem_singleton.mp)

lemma qg_complete (arr : Arrangement L) (hc : C ∈ T L)
    (f : (walls L C).card = 4) (d : ∀ l ∈ walls L C, deg L C l = 2)
    (ab : ({a,b} : Finset Vec) ∈ dbl L C)
    (ax : ({a,x} : Finset Vec) ∈ dbl L C) (bx : b ≠ x)
    (by' : ({b,y} : Finset Vec) ∈ dbl L C) (ay : a ≠ y) :
    ({x,y} : Finset Vec) ∈ dbl L C := by
  have aw : a ∈ walls L C := dbl_walls arr.good hc ab (by simp)
  have bw : b ∈ walls L C := dbl_walls arr.good hc ab (by simp)
  have xw : x ∈ walls L C := dbl_walls arr.good hc ax (by simp)
  have lt : ({a,b,x} : Finset Vec).card < (walls L C).card := by
    rw [f]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨z,zw,zne⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at zne
  obtain ⟨za,zb,zx⟩ := zne
  obtain ⟨m,n,zm,zn,mn,hm,hn⟩ := nbrs (d z zw)
  have ma : ∀ {l}, ({z,l} : Finset Vec) ∈ dbl L C → l ≠ a := by
    intro l zl e
    subst l
    exact (qg_two ab ax bx (d _ aw) (qg_symm zl)).elim zb zx
  have e : walls L C = {z,a,m,n} := by
    symm
    have sub : ({z,a,m,n} : Finset Vec) ⊆ walls L C := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨zw,aw,dbl_walls arr.good hc hm (by simp),dbl_walls arr.good hc hn (by simp)⟩
    refine eq_of_subset_of_card_le sub ?_
    rw [f,card_insert_of_notMem (by simp [za,zm,zn] : z ∉ ({a,m,n} : Finset Vec)),
      card_eq_three.mpr ⟨a,m,n,(ma hm).symm,(ma hn).symm,mn,rfl⟩]

  have both (l) (lw : l ∈ walls L C) (la : a ≠ l) (lz : z ≠ l) :
      ({l,z} : Finset Vec) ∈ dbl L C := by
    rw [e] at lw
    simp only [mem_insert, mem_singleton] at lw
    rcases lw with rfl|rfl|rfl|rfl
    · exact False.elim (lz rfl)
    · exact False.elim (la rfl)
    · exact qg_symm hm
    · exact qg_symm hn
  have yz := (qg_two (qg_symm ab) (both b bw (qg_diff ab) zb) (Ne.symm za) (d b bw) by').resolve_left ay.symm
  rw [yz]
  exact both x xw (qg_diff ax) zx

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b x y z : Vec}

/-- From an arbitrary vector u with the right sign at c, remove the
component in the ray at a,b that accounts for c. -/
lemma qg_match {c u : Vec} (ab : ({a,b} : Finset Vec) ∈ dbl L C)
    (cl : c ∈ L) (ca : c ≠ a) (cb : c ≠ b)
    (cu : 0 < sg C c * (c ⬝ᵥ u)) :
    ∃ z : Vec, z ≠ 0 ∧ a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 0 ∧ c ⬝ᵥ z = c ⬝ᵥ u ∧
      ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ z) := by
  obtain ⟨_,p,_,ep,hp⟩ := mem_dbl.mp ab
  have cp : 0 < sg C c * (c ⬝ᵥ p) := by
    refine lt_of_le_of_ne (hp c cl) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      simp [n] at cu
    intro n
    have m : c ∈ pencil L p := mem_pencil.mpr ⟨cl,n⟩
    simp [← ep,ca,cb] at m
  let d := sg C c * (c ⬝ᵥ u) / (sg C c * (c ⬝ᵥ p))
  have pos : 0 < d := div_pos cu cp
  have e : c ⬝ᵥ (d • p) = c ⬝ᵥ u := by
    have mul : d * (sg C c * (c ⬝ᵥ p)) = sg C c * (c ⬝ᵥ u) := div_mul_cancel₀ _ cp.ne'
    rw [dotProduct_smul,smul_eq_mul]
    apply mul_left_cancel₀ (show sg C c ≠ 0 by intro n; simp [n] at cu)
    linarith only [mul]
  refine ⟨d • p,?_,?_,?_,e,?_⟩
  · intro nz
    rw [← e,nz] at cu
    simp at cu
  · rw [dotProduct_smul,(mem_pencil.mp (show a ∈ pencil L p by rw [← ep]; simp)).2,smul_zero]
  · rw [dotProduct_smul,(mem_pencil.mp (show b ∈ pencil L p by rw [← ep]; simp)).2,smul_zero]
  intro k kl
  rw [dotProduct_smul,smul_eq_mul]
  linarith only [mul_nonneg pos.le (hp k kl)]

/-- Three mutually adjacent walls at ordinary corners force
the chamber to be triangular. -/
lemma qg_triangle {c : Vec} (arr : Arrangement L) (f : (walls L C).card = 4)
    (ab : ({a,b} : Finset Vec) ∈ dbl L C) (bc : ({b,c} : Finset Vec) ∈ dbl L C)
    (ca : ({c,a} : Finset Vec) ∈ dbl L C) : False := by
  obtain ⟨k,kw,ko⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (show ({a,b,c} : Finset Vec).card ≤ 3 from card_le_three)
      (show 3 < (walls L C).card by omega))
  simp only [mem_insert,mem_singleton,not_or] at ko
  obtain ⟨ka,kb,kc⟩ := ko
  obtain ⟨kl,kt⟩ := mem_walls.mp kw
  obtain ⟨_,u,hu⟩ := mem_T.mp kt
  have al : a ∈ L := dbl_sub ab (by simp)
  have bl : b ∈ L := dbl_sub ab (by simp)
  have cl : c ∈ L := dbl_sub bc (by simp)
  have au := hu a al
  have bu := hu b bl
  have cu := hu c cl
  rw [sg_fl_ne C (Ne.symm ka)] at au
  rw [sg_fl_ne C (Ne.symm kb)] at bu
  rw [sg_fl_ne C (Ne.symm kc)] at cu
  obtain ⟨x,_,bx,cx,ax,hx⟩ := qg_match bc al (qg_diff ab) (qg_diff ca).symm au
  obtain ⟨y,_,cy,ay,by',hy⟩ := qg_match ca bl (qg_diff bc) (qg_diff ab).symm bu
  obtain ⟨z,z0,az,bz,cz,hz⟩ := qg_match ab cl (qg_diff ca) (qg_diff bc).symm cu
  obtain ⟨d,eq⟩ := same (x := z) (y := u-x-y-z)
    (arr.distinct a al b bl (qg_diff ab)) z0 az bz
    (by simp [dotProduct_sub,ax,ay,az]) (by simp [dotProduct_sub,bx,by',bz])
  have dz := congrArg (fun w => c ⬝ᵥ w) eq
  simp only [dotProduct_sub,cx,cy,cz,dotProduct_smul,smul_eq_mul,sub_zero,sub_self] at dz
  have zero := (mul_eq_zero.mp dz.symm).resolve_right (show c ⬝ᵥ u ≠ 0 by intro n; simp [n] at cu)
  rw [zero,zero_smul] at eq
  have ez := congrArg (fun w => k ⬝ᵥ w) eq
  simp only [dotProduct_sub,dotProduct_zero] at ez
  have neg := hu k kl
  rw [sg_fl] at neg
  linarith only [neg,hx k kl,hy k kl,hz k kl,congrArg (fun v => sg C k * v) ez]

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b x y z : Vec}

lemma qg_join (d : (dbl L C).card = 3) (da : deg L C a = 2)
    (db : deg L C b = 2) (ab : a ≠ b) : ({a,b} : Finset Vec) ∈ dbl L C := by
  let M := (dbl L C).filter (a ∈ ·)
  let N := (dbl L C).filter (b ∈ ·)
  change M.card = 2 at da
  change N.card = 2 at db
  have sub : M ∪ N ⊆ dbl L C := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card sub
  have := card_union_add_card_inter M N
  obtain ⟨S,hS⟩ := card_pos.mp (show 0 < (M ∩ N).card by omega)
  obtain ⟨m,n⟩ := mem_inter.mp hS
  obtain ⟨v,aS⟩ := mem_filter.mp m
  have bS := (mem_filter.mp n).2
  have e : ({a,b} : Finset Vec) = S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨aS,bS⟩
    · rw [card_pair ab,(mem_dbl.mp v).1]
  rwa [e]

theorem quad_three_cap (arr : Arrangement L) (f : (walls L C).card = 4)
    (d : (dbl L C).card = 3) :
    ((walls L C).filter fun l => deg L C l = 2).card ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp big
  have da := (mem_filter.mp ha).2
  have db := (mem_filter.mp hb).2
  have dc := (mem_filter.mp hc).2
  exact qg_triangle arr f (qg_join d da db ab) (qg_join d db dc bc) (qg_join d dc da ac.symm)

end XMGascaArr.Face
end
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

theorem activeBounds (arr : Arrangement L) (hc : C ∈ T L) :
    (activeQ L C).card + (busy L C).card ≤ (dbl L C).card ∧
    ((dbl L C).filter (fun S => S ⊆ activeQ L C)).card ≤ (activeQ L C).card ∧
    ((activeQ L C).card ≤ 1 → ((dbl L C).filter (fun S => S ⊆ activeQ L C)).card = 0) := by
  let Q := activeQ L C
  let F := (dbl L C).filter (fun S => S ⊆ Q)
  have d : Disjoint Q (busy L C) := disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (mem_filter.mp a).1).2 (mem_filter.mp b).2
  have sub : Q ∪ busy L C ⊆ walls L C :=
    union_subset (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) (filter_subset _ _)
  have degs : ∀ l ∈ Q ∪ busy L C, deg L C l = 2 := by
    intro l hl
    rcases mem_union.mp hl with a|b
    · exact (mem_filter.mp a).2
    have k := (mem_filter.mp b).2
    unfold send at k
    rw [deg_fl] at k
    split at k
    · rename_i t; exact t.2
    contradiction
  have h := sum_le_sum_of_subset (f := deg L C) sub
  rw [sum_congr rfl degs,sum_const,smul_eq_mul,card_union_of_disjoint d,handshake arr.good hc] at h
  change Q.card + _ ≤ _ ∧ F.card ≤ Q.card ∧ (Q.card ≤ 1 → F.card = 0)
  refine ⟨by omega,?_,?_⟩
  · have le : ∀ l ∈ Q, (F.filter (l ∈ ·)).card ≤ 2 := by
      intro l hl
      refine le_trans (card_le_card (filter_subset_filter _ (show F ⊆ dbl L C from filter_subset _ _))) ?_
      exact (mem_filter.mp hl).2.le
    have u := sum_le_sum le
    have eq : ∀ S ∈ F, (S ∩ Q).card = 2 := by
      intro S hs
      rw [inter_eq_left.mpr (mem_filter.mp hs).2]
      exact (mem_dbl.mp (mem_filter.mp hs).1).1
    rw [FourFam.occ,sum_congr rfl eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at u
    omega
  · intro le
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro S hs
    have u := card_le_card (mem_filter.mp hs).2
    have two := (mem_dbl.mp (mem_filter.mp hs).1).1
    change S.card ≤ Q.card at u
    omega

theorem finerDebtPrice (arr : Arrangement L) (hc : C ∈ T L) :
    (walls L C).card + (finerDebt L C).card +
      3 * ((dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14) +
      (if tight L C ∨ ((walls L C).card = 3 ∧ (dbl L C).card = 3) then 0 else 1) ≤
    3 + (if tight L C ∧ (walls L C).card = 4 then 1 else 0) +
      3 * (5 * (walls L C).card + ∑ l ∈ walls L C, send L C l) := by
  obtain ⟨three,dl,_⟩ := sizeFacts arr hc
  have pay := cell arr hc
  by_cases tc : tight L C
  · have s := shape arr hc tc
    rw [finerDebt,if_pos (Or.inl tc),card_empty,if_pos (Or.inl tc)]
    unfold tight at tc
    by_cases four : (walls L C).card = 4
    · rw [if_pos ⟨tc,four⟩]; omega
    rw [if_neg (fun h => four h.2)]
    have : (walls L C).card = 3 := (s.resolve_right (fun h => four h.1)).1
    omega
  have ne := tc
  unfold tight at ne
  rw [busy_sum] at ne pay ⊢
  rw [if_neg (show ¬ (tight L C ∧ (walls L C).card = 4) from fun h => tc h.1),finerDebt]
  have bound := activeBounds arr hc
  obtain ⟨qb,fb,flim⟩ := bound
  have wu := card_image_le (s := activeQ L C) (f := fl C)
  have du := card_image_le (s := ((dbl L C).filter fun S => S ⊆ activeQ L C)) (f := symmDiff C)
  have ew := fun (a b : Finset (Finset Vec)) => card_union_le a b
  split
  · rw [card_empty]
    split <;> omega
  rename_i no
  rw [not_or] at no
  have bad := no.2
  have b : (activeQ L C).card ≤ 1 ∨ 2 ≤ (activeQ L C).card := by omega
  split
  · have t := ew ((activeQ L C).image (fl C))
      (((dbl L C).filter fun S => S ⊆ activeQ L C).image (symmDiff C))
    split <;> omega
  rw [empty_union]
  split <;> omega

end XMGascaArr.Face
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

noncomputable def qgPay (L C : Finset Vec) (a : Vec) : ℕ :=
  if (walls L C).card = 3 ∧ (dbl L C).card = 3 ∧ (walls L (fl C a)).card = 4 ∧
    (dbl L (fl C a)).card = 4 ∧ ¬ tight L (fl C a) then 1 else 0

lemma qg_receive (arr : Arrangement L) (hc : C ∈ T L) :
    (∑ l ∈ walls L C, qgPay L (fl C l) l) ≤
      if ((walls L C).card = 4 ∧ (dbl L C).card = 4 ∧ ¬ tight L C)
      then (busy L C).card else 0 := by
  split
  · rename_i h
    rw [← busy_sum]
    refine sum_le_sum fun l hl => ?_
    have hdeg := (sizeFacts arr hc).2.2 (h.1.trans h.2.1.symm) l hl
    simp only [qgPay,send,fl_fl,deg_fl,hdeg]
    by_cases tri : (walls L (fl C l)).card = 3
    · simp [tri,h.1,h.2.1,h.2.2]
      split <;> decide
    simp [tri]
  · rename_i h
    simp only [qgPay,fl_fl,h,and_false,if_false,sum_const_zero,le_refl]

lemma qg_active (arr : Arrangement L) (four : (walls L C).card = 4)
    (d : (dbl L C).card = 3) : (activeQ L C).card + (busy L C).card ≤ 2 := by
  have dis : Disjoint (activeQ L C) (busy L C) := disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (mem_filter.mp a).1).2 (mem_filter.mp b).2
  rw [← card_union_of_disjoint dis]
  refine (card_le_card ?_).trans (quad_three_cap arr four d)
  intro l hl
  rcases mem_union.mp hl with a | b
  · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩
  obtain ⟨lw,w⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨lw,?_⟩
  unfold send at w
  rw [deg_fl] at w
  split at w
  · rename_i h; exact h.2
  contradiction

end XMGascaArr.Face
end
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}


theorem triangleBill (arr : Arrangement L) (hp : P ∈ T L) (tri : (walls L P).card = 3)
    (full : (dbl L P).card = 3) :
    (reducedDebt L P).card ≤ 2 + ∑ l ∈ walls L P, qgPay L P l := by
  have sub : reducedDebt L P ⊆ (targets L P).image (symmDiff P) :=
    fun _ h => (mem_filter.mp h).2 tri
  have bound := (card_le_card sub).trans card_image_le
  have td : targets L P ⊆ dbl L P := filter_subset _ _
  have lo := card_le_card td
  by_contra! bad
  have all := eq_of_subset_of_card_le td (by omega)
  have degs := (sizeFacts arr hp).2.2 (tri.trans full.symm)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (walls L P).card by omega)
  obtain ⟨b,c,ab,ac,bc,db,dc⟩ := nbrs (degs a ha)
  have eq : walls L P = {a,b,c} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ (tri.le.trans (card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩).ge)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,dbl_walls arr.good hp db (by simp),dbl_walls arr.good hp dc (by simp)⟩
  have h₁ : ({a,b} : Finset Vec) ∈ targets L P := by rwa [all]
  have h₂ : ({a,c} : Finset Vec) ∈ targets L P := by rwa [all]
  obtain ⟨_,_,near,fb⟩ := mem_filter.mp h₁
  have fc := (mem_filter.mp h₂).2.2.2
  rw [backFlip ab] at fb
  rw [backFlip ac] at fc
  obtain ⟨fa,de⟩ := near a (by simp)
  have nt : ¬ tight L (fl P a) := by
    intro t
    have h := triOpp arr hp tri eq full t fa
    omega
  have four : (dbl L (fl P a)).card = 4 := by
    have h := handshake arr.good (mem_walls.mp ha).2
    rw [sum_congr rfl de,sum_const,smul_eq_mul,fa] at h
    omega
  have single := single_le_sum (f := qgPay L P) (fun _ _ => Nat.zero_le _) ha
  rw [show qgPay L P a = 1 by simp [qgPay,tri,full,fa,four,nt]] at single
  omega

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget XMGascaFaces
open scoped Classical Matrix

theorem sphere_slack_aux {L : Finset Vec} (arr : Arrangement L)
    (many : L.card = 25) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8)
    (j : ℕ) (lim : j ≤ 1)
    (low : 580 + 4*j ≤ ∑ S ∈ vertices L, weight S.card)
    (vc : (vertices L).card = 36 + ((vertices L).filter (·.card = 2)).card + j)
    (ic : (∑ S ∈ vertices L, S.card) = 150 + 2 * ((vertices L).filter (·.card = 2)).card + 3*j) :
    9 * (∑ C ∈ T L, (walls L C).card) < 25 * (T L).card + 2 * (∑ C ∈ T L, (dbl L C).card) := by
  have good := arr.good
  have dis : Distinct L := arr.distinct
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 8 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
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
  have f8 : (8 : ℤ) ≤ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) := by
    by_contra! bad
    have eq : (7 : ℤ) = ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) := by omega
    obtain ⟨a,b⟩ := face_quad arr (by omega) eq
    omega
  rw [many] at p
  norm_num at p
  zify at p low
  have f8' : (10 : ℤ) - 2*j ≥ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) := by
    linarith only [f8, p, e, low]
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
  rw [key] at f8' f8
  omega

theorem sphere_slack {L : Finset Vec} (arr : Arrangement L)
    (many : L.card = 25) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8)
    (low : 580 ≤ ∑ S ∈ vertices L, weight S.card)
    (vc : (vertices L).card = 36 + ((vertices L).filter (·.card = 2)).card)
    (ic : (∑ S ∈ vertices L, S.card) = 150 + 2 * ((vertices L).filter (·.card = 2)).card) :
    9 * (∑ C ∈ T L, (walls L C).card) < 25 * (T L).card + 2 * (∑ C ∈ T L, (dbl L C).card) :=
  sphere_slack_aux arr many cap 0 (by decide) low vc ic

end XMGascaArr.Face
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

theorem qg_price (arr : Arrangement L) (hc : C ∈ T L) {rd : Finset (Finset Vec)}
    (rdle : rd ⊆ finerDebt L C)
    (trile : (walls L C).card = 3 → (dbl L C).card = 3 →
      rd.card ≤ 2 + ∑ l ∈ walls L C, qgPay L C l) :
    (walls L C).card + rd.card + (∑ l ∈ walls L C, qgPay L (fl C l) l) +
      2 * ((dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14) ≤
    3 + (if tight L C ∧ (walls L C).card = 4 then 1 else 0) +
      (∑ l ∈ walls L C, qgPay L C l) +
      2 * (5 * (walls L C).card + ∑ l ∈ walls L C, send L C l) := by
  obtain ⟨three,dl,_⟩ := sizeFacts arr hc
  have pay := cell arr hc
  have rec' := qg_receive arr hc
  have rdhi := card_le_card rdle
  by_cases tc : tight L C
  · have s := shape arr hc tc
    rw [finerDebt,if_pos (Or.inl tc),card_empty] at rdhi
    rw [if_neg (by simp [tc])] at rec'
    by_cases four : (walls L C).card = 4
    · rw [if_pos ⟨tc,four⟩]; omega
    rw [if_neg (fun h => four h.2)]
    have : (walls L C).card = 3 := (s.resolve_right (fun h => four h.1)).1
    omega
  have ne := tc
  unfold tight at ne
  rw [busy_sum] at ne pay ⊢
  rw [if_neg (show ¬ (tight L C ∧ (walls L C).card = 4) from fun h => tc h.1)]
  by_cases ordinary : (walls L C).card = 4 ∧ (dbl L C).card = 4
  · rw [finerDebt,if_pos (Or.inr ordinary),card_empty] at rdhi
    rw [if_pos ⟨ordinary.1,ordinary.2,tc⟩] at rec'
    have zero : ∑ l ∈ walls L C, send L C l = 0 := by simp [send,ordinary.1]
    omega
  rw [if_neg (fun h => ordinary ⟨h.1,h.2.1⟩)] at rec'
  by_cases tri : (walls L C).card = 3 ∧ (dbl L C).card = 3
  · have := trile tri.1 tri.2
    omega
  obtain ⟨qb,fb,_⟩ := activeBounds arr hc
  have extra := qg_active (C := C) arr
  have wu := card_image_le (s := activeQ L C) (f := fl C)
  have du := card_image_le (s := ((dbl L C).filter fun S => S ⊆ activeQ L C)) (f := symmDiff C)
  rw [finerDebt,if_neg (not_or.mpr ⟨tc,ordinary⟩)] at rdhi
  split at rdhi
  · have v := rdhi.trans (card_union_le ..)
    by_cases bad : (walls L C).card = 4 ∧ (dbl L C).card = 3
    · have := extra bad.1 bad.2
      omega
    omega
  rw [empty_union] at rdhi
  omega

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b x y z : Vec}

lemma qg_separate (arr : Arrangement L) (big : 4 ≤ L.card) (bl : b ∈ L)
    (ab : a ≠ b) (bx : b ≠ x)
    (vx : ({a,x} : Finset Vec) ∈ dbl L C)
    (vy : ({a,y} : Finset Vec) ∈ dbl L (fl C b)) : x ≠ y := by
  intro e
  subst y
  obtain ⟨two,p,p0,ep,hp⟩ := mem_dbl.mp vx
  obtain ⟨_,q,_,eq,hq⟩ := mem_dbl.mp vy
  have ax : a ≠ x := by intro e; simp [e] at two
  have al := mem_pencil.mp (show a ∈ pencil L p by rw [← ep]; simp)
  have xl := mem_pencil.mp (show x ∈ pencil L p by rw [← ep]; simp)
  have aq := mem_pencil.mp (show a ∈ pencil L q by rw [← eq]; simp)
  have xq := mem_pencil.mp (show x ∈ pencil L q by rw [← eq]; simp)
  obtain ⟨c,hc⟩ := same (arr.distinct a al.1 x xl.1 ax) p0 al.2 xl.2 aq.2 xq.2
  have pos (k) (hk : k ∈ L) (ka : k ≠ a) (kx : k ≠ x) : 0 < sg C k * (k ⬝ᵥ p) := by
    refine lt_of_le_of_ne (hp k hk) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have := sg_sq C k
      simp [n] at this
    intro n
    have m : k ∈ pencil L p := mem_pencil.mpr ⟨hk,n⟩
    simp [← ep,ka,kx] at m
  have neg : c < 0 := by
    have non : c ≠ 0 := by
      intro h
      subst c
      simp only [zero_smul] at hc
      have m : b ∈ pencil L q := mem_pencil.mpr ⟨bl, by simp [hc]⟩
      simp [← eq,ab.symm,bx] at m
    have g := hq b bl
    rw [hc,sg_fl,dotProduct_smul,smul_eq_mul] at g
    apply lt_of_le_of_ne _ non
    by_contra! h
    linarith only [g,mul_pos h (pos b bl ab.symm bx)]
  obtain ⟨k,kl,ko⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (show ({a,b,x} : Finset Vec).card ≤ 3 from card_le_three) (show 3 < L.card by omega))
  simp only [mem_insert,mem_singleton,not_or] at ko
  obtain ⟨ka,kb,kx⟩ := ko
  have g := hq k kl
  rw [hc,sg_fl_ne C kb,dotProduct_smul,smul_eq_mul] at g
  linarith only [g,mul_neg_of_neg_of_pos neg (pos k kl ka kx)]

end XMGascaArr.Face
end
end

section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec} {a b x y z : Vec}

lemma qg_corner_d (arr : Arrangement L) (hc : C ∈ T L)
    (d : ∀ l ∈ walls L C, deg L C l = 2)
    (ab : ({a,b} : Finset Vec) ∈ dbl L C) :
    ∃ c, b ≠ c ∧ ({a,c} : Finset Vec) ∈ dbl L C := by
  obtain ⟨m,n,_,_,mn,am,an⟩ := nbrs (d a (dbl_walls arr.good hc ab (by simp)))
  by_cases bm : b = m
  · exact ⟨n,bm.symm ▸ mn,an⟩
  exact ⟨m,bm,am⟩

theorem quad_grid_bare (arr : Arrangement L)
    (h : ∃ C a b, C ∈ T L ∧ ({a,b} : Finset Vec) ∈ dbl L C ∧
      (walls L C).card = 4 ∧ (∀ l ∈ walls L C, deg L C l = 2) ∧
      (walls L (fl C a)).card = 4 ∧ (∀ l ∈ walls L (fl C a), deg L (fl C a) l = 2) ∧
      (walls L (fl C b)).card = 4 ∧ (∀ l ∈ walls L (fl C b), deg L (fl C b) l = 2) ∧
      (walls L (fl (fl C a) b)).card = 4 ∧
      ∀ l ∈ walls L (fl (fl C a) b), deg L (fl (fl C a) b) l = 2) :
    ∃ P Q : Finset Vec, P ⊆ L ∧ Q ⊆ L ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, ({a,b} : Finset Vec) ∈ vertices L := by
  obtain ⟨C,a,b,hC,ab,f,t,fa,ta,fb,tb,fab,dab⟩ := h
  have al : a ∈ L := dbl_sub ab (by simp)
  have bl : b ∈ L := dbl_sub ab (by simp)
  have ha : fl C a ∈ T L := (mem_walls.mp (dbl_walls arr.good hC ab
    (show a ∈ ({a,b} : Finset Vec) by simp))).2
  have hb : fl C b ∈ T L := (mem_walls.mp (dbl_walls arr.good hC ab
    (show b ∈ ({a,b} : Finset Vec) by simp))).2
  have aba := dbl_fl ab (show a ∈ ({a,b} : Finset Vec) by simp)
  have abb := dbl_fl ab (show b ∈ ({a,b} : Finset Vec) by simp)
  have abab := dbl_fl aba (show b ∈ ({a,b} : Finset Vec) by simp)
  have hab : fl (fl C a) b ∈ T L := (mem_walls.mp (dbl_walls arr.good ha aba
    (show b ∈ ({a,b} : Finset Vec) by simp))).2
  obtain ⟨x,bx,ax⟩ := qg_corner_d arr hC t ab
  obtain ⟨y,ay,by'⟩ := qg_corner_d arr hC t (qg_symm ab)
  obtain ⟨x',bx',ax'⟩ := qg_corner_d arr hb tb abb
  obtain ⟨y',ay',by''⟩ := qg_corner_d arr ha ta (qg_symm aba)
  have big : 4 ≤ L.card := f ▸ card_le_card (show walls L C ⊆ L from filter_subset _ _)
  have xx := qg_separate arr big bl (qg_diff ab) bx ax ax'
  have yy := qg_separate arr big al (qg_diff ab).symm ay by' by''
  have axa := dbl_fl ax (show a ∈ ({a,x} : Finset Vec) by simp)
  have byb := dbl_fl by' (show b ∈ ({b,y} : Finset Vec) by simp)
  have ax'a := dbl_fl ax' (show a ∈ ({a,x'} : Finset Vec) by simp)
  rw [flips C b a] at ax'a
  have by'b := dbl_fl by'' (show b ∈ ({b,y'} : Finset Vec) by simp)
  have xy := qg_complete arr hC f t ab ax bx by' ay
  have xy' := qg_complete arr ha fa ta aba axa bx by'' ay'
  have x'y := qg_complete arr hb fb tb abb ax' bx' byb ay
  have x'y' := qg_complete arr hab fab dab abab ax'a bx' by'b ay'
  let P : Finset Vec := {a,y,y'}
  let Q : Finset Vec := {b,x,x'}
  have ed (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : ({i,j} : Finset Vec) ∈ vertices L := by
    simp only [P,Q,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
    · exact (mem_filter.mp ab).1
    · exact (mem_filter.mp ax).1
    · exact (mem_filter.mp ax').1
    · exact (mem_filter.mp (qg_symm by')).1
    · exact (mem_filter.mp (qg_symm xy)).1
    · exact (mem_filter.mp (qg_symm x'y)).1
    · exact (mem_filter.mp (qg_symm by'')).1
    · exact (mem_filter.mp (qg_symm xy')).1
    · exact (mem_filter.mp (qg_symm x'y')).1
  refine ⟨P,Q,?_,?_,card_eq_three.mpr ⟨a,y,y',ay,ay',yy,rfl⟩,
    card_eq_three.mpr ⟨b,x,x',bx,bx',xx,rfl⟩,?_,ed⟩
  · simp only [P,insert_subset_iff,singleton_subset_iff]
    exact ⟨al,dbl_sub by' (by simp),dbl_sub by'' (by simp)⟩
  · simp only [Q,insert_subset_iff,singleton_subset_iff]
    exact ⟨bl,dbl_sub ax (by simp),dbl_sub ax' (by simp)⟩
  · refine disjoint_left.mpr fun {z} hz kz => ?_
    have lo := (mem_vertices.mp (ed z hz z kz)).1
    simp at lo

end XMGascaArr.Face
end
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P : Finset Vec}

open XMGascaBudget

theorem square_with_slack (arr : Arrangement L)
    (slack : 9 * (∑ C ∈ T L, (walls L C).card) <
      25 * (T L).card + 2 * (∑ C ∈ T L, (dbl L C).card)) :
    ∃ C a b, C ∈ T L ∧ ({a,b} : Finset Vec) ∈ dbl L C ∧
    (walls L C).card = 4 ∧ (∀ l ∈ walls L C, deg L C l = 2) ∧
    (walls L (fl C a)).card = 4 ∧ (∀ l ∈ walls L (fl C a), deg L (fl C a) l = 2) ∧
    (walls L (fl C b)).card = 4 ∧ (∀ l ∈ walls L (fl C b), deg L (fl C b) l = 2) ∧
    (walls L (fl (fl C a) b)).card = 4 ∧
    ∀ l ∈ walls L (fl (fl C a) b), deg L (fl (fl C a) b) l = 2 := by
  by_contra no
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
  have swapPay : ∑ C ∈ T L, ∑ l ∈ walls L C, qgPay L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, qgPay L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have sub : ((T L).filter fun C => tight L C ∧ (walls L C).card = 4) ⊆
      (T L).biUnion (reducedDebt L) := by
    intro C h
    obtain ⟨hc,t,f⟩ := mem_filter.mp h
    exact reducedAccount arr hc t f no
  have le := (card_le_card sub).trans card_biUnion_le
  rw [card_filter] at le
  have loc := sum_le_sum fun C (hc : C ∈ T L) =>
    qg_price arr hc (rd := reducedDebt L C) (filter_subset _ _) (triangleBill arr hc)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, swap, swapPay] at loc
  omega

theorem grid580 {L : Finset Vec} (arr : Arrangement L)
    (many : L.card = 25) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8)
    (low : 580 ≤ ∑ S ∈ vertices L, weight S.card)
    (vc : (vertices L).card = 36 + ((vertices L).filter (·.card = 2)).card)
    (ic : (∑ S ∈ vertices L, S.card) = 150 + 2 * ((vertices L).filter (·.card = 2)).card) :
    ∃ P Q : Finset Vec, P ⊆ L ∧ Q ⊆ L ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, ({a,b} : Finset Vec) ∈ vertices L :=
  quad_grid_bare arr (square_with_slack arr (sphere_slack arr many cap low vc ic))

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix

def HasOrdinaryGrid (L : Finset Vec) : Prop :=
  ∃ P Q : Finset Vec, P ⊆ L ∧ Q ⊆ L ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, ({a,b} : Finset Vec) ∈ vertices L

/-- If an arrangement has no ordinary K₃,₃, then its projective
vertices satisfy 3t₂ + 4t₃ ≥ 25 + ∑_{k≥4} (7k−25)tₖ. -/
theorem noGridIncidence {L : Finset Vec} (arr : Arrangement L) (no : ¬ HasOrdinaryGrid L) :
    25 + 7 * (∑ S ∈ vertices L, S.card) + 8 * ((vertices L).filter (·.card = 2)).card ≤
      25 * (vertices L).card := by
  have good := arr.good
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
  by_contra! bad
  exact no (quad_grid_bare arr (square_with_slack arr (by omega)))

def gridWeight (k : ℕ) : ℕ := 3*(k*k)+11*k-50

theorem noGridBudget {L : Finset Vec} (arr : Arrangement L) (no : ¬ HasOrdinaryGrid L) :
    (∑ S ∈ vertices L, gridWeight S.card) + 50 + 3 * L.card ≤ 3 * (L.card * L.card) := by
  have inc := noGridIncidence arr no
  have pairs := pair_count (show Distinct L from arr.distinct)
  have lim := Nat.le_mul_self L.card
  have one (S) (hs : S ∈ vertices L) :
      gridWeight S.card + 50 = 3 * (S.card * S.card) + 11 * S.card +
        16 * (if S.card = 2 then 1 else 0) := by
    unfold gridWeight
    have lo := (mem_vertices.mp hs).1
    split
    · rename_i e; rw [e]
    have : 3 * 3 ≤ S.card * S.card := Nat.mul_le_mul (by omega) (by omega)
    omega
  have eq := sum_congr rfl one
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter] at eq
  omega

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix
variable {L C P : Finset Vec} {a b x y z : Vec}

lemma w15weak (arr : Arrangement L) (hc : C ∈ T L)
    {u : Vec} (hu : ∀ l ∈ walls L C, 0 ≤ sg C l * (l ⬝ᵥ u)) :
    ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ u) := by
  obtain ⟨_,v,hv⟩ := mem_T.mp hc
  obtain ⟨e,ep,he⟩ := nudge L u v
  have p := walls_suffice arr.good hc (z:=u+e•v) (by
    intro l hl
    have h := mul_pos ep (hv l (mem_walls.mp hl).1)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith only [h,hu l hl])
  intro k hk
  by_contra! bad
  have neg := he k hk (-sg C k) (by linarith)
  linarith only [neg,p k hk]

lemma w15sign (arr : Arrangement L) (hc : C ∈ T L)
    (wallsEq : walls L C = {a,x,y}) (xu : x ⬝ᵥ z = 0) (yu : y ⬝ᵥ z = 0) :
    (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ z)) ∨ (∀ k ∈ L, sg C k * (k ⬝ᵥ z) ≤ 0) := by
  rcases le_total 0 (sg C a * (a ⬝ᵥ z)) with h|h
  · left
    apply w15weak arr hc
    rw [wallsEq]
    simp [xu,yu,h]
  right
  have t := w15weak arr hc (u:=-z) (by
    rw [wallsEq]
    simp [xu,yu,h])
  simpa using t

theorem w15opp (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8)
    (bx : ({b,x} : Finset Vec) ∈ dbl L C) (by' : ({b,y} : Finset Vec) ∈ dbl L C)
    (xy : x ≠ y) {d : Vec} (ba : b ≠ a) (bd : b ≠ d)
    (hc : fl C a ∈ T L) (hp : fl (fl C b) d ∈ T L)
    (t : walls L (fl C a) = {a,x,y}) (t' : walls L (fl (fl C b) d) = {d,x,y}) : False := by
  obtain ⟨u,u0,h⟩ := common_zero (B:={x,y}) card_le_two
  have xu := h x (by simp)
  have yu := h y (by simp)
  have bl : b ∈ L := dbl_sub bx (by simp)
  have xl : x ∈ L := dbl_sub bx (by simp)
  have yl : y ∈ L := dbl_sub by' (by simp)
  have bu : b ⬝ᵥ u ≠ 0 := by
    intro n
    obtain ⟨_,p,p0,e,_⟩ := mem_dbl.mp bx
    have eq := pencil_unique arr.distinct p0 u0 (qg_diff bx)
      (by rw [← e]; simp) (by rw [← e]; simp) (mem_pencil.mpr ⟨bl,n⟩) (mem_pencil.mpr ⟨xl,xu⟩)
    have m : y ∈ pencil L u := mem_pencil.mpr ⟨yl,yu⟩
    simp [← eq,← e,xy.symm,(qg_diff by').symm] at m
  obtain ⟨k,kl,kout⟩ := exists_mem_notMem_of_card_lt_card
    (show (pencil L u ∪ {a,b,d}).card < L.card by
      have := (card_union_le (pencil L u) {a,b,d}).trans (Nat.add_le_add (cap u u0) card_le_three)
      omega)
  simp only [mem_union,mem_insert,mem_singleton,not_or] at kout
  obtain ⟨ku,ka,kb,kd⟩ := kout
  have kn : k ⬝ᵥ u ≠ 0 := fun n => ku (mem_pencil.mpr ⟨kl,n⟩)
  have nz (k : Vec) : sg C k ≠ 0 := fun n => by have := sg_sq C k; simp [n] at this
  have n1 := mul_ne_zero (nz b) bu
  have n2 := mul_ne_zero (nz k) kn
  rcases w15sign arr hc t xu yu with h1|h1 <;> rcases w15sign arr hp t' xu yu with h2|h2 <;>
    have m1 := h1 b bl <;> have m2 := h2 b bl <;> have m3 := h1 k kl <;> have m4 := h2 k kl <;>
    rw [sg_fl_ne C ba] at m1 <;> rw [sg_fl_ne _ bd,sg_fl,neg_mul] at m2 <;>
    rw [sg_fl_ne C ka] at m3 <;> rw [sg_fl_ne _ kd,sg_fl_ne _ kb] at m4 <;> grind
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix
variable {L C P : Finset Vec} {a b x y z : Vec}

lemma w15far (arr : Arrangement L) (hc : C ∈ T L)
    (t : tight L C) (f : (walls L C).card = 4) (bq : b ∈ quiet L C)
    (bx : ({b,x} : Finset Vec) ∈ dbl L C) (by' : ({b,y} : Finset Vec) ∈ dbl L C)
    (xy : x ≠ y) :
    ∃ a, b ≠ a ∧ fl C a ∈ T L ∧ walls L (fl C a) = {a,x,y} := by
  obtain ⟨bw,bn⟩ := mem_filter.mp bq
  obtain ⟨_,sz,de⟩ := (shape arr hc t).resolve_left (by omega)
  have no : ¬ busy L C ⊆ {x,y} := by
    intro sub
    have e := eq_of_subset_of_card_le sub (by rw [sz]; exact card_le_two)
    obtain ⟨xw,xs⟩ := mem_filter.mp (show x ∈ busy L C by rw [e];simp)
    obtain ⟨yw,ys⟩ := mem_filter.mp (show y ∈ busy L C by rw [e];simp)
    exact qg_triangle arr f bx (adjacent arr hc f xw yw xy xs ys) (qg_symm by')
  obtain ⟨a,ha,ao⟩ := not_subset.mp no
  simp only [mem_insert,mem_singleton,not_or] at ao
  obtain ⟨aw,as'⟩ := mem_filter.mp ha
  have ba : b ≠ a := fun e => bn (e.symm ▸ as')
  obtain ⟨m,n,am,an,mn,dm,dn,mw,nw,w⟩ := across arr.good hc aw as'
  have path {r : Vec} (d : ({a,r} : Finset Vec) ∈ dbl L C) : b ≠ r := by
    rintro rfl
    exact (qg_two bx by' xy (de _ bw) (qg_symm d)).elim ao.1 ao.2
  have bm := path dm
  have bn' := path dn
  have eq : ((walls L C).erase a).erase b = {x,y} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · have xw : x ∈ walls L C := dbl_walls arr.good hc bx (by simp)
      have yw : y ∈ walls L C := dbl_walls arr.good hc by' (by simp)
      simp [insert_subset_iff,(qg_diff bx).symm,(qg_diff by').symm,Ne.symm ao.1,Ne.symm ao.2,xw,yw]
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,bw⟩),card_erase_of_mem aw,f,card_pair xy]
  have r : ({m,n} : Finset Vec) = {x,y} := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_pair mn,card_pair xy])
    rw [← eq]
    simp [insert_subset_iff,bm.symm,bn'.symm,am.symm,an.symm,mw,nw]
  exact ⟨a,ba,(mem_walls.mp aw).2,by rw [w,r]⟩

theorem w15neighbour (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8)
    (hc : C ∈ T L) (t : tight L C) (f : (walls L C).card = 4) (bq : b ∈ quiet L C) :
    ¬ tight L (fl C b) := by
  intro tp
  obtain ⟨bw,bn⟩ := mem_filter.mp bq
  have hp := (mem_walls.mp bw).2
  have degs := qg_degree arr hc f t b bw
  have q : b ∈ quiet L (fl C b) :=
    mem_filter.mpr ⟨mem_walls.mpr ⟨(mem_walls.mp bw).1,by rwa [fl_fl]⟩,
      by simp [fl_fl,send,f]⟩
  have fp : (walls L (fl C b)).card = 4 := by
    rcases shape arr hp tp with ⟨tri,_⟩|⟨four,_⟩
    · exact False.elim (bn (by simp [send,tri,deg_fl,degs]))
    exact four
  obtain ⟨u,v,_,_,uv,bu,bv⟩ := nbrs degs
  obtain ⟨a,ba,ha,wa⟩ := w15far arr hc t f bq bu bv uv
  obtain ⟨d,bd,hd,wd⟩ := w15far arr hp tp fp q
    (dbl_fl bu (by simp)) (dbl_fl bv (by simp)) uv
  exact w15opp arr big cap bu bv uv ba bd ha hd wa wd
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix
variable {L C P : Finset Vec} {a b x y z : Vec}

noncomputable def w15fee (L C : Finset Vec) (a : Vec) : ℕ :=
  if tight L C ∧ (walls L C).card = 4 ∧ a ∈ quiet L C then 1 else 0

theorem w15price (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8) (hc : C ∈ T L) :
    2 * (walls L C).card + (∑ l ∈ walls L C, w15fee L (fl C l) l) +
      5 * ((dbl L C).card + (∑ l ∈ walls L C, send L (fl C l) l) + 14) ≤
    6 + (∑ l ∈ walls L C, w15fee L C l) +
      5 * (5 * (walls L C).card + (∑ l ∈ walls L C, send L C l)) := by
  have ineq (l) (hl : l ∈ walls L C) : w15fee L (fl C l) l ≤
      if send L (fl C l) l ≠ 1 ∧ ¬tight L C ∧ 4 ≤ (walls L C).card then 1 else 0 := by
    unfold w15fee
    split
    · rename_i h
      obtain ⟨t,f,q⟩ := h
      have hp := (mem_walls.mp hl).2
      have n := w15neighbour arr big cap hp t f q
      rw [fl_fl] at n
      have d := qg_degree arr hp f t l (mem_filter.mp q).1
      rw [deg_fl] at d
      have nt := (mem_filter.mp q).2
      rw [fl_fl] at nt
      have lo := (sizeFacts arr hc).1
      have four : 4 ≤ (walls L C).card := by
        by_contra! small
        have tri : (walls L C).card = 3 := by omega
        simp [send,tri,d] at nt
      simp [n,four,send,f]
    exact Nat.zero_le _
  have income := sum_le_sum ineq
  have balance : (busy L C).card + (quiet L C).card = (walls L C).card :=
    card_filter_add_card_filter_not ..
  have cell' := cell arr hc
  have sh := sizeFacts arr hc
  rw [busy_sum] at cell' ⊢
  by_cases t : tight L C
  · simp only [t,not_true_eq_false,false_and,and_false,if_false,sum_const_zero] at income
    rcases shape arr hc t with ⟨tri,_⟩|⟨f,b,_⟩
    · omega
    have out : (∑ l ∈ walls L C, w15fee L C l) = (quiet L C).card := by
      simp only [w15fee,t,f,true_and,←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show quiet L C ⊆ walls L C from filter_subset ..)]
    omega
  by_cases f : 4 ≤ (walls L C).card
  · have inc : (∑ l ∈ walls L C, w15fee L (fl C l) l) ≤ (quiet L C).card := by
      simp only [t,not_false_eq_true,f,and_true,← card_filter] at income
      exact income
    unfold tight at t
    rw [busy_sum] at t
    omega
  simp only [f,and_false,if_false,sum_const_zero] at income
  omega

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix
variable {L C P : Finset Vec} {a b x y z : Vec}

lemma w15bar (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8)
    (hc : C ∈ T L) (f : (walls L C).card = 4)
    (aw : a ∈ walls L C) (sa : send L (fl C a) a = 1)
    (ax : ({a,x} : Finset Vec) ∈ dbl L C) (ay : ({a,y} : Finset Vec) ∈ dbl L C)
    (xy : x ≠ y) (ta : walls L (fl C a) = {a,x,y})
    (bw : b ∈ walls L C) (bx : b ≠ x) (by' : b ≠ y) :
    w15fee L (fl C b) b = 0 := by
  unfold w15fee
  refine if_neg ?_
  rintro ⟨tp,fp,bq⟩
  have ba : b ≠ a := by
    rintro rfl
    unfold send at sa
    split at sa
    · rename_i s; omega
    contradiction
  have hp := (mem_walls.mp bw).2
  have d := qg_degree arr hp fp tp b (mem_filter.mp bq).1
  rw [deg_fl] at d
  obtain ⟨m,n,bm,bn,mn,mb,nb⟩ := nbrs d
  have da : deg L C a = 2 := by
    unfold send at sa
    rw [deg_fl] at sa
    split at sa
    · rename_i s; exact s.2
    contradiction
  have path (l) (bl : ({b,l} : Finset Vec) ∈ dbl L C) : l ≠ a := by
    rintro rfl
    exact (qg_two ax ay xy da (qg_symm bl)).elim bx by'
  have mw : m ∈ walls L C := dbl_walls arr.good hc mb (by simp)
  have nw : n ∈ walls L C := dbl_walls arr.good hc nb (by simp)
  have xw : x ∈ walls L C := dbl_walls arr.good hc ax (by simp)
  have yw : y ∈ walls L C := dbl_walls arr.good hc ay (by simp)
  have eq : ((walls L C).erase a).erase b = {x,y} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [insert_subset_iff,(qg_diff ax).symm,(qg_diff ay).symm,bx.symm,by'.symm,xw,yw]
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,bw⟩),card_erase_of_mem aw,f,card_pair xy]
  have r : ({m,n} : Finset Vec) = {x,y} := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_pair mn,card_pair xy])
    rw [← eq]
    simp [insert_subset_iff,bm.symm,bn.symm,path _ mb,path _ nb,mw,nw]
  obtain ⟨l,bd,hd,wd⟩ := w15far arr hp tp fp bq
    (dbl_fl mb (by simp)) (dbl_fl nb (by simp)) mn
  rw [← r] at ta
  exact w15opp arr big cap mb nb mn ba bd (mem_walls.mp aw).2 hd ta wd

theorem w15two (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8)
    (hc : C ∈ T L) (f : (walls L C).card = 4)
    (pos : 1 ≤ (busy L C).card) :
    (∑ l ∈ walls L C, w15fee L (fl C l) l) ≤ 2 := by
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨aw,sa⟩ := mem_filter.mp ha
  obtain ⟨x,y,_,_,xy,ax,ay,_,_,ta⟩ := across arr.good hc aw sa
  have row (b) (bw : b ∈ walls L C) : w15fee L (fl C b) b ≤
      if b ∈ ({x,y} : Finset Vec) then 1 else 0 := by
    split
    · unfold w15fee; split <;> decide
    rename_i no
    simp only [mem_insert,mem_singleton,not_or] at no
    exact (w15bar arr big cap hc f aw sa ax ay xy ta bw no.1 no.2).le
  have s := sum_le_sum row
  rw [←card_filter,filter_mem_eq_inter] at s
  exact s.trans ((card_le_card inter_subset_right).trans card_le_two)
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix
variable {L C P : Finset Vec} {a b x y z : Vec}
theorem w15price2 (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8) (hc : C ∈ T L) :
    2 * (walls L C).card + (∑ l ∈ walls L C, w15fee L (fl C l) l) +
      4 * ((dbl L C).card + (∑ l ∈ walls L C, send L (fl C l) l) + 14) ≤
    6 + (∑ l ∈ walls L C, w15fee L C l) +
      4 * (5 * (walls L C).card + (∑ l ∈ walls L C, send L C l)) := by
  have ineq (l) (hl : l ∈ walls L C) : w15fee L (fl C l) l ≤
      if send L (fl C l) l ≠ 1 ∧ ¬tight L C ∧ 4 ≤ (walls L C).card then 1 else 0 := by
    unfold w15fee
    split
    · rename_i h
      obtain ⟨t,f,q⟩ := h
      have hp := (mem_walls.mp hl).2
      have n := w15neighbour arr big cap hp t f q
      rw [fl_fl] at n
      have d := qg_degree arr hp f t l (mem_filter.mp q).1
      rw [deg_fl] at d
      have nt := (mem_filter.mp q).2
      rw [fl_fl] at nt
      have lo := (sizeFacts arr hc).1
      have four : 4 ≤ (walls L C).card := by
        by_contra! small
        have tri : (walls L C).card = 3 := by omega
        simp [send,tri,d] at nt
      simp [n,four,send,f]
    exact Nat.zero_le _
  have income := sum_le_sum ineq
  have balance : (busy L C).card + (quiet L C).card = (walls L C).card :=
    card_filter_add_card_filter_not ..
  have cell' := cell arr hc
  have sh := sizeFacts arr hc
  rw [busy_sum] at cell' ⊢
  by_cases t : tight L C
  · simp only [t,not_true_eq_false,false_and,and_false,if_false,sum_const_zero] at income
    rcases shape arr hc t with ⟨tri,_⟩|⟨f,b,_⟩
    · omega
    have out : (∑ l ∈ walls L C, w15fee L C l) = (quiet L C).card := by
      simp only [w15fee,t,f,true_and,←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show quiet L C ⊆ walls L C from filter_subset ..)]
    omega
  by_cases f : 4 ≤ (walls L C).card
  · have inc : (∑ l ∈ walls L C, w15fee L (fl C l) l) ≤ (quiet L C).card := by
      simp only [t,not_false_eq_true,f,and_true,← card_filter] at income
      exact income
    unfold tight at t
    rw [busy_sum] at t
    by_cases four : (walls L C).card = 4 ∧ 1 ≤ (busy L C).card
    · have := w15two arr big cap hc four.1 four.2
      omega
    omega
  simp only [f,and_false,if_false,sum_const_zero] at income
  omega

end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset XMGascaBudget
open scoped Classical Matrix
variable {L C P : Finset Vec} {a b x y z : Vec}

theorem w15inc2 {L : Finset Vec} (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8) :
    25 + 7 * (∑ S ∈ vertices L, S.card) + 8 * ((vertices L).filter (·.card = 2)).card ≤
      25 * (vertices L).card := by
  have good := arr.good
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
  have swapPay : ∑ C ∈ T L, ∑ l ∈ walls L C, w15fee L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, w15fee L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩

  have loc := sum_le_sum fun C (hc : C ∈ T L) => w15price2 arr big cap hc
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, swap, swapPay] at loc
  omega

theorem w15budget2 {L : Finset Vec} (arr : Arrangement L) (big : 12 ≤ L.card)
    (cap : ∀ u : Vec, u ≠ 0 → (pencil L u).card ≤ 8) :
    (∑ S ∈ vertices L, gridWeight S.card) + 50 + 3 * L.card ≤ 3 * (L.card * L.card) := by
  have inc := w15inc2 arr big cap
  have pairs := pair_count (show Distinct L from arr.distinct)
  have lim := Nat.le_mul_self L.card
  have one (S) (hs : S ∈ vertices L) :
      gridWeight S.card + 50 = 3 * (S.card * S.card) + 11 * S.card +
        16 * (if S.card = 2 then 1 else 0) := by
    unfold gridWeight
    have lo := (mem_vertices.mp hs).1
    split
    · rename_i e; rw [e]
    have : 3 * 3 ≤ S.card * S.card := Nat.mul_le_mul (by omega) (by omega)
    omega
  have eq := sum_congr rfl one
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter] at eq
  omega

end XMGascaArr.Face
end

section
/-!
# Excluding equality with 150 incidences on 36 marked vertices

With every marked valency at least three, equality forces the unmarked
vertices to be precisely the double vertices. Their number is then 55
and the number of quadrilateral chambers on the sphere would be 20,
contrary to the free action of the two flips and the antipodal map.
-/

namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem indexed_quad {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j)
    (three : ∀ i ∈ I, 3 ≤ (f i).card)
    (lim : ∀ S ∈ V, 2 ≤ S.card ∧ S.card ≤ 8) :
    (∑ i ∈ I, weight (f i).card) ≤ ∑ S ∈ V, weight S.card ∧
    ((∑ i ∈ I, weight (f i).card) = ∑ S ∈ V, weight S.card →
      V.card = I.card + (V.filter (·.card = 2)).card ∧
      (∑ S ∈ V, S.card) = (∑ i ∈ I, (f i).card) + 2 * (V.filter (·.card = 2)).card) := by
  have two (i) (hi : i ∈ I) : 2 ≤ (f i).card := le_trans (by decide : 2 ≤ 3) (three i hi)
  have inc : I.image f ⊆ V := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem i hi (two i hi)
  have on : Set.InjOn f I := fun i hi j hj => inj i hi j hj (two i hi)
  have b := sum_sdiff inc (f := fun S => weight S.card)
  rw [sum_image on] at b
  refine ⟨by omega,?_⟩
  intro eq
  have small : ∑ S ∈ V \ I.image f, weight S.card = 0 := by omega
  have all : ∀ S ∈ V \ I.image f, S.card = 2 := by
    intro S hs
    have z : weight S.card = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp small S hs
    obtain ⟨lo,hi⟩ := lim S (mem_sdiff.mp hs).1
    generalize S.card = n at lo hi z ⊢
    interval_cases n <;> first | rfl | contradiction
  have c := sum_sdiff inc (f := fun S => S.card)
  rw [sum_image on,sum_congr rfl all,sum_const,smul_eq_mul] at c
  have d : V.filter (·.card = 2) = V \ I.image f := by
    ext S
    constructor
    · intro hS
      obtain ⟨hs,sz⟩ := mem_filter.mp hS
      refine mem_sdiff.mpr ⟨hs,?_⟩
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := three i hi
      omega
    · intro hs
      exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,all S hs⟩
  rw [d]
  have n := card_sdiff_add_card_eq_card inc
  rw [card_image_of_injOn on] at n
  omega

theorem dual_quad_aux (weighted_quad : ∀ {L : Finset Vec}, Distinct L →
      23 ≤ L.card → (∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8) →
      ∑ S ∈ vertices L, weight S.card + 14 + L.card ≤ L.card * L.card ∧
      (∑ S ∈ vertices L, weight S.card + 14 + L.card = L.card * L.card →
        7 * (vertices L).card = 7 + 2 * (∑ S ∈ vertices L, S.card) +
          2 * ((vertices L).filter (·.card = 2)).card ∧
        8 ∣ 2 * ((vertices L).filter (·.card = 2)).card + 1 - (vertices L).card))
     {A : Finset Point} (h : OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card)
    (paid : T.card * T.card ≤ (∑ p ∈ A, weight (valency T p)) + 14 + T.card)
    (sat : ∀ p ∈ A, 3 ≤ valency T p) (total : (∑ l ∈ T, l.card) = 150) : False := by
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
        XMGascaBudget.pencil_unique dis nx (nodeForm_ne p) (fun e => ne (inj hl hk e))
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
  have w := weighted_quad dis (by omega) cap
  have i := indexed_quad (I := A) (f := fun p => pencil (T.image v) (nodeForm p))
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
  obtain ⟨vc,ic⟩ := im (by omega)
  obtain ⟨face,quad⟩ := wm (by omega)
  rw [h.1] at vc
  rw [b,total] at ic
  omega

end XMGascaBudget
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem dual_quad {A : Finset Point} (h : OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card)
    (paid : T.card * T.card ≤ (∑ p ∈ A, weight (valency T p)) + 14 + T.card)
    (sat : ∀ p ∈ A, 3 ≤ valency T p) (total : (∑ l ∈ T, l.card) = 150) : False := by
  exact dual_quad_aux (fun d m c => weighted_quad d m c) h good many paid sat total

end XMGascaBudget
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

/-- Three ordinary cross-intersections on either side transfer back to
disjoint trace pairs because a marked point has at least three lines. -/
theorem lift_biclique {A : Finset Point} {T : Finset (Finset Point)} {v : Finset Point → Vec}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card)
    (inj : Set.InjOn v T) (dis : Distinct (T.image v))
    (hv : ∀ l ∈ T, ∀ p ∈ A, v l ⬝ᵥ nodeForm p = 0 ↔ p ∈ l)
    (node : ∀ p ∈ A, (pencil (T.image v) (nodeForm p)).card = valency T p)
    (sat : ∀ p ∈ A, 3 ≤ valency T p)
    (geo : ∃ P Q : Finset Vec, P ⊆ T.image v ∧ Q ⊆ T.image v ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, {a,b} ∈ vertices (T.image v)) :
    ∃ P Q : Finset (Finset Point), P ⊆ T ∧ Q ⊆ T ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, Disjoint a b := by
  obtain ⟨P,Q,pl,ql,pc,qc,pq,ord⟩ := geo
  let F (S : Finset Vec) := T.filter fun l => v l ∈ S
  have cardF (S : Finset Vec) (sub : S ⊆ T.image v) : (F S).card = S.card := by
    have e : (F S).image v = S := by
      ext a
      constructor
      · intro ha
        obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hl).2
      · intro ha
        obtain ⟨l,hl,rfl⟩ := mem_image.mp (sub ha)
        exact mem_image_of_mem v (mem_filter.mpr ⟨hl,ha⟩)
    exact (card_image_of_injOn (inj.mono (show F S ⊆ T from filter_subset _ _))).symm.trans
      (congrArg card e)
  refine ⟨F P,F Q,filter_subset _ _,filter_subset _ _,(cardF P pl).trans pc,(cardF Q ql).trans qc,
    disjoint_left.mpr (fun _ a b => disjoint_left.mp pq (mem_filter.mp a).2 (mem_filter.mp b).2),?_⟩
  intro a ha b hb
  obtain ⟨at',ap⟩ := mem_filter.mp ha
  obtain ⟨bt',bq⟩ := mem_filter.mp hb
  have ne : v a ≠ v b := fun eq => disjoint_left.mp pq (eq ▸ ap) bq
  obtain ⟨_,_,x,nx,e⟩ := mem_filter.mp (ord _ ap _ bq)
  have am : v a ∈ pencil (T.image v) x := by rw [← e]; simp
  have bm : v b ∈ pencil (T.image v) x := by rw [← e]; simp
  refine disjoint_left.mpr ?_
  intro p pa pb
  have pA := (good a at').1.sub pa
  have pe := pencil_unique dis nx (nodeForm_ne p) ne am bm
    (mem_filter.mpr ⟨mem_image_of_mem v at', (hv a at' p pA).mpr pa⟩)
    (mem_filter.mpr ⟨mem_image_of_mem v bt', (hv b bt' p pA).mpr pb⟩)
  have lo := sat p pA
  rw [← node p pA, ← pe, ← e] at lo
  have two : ({v a,v b} : Finset Vec).card ≤ 2 := card_le_two
  omega

theorem arrangement_of_cap {L : Finset Vec} (dis : Distinct L)
    (big : 23 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8) :
    Arrangement L := by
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
  exact arr

theorem indexed_near {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j)
    (three : ∀ i ∈ I, 3 ≤ (f i).card)
    (lim : ∀ S ∈ V, 2 ≤ S.card ∧ S.card ≤ 8) :
    (∑ i ∈ I, weight (f i).card) ≤ ∑ S ∈ V, weight S.card ∧
    ((∑ i ∈ I, weight (f i).card) + 2 ≥ ∑ S ∈ V, weight S.card →
      V.card = I.card + (V.filter (·.card = 2)).card ∧
      (∑ S ∈ V, S.card) = (∑ i ∈ I, (f i).card) + 2 * (V.filter (·.card = 2)).card) := by
  have two (i) (hi : i ∈ I) : 2 ≤ (f i).card := le_trans (by decide : 2 ≤ 3) (three i hi)
  have inc : I.image f ⊆ V := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem i hi (two i hi)
  have on : Set.InjOn f I := fun i hi j hj => inj i hi j hj (two i hi)
  have b := sum_sdiff inc (f := fun S => weight S.card)
  rw [sum_image on] at b
  refine ⟨by omega,?_⟩
  intro eq
  have small : ∑ S ∈ V \ I.image f, weight S.card ≤ 2 := by omega
  have all : ∀ S ∈ V \ I.image f, S.card = 2 := by
    intro S hs
    have z : weight S.card ≤ 2 := (single_le_sum (s := V \ I.image f) (f := fun S : Finset Vec => weight S.card) (fun Q _ => Nat.zero_le (weight Q.card)) hs).trans small
    obtain ⟨lo,hi⟩ := lim S (mem_sdiff.mp hs).1
    generalize S.card = n at lo hi z ⊢
    interval_cases n <;> first | rfl | exfalso; revert z; decide
  have c := sum_sdiff inc (f := fun S => S.card)
  rw [sum_image on,sum_congr rfl all,sum_const,smul_eq_mul] at c
  have d : V.filter (·.card = 2) = V \ I.image f := by
    ext S
    constructor
    · intro hS
      obtain ⟨hs,sz⟩ := mem_filter.mp hS
      refine mem_sdiff.mpr ⟨hs,?_⟩
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := three i hi
      omega
    · intro hs
      exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,all S hs⟩
  rw [d]
  have n := card_sdiff_add_card_eq_card inc
  rw [card_image_of_injOn on] at n
  omega

/-- Reduction of the long-line trace problem to the spherical arrangement.
The two units of slack cannot pay even for one unmarked triple point. -/
theorem dual_biclique (geo : ∀ {L : Finset Vec}, Arrangement L → L.card = 25 →
    (∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 8) → 584 ≤ ∑ S ∈ vertices L, weight S.card →
    (vertices L).card = 36 + ((vertices L).filter (·.card = 2)).card →
    (∑ S ∈ vertices L, S.card) = 150 + 2 * ((vertices L).filter (·.card = 2)).card →
    ∃ P Q : Finset Vec, P ⊆ L ∧ Q ⊆ L ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, {a,b} ∈ vertices L)
    {A : Finset Point} (h : OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T : Finset (Finset Point)}
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : T.card = 25)
    (paid : 584 ≤ ∑ p ∈ A, weight (valency T p))
    (sat : ∀ p ∈ A, 3 ≤ valency T p) (total : (∑ l ∈ T, l.card) = 150) :
    ∃ P Q : Finset (Finset Point), P ⊆ T ∧ Q ⊆ T ∧ P.card = 3 ∧ Q.card = 3 ∧
      Disjoint P Q ∧ ∀ a ∈ P, ∀ b ∈ Q, Disjoint a b := by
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
  have w := weighted_quad dis (by omega) cap
  have i := indexed_near (I := A) (f := fun p => pencil (T.image v) (nodeForm p))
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
  have big : (T.image v).card = 25 := size.trans many
  have wle := w.1
  rw [big] at wle
  obtain ⟨vc,ic⟩ := im (by omega)
  rw [h.1] at vc
  rw [b,total] at ic
  exact lift_biclique good inj dis hv node sat
    (geo (arrangement_of_cap dis (by omega) cap) big cap (by omega) vc ic)

end XMGascaBudget
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem w15traces2 {A : Finset Point} (h : OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {T : Finset (Finset Point)} (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card)
    (many : 23 ≤ T.card) (sat : ∀ p ∈ A, 3 ≤ valency T p) :
    (∑ p ∈ A, gridWeight (valency T p)) + 50 + 3 * T.card ≤ 3 * (T.card * T.card) := by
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
  have arr := arrangement_of_cap dis (by omega) cap
  have bound := w15budget2 arr (by omega) cap
  rw [size] at bound
  let f := fun p => pencil (T.image v) (nodeForm p)
  have incl : A.image f ⊆ vertices (T.image v) := by
    intro S hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    apply pencil_vertex (nodeForm_ne p)
    rw [node p hp]
    exact le_trans (by decide : 2 ≤ 3) (sat p hp)
  have unique : Set.InjOn f A := by
      intro p hp q hq e
      have two : 2 ≤ (pencil (T.image v) (nodeForm p)).card := by
        rw [node p hp]
        exact le_trans (by decide : 2 ≤ 3) (sat p hp)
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
  have l := sum_le_sum_of_subset (f := fun S => gridWeight S.card) incl
  rw [sum_image unique] at l
  have eq : (∑ p ∈ A, gridWeight (f p).card) = ∑ p ∈ A, gridWeight (valency T p) :=
    sum_congr rfl fun p hp => congrArg gridWeight (node p hp)
  rw [eq] at l
  omega

end XMGascaBudget
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}

theorem w15_tight2 (gc : IsGC 7 A)
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card)
    (sat : ∀ p ∈ A, 3 ≤ valency T p) :
    38 * (∑ l ∈ T, l.card) + 6 * (A.filter fun x => valency T x < 4 ∨ 5 < valency T x).card
      + 50 + 3 * T.card ≤ 3 * (T.card * T.card) + 3960 := by
  have main := w15traces2 gc good many sat
  have bound := (dual_eight gc good many).1
  have eq : ∑ p ∈ A, valency T p = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have one (x) (hx : x ∈ A) :
      38 * valency T x + 6 * (if valency T x < 4 ∨ 5 < valency T x then 1 else 0) ≤
      gridWeight (valency T x) + 110 := by
    have lo := sat x hx
    have hi := bound x hx
    generalize valency T x = k at *
    interval_cases k <;> decide
  have s := sum_le_sum one
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,eq,sum_add_distrib,sum_const,
    smul_eq_mul,gc.1] at s
  omega

end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}

theorem w15_slice2 (gc : IsGC 7 A)
    (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (e : E = linesOf A 6 \ G.biUnion id) (f : F ⊆ linesOf A 5 \ G.biUnion id)
    (many : 3 ≤ E.card + F.card) :
    let B := G.biUnion id ∪ E ∪ F
    let m := E.card + F.card
    let N := ∑ R ∈ G, ∑ l ∈ R, l.card
    let k := (A.filter fun x => valency B x < 4 ∨ 5 < valency B x).card
    B.card = 20 + m ∧ (∀ p ∈ A, 3 ≤ valency B p) ∧
    (38 * (N + 6 * E.card + 5 * F.card) + 6 * k + 50 +
      3 * (20 + m) ≤ 3 * ((20 + m) * (20 + m)) + 3960) := by
  intro B m N k
  let C := G.biUnion id
  have pd : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := sep
  have nc : C.card = 20 := by
    unfold C
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => 5) fun R hR => (good R hR).2.1,
      sum_const, smul_eq_mul, g]
  have car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    obtain ⟨R,hR,r⟩ := mem_biUnion.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (card_le_card sdiff_subset)⟩
  have out (k : ℕ) : ∀ l ∈ linesOf A k \ C,
      IsLine A l ∧ l.card = k ∧ l ∉ C := by
    intro l hl
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hl
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,ne⟩
  have six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C := e.symm ▸ out 6
  have five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C := fun l hl => out 5 l (f hl)
  have ce : Disjoint C E := disjoint_left.mpr fun l hl el => (six l el).2.2 hl
  have cf : Disjoint (C ∪ E) F := by
    apply disjoint_left.mpr
    intro l hl fl
    rcases mem_union.mp hl with l1|l2
    · exact (five l fl).2.2 l1
    · have := (five l fl).2.1
      have := (six l l2).2.1
      omega
  have sz : B.card = 20 + m := by
    change (C ∪ E ∪ F).card = 20 + (E.card + F.card)
    rw [card_union_of_disjoint cf,card_union_of_disjoint ce,nc,add_assoc]
  have sat : ∀ p ∈ A, 3 ≤ valency B p := by
    have base := (inc_family_bound (U:=∅) g sep apart (empty_subset A) (by simp)).1
    intro p hp
    exact (base p hp).trans (card_le_card (filter_subset_filter _ (Subset.trans subset_union_left subset_union_left)))
  refine ⟨sz,sat,?_⟩
  have all : ∀ l ∈ B, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with h1|h1
    · rcases mem_union.mp h1 with h2|h2
      · exact car l h2
      · exact ⟨(six l h2).1,by rw [(six l h2).2.1]; decide⟩
    · exact ⟨(five l h1).1,(five l h1).2.1.ge⟩
  have tot : ∑ t ∈ B, t.card = N + 6 * E.card + 5 * F.card := by
    have eq : ∑ l ∈ C, l.card = N := by unfold C; rw [sum_biUnion pd]; rfl
    have a : (∑ l ∈ E, l.card) = 6*E.card := by
      rw [sum_congr rfl (g := fun _ => 6) (fun l hl => (six l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    have b : (∑ l ∈ F, l.card) = 5*F.card := by
      rw [sum_congr rfl (g := fun _ => 5) (fun l hl => (five l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    change (∑ l ∈ C ∪ E ∪ F, l.card) = _
    rw [sum_union cf,sum_union ce,a,b,eq]
  have res := w15_tight2 gc all (by unfold m at sz; omega) sat
  rw [tot,sz] at res
  exact res

end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}

theorem w15_bound2 (gc : IsGC 7 A)
    (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (e : E = linesOf A 6 \ G.biUnion id) (f : F = linesOf A 5 \ G.biUnion id)
    (ne : E.card ≤ 4) :
    let m := E.card + F.card
    let N := ∑ R ∈ G, ∑ l ∈ R, l.card
    let h := N - 120 + E.card
    (4 ≤ h → m ≤ 6) ∧ (3 ≤ h → m ≤ 7) ∧ (2 ≤ h → m ≤ 9) ∧
    ((4 ≤ h ∧ m = 6) ∨ (5 ≤ h ∧ m = 5) →
      (A.filter fun x => valency (G.biUnion id ∪ E ∪ F) x < 4 ∨
                        5 < valency (G.biUnion id ∪ E ∪ F) x).card ≤ 1) := by
  intro m N h
  have low : 120 ≤ N := by
    have s := sum_le_sum (s := G) (f := fun _ => 30) (g := fun R => ∑ l ∈ R, l.card)
      (fun R hR => (good R hR).2.2.ge.trans card_biUnion_le)
    rw [sum_const, smul_eq_mul, g] at s
    exact s
  have test (i : ℕ) (big : 4 ≤ i) (sm : i ≤ m) :
      38 * h + 73 * i ≤ 490 + 3 * (i * i) := by
    unfold h
    unfold m at sm
    obtain ⟨U,su,nu⟩ := exists_subset_card_eq (show i-E.card ≤ F.card by omega)
    have k := (w15_slice2 gc g good priv sep apart e (F:=U) (su.trans f.le) (by omega)).2.2
    rw [show E.card + U.card = i by omega] at k
    unfold N
    simp only [Nat.add_mul,Nat.mul_add] at k
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro high
    by_contra! large
    have := test 7 (by decide) (by omega)
    omega
  · intro high
    by_contra! large
    have := test 8 (by decide) (by omega)
    omega
  · intro high
    by_contra! large
    have := test 10 (by decide) (by omega)
    omega
  intro shape
  unfold h N at shape
  unfold m at shape
  have k := (w15_slice2 gc g good priv sep apart e f.le (by omega)).2.2
  rcases shape with ⟨_,m6⟩|⟨_,m5⟩
  · rw [m6] at k
    omega
  · rw [m5] at k
    omega
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}


theorem w15_row2 (all : ∀ t ∈ T, IsLine A t) (sat : ∀ x ∈ A, 3 ≤ valency T x)
    (sub : D ⊆ T) (ad : a ∈ D) :
    3 * a.card + ((T \ D).filter fun l => Disjoint a l).card +
      (a.filter fun x => 5 ≤ valency T x).card + D.card + (D.biUnion id).card ≤
    T.card + (∑ l ∈ D, l.card) + (a.filter fun x => valency T x = 3).card := by
  have al := all a (sub ad)
  have low (x) (hx : x ∈ a) :
      4 + (if 5 ≤ valency T x then 1 else 0) ≤
      valency T x + (if valency T x = 3 then 1 else 0) := by
    have := sat x (al.sub hx)
    split_ifs <;> omega
  have sm := sum_le_sum low
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←card_filter,←card_filter] at sm
  have eq : ∑ x ∈ a, valency T x = ∑ l ∈ T, (l ∩ a).card := FourFam.occ T a
  rw [eq,← sum_sdiff sub] at sm
  have outside (l) (hl : l ∈ T \ D) :
      (l ∩ a).card + (if Disjoint a l then 1 else 0) ≤ 1 := by
    split
    · rename_i h
      rw [disjoint_iff_inter_eq_empty.mp h.symm,card_empty]
    · exact (all l (mem_sdiff.mp hl).1).overlap al (fun e => (mem_sdiff.mp hl).2 (e.symm ▸ ad))
  have out := sum_le_sum outside
  rw [sum_add_distrib,←card_filter,sum_const,smul_eq_mul,card_sdiff_of_subset sub] at out
  have small : (D.biUnion id \ a).card ≤ ∑ l ∈ D, (l \ a).card := by
    refine (card_le_card ?_).trans (card_biUnion_le (s:=D) (t:=fun l => l \ a))
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    obtain ⟨l,ld,xl⟩ := mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨l,ld,mem_sdiff.mpr ⟨xl,v⟩⟩
  have su : a ⊆ D.biUnion id := fun _ hx => mem_biUnion.mpr ⟨a,ad,hx⟩
  have car := card_le_card su
  have st := card_le_card sub
  rw [card_sdiff_of_subset su] at small
  have same := sum_congr (s₁:=D) rfl (fun l _ => card_sdiff_add_card_inter l a)
  rw [sum_add_distrib] at same
  change (∑ l ∈ D, (l \ a).card) + (∑ l ∈ D, (l ∩ a).card) = (∑ l ∈ D, l.card) at same
  omega

end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}

theorem w15_cash (gc : IsGC 7 A)
    (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (e : E = linesOf A 6 \ G.biUnion id) (f : F = linesOf A 5 \ G.biUnion id)
    (ne : E.card = 4) (nf : 1 ≤ F.card) :
    let B := G.biUnion id ∪ E ∪ F
    let N := ∑ R ∈ G, ∑ l ∈ R, l.card
    let k := (A.filter fun x => valency B x < 4 ∨ 5 < valency B x).card
    F.card ≤ 2 ∧ N + F.card ≤ 122 ∧
      (N + F.card = 122 → k ≤ 1 ∧
        (∀ D ∈ G, ∀ a ∈ D, a.card = 7 →
          ((B \ D).filter fun l => Disjoint a l).card +
          (a.filter fun x => 5 ≤ valency B x).card +
          (N - 90 - (∑ l ∈ D, l.card)) ≤ (a.filter fun x => valency B x = 3).card)) := by
  intro B N k
  obtain ⟨size,sat,grid⟩ := w15_slice2 gc g good priv sep apart e f.le (by omega)
  change B.card = 20 + (E.card + F.card) at size
  have high := w15_bound2 gc g good priv sep apart e f ne.le
  change (4 ≤ N - 120 + E.card → E.card + F.card ≤ 6) ∧ _ at high
  have lim := high.1 (by omega)
  have low : 120 ≤ N := by
    have s := sum_le_sum (s := G) (f := fun _ => 30) (g := fun R => ∑ l ∈ R, l.card)
      (fun R hR => (good R hR).2.2.ge.trans card_biUnion_le)
    rw [sum_const, smul_eq_mul, g] at s
    exact s

  change 38 * (N + 6 * E.card + 5 * F.card) + 6 * k + 50 + 3 * (20 + (E.card + F.card)) ≤
      3 * ((20 + (E.card + F.card)) * (20 + (E.card + F.card))) + 3960 at grid
  rw [ne] at grid
  refine ⟨by omega,?_,fun sharp => ⟨?_,?_⟩⟩
  · rcases (show F.card = 1 ∨ F.card = 2 by omega) with h|h <;> rw [h] at grid <;> omega
  · rcases (show F.card = 1 ∨ F.card = 2 by omega) with h|h <;> rw [h] at grid <;> omega
  intro D hd a ad s
  have rem := sum_le_sum (s:=G.erase D) (f:=fun _ => 30) (g:=fun R => ∑ l ∈ R, l.card)
    (fun R hr => (good R (mem_of_mem_erase hr)).2.2.ge.trans card_biUnion_le)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hd,g] at rem
  have row : (∑ l ∈ D, l.card) + (∑ R ∈ G.erase D, ∑ l ∈ R, l.card) = N :=
    add_sum_erase G (fun R => ∑ l ∈ R, l.card) hd
  have lines : ∀ l ∈ B, IsLine A l := by
    intro l hl
    rcases mem_union.mp hl with i|i
    · rcases mem_union.mp i with j|j
      · obtain ⟨R,r,lr⟩ := mem_biUnion.mp j
        exact (good R r).1 l lr
      · rw [e] at j
        exact trace_mem.mp (mem_filter.mp (mem_sdiff.mp j).1).1
    · rw [f] at i
      exact trace_mem.mp (mem_filter.mp (mem_sdiff.mp i).1).1
  have db : D ⊆ B := fun l hl =>
    mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨D,hd,hl⟩))
  have t := w15_row2 lines sat db ad
  rw [s,(good D hd).2.1,(good D hd).2.2,size,ne] at t
  omega
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}

theorem w15_rich (gc : IsGC 7 A)
    (good : ∀ l ∈ T, IsLine A l ∧ 5 ≤ l.card) (many : 23 ≤ T.card)
    (sat : ∀ p ∈ A, 3 ≤ valency T p) :
    44 * (∑ l ∈ T, l.card) + 6 * (A.filter fun x => valency T x < 5 ∨ 6 < valency T x).card
      + 50 + 3 * T.card ≤ 3 * (T.card * T.card) + 5040 := by
  have main := w15traces2 gc good many sat
  have bound := (dual_eight gc good many).1
  have eq : ∑ p ∈ A, valency T p = ∑ l ∈ T, l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl => congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have one (x) (hx : x ∈ A) :
      44 * valency T x + 6 * (if valency T x < 5 ∨ 6 < valency T x then 1 else 0) ≤
      gridWeight (valency T x) + 140 := by
    have lo := sat x hx
    have hi := bound x hx
    generalize valency T x = k at *
    interval_cases k <;> decide
  have s := sum_le_sum one
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,eq,sum_add_distrib,sum_const,
    smul_eq_mul,gc.1] at s
  omega

theorem w15_cut (gc : IsGC 7 A)
    (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (e : E = linesOf A 6 \ G.biUnion id) (f : F ⊆ linesOf A 5 \ G.biUnion id)
    (many : 3 ≤ E.card + F.card) :
    let B := G.biUnion id ∪ E ∪ F
    let m := E.card + F.card
    let N := ∑ R ∈ G, ∑ l ∈ R, l.card
    let k := (A.filter fun x => valency B x < 5 ∨ 6 < valency B x).card
    B.card = 20 + m ∧ (∀ p ∈ A, 3 ≤ valency B p) ∧
    (44 * (N + 6 * E.card + 5 * F.card) + 6 * k + 50 +
      3 * (20 + m) ≤ 3 * ((20 + m) * (20 + m)) + 5040) := by
  intro B m N k
  let C := G.biUnion id
  have pd : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := sep
  have nc : C.card = 20 := by
    unfold C
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => 5) fun R hR => (good R hR).2.1,
      sum_const, smul_eq_mul, g]
  have car : ∀ l ∈ C, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    obtain ⟨R,hR,r⟩ := mem_biUnion.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (card_le_card sdiff_subset)⟩
  have out (k : ℕ) : ∀ l ∈ linesOf A k \ C,
      IsLine A l ∧ l.card = k ∧ l ∉ C := by
    intro l hl
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hl
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,ne⟩
  have six : ∀ l ∈ E, IsLine A l ∧ l.card = 6 ∧ l ∉ C := e.symm ▸ out 6
  have five : ∀ l ∈ F, IsLine A l ∧ l.card = 5 ∧ l ∉ C := fun l hl => out 5 l (f hl)
  have ce : Disjoint C E := disjoint_left.mpr fun l hl el => (six l el).2.2 hl
  have cf : Disjoint (C ∪ E) F := by
    apply disjoint_left.mpr
    intro l hl fl
    rcases mem_union.mp hl with l1|l2
    · exact (five l fl).2.2 l1
    · have := (five l fl).2.1
      have := (six l l2).2.1
      omega
  have sz : B.card = 20 + m := by
    change (C ∪ E ∪ F).card = 20 + (E.card + F.card)
    rw [card_union_of_disjoint cf,card_union_of_disjoint ce,nc,add_assoc]
  have sat : ∀ p ∈ A, 3 ≤ valency B p := by
    have base := (inc_family_bound (U:=∅) g sep apart (empty_subset A) (by simp)).1
    intro p hp
    exact (base p hp).trans (card_le_card (filter_subset_filter _ (Subset.trans subset_union_left subset_union_left)))
  refine ⟨sz,sat,?_⟩
  have all : ∀ l ∈ B, IsLine A l ∧ 5 ≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with h1|h1
    · rcases mem_union.mp h1 with h2|h2
      · exact car l h2
      · exact ⟨(six l h2).1,by rw [(six l h2).2.1]; decide⟩
    · exact ⟨(five l h1).1,(five l h1).2.1.ge⟩
  have tot : ∑ t ∈ B, t.card = N + 6 * E.card + 5 * F.card := by
    have eq : ∑ l ∈ C, l.card = N := by unfold C; rw [sum_biUnion pd]; rfl
    have a : (∑ l ∈ E, l.card) = 6*E.card := by
      rw [sum_congr rfl (g := fun _ => 6) (fun l hl => (six l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    have b : (∑ l ∈ F, l.card) = 5*F.card := by
      rw [sum_congr rfl (g := fun _ => 5) (fun l hl => (five l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    change (∑ l ∈ C ∪ E ∪ F, l.card) = _
    rw [sum_union cf,sum_union ce,a,b,eq]
  have res := w15_rich gc all (by unfold m at sz; omega) sat
  rw [tot,sz] at res
  exact res

theorem w15_outer (gc : IsGC 7 A)
    (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (e : E = linesOf A 6 \ G.biUnion id) (f : F = linesOf A 5 \ G.biUnion id)
    (ne : E.card ≤ 4) :
    let m := E.card + F.card
    let N := ∑ R ∈ G, ∑ l ∈ R, l.card
    let h := N - 120 + E.card
    m ≤ 13 ∧ (1 ≤ h → m ≤ 12) := by
  intro m N h
  have low : 120 ≤ N := by
    have s := sum_le_sum (s := G) (f := fun _ => 30) (g := fun R => ∑ l ∈ R, l.card)
      (fun R hR => (good R hR).2.2.ge.trans card_biUnion_le)
    rw [sum_const, smul_eq_mul, g] at s
    exact s
  have test (i : ℕ) (big : 4 ≤ i) (sm : i ≤ m) :
      44 * h + 103 * i ≤ 850 + 3 * (i * i) := by
    unfold h
    unfold m at sm
    obtain ⟨U,su,nu⟩ := exists_subset_card_eq (show i-E.card ≤ F.card by omega)
    have k := (w15_cut gc g good priv sep apart e (F:=U) (su.trans f.le) (by omega)).2.2
    rw [show E.card + U.card = i by omega] at k
    unfold N
    simp only [Nat.add_mul,Nat.mul_add] at k
    omega
  constructor
  · by_contra! large
    have := test 14 (by decide) (by omega)
    omega
  · intro high
    by_contra! large
    have := test 13 (by decide) (by omega)
    omega
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaArr.Face XMGascaFaces XMGascaBudget
open scoped Classical
variable {A Z a : Finset Point} {T D E F C : Finset (Finset Point)} {G : Finset (Finset (Finset Point))}

theorem w15_border (gc : IsGC 7 A)
    (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (e : E = linesOf A 6 \ G.biUnion id) (f : F = linesOf A 5 \ G.biUnion id)

    (mass : 120 ≤ ∑ R ∈ G, ∑ l ∈ R, l.card) :
    let B := G.biUnion id ∪ E ∪ F
    let N := ∑ R ∈ G, ∑ l ∈ R, l.card
    let h := N - 120 + E.card
    let m := E.card + F.card
    (2 ≤ h → m = 9 → ∀ x ∈ A, valency B x = 4 ∨ valency B x = 5) ∧
    (1 ≤ h → m = 12 → (∀ x ∈ A, valency B x = 5 ∨ valency B x = 6) ∧
      ∀ D ∈ G, ∀ a ∈ D, a.card = 7 → E.card = 0 ∧ (∑ l ∈ D, l.card) = 31 ∧
      ((B \ D).filter fun l => Disjoint a l).card = 0) := by
  intro B N h m
  change 120 ≤ N at mass
  constructor
  · intro high nine x hx
    unfold h at high
    unfold m at nine
    obtain ⟨_,_,pay⟩ := w15_slice2 gc g good priv sep apart e f.le (by omega)
    rw [nine] at pay
    by_contra! bad
    have low : 0 < (A.filter fun y => valency (G.biUnion id ∪ E ∪ F) y < 4 ∨
          5 < valency (G.biUnion id ∪ E ∪ F) y).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by change valency B x < 4 ∨ 5 < valency B x; omega⟩⟩
    unfold N at mass high
    omega
  intro high twelve
  unfold h at high
  unfold m at twelve
  obtain ⟨size,sat,pay⟩ := w15_cut gc g good priv sep apart e f.le (by omega)
  rw [twelve] at pay size
  have mid (x) (hx : x ∈ A) : valency B x = 5 ∨ valency B x = 6 := by
    by_contra! bad
    have low : 0 < (A.filter fun y => valency (G.biUnion id ∪ E ∪ F) y < 5 ∨
          6 < valency (G.biUnion id ∪ E ∪ F) y).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by change valency B x < 5 ∨ 6 < valency B x; omega⟩⟩
    unfold N at mass high
    omega
  refine ⟨mid,?_⟩
  intro D hd a ad s
  have rem := sum_le_sum (s:=G.erase D) (f:=fun _ => 30) (g:=fun R => ∑ l ∈ R, l.card)
    (fun R hr => (good R (mem_of_mem_erase hr)).2.2.ge.trans card_biUnion_le)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hd,g] at rem
  have row : (∑ l ∈ D, l.card) + (∑ R ∈ G.erase D, ∑ l ∈ R, l.card) = N :=
    add_sum_erase G (fun R => ∑ l ∈ R, l.card) hd
  have lines : ∀ l ∈ B, IsLine A l := by
    intro l hl
    rcases mem_union.mp hl with i|i
    · rcases mem_union.mp i with j|j
      · obtain ⟨R,r,lr⟩ := mem_biUnion.mp j
        exact (good R r).1 l lr
      · rw [e] at j
        exact trace_mem.mp (mem_filter.mp (mem_sdiff.mp j).1).1
    · rw [f] at i
      exact trace_mem.mp (mem_filter.mp (mem_sdiff.mp i).1).1
  have db : D ⊆ B := fun l hl =>
    mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨D,hd,hl⟩))
  have t := w15_row2 lines sat db ad

  have hi : (a.filter fun x => 5 ≤ valency (G.biUnion id ∪ E ∪ F) x) = a :=
    filter_eq_self.mpr fun x hx => by
      change 5 ≤ valency B x
      have := mid x ((good D hd).1 a ad |>.sub hx)
      omega
  have zero : (a.filter fun x => valency (G.biUnion id ∪ E ∪ F) x = 3) = ∅ :=
    filter_eq_empty_iff.mpr fun x hx => by
      change valency B x ≠ 3
      have := mid x ((good D hd).1 a ad |>.sub hx)
      omega
  change B.card = 20 + 12 at size
  rw [hi,zero,card_empty,s,(good D hd).2.1,(good D hd).2.2,size] at t
  unfold N at *
  omega
end OMA.S_g_gasca_maeztu_7.XM
end


namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
set_option maxHeartbeats 6000000 in
theorem w17_geom :
  let P:=Finset (ℝ × ℝ)
  ∀ X : P, IsGC 7 X →
    let ln:=fun Y l : P => ∃ u : ℝ × ℝ × ℝ,
      (u.1≠0 ∨ u.2.1≠0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l, ln X l→l.card≤7) →
    (∀ a b c, ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D : Finset P, (∀ l∈D, ln X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R : Finset P => X \ R.biUnion id
    ∀ G : Finset (Finset P), G.card=4 →
    (∀ R, R∈G ↔ (∀ l∈R, ln X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G, ∀ Q∈G, R≠Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G, IsGC 2 (M R)∧(∀ l, ln X l→(l∩M R).card≤3)∧
      (let T:=(M R).powerset.filter fun l => ln (M R) l∧l.card=3
       3≤T.card∧T.card≤4)∧
      ∀ x∈M R, ∀ S : Finset P, S.card=7 →
        (∀ l∈S, ln X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l, ln X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G, ∀ Q∈G, R≠Q →
      (∑ x∈Q.biUnion id, ((R.filter fun l => x∈l).card-1)) +
      (∑ x∈R.biUnion id, ((Q.filter fun l => x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G, ∑ l∈R, l.card)≤123 →
    (∀ R∈G, (∑ l∈R, l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l, ln X l→l.card=7→l∈L) →
    L.card≤5 →
    let S:=fun k => (X.powerset.filter (ln X)).filter fun l => l.card=k
    let E:=fun k => S k \ G.biUnion id
    let e:=(E 6).card
    ((∀ y∈Z, (L.filter fun t => y∈t).card≤2)∧(∀ R∈G,(L∩R).card≤2)) →
    let f := (E 5).card
    (∑ R∈G,∑ l∈R,l.card)=121 → e=0 → f=12 → 2≤L.card →
    (∃ R ∈ G, L ⊆ R) ∧ (∀ a ∈ L, ∀ t ∈ E 5, ¬ Disjoint a t) := by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e geometry f net zero nf two
  have hi : 1 ≤ (∑ R∈G,∑ l∈R,l.card)-120+e := by omega
  let B := E 6
  have be : B = XM.linesOf X 6 \ G.biUnion id := rfl
  have gg : ∀ R ∈ G, (∀ l ∈ R, XM.IsLine X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30 :=
    fun R hr => (fam R).mp hr
  have dis := fun R hr Q hq hne => (sep R hr Q hq hne).1
  have apart := fun R hr Q hq hne => (sep R hr Q hq hne).2
  have fe : E 5 = XM.linesOf X 5 \ G.biUnion id := rfl
  have lo := sum_le_sum (s:=G) (f:=fun _ => 30) (g:=fun R => ∑ l ∈ R, l.card)
    (fun R hr => (gg R hr).2.2.ge.trans card_biUnion_le)
  rw [sum_const,smul_eq_mul,g] at lo
  obtain ⟨_,twelve⟩ := XM.w15_border gc g gg priv dis apart be fe lo
  have sum12 : B.card + (E 5).card = 12 := by change e + f = 12; omega
  have bound := (twelve hi sum12).2
  have high (D) (hd : D ∈ G) (a) (ad : a ∈ D) (sa : a.card = 7) :
      (∑ l ∈ D, l.card) = 31 := (bound D hd a ad sa).2.1
  constructor
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨ac,sa⟩ := mem_filter.mp ha
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ac
    refine ⟨R,hr,?_⟩
    intro b hb
    obtain ⟨bc,sb⟩ := mem_filter.mp hb
    obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp bc
    by_cases eq : Q = R
    · exact eq ▸ bq
    have qr := mem_erase.mpr ⟨eq,hq⟩
    have k := sum_le_sum (s:=(G.erase R).erase Q) (f:=fun _ => 30) (g:=fun R => ∑ l ∈ R, l.card)
      (fun U hu => (gg U (mem_of_mem_erase (mem_of_mem_erase hu))).2.2.ge.trans card_biUnion_le)
    rw [sum_const,smul_eq_mul,card_erase_of_mem qr,card_erase_of_mem hr,g] at k
    have mass : (∑ R∈G,∑ l∈R,l.card) ≤ 121 := net.le
    rw [← add_sum_erase _ _ hr,← add_sum_erase _ _ qr,high R hr a ar sa,high Q hq b bq sb] at mass
    omega
  intro a ha t ht d
  obtain ⟨ac,sa⟩ := mem_filter.mp ha
  obtain ⟨D,hd,ad⟩ := mem_biUnion.mp ac
  have out : t ∉ D := fun ht' => (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨D,hd,ht'⟩)
  have q := (bound D hd a ad sa).2.2
  have pos := card_pos.mpr (show (((G.biUnion id ∪ B ∪ E 5) \ D).filter fun l => Disjoint a l).Nonempty from
    ⟨t,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ ht,out⟩,d⟩⟩)
  exact Nat.ne_of_gt pos q
end OMA.S_g_gasca_maeztu_7

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  exact OMA.S_g_gasca_maeztu_7.w17_geom
