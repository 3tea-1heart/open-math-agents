import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Five exterior sixes with seven core incidences

At union size 27, at least three carrier lines have seven nodes. At least
one of those carriers misses an exterior six, and each misses at most two.
Counting users of both carriers excludes the case of exactly two.

The proof counts factors in covers of the twelve core nodes. A dual
arrangement count rules out a point on three exterior sixes. Among
the remaining configurations we charge the covers using four or five
exterior lines separately, controlling repeated choices by interpolation.
Finally we count users of a seven-node carrier and an exterior line
that misses it, to handle the case of just two seven-node carriers.

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
-/

section
open Finset renaming mem_filter → mFil, mem_biUnion → mBi, mem_sdiff → mDiff, mem_inter → mInt, card_le_card → cLe, mem_erase → mDel, card_erase_of_mem → cDel, card_sdiff_add_card_inter → cSplit, sum_add_distrib → sumAdd, inter_subset_left → intL, sum_le_sum → sumLe, eq_of_subset_of_card_le → subEq, disjoint_left → djL, sum_const → sumK, card_union_of_disjoint → cUnD, filter_subset → filSub, card_biUnion_le → cBi, inter_subset_right → intR, card_union_add_card_inter → cUnI, filter_mem_eq_inter → filInt, card_sdiff_of_subset → cDiff, mem_union_right → inUnR, mem_union_left → inUnL, singleton_subset_iff → singSub, mem_singleton → inSing
open Finset
open scoped Classical

section
section
namespace OMA.S_g_gasca_maeztu_7
abbrev Point:=ℝ × ℝ
abbrev Equation:=ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):=u.1*p.1+u.2.1*p.2+u.2.2=0
noncomputable def lineSet (X:Finset Point) (u:Equation):=X.filter (through u)

theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7→Equation}
    (cover:∀p∈X,(∃i,through (L i) p)↔p≠x) :
    (univ.biUnion fun i=>lineSet X (L i))=X.erase x := by
  ext p
  simp only [mBi,mem_univ,true_and,lineSet,mFil,mDel]
  constructor
  · rintro ⟨i,hp,hi⟩
    exact ⟨(cover p hp).mp ⟨i,hi⟩,hp⟩
  · rintro ⟨hne,hp⟩
    obtain ⟨i,hi⟩:=(cover p hp).mpr hne
    exact ⟨i,hp,hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
abbrev Curve:=MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):=MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve →ₐ[ℝ] ℝ:=MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve :=
  C u.1*X 0+C u.2.1*X 1+C u.2.2

theorem form_through (u:Equation) (p:Point) :
    valAt p (form u)=0↔through u p := by
  simp [valAt,form,through]

theorem form_degree (u:Equation):(form u).totalDegree≤1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e=>e)≤ d}
private theorem exps_iff (d:ℕ) (m:Fin 2 →₀ ℕ) :
    m∈exps d↔m 0+m 1≤ d := by
  simp only [exps,Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
private def expEquiv (d:ℕ):↥(exps d) ≃ (Σ i:Fin (d+1),Fin (i.val+1)) where
  toFun m:=⟨⟨m.1 0+m.1 1,Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij:=⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,ij.1.val - ij.2.val],by
    rw [exps_iff]
    change ij.2.val+(ij.1.val - ij.2.val)≤ d
    have:=ij.2.isLt
    have:=ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j+(i - j)=i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d)=(d+2)*(d+1)/2 := by
  let E:=expEquiv d
  let:Fintype ↥(exps d):=Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d))=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sumAdd,sumK,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i=>i),sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1)=(d+1)*d+2*(d+1) by ring]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
def samples (A:Finset Point) (d:ℕ):DSpace d →ₗ[ℝ] (↥A→ℝ) where
  toFun f p:=valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val+g.val)=_
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val)=a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃q:DSpace n,∀y:↥A,samples A n q y=if y=x then 1 else 0 := by
  obtain ⟨L,_,cov⟩:=h.2 x.val x.property
  let F:=∏ i:Fin n,form (L i)
  have degree:F.totalDegree≤ n := by
    refine (totalDegree_finsetProd univ (fun i=>form (L i))).trans ?_
    simpa using (sumLe (s:=(univ:Finset (Fin n)))
      (fun i _=>form_degree (L i)))
  have hx:valAt x.val F≠0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e=>(cov x.val x.property).mp ⟨i,(form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩,?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F)=_
  rw [map_smul,smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i,hi⟩:=(cov y.val y.property).mpr (fun he=>e (Subtype.ext he))
    have z:valAt y.val F=0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]

theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp

theorem interpolation_inj {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]

theorem vanishing_zero {n:ℕ} {A:Finset Point} (h:IsGC n A) (f:Curve)
    (hd:f.totalDegree≤ n) (hv:∀p∈A,valAt p f=0):f=0 := by
  let g:DSpace n:=⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z:g=0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p=>hv p.val p.property
  exact congrArg Subtype.val z

theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card<(d+2)*(d+1)/2) :
    ∃f:Curve,f≠0∧f.totalDegree≤ d∧∀p∈A,valAt p f=0 := by
  by_contra hh
  have hinj:Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val,fun e=>hn (Subtype.ext e),(mem_restrictTotalDegree _ _ _).mp
      f.property,?_⟩
    exact fun p hp=>congrFun hf ⟨p,hp⟩
  have m:=LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem off_curve {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤ n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤ d) :
    (n-d+2)*(n-d+1)/2≤(A.filter fun p=>valAt p f≠0).card := by
  by_contra! small
  obtain ⟨g,ng,dg,zeros⟩:=small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z:valAt p f=0
  · rw [z,zero_mul]
  · rw [zeros p (mFil.mpr ⟨hp,z⟩),mul_zero]

theorem curve_capacity {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤ n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤ d) :
    (A.filter fun p=>valAt p f=0).card+(n-d+2)*(n-d+1)/2≤(n+2)*(n+1)/2 := by
  rw [← h.1,← card_filter_add_card_filter_not (s:=A) (fun p=>valAt p f=0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _

theorem form_ne_zero {u:Equation} (hu:u.1≠0∨u.2.1≠0):form u≠0 := by
  intro z
  have hv (p:Point):through u p:=(form_through u p).mp (by rw [z,map_zero])
  have c:=hv (0,0)
  have a:=hv (1,0)
  have b:=hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith

theorem union_capacity {n:ℕ} {A:Finset Point} (h:IsGC n A)
    {ι:Type} (s:Finset ι) (L:ι→Equation)
    (good:∀i∈s,(L i).1≠0∨(L i).2.1≠0) (e:s.card≤ n) :
    (s.biUnion fun i=>lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2≤(n+2)*(n+1)/2 := by
  let f:=∏ i∈s,form (L i)
  have nn:f≠0:=prod_ne_zero_iff.mpr fun i hi=>form_ne_zero (good i hi)
  have degree:f.totalDegree≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sumLe (s:=s) (fun i _=>form_degree (L i))
  refine le_trans (Nat.add_le_add_right (cLe ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i,hi,hpi⟩:=mBi.mp hp
  obtain ⟨ha,z⟩:=mFil.mp hpi
  refine mFil.mpr ⟨ha,?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)

theorem exclusive_nodes {A:Finset Point} (h:IsGC 7 A)
    {x:Point} (hx:x∈A) {L:Fin 7→Equation}
    (good:∀i,(L i).1≠0∨(L i).2.1≠0)
    (cov:∀y∈A,(∃i,through (L i) y)↔y≠x)
    (i:Fin 7) :
    2≤((lineSet A (L i)) \ ((univ.erase i).biUnion fun j=>lineSet A (L j))).card := by
  let B:=(univ.erase i).biUnion fun j=>lineSet A (L j)
  have en:(univ.erase i).card=6 := by simp
  have p:=union_capacity h (univ.erase i) L (fun j _=>good j) (by omega)
  rw [en] at p
  have b:B.card≤33 := by unfold B; omega
  have ss:B⊆A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q:(A.erase x) \ B⊆lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he,no⟩:=mDiff.mp hy
    obtain ⟨ne,ha⟩:=mDel.mp he
    obtain ⟨j,z⟩:=(cov y ha).mpr ne
    have ji:j=i := by
      by_contra a
      exact no (mBi.mpr ⟨j,mDel.mpr ⟨a,mem_univ _⟩,mFil.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mDiff.mpr ⟨mFil.mpr ⟨ha,z⟩,no⟩
  refine le_trans ?_ (cLe q)
  rw [cDiff ss,cDel hx,h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
def proper (u:Equation):Prop:=u.1≠0∨u.2.1≠0
def IsLine (A S:Finset Point):Prop:=∃u:Equation,proper u∧S=lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop :=
  ∀u:Equation,proper u→(lineSet A u).card≤ k
lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S⊆A := by
  obtain ⟨u,_,rfl⟩:=h
  exact filSub _ _
lemma IsLine.le {A S:Finset Point} (h:IsLine A S) {k:ℕ} (cap:Capped A k) :
    S.card≤ k := by
  obtain ⟨u,g,rfl⟩:=h
  exact cap u g
private theorem same_direction {u v:Equation} {x y:Point} (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1*v.2.1 - u.2.1*v.1=0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1)=0 by
      linear_combination v.2.1*hx - v.2.1*hy - u.2.1*gx+u.2.1*gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2)=0 by
      linear_combination -v.1*hx+v.1*hy+u.1*gx - u.1*gy)).resolve_left nd

theorem through_of_shared {u v:Equation} {x y z:Point} (g:proper u) (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y)
    (hz:through u z):through v z := by
  have d:=same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.1*gx+v.1*hz - v.1*hx+(z.2-x.2)*d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.2.1*gx+v.2.1*hz - v.2.1*hx - (z.1-x.1)*d)).resolve_left b

theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S≠T):(S∩T).card≤1 := by
  obtain ⟨u,hu,rfl⟩:=h
  obtain ⟨v,hv,rfl⟩:=g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mInt,mFil] at hx hy
  apply ne
  ext z
  simp only [lineSet,mFil]
  exact and_congr_right fun _=>⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A:Finset Point) (x:Point) (S:Finset (Finset Point)):Prop :=
  S.card=7∧(∀l∈S,IsLine A l)∧S.biUnion id=A.erase x

theorem cover_as_sets {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    {L:Fin 7→Equation} (good:∀i,proper (L i))
    (cov:∀p∈A,(∃i,through (L i) p)↔p≠x) :
    IsCover A x (univ.image (fun i=>lineSet A (L i))) := by
  have inj:Function.Injective (fun i=>lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i)=lineSet A (L j) at eq
    by_contra diff
    have cap:=exclusive_nodes h hx good cov i
    have sub:lineSet A (L i)⊆((univ.erase i).biUnion fun k=>lineSet A (L k)) := by
      exact fun a ha=>mBi.mpr ⟨j,mDel.mpr ⟨Ne.symm diff,mem_univ j⟩,eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩:=mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov

theorem obtain_cover {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A) :
    ∃S,IsCover A x S := by
  obtain ⟨L,good,cov⟩:=h.2 x hx
  exact ⟨_,cover_as_sets (L:=L) h hx good cov⟩
def users (A:Finset Point) (S:Point→Finset (Finset Point)) (l:Finset Point) :=
  A.filter fun y=>l∈S y
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
def restrictLine (m b:ℝ):Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C b]
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b:ℝ) (R:Finset Point) (d:ℕ):Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)

theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d↔∀p∈R,valAt p f.val=0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp=>congrFun h ⟨p,hp⟩,fun h=>funext fun p=>h p.val p.property⟩

theorem mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ} :
    p∈V m b R d↔∃f:Curve,f.totalDegree≤ d ∧
      (∀x∈R,valAt x f=0)∧restrictLine m b f=p := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b:ℝ) (R:Finset Point) (d:ℕ) :
    Module.Finite ℝ (V m b R d) := by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
def residualProduct (S:Point→Finset (Finset Point)) (l:Finset Point)
    (u:Finset Point→Equation) (y:Point):Curve :=
  ∏ t∈(S y).erase l,form (u t)

theorem residual_separator {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point}
    {u:Finset Point→Equation} (line:∀t,IsLine A t→t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (residualProduct S l u y).totalDegree≤6∧valAt y (residualProduct S l u y)≠0 ∧
      ∀x∈A,x∉l→x≠y→valAt x (residualProduct S l u y)=0 := by
  obtain ⟨ha,hl⟩:=mFil.mp hy
  have hh:=cov y ha
  unfold residualProduct
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:=sumLe (s:=(S y).erase l) (fun t _=>form_degree (u t))
    simpa [cDel hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k:=(mDel.mp ht).2
    have a:y∈t := by
      rw [line t (hh.2.1 t k)]
      exact mFil.mpr ⟨ha,(form_through _ _).mp he⟩
    have b:y∈(S y).biUnion id:=mBi.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a:x∈(S y).biUnion id := by rw [hh.2.2]; exact mDel.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩:=mBi.mp a
    change x∈t at hxt
    have neq:t≠l:=fun e=>hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mDel.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mFil.mp hxt).2

theorem user_product {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (m b:ℝ)
    {u:Finset Point→Equation} (line:∀t,IsLine A t→t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (∏ t∈(S y).erase l,restrictLine m b (form (u t)))∈V m b (A \ (l∪users A S l)) 6 := by
  obtain ⟨hf,_,z⟩:=residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩:=mDiff.mp hx
    exact z x xa (fun a=>xn (inUnL _ a))
      (fun e=>xn (inUnR _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Polynomial

theorem linear_coprime_of_sep {P Q:ℝ[X]} (deg:P.natDegree=1)
    (sep:∀r:ℝ,P.eval r=0→Q.eval r≠0):IsCoprime P Q := by
  have nz:P≠0:=ne_zero_of_natDegree_gt (show 0<P.natDegree by omega)
  have d:P.degree=1 := by rw [degree_eq_natDegree nz,deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩:=Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e:P.eval r=0:=hr
  apply sep r e
  rw [eval_mul,e,zero_mul]

theorem common_dvd_prod_inter {α:Type*} [DecidableEq α]
    {B C:Finset α} {f:α→ℝ[X]}
    (co:∀u∈B,∀v∈C,u≠v→IsCoprime (f u) (f v))
    {g:ℝ[X]} (hB:g∣∏ u∈B,f u) (hC:g∣∏ u∈C,f u) :
    g∣∏ u∈B∩C,f u := by
  have cop:IsCoprime (∏ u∈B,f u) (∏ v∈C \ (B∩C),f v) := by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc,hn⟩:=mDiff.mp hv
    exact co u hu v hvc fun e=>hn (mInt.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B∩C⊆C from intR)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial

theorem transverse_forms {A:Finset Point} (T:Finset (Finset Point))
    (u:Finset Point→Equation) (good:∀t∈T,proper (u t))
    (trace:∀t∈T,t=lineSet A (u t)) :
    ∃m b:ℝ,(∀p∈A,p.2≠m*p.1+b) ∧
      (∀t∈T,(restrictLine m b (form (u t))).natDegree=1) ∧
      (∀t∈T,∀w∈T,t≠w→∀r:ℝ,
        (restrictLine m b (form (u t))).eval r=0 →
        (restrictLine m b (form (u w))).eval r≠0) := by
  let slopes:=T.image fun t=>-(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩:=slopes.exists_notMem
  have nz (t) (ht:t∈T):(u t).1+(u t).2.1*m≠0 := by
    intro e
    by_cases c:(u t).2.1=0
    · exact (good t ht).elim (fun h=>h (by simpa [c] using e)) (fun h=>h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i:↥(T ×ˢ T)):Set ℝ :=
    {b | i.val.1≠i.val.2∧∃r:ℝ,through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i:↥(T ×ˢ T)):(bad i).Finite := by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht:=(mem_product.mp i.property).1
    have hw:=(mem_product.mp i.property).2
    by_contra bc
    have diff:(r,m*r+b)≠(s,m*s+c) := by
      simp only [Ne,Prod.mk.injEq]
      rintro ⟨rfl,e⟩
      exact bc (add_left_cancel e)
    apply ne
    refine (trace _ ht).trans (Eq.trans ?_ (trace _ hw).symm)
    unfold lineSet
    apply filter_congr
    intro z _
    exact ⟨through_of_shared (good _ ht) diff hr hs hr' hs',
      through_of_shared (good _ hw) diff hr' hs' hr hs⟩
  let pts:=A.image fun p=>p.2 - m*p.1
  obtain ⟨b,hb⟩:=(pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t):restrictLine m b (form (u t)) =
      C ((u t).1+(u t).2.1*m)*X+C ((u t).2.1*b+(u t).2.2) := by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r:ℝ) (h:(restrictLine m b (form (u t))).eval r=0) :
      through (u t) (r,m*r+b) := by
    simp only [val,eval_add,eval_mul,eval_C,eval_X] at h
    unfold through
    dsimp
    linear_combination h
  refine ⟨m,b,?_,?_,?_⟩
  · intro p hp e
    exact hb (.inl (mem_image.mpr ⟨p,hp,by linarith⟩))
  · intro t ht
    rw [val,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (nz t ht),natDegree_X]
    · rw [natDegree_C_mul (nz t ht),natDegree_X,natDegree_C]; decide
  · intro t ht w hw ne r hr hr'
    exact hb (.inr (Set.mem_iUnion.mpr ⟨⟨(t,w),mem_product.mpr ⟨ht,hw⟩⟩,
      ne,r,root t r hr,root w r hr'⟩))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
noncomputable def timesX:K[X] →ₗ[K] K[X]:=LinearMap.mulLeft K X
abbrev Space (K:Type*) [Field K]:=Submodule K K[X]
noncomputable def Up (V:Space K):=V ⊔ V.map timesX
noncomputable def Down (V:Space K):=V ⊓ V.comap timesX

theorem injX:Function.Injective (timesX (K:=K)) := by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h

theorem map_dim (V:Space K) :
    finrank K (V.map timesX)=finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K:=K)) (injX (K:=K)) V).finrank_eq.symm

theorem conservation (V:Space K) [FiniteDimensional K V] :
    finrank K (Up V)+finrank K (Down V)=2*finrank K V := by
  have h:(Down V).map timesX=V ⊓ V.map timesX := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq,map_dim,two_mul]

theorem ne_bot (V:Space K) (h:0<finrank K V):V≠⊥ := by
  intro eq
  subst V
  simp at h

theorem strict (V:Space K) (h:0<finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d):V<Up V := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i:ℕ):∃q∈V,q≠0∧i≤ q.natDegree := by
    induction i with
    | zero=>exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨q,hq,nz,deg⟩:=ih
      refine ⟨X*q,incl ((show V.map timesX≤ Up V from le_sup_right) (show timesX q∈V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩:=aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V:Space K) [FiniteDimensional K V]:FiniteDimensional K (Up V) := by
  unfold Up
  infer_instance

theorem growth (V:Space K) [FiniteDimensional K V] (h:0<finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d) :
    finrank K V+1≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)

theorem equality (V:Space K) [FiniteDimensional K V] (h:0<finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d)
    (small:finrank K (Up V)≤ finrank K V+1) :
    ∃g:K[X],g≠0∧∀p∈V,g∣p∧p.natDegree+1≤ g.natDegree+finrank K V := by
  by_cases one:finrank K V=1
  · obtain ⟨g,hg,nz⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e:(K ∙ g)=V:=Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd:Down V≤ V:=inf_le_left
  let _:FiniteDimensional K (Down V):=Submodule.finiteDimensional_of_le hd
  have size:finrank K (Down V)+1=finrank K V := by
    have:=conservation V
    have:=growth V h bound
    omega
  have pos:0<finrank K (Down V) := by omega
  have bd:∀p∈Down V,p.natDegree≤ d:=fun p hp=>bound p (hd hp)
  have le:Up (Down V)≤ V := by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq:=Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩:=equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
  change g∣a+X*c∧(a+X*c).natDegree+1≤_
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1:=(H a ha).2
  have d2:=(H c hc).2
  have:=natDegree_add_le a (X*c)
  have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
  rw [natDegree_X] at hm
  omega
termination_by finrank K V
decreasing_by omega
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
def SliceData:Prop :=
  ∀(m b:ℝ) (R:Finset Point),(∀p∈R,p.2≠m*p.1+b) →
    (∀i,∀p∈V m b R i,p.natDegree≤ i) ∧
    (∀i,BinaryGrowth.Up (V m b R i)≤ V m b R (i+1)) ∧
    (∀i,finrank ℝ (V m b R (i+1))+finrank ℝ (I R i)=finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0)=finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module

theorem mem_V_succ {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p∈V m b R (d+1) := by
  obtain ⟨f,h,z,e⟩:=mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩

theorem mul_X_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):Polynomial.X*p∈V m b R (d+1) := by
  obtain ⟨f,h,z,rfl⟩:=mem_V.mp hp
  refine mem_V.mpr ⟨X 0*f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]

theorem natDegree_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p.natDegree≤ d := by
  obtain ⟨f,h,_,rfl⟩:=mem_V.mp hp
  let x:Fin 2→Polynomial ℝ:=![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C b]
  have dx (i:Fin 2):(x i).natDegree≤1 := by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m*Polynomial.X+Polynomial.C b).natDegree≤1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree≤ d
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hi).trans h)
  apply sumLe
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b:ℝ):Curve:=X 1 - (C m*X 0+C b)
private theorem axis_val (m b:ℝ) (p:Point) :
    valAt p (axis m b)=p.2 - (m*p.1+b) := by
  simp [valAt,axis]
private theorem axis_ne (m b:ℝ):axis m b≠0 := by
  intro e
  have a:=axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b:ℝ):(axis m b).totalDegree=1 := by
  have h:(axis m b).totalDegree≤1 := by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e:=(totalDegree_eq_zero_iff_eq_C (p:=axis m b)).mp (by omega)
  have a:=axis_val m b (0,b)
  have c:=axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b:ℝ):restrictLine m b (axis m b)=0 := by
  simp [restrictLine,axis]
private theorem axis_dvd (m b:ℝ) {f:Curve} (h:restrictLine m b f=0) :
    axis m b∣f := by
  let g:Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R:=ℝ) (X 0:Curve)).comp (restrictLine m b)
  have d (p:Curve):axis m b∣p - g p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq:g (C a)=C a:=g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi:axis m b∣(X i:Curve) - g (X i) := by
        fin_cases i
        · simp [g,restrictLine]
        · have eg:g (X 1)=C m*X 0+C b := by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b∣X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p*X i - g p*g (X i)=(p-g p)*X i+g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e:g f=0 := by simp only [g,AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b:ℝ) (R:Finset Point) (d:ℕ) :
    ↥(I R d) →ₗ[ℝ] ↥(I R (d+1)) where
  toFun p:=⟨⟨axis m b*p.val.val,by
    rw [mem_restrictTotalDegree]
    have pd:=(mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩,by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b*p.val.val)=0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q:=Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p:=Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b:ℝ) (R:Finset Point) (d:ℕ) :
    ↥(I R d) →ₗ[ℝ] Polynomial ℝ :=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b:ℝ) (R:Finset Point) (d:ℕ) :
    LinearMap.range (proj m b R d)=V m b R d := by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀p∈R,p.2≠m*p.1+b) :
    LinearMap.ker (proj m b R (d+1))=LinearMap.range (axisMul m b R d) := by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val=0↔_
  constructor
  · intro h
    obtain ⟨g,e⟩:=axis_dvd m b h
    have dg:g.totalDegree≤ d := by
      by_cases z:g=0
      · simp [z]
      have t:=(mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q:DSpace d:=⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz:q∈I R d := by
      apply mem_I.mpr
      intro x hx
      have a:=mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b*q.val.val)=0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G:Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f:E →ₗ[ℝ] F) (g:G →ₗ[ℝ] E) (W:Submodule ℝ F)
    (inj:Function.Injective g) (hr:LinearMap.range f=W)
    (hk:LinearMap.ker f=LinearMap.range g) :
    finrank ℝ W+finrank ℝ G=finrank ℝ E := by
  have t:=f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G:Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f:E →ₗ[ℝ] Polynomial ℝ) (g:G →ₗ[ℝ] E) (W:Submodule ℝ (Polynomial ℝ))
    (inj:Function.Injective g) (hr:LinearMap.range f=W)
    (hk:LinearMap.ker f=LinearMap.range g) :
    finrank ℝ W+finrank ℝ G=finrank ℝ E :=
  rank_restriction (F:=Polynomial ℝ) f g W inj hr hk

theorem slice_dim (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀p∈R,p.2≠m*p.1+b) :
    finrank ℝ (V m b R (d+1))+finrank ℝ (I R d)=finrank ℝ (I R (d+1)) := by
  have inj:Function.Injective (axisMul m b R d) := by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x:↥(I R (d+1))=>x.val.val) e)))
  have q:=rank_restriction_real (E:=↥(I R (d+1))) (G:=↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q

theorem slice_zero (m b:ℝ) (R:Finset Point) :
    finrank ℝ (V m b R 0)=finrank ℝ (I R 0) := by
  have inj:Function.Injective (proj m b R 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d:=(mem_restrictTotalDegree _ _ _).mp p.val.property
    have e:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val=0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val=0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]

theorem slice_sum (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀p∈R,p.2≠m*p.1+b) :
    (∑ i∈range (d+1),finrank ℝ (V m b R i))=finrank ℝ (I R d) := by
  induction d with
  | zero=>simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7

theorem all_slices:SliceData := by
  intro m b R avoid
  refine ⟨fun _ _ hp=>natDegree_mem_V hp,?_,fun d=>slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp=>mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
private theorem irreducible_crossing {u:Equation} {p q:Point}
    (hp:through u p) (hq:¬ through u q):Irreducible (form u) := by
  have e:(form u).totalDegree=1 := by
    have a:=(form_through _ _).mpr hp
    have b:=mt (form_through _ _).mp hq
    have d:=form_degree u
    by_contra hn
    have c:=(totalDegree_eq_zero_iff_eq_C (p:=form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt,aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f:form u=0 := by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F:Curve} (hp:Prime F) {ι:Type} (s:Finset ι)
    (g:ι→Curve) (hd:F∣∏ i∈s,g i):∃i∈s,F∣g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha,hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a,mem_insert_self ..,h⟩
    obtain ⟨j,hj,h⟩:=ih h
    exact ⟨j,mem_insert_of_mem hj,h⟩
private theorem cp_through {u v:Equation} (d:form u∣form v) {p:Point}
    (h:through u p):through v p := by
  have a:=(form_through _ _).mpr h
  have b:=map_dvd (valAt p) d
  rw [a,zero_dvd_iff] at b
  exact (form_through _ _).mp b

theorem trace_factor {X:Finset Point} {u:Equation} {x:Point}
    (hu:(lineSet X u).Nonempty) (hx:¬ through u x)
    {n:ℕ} {L:Fin n→Equation} (hL:∀j,¬ through (L j) x)
    (d:form u∣∏ j,form (L j)) :
    ∃j,lineSet X (L j)=lineSet X u := by
  obtain ⟨y,hy⟩:=hu
  have hy':=(mFil.mp hy).2
  have hu':=irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩:=cp_factor hu'.prime univ (fun j=>form (L j)) d
  have hr:=hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i,?_⟩
  ext z
  simp only [lineSet,mFil]
  exact and_congr_right fun _=>⟨cp_through hr,cp_through hi⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem gc_separator_multiple {X:Finset Point} {n:ℕ} (h:IsGC n X)
    {x:Point} {P F:Curve} (hp:P.totalDegree≤ n) (hf:F.totalDegree≤ n)
    (hn:F≠0) (zp:∀y∈X,y≠x→valAt y P=0)
    (zf:∀y∈X,y≠x→valAt y F=0):F∣P := by
  have nz:valAt x F≠0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e:y=x
    · subst y; exact hx
    exact zf y hy e
  let c:=valAt x P / valAt x F
  refine ⟨C c,sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub,map_mul,show valAt y (C c)=c by simp [valAt]]
    by_cases e:y=x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e,zf y hy e,zero_mul,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
def Separates (d:ℕ) (Y:Finset Point) (x:Point) (G:Curve):Prop :=
  G.totalDegree≤ d∧valAt x G≠0∧∀y∈Y,y≠x→valAt y G=0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop :=
  ∃G,Separates d Y x G

theorem interpolate_users {Y:Finset Point} {d:ℕ} (g:↥Y→ℝ)
    (h:∀x:↥Y,g x≠0→CanSep d Y x.val) :
    ∃G:DSpace d,samples Y d G=g := by
  have step (x:↥Y):∃G:DSpace d,∀y:↥Y,
      samples Y d G y=if y=x then g x else 0 := by
    by_cases e:g x=0
    · exact ⟨0,fun y=>by simp [e]⟩
    obtain ⟨P,hp,hx,hz⟩:=h x e
    refine ⟨⟨(g x / valAt x.val P) • P,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩,?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P)=_
    rw [map_smul,smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee=>he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x,G x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp

theorem exists_nonuser {Y:Finset Point} {d:ℕ}
    (hcard:(d+2)*(d+1)/2<Y.card):∃x∈Y,¬ CanSep d Y x := by
  by_contra! hh
  have hs:Function.Surjective (samples Y d) :=
    fun g=>interpolate_users g (fun x _=>hh _ x.property)
  have:Module.Finite ℝ (DSpace d):=Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide:0<2)
    nlinarith)
  have le:=LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at le
  exact hcard.not_ge le

theorem second_nonuser {Y:Finset Point} {d:ℕ} {x:Point}
    (hx:x∈Y) (hn:¬ CanSep d Y x) {G:Curve} (hd:G.totalDegree≤ d)
    (hxG:valAt x G≠0) :
    ∃y∈Y,y≠x∧¬ CanSep d Y y∧valAt y G≠0 := by
  by_contra! hc
  let g:↥Y→ℝ:=fun y=>if y.val=x then 0 else valAt y.val G
  have hc' (y:↥Y) (hy:g y≠0):CanSep d Y y.val := by
    by_cases he:y.val=x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩:=interpolate_users g hc'
  have e (y:Point) (hy:y∈Y):valAt y F.val=if y=x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem line_separates_two {p q:Point} (ne:q≠p) :
    ∃L:Curve,L.totalDegree≤1∧valAt q L=0∧valAt p L≠0 := by
  by_cases eq:q.1=p.1
  · have e:p.2≠q.2:=fun h=>ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
private theorem user_away_gen {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} {y:Point}
    (hy:y∈users A S l):y∉l := by
  obtain ⟨ha,hl⟩:=mFil.mp hy
  intro h
  have a:y∈(S y).biUnion id:=mBi.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A:Finset Point) :
    ∃u:Finset Point→Equation,∀t,IsLine A t→t=lineSet A (u t) := by
  have e:∀t,IsLine A t→∃v,t=lineSet A v := by
    intro t h
    obtain ⟨v,_,hv⟩:=h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:=users A S l
    let R:=A \ (l∪U)
    finrank ℝ (I R 6)=U.card := by
  intro U R
  let ev:=(samples U 6).comp (I R 6).subtype
  have inj:Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩:=hl
    have d:f.val.val.totalDegree≤6:=(mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero:form v*f.val.val=0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl:x∈l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mFil.mp xl).2,zero_mul]
      by_cases xu:x∈U
      · have z':valAt x f.val.val=0:=congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr:x∈R:=mDiff.mpr ⟨hx,fun a=>(mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr,mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur:Function.Surjective ev := by
    obtain ⟨u,line⟩:=equations_for_gen A
    have sep:∀y:↥U,∃q:↥(I R 6),∀x:↥U,ev q x=if x=y then 1 else 0 := by
      intro y
      obtain ⟨d,nz,z⟩:=residual_separator cov line y.property
      let g:DSpace 6:=⟨residualProduct S l u y.val,(mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem:g∈I R 6 := by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩:=mDiff.mp hx
        exact z x xa (fun a=>xn (inUnL _ a))
          (fun e=>xn (inUnR _ (e.symm ▸ y.property)))
      let t:↥(I R 6):=⟨g,mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t,?_⟩
      intro x
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹*valAt x.val g.val=_
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e:valAt x.val g.val=0:=z _ (mFil.mp x.property).1
          (user_away_gen cov x.property) (fun a=>ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y:↥U,g y • q y,?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
    simp
  have e:=(LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e

theorem user_ranks_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:=users A S l
    let R:=A \ (l∪U)
    finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card := by
  intro U R
  refine ⟨user_rank_six_gen h cov hl,?_⟩
  have sur:Function.Surjective (samples R 7) := by
    intro f
    let g:↥A→ℝ:=fun p=>if hp:p.val∈R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩:=interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax:=(mDiff.mp x.property).1
    have z:=congrFun hq (⟨x.val,ax⟩:↥A)
    change valAt x.val q.val=_
    simpa [g,x.property,samples] using z
  have dim:=(samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub:l∪U⊆A:=union_subset hl.sub (filSub _ _)
  have dis:Disjoint l U:=djL.mpr (fun _ hl hu=>user_away_gen cov hu hl)
  have a:=cLe sub
  rw [cUnD dis,h.1] at a
  have c:R.card=(7+2)*(7+1)/2 - (l.card+U.card) := by
    unfold R
    rw [cDiff sub,cUnD dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial

theorem common_dvd_subfamily {α β:Type*} [DecidableEq β] (S:α→Finset β) (f:β→ℝ[X])
    {U:Finset α} (co:∀a∈U.biUnion S,∀b∈U.biUnion S,a≠b →
      IsCoprime (f a) (f b))
    {g:ℝ[X]} (dv:∀x∈U,g∣∏ u∈S x,f u)
    (V:Finset α) (sub:V⊆U) (hne:V.Nonempty) :
    ∃W:Finset β,(∀x∈V,W⊆S x)∧g∣∏ u∈W,f u := by
  induction V using Finset.induction_on with
  | empty=>simp at hne
  | @insert x V _ ih =>
    have xu:x∈U:=sub (mem_insert_self x V)
    have vu:V⊆U:=(subset_insert x V).trans sub
    by_cases hv:V.Nonempty
    · obtain ⟨W,ws,wd⟩:=ih vu hv
      refine ⟨W∩S x,?_,common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact intR
        · exact intL.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩:=hv
        exact co a (mBi.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mBi.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim

theorem all_users_common {U:Finset Point} (hu:U.Nonempty)
    (S:Point→Finset (Finset Point)) {l:Finset Point} (hl:∀x∈U,l∈S x)
    (f:Finset Point→ℝ[X])
    (deg:∀u∈U.biUnion S,(f u).natDegree=1)
    (sep:∀u∈U.biUnion S,∀v∈U.biUnion S,u≠v →
      ∀r:ℝ,(f u).eval r=0→(f v).eval r≠0)
    {g:ℝ[X]} (dv:∀x∈U,g∣∏ u∈(S x).erase l,f u) :
    ∃W:Finset (Finset Point),l∈W∧g.natDegree+1≤ W.card ∧
      ∀x∈U,W⊆S x := by
  let T (x:Point):=(S x).erase l
  have sub:U.biUnion T⊆U.biUnion S := by
    intro t ht
    obtain ⟨x,hx,tx⟩:=mBi.mp ht
    exact mBi.mpr ⟨x,hx,(mDel.mp tx).2⟩
  have co:∀a∈U.biUnion T,∀b∈U.biUnion T,a≠b→IsCoprime (f a) (f b) :=
    fun a ha b hb ne=>linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩:=common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩:=hu
  have nl:l∉W:=fun hw=>notMem_erase _ _ (ws x hx hw)
  have d:∀u∈W,(f u).natDegree=1 :=
    fun u h=>deg u (sub (mBi.mpr ⟨x,hx,ws x hx h⟩))
  have nz:(∏ u∈W,f u)≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0<(f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d,sumK,smul_eq_mul,mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
def Excess (m u:ℕ):Prop :=
  (m≤6∧8≤ u)∨(m≤5∧5≤ u)∨(m≤4∧3≤ u)∨(m≤3∧2≤ u)

theorem strong_sextic (V:ℕ→Space K) [∀i,FiniteDimensional K (V i)]
    (bd:∀i,∀p∈V i,p.natDegree≤ i)
    (up:∀i,Up (V i)≤ V (i+1))
    (many:Excess (finrank K (V 7)) (∑ i∈Finset.range 7,finrank K (V i)))
    (six:∃p∈V 6,p.natDegree=6) :
    ∃g:K[X],8≤ g.natDegree+finrank K (V 7)∧∀p∈V 6,g∣p := by
  have step (i:ℕ) (h:0<finrank K (V i)) :
      finrank K (V i)+1≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩:=six
  unfold Excess at many
  have h0:0<finrank K (V 0)→finrank K (V 0)+1≤ finrank K (V 1):=step 0
  have h1:0<finrank K (V 1)→finrank K (V 1)+1≤ finrank K (V 2):=step 1
  have h2:0<finrank K (V 2)→finrank K (V 2)+1≤ finrank K (V 3):=step 2
  have h3:0<finrank K (V 3)→finrank K (V 3)+1≤ finrank K (V 4):=step 3
  have h4:0<finrank K (V 4)→finrank K (V 4)+1≤ finrank K (V 5):=step 4
  have h5:0<finrank K (V 5)→finrank K (V 5)+1≤ finrank K (V 6):=step 5
  have h6:0<finrank K (V 6)→finrank K (V 6)+1≤ finrank K (V 7):=step 6
  have pos:0<finrank K (V 6) := by
    by_contra! hn
    omega
  have last:=h6 pos
  have upper:finrank K (V 6)≤5 := by have:=h6 pos; omega
  by_cases hi:finrank K (V 7)≤ finrank K (V 6)+1
  · have small:finrank K (Up (V 6))≤ finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  have five:0<finrank K (V 5)∧finrank K (V 6)≤ finrank K (V 5)+1 := by
    omega
  have s:finrank K (V 5)+1≤ finrank K (V 6):=step 5 (by omega)
  have small:finrank K (Up (V 5))≤ finrank K (V 6):=Submodule.finrank_mono (up 5)
  have eq:Up (V 5)=V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:=growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩:=equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q:K[X]) (hq:q∈V 6):g∣q ∧
      q.natDegree≤ g.natDegree+finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hq
    change g∣a+X*c∧(a+X*c).natDegree≤_
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1:=(hg a ha).2
    have d2:=(hg c hc).2
    have:=natDegree_add_le a (X*c)
    have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have:=(aux p hp).2; omega,fun q hq=>(aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module

theorem strong_users {A:Finset Point} (h:IsGC 7 A)
    (S:Point→Finset (Finset Point)) (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l)
    (excess:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃W:Finset (Finset Point),9≤ W.card+l.card∧l∈W∧∀x∈users A S l,W⊆S x := by
  let U:=users A S l
  have non:U.Nonempty:=card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mFil.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mFil.mp hy).2
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):=(hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t := by
    obtain ⟨y,hy,ht⟩:=mBi.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:=transverse_forms (A:=A) (U.biUnion S) u
    (fun t ht=>(hu t (all t ht)).1) (fun t ht=>line t (all t ht))
  let R:=A \ (l∪U)
  let f:=fun t=>restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6 :=
    user_product cov m b line hy
  have av:∀p∈R,p.2≠m*p.1+b:=fun p hp=>avoid p (mDiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:=all_slices m b R av
  have ranks:finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card :=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7)=l.card := by
    have s:finrank ℝ (V m b R 7)+finrank ℝ (I R 6)=finrank ℝ (I R 7):=step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many:BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i∈range 7,finrank ℝ (V m b R i)) := by
    rw [top,show (∑ i∈range 7,finrank ℝ (V m b R i))=finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree=1 :=
    deg t (mBi.mpr ⟨x,hx,(mDel.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree=6 := by
    have nz (t) (ht:t∈(S x).erase l):f t≠0 :=
      ne_zero_of_natDegree_gt (show 0<(f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sumK,smul_eq_mul,
      mul_one,cDel (xl x hx),(cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩:=BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g) (fun y hy=>dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem maximal_users_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {D:Finset (Finset Point)} (size:D.card≤7)
    (lines:∀l∈D,IsLine A l∧l.Nonempty)
    (rich:(A \ D.biUnion id).card=(7-D.card+2)*(7-D.card+1)/2)
    (x:Point) (hx:x∈A \ D.biUnion id):D⊆S x := by
  obtain ⟨xa,avoid⟩:=mDiff.mp hx
  have hs:=cov x xa
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈D):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq hs.1).symm
  let L:Fin 7→Equation:=fun i=>u (e i).val
  have ls (i:Fin 7):(e i).val=lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht:t∈D):¬ through (u t) x := by
    intro m
    have hit:x∈t := by rw [lt t ht]; exact mFil.mpr ⟨xa,m⟩
    exact avoid (mBi.mpr ⟨t,ht,hit⟩)
  have al (i:Fin 7):¬ through (L i) x := by
    intro m
    have hit:x∈(e i).val := by rw [ls i]; exact mFil.mpr ⟨xa,m⟩
    have bad:x∈(S x).biUnion id:=mBi.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small:((A \ D.biUnion id).erase x).card<(7-D.card+2)*(7-D.card+1)/2 := by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩:=small_vanishing (7-D.card) _ small
  let B:=∏ t∈D,form (u t)
  have bn:B≠0 := by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd:(B*T).totalDegree≤7 := by
    have b:B.totalDegree≤ D.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sumLe (s:=D) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀y∈A,y≠x→valAt y (B*T)=0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩:=mBi.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mFil.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mDel.mpr ⟨ne,mDiff.mpr ⟨hy,hit⟩⟩))
  have pd:(∏ i,form (L i)).totalDegree≤7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sumLe (s:=(univ:Finset (Fin 7))) (fun i _=>form_degree (L i)))
  have pz:∀y∈A,y≠x→valAt y (∏ i,form (L i))=0 := by
    intro y hy ne
    have hit:y∈(S x).biUnion id := by rw [hs.2.2]; exact mDel.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:=mBi.mp hit
    obtain ⟨i,hi⟩:=e.surjective ⟨t,ht⟩
    have m:y∈(e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mFil.mp m).2)
  have dv:=gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di:form (u t)∣B:=dvd_prod_of_mem (fun j=>form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:=trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
private theorem partner_degree {u:Equation} (hu:proper u):(form u).totalDegree=1 := by
  have d:=form_degree u
  by_contra no
  have e:=(totalDegree_eq_zero_iff_eq_C (p:=form u)).mp (by omega)
  have eq (p:Point):valAt p (form u)=valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a:=eq (1,0)
  have b:=eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha=>ha a) (fun hb=>hb b)

theorem partner_product {D:Finset (Finset Point)} {u:Finset Point→Equation}
    (good:∀L∈D,proper (u L)) :
    (∏ L∈D,form (u L)).totalDegree=D.card := by
  induction D using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih =>
    have g:=good a (mem_insert_self ..)
    have gs:∀L∈s,proper (u L):=fun L hl=>good L (mem_insert_of_mem hl)
    have nz:(∏ L∈s,form (u L))≠0 :=
      prod_ne_zero_iff.mpr fun L hl=>form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
def traces (A:Finset Point):=A.powerset.filter (IsLine A)
def linesOf (A:Finset Point) (m:ℕ):=(traces A).filter (fun l=>l.card=m)

theorem trace_mem {A l:Finset Point}:l∈traces A↔IsLine A l := by
  simp only [traces,mFil,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.sub,h⟩⟩
def cost (l:Finset Point):ℕ :=
  (if l.card=3 then 2 else 0)+(if l.card=4 then 7 else 0) +
  (if l.card=5 then 13 else 0)+(if l.card=6 then 20 else 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
  {F:Finset (Finset Point)} {l:Finset Point}

theorem six_union_capacity (h:IsGC 7 A) (size:F.card=6)
    (lines:∀k∈F,IsLine A k):(F.biUnion id).card≤33 := by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:F.biUnion id=F.biUnion (fun t=>lineSet A (u t)) := by
    ext p
    simp only [mBi,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a:=union_capacity h F u (fun t ht=>(hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega

theorem IsCover.erase_bound (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F) :
    ((F.erase l).biUnion id).card≤33∧35≤ l.card+((F.erase l).biUnion id).card := by
  have e:F.biUnion id=l∪(F.erase l).biUnion id := by
    conv_lhs=>rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b:=card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,cDel hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [cDel hl,hs.1])
    (fun k hk=>hs.2.1 k (mDel.mp hk).2),b⟩

theorem IsCover.line_lower (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F):2≤ l.card := by
  obtain ⟨u,v⟩:=IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
def mulBy (G:Curve) (d:ℕ):DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype

theorem mulBy_inj {G:Curve} (nz:G≠0) (d:ℕ):Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)

theorem deg_mem {d:ℕ} (w:DSpace d):w.val.totalDegree≤ d:=(mem_restrictTotalDegree _ _ _).mp w.2

theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree=1 := by
  simpa using partner_product (D:={∅}) (u:=fun _=>u) (fun _ _=>hu)

theorem deg_prime {f:Curve} (deg:f.totalDegree=1):Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha=>isUnit_iff_ne_zero.mpr fun z=>?_).prime
  have hf:f=0 := by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u:Equation} (hu:proper u):Prime (form u):=deg_prime (form_deg hu)

theorem split_dvd {F:Finset (Finset Point)} {f:Finset Point→Curve}
    (pr:∀t∈F,Prime (f t)) {c:Curve} (d:c∣∏ t∈F,f t) :
    ∃G⊆F,Associated c (∏ t∈G,f t) := by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩:=ih (fun t ht=>pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m=>ha (sub m))]
    exact eq.symm.mul_mul as
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
def Eqs (A:Finset Point) (u:Finset Point→Equation):Prop :=
  ∀t,IsLine A t→proper (u t)∧t=lineSet A (u t)

theorem eqs_exist (A:Finset Point):∃u,Eqs A u := by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u:Finset Point→Equation) (T:Finset (Finset Point)):Curve:=∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {u:Finset Point→Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}

theorem Eqs.mem (hu:Eqs A u) {t:Finset Point} (ht:IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (form (u t))=0↔p∈t := by
  rw [form_through]
  conv_rhs=>rw [(hu t ht).2]
  simp [lineSet,hp]

theorem Eqs.zero (hu:Eqs A u) (lines:∀t∈T,IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (lp u T)=0↔p∈T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mBi]
  exact exists_congr fun t=>and_congr_right fun ht=>hu.mem (lines t ht) hp

theorem Eqs.same (hu:Eqs A u) (hl:IsLine A L) (hm:IsLine A M)
    (d:form (u L)∣form (u M)):L=M := by
  have e:=(form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa:=hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩:=d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa:=hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩:=e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])

theorem Eqs.dvd (hu:Eqs A u) (lines:∀t∈T,IsLine A t) (hl:IsLine A L)
    (d:form (u L)∣lp u T):L∈T := by
  obtain ⟨t,ht,e⟩:=(form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht

theorem assoc_facts {F P:Curve} (nz:P≠0) (as:Associated F P) :
    F.totalDegree=P.totalDegree∧(∀p,valAt p F=0↔valAt p P=0) := by
  obtain ⟨w,hw⟩:=as.dvd
  obtain ⟨v,hv⟩:=as.symm.dvd
  have nF:F≠0:=fun e=>nz (by rw [hw,e,zero_mul])
  have nw:w≠0:=fun e=>nz (by rw [hw,e,mul_zero])
  have nv:v≠0:=fun e=>nF (by rw [hv,e,mul_zero])
  have a:=(congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b:=(congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p=>⟨fun z=>by rw [hw,map_mul,z,zero_mul],
    fun z=>by rw [hv,map_mul,z,zero_mul]⟩⟩

theorem Eqs.split (hu:Eqs A u) (lines:∀t∈T,IsLine A t) {F:Curve} (d:F∣lp u T) :
    ∃G⊆T,G.card=F.totalDegree∧(∀p∈A,valAt p F=0↔p∈G.biUnion id) ∧
      ∀t∈G,form (u t)∣F := by
  obtain ⟨G,sub,as⟩:=split_dvd (F:=T) (f:=fun t=>form (u t)) (c:=F)
    (fun t ht=>form_prime (hu t (lines t ht)).1) d
  have good:∀t∈G,proper (u t):=fun t ht=>(hu t (lines t (sub ht))).1
  have nz:lp u G≠0:=prod_ne_zero_iff.mpr fun t ht=>form_ne_zero (good t ht)
  obtain ⟨a,b⟩:=assoc_facts (P:=lp u G) nz as
  have n:(lp u G).totalDegree=G.card:=partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht=>lines t (sub ht)) hp)
  intro t ht
  have one:form (u t)∣lp u G:=dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
structure Quartic (A:Finset Point) (S:Point→Finset (Finset Point)) (L:Finset Point)
    (F:Curve):Prop where
  nz:F≠0
  deg:F.totalDegree=4
  zero:∀p∈A,p∉L→p∉users A S L→valAt p F=0
variable (h:IsGC 7 A) (c:Capped A 6) (cov:∀y∈A,IsCover A y (S y)) (hu:Eqs A u)
include h c cov
omit h c cov in

theorem Quartic.off {F:Curve} (q:Quartic A S L F) (hu:Eqs A u) (hl:IsLine A L) :
    ∀p∈A,p∉users A S L→valAt p (form (u L)*F)=0 := by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a=>q.zero p hp a no
include hu
omit h c in
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
def Aligned (x y z:Point):Prop :=
  (y.1-x.1)*(z.2-x.2)=(y.2-x.2)*(z.1-x.1)

theorem Aligned.symm {x y z:Point} (h:Aligned x y z):Aligned x z y := by
  unfold Aligned at *; linarith

theorem Aligned.trans {x y z w:Point} (ne:y≠x) (h:Aligned x y z) (g:Aligned x y w) :
    Aligned x z w := by
  unfold Aligned at *
  by_cases a:y.1 - x.1=0
  · have b:y.2 - x.2≠0:=fun b=>ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z:Point):Equation:=(y.2-z.2,z.1-y.1,y.1*z.2-z.1*y.2)

theorem join_proper {y z:Point} (ne:y≠z):proper (join y z) := by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))

theorem join_left (y z:Point):through (join y z) y := by unfold through join; ring

theorem join_right (y z:Point):through (join y z) z := by unfold through join; ring

theorem join_through {x y z:Point}:through (join y z) x↔Aligned x y z := by
  unfold through join Aligned
  constructor <;> intro h <;> linarith

theorem pairing_separator (x:Point):∀(d:ℕ) (E:Finset Point),x∉E→E.card≤2*d →
    (∀y∈E,(E.filter (Aligned x y)).card≤ d) →
    ∃G:Curve,G.totalDegree≤ d∧valAt x G≠0∧∀y∈E,valAt y G=0 := by
  intro d
  induction d with
  | zero =>
    intro E _ c _
    have:E=∅:=card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih =>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y:Point):Aligned x y y := by unfold Aligned; ring
    have ext (P:Curve) (E':Finset Point) (dp:P.totalDegree≤1) (xp:valAt x P≠0)
        (sub:E'⊆E) (rest:∀y∈E,y∉E'→valAt y P=0) (c':E'.card≤2*d)
        (g':∀y∈E',(E'.filter (Aligned x y)).card≤ d) :
        ∃G:Curve,G.totalDegree≤ d+1∧valAt x G≠0∧∀y∈E,valAt y G=0 := by
      obtain ⟨G,dg,xg,zg⟩:=ih E' (fun h=>xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m:y∈E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩:=exists_max_image E (fun y=>(E.filter (Aligned x y)).card) non
    have yx:y≠x:=fun e=>xE (e ▸ hy)
    by_cases all:∀z∈E,Aligned x y z
    · have eq:E.filter (Aligned x y)=E:=filter_true_of_mem all
      have b:=g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩:=line_separates_two yx
      have k:(E.erase y).card≤ d := by rw [cDel hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _=>(cLe (filSub ..)).trans k)
      intro w hw nw
      have:w=y := by by_contra q; exact nw (mDel.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩:=all
    obtain ⟨z,hz,mz⟩:=exists_max_image (E.filter fun z=>¬ Aligned x y z)
      (fun y=>(E.filter (Aligned x y)).card) ⟨z₀,mFil.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩:=mFil.mp hz
    have yz:y≠z:=fun e=>nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e=>nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q:w=y
      · exact q ▸ join_left y z
      · have:w=z := by by_contra r; exact nw (mDel.mpr ⟨r,mDel.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [cDel (mDel.mpr ⟨yz.symm,zE⟩),cDel hy]; omega
    intro w hw
    have wE:w∈E:=mem_of_mem_erase (mem_of_mem_erase hw)
    have mono:((E.erase y).erase z).filter (Aligned x w)⊆E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v:Point) (hv:v∈E) (a:Aligned x w v)
        (out:v∉(E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card≤ d := by
      have lt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e=>by
        have m:v∈E.filter (Aligned x w):=mFil.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mFil.mp m).1⟩)
      have:=g w wE
      omega
    by_cases a:Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b:Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q:Point} (n:¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)) := by
      refine djL.mpr fun v hv hv'=>n ?_
      have a1:=(mFil.mp hv).2
      have a2:=(mFil.mp hv').2
      exact Aligned.trans (fun e=>xE (e ▸ (mFil.mp hv).1)) a1.symm a2.symm
    have three:=cLe (union_subset (union_subset
      (filSub (Aligned x w) E) (filSub (Aligned x y) E)) (filSub (Aligned x z) E))
    rw [cUnD (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      cUnD (dis a)] at three
    have h1:=my w wE
    have h2:=mz w (mFil.mpr ⟨wE,fun e=>a e.symm⟩)
    have h3:=my z zE
    have h4:=cLe mono
    have h5:0<(E.filter (Aligned x w)).card:=card_pos.mpr ⟨w,mFil.mpr ⟨wE,ref w⟩⟩
    omega

theorem small_separator {x:Point} {d:ℕ} {E:Finset Point} (xE:x∉E) (c:E.card≤ d) :
    ∃G:Curve,G.totalDegree≤ d∧valAt x G≠0∧∀y∈E,valAt y G=0 :=
  pairing_separator x d E xE (by omega) (fun _ _=>(cLe (filSub ..)).trans c)

theorem collinear_of_dependent {D:Finset Point} {d:ℕ} (non:D.Nonempty)
    (dep:∀y∈D,¬ CanSep d D y)
    (few:∀E⊆D,(∀y∈E,CanSep d E y)→E.card≤2*d) :
    ∃u:Equation,proper u∧(∀y∈D,through u y)∧d+2≤ D.card := by
  have bad:(D.powerset.filter fun E=>∃y∈E,¬ CanSep d E y).Nonempty := by
    obtain ⟨y,hy⟩:=non
    exact ⟨D,mFil.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩:=exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩:=mFil.mp hE
  rw [mem_powerset] at ED
  have sep:∀y∈E.erase x,CanSep d (E.erase x) y := by
    by_contra! h
    have:=least _ (mFil.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [cDel hx] at this
    have:=card_pos.mpr ⟨x,hx⟩
    omega
  have c:=few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩:∃y∈E.erase x,d+1≤((E.erase x).filter (Aligned x y)).card := by
    by_contra! h
    obtain ⟨G,a,b,z⟩:=pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy=>by have:=h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne=>z y (mDel.mpr ⟨ne,hy⟩)⟩
  have xy:x≠y:=(ne_of_mem_erase hy).symm
  let u:=join x y
  have pu:proper u:=join_proper xy
  let P:=D.filter (through u)
  have xP:x∈P:=mFil.mpr ⟨ED hx,join_left x y⟩
  have onu {v:Point} (a:Aligned x y v):through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP:d+1≤(P.erase x).card:=big.trans (cLe fun v hv=>by
    obtain ⟨m,a⟩:=mFil.mp hv
    obtain ⟨n,e⟩:=mDel.mp m
    exact mDel.mpr ⟨n,mFil.mpr ⟨ED e,onu a⟩⟩)
  rw [cDel xP] at bigP
  refine ⟨u,pu,?_,(show d+2≤ P.card by omega).trans (cLe (filSub ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩:=h
  let Q:=D.filter fun v=>¬ through u v
  have mQ {v:Point}:v∈Q↔v∈D∧¬ through u v:=mFil
  have off (B:Finset Point) (w:Point) (nw:¬ through u w) (wB:w∉B) (c:B.card+1≤ d) :
      ∃G:Curve,G.totalDegree≤ d∧valAt w G≠0 ∧
        (∀y∈B,valAt y G=0)∧∀y,through u y→valAt y G=0 := by
    obtain ⟨G,dg,wg,zg⟩:=small_separator wB (le_refl B.card)
    refine ⟨form u*G,(totalDegree_mul ..).trans (by have:=form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e=>nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many:d≤ Q.card
  · obtain ⟨T,TQ,Tc⟩:=exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩:=exists_subset_card_eq (show d+1≤ P.card by omega)
    have dis:Disjoint T R:=djL.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mFil.mp (RP b)).2
    have:=few (T∪R) (union_subset (TQ.trans (filSub ..)) (RP.trans (filSub ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩:=off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [cDel vT]; have:=card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne=>?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mDel.mpr ⟨ne,yT⟩)
        · exact z' y (mFil.mp (RP yR)).2
      · have vu:through u v:=(mFil.mp (RP vR)).2
        have vT:v∉T:=fun a=>djL.mp dis a vR
        have dis':Disjoint T (R.erase v):=dis.mono_right (erase_subset ..)
        have rc:(R.erase v).card=d := by rw [cDel vR]; omega
        have col {p q:Point} (pv:p≠v) (hp:through u p) (hq:Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩:=pairing_separator v d (T∪R.erase v)
          (fun e=>(mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [cUnD dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (cLe (fun q hq=>?_)).trans Tc.le
              obtain ⟨m,a⟩:=mFil.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mFil.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (cLe (fun q hq=>?_)).trans rc.le
              obtain ⟨m,a⟩:=mFil.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mFil.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne=>z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact inUnL _ yT
        · exact inUnR _ (mDel.mpr ⟨ne,yR⟩))
    rw [cUnD dis] at this
    omega
  · have wQ:w∈Q:=mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩:=off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [cDel wQ]; have:=card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne=>?_⟩
    by_cases t:through u y
    · exact z' y t
    · exact z y (mDel.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
abbrev tri (d:ℕ):ℕ:=(d+2)*(d+1)/2
def MaxUnion (A:Finset Point) (W:Finset (Finset Point)):Prop :=
  (∀t∈W,IsLine A t)∧(W.biUnion id).card+tri (7-W.card)=36

theorem rest_separates {A:Finset Point} {x:Point} (hx:x∈A) {F W:Finset (Finset Point)}
    (cov:IsCover A x F) (sub:W⊆F) {u:Finset Point→Equation}
    (line:∀t,IsLine A t→t=lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t∈F \ W,form (u t)) := by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:=sumLe (s:=F \ W) (fun t _=>form_degree (u t))
    simpa [cDiff sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e=>?_
    have k:=(mDiff.mp ht).1
    have b:x∈F.biUnion id:=mBi.mpr ⟨t,k,by
      change x∈t
      rw [line t (cov.2.1 t k)]
      exact mFil.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩:=mDiff.mp hy
    have a:y∈F.biUnion id := by rw [cov.2.2]; exact mDel.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩:=mBi.mp a
    change y∈t at yt
    rw [map_prod]
    refine prod_eq_zero (mDiff.mpr ⟨ht,fun w=>out (mBi.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mFil.mp yt).2

theorem uses_of_separator {A:Finset Point} (h:IsGC 7 A) {x:Point}
    {F W:Finset (Finset Point)} (cov:IsCover A x F) (size:W.card≤7)
    (lines:∀t∈W,IsLine A t∧t.Nonempty) (hx:x∈A \ W.biUnion id)
    (sep:CanSep (7-W.card) (A \ W.biUnion id) x):W⊆F := by
  obtain ⟨xa,avoid⟩:=mDiff.mp hx
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈W):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq cov.1).symm
  let L:Fin 7→Equation:=fun i=>u (e i).val
  have ls (i:Fin 7):(e i).val=lineSet A (L i):=(hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht:t∈W):¬ through (u t) x:=fun m =>
    avoid (mBi.mpr ⟨t,ht,by rw [lt t ht]; exact mFil.mpr ⟨xa,m⟩⟩)
  have al (i:Fin 7):¬ through (L i) x := by
    intro m
    have bad:x∈F.biUnion id:=mBi.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mFil.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩:=sep
  let B:=∏ t∈W,form (u t)
  have bn:valAt x B≠0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he=>av t ht ((form_through _ _).mp he)
  have bd:(B*T).totalDegree≤7 := by
    have b:B.totalDegree≤ W.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sumLe (s:=W) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀y∈A,y≠x→valAt y (B*T)=0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈W.biUnion id
    · obtain ⟨t,ht,yt⟩:=mBi.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mFil.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mDiff.mpr ⟨hy,hit⟩) ne)
  have pd:(∏ i,form (L i)).totalDegree≤7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sumLe (s:=(univ:Finset (Fin 7))) (fun i _=>form_degree (L i)))
  have pz:∀y∈A,y≠x→valAt y (∏ i,form (L i))=0 := by
    intro y hy ne
    have hit:y∈F.biUnion id := by rw [cov.2.2]; exact mDel.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:=mBi.mp hit
    obtain ⟨i,hi⟩:=e.surjective ⟨t,ht⟩
    have m:y∈(e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mFil.mp m).2)
  have dv:=gc_separator_multiple h pd bd (fun e=>mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di:form (u t)∣B:=dvd_prod_of_mem (fun j=>form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:=trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property

theorem union_lines_capacity {A:Finset Point} (h:IsGC 7 A) {W:Finset (Finset Point)}
    (size:W.card≤7) (lines:∀t∈W,IsLine A t) :
    (W.biUnion id).card+tri (7-W.card)≤36 := by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:W.biUnion id=W.biUnion (fun t=>lineSet A (u t)) :=
    biUnion_congr rfl fun t ht=>(hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht=>(hu t (lines t ht)).1) size

theorem canSep_of_rest {Y Z:Finset Point} {d:ℕ} {y:Point} (hy:y∈Z)
    (rest:∀z∈Z,z∉Y→CanSep d Z z) (sep:CanSep d Y y):CanSep d Z y := by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩:=sep
  obtain ⟨z,hz,ne,nz,gn⟩:=second_nonuser hy no dg gy
  by_cases m:z∈Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)

theorem fixed_dichotomy {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (pos:1≤ d)
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri d<(A.filter fun x=>W⊆S x).card+2*d+1) :
    (MaxUnion A W∧(A.filter fun x=>W⊆S x).card=tri d) ∨
    ∃N,N∉W∧MaxUnion A (insert N W)∧(A.filter fun x=>W⊆S x).card+(d+1)=tri d := by
  let U:=A.filter fun x=>W⊆S x
  let Z:=W.biUnion id
  let D:=A \ (Z∪U)
  obtain ⟨x₀,hx₀⟩:=non
  have ua {x} (hx:x∈U):x∈A:=(mFil.mp hx).1
  have common (x) (hx:x∈U):W⊆S x:=(mFil.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:=(cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:=⟨lines t ht,card_pos.mp (by
    have:=IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z⊆A := by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mBi.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x∉Z := by
    intro m
    obtain ⟨t,ht,xt⟩:=mBi.mp m
    have a:x∈(S x).biUnion id:=mBi.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card=d := by omega
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht=>(hu t ht).2)⟩
  have DY:D⊆A \ Z:=fun y hy=>mDiff.mpr ⟨(mDiff.mp hy).1,
    fun z=>(mDiff.mp hy).2 (inUnL _ z)⟩
  have UY:U⊆A \ Z:=fun y hy=>mDiff.mpr ⟨ua hy,away hy⟩
  have dep:∀y∈D,¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz:z∈A \ Z) (nd:z∉D):CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mDiff.mpr ⟨(mDiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mDiff.mp hz).2 nu⟩)
    have s:=canSep_of_rest (DY hy) rest sep
    have ya:=(mDiff.mp hy).1
    have use:=uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mDiff.mp hy).2 (inUnR _ (mFil.mpr ⟨ya,use⟩))
  have indep (E) (ED:E⊆D) (sep:∀y∈E,CanSep d E y):E.card+U.card≤ tri d := by
    have dis:Disjoint E U:=djL.mpr fun y a b =>
      (mDiff.mp (ED a)).2 (inUnR _ b)
    rw [← cUnD dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:=exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E∪U) z := by
      obtain ⟨G,a,b,c⟩:=s
      exact ⟨G,a,b,fun y hy=>c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count:Z.card+U.card+D.card=36 := by
    have dis:Disjoint Z U:=djL.mpr fun y a b=>away b a
    have a:=cSplit A (Z∪U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy=>ua hy)),cUnD dis,h.1] at a
    change D.card+_=36 at a
    omega
  have up:U.card≤ tri d := by simpa using indep ∅ (empty_subset _) (by simp)
  have capW:=union_lines_capacity h (by omega:W.card≤7) lines
  rw [ed] at capW
  change Z.card+tri d≤36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card+_=36; omega⟩,by change U.card=_; omega⟩
  right
  obtain ⟨v,pv,on,long⟩:=collinear_of_dependent nonD dep (fun E ED sep=>by
    have:=indep E ED sep
    change tri d<U.card+2*d+1 at big
    omega)
  let N:=lineSet A v
  have DN:D⊆N:=fun y hy=>mFil.mpr ⟨(mDiff.mp hy).1,on y hy⟩
  have nW:N∉W := by
    intro m
    obtain ⟨y,hy⟩:=nonD
    exact (mDiff.mp (DY hy)).2 (mBi.mpr ⟨N,m,DN hy⟩)
  have linesN:∀t∈insert N W,IsLine A t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN:(insert N W).card=W.card+1:=card_insert_of_notMem nW
  have capN:=union_lines_capacity h (by omega:(insert N W).card≤7) linesN
  have cover:Z.card+D.card≤((insert N W).biUnion id).card := by
    rw [← cUnD (djL.mpr fun y a b=>(mDiff.mp (DY b)).2 a)]
    refine cLe fun y hy=>?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩:=mBi.mp a
      exact mBi.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mBi.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩:=exists_subset_card_eq (show d+1≤ D.card by omega)
  have ind:=indep E ED (fun y hy=>by
    obtain ⟨G,a,b,c⟩:=small_separator (d:=d) (notMem_erase y E)
      (by rw [cDel hy]; omega)
    exact ⟨G,a,b,fun z hz ne=>c z (mDel.mpr ⟨ne,hz⟩)⟩)
  have e:tri (7-(insert N W).card)+(d+1)=tri d := by
    rw [szN,show 7-(W.card+1)=d-1 by omega]
    obtain ⟨k,rfl⟩:∃k,d=k+1:=⟨d-1,by omega⟩
    have a:(k+1+2)*(k+1+1)=(k+2)*(k+1)+2*(k+2) := by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card+U.card+D.card=36 at count
    omega
  · change U.card+(d+1)=tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]

theorem seven_profile (V:ℕ→Space K) [∀i,FiniteDimensional K (V i)]
    (bd:∀i,∀p∈V i,p.natDegree≤ i) (up:∀i,Up (V i)≤ V (i+1))
    (top:finrank K (V 7)=7) (many:10≤∑ i∈Finset.range 7,finrank K (V i))
    (six:∃p∈V 6,p.natDegree=6) :
    (∃g:K[X],1≤ g.natDegree∧∀p∈V 6,g∣p) ∨
    ((∑ i∈Finset.range 7,finrank K (V i))=11∧(∑ i∈Finset.range 4,finrank K (V i))=1 ∧
      (∑ i∈Finset.range 5,finrank K (V i))=3∧(∑ i∈Finset.range 6,finrank K (V i))=6) ∨
    ((∑ i∈Finset.range 7,finrank K (V i))=10∧(∑ i∈Finset.range 4,finrank K (V i))=0 ∧
      (∑ i∈Finset.range 5,finrank K (V i))=2∧(∑ i∈Finset.range 6,finrank K (V i))=5) := by
  have step (i:ℕ) (h:0<finrank K (V i)) :
      finrank K (V i)+1≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩:=six
  have h0:=step 0
  have h1:=step 1
  have h2:=step 2
  have h3:=step 3
  have h4:=step 4
  have h5:=step 5
  have h6:=step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos:0<finrank K (V 6) := by by_contra! hn; omega
  have last:=h6 pos
  by_cases hi:finrank K (V 6)=6
  · have small:finrank K (Up (V 6))≤ finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  by_cases five:0<finrank K (V 5)∧finrank K (V 6)≤ finrank K (V 5)+1
  · have small:finrank K (Up (V 5))≤ finrank K (V 6):=Submodule.finrank_mono (up 5)
    have eq:Up (V 5)=V 6:=Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:=growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩:=equality (V 5) five.1 (bd 5) (by omega)
    have aux (q:K[X]) (hq:q∈V 6):g∣q∧q.natDegree≤ g.natDegree+finrank K (V 5) := by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hq
      change g∣a+X*c∧(a+X*c).natDegree≤_
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1:=(hg a ha).2
      have d2:=(hg c hc).2
      have:=natDegree_add_le a (X*c)
      have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have:=(aux p hp).2; omega,fun q hq=>(aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module

theorem users_growth {A:Finset Point} (h:IsGC 7 A)
    (S:Point→Finset (Finset Point)) (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (non:(users A S l).Nonempty) :
    let R:=A \ (l∪users A S l)
    ∃m b:ℝ,(∀i,∀p∈V m b R i,p.natDegree≤ i) ∧
      (∀i,BinaryGrowth.Up (V m b R i)≤ V m b R (i+1))∧finrank ℝ (V m b R 7)=l.card ∧
      (∀d,∑ i∈range (d+1),finrank ℝ (V m b R i)=finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6)=(users A S l).card∧(∃p∈V m b R 6,p.natDegree=6) ∧
      ∀g:ℝ[X],(∀p∈V m b R 6,g∣p)→∃W:Finset (Finset Point),
        g.natDegree+1≤ W.card∧l∈W∧∀x∈users A S l,W⊆S x := by
  let U:=users A S l
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mFil.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mFil.mp hy).2
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):=(hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t := by
    obtain ⟨y,hy,ht⟩:=mBi.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:=transverse_forms (A:=A) (U.biUnion S) u
    (fun t ht=>(hu t (all t ht)).1) (fun t ht=>line t (all t ht))
  let R:=A \ (l∪U)
  let f:=fun t=>restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6:=user_product cov m b line hy
  have av:∀p∈R,p.2≠m*p.1+b:=fun p hp=>avoid p (mDiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:=all_slices m b R av
  have ranks:finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card :=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7)=l.card := by
    have s:finrank ℝ (V m b R 7)+finrank ℝ (I R 6)=finrank ℝ (I R 7):=step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree=1 :=
    deg t (mBi.mpr ⟨x,hx,(mDel.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree=6 := by
    have nz (t) (ht:t∈(S x).erase l):f t≠0 :=
      ne_zero_of_natDegree_gt (show 0<(f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sumK,smul_eq_mul,
      mul_one,cDel (xl x hx),(cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d=>slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd=>?_⟩
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g)
    (fun y hy=>dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩

theorem MaxUnion.off_users {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (m:MaxUnion A W)
    (size:W.card≤7):(A \ W.biUnion id).card=tri (7-W.card) ∧
      ∀x∈A \ W.biUnion id,W⊆S x := by
  have sub:W.biUnion id⊆A := by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mBi.mp hy
    exact (m.1 t ht).sub yt
  have c:(A \ W.biUnion id).card=tri (7-W.card) := by
    have:=m.2
    rw [cDiff sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht=>⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e:W.biUnion id=(W.erase ∅).biUnion id := by
    ext y; simp only [mBi,id_eq,mDel]
    exact ⟨fun ⟨t,a,b⟩=>⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩=>⟨t,a.2,b⟩⟩
  have cap:=union_lines_capacity h (W:=W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht=>m.1 t (mem_of_mem_erase ht))
  have p:=card_pos.mpr ⟨_,ht⟩
  have q:=m.2
  rw [← e,cDel ht] at cap
  have:tri (7-W.card)<tri (7-(W.card-1)) := by
    generalize W.card=k at *
    interval_cases k <;> decide
  omega

theorem fixed_union {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (size:W.card≤6)
    (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri (7-W.card)<(A.filter fun x=>W⊆S x).card+2*(7-W.card)+1) :
    ∃E,W⊆E∧E.card≤ W.card+1∧MaxUnion A E ∧
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id ∧
      (A.filter fun x=>W⊆S x).card=tri (7-E.card) := by
  have finish {E:Finset (Finset Point)} (WE:W⊆E) (m:MaxUnion A E) (k:E.card≤7)
      (u:(A.filter fun x=>W⊆S x).card=tri (7-E.card)) :
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id := by
    obtain ⟨c,use⟩:=m.off_users h cov k
    exact (subEq (fun x hx=>mFil.mpr
      ⟨(mDiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d:=7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN:=card_insert_of_notMem nW
    have e:(A.filter fun x=>W⊆S x).card=tri (7-(insert N W).card) := by
      rw [cN]
      generalize W.card=k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩

theorem excess_union {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (low:3≤ l.card) (high:l.card≤7)
    {W:Finset (Finset Point)} (lW:l∈W) (size:9≤ W.card+l.card)
    (common:∀x∈users A S l,W⊆S x) (two:2≤(users A S l).card)
    (big:tri (l.card-2)<(users A S l).card+2*(l.card-2)+1) :
    ∃W,l∈W∧MaxUnion A W∧(W.card+l.card=9∨W.card+l.card=10∧4≤ l.card) ∧
      users A S l=A \ W.biUnion id∧(users A S l).card=tri (7-W.card) := by
  obtain ⟨W',lW',W'W,sz⟩:=exists_subsuperset_card_eq (s:={l}) (t:=W) (n:=9-l.card)
    (singSub.mpr lW) (by simp; omega) (by omega)
  have lm:l∈W':=singSub.mp lW'
  have eq:users A S l=A.filter fun x=>W'⊆S x := by
    ext x
    exact ⟨fun hx=>mFil.mpr ⟨(mFil.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx=>mFil.mpr ⟨(mFil.mp hx).1,(mFil.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩:=fixed_union h cov (W:=W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card)=l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have:=cLe WE
  by_cases s:E.card+l.card=9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have:7-E.card=0 := by omega
  rw [u,this] at two
  exact absurd two (by decide)

theorem short_caps {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (hl:IsLine A l)
    (low:3≤ l.card) (ex:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃W,l∈W∧MaxUnion A W∧(W.card+l.card=9∨W.card+l.card=10∧4≤ l.card) ∧
      users A S l=A \ W.biUnion id∧(users A S l).card=tri (7-W.card) := by
  obtain ⟨W,sz,lW,co⟩:=strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card=k at *
  have:k≤6 := by omega
  interval_cases k <;> simp only [tri] <;> omega

theorem seven_caps {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (many:10≤(users A S l).card) :
    let R:=A \ (l∪users A S l)
    (∃W,l∈W∧W.card=3∧MaxUnion A W∧users A S l=A \ W.biUnion id ∧
      (users A S l).card=15) ∨
    ((users A S l).card=11∧finrank ℝ (I R 3)=1∧finrank ℝ (I R 4)=3 ∧
      finrank ℝ (I R 5)=6) ∨
    ((users A S l).card=10∧(finrank ℝ (I R 3)=0∧finrank ℝ (I R 4)=2 ∧
      finrank ℝ (I R 5)=5∨∃N≠l,∀x∈users A S l,N∈S x)) := by
  intro R
  have non:(users A S l).Nonempty:=card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩:=users_growth h S cov hl non
  have s6:=sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩:=fac g dv
    by_cases ten:(users A S l).card=10
    · right; right
      obtain ⟨N,hN,ne⟩:=exists_mem_ne (show 1<W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx=>co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩:=excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3:E.card=3 := by
      rcases cE with e | e
      · exfalso
        have k:E.card=2 := by omega
        have a:=mE.2
        have b:=(cBi (s:=E) (t:=id)).trans
          (sumLe fun t ht=>(mE.1 t ht).le cap)
        rw [sumK,smul_eq_mul,k] at b
        rw [k] at a
        simp [tri] at a
        omega
      · omega
    exact ⟨E,lE,c3,mE,eq,by rw [u,c3]⟩
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inl p)
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inr ⟨p.1,Or.inl p.2⟩)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module

theorem line_dvd_zeros {u:Equation} (hu:proper u) {d:ℕ} {F:Curve}
    (dF:F.totalDegree≤ d) {R:Finset Point} (size:d<R.card) (on:∀p∈R,through u p)
    (zero:∀p∈R,valAt p F=0):form u∣F := by
  obtain ⟨R',sub,size'⟩:=exists_subset_card_eq (show d+1≤ R.card from size)
  replace on:∀p∈R',through u p:=fun p hp=>on p (sub hp)
  replace zero:∀p∈R',valAt p F=0:=fun p hp=>zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e:=(totalDegree_eq_zero_iff_eq_C (p:=F)).mp (by omega)
    obtain ⟨p,hp⟩:=card_pos.mp (show 0<R'.card by omega)
    have z:=zero p hp
    rw [e] at z ⊢
    have:coeff 0 F=0 := by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx:x∈R'):CanSep (d+1) R' x := by
    choose! l dl zl nl using fun q (hq:q≠x)=>line_separates_two hq
    refine ⟨∏ q∈R'.erase x,l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a:=sumLe (s:=R'.erase x) (fun q hq=>dl q (mDel.mp hq).1)
      rw [sumK,cDel hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq=>nl q (mDel.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mDel.mpr ⟨ne,hy⟩) (zl y ne)
  have sur:Function.Surjective (samples R' (d+1)):=fun g=>interpolate_users g fun x _=>sep x x.2
  have rk:=LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g:DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v=>mem_I.mpr fun p hp=>by
        change valAt p (form u*v.val)=0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj:Function.Injective g:=fun a b e=>mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w:↥(LinearMap.ker (samples R' (d+1)))=>w.val.val) e)
  have dim:finrank ℝ (DSpace d)=finrank ℝ ↥(LinearMap.ker (samples R' (d+1))) := by
    rw [dim_space]
    have e:(d+1+2)*(d+1+1)=(d+2)*(d+1)+2*(d+2) := by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z:↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w:↥(LinearMap.ker (samples R' (d+1)))=>w.val.val) hv).symm⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem common_rest {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ}
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty) :
    let U:=A.filter fun x=>W⊆S x
    let D:=A \ (W.biUnion id∪U)
    (∀t∈W,IsLine A t)∧(∀y∈D,¬ CanSep d D y) ∧
    (∀E⊆D,(∀y∈E,CanSep d E y)→E.card+U.card≤ tri d) ∧
    (W.biUnion id).card+U.card+D.card=36 := by
  intro U D
  let Z:=W.biUnion id
  obtain ⟨x₀,hx₀⟩:=non
  have ua {x} (hx:x∈U):x∈A:=(mFil.mp hx).1
  have common (x) (hx:x∈U):W⊆S x:=(mFil.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:=(cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:=⟨lines t ht,card_pos.mp (by
    have:=IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z⊆A := by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mBi.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x∉Z := by
    intro m
    obtain ⟨t,ht,xt⟩:=mBi.mp m
    have a:x∈(S x).biUnion id:=mBi.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card=d := by omega
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht=>(hu t ht).2)⟩
  have DY:D⊆A \ Z:=fun y hy=>mDiff.mpr ⟨(mDiff.mp hy).1,
    fun z=>(mDiff.mp hy).2 (inUnL _ z)⟩
  have UY:U⊆A \ Z:=fun y hy=>mDiff.mpr ⟨ua hy,away hy⟩
  refine ⟨lines,fun y hy sep=>?_,fun E ED sep=>?_,?_⟩
  · have rest (z) (hz:z∈A \ Z) (nd:z∉D):CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mDiff.mpr ⟨(mDiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mDiff.mp hz).2 nu⟩)
    have s:=canSep_of_rest (DY hy) rest sep
    have ya:=(mDiff.mp hy).1
    have use:=uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mDiff.mp hy).2 (inUnR _ (mFil.mpr ⟨ya,use⟩))
  · have dis:Disjoint E U:=djL.mpr fun y a b =>
      (mDiff.mp (ED a)).2 (inUnR _ b)
    rw [← cUnD dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:=exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E∪U) z := by
      obtain ⟨G,a,b,c⟩:=s
      exact ⟨G,a,b,fun y hy=>c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  · have dis:Disjoint Z U:=djL.mpr fun y a b=>away b a
    have a:=cSplit A (Z∪U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy=>ua hy)),cUnD dis,h.1] at a
    change D.card+_=36 at a
    change Z.card+U.card+D.card=36
    omega

theorem peel_dep {D:Finset Point} {d:ℕ} (dep:∀y∈D,¬ CanSep (d+1) D y) (v:Equation) :
    ∀y∈D.filter (fun p=>¬ through v p),¬ CanSep d (D.filter fun p=>¬ through v p) y := by
  rintro y hy ⟨G,dg,yg,zg⟩
  obtain ⟨yD,yv⟩:=mFil.mp hy
  refine dep y yD ⟨form v*G,(totalDegree_mul ..).trans (by have:=form_degree v; omega),?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero (fun e=>yv ((form_through ..).mp e)) yg
  · intro z hz ne
    rw [map_mul]
    by_cases t:through v z
    · rw [(form_through ..).mpr t,zero_mul]
    · rw [zg z (mFil.mpr ⟨hz,t⟩) ne,mul_zero]

theorem peel_sep {E T:Finset Point} {d:ℕ} {v:Equation} (off:∀y∈E,¬ through v y)
    (on:∀y∈T,through v y) (sep:∀y∈E,CanSep d E y) (few:T.card≤ d+2) :
    ∀y∈E∪T,CanSep (d+1) (E∪T) y := by
  have a (y) (hy:y∈E):CanSep (d+1) (E∪T) y := by
    obtain ⟨G,dg,yg,zg⟩:=sep y hy
    refine ⟨form v*G,(totalDegree_mul ..).trans (by have:=form_degree v; omega),?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e=>off y hy ((form_through ..).mp e)) yg
    · intro z hz ne
      rw [map_mul]
      rcases mem_union.mp hz with t | t
      · rw [zg z t ne,mul_zero]
      · rw [(form_through ..).mpr (on z t),zero_mul]
  intro y hy
  rcases mem_union.mp hy with t | t
  · exact a y t
  refine canSep_of_rest hy (Y:=T) (fun z hz nz=>a z ((mem_union.mp hz).resolve_right nz)) ?_
  obtain ⟨G,p,q,r⟩:=small_separator (d:=d+1) (notMem_erase y T)
    (by rw [cDel t]; omega)
  exact ⟨G,p,q,fun z hz ne=>r z (mDel.mpr ⟨ne,hz⟩)⟩

theorem fixed_boundary {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (two:2≤ d)
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:(A.filter fun x=>W⊆S x).card+2*d+1=tri d) :
    ∃E,W⊆E∧E.card=W.card+2∧MaxUnion A E ∧
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id := by
  obtain ⟨lines,dep,indep,count⟩:=common_rest h cov size non
  let U:=A.filter fun x=>W⊆S x
  let Z:=W.biUnion id
  let D:=A \ (Z∪U)
  change ∀y∈D,¬ CanSep d D y at dep
  change ∀E⊆D,(∀y∈E,CanSep d E y)→E.card+U.card≤ tri d at indep
  change Z.card+U.card+D.card=36 at count
  change U.card+2*d+1=tri d at big
  have capW:=union_lines_capacity h (by omega:W.card≤7) lines
  rw [show 7-W.card=d by omega] at capW
  change Z.card+tri d≤36 at capW
  obtain ⟨x,hx⟩:=non
  obtain ⟨xa,xW⟩:=mFil.mp hx
  obtain ⟨c7,ls,eq⟩:=cov x xa
  obtain ⟨t,ht,three⟩:∃t∈S x \ W,3≤(t∩D).card := by
    by_contra! few
    have sub:D⊆(S x \ W).biUnion fun t=>t∩D := by
      intro y hy
      obtain ⟨ya,yn⟩:=mDiff.mp hy
      have:y∈(S x).biUnion id := by
        rw [eq]
        exact mDel.mpr ⟨fun e=>yn (inUnR _ (e ▸ hx)),ya⟩
      obtain ⟨t,ht,yt⟩:=mBi.mp this
      exact mBi.mpr ⟨t,mDiff.mpr ⟨ht,fun tW=>yn (inUnL _
        (mBi.mpr ⟨t,tW,yt⟩))⟩,mInt.mpr ⟨yt,hy⟩⟩
    have a:=(cLe sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht=>by
      have:=few t ht; omega)
    rw [cDiff xW,c7,show 7-W.card=d by omega] at a
    omega
  obtain ⟨tS,tW⟩:=mDiff.mp ht
  obtain ⟨v,pv,tv⟩:=ls t tS
  obtain ⟨e,rfl⟩:∃e,d=e+1:=⟨d-1,by omega⟩
  let D':=D.filter fun p=>¬ through v p
  have onv {p} (hp:p∈t):through v p := by rw [tv] at hp; exact (mFil.mp hp).2
  obtain ⟨T,TD,Tc⟩:=exists_subset_card_eq three
  have few (E) (ED:E⊆D') (sep:∀y∈E,CanSep e E y):E.card≤2*e := by
    have off (y) (hy:y∈E):¬ through v y:=(mFil.mp (ED hy)).2
    have on (y) (hy:y∈T):through v y:=onv (mInt.mp (TD hy)).1
    have s:=indep (E∪T) (union_subset (ED.trans (filSub ..))
      (TD.trans intR)) (peel_sep off on sep (by omega))
    rw [cUnD (djL.mpr fun y a b=>off y a (on y b))] at s
    omega
  have tl:IsLine A t:=ls t tS
  have step:tri e+(e+2)=tri (e+1) := by
    have a:(e+1+2)*(e+1+1)=(e+2)*(e+1)+2*(e+2) := by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  have dZ:Disjoint Z D:=djL.mpr fun y a b =>
    (mDiff.mp b).2 (inUnL _ a)
  rcases D'.eq_empty_or_nonempty with em | nonD
  · exfalso
    have cap:=union_lines_capacity h (W:=insert t W)
      (by rw [card_insert_of_notMem tW]; omega) (fun s hs=>by
        rcases mem_insert.mp hs with rfl | m
        exacts [tl,lines s m])
    rw [card_insert_of_notMem tW,show 7-(W.card+1)=e by omega] at cap
    have sub:Z∪D⊆(insert t W).biUnion id := by
      intro y hy
      rw [biUnion_insert]
      rcases mem_union.mp hy with a | a
      · exact inUnR _ a
      · refine inUnL _ (?_:y∈t)
        rw [tv]
        refine mFil.mpr ⟨(mDiff.mp a).1,?_⟩
        by_contra n
        exact notMem_empty y (em ▸ mFil.mpr ⟨a,n⟩)
    have:=cLe sub
    rw [cUnD dZ] at this
    omega
  obtain ⟨w,pw,on,_⟩:=collinear_of_dependent nonD (peel_dep dep v) few
  let N:=lineSet A w
  have DA:D⊆A:=sdiff_subset
  have DN:D'⊆N:=fun y hy=>mFil.mpr ⟨DA (mFil.mp hy).1,on y hy⟩
  obtain ⟨y,hy⟩:=nonD
  obtain ⟨yD,yv⟩:=mFil.mp hy
  have nt:N∉insert t W := by
    intro m
    rcases mem_insert.mp m with e | m
    · exact yv (onv (e ▸ DN hy))
    · exact djL.mp dZ (mBi.mpr ⟨N,m,DN hy⟩) yD
  have cE:(insert N (insert t W)).card=W.card+2 := by
    rw [card_insert_of_notMem nt,card_insert_of_notMem tW]
  have lE (s) (hs:s∈insert N (insert t W)):IsLine A s := by
    rcases mem_insert.mp hs with rfl | m
    · exact ⟨w,pw,rfl⟩
    rcases mem_insert.mp m with rfl | m
    exacts [tl,lines s m]
  have cap:=union_lines_capacity h (by omega) lE
  have sub:Z∪D⊆(insert N (insert t W)).biUnion id := by
    intro y hy
    rw [biUnion_insert,biUnion_insert]
    rcases mem_union.mp hy with a | a
    · exact inUnR _ (inUnR _ a)
    by_cases n:through v y
    · refine inUnR _ (inUnL _ (?_:y∈t))
      rw [tv]
      exact mFil.mpr ⟨DA a,n⟩
    · exact inUnL _ (DN (mFil.mpr ⟨a,n⟩))
  have low:=cLe sub
  rw [cUnD dZ] at low
  obtain ⟨f,rfl⟩:∃f,e=f+1:=⟨e-1,by omega⟩
  have step':tri f+(f+2)=tri (f+1) := by
    have a:(f+1+2)*(f+1+1)=(f+2)*(f+1)+2*(f+2) := by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  rw [cE,show 7-(W.card+2)=f by omega] at cap
  have m:MaxUnion A (insert N (insert t W)) :=
    ⟨lE,by rw [cE,show 7-(W.card+2)=f by omega]; omega⟩
  have WE:W⊆insert N (insert t W):=(subset_insert ..).trans (subset_insert ..)
  refine ⟨_,WE,cE,m,?_⟩
  obtain ⟨c,use⟩:=m.off_users h cov (by omega)
  refine (subEq (fun x hx=>mFil.mpr
    ⟨(mDiff.mp hx).1,WE.trans (use x hx)⟩) ?_).symm
  rw [c,cE,show 7-(W.card+2)=f by omega]
  change U.card≤_
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module

theorem pairing_rank {D:Finset Point} {a b:ℕ} (dep:∀y∈D,¬ CanSep (a+b) D y) :
    tri a+tri b≤ D.card+finrank ℝ (I D a)+finrank ℝ (I D b) := by
  let M:=LinearMap.range (samples D (a+b))
  let e:↥D→(↥D→ℝ):=fun y=>Pi.single y 1
  have ne (y:↥D):M.mkQ (e y)≠0 := by
    intro z
    obtain ⟨G,hG⟩:=(Submodule.Quotient.mk_eq_zero M).mp z
    refine dep y.val y.property ⟨G.val,(mem_restrictTotalDegree _ _ _).mp G.property,?_,?_⟩
    · have:=congrFun hG y
      change valAt y.val G.val=_ at this
      rw [this]
      simp [e]
    · intro w hw nw
      have:=congrFun hG ⟨w,hw⟩
      change valAt w G.val=_ at this
      rw [this]
      exact Pi.single_eq_of_ne (fun q=>nw (congrArg Subtype.val q)) _
  obtain ⟨φ,hφ⟩:=Module.exists_dual_forall_apply_ne_zero (K:=ℝ) (fun y=>M.mkQ (e y)) ne
  let ψ:(↥D→ℝ) →ₗ[ℝ] ℝ:=φ.comp M.mkQ
  let B:(↥D→ℝ) →ₗ[ℝ] Module.Dual ℝ (↥D→ℝ):=(LinearMap.mul ℝ (↥D→ℝ)).compr₂ ψ
  have Bv (f g:↥D→ℝ):B f g=ψ (f*g):=rfl
  have inj:Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext y
    have z:B f (e y)=0 := by rw [hf]; rfl
    have s:f*e y=f y • e y := by
      ext w
      by_cases q:w=y
      · subst q; simp [e]
      · simp [e,q]
    rw [Bv,s,map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (hφ y)
  have sub:(LinearMap.range (samples D a)).map B ≤
      (LinearMap.range (samples D b)).dualAnnihilator := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨q,rfl⟩
    rw [Bv]
    have m:samples D a p*samples D b q∈M :=
      ⟨⟨p.val*q.val,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul ..).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp p.property)
        ((mem_restrictTotalDegree _ _ _).mp q.property)))⟩,by
          ext w; exact map_mul (valAt w.val) p.val q.val⟩
    change φ (M.mkQ _)=0
    rw [show M.mkQ _=0 from (Submodule.Quotient.mk_eq_zero M).mpr m,map_zero]
  have r:=Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective B inj _).finrank_eq] at r
  have s:=Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (samples D b))
  rw [finrank_pi,Fintype.card_coe] at s
  have na:=(samples D a).finrank_range_add_finrank_ker
  have nb:=(samples D b).finrank_range_add_finrank_ker
  rw [dim_space] at na nb
  change _+finrank ℝ (I D a)=tri a at na
  change _+finrank ℝ (I D b)=tri b at nb
  omega

theorem users_single (A:Finset Point) (S:Point→Finset (Finset Point)) (l:Finset Point) :
    (A.filter fun x=>{l}⊆S x)=users A S l := by
  ext x; simp [users]

theorem line_rest {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (non:(users A S l).Nonempty) :
    let D:=A \ (l∪users A S l)
    IsLine A l∧(∀y∈D,¬ CanSep 6 D y) ∧
    (∀E⊆D,(∀y∈E,CanSep 6 E y)→E.card+(users A S l).card≤28) ∧
    l.card+(users A S l).card+D.card=36 := by
  have k:=common_rest h cov (W:={l}) (d:=6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩

theorem ten_users {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (ten:(users A S l).card=10) :
    ∃E,l∈E∧E.card=4∧MaxUnion A E∧users A S l=A \ E.biUnion id := by
  rcases seven_caps h cap cov hl sz ten.ge with ⟨_,_,_,_,_,p⟩ | p | ⟨_,p | ⟨N,ne,co⟩⟩
  · omega
  · omega
  · obtain ⟨_,dep,_,count⟩:=line_rest h cov (l:=l) (card_pos.mp (by omega))
    have:=pairing_rank (a:=3) (b:=3) dep
    rw [p.1] at this
    simp only [tri] at this
    omega
  · have eq:(A.filter fun x=>{l,N}⊆S x)=users A S l := by
      ext x
      refine ⟨fun hx=>mFil.mpr ⟨(mFil.mp hx).1,(mFil.mp hx).2 (by simp)⟩,
        fun hx=>mFil.mpr ⟨(mFil.mp hx).1,fun t ht=>?_⟩⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (mFil.mp hx).2
      · rw [inSing.mp ht]; exact co x hx
    have two:({l,N}:Finset (Finset Point)).card=2:=card_pair ne.symm
    obtain ⟨E,WE,c,m,off⟩:=fixed_boundary h cov (W:={l,N}) (d:=5) (by omega) (by omega)
      (by rw [eq]; exact card_pos.mp (by omega)) (by rw [eq,ten])
    exact ⟨E,WE (by simp),by omega,m,eq ▸ off⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module

theorem private_count {A D:Finset Point} {d:ℕ} (sub:D⊆A) (dep:∀y∈D,¬ CanSep d D y)
    {G:Finset (Finset Point)} (lines:∀t∈G,IsLine A t) (few:G.card≤ d)
    (non:(D \ G.biUnion id).Nonempty):d+2≤(D \ G.biUnion id).card+G.card := by
  by_contra! small
  obtain ⟨y,hy⟩:=non
  obtain ⟨yD,yn⟩:=mDiff.mp hy
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have on (t) (ht:t∈G) {p:Point} (hp:p∈A):p∈t↔through (u t) p := by
    conv_lhs=>rw [(hu t (lines t ht)).2]
    simp [lineSet,hp]
  obtain ⟨T,dT,yT,zT⟩:=small_separator (d:=d-G.card) (notMem_erase y (D \ G.biUnion id))
    (by rw [cDel hy]; omega)
  refine dep y yD ⟨(∏ t∈G,form (u t))*T,?_,?_,?_⟩
  · have b:(∏ t∈G,form (u t)).totalDegree≤ G.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sumLe (s:=G) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans (by omega)
  · rw [map_mul,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun t ht e=>yn ?_) yT
    exact mBi.mpr ⟨t,ht,(on t ht (sub yD)).mpr ((form_through ..).mp e)⟩
  · intro z hz ne
    rw [map_mul]
    by_cases m:z∈G.biUnion id
    · obtain ⟨t,ht,zt⟩:=mBi.mp m
      rw [map_prod,prod_eq_zero ht ((form_through ..).mpr ((on t ht (sub hz)).mp zt)),zero_mul]
    · rw [zT z (mDel.mpr ⟨ne,mDiff.mpr ⟨hz,m⟩⟩),mul_zero]

theorem least_cover {D:Finset Point} {F:Finset (Finset Point)} (cover:D⊆F.biUnion id) :
    ∃G⊆F,D⊆G.biUnion id∧∀t∈G,(D \ (G.erase t).biUnion id).Nonempty := by
  obtain ⟨G,hG,least⟩:=exists_min_image (F.powerset.filter fun G=>D⊆G.biUnion id) card
    ⟨F,mFil.mpr ⟨mem_powerset_self F,cover⟩⟩
  obtain ⟨GF,GD⟩:=mFil.mp hG
  rw [mem_powerset] at GF
  refine ⟨G,GF,GD,fun t ht=>?_⟩
  by_contra em
  rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
  have:=least _ (mFil.mpr ⟨mem_powerset.mpr ((erase_subset t G).trans GF),em⟩)
  rw [cDel ht] at this
  have:=card_pos.mpr ⟨t,ht⟩
  omega

theorem private_sum {D:Finset Point} {G:Finset (Finset Point)} {c:ℕ}
    (cover:D⊆G.biUnion id) (big:∀t∈G,c≤(D \ (G.erase t).biUnion id).card) :
    G.card*c≤ D.card∧(G.card*c=D.card→∀t∈G,(t∩D).card=c) := by
  let P:=fun t=>D \ (G.erase t).biUnion id
  have PD (t):P t⊆D:=sdiff_subset
  have own {t y} (ht:t∈G) (hy:y∈P t) {s} (hs:s∈G) (ys:y∈s):s=t := by
    by_contra ne
    exact (mDiff.mp hy).2 (mBi.mpr ⟨s,mDel.mpr ⟨ne,hs⟩,ys⟩)
  have Pt {t} (ht:t∈G):P t⊆t:=fun y hy=>by
    obtain ⟨s,hs,ys⟩:=mBi.mp (cover (PD t hy))
    exact own ht hy hs ys ▸ ys
  have dis:(G:Set (Finset Point)).PairwiseDisjoint P:=fun s hs t ht ne =>
    djL.mpr fun y a b=>ne (own ht b hs (Pt hs a))
  have sum:=card_biUnion dis
  have sub:G.biUnion P⊆D:=biUnion_subset.mpr fun t _=>PD t
  have le:=cLe sub
  have low:=sumLe big
  rw [sumK,smul_eq_mul] at low
  change _≤∑ t∈G,(P t).card at low
  refine ⟨by omega,fun eq t ht=>?_⟩
  have all:=subEq sub (by omega)
  have e:t∩D=P t := by
    ext y
    refine ⟨fun hy=>?_,fun hy=>mInt.mpr ⟨Pt ht hy,PD t hy⟩⟩
    obtain ⟨yt,yD⟩:=mInt.mp hy
    rw [← all] at yD
    obtain ⟨s,hs,ys⟩:=mBi.mp yD
    exact own hs ys ht yt ▸ ys
  rw [e]
  refine le_antisymm ?_ (big t ht)
  by_contra! gt
  have:=sum_lt_sum big ⟨t,ht,gt⟩
  rw [sumK,smul_eq_mul] at this
  change _<∑ t∈G,(P t).card at this
  omega

theorem cover_rest {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} {x:Point} (hx:x∈users A S l) :
    (∀t∈(S x).erase l,IsLine A t)∧((S x).erase l).card=6 ∧
      A \ (l∪users A S l)⊆((S x).erase l).biUnion id := by
  obtain ⟨xa,xl⟩:=mFil.mp hx
  obtain ⟨c,lines,eq⟩:=cov x xa
  refine ⟨fun t ht=>lines t (mem_of_mem_erase ht),by rw [cDel xl,c],fun y hy=>?_⟩
  obtain ⟨ya,yn⟩:=mDiff.mp hy
  have:y∈(S x).biUnion id := by
    rw [eq]; exact mDel.mpr ⟨fun e=>yn (inUnR _ (e ▸ hx)),ya⟩
  obtain ⟨t,ht,yt⟩:=mBi.mp this
  exact mBi.mpr ⟨t,mDel.mpr ⟨fun e=>yn (inUnL _ (e ▸ yt)),ht⟩,yt⟩

theorem eleven_cover {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (sz:l.card=7) (used:(users A S l).card=11) {x:Point}
    (hx:x∈users A S l) :
    let D:=A \ (l∪users A S l)
    (∀t∈S x,t≠l→(t∩D).card=3) ∨
    ∃F⊆(S x).erase l,F.card=3∧D⊆F.biUnion id∧∀t∈F,(t∩D).card=6 := by
  intro D
  obtain ⟨_,dep,_,count⟩:=line_rest h cov (l:=l) ⟨x,hx⟩
  have cD:D.card=18 := by change _+_+D.card=36 at count; omega
  obtain ⟨lines,six,cover⟩:=cover_rest cov hx
  obtain ⟨G,sub,GD,non⟩:=least_cover cover
  have le:=cLe sub
  have lG (t) (ht:t∈G):=lines t (sub ht)
  have big (t) (ht:t∈G):9 - G.card≤(D \ (G.erase t).biUnion id).card := by
    have p:=card_pos.mpr ⟨t,ht⟩
    have:=private_count (A:=A) sdiff_subset dep (G:=G.erase t)
      (fun s hs=>lG s (mem_of_mem_erase hs)) (by rw [cDel ht]; omega) (non t ht)
    rw [cDel ht] at this
    change _≤(D \ _).card+_ at this
    omega
  obtain ⟨a,b⟩:=private_sum GD big
  have up:=(cLe GD).trans (cBi.trans
    (sumLe fun t ht=>(lG t ht).le cap))
  rw [sumK,smul_eq_mul] at up
  rw [six] at le
  rw [cD] at a b up
  have:G.card=3∨G.card=6 := by
    generalize G.card=g at *
    interval_cases g <;> omega
  rcases this with g | g
  · rw [g] at b
    exact Or.inr ⟨G,sub,g,GD,b rfl⟩
  · rw [g] at b
    have e:=subEq sub (by omega)
    exact Or.inl fun t ht ne=>b rfl t (e ▸ mDel.mpr ⟨ne,ht⟩)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section

theorem pencil_rows {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:(users A S l).card=11) :
    ∃F⊆R.erase l,F.card=3∧(insert l F).biUnion id=A \ users A S l ∧
      ∀t∈F,(t \ l).card=6 := by
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<(A \ R.biUnion id).card by omega)
  have hxA:=(mDiff.mp hx).1
  have hxU:x∈users A S l:=mFil.mpr ⟨hxA,force x hx hl⟩
  let Z:=A \ (l∪users A S l)
  obtain ⟨_,_,_,tot⟩:=line_rest h cov (l:=l) ⟨x,hxU⟩
  have z:Z.card=18 := by change _+_+Z.card=36 at tot; omega
  have allZ:Z⊆(R.erase l).biUnion id := by
    intro y hy
    obtain ⟨ya,off⟩:=mDiff.mp hy
    have yr:y∈R.biUnion id := by
      by_contra no
      exact off (inUnR _ (show y∈users A S l from
        mFil.mpr ⟨ya,force y (mDiff.mpr ⟨ya,no⟩) hl⟩))
    obtain ⟨t,ht,yt⟩:=mBi.mp yr
    exact mBi.mpr ⟨t,mDel.mpr ⟨by
      rintro rfl
      exact off (inUnL _ yt),ht⟩,yt⟩
  have re:(R.erase l).card=4 := by rw [cDel hl,count]
  have bound (B:Finset Point) (inc:B⊆Z) (n:ℕ)
      (small:∀t∈R.erase l,(t∩B).card≤ n):B.card≤4*n := by
    have sub:B⊆(R.erase l).biUnion (fun t=>t∩B) := by
      intro y hy
      obtain ⟨t,ht,yt⟩:=mBi.mp (allZ (inc hy))
      exact mBi.mpr ⟨t,ht,mInt.mpr ⟨yt,hy⟩⟩
    exact (cLe sub).trans (cBi.trans
      ((sumLe small).trans (by simp [re])))
  rcases eleven_cover h cap cov sz used hxU with ordinary | ⟨F,sub,cF,cover,hits⟩
  · have bad:=bound Z (Subset.refl _) 3 (fun t ht =>
      (ordinary t (force x hx (mDel.mp ht).2) (mDel.mp ht).1).le)
    omega
  have subR:F⊆R.erase l := by
    intro t ht
    by_contra no
    have tl:=(cov x hxA).2.1 t (mDel.mp (sub ht)).2
    have small:=bound (t∩Z) intR 1 (fun r hr =>
      (cLe (inter_subset_inter (Subset.refl r) intL)).trans
        ((lines r (mDel.mp hr).2).overlap tl (by rintro rfl; contradiction)))
    have six:(t∩Z).card=6:=hits t ht
    omega
  have nF:l∉F:=fun a=>notMem_erase _ _ (subR a)
  have top:=four (insert l F) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact lines t hl
    · exact lines t (mDel.mp (subR ht)).2) (by rw [card_insert_of_notMem nF,cF])
  have inc:l∪Z⊆(insert l F).biUnion id := by
    rw [biUnion_insert]
    exact union_subset_union (Subset.refl _) cover
  have eq:l∪Z=(insert l F).biUnion id := by
    apply subEq inc
    have dis:Disjoint l Z:=djL.mpr fun _ yl yz =>
      (mDiff.mp yz).2 (inUnL _ yl)
    rw [cUnD dis,z,sz]
    exact top
  refine ⟨F,subR,cF,?_,?_⟩
  · rw [← eq]
    ext y
    simp only [mem_union,Z,mDiff]
    have aux (yl:y∈l):y∈A∧y∉users A S l := by
      refine ⟨(lines l hl).sub yl,fun hy=>?_⟩
      have a:y∈(S y).biUnion id:=mBi.mpr ⟨l,(mFil.mp hy).2,yl⟩
      rw [(cov y (mFil.mp hy).1).2.2] at a
      exact notMem_erase _ _ a
    tauto
  · intro t ht
    have et:t \ l=t∩Z := by
      ext y
      constructor
      · intro hy
        obtain ⟨yt,yn⟩:=mDiff.mp hy
        have p:y∈(insert l F).biUnion id:=mBi.mpr ⟨t,mem_insert_of_mem ht,yt⟩
        rw [← eq] at p
        exact mInt.mpr ⟨yt,(mem_union.mp p).resolve_left yn⟩
      · intro hy
        obtain ⟨yt,yz⟩:=mInt.mp hy
        exact mDiff.mpr ⟨yt,fun a=>(mDiff.mp yz).2 (inUnL _ a)⟩
    rw [et]
    exact hits t ht

theorem pencil_many {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (used:10≤(users A S l).card) :
    (users A S l).card=11 := by
  rcases seven_caps h cap cov hl sz used with ⟨W,_,cW,m,_,_⟩ | p | ⟨ten,_⟩
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp cW
    have la:=m.1 a (by simp)
    have lb:=m.1 b (by simp)
    have lc:=m.1 c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have total:=m.2
    rw [cW] at total
    have eq:(a∪(b∪c)).card+15=36 := by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:=cUnI a (b∪c)
    have y:=cUnI b c
    have dis:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩:=disjoint_union_right.mp dis
    exact (three a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))).elim
  · exact p.1
  · obtain ⟨E,_,size,m,_⟩:=ten_users h cap cov hl sz ten
    have low:=m.2
    rw [size] at low
    have bad:=four E m.1 size.le
    change _+10=36 at low
    omega

theorem pencil_exception {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:10≤(users A S l).card) :
    ∃r∈R.erase l,r.card≤6∧users A S l=A \ (R.erase r).biUnion id ∧
      ∀t∈R.erase l,t≠r→(t \ l).card=6 := by
  have eleven:=pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨F,sub,cF,eq,six⟩:=pencil_rows h cap cov four lines count miss force hl sz eleven
  have diff:(R.erase l \ F).card=1 := by
    rw [cDiff sub,cDel hl,count,cF]
  obtain ⟨r,er⟩:=card_eq_one.mp diff
  have hr:r∈R.erase l \ F := by rw [er]; exact mem_singleton_self _
  obtain ⟨hr',rn⟩:=mDiff.mp hr
  obtain ⟨ne,hrR⟩:=mDel.mp hr'
  have rest (t) (ht:t∈R.erase l) (tr:t≠r):t∈F := by
    by_contra no
    have p:=mDiff.mpr ⟨ht,no⟩
    rw [er] at p
    exact tr (inSing.mp p)
  have shape:R.erase r=insert l F := by
    ext t
    constructor
    · intro ht
      obtain ⟨tr,tR⟩:=mDel.mp ht
      by_cases tl:t=l
      · exact mem_insert.mpr (.inl tl)
      exact mem_insert_of_mem (rest t (mDel.mpr ⟨tl,tR⟩) tr)
    · intro ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mDel.mpr ⟨ne.symm,hl⟩
      exact mDel.mpr ⟨by rintro rfl; contradiction,(mDel.mp (sub ht)).2⟩
  have br:r.card≤6 := by
    have low:(A \ users A S l).card=25 := by
      rw [cDiff (show users A S l⊆A from filSub _ _),eleven]
      have size:A.card=36:=h.1
      omega
    rw [← eq,← shape] at low
    have b:25≤∑ t∈R.erase r,t.card := by
      rw [← low]
      exact cBi (s:=R.erase r) (t:=id)
    have a:=sum_erase_add _ (fun t:Finset Point=>t.card) hrR
    omega
  refine ⟨r,hr',br,?_,fun t ht tr=>six t (rest t ht tr)⟩
  rw [shape,eq]
  ext x
  have subU:users A S l⊆A:=filSub _ _
  simp only [mDiff]
  have sx:x∈users A S l→x∈A:=fun hx=>subU hx
  tauto

theorem pencil_pair_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {k:Finset Point} (hk:k∈R) (sk:k.card=7) (dis:Disjoint k l) :
    (users A S l).card≤9 := by
  by_contra! many
  obtain ⟨r,_,br,_,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz many
  have ne:k≠l := by
    intro eq
    rw [eq] at dis
    have a:=cUnD dis
    rw [union_idempotent] at a
    omega
  have kr:k≠r := by intro eq; rw [eq] at sk; omega
  have sixk:=six k (mDel.mpr ⟨ne,hk⟩) kr
  rw [sdiff_eq_self_of_disjoint dis] at sixk
  omega

theorem pencil_unique {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {k:Finset Point} (hk:k∈R) (sk:k.card=7)
    (reuse:∀x∈R.biUnion id,(S x∩R).card≤2 ∧
      ((S x∩R).card=2→((S x∩R).biUnion id).card=14))
    (ul:10≤(users A S l).card) (uk:10≤(users A S k).card):k=l := by
  by_contra ne
  obtain ⟨r,_,_,eq,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz ul
  obtain ⟨s,_,_,eq',six'⟩:=pencil_exception h cap cov four three lines count miss force budget hk sk uk
  have small:∃t∈R,t.card<6 := by
    by_contra! large
    have kr:=mDel.mpr ⟨ne,hk⟩
    have low:18≤∑ t∈(R.erase l).erase k,t.card := by
      have a:=sumLe (s:=(R.erase l).erase k) (f:=fun _=>6)
        (g:=fun t=>t.card) fun t ht=>large t (mDel.mp (mDel.mp ht).2).2
      rw [sumK,nsmul_eq_mul,cDel kr,cDel hl,count] at a
      exact a
    have a:=sum_erase_add _ (fun t:Finset Point=>t.card) kr
    have b:=sum_erase_add _ (fun t:Finset Point=>t.card) hl
    omega
  obtain ⟨t,ht,st⟩:=small
  have tr:t=r := by
    by_contra no
    have tl:t≠l := by intro eq; rw [eq] at st; omega
    have e:=six t (mDel.mpr ⟨tl,ht⟩) no
    have bnd:(t \ l).card≤ t.card:=cLe sdiff_subset
    omega
  have ts:t=s := by
    by_contra no
    have tk:t≠k := by intro eq; rw [eq] at st; omega
    have e:=six' t (mDel.mpr ⟨tk,ht⟩) no
    have bnd:(t \ k).card≤ t.card:=cLe sdiff_subset
    omega
  have same:users A S l=users A S k := by rw [eq,eq',← tr,← ts]
  obtain ⟨x,hx,xR⟩:∃x∈users A S l,x∈R.biUnion id := by
    by_contra! off
    have b:=cLe (show users A S l⊆A \ R.biUnion id from
      fun x hx=>mDiff.mpr ⟨(mFil.mp hx).1,off x hx⟩)
    omega
  have xl:=(mFil.mp hx).2
  rw [same] at hx
  have xk:=(mFil.mp hx).2
  have sub:({k,l}:Finset (Finset Point))⊆S x∩R := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mInt.mpr ⟨xk,hk⟩
    · rw [inSing.mp hy]
      exact mInt.mpr ⟨xl,hl⟩
  have shape:=subEq sub ((reuse x xR).1.trans_eq (card_pair ne).symm)
  have big:=(reuse x xR).2 (by rw [← shape,card_pair ne])
  rw [← shape,biUnion_insert,singleton_biUnion] at big
  change (k∪l).card=14 at big
  have d:=cUnI k l
  have dis:Disjoint k l:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have bad:=pencil_pair_bound h cap cov four three lines count miss force budget hl sz hk sk dis
  omega

theorem pencil_cross_bound {A:Finset Point} {R Q:Finset (Finset Point)}
    (lines:∀t∈R,IsLine A t) (lines':∀t∈Q,IsLine A t)
    (apart:Disjoint R Q) :
    (R.biUnion id∩Q.biUnion id).card≤ R.card*Q.card := by
  let f:=fun p:Finset Point × Finset Point=>p.1∩p.2
  have sub:R.biUnion id∩Q.biUnion id⊆(R ×ˢ Q).biUnion f := by
    intro x hx
    obtain ⟨xr,xq⟩:=mInt.mp hx
    obtain ⟨r,hr,xr⟩:=mBi.mp xr
    obtain ⟨q,hq,xq⟩:=mBi.mp xq
    exact mBi.mpr ⟨(r,q),mem_product.mpr ⟨hr,hq⟩,mInt.mpr ⟨xr,xq⟩⟩
  have one:∀p∈R ×ˢ Q,(f p).card≤1 := by
    rintro ⟨r,q⟩ hp
    obtain ⟨hr,hq⟩:=mem_product.mp hp
    exact (lines _ hr).overlap (lines' _ hq)
      (fun e=>djL.mp apart hr (e.symm ▸ hq))
  exact (cLe sub).trans (cBi.trans
    ((sumLe one).trans (by simp)))

theorem pencil_core {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀Q∈G,Q≠R→Disjoint R Q) (used:10≤(users A S l).card) :
    let M:=fun Q:Finset (Finset Point)=>A \ Q.biUnion id
    2≤(users A S l \ G.biUnion M).card ∧
      ∀Q∈G.erase R,(users A S l∩M Q).card≤1 := by
  intro M
  have eleven:=pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨r,hr,_,eq,_⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz used
  let U:=users A S l
  have size:U.card=11:=eleven
  have bound (Q) (hq:Q∈G.erase R):(U∩M Q).card≤1 := by
    obtain ⟨ne,q⟩:=mDel.mp hq
    obtain ⟨lq,cq,nq⟩:=families Q q
    have c:=pencil_cross_bound (R:=R.erase r) (fun t ht=>lines t (mDel.mp ht).2)
      lq (Disjoint.mono_left (erase_subset ..) (apart Q q ne))
    rw [cDel (mDel.mp hr).2,count,cq] at c
    have lo:Q.biUnion id⊆(R.erase r).biUnion id∩Q.biUnion id∪(U∩Q.biUnion id) := by
      intro x hx
      by_cases yes:x∈(R.erase r).biUnion id
      · exact inUnL _ (mInt.mpr ⟨yes,hx⟩)
      obtain ⟨t,ht,xt⟩:=mBi.mp hx
      have xu:x∈U := by
        unfold U
        rw [eq]
        exact mDiff.mpr ⟨(lq t ht).sub xt,yes⟩
      exact inUnR _ (mInt.mpr ⟨xu,hx⟩)
    have big:=(cLe lo).trans (card_union_le _ _)
    have e:U∩M Q⊆U \ Q.biUnion id:=fun _ hx =>
      mDiff.mpr ⟨(mInt.mp hx).1,(mDiff.mp (mInt.mp hx).2).2⟩
    have a:=cLe e
    have b:=cSplit U (Q.biUnion id)
    omega
  refine ⟨?_,bound⟩
  have ub:(U∩G.biUnion M).card≤9 := by
    have sub:U∩G.biUnion M⊆M R∪(G.erase R).biUnion (fun Q=>U∩M Q) := by
      intro x hx
      obtain ⟨xu,xg⟩:=mInt.mp hx
      obtain ⟨q,hq,xq⟩:=mBi.mp xg
      by_cases e:q=R
      · subst q; exact inUnL _ xq
      exact inUnR _ (mBi.mpr ⟨q,mDel.mpr ⟨e,hq⟩,mInt.mpr ⟨xu,xq⟩⟩)
    have a:=(cLe sub).trans (card_union_le _ _)
    have b:((G.erase R).biUnion (fun Q=>U∩M Q)).card≤3 := by
      exact cBi.trans ((sumLe bound).trans (by simp [cDel rg,g]))
    change (M R).card=6 at miss
    omega
  change 2≤(U \ G.biUnion M).card
  have e:=cSplit U (G.biUnion M)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section

theorem pencil_triple {A:Finset Point}
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {Q:Finset (Finset Point)} (count:Q.card=5)
    (force:∀y∈A \ Q.biUnion id,Q⊆S y)
    {l:Finset Point} (line:IsLine A l) (hits:3≤(l∩(A \ Q.biUnion id)).card) :
    (A \ Q.biUnion id) \ l⊆users A S l := by
  intro y hy
  obtain ⟨ym,yl⟩:=mDiff.mp hy
  have ya:=(mDiff.mp ym).1
  have cy:=cov y ya
  refine mFil.mpr ⟨ya,?_⟩
  by_contra no
  have sub:l∩(A \ Q.biUnion id)⊆(S y \ Q).biUnion (fun t=>t∩l) := by
    intro x hx
    obtain ⟨xl,xm⟩:=mInt.mp hx
    obtain ⟨xa,xq⟩:=mDiff.mp xm
    have xs:x∈(S y).biUnion id := by
      rw [cy.2.2]
      exact mDel.mpr ⟨by rintro rfl; contradiction,xa⟩
    obtain ⟨t,ht,xt⟩:=mBi.mp xs
    have off:t∉Q:=fun tq=>xq (mBi.mpr ⟨t,tq,xt⟩)
    exact mBi.mpr ⟨t,mDiff.mpr ⟨ht,off⟩,mInt.mpr ⟨xt,xl⟩⟩
  have small (t) (ht:t∈S y \ Q):(t∩l).card≤1 :=
    (cy.2.1 t (mDiff.mp ht).1).overlap line (by
      intro e
      exact no (e ▸ (mDiff.mp ht).1))
  have bad:=(cLe sub).trans (cBi.trans (sumLe small))
  rw [sumK,nsmul_eq_mul,cDiff (force y ym),count,cy.1] at bad
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section

theorem pencil_nine {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀Q∈G,Q≠R→Disjoint R Q)
    (force':∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,(l∩(A \ Q.biUnion id)).card≤3)
    {Q:Finset (Finset Point)} (q:Q∈G) (ne:Q≠R) (sep:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (hits:3≤(l∩(A \ Q.biUnion id)).card) :
    (users A S l).card=9∧users A S l=(A \ R.biUnion id)∪((A \ Q.biUnion id) \ l) := by
  let M:=A \ Q.biUnion id
  let B:=A \ R.biUnion id
  obtain ⟨lq,cq,uq⟩:=families Q q
  have n:M.card=6 := by
    have sub:Q.biUnion id⊆A := by
      intro x hx
      obtain ⟨t,ht,xt⟩:=mBi.mp hx
      exact (lq t ht).sub xt
    unfold M
    rw [cDiff sub,uq]
    have szA:A.card=36:=h.1
    omega
  have e:(M \ l).card=3 := by
    have d:=cSplit M l
    rw [inter_comm M l] at d
    have a:=short Q q
    change 3≤(l∩M).card at hits
    change (l∩M).card≤3 at a
    omega
  have inc:=pencil_triple cov cq (force' Q q) (lines l hl) hits
  have good:B∪(M \ l)⊆users A S l := by
    refine union_subset (fun y hy=>?_) inc
    exact mFil.mpr ⟨(mDiff.mp hy).1,force y hy hl⟩
  have total:(B∪(M \ l)).card=9 := by
    have d:Disjoint B (M \ l):=Disjoint.mono_right sdiff_subset sep
    rw [cUnD d,e]
    change B.card=6 at miss
    omega
  have upper:(users A S l).card≤9 := by
    by_contra! many
    have few:=(pencil_core h cap cov four three lines count miss force budget hl sz g rg families
      apart many).2 Q (mDel.mpr ⟨ne,q⟩)
    have sub:M \ l⊆users A S l∩M:=fun _ hx =>
      mInt.mpr ⟨inc hx,(mDiff.mp hx).1⟩
    have a:=(cLe sub).trans few
    omega
  have eq:=subEq good (upper.trans_eq total.symm)
  exact ⟨eq ▸ total,eq.symm⟩

theorem pencil_disjoint {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀Q∈G,Q≠R→Disjoint R Q)
    (force':∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,(l∩(A \ Q.biUnion id)).card≤3)
    {Q:Finset (Finset Point)} (q:Q∈G) (ne:Q≠R) (sep:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    {k:Finset Point} (hk:k∈Q) (dis:Disjoint k l) :
    (users A S l).card=9∧users A S l=(A \ R.biUnion id)∪((A \ Q.biUnion id) \ l) := by
  apply pencil_nine h cap cov four three lines count miss force budget hl sz g rg families apart force' short q ne sep
  obtain ⟨lq,cq,_⟩:=families Q q
  have out:l∉Q:=fun a=>djL.mp (apart Q q ne) hl a
  have sub:l∩Q.biUnion id⊆l∩(Q.erase k).biUnion id := by
    intro x hx
    obtain ⟨xl,xq⟩:=mInt.mp hx
    obtain ⟨t,ht,xt⟩:=mBi.mp xq
    have tk:t≠k := by
      intro e
      subst t
      exact djL.mp dis xt xl
    exact mInt.mpr ⟨xl,mBi.mpr ⟨t,mDel.mpr ⟨tk,ht⟩,xt⟩⟩
  have n:=pencil_cross_bound (R:={l}) (fun t ht=>by rw [inSing.mp ht]; exact lines l hl)
    (Q:=Q.erase k) (fun t ht=>lq _ (mDel.mp ht).2)
    (disjoint_singleton_left.mpr (fun h=>out (mDel.mp h).2))
  rw [singleton_biUnion,card_singleton,cDel hk,cq] at n
  have low:=(cLe sub).trans n
  have eq:l∩(A \ Q.biUnion id)=l \ Q.biUnion id := by
    ext x
    simp only [mInt,mDiff]
    have inc:x∈l→x∈A:=fun a=>(lines l hl).sub a
    tauto
  rw [eq]
  have z:=cSplit l (Q.biUnion id)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
def DenseFamily (A:Finset Point) (D:Finset (Finset Point)):Prop :=
  D.card=5∧(∀l∈D,IsLine A l)∧(D.biUnion id).card=30

theorem DenseFamily.sub {A:Finset Point} {D:Finset (Finset Point)}
    (d:DenseFamily A D):D.biUnion id⊆A :=
  biUnion_subset.mpr fun l hl=>(d.2.1 l hl).sub

theorem rect_product {A:Finset Point} {F:Finset (Finset Point)}
    (lines:∀l∈F,IsLine A l) :
    ∃f:Curve,f≠0∧f.totalDegree≤ F.card ∧
        ∀p∈A,valAt p f=0↔p∈F.biUnion id := by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  refine ⟨∏ t∈F,form (u t),
    prod_ne_zero_iff.mpr (fun t ht=>form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sumLe (s:=F) (fun t _=>form_degree (u t)))
  intro p hp
  rw [map_prod,prod_eq_zero_iff,mBi]
  constructor
  · rintro ⟨t,ht,z⟩
    refine ⟨t,ht,?_⟩
    change p∈t
    rw [(hu t (lines t ht)).2]
    exact mFil.mpr ⟨hp,(form_through _ _).mp z⟩
  · rintro ⟨t,ht,z⟩
    change p∈t at z
    rw [(hu t (lines t ht)).2] at z
    exact ⟨t,ht,(form_through _ _).mpr (mFil.mp z).2⟩
def RectSep (Z:Finset Point) (x:Point):Prop :=
  ∃q:DSpace 6,valAt x q.val=1∧∀y∈Z,y≠x→valAt y q.val=0

theorem row_unique {A Z:Finset Point} {R C:Finset (Finset Point)}
    (rl:∀a∈R,IsLine A a) (cl:∀b∈C,IsLine A b)
    (se:Disjoint R C) (zr:Z⊆R.biUnion id) (zc:Z⊆C.biUnion id)
    (size:R.card*C.card≤ Z.card) {y:Point} (hy:y∈Z)
    {r t:Finset Point} (hr:r∈R) (ht:t∈R) (yr:y∈r) (yt:y∈t) :
    r=t := by
  by_contra ne
  obtain ⟨b,hb,yb⟩:=mBi.mp (zc hy)
  let V:=(R ×ˢ C).erase (r,b)
  let f:=fun z:Finset Point × Finset Point=>z.1∩z.2
  have uniq (a) (ha:a∈R) (c) (hc:c∈C):(a∩c).card≤1 :=
    (rl a ha).overlap (cl c hc) (fun eq=>djL.mp se ha (eq.symm ▸ hc))
  have sub:Z⊆V.biUnion f := by
    intro p hp
    by_cases eq:p=y
    · subst p
      exact mBi.mpr ⟨(t,b),mDel.mpr
        ⟨fun e=>ne (Prod.mk.inj e).1.symm,mem_product.mpr ⟨ht,hb⟩⟩,mInt.mpr ⟨yt,yb⟩⟩
    obtain ⟨a,ha,pa⟩:=mBi.mp (zr hp)
    obtain ⟨c,hc,pc⟩:=mBi.mp (zc hp)
    have diff:(a,c)≠(r,b) := by
      intro same
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
      exact eq (card_le_one.mp (uniq a ha c hc) p (mInt.mpr ⟨pa,pc⟩)
        y (mInt.mpr ⟨yr,yb⟩))
    exact mBi.mpr ⟨(a,c),mDel.mpr ⟨diff,mem_product.mpr ⟨ha,hc⟩⟩,
      mInt.mpr ⟨pa,pc⟩⟩
  have upper (p) (hp:p∈V):(f p).card≤1 := by
    obtain ⟨a,c⟩:=mem_product.mp (mDel.mp hp).2
    exact uniq _ a _ c
  have step:=((size.trans (cLe sub)).trans cBi).trans
    (sumLe (s:=V) upper)
  rw [sumK,smul_eq_mul,mul_one] at step
  have pos:=card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,b),mem_product.mpr ⟨hr,hb⟩⟩)
  unfold V at step
  rw [cDel (mem_product.mpr ⟨hr,hb⟩),card_product] at step
  rw [card_product] at pos
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
private def rect_lin {Z:Finset Point} (F G:Curve)
    (f:F.totalDegree≤4) (g:G.totalDegree≤5)
    (fz:∀p∈Z,valAt p F=0) (gz:∀p∈Z,valAt p G=0) :
    (DSpace 2 × DSpace 1) →ₗ[ℝ] ↥(I Z 6) where
  toFun q:=⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1:=(mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2:=(mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val)=0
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
    change F*(a • p.1.val)+G*(a • p.2.val)=a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem rect_rank {A Z:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    (zd:Z⊆(D.erase l).biUnion id) (ze:Z⊆E.biUnion id)
    (all:∀x∈Z,RectSep Z x):Z.card≤19 := by
  obtain ⟨F,nf,df,ef⟩:=rect_product (A:=A) (F:=D.erase l)
    (fun t ht=>(d.2.1 t (mDel.mp ht).2))
  obtain ⟨G,ng,dg,eg⟩:=rect_product (A:=A) (F:=E) (fun t ht=>(e.2.1 t ht))
  rw [cDel ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp:p∈Z):=(ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp:p∈Z):=(eg p (e.sub (ze hp))).mpr (ze hp)
  let M:=rect_lin F G df dg fz gz
  have inj:Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z:F*q.1.val+G*q.2.val=0 :=
      congrArg (fun z:↥(I Z 6)=>z.val.val) eq
    obtain ⟨T,nt,dt,et⟩:=rect_product (A:=A) (F:=D) (fun t ht=>(d.2.1 t ht))
    rw [d.1] at dt
    have zq:T*q.1.val=0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd:p∈D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe:p∈E.biUnion id := by
        by_contra pn
        exact djL.mp apart (mDiff.mpr ⟨hp,pd⟩) (mDiff.mpr ⟨hp,pn⟩)
      have nz:valAt p F≠0 := by
        intro pf
        obtain ⟨t,ht,pt⟩:=mBi.mp ((ef p hp).mp pf)
        exact pd (mBi.mpr ⟨t,(mDel.mp ht).2,pt⟩)
      have zz:=congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a:=(mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur:Function.Surjective (samples Z 6) := by
    have sep:∀x:↥Z,∃q:DSpace 6,∀y:↥Z,
        samples Z 6 q y=if y=x then 1 else 0 := by
      intro x
      obtain ⟨q,val,zero⟩:=all x.val x.property
      refine ⟨q,?_⟩
      intro y
      split_ifs with eq
      · subst y;exact val
      · exact zero y.val y.property (fun e=>eq (Subtype.ext e))
    choose q hq using sep
    intro f
    refine ⟨∑ x:↥Z,f x • q x,?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
    simp
  have r:=LinearMap.finrank_range_add_finrank_ker (samples Z 6)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem rect_nonempty {A:Finset Point} {D E R:Finset (Finset Point)}
    (d:DenseFamily A D) (e:DenseFamily A E) (se:Disjoint D E)
    (rd:R⊆D) (n:R.card=4)
    (size:20≤(R.biUnion id∩E.biUnion id).card)
    {r t:Finset Point} (hr:r∈R) (ht:t∈E):(r∩t).Nonempty := by
  by_contra empty
  let V:=(R ×ˢ E).erase (r,t)
  let funs:=fun z:Finset Point × Finset Point=>z.1∩z.2
  have sub:R.biUnion id∩E.biUnion id⊆V.biUnion funs := by
    intro p hp
    obtain ⟨a,ha,pa⟩:=mBi.mp (mInt.mp hp).1
    obtain ⟨b,hb,pb⟩:=mBi.mp (mInt.mp hp).2
    have ne:(a,b)≠(r,t) := by
      intro eq
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact empty ⟨p,mInt.mpr ⟨pa,pb⟩⟩
    exact mBi.mpr ⟨(a,b),mDel.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mInt.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp:p∈V):(funs p).card≤1 := by
    obtain ⟨a,b⟩:=mem_product.mp (mDel.mp hp).2
    exact (d.2.1 _ (rd a)).overlap (e.2.1 _ b)
      (fun eq=>djL.mp se (rd a) (eq.symm ▸ b))
  have b:=((size.trans (cLe sub)).trans cBi).trans
    (sumLe (s:=V) upper)
  rw [sumK,smul_eq_mul,mul_one] at b
  unfold V at b
  rw [cDel (mem_product.mpr ⟨hr,ht⟩),card_product,n,e.1] at b
  omega
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem rect_transfer {A Z:Finset Point} {D E R C:Finset (Finset Point)}
    (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) (rd:R⊆D) (ce:C⊆E)
    (size:R.card*C.card≤ Z.card) (count:R.card+C.card=9) (zr:Z⊆R.biUnion id) (zc:Z⊆C.biUnion id)
    {x y:Point} (hx:x∈Z) (hy:y∈Z) (sx:RectSep Z x)
    {r:Finset Point} (hr:r∈R) (xr:x∈r) (yr:y∈r):RectSep Z y := by
  by_cases xy:x=y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩:=mBi.mp (zc hx)
  obtain ⟨c,hc,yc⟩:=mBi.mp (zc hy)
  change x∈b at xb
  change y∈c at yc
  have uniq (t) (ht:t∈C):(r∩t).card≤1 :=
    (d.2.1 r (rd hr)).overlap (e.2.1 t (ce ht))
      (fun eq=>djL.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc:c≠b := by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mInt.mpr ⟨xr,xb⟩)
      y (mInt.mpr ⟨yr,yc⟩))
  let T:=R.erase r∪(C.erase b).erase c
  have bound:T.card≤6 := by
    refine (card_union_le _ _).trans ?_
    rw [cDel hr,cDel (mDel.mpr ⟨bc,hc⟩),
      cDel hb]
    have h1:=card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2:=card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mDel.mpr ⟨bc,hc⟩⟩)
    rw [cDel hb] at h2
    omega
  have lines (t) (ht:t∈T):IsLine A t := by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mDel.mp a).2))
    · exact (e.2.1 t (ce (mDel.mp (mDel.mp a).2).2))
  obtain ⟨q,_,dq,eq⟩:=rect_product lines
  have az:Z⊆A := by
    intro p hp
    obtain ⟨t,ht,pt⟩:=mBi.mp (zr hp)
    exact (d.2.1 t (rd ht)).sub pt
  have nz:valAt y q≠0 := by
    intro yy
    obtain ⟨t,ht,yt⟩:=mBi.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · exact (mDel.mp a).1 (row_unique (fun i hi=>d.2.1 i (rd hi))
        (fun j hj=>e.2.1 j (ce hj)) (se.mono rd ce) zr zc size hy
        (mDel.mp a).2 hr yt yr)
    · rw [mul_comm] at size
      exact (mDel.mp a).1 (row_unique (fun i hi=>e.2.1 i (ce hi))
        (fun j hj=>d.2.1 j (rd hj)) (se.symm.mono ce rd) zc zr size hy
        (mDel.mp (mDel.mp a).2).2 hc yt yc)
  have zeros (p) (hp:p∈Z) (px:p≠x) (py:p≠y):valAt p q=0 := by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩:=mBi.mp (zr hp)
    by_cases ne:t≠r
    · exact mBi.mpr ⟨t,inUnL _ (mDel.mpr ⟨ne,ht⟩),pt⟩
    have eqtr:t=r:=not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩:=mBi.mp (zc hp)
    have nb:v≠b := by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mInt.mpr ⟨pt,pv⟩)
        x (mInt.mpr ⟨xr,xb⟩))
    have nc:v≠c := by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mInt.mpr ⟨pt,pv⟩)
        y (mInt.mpr ⟨yr,yc⟩))
    exact mBi.mpr ⟨v,inUnR _ (mDel.mpr ⟨nc,mDel.mpr ⟨nb,hv⟩⟩),pv⟩
  obtain ⟨p,px,others⟩:=sx
  let z:DSpace 6:=⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
  refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
  · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val))=1
    rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ nz]
  · intro t ht ne
    change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val))=0
    rw [map_smul,map_sub,map_smul]
    by_cases tx:t=x
    · subst t; simp [px]
    rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem grid_forbid {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    {x:Point} (xd:x∈D.biUnion id) (xe:x∈E.biUnion id)
    {S:Finset (Finset Point)} (cov:IsCover A x S)
    (size:20≤((D.erase l).biUnion id∩E.biUnion id).card)
    (extra:∀p∈(D.erase l).biUnion id∩E.biUnion id,p∈l →
      p∈(S.erase l).biUnion id):l∉S := by
  intro use
  let R:=D.erase l
  let Z:=R.biUnion id∩E.biUnion id
  have n:R.card=4 := by unfold R;rw [cDel ld,d.1]
  have rd:R⊆D:=erase_subset ..
  have cnt:R.card+E.card=9 := by rw [n,e.1]
  have union:D.biUnion id=l∪R.biUnion id := by
    conv_lhs=>rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have xa:=d.sub xd
  have xl:x∉l := by
    intro px
    have b:x∈S.biUnion id:=mBi.mpr ⟨l,use,px⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  have prod:R.card*E.card≤ Z.card := by rw [n,e.1]; exact size
  rw [union] at xd
  have xr:x∈R.biUnion id:=(mem_union.mp xd).resolve_left xl
  have xz:x∈Z:=mInt.mpr ⟨xr,xe⟩
  have sx:RectSep Z x := by
    obtain ⟨q,_,dq,eq⟩:=rect_product (A:=A) (F:=S.erase l)
      (fun t ht=>cov.2.1 _ (mDel.mp ht).2)
    rw [cDel use,cov.1] at dq
    have nz:valAt x q≠0 := by
      intro z
      obtain ⟨t,ht,tx⟩:=mBi.mp ((eq _ xa).mp z)
      have xx:x∈S.biUnion id:=mBi.mpr ⟨t,(mDel.mp ht).2,tx⟩
      rw [cov.2.2] at xx
      exact notMem_erase _ _ xx
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q)=1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have ta:=e.sub (mInt.mp ht).2
      have z:valAt t q=0 := by
        apply (eq _ ta).mpr
        by_cases onA:t∈l
        · exact extra t ht onA
        have tt:t∈S.biUnion id := by rw [cov.2.2]; exact mDel.mpr ⟨neq,ta⟩
        obtain ⟨v,hv,tv⟩:=mBi.mp tt
        exact mBi.mpr ⟨v,mDel.mpr ⟨by rintro rfl; exact onA tv,hv⟩,tv⟩
      change valAt t ((valAt x q)⁻¹ • q)=0
      rw [map_smul,z,smul_zero]
  have zr:Z⊆R.biUnion id:=intL
  have ze:Z⊆E.biUnion id:=intR
  have all:∀y∈Z,RectSep Z y := by
    intro y hy
    obtain ⟨r,hr,rx⟩:=mBi.mp xr
    obtain ⟨t,ht,ty⟩:=mBi.mp (ze hy)
    obtain ⟨p,hp⟩:=rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩:=mInt.mp hp
    have pz:p∈Z:=mInt.mpr
      ⟨mBi.mpr ⟨r,hr,pr⟩,mBi.mpr ⟨t,ht,pt⟩⟩
    have sp:=rect_transfer d e se rd Subset.rfl prod cnt zr ze xz pz sx hr rx pr
    exact rect_transfer e d se.symm Subset.rfl rd (by rw [mul_comm]; exact prod) (by rw [add_comm];exact cnt)
      ze zr pz hy sp ht pt ty
  have bound:=rect_rank h d e apart ld zr ze all
  exact (not_le_of_gt (show 19<Z.card from size)) bound
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial

theorem carrier_size {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) {a:Finset Point} (ad:a∈D) :
    let B:=a∩E.biUnion id
    let Z:=(D.erase a).biUnion id∩E.biUnion id
    B.card≤5∧Z.card≤20∧24+(B∩Z).card≤ B.card+Z.card := by
  intro B Z
  have hit (l) (hl:l∈D):(l∩E.biUnion id).card≤5 := by
    have cover:l∩E.biUnion id⊆E.biUnion (fun t=>l∩t) := by
      intro p hp
      obtain ⟨pl,pe⟩:=mInt.mp hp
      obtain ⟨t,ht,pt⟩:=mBi.mp pe
      exact mBi.mpr ⟨t,ht,mInt.mpr ⟨pl,pt⟩⟩
    calc
      _≤_:=cLe cover
      _≤∑ t∈E,(l∩t).card:=cBi
      _≤∑ _t∈E,1:=sumLe fun t ht =>
        (d.2.1 l hl).overlap (e.2.1 t ht) (fun eq=>djL.mp se hl (eq.symm ▸ ht))
      _=5 := by simp [e.1]
  refine ⟨hit a ad,?_,?_⟩
  · have cov:Z⊆(D.erase a).biUnion (fun l=>l∩E.biUnion id) := by
      intro p hp
      obtain ⟨pd,pe⟩:=mInt.mp hp
      obtain ⟨l,hl,pl⟩:=mBi.mp pd
      exact mBi.mpr ⟨l,hl,mInt.mpr ⟨pl,pe⟩⟩
    calc
      _≤_:=cLe cov
      _≤∑ l∈D.erase a,(l∩E.biUnion id).card:=cBi
      _≤∑ _l∈D.erase a,5:=sumLe fun l hl=>hit _ (mDel.mp hl).2
      _=20 := by rw [sumK,smul_eq_mul,cDel ad,d.1]
  · have dd:D.biUnion id=a∪(D.erase a).biUnion id := by
      conv_lhs=>rw [← insert_erase ad]
      rw [biUnion_insert]
      rfl
    have eq:B∪Z=D.biUnion id∩E.biUnion id := by
      rw [dd,union_inter_distrib_right]
    have q:=cUnI (D.biUnion id) (E.biUnion id)
    have n:=cLe (union_subset d.sub e.sub)
    rw [← eq,d.2.2,e.2.2] at q
    rw [h.1] at n
    have:=cUnI B Z
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
variable {X:Finset Point} {D E S:Finset (Finset Point)} {l m:Finset Point} {x:Point}

theorem poly_full_row (gc:IsGC 7 X) (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (apart:Disjoint (X \ D.biUnion id) (X \ E.biUnion id))
    (ld:l∈D) (xd:x∈D.biUnion id) (xe:x∈E.biUnion id)
    (cov:IsCover X x S) (used:l∈S) :
    (l∩E.biUnion id).card=5∧(l∩(X \ E.biUnion id)).card+5=l.card := by
  obtain ⟨small,z,all⟩:=carrier_size gc d e se ld
  have sz:(l∩E.biUnion id).card=5 := by
    by_contra bad
    refine grid_forbid gc d e se apart ld xd xe cov (by omega) ?_ used
    intro p hp pl
    have pos:=card_pos.mpr (show ((l∩E.biUnion id) ∩
        ((D.erase l).biUnion id∩E.biUnion id)).Nonempty from
        ⟨p,mInt.mpr ⟨mInt.mpr ⟨pl,(mInt.mp hp).2⟩,hp⟩⟩)
    omega
  refine ⟨sz,?_⟩
  have eq:l∩(X \ E.biUnion id)=l \ E.biUnion id := by
    ext p
    simp only [mInt,mDiff]
    exact ⟨fun hp=>⟨hp.1,hp.2.2⟩,fun hp=>⟨hp.1,(d.2.1 _ ld).sub hp.1,hp.2⟩⟩
  rw [eq,← sz,cSplit]

theorem poly_row_meets (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (ld:l∈D) (full:(l∩E.biUnion id).card=5)
    (me:m∈E):(l∩m).card=1 := by
  have hit (t) (ht:t∈E):(l∩t).card≤1 :=
    (d.2.1 _ ld).overlap (e.2.1 _ ht) fun eq=>djL.mp se ld (eq.symm ▸ ht)
  have sub:l∩E.biUnion id⊆E.biUnion (fun t=>l∩t) := by
    intro p hp
    obtain ⟨pl,pe⟩:=mInt.mp hp
    obtain ⟨t,ht,pt⟩:=mBi.mp pe
    exact mBi.mpr ⟨t,ht,mInt.mpr ⟨pl,pt⟩⟩
  have cnt:=(cLe sub).trans cBi
  rw [← add_sum_erase _ _ me] at cnt
  have rem:=sumLe (s:=E.erase m) (g:=fun _=>1)
    (fun t ht=>hit t (mDel.mp ht).2)
  rw [sumK,smul_eq_mul,cDel me,e.1] at rem
  have:=hit _ me
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_uniform {W:Finset Point} {n:ℕ}
    (cover:W⊆E.biUnion id) (big:E.card*n≤ W.card)
    (bound:∀t∈E,(t∩W).card≤ n) (te:t∈E) :
    (t∩W).card=n∧∀l∈E,t≠l→Disjoint (t∩W) (l∩W) := by
  let Y:=(E.erase t).biUnion fun l=>l∩W
  have sub:W⊆(t∩W)∪Y := by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mBi.mp (cover hp)
    by_cases eq:l=t
    · subst l
      exact inUnL _ (mInt.mpr ⟨pl,hp⟩)
    exact inUnR _ (mBi.mpr
      ⟨l,mDel.mpr ⟨eq,hl⟩,mInt.mpr ⟨pl,hp⟩⟩)
  have small:Y.card≤(E.erase t).card*n := by
    have le:=sumLe (s:=E.erase t) (g:=fun _=>n)
      fun l hl=>bound l (mem_of_mem_erase hl)
    rw [sumK,smul_eq_mul] at le
    exact cBi.trans le
  rw [← card_erase_add_one te,add_mul,one_mul] at big
  have eq:=cUnI (t∩W) Y
  have w:=cLe sub
  have bn:=bound t te
  refine ⟨by omega,?_⟩
  intro l hl ne
  have zero:((t∩W)∩Y).card=0 := by omega
  have dj:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
  apply dj.mono_right
  intro p hp
  exact mBi.mpr ⟨l,mDel.mpr ⟨ne.symm,hl⟩,hp⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

-- Only eight nodes can be left to the other four lines of a three-six cover.
theorem union_grid (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (mid:(B∩E).card=3) :
    x∈E.biUnion id∧18≤((B∩E).biUnion id).card := by
  let U:=E.biUnion id
  let Y:=(B∩E).biUnion id
  let W:=(U \ Y).erase x
  have ub:(B \ E).card=4 := by
    have h:=cSplit B E
    rw [cov.1,mid] at h
    omega
  have ue:(E \ B).card=2 := by
    have h:=cSplit E B
    rw [ne,inter_comm,mid] at h
    omega
  have left:Y.card≤18 := by
    have h:Y.card≤∑ l∈B∩E,l.card:=cBi
    have e (l) (hl:l∈B∩E):l.card=6:=sz l (mInt.mp hl).2
    rw [sum_congr rfl e,sumK,smul_eq_mul,mid] at h
    exact h
  let J:=fun t:Finset Point=>(B \ E).biUnion fun l=>t∩l
  have cover:W⊆(E \ B).biUnion J := by
    intro p hp
    obtain ⟨px,pp⟩:=mDel.mp hp
    obtain ⟨pu,py⟩:=mDiff.mp pp
    obtain ⟨t,te,pt⟩:=mBi.mp pu
    have tb:t∉B:=fun h=>py (mBi.mpr ⟨t,mInt.mpr ⟨h,te⟩,pt⟩)
    have pb:p∈B.biUnion id := by rw [cov.2.2]; exact mDel.mpr ⟨px,(el t te).sub pt⟩
    obtain ⟨l,lb,pl⟩:=mBi.mp pb
    have le:l∉E:=fun h=>py (mBi.mpr ⟨l,mInt.mpr ⟨lb,h⟩,pl⟩)
    exact mBi.mpr ⟨t,mDiff.mpr ⟨te,tb⟩,mBi.mpr
      ⟨l,mDiff.mpr ⟨lb,le⟩,mInt.mpr ⟨pt,pl⟩⟩⟩
  have bound (t) (ht:t∈E \ B):(J t).card≤4 := by
    have hit (l) (hl:l∈B \ E):(t∩l).card≤1 :=
      (el t (mDiff.mp ht).1).overlap (cov.2.1 l (mDiff.mp hl).1)
        fun e=>(mDiff.mp ht).2 (e.symm ▸ (mDiff.mp hl).1)
    exact (card_biUnion_le_card_mul _ _ 1 hit).trans (by rw [mul_one,ub])
  have lim:=(cLe cover).trans (card_biUnion_le_card_mul _ _ 4 bound)
  rw [ue] at lim
  have rem:=cSplit U Y
  have yi:(U∩Y).card≤ Y.card:=cLe intR
  change U.card=27 at nu
  have xu:x∈U \ Y := by
    by_contra bad
    unfold W at lim
    rw [erase_eq_of_notMem bad] at lim
    omega
  unfold W at lim
  rw [cDel xu] at lim
  exact ⟨(mDiff.mp xu).1,show 18≤ Y.card by omega⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_weight (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cov:IsCover A x B) :
    (∑ l∈B,l.card)≤28+3*(B∩C).card+2*(B∩(E \ C)).card := by
  have each (l) (hl:l∈B) :
      l.card≤4+3*(if l∈C then 1 else 0)+2*(if l∈E \ C then 1 else 0) := by
    have h:=(cov.2.1 l hl).le cap
    by_cases c:l∈C
    · simp only [if_pos c]
      omega
    by_cases e:l∈E
    · simp [c,e,sz l e]
    · simpa [c,e] using short l (cov.2.1 l hl) c e
  have agg:=sumLe each
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,sumK,smul_eq_mul,
    mul_one,cov.1] at agg
  exact agg

theorem repeat_losses (ab:a∈B) (bb:b∈B) (tb:t∈B)
    (ne:a≠b) (atn:a≠t) (btn:b≠t)
    (same:(a∩b).Nonempty) (cross:(t∩a).Nonempty) :
    (B.biUnion id).card+2≤∑ l∈B,l.card := by
  have sub:B.biUnion id⊆a∪B.biUnion (fun l=>l \ a) := by
    intro y hy
    obtain ⟨l,hl,yl⟩:=mBi.mp hy
    by_cases ya:y∈a
    · exact inUnL _ ya
    · exact inUnR _ (mBi.mpr ⟨l,hl,mDiff.mpr ⟨yl,ya⟩⟩)
  have size:=(cLe sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left cBi _))
  have one (l) (_:l∈B) :
      (l \ a).card+(if l=a then a.card else 0)+(if l=b then 1 else 0) +
        (if l=t then 1 else 0)≤ l.card := by
    have eq:=cSplit l a
    by_cases la:l=a
    · subst l
      simp [ne,atn]
    by_cases lb:l=b
    · subst l
      rw [inter_comm] at same
      have:=card_pos.mpr same
      simp only [if_neg la,if_true,if_neg btn]
      omega
    by_cases lt:l=t
    · subst l
      have:=card_pos.mpr cross
      simp only [if_neg la,if_neg lb,if_true]
      omega
    simp only [if_neg la,if_neg lb,if_neg lt]
    omega
  have agg:=sumLe one
  simp only [sumAdd,sum_ite_eq',if_pos ab,if_pos bb,if_pos tb] at agg
  omega

theorem repeat_small (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤1) (tiny:(B∩C).card≤2) :
    (B∩C).card=2 ∧
      ∃t∈B∩(E \ C),∀a∈B∩C,∀b∈B∩C,a≠b →
      (a∩b).Nonempty→¬ ((t∩a).Nonempty∨(t∩b).Nonempty) := by
  have weight:=repeat_weight cap sz short cov
  have full:(B.biUnion id).card=35 := by rw [cov.2.2,cDel xa,gc.1]
  have lo:(B.biUnion id).card≤∑ l∈B,l.card:=cBi
  have uv:(B∩(E \ C)).card≤1 :=
    (cLe (inter_subset_inter Subset.rfl sdiff_subset)).trans small
  have pos:0<(B∩(E \ C)).card := by omega
  obtain ⟨t,ht⟩:=card_pos.mp pos
  obtain ⟨tb,tc⟩:=mInt.mp ht
  refine ⟨by omega,t,ht,?_⟩
  intro a ha b hb ne same cross
  obtain ⟨ab,ac⟩:=mInt.mp ha
  obtain ⟨bb,bc⟩:=mInt.mp hb
  have atn:a≠t:=fun e=>(mDiff.mp tc).2 (e ▸ ac)
  have btn:b≠t:=fun e=>(mDiff.mp tc).2 (e ▸ bc)
  rcases cross with ka|kb
  · have:=repeat_losses ab bb tb ne atn btn same ka
    omega
  · rw [inter_comm] at same
    have:=repeat_losses bb ab tb ne.symm btn atn same kb
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
noncomputable def holes (E:Finset (Finset Point)) (a:Finset Point) :=
  (E.filter fun t=>Disjoint a t).card

theorem holes_ub (sz:∀l∈E,l.card=6) (sub:F⊆E) (a:Finset Point) :
    (F.biUnion id \ a).card≤ F.card*5+holes E a := by
  have cover:F.biUnion id \ a⊆F.biUnion fun t=>t \ a := by
    intro p hp
    obtain ⟨m,pa⟩:=mDiff.mp hp
    obtain ⟨t,tf,pt⟩:=mBi.mp m
    exact mBi.mpr ⟨t,tf,mDiff.mpr ⟨pt,pa⟩⟩
  have bound (t) (ht:t∈F):(t \ a).card≤5+(if Disjoint a t then 1 else 0) := by
    have h:=cSplit t a
    rw [sz t (sub ht),inter_comm] at h
    split
    · omega
    · rename_i nd
      have i:(a∩t).card≠0:=fun e=>nd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      omega
  have b:=((cLe cover).trans cBi).trans (sumLe bound)
  rw [sumAdd,sumK,smul_eq_mul,← card_filter] at b
  exact b.trans (Nat.add_le_add_left (cLe (filter_subset_filter _ sub)) _)

theorem holes_cost (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) {k:ℕ}
    (lo:(B∩E).card*5+k≤((B∩E).biUnion id).card) :
    35+k*(B∩C).card ≤
      ((B∩E).biUnion id).card+(B \ E).card*4+2*(B∩C).card +
      (B∩C.filter (fun l=>l.card=7)).card+∑ l∈B∩C,holes E l := by
  let Y:=(B∩E).biUnion id
  have sub:B.biUnion id⊆Y∪(B \ E).biUnion (fun l=>l \ Y) := by
    intro p hp
    by_cases py:p∈Y
    · exact inUnL _ py
    obtain ⟨l,lb,pl⟩:=mBi.mp hp
    have le:l∉E:=fun h=>py (mBi.mpr ⟨l,mInt.mpr ⟨lb,h⟩,pl⟩)
    exact inUnR _ (mBi.mpr ⟨l,mDiff.mpr ⟨lb,le⟩,mDiff.mpr ⟨pl,py⟩⟩)
  have full:=(cLe sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left cBi _))
  rw [cov.2.2,cDel xa,gc.1] at full
  have per (l) (hl:l∈B \ E) :
      (l \ Y).card+k*(if l∈C then 1 else 0) ≤
        4+2*(if l∈C then 1 else 0) +
        (if l∈C.filter (fun t=>t.card=7) then 1 else 0) +
        (if l∈C then holes E l else 0) := by
    have il:=cov.2.1 l (mDiff.mp hl).1
    by_cases lc:l∈C
    · have upper:=holes_ub sz (show B∩E⊆E from intR) l
      have h:=cSplit Y l
      rw [inter_comm] at h
      have h':=cSplit l Y
      have m:=il.le cap
      change (Y \ l).card≤_ at upper
      change _≤ Y.card at lo
      simp [lc]
      split <;> omega
    · have size:=short l il lc (mDiff.mp hl).2
      have hi:(l \ Y).card≤ l.card:=cLe sdiff_subset
      simp [lc]
      omega
  have ag:=sumLe per
  have eq (D:Finset (Finset Point)) (h:D⊆C):(B \ E)∩D=B∩D := by
    ext l
    simp only [mInt,mDiff]
    exact ⟨fun w=>⟨w.1.1,w.2⟩,fun w=>⟨⟨w.1,fun e=>out l e (h w.2)⟩,w.2⟩⟩
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,
    eq C Subset.rfl,eq _ (filSub (fun t=>t.card=7) C),sumK,smul_eq_mul,mul_one] at ag
  change 35+_≤ Y.card+_+_+_+_
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_cost (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) (small:(B∩E).card≤3) :
    let u:=(B∩E).card
    let c:=(B∩C).card
    let s:=(B∩C.filter (fun l=>l.card=7)).card
    let d:=∑ l∈B∩C,holes E l
    3≤ c+s+d∧(u=3→c+1≤ s+d∧x∈E.biUnion id) ∧
      (u=2→3≤ s+d∨4≤ c+s+d) := by
  let Y:=(B∩E).biUnion id
  intro u c s d
  have size:=cSplit B E
  rw [cov.1] at size
  change (B \ E).card+u=7 at size
  have ub:Y.card≤ u*6:=card_biUnion_le_card_mul _ _ _
    (fun t ht=>(sz t (mInt.mp ht).2).le)
  have lo (k:ℕ) (h:u*5+k≤ Y.card) :
      35+k*c≤ Y.card+(B \ E).card*4+2*c+s+d :=
    holes_cost gc cap sz out short xa cov h
  have pos:0<c := by
    have w:=repeat_weight cap sz short cov
    have le:(B∩(E \ C)).card≤3 :=
      (cLe (inter_subset_inter Subset.rfl sdiff_subset)).trans small
    have full:(B.biUnion id).card≤∑ l∈B,l.card:=cBi
    rw [cov.2.2,cDel xa,gc.1] at full
    unfold c
    omega
  change u≤3 at small
  by_cases three:u=3
  · obtain ⟨xu,n⟩:=union_grid cov ne el sz nu three
    change 18≤ Y.card at n
    have h:=lo 3 (by omega)
    exact ⟨by omega,fun _=>⟨by omega,xu⟩,by omega⟩
  by_cases two:u=2
  · have y:11≤ Y.card := by
      obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (show (B∩E).card=2 from two)
      have ae:a∈E:=(mInt.mp (show a∈B∩E by rw [eq]; simp)).2
      have be:b∈E:=(mInt.mp (show b∈B∩E by rw [eq]; simp)).2
      have hit:=(el a ae).overlap (el b be) ab
      have w:=cUnI a b
      rw [sz a ae,sz b be] at w
      change 11≤((B∩E).biUnion id).card
      rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq]
      omega
    by_cases good:12≤ Y.card
    · have h:=lo 2 (by omega)
      exact ⟨by omega,by omega,by omega⟩
    have h:=lo 1 (by omega)
    exact ⟨by omega,by omega,by omega⟩
  have low:u*5≤ Y.card := by
    by_cases zero:u=0
    · omega
    obtain ⟨t,ht⟩:=card_pos.mp (show 0<(B∩E).card from Nat.pos_of_ne_zero zero)
    have sub:t⊆Y:=fun p hp=>mBi.mpr ⟨t,ht,hp⟩
    have y:=cLe sub
    rw [sz t (mInt.mp ht).2] at y
    omega
  have h:=lo 0 (by omega)
  exact ⟨by omega,by omega,by omega⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem holes_sum (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (used:∀l∈C,0<holes E l→(Z.filter fun x=>l∈S x).card≤1) :
    (∑ x∈Z,∑ l∈S x∩C,holes E l)≤3 := by
  have eq (x):(∑ l∈S x∩C,holes E l) =
      ∑l∈C,if l∈S x then holes E l else 0 := by
    rw [← sum_filter,filInt,inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  have per (l) (hl:l∈C) :
      (∑ x∈Z,if l∈S x then holes E l else 0)≤ holes E l := by
    rw [← sum_filter,sumK,smul_eq_mul]
    by_cases pos:0<holes E l
    · exact (Nat.mul_le_mul_right _ (used l hl pos)).trans (by rw [one_mul])
    rw [Nat.eq_zero_of_not_pos pos,mul_zero]
  apply (sumLe per).trans
  rw [card_filter,sum_product] at pairs
  unfold holes
  simp_rw [card_filter]
  exact pairs
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem sparse_inter_bound (t:Finset Point) (B:Finset (Finset Point)) :
    (t∩B.biUnion id).card≤∑ l∈B,(l∩t).card := by
  refine le_trans (cLe ?_) (cBi (s:=B) (t:=fun l=>l∩t))
  intro p hp
  obtain ⟨pt,pb⟩:=mInt.mp hp
  obtain ⟨l,hl,pl⟩:=mBi.mp pb
  exact mBi.mpr ⟨l,hl,mInt.mpr ⟨pl,pt⟩⟩

theorem sparse_inter_erase (ht:IsLine A t)
    (lines:∀l∈B,IsLine A l) (out:t∉B) (ab:a∈B) (dis:Disjoint t a) :
    (t∩B.biUnion id).card<B.card := by
  have h:=sparse_inter_bound t B
  rw [← sum_erase_add _ _ ab,disjoint_iff_inter_eq_empty.mp dis.symm,card_empty,add_zero] at h
  have one (l) (hl:l∈B.erase a):(l∩t).card≤1 :=
    (lines l (mem_of_mem_erase hl)).overlap ht (fun e=>out (e ▸ mem_of_mem_erase hl))
  have s:=h.trans (sumLe one)
  rw [sumK,smul_eq_mul,mul_one] at s
  exact lt_of_le_of_lt s (card_erase_lt_of_mem ab)

theorem sparse_sizes (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤1) (two:(B∩C).card=2)
    (ab:a∈B) (bb:b∈B) (ne:a≠b) (meet:(a∩b).Nonempty) :
    ∀l∈B,l.card=4+3*(if l∈C then 1 else 0)+2*(if l∈E \ C then 1 else 0) := by
  have sub:B.biUnion id⊆a∪B.biUnion (fun l=>l \ a) := by
    intro y hy
    obtain ⟨l,hl,yl⟩:=mBi.mp hy
    by_cases ya:y∈a
    · exact inUnL _ ya
    · exact inUnR _ (mBi.mpr ⟨l,hl,mDiff.mpr ⟨yl,ya⟩⟩)
  have size:=(cLe sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left cBi _))
  rw [cov.2.2,cDel xa,gc.1] at size
  have loss (l) (_:l∈B) :
      (l \ a).card+(if l=a then a.card else 0)+(if l=b then 1 else 0)≤ l.card := by
    have eq:=cSplit l a
    by_cases la:l=a
    · subst l
      simp [ne]
    by_cases lb:l=b
    · subst l
      rw [inter_comm] at meet
      have:=card_pos.mpr meet
      simp only [if_neg la,if_true]
      omega
    simp only [if_neg la,if_neg lb]
    omega
  have agg:=sumLe loss
  simp only [sumAdd,sum_ite_eq',if_pos ab,if_pos bb] at agg
  have each (l) (hl:l∈B) :
      l.card≤4+3*(if l∈C then 1 else 0)+2*(if l∈E \ C then 1 else 0) := by
    have h:=(cov.2.1 l hl).le cap
    by_cases c:l∈C
    · simp only [if_pos c]
      omega
    by_cases e:l∈E
    · simp [c,e,sz l e]
    · simpa [c,e] using short l (cov.2.1 l hl) c e
  intro l hl
  by_contra no
  have s:=sum_lt_sum each ⟨l,hl,lt_of_le_of_ne (each l hl) no⟩
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,sumK,smul_eq_mul,
    mul_one,cov.1,two] at s
  have uv:(B∩(E \ C)).card≤1 :=
    (cLe (inter_subset_inter Subset.rfl sdiff_subset)).trans small
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem sparse_seven (g:G.card=4) (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (lim:∀l,IsLine A l→(l∩Z).card +
      (G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)
    (ac:a∈G.biUnion id) (n:a.card=7):(a∩Z).card≤1 := by
  have small:(G.filter fun R=>a∈R).card≤1 := by
    refine card_le_one.mpr fun R hr Q hq=>?_
    by_contra ne
    obtain ⟨rg,ar⟩:=mFil.mp hr
    obtain ⟨qg,aq⟩:=mFil.mp hq
    exact djL.mp (sep R rg Q qg ne).1 ar aq
  have count:(G.filter fun R=>a∈R).card+(G.filter fun R=>a∉R).card=4 :=
    (card_filter_add_card_filter_not ..).trans g
  obtain ⟨R,rg,ar⟩:=mBi.mp ac
  have cost:=lim a ((fam R rg).2.1 a ar)
  rw [n] at cost
  omega

theorem sparse_cover_lower {W:Finset Point} (cov:IsCover A x B) (sub:W⊆A) :
    W.card≤(∑ l∈B,(l∩W).card)+1 := by
  have b:=sparse_inter_bound W B
  have ss:W.erase x⊆W∩B.biUnion id := by
    rw [cov.2.2]
    exact fun y hy=>mInt.mpr ⟨mem_of_mem_erase hy,mDel.mpr
      ⟨(mDel.mp hy).1,sub (mem_of_mem_erase hy)⟩⟩
  have k:=(cLe ss).trans b
  by_cases m:x∈W
  · rw [cDel m] at k
    omega
  · rw [erase_eq_of_notMem m] at k
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem union_miss (g:G.card=4)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (ht:IsLine A t) (sz:t.card=6) (out:t∉G.biUnion id) :
    ((G.biUnion id).filter fun l=>Disjoint t l).card+(t∩Z).card≤2 := by
  let W:=fun R:Finset (Finset Point)=>t \ R.biUnion id
  have bound (R) (hr:R∈G) :
      1+(R.filter fun l=>Disjoint t l).card≤(W R).card := by
    have per (l) (hl:l∈R):(l∩t).card+(if Disjoint t l then 1 else 0)≤1 := by
      split
      · rename_i d
        rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty]
      · exact ((fam R hr).2.1 l hl).overlap ht (fun e=>out (mBi.mpr ⟨R,hr,e ▸ hl⟩))
    have k:=sumLe per
    rw [sumAdd,← card_filter,sumK,smul_eq_mul,(fam R hr).1] at k
    have v:=sparse_inter_bound t R
    have n:=cSplit t (R.biUnion id)
    unfold W
    omega
  have pd:(G:Set _).PairwiseDisjoint W := by
    intro R hr Q hq ne
    exact (sep R hr Q hq ne).2.mono (sdiff_subset_sdiff ht.sub Subset.rfl)
      (sdiff_subset_sdiff ht.sub Subset.rfl)
  have sub:G.biUnion W⊆t \ Z := by
    intro y hy
    obtain ⟨Q,hq,yq⟩:=mBi.mp hy
    exact mDiff.mpr ⟨(mDiff.mp yq).1,fun yz=>(mDiff.mp yq).2 (core Q hq yz)⟩
  have ub:(G.biUnion W).card≤(t \ Z).card:=cLe sub
  have pd':(G:Set _).PairwiseDisjoint id:=fun R hr Q hq ne=>(sep R hr Q hq ne).1
  have mask:((G.biUnion id).filter fun l=>Disjoint t l).card =
      ∑R∈G,(R.filter fun l=>Disjoint t l).card := by
    simp_rw [card_filter]
    rw [sum_biUnion pd']
    rfl
  have low:=sumLe bound
  rw [sumAdd,sumK,smul_eq_mul,g,← card_biUnion pd,← mask] at low
  have n:=cSplit t Z
  omega

theorem union_exclusion (gc:IsGC 7 A) (cap:Capped A 7)
    (g:G.card=4) (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (za:Z⊆A) (zs:Z.card=12)
    (lim:∀l,IsLine A l→(l∩Z).card +
      (G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)
    (ne:E.card=5) (nu:(E.biUnion id).card=27)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (four:∀l,IsLine A l→l.card=4→(l∩Z).card+(∑ t∈E,(t∩l).card)≤5)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤1) (two:(B∩G.biUnion id).card=2)
    (ha:a∈B∩G.biUnion id) (hb:b∈B∩G.biUnion id)
    (ab:a≠b) (meet:(a∩b).Nonempty) :
    False := by
  obtain ⟨_,t,ht,lack⟩:=repeat_small gc cap sz short xa cov small two.le
  obtain ⟨tb,tc⟩:=mInt.mp ht
  obtain ⟨te,out⟩:=mDiff.mp tc
  have eq:B∩G.biUnion id={a,b} := by
    refine (subEq (insert_subset ha (singSub.mpr hb)) ?_).symm
    rw [two,card_pair ab]
  have miss (l) (hl:l∈B∩G.biUnion id):Disjoint t l := by
    have d:=not_or.mp (lack a ha b hb ab meet)
    rw [eq] at hl
    rcases mem_insert.mp hl with rfl|hl
    · exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp d.1)
    rw [inSing] at hl
    subst l
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp d.2)
  have sizes:=sparse_sizes gc cap sz short xa cov small two
    (mInt.mp ha).1 (mInt.mp hb).1 ab meet
  have z0:(t∩Z).card=0 := by
    have both:({a,b}:Finset _)⊆((G.biUnion id).filter fun l=>Disjoint t l) :=
      insert_subset (mFil.mpr ⟨(mInt.mp ha).2,miss a ha⟩)
        (singSub.mpr (mFil.mpr ⟨(mInt.mp hb).2,miss b hb⟩))
    have le:=cLe both
    rw [card_pair ab] at le
    have h:=union_miss g fam sep core (el t te) (sz t te) out
    omega
  let U:=E.biUnion id
  have each (l) (lb:l∈B) :
      (l∩Z).card+(l∩U).card≤5+(if l=t then 1 else 0) := by
    have il:=cov.2.1 l lb
    have len:=sizes l lb
    by_cases le:l∈E
    · have lt:=card_le_one.mp small l (mInt.mpr ⟨lb,le⟩) t (mInt.mpr ⟨tb,te⟩)
      subst l
      have u:(t∩U).card≤ t.card:=cLe intL
      rw [if_pos rfl]
      have:=sz t te
      omega
    rw [if_neg (show l≠t from fun e=>le (e.symm ▸ te))]
    have off:l∉E \ G.biUnion id:=fun h=>le (mDiff.mp h).1
    rw [if_neg off] at len
    by_cases lc:l∈G.biUnion id
    · rw [if_pos lc] at len
      have z:=sparse_seven g fam sep lim lc len
      have u:=sparse_inter_erase il el le te (miss l (mInt.mpr ⟨lb,lc⟩)).symm
      change (l∩U).card<E.card at u
      omega
    rw [if_neg lc] at len
    have f:=four l il len
    exact (Nat.add_le_add_left (sparse_inter_bound l E) _).trans f
  have upper:=sumLe each
  rw [sumAdd,sumAdd,sumK,smul_eq_mul,cov.1,sum_ite_eq',if_pos tb] at upper
  have z:=sparse_cover_lower cov za
  have u:=sparse_cover_lower cov (W:=U) (biUnion_subset.mpr fun l hl=>(el l hl).sub)
  change U.card=27 at nu
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z t:Finset Point} {E B D C:Finset (Finset Point)} {x y:Point}
    {S:Point→Finset (Finset Point)}

theorem star_common (gc:IsGC 7 A)
    (bx:IsCover A x B) (dy:IsCover A y D) :
    34≤(∑ l∈B∩D,l.card)+(B \ D).card*(D \ B).card := by
  let F:=fun l:Finset Point=>(D \ B).biUnion fun t=>l∩t
  have bound (l) (hl:l∈B \ D):(F l).card≤(D \ B).card := by
    have le (t) (ht:t∈D \ B):(l∩t).card≤1 :=
      (bx.2.1 l (mDiff.mp hl).1).overlap (dy.2.1 t (mDiff.mp ht).1)
        (fun e=>(mDiff.mp ht).2 (e ▸ (mDiff.mp hl).1))
    exact (card_biUnion_le_card_mul _ _ 1 le).trans (by rw [mul_one])
  have sub:A \ {x,y}⊆(B∩D).biUnion id∪(B \ D).biUnion F := by
    intro p hp
    obtain ⟨pa,h⟩:=mDiff.mp hp
    simp only [mem_insert,inSing,not_or] at h
    have pb:p∈B.biUnion id := by rw [bx.2.2]; exact mDel.mpr ⟨h.1,pa⟩
    have pd:p∈D.biUnion id := by rw [dy.2.2]; exact mDel.mpr ⟨h.2,pa⟩
    obtain ⟨l,lb,pl⟩:=mBi.mp pb
    obtain ⟨t,td,pt⟩:=mBi.mp pd
    by_cases ld:l∈D
    · exact inUnL _ (mBi.mpr ⟨l,mInt.mpr ⟨lb,ld⟩,pl⟩)
    by_cases tb:t∈B
    · exact inUnL _ (mBi.mpr ⟨t,mInt.mpr ⟨tb,td⟩,pt⟩)
    exact inUnR _ (mBi.mpr ⟨l,mDiff.mpr ⟨lb,ld⟩,mBi.mpr
      ⟨t,mDiff.mpr ⟨td,tb⟩,mInt.mpr ⟨pl,pt⟩⟩⟩)
  have small:(A∩{x,y}).card≤2:=(cLe intR).trans
    ((card_insert_le _ _).trans (by rw [card_singleton]))
  have k:=cSplit A {x,y}
  rw [gc.1] at k
  exact (show 34≤(A \ {x,y}).card by omega).trans ((cLe sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add cBi (card_biUnion_le_card_mul _ _ _ bound))))
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_at_most_one (gc:IsGC 7 A)
    (ne:E.card=5) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (te:t∈E) :
    (Z.filter fun x=>4≤(S x∩E).card∧t∉S x ∧
      ∀l∈S x∩C,l.card≠7).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xz,fx,tx,nx⟩:=mFil.mp hx
  obtain ⟨yz,fy,ty,_⟩:=mFil.mp hy
  by_contra xy
  let B:=S x
  let D:=S y
  have xa:=zx xz
  have bx:IsCover A x B:=cov x xz
  have dy:IsCover A y D:=cov y yz
  have ee:(E.erase t).card=4 := by rw [cDel te,ne]
  have eq (K:Finset (Finset Point)) (f:4≤(K∩E).card) (n:t∉K) :
      K∩E=E.erase t := by
    refine subEq ?_ (ee.trans_le f)
    intro l hl
    exact mDel.mpr ⟨fun p=>n (p ▸ (mInt.mp hl).1),(mInt.mp hl).2⟩
  have four:(B∩E).card=4 := by rw [eq B fx tx,ee]
  have low:B∩E⊆B∩D := by
    intro l hl
    have h:l∈D∩E := by rw [eq D fy ty,← eq B fx tx]; exact hl
    exact mInt.mpr ⟨(mInt.mp hl).1,(mInt.mp h).1⟩
  have lo:=cLe low
  rw [four] at lo
  have hi:(B∩D).card<7 := by
    by_contra! h
    have eq:=subEq (show B∩D⊆D from intR)
      (by rw [dy.1]; exact h)
    have sub:D⊆B:=inter_eq_right.mp eq
    have xd:x∈D.biUnion id := by rw [dy.2.2]; exact mDel.mpr ⟨xy,xa⟩
    obtain ⟨l,ld,xl⟩:=mBi.mp xd
    have xb:x∈B.biUnion id:=mBi.mpr ⟨l,sub ld,xl⟩
    rw [bx.2.2] at xb
    exact notMem_erase _ _ xb
  have le (l) (hl:l∈B∩D):l.card≤4+2*(if l∈E then 1 else 0) := by
    obtain ⟨lb,_⟩:=mInt.mp hl
    by_cases le:l∈E
    · simp [le,sz l le]
    have lc:l∉C := by
      intro c
      have h:=unique l c (nx l (mInt.mpr ⟨lb,c⟩))
      exact xy (card_le_one.mp h x (mFil.mpr ⟨xz,lb⟩)
        y (mFil.mpr ⟨yz,(mInt.mp hl).2⟩))
    simpa [le] using short l (bx.2.1 l lb) lc le
  have sum:=sumLe le
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,sumK,smul_eq_mul,
    mul_one] at sum
  have ic:((B∩D)∩E).card≤4 :=
    (cLe (inter_subset_inter intL Subset.rfl)).trans four.le
  have total:=star_common gc bx dy
  have i:=cSplit B D
  have j:=cSplit D B
  rw [bx.1] at i
  rw [dy.1,inter_comm] at j
  have u:(B \ D).card=7 - (B∩D).card := by omega
  have v:(D \ B).card=7 - (B∩D).card := by omega
  rw [u,v] at total
  generalize (B∩D).card=k at lo hi sum total
  interval_cases k <;> norm_num at total <;> omega

theorem union_marked (gc:IsGC 7 A)
    (ne:E.card=5) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (al:IsLine A a) (ac:a∈C) (seven:a.card=7)
    (small:(a∩Z).card≤1) (hit:0<holes E a) :
    (Z.filter fun x=>4≤(S x∩E).card∧∀l∈S x∩C,l.card≠7).card≤2 := by
  obtain ⟨t,ht⟩:=card_pos.mp hit
  obtain ⟨te,d⟩:=mFil.mp ht
  have k:=union_at_most_one gc ne sz short unique zx cov te
  refine (cLe ?_).trans ((card_union_le _ _).trans (Nat.add_le_add k small))
  intro x hx
  obtain ⟨xz,many,n⟩:=mFil.mp hx
  by_cases tx:t∈S x
  · have ax:a∉S x:=fun h=>n a (mInt.mpr ⟨h,ac⟩) seven
    have top:=sparse_inter_erase al (cov x xz).2.1 ax tx d
    rw [(cov x xz).1,(cov x xz).2.2] at top
    apply inUnR
    refine mInt.mpr ⟨?_,xz⟩
    by_contra bad
    have sub:a⊆A.erase x:=fun z hz=>mDel.mpr
      ⟨fun e=>bad (e ▸ hz),al.sub hz⟩
    rw [inter_eq_left.mpr sub] at top
    omega
  exact inUnL _ (mFil.mpr ⟨xz,many,tx,n⟩)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem holes_sum_cap {k:ℕ} (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤ k)
    (used:∀l∈C,0<holes E l→(Z.filter fun x=>l∈S x).card≤1) :
    (∑ x∈Z,∑ l∈S x∩C,holes E l)≤ k := by
  have eq (x):(∑ l∈S x∩C,holes E l) =
      ∑l∈C,if l∈S x then holes E l else 0 := by
    rw [← sum_filter,filInt,inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  have per (l) (hl:l∈C) :
      (∑ x∈Z,if l∈S x then holes E l else 0)≤ holes E l := by
    rw [← sum_filter,sumK,smul_eq_mul]
    by_cases pos:0<holes E l
    · exact (Nat.mul_le_mul_right _ (used l hl pos)).trans (by rw [one_mul])
    rw [Nat.eq_zero_of_not_pos pos,mul_zero]
  apply (sumLe per).trans
  rw [card_filter,sum_product] at pairs
  unfold holes
  simp_rw [card_filter]
  exact pairs
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
variable {A Z K:Finset Point} {E R Q:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {S:Point→Finset (Finset Point)}
namespace Residual

theorem row_bound {l:Finset Point} (hl:IsLine A l)
    (lines:∀t∈R,IsLine A t) (outside:l∉R) :
    (l∩R.biUnion id).card≤ R.card := by
  have sub:l∩R.biUnion id⊆R.biUnion (fun t=>l∩t) := by
    intro p hp
    obtain ⟨pl,pr⟩:=mInt.mp hp
    obtain ⟨a,ha,pa⟩:=mBi.mp pr
    exact mBi.mpr ⟨a,ha,mInt.mpr ⟨pl,pa⟩⟩
  have le (a) (ha:a∈R):(l∩a).card≤1 :=
    hl.overlap (lines a ha) (fun e=>outside (e.symm ▸ ha))
  simpa using ((cLe sub).trans cBi).trans (sumLe le)

theorem missed_lower {l:Finset Point} (hl:IsLine A l)
    (lines:∀t∈R,IsLine A t) (outside:l∉R) :
    l.card≤(l∩(A \ R.biUnion id)).card+R.card := by
  have bound:=row_bound hl lines outside
  rw [← inter_sdiff_assoc,inter_eq_left.mpr hl.sub]
  have eq:=cSplit l (R.biUnion id)
  omega

theorem misses_six (gc:IsGC 7 A) (lines:∀t∈R,IsLine A t)
    (nr:(R.biUnion id).card=30):(A \ R.biUnion id).card=6 := by
  have sub:R.biUnion id⊆A:=biUnion_subset.mpr fun t ht=>(lines t ht).sub
  rw [cDiff sub,nr,gc.1]

theorem trans_count {Y:Finset Point} {k:ℕ} (sub:Y⊆E.biUnion id)
    (lim:∀t∈E,(t∩Y).card≤ k) :
    Y.card≤ E.card*k := by
  have hit:Y⊆E.biUnion (fun t=>t∩Y) := by
    intro p hp
    obtain ⟨t,te,pt⟩:=mBi.mp (sub hp)
    exact mBi.mpr ⟨t,te,mInt.mpr ⟨pt,hp⟩⟩
  simpa [smul_eq_mul] using ((cLe hit).trans cBi).trans (sumLe lim)

theorem cross_miss (gc:IsGC 7 A) (cap:Capped A 7)
    (r:(∀t∈R,IsLine A t)∧R.card=5∧(R.biUnion id).card=30)
    (q:(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (dis:Disjoint R Q) (apart:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (el:∀t∈E,IsLine A t) (sz:∀t∈E,t.card=6)
    (out:∀t∈E,t∉R∧t∉Q) (kr:K∈R)
    (big:33≤(E.biUnion id∪K).card) :
    1≤(E.biUnion id∩K∩(A \ Q.biUnion id)).card := by
  let U:=E.biUnion id
  let Y:=(U \ K)∩R.biUnion id
  let M:=A \ Q.biUnion id
  have ua:U⊆A:=biUnion_subset.mpr fun t ht=>(el t ht).sub
  have yu:Y⊆U:=intL.trans sdiff_subset
  have yk:Disjoint Y K:=djL.mpr fun _ h=>(mDiff.mp (mInt.mp h).1).2
  have budget (t) (te:t∈E):(t∩Y).card≤4 := by
    have h:t∩Y⊆t∩(R.erase K).biUnion id := by
      intro p hp
      obtain ⟨pt,py⟩:=mInt.mp hp
      obtain ⟨a,ar,pa⟩:=mBi.mp (mInt.mp py).2
      have ak:a≠K := by
        intro eq
        exact djL.mp yk py (eq ▸ pa)
      exact mInt.mpr ⟨pt,mBi.mpr ⟨a,mDel.mpr ⟨ak,ar⟩,pa⟩⟩
    have b:=row_bound (el t te) (R:=R.erase K)
      (fun a ha=>r.1 a (mem_of_mem_erase ha)) (fun e=>(out t te).1 (mem_of_mem_erase e))
    rw [cDel kr,r.2.1] at b
    exact (cLe h).trans b
  have sizes:K.card=7∧Y.card=20 := by
    have yl:=trans_count yu budget
    rw [ne] at yl
    have kl:=(r.1 K kr).le cap
    have mx:=misses_six gc r.1 r.2.2
    have lim:=cLe (show (U \ K) \ R.biUnion id⊆A \ R.biUnion id from
      sdiff_subset_sdiff (sdiff_subset.trans ua) Subset.rfl)
    have v:=cSplit (U \ K) (R.biUnion id)
    have w:=cSplit U K
    have z:=cUnI U K
    change 33≤(U∪K).card at big
    unfold Y at yl ⊢
    omega
  by_contra! no
  have small:(Y \ M).card≤15 := by
    have lim (t) (te:t∈E):(t∩(Y \ M)).card≤3 := by
      have eq:t∩(Y \ M)=(t∩Y) \ M := by ext p; simp [and_assoc]
      have lo:=missed_lower (el t te) q.1 (out t te).2
      rw [sz t te,q.2.1] at lo
      obtain ⟨p,hp⟩:=card_pos.mp (show 0<(t∩M).card by unfold M; omega)
      obtain ⟨pt,pm⟩:=mInt.mp hp
      have pu:p∈U:=mBi.mpr ⟨t,te,pt⟩
      have pk:p∉K := by
        intro h
        have pos:=card_pos.mpr (show (E.biUnion id∩K∩(A \ Q.biUnion id)).Nonempty from
          ⟨p,mInt.mpr ⟨mInt.mpr ⟨pu,h⟩,pm⟩⟩)
        omega
      have pr:p∈R.biUnion id := by
        by_contra nr
        exact djL.mp apart (mDiff.mpr ⟨ua pu,nr⟩) pm
      have py:p∈Y:=mInt.mpr ⟨mDiff.mpr ⟨pu,pk⟩,pr⟩
      have pos:=card_pos.mpr (show (t∩Y∩M).Nonempty from
        ⟨p,mInt.mpr ⟨mInt.mpr ⟨pt,py⟩,pm⟩⟩)
      have v:=cSplit (t∩Y) M
      have b:=budget t te
      rw [eq]
      omega
    have s:=trans_count (sdiff_subset.trans yu) lim
    rw [ne] at s
    exact s
  have large:(Y∩M).card≤4 := by
    have k:=missed_lower (r.1 K kr) q.1 (djL.mp dis kr)
    rw [sizes.1,q.2.1] at k
    have u:(Y∩M)∪(K∩M)⊆M:=union_subset intR intR
    have lim:=cLe u
    rw [cUnD (yk.mono intL intL)] at lim
    have m:M.card=6:=misses_six gc q.1 q.2.2
    change 7≤(K∩M).card+5 at k
    omega
  have v:=cSplit Y M
  omega
end Residual

theorem residual_carrier_gap (gc:IsGC 7 A) (cap:Capped A 7) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (kg:K∈G.biUnion id):(E.biUnion id∪K).card≤32 := by
  by_contra! big
  obtain ⟨R,rg,kr⟩:=mBi.mp kg
  let B:=E.biUnion id∩K
  have small:B.card≤2 := by
    have b:=cUnI (E.biUnion id) K
    have k:=((fam R rg).1 K kr).le cap
    unfold B
    omega
  let f:=fun Q:Finset (Finset Point)=>B∩(A \ Q.biUnion id)
  have lim (Q) (hq:Q∈G.erase R):1≤(f Q).card := by
    obtain ⟨qr,qg⟩:=mDel.mp hq
    obtain ⟨d,a⟩:=sep R rg Q qg qr.symm
    apply Residual.cross_miss gc cap (fam R rg) (fam Q qg) d a ne el sz _ kr big
    intro t te
    exact ⟨fun tr=>out t te (mBi.mpr ⟨R,rg,tr⟩),
      fun tq=>out t te (mBi.mpr ⟨Q,qg,tq⟩)⟩
  have dj:(G.erase R:Set (Finset (Finset Point))).PairwiseDisjoint f := by
    intro Q hq P hp dif
    exact (sep Q (mem_of_mem_erase hq) P (mem_of_mem_erase hp) dif).2.mono
      intR intR
  have s:(G.erase R).biUnion f⊆B:=biUnion_subset.mpr fun _ _=>intL
  have upper:=(cLe s).trans small
  rw [card_biUnion dj] at upper
  have lower:=sumLe lim
  rw [sumK,smul_eq_mul,cDel rg,g] at lower
  omega

theorem residual_gap (gc:IsGC 7 A) (cap:Capped A 7) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (ld:IsLine A K):(E.biUnion id∪K).card≤32 := by
  by_cases kg:K∈G.biUnion id
  · exact residual_carrier_gap gc cap g fam sep ne nu el sz out kg
  by_cases ke:K∈E
  · have s:K⊆E.biUnion id:=fun _ h=>mBi.mpr ⟨K,ke,h⟩
    rw [union_eq_left.mpr s]
    omega
  have lim:=short K ld kg ke
  have b:=card_union_le (E.biUnion id) K
  omega
namespace Residual

theorem intersection_cost (gc:IsGC 7 A) {x y:Point} (xa:x∈A) (ya:y∈A)
    (xy:x≠y) (cx:IsCover A x R) (cy:IsCover A y Q) :
    34≤((R∩Q).biUnion id).card+(7 - (R∩Q).card)*(7 - (R∩Q).card) := by
  let T:=R∩Q
  let L:=R \ T
  let D:=Q \ T
  have nd:D.card=7 - T.card := by
    unfold D
    rw [cDiff (show T⊆Q from intR),cy.1]
  have nl:L.card=7 - T.card := by
    unfold L
    rw [cDiff (show T⊆R from intL),cx.1]
  have rem:(A.erase x).erase y⊆T.biUnion id∪(L.biUnion id∩D.biUnion id) := by
    intro p hp
    obtain ⟨py,px⟩:=mDel.mp hp
    by_cases h:p∈T.biUnion id
    · exact inUnL _ h
    have p1:p∈R.biUnion id := by rw [cx.2.2]; exact px
    have p2:p∈Q.biUnion id := by rw [cy.2.2]; exact mDel.mpr ⟨py,(mDel.mp px).2⟩
    obtain ⟨r,hr,pr⟩:=mBi.mp p1
    obtain ⟨q,hq,pq⟩:=mBi.mp p2
    have rn:r∉T:=fun rt=>h (mBi.mpr ⟨r,rt,pr⟩)
    have qn:q∉T:=fun qt=>h (mBi.mpr ⟨q,qt,pq⟩)
    exact inUnR _ (mInt.mpr ⟨mBi.mpr ⟨r,mDiff.mpr ⟨hr,rn⟩,pr⟩,
      mBi.mpr ⟨q,mDiff.mpr ⟨hq,qn⟩,pq⟩⟩)
  have upper:(L.biUnion id∩D.biUnion id).card≤ L.card*D.card := by
    refine trans_count intL ?_
    intro t ht
    have q:t∉D := by
      intro td
      exact (mDiff.mp ht).2 (mInt.mpr ⟨(mDiff.mp ht).1,(mDiff.mp td).1⟩)
    have u:=row_bound (cx.2.1 t (mDiff.mp ht).1)
      (fun l hl=>cy.2.1 l (mDiff.mp hl).1) q
    exact (cLe (inter_subset_inter Subset.rfl intR)).trans u
  have a:=(cLe rem).trans (card_union_le _ _)
  rw [cDel (mDel.mpr ⟨xy.symm,ya⟩),cDel xa,gc.1] at a
  rw [nl,nd] at upper
  exact a.trans (Nat.add_le_add_left upper _)

theorem shared_five (gc:IsGC 7 A) {x y:Point} (xa:x∈A) (ya:y∈A)
    (xy:x≠y) (cx:IsCover A x R) (cy:IsCover A y Q)
    (ne:E.card=5) (xr:E⊆R) (yr:E⊆Q) (nu:(E.biUnion id).card≤29) :
    ∃K∈R∩Q,K∉E∧33≤(E.biUnion id∪K).card := by
  let T:=R∩Q
  have low:=intersection_cost gc xa ya xy cx cy
  change 34≤(T.biUnion id).card+(7 - T.card)*(7 - T.card) at low
  have et:E⊆T:=fun _ h=>mInt.mpr ⟨xr h,yr h⟩
  have many:6≤ T.card := by
    by_contra! h
    have e:=subEq et (show T.card≤ E.card by omega)
    rw [← e,ne] at low
    omega
  have few:T.card≤6 := by
    by_contra! b
    have eq:=subEq (show T⊆R from intL)
      (show R.card≤ T.card by rw [cx.1]; omega)
    have yr':y∈R.biUnion id := by rw [cx.2.2]; exact mDel.mpr ⟨xy.symm,ya⟩
    rw [← eq] at yr'
    obtain ⟨l,hl,yl⟩:=mBi.mp yr'
    have h:y∈Q.biUnion id:=mBi.mpr ⟨l,(mInt.mp hl).2,yl⟩
    rw [cy.2.2] at h
    exact notMem_erase _ _ h
  obtain ⟨K,kt,ke⟩:=exists_mem_notMem_of_card_lt_card (show E.card<T.card by omega)
  have eq:=subEq (insert_subset kt et)
    (show T.card≤(insert K E).card by rw [card_insert_of_notMem ke]; omega)
  refine ⟨K,kt,ke,?_⟩
  have big:33≤(T.biUnion id).card := by
    rw [show T.card=6 by omega] at low
    omega
  rw [← eq,biUnion_insert,id_eq,union_comm] at big
  exact big
end Residual

-- At most one core cover can contain all five exterior sixes.
theorem residual_one (gc:IsGC 7 A) (cap:Capped A 7) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (sub:Z⊆A) (cov:∀x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>E⊆S x).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra xy
  obtain ⟨xz,xs⟩:=mFil.mp hx
  obtain ⟨yz,ys⟩:=mFil.mp hy
  obtain ⟨K,kh,_,big⟩:=Residual.shared_five gc (sub xz) (sub yz) xy
    (cov x xz) (cov y yz) ne xs ys (by omega)
  have b:=residual_gap gc cap g fam sep ne nu el sz out short
    ((cov x xz).2.1 K (mInt.mp kh).1)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {B C E:Finset (Finset Point)}
noncomputable def doubles (E:Finset (Finset Point)) :=
  (E.biUnion id).filter fun p=>2≤(E.filter fun l=>p∈l).card

theorem doubles_mem {p:Point} (te:t∈E) (pt:p∈t) :
    p∈doubles E↔∃r∈E,r≠t∧p∈r := by
  constructor
  · intro h
    obtain ⟨r,m,n⟩:=exists_mem_ne (show 1<(E.filter fun l=>p∈l).card from
      (mFil.mp h).2) t
    exact ⟨r,(mFil.mp m).1,n,(mFil.mp m).2⟩
  · rintro ⟨r,re,n,pr⟩
    refine mFil.mpr ⟨mBi.mpr ⟨t,te,pt⟩,?_⟩
    exact one_lt_card.mpr ⟨r,mFil.mpr ⟨re,pr⟩,t,mFil.mpr ⟨te,pt⟩,n⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
open MvPolynomial
variable {W:Finset Point}

theorem repeat_drop {d:ℕ} (la:IsLine A a)
    (R:Finset Point) (ra:R⊆a) (size:d<R.card)
    (away:Disjoint W a) (sub:W⊆A) (_xw:x∈W)
    (H:Curve) (sep:Separates d W x H) (zero:∀p∈R,valAt p H=0) :
    CanSep (d - 1) W x := by
  obtain ⟨u,hu,rfl⟩:=la
  obtain ⟨K,hk⟩:=line_dvd_zeros hu sep.1 size
    (fun p hp=>(mFil.mp (ra hp)).2) zero
  obtain ⟨deg,hx,h⟩:=sep
  rw [hk,map_mul] at hx
  have nz:K≠0:=fun e=>hx (by rw [e,map_zero,mul_zero])
  rw [hk,totalDegree_mul_of_isDomain (form_ne_zero hu) nz,form_deg hu] at deg
  refine ⟨K,by omega,fun e=>hx (by rw [e,mul_zero]),?_⟩
  intro p hp ne
  have z:=h p hp ne
  rw [hk,map_mul] at z
  exact (mul_eq_zero.mp z).resolve_left fun e =>
    djL.mp away hp (mFil.mpr ⟨sub hp,(form_through _ _).mp e⟩)

theorem repeat_grid_block (la:IsLine A a) (lb:IsLine A b) (lt:IsLine A t)
    (sa:a.card=6)
    (wa:(a∩W).card=5) (wb:(b∩W).card=5) (wt:(t∩W).card=5)
    (ab:Disjoint (a∩W) (b∩W))
    (atd:Disjoint (a∩W) (t∩W)) (bt:Disjoint (b∩W) (t∩W))
    (xt:x∈t∩W)
    (F:Curve) (degree:F.totalDegree≤5)
    (zero:∀p∈W,valAt p F=0)
    (other:∀p∈a,p∉W→valAt p F≠0) :
    ¬ CanSep 5 W x := by
  rintro ⟨G,dg,nx,zeros⟩
  have non:(a \ W).Nonempty := by
    have:=cSplit a W
    exact card_pos.mp (by omega)
  obtain ⟨p,hp⟩:=non
  obtain ⟨pa,pw⟩:=mDiff.mp hp
  let c:=valAt p G / valAt p F
  let H:=G - MvPolynomial.C c*F
  have dh:H.totalDegree≤5:=(totalDegree_sub ..).trans
    (max_le dg ((totalDegree_mul ..).trans (by simpa using degree)))
  have eq (q) (hq:q∈W):valAt q H=valAt q G := by
    unfold H
    rw [map_sub,map_mul,zero q hq,mul_zero,sub_zero]
  have ha (q) (hq:q∈a):valAt q H=0 := by
    by_cases qw:q∈W
    · rw [eq q qw]
      exact zeros q qw (fun e=>djL.mp atd (mInt.mpr ⟨hq,qw⟩) (e.symm ▸ xt))
    have s:=cSplit a W
    have e:=card_le_one.mp (show (a \ W).card≤1 from by omega) q (mDiff.mpr ⟨hq,qw⟩) p hp
    subst q
    unfold H
    rw [map_sub,map_mul,show valAt p (MvPolynomial.C c)=c by simp [valAt]]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (other p pa pw)).symm
  let Y:=(b∩W)∪(t∩W)
  have yu:Y⊆A:=union_subset (intL.trans lb.sub) (intL.trans lt.sub)
  have yw:Y⊆W:=union_subset intR intR
  have ya:Disjoint Y a := by
    apply djL.mpr
    intro q qy qa
    have aq:q∈a∩W:=mInt.mpr ⟨qa,yw qy⟩
    rcases mem_union.mp qy with qb|qt
    · exact djL.mp ab aq qb
    exact djL.mp atd aq qt
  have xy:x∈Y:=inUnR _ xt
  have sep:Separates 5 Y x H:=⟨dh,by rw [eq x (yw xy)]; exact nx,fun q qy ne =>
    (eq q (yw qy)).trans (zeros q (yw qy) ne)⟩
  obtain ⟨K,dk,kx,kz⟩:=repeat_drop la a Subset.rfl (by omega) ya yu xy H sep ha
  have away:Disjoint (t∩W) b := by
    apply djL.mpr
    intro q qt qb
    exact djL.mp bt (mInt.mpr ⟨qb,(mInt.mp qt).2⟩) qt
  have ks:Separates 4 (t∩W) x K :=
    ⟨dk,kx,fun q qt ne=>kz q (inUnR _ qt) ne⟩
  obtain ⟨L,dl,lx,lz⟩:=repeat_drop lb (b∩W) intL (by omega) away
    (intL.trans lt.sub) xt K ks
    (fun q qb=>kz q (inUnL _ qb) (fun e=>djL.mp bt qb (e.symm ▸ xt)))
  obtain ⟨u,hu,rfl⟩:=lt
  have count:4 - 1<((lineSet A u∩W).erase x).card := by
    rw [cDel xt,wt]
    decide
  obtain ⟨P,hp'⟩:=line_dvd_zeros hu dl count
    (fun q hq=>(mFil.mp (mInt.mp (mem_of_mem_erase hq)).1).2)
    (fun q hq=>lz q (mem_of_mem_erase hq) (mDel.mp hq).1)
  exact lx (by rw [hp',map_mul,(form_through _ _).mpr (mFil.mp (mInt.mp xt).1).2,zero_mul])
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
namespace Demand
variable {A Z l:Finset Point} {S:Point→Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L:Finset (Finset Point)}

theorem five (gc:IsGC 7 A)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (fam:∀R,R∈G↔(∀t∈R,IsLine A t)∧R.card=5∧(R.biUnion id).card=30)
    (cov:∀x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card=5)
    (out:l∉G.biUnion id):(users A S l).card≤4 := by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:=short_caps gc cov hl (by omega)
    (Or.inr (Or.inl ⟨sz.le,many⟩))
  have v:=full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=4 := by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=5 := by omega
    rw [c] at v
    unfold tri at v
    exact out (mBi.mpr ⟨W,(fam W).mpr ⟨full.1,c,by omega⟩,lw⟩)

theorem ext_six_cap (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (cov:∀x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card=6) :
    (users A S l).card≤7 := by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:=short_caps gc cov hl (by omega) (Or.inl ⟨sz.le,many⟩)
  have v:=full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=3 := by omega
    have n:=sumLe (s:=W.erase l) (g:=fun _=>7)
      (fun a ha=>(full.1 a (mDel.mp ha).2).le cap)
    rw [sumK,smul_eq_mul,cDel lw,c] at n
    have u:(W.biUnion id).card≤∑ t∈W,t.card:=cBi
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=4 := by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega

theorem count {k:ℕ} (bound:∀l∈B,(users A S l∩Z).card≤ k)
    (sub:Z⊆A):(∑ x∈Z,(S x∩B).card)≤ k*B.card := by
  have eq (x):(S x∩B).card=∑ t∈B,if t∈S x then 1 else 0 := by
    rw [← sum_filter,filInt,inter_comm,sumK,smul_eq_mul,mul_one]
  rw [sum_congr rfl (fun x _=>eq x),sum_comm]
  have e (t):Z.filter (fun x=>t∈S x)=users A S t∩Z := by
    ext x
    simp only [mFil,mInt,users]
    exact ⟨fun h=>⟨⟨sub h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
  have inc (t) (ht:t∈B):(∑ x∈Z,if t∈S x then 1 else 0)≤ k := by
    rw [← sum_filter,e,sumK,smul_eq_mul,mul_one]
    exact bound t ht
  exact (sumLe inc).trans (by rw [sumK,smul_eq_mul,mul_comm])

theorem seven (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀x∈A,IsCover A x (S x))
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (line:IsLine A l) (sz:l.card=7) {M:Finset Point} (m:M.card=6)
    (miss:M⊆users A S l) (off:Disjoint M Z):(users A S l∩Z).card≤5 := by
  have hi:(users A S l).card≤11 := by
    by_contra! many
    have:=pencil_many gc cap cov low flat line sz (by omega)
    omega
  have inc:M∪(users A S l∩Z)⊆users A S l:=union_subset miss intL
  have h:=cLe inc
  rw [cUnD (off.mono_right intR),m] at h
  omega
end Demand
end OMA.S_g_gasca_maeztu_7
end
section
namespace FourGrid
variable {α:Type} [DecidableEq α]

theorem bound_on_lines {C:Finset α} {D:Finset (Finset α)}
    (sub:C⊆D.biUnion id) (one:∀a∈D,(C∩a).card≤1) :
    C.card≤ D.card := by
  have sb:C⊆D.biUnion (fun a=>C∩a) := by
    intro x hx
    obtain ⟨a,ha,xa⟩:=mBi.mp (sub hx)
    exact mBi.mpr ⟨a,ha,mInt.mpr ⟨hx,xa⟩⟩
  calc
    _≤_:=cLe sb
    _≤∑ a∈D,(C∩a).card:=cBi
    _≤∑ _a∈D,1:=sumLe one
    _=D.card := by simp

theorem forced {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    {K:Finset (Finset α)} (kd:K⊆D)
    (small:∀a∈K,(Z∩a).card≤1) :
    let P:=Z∩K.biUnion id
    P.card≤ K.card ∧
    ∀C:Finset α,(∀a∈D,(C∩a).card≤1) →
      (C∩Z).card+K.card≤5+(C∩P).card := by
  intro P
  constructor
  · apply bound_on_lines (show P⊆K.biUnion id from intR)
    intro a ha
    exact (cLe (inter_subset_inter_right (show P⊆Z from intL))).trans
      (small a ha)
  intro C hc
  let B:=(C∩Z) \ (C∩P)
  have sub:B⊆(D \ K).biUnion id := by
    intro x hx
    obtain ⟨xz,np⟩:=mDiff.mp hx
    obtain ⟨xc,xz⟩:=mInt.mp xz
    obtain ⟨a,ha,xa⟩:=mBi.mp (cover xz)
    refine mBi.mpr ⟨a,mDiff.mpr ⟨ha,fun ak=>np ?_⟩,xa⟩
    exact mInt.mpr ⟨xc,mInt.mpr ⟨xz,mBi.mpr ⟨a,ak,xa⟩⟩⟩
  have bd:=bound_on_lines sub (by
    intro a ha
    have bs:B⊆C:=sdiff_subset.trans intL
    exact (cLe (inter_subset_inter_right bs)).trans (hc a (mDiff.mp ha).1))
  have sz:B.card+(C∩P).card=(C∩Z).card :=
    card_sdiff_add_card_eq_card (inter_subset_inter_left (show P⊆Z from intL))
  have:=card_sdiff_add_card_eq_card kd
  omega

theorem pair {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    {K:Finset (Finset α)} (kd:K⊆D)
    (small:∀a∈K,(Z∩a).card≤1)
    {C E:Finset α}
    (hc:∀a∈D,(C∩a).card≤1)
    (he:∀a∈D,(E∩a).card≤1)
    (one:(C∩E).card≤1) :
    (C∩Z).card+(E∩Z).card+K.card≤11 := by
  let P:=Z∩K.biUnion id
  obtain ⟨p,h⟩:=forced size cover kd small
  have c:=h C hc
  have e:=h E he
  have u:((C∩P)∪(E∩P)).card≤ K.card :=
    (cLe (union_subset intR intR)).trans p
  have v:((C∩P)∩(E∩P)).card≤1 :=
    (cLe (inter_subset_inter intL intL)).trans one
  have:=cUnI (C∩P) (E∩P)
  change (C∩Z).card+K.card≤5+(C∩P).card at c
  change (E∩Z).card+K.card≤5+(E∩P).card at e
  omega

theorem charges {D A:Finset (Finset α)} (ad:A⊆D)
    (meet:∀a∈A,∃b∈D,b∉A∧¬ Disjoint a b) :
    (D.biUnion id).card+A.card≤∑ l∈D,l.card := by
  let B:=D \ A
  let Y:=B.biUnion id
  have occ:∀a∈A,(a \ Y).card+1≤ a.card := by
    intro a ha
    obtain ⟨b,hb,bn,ne⟩:=meet a ha
    obtain ⟨p,pa,pb⟩:=not_disjoint_iff.mp ne
    have py:p∈Y:=mBi.mpr ⟨b,mDiff.mpr ⟨hb,bn⟩,pb⟩
    have pos:0<(a∩Y).card:=card_pos.mpr ⟨p,mInt.mpr ⟨pa,py⟩⟩
    have:=cSplit a Y
    omega
  have sub:D.biUnion id⊆Y∪A.biUnion (fun a=>a \ Y) := by
    intro p hp
    by_cases py:p∈Y
    · exact inUnL _ py
    obtain ⟨a,ha,pa⟩:=mBi.mp hp
    have aa:a∈A := by
      by_contra no
      exact py (mBi.mpr ⟨a,mDiff.mpr ⟨ha,no⟩,pa⟩)
    exact inUnR _ (mBi.mpr ⟨a,aa,mDiff.mpr ⟨pa,py⟩⟩)
  have size:(D.biUnion id).card≤(∑ l∈B,l.card)+∑ l∈A,(l \ Y).card :=
    (cLe sub).trans ((card_union_le ..).trans (Nat.add_le_add cBi cBi))
  have sum:=sumLe occ
  rw [sumAdd,sumK,smul_eq_mul,mul_one] at sum
  rw [← sum_sdiff ad]
  unfold B at size
  omega

theorem avoid_seven {X a b:Finset α} {S:Finset (Finset α)} {x:α}
    (sub:b⊆X) (seven:b.card=7) (s:S.card=7)
    (cov:S.biUnion id=X.erase x) (used:a∈S)
    (meet:∀l∈S,(b∩l).card≤1) (dj:Disjoint a b):x∈b := by
  by_contra n
  have sb:b⊆(S.erase a).biUnion id := by
    intro p pb
    have px:p∈S.biUnion id := by
      rw [cov]
      exact mDel.mpr ⟨by rintro rfl; exact n pb,sub pb⟩
    obtain ⟨l,hl,pl⟩:=mBi.mp px
    refine mBi.mpr ⟨l,mDel.mpr ⟨?_,hl⟩,pl⟩
    rintro rfl
    exact djL.mp dj pl pb
  have u:=bound_on_lines sb (fun l hl=>meet l (mDel.mp hl).2)
  rw [seven,cDel used,s] at u
  omega

theorem six_alone {D S:Finset (Finset α)}
    (cap:∀l∈D,l.card≤7)
    (thin:(S∩D).card≤2∧((S∩D).card=2→((S∩D).biUnion id).card=14))
    {a:Finset α} (ad:a∈D) (used:a∈S) (six:a.card=6) :
    ∀b∈D,b≠a→b∉S := by
  intro b bd ba bs
  have sub:({b,a}:Finset (Finset α))⊆S∩D := by
    exact insert_subset (mInt.mpr ⟨bs,bd⟩) (singSub.mpr (mInt.mpr ⟨used,ad⟩))
  have eq:=subEq sub ((show (S∩D).card≤2 from thin.1).trans
    (by simp [ba]))
  have h:=thin.2 (by rw [← eq]; simp [ba])
  rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at h
  have:=card_union_le b a
  have:=cap b bd
  omega

theorem six_cost {D U K:Finset (Finset α)} {Z:Finset α}
    (ud:U⊆D) (kd:K⊆D) (uk:Disjoint U K)
    (choice:∀a∈U,∃x∈Z,∀b∈K,Disjoint a b→x∈b)
    (distinct:∀b∈K,(U.filter fun a=>Disjoint a b).card≤1)
    (price:ℕ) (total:(∑ l∈D,l.card)≤(D.biUnion id).card+price) :
    (K.Nonempty→U.card≤1+price) ∧
    (U.Nonempty→K.card≤1+price) ∧
    (2≤ U.card→K.card≤ price) := by
  have charge (A:Finset (Finset α)) (ad:A⊆D)
      (meet:∀a∈A,∃b∈D,b∉A∧¬ Disjoint a b):A.card≤ price := by
    have h:=charges ad meet
    omega
  have many (h:2≤ U.card) (b:Finset α) (hb:b∈K):∃a∈U,¬ Disjoint a b := by
    by_contra! all
    have e:=distinct b hb
    rw [filter_true_of_mem all] at e
    omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    let A:=U.filter fun a=>¬ Disjoint a b
    have t:A.card≤ price := by
      apply charge _ ((filSub _ _).trans ud)
      intro a ha
      exact ⟨b,kd hb,fun h=>djL.mp uk (mFil.mp h).1 hb,(mFil.mp ha).2⟩
    have h:=distinct b hb
    have e:=card_filter_add_card_filter_not (s:=U) (fun a=>Disjoint a b)
    unfold A at t
    omega
  · rintro ⟨a,ha⟩
    obtain ⟨x,_,hx⟩:=choice a ha
    have na:a∉K:=djL.mp uk ha
    by_cases has:∃t∈K,x∈t
    · obtain ⟨t,ht,xt⟩:=has
      have e:(K.erase t).card≤ price := by
        apply charge _ ((erase_subset ..).trans kd)
        intro b hb
        obtain ⟨_,bk⟩:=mDel.mp hb
        by_cases ab:Disjoint a b
        · exact ⟨t,kd ht,notMem_erase _ _,fun dj=>djL.mp dj (hx b bk ab) xt⟩
        exact ⟨a,ud ha,fun e=>na (mDel.mp e).2,fun dj=>ab dj.symm⟩
      rw [cDel ht] at e
      omega
    · have e:K.card≤ price := by
        apply charge K kd
        intro b hb
        exact ⟨a,ud ha,na,fun dj=>has ⟨b,hb,hx b hb dj.symm⟩⟩
      omega
  · intro h
    apply charge K kd
    intro b hb
    obtain ⟨a,ha,ab⟩:=many h b hb
    exact ⟨a,ud ha,djL.mp uk ha,fun dj=>ab dj.symm⟩

theorem used_sixes {D:Finset (Finset α)} {X Z:Finset α} {S:α→Finset (Finset α)}
    (sub:∀l∈D,l⊆X)
    (cap:∀l∈D,l.card≤7)
    (small:∀b∈D,b.card=7→(Z∩b).card≤1)
    (cov:∀x∈Z,(S x).card=7∧(S x).biUnion id=X.erase x)
    (meet:∀x∈Z,∀b∈D,∀l∈S x,b≠l→(b∩l).card≤1)
    (thin:∀x∈Z,((S x)∩D).card≤2 ∧
      (((S x)∩D).card=2→(((S x)∩D).biUnion id).card=14))
    (price:ℕ) (low:price≤1)
    (total:(∑ l∈D,l.card)≤(D.biUnion id).card+price) :
    let U:=D.filter fun a=>a.card=6∧∃x∈Z,a∈S x
    let K:=D.filter fun b=>b.card=7
    (1≤ K.card→U.card≤1+price) ∧
    (2≤ K.card→U.card≤ price) ∧
    (3≤ K.card→U.card=0) := by
  intro U K
  have uk:Disjoint U K := by
    refine djL.mpr fun a u k=>?_
    have six:=(mFil.mp u).2.1
    have seven:=(mFil.mp k).2
    omega
  have disj (a) (au:a∈U) (x) (xz:x∈Z) (used:a∈S x)
      (b) (bk:b∈K) (dj:Disjoint a b):x∈b := by
    obtain ⟨bd,seven⟩:=mFil.mp bk
    obtain ⟨ad,six,_⟩:=mFil.mp au
    have ba:b≠a := by rintro rfl; omega
    have n:=six_alone cap (thin x xz) ad used six b bd ba
    exact avoid_seven (sub b bd) seven (cov x xz).1 (cov x xz).2 used
      (fun l hl=>meet x xz b bd l hl (fun e=>n (e.symm ▸ hl))) dj
  have choose (a) (au:a∈U):∃x∈Z,∀b∈K,Disjoint a b→x∈b := by
    obtain ⟨x,hx,u⟩:=(mFil.mp au).2.2
    exact ⟨x,hx,disj a au x hx u⟩
  have distinct (b) (bk:b∈K):(U.filter fun a=>Disjoint a b).card≤1 := by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨au,ab⟩:=mFil.mp ha
    obtain ⟨cu,cb⟩:=mFil.mp hc
    obtain ⟨ad,six,x,hx,u⟩:=mFil.mp au
    obtain ⟨cd,_,y,hy,v⟩:=mFil.mp cu
    have xy:=card_le_one.mp (small b (mFil.mp bk).1 (mFil.mp bk).2)
      x (mInt.mpr ⟨hx,disj a au x hx u b bk ab⟩)
      y (mInt.mpr ⟨hy,disj c cu y hy v b bk cb⟩)
    subst y
    by_contra ne
    exact six_alone cap (thin x hx) ad u six c cd (Ne.symm ne) v
  obtain ⟨h₁,h₂,h₃⟩:=six_cost (U:=U) (K:=K) (filSub _ _) (filSub _ _) uk choose distinct price total
  refine ⟨fun h=>h₁ (card_pos.mp h),?_,?_⟩
  · intro h
    by_contra! large
    have:=h₂ (card_pos.mp (by omega:0<U.card))
    have:=h₃ (by omega:2≤ U.card)
    omega
  · intro h
    by_contra! large
    have:=h₂ (card_pos.mp (by omega:0<U.card))
    omega

theorem seven_pair {D:Finset (Finset α)} {X Z:Finset α} {S:α→Finset (Finset α)}
    (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (sub:∀l∈D,l⊆X)
    (small:∀b∈D,b.card=7→(Z∩b).card≤1)
    (cov:∀x∈Z,(S x).card=7∧(S x).biUnion id=X.erase x)
    (meet:∀x∈Z,∀b∈D,∀l∈S x,b≠l→(b∩l).card≤1)
    (unique:∀W⊆D,W.card=2→(W.biUnion id).card=14 →
      ((X.filter fun x=>W⊆S x)∩D.biUnion id).card≤1)
    {a b:Finset α} (ad:a∈D) (bd:b∈D)
    (sa:a.card=7) (sb:b.card=7) (ab:Disjoint a b) :
    let J:=(X.filter fun x=>({a,b}:Finset (Finset α))⊆S x)∩D.biUnion id
    J.card≤1∧(Z.filter fun x=>a∈S x)⊆J∪(Z∩b) ∧
    (Z.filter fun x=>a∈S x).card≤2 := by
  intro J
  have ne:a≠b := by
    rintro rfl
    have:=disjoint_self.mp ab
    simp [this] at sa
  have cj:J.card≤1 := by
    apply unique _ (insert_subset ad (singSub.mpr bd)) (by simp [ne])
    rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,cUnD ab,sa,sb]
  have incl:(Z.filter fun x=>a∈S x)⊆J∪(Z∩b) := by
    intro x hx
    obtain ⟨xz,u⟩:=mFil.mp hx
    by_cases v:b∈S x
    · exact inUnL _ (mInt.mpr ⟨mFil.mpr ⟨zx xz,
        insert_subset u (singSub.mpr v)⟩,zd xz⟩)
    have xb:=avoid_seven (sub b bd) sb (cov x xz).1 (cov x xz).2 u
      (fun l hl=>meet x xz b bd l hl (fun e=>v (e.symm ▸ hl))) ab
    exact inUnR _ (mInt.mpr ⟨xz,xb⟩)
  exact ⟨cj,incl,(cLe incl).trans ((card_union_le ..).trans
    (Nat.add_le_add cj (small b bd sb)))⟩

theorem isolated {D:Finset (Finset α)}
    (total:(∑ l∈D,l.card)≤(D.biUnion id).card+1)
    {a b c:Finset α} (ad:a∈D) (bd:b∈D) (cd:c∈D)
    (ab:a≠b) (ac:a≠c) (bc:b≠c) (hit:¬ Disjoint a b) :
    Disjoint a c := by
  by_contra bad
  have s:({b,c}:Finset (Finset α))⊆D:=insert_subset bd (singSub.mpr cd)
  have n:a∉({b,c}:Finset (Finset α)) := by simp [ab,ac]
  have h:=charges s (by
    intro t ht
    refine ⟨a,ad,n,?_⟩
    simp only [mem_insert,inSing] at ht
    rcases ht with rfl|rfl
    · exact fun dj=>hit dj.symm
    · exact fun dj=>bad dj.symm)
  rw [card_insert_of_notMem (by simp [bc]),card_singleton] at h
  omega
end FourGrid
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {R W:Finset (Finset Point)}

theorem poly_ten (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀y∈A,IsCover A y (S y))
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (pair:W.card=2):(A.filter fun x=>W⊆S x).card≤10 := by
  by_contra! big
  obtain ⟨E,sub,sz,m,_⟩:=fixed_union h cov (W:=W) (by omega)
    (card_pos.mp (by omega)) (by rw [pair]; norm_num [tri]; omega)
  have lo:=cLe sub
  have total:=m.2
  by_cases eq:E.card=2
  · rw [eq] at total
    have le:=calc
      (E.biUnion id).card≤∑ t∈E,t.card:=cBi
      _≤∑ _t∈E,7:=sumLe fun t ht=>(m.1 t ht).le cap
      _=14 := by rw [sumK,smul_eq_mul,eq]
    change _+21=36 at total
    omega
  have cW:E.card=3 := by omega
  obtain ⟨a,b,c,_,_,_,rfl⟩:=card_eq_three.mp cW
  have la:=m.1 a (by simp)
  have lb:=m.1 b (by simp)
  have lc:=m.1 c (by simp)
  have ca:=la.le cap
  have cb:=lb.le cap
  have cc:=lc.le cap
  rw [cW] at total
  have exactSize:(a∪(b∪c)).card+15=36 := by
    simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
  have x:=cUnI a (b∪c)
  have y:=cUnI b c
  have dis:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨u,v⟩:=disjoint_union_right.mp dis
  exact three a b c la lb lc (by omega) (by omega) (by omega) u v
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))

theorem poly_pair_unique (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀y∈A,IsCover A y (S y))
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (priv:∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (inside:W⊆R) (pair:W.card=2) (large:(W.biUnion id).card=14) :
    ((A.filter fun x=>W⊆S x)∩R.biUnion id).card≤1 := by
  let U:=A.filter fun x=>W⊆S x
  let D:=A \ (W.biUnion id∪U)
  let F:=R \ W
  have mu:A \ R.biUnion id⊆U :=
    fun p hp=>mFil.mpr ⟨(mDiff.mp hp).1,inside.trans (force p hp)⟩
  have low:=cLe mu
  have non:U.Nonempty:=card_pos.mp (by omega)
  have high:U.card≤10:=poly_ten h cap cov three pair
  obtain ⟨_,dep,_,size⟩:=common_rest h cov (W:=W) (d:=5) (by omega) non
  change (W.biUnion id).card+U.card+D.card=36 at size
  have f:F.card=3 := by unfold F; rw [cDiff inside,count,pair]
  have dr:D⊆F.biUnion id := by
    intro p hp
    obtain ⟨pa,pn⟩:=mDiff.mp hp
    have pr:p∈R.biUnion id := by
      by_contra no
      exact pn (inUnR _ (mu (mDiff.mpr ⟨pa,no⟩)))
    obtain ⟨t,ht,pt⟩:=mBi.mp pr
    exact mBi.mpr ⟨t,mDiff.mpr ⟨ht,fun tw =>
      pn (inUnL _ (mBi.mpr ⟨t,tw,pt⟩))⟩,pt⟩
  have big (t) (ht:t∈F):5≤(D \ (F.erase t).biUnion id).card := by
    obtain ⟨tr,tw⟩:=mDiff.mp ht
    have pnon:(D \ (F.erase t).biUnion id).Nonempty := by
      by_contra no
      have psub:t \ (R.erase t).biUnion id⊆U \ (A \ R.biUnion id) := by
        intro p hp
        obtain ⟨pt,other⟩:=mDiff.mp hp
        refine mDiff.mpr ⟨?_,fun q=>(mDiff.mp q).2 (mBi.mpr ⟨t,tr,pt⟩)⟩
        by_contra pu
        apply no
        refine ⟨p,mDiff.mpr ⟨mDiff.mpr ⟨(lines _ tr).sub pt,?_⟩,?_⟩⟩
        · intro q
          obtain ⟨v,hv,pv⟩:=mBi.mp ((mem_union.mp q).resolve_right pu)
          exact other (mBi.mpr ⟨v,mDel.mpr ⟨fun eq=>tw (eq ▸ hv),inside hv⟩,pv⟩)
        · intro q
          obtain ⟨v,hv,pv⟩:=mBi.mp q
          obtain ⟨ne,vf⟩:=mDel.mp hv
          exact other (mBi.mpr ⟨v,mDel.mpr ⟨ne,(mDiff.mp vf).1⟩,pv⟩)
      have v:=(priv _ tr).trans (cLe psub)
      rw [cDiff mu,miss] at v
      omega
    have sz:(F.erase t).card=2 := by rw [cDel ht,f]
    have v:=private_count (A:=A) (D:=D) sdiff_subset dep (G:=F.erase t)
      (fun v hv=>lines _ (mDiff.mp (mDel.mp hv).2).1) (by omega) pnon
    omega
  have v:=(private_sum dr big).1
  have rest:U \ R.biUnion id=A \ R.biUnion id := by
    apply Subset.antisymm
    · exact sdiff_subset_sdiff (filSub _ _) (Subset.refl _)
    · exact fun p hp=>mDiff.mpr ⟨mu hp,(mDiff.mp hp).2⟩
  have cc:=cSplit U (R.biUnion id)
  rw [rest,miss] at cc
  change (U∩R.biUnion id).card≤1
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)}
    {D:Finset (Finset Point)}

theorem grid_short (gc:IsGC 7 X) (cap:Capped X 7)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card=5∨l.card=6) :
    (users X S l).card≤ l.card+1 := by
  by_contra! big
  obtain ⟨W,lw,m,sz,_,u⟩:=short_caps gc cov hl (by omega) (by
    unfold BinaryGrowth.Excess
    omega)
  have count:=m.2
  by_cases k:W.card=3
  · have all:=calc
      (W.biUnion id).card≤∑ t∈W,t.card:=cBi
      _=l.card+∑ t∈W.erase l,t.card:=(add_sum_erase W (fun t=>t.card) lw).symm
      _≤ l.card+∑ _t∈W.erase l,7:=Nat.add_le_add_left
        (sumLe fun t ht=>(m.1 t (mDel.mp ht).2).le cap) _
      _=l.card+14 := by rw [sumK,smul_eq_mul,cDel lw,k]
    rw [k] at count
    change (W.biUnion id).card+15=36 at count
    omega
  by_cases k':W.card=4
  · have t:=low W m.1 k'.le
    rw [k'] at count
    change (W.biUnion id).card+10=36 at count
    omega
  rw [show W.card=5 by omega] at u
  change (users X S l).card=6 at u
  omega

theorem grid_seven (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a→IsLine X b→IsLine X c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (cov:∀x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card=7) :
    (users X S l).card≤11 := by
  by_contra! big
  rcases seven_caps gc cap cov hl len (by omega) with ⟨W,_,s,m,_⟩|⟨h,_⟩|⟨h,_⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩:=card_eq_three.mp s
    have la:=m.1 a (by simp)
    have lb:=m.1 b (by simp)
    have lc:=m.1 c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have total:=m.2
    rw [s] at total
    have exactSize:(a∪(b∪c)).card+15=36 := by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:=cUnI a (b∪c)
    have y:=cUnI b c
    have dis:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩:=disjoint_union_right.mp dis
    exact flat a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  · omega
  · omega

theorem grid_cap (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a→IsLine X b→IsLine X c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (miss:(X \ D.biUnion id).card=6) (force:∀y∈X \ D.biUnion id,D⊆S y)
    {l:Finset Point} (hl:IsLine X l) (ld:l∈D) (min:5≤ l.card) :
    let f:=(Z.filter fun x=>l∈S x).card
    (l.card=5→f=0)∧(l.card=6→f≤1)∧(l.card=7→f≤5) := by
  intro f
  have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l := by
    refine union_subset ?_ ?_
    · exact fun y hy=>mFil.mpr ⟨(mDiff.mp hy).1,force y hy ld⟩
    · exact fun y hy=>mFil.mpr ⟨zx (mFil.mp hy).1,(mFil.mp hy).2⟩
  have n:=cLe sub
  rw [cUnD (djL.mpr
    (fun x hx hz=>(mDiff.mp hx).2 (zd (mFil.mp hz).1))),miss] at n
  change 6+f≤(users X S l).card at n
  by_cases seven:l.card=7
  · have:=grid_seven gc cap flat cov hl seven
    omega
  have lim:=hl.le cap
  have:=grid_short gc cap low cov hl (by omega)
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
section
variable {A:Finset Point} {R:Finset (Finset Point)}

theorem reuse (cap:Capped A 7)
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (big:(R.biUnion id).card=30)
    {x:Point} (hx:x∈R.biUnion id)
    {F:Finset (Finset Point)} (cover:IsCover A x F) :
    (F∩R).card≤2∧((F∩R).card=2→((F∩R).biUnion id).card=14) := by
  let I:=F∩R
  have iR:I⊆R:=intR
  have iF:I⊆F:=intL
  have lt:I.card<5 := by
    rw [← count]
    refine card_lt_card ⟨iR,?_⟩
    intro hi
    obtain ⟨l,hl,xl⟩:=mBi.mp hx
    have:x∈F.biUnion id:=mBi.mpr ⟨l,iF (hi hl),xl⟩
    rw [cover.2.2] at this
    exact notMem_erase _ _ this
  have dis:Disjoint (F \ I) (R \ I) := by
    apply djL.mpr
    intro t ht hr
    exact (mDiff.mp ht).2 (mInt.mpr ⟨(mDiff.mp ht).1,(mDiff.mp hr).1⟩)
  have cross:=pencil_cross_bound (fun t ht=>cover.2.1 t (mDiff.mp ht).1)
    (fun t ht=>lines t (mDiff.mp ht).1) dis
  rw [cDiff iF,cDiff iR,cover.1,count] at cross
  have inc:(R.biUnion id).erase x⊆I.biUnion id ∪
      ((F \ I).biUnion id∩(R \ I).biUnion id) := by
    intro p hp
    obtain ⟨ne,pr⟩:=mDel.mp hp
    by_cases pi:p∈I.biUnion id
    · exact inUnL _ pi
    obtain ⟨l,hl,pl⟩:=mBi.mp pr
    have pf:p∈F.biUnion id := by
      rw [cover.2.2]
      exact mDel.mpr ⟨ne,(lines l hl).sub pl⟩
    obtain ⟨t,ht,pt⟩:=mBi.mp pf
    exact inUnR _ (mInt.mpr
      ⟨mBi.mpr ⟨t,mDiff.mpr ⟨ht,fun z=>pi (mBi.mpr ⟨t,z,pt⟩)⟩,pt⟩,
       mBi.mpr ⟨l,mDiff.mpr ⟨hl,fun z=>pi (mBi.mpr ⟨l,z,pl⟩)⟩,pl⟩⟩)
  have low:=(cLe inc).trans (card_union_le ..)
  rw [cDel hx,big] at low
  have il:∀t∈I,IsLine A t:=fun t ht=>lines t (iR ht)
  have max:=four I il (by omega)
  have upper:(I.biUnion id).card≤ I.card*7 := by
    apply cBi.trans
    simpa using (sumLe (s:=I) (f:=fun t=>t.card) (g:=fun _=>7)
      (fun t ht=>(il t ht).le cap))
  change I.card≤2∧(I.card=2→(I.biUnion id).card=14)
  have not3:I.card≠3 := by
    intro n
    have u:(I.biUnion id).card=21 := by rw [n] at cross upper; omega
    obtain ⟨a,b,c,ab,ac,bc,e⟩:=card_eq_three.mp n
    rw [e] at u il
    simp only [biUnion_insert,singleton_biUnion,id_eq] at u
    have la:=il a (by simp)
    have lb:=il b (by simp)
    have lc:=il c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have h1:=cUnI a (b∪c)
    have h2:=cUnI b c
    have split:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u1,u2⟩:=disjoint_union_right.mp split
    exact three a b c la lb lc (by omega) (by omega) (by omega) u1 u2
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have not4:I.card≠4 := by intro n; rw [n] at cross; omega
  refine ⟨by omega,?_⟩
  intro n
  rw [n] at cross upper
  omega
end
section
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
end
end OMA.S_g_gasca_maeztu_7.H1Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.Demand
variable {A Z a:Finset Point} {S:Point→Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L R:Finset (Finset Point)}

theorem overlap (ab:a∈B) (ar:a∈R)
    (hit:∀t∈B,t∈C→t∉R→(t∩a).Nonempty) :
    (B.biUnion id).card+(B∩C).card≤(∑ t∈B,t.card)+(B∩R).card := by
  have sub:B.biUnion id⊆a∪B.biUnion (fun t=>t \ a) := by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mBi.mp hy
    by_cases ya:y∈a
    · exact inUnL _ ya
    · exact inUnR _ (mBi.mpr ⟨t,ht,mDiff.mpr ⟨yt,ya⟩⟩)
  have size:=(cLe sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left cBi _))
  have one (t) (ht:t∈B) :
      (t \ a).card+(if t∈C then 1 else 0)+(if t=a then a.card else 0) ≤
        t.card+(if t∈R then 1 else 0) := by
    by_cases ta:t=a
    · subst t
      simp [ar]
      split <;> omega
    have eq:=cSplit t a
    have pos (c:t∈C) (r:t∉R):=card_pos.mpr (hit t ht c r)
    split_ifs <;> grind
  have agg:=sumLe one
  simp only [sumAdd,sum_ite_eq',if_pos ab,← sum_filter,filInt,
    sumK,smul_eq_mul,mul_one] at agg
  omega

theorem paid (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀x∈A,IsCover A x (S x))
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (d:DenseFamily A R)
    (priv:∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (force:∀y∈A \ R.biUnion id,R⊆S y)
    (zx:Z⊆A) (zr:Z⊆R.biUnion id)
    (two:(R.filter fun l=>l.card=7).card≤2) :
    (Z.filter fun x=>(S x∩R).card=2).card≤1 := by
  let W:=R.filter fun l=>l.card=7
  let P:=Z.filter fun x=>(S x∩R).card=2
  have eq (x) (hx:x∈P):S x∩R=W∧(W.biUnion id).card=14 := by
    obtain ⟨xz,n⟩:=mFil.mp hx
    have big:=(H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (zr xz) (cov x (zx xz))).2 n
    obtain ⟨a,b,_,ab⟩:=card_eq_two.mp n
    have sub:S x∩R⊆W := by
      have ar:a∈R:=(mInt.mp (show a∈S x∩R by rw [ab]; simp)).2
      have br:b∈R:=(mInt.mp (show b∈S x∩R by rw [ab]; simp)).2
      have al:=(d.2.1 a ar).le cap
      have bl:=(d.2.1 b br).le cap
      have u:=card_union_le a b
      rw [ab,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
      rw [ab]
      intro l hl
      simp only [mem_insert,inSing] at hl
      rcases hl with rfl|rfl
      · exact mFil.mpr ⟨ar,by omega⟩
      · exact mFil.mpr ⟨br,by omega⟩
    have e:=subEq sub (two.trans n.ge)
    exact ⟨e,e ▸ big⟩
  by_cases q:P.Nonempty
  · obtain ⟨x,hx⟩:=q
    have ww:=eq x hx
    have sz:W.card=2:=ww.1 ▸ (mFil.mp hx).2
    have miss:(A \ R.biUnion id).card=6 := by
      rw [cDiff d.sub,d.2.2,gc.1]
    have bound:=poly_pair_unique gc cap cov flat d.2.1 d.1 priv miss force
      (show W⊆R from filSub _ _) sz ww.2
    refine le_trans (cLe ?_) bound
    intro y hy
    have yz:=(mFil.mp hy).1
    exact mInt.mpr ⟨mFil.mpr ⟨zx yz,by rw [← (eq y hy).1]; exact intL⟩,zr yz⟩
  · change P.card≤1
    rw [not_nonempty_iff_eq_empty.mp q,card_empty]
    decide
end OMA.S_g_gasca_maeztu_7.Demand
end
section
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable def traces (A:Finset Point):=A.powerset.filter (IsLine A)
noncomputable def linesOf (A:Finset Point) (m:ℕ):=(traces A).filter (fun l=>l.card=m)

theorem trace_mem {A l:Finset Point}:l∈traces A↔IsLine A l := by
  simp only [traces,mFil,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {u:Finset Point→Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
private def fives_lin {Z:Finset Point} (F G:Curve)
    (f:F.totalDegree≤5) (g:G.totalDegree≤5)
    (fz:∀p∈Z,valAt p F=0) (gz:∀p∈Z,valAt p G=0) :
    (DSpace 2 × DSpace 2) →ₗ[ℝ] ↥(I Z 7) where
  toFun q:=⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1:=(mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2:=(mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val)=0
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
    change F*(a • p.1.val)+G*(a • p.2.val)=a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem fives_bound {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:D.card=5) (e:E.card=5)
    (dl:∀l∈D,IsLine A l) (el:∀l∈E,IsLine A l)
    (se:Disjoint D E):(D.biUnion id∩E.biUnion id).card≤24 := by
  let Z:=D.biUnion id∩E.biUnion id
  have za:Z⊆A := by
    intro x hx
    obtain ⟨l,hl,xl⟩:=mBi.mp (mInt.mp hx).1
    exact (dl l hl).sub xl
  obtain ⟨u,hu⟩:=eqs_exist A
  let F:=lp u D
  let G:=lp u E
  have nf:F≠0:=prod_ne_zero_iff.mpr fun l hl=>form_ne_zero (hu l (dl l hl)).1
  have df:F.totalDegree≤5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sumLe (s:=D) (fun t _=>form_degree (u t))).trans (by simp [d])
  have dg:G.totalDegree≤5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sumLe (s:=E) (fun t _=>form_degree (u t))).trans (by simp [e])
  have fz (p) (hp:p∈Z):=(hu.zero dl (za hp)).mpr (mInt.mp hp).1
  have gz (p) (hp:p∈Z):=(hu.zero el (za hp)).mpr (mInt.mp hp).2
  let M:=fives_lin F G df dg fz gz
  have inj:Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z:F*q.1.val+G*q.2.val=0 :=
      congrArg (fun z:↥(I Z 7)=>z.val.val) eq
    have dv (l) (hl:l∈D):form (u l)∣q.2.val := by
      have m:form (u l)∣F:=dvd_prod_of_mem _ hl
      have n:form (u l)∣G*q.2.val := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
      exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
        (fun g=>djL.mp se hl (hu.dvd el (dl l hl) g))
    have a:q.2.val=0 := by
      by_contra nz
      obtain ⟨l,hl,m,hm,ne⟩:=one_lt_card.mp (show 1<D.card by omega)
      obtain ⟨w,hw⟩:=dv l hl
      have p:=(hu l (dl l hl)).1
      have r:=(hu m (dl m hm)).1
      have nw:w≠0:=fun n=>nz (by rw [hw,n,mul_zero])
      have mg:=dv m hm
      rw [hw] at mg
      obtain ⟨t,ht⟩:=((form_prime r).dvd_mul.mp mg).resolve_left
        (fun ml=>ne (hu.same (dl m hm) (dl l hl) ml).symm)
      have nt:t≠0:=fun n=>nw (by rw [ht,n,mul_zero])
      have rem:(D \ {l,m}).Nonempty := by
        apply card_pos.mp
        have:=cSplit D {l,m}
        have b0:=cLe (intR (s₁:=D) (s₂:={l,m}))
        rw [card_pair ne] at b0
        omega
      obtain ⟨k,hk⟩:=rem
      obtain ⟨kd,notin⟩:=mDiff.mp hk
      simp only [mem_insert,inSing,not_or] at notin
      have qk:=dv k kd
      rw [hw,ht] at qk
      have pk:=(hu k (dl k kd)).1
      have kt:=((form_prime pk).dvd_mul.mp qk).resolve_left
        (fun kl=>notin.1 (hu.same (dl k kd) (dl l hl) kl))
      obtain ⟨z,hz⟩:=((form_prime pk).dvd_mul.mp kt).resolve_left
        (fun km=>notin.2 (hu.same (dl k kd) (dl m hm) km))
      have nz':z≠0:=fun n=>nt (by rw [hz,n,mul_zero])
      have bd:=(mem_restrictTotalDegree _ _ _).mp q.2.property
      rw [hw,totalDegree_mul_of_isDomain (form_ne_zero p) nw,form_deg p,ht,
        totalDegree_mul_of_isDomain (form_ne_zero r) nt,form_deg r,hz,
        totalDegree_mul_of_isDomain (form_ne_zero pk) nz',form_deg pk] at bd
      omega
    rw [a,mul_zero,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
  have big:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space] at big
  have sur:Function.Surjective (samples Z 7) := by
    intro g
    obtain ⟨q,hq⟩:=interpolation_onto h (fun p=>if hp:p.val∈Z then g ⟨p.val,hp⟩ else 0)
    refine ⟨q,?_⟩
    ext p
    have m:=congrFun hq ⟨p.val,za p.property⟩
    simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,dif_pos p.property] using m
  have r:=LinearMap.finrank_range_add_finrank_ker (samples Z 7)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  change Z.card≤24
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
namespace Residual
def Separates (d:ℕ) (Y:Finset Point) (x:Point) (G:Curve):Prop :=
  G.totalDegree≤ d∧valAt x G≠0∧∀y∈Y,y≠x→valAt y G=0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop :=
  ∃G,Separates d Y x G
end Residual
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x y:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem four_share (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A) (xy:x≠y)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (fx:F=B∩E) (fy:F=D∩E) (nf:F.card=4)
    (ub:(F.biUnion id).card≤24) :
    ∃l∈B∩D,l∉E∧5≤(l \ F.biUnion id).card := by
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  let J:=B∩D
  have fj:F⊆J:=subset_inter (by rw [fx]; exact intL) (by rw [fy]; exact intL)
  have ge:4≤ J.card := by rw [← nf]; exact cLe fj
  have hi:J.card≤6 := by
    by_contra! big
    have e:J=B:=subEq intL (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from intR)
    have k:y∈B.biUnion id := by rw [cx.2.2]; exact mDel.mpr ⟨xy.symm,ya⟩
    obtain ⟨l,lb,yl⟩:=mBi.mp k
    have bad:y∈D.biUnion id:=mBi.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mDel.mp bad).1 rfl
  by_contra! bad
  have bound (l) (hl:l∈J \ F):(l \ F.biUnion id).card≤4 := by
    obtain ⟨lj,lf⟩:=mDiff.mp hl
    have h:=bad l lj (fun le=>lf (by rw [fx]; exact mInt.mpr ⟨(mInt.mp lj).1,le⟩))
    omega
  have sub:J.biUnion id⊆F.biUnion id∪(J \ F).biUnion (fun l=>l \ F.biUnion id) := by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mBi.mp hp
    by_cases h:p∈F.biUnion id
    · exact inUnL _ h
    have lf:l∉F:=fun v=>h (mBi.mpr ⟨l,v,pl⟩)
    exact inUnR _ (mBi.mpr ⟨l,mDiff.mpr ⟨lj,lf⟩,mDiff.mpr ⟨pl,h⟩⟩)
  have cost:=(cLe sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ub (cBi.trans (sumLe bound))))
  rw [sumK,smul_eq_mul,cDiff fj,nf] at cost
  change 34≤(J.biUnion id).card+(7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m cost ge hi
  interval_cases k <;> norm_num at m cost <;> omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A t:Finset Point} {x:Point} {B E:Finset (Finset Point)}

theorem four_loc (cov:IsCover A x B) (te:t∈E) (tl:IsLine A t)
    (sz:t.card=6) (eq:B∩E=E.erase t) (ne:E.card=5) :
    2≤(t∩doubles E).card∧((t∩doubles E).card=2→x∈t) := by
  have tb:t∉B := by
    intro h
    have tm:t∈B∩E:=mInt.mpr ⟨h,te⟩
    rw [eq] at tm
    exact notMem_erase _ _ tm
  have sub:(t \ doubles E).erase x⊆(B \ E).biUnion (fun l=>l∩t) := by
    intro p hp
    obtain ⟨px,pn⟩:=mDel.mp hp
    obtain ⟨pt,pd⟩:=mDiff.mp pn
    have pu:p∈B.biUnion id := by
      rw [cov.2.2]
      exact mDel.mpr ⟨px,tl.sub pt⟩
    obtain ⟨l,lb,pl⟩:=mBi.mp pu
    have le:l∉E:=fun h=>pd ((doubles_mem te pt).mpr
      ⟨l,h,fun e=>tb (e ▸ lb),pl⟩)
    exact mBi.mpr ⟨l,mDiff.mpr ⟨lb,le⟩,mInt.mpr ⟨pl,pt⟩⟩
  have row (l) (hl:l∈B \ E):(l∩t).card≤1 := by
    obtain ⟨lb,le⟩:=mDiff.mp hl
    exact (cov.2.1 l lb).overlap tl (fun e=>le (e.symm ▸ te))
  have b:=(cLe sub).trans (cBi.trans (sumLe row))
  rw [sumK,smul_eq_mul,mul_one] at b
  have k:=cSplit B E
  rw [cov.1,eq,cDel te,ne] at k
  have n:=cSplit t (doubles E)
  by_cases hx:x∈t \ doubles E
  · rw [cDel hx] at b
    exact ⟨by omega,fun _=>(mDiff.mp hx).1⟩
  rw [erase_eq_of_notMem hx] at b
  exact ⟨by omega,fun h=>by omega⟩

theorem four_size (te:t∈E) (nu:(E.biUnion id).card=27) (sz:t.card=6) :
    ((E.erase t).biUnion id).card=21+(t∩doubles E).card := by
  have hits:t∩(E.erase t).biUnion id=t∩doubles E := by
    ext p
    constructor
    · intro hp
      obtain ⟨pt,pu⟩:=mInt.mp hp
      obtain ⟨r,re,pr⟩:=mBi.mp pu
      obtain ⟨rt,hr⟩:=mDel.mp re
      exact mInt.mpr ⟨pt,(doubles_mem te pt).mpr ⟨r,hr,rt,pr⟩⟩
    intro hp
    obtain ⟨pt,pd⟩:=mInt.mp hp
    obtain ⟨r,re,rt,pr⟩:=(doubles_mem te pt).mp pd
    exact mInt.mpr ⟨pt,mBi.mpr ⟨r,mDel.mpr ⟨rt,re⟩,pr⟩⟩
  have both:t∪(E.erase t).biUnion id=E.biUnion id := by
    calc
      _=(insert t (E.erase t)).biUnion id := by rw [biUnion_insert,id_eq]
      _=_ := by rw [insert_erase te]
  have m:=cUnI t ((E.erase t).biUnion id)
  rw [hits,both,nu,sz] at m
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {Z:Finset Point} {C E:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem collect_doubles :
    (∑ t∈E,(t∩doubles E).card)+2*(E.biUnion id).card ≤
      2*∑ t∈E,t.card := by
  let U:=E.biUnion id
  have mass:(∑ p∈U,(E.filter fun l=>p∈l).card)=∑ t∈E,t.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t te
    have sub:t⊆U:=fun p hp=>mBi.mpr ⟨t,te,hp⟩
    rw [← card_filter,filInt,inter_eq_right.mpr sub]
  have bad:(∑ p∈doubles E,(E.filter fun l=>p∈l).card) =
      ∑t∈E,(t∩doubles E).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← card_filter,filInt,inter_comm]
  have row (p) (hp:p∈U) :
      (if p∈doubles E then (E.filter fun l=>p∈l).card else 0)+2 ≤
      2*(E.filter fun l=>p∈l).card := by
    obtain ⟨l,le,pl⟩:=mBi.mp hp
    have m:=card_pos.mpr (show (E.filter fun t=>p∈t).Nonempty from
      ⟨l,mFil.mpr ⟨le,pl⟩⟩)
    split
    · rename_i d
      have:=(mFil.mp d).2
      omega
    omega
  have b:=sumLe row
  have du:doubles E⊆U:=filSub _ _
  rw [sumAdd,← sum_filter,filInt,inter_eq_right.mpr du,
    bad,sumK,smul_eq_mul,mul_comm U.card,← mul_sum,mass] at b
  exact b
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_full_clean (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (clean:∀x∈Z,∀l∈S x∩C,l.card=7→holes E l=0)
    {y:Point} (xz:x∈Z) (yz:y∈Z)
    (te:t∈E) (fx:S x∩E=E.erase t) (fy:E.erase t⊆S y):x=y := by
  by_contra xy
  let F:=E.erase t
  have fx':F=S x∩F:=(inter_eq_right.mpr (show F⊆S x by
    unfold F
    rw [← fx]
    exact intL)).symm
  have fy':F=S y∩F:=(inter_eq_right.mpr fy).symm
  have nf:F.card=4 := by unfold F; rw [cDel te,ne]
  have ub:(F.biUnion id).card≤24:=(card_biUnion_le_card_mul F id 6
    (fun l hl=>(sz l (mDel.mp hl).2).le)).trans (by rw [nf])
  obtain ⟨l,hl,lf,big⟩:=four_share gc (zx xz) (zx yz) xy (cov x xz) (cov y yz)
    fx' fy' nf ub
  obtain ⟨lx,ly⟩:=mInt.mp hl
  have le:l∉E:=fun e=>lf (by unfold F; rw [← fx]; exact mInt.mpr ⟨lx,e⟩)
  have lc:l∈C := by
    by_contra bad
    have k:=(cLe (show l \ F.biUnion id⊆l from sdiff_subset)).trans
      (short l ((cov x xz).2.1 l lx) bad le)
    omega
  have seven:l.card=7 := by
    by_contra bad
    exact xy (card_le_one.mp (unique l lc bad) x (mFil.mpr ⟨xz,lx⟩)
      y (mFil.mpr ⟨yz,ly⟩))
  have cost:=holes_ub sz (show F⊆E from erase_subset ..) l
  rw [nf,clean x xz l (mInt.mpr ⟨lx,lc⟩) seven] at cost
  have degree:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
  have size:=four_size te nu (sz t te)
  change (F.biUnion id).card=_ at size
  have d:=cSplit (F.biUnion id) l
  rw [inter_comm] at d
  have d':=cSplit l (F.biUnion id)
  omega

theorem union_few_clean (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (clean:∀x∈Z,∀l∈S x∩C,l.card=7→holes E l=0)
    (lim:(Z.filter fun x=>E⊆S x).card≤1) :
    (Z.filter fun x=>4≤(S x∩E).card).card≤3 := by
  let H:=Z.filter fun x=>4≤(S x∩E).card
  let J:=fun t=>Z.filter fun x=>S x∩E=E.erase t
  have group (x) (hx:x∈H) (n:¬ E⊆S x):∃t∈E,x∈J t := by
    obtain ⟨xz,high⟩:=mFil.mp hx
    obtain ⟨t,te,ts⟩:=not_subset.mp n
    refine ⟨t,te,mFil.mpr ⟨xz,?_⟩⟩
    apply subEq
    · intro r hr
      obtain ⟨rs,re⟩:=mInt.mp hr
      exact mDel.mpr ⟨fun e=>ts (e ▸ rs),re⟩
    rw [cDel te,ne]
    exact high
  have uniq:=fun {x y t} (xz:x∈Z) (yz:y∈Z) (te:t∈E) =>
    union_full_clean gc ne el sz nu short zx cov unique clean xz yz te
  by_cases yes:∃y∈Z,E⊆S y
  · obtain ⟨y,yz,hu⟩:=yes
    have sub:H⊆Z.filter fun x=>E⊆S x := by
      intro x hx
      have xz:=(mFil.mp hx).1
      refine mFil.mpr ⟨xz,?_⟩
      by_contra bad
      obtain ⟨t,te,xt⟩:=group x hx bad
      have xy:=uniq xz yz te (mFil.mp xt).2 ((erase_subset ..).trans hu)
      exact bad (xy.symm ▸ hu)
    exact (cLe sub).trans (lim.trans (by decide))
  have sub:H⊆E.biUnion J:=fun x hx=>mBi.mpr
    (group x hx (fun h=>yes ⟨x,(mFil.mp hx).1,h⟩))
  have per (t) (te:t∈E):2*(J t).card≤(t∩doubles E).card := by
    have one:(J t).card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xz,fx⟩:=mFil.mp hx
      obtain ⟨yz,fy⟩:=mFil.mp hy
      exact uniq xz yz te fx (by rw [← fy]; exact intL)
    by_cases some:0<(J t).card
    · obtain ⟨x,hx⟩:=card_pos.mp some
      obtain ⟨xz,fx⟩:=mFil.mp hx
      have deg:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
      omega
    omega
  have h:=collect_doubles (E:=E)
  rw [nu,sum_congr rfl sz,sumK,smul_eq_mul,ne] at h
  have k:=sumLe per
  rw [← mul_sum] at k
  have z:=(cLe sub).trans cBi
  change H.card≤3
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_cross_grid (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (size:((B∩E).biUnion id).card≤11)
    (nu:(E.biUnion id).card=27) (mid:(B∩E).card=2) :
    let U:=E.biUnion id
    let W:=(U \ (B∩E).biUnion id).erase x
    x∈U∧W⊆(E \ B).biUnion id ∧
      ∀t∈E \ B,(t∩W).card=7 - (B∩E).card ∧
        t∩(B \ E).biUnion id=t∩W ∧
        ∀l∈E \ B,t≠l→Disjoint (t∩W) (l∩W) := by
  intro U W
  let u:=(B∩E).card
  let Y:=(B∩E).biUnion id
  have ub:(B \ E).card=7 - u := by
    have h:=cSplit B E
    rw [cov.1] at h
    unfold u
    omega
  have ue:(E \ B).card=5 - u := by
    have h:=cSplit E B
    rw [ne,inter_comm] at h
    unfold u
    omega
  have included:Y⊆U := by
    intro p hp
    obtain ⟨t,ht,pt⟩:=mBi.mp hp
    exact mBi.mpr ⟨t,(mInt.mp ht).2,pt⟩
  change Y.card≤11 at size
  have wd:W⊆(E \ B).biUnion id := by
    intro p hp
    obtain ⟨pu,py⟩:=mDiff.mp (mDel.mp hp).2
    obtain ⟨t,te,pt⟩:=mBi.mp pu
    have tb:t∉B:=fun h=>py (mBi.mpr ⟨t,mInt.mpr ⟨h,te⟩,pt⟩)
    exact mBi.mpr ⟨t,mDiff.mpr ⟨te,tb⟩,pt⟩
  have wk:W⊆(B \ E).biUnion id := by
    intro p hp
    obtain ⟨px,pp⟩:=mDel.mp hp
    obtain ⟨pu,py⟩:=mDiff.mp pp
    have pa:p∈A:=(show U⊆A from biUnion_subset.mpr fun l hl=>(el l hl).sub) pu
    have pb:p∈B.biUnion id := by rw [cov.2.2]; exact mDel.mpr ⟨px,pa⟩
    obtain ⟨t,tb,pt⟩:=mBi.mp pb
    have te:t∉E:=fun h=>py (mBi.mpr ⟨t,mInt.mpr ⟨tb,h⟩,pt⟩)
    exact mBi.mpr ⟨t,mDiff.mpr ⟨tb,te⟩,pt⟩
  have bound (t) (ht:t∈E \ B) :
      (t∩(B \ E).biUnion id).card≤7 - u := by
    have hit (l) (hl:l∈B \ E):(t∩l).card≤1 :=
      (el t (mDiff.mp ht).1).overlap (cov.2.1 l (mDiff.mp hl).1)
        fun e=>(mDiff.mp ht).2 (e.symm ▸ (mDiff.mp hl).1)
    have sub:t∩(B \ E).biUnion id⊆(B \ E).biUnion fun l=>t∩l := by
      intro p hp
      obtain ⟨pt,pp⟩:=mInt.mp hp
      obtain ⟨l,hl,pl⟩:=mBi.mp pp
      exact mBi.mpr ⟨l,hl,mInt.mpr ⟨pt,pl⟩⟩
    have h:=((cLe sub).trans cBi).trans (sumLe hit)
    rw [sumK,smul_eq_mul,mul_one,ub] at h
    exact h
  have bound' (t) (ht:t∈E \ B):(t∩W).card≤7 - u :=
    (cLe (inter_subset_inter Subset.rfl wk)).trans (bound t ht)
  have upper:W.card≤(E \ B).card*(7 - u) := by
    have sub:W⊆(E \ B).biUnion fun l=>l∩W := by
      intro p hp
      obtain ⟨l,hl,pl⟩:=mBi.mp (wd hp)
      exact mBi.mpr ⟨l,hl,mInt.mpr ⟨pl,hp⟩⟩
    have h:=((cLe sub).trans cBi).trans (sumLe bound')
    rw [sumK,smul_eq_mul] at h
    exact h
  have num:(E \ B).card*(7 - u)=15 := by
    rw [ue]
    unfold u; rw [mid]
  have rem:(U \ Y).card=27 - Y.card:=(cDiff included).trans (by rw [show U.card=27 from nu])
  have xn:x∈U := by
    by_contra bad
    have eq:W=U \ Y:=erase_eq_of_notMem (fun h=>bad (mDiff.mp h).1)
    rw [eq] at upper
    omega
  have wle:(U \ Y).card≤ W.card+1 := by
    have sub:U \ Y⊆insert x W := by
      intro p hp
      by_cases px:p=x
      · exact mem_insert.mpr (Or.inl px)
      exact mem_insert.mpr (Or.inr (mDel.mpr ⟨px,hp⟩))
    exact (cLe sub).trans (card_insert_le _ _)
  have m:(E \ B).card*(7 - u)≤ W.card := by omega
  refine ⟨xn,wd,?_⟩
  intro t ht
  obtain ⟨size,dis⟩:=repeat_uniform wd m bound' ht
  exact ⟨size,(subEq (inter_subset_inter Subset.rfl wk)
    ((bound t ht).trans size.ge)).symm,dis⟩

theorem union_cross_unique (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (mid:(B∩E).card=2)
    (size:((B∩E).biUnion id).card≤11)
    {y:Point} (yu:y∈E.biUnion id) (cov':IsCover A y C) (sub:B∩E⊆C) :
    y=x := by
  by_contra yx
  let W:=(E.biUnion id \ (B∩E).biUnion id).erase x
  obtain ⟨_,wd,grid⟩:=union_cross_grid cov ne el size nu mid
  have wa:W⊆A := by
    intro p hp
    exact (biUnion_subset.mpr (fun t ht=>(el t ht).sub) :
      E.biUnion id⊆A) (mDiff.mp (mDel.mp hp).2).1
  have yw:y∈W := by
    refine mDel.mpr ⟨yx,mDiff.mpr ⟨yu,?_⟩⟩
    intro h
    obtain ⟨t,ht,yt⟩:=mBi.mp h
    have z:y∈C.biUnion id:=mBi.mpr ⟨t,sub ht,yt⟩
    rw [cov'.2.2] at z
    exact notMem_erase _ _ z
  obtain ⟨t,ht,yt⟩:=mBi.mp (wd yw)
  have count:=cSplit E B
  rw [inter_comm,mid,ne] at count
  have ct:((E \ B).erase t).card=2 := by rw [cDel ht]; omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp ct
  obtain ⟨atn,ha⟩:=mDel.mp (show a∈(E \ B).erase t by rw [eq]; simp)
  obtain ⟨btn,hb⟩:=mDel.mp (show b∈(E \ B).erase t by rw [eq]; simp)
  have ln (l) (hl:l∈E \ B):=el l (mDiff.mp hl).1
  have n (l) (hl:l∈E \ B):(l∩W).card=5 := by
    have h:=(grid l hl).1
    rw [mid] at h
    exact h
  obtain ⟨F,_,deg,z⟩:=rect_product (A:=A) (F:=B \ E)
    (fun l hl=>cov.2.1 l (mDiff.mp hl).1)
  have count':=cSplit B E
  rw [cov.1,mid] at count'
  have zw (p) (pw:p∈W):valAt p F=0 := by
    obtain ⟨l,hl,pl⟩:=mBi.mp (wd pw)
    exact (z p (wa pw)).mpr (mInt.mp (show p∈l∩(B \ E).biUnion id by
      rw [(grid l hl).2.1]
      exact mInt.mpr ⟨pl,pw⟩)).2
  have other (p) (pa:p∈a) (pw:p∉W):valAt p F≠0 := by
    intro h
    have ph:p∈a∩(B \ E).biUnion id :=
      mInt.mpr ⟨pa,(z p ((ln a ha).sub pa)).mp h⟩
    rw [(grid a ha).2.1] at ph
    exact pw (mInt.mp ph).2
  apply repeat_grid_block (ln a ha) (ln b hb) (ln t ht) (sz a (mDiff.mp ha).1)
    (n a ha) (n b hb) (n t ht) ((grid a ha).2.2 b hb ab) ((grid a ha).2.2 t ht atn)
    ((grid b hb).2.2 t ht btn) (mInt.mpr ⟨yt,yw⟩) F (by omega) zw other
  obtain ⟨G,_,dg,gz⟩:=rect_product (A:=A) (F:=C \ (B∩E))
    (fun l hl=>cov'.2.1 l (mDiff.mp hl).1)
  rw [cDiff sub,cov'.1,mid] at dg
  refine ⟨G,dg,?_,?_⟩
  · intro h
    obtain ⟨l,hl,yl⟩:=mBi.mp ((gz y (wa yw)).mp h)
    have g:y∈C.biUnion id:=mBi.mpr ⟨l,(mDiff.mp hl).1,yl⟩
    rw [cov'.2.2] at g
    exact notMem_erase _ _ g
  intro p pw py
  have pp:p∈C.biUnion id := by rw [cov'.2.2]; exact mDel.mpr ⟨py,wa pw⟩
  obtain ⟨l,hl,pl⟩:=mBi.mp pp
  have out:l∉B∩E:=fun h =>
    (mDiff.mp (mDel.mp pw).2).2 (mBi.mpr ⟨l,h,pl⟩)
  exact (gz p (wa pw)).mpr (mBi.mpr ⟨l,mDiff.mpr ⟨hl,out⟩,pl⟩)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_doubles_size (ne:E.card=5) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (cap:∀p∈E.biUnion id,(E.filter fun l=>p∈l).card≤2) :
    (doubles E).card=3 := by
  let U:=E.biUnion id
  have cnt (p) (hp:p∈U):(E.filter fun l=>p∈l).card =
      1+(if 2≤(E.filter fun l=>p∈l).card then 1 else 0) := by
    obtain ⟨t,te,pt⟩:=mBi.mp hp
    have low:=card_pos.mpr (show (E.filter fun l=>p∈l).Nonempty from
      ⟨t,mFil.mpr ⟨te,pt⟩⟩)
    have hi:=cap p hp
    split <;> omega
  have tot:(∑ p∈U,(E.filter fun l=>p∈l).card)=30 := by
    simp_rw [card_filter]
    rw [sum_comm]
    have row (t) (te:t∈E):(∑ p∈U,if p∈t then 1 else 0)=6 := by
      have sub:t⊆U:=fun p hp=>mBi.mpr ⟨t,te,hp⟩
      rw [← card_filter,filInt,inter_eq_right.mpr sub,sz t te]
    rw [sum_congr rfl row,sumK,smul_eq_mul,ne]
  rw [sum_congr rfl cnt,sumAdd,sumK,smul_eq_mul,mul_one,← card_filter] at tot
  change U.card+(doubles E).card=30 at tot
  change U.card=27 at nu
  omega
noncomputable def union_crosses (Z:Finset Point) (S:Point→Finset (Finset Point))
    (E:Finset (Finset Point)) :=
  Z.filter fun x=>(S x∩E).card=2∧((S x∩E).biUnion id).card≤11

theorem union_cross_bound (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (cov:∀x∈Z,IsCover A x (S x))
    (cap:∀p∈E.biUnion id,(E.filter fun l=>p∈l).card≤2) :
    (union_crosses Z S E).card≤3 := by
  let J:=union_crosses Z S E
  have witness (x) (hx:x∈J):∃p∈doubles E,S x∩E=E.filter fun l=>p∈l := by
    obtain ⟨_,two,lt⟩:=mFil.mp hx
    obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp two
    have ae:a∈E:=(mInt.mp (show a∈S x∩E by rw [eq]; simp)).2
    have be:b∈E:=(mInt.mp (show b∈S x∩E by rw [eq]; simp)).2
    rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at lt
    have w:=cUnI a b
    rw [sz a ae,sz b be] at w
    obtain ⟨p,hp⟩:=card_pos.mp (show 0<(a∩b).card by omega)
    obtain ⟨pa,pb⟩:=mInt.mp hp
    have pd:=(doubles_mem ae pa).mpr ⟨b,be,ab.symm,pb⟩
    refine ⟨p,pd,subEq ?_ ((cap p (mFil.mp pd).1).trans two.ge)⟩
    rw [eq]
    exact insert_subset (mFil.mpr ⟨ae,pa⟩) (singSub.mpr (mFil.mpr ⟨be,pb⟩))
  choose! f good same using witness
  have inj:Set.InjOn f (J:Set Point) := by
    intro x hx y hy e
    obtain ⟨xz,x2,xs⟩:=mFil.mp (show x∈J from hx)
    obtain ⟨yz,y2,ys⟩:=mFil.mp (show y∈J from hy)
    have yu:=(union_cross_grid (cov y yz) ne el ys nu y2).1
    have eq:S x∩E=S y∩E := by rw [same x hx,same y hy,e]
    exact (union_cross_unique (cov x xz) ne el sz nu x2 xs yu (cov y yz)
      (by rw [eq]; exact intL)).symm
  have sub:J.image f⊆doubles E:=image_subset_iff.mpr good
  change J.card≤3
  rw [← card_image_of_injOn inj]
  exact (cLe sub).trans (union_doubles_size ne sz nu cap).le
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_few_if_cross (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (clean:∀x∈Z,∀l∈S x∩C,l.card=7→holes E l=0)
    (some:(union_crosses Z S E).Nonempty)
    (lim:(Z.filter fun x=>E⊆S x).card≤1) :
    (Z.filter fun x=>4≤(S x∩E).card).card≤2 := by
  let H:=Z.filter fun x=>4≤(S x∩E).card
  let J:=fun t=>Z.filter fun x=>S x∩E=E.erase t
  have group (x) (hx:x∈H) (n:¬ E⊆S x):∃t∈E,x∈J t := by
    obtain ⟨xz,high⟩:=mFil.mp hx
    obtain ⟨t,te,ts⟩:=not_subset.mp n
    refine ⟨t,te,mFil.mpr ⟨xz,?_⟩⟩
    apply subEq
    · intro r hr
      obtain ⟨rs,re⟩:=mInt.mp hr
      exact mDel.mpr ⟨fun e=>ts (e ▸ rs),re⟩
    rw [cDel te,ne]
    exact high
  have uniq:=fun {x y t} (xz:x∈Z) (yz:y∈Z) (te:t∈E) =>
    union_full_clean gc ne el sz nu short zx cov unique clean xz yz te
  by_cases yes:∃y∈Z,E⊆S y
  · obtain ⟨y,yz,hu⟩:=yes
    have sub:H⊆Z.filter fun x=>E⊆S x := by
      intro x hx
      have xz:=(mFil.mp hx).1
      refine mFil.mpr ⟨xz,?_⟩
      by_contra bad
      obtain ⟨t,te,xt⟩:=group x hx bad
      have xy:=uniq xz yz te (mFil.mp xt).2 ((erase_subset ..).trans hu)
      exact bad (xy.symm ▸ hu)
    exact (cLe sub).trans (lim.trans (by decide))
  have sub:H⊆E.biUnion J:=fun x hx=>mBi.mpr
    (group x hx (fun h=>yes ⟨x,(mFil.mp hx).1,h⟩))
  obtain ⟨x,hx⟩:=some
  obtain ⟨xz,x2,xs⟩:=mFil.mp hx
  have extra (t) (te:t∈E) (tb:t∉S x) :
      2*(J t).card+1≤(t∩doubles E).card∨(J t).card=0 := by
    by_cases zero:(J t).card=0
    · exact Or.inr zero
    obtain ⟨y,hy⟩:=card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨yz,fy⟩:=mFil.mp hy
    have one:(J t).card≤1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨az,fa⟩:=mFil.mp ha
      obtain ⟨bz,fb⟩:=mFil.mp hb
      exact uniq az bz te fa (by rw [← fb]; exact intL)
    obtain ⟨deg,loc⟩:=four_loc (cov y yz) te (el t te) (sz t te) fy ne
    left
    by_contra! bad
    have yu:y∈E.biUnion id:=mBi.mpr ⟨t,te,loc (by omega)⟩
    have sub':S x∩E⊆S y := by
      intro l hl
      have ly:l∈S y∩E := by
        rw [fy]
        exact mDel.mpr ⟨fun e=>tb (e ▸ (mInt.mp hl).1),(mInt.mp hl).2⟩
      exact (mInt.mp ly).1
    have yx:=union_cross_unique (cov x xz) ne el sz nu x2 xs yu (cov y yz) sub'
    subst y
    rw [fy,cDel te,ne] at x2
    omega
  have per (t) (te:t∈E):2*(J t).card≤(t∩doubles E).card := by
    have one:(J t).card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xz,fx⟩:=mFil.mp hx
      obtain ⟨yz,fy⟩:=mFil.mp hy
      exact uniq xz yz te fx (by rw [← fy]; exact intL)
    by_cases some:0<(J t).card
    · obtain ⟨x,hx⟩:=card_pos.mp some
      obtain ⟨xz,fx⟩:=mFil.mp hx
      have deg:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
      omega
    omega
  have h:=collect_doubles (E:=E)
  rw [nu,sum_congr rfl sz,sumK,smul_eq_mul,ne] at h
  have k:=sumLe per
  rw [← mul_sum] at k
  have z:=(cLe sub).trans cBi
  change H.card≤2
  by_cases off:∃t∈E,t∉S x∧(J t).Nonempty
  · obtain ⟨t,te,tb,m⟩:=off
    have strict:=(extra t te tb).resolve_right (card_ne_zero.mpr m)
    have less:=sum_lt_sum per ⟨t,te,strict⟩
    rw [← mul_sum] at less
    omega
  have sub':H⊆(S x∩E).biUnion J := by
    intro y hy
    obtain ⟨t,te,m⟩:=mBi.mp (sub hy)
    have ts:t∈S x := by
      by_contra bad
      exact off ⟨t,te,bad,y,m⟩
    exact mBi.mpr ⟨t,mInt.mpr ⟨ts,te⟩,m⟩
  have one (t) (ht:t∈S x∩E):(J t).card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨az,fa⟩:=mFil.mp ha
    obtain ⟨bz,fb⟩:=mFil.mp hb
    exact uniq az bz (mInt.mp ht).2 fa (by rw [← fb]; exact intL)
  exact (cLe sub').trans ((card_biUnion_le_card_mul _ _ _ one).trans (by rw [x2]))
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_local_all (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (clean:∀l∈C,l.card=7→holes E l=0)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤3)
    (cheap:(∑ l∈B∩C,holes E l)<2) :
    3≤(B∩C).card∨(2≤(B∩C).card∧(B∩E).card=2 ∧
      ((B∩E).biUnion id).card≤11) := by
  let L:=C.filter (fun l=>l.card=7)
  let c:=(B∩C).card
  let s:=(B∩L).card
  let d:=∑ l∈B∩C,holes E l
  have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl (filSub ..)
  have sc:s≤ c:=cLe sub
  have dd:d≤1:=Nat.le_of_lt_succ cheap
  have sat (e:s=c):d=0 := by
    have eq:=subEq sub e.ge
    unfold d
    rw [← eq]
    exact sum_eq_zero (fun l hl=>clean l (mFil.mp (mInt.mp hl).2).1
      (mFil.mp (mInt.mp hl).2).2)
  have bound:=union_cost gc cap ne el sz nu out short xa cov small
  have low:3≤ c+s+d:=bound.1
  by_cases big:3≤ c
  · exact Or.inl big
  have two:c=2 := by
    by_cases e:s=c
    · have:=sat e
      omega
    omega
  have w:s+d≤2 := by
    by_cases e:s=c
    · have:=sat e
      omega
    omega
  have middle:2≤(B∩E).card := by
    by_contra! bad
    by_cases zero:(B∩E).card=0
    · have full:(B.biUnion id).card≤∑ l∈B,l.card:=cBi
      rw [cov.2.2,cDel xa,gc.1] at full
      have weight:=repeat_weight cap sz short cov
      have le:(B∩(E \ C)).card≤(B∩E).card :=
        cLe (inter_subset_inter Subset.rfl sdiff_subset)
      change _≤28+3*c+_ at weight
      omega
    have one:(B∩E).card=1 := by omega
    have hi:((B∩E).biUnion id).card=6 := by
      obtain ⟨t,eq⟩:=card_eq_one.mp one
      have te:t∈E:=(mInt.mp (show t∈B∩E by rw [eq]; simp)).2
      rw [eq,singleton_biUnion,id_eq,sz t te]
    have k:=holes_cost gc cap sz out short xa cov (k:=1) (by omega)
    have b:=cSplit B E
    rw [cov.1] at b
    change 35+1*c≤_+_+2*c+s+d at k
    omega
  have u:(B∩E).card=2 := by
    by_contra no
    have k:c+1≤ s+d:=(bound.2.1 (by omega)).1
    omega
  refine Or.inr ⟨two.ge,u,?_⟩
  by_contra! large
  have k:=holes_cost gc cap sz out short xa cov (k:=2) (by omega)
  have hi:((B∩E).biUnion id).card≤12 :=
    (card_biUnion_le_card_mul _ _ 6 (fun t ht=>(sz t (mInt.mp ht).2).le)).trans (by rw [u])
  have b:=cSplit B E
  rw [cov.1] at b
  change 35+2*c≤_+_+2*c+s+d at k
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

-- If every seven meets every exterior six, the twelve covers require at least 25 carrier factors.
theorem union_charge (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (mult:∀p∈E.biUnion id,(E.filter fun l=>p∈l).card≤2)
    (clean:∀l∈C,l.card=7→holes E l=0)
    :
    25≤(∑ x∈Z,(S x∩C).card) := by
  let J:=union_crosses Z S E
  let H:=Z.filter fun x=>4≤(S x∩E).card
  let D:=Z.filter fun x=>2≤∑ l∈S x∩C,holes E l
  have paid:D.card≤1 := by
    have used:=fun l (lc:l∈C) (p:0<holes E l) =>
      unique l lc (fun seven=>Nat.ne_of_gt p (clean l lc seven))
    have hi:=holes_sum pairs used
    have per (x) (hx:x∈D):2≤∑ l∈S x∩C,holes E l:=(mFil.mp hx).2
    have h:=(sumLe per).trans (sum_le_sum_of_subset (show D⊆Z from filSub ..))
    rw [sumK,smul_eq_mul] at h
    omega
  have budget:J.card+3*H.card≤9 := by
    have bound:J.card≤3:=union_cross_bound ne el sz nu cov mult
    have cl:=fun x (hx:x∈Z) l (hl:l∈S x∩C)=>clean l (mInt.mp hl).2
    by_cases some:J.Nonempty
    · have ub:H.card≤2:=union_few_if_cross gc ne el sz nu short zx cov unique cl some lim
      omega
    have ub:H.card≤3:=union_few_clean gc ne el sz nu short zx cov unique cl lim
    rw [not_nonempty_iff_eq_empty.mp some,card_empty]
    omega
  have per (x) (hx:x∈Z) :
      3≤(S x∩C).card +
      (if x∈J then 1 else 0)+3*(if x∈H then 1 else 0) +
      2*(if x∈D then 1 else 0) := by
    by_cases large:4≤(S x∩E).card
    · rw [if_pos (show x∈H from mFil.mpr ⟨hx,large⟩)]
      omega
    by_cases high:2≤∑ l∈S x∩C,holes E l
    · rw [if_pos (show x∈D from mFil.mpr ⟨hx,high⟩)]
      have full:((S x).biUnion id).card≤∑ l∈S x,l.card:=cBi
      rw [(cov x hx).2.2,cDel (zx hx),gc.1] at full
      have w:=repeat_weight cap sz short (cov x hx)
      have le:(S x∩(E \ C)).card≤(S x∩E).card :=
        cLe (inter_subset_inter Subset.rfl sdiff_subset)
      omega
    rcases union_local_all gc cap ne el sz nu out short clean (zx hx) (cov x hx)
      (by omega) (by omega) with h|⟨h,k,m⟩
    · omega
    rw [if_pos (show x∈J from mFil.mpr ⟨hx,k,m⟩)]
    omega
  have h:=sumLe per
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,sumK,
    smul_eq_mul,zs,mul_one] at h
  have ub (W:Finset Point):(Z∩W).card≤ W.card:=cLe intR
  have b:=ub D
  have c:=ub H
  have i:=ub J
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_missing_cap (al:IsLine A a) (seven:a.card=7)
    (cov:IsCover A x B) (an:a∉B)
    (J:Finset (Finset Point)) (hj:J=E.filter fun t=>¬ Disjoint a t) :
    (B∩E).card≤ J.card+1∧(x∉a→B∩E⊆J) ∧
    ((B∩E).card=2→(B∩J).Nonempty) := by
  let K:=(B∩E) \ J
  have miss (l) (hl:l∈K):Disjoint a l := by
    obtain ⟨le,ln⟩:=mDiff.mp hl
    by_contra bad
    exact ln (by rw [hj]; exact mFil.mpr ⟨(mInt.mp le).2,bad⟩)
  have bound (l) (hl:l∈B) :
      (l∩a).card+(if l∈K then 1 else 0)≤1 := by
    split
    · rename_i m
      rw [disjoint_iff_inter_eq_empty.mp (miss l m).symm,card_empty]
    · exact (cov.2.1 l hl).overlap al (fun e=>an (e ▸ hl))
  have total:=sumLe bound
  have sub:K⊆B:=sdiff_subset.trans intL
  rw [sumAdd,← sum_filter,filInt,inter_eq_right.mpr sub,
    sumK,sumK,smul_eq_mul,smul_eq_mul,cov.1] at total
  have low:=sparse_cover_lower cov al.sub
  have m:K.card≤1 := by omega
  have k:=cSplit (B∩E) J
  change K.card+_=_ at k
  have i:((B∩E)∩J).card≤ J.card:=cLe intR
  refine ⟨by omega,?_,?_⟩
  · intro xa l hl
    by_contra lj
    have top:=sparse_inter_erase al cov.2.1 an (mInt.mp hl).1
      (miss l (mDiff.mpr ⟨hl,lj⟩))
    have sa:a⊆A.erase x:=fun p hp=>mDel.mpr
      ⟨fun e=>xa (e ▸ hp),al.sub hp⟩
    rw [cov.2.2,cov.1,inter_eq_left.mpr sa] at top
    omega
  intro two
  exact (card_pos.mp (show 0<((B∩E)∩J).card by omega)).mono
    (inter_subset_inter intL Subset.rfl)

theorem union_three_cross (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (cov:∀x∈Z,IsCover A x (S x))
    (al:IsLine A a) (seven:a.card=7)
    (small:(a∩Z).card≤1)
    (J:Finset (Finset Point)) (hj:J=E.filter fun t=>¬ Disjoint a t)
    (tiny:J.card≤2) :
    ((union_crosses Z S E).filter fun x=>a∉S x).card≤1 := by
  let W:=(union_crosses Z S E).filter fun x=>a∉S x
  by_cases off:∃y∈W,y∉a
  · obtain ⟨y,yh,ya⟩:=off
    obtain ⟨ym,ay⟩:=mFil.mp yh
    obtain ⟨yz,y2,ys⟩:=mFil.mp ym
    have sub:=(union_missing_cap al seven (cov y yz) ay J hj).2.1 ya
    have eq:=subEq sub (tiny.trans y2.ge)
    rw [eq] at ys
    have one:W⊆{y} := by
      intro x xh
      obtain ⟨xm,ax⟩:=mFil.mp xh
      obtain ⟨xz,x2,xs⟩:=mFil.mp xm
      obtain ⟨xu,_,grid⟩:=union_cross_grid (cov x xz) ne el xs nu x2
      have c:=union_missing_cap al seven (cov x xz) ax J hj
      by_cases xa:x∉a
      · refine inSing.mpr (union_cross_unique (cov y yz) ne el sz nu y2
          (by rwa [eq]) xu (cov x xz) ?_)
        rw [eq,← subEq (c.2.1 xa) (tiny.trans x2.ge)]
        exact intL
      obtain ⟨r,hr⟩:=card_pos.mp (card_pos.mpr (c.2.2 x2))
      obtain ⟨rx,rj⟩:=mInt.mp hr
      obtain ⟨s,se,ps⟩:=mBi.mp xu
      have sj:s∈J := by
        rw [hj]
        exact mFil.mpr ⟨se,fun d=>djL.mp d (not_not.mp xa) ps⟩
      have sn:s∉S x := by
        intro h
        have m:x∈(S x).biUnion id:=mBi.mpr ⟨s,h,ps⟩
        rw [(cov x xz).2.2] at m
        exact notMem_erase _ _ m
      have rs:r≠s:=fun e=>sn (e ▸ rx)
      have js:J={r,s}:=(subEq
        (insert_subset rj (singSub.mpr sj)) (by rw [card_pair rs];exact tiny)).symm
      rw [js,biUnion_insert,singleton_biUnion,id_eq,id_eq] at ys
      have re:r∈E:=(mFil.mp (show r∈E.filter fun t=>¬ Disjoint a t by rwa [← hj])).1
      have m:=cUnI r s
      rw [sz r re,sz s se] at m
      have p:=(grid s (mDiff.mpr ⟨se,sn⟩)).1
      rw [x2] at p
      let V:=s∩(E.biUnion id \ (S x∩E).biUnion id).erase x
      have d:Disjoint r (insert x V) := by
        apply djL.mpr
        intro z zr zv
        have u:z∈(S x∩E).biUnion id:=mBi.mpr ⟨r,mInt.mpr ⟨rx,re⟩,zr⟩
        rcases mem_insert.mp zv with h|h
        · subst z
          have v:x∈(S x).biUnion id:=mBi.mpr ⟨r,rx,zr⟩
          rw [(cov x xz).2.2] at v
          exact notMem_erase _ _ v
        exact (mDiff.mp (mDel.mp (mInt.mp h).2).2).2 u
      have hi:=cLe (show r∪insert x V⊆r∪s from
        union_subset_union Subset.rfl (insert_subset ps intL))
      rw [cUnD d,card_insert_of_notMem
        (show x∉V from fun h=>(mDel.mp (mInt.mp h).2).1 rfl),sz r re] at hi
      change V.card=7-2 at p
      omega
    exact (cLe one).trans (card_singleton y).le
  refine (cLe ?_).trans small
  intro x hx
  exact mInt.mpr ⟨Classical.byContradiction fun bad=>off ⟨x,hx,bad⟩,
    (mFil.mp (mFil.mp hx).1).1⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem union_selected (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (clean:∀l∈B∩C,l.card=7→holes E l=0)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤3)
    (cheap:(∑ l∈B∩C,holes E l)<2) :
    3≤(B∩C).card∨(2≤(B∩C).card∧(B∩E).card=2 ∧
      ((B∩E).biUnion id).card≤11) := by
  let L:=C.filter (fun l=>l.card=7)
  let c:=(B∩C).card
  let s:=(B∩L).card
  let d:=∑ l∈B∩C,holes E l
  have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl (filSub ..)
  have sc:s≤ c:=cLe sub
  have dd:d≤1:=Nat.le_of_lt_succ cheap
  have sat (e:s=c):d=0 := by
    have eq:=subEq sub e.ge
    unfold d
    rw [← eq]
    exact sum_eq_zero (fun l hl=>clean l (sub hl)
      (mFil.mp (mInt.mp hl).2).2)
  have bound:=union_cost gc cap ne el sz nu out short xa cov small
  have low:3≤ c+s+d:=bound.1
  by_cases big:3≤ c
  · exact Or.inl big
  have two:c=2 := by
    by_cases e:s=c
    · have:=sat e
      omega
    omega
  have w:s+d≤2 := by
    by_cases e:s=c
    · have:=sat e
      omega
    omega
  have middle:2≤(B∩E).card := by
    by_contra! bad
    by_cases zero:(B∩E).card=0
    · have full:(B.biUnion id).card≤∑ l∈B,l.card:=cBi
      rw [cov.2.2,cDel xa,gc.1] at full
      have weight:=repeat_weight cap sz short cov
      have le:(B∩(E \ C)).card≤(B∩E).card :=
        cLe (inter_subset_inter Subset.rfl sdiff_subset)
      change _≤28+3*c+_ at weight
      omega
    have one:(B∩E).card=1 := by omega
    have hi:((B∩E).biUnion id).card=6 := by
      obtain ⟨t,eq⟩:=card_eq_one.mp one
      have te:t∈E:=(mInt.mp (show t∈B∩E by rw [eq]; simp)).2
      rw [eq,singleton_biUnion,id_eq,sz t te]
    have k:=holes_cost gc cap sz out short xa cov (k:=1) (by omega)
    have b:=cSplit B E
    rw [cov.1] at b
    change 35+1*c≤_+_+2*c+s+d at k
    omega
  have u:(B∩E).card=2 := by
    by_contra no
    have k:c+1≤ s+d:=(bound.2.1 (by omega)).1
    omega
  refine Or.inr ⟨two.ge,u,?_⟩
  by_contra! large
  have k:=holes_cost gc cap sz out short xa cov (k:=2) (by omega)
  have hi:((B∩E).biUnion id).card≤12 :=
    (card_biUnion_le_card_mul _ _ 6 (fun t ht=>(sz t (mInt.mp ht).2).le)).trans (by rw [u])
  have b:=cSplit B E
  rw [cov.1] at b
  change 35+2*c≤_+_+2*c+s+d at k
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

-- A seven-node carrier cannot miss three exterior sixes.
theorem union_holes_two (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (al:IsLine A a) (ac:a∈C) (seven:a.card=7)
    (small:(a∩Z).card≤1)
    (count:(Z.filter fun x=>a∈S x).card≤5)
    (total:(∑ x∈Z,(S x∩C).card)≤24) :
    holes E a≤2 := by
  by_contra! many
  let J:=E.filter fun t=>¬ Disjoint a t
  have tiny:J.card≤2 := by
    have k:=card_filter_add_card_filter_not (s:=E) (fun t=>Disjoint a t)
    change holes E a+J.card=E.card at k
    omega
  have cl (l) (lc:l∈C) (la:l≠a):holes E l=0 := by
    by_contra bad
    obtain ⟨t,ht⟩:=card_pos.mp (Nat.pos_of_ne_zero bad)
    have sub:{a} ×ˢ (E.filter fun r=>Disjoint a r) ⊆
        ((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).erase (l,t) := by
      rintro ⟨b,r⟩ h
      obtain ⟨ba,hr⟩:=mem_product.mp h
      have e:b=a:=inSing.mp ba
      subst b
      exact mDel.mpr ⟨fun eq=>la (congrArg Prod.fst eq).symm,
        mFil.mpr ⟨mem_product.mpr ⟨ac,(mFil.mp hr).1⟩,(mFil.mp hr).2⟩⟩
    have h:=cLe sub
    rw [card_product,card_singleton,one_mul,cDel (mFil.mpr
      ⟨mem_product.mpr ⟨lc,(mFil.mp ht).1⟩,(mFil.mp ht).2⟩)] at h
    unfold holes at many
    omega
  let W:=(union_crosses Z S E).filter fun x=>a∉S x
  have w:W.card≤1:=union_three_cross ne el sz nu cov al seven small J rfl tiny
  have per (x) (hx:x∈Z):3≤(S x∩C).card +
      2*(if a∈S x then 1 else 0)+(if x∈W then 1 else 0) := by
    by_cases ax:a∈S x
    · have pos:=card_pos.mpr (show (S x∩C).Nonempty from ⟨a,mInt.mpr ⟨ax,ac⟩⟩)
      rw [if_pos ax]
      omega
    have cost (l) (hl:l∈S x∩C):=cl l (mInt.mp hl).2
      (fun e=>ax (e ▸ (mInt.mp hl).1))
    have u:=(union_missing_cap al seven (cov x hx) ax J rfl).1
    have cheap:=sum_eq_zero cost
    rcases union_selected gc cap ne el sz nu out short (fun l hl _=>cost l hl)
      (zx hx) (cov x hx) (by omega) (by omega) with h|⟨h,k,m⟩
    · omega
    rw [if_pos (show x∈W from mFil.mpr ⟨mFil.mpr ⟨hx,k,m⟩,ax⟩)]
    omega
  have h:=sumLe per
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,sumK,
    smul_eq_mul,zs,mul_one] at h
  have b:(Z∩W).card≤ W.card:=cLe intR
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace FourGrid
variable {α:Type} [DecidableEq α]
def FullRow (Z:Finset α) (D:Finset (Finset α)):Prop :=
  ∃l∈D,(l∩Z).card=5
def Fork (Z:Finset α) (D:Finset (Finset α)):Prop :=
  ∃a∈D,∃b∈D,a≠b∧a.card=7∧b.card=7 ∧
    ∃p∈Z,p∈a∧p∈b

theorem fork_forbids {D:Finset (Finset α)} {Z c:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    (small:∀a∈D,a.card=7→(Z∩a).card≤1)
    (double:Fork Z D)
    (meet:∀a∈D,(c∩a).card≤1) (five:(c∩Z).card=5):False := by
  obtain ⟨a,ad,b,bd,ne,sa,sb,p,pz,pa,pb⟩:=double
  let J:Finset (Finset α):={a,b}
  have jd:J⊆D:=insert_subset ad (singSub.mpr bd)
  have two:J.card=2 := by simp [J,ne]
  have sm (l) (hl:l∈J):(Z∩l).card≤1 := by
    rcases mem_insert.mp hl with rfl|h
    · exact small _ ad sa
    obtain rfl:=inSing.mp h
    exact small _ bd sb
  have one:Z∩J.biUnion id⊆({p}:Finset α) := by
    intro x hx
    obtain ⟨xz,xj⟩:=mInt.mp hx
    obtain ⟨l,hl,xl⟩:=mBi.mp xj
    have pl:p∈l := by
      rcases mem_insert.mp hl with rfl|h
      · exact pa
      exact (inSing.mp h).symm ▸ pb
    exact inSing.mpr (card_le_one.mp (sm l hl) x (mInt.mpr ⟨xz,xl⟩)
      p (mInt.mpr ⟨pz,pl⟩))
  have lo:=(forced size cover jd sm).2 c meet
  have hi:=cLe (show c∩(Z∩J.biUnion id)⊆{p} from intR.trans one)
  rw [card_singleton] at hi
  omega

theorem fork_charge {D E:Finset (Finset α)} {Z:Finset α}
    (zd:Z⊆D.biUnion id) (hd:Fork Z E) :
    1≤∑ x∈D.biUnion id,((E.filter fun l=>x∈l).card - 1) := by
  obtain ⟨a,ae,b,be,ne,_,_,p,pz,pa,pb⟩:=hd
  have two:1<(E.filter fun l=>p∈l).card:=one_lt_card.mpr
    ⟨a,mFil.mpr ⟨ae,pa⟩,b,mFil.mpr ⟨be,pb⟩,ne⟩
  exact le_trans (show 1≤(E.filter fun l=>p∈l).card - 1 by omega)
    (single_le_sum (f:=fun x=>(E.filter fun l=>x∈l).card - 1)
      (fun _ _=>Nat.zero_le _) (zd pz))

theorem no_sevens {D U:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (full:(D.biUnion id).card=30)
    (cover:Z⊆D.biUnion id) (zs:Z.card=12)
    (cap:∀l∈D,l.card≤6)
    (ud:U⊆D) (active:∀l∈U,(l∩Z).card=3) :
    U.card≤4 ∧
    (∀c:Finset α,(∀a∈D,(c∩a).card≤1)→(c∩Z).card=5→U.card≤3) := by
  have tot:(∑ l∈D,l.card)≤30 := by
    have s:=sumLe cap
    rw [sumK,smul_eq_mul,size] at s
    exact s
  have dis:(D:Set (Finset α)).PairwiseDisjoint id := by
    intro a ha b hb ne
    by_contra n
    have h:=charges (singSub.mpr ha) (by
      intro t ht
      obtain rfl:=inSing.mp ht
      exact ⟨b,hb,by simp [Ne.symm ne],n⟩)
    rw [card_singleton] at h
    omega
  have sum:(∑ l∈D,(l∩Z).card)=12 := by
    have eq:D.biUnion (fun l=>l∩Z)=Z := by
      ext x
      constructor
      · intro hx
        obtain ⟨l,_,h⟩:=mBi.mp hx
        exact (mInt.mp h).2
      intro hx
      obtain ⟨l,hl,xl⟩:=mBi.mp (cover hx)
      exact mBi.mpr ⟨l,hl,mInt.mpr ⟨xl,hx⟩⟩
    rw [← card_biUnion (show (D:Set (Finset α)).PairwiseDisjoint
      (fun l=>l∩Z) from fun a ha b hb ne =>
        (dis ha hb ne).mono intL intL),eq,zs]
  have val:(∑ l∈U,(l∩Z).card)=U.card*3 := by
    rw [sum_congr rfl active,sumK,smul_eq_mul]
  have le:=sum_le_sum_of_subset (f:=fun l=>(l∩Z).card) ud
  refine ⟨by omega,?_⟩
  intro c meet five
  have single (a) (ha:a∈D):1≤(a∩Z).card := by
    by_contra! bad
    have alt:c∩Z⊆(D.erase a).biUnion id := by
      intro p hp
      obtain ⟨_,pz⟩:=mInt.mp hp
      obtain ⟨l,hl,pl⟩:=mBi.mp (cover pz)
      have n:l≠a := by
        rintro rfl
        have pos:0<(l∩Z).card:=card_pos.mpr ⟨p,mInt.mpr ⟨pl,pz⟩⟩
        omega
      exact mBi.mpr ⟨l,mDel.mpr ⟨n,hl⟩,pl⟩
    have w:=bound_on_lines alt (by
      intro l hl
      exact (cLe (inter_subset_inter_right (show c∩Z⊆c from intL))).trans
        (meet _ (mDel.mp hl).2))
    rw [cDel ha,size,five] at w
    omega
  have rem:=sumLe (s:=D \ U) (fun l hl=>single l (mDiff.mp hl).1)
  rw [sumK,smul_eq_mul,mul_one,cDiff ud,size] at rem
  rw [← sum_sdiff ud,val] at sum
  omega
end FourGrid
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)} {D:Finset (Finset Point)}

theorem grid_cost_plus (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a→IsLine X b→IsLine X c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀y∈X \ D.biUnion id,D⊆S y)
    (small:∀l∈D,l.card=7→(l∩Z).card≤1)
    (sixZ:∀l∈D,l.card=6→(l∩Z).card≤3)
    (active:∀l∈D,l.card=6→∀x∈Z,l∈S x→(l∩Z).card=3)
    (zs:Z.card=12) (B:Prop) [Decidable B]
    (external:B→(D.filter fun l=>l.card=7).card=0 →
      ∃c:Finset Point,(∀a∈D,(c∩a).card≤1)∧(c∩Z).card=5)
    (per:(∑ l∈D,l.card)≤31) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2 →
    t+(if B∧k=0 then 1 else 0)≤4+k+(if k=2 then 1 else 0) +
      (if FullRow Z D then 1 else 0)+(if Fork Z D then 1 else 0) ∧
    (∑ l∈D.filter (fun l=>l.card=7),f l)+2*(∑ l∈D,l.card)≤5*k+60 ∧
    (∑ l∈D.filter (fun l=>l.card=7),f l)+(∑ l∈D,l.card) ≤
      4*k+(if FullRow Z D then 1 else 0)+30 := by
  intro k f t k2
  let e:=(∑ l∈D,l.card) - 30
  have ds:D.biUnion id⊆X := by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mBi.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card=6 := by
    rw [cDiff ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id) := by
    obtain ⟨s,sl,sc⟩:=cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl=>(lines l hl).le cap)
      (fun W wd=>low W (fun l hl=>lines l (wd hl)))
      (fun a ha b hb c hc=>flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu=>(lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):=thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card=7):(Z∩l).card≤1 := by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):=And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x) :=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):=(lines l hl).sub
  have qsmall:(if FullRow Z D then 1 else 0)≤1 := by split_ifs <;> omega
  have ne:e≤1 := by unfold e; omega
  have total:(∑ l∈D,l.card)≤(D.biUnion id).card+e := by
    rw [full]; unfold e; omega
  let U:=D.filter fun a=>a.card=6∧∃x∈Z,a∈S x
  let K:=D.filter fun b=>b.card=7
  have cost:(1≤ k→U.card≤1+e)∧(2≤ k→U.card≤ e) ∧
      (3≤ k→U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (cLe sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5→f l=0)∧(l.card=6→f l≤1) ∧
      (l.card=7→f l≤5) :=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K⊆D:=filSub _ _
  have ud:U⊆D:=filSub _ _
  have kc:K.card=k:=rfl
  have short (l) (hl:l∈D) :
      f l≤(if l∈U then 1 else 0)+(if l∈K then f l else 0) := by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:=(lines l hl).le cap
    have n:=min l hl
    have six:l.card≠7:=fun eq=>seven (mFil.mpr ⟨hl,eq⟩)
    by_cases five:l.card=5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card=6 := by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
      h (mFil.mpr ⟨hl,s,x,(mFil.mp hx).1,(mFil.mp hx).2⟩)))
  have totalUses:t≤ U.card+∑ l∈K,f l := by
    have s:=sumLe short
    rw [sumAdd,← sum_filter,filInt,inter_eq_right.mpr ud,
      sumK,smul_eq_mul,mul_one,← sum_filter,filInt,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l)≤ k*5 := by
    have s:=sumLe (s:=K) (g:=fun _=>5)
      (fun l hl=>(fs l (mFil.mp hl).1).2.2 (mFil.mp hl).2)
    rwa [sumK,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6+f l≤(users X S l).card := by
    have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l :=
      union_subset (fun y hy=>mFil.mpr ⟨(mDiff.mp hy).1,force y hy ld⟩)
        (fun y hy=>mFil.mpr ⟨zx (mFil.mp hy).1,(mFil.mp hy).2⟩)
    have n:=cLe sub
    rw [cUnD (djL.mpr
      (fun x hx hz=>(mDiff.mp hx).2 (zd (mFil.mp hz).1))),miss] at n
    exact n
  have row (l) (ld:l∈D) (seven:l.card=7) (many:4≤ f l) :
      ∃b∈D,b.card=5∧f l≤(b∩Z).card := by
    have ll:=usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩:=pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x=>l∈S x)⊆b∩Z := by
      intro x hx
      obtain ⟨xz,u⟩:=mFil.mp hx
      have xu:x∈users X S l:=mFil.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:=mBi.mp (zd xz)
      have same:c=b := by
        by_contra n
        exact (mDiff.mp xu).2 (mBi.mpr ⟨c,mDel.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mInt.mpr ⟨xc,xz⟩
    have sz:f l≤(b∩Z).card:=cLe incl
    have bd:=(mDel.mp hb).2
    have lo:=min b bd
    have no:b.card≠6:=fun h=>(show ¬ 4≤3 by decide)
      (many.trans (sz.trans (sixZ b bd h)))
    exact ⟨b,bd,by omega,sz⟩
  have top (l) (ld:l∈D) (seven:l.card=7) :
      f l≤4+(if FullRow Z D then 1 else 0) := by
    have hi:=(fs l ld).2.2 seven
    by_cases h:FullRow Z D
    · rw [if_pos h]; exact hi
    rw [if_neg h]
    by_contra! big
    obtain ⟨b,bd,five,n⟩:=row l ld seven (by omega)
    have:=cLe (show b∩Z⊆b from intL)
    exact h ⟨b,bd,by omega⟩
  by_cases zero:k=0
  · have upper (a) (ad:a∈D):a.card≤6 := by
      have hi:=(lines a ad).le cap
      by_contra! n
      have pos:0<K.card:=card_pos.mpr ⟨a,mFil.mpr ⟨ad,by omega⟩⟩
      omega
    have sm:=sumLe upper
    rw [sumK,smul_eq_mul,size] at sm
    have z:(∑ l∈D.filter (fun l=>l.card=7),f l)≤0 := by
      change (∑ l∈K,f l)≤0
      omega
    have use (l) (hl:l∈U):(l∩Z).card=3 := by
      obtain ⟨ld,six,x,xz,u⟩:=mFil.mp hl
      exact active l ld six x xz u
    obtain ⟨a,b⟩:=no_sevens size full zd zs upper ud use
    by_cases v:B
    · obtain ⟨c,hc,sc⟩:=external v zero
      have:=b c hc sc
      split_ifs <;> omega
    rw [if_neg (show ¬ (B∧k=0) from fun h=>v h.1)]
    omega
  rw [if_neg (show ¬ (B∧k=0) from fun h=>zero h.2),add_zero]
  by_cases one:k=1
  · obtain ⟨a,eq⟩:=card_eq_one.mp (kc.trans one)
    obtain ⟨ad,sa⟩:=mFil.mp (show a∈K by rw [eq];simp)
    have fa:=top a ad sa
    have u:=cost.1 one.ge
    have ka:(∑ l∈D.filter (fun l=>l.card=7),f l)=f a := by
      change (∑ l∈K,f l)=_
      rw [eq,sum_singleton]
    rw [ka]
    rw [eq,sum_singleton] at totalUses
    by_cases many:4≤ f a
    · obtain ⟨b,bd,five,_⟩:=row a ad sa many
      have ba:b≠a := by rintro rfl; omega
      have be:=mDel.mpr ⟨ba,bd⟩
      have rest (l) (hl:l∈(D.erase a).erase b):l.card≤6 := by
        obtain ⟨la,ld⟩:=mDel.mp (mDel.mp hl).2
        have c:=(lines l ld).le cap
        by_contra! high
        have lk:l∈K:=mFil.mpr ⟨ld,by omega⟩
        rw [eq] at lk
        exact la (inSing.mp lk)
      have sz:=sumLe rest
      rw [sumK,smul_eq_mul,cDel be,cDel ad,size] at sz
      have p:=add_sum_erase D (fun l=>l.card) ad
      have q:=add_sum_erase (D.erase a) (fun l=>l.card) be
      unfold e at *
      omega
    omega
  have two:k=2 := by omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:=mFil.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:=mFil.mp (show b∈K by rw [eq];simp)
  have aa:=usersLower a ad
  have bb:=usersLower b bd
  have fa:=top a ad sa
  have fb:=top b bd sb'
  have oneSmall:f a≤3∨f b≤3 := by
    by_contra! n
    exact ab (pencil_unique gc cap cov low flat lines size miss force per bd sb' ad sa
      thinAll (by omega) (by omega))
  have u:=cost.2.1 two.ge
  have kab:(∑ l∈D.filter (fun l=>l.card=7),f l)=f a+f b := by
    change (∑ l∈K,f l)=_
    rw [eq,sum_insert (by simp [ab]),sum_singleton]
  rw [kab]
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  by_cases dj:Disjoint a b
  · have fa':f a≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb':f b≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    omega
  have fork:U.Nonempty→Fork Z D := by
    rintro ⟨l,hl⟩
    obtain ⟨ld,six,x,xz,used⟩:=mFil.mp hl
    have al:a≠l := by rintro rfl; omega
    have bl:b≠l := by rintro rfl; omega
    have sub:=six_alone (fun l hl=>(lines l hl).le cap) (thin x xz) ld used six
    have upper:(∑ l∈D,l.card)≤(D.biUnion id).card+1 := by omega
    have ap:=isolated upper ad bd ld ab al bl dj
    have bp:=isolated upper bd ad ld ab.symm bl al (fun h=>dj h.symm)
    have xa:=avoid_seven (sb a ad) sa (sc x xz).1 (sc x xz).2 used
      (fun l' hl'=>meet x xz a ad l' hl' (fun h=>sub a ad al (h.symm ▸ hl'))) ap.symm
    have xb:=avoid_seven (sb b bd) sb' (sc x xz).1 (sc x xz).2 used
      (fun l' hl'=>meet x xz b bd l' hl' (fun h=>sub b bd bl (h.symm ▸ hl'))) bp.symm
    exact ⟨a,ad,b,bd,ab,sa,sb',x,xz,xa,xb⟩
  rw [if_pos two]
  by_cases p:U.Nonempty
  · rw [if_pos (fork p)]
    omega
  have zz:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp p)
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace FourGrid

theorem card_indicator {α:Type} [DecidableEq α] {G A:Finset α} (sub:A⊆G) :
    (∑ i∈G,if i∈A then 1 else 0)=A.card := by
  rw [← sum_filter,filInt,inter_eq_right.mpr sub,sumK,smul_eq_mul,mul_one]

theorem global_budget {α:Type} [DecidableEq α] {G C R:Finset α} {k t:α→ℕ}
    (g:G.card=4) (few:(∑ D∈G,k D)≤5)
    (upper:∀D∈G,k D≤2) (cs:C⊆G) (rs:R⊆G) (rc:R.card≤1)
    (r2:∀D∈R,k D=2)
    (no:∀D∈R,∀E∈C,D=E)
    (one:∀D∈G,k D=2→(C.erase D).card≤1)
    (weight:∀D∈G,t D+(if C.Nonempty∧k D=0 then 1 else 0) ≤
      4+k D+(if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0)+(if D∈R then 1 else 0)) :
    (∑ D∈G,t D)≤24 := by
  let B:=G.filter fun D=>k D=2
  let A:=G.filter fun D=>C.Nonempty∧k D=0
  have f:=sumLe weight
  rw [sumAdd,sumAdd,sumAdd,sumAdd,sumAdd,
    card_indicator cs,card_indicator rs,sumK,smul_eq_mul,g,← sum_filter,← sum_filter,
    sumK,sumK,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D∈G,t D)+A.card≤4*4+(∑ D∈G,k D)+B.card+C.card+R.card at f
  have two:2*B.card≤∑ D∈G,k D := by
    have lo:(∑ _D∈B,2)≤∑ D∈B,k D :=
      sumLe fun _ hd=>(mFil.mp hd).2.ge
    rw [sumK,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filSub _ _))
  by_cases has:B.Nonempty
  · obtain ⟨d,hd⟩:=has
    have bound:C.card+R.card≤2 := by
      by_cases r:R.Nonempty
      · obtain ⟨x,hx⟩:=r
        have c:C.card≤1:=card_le_one.mpr (fun e he j hj =>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z:=not_nonempty_iff_eq_empty.mp r
      have e:=one d (mFil.mp hd).1 (mFil.mp hd).2
      have:=cLe (show C⊆insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mDel.mpr ⟨h,hy⟩)))
      have:=card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz:C.Nonempty
    · have step (D) (_:D∈G) :
          1+(if k D=2 then 1 else 0)≤ k D+(if C.Nonempty∧k D=0 then 1 else 0) := by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more:=sumLe step
      rw [sumAdd,sumAdd,sumK,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sumK,sumK,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4+B.card≤(∑ D∈G,k D)+A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z:=not_nonempty_iff_eq_empty.mp has
  have r:R=∅:=eq_empty_of_forall_notMem fun D hd =>
    has ⟨D,mFil.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small:(∑ D∈G,k D)≤ G.card := by
    have le (D) (hd:D∈G):k D≤1 := by
      have low:k D≠2:=fun e=>has ⟨D,mFil.mpr ⟨hd,e⟩⟩
      have:=upper D hd
      omega
    simpa using sumLe le
  have:=cLe cs
  omega
end FourGrid
end
section
namespace FourGrid

theorem at_most_three {α:Type} [DecidableEq α] {Z:Finset α}
    (zs:Z.card=12) {C:Finset (Finset (Finset α))} (four:C.card≤4)
    (own:∀D∈C,FullRow Z D)
    (meet:∀D∈C,∀E∈C,D≠E→∀a∈D,∀b∈E,(a∩b).card≤1) :
    C.card≤3 := by
  by_contra! bad
  obtain ⟨D,d⟩:=card_pos.mp (show 0<C.card by omega)
  have sz:(C.erase D).card=3 := by rw [cDel d];omega
  obtain ⟨A,B,E,ab,ae,be,eq⟩:=card_eq_three.mp sz
  obtain ⟨ad,ac⟩:=mDel.mp (show A∈C.erase D by rw [eq];simp)
  obtain ⟨bd,bc⟩:=mDel.mp (show B∈C.erase D by rw [eq];simp)
  obtain ⟨ed,ec⟩:=mDel.mp (show E∈C.erase D by rw [eq];simp)
  have pick (R) (hr:R∈C):∃s:Finset α,s⊆Z∧s.card=5∧∃l∈R,s⊆l := by
    obtain ⟨l,hl,h⟩:=own R hr
    exact ⟨l∩Z,intR,h,l,hl,intL⟩
  choose! c hc using pick
  have single (R) (hr:R∈C) (S) (hs:S∈C) (ne:R≠S):(c R∩c S).card≤1 := by
    obtain ⟨l,hl,a⟩:=(hc R hr).2.2
    obtain ⟨m,hm,b⟩:=(hc S hs).2.2
    exact (cLe (inter_subset_inter a b)).trans (meet R hr S hs ne l hl m hm)
  have top:=cLe (union_subset (hc D d).1
    (union_subset (hc E ec).1 (union_subset (hc A ac).1 (hc B bc).1)))
  have two:(c E∩(c A∪c B)).card≤2 := by
    rw [inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (single E ec A ac ae.symm) (single E ec B bc be.symm))
  have three:(c D∩(c E∪(c A∪c B))).card≤3 := by
    rw [inter_union_distrib_left,inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (single D d E ec ed.symm) ((card_union_le ..).trans
      (Nat.add_le_add (single D d A ac ad.symm) (single D d B bc bd.symm))))
  have sa:=(hc A ac).2.1
  have sb:=(hc B bc).2.1
  have se:=(hc E ec).2.1
  have sd:=(hc D d).2.1
  have:=single A ac B bc ab
  have:=cUnI (c A) (c B)
  have:=cUnI (c E) (c A∪c B)
  have:=cUnI (c D) (c E∪(c A∪c B))
  omega

theorem global_refined {α:Type} [DecidableEq α] {G C R:Finset α} {k t:α→ℕ}
    (g:G.card=4) (few:(∑ D∈G,k D)≤5)
    (upper:∀D∈G,k D≤2) (cs:C⊆G) (tiny:C.card≤3) (rs:R⊆G) (rc:R.card≤1)
    (r2:∀D∈R,k D=2)
    (no:∀D∈R,∀E∈C,D=E)
    (one:∀D∈G,k D=2→(C.erase D).card≤1)
    (weight:∀D∈G,t D+(if C.Nonempty∧k D=0 then 1 else 0) ≤
      4+k D+(if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0)+(if D∈R then 1 else 0)) :
    (∑ D∈G,t D)≤16+2*(∑ D∈G,k D) ∧
    2*(∑ D∈G,t D)≤34+3*(∑ D∈G,k D) ∧
    ((∑ D∈G,k D)=1→(∑ D∈G,t D)≤17) := by
  let B:=G.filter fun D=>k D=2
  let A:=G.filter fun D=>C.Nonempty∧k D=0
  have f:=sumLe weight
  rw [sumAdd,sumAdd,sumAdd,sumAdd,sumAdd,
    card_indicator cs,card_indicator rs,sumK,smul_eq_mul,g,← sum_filter,← sum_filter,
    sumK,sumK,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D∈G,t D)+A.card≤4*4+(∑ D∈G,k D)+B.card+C.card+R.card at f
  have two:2*B.card≤∑ D∈G,k D := by
    have lo:(∑ _D∈B,2)≤∑ D∈B,k D :=
      sumLe fun _ hd=>(mFil.mp hd).2.ge
    rw [sumK,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filSub _ _))
  have two_plus (h:B.Nonempty):2≤∑ D∈G,k D := by
    have pos:=card_pos.mpr h
    omega
  by_cases has:B.Nonempty
  · have large:=two_plus has
    obtain ⟨d,hd⟩:=has
    have bound:C.card+R.card≤2 := by
      by_cases r:R.Nonempty
      · obtain ⟨x,hx⟩:=r
        have c:C.card≤1:=card_le_one.mpr (fun e he j hj =>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z:=not_nonempty_iff_eq_empty.mp r
      have e:=one d (mFil.mp hd).1 (mFil.mp hd).2
      have:=cLe (show C⊆insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mDel.mpr ⟨h,hy⟩)))
      have:=card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz:C.Nonempty
    · have step (D) (_:D∈G) :
          1+(if k D=2 then 1 else 0)≤ k D+(if C.Nonempty∧k D=0 then 1 else 0) := by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more:=sumLe step
      rw [sumAdd,sumAdd,sumK,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sumK,sumK,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4+B.card≤(∑ D∈G,k D)+A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z:=not_nonempty_iff_eq_empty.mp has
  have r:R=∅:=eq_empty_of_forall_notMem fun D hd =>
    has ⟨D,mFil.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small:(∑ D∈G,k D)≤ G.card := by
    have le (D) (hd:D∈G):k D≤1 := by
      have low:k D≠2:=fun e=>has ⟨D,mFil.mpr ⟨hd,e⟩⟩
      have:=upper D hd
      omega
    simpa using sumLe le
  by_cases nz:C.Nonempty
  · have step (D) (_:D∈G):1≤ k D+(if C.Nonempty∧k D=0 then 1 else 0) := by
      simp only [nz,true_and]
      split_ifs <;> omega
    have more:=sumLe step
    rw [sumAdd,sumK,smul_eq_mul,mul_one,g,← sum_filter,sumK,
      smul_eq_mul,mul_one] at more
    change 4≤(∑ D∈G,k D)+A.card at more
    omega
  rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
  omega
end FourGrid
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid

-- Count carrier factors by family. The first bound below leaves at most 24 such factors.
theorem grid_pressure_plus (X:Finset Point) (gc:IsGC 7 X)
    (cap:∀l,IsLine X l→l.card≤7)
    (flat:∀a b c,IsLine X a→IsLine X b→IsLine X c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (G:Finset (Finset (Finset Point))) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (pair:∀R∈G,∀Q∈G,R≠Q →
      (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1)) +
      (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)
    (S:Point→Finset (Finset Point)) (cov:∀x∈X,IsCover X x (S x))
    (force:∀R∈G,∀y∈X \ R.biUnion id,R⊆S y)
    (per:∀R∈G,(∑ l∈R,l.card)≤31) :
    let Z:=X \ G.biUnion fun R=>X \ R.biUnion id
    let F:=G.biUnion id
    let L:=F.filter fun l=>l.card=7
    let T:=∑ x∈Z,(S x \ F).card
    let N:=∑ D∈G,∑ l∈D,l.card
    let U:=∑ x∈Z,(S x∩L).card
    Z.card=12 →
    (∀l,IsLine X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤ l.card) →
    L.card≤5→(∀D∈G,(L∩D).card≤2) →
    60≤ T∧68≤ T+2*L.card∧134≤2*T+3*L.card ∧
      (L.card=1→67≤ T)∧65≤ T+L.card ∧
    U+2*N≤5*L.card+240∧U+N≤4*L.card+123 := by
  intro Z F L T N U zs lim lm upper
  let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
  let k:=fun D:Finset (Finset Point)=>(D.filter fun l=>l.card=7).card
  let t:=fun D:Finset (Finset Point)=>∑ l∈D,f l
  let C:=G.filter (FullRow Z)
  let R:=G.filter (Fork Z)
  have zx:Z⊆X:=sdiff_subset
  have zd (D) (hd:D∈G):Z⊆D.biUnion id := by
    intro x hx
    by_contra no
    exact (mDiff.mp hx).2 (mBi.mpr ⟨D,hd,mDiff.mpr ⟨zx hx,no⟩⟩)
  have small (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=7):(l∩Z).card≤1 := by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q := by
      intro Q hq
      obtain ⟨ne,m⟩:=mDel.mp hq
      exact mFil.mpr ⟨m,fun h=>djL.mp (sep Q m D hd ne) h hl⟩
    have r:=cLe sub
    rw [cDel hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card+(G.filter fun R=>l∉R).card*2≤7 at b
    omega
  have capped:Capped X 7:=fun u hu=>cap _ ⟨u,hu,rfl⟩
  have sixZ (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=6):(l∩Z).card≤3 := by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q := by
      intro Q hq
      obtain ⟨ne,m⟩:=mDel.mp hq
      exact mFil.mpr ⟨m,fun h=>djL.mp (sep Q m D hd ne) h hl⟩
    have r:=cLe sub
    rw [cDel hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card+(G.filter fun R=>l∉R).card*1≤6 at b
    omega
  have active (D) (hd:D∈G) (l) (hl:l∈D) (six:l.card=6)
      (x) (hx:x∈Z) (used:l∈S x):(l∩Z).card=3 := by
    have dense (Q) (hq:Q∈G):DenseFamily X Q :=
      ⟨(fam Q hq).2.1,(fam Q hq).1,(fam Q hq).2.2⟩
    let M:=fun Q:Finset (Finset Point)=>X \ Q.biUnion id
    have each (Q) (hq:Q∈G.erase D):(l∩M Q).card≤1 := by
      obtain ⟨ne,qg⟩:=mDel.mp hq
      have pay:=(poly_full_row gc (dense D hd) (dense Q qg)
        (sep D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (zd D hd hx) (zd Q qg hx) (cov x (zx hx)) used).2
      change (l∩M Q).card+5=l.card at pay
      omega
    have sub:l \ Z⊆(G.erase D).biUnion fun Q=>l∩M Q := by
      intro y hy
      obtain ⟨yl,no⟩:=mDiff.mp hy
      have mx:y∈G.biUnion M := by
        by_contra n
        exact no (mDiff.mpr ⟨((fam D hd).1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩:=mBi.mp mx
      have ne:Q≠D := by
        rintro rfl
        exact (mDiff.mp yq).2 (mBi.mpr ⟨l,hl,yl⟩)
      exact mBi.mpr ⟨Q,mDel.mpr ⟨ne,qg⟩,mInt.mpr ⟨yl,yq⟩⟩
    have h:=(cLe sub).trans (cBi.trans (sumLe each))
    rw [sumK,smul_eq_mul,mul_one,cDel hd,g] at h
    have:=cSplit l Z
    have:=sixZ D hd l hl six
    omega
  have dis:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have kl:(∑ D∈G,k D)=L.card := by
    unfold L F
    rw [card_filter,sum_biUnion dis]
    exact sum_congr rfl fun D _=>card_filter ..
  have smallK (D) (hd:D∈G):k D≤2 := by
    have sub:D.filter (fun l=>l.card=7)⊆L∩D := by
      intro l h
      obtain ⟨hl,s⟩:=mFil.mp h
      exact mInt.mpr ⟨mFil.mpr ⟨mBi.mpr ⟨D,hd,hl⟩,s⟩,hl⟩
    exact (cLe sub).trans (upper D hd)
  have other (E) (he:E∈C) (D) (hd:D∈G) (ne:E≠D) :
      ∃c∈E,(∀a∈D,(c∩a).card≤1)∧(c∩Z).card=5 := by
    obtain ⟨eg,c,ce,five⟩:=mFil.mp he
    exact ⟨c,ce,fun a ad=>((fam E eg).1 c ce).overlap ((fam D hd).1 a ad)
      (fun e=>djL.mp (sep E eg D hd ne) ce (e.symm ▸ ad)),five⟩
  have no (D) (hd:D∈R) (E) (he:E∈C):D=E := by
    by_contra ne
    obtain ⟨dg,fork⟩:=mFil.mp hd
    obtain ⟨c,_,meet,five⟩:=other E he D dg (Ne.symm ne)
    exact fork_forbids (fam D dg).2.1 (zd D dg)
      (fun a ha sa=>by rw [inter_comm];exact small D dg a ha sa) fork meet five
  have unique:R.card≤1 := by
    apply card_le_one.mpr
    intro D hd E he
    obtain ⟨dg,fd⟩:=mFil.mp hd
    obtain ⟨eg,fe⟩:=mFil.mp he
    by_contra ne
    have p:=pair D dg E eg ne
    have:=fork_charge (zd D dg) fe
    have:=fork_charge (zd E eg) fd
    omega
  have r2 (D) (hd:D∈R):k D=2 := by
    obtain ⟨dg,a,ad,b,bd,ab,sa,sb,_⟩:=mFil.mp hd
    have two:1<k D:=one_lt_card.mpr
      ⟨a,mFil.mpr ⟨ad,sa⟩,b,mFil.mpr ⟨bd,sb⟩,ab⟩
    have:=smallK D dg
    omega
  have one (D) (hd:D∈G) (two:k D=2):(C.erase D).card≤1 := by
    apply card_le_one.mpr
    intro E he Q hq
    obtain ⟨ed,ec⟩:=mDel.mp he
    obtain ⟨qd,qc⟩:=mDel.mp hq
    obtain ⟨a,ae,ma,sa⟩:=other E ec D hd ed
    obtain ⟨b,bq,mb,sb⟩:=other Q qc D hd qd
    have eg:=(mFil.mp ec).1
    have qg:=(mFil.mp qc).1
    by_contra ne
    have ab:=((fam E eg).1 a ae).overlap ((fam Q qg).1 b bq)
      (fun e=>djL.mp (sep E eg Q qg ne) ae (e.symm ▸ bq))
    have h:=FourGrid.pair (fam D hd).2.1 (zd D hd)
      (filSub (fun l:Finset Point=>l.card=7) D)
      (fun l hl=>by rw [inter_comm];exact small D hd l (mFil.mp hl).1 (mFil.mp hl).2)
      ma mb ab
    change (a∩Z).card+(b∩Z).card+k D≤11 at h
    omega
  let u:=fun D:Finset (Finset Point) =>
    ∑l∈D.filter (fun l=>l.card=7),f l
  let n:=fun D:Finset (Finset Point)=>∑ l∈D,l.card
  have weight (D) (hd:D∈G) :
      t D+(if C.Nonempty∧k D=0 then 1 else 0) ≤
      4+k D+(if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0)+(if D∈R then 1 else 0) ∧
      u D+2*n D≤5*k D+60 ∧
      u D+n D≤4*k D+(if D∈C then 1 else 0)+30 := by
    obtain ⟨lines,size,full⟩:=fam D hd
    have ext (yes:C.Nonempty) (zero:k D=0) :
        ∃c:Finset Point,(∀a∈D,(c∩a).card≤1)∧(c∩Z).card=5 := by
      obtain ⟨E,he⟩:=yes
      have ne:E≠D := by
        rintro rfl
        obtain ⟨_,a,ad,five⟩:=mFil.mp he
        have cap6 (b) (bd:b∈E):b.card≤6 := by
          have:=cap b (lines b bd)
          by_contra! n
          have pos:0<k E:=card_pos.mpr ⟨b,mFil.mpr ⟨bd,by omega⟩⟩
          omega
        have siz:a.card=5 := by
          have hi:=cap6 a ad
          have lo:=cLe (show a∩Z⊆a from intL)
          have no6:=sixZ E hd a ad
          omega
        have rest:=sumLe (s:=E.erase a) (fun b hb=>cap6 b (mDel.mp hb).2)
        rw [sumK,smul_eq_mul,cDel ad,size] at rest
        have w:=add_sum_erase E (fun b=>b.card) ad
        have le:(E.biUnion id).card≤∑ l∈E,l.card:=cBi
        omega
      obtain ⟨c,_,m,n⟩:=other E he D hd ne
      exact ⟨c,m,n⟩
    have h:=grid_cost_plus gc capped flat low cov zx (zd D hd) lines size full
      (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      C.Nonempty ext (per D hd) (smallK D hd)
    simp only [C,R,mFil,hd,true_and] at h ⊢
    exact h
  have budget:=global_budget g (kl.le.trans lm) smallK
    (show C⊆G from filSub _ _) (show R⊆G from filSub _ _)
    unique r2 no one (fun D hd=>(weight D hd).1)
  have limit:C.card≤3 := by
    apply at_most_three zs ((cLe (show C⊆G from filSub _ _)).trans g.le)
      (fun _ h=>(mFil.mp h).2)
    intro D hd E he ne a ha b hb
    have dg:=(mFil.mp hd).1
    have eg:=(mFil.mp he).1
    exact ((fam D dg).1 a ha).overlap ((fam E eg).1 b hb)
      (fun h=>djL.mp (sep D dg E eg ne) ha (h.symm ▸ hb))
  have better:=global_refined g (kl.le.trans lm) smallK
    (show C⊆G from filSub _ _) limit (show R⊆G from filSub _ _)
    unique r2 no one (fun D hd=>(weight D hd).1)
  have eqU:(∑ D∈G,u D)=U := by
    let seven:=fun D:Finset (Finset Point)=>D.filter (fun l=>l.card=7)
    have dsp:(G:Set (Finset (Finset Point))).PairwiseDisjoint seven := by
      intro D hd E he ne
      exact (sep D hd E he ne).mono (filSub _ _) (filSub _ _)
    have cover:G.biUnion seven=L := by
      ext l
      constructor
      · intro h
        obtain ⟨D,hd,hl⟩:=mBi.mp h
        exact mFil.mpr ⟨mBi.mpr ⟨D,hd,(mFil.mp hl).1⟩,(mFil.mp hl).2⟩
      intro h
      obtain ⟨inside,len⟩:=mFil.mp h
      obtain ⟨D,hd,hl⟩:=mBi.mp inside
      exact mBi.mpr ⟨D,hd,mFil.mpr ⟨hl,len⟩⟩
    change (∑ D∈G,∑ l∈seven D,f l)=_
    rw [← sum_biUnion dsp,cover]
    unfold f U
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _=>?_
    rw [← sum_filter,filInt,inter_comm,sumK,smul_eq_mul,mul_one]
  have first:=sumLe (fun D hd=>(weight D hd).2.1)
  have second:=sumLe (fun D hd=>(weight D hd).2.2)
  have eqN:(∑ D∈G,n D)=N:=rfl
  rw [sumAdd,eqU,← mul_sum,eqN,sumAdd,← mul_sum,kl,sumK,smul_eq_mul,g] at first
  rw [sumAdd,eqU,eqN,sumAdd,sumAdd,← mul_sum,kl,
    card_indicator (show C⊆G from filSub _ _),sumK,smul_eq_mul,g] at second
  have total:T+(∑ D∈G,t D)=84 := by
    have eq:(∑ D∈G,t D)=∑ x∈Z,(S x∩F).card := by
      change (∑ D∈G,∑ l∈id D,f l)=_
      rw [← sum_biUnion dis]
      change (∑ l∈F,f l)=_
      unfold f
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _=>?_
      rw [← sum_filter,filInt,inter_comm,sumK,smul_eq_mul,mul_one]
    unfold T
    rw [eq,← sumAdd]
    have val (x) (hx:x∈Z):(S x \ F).card+(S x∩F).card=7 :=
      (cSplit ..).trans (cov x (zx hx)).1
    rw [sum_congr rfl val,sumK,smul_eq_mul,zs]
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7

theorem use_avoider {A a t:Finset Point} {B:Finset (Finset Point)} {x:Point}
    (al:IsLine A a) (sz:a.card=7) (dis:Disjoint a t)
    (tb:t∈B) (cov:IsCover A x B) (xa:x∉a):a∈B := by
  by_contra no
  have sub:a⊆(B.erase t).biUnion (fun b=>a∩b) := by
    intro p hp
    have pb:p∈B.biUnion id := by
      rw [cov.2.2]
      exact mDel.mpr ⟨fun e=>xa (e ▸ hp),al.sub hp⟩
    obtain ⟨b,bb,pb⟩:=mBi.mp pb
    have bt:b≠t:=fun e=>djL.mp dis hp (e ▸ pb)
    exact mBi.mpr ⟨b,mDel.mpr ⟨bt,bb⟩,mInt.mpr ⟨hp,pb⟩⟩
  have lim (b) (hb:b∈B.erase t):(a∩b).card≤1 :=
    al.overlap (cov.2.1 b (mem_of_mem_erase hb)) (fun e=>no (e.symm ▸ mem_of_mem_erase hb))
  have h:=((cLe sub).trans cBi).trans (sumLe lim)
  rw [sz,sumK,smul_eq_mul,cDel tb,cov.1] at h
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
variable {A B D M Y K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_add_row {d k:ℕ} (line:IsLine A t) (sub:B⊆A)
    (off:Disjoint B t) (sep:∀x∈B,CanSep d B x)
    (on:Y⊆t) (few:Y.card≤ d+2) (n:Y.card=k) :
    (B∪Y).card=B.card+k∧∀x∈B∪Y,CanSep (d+1) (B∪Y) x := by
  refine ⟨by rw [cUnD (off.mono_right on),n],?_⟩
  obtain ⟨v,_,rfl⟩:=line
  exact peel_sep (v:=v) (fun p hp h=>djL.mp off hp (mFil.mpr ⟨sub hp,h⟩))
    (fun p hp=>(mFil.mp (on hp)).2) sep few

theorem poly_miss_three (gc:IsGC 2 M) (ma:M⊆A) (tl:IsLine A t) (small:(M∩t).card≤3) :
    ∃B⊆M \ t,B.card=3∧∀p∈B,CanSep 1 B p := by
  have cnt:M.card=6:=gc.1
  have n:=cSplit M t
  obtain ⟨Y,sub,sz⟩:=exists_subset_card_eq (show 2≤(M \ t).card by omega)
  obtain ⟨y,z,ne,rfl⟩:=card_eq_two.mp sz
  let v:=join y z
  have pv:proper v:=join_proper ne
  have extra:∃x∈M \ t,¬through v x := by
    by_contra! no
    obtain ⟨w,pw,rfl⟩:=tl
    apply mul_ne_zero (form_ne_zero pv) (form_ne_zero pw)
    apply vanishing_zero gc
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _))
    intro p hp
    rw [map_mul]
    by_cases on:through w p
    · rw [(form_through ..).mpr on,mul_zero]
    · have off:=no p (mDiff.mpr ⟨hp,fun q=>on (mFil.mp q).2⟩)
      rw [(form_through ..).mpr off,zero_mul]
  obtain ⟨x,hx,off⟩:=extra
  let T:=lineSet A v
  have on:({y,z}:Finset Point)⊆T := by
    intro p hp
    refine mFil.mpr ⟨ma (mDiff.mp (sub hp)).1,?_⟩
    simp only [mem_insert,inSing] at hp
    rcases hp with rfl|rfl
    · exact join_left _ _
    · exact join_right _ _
  have one:∀p∈({x}:Finset Point),CanSep 0 {x} p := by
    intro p hp
    rw [inSing] at hp
    subst p
    exact ⟨1,by simp,by simp,by simp⟩
  obtain ⟨st,sp⟩:=poly_add_row (t:=T) (B:={x}) ⟨v,pv,rfl⟩
    (singSub.mpr (ma (mDiff.mp hx).1))
    (disjoint_singleton_left.mpr fun h=>off (mFil.mp h).2) one on sz.le sz
  exact ⟨_,union_subset (singSub.mpr hx) sub,by rw [st,card_singleton],sp⟩

theorem poly_rank_users (h:IsGC 7 A) (cov:∀y∈A,IsCover A y (S y))
    (ne:l≠t) (sub:Y⊆A \ (l∪t)) (sep:∀p∈Y,CanSep 5 Y p)
    (usersK:K⊆users A S l∩users A S t) (dis:Disjoint Y K) (non:K.Nonempty) :
    Y.card+K.card≤21 := by
  let W:Finset (Finset Point):={l,t}
  let U:=A.filter fun x=>W⊆S x
  have k:K⊆U := by
    intro p hp
    obtain ⟨p1,p2⟩:=mInt.mp (usersK hp)
    exact mFil.mpr ⟨(mFil.mp p1).1,insert_subset (mFil.mp p1).2
      (singSub.mpr (mFil.mp p2).2)⟩
  obtain ⟨_,_,ind,_⟩:=common_rest h cov (W:=W) (d:=5)
    (by simp [W,ne]) (non.mono k)
  have q:Y \ U⊆A \ (W.biUnion id∪U) := by
    intro p hp
    obtain ⟨py,pu⟩:=mDiff.mp hp
    obtain ⟨pa,pl⟩:=mDiff.mp (sub py)
    exact mDiff.mpr ⟨pa,fun e=>pl (by
      simpa only [W,biUnion_insert,singleton_biUnion,id_eq] using (mem_union.mp e).resolve_right pu)⟩
  have b:=ind _ q fun p hp=>by
    obtain ⟨G,d,n,z⟩:=sep p (mDiff.mp hp).1
    exact ⟨G,d,n,fun w hw=>z w (mDiff.mp hw).1⟩
  change (Y \ U).card+U.card≤21 at b
  have v:(Y∩U)∪K⊆U:=union_subset intR k
  have w:=cLe v
  rw [cUnD (dis.mono_left intL)] at w
  have:=cSplit Y U
  omega

theorem poly_budget (h:IsGC 7 A) (cov:∀y∈A,IsCover A y (S y))
    (ne:l≠t) (lines:∀r∈F,IsLine A r) (sz:F.card=3)
    (large:∀r∈F,5≤(r \ (l∪t)).card)
    (dis:∀r∈F,∀s∈F,r≠s→Disjoint (r \ (l∪t)) s)
    (sub:B⊆A \ (l∪t)) (sep:∀p∈B,CanSep 2 B p)
    (off:Disjoint (B∪K) (F.biUnion id))
    (usersK:K⊆users A S l∩users A S t) (bk:Disjoint B K) (non:K.Nonempty) :
    B.card+K.card≤7 := by
  have ex (r) (hr:r∈F) (k:ℕ) (hk:k≤5) :
      ∃T⊆r \ (l∪t),T.card=k:=exists_subset_card_eq (hk.trans (large r hr))
  have ofr (r) (hr:r∈F):Disjoint B r∧Disjoint K r := by
    apply disjoint_union_left.mp
    exact off.mono_right (fun p hp=>mBi.mpr ⟨r,hr,hp⟩)
  have su (r) (hr:r∈F):r \ (l∪t)⊆A \ (l∪t) :=
    sdiff_subset_sdiff (lines _ hr).sub (Subset.refl _)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp sz
  have ha:a∈({a,b,c}:Finset (Finset Point)) := by simp
  have hb:b∈({a,b,c}:Finset (Finset Point)) := by simp
  have hc:c∈({a,b,c}:Finset (Finset Point)) := by simp
  obtain ⟨P,pa,np⟩:=ex a ha 4 (by decide)
  obtain ⟨Q,qb,nq⟩:=ex b hb 5 (by decide)
  obtain ⟨R,rc,nr⟩:=ex c hc 5 (by decide)
  have ps:P⊆a:=pa.trans sdiff_subset
  have qs:Q⊆b:=qb.trans sdiff_subset
  have rs:R⊆c:=rc.trans sdiff_subset
  obtain ⟨n1,s1⟩:=poly_add_row (lines a ha) (sub.trans sdiff_subset) (ofr a ha).1 sep ps np.le np
  have sub1:=union_subset sub (pa.trans (su a ha))
  obtain ⟨n2,s2⟩:=poly_add_row (lines b hb) (sub1.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨(ofr b hb).1,(dis a ha b hb ab).mono_left pa⟩) s1 qs nq.le nq
  have sub2:=union_subset sub1 (qb.trans (su b hb))
  obtain ⟨n3,s3⟩:=poly_add_row (lines c hc) (sub2.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨(ofr c hc).1,(dis a ha c hc ac).mono_left pa⟩,
      (dis b hb c hc bc).mono_left qb⟩) s2 rs (by omega) nr
  have d:=disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨bk,(ofr a ha).2.symm.mono_left ps⟩,(ofr b hb).2.symm.mono_left qs⟩,
    (ofr c hc).2.symm.mono_left rs⟩
  have v:=poly_rank_users h cov ne (union_subset sub2 (rc.trans (su c hc))) s3 usersK d non
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
variable {A P M K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_gc_sep (gc:IsGC 2 M) (B:Finset Point) (sub:B⊆M) :
    ∀p∈B,CanSep 2 B p := by
  intro p hp
  obtain ⟨Q,eq⟩:=interpolation_sep gc ⟨p,sub hp⟩
  refine ⟨Q.val,deg_mem _,?_,?_⟩
  · have e:=eq ⟨p,sub hp⟩
    change valAt p Q.val=_ at e
    simp only [if_true] at e
    rw [e]
    exact one_ne_zero
  intro q hq ne
  have e:=eq ⟨q,sub hq⟩
  change valAt q Q.val=_ at e
  exact e.trans (if_neg (fun h=>ne (congrArg Subtype.val h)))

theorem poly_transversal (h:IsGC 7 A) (cov:∀y∈A,IsCover A y (S y))
    (ne:l≠t) (lines:∀r∈F,IsLine A r) (sz:F.card=3)
    (large:∀r∈F,5≤(r \ (l∪t)).card)
    (dis:∀r∈F,∀s∈F,r≠s→Disjoint (r \ (l∪t)) s)
    (gc:IsGC 2 M) (sub:M∪P⊆A \ l) (off:Disjoint (M∪P) (F.biUnion id))
    (miss:Disjoint M m) (ml:IsLine A m) (pm:P⊆m) (five:P.card=5)
    (tl:IsLine A t) (small:(M∩t).card≤3)
    (usersK:K⊆users A S l∩users A S t) (kp:K⊆P) (many:2≤ K.card) :
    K.card≤(M∩t).card+1∧(P∩t).Nonempty := by
  have ma:M⊆A:=(subset_union_left.trans sub).trans sdiff_subset
  have ms:M \ t⊆A \ (l∪t) := by
    intro p hp
    obtain ⟨q,r⟩:=mDiff.mp hp
    obtain ⟨a,b⟩:=mDiff.mp (sub (inUnL _ q))
    exact mDiff.mpr ⟨a,fun e=>(mem_union.mp e).elim b r⟩
  have bk:Disjoint (M \ t) K:=(miss.mono_right (kp.trans pm)).mono_left sdiff_subset
  have boff:Disjoint ((M \ t)∪K) (F.biUnion id) :=
    off.mono_left (union_subset_union sdiff_subset kp)
  constructor
  · have v:=poly_budget h cov ne lines sz large dis ms (poly_gc_sep gc _ sdiff_subset)
      boff usersK bk (card_pos.mp (by omega))
    have cnt:M.card=6:=gc.1
    have:=cSplit M t
    omega
  by_contra no
  obtain ⟨J,jk,nj⟩:=exists_subset_card_eq many
  obtain ⟨B,bm,nb,sp⟩:=poly_miss_three gc ma tl small
  have jp:=jk.trans kp
  have nn:(P \ J).card=3 := by rw [cDiff jp,five,nj]
  have ba:=bm.trans sdiff_subset
  obtain ⟨sum,sep⟩:=poly_add_row ml (ba.trans ma) (miss.mono_left ba) sp
    (sdiff_subset.trans pm:P \ J⊆m) nn.le nn
  have ss:P \ J⊆A \ (l∪t) := by
    intro p hp
    obtain ⟨q,_⟩:=mDiff.mp hp
    obtain ⟨a,b⟩:=mDiff.mp (sub (inUnR _ q))
    exact mDiff.mpr ⟨a,fun e=>(mem_union.mp e).elim b
      (fun g=>no ⟨p,mInt.mpr ⟨q,g⟩⟩)⟩
  have os:Disjoint (B∪(P \ J)∪J) (F.biUnion id) :=
    off.mono_left (union_subset (union_subset_union ba sdiff_subset) (jp.trans subset_union_right))
  have bj:Disjoint (B∪(P \ J)) J :=
    disjoint_union_left.mpr ⟨(bk.mono_left bm).mono_right jk,
      djL.mpr fun p hp q=>(mDiff.mp hp).2 q⟩
  have v:=poly_budget h cov ne lines sz large dis (union_subset (bm.trans ms) ss)
    sep os (jk.trans usersK) bj (card_pos.mp (by omega))
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
variable {A l t:Finset Point} {R F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_rich_transversal (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀y∈A,IsCover A y (S y))
    (lines:∀r∈R,IsLine A r) (sz:R.card=5)
    (gc:IsGC 2 (A \ R.biUnion id)) (force:∀p∈A \ R.biUnion id,R⊆S p)
    (reuse:∀x∈R.biUnion id,(S x∩R).card≤2 ∧
      ((S x∩R).card=2→((S x∩R).biUnion id).card=14))
    (hl:l∈R) (seven:l.card=7) (eleven:(users A S l).card=11)
    (sub:F⊆R.erase l) (szF:F.card=3)
    (eq:(insert l F).biUnion id=A \ users A S l)
    (rows:∀r∈F,(r \ l).card=6)
    (out:t∉R) (small:(t∩(A \ R.biUnion id)).card≤3) :
    let P:=users A S l \ (A \ R.biUnion id)
    let K:=P∩users A S t
    2≤ K.card→K.card+3+(l∩t).card≤ t.card ∧
      K.card≤(t∩(A \ R.biUnion id)).card+1∧(P∩t).Nonempty := by
  intro P K many
  let M:=A \ R.biUnion id
  let U:=users A S l
  let D:=A \ (l∪U)
  have mu:M⊆U:=fun p hp=>mFil.mpr ⟨(mDiff.mp hp).1,force p hp hl⟩
  have mm:M.card=6:=gc.1
  have uu:U.card=11:=eleven
  have five:P.card=5 := by change (U \ M).card=5; rw [cDiff mu,uu,mm]
  have kp:K⊆P:=intL
  have ku:K⊆users A S l∩users A S t :=
    inter_subset_inter sdiff_subset (Subset.refl _)
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<K.card by omega)
  obtain ⟨xl,xt⟩:=mInt.mp (ku hx)
  obtain ⟨xa,lx⟩:=mFil.mp xl
  have tx:=(mFil.mp xt).2
  have tl:=(cov x xa).2.1 _ tx
  have ne:l≠t:=fun e=>out (e ▸ hl)
  have linesF (r) (hr:r∈F):=lines _ (mDel.mp (sub hr)).2
  have large (r) (hr:r∈F):5≤(r \ (l∪t)).card := by
    have cross:=(linesF _ hr).overlap tl (fun e=>out (e ▸ (mDel.mp (sub hr)).2))
    have v:=cSplit (r \ l) t
    have same:(r \ l) \ t=r \ (l∪t) := by
      ext p
      simp only [mDiff,mem_union]
      tauto
    rw [same,rows _ hr] at v
    have q:=cLe (inter_subset_inter (sdiff_subset:r \ l⊆r) (Subset.refl t))
    omega
  have dcard:D.card=18 := by
    obtain ⟨_,_,_,e⟩:=line_rest h cov (l:=l) ⟨x,xl⟩
    change l.card+U.card+D.card=36 at e
    omega
  rw [biUnion_insert,id_eq] at eq
  have ds:D⊆F.biUnion id := by
    intro p hp
    obtain ⟨pa,pn⟩:=mDiff.mp hp
    have q:p∈l∪F.biUnion id := by
      rw [eq]
      exact mDiff.mpr ⟨pa,fun k=>pn (inUnR _ k)⟩
    exact (mem_union.mp q).resolve_left fun k=>pn (inUnL _ k)
  have dis (r) (hr:r∈F) (s) (hs:s∈F) (dif:r≠s) :
      Disjoint (r \ (l∪t)) s := by
    let Q:=(F.erase r).biUnion fun v=>v \ l
    have smallQ:Q.card≤12:=calc
      Q.card≤∑ v∈F.erase r,(v \ l).card:=cBi
      _≤∑ _v∈F.erase r,6:=sumLe fun v hv=>(rows _ (mDel.mp hv).2).le
      _=12 := by rw [sumK,smul_eq_mul,cDel hr,szF]
    have all:D⊆(r \ l)∪Q := by
      intro p hp
      obtain ⟨v,hv,pv⟩:=mBi.mp (ds hp)
      have pl:p∉l:=fun q=>(mDiff.mp hp).2 (inUnL _ q)
      by_cases vr:v=r
      · exact inUnL _ (mDiff.mpr ⟨vr ▸ pv,pl⟩)
      exact inUnR _ (mBi.mpr ⟨v,mDel.mpr ⟨vr,hv⟩,mDiff.mpr ⟨pv,pl⟩⟩)
    have v:=cLe all
    have q:=cUnI (r \ l) Q
    rw [rows _ hr] at q
    refine djL.mpr fun p hp ps=>?_
    obtain ⟨pr,pn⟩:=mDiff.mp hp
    have pl:p∉l:=fun e=>pn (inUnL _ e)
    have positive:0<((r \ l)∩Q).card:=card_pos.mpr ⟨p,mInt.mpr
      ⟨mDiff.mpr ⟨pr,pl⟩,mBi.mpr ⟨s,mDel.mpr ⟨dif.symm,hs⟩,
      mDiff.mpr ⟨ps,pl⟩⟩⟩⟩
    omega
  have rem:(R.erase l \ F).card=1 := by
    rw [cDiff sub,cDel hl,sz,szF]
  obtain ⟨m,me⟩:=card_eq_one.mp rem
  have mr:m∈R:=(mDel.mp (mDiff.mp (show m∈R.erase l \ F by
    rw [me]; exact mem_singleton_self _)).1).2
  have miss:Disjoint M m:=djL.mpr fun p hp pm =>
    (mDiff.mp hp).2 (mBi.mpr ⟨m,mr,pm⟩)
  have ua:U⊆A:=filSub _ _
  have avoid (p) (hp:p∈U):p∉l∪F.biUnion id := by
    rw [eq]
    exact fun q=>(mDiff.mp q).2 hp
  have prg (p) (hp:p∈P):p∈R.biUnion id := by
    obtain ⟨pu,pn⟩:=mDiff.mp hp
    by_contra q
    exact pn (mDiff.mpr ⟨ua pu,q⟩)
  have pm:P⊆m := by
    intro p hp
    obtain ⟨s,hs,ps⟩:=mBi.mp (prg p hp)
    have no:=avoid _ (mDiff.mp hp).1
    have q:s∈R.erase l \ F:=mDiff.mpr
      ⟨mDel.mpr ⟨fun e=>no (inUnL _ (e ▸ ps)),hs⟩,
      fun e=>no (inUnR _ (mBi.mpr ⟨s,e,ps⟩))⟩
    rw [me,inSing] at q
    exact q ▸ ps
  have up:M∪P⊆U:=union_subset mu sdiff_subset
  have sb:M∪P⊆A \ l:=fun p hp =>
    mDiff.mpr ⟨ua (up hp),fun q=>avoid _ (up hp) (inUnL _ q)⟩
  have ofr:Disjoint (M∪P) (F.biUnion id):=djL.mpr
    fun p hp q=>avoid _ (up hp) (inUnR _ q)
  have sm:(M∩t).card≤3 := by rw [inter_comm]; exact small
  obtain ⟨num,hit⟩:=poly_transversal h cov ne linesF szF large dis gc sb ofr miss
    (lines _ mr) pm five tl sm ku kp many
  refine ⟨?_,by rw [inter_comm]; exact num,hit⟩
  have nf:∀r∈S x,r∉F := by
    intro r rs rf
    obtain ⟨rl,rr⟩:=mDel.mp (sub rf)
    have si:({r,l}:Finset (Finset Point))⊆S x∩R :=
      insert_subset (mInt.mpr ⟨rs,rr⟩) (singSub.mpr (mInt.mpr ⟨lx,hl⟩))
    have e:=reuse x (prg _ (kp hx))
    have same:=subEq si (by rw [card_pair rl]; exact e.1)
    have cnt:=e.2 (by rw [← same,card_pair rl])
    rw [← same,biUnion_insert,id_eq,singleton_biUnion,id_eq] at cnt
    have q:=cUnI r l
    have v:=cSplit r l
    rw [rows _ rf] at v
    omega
  have dt:(t∩D).card=3 := by
    rcases eleven_cover h cap cov seven eleven xl with a|⟨G,g,z,_,hits⟩
    · exact a _ tx ne.symm
    obtain ⟨r,hr⟩:=card_pos.mp (show 0<G.card by omega)
    have rs:=(mDel.mp (g hr)).2
    have b:r∩D⊆F.biUnion (fun v=>r∩v) := by
      intro p hp
      obtain ⟨pr,pd⟩:=mInt.mp hp
      obtain ⟨v,hv,pv⟩:=mBi.mp (ds pd)
      exact mBi.mpr ⟨v,hv,mInt.mpr ⟨pr,pv⟩⟩
    have v:=(cLe b).trans (cBi.trans
      (sumLe (g:=fun _=>1) (fun v hv =>
        ((cov x xa).2.1 r rs).overlap (linesF v hv) (fun q=>nf r rs (q.symm ▸ hv)))))
    rw [sumK,smul_eq_mul,szF] at v
    have bad:(r∩D).card=6:=hits r hr
    omega
  have cv:((M∩t)∪(P∩t))∪(l∩t)∪(t∩D)⊆t :=
    union_subset (union_subset (union_subset intR intR)
      intR) intL
  have dj1:Disjoint (M∩t) (P∩t):=((miss.mono_right pm).mono_left intL).mono_right intL
  have sp:(M∩t)∪(P∩t)⊆M∪P:=union_subset_union intL intL
  have dj2:Disjoint ((M∩t)∪(P∩t)) (l∩t) :=
    djL.mpr fun p hp q=>(mDiff.mp (sb (sp hp))).2 (mInt.mp q).1
  have dj3:Disjoint ((M∩t)∪(P∩t)∪(l∩t)) (t∩D) := by
    refine djL.mpr fun p hp q=>(mDiff.mp (mInt.mp q).2).2 ?_
    exact (mem_union.mp hp).elim (fun a=>inUnR _ (up (sp a)))
      (fun a=>inUnL _ (mInt.mp a).1)
  have v:=cLe cv
  rw [cUnD dj3,cUnD dj2,cUnD dj1] at v
  change K.card≤(M∩t).card+1 at num
  have:=card_pos.mpr hit
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7

theorem poly_joint_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,∀v,IsLine A v→(v∩(A \ Q.biUnion id)).card≤3)
    (all:∀v,IsLine A v→v.card=7→v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7) (eleven:(users A S l).card=11)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) :
    let P:=users A S l \ (A \ R.biUnion id)
    let K:=P∩users A S t
    K.card≤3∧(2≤ K.card →
      K.card+3+(l∩t).card≤ t.card ∧
      K.card≤(t∩(A \ R.biUnion id)).card+1∧(P∩t).Nonempty ∧
      (t∈G.biUnion id→K.card+4≤ t.card)) := by
  intro P K
  by_cases many:2≤ K.card
  · obtain ⟨lines,count,big⟩:=families _ rg
    have miss:(A \ R.biUnion id).card=6:=gc.1
    obtain ⟨F,sub,szF,eq,rows⟩:=pencil_rows h cap cov four lines count miss
      (force _ rg) hl seven eleven
    have reuse (x) (hx:x∈R.biUnion id):=H1Cap.reuse cap four three lines count big hx
      (cov x (by
        obtain ⟨v,hv,xv⟩:=mBi.mp hx
        exact (lines _ hv).sub xv))
    obtain ⟨limit,hits,meet⟩:=poly_rich_transversal h cap cov lines count gc
      (force _ rg) reuse hl seven eleven sub szF eq rows out (short _ rg _ tl) many
    change K.card+3+(l∩t).card≤ t.card at limit
    have other (own:t∈G.biUnion id):K.card+4≤ t.card := by
      obtain ⟨Q,qg,tq⟩:=mBi.mp own
      have qr:Q≠R:=fun e=>out (e ▸ tq)
      by_contra! bad
      have dis:Disjoint t l:=(disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (show (l∩t).card=0 by omega))).symm
      have v:=pencil_disjoint h cap cov four three lines count miss (force _ rg) budget hl
        seven g rg families (fun E eg er=>(apart _ rg _ eg er.symm).1)
        force (fun E eg=>short _ eg _ (lines _ hl)) qg qr (apart _ rg _ qg qr.symm).2 tq dis
      omega
    refine ⟨?_,fun _=>⟨limit,hits,meet,other⟩⟩
    by_cases top:t.card=7
    · have:=other (all t tl top)
      omega
    have:=tl.le cap
    omega
  · exact ⟨by omega,fun hm=>(many hm).elim⟩
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
variable {A l:Finset Point} {S:Point→Finset (Finset Point)}

theorem ext_share_except {t:Finset Point} (tl:IsLine A t) (ts:t.card=7)
    (cov:∀x∈A,IsCover A x (S x))
    (dis:Disjoint t l):users A S l \ t⊆users A S t := by
  intro x hx
  obtain ⟨xu,xt⟩:=mDiff.mp hx
  obtain ⟨xa,xl⟩:=mFil.mp xu
  obtain ⟨size,ls,all⟩:=cov x xa
  refine mFil.mpr ⟨xa,?_⟩
  by_contra miss
  have bound:t⊆((S x).erase l).biUnion fun r=>t∩r := by
    intro p hp
    have z:p∈(S x).biUnion id := by
      rw [all]
      exact mDel.mpr ⟨fun e=>xt (e ▸ hp),tl.sub hp⟩
    obtain ⟨r,hr,pr⟩:=mBi.mp z
    have rl:r≠l := by rintro rfl; exact djL.mp dis hp pr
    exact mBi.mpr ⟨r,mDel.mpr ⟨rl,hr⟩,mInt.mpr ⟨hp,pr⟩⟩
  have lim:∀r∈(S x).erase l,(t∩r).card≤1 := by
    intro r hr
    have h:=mem_of_mem_erase hr
    exact tl.overlap (ls r h) (fun e=>miss (e ▸ h))
  have u:=((cLe bound).trans cBi).trans (sumLe lim)
  rw [sumK,smul_eq_mul,cDel xl,size] at u
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7

theorem disjoint_external {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,∀v,IsLine A v→(v∩(A \ Q.biUnion id)).card≤3)
    (all:∀v,IsLine A v→v.card=7→v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7)
    {Z:Finset Point} (core:Z⊆R.biUnion id) (rare:(l∩Z).card≤1)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) (dis:Disjoint l t) :
    let V:=users A S t∩Z
    V.card≤4∧(4≤ V.card →
      (V∩l).card=1∧(V \ l).card=3 ∧
      (V \ l)⊆users A S l ∧
      ((users A S l).card=9∨(users A S l).card=11∧6≤ t.card)) := by
  intro V
  let K:=(users A S l \ (A \ R.biUnion id))∩users A S t
  let M:=A \ R.biUnion id
  obtain ⟨lines,count,_⟩:=families _ rg
  have miss:M.card=6:=gc.1
  have sub:V \ l⊆K := by
    intro x hx
    obtain ⟨xv,xl⟩:=mDiff.mp hx
    obtain ⟨xt,xz⟩:=mInt.mp xv
    have sh:=ext_share_except (lines _ hl) seven cov dis (mDiff.mpr ⟨xt,xl⟩)
    exact mInt.mpr ⟨mDiff.mpr ⟨sh,fun q=>(mDiff.mp q).2 (core xz)⟩,xt⟩
  have su:K⊆users A S l \ M:=intL
  have u:M⊆users A S l:=fun x hx =>
    mFil.mpr ⟨(mDiff.mp hx).1,force _ rg x hx hl⟩
  have high:=cLe su
  rw [cDiff u,miss] at high
  have info:K.card≤3∧(3≤ K.card →
      (users A S l).card=9∨(users A S l).card=11∧6≤ t.card) := by
    by_cases big:10≤(users A S l).card
    · have eleven:=pencil_many h cap cov four three (lines _ hl) seven big
      obtain ⟨q,r⟩:=poly_joint_bound h cap cov four three g families apart force short all
        rg gc budget hl seven eleven out tl
      change K.card≤3 at q
      refine ⟨q,fun n=>Or.inr ⟨eleven,?_⟩⟩
      have two:2≤ K.card := by omega
      have v:=(r two).1
      change K.card+3+(l∩t).card≤ t.card at v
      omega
    exact ⟨by omega,fun _=>Or.inl (by omega)⟩
  have v:=cLe sub
  have c:=cSplit V l
  have b:(V∩l).card≤1 := by
    rw [inter_comm]
    exact (cLe (inter_subset_inter (Subset.refl _) intR)).trans rare
  refine ⟨by omega,fun highV=>⟨by omega,by omega,sub.trans (su.trans sdiff_subset),?_⟩⟩
  exact info.2 (by omega)
end OMA.S_g_gasca_maeztu_7
end
section
section
namespace XMGascaFaces
def indicator (i r:ℕ):ℕ:=if r=i then 1 else 0
def penalty (r:ℕ):ℕ :=
  4*indicator 3 r+14*indicator 4 r+26*indicator 5 r +
    40*indicator 6 r+56*indicator 7 r
variable {β:Type*} (X:Finset β) (r:β→ℕ)
end XMGascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
def valency (L:Finset (Finset Point)) (x:Point):ℕ :=
  (L.filter fun l=>x∈l).card
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaArr
open scoped Classical Matrix
abbrev Vec:=Fin 3→ℝ
noncomputable def pencil (L:Finset Vec) (x:Vec):Finset Vec :=
  L.filter fun l=>l ⬝ᵥ x=0
noncomputable def vertices (L:Finset Vec):Finset (Finset Vec) :=
  L.powerset.filter fun S=>2≤ S.card∧∃x:Vec,x≠0∧S=pencil L x
structure Arrangement (L:Finset Vec):Prop where
  nonempty:L.Nonempty
  ne_zero:∀l∈L,l≠0
  distinct:∀l∈L,∀m∈L,l≠m→LinearIndependent ℝ ![l,m]
  four:∀l∈L,4≤((vertices L).filter fun S=>l∈S).card
def FaceInequality:Prop :=
  ∀L:Finset Vec,Arrangement L →
    (7:ℤ)≤∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ))
end XMGascaArr
end
section
namespace XMGascaArr
namespace Face
open scoped Classical Matrix
def Good (L:Finset Vec):Prop :=
  (∀l∈L,l≠0)∧∀l∈L,∀m∈L,l≠m→LinearIndependent ℝ ![l,m]
lemma Good.mono {L M:Finset Vec} (h:Good M) (s:L⊆M):Good L :=
  ⟨fun l hl=>h.1 l (s hl),fun l hl m hm=>h.2 l (s hl) m (s hm)⟩
def K (l:Vec):Submodule ℝ Vec where
  carrier:={x | l ⬝ᵥ x=0}
  add_mem' := by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [dotProduct_smul]
lemma mem_K {l x:Vec}:x∈K l↔l ⬝ᵥ x=0:=Iff.rfl
abbrev cr (l m:Vec):Vec:=crossProduct l m
lemma cr_ne {l m:Vec} (h:LinearIndependent ℝ ![l,m]):cr l m≠0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m:Vec):l ⬝ᵥ cr l m=0 := by
  simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]; ring
lemma right_cr (l m:Vec):m ⬝ᵥ cr l m=0:=dot_cross_self l m
lemma sq_pos {w:Vec} (h:w≠0):w ⬝ᵥ w≠0:=fun e=>h (dotProduct_self_eq_zero.1 e)
lemma para {l m x:Vec} (h:LinearIndependent ℝ ![l,m]) (hl:l ⬝ᵥ x=0) (hm:m ⬝ᵥ x=0) :
    ∃c:ℝ,x=c • cr l m := by
  have w:=sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m),?_⟩
  have key:(cr l m ⬝ᵥ cr l m) • x=(cr l m ⬝ᵥ x) • cr l m := by
    simp only [dotProduct,Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul,mul_smul,← key,smul_smul,inv_mul_cancel₀ w,one_smul]
lemma solve {l m:Vec} (h:LinearIndependent ℝ ![l,m]) (a b:ℝ) :
    ∃v:Vec,l ⬝ᵥ v=a∧m ⬝ᵥ v=b := by
  have w:=sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m)+b • cr (cr l m) l),?_,?_⟩ <;>
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ w]
    simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]
    ring
lemma same {l m x y:Vec} (h:LinearIndependent ℝ ![l,m]) (hx:x≠0)
    (lx:l ⬝ᵥ x=0) (mx:m ⬝ᵥ x=0) (ly:l ⬝ᵥ y=0) (my:m ⬝ᵥ y=0) :
    ∃c:ℝ,y=c • x := by
  obtain ⟨a,rfl⟩:=para h lx mx
  obtain ⟨b,rfl⟩:=para h ly my
  have ha:a≠0 := by rintro rfl; simp at hx
  exact ⟨b / a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩
lemma nudge (L:Finset Vec) (p v:Vec) :
    ∃e:ℝ,0<e∧∀l∈L,∀s:ℝ,0<s*(l ⬝ᵥ p)→0<s*(l ⬝ᵥ (p+e • v)) := by
  have h:∀l∈L,∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p≠0→0<(l ⬝ᵥ p)*(l ⬝ᵥ p+e*(l ⬝ᵥ v)) := by
    intro l _
    by_cases z:l ⬝ᵥ p=0
    · simp [z]
    have c:Continuous fun e:ℝ=>(l ⬝ᵥ p)*(l ⬝ᵥ p+e*(l ⬝ᵥ v)) := by fun_prop
    have t:=(c.tendsto 0).eventually (lt_mem_nhds (a:=(0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _=>q
  obtain ⟨e,he,pos⟩:=(((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e,pos,fun l hl s hs=>?_⟩
  have z:l ⬝ᵥ p≠0 := by rintro z; simp [z] at hs
  have q:=mul_pos hs (he l hl z)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  have sq:0<(l ⬝ᵥ p)*(l ⬝ᵥ p):=mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C:Finset Vec) (l:Vec):ℝ:=if l∈C then 1 else -1
lemma sg_congr {C D:Finset Vec} {l:Vec} (h:l∈C↔l∈D):sg C l=sg D l := by
  simp [sg,h]
lemma sg_mem {C:Finset Vec} {l:Vec} (h:l∈C):sg C l=1:=if_pos h
lemma sg_not {C:Finset Vec} {l:Vec} (h:l∉C):sg C l=-1:=if_neg h
lemma sg_or (C:Finset Vec) (l:Vec):sg C l=1∨sg C l=-1 := by
  unfold sg; split <;> simp
noncomputable def topes (L:Finset Vec) (U:Submodule ℝ Vec):Finset (Finset Vec) :=
  L.powerset.filter fun C=>∃x∈U,∀l∈L,0<sg C l*(l ⬝ᵥ x)
lemma mem_topes {L:Finset Vec} {U:Submodule ℝ Vec} {C:Finset Vec} :
    C∈topes L U↔C⊆L∧∃x∈U,∀l∈L,0<sg C l*(l ⬝ᵥ x) := by
  simp [topes]

theorem topes_insert {L:Finset Vec} {U:Submodule ℝ Vec} {m:Vec} (hm:m∉L)
    (hU:∃v∈U,m ⬝ᵥ v≠0) :
    (topes (insert m L) U).card=(topes L U).card+(topes L (U ⊓ K m)).card := by
  let A:ℝ→Finset (Finset Vec):=fun s=>L.powerset.filter fun C =>
    ∃x∈U,0<s*(m ⬝ᵥ x)∧∀l∈L,0<sg C l*(l ⬝ᵥ x)
  have memA (s C):C∈A s↔C⊆L∧∃x∈U,0<s*(m ⬝ᵥ x) ∧
      ∀l∈L,0<sg C l*(l ⬝ᵥ x) := by simp [A]
  have ne {l} (hl:l∈L):l≠m:=fun e=>hm (e ▸ hl)
  have h1:topes (insert m L) U=(A 1).image (insert m)∪A (-1) := by
    ext C
    simp only [mem_topes,mem_union,mem_image,memA,forall_mem_insert]
    constructor
    · rintro ⟨sub,x,hx,h0,h⟩
      by_cases c:m∈C
      · refine Or.inl ⟨C.erase m,⟨by rwa [← subset_insert_iff],x,hx,?_,fun l hl=>?_⟩,
          insert_erase c⟩
        · rwa [sg_mem c] at h0
        · rw [sg_congr (D:=C) (by simp [ne hl])]; exact h l hl
      · exact Or.inr ⟨(subset_insert_iff_of_notMem c).1 sub,x,hx,by rwa [sg_not c] at h0,h⟩
    · rintro (⟨D,⟨sub,x,hx,h0,h⟩,rfl⟩ | ⟨sub,x,hx,h0,h⟩)
      · refine ⟨insert_subset_insert _ sub,x,hx,by rwa [sg_mem (mem_insert_self _ _)],
          fun l hl=>?_⟩
        rw [sg_congr (D:=D) (by simp [ne hl])]; exact h l hl
      · exact ⟨sub.trans (subset_insert _ _),x,hx,by rwa [sg_not fun c=>hm (sub c)],h⟩
  have dis:Disjoint ((A 1).image (insert m)) (A (-1)) := by
    rw [djL]
    rintro _ h c
    obtain ⟨D,_,rfl⟩:=mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj:Set.InjOn (insert m) (A 1:Set (Finset Vec)) := by
    intro C hC D hD e
    have c:m∉C:=fun h=>hm (((memA _ _).1 hC).1 h)
    have d:m∉D:=fun h=>hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c,← erase_insert d]
    exact congrArg (fun S=>S.erase m) e
  have h2:A 1∪A (-1)=topes L U := by
    ext C
    simp only [mem_topes,mem_union,memA]
    constructor
    · rintro (⟨s,x,hx,_,h⟩ | ⟨s,x,hx,_,h⟩) <;> exact ⟨s,x,hx,h⟩
    · rintro ⟨s,x,hx,h⟩
      obtain ⟨v,hv,mv⟩:=hU
      obtain ⟨e,pos,he⟩:=nudge (insert m L) x v
      have z:m ⬝ᵥ (x+e • v)≠0∨m ⬝ᵥ x≠0 := by
        by_contra n
        push Not at n
        rw [dotProduct_add,dotProduct_smul,smul_eq_mul,n.2,zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y,hy,my,k⟩:∃y∈U,m ⬝ᵥ y≠0∧∀l∈L,0<sg C l*(l ⬝ᵥ y) := by
        rcases z with z | z
        · exact ⟨_,U.add_mem hx (U.smul_mem e hv),z,
            fun l hl=>he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x,hx,z,h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s,y,hy,by linarith,k⟩
      · exact Or.inl ⟨s,y,hy,by linarith,k⟩
  have h3:A 1∩A (-1)=topes L (U ⊓ K m) := by
    ext C
    simp only [mem_topes,mInt,memA,Submodule.mem_inf,mem_K]
    constructor
    · rintro ⟨⟨s,x,hx,mx,h⟩,_,y,hy,my,k⟩
      refine ⟨s,(-(m ⬝ᵥ y)) • x+(m ⬝ᵥ x) • y,
        ⟨U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy),?_⟩,fun l hl=>?_⟩
      · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
      · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
        have:=h l hl; have:=k l hl
        have a:=mul_pos (by linarith:0< -(m ⬝ᵥ y)) (h l hl)
        have b:=mul_pos (by linarith:0< m ⬝ᵥ x) (k l hl)
        linarith
    · rintro ⟨s,x,⟨hx,mx⟩,h⟩
      obtain ⟨v,hv,mv⟩:=hU
      have go (t:ℝ) (ht:t≠0):∃y∈U,0<t*(m ⬝ᵥ y) ∧
          ∀l∈L,0<sg C l*(l ⬝ᵥ y) := by
        obtain ⟨e,pos,he⟩:=nudge L x ((t*(m ⬝ᵥ v)) • v)
        refine ⟨_,U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)),?_,fun l hl=>he l hl _ (h l hl)⟩
        simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,mx,zero_add]
        have:0<e*((t*(m ⬝ᵥ v))*(t*(m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s,go 1 (by norm_num)⟩,s,go (-1) (by norm_num)⟩
  rw [h1,cUnD dis,card_image_of_injOn inj,← h2,← h3,
    cUnI]
lemma mem_pencil {L:Finset Vec} {x k:Vec}:k∈pencil L x↔k∈L∧k ⬝ᵥ x=0 := by
  simp [pencil]
noncomputable def pts (L:Finset Vec) (U:Submodule ℝ Vec) (c:ℕ):Finset (Finset Vec) :=
  L.powerset.filter fun S=>c≤ S.card∧∃x∈U,x≠0∧S=pencil L x
lemma mem_pts {L:Finset Vec} {U:Submodule ℝ Vec} {c:ℕ} {S:Finset Vec} :
    S∈pts L U c↔c≤ S.card∧∃x∈U,x≠0∧S=pencil L x := by
  simp only [pts,mFil,mem_powerset,and_iff_right_iff_imp]
  rintro ⟨_,x,_,_,rfl⟩
  exact filSub _ _
lemma vertices_eq (L:Finset Vec):vertices L=pts L ⊤ 2 := by
  ext S; simp [vertices,pts]
lemma mem_vertices {L S:Finset Vec} :
    S∈vertices L↔2≤ S.card∧∃x:Vec,x≠0∧S=pencil L x := by
  simp [vertices_eq,mem_pts]
lemma pencil_erase {L:Finset Vec} {m:Vec} (hm:m∉L) (x:Vec) :
    (pencil (insert m L) x).erase m=pencil L x := by
  ext k
  simp only [mDel,mem_pencil,mem_insert]
  constructor
  · rintro ⟨n,h | h,z⟩
    · exact absurd h n
    · exact ⟨h,z⟩
  · rintro ⟨h,z⟩
    exact ⟨fun e=>hm (e ▸ h),Or.inr h,z⟩
lemma pencil_eq {l k x y:Vec} (h:LinearIndependent ℝ ![l,k]) (hx:x≠0) (hy:y≠0)
    (lx:l ⬝ᵥ x=0) (kx:k ⬝ᵥ x=0) (ly:l ⬝ᵥ y=0) (ky:k ⬝ᵥ y=0) (M:Finset Vec) :
    pencil M x=pencil M y := by
  obtain ⟨c,rfl⟩:=same h hx lx kx ly ky
  have hc:c≠0 := by rintro rfl; simp at hy
  ext j; simp [mem_pencil,hc]

theorem pts_insert {L:Finset Vec} {U:Submodule ℝ Vec} {c:ℕ} {m:Vec} (hm:m∉L)
    (rigid:∀x∈U,∀y∈U,x≠0→y≠0→pencil L x=pencil L y →
      c≤(pencil L x).card→pencil (insert m L) x=pencil (insert m L) y)
    (f:Finset Vec→ℕ) :
    ∑S∈(pts (insert m L) U c).filter (fun S=>c≤(S.erase m).card),f (S.erase m) =
      ∑S∈pts L U c,f S := by
  refine sum_nbij (fun S=>S.erase m) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro S h
    obtain ⟨h,n⟩:=mFil.1 h
    obtain ⟨_,x,hx,z,rfl⟩:=mem_pts.1 h
    exact mem_pts.2 ⟨n,x,hx,z,pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h,n⟩:=mFil.1 h
    obtain ⟨k,_⟩:=mFil.1 k
    obtain ⟨_,x,hx,z,rfl⟩:=mem_pts.1 h
    obtain ⟨_,y,hy,w,rfl⟩:=mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n,x,hx,z,rfl⟩:=mem_pts.1 h
    refine ⟨pencil (insert m L) x,?_,pencil_erase hm x⟩
    simp only [coe_filter,Set.mem_ofPred_eq,mem_pts,pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le),x,hx,z,rfl⟩,n⟩
lemma topes_empty (U:Submodule ℝ Vec):(topes ∅ U).card=1 := by
  have:topes ∅ U={∅} := by
    ext C; simp only [mem_topes,subset_empty,inSing]
    exact ⟨fun h=>h.1,fun h=>⟨h,0,U.zero_mem,by simp⟩⟩
  rw [this,card_singleton]
lemma topes_single {U:Submodule ℝ Vec} {k:Vec} (h:∃v∈U,k ⬝ᵥ v≠0) :
    (topes {k} U).card=2 := by
  have:=topes_insert (notMem_empty k) h
  rwa [topes_empty,topes_empty] at this
lemma topes_point {L:Finset Vec} (ne:L.Nonempty) {l m:Vec}
    (h:LinearIndependent ℝ ![l,m]) (off:∀k∈L,k ⬝ᵥ cr l m≠0) :
    (topes L (K l ⊓ K m)).card=2 := by
  have e:topes L (K l ⊓ K m) =
      {L.filter fun k=>0<k ⬝ᵥ cr l m,L.filter fun k=>k ⬝ᵥ cr l m<0} := by
    ext C
    simp only [mem_topes,Submodule.mem_inf,mem_K,mem_insert,inSing]
    constructor
    · rintro ⟨s,x,⟨hl,hm⟩,hx⟩
      obtain ⟨c,rfl⟩:=para h hl hm
      simp only [dotProduct_smul,smul_eq_mul] at hx
      have c0:c≠0 := by
        obtain ⟨k,hk⟩:=ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mFil]
        constructor
        · intro hk
          have:=hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk,by by_contra n; nlinarith⟩
        · rintro ⟨hk,n⟩
          by_contra hc
          have:=hx k hk
          rw [sg_not hc] at this
          nlinarith
      · left
        ext k
        rw [mFil]
        constructor
        · intro hk
          have:=hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk,by by_contra n; nlinarith⟩
        · rintro ⟨hk,n⟩
          by_contra hc
          have:=hx k hk
          rw [sg_not hc] at this
          nlinarith
    · rintro (rfl | rfl)
      · refine ⟨filSub _ _,cr l m,⟨left_cr l m,right_cr l m⟩,fun k hk=>?_⟩
        by_cases p:0<k ⬝ᵥ cr l m
        · rw [sg_mem (mFil.2 ⟨hk,p⟩)]; linarith
        · rw [sg_not (fun q=>p (mFil.1 q).2)]
          have:=lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filSub _ _,-cr l m,⟨by simp,by simp⟩,fun k hk=>?_⟩
        rw [dotProduct_neg]
        by_cases p:k ⬝ᵥ cr l m<0
        · rw [sg_mem (mFil.2 ⟨hk,p⟩)]; linarith
        · rw [sg_not (fun q=>p (mFil.1 q).2)]
          have:=lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e,card_pair]
  obtain ⟨k,hk⟩:=ne
  intro q
  have:=congrArg (k∈·) q
  simp only [mFil,hk,true_and,eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]

theorem line_topes {l:Vec} {L:Finset Vec} (ne:L.Nonempty) (hl:l∉L)
    (good:Good (insert l L)):(topes L (K l)).card=2*(pts L (K l) 1).card := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind:LinearIndependent ℝ ![l,k]:=good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v,a,b⟩:=solve ind 0 1
    rw [topes_single ⟨v,a,by rw [b]; norm_num⟩]
    have:pts {k} (K l) 1={{k}} := by
      ext S
      rw [mem_pts,inSing]
      constructor
      · rintro ⟨n,x,_,_,rfl⟩
        exact (subset_singleton_iff.1 (filSub _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp,cr l k,left_cr l k,cr_ne ind,?_⟩
        ext j; simp only [mem_pencil,inSing]
        exact ⟨fun h=>⟨h,h ▸ right_cr l j⟩,fun h=>h.1⟩
    rw [this]; rfl
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have lm:l≠m:=fun e=>hl (by simp [e])
    have hl':l∉L:=fun e=>hl (mem_insert_of_mem e)
    have ind:LinearIndependent ℝ ![l,m]:=good.2 l (by simp) m (by simp) lm
    have good':Good (insert l L):=good.mono (insert_subset_insert _ (subset_insert _ _))
    obtain ⟨v,a,b⟩:=solve ind 0 1
    rw [topes_insert hm ⟨v,a,by rw [b]; norm_num⟩,ih hl' good']
    have E:=pts_insert (U:=K l) (c:=1) hm (by
      intro x hx y hy x0 y0 e n
      obtain ⟨k,hk⟩:=card_pos.1 n
      have hk':=e ▸ hk
      rw [mem_pencil] at hk hk'
      exact pencil_eq (good'.2 l (by simp) k (by simp [hk.1]) (fun e=>hl' (e ▸ hk.1)))
        x0 y0 hx hk.2 hy hk'.2 _) (fun _=>1)
    rw [← card_eq_sum_ones,← card_eq_sum_ones] at E
    rw [← E,← card_filter_add_card_filter_not (s:=pts (insert m L) (K l) 1)
      (fun S=>1≤(S.erase m).card),mul_add]
    congr 1
    by_cases off:∀k∈L,k ⬝ᵥ cr l m≠0
    · rw [topes_point ne ind off]
      have:(pts (insert m L) (K l) 1).filter (fun S=>¬ 1≤(S.erase m).card)={{m}} := by
        ext S
        rw [mFil,inSing,mem_pts]
        constructor
        · rintro ⟨⟨n,_⟩,q⟩
          have:S.erase m=∅ := by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp,cr l m,left_cr l m,cr_ne ind,?_⟩,by simp⟩
          ext j
          simp only [mem_pencil,inSing,mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl,right_cr l j⟩
          · rintro ⟨h | h,z⟩
            · exact h
            · exact absurd z (off j h)
      rw [this]; rfl
    · push Not at off
      obtain ⟨k,hk,z⟩:=off
      rw [card_eq_zero.2,card_eq_zero.2]
      · rw [filter_eq_empty_iff]
        intro S hS q
        obtain ⟨n,x,hx,x0,rfl⟩:=mem_pts.1 hS
        rw [pencil_erase hm] at q
        have none:pencil L x=∅ := by rw [← card_eq_zero]; omega
        obtain ⟨j,hj⟩:=card_pos.1 n
        rw [mem_pencil,mem_insert] at hj
        rcases hj with ⟨rfl | hj,jx⟩
        · obtain ⟨c,rfl⟩:=para ind hx jx
          have:k∈pencil L (c • cr l j):=mem_pencil.2 ⟨hk,by rw [dotProduct_smul,z,smul_zero]⟩
          rw [none] at this; exact notMem_empty _ this
        · have:=mem_pencil.2 ⟨hj,jx⟩
          rw [none] at this; exact notMem_empty _ this
      · rw [eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_,x,⟨hx,mx⟩,h⟩:=mem_topes.1 hC
        obtain ⟨c,rfl⟩:=para ind hx mx
        have:=h k hk
        rw [dotProduct_smul,z] at this
        simp at this
lemma line_pts {l:Vec} {L:Finset Vec} (hl:l∉L) :
    ((vertices (insert l L)).filter (l∈·)).card=(pts L (K l) 1).card := by
  refine card_nbij (fun S=>S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h,m⟩:=mFil.1 h
    obtain ⟨n,x,z,rfl⟩:=mem_vertices.1 h
    refine mem_pts.2 ⟨?_,x,(mem_pencil.1 m).2,z,pencil_erase hl x⟩
    rw [cDel m]; omega
  · intro S h T k e
    rw [← insert_erase (mFil.1 h).2,← insert_erase (mFil.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n,x,hx,z,rfl⟩:=mem_pts.1 h
    have m:l∈pencil (insert l L) x:=mem_pencil.2 ⟨mem_insert_self _ _,hx⟩
    refine ⟨pencil (insert l L) x,mFil.2 ⟨mem_vertices.2 ⟨?_,x,z,rfl⟩,m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl,cDel m] at n; omega

theorem euler {L:Finset Vec} (ne:L.Nonempty) (good:Good L) :
    (topes L ⊤).card=2+2*∑ S∈vertices L,(S.card - 1) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0:=good.1 k (by simp)
    rw [topes_single ⟨k,Submodule.mem_top,sq_pos k0⟩,sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n,x,_,rfl⟩:=mem_vertices.1 hS
    have:=cLe (filSub (fun l:Vec=>l ⬝ᵥ x=0) {k})
    rw [card_singleton] at this
    change 2≤(filter (fun l:Vec=>l ⬝ᵥ x=0) {k}).card at n
    omega
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have good':=good.mono (subset_insert m L)
    rw [topes_insert hm ⟨m,Submodule.mem_top,sq_pos (good.1 m (by simp))⟩,ih good',top_inf_eq,
      line_topes ne hm good,← line_pts hm]
    have E:=pts_insert (U:=⊤) (c:=2) hm (by
      intro x _ y _ x0 y0 e n
      obtain ⟨j,hj,k,hk,jk⟩:=one_lt_card.1 n
      have hj':=e ▸ hj
      have hk':=e ▸ hk
      rw [mem_pencil] at hj hk hj' hk'
      exact pencil_eq (good'.2 j hj.1 k hk.1 jk) x0 y0 hj.2 hk.2 hj'.2 hk'.2 _)
      (fun S=>S.card - 1)
    rw [← vertices_eq,← vertices_eq,sum_filter] at E
    rw [← E,card_filter,add_assoc,← mul_add,← sumAdd]
    congr 2
    refine sum_congr rfl fun S hS=>?_
    have n:=(mem_vertices.1 hS).1
    by_cases h:m∈S
    · rw [cDel h,if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h,if_neg h,if_pos n]; rfl
noncomputable def fl (C:Finset Vec) (l:Vec):Finset Vec:=symmDiff C {l}
lemma mem_fl {C:Finset Vec} {l k:Vec}:k∈fl C l↔(k∈C∧k≠l)∨(k=l∧k∉C) := by
  simp [fl,mem_symmDiff]
lemma fl_fl (C:Finset Vec) (l:Vec):fl (fl C l) l=C := by
  simp [fl]
lemma sg_fl (C:Finset Vec) (l:Vec):sg (fl C l) l=-sg C l := by
  by_cases h:l∈C <;> simp [sg,mem_fl,h]
lemma sg_fl_ne (C:Finset Vec) {l k:Vec} (h:k≠l):sg (fl C l) k=sg C k :=
  sg_congr (by simp [mem_fl,h])
lemma sg_sq (C:Finset Vec) (l:Vec):sg C l*sg C l=1 := by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C:Finset Vec} {l:Vec} (h:C⊆L) (hl:l∈L):fl C l⊆L := by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L:Finset Vec):Finset (Finset Vec):=topes L ⊤
lemma mem_T {L C:Finset Vec}:C∈T L↔C⊆L∧∃x:Vec,∀l∈L,0<sg C l*(l ⬝ᵥ x) := by
  simp [T,mem_topes]
noncomputable def walls (L C:Finset Vec):Finset Vec:=L.filter fun l=>fl C l∈T L
lemma mem_walls {L C:Finset Vec} {l:Vec}:l∈walls L C↔l∈L∧fl C l∈T L := by
  simp [walls]

theorem walls_suffice {L C:Finset Vec} (good:Good L) (hC:C∈T L) {z:Vec}
    (hz:∀l∈walls L C,0<sg C l*(l ⬝ᵥ z)):∀l∈L,0<sg C l*(l ⬝ᵥ z) := by
  obtain ⟨sub,x,hx⟩:=mem_T.1 hC
  let P:Finset (Finset Vec):=L.powerset.filter fun W =>
    ∀y:Vec,(∀l∈W,0<sg C l*(l ⬝ᵥ y))→∀l∈L,0<sg C l*(l ⬝ᵥ y)
  obtain ⟨W,hW,min⟩:=P.exists_min_image card ⟨L,by simp [P]⟩
  obtain ⟨WL,suff⟩:=mFil.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn=>hz n (mem_walls.2 ⟨WL hn,?_⟩)
  have bad:W.erase n∉P:=fun h=>by
    have:=min _ h
    rw [cDel hn] at this
    have:=card_pos.2 ⟨n,hn⟩
    omega
  simp only [P,mFil,mem_powerset,(erase_subset n W).trans WL,true_and,not_forall] at bad
  obtain ⟨y,hy,k,hk,nk⟩:=bad
  have ny:sg C n*(n ⬝ᵥ y)≤0 := by
    by_contra q
    refine nk (suff y (fun l hl=>?_) k hk)
    by_cases e:l=n
    · subst e; exact not_le.1 q
    · exact hy l (mDel.2 ⟨e,hl⟩)
  have nx:=hx n (WL hn)
  have ns:=sg_sq C n
  set p:Vec:=(-(sg C n*(n ⬝ᵥ y))) • x+(sg C n*(n ⬝ᵥ x)) • y with hp
  have np:n ⬝ᵥ p=0 := by
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
  have wp:∀l∈W,l≠n→0<sg C l*(l ⬝ᵥ p) := by
    intro l hl e
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]
    have a:=mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b:=mul_pos nx (hy l (mDel.2 ⟨e,hl⟩))
    linarith
  have lp:∀l∈L,l≠n→0<sg C l*(l ⬝ᵥ p) := by
    intro l hl e
    by_contra q
    obtain ⟨v,v1,v2⟩:=solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t,pos,ht⟩:=nudge W p v
    have:=suff (p+t • v) (fun j hj=>?_) l hl
    · rw [dotProduct_add,dotProduct_smul,v2,smul_eq_mul] at this
      have:=sg_sq C l
      nlinarith
    · by_cases e:j=n
      · subst e
        rw [dotProduct_add,dotProduct_smul,v1,np,smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t,pos,ht⟩:=nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn),p+t • (-x),fun l hl=>?_⟩
  by_cases e:l=n
  · subst e
    rw [sg_fl,dotProduct_add,dotProduct_smul,dotProduct_neg,np,smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B:Finset Vec} (h:B.card≤2):∃u:Vec,u≠0∧∀b∈B,b ⬝ᵥ u=0 := by
  let f:Vec →ₗ[ℝ] (B→ℝ):=(Matrix.of fun b:B=>(b:Vec)).mulVecLin
  have:LinearMap.ker f≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u,hu,u0⟩:=(Submodule.ne_bot_iff _).1 this
  exact ⟨u,u0,fun b hb=>congrFun (LinearMap.mem_ker.1 hu) ⟨b,hb⟩⟩
lemma _root_.XMGascaArr.Arrangement.good {L:Finset Vec} (h:Arrangement L):Good L:=⟨h.ne_zero,h.distinct⟩

theorem blocked {L C A B:Finset Vec} (arr:Arrangement L) (hC:C∈T L)
    (cA:A.card≤2) (cB:B.card≤2) (hW:∀l∈walls L C,l∈A∨l∈B)
    (hA:∀a∈A,a∈walls L C∧∀l∈walls L (fl C a),l=a∨l∈B):False := by
  have good:=arr.good
  obtain ⟨sub,x,hx⟩:=mem_T.1 hC
  obtain ⟨u,u0,hu⟩:=common_zero cB
  have conc:∀k∈L,k∉A→k ⬝ᵥ u=0 := by
    intro k hk kA
    by_contra ku
    obtain ⟨t,pos,ht⟩:=nudge L ((-(sg C k*(k ⬝ᵥ u))) • u) x
    set z:=(-(sg C k*(k ⬝ᵥ u))) • u+t • x with hz
    have kz:0< -sg C k*(k ⬝ᵥ z) := by
      refine ht k hk _ ?_
      rw [dotProduct_smul,smul_eq_mul]
      nlinarith [sg_sq C k,mul_self_pos.2 ku]
    have van:∀l∈L,l ⬝ᵥ u=0→0<sg C l*(l ⬝ᵥ z) := by
      intro l hl e
      rw [hz,dotProduct_add,dotProduct_smul,dotProduct_smul,e,smul_zero,zero_add,smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz:∀l∈L,l ⬝ᵥ z≠0 := by
      intro l hl e
      by_cases q:l ⬝ᵥ u=0
      · have:=van l hl q; simp [e] at this
      · have:=ht l hl (l ⬝ᵥ ((-(sg C k*(k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul,smul_eq_mul]
          have:sg C k≠0:=fun h=>by have:=sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all:∀a∈A,0<sg C a*(a ⬝ᵥ z)
    · have:=walls_suffice good hC (z:=z) (fun l hl=>(hW l hl).elim (all l)
        fun b=>van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a,ha,na⟩:=all
      obtain ⟨wa,h⟩:=hA a ha
      obtain ⟨aL,aT⟩:=mem_walls.1 wa
      have na':0<sg (fl C a) a*(a ⬝ᵥ z) := by
        rw [sg_fl]
        have:sg C a*(a ⬝ᵥ z)≠0:=mul_ne_zero
          (fun h=>by have:=sg_sq C a; simp [h] at this) (nz a aL)
        have:=lt_of_le_of_ne na this
        linarith
      have:=walls_suffice good aT (z:=z) (fun l hl=>?_) k hk
      · rw [sg_fl_ne C (fun e:k=a=>kA (e.symm ▸ ha))] at this; linarith
      · by_cases e:l=a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m,hm,mA⟩:∃m∈L,m∈A→L⊆A := by
    by_cases h:L⊆A
    · obtain ⟨m,hm⟩:=arr.nonempty; exact ⟨m,hm,fun _=>h⟩
    · obtain ⟨m,hm,n⟩:=not_subset.1 h; exact ⟨m,hm,fun q=>absurd q n⟩
  have cover:(vertices L).filter (m∈·) ⊆
      insert (pencil L u) (A.image fun k=>pencil L (cr m k)) := by
    intro S hS
    obtain ⟨hS,mS⟩:=mFil.1 hS
    obtain ⟨n,y,y0,rfl⟩:=mem_vertices.1 hS
    obtain ⟨k,kS,km⟩:=exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind:=good.2 m hm k kS.1 km.symm
    by_cases kA:k∈A
    · exact mem_insert_of_mem (mem_image.2 ⟨k,kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h=>kA (mA h kS.1)) (conc k kS.1 kA) _
  have:=arr.four m hm
  have:=cLe cover
  have:=card_insert_le (pencil L u) (A.image fun k=>pencil L (cr m k))
  have:=card_image_le (s:=A) (f:=fun k=>pencil L (cr m k))
  omega
noncomputable def dbl (L C:Finset Vec):Finset (Finset Vec) :=
  (vertices L).filter fun S=>S.card=2 ∧
    ∃x:Vec,x≠0∧S=pencil L x∧∀k∈L,0≤ sg C k*(k ⬝ᵥ x)
lemma mem_dbl {L C S:Finset Vec}:S∈dbl L C↔S.card=2 ∧
    ∃x:Vec,x≠0∧S=pencil L x∧∀k∈L,0≤ sg C k*(k ⬝ᵥ x) := by
  simp only [dbl,mFil,mem_vertices,and_iff_right_iff_imp]
  rintro ⟨h,x,x0,e,_⟩
  exact ⟨h.ge,x,x0,e⟩
lemma dbl_tope {L C S:Finset Vec} (good:Good L) (sub:C⊆L) (h:S∈dbl L C):C∈T L := by
  obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
  obtain ⟨l,m,lm,e⟩:=card_eq_two.1 c
  have hl:l∈pencil L x := by simp [e]
  have hm:m∈pencil L x := by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v,v1,v2⟩:=solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t,pos,ht⟩:=nudge L x v
  refine mem_T.2 ⟨sub,x+t • v,fun k hk=>?_⟩
  by_cases z:k ⬝ᵥ x=0
  · have:k∈({l,m}:Finset Vec):=e ▸ mem_pencil.2 ⟨hk,z⟩
    rw [mem_insert,inSing] at this
    rw [dotProduct_add,dotProduct_smul,z,smul_eq_mul]
    have:=sg_sq C k
    rcases this with _
    rcases ‹k=l∨k=m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have:=sg_sq C k; simp [h] at this
lemma dbl_fl {L C S:Finset Vec} {l:Vec} (h:S∈dbl L C) (hl:l∈S):S∈dbl L (fl C l) := by
  obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
  refine mem_dbl.2 ⟨c,x,x0,rfl,fun k hk=>?_⟩
  by_cases e:k=l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S:Finset Vec} (h:S∈dbl L C):S⊆L := by
  obtain ⟨_,x,_,rfl,_⟩:=mem_dbl.1 h
  exact filSub _ _
lemma dbl_walls {L C S:Finset Vec} (good:Good L) (hC:C∈T L) (h:S∈dbl L C) :
    S⊆walls L C:=fun _ hl=>mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C:Finset Vec) (l:Vec):ℕ:=((dbl L C).filter (l∈·)).card
lemma deg_fl (L C:Finset Vec) (l:Vec):deg L (fl C l) l=deg L C l := by
  unfold deg
  congr 1
  ext S
  simp only [mFil,and_congr_left_iff]
  exact fun hl=>⟨fun h=>fl_fl C l ▸ dbl_fl h hl,fun h=>dbl_fl h hl⟩
lemma dep {l x y z:Vec} (l0:l≠0) (hx:l ⬝ᵥ x=0) (hy:l ⬝ᵥ y=0) (hz:l ⬝ᵥ z=0) :
    ∃a b c:ℝ,(a≠0∨b≠0∨c≠0)∧∀m:Vec,
      a*(m ⬝ᵥ x)+b*(m ⬝ᵥ y)+c*(m ⬝ᵥ z)=0 := by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of ![x,y,z]
  have d:M.det=0:=Matrix.exists_mulVec_eq_zero_iff.1 ⟨l,l0,by
    ext i; fin_cases i <;> simpa [M,Matrix.mulVec,dotProduct_comm] using by assumption⟩
  obtain ⟨v,v0,hv⟩:=Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0,v 1,v 2,?_,fun m=>?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i:=congrFun hv i
    simp only [M,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.of_apply,Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct,Fin.sum_univ_three]
    linear_combination m 0*h 0+m 1*h 1+m 2*h 2
lemma deg_le {L:Finset Vec} (good:Good L) (C:Finset Vec) {l:Vec} (hl:l∈L) :
    deg L C l≤2 := by
  by_contra n
  obtain ⟨S₁,h₁,S₂,h₂,S₃,h₃,n₁₂,n₁₃,n₂₃⟩:=two_lt_card.1 (not_le.1 n)
  have get:∀S∈(dbl L C).filter (l∈·),∃(m x:Vec),m∈L∧l ⬝ᵥ x=0∧m ⬝ᵥ x=0 ∧
      (∀k∈L,0≤ sg C k*(k ⬝ᵥ x))∧S=pencil L x∧S={l,m} := by
    intro S h
    obtain ⟨h,lS⟩:=mFil.1 h
    obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
    obtain ⟨m,hm⟩:=card_eq_one.1 (by rw [cDel lS,c]:((pencil L x).erase l).card=1)
    have mS:=mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m,x,mS.1,(mem_pencil.1 lS).2,mS.2,w,rfl,by rw [← hm,insert_erase lS]⟩
  obtain ⟨a,x,aL,lx,ax,wx,ex,e₁⟩:=get _ h₁
  obtain ⟨b,y,bL,ly,hby,wy,ey,e₂⟩:=get _ h₂
  obtain ⟨c,z,cL,lz,cz,wz,ez,e₃⟩:=get _ h₃
  have str:∀{S R:Finset Vec} {m w:Vec},S≠R→S={l,m}→R.card=2→S.card=2 →
      l∈R→R=pencil L w→m∈L→(∀k∈L,0≤ sg C k*(k ⬝ᵥ w)) →
      0<sg C m*(m ⬝ᵥ w) := by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q=>ne ?_))
    · intro h; have:=sg_sq C m; simp [h] at this
    · refine subEq ?_ (by omega)
      rw [e,insert_subset_iff,singSub]
      exact ⟨lR,eR ▸ mem_pencil.2 ⟨mL,q⟩⟩
  have c₁:=(mem_dbl.1 (mFil.1 h₁).1).1
  have c₂:=(mem_dbl.1 (mFil.1 h₂).1).1
  have c₃:=(mem_dbl.1 (mFil.1 h₃).1).1
  have l₁:=(mFil.1 h₁).2
  have l₂:=(mFil.1 h₂).2
  have l₃:=(mFil.1 h₃).2
  have ay:=str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az:=str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx:=str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz:=str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx:=str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy:=str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p,q,r,nz,rel⟩:=dep (good.1 l hl) lx ly lz
  have ra:q*(sg C a*(a ⬝ᵥ y))+r*(sg C a*(a ⬝ᵥ z))=0 := by
    linear_combination sg C a*rel a - sg C a*p*ax
  have rb:p*(sg C b*(b ⬝ᵥ x))+r*(sg C b*(b ⬝ᵥ z))=0 := by
    linear_combination sg C b*rel b - sg C b*q*hby
  have rc:p*(sg C c*(c ⬝ᵥ x))+q*(sg C c*(c ⬝ᵥ y))=0 := by
    linear_combination sg C c*rel c - sg C c*r*cz
  have two:∀{s t u v:ℝ},0<u→0<v→s*u+t*v=0 →
      (0<s→t<0)∧(s<0→0<t)∧(s=0→t=0) := by
    intro s t u v hu hv h
    refine ⟨fun hs=>?_,fun hs=>?_,fun hs=>?_⟩
    · by_contra n; nlinarith [mul_pos hs hu,mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu,mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A:=two ay az ra
  have B:=two bx bz rb
  have D:=two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h,A.1 (D.2.1 h)]
  · simp [h,D.2.2 h,B.2.2 h] at nz
  · linarith [B.1 h,A.2.1 (D.1 h)]
lemma eight {L S:Finset Vec} (arr:Arrangement L) (hS:S∈vertices L) (c:S.card=2) :
    8≤((T L).filter (S∈dbl L ·)).card := by
  have good:=arr.good
  obtain ⟨_,x,x0,e⟩:=mem_vertices.1 hS
  obtain ⟨k,kL,kx⟩:∃k∈L,k ⬝ᵥ x≠0 := by
    by_contra n
    push Not at n
    have eq:S=L := by rw [e]; exact filter_true_of_mem n
    obtain ⟨l,hl⟩:=arr.nonempty
    have h:(vertices L).filter (l∈·)⊆{S} := by
      intro R hR
      obtain ⟨n,y,_,rfl⟩:=mem_vertices.1 (mFil.1 hR).1
      rw [inSing]
      exact subEq (eq ▸ filSub _ _) (by omega)
    have:=cLe h
    have:=arr.four l hl
    simp at *; omega
  let F:Vec→Finset (Finset Vec):=fun y =>
    S.powerset.image fun R=>(L.filter fun j=>0<j ⬝ᵥ y)∪R
  have hF:∀y:Vec,y≠0→S=pencil L y →
      (F y).card=4∧F y⊆(T L).filter (S∈dbl L ·) := by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn,card_powerset,c]
      · rfl
      intro R hR Q hQ eq
      have key:∀R∈S.powerset,((L.filter fun j=>0<j ⬝ᵥ y)∪R)∩S=R := by
        intro R hR
        ext j
        simp only [mInt,mem_union,mFil]
        constructor
        · rintro ⟨h | h,jS⟩
          · rw [ey,mem_pencil] at jS; linarith [h.2,jS.2]
          · exact h
        · exact fun h=>⟨Or.inr h,mem_powerset.1 hR h⟩
      rw [← key R hR,← key Q hQ]
      exact congrArg (·∩S) eq
    · intro C hC
      obtain ⟨R,hR,rfl⟩:=mem_image.1 hC
      rw [mem_powerset] at hR
      have sub:(L.filter fun j=>0<j ⬝ᵥ y)∪R⊆L :=
        union_subset (filSub _ _) (hR.trans (ey ▸ filSub _ _))
      have d:S∈dbl L ((L.filter fun j=>0<j ⬝ᵥ y)∪R) := by
        refine mem_dbl.2 ⟨c,y,y0,ey,fun j hj=>?_⟩
        by_cases h:j∈(L.filter fun j=>0<j ⬝ᵥ y)∪R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mFil.1 h).2]
          · have:=hR h; rw [ey,mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have:¬ 0<j ⬝ᵥ y:=fun q=>h (inUnL _ (mFil.2 ⟨hj,q⟩))
          linarith
      exact mFil.2 ⟨dbl_tope good sub d,d⟩
  obtain ⟨a₁,b₁⟩:=hF x x0 e
  obtain ⟨a₂,b₂⟩:=hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis:Disjoint (F x) (F (-x)) := by
    rw [djL]
    intro C h h'
    obtain ⟨R,hR,rfl⟩:=mem_image.1 h
    obtain ⟨Q,hQ,eq⟩:=mem_image.1 h'
    have kS:∀R∈S.powerset,k∉R:=fun R hR h=>by
      have:=mem_powerset.1 hR h; rw [e,mem_pencil] at this; exact kx this.2
    have:=congrArg (k∈·) eq
    simp only [mem_union,mFil,kL,true_and,kS R hR,kS Q hQ,or_false,dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have:=cLe (union_subset b₁ b₂)
  rw [cUnD dis,a₁,a₂] at this
  exact this
lemma sides {L:Finset Vec} (arr:Arrangement L) {l:Vec} (hl:l∈L) :
    ((T L).filter (fl · l∈T L)).card≤4*((vertices L).filter (l∈·)).card := by
  have ne:(L.erase l).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty,erase_eq_empty_iff] at n
    have e:L={l}:=n.resolve_left (ne_empty_of_mem hl)
    have h:=arr.four l hl
    obtain ⟨S,hS⟩:=card_pos.1 (by omega:0<((vertices L).filter (l∈·)).card)
    obtain ⟨n,x,_,rfl⟩:=mem_vertices.1 (mFil.1 hS).1
    have:=cLe (filSub (fun k:Vec=>k ⬝ᵥ x=0) L)
    have c:L.card=1 := by rw [e,card_singleton]
    change 2≤(L.filter fun k:Vec=>k ⬝ᵥ x=0).card at n
    omega
  have h:=line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L),insert_erase hl] at h
  have sub:(T L).filter (fl · l∈T L) ⊆
      topes (L.erase l) (K l)∪(topes (L.erase l) (K l)).image (insert l) := by
    intro C hC
    obtain ⟨hC,hD⟩:=mFil.1 hC
    obtain ⟨s,x,hx⟩:=mem_T.1 hC
    obtain ⟨_,y,hy⟩:=mem_T.1 hD
    have Z:C.erase l∈topes (L.erase l) (K l) := by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l*(l ⬝ᵥ y)) • x+(sg C l*(l ⬝ᵥ x)) • y,?_,fun k hk=>?_⟩
      · rw [mem_K,sg_fl]; simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
      · obtain ⟨kl,kL⟩:=mDel.1 hk
        rw [sg_congr (D:=C) (by simp [kl])]
        have a:=mul_pos (hy l hl) (hx k kL)
        have b:=hy k kL
        rw [sg_fl_ne C kl] at b
        have b:=mul_pos (hx l hl) b
        simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
        linarith
    by_cases c:l∈C
    · exact inUnR _ (mem_image.2 ⟨_,Z,insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact inUnL _ Z
  have a:=cLe sub
  have b:=card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c:=card_image_le (s:=topes (L.erase l) (K l)) (f:=insert l)
  omega
noncomputable def send (L C:Finset Vec) (l:Vec):ℕ :=
  if (walls L C).card=3∧deg L C l=2 then 1 else 0
lemma handshake {L C:Finset Vec} (good:Good L) (hC:C∈T L) :
    ∑l∈walls L C,deg L C l=2*(dbl L C).card := by
  simp only [deg,card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sumK]
  refine sum_congr rfl fun S hS=>?_
  rw [← card_filter,filInt,inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C:Finset Vec} {l:Vec} (h:deg L C l=2) :
    ∃m n,l≠m∧l≠n∧m≠n∧{l,m}∈dbl L C∧{l,n}∈dbl L C := by
  obtain ⟨S,R,ne,e⟩:=card_eq_two.1 h
  have get:∀S∈(dbl L C).filter (l∈·),∃m,l≠m∧S={l,m}∧{l,m}∈dbl L C := by
    intro S h
    obtain ⟨h,lS⟩:=mFil.1 h
    obtain ⟨m,hm⟩:=card_eq_one.1
      (by rw [cDel lS,(mem_dbl.1 h).1]:(S.erase l).card=1)
    have eS:S={l,m} := by rw [← hm,insert_erase lS]
    exact ⟨m,(mDel.1 (hm ▸ mem_singleton_self m)).1.symm,eS,eS ▸ h⟩
  obtain ⟨m,lm,eS,hm⟩:=get S (by rw [e]; simp)
  obtain ⟨n,ln,eR,hn⟩:=get R (by rw [e]; simp)
  exact ⟨m,n,lm,ln,fun q=>ne (by rw [eS,eR,q]),hm,hn⟩
lemma across {L C:Finset Vec} (good:Good L) (hC:C∈T L) {l:Vec} (hl:l∈walls L C)
    (h:send L (fl C l) l=1) :
    ∃m n,l≠m∧l≠n∧m≠n∧{l,m}∈dbl L C∧{l,n}∈dbl L C ∧
      m∈walls L C∧n∈walls L C∧walls L (fl C l)={l,m,n} := by
  have q:(walls L (fl C l)).card=3∧deg L (fl C l) l=2 := by
    by_contra n; simp [send,n] at h
  obtain ⟨m,n,lm,ln,mn,hm,hn⟩:=nbrs (deg_fl L C l ▸ q.2)
  have hD:=(mem_walls.1 hl).2
  refine ⟨m,n,lm,ln,mn,hm,hn,dbl_walls good hC hm (by simp),dbl_walls good hC hn (by simp),
    (subEq ?_ ?_).symm⟩
  · have a:=dbl_walls good hD (dbl_fl hm (by simp:l∈({l,m}:Finset Vec)))
    have b:=dbl_walls good hD (dbl_fl hn (by simp:l∈({l,n}:Finset Vec)))
    intro k hk
    simp only [mem_insert,inSing] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1,card_eq_three.2 ⟨l,m,n,lm,ln,mn,rfl⟩]
lemma adjacent {L C:Finset Vec} (arr:Arrangement L) (hC:C∈T L) (four:(walls L C).card=4)
    {a c:Vec} (ha:a∈walls L C) (hc:c∈walls L C) (ac:a≠c)
    (sa:send L (fl C a) a=1) (sc:send L (fl C c) c=1):{a,c}∈dbl L C := by
  by_contra no
  have cB:(((walls L C).erase a).erase c).card=2 := by
    rw [cDel (mDel.2 ⟨ac.symm,hc⟩),cDel ha,four]
  refine blocked (A:={a,c}) (B:=((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl=>?_) fun b hb=>?_
  · simp only [mem_insert,inSing,mDel]; tauto
  · have go:∀{a c:Vec},a∈walls L C→send L (fl C a) a=1→{a,c}∉dbl L C →
        ∀l∈walls L (fl C a),l=a∨(l≠a∧l≠c∧l∈walls L C) := by
      intro a c ha sa no l hl
      obtain ⟨m,n,am,an,_,hm,hn,wm,wn,e⟩:=across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert,inSing] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm,fun q=>no (q ▸ hm),wm⟩
      · exact Or.inr ⟨an.symm,fun q=>no (q ▸ hn),wn⟩
    simp only [mem_insert,inSing] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha,fun l hl=>(go ha sa no l hl).imp_right fun h=>?_⟩
      simp only [mDel]; tauto
    · refine ⟨hc,fun l hl=>(go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h=>?_⟩
      simp only [mDel]; tauto

theorem cell {L C:Finset Vec} (arr:Arrangement L) (hC:C∈T L) :
    (dbl L C).card+∑ l∈walls L C,send L (fl C l) l+14 ≤
      5*(walls L C).card+∑ l∈walls L C,send L C l := by
  have good:=arr.good
  have three:3≤(walls L C).card := by
    by_contra n
    exact blocked (A:=∅) (B:=walls L C) arr hC (by simp) (by omega) (fun _ h=>Or.inr h)
      (by simp)
  have H:=handshake good hC
  have dl:∀l∈walls L C,deg L C l≤2:=fun l hl=>deg_le good C (mem_walls.1 hl).1
  have recv:∀l,send L (fl C l) l≤ if deg L C l=2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R:=sumLe (s:=walls L C) fun l _=>recv l
  have E₁:∑ l∈walls L C,deg L C l ≤
      ∑l∈walls L C,(1+if deg L C l=2 then 1 else 0) :=
    sumLe fun l hl=>by have:=dl l hl; split_ifs <;> omega
  have E₂:∑ l∈walls L C,2*(if deg L C l=2 then 1 else 0)≤∑ l∈walls L C,deg L C l :=
    sumLe fun l _=>by split_ifs <;> omega
  have E₃:∑ l∈walls L C,(if deg L C l=2 then 1 else 0)≤∑ _l∈walls L C,1 :=
    sumLe fun l _=>by split_ifs <;> omega
  rw [sumAdd,← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄:=sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri:(walls L C).card=3
  · have s:∑ l∈walls L C,send L C l=∑ l∈walls L C,if deg L C l=2 then 1 else 0 :=
      sum_congr rfl fun l _=>by simp [send,tri]
    have r:∑ l∈walls L C,send L (fl C l) l=0 := by
      refine sum_eq_zero fun l hl=>?_
      by_contra n
      have one:send L (fl C l) l=1 := by
        have:=recv l; split_ifs at this <;> omega
      obtain ⟨m,k,lm,lk,mk,_,_,wm,wk,e⟩:=across good hC hl one
      refine blocked (A:={l}) (B:=(walls L C).erase l) arr hC (by simp)
        (by rw [cDel hl,tri]) (fun j hj=>?_) fun a ha=>?_
      · simp only [inSing,mDel]; tauto
      · rw [inSing] at ha
        subst ha
        refine ⟨hl,fun j hj=>?_⟩
        rw [e] at hj
        simp only [mem_insert,inSing] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mDel.2 ⟨lm.symm,wm⟩)
        · exact Or.inr (mDel.2 ⟨lk.symm,wk⟩)
    omega
  by_cases quad:(walls L C).card=4
  · suffices (dbl L C).card+∑ l∈walls L C,send L (fl C l) l≤6 by omega
    by_contra big
    have d4:(dbl L C).card=4 := by omega
    have card:∑ l∈walls L C,send L (fl C l) l =
        ((walls L C).filter fun l=>send L (fl C l) l=1).card := by
      rw [card_filter]
      refine sum_congr rfl fun l _=>?_
      have:=recv l; split_ifs at*<;> omega
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=two_lt_card.1
      (by omega:2<((walls L C).filter fun l=>send L (fl C l) l=1).card)
    rw [mFil] at ha hb hc
    have hab:=adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac:=adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc:=adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S,hS,nS⟩:=exists_mem_notMem_of_card_lt_card
      (s:={{a,b},{a,c},{b,c}}) (t:=dbl L C) (by
        have:=card_le_three (a:=({a,b}:Finset Vec)) (b:={a,c}) (c:={b,c}); omega)
    simp only [mem_insert,inSing,not_or] at nS
    have c2:=(mem_dbl.1 hS).1
    have full:∀{p q r:Vec},p∈walls L C→q≠r→p≠q→p≠r→{p,q}∈dbl L C →
        {p,r}∈dbl L C→S≠{p,q}→S≠{p,r}→p∉S := by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have:=dl p hp
      have:({{p,q},{p,r},S}:Finset (Finset Vec))⊆(dbl L C).filter (p∈·) := by
        intro R hR
        simp only [mem_insert,inSing] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have:=cLe this
      rw [card_eq_three.2 ⟨_,_,_,fun h=>?_,n₁.symm,n₂.symm,rfl⟩] at this
      · unfold deg at *; omega
      · have:q∈({p,r}:Finset Vec):=h ▸ (by simp)
        simp only [mem_insert,inSing] at this
        exact this.elim pq.symm qr
    have na:=full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb:=full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc:=full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub:S⊆(((walls L C).erase a).erase b).erase c := by
      intro k hk
      simp only [mDel]
      exact ⟨fun e=>nc (e ▸ hk),fun e=>nb (e ▸ hk),fun e=>na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have:=cLe sub
    rw [cDel (by simp [mDel,ac.symm,bc.symm,hc.1]),
      cDel (by simp [mDel,ab.symm,hb.1]),cDel ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix

theorem faceInequality:FaceInequality := by
  intro L arr
  have good:=arr.good
  have loc:=sumLe fun C (hC:C∈T L)=>cell arr hC
  simp only [sumAdd,sumK,smul_eq_mul,← mul_sum] at loc
  have swap:∑ C∈T L,∑ l∈walls L C,send L (fl C l) l =
      ∑C∈T L,∑ l∈walls L C,send L C l := by
    simp only [walls,sum_filter]
    rw [sum_comm,sum_comm (s:=T L)]
    refine sum_congr rfl fun l _=>?_
    rw [← sum_filter,← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _=>fl_fl _ _) (fun _ _=>fl_fl _ _)
      fun _ _=>rfl <;>
    · intro C hC
      rw [mFil] at hC ⊢
      exact ⟨hC.2,by rw [fl_fl]; exact hC.1⟩
  have E:(T L).card=_:=euler arr.nonempty good
  have W:∑ C∈T L,(walls L C).card≤4*∑ S∈vertices L,S.card := by
    calc _=∑ l∈L,((T L).filter (fl · l∈T L)).card := by
          simp only [walls,card_filter]; exact sum_comm
      _≤∑ l∈L,4*((vertices L).filter (l∈·)).card:=sumLe fun l hl=>sides arr hl
      _=_ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS=>?_
          obtain ⟨_,x,_,rfl⟩:=mem_vertices.1 hS
          rw [← card_filter,filInt,
            inter_eq_right.2 (show pencil L x⊆L from filSub _ _)]
  have D:8*((vertices L).filter (·.card=2)).card≤∑ C∈T L,(dbl L C).card := by
    calc _=∑ S∈(vertices L).filter (·.card=2),8 := by
          rw [sumK,smul_eq_mul,mul_comm]
      _≤∑ S∈(vertices L).filter (·.card=2),((T L).filter (S∈dbl L ·)).card :=
          sumLe fun S hS=>eight arr (mFil.1 hS).1 (mFil.1 hS).2
      _≤∑ S∈vertices L,((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum_of_subset (filSub _ _)
      _=_ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _=>?_
          rw [← card_filter,filInt,
            inter_eq_right.2 (show dbl L C⊆vertices L from filSub _ _)]
  have V:∑ S∈vertices L,(S.card - 1)+(vertices L).card=∑ S∈vertices L,S.card := by
    rw [card_eq_sum_ones,← sumAdd]
    exact sum_congr rfl fun S hS=>Nat.sub_add_cancel (by have:=(mem_vertices.1 hS).1; omega)
  have key:∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) =
      7*(vertices L).card - 2*((∑ S∈vertices L,S.card:ℕ):ℤ)
        - 2*(((vertices L).filter (·.card=2)).card:ℤ) := by
    rw [card_filter,card_eq_sum_ones]
    push_cast
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun S hS=>?_
    have:=(mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key]
  omega
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def Distinct (L:Finset Vec):Prop :=
  ∀l∈L,∀m∈L,l≠m→LinearIndependent ℝ ![l,m]

theorem zero_iff_cross {l m x:Vec} (ind:LinearIndependent ℝ ![l,m]) (nx:x≠0)
    (hl:l ⬝ᵥ x=0) (hm:m ⬝ᵥ x=0) (k:Vec):k ⬝ᵥ x=0↔k ⬝ᵥ (l ⨯₃ m)=0 := by
  have nc:=crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z:x ⨯₃ (l ⨯₃ m)=0 := by
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm x m,hl,hm,zero_smul,zero_smul,
      sub_zero]
  have e:=cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z,map_zero,dotProduct_comm x k] at e
  have e:=(sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h,zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc

theorem pencil_unique {L:Finset Vec} (dis:Distinct L) {x y l m:Vec} (nx:x≠0)
    (ny:y≠0) (ne:l≠m) (lx:l∈pencil L x) (mx:m∈pencil L x)
    (ly:l∈pencil L y) (my:m∈pencil L y):pencil L x=pencil L y := by
  simp only [pencil,mFil] at lx mx ly my
  have ind:=dis l lx.1 m mx.1 ne
  exact filter_congr fun k _=>(zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm

theorem pencil_vertex {L:Finset Vec} {x:Vec} (nx:x≠0) (two:2≤(pencil L x).card) :
    pencil L x∈vertices L :=
  mFil.mpr ⟨mem_powerset.mpr (filSub _ _),two,x,nx,rfl⟩

theorem joined {L:Finset Vec} (dis:Distinct L) {l m:Vec} (hl:l∈L) (hm:m∈L)
    (ne:l≠m):∃S∈vertices L,l∈S∧m∈S := by
  have a:l∈pencil L (l ⨯₃ m):=mFil.mpr ⟨hl,dot_self_cross l m⟩
  have b:m∈pencil L (l ⨯₃ m):=mFil.mpr ⟨hm,dot_cross_self l m⟩
  exact ⟨_,pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l,a,m,b,ne⟩),a,b⟩

theorem pair_count {L:Finset Vec} (dis:Distinct L) :
    ∑S∈vertices L,S.card*S.card≤ L.card*L.card - L.card+∑ S∈vertices L,S.card := by
  have d:(vertices L:Set (Finset Vec)).PairwiseDisjoint offDiag := by
    intro S hS T hT ne
    refine djL.mpr fun p ps pt=>ne ?_
    obtain ⟨_,_,x,nx,rfl⟩:=mFil.mp hS
    obtain ⟨_,_,y,ny,rfl⟩:=mFil.mp hT
    rw [mem_offDiag] at ps pt
    exact XMGascaBudget.pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub:(vertices L).biUnion offDiag⊆L.offDiag := by
    intro p hp
    obtain ⟨S,hS,hp⟩:=mBi.mp hp
    have s:=mem_powerset.mp (mFil.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1,s hp.2.1,hp.2.2⟩
  have c:=cLe sub
  rw [card_biUnion d,offDiag_card] at c
  have e:∑ S∈vertices L,S.card*S.card =
      ∑S∈vertices L,S.offDiag.card+∑ S∈vertices L,S.card := by
    rw [← sumAdd]
    exact sum_congr rfl fun S _=>by
      rw [offDiag_card,Nat.sub_add_cancel (Nat.le_mul_self _)]
  omega
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
def nodeForm (p:Point):Vec:=![p.1,p.2,1]
def lineForm (u:Equation):Vec:=![u.1,u.2.1,u.2.2]

theorem nodeForm_ne (p:Point):nodeForm p≠0:=fun h=>one_ne_zero (congrFun h 2)

theorem lineForm_node (u:Equation) (p:Point):lineForm u ⬝ᵥ nodeForm p=0↔through u p := by
  simp [lineForm,nodeForm,through,add_assoc]
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def weight (r:ℕ):=penalty r+74*indicator 8 r

theorem weightedEight (face:FaceInequality) {L:Finset Vec} (dis:Distinct L)
    (big:23≤ L.card) (cap:∀x:Vec,x≠0→(pencil L x).card≤8) :
    ∑S∈vertices L,weight S.card+14+L.card≤ L.card*L.card := by
  have size:∀S∈vertices L,2≤ S.card∧S.card≤8 := by
    intro S hS
    obtain ⟨_,two,x,nx,rfl⟩:=mFil.mp hS
    exact ⟨two,cap x nx⟩
  have arr:Arrangement L := by
    refine ⟨card_pos.mp (by omega),fun l hl=>?_,dis,fun l hl=>?_⟩
    · obtain ⟨m,hm,ne⟩:=exists_mem_ne (by omega:1<L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub:L.erase l⊆((vertices L).filter fun S=>l∈S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne,hm⟩:=mDel.mp hm
        obtain ⟨S,hS,ls,ms⟩:=joined dis hl hm ne.symm
        exact mBi.mpr ⟨S,mFil.mpr ⟨hS,ls⟩,mDel.mpr ⟨ne,ms⟩⟩
      have c:=(cLe sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS=>by
        have:=size S (mFil.mp hS).1
        rw [cDel (mFil.mp hS).2]
        omega)
      rw [cDel hl] at c
      omega
  have f:=face L arr
  have e:2*∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) +
      ∑S∈vertices L,(weight S.card:ℤ)+∑ S∈vertices L,(S.card:ℤ) =
      ∑S∈vertices L,(S.card:ℤ)*S.card := by
    rw [mul_sum,← sumAdd,← sumAdd]
    refine sum_congr rfl fun S hS=>?_
    obtain ⟨lo,hi⟩:=size S hS
    generalize S.card=j at lo hi
    interval_cases j <;> norm_num [weight,penalty,indicator]
  have p:=pair_count dis
  have q:=Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p,e,f]

theorem indexedEight {ι:Type*} {I:Finset ι} {f:ι→Finset Vec} {V:Finset (Finset Vec)}
    (mem:∀i∈I,2≤(f i).card→f i∈V)
    (inj:∀i∈I,∀j∈I,2≤(f i).card→f i=f j→i=j) :
    ∑i∈I,weight (f i).card≤∑ S∈V,weight S.card := by
  have e:∑ i∈I,weight (f i).card =
      ∑i∈I.filter (fun i=>2≤(f i).card),weight (f i).card := by
    refine (sum_filter_of_ne fun i _ ne=>?_).symm
    by_contra lt
    have:(f i).card<2:=not_le.mp lt
    generalize (f i).card=j at this ne
    interval_cases j <;> exact ne (by decide)
  have im:∑ S∈(I.filter fun i=>2≤(f i).card).image f,weight S.card =
      ∑i∈I.filter (fun i=>2≤(f i).card),weight (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mFil.mp hi).1 j (mFil.mp hj).1 (mFil.mp hi).2 eq
  rw [e,← im]
  refine sum_le_sum_of_subset fun S hS=>?_
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hS
  exact mem i (mFil.mp hi).1 (mFil.mp hi).2
end XMGascaBudget
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix

theorem through_eight {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    (S:Finset (Finset Point))
    (good:∀l∈S,IsLine A l∧x∈l∧5≤ l.card) :
    S.card≤8 := by
  have dis:(S:Set (Finset Point)).PairwiseDisjoint (fun l=>l.erase x) := by
    intro a ha b hb ne
    apply djL.mpr
    intro y hy gy
    have e:=(good a ha).1.overlap (good b hb).1 ne
    exact (mDel.mp hy).1 ((card_le_one.mp e) y
      (mInt.mpr ⟨(mDel.mp hy).2,(mDel.mp gy).2⟩)
      x (mInt.mpr ⟨(good a ha).2.1,(good b hb).2.1⟩))
  have sub:(S.biUnion fun l=>l.erase x)⊆A.erase x := by
    intro y hy
    obtain ⟨l,hl,hy⟩:=mBi.mp hy
    obtain ⟨ne,m⟩:=mDel.mp hy
    exact mDel.mpr ⟨ne,(good l hl).1.sub m⟩
  have k:=cLe sub
  rw [card_biUnion dis,cDel hx,h.1] at k
  have low:∀l∈S,4≤(l.erase x).card := by
    intro l hl
    rw [cDel (good l hl).2.1]
    have:=(good l hl).2.2
    omega
  have v:=sumLe low
  rw [sumK,smul_eq_mul] at v
  omega

theorem dual_eight {A:Finset Point} (h:IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card) :
    (∀p∈A,valency T p≤8) ∧
    (∑ p∈A,weight (valency T p))+14+T.card≤ T.card*T.card := by
  have ex:∀l:Finset Point,∃v:Vec,l∈T→∀p∈A,v ⬝ᵥ nodeForm p=0↔p∈l := by
    intro l
    by_cases hl:l∈T
    · obtain ⟨u,_,e⟩:=(good l hl).1
      refine ⟨lineForm u,fun _ p hp=>?_⟩
      rw [lineForm_node,e,lineSet,mFil,and_iff_right hp]
    · exact ⟨0,fun k=>absurd k hl⟩
  choose v hv using ex
  have ind:∀l∈T,∀k∈T,l≠k→LinearIndependent ℝ ![v l,v k] := by
    intro l hl k hk ne
    have key:∀l∈T,∀k∈T,l≠k→∀a b:ℝ,a • v l+b • v k=0→b=0 := by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap:=(good l hl).1.overlap (good k hk).1 ne
      have low:=(good l hl).2
      have sub:l⊆l∩k := by
        intro p hp
        refine mInt.mpr ⟨hp,?_⟩
        have pa:=(good l hl).1.sub hp
        have s:=congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct,smul_dotProduct,zero_dotProduct,(hv l hl p pa).mpr hp,
          smul_zero,zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have:=cLe sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z=>⟨key k hk l hl ne.symm b a (by rwa [add_comm]),key l hl k hk ne a b z⟩
  have inj:Set.InjOn v T := by
    intro l hl k hk e
    by_contra ne
    have i:=ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁:=0) (a₂:=1) rfl) (by decide)
  have dis:Distinct (T.image v) := by
    intro a ha b hb ne
    obtain ⟨l,hl,rfl⟩:=mem_image.mp ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    exact ind l hl k hk fun e=>ne (congrArg v e)
  have size:(T.image v).card=T.card:=card_image_of_injOn inj
  have pen:∀x,(pencil (T.image v) x).card=(T.filter fun l=>v l ⬝ᵥ x=0).card := by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl=>(mFil.mp hl).1)
  have node:∀p∈A,(pencil (T.image v) (nodeForm p)).card=valency T p := by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl=>hv l hl p hp)
  have seven:∀p∈A,valency T p≤8:=fun p hp=>through_eight h hp _ fun l hl=>by
    obtain ⟨hl,pl⟩:=mFil.mp hl
    exact ⟨(good l hl).1,pl,(good l hl).2⟩
  have w:=weightedEight XMGascaArr.faceInequality dis (by omega) (by
    intro x nx
    by_cases d:∃l∈T,∃k∈T,l≠k∧v l ⬝ᵥ x=0∧v k ⬝ᵥ x=0∧∃p,p∈l∧p∈k
    · obtain ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩:=d
      have pa:=(good l hl).1.sub pl
      have e:pencil (T.image v) x=pencil (T.image v) (nodeForm p) :=
        XMGascaBudget.pencil_unique dis nx (nodeForm_ne p) (fun e=>ne (inj hl hk e))
          (mFil.mpr ⟨mem_image_of_mem v hl,lx⟩) (mFil.mpr ⟨mem_image_of_mem v hk,kx⟩)
          (mFil.mpr ⟨mem_image_of_mem v hl,(hv l hl p pa).mpr pl⟩)
          (mFil.mpr ⟨mem_image_of_mem v hk,(hv k hk p pa).mpr pk⟩)
      rw [e,node p pa]
      exact seven p pa
    · have pd:((T.filter fun l=>v l ⬝ᵥ x=0:Finset _) :
          Set (Finset Point)).PairwiseDisjoint id := by
        intro l hl k hk ne
        obtain ⟨hl,lx⟩:=mFil.mp hl
        obtain ⟨hk,kx⟩:=mFil.mp hk
        exact djL.mpr fun p pl pk=>d ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩
      have c:=cLe (biUnion_subset.mpr fun l hl =>
        (good l (mFil.mp hl).1).1.sub:(T.filter fun l=>v l ⬝ᵥ x=0).biUnion id⊆A)
      rw [card_biUnion pd,h.1] at c
      have low:=sumLe (s:=T.filter fun l=>v l ⬝ᵥ x=0)
        (fun l hl=>(good l (mFil.mp hl).1).2)
      rw [sumK,smul_eq_mul] at low
      rw [pen]
      simp only [id_eq] at c
      omega)
  have i:=indexedEight (I:=A) (f:=fun p=>pencil (T.image v) (nodeForm p))
    (V:=vertices (T.image v)) (fun p _ two=>pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e=>by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l,hl,k,hk,lk⟩:=one_lt_card.mp two
      have other:∀m∈T,p∈m→q∈m := by
        intro m hm pm
        have a:v m∈pencil (T.image v) (nodeForm p) :=
          mFil.mpr ⟨mem_image_of_mem v hm,(hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mFil.mp a).2
      obtain ⟨hl,pl⟩:=mFil.mp hl
      obtain ⟨hk,pk⟩:=mFil.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mInt.mpr ⟨pl,pk⟩) q (mInt.mpr ⟨other l hl pl,other k hk pk⟩)))
  rw [sum_congr rfl fun p hp=>by rw [node p hp]] at i
  rw [size] at w
  exact ⟨seven,by omega⟩
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget

theorem tangent_twelve {A:Finset Point} (h:IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card) :
    12*(∑ l∈T,l.card)+14+T.card≤ T.card*T.card+1224 ∧
    (12*(∑ l∈T,l.card)+14+T.card=T.card*T.card+1224 →
      ∀p∈A,valency T p=4∨valency T p=5) := by
  obtain ⟨cap,face⟩:=dual_eight h good many
  have total:∑ x∈A,valency T x=∑ l∈T,l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have bound (p) (hp:p∈A):12*valency T p≤34+weight (valency T p) := by
    have b:=cap p hp
    generalize valency T p=j at *
    interval_cases j <;> decide
  constructor
  · have s:=sumLe bound
    rw [← mul_sum,total,sumAdd,sumK,h.1,smul_eq_mul] at s
    omega
  · intro e p hp
    by_contra! bad
    have strict:12*valency T p<34+weight (valency T p) := by
      have b:=cap p hp
      generalize valency T p=j at bad b ⊢
      interval_cases j <;> first | decide | omega
    have s:=sum_lt_sum bound ⟨p,hp,strict⟩
    rw [← mul_sum,total,sumAdd,sumK,h.1,smul_eq_mul] at s
    omega

theorem extend_rich {A:Finset Point} (h:IsGC 7 A)
    {C E F:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (five:∀l∈F,IsLine A l∧l.card=5∧l∉C)
    (size:3≤ E.card+F.card) :
    let d:=20+E.card+F.card
    let N:=(∑ l∈C,l.card)+6*E.card+5*F.card
    12*N+14+d≤ d*d+1224 ∧
    (12*N+14+d=d*d+1224 →
      ∀p∈A,valency (C∪E∪F) p=4∨valency (C∪E∪F) p=5) := by
  intro d N
  have good:∀l∈C∪E∪F,IsLine A l∧5≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with h1|h1
    · rcases mem_union.mp h1 with h2|h2
      · exact car l h2
      · exact ⟨(six l h2).1,by rw [(six l h2).2.1]; decide⟩
    · exact ⟨(five l h1).1,(five l h1).2.1.ge⟩
  have ce:Disjoint C E:=djL.mpr fun l hl el=>(six l el).2.2 hl
  have cf:Disjoint (C∪E) F := by
    apply djL.mpr
    intro l hl fl
    rcases mem_union.mp hl with l1|l2
    · exact (five l fl).2.2 l1
    · have:=(five l fl).2.1
      have:=(six l l2).2.1
      omega
  have sn:(C∪E∪F).card=d := by
    rw [cUnD cf,cUnD ce,many]
  have ss:(∑ l∈C∪E∪F,l.card)=N := by
    have a:(∑ l∈E,l.card)=6*E.card := by
      rw [sum_congr rfl (g:=fun _=>6) (fun l hl=>(six l hl).2.1),
        sumK,smul_eq_mul,mul_comm]
    have b:(∑ l∈F,l.card)=5*F.card := by
      rw [sum_congr rfl (g:=fun _=>5) (fun l hl=>(five l hl).2.1),
        sumK,smul_eq_mul,mul_comm]
    rw [sum_union cf,sum_union ce,a,b]
  have r:=tangent_twelve h good (by rw [sn]; unfold d; omega)
  rwa [sn,ss] at r

theorem rich_profiles {A:Finset Point} (h:IsGC 7 A)
    {C E F:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (five:∀l∈F,IsLine A l∧l.card=5∧l∉C)
    {t:ℕ} (total:∑ l∈C,l.card=120+t) (small:t≤3) :
    E.card≤5∧t+E.card≤6 ∧
    (6≤ t+E.card→E.card+F.card≤4) ∧
    (5≤ t+E.card→E.card+F.card≤6) ∧
    (4≤ t+E.card→E.card+F.card≤7) ∧
    (t+E.card=5→E.card+F.card=6 →
      ∀p∈A,valency (C∪E∪F) p=4∨valency (C∪E∪F) p=5) := by
  have run (i j:ℕ) (le:i≤ E.card) (lf:j≤ F.card) (lo:3≤ i+j) :
      12*(120+t+6*i+5*j)+14+(20+i+j)≤(20+i+j)*(20+i+j)+1224 := by
    obtain ⟨U,u,us⟩:=exists_subset_card_eq le
    obtain ⟨V,v,vs⟩:=exists_subset_card_eq lf
    have a:=(extend_rich h car many (E:=U) (F:=V)
      (fun l hl=>six l (u hl)) (fun l hl=>five l (v hl)) (by omega)).1
    rwa [us,vs,total] at a
  have test (n:ℕ) (lo:3≤ n) (len:E.card≤ n) (le:n≤ E.card+F.card) :
      12*(120+t+E.card+5*n)+14+(20+n)≤(20+n)*(20+n)+1224 := by
    have a:=run E.card (n-E.card) le_rfl (by omega) (by omega)
    rw [show 20+E.card+(n-E.card)=20+n by omega] at a
    omega
  have m:E.card≤5 := by
    by_contra! no
    have:=run 6 0 (by omega) (by omega) (by decide)
    omega
  have s:t+E.card≤6 := by
    by_contra! no
    by_cases e:E.card=5
    · have:=run 5 0 (by omega) (by omega) (by decide)
      omega
    have:=run 4 0 (by omega) (by omega) (by decide)
    omega
  refine ⟨m,s,?_,?_,?_,?_⟩
  · intro big
    by_contra! no
    have:=test 5 (by decide) m no
    omega
  · intro big
    by_contra! no
    have:=test 7 (by decide) (by omega) no
    omega
  · intro big
    by_contra! no
    have:=test 8 (by decide) (by omega) no
    omega
  · intro paid size
    apply (extend_rich h car many six five (by omega)).2
    rw [total,show 20+E.card+F.card=26 by omega]
    omega
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget

theorem inc_paid (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0) := by
  have w:12*(c+b)+2*((4-(c+b))+((c+b)-5))≤34+weight (c+b) := by
    generalize c+b=d at cap ⊢
    interval_cases d <;> decide
  split_ifs <;> grind
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM

theorem inc_family_bound {A U:Finset Point}
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ua:U⊆A) (grid:∀R∈G,(R.biUnion id∩U).card≤24) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    (∀p∈A,3≤ valency (G.biUnion id) p) ∧
    (∀p∈Z,4≤ valency (G.biUnion id) p) ∧
    3*U.card+(U∩Z).card≤96 := by
  intro Z
  let v (p:Point):=(G.filter fun R=>p∈R.biUnion id).card
  have car (p:Point):v p≤ valency (G.biUnion id) p := by
    unfold v valency
    rw [filter_biUnion,card_biUnion]
    · rw [card_filter]
      refine sumLe fun R _=>?_
      split
      · rename_i mem
        obtain ⟨l,hl,pl⟩:=mBi.mp mem
        exact card_pos.mpr ⟨l,mFil.mpr ⟨hl,pl⟩⟩
      · exact Nat.zero_le _
    · intro R hr Q hq ne
      exact (sep R hr Q hq ne).mono (filSub ..) (filSub ..)
  have low (p) (hp:p∈A):3+(if p∈Z then 1 else 0)≤ v p := by
    let W:=G.filter fun R=>p∉R.biUnion id
    have cnt:v p+W.card=4:=(card_filter_add_card_filter_not ..).trans g
    have miss (R) (hr:R∈W):p∈A \ R.biUnion id:=mDiff.mpr ⟨hp,(mFil.mp hr).2⟩
    split
    · rename_i pz
      have e:W=∅:=eq_empty_of_forall_notMem fun R hr =>
        (mDiff.mp pz).2 (mBi.mpr ⟨R,(mFil.mp hr).1,miss R hr⟩)
      rw [e,card_empty] at cnt
      omega
    have s:W.card≤1 := by
      refine card_le_one.mpr fun R hr Q hq=>?_
      by_contra ne
      exact djL.mp (apart R (mFil.mp hr).1 Q (mFil.mp hq).1 ne)
        (miss R hr) (miss Q hq)
    omega
  refine ⟨fun p hp=>le_trans (by have:=low p hp; omega:3≤ v p) (car p),?_,?_⟩
  · intro p hp
    have:=low p (mDiff.mp hp).1
    rw [if_pos hp] at this
    exact this.trans (car p)
  · have bound:=sumLe fun p hp=>low p (ua hp)
    rw [sumAdd,sumK,smul_eq_mul,← sum_filter,filInt] at bound
    have all:∑ p∈U,v p=∑ R∈G,(R.biUnion id∩U).card := by
      unfold v
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R _=>?_
      rw [← sum_filter]
      rw [filInt,sumK,smul_eq_mul,mul_one,inter_comm]
    simp only [sumK,smul_eq_mul,mul_one,all] at bound
    have total:=sumLe grid
    rw [sumK,smul_eq_mul,g] at total
    omega
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
end OMA.S_g_gasca_maeztu_7.XM
end
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
    {E:Finset (Finset Point)}

theorem ext_pairs_def (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:Z=A \ G.biUnion (fun R=>A \ R.biUnion id))
    (ee:E=linesOf A 6 \ G.biUnion id) (ne:E.card=5) :
    ((G.biUnion id ×ˢ E).filter (fun p=>Disjoint p.1 p.2)).card+(∑ t∈E,(t∩Z).card)≤10 := by
  have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  let C:=G.biUnion id
  have many:C.card=20 := by
    unfold C
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>5) fun R hR=>(good R hR).2.1,
      sumK,smul_eq_mul,g]
  have extL (t) (ht:t∈E):IsLine A t∧t.card=6∧t∉C := by
    rw [ee] at ht
    obtain ⟨mem,no⟩:=mDiff.mp ht
    exact ⟨trace_mem.mp (mFil.mp mem).1,(mFil.mp mem).2,no⟩
  obtain ⟨base,zbase,_⟩:=inc_family_bound (A:=A) (U:=∅) g sep apart
    (empty_subset _) (by simp)
  rw [← core] at zbase
  have low (t) (ht:t∈E):18+(t∩Z).card≤∑ l∈C,(l∩t).card := by
    have vals (x) (hx:x∈t):3+(if x∈Z then 1 else 0)≤ valency C x := by
      split
      · exact zbase x ‹x∈Z›
      · exact base x ((extL t ht).1.sub hx)
    have v:=sumLe vals
    unfold valency at v
    rw [sumAdd,sumK,smul_eq_mul,(extL t ht).2.1,← sum_filter,
      filInt,sumK,smul_eq_mul,mul_one,FourFam.occ] at v
    exact v
  have h:=sumLe low
  rw [sumAdd,sumK,smul_eq_mul,ne,sum_comm] at h
  have upper:∑ p∈C ×ˢ E,(p.1∩p.2).card+((C ×ˢ E).filter
      (fun p=>Disjoint p.1 p.2)).card≤(C ×ˢ E).card := by
    rw [card_filter,← sumAdd,card_eq_sum_ones]
    refine sumLe fun p hp=>?_
    obtain ⟨hl,ht⟩:=mem_product.mp hp
    split
    · rename_i d
      rw [disjoint_iff_inter_eq_empty.mp d,card_empty]
    · obtain ⟨R,hr,r⟩:=mBi.mp hl
      have n:p.1≠p.2:=fun e=>(extL p.2 ht).2.2 (e ▸ hl)
      exact ((good R hr).1 p.1 r).overlap (extL p.2 ht).1 n
  rw [sum_product,card_product,many,ne] at upper
  change (∑ l∈C,∑ t∈E,(l∩t).card)+((C ×ˢ E).filter (fun p=>Disjoint p.1 p.2)).card≤20*5 at upper
  change ((C ×ˢ E).filter (fun p=>Disjoint p.1 p.2)).card+(∑ t∈E,(t∩Z).card)≤10
  omega
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
def NoQuad150:Prop :=
  ∀{A:Finset Point},IsGC 7 A→∀{T:Finset (Finset Point)},
    (∀l∈T,IsLine A l∧5≤ l.card)→23≤ T.card →
    T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card →
    (∀p∈A,3≤ valency T p)→(∑ l∈T,l.card)=150→False
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem indexed_quad {ι:Type*} {I:Finset ι} {f:ι→Finset Vec} {V:Finset (Finset Vec)}
    (mem:∀i∈I,2≤(f i).card→f i∈V)
    (inj:∀i∈I,∀j∈I,2≤(f i).card→f i=f j→i=j)
    (three:∀i∈I,3≤(f i).card)
    (lim:∀S∈V,2≤ S.card∧S.card≤8) :
    (∑ i∈I,weight (f i).card)≤∑ S∈V,weight S.card ∧
    ((∑ i∈I,weight (f i).card)=∑ S∈V,weight S.card →
      V.card=I.card+(V.filter (·.card=2)).card ∧
      (∑ S∈V,S.card)=(∑ i∈I,(f i).card)+2*(V.filter (·.card=2)).card) := by
  have two (i) (hi:i∈I):2≤(f i).card:=le_trans (by decide:2≤3) (three i hi)
  have inc:I.image f⊆V := by
    intro S hs
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
    exact mem i hi (two i hi)
  have on:Set.InjOn f I:=fun i hi j hj=>inj i hi j hj (two i hi)
  have b:=sum_sdiff inc (f:=fun S=>weight S.card)
  rw [sum_image on] at b
  refine ⟨by omega,?_⟩
  intro eq
  have small:∑ S∈V \ I.image f,weight S.card=0 := by omega
  have all:∀S∈V \ I.image f,S.card=2 := by
    intro S hs
    have z:weight S.card=0:=(sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)).mp small S hs
    obtain ⟨lo,hi⟩:=lim S (mDiff.mp hs).1
    generalize S.card=n at lo hi z ⊢
    interval_cases n <;> first | rfl | contradiction
  have c:=sum_sdiff inc (f:=fun S=>S.card)
  rw [sum_image on,sum_congr rfl all,sumK,smul_eq_mul] at c
  have d:V.filter (·.card=2)=V \ I.image f := by
    ext S
    constructor
    · intro hS
      obtain ⟨hs,sz⟩:=mFil.mp hS
      refine mDiff.mpr ⟨hs,?_⟩
      intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      have:=three i hi
      omega
    · intro hs
      exact mFil.mpr ⟨(mDiff.mp hs).1,all S hs⟩
  rw [d]
  have n:=card_sdiff_add_card_eq_card inc
  rw [card_image_of_injOn on] at n
  omega

theorem dual_quad_aux (weighted_quad:∀{L:Finset Vec},Distinct L →
      23≤ L.card→(∀x:Vec,x≠0→(pencil L x).card≤8) →
      ∑S∈vertices L,weight S.card+14+L.card≤ L.card*L.card ∧
      (∑ S∈vertices L,weight S.card+14+L.card=L.card*L.card →
        7*(vertices L).card=7+2*(∑ S∈vertices L,S.card) +
          2*((vertices L).filter (·.card=2)).card ∧
        8∣2*((vertices L).filter (·.card=2)).card+1 - (vertices L).card))
     {A:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card)
    (paid:T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card)
    (sat:∀p∈A,3≤ valency T p) (total:(∑ l∈T,l.card)=150):False := by
  have ex:∀l:Finset Point,∃v:Vec,l∈T→∀p∈A,v ⬝ᵥ nodeForm p=0↔p∈l := by
    intro l
    by_cases hl:l∈T
    · obtain ⟨u,_,e⟩:=(good l hl).1
      refine ⟨lineForm u,fun _ p hp=>?_⟩
      rw [lineForm_node,e,lineSet,mFil,and_iff_right hp]
    · exact ⟨0,fun k=>absurd k hl⟩
  choose v hv using ex
  have ind:∀l∈T,∀k∈T,l≠k→LinearIndependent ℝ ![v l,v k] := by
    intro l hl k hk ne
    have key:∀l∈T,∀k∈T,l≠k→∀a b:ℝ,a • v l+b • v k=0→b=0 := by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap:=(good l hl).1.overlap (good k hk).1 ne
      have low:=(good l hl).2
      have sub:l⊆l∩k := by
        intro p hp
        refine mInt.mpr ⟨hp,?_⟩
        have pa:=(good l hl).1.sub hp
        have s:=congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct,smul_dotProduct,zero_dotProduct,(hv l hl p pa).mpr hp,
          smul_zero,zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have:=cLe sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z=>⟨key k hk l hl ne.symm b a (by rwa [add_comm]),key l hl k hk ne a b z⟩
  have inj:Set.InjOn v T := by
    intro l hl k hk e
    by_contra ne
    have i:=ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁:=0) (a₂:=1) rfl) (by decide)
  have dis:Distinct (T.image v) := by
    intro a ha b hb ne
    obtain ⟨l,hl,rfl⟩:=mem_image.mp ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    exact ind l hl k hk fun e=>ne (congrArg v e)
  have size:(T.image v).card=T.card:=card_image_of_injOn inj
  have pen:∀x,(pencil (T.image v) x).card=(T.filter fun l=>v l ⬝ᵥ x=0).card := by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl=>(mFil.mp hl).1)
  have node:∀p∈A,(pencil (T.image v) (nodeForm p)).card=valency T p := by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl=>hv l hl p hp)
  have seven:∀p∈A,valency T p≤8:=fun p hp=>through_eight h hp _ fun l hl=>by
    obtain ⟨hl,pl⟩:=mFil.mp hl
    exact ⟨(good l hl).1,pl,(good l hl).2⟩
  have cap:∀x:Vec,x≠0→(pencil (T.image v) x).card≤8 := by
    intro x nx
    by_cases d:∃l∈T,∃k∈T,l≠k∧v l ⬝ᵥ x=0∧v k ⬝ᵥ x=0∧∃p,p∈l∧p∈k
    · obtain ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩:=d
      have pa:=(good l hl).1.sub pl
      have e:pencil (T.image v) x=pencil (T.image v) (nodeForm p) :=
        XMGascaBudget.pencil_unique dis nx (nodeForm_ne p) (fun e=>ne (inj hl hk e))
          (mFil.mpr ⟨mem_image_of_mem v hl,lx⟩) (mFil.mpr ⟨mem_image_of_mem v hk,kx⟩)
          (mFil.mpr ⟨mem_image_of_mem v hl,(hv l hl p pa).mpr pl⟩)
          (mFil.mpr ⟨mem_image_of_mem v hk,(hv k hk p pa).mpr pk⟩)
      rw [e,node p pa]
      exact seven p pa
    · have pd:((T.filter fun l=>v l ⬝ᵥ x=0:Finset _) :
          Set (Finset Point)).PairwiseDisjoint id := by
        intro l hl k hk ne
        obtain ⟨hl,lx⟩:=mFil.mp hl
        obtain ⟨hk,kx⟩:=mFil.mp hk
        exact djL.mpr fun p pl pk=>d ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩
      have c:=cLe (biUnion_subset.mpr fun l hl =>
        (good l (mFil.mp hl).1).1.sub:(T.filter fun l=>v l ⬝ᵥ x=0).biUnion id⊆A)
      rw [card_biUnion pd,h.1] at c
      have low:=sumLe (s:=T.filter fun l=>v l ⬝ᵥ x=0)
        (fun l hl=>(good l (mFil.mp hl).1).2)
      rw [sumK,smul_eq_mul] at low
      rw [pen]
      simp only [id_eq] at c
      omega
  have w:=weighted_quad dis (by omega) cap
  have i:=indexed_quad (I:=A) (f:=fun p=>pencil (T.image v) (nodeForm p))
    (V:=vertices (T.image v)) (fun p _ two=>pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e=>by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l,hl,k,hk,lk⟩:=one_lt_card.mp two
      have other:∀m∈T,p∈m→q∈m := by
        intro m hm pm
        have a:v m∈pencil (T.image v) (nodeForm p) :=
          mFil.mpr ⟨mem_image_of_mem v hm,(hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mFil.mp a).2
      obtain ⟨hl,pl⟩:=mFil.mp hl
      obtain ⟨hk,pk⟩:=mFil.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mInt.mpr ⟨pl,pk⟩) q (mInt.mpr ⟨other l hl pl,other k hk pk⟩)))
    (fun p hp=>by rw [node p hp]; have:=sat p hp; omega)
    (fun S hs=>by
      obtain ⟨_,two,x,nx,rfl⟩:=mFil.mp hs
      exact ⟨two,cap x nx⟩)
  have d:∑ p∈A,valency T p=∑ l∈T,l.card := by
    unfold valency
    rw [FourFam.occ,sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l hl).1.sub)]
  have a:∑ p∈A,weight (pencil (T.image v) (nodeForm p)).card =
      ∑p∈A,weight (valency T p):=sum_congr rfl fun p hp=>by rw [node p hp]
  have b:∑ p∈A,(pencil (T.image v) (nodeForm p)).card=∑ l∈T,l.card :=
    (sum_congr rfl node).trans d
  obtain ⟨ile,im⟩:=i
  obtain ⟨wle,wm⟩:=w
  rw [size] at wle wm
  obtain ⟨vc,ic⟩:=im (by omega)
  obtain ⟨face,quad⟩:=wm (by omega)
  rw [h.1] at vc
  rw [b,total] at ic
  omega
end XMGascaBudget
end
section
section
namespace XMGascaArr.Face
open scoped Classical Matrix
variable {L C:Finset Vec}
noncomputable def busy (L C:Finset Vec) :=
  (walls L C).filter fun a=>send L (fl C a) a=1
noncomputable def quiet (L C:Finset Vec) :=
  (walls L C).filter fun a=>send L (fl C a) a≠1

theorem busy_sum (L C:Finset Vec) :
    ∑l∈walls L C,send L (fl C l) l=(busy L C).card := by
  unfold busy
  rw [card_filter]
  refine sum_congr rfl fun l _=>?_
  unfold send
  split <;> simp

theorem no_three_receivers (arr:Arrangement L) (hc:C∈T L)
    (four:(walls L C).card=4):(busy L C).card≤2 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hcc,ab,ac,bc⟩:=two_lt_card.mp big
  obtain ⟨ha,sa⟩:=mFil.mp ha
  obtain ⟨hb,sb⟩:=mFil.mp hb
  obtain ⟨hc',sc⟩:=mFil.mp hcc
  have mab:=adjacent arr hc four ha hb ab sa sb
  have mac:=adjacent arr hc four ha hc' ac sa sc
  have mbc:=adjacent arr hc four hb hc' bc sb sc
  have less:({a,b,c}:Finset Vec).card<(walls L C).card := by
    rw [four]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨k,hk,miss⟩:=exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,inSing,not_or] at miss
  obtain ⟨ka,kb,kc⟩:=miss
  change k≠a at ka
  change k≠b at kb
  change k≠c at kc
  have ga:=(mem_walls.mp ha).2
  have al:=(mem_walls.mp ha).1
  have bl:=(mem_walls.mp hb).1
  have cl:=(mem_walls.mp hc').1
  obtain ⟨kl,gk⟩:=mem_walls.mp hk
  obtain ⟨_,z,hz⟩:=mem_T.mp gk
  obtain ⟨_,y,_,ey,hy⟩:=mem_dbl.mp mbc
  have by0:b ⬝ᵥ y=0:=(mem_pencil.mp (ey ▸ (show b∈({b,c}:Finset Vec) by simp))).2
  have cy0:c ⬝ᵥ y=0:=(mem_pencil.mp (ey ▸ (show c∈({b,c}:Finset Vec) by simp))).2
  have az:=hz a al
  rw [sg_fl_ne C ka.symm] at az
  have ay:0<sg C a*(a ⬝ᵥ y) := by
    refine lt_of_le_of_ne (hy a al) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have:=sg_sq C a
      simp [n] at this
    intro n
    have m:a∈pencil L y:=mem_pencil.mpr ⟨al,n⟩
    simp [← ey,ab,ac] at m
  have cab:=dbl_walls arr.good ga (dbl_fl mab (by simp:a∈({a,b}:Finset Vec)))
  have cac:=dbl_walls arr.good ga (dbl_fl mac (by simp:a∈({a,c}:Finset Vec)))
  have eq:walls L (fl C a)={a,b,c} := by
    apply Eq.symm
    refine subEq ?_ ?_
    · simp only [insert_subset_iff,singSub]
      exact ⟨cab (by simp),cab (by simp),cac (by simp)⟩
    · unfold send at sa
      split at sa
      · rename_i tmp
        rw [tmp.1,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]
      contradiction
  let t:=(sg C a*(a ⬝ᵥ z)+1) / (sg C a*(a ⬝ᵥ y))
  have pos:0<t:=div_pos (by linarith) ay
  have s:t*(sg C a*(a ⬝ᵥ y))=sg C a*(a ⬝ᵥ z)+1 :=
    div_mul_cancel₀ _ ay.ne'
  have w:=walls_suffice arr.good ga (z:=z - t • y) (by
    intro l hl
    rw [eq] at hl
    simp only [mem_insert,inSing] at hl
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases hl with rfl|rfl|rfl
    · rw [sg_fl]; linarith
    · rw [sg_fl_ne C ab.symm,by0,mul_zero,sub_zero,← sg_fl_ne C kb.symm]
      exact hz _ bl
    · rw [sg_fl_ne C ac.symm,cy0,mul_zero,sub_zero,← sg_fl_ne C kc.symm]
      exact hz _ cl) k kl
  rw [sg_fl_ne C ka,dotProduct_sub,dotProduct_smul,smul_eq_mul] at w
  have kz:=hz k kl
  rw [sg_fl] at kz
  linarith [mul_nonneg pos.le (hy k kl)]
end XMGascaArr.Face
end
section
namespace XMGascaArr.Face
open scoped Classical Matrix
variable {L C:Finset Vec}
def tight (L C:Finset Vec):Prop :=
  (dbl L C).card+∑ l∈walls L C,send L (fl C l) l+14 =
    5*(walls L C).card+∑ l∈walls L C,send L C l

theorem shape (arr:Arrangement L) (hC:C∈T L) (eq:tight L C) :
    ((walls L C).card=3∧(∑ l∈walls L C,send L C l)≤1) ∨
    ((walls L C).card=4∧(busy L C).card=2 ∧
      ∀l∈walls L C,deg L C l=2) := by
  unfold tight at eq
  have good:=arr.good
  have three:3≤(walls L C).card := by
    by_contra n
    exact blocked (A:=∅) (B:=walls L C) arr hC (by simp) (by omega) (fun _ h=>Or.inr h)
      (by simp)
  have H:=handshake good hC
  have dl:∀l∈walls L C,deg L C l≤2:=fun l hl=>deg_le good C (mem_walls.1 hl).1
  have recv:∀l,send L (fl C l) l≤ if deg L C l=2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R:=sumLe (s:=walls L C) fun l _=>recv l
  have E₁:∑ l∈walls L C,deg L C l ≤
      ∑l∈walls L C,(1+if deg L C l=2 then 1 else 0) :=
    sumLe fun l hl=>by have:=dl l hl; split_ifs <;> omega
  have E₂:∑ l∈walls L C,2*(if deg L C l=2 then 1 else 0)≤∑ l∈walls L C,deg L C l :=
    sumLe fun l _=>by split_ifs <;> omega
  have E₃:∑ l∈walls L C,(if deg L C l=2 then 1 else 0)≤∑ _l∈walls L C,1 :=
    sumLe fun l _=>by split_ifs <;> omega
  rw [sumAdd,← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄:=sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri:(walls L C).card=3
  · have s:∑ l∈walls L C,send L C l=∑ l∈walls L C,if deg L C l=2 then 1 else 0 :=
      sum_congr rfl fun l _=>by simp [send,tri]
    have r:∑ l∈walls L C,send L (fl C l) l=0 := by
      refine sum_eq_zero fun l hl=>?_
      by_contra n
      have one:send L (fl C l) l=1 := by
        have:=recv l; split_ifs at this <;> omega
      obtain ⟨m,k,lm,lk,mk,_,_,wm,wk,e⟩:=across good hC hl one
      refine blocked (A:={l}) (B:=(walls L C).erase l) arr hC (by simp)
        (by rw [cDel hl,tri]) (fun j hj=>?_) fun a ha=>?_
      · simp only [inSing,mDel]; tauto
      · rw [inSing] at ha
        subst ha
        refine ⟨hl,fun j hj=>?_⟩
        rw [e] at hj
        simp only [mem_insert,inSing] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mDel.2 ⟨lm.symm,wm⟩)
        · exact Or.inr (mDel.2 ⟨lk.symm,wk⟩)
    exact Or.inl ⟨tri,by omega⟩
  right
  have four:(walls L C).card=4 := by omega
  have lim:=no_three_receivers arr hC four
  rw [busy_sum] at eq
  refine ⟨four,by omega,?_⟩
  intro l hl
  by_contra ne
  have s:=sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sumK,smul_eq_mul] at s
  omega
end XMGascaArr.Face
end
section
namespace XMGascaArr.Face
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem quad_data (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (hc:C∈T L) (four:(walls L C).card=4) :
    (quiet L C).card=2∧(quiet L C)∈dbl L C ∧
    ∀a∈walls L C,deg L C a=2 := by
  obtain ⟨_,small,degs⟩:=(shape arr hc (all C hc)).resolve_left (by omega)
  have sum:(busy L C).card+(quiet L C).card=4 :=
    (card_filter_add_card_filter_not ..).trans four
  have q:(quiet L C).card=2 := by omega
  refine ⟨q,?_,degs⟩
  have dd:(dbl L C).card=4 := by
    have:=handshake arr.good hc
    rw [sum_congr rfl degs,sumK,smul_eq_mul,four] at this
    omega
  have both:busy L C∈dbl L C := by
    obtain ⟨a,b,ne,e⟩:=card_eq_two.mp small
    obtain ⟨ha,sa⟩:=mFil.mp (show a∈busy L C by rw [e];simp)
    obtain ⟨hb,sb⟩:=mFil.mp (show b∈busy L C by rw [e];simp)
    rw [e]
    exact adjacent arr hc four ha hb ne sa sb
  by_contra no
  have lower (S) (hs:S∈dbl L C):1≤(S∩busy L C).card := by
    by_contra! zero
    apply no
    have sub:S⊆quiet L C := by
      intro l hl
      have w:=dbl_walls arr.good hc hs hl
      exact mFil.mpr ⟨w,fun e=>(not_lt_of_ge (card_pos.mpr
        ⟨l,mInt.mpr ⟨hl,mFil.mpr ⟨w,e⟩⟩⟩)) zero⟩
    rwa [← subEq sub (by rw [q,(mem_dbl.mp hs).1])]
  have v:=sum_lt_sum lower ⟨_,both,by rw [inter_self,small]; decide⟩
  rw [sumK,smul_eq_mul,mul_one,dd,← FourFam.occ] at v
  change 4<∑ l∈busy L C,deg L C l at v
  rw [sum_congr (show busy L C=busy L C from rfl) (g:=fun _=>2) fun l hl=>degs l (mFil.mp hl).1,
    sumK,smul_eq_mul,small] at v
  omega

theorem quiet_next (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (hc:C∈T L) (four:(walls L C).card=4)
    {l:Vec} (hl:l∈quiet L C):fl C l∈T L∧(walls L (fl C l)).card=4 := by
  obtain ⟨w,n⟩:=mFil.mp hl
  have d:=(quad_data arr all hc four).2.2 l w
  have h:=(mem_walls.mp w).2
  refine ⟨h,?_⟩
  rcases shape arr h (all _ h) with ⟨t,_⟩|⟨b,_⟩
  · exact False.elim (n (by simp [send,t,deg_fl,d]))
  exact b

theorem quiet_same (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (hc:C∈T L) (four:(walls L C).card=4)
    {l:Vec} (hl:l∈quiet L C):quiet L C=quiet L (fl C l) := by
  obtain ⟨h,d⟩:=quiet_next arr all hc four hl
  obtain ⟨q,mem,_⟩:=quad_data arr all hc four
  obtain ⟨r,_,deg'⟩:=quad_data arr all h d
  refine subEq ?_ (by omega)
  intro k hk
  have w:=dbl_walls arr.good h (dbl_fl mem hl) hk
  refine mFil.mpr ⟨w,?_⟩
  intro sent
  by_cases kl:k=l
  · subst k
    simp [fl_fl,send,four] at sent
  let D:=fl (fl C l) k
  have hd:D∈T L:=(mem_walls.mp w).2
  have tri:(walls L D).card=3 := by
    unfold send at sent
    split at sent
    · rename_i t
      exact t.1
    contradiction
  have wl:l∈walls L D:=dbl_walls arr.good hd (dbl_fl (dbl_fl mem hl) hk) hl
  have wk:k∈walls L D:=dbl_walls arr.good hd (dbl_fl (dbl_fl mem hl) hk) hk
  have comm:fl D l=fl C k := by
    unfold D
    ext i
    simp only [mem_fl]
    grind
  obtain ⟨g,b⟩:=quiet_next arr all hc four hk
  have dl:=(quad_data arr all g b).2.2 l (by
    rw [← comm]
    exact mem_walls.mpr ⟨(mem_walls.mp wl).1,by rwa [fl_fl]⟩)
  rw [← comm,deg_fl] at dl
  have lsent:send L D l=1 := by simp [send,tri,dl]
  have small:=((shape arr hd (all _ hd)).resolve_right (by omega)).2
  have inc:({k,l}:Finset Vec)⊆walls L D := by
    simp only [insert_subset_iff,singSub]; exact ⟨wk,wl⟩
  have z:=(sum_le_sum_of_subset (f:=send L D) inc).trans small
  change send L D k=1 at sent
  rw [sum_pair kl,sent,lsent] at z
  omega
end XMGascaArr.Face
end
section
namespace XMGascaArr.Face
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem flips (C:Finset Vec) (a b:Vec):fl (fl C a) b=fl (fl C b) a := by
  ext i
  simp only [mem_fl]
  grind

theorem changes (C:Finset Vec) (a:Vec):C≠fl C a := by
  intro eq
  have t:=congrArg (a∈·) eq
  simp [mem_fl] at t

theorem diff (C:Finset Vec) {a b:Vec} (ne:a≠b):fl C a≠fl C b := by
  intro eq
  have t:=congrArg (a∈·) eq
  simp [mem_fl,ne] at t

theorem orbit_four (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (U:Finset (Finset Vec)) (quads:∀D∈U,D∈T L∧(walls L D).card=4)
    (stable:∀D∈U,∀a∈quiet L D,fl D a∈U):4∣U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨C,hc⟩
    · simp
    obtain ⟨cc,four⟩:=quads C hc
    obtain ⟨a,b,ab,e⟩:=card_eq_two.mp (quad_data arr all cc four).1
    have a0:a∈quiet L C := by rw [e];simp
    have b0:b∈quiet L C := by rw [e];simp
    have ca:=stable C hc a a0
    have cb:=stable C hc b b0
    have qa:=(quiet_same arr all cc four a0).symm.trans e
    have qb:=(quiet_same arr all cc four b0).symm.trans e
    have b1:b∈quiet L (fl C a) := by rw [qa];simp
    have cab:=stable _ ca b b1
    have qab:=(quiet_same arr all (quads _ ca).1 (quads _ ca).2 b1).symm.trans qa
    let W:=({C,fl C a,fl C b,fl (fl C a) b}:Finset (Finset Vec))
    have sub:W⊆U := by
      simp only [W,insert_subset_iff,singSub]
      exact ⟨hc,ca,cb,cab⟩
    have ca':C≠fl (fl C a) b := by
      intro eq
      have h:=congrArg (fun D=>fl D b) eq
      simp only [fl_fl] at h
      exact diff C ab h.symm
    have cb':fl C b≠fl (fl C a) b := by
      rw [flips]
      exact changes (fl C b) a
    have size:W.card=4 := by
      simp [W,changes,diff C ab,ca',cb']
    have closed:∀D∈W,∀k∈quiet L D,fl D k∈W := by
      intro D hd k hk
      simp only [W,mem_insert,inSing] at hd
      rcases hd with h|h|h|h <;> subst D <;>
        simp only [e,qa,qb,qab,mem_insert,inSing] at hk <;>
        rcases hk with v|v <;> subst k <;>
        simp only [W,mem_insert,inSing] <;> grind [fl_fl,flips]
    have ss:U \ W ⊂ U := by
      refine ⟨sdiff_subset,fun h=>?_⟩
      exact (mDiff.mp (h hc)).2 (by simp [W])
    have rest:=ih (U \ W) ss (fun D h=>quads D (mDiff.mp h).1) (by
      intro D h k hk
      obtain ⟨m,n⟩:=mDiff.mp h
      refine mDiff.mpr ⟨stable D m k hk,fun h'=>n ?_⟩
      have f:=quiet_same arr all (quads _ m).1 (quads _ m).2 hk
      have:=closed _ h' k (f ▸ hk)
      rwa [fl_fl] at this)
    have:=cLe sub
    rw [cDiff sub] at rest
    omega
end XMGascaArr.Face
end
end
section
section
namespace XMGascaArr.Face
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem opp_sign (C:Finset Vec) {k:Vec} (hk:k∈L) :
    sg (L \ C) k=-sg C k := by
  by_cases ck:k∈C <;> simp [sg,hk,ck]

theorem opp_opp (sub:C⊆L):L \ (L \ C)=C := by
  ext k
  by_cases ck:k∈C
  · simp [ck,sub ck]
  · simp [ck]

theorem opp_mem (hC:C∈T L):L \ C∈T L := by
  obtain ⟨_,x,hx⟩:=mem_T.mp hC
  refine mem_T.mpr ⟨sdiff_subset,-x,?_⟩
  intro k hk
  rw [opp_sign C hk,dotProduct_neg,neg_mul_neg]
  exact hx k hk

theorem opp_fl (C:Finset Vec) {l:Vec} (hl:l∈L) :
    fl (L \ C) l=L \ fl C l := by
  ext k
  by_cases e:k=l
  · subst k
    simp [mem_fl,hl]
  · simp [mem_fl,e]

theorem opp_walls (sub:C⊆L):walls L (L \ C)=walls L C := by
  ext l
  rw [mem_walls,mem_walls]
  refine and_congr_right fun hl=>?_
  rw [opp_fl C hl]
  exact ⟨fun h=>by
    have z:=opp_mem h
    rwa [opp_opp (fl_sub sub hl)] at z,opp_mem⟩

theorem opp_dbl_sub (L C:Finset Vec):dbl L C⊆dbl L (L \ C) := by
  intro S hs
  obtain ⟨two,x,nx,rfl,hx⟩:=mem_dbl.mp hs
  refine mem_dbl.mpr ⟨two,-x,neg_ne_zero.mpr nx,?_,?_⟩
  · ext k
    simp only [mem_pencil,dotProduct_neg,neg_eq_zero]
  · intro k hk
    rw [opp_sign C hk,dotProduct_neg,neg_mul_neg]
    exact hx k hk

theorem opp_dbl (sub:C⊆L):dbl L (L \ C)=dbl L C := by
  refine Subset.antisymm ?_ (opp_dbl_sub L C)
  have h:=opp_dbl_sub L (L \ C)
  rwa [opp_opp sub] at h

theorem opp_send (sub:C⊆L) (l:Vec):send L (L \ C) l=send L C l := by
  unfold send deg
  rw [opp_walls sub,opp_dbl sub]

theorem opp_quiet (sub:C⊆L):quiet L (L \ C)=quiet L C := by
  unfold quiet
  rw [opp_walls sub]
  refine filter_congr fun l hl=>?_
  have m:=(mem_walls.mp hl).1
  rw [opp_fl C m,opp_send (fl_sub sub m)]
end XMGascaArr.Face
end
end
section
section
namespace XMGascaArr.Face
open scoped Classical Matrix
variable {L:Finset Vec}

theorem quad_eight (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (big:3≤ L.card) :
    8∣((T L).filter fun C=>(walls L C).card=4).card := by
  have pick (Q:Finset Vec):∃l:Vec,Q.card=2→l∈L∧l∉Q := by
    by_cases q:Q.card=2
    · have n:¬ L⊆Q:=fun h=>by have:=cLe h; omega
      obtain ⟨l,m,u⟩:=not_subset.mp n
      exact ⟨l,fun _=>⟨m,u⟩⟩
    · exact ⟨0,fun w=>absurd w q⟩
  choose k hk using pick
  let U:=(T L).filter fun C=>(walls L C).card=4
  let P (C:Finset Vec):=k (quiet L C)∈C
  have rep (C) (hC:C∈U):k (quiet L C)∈L∧k (quiet L C)∉quiet L C := by
    obtain ⟨c,f⟩:=mFil.mp hC
    exact hk _ (quad_data arr all c f).1
  have stable:∀C∈U.filter P,∀a∈quiet L C,fl C a∈U.filter P := by
    intro C hc a ha
    obtain ⟨u,p⟩:=mFil.mp hc
    obtain ⟨c,f⟩:=mFil.mp u
    refine mFil.mpr ⟨mFil.mpr (quiet_next arr all c f ha),?_⟩
    unfold P
    rw [← quiet_same arr all c f ha]
    exact mem_fl.mpr (Or.inl ⟨p,fun e=>(rep C u).2 (e.symm ▸ ha)⟩)
  have four:4∣(U.filter P).card :=
    orbit_four arr all _ (fun _ h=>mFil.mp (mFil.mp h).1) stable
  have sub (C) (hc:C∈U):C⊆L:=(mem_T.mp (mFil.mp hc).1).1
  have opp (C) (hc:C∈U):L \ C∈U∧(P (L \ C)↔¬ P C) := by
    obtain ⟨c,f⟩:=mFil.mp hc
    refine ⟨mFil.mpr ⟨opp_mem c,(congrArg card (opp_walls (sub C hc))).trans f⟩,?_⟩
    unfold P
    rw [opp_quiet (sub C hc),mDiff,and_iff_right (rep C hc).1]
  have eq:(U.filter P).card=(U.filter fun C=>¬ P C).card := by
    rw [card_eq_sum_ones,card_eq_sum_ones]
    refine sum_nbij' (L \ ·) (L \ ·) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
    · intro C hc
      obtain ⟨m,p⟩:=mFil.mp hc
      exact mFil.mpr ⟨(opp C m).1,fun h=>(opp C m).2.mp h p⟩
    · intro C hc
      obtain ⟨m,p⟩:=mFil.mp hc
      exact mFil.mpr ⟨(opp C m).1,(opp C m).2.mpr p⟩
    · exact fun C h=>opp_opp (sub C (mFil.mp h).1)
    · exact fun C h=>opp_opp (sub C (mFil.mp h).1)
  change 8∣U.card
  have n:=card_filter_add_card_filter_not (s:=U) P
  omega
end XMGascaArr.Face
end
end
section
section
namespace XMGascaArr
open Finset Face
open scoped Classical Matrix

theorem face_quad {L:Finset Vec} (arr:Arrangement L) (big:3≤ L.card)
    (eq:(7:ℤ)=∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ))) :
    7*(vertices L).card=7+2*(∑ S∈vertices L,S.card) +
        2*((vertices L).filter (·.card=2)).card ∧
      8∣(2*((vertices L).filter (·.card=2)).card+1 - (vertices L).card) := by
  have good:=arr.good
  have loc:=sumLe fun C (hC:C∈T L)=>cell arr hC
  simp only [sumAdd,sumK,smul_eq_mul,← mul_sum] at loc
  have swap:∑ C∈T L,∑ l∈walls L C,send L (fl C l) l =
      ∑C∈T L,∑ l∈walls L C,send L C l := by
    simp only [walls,sum_filter]
    rw [sum_comm,sum_comm (s:=T L)]
    refine sum_congr rfl fun l _=>?_
    rw [← sum_filter,← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _=>fl_fl _ _) (fun _ _=>fl_fl _ _)
      fun _ _=>rfl <;>
    · intro C hC
      rw [mFil] at hC ⊢
      exact ⟨hC.2,by rw [fl_fl]; exact hC.1⟩
  have E:(T L).card=_:=euler arr.nonempty good
  have W:∑ C∈T L,(walls L C).card≤4*∑ S∈vertices L,S.card := by
    calc _=∑ l∈L,((T L).filter (fl · l∈T L)).card := by
          simp only [walls,card_filter]; exact sum_comm
      _≤∑ l∈L,4*((vertices L).filter (l∈·)).card:=sumLe fun l hl=>sides arr hl
      _=_ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS=>?_
          obtain ⟨_,x,_,rfl⟩:=mem_vertices.1 hS
          rw [← card_filter,filInt,
            inter_eq_right.2 (show pencil L x⊆L from filSub _ _)]
  have D:8*((vertices L).filter (·.card=2)).card≤∑ C∈T L,(dbl L C).card := by
    calc _=∑ S∈(vertices L).filter (·.card=2),8 := by
          rw [sumK,smul_eq_mul,mul_comm]
      _≤∑ S∈(vertices L).filter (·.card=2),((T L).filter (S∈dbl L ·)).card :=
          sumLe fun S hS=>eight arr (mFil.1 hS).1 (mFil.1 hS).2
      _≤∑ S∈vertices L,((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum_of_subset (filSub _ _)
      _=_ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _=>?_
          rw [← card_filter,filInt,
            inter_eq_right.2 (show dbl L C⊆vertices L from filSub _ _)]
  have V:∑ S∈vertices L,(S.card - 1)+(vertices L).card=∑ S∈vertices L,S.card := by
    rw [card_eq_sum_ones,← sumAdd]
    exact sum_congr rfl fun S hS=>Nat.sub_add_cancel (by have:=(mem_vertices.1 hS).1; omega)
  have key:∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) =
      7*(vertices L).card - 2*((∑ S∈vertices L,S.card:ℕ):ℤ)
        - 2*(((vertices L).filter (·.card=2)).card:ℤ) := by
    rw [card_filter,card_eq_sum_ones]
    push_cast
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun S hS=>?_
    have:=(mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key] at eq
  have all:∀C∈T L,tight L C := by
    intro C hc
    have le:=cell arr hc
    unfold tight
    by_contra no
    have s:=sum_lt_sum (fun C (hC:C∈T L)=>cell arr hC)
      ⟨C,hc,lt_of_le_of_ne le no⟩
    simp only [sumAdd,sumK,smul_eq_mul,← mul_sum] at s
    omega
  have four:=quad_eight arr all big
  have count:∑ C∈T L,(walls L C).card =
      3*(T L).card+((T L).filter fun C=>(walls L C).card=4).card := by
    rw [card_filter,mul_comm,← smul_eq_mul,← sumK,← sumAdd]
    refine sum_congr rfl fun C hc=>?_
    have:=shape arr hc (all C hc)
    split <;> omega
  constructor <;> omega
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix

theorem weighted_quad {L:Finset Vec} (dis:Distinct L)
    (big:23≤ L.card) (cap:∀x:Vec,x≠0→(pencil L x).card≤8) :
    ∑S∈vertices L,weight S.card+14+L.card≤ L.card*L.card ∧
    (∑ S∈vertices L,weight S.card+14+L.card=L.card*L.card →
      7*(vertices L).card=7+2*(∑ S∈vertices L,S.card) +
        2*((vertices L).filter (·.card=2)).card ∧
      8∣(2*((vertices L).filter (·.card=2)).card+1 - (vertices L).card)) := by
  have size:∀S∈vertices L,2≤ S.card∧S.card≤8 := by
    intro S hS
    obtain ⟨_,two,x,nx,rfl⟩:=mFil.mp hS
    exact ⟨two,cap x nx⟩
  have arr:Arrangement L := by
    refine ⟨card_pos.mp (by omega),fun l hl=>?_,dis,fun l hl=>?_⟩
    · obtain ⟨m,hm,ne⟩:=exists_mem_ne (by omega:1<L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub:L.erase l⊆((vertices L).filter fun S=>l∈S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne,hm⟩:=mDel.mp hm
        obtain ⟨S,hS,ls,ms⟩:=joined dis hl hm ne.symm
        exact mBi.mpr ⟨S,mFil.mpr ⟨hS,ls⟩,mDel.mpr ⟨ne,ms⟩⟩
      have c:=(cLe sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS=>by
        have:=size S (mFil.mp hS).1
        rw [cDel (mFil.mp hS).2]
        omega)
      rw [cDel hl] at c
      omega
  have f:=faceInequality L arr
  have e:2*∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) +
      ∑S∈vertices L,(weight S.card:ℤ)+∑ S∈vertices L,(S.card:ℤ) =
      ∑S∈vertices L,(S.card:ℤ)*S.card := by
    rw [mul_sum,← sumAdd,← sumAdd]
    refine sum_congr rfl fun S hS=>?_
    obtain ⟨lo,hi⟩:=size S hS
    generalize S.card=j at lo hi
    interval_cases j <;> norm_num [weight,penalty,indicator]
  have p:=pair_count dis
  have q:=Nat.le_mul_self L.card
  constructor
  · zify [q] at p ⊢
    linarith only [p,e,f]
  intro eq
  apply face_quad arr (by omega)
  zify [q] at p eq
  linarith only [p,e,eq,f]
end XMGascaBudget
end
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem dual_quad {A:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card)
    (paid:T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card)
    (sat:∀p∈A,3≤ valency T p) (total:(∑ l∈T,l.card)=150):False := by
  exact dual_quad_aux (fun d m c=>weighted_quad d m c) h good many paid sat total
end XMGascaBudget
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem aux28_dual_154 {A:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧4≤ l.card)
    (except:∃r,∀l∈T,l≠r→5≤ l.card) (many:23≤ T.card)
    (paid:T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card)
    (sat:∀p∈A,3≤ valency T p) (seven:∀p∈A,valency T p≤8)
    (total:(∑ l∈T,l.card)=154):False := by
  have ex:∀l:Finset Point,∃v:Vec,l∈T→∀p∈A,v ⬝ᵥ nodeForm p=0↔p∈l := by
    intro l
    by_cases hl:l∈T
    · obtain ⟨u,_,e⟩:=(good l hl).1
      refine ⟨lineForm u,fun _ p hp=>?_⟩
      rw [lineForm_node,e,lineSet,mFil,and_iff_right hp]
    · exact ⟨0,fun k=>absurd k hl⟩
  choose v hv using ex
  have ind:∀l∈T,∀k∈T,l≠k→LinearIndependent ℝ ![v l,v k] := by
    intro l hl k hk ne
    have key:∀l∈T,∀k∈T,l≠k→∀a b:ℝ,a • v l+b • v k=0→b=0 := by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap:=(good l hl).1.overlap (good k hk).1 ne
      have low:=(good l hl).2
      have sub:l⊆l∩k := by
        intro p hp
        refine mInt.mpr ⟨hp,?_⟩
        have pa:=(good l hl).1.sub hp
        have s:=congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct,smul_dotProduct,zero_dotProduct,(hv l hl p pa).mpr hp,
          smul_zero,zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have:=cLe sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z=>⟨key k hk l hl ne.symm b a (by rwa [add_comm]),key l hl k hk ne a b z⟩
  have inj:Set.InjOn v T := by
    intro l hl k hk e
    by_contra ne
    have i:=ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁:=0) (a₂:=1) rfl) (by decide)
  have dis:Distinct (T.image v) := by
    intro a ha b hb ne
    obtain ⟨l,hl,rfl⟩:=mem_image.mp ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    exact ind l hl k hk fun e=>ne (congrArg v e)
  have size:(T.image v).card=T.card:=card_image_of_injOn inj
  have pen:∀x,(pencil (T.image v) x).card=(T.filter fun l=>v l ⬝ᵥ x=0).card := by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl=>(mFil.mp hl).1)
  have node:∀p∈A,(pencil (T.image v) (nodeForm p)).card=valency T p := by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl=>hv l hl p hp)
  have cap:∀x:Vec,x≠0→(pencil (T.image v) x).card≤8 := by
    intro x nx
    by_cases d:∃l∈T,∃k∈T,l≠k∧v l ⬝ᵥ x=0∧v k ⬝ᵥ x=0∧∃p,p∈l∧p∈k
    · obtain ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩:=d
      have pa:=(good l hl).1.sub pl
      have e:pencil (T.image v) x=pencil (T.image v) (nodeForm p) :=
        pencil_unique dis nx (nodeForm_ne p) (fun e=>ne (inj hl hk e))
          (mFil.mpr ⟨mem_image_of_mem v hl,lx⟩) (mFil.mpr ⟨mem_image_of_mem v hk,kx⟩)
          (mFil.mpr ⟨mem_image_of_mem v hl,(hv l hl p pa).mpr pl⟩)
          (mFil.mpr ⟨mem_image_of_mem v hk,(hv k hk p pa).mpr pk⟩)
      rw [e,node p pa]
      exact seven p pa
    · have pd:((T.filter fun l=>v l ⬝ᵥ x=0:Finset _) :
          Set (Finset Point)).PairwiseDisjoint id := by
        intro l hl k hk ne
        obtain ⟨hl,lx⟩:=mFil.mp hl
        obtain ⟨hk,kx⟩:=mFil.mp hk
        exact djL.mpr fun p pl pk=>d ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩
      have c:=cLe (biUnion_subset.mpr fun l hl =>
        (good l (mFil.mp hl).1).1.sub:(T.filter fun l=>v l ⬝ᵥ x=0).biUnion id⊆A)
      rw [card_biUnion pd,h.1] at c
      obtain ⟨r,hr⟩:=except
      let P:=T.filter fun l=>v l ⬝ᵥ x=0
      have low:5*(P.erase r).card≤∑ l∈P.erase r,l.card := by
        rw [mul_comm,← smul_eq_mul,← sumK]
        exact sumLe fun l hl=>hr l (mFil.mp (mDel.mp hl).2).1 (mDel.mp hl).1
      have sub:∑ l∈P.erase r,l.card≤∑ l∈P,l.card:=sum_le_sum_of_subset (erase_subset ..)
      simp only [id_eq] at c
      rw [pen]
      change P.card≤8
      change ∑l∈P,l.card≤36 at c
      by_cases rp:r∈P
      · rw [cDel rp] at low
        omega
      · rw [erase_eq_of_notMem rp] at low
        omega
  have w:=weighted_quad dis (by omega) cap
  have i:=indexed_quad (I:=A) (f:=fun p=>pencil (T.image v) (nodeForm p))
    (V:=vertices (T.image v)) (fun p _ two=>pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e=>by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l,hl,k,hk,lk⟩:=one_lt_card.mp two
      have other:∀m∈T,p∈m→q∈m := by
        intro m hm pm
        have a:v m∈pencil (T.image v) (nodeForm p) :=
          mFil.mpr ⟨mem_image_of_mem v hm,(hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mFil.mp a).2
      obtain ⟨hl,pl⟩:=mFil.mp hl
      obtain ⟨hk,pk⟩:=mFil.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mInt.mpr ⟨pl,pk⟩) q (mInt.mpr ⟨other l hl pl,other k hk pk⟩)))
    (fun p hp=>by rw [node p hp]; have:=sat p hp; omega)
    (fun S hs=>by
      obtain ⟨_,two,x,nx,rfl⟩:=mFil.mp hs
      exact ⟨two,cap x nx⟩)
  have d:∑ p∈A,valency T p=∑ l∈T,l.card := by
    unfold valency
    rw [FourFam.occ,sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l hl).1.sub)]
  have a:∑ p∈A,weight (pencil (T.image v) (nodeForm p)).card =
      ∑p∈A,weight (valency T p):=sum_congr rfl fun p hp=>by rw [node p hp]
  have b:∑ p∈A,(pencil (T.image v) (nodeForm p)).card=∑ l∈T,l.card :=
    (sum_congr rfl node).trans d
  obtain ⟨ile,im⟩:=i
  obtain ⟨wle,wm⟩:=w
  rw [size] at wle wm
  obtain ⟨vc,ic⟩:=im (by omega)
  obtain ⟨face,quad⟩:=wm (by omega)
  rw [h.1] at vc
  rw [b,total] at ic
  omega

theorem aux28_add_four {A l:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀t∈T,IsLine A t∧5≤ t.card)
    (size:T.card=25) (total:(∑ t∈T,t.card)=150)
    (cost:584≤∑ x∈A,weight (valency T x))
    (lo:∀x∈A,3≤ valency T x) (hi:∀x∈A,valency T x≤7)
    (hl:IsLine A l) (sz:l.card=4) :
    (∑ x∈l,valency T x)≤17 := by
  have outside:l∉T:=fun h=>by have:=(good l h).2; omega
  have val (x):valency (insert l T) x=valency T x+if x∈l then 1 else 0 := by
    unfold valency
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (fun m=>outside (mFil.mp m).1)]
    · omega
  have each (x) (hx:x∈A):weight (valency (insert l T) x) =
      weight (valency T x)+if x∈l then 2*valency T x+4 else 0 := by
    rw [val]
    split
    · have a:=lo x hx
      have b:=hi x hx
      generalize valency T x=k at *
      interval_cases k <;> decide
    · rfl
  have eq:=sum_congr (s₁:=A) rfl each
  rw [sumAdd,← sum_filter,filInt,inter_eq_right.mpr hl.sub,
    sumAdd,← mul_sum,sumK,smul_eq_mul,sz] at eq
  by_contra! high
  apply aux28_dual_154 h (T:=insert l T)
  · intro t ht
    rcases mem_insert.mp ht with rfl|m
    · exact ⟨hl,sz.ge⟩
    · exact ⟨(good t m).1,(by have:=(good t m).2; omega)⟩
  · exact ⟨l,fun t ht ne=>(good t ((mem_insert.mp ht).resolve_left ne)).2⟩
  · rw [card_insert_of_notMem outside,size]; decide
  · rw [card_insert_of_notMem outside,size,eq]
    omega
  · intro x hx
    rw [val]
    exact (lo x hx).trans (Nat.le_add_right ..)
  · intro x hx
    rw [val]
    have:=hi x hx
    split <;> omega
  · rw [sum_insert outside,sz,total]
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget

theorem aux28_inc_paid_extra (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0)+(if 7≤ c+b then 2 else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0) := by
  by_cases big:7≤ c+b
  · rw [if_pos big]
    generalize hx:c+b=d at cap big ⊢
    interval_cases d <;> norm_num [weight,penalty,indicator] <;> split_ifs <;> grind
  · rw [if_neg big]
    exact inc_paid c b cap lo Z U z u

theorem aux28_dual_local {A Z:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {C E:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20) (cost:∑ l∈C,l.card=120)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (size:E.card=5) (za:Z⊆A)
    (base:∀p∈A,3≤ valency C p) (core:∀p∈Z,4≤ valency C p)
    (close:(E.biUnion id).card≤20+(∑ l∈E,(l∩Z).card)) :
    (∀p∈A,valency (C∪E) p≤6) ∧
    (∀l,IsLine A l→l.card=4→(∑ x∈l,valency (C∪E) x)≤17) := by
  have good:∀l∈C∪E,IsLine A l∧5≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with m|m
    · exact car l m
    exact ⟨(six l m).1,by rw [(six l m).2.1];decide⟩
  have dis:Disjoint C E:=djL.mpr fun l hl kl=>(six l kl).2.2 hl
  have sz:(C∪E).card=25 := by rw [cUnD dis,many,size]
  obtain ⟨cap,_⟩:=dual_eight h good (by omega)
  have aux (p:Point):valency (C∪E) p=valency C p+valency E p := by
    unfold valency
    rw [filter_union,cUnD (dis.mono (filSub ..) (filSub ..))]
  let U:=E.biUnion id
  have ua:U⊆A:=biUnion_subset.mpr fun l hl=>(six l hl).1.sub
  let bad (p:Point):=if 7≤ valency (C∪E) p then 2 else 0
  have paid (p:Point) (hp:p∈A) :
      12*valency (C∪E) p+2*(4+if p∈Z then valency E p else 0)+bad p ≤
      34+weight (valency (C∪E) p)+2*valency C p+2*(if p∈U then 1 else 0) := by
    have k:=cap p hp
    unfold bad
    rw [aux] at k ⊢
    refine aux28_inc_paid_extra _ _ k (base p hp) _ _ (core p) ?_
    intro non
    obtain ⟨l,m⟩:=card_pos.mp (Nat.pos_of_ne_zero non)
    exact mBi.mpr ⟨l,mFil.mp m⟩
  have sums (T:Finset (Finset Point)) (t:T⊆C∪E) :
      ∑x∈A,valency T x=∑ l∈T,l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l (t hl)).1.sub)
  have vz:∑ x∈A,(if x∈Z then valency E x else 0)=∑ l∈E,(l∩Z).card := by
    rw [← sum_filter,filInt,inter_eq_right.mpr za]
    exact FourFam.occ E Z
  have vu:∑ x∈A,(if x∈U then 1 else 0)=U.card := by
    rw [← sum_filter,filInt,inter_eq_right.mpr ua,sumK,smul_eq_mul,mul_one]
  have ec:∑ l∈E,l.card=30 := by
    rw [sum_congr rfl (g:=fun _=>6) fun l hl=>(six l hl).2.1,sumK,smul_eq_mul,size]
  have s:=sumLe paid
  simp only [sumAdd,← mul_sum,vz,vu,sumK,smul_eq_mul,h.1,
    sums (C∪E) (Subset.refl _),sums C subset_union_left,sum_union dis,cost,ec] at s
  change U.card≤20+_ at close
  have base' (p) (hp:p∈A):3≤ valency (C∪E) p := by
    rw [aux]
    exact (base p hp).trans (Nat.le_add_right ..)
  have total:(∑ t∈C∪E,t.card)=150 := by rw [sum_union dis,ec,cost]
  have high:(∑ p∈A,weight (valency (C∪E) p))<586 := by
    by_contra! no
    apply dual_quad h good (by omega) _ base' total
    rw [sz]
    omega
  have lim (p) (hp:p∈A):valency (C∪E) p≤6 := by
    have small:bad p≤∑ x∈A,bad x:=single_le_sum (f:=bad) (fun _ _=>Nat.zero_le _) hp
    have ub:bad p<2 := by omega
    unfold bad at ub
    split at ub <;> omega
  exact ⟨lim,fun l hl sl=>aux28_add_four h good sz total (by omega) base'
    (fun p hp=>(lim p hp).trans (by decide)) hl sl⟩
end OMA.S_g_gasca_maeztu_7.XM
namespace OMA.S_g_gasca_maeztu_7.XM

theorem aux28_inc_four_bound {A:Finset Point} (gc:OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→(E.biUnion id).card≤20+(∑ l∈E,(l∩Z).card) →
      ∀l,IsLine A l→l.card=4→(l∩Z).card+(∑ t∈E,(t∩l).card)≤5 := by
  intro Z E size close
  let N:=∑ R∈G,∑ l∈R,l.card
  have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have many:(G.biUnion id).card=20 := by
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>5) fun R hR=>(good R hR).2.1,
      sumK,smul_eq_mul,g]
  have low:120≤ N := by
    have s:=sumLe (s:=G) (f:=fun _=>30) (g:=fun R=>∑ l∈R,l.card)
      (fun R hR=>(good R hR).2.2.ge.trans cBi)
    rw [sumK,smul_eq_mul,g] at s
    exact s
  have car:∀l∈G.biUnion id,IsLine A l∧5≤ l.card := by
    intro l hl
    obtain ⟨R,hR,r⟩:=mBi.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (cLe sdiff_subset)⟩
  have out (k:ℕ):∀l∈linesOf A k \ G.biUnion id,
      IsLine A l∧l.card=k∧l∉G.biUnion id := by
    intro l hl
    obtain ⟨mem,ne⟩:=mDiff.mp hl
    exact ⟨trace_mem.mp (mFil.mp mem).1,(mFil.mp mem).2,ne⟩
  have eq:∑ l∈G.biUnion id,l.card=N := by rw [sum_biUnion pd]; rfl
  change N≤123 at top
  have cost:∑ l∈G.biUnion id,l.card=120 := by
    have lim:=(rich_profiles gc car many (out 6) (out 5) (t:=N-120)
      (by rw [eq]; omega) (by omega)).2.2.1
    change 6≤ N-120+E.card→E.card+_≤4 at lim
    omega
  have sub:E.biUnion id⊆A:=biUnion_subset.mpr fun l hl=>(out 6 l hl).1.sub
  obtain ⟨base,core,_⟩:=inc_family_bound g sep apart sub (by
    intro R hr
    exact fives_bound gc (good R hr).2.1 size (good R hr).1 (fun l hl=>(out 6 l hl).1)
      (djL.mpr fun l lr le=>(out 6 l le).2.2 (mBi.mpr ⟨R,hr,lr⟩)))
  obtain ⟨_,bound⟩:=aux28_dual_local gc car many cost (out 6) size (Z:=Z) sdiff_subset base core close
  intro l hl sl
  have b:=bound l hl sl
  have dis:Disjoint (G.biUnion id) E:=djL.mpr fun t ht kt=>(out 6 t kt).2.2 ht
  have each (x) (hx:x∈l):3+(if x∈Z then 1 else 0)+valency E x ≤
      valency (G.biUnion id∪E) x := by
    have e:valency (G.biUnion id∪E) x=valency (G.biUnion id) x+valency E x := by
      unfold valency
      rw [filter_union,cUnD (dis.mono (filSub ..) (filSub ..))]
    rw [e]
    apply Nat.add_le_add_right
    split
    · exact core x ‹x∈Z›
    · exact base x (hl.sub hx)
  have s:=(sumLe each).trans b
  have d:∑ x∈l,valency E x=∑ t∈E,(t∩l).card:=FourFam.occ E l
  rw [sumAdd,sumAdd,← sum_filter,filInt,sumK,
    sumK,smul_eq_mul,smul_eq_mul,sl,d] at s
  omega
end OMA.S_g_gasca_maeztu_7.XM
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget

theorem aux28_inc_paid_mult (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0)+2*(if 3≤ b then 1 else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0) := by
  by_cases m:3≤ b
  · rw [if_pos m,if_pos (u (by omega))]
    split
    · have high:4≤ c:=z (by assumption)
      have le:7≤ c+b := by omega
      generalize e:c+b=d at le cap ⊢
      interval_cases d <;> norm_num [weight,penalty,indicator] <;> omega
    · have le:6≤ c+b := by omega
      generalize e:c+b=d at le cap ⊢
      interval_cases d <;> norm_num [weight,penalty,indicator] <;> omega
  · rw [if_neg m,mul_zero,add_zero]
    exact inc_paid c b cap lo Z U z u

theorem aux28_inc_lower_mult (nq:NoQuad150) {A Z:Finset Point} (h:IsGC 7 A)
    {C E:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20) (cost:∑ l∈C,l.card=120)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (size:E.card=5) (za:Z⊆A)
    (base:∀p∈A,3≤ valency C p) (core:∀p∈Z,4≤ valency C p) :
    20+(∑ l∈E,(l∩Z).card)+(A.filter fun p=>3≤ valency E p).card≤(E.biUnion id).card := by
  have good:∀l∈C∪E,IsLine A l∧5≤ l.card := by
    intro l hl
    rcases mem_union.mp hl with m|m
    · exact car l m
    exact ⟨(six l m).1,by rw [(six l m).2.1];decide⟩
  have dis:Disjoint C E:=djL.mpr fun l hl kl=>(six l kl).2.2 hl
  have sz:(C∪E).card=25 := by rw [cUnD dis,many,size]
  obtain ⟨cap,_⟩:=dual_eight h good (by omega)
  have aux (p:Point):valency (C∪E) p=valency C p+valency E p := by
    unfold valency
    rw [filter_union,cUnD (dis.mono (filSub ..) (filSub ..))]
  let U:=E.biUnion id
  have ua:U⊆A:=biUnion_subset.mpr fun l hl=>(six l hl).1.sub
  have paid (p:Point) (hp:p∈A) :
      12*valency (C∪E) p+2*(4+if p∈Z then valency E p else 0)+2*(if 3≤ valency E p then 1 else 0) ≤
      34+weight (valency (C∪E) p)+2*valency C p+2*(if p∈U then 1 else 0) := by
    have k:=cap p hp
    rw [aux] at k ⊢
    refine aux28_inc_paid_mult _ _ k (base p hp) _ _ (core p) ?_
    intro non
    obtain ⟨l,m⟩:=card_pos.mp (Nat.pos_of_ne_zero non)
    exact mBi.mpr ⟨l,mFil.mp m⟩
  have sums (T:Finset (Finset Point)) (t:T⊆C∪E) :
      ∑x∈A,valency T x=∑ l∈T,l.card := by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l (t hl)).1.sub)
  have vz:∑ x∈A,(if x∈Z then valency E x else 0)=∑ l∈E,(l∩Z).card := by
    rw [← sum_filter,filInt,inter_eq_right.mpr za]
    exact FourFam.occ E Z
  have vu:∑ x∈A,(if x∈U then 1 else 0)=U.card := by
    rw [← sum_filter,filInt,inter_eq_right.mpr ua,sumK,smul_eq_mul,mul_one]
  have ec:∑ l∈E,l.card=30 := by
    rw [sum_congr rfl (g:=fun _=>6) fun l hl=>(six l hl).2.1,sumK,smul_eq_mul,size]
  have vt:∑ x∈A,(if 3≤ valency E x then 1 else 0) =
      (A.filter fun p=>3≤ valency E p).card := by rw [card_filter]
  have s:=sumLe paid
  simp only [sumAdd,← mul_sum,vz,vu,vt,sumK,smul_eq_mul,h.1,
    sums (C∪E) (Subset.refl _),sums C subset_union_left,sum_union dis,cost,ec] at s
  change 20+_+_≤ U.card
  by_contra! bad
  apply nq h good (by omega)
  · rw [sz]
    omega
  · intro p hp
    rw [aux]
    exact (base p hp).trans (Nat.le_add_right _ _)
  · rw [sum_union dis,ec,cost]

theorem aux28_inc_small_mult (nq:NoQuad150) {A:Finset Point} (gc:IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→20+(∑ l∈E,(l∩Z).card)+(A.filter fun p=>3≤ valency E p).card≤(E.biUnion id).card := by
  intro Z E size
  let N:=∑ R∈G,∑ l∈R,l.card
  have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have many:(G.biUnion id).card=20 := by
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>5) fun R hR=>(good R hR).2.1,
      sumK,smul_eq_mul,g]
  have low:120≤ N := by
    have s:=sumLe (s:=G) (f:=fun _=>30) (g:=fun R=>∑ l∈R,l.card)
      (fun R hR=>(good R hR).2.2.ge.trans cBi)
    rw [sumK,smul_eq_mul,g] at s
    exact s
  have car:∀l∈G.biUnion id,IsLine A l∧5≤ l.card := by
    intro l hl
    obtain ⟨R,hR,r⟩:=mBi.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (cLe sdiff_subset)⟩
  have out (k:ℕ):∀l∈linesOf A k \ G.biUnion id,
      IsLine A l∧l.card=k∧l∉G.biUnion id := by
    intro l hl
    obtain ⟨mem,ne⟩:=mDiff.mp hl
    exact ⟨trace_mem.mp (mFil.mp mem).1,(mFil.mp mem).2,ne⟩
  have eq:∑ l∈G.biUnion id,l.card=N := by rw [sum_biUnion pd]; rfl
  change N≤123 at top
  have cost:∑ l∈G.biUnion id,l.card=120 := by
    have lim:=(rich_profiles gc car many (out 6) (out 5) (t:=N-120)
      (by rw [eq]; omega) (by omega)).2.2.1
    change 6≤ N-120+E.card→E.card+_≤4 at lim
    omega
  have sub:E.biUnion id⊆A:=biUnion_subset.mpr fun l hl=>(out 6 l hl).1.sub
  obtain ⟨base,core,_⟩:=inc_family_bound g sep apart sub (by
    intro R hr
    exact fives_bound gc (good R hr).2.1 size (good R hr).1 (fun l hl=>(out 6 l hl).1)
      (djL.mpr fun l lr le=>(out 6 l le).2.2 (mBi.mpr ⟨R,hr,lr⟩)))
  exact aux28_inc_lower_mult nq gc car many cost (out 6) size (Z:=Z) sdiff_subset base core
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem sparse_marked_budget (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (ac:a∈C) (seven:a.card=7)
    (hit:0<holes E a)
    (few:(C.filter (fun l=>l.card=7)).card≤2)
    (clean:∀l∈C,l≠a→l.card=7→holes E l=0)
    (sparse:∀x∈Z,a∉S x→(S x∩E).card≤1→3≤(S x∩C).card) :
    34≤(∑ x∈Z,(S x∩C).card) +
      2*(Z.filter fun x=>a∈S x).card +
      3*(Z.filter fun x=>a∉S x∧4≤(S x∩E).card).card := by
  let K:=C.erase a
  let T:=(K ×ˢ E).filter fun p=>Disjoint p.1 p.2
  have ub:T.card≤2 := by
    obtain ⟨t,ht⟩:=card_pos.mp hit
    have sub:T⊆(((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).erase (a,t)) := by
      intro p hp
      obtain ⟨u,d⟩:=mFil.mp hp
      obtain ⟨ll,te⟩:=mem_product.mp u
      refine mDel.mpr ⟨?_,mFil.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase ll,te⟩,d⟩⟩
      intro eq
      subst p
      exact (mDel.mp ll).1 rfl
    have h:=cLe sub
    rw [cDel (mFil.mpr ⟨mem_product.mpr
      ⟨ac,(mFil.mp ht).1⟩,(mFil.mp ht).2⟩)] at h
    omega
  have es:(∑ x∈Z,∑ l∈S x∩K,holes E l)≤2:=holes_sum_cap ub
    (fun l hl p=>unique l (mem_of_mem_erase hl)
      (fun h=>Nat.ne_of_gt p (clean l (mem_of_mem_erase hl) (mDel.mp hl).1 h)))
  have per (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩K,holes E l) +
      2*(if a∈S x then 1 else 0) +
      3*(if a∉S x∧4≤(S x∩E).card then 1 else 0) := by
    by_cases ax:a∈S x
    · have h:=card_pos.mpr (show (S x∩C).Nonempty from ⟨a,mInt.mpr ⟨ax,ac⟩⟩)
      rw [if_pos ax]
      omega
    have eq:S x∩K=S x∩C := by
      ext l
      simp only [K,mInt,mDel]
      exact ⟨fun ⟨h,_,k⟩=>⟨h,k⟩,fun ⟨h,k⟩=>⟨h,fun e=>ax (e ▸ h),k⟩⟩
    rw [eq]
    by_cases high:4≤(S x∩E).card
    · rw [if_neg ax,if_pos (And.intro ax high)]
      omega
    let L:=C.filter (fun l=>l.card=7)
    have s:(S x∩L).card≤1 := by
      have h:=cLe (show S x∩L⊆L.erase a from fun l hl =>
        mDel.mpr ⟨fun e=>ax (e ▸ (mInt.mp hl).1),(mInt.mp hl).2⟩)
      rw [cDel (show a∈L from mFil.mpr ⟨ac,seven⟩)] at h
      change L.card≤2 at few
      omega
    by_cases early:(S x∩E).card≤1
    · have:=sparse x hx ax early
      omega
    have b:=union_cost gc cap ne el sz nu out short (zx hx) (cov x hx) (by omega)
    dsimp only at b
    change 3≤(S x∩C).card+(S x∩L).card+_ ∧
      (_→_≤(S x∩L).card+_∧_) ∧
      (_→3≤(S x∩L).card+_∨4≤_+(S x∩L).card+_) at b
    have pos:0<(S x∩C).card := by
      by_contra! no
      have none:=card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
      rw [none,sum_empty,card_empty] at b
      omega
    by_cases two:(S x∩E).card=2
    · have:=b.2.2 two
      omega
    have h:=(b.2.1 (by omega)).1
    by_cases one:(S x∩C).card=1
    · by_cases p:0<(S x∩L).card
      · obtain ⟨l,hl⟩:=card_pos.mp p
        obtain ⟨ls,ll⟩:=mInt.mp hl
        obtain ⟨lc,seven⟩:=mFil.mp ll
        have hit:S x∩C={l}:=(subEq
          (singSub.mpr (mInt.mpr ⟨ls,lc⟩)) (by rw [one,card_singleton])).symm
        rw [hit,sum_singleton,clean l lc (fun e=>ax (e ▸ ls)) seven] at h
        rw [card_singleton] at h
        omega
      omega
    omega
  have ag:=sumLe per
  simp only [sumAdd,← mul_sum,← sum_filter,sumK,smul_eq_mul,zs,mul_one] at ag
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem sparse_marked_both (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (al:IsLine A a) (ac:a∈C) (seven:a.card=7)
    (small:(a∩Z).card≤1) (hit:0<holes E a)
    (few:(C.filter (fun l=>l.card=7)).card≤2)
    (clean:∀l∈C,l≠a→l.card=7→holes E l=0)
    (sparse:∀x∈Z,a∉S x→(S x∩E).card≤1→3≤(S x∩C).card)
    (use:(Z.filter fun x=>a∈S x).card≤5)
    (total:(∑ x∈Z,(S x∩C).card)≤20) :
    4≤(Z.filter fun x=>a∈S x).card∧holes E a=1 ∧
    (Z.filter fun x=>a∉S x∧4≤(S x∩E).card).card=2 ∧
    ∃t∈E,Disjoint a t∧∃x∈Z,a∉S x∧S x∩E=E.erase t ∧
      ∃y∈Z,a∉S y∧t∈S y∧4≤(S y∩E).card∧x≠y := by
  let H:=Z.filter fun x=>a∉S x∧4≤(S x∩E).card
  have p:=sparse_marked_budget gc cap ne el sz nu out short zx zs cov pairs unique ac seven
    hit few clean sparse
  change 34≤_+_+3*H.card at p
  have large:2≤ H.card := by omega
  have off:∃x∈H,x∉a := by
    by_contra! bad
    have b:=(cLe (show H⊆a∩Z from fun x hx =>
      mInt.mpr ⟨bad x hx,(mFil.mp hx).1⟩)).trans small
    omega
  obtain ⟨x,xh,xa⟩:=off
  obtain ⟨xz,ax,mx⟩:=mFil.mp xh
  have miss (t) (_te:t∈E) (d:Disjoint a t):t∉S x :=
    fun tx=>ax (use_avoider al seven d tx (cov x xz) xa)
  have count:holes E a=1 := by
    have b:=cLe (show E.filter (fun t=>Disjoint a t)⊆E \ S x from fun t ht =>
      mDiff.mpr ⟨(mFil.mp ht).1,miss t (mFil.mp ht).1 (mFil.mp ht).2⟩)
    have k:=cSplit E (S x)
    rw [inter_comm,ne] at k
    unfold holes at hit ⊢
    omega
  obtain ⟨t,te'⟩:=card_pos.mp hit
  obtain ⟨te,d⟩:=mFil.mp te'
  have same (y) (hy:y∈H) (ty:t∉S y):S y∩E=E.erase t := by
    apply subEq
    · intro l hl
      obtain ⟨ly,le⟩:=mInt.mp hl
      exact mDel.mpr ⟨fun h=>ty (h ▸ ly),le⟩
    rw [cDel te,ne]
    exact (mFil.mp hy).2.2
  have hs:H⊆Z:=filSub _ _
  have us (l) (lc:l∈C) (n:l.card≠7):(H.filter fun y=>l∈S y).card≤1 :=
    (cLe (filter_subset_filter _ hs)).trans (unique l lc n)
  have cs (y) (hy:y∈H) (l) (hl:l∈S y∩C) (s:l.card=7):holes E l=0 :=
    clean l (mInt.mp hl).2 (fun e=>(mFil.mp hy).2.1 (e ▸ (mInt.mp hl).1)) s
  have bound:H⊆insert x (a∩Z) := by
    intro y hy
    obtain ⟨yz,ay,_⟩:=mFil.mp hy
    by_cases ty:t∈S y
    · apply mem_insert_of_mem
      refine mInt.mpr ⟨?_,yz⟩
      exact by_contradiction fun ya=>ay (use_avoider al seven d ty (cov y yz) ya)
    have eq:=union_full_clean gc ne el sz nu short (hs.trans zx)
      (fun z hz=>cov z (hs hz)) us cs xh hy te (same x xh (miss t te d))
      (by rw [← same y hy ty];exact intL)
    exact mem_insert.mpr (Or.inl eq.symm)
  have h:=(cLe bound).trans (card_insert_le _ _)
  obtain ⟨y,yh⟩:=card_pos.mp (show 0<(H.erase x).card by rw [cDel xh];omega)
  obtain ⟨yx,hy⟩:=mDel.mp yh
  obtain ⟨yz,ay,my⟩:=mFil.mp hy
  refine ⟨by omega,count,show H.card=2 by omega,t,te,d,x,xz,ax,same x xh (miss t te d),y,yz,ay,?_,my,yx.symm⟩
  by_contra ty
  exact yx (union_full_clean gc ne el sz nu short (hs.trans zx)
      (fun z hz=>cov z (hs hz)) us cs xh hy te (same x xh (miss t te d))
      (by rw [← same y hy ty];exact intL)).symm
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem sparse_marked_geo {y:Point}
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (cx:IsCover A x B) (cy:IsCover A y C) (te:t∈E) (se:s∈E)
    (ts:t≠s) (fx:B∩E=E.erase t) (fy:C∩E=E.erase s):x∈t := by
  let D:=(E.erase t).erase s
  have de:D⊆E:=(erase_subset ..).trans (erase_subset ..)
  have dn:D.card=3 := by
    unfold D
    rw [cDel (mDel.mpr ⟨ts.symm,se⟩),cDel te,ne]
  have ub:(D.biUnion id).card≤18:=(card_biUnion_le_card_mul D id 6
    (fun l hl=>(sz l (de hl)).le)).trans (by rw [dn])
  let X:=(E.erase t).biUnion id
  let Y:=(E.erase s).biUnion id
  have sub:X∩Y⊆D.biUnion id∪(t∩s) := by
    intro p hp
    obtain ⟨px,py⟩:=mInt.mp hp
    obtain ⟨i,hi,pi⟩:=mBi.mp px
    obtain ⟨j,hj,pj⟩:=mBi.mp py
    by_cases his:i=s
    · by_cases jt:j=t
      · exact inUnR _ (mInt.mpr ⟨jt ▸ pj,his ▸ pi⟩)
      exact inUnL _ (mBi.mpr ⟨j,mDel.mpr
        ⟨(mDel.mp hj).1,mDel.mpr ⟨jt,mem_of_mem_erase hj⟩⟩,pj⟩)
    exact inUnL _ (mBi.mpr ⟨i,mDel.mpr ⟨his,hi⟩,pi⟩)
  have m:=(cLe sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ub ((el t te).overlap (el s se) ts)))
  have u:(X∪Y).card≤27 := by
    refine (cLe (union_subset ?_ ?_)).trans nu.le
    · exact biUnion_subset.mpr fun l hl p hp=>mBi.mpr ⟨l,mem_of_mem_erase hl,hp⟩
    · exact biUnion_subset.mpr fun l hl p hp=>mBi.mpr ⟨l,mem_of_mem_erase hl,hp⟩
  have v:=cUnI X Y
  have nx:X.card=21+(t∩doubles E).card:=four_size te nu (sz t te)
  have ny:Y.card=21+(s∩doubles E).card:=four_size se nu (sz s se)
  have lx:=four_loc cx te (el t te) (sz t te) fx ne
  have ly:=(four_loc cy se (el s se) (sz s se) fy ne).1
  exact lx.2 (by omega)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem sparse_marked_local (gc:IsGC 7 A)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) (ac:a∈C) (ab:a∈B) (seven:a.card=7)
    (te:t∈E) (tb:t∉B) (d:Disjoint a t) (h:holes E a=1)
    (low:(B∩E).card≤3):2≤(B∩C).card := by
  by_contra! few
  have sub:B.biUnion id⊆a∪(B.erase a).biUnion (fun l=>l \ a) := by
    intro p hp
    obtain ⟨l,lb,pl⟩:=mBi.mp hp
    by_cases pa:p∈a
    · exact inUnL _ pa
    exact inUnR _ (mBi.mpr
      ⟨l,mDel.mpr ⟨fun e=>pa (e ▸ pl),lb⟩,mDiff.mpr ⟨pl,pa⟩⟩)
  have each (l) (hl:l∈B.erase a):(l \ a).card≤4+(if l∈E then 1 else 0) := by
    obtain ⟨la,lb⟩:=mDel.mp hl
    split
    · rename_i le
      have n:¬Disjoint a l := by
        intro dl
        unfold holes at h
        have e:=card_le_one.mp h.le l (mFil.mpr ⟨le,dl⟩) t (mFil.mpr ⟨te,d⟩)
        exact tb (e ▸ lb)
      have z:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp n)
      rw [inter_comm] at z
      have u:=cSplit l a
      have:=sz l le
      omega
    · rename_i le
      have lc:l∉C:=fun m=>la (card_le_one.mp (show (B∩C).card≤1 by omega)
        l (mInt.mpr ⟨lb,m⟩) a (mInt.mpr ⟨ab,ac⟩))
      exact (cLe sdiff_subset).trans (short _ (cov.2.1 l lb) lc le)
  have k:=(cLe sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (cBi.trans (sumLe each)) _))
  rw [cov.2.2,cDel xa,gc.1,sumAdd,sumK,smul_eq_mul,
    cDel ab,cov.1,← card_filter,filInt] at k
  have v:=(cLe (inter_subset_inter (erase_subset a B) Subset.rfl)).trans low
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem sparse_marked_better (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (ac:a∈C) (seven:a.card=7)
    (hit:0<holes E a)
    (few:(C.filter (fun l=>l.card=7)).card≤2)
    (clean:∀l∈C,l≠a→l.card=7→holes E l=0)
    (sparse:∀x∈Z,a∉S x→(S x∩E).card≤1→3≤(S x∩C).card)
    (te:t∈E) (d:Disjoint a t) (h:holes E a=1)
    (skipT:∀x∈Z,a∈S x→t∉S x→(S x∩E).card≤3) :
    34≤(∑ x∈Z,(S x∩C).card) +
      (Z.filter fun x=>a∈S x).card+(Z.filter fun x=>a∈S x∧t∈S x).card +
      3*(Z.filter fun x=>a∉S x∧4≤(S x∩E).card).card := by
  let K:=C.erase a
  let T:=(K ×ˢ E).filter fun p=>Disjoint p.1 p.2
  have ub:T.card≤2 := by
    obtain ⟨t,ht⟩:=card_pos.mp hit
    have sub:T⊆(((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).erase (a,t)) := by
      intro p hp
      obtain ⟨u,d⟩:=mFil.mp hp
      obtain ⟨ll,te⟩:=mem_product.mp u
      refine mDel.mpr ⟨?_,mFil.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase ll,te⟩,d⟩⟩
      intro eq
      subst p
      exact (mDel.mp ll).1 rfl
    have h:=cLe sub
    rw [cDel (mFil.mpr ⟨mem_product.mpr
      ⟨ac,(mFil.mp ht).1⟩,(mFil.mp ht).2⟩)] at h
    omega
  have es:(∑ x∈Z,∑ l∈S x∩K,holes E l)≤2:=holes_sum_cap ub
    (fun l hl p=>unique l (mem_of_mem_erase hl)
      (fun h=>Nat.ne_of_gt p (clean l (mem_of_mem_erase hl) (mDel.mp hl).1 h)))
  have per (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩K,holes E l) +
      (if a∈S x then 1 else 0)+(if a∈S x∧t∈S x then 1 else 0) +
      3*(if a∉S x∧4≤(S x∩E).card then 1 else 0) := by
    by_cases ax:a∈S x
    · have hp:=card_pos.mpr (show (S x∩C).Nonempty from ⟨a,mInt.mpr ⟨ax,ac⟩⟩)
      rw [if_pos ax]
      by_cases tx:t∈S x
      · simp only [ax,tx,and_self,if_true]
        omega
      have cost:=sparse_marked_local gc sz short (zx hx) (cov x hx) ac ax seven te tx d
        (by assumption) (skipT x hx ax tx)
      omega
    have eq:S x∩K=S x∩C := by
      ext l
      simp only [K,mInt,mDel]
      exact ⟨fun ⟨h,_,k⟩=>⟨h,k⟩,fun ⟨h,k⟩=>⟨h,fun e=>ax (e ▸ h),k⟩⟩
    rw [eq]
    by_cases high:4≤(S x∩E).card
    · rw [if_neg ax,if_pos (And.intro ax high)]
      omega
    let L:=C.filter (fun l=>l.card=7)
    have s:(S x∩L).card≤1 := by
      have h:=cLe (show S x∩L⊆L.erase a from fun l hl =>
        mDel.mpr ⟨fun e=>ax (e ▸ (mInt.mp hl).1),(mInt.mp hl).2⟩)
      rw [cDel (show a∈L from mFil.mpr ⟨ac,seven⟩)] at h
      change L.card≤2 at few
      omega
    by_cases early:(S x∩E).card≤1
    · have:=sparse x hx ax early
      omega
    have b:=union_cost gc cap ne el sz nu out short (zx hx) (cov x hx) (by omega)
    dsimp only at b
    change 3≤(S x∩C).card+(S x∩L).card+_ ∧
      (_→_≤(S x∩L).card+_∧_) ∧
      (_→3≤(S x∩L).card+_∨4≤_+(S x∩L).card+_) at b
    have pos:0<(S x∩C).card := by
      by_contra! no
      have none:=card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
      rw [none,sum_empty,card_empty] at b
      omega
    by_cases two:(S x∩E).card=2
    · have:=b.2.2 two
      omega
    have h:=(b.2.1 (by omega)).1
    by_cases one:(S x∩C).card=1
    · by_cases p:0<(S x∩L).card
      · obtain ⟨l,hl⟩:=card_pos.mp p
        obtain ⟨ls,ll⟩:=mInt.mp hl
        obtain ⟨lc,seven⟩:=mFil.mp ll
        have hit:S x∩C={l}:=(subEq
          (singSub.mpr (mInt.mpr ⟨ls,lc⟩)) (by rw [one,card_singleton])).symm
        rw [hit,sum_singleton,clean l lc (fun e=>ax (e ▸ ls)) seven] at h
        rw [card_singleton] at h
        omega
      omega
    omega
  have ag:=sumLe per
  simp only [sumAdd,← mul_sum,← sum_filter,sumK,smul_eq_mul,zs,mul_one] at ag
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

-- With two seven-node carriers, assuming that only one has a miss forces incompatible cover counts.
theorem sparse_marked_end (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (al:IsLine A a) (ac:a∈C) (seven:a.card=7)
    (small:(a∩Z).card≤1) (hit:0<holes E a)
    (few:(C.filter (fun l=>l.card=7)).card≤2)
    (clean:∀l∈C,l≠a→l.card=7→holes E l=0)
    (sparse:∀x∈Z,a∉S x→(S x∩E).card≤1→3≤(S x∩C).card)
    (use:(Z.filter fun x=>a∈S x).card≤5)
    (total:(∑ x∈Z,(S x∩C).card)≤20)
    (smallt:∀t∈E,Disjoint a t→(t∩Z).card≤1)
    (uset:∀t∈E,Disjoint a t→(Z.filter fun x=>t∈S x).card≤4)
    (pencil:∀t∈E,Disjoint a t→5≤(Z.filter fun x=>a∈S x).card →
      (∀x∈t∩Z,a∉S x)→(Z.filter fun x=>t∈S x).card≤2):False := by
  obtain ⟨_,cost,num,t,te,d,x,xz,ax,fx,y,yz,ay,ty,my,xy⟩ :=
    sparse_marked_both gc cap ne el sz nu out short zx zs cov pairs unique al ac seven
      small hit few clean sparse use total
  have block (z) (zz:z∈Z) (sub:E.erase t⊆S z):x=z := by
    by_contra nx
    have big:=four_share gc (zx xz) (zx zz) nx (cov x xz) (cov z zz)
      (F:=E.erase t) (E:=E.erase t)
      (inter_eq_right.mpr (show E.erase t⊆S x by rw [← fx];exact intL)).symm
      (inter_eq_right.mpr sub).symm (by rw [cDel te,ne])
      ((card_biUnion_le_card_mul (E.erase t) id 6
        (fun l hl=>(sz l (mem_of_mem_erase hl)).le)).trans (by rw [cDel te,ne]))
    obtain ⟨l,hl,lf,big⟩:=big
    obtain ⟨lx,lz⟩:=mInt.mp hl
    have le:l∉E:=fun h=>lf (by rw [← fx];exact mInt.mpr ⟨lx,h⟩)
    have lc:l∈C := by
      by_contra bad
      have k:=(cLe (show l \ (E.erase t).biUnion id⊆l from sdiff_subset)).trans
        (short l ((cov x xz).2.1 l lx) bad le)
      omega
    have sev:l.card=7 := by
      by_contra bad
      exact nx (card_le_one.mp (unique l lc bad) x (mFil.mpr ⟨xz,lx⟩)
        z (mFil.mpr ⟨zz,lz⟩))
    have c:=holes_ub sz (show E.erase t⊆E from erase_subset ..) l
    rw [cDel te,ne,clean l lc (fun e=>ax (e ▸ lx)) sev] at c
    have degree:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
    have size:=four_size te nu (sz t te)
    have k:=cSplit ((E.erase t).biUnion id) l
    rw [inter_comm] at k
    have k':=cSplit l ((E.erase t).biUnion id)
    omega
  have see (z) (m:4≤(S z∩E).card) (s) (se:s∈E) (ns:s∉S z) :
      S z∩E=E.erase s := by
    apply subEq
    · intro l hl
      obtain ⟨lb,le⟩:=mInt.mp hl
      exact mDel.mpr ⟨fun h=>ns (h ▸ lb),le⟩
    rw [cDel se,ne]
    exact m
  have skipT (z) (zz:z∈Z) (az:a∈S z) (tz:t∉S z):(S z∩E).card≤3 := by
    by_contra! bad
    have eq:=block z zz (by rw [← see z bad t te tz];exact intL)
    exact ax (eq.symm ▸ az)
  have p:=sparse_marked_better gc cap ne el sz nu out short zx zs cov pairs unique ac seven
    hit few clean sparse te d cost skipT
  have ys:¬ E⊆S y:=fun h=>xy (block y yz ((erase_subset ..).trans h))
  obtain ⟨s,se,sy⟩:=not_subset.mp ys
  have xt:=sparse_marked_geo ne el sz nu (cov x xz) (cov y yz) te se
    (fun h=>sy (h ▸ ty)) fx (see y my s se sy)
  have off (z) (hz:z∈t∩Z):a∉S z := by
    have eq:=card_le_one.mp (smallt t te d) z hz x (mInt.mpr ⟨xt,xz⟩)
    rwa [eq]
  have le:(Z.filter fun z=>a∈S z∧t∈S z).card+1 ≤
      (Z.filter fun z=>t∈S z).card := by
    have incl:insert y (Z.filter fun z=>a∈S z∧t∈S z) ⊆
        Z.filter fun z=>t∈S z :=
      insert_subset (mFil.mpr ⟨yz,ty⟩) (fun z hz =>
        mFil.mpr ⟨(mFil.mp hz).1,(mFil.mp hz).2.2⟩)
    simpa [ay] using cLe incl
  have j:=uset t te d
  have h:=pencil t te d (by omega) off
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7

theorem sparse_union_pencil {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,∀v,IsLine A v→(v∩(A \ Q.biUnion id)).card≤3)
    (all:∀v,IsLine A v→v.card=7→v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7)
    {Z:Finset Point} (core:Z⊆R.biUnion id) (rare:(l∩Z).card≤1)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) (dis:Disjoint l t)
    (big:5≤(Z.filter fun x=>l∈S x).card)
    (off:∀x∈t∩Z,l∉S x):(Z.filter fun x=>t∈S x).card≤2 := by
  let V:=Z.filter fun x=>t∈S x
  let M:=A \ R.biUnion id
  let P:=users A S l \ M
  let K:=P∩users A S t
  let W:=Z.filter fun x=>l∈S x
  obtain ⟨lines,_,_⟩:=families _ rg
  have za:Z⊆A:=core.trans (biUnion_subset.mpr fun a ha=>(lines a ha).sub)
  have miss:M.card=6:=gc.1
  have sub:V \ l⊆K := by
    intro x hx
    obtain ⟨xv,xl⟩:=mDiff.mp hx
    obtain ⟨xz,xt⟩:=mFil.mp xv
    have user:x∈users A S t:=mFil.mpr ⟨za xz,xt⟩
    have sh:=ext_share_except (lines _ hl) seven cov dis (mDiff.mpr ⟨user,xl⟩)
    exact mInt.mpr ⟨mDiff.mpr ⟨sh,fun q=>(mDiff.mp q).2 (core xz)⟩,user⟩
  have u:M⊆users A S l:=fun x hx =>
    mFil.mpr ⟨(mDiff.mp hx).1,force _ rg x hx hl⟩
  have wp:W⊆P := by
    intro x hx
    obtain ⟨xz,xl⟩:=mFil.mp hx
    exact mDiff.mpr ⟨mFil.mpr ⟨za xz,xl⟩,fun q=>(mDiff.mp q).2 (core xz)⟩
  change 5≤ W.card at big
  have high:=cLe wp
  unfold P at high
  rw [cDiff u,miss] at high
  have eleven:=pencil_many h cap cov four three (lines _ hl) seven (by omega)
  have eq:W=P:=subEq wp (by
    unfold P
    rw [cDiff u,miss,eleven]
    omega)
  have k:K.card≤1 := by
    by_contra! many
    have joint:=poly_joint_bound h cap cov four three g families apart force short all
      rg gc budget hl seven eleven out tl
    obtain ⟨x,hx⟩:=(joint.2 many).2.2.1
    obtain ⟨xp,xt⟩:=mInt.mp hx
    have xw:x∈W:=eq.symm ▸ (show x∈P from xp)
    exact off x (mInt.mpr ⟨xt,(mFil.mp xw).1⟩) (mFil.mp xw).2
  have v:=cLe sub
  have c:=cSplit V l
  have b:(V∩l).card≤1 := by
    rw [inter_comm]
    exact (cLe (inter_subset_inter (Subset.refl _) (filSub ..))).trans rare
  change V.card≤2
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem row_weight (gc:IsGC 7 A) (cap:Capped A 7)
    (sev:∀t,IsLine A t→t.card=7→t∈L)
    (short:∀t,IsLine A t→t∉C→t∉E→t.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (dis:Disjoint C E) :
    let d:=(B∩C).card+(B∩E).card
    let r:=(B∩L).card
    7≤2*d+r∧∀l∈B∩C,(∀t∈B∩C,l≠t→(t∩l).Nonempty) →
      6≤ d+r+holes (B∩E) l := by
  intro d r
  have mass (t) (ht:t∈B):t.card≤4+2*(if t∈C then 1 else 0) +
      2*(if t∈E then 1 else 0)+(if t∈L then 1 else 0) := by
    have h:=cov.2.1 t ht
    have:=h.le cap
    have:=sev t h
    have:=short t h
    split_ifs <;> grind
  have agg:=sumLe mass
  simp only [sumAdd,← mul_sum,← sum_filter,filInt,
    sumK,smul_eq_mul,mul_one,cov.1] at agg
  have n:(B.biUnion id).card=35 := by rw [cov.2.2,cDel xa,gc.1]
  have total:(B.biUnion id).card≤∑ t∈B,t.card:=cBi
  constructor
  · unfold d r
    omega
  intro a ha meet
  let D:=(B∩E).filter fun t=>Disjoint a t
  have hit (t) (tb:t∈B) (tc:t∈C∪E) (out:t∉insert a D):(t∩a).Nonempty := by
    rcases mem_union.mp tc with c|e
    · exact meet t (mInt.mpr ⟨tb,c⟩) (fun eq=>out (mem_insert.mpr (Or.inl eq.symm)))
    rw [← not_disjoint_iff_nonempty_inter,disjoint_comm]
    exact fun h=>out (mem_insert_of_mem (mFil.mpr ⟨mInt.mpr ⟨tb,e⟩,h⟩))
  have p:=Demand.overlap (mInt.mp ha).1 (mem_insert_self _ _) hit
  rw [inter_union_distrib_left,cUnD
    ((dis.mono_left intR).mono_right intR)] at p
  have le:(B∩insert a D).card≤ holes (B∩E) a+1 :=
    (cLe intR).trans (card_insert_le ..)
  unfold d r
  omega

theorem row_meet (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (sev:∀t,IsLine A t→t.card=7→t∈L)
    (xz:x∈Z) (cov:IsCover A x B) :
    ∀a∈B∩G.biUnion id,∀b∈B∩G.biUnion id,a≠b →
      (b∩a).Nonempty∨a∈L∧b∈L := by
  intro a ha b hb ab
  obtain ⟨R,hr,ar⟩:=mBi.mp (mInt.mp ha).2
  obtain ⟨Q,hq,bq⟩:=mBi.mp (mInt.mp hb).2
  by_cases same:R=Q
  · subst Q
    have d:=fam R hr
    have p:=H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (core R hr xz) cov
    have aa:=mInt.mpr ⟨(mInt.mp ha).1,ar⟩
    have bb:=mInt.mpr ⟨(mInt.mp hb).1,bq⟩
    have hi:1<(B∩R).card:=one_lt_card.mpr ⟨a,aa,b,bb,ab⟩
    have two:=le_antisymm p.1 hi
    have eq:({a,b}:Finset (Finset Point))=B∩R:=subEq
      (insert_subset aa (singSub.mpr bb)) (by rw [two,card_pair ab])
    have big:=p.2 two
    rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
    have al:=(d.2.1 a ar).le cap
    have bl:=(d.2.1 b bq).le cap
    have u:=card_union_le a b
    exact Or.inr ⟨sev _ (d.2.1 a ar) (by omega),sev _ (d.2.1 b bq) (by omega)⟩
  obtain ⟨dis,off⟩:=sep R hr Q hq same
  have full:=poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
    cov (mInt.mp ha).1
  exact Or.inl (card_pos.mp (by rw [inter_comm,poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide))
end OMA.S_g_gasca_maeztu_7.Mark
end
section
namespace OMA.S_g_gasca_maeztu_7.Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem add_columns (B F H:Finset (Finset Point)) (sub:F⊆H) :
    (B∩H).card=(B∩(H \ F)).card+(B∩F).card := by
  have eq:B∩H=B∩(H \ F)∪(B∩F) := by
    ext t
    simp
    exact ⟨fun ⟨tb,th⟩=>by by_cases tf:t∈F <;> simp [tb,th,tf],
      fun h=>h.elim (fun ⟨tb,th,_⟩=>⟨tb,th⟩) (fun ⟨tb,tf⟩=>⟨tb,sub tf⟩)⟩
  have dj:Disjoint (B∩(H \ F)) (B∩F) :=
    djL.mpr fun _ h k=>(mDiff.mp (mInt.mp h).2).2 (mInt.mp k).2
  rw [eq,cUnD dj]

theorem ext_count (ne:E.card=5) (zx:Z⊆A)
    (sub:F⊆E) (ext:∀t∈E,(users A S t∩Z).card≤7)
    (off:∀t∈F,(users A S t∩Z).card≤4) :
    (∑ x∈Z,(S x∩E).card)+3*F.card≤35 := by
  have lo:=Demand.count off zx
  have hi:=Demand.count (B:=E \ F) (fun t ht=>ext _ (mDiff.mp ht).1) zx
  rw [cDiff sub,ne] at hi
  rw [sum_congr rfl (fun x _=>add_columns (S x) _ _ sub),sumAdd]
  have:=cLe sub
  omega

theorem count_exclusive (zx:Z⊆A)
    (cov:∀x∈Z,IsCover A x (S x))
    (bl:IsLine A b) (sb:b.card=7)
    (rare:(b∩Z).card≤1)
    (db:∀t∈H,Disjoint b t)
    (off:∀t∈F,(users A S t∩(Z \ a)).card≤3) :
    let W:=Z.filter fun x=>a∈S x∧b∉S x
    (∑ x∈W,(S x∩F).card)+2*(F∩H).card≤3*F.card ∧
      (∑ x∈W,(S x∩F).card)≤ W.card*F.card := by
  intro W
  have wz:W⊆Z:=filSub ..
  have wa:W⊆Z \ a := by
    intro x hx
    obtain ⟨xz,ax,_⟩:=mFil.mp hx
    refine mDiff.mpr ⟨xz,?_⟩
    intro xa
    have p:x∈(S x).biUnion id:=mBi.mpr ⟨a,ax,xa⟩
    rw [(cov x xz).2.2] at p
    exact notMem_erase _ _ p
  have low (t) (ht:t∈F∩H):(users A S t∩W).card≤1 := by
    refine (cLe ?_).trans rare
    intro x hx
    obtain ⟨m,w⟩:=mInt.mp hx
    obtain ⟨xz,_,bx⟩:=mFil.mp w
    refine mInt.mpr ⟨?_,xz⟩
    by_contra no
    exact bx (use_avoider bl sb (db t (mInt.mp ht).2) (mFil.mp m).2 (cov x xz) no)
  have up (t) (ht:t∈F \ (F∩H)):(users A S t∩W).card≤3 :=
    (cLe (inter_subset_inter Subset.rfl wa)).trans (off t (mDiff.mp ht).1)
  have sub:F∩H⊆F:=intL
  constructor
  · have big:=Demand.count up (wz.trans zx)
    have small:=Demand.count low (wz.trans zx)
    rw [cDiff sub] at big
    rw [sum_congr rfl (fun x _=>add_columns (S x) _ _ sub),sumAdd]
    have:=cLe sub
    omega
  have b (x) (_:x∈W):(S x∩F).card≤ F.card:=cLe intR
  have k:=sumLe b
  rw [sumK,smul_eq_mul] at k
  exact k
end OMA.S_g_gasca_maeztu_7.Mark
end
section
namespace OMA.S_g_gasca_maeztu_7.Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem numeric {p f h i n j k a b u:ℕ}
    (lf:1≤ f) (lh:1≤ h) (miss:f+h≤3)
    (union:n+i=f+h) (le':i≤ h)
    (high:u+3*n≤35)
    (pure:p≤2)
    (joint:(k=1∧j≤3)∨(k=2∧j≤1))
    (cost:a+2*i≤3*f) (cost':b+2*i≤3*h)
    (price:f=1→a+j≤5) (price':h=1→b+j≤5)
    (goal:60≤20+u+p+k*j+a+b):False := by
  rcases joint with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

theorem partition (Z:Finset Point) (S:Point→Finset (Finset Point)) (a b:Finset Point) :
    (Z.filter fun x=>a∈S x∧b∉S x).card +
      (Z.filter fun x=>a∈S x∧b∈S x).card =
      (Z.filter fun x=>a∈S x).card := by
  have h:=card_filter_add_card_filter_not (s:=Z.filter (fun x=>a∈S x))
    (fun x=>b∈S x)
  rw [filter_filter,filter_filter] at h
  rw [add_comm]
  exact h
end OMA.S_g_gasca_maeztu_7.Mark
end
section
namespace OMA.S_g_gasca_maeztu_7.Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem low_holes (ac:a∈C) (bc:b∈C) (ab:a≠b)
    (pa:0<holes E a) (pb:0<holes E b)
    (ub:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3) :
    holes E a+holes E b≤3∧∀l∈C,l∉({a,b}:Finset _)→holes E l≤1 := by
  have total:(∑ l∈C,holes E l)≤3 := by
    rw [card_filter,sum_product] at ub
    unfold holes
    simp_rw [card_filter]
    exact ub
  have sub:({a,b}:Finset _)⊆C:=insert_subset ac (singSub.mpr bc)
  constructor
  · have h:=(sum_le_sum_of_subset sub).trans total
    rw [sum_pair ab] at h
    exact h
  intro l lc n
  have h:=(sum_le_sum_of_subset (insert_subset lc sub)).trans total
  rw [sum_insert n,sum_pair ab] at h
  omega

theorem just_one (lB:l∈B) (lC:l∈C)
    (alone:B∩L={l})
    (meet:∀a∈B∩C,∀b∈B∩C,a≠b →
      (b∩a).Nonempty∨a∈L∧b∈L)
    (row:∀a∈B∩C,(∀t∈B∩C,a≠t→(t∩a).Nonempty) →
      6≤(B∩C).card+(B∩E).card+(B∩L).card+holes (B∩E) a) :
    5≤(B∩C).card+(B∩E).card+(B∩E.filter (fun t=>Disjoint l t)).card := by
  have h:=row l (mInt.mpr ⟨lB,lC⟩) (by
    intro t ht n
    rcases meet l (mInt.mpr ⟨lB,lC⟩) t ht n with m|⟨_,h⟩
    · exact m
    have k:t∈B∩L:=mInt.mpr ⟨(mInt.mp ht).1,h⟩
    rw [alone,inSing] at k
    exact (n k.symm).elim)
  have e:(B∩E).filter (fun t=>Disjoint l t)=B∩E.filter (fun t=>Disjoint l t) := by
    ext t
    simp [and_assoc]
  unfold holes at h
  rw [alone,card_singleton,e] at h
  omega

theorem charge {k:ℕ} (ac:a∈C) (bc:b∈C) (ab:a≠b) (pair:L={a,b})
    (fk:1≤ k)
    (fa:F=E.filter (fun t=>Disjoint a t)) (hb:H=E.filter (fun t=>Disjoint b t))
    (normal:∀l∈C,l∉({a,b}:Finset _)→holes E l≤1)
    (meet:∀a∈B∩C,∀b∈B∩C,a≠b →
      (b∩a).Nonempty∨a∈L∧b∈L)
    (mass:7≤2*((B∩C).card+(B∩E).card)+(B∩L).card)
    (row:∀a∈B∩C,(∀t∈B∩C,a≠t→(t∩a).Nonempty) →
      6≤(B∩C).card+(B∩E).card+(B∩L).card+holes (B∩E) a)
    (sibling:a∈B→b∈B→(B∩E).card≤1→(B∩C).card=2→2≤ k) :
    5≤(B∩C).card+(B∩E).card +
      (if (B∩C).card=0 then 1 else 0) +
      (if a∈B∧b∈B then k else 0) +
      (if a∈B∧b∉B then (B∩F).card else 0) +
      (if b∈B∧a∉B then (B∩H).card else 0) := by
  by_cases ax:a∈B
  · by_cases bx:b∈B
    · rw [if_pos (show a∈B∧b∈B from ⟨ax,bx⟩)]
      have full:B∩L=L:=inter_eq_right.mpr
        (by rw [pair]; exact insert_subset ax (singSub.mpr bx))
      have s:(B∩L).card=2 := by rw [full,pair,card_pair ab]
      have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl
        (by rw [pair]; exact insert_subset ac (singSub.mpr bc))
      have big:=cLe sub
      by_cases high:4≤(B∩C).card+(B∩E).card
      · omega
      by_cases two:(B∩C).card=2
      · have:=sibling ax bx (by omega) two
        omega
      have zero:B∩E=∅:=card_eq_zero.mp (by omega)
      obtain ⟨l,lc,nl⟩:=not_subset.mp (show ¬B∩C⊆B∩L from
        fun h=>by have:=cLe h; omega)
      have no:l∉L:=fun h=>nl (mInt.mpr ⟨(mInt.mp lc).1,h⟩)
      have m:=row l lc (fun t ht d=>(meet l lc t ht d).resolve_right (fun h=>no h.1))
      have e:holes (B∩E) l=0 := by simp [holes,zero]
      omega
    · rw [if_pos (show a∈B∧b∉B from ⟨ax,bx⟩),fa]
      have m:=just_one ax ac (L:=L) (by rw [pair]; ext t; simp; grind) meet row
      omega
  by_cases bx:b∈B
  · rw [if_pos (show b∈B∧a∉B from ⟨bx,ax⟩),hb]
    have m:=just_one bx bc (L:=L) (by rw [pair]; ext t; simp; grind) meet row
    omega
  have z:B∩L=∅ := by rw [pair]; ext t; simp; grind
  rw [z,card_empty] at mass
  by_cases zero:(B∩C).card=0
  · rw [if_pos zero]
    omega
  obtain ⟨l,hl⟩:=card_pos.mp (Nat.pos_of_ne_zero zero)
  have no:l∉L := by
    intro ll
    have m:l∈B∩L:=mInt.mpr ⟨(mInt.mp hl).1,ll⟩
    rw [z] at m
    exact notMem_empty l m
  have m:=row l hl (fun t ht d=>(meet l hl t ht d).resolve_right (fun h=>no h.1))
  rw [z,card_empty] at m
  rw [pair] at no
  have le:holes (B∩E) l≤ holes E l:=cLe (filter_subset_filter _ intR)
  have:=normal l (mInt.mp hl).2 no
  omega
end OMA.S_g_gasca_maeztu_7.Mark
end
section
namespace OMA.S_g_gasca_maeztu_7.Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem contradict {k:ℕ} (gc:IsGC 7 A)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (ne:E.card=5) (sz:∀t∈E,t.card=6)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (ac:a∈C) (bc:b∈C) (ab:a≠b) (pair:L={a,b})
    (al:IsLine A a) (sa:a.card=7) (bl:IsLine A b) (sb:b.card=7)
    (ra:(a∩Z).card≤1) (rb:(b∩Z).card≤1)
    (pa:0<holes E a) (pb:0<holes E b)
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (ua:(Z.filter fun x=>a∈S x).card≤5)
    (ub:(Z.filter fun x=>b∈S x).card≤5)
    (total:(∑ x∈Z,(S x∩C).card)≤20)
    (ext:∀t∈E,(users A S t∩Z).card≤7)
    (offa:∀t∈E,Disjoint a t →
      (users A S t∩Z).card≤4∧(users A S t∩(Z \ a)).card≤3)
    (offb:∀t∈E,Disjoint b t →
      (users A S t∩Z).card≤4∧(users A S t∩(Z \ b)).card≤3)
    (meet:∀x∈Z,∀a∈S x∩C,∀b∈S x∩C,a≠b →
      (b∩a).Nonempty∨a∈L∧b∈L)
    (wt:∀x∈Z,
      7≤2*((S x∩C).card+(S x∩E).card)+(S x∩L).card ∧
      ∀l∈S x∩C,(∀t∈S x∩C,l≠t→(t∩l).Nonempty) →
      6≤(S x∩C).card+(S x∩E).card+(S x∩L).card+holes (S x∩E) l)
    (joint:(k=1∧(Z.filter fun x=>a∈S x∧b∈S x).card≤3) ∨
      (k=2∧(Z.filter fun x=>a∈S x∧b∈S x).card≤1))
    (sib:∀x∈Z,a∈S x→b∈S x→(S x∩E).card≤1→(S x∩C).card=2→2≤ k) :
    False := by
  let F:=E.filter fun t=>Disjoint a t
  let H:=E.filter fun t=>Disjoint b t
  obtain ⟨miss,normal⟩:=low_holes ac bc ab pa pb pairs
  have pure (x) (hx:x∈Z) (none:(S x∩C).card=0):4≤(S x∩E).card := by
    have lc:L⊆C := by rw [pair]; exact insert_subset ac (singSub.mpr bc)
    have ht:=(wt x hx).1
    have b:=cLe (inter_subset_inter (Subset.refl (S x)) lc)
    omega
  have pu:(Z.filter fun x=>(S x∩C).card=0).card≤2 := by
    refine (cLe ?_).trans (union_marked gc ne sz short unique zx cov al ac sa ra pa)
    intro x hx
    obtain ⟨xz,h⟩:=mFil.mp hx
    refine mFil.mpr ⟨xz,pure x xz h,?_⟩
    intro l hl
    rw [card_eq_zero.mp h] at hl
    exact (notMem_empty l hl).elim
  have off (t) (ht:t∈F∪H):(users A S t∩Z).card≤4 := by
    rcases mem_union.mp ht with f|h
    · obtain ⟨te,d⟩:=mFil.mp f
      exact (offa t te d).1
    obtain ⟨te,d⟩:=mFil.mp h
    exact (offb t te d).1
  have ext':=ext_count ne zx (show F∪H⊆E from union_subset (filSub ..)
    (filSub ..)) ext off
  have fa (t) (ht:t∈F):Disjoint a t:=(mFil.mp ht).2
  have hb (t) (ht:t∈H):Disjoint b t:=(mFil.mp ht).2
  obtain ⟨cost,price⟩:=count_exclusive zx cov bl sb rb hb
    (fun t (ht:t∈F)=>(offa t (mFil.mp ht).1 (fa t ht)).2)
  obtain ⟨cost',price'⟩:=count_exclusive zx cov al sa ra fa
    (fun t (ht:t∈H)=>(offb t (mFil.mp ht).1 (hb t ht)).2)
  rw [inter_comm H F] at cost'
  have ka:=partition Z S a b
  have kb:=partition Z S b a
  have eq:(Z.filter fun x=>b∈S x∧a∈S x) =
      (Z.filter fun x=>a∈S x∧b∈S x) := by
    ext x
    simp [and_comm]
  rw [eq] at kb
  have fk:1≤ k := by omega
  have ag:=sumLe fun x (hx:x∈Z) =>
    charge ac bc ab pair fk (show F=_ from rfl) (show H=_ from rfl)
      normal (meet x hx) (wt x hx).1 (wt x hx).2 (sib x hx)
  simp only [sumAdd,← sum_filter,sumK,smul_eq_mul,zs,mul_one] at ag
  rw [mul_comm _ k] at ag
  refine numeric (show 1≤ F.card from pa) (show 1≤ H.card from pb) miss
    (cUnI F H) (cLe intR) ext' pu joint cost cost'
    ?_ ?_ ?_
  · intro e
    rw [e,mul_one] at price
    omega
  · intro e
    rw [e,mul_one] at price'
    omega
  omega
end OMA.S_g_gasca_maeztu_7.Mark
end
section
namespace OMA.S_g_gasca_maeztu_7.Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem joint {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,∀v,IsLine A v→(v∩(A \ Q.biUnion id)).card≤3)
    (all:∀v,IsLine A v→v.card=7→v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7)
    {Z:Finset Point} (core:Z⊆R.biUnion id)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) :
    (Z.filter fun x=>l∈S x∧t∈S x).card≤3 := by
  let M:=A \ R.biUnion id
  let K:=(users A S l \ M)∩users A S t
  obtain ⟨lines,_,_⟩:=families _ rg
  have za:Z⊆A:=core.trans (biUnion_subset.mpr fun a ha=>(lines a ha).sub)
  have small:(users A S l \ M).card≤3∨(users A S l).card=11 := by
    have u:M⊆users A S l:=fun x hx =>
      mFil.mpr ⟨(mDiff.mp hx).1,force _ rg x hx hl⟩
    have miss:M.card=6:=gc.1
    rw [cDiff u,miss]
    by_cases big:10≤(users A S l).card
    · exact Or.inr (pencil_many h cap cov four three (lines _ hl) seven big)
    exact Or.inl (by omega)
  have bound:K.card≤3 := by
    rcases small with lo|high
    · exact (cLe intL).trans lo
    exact (poly_joint_bound h cap cov four three g families apart force short all
      rg gc budget hl seven high out tl).1
  refine (cLe ?_).trans bound
  intro x hx
  obtain ⟨xz,lx,tx⟩:=mFil.mp hx
  exact mInt.mpr ⟨mDiff.mpr ⟨mFil.mpr ⟨za xz,lx⟩,
    fun z=>(mDiff.mp z).2 (core xz)⟩,mFil.mpr ⟨za xz,tx⟩⟩

theorem sibling_count (cap:Capped A 7)
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (cov:∀x∈Z,IsCover A x (S x)) (fam:DenseFamily A R) (core:Z⊆R.biUnion id)
    (ar:a∈R) (br:b∈R) (ab:a≠b)
    (paid:(Z.filter fun x=>(S x∩R).card=2).card≤1) :
    (Z.filter fun x=>a∈S x∧b∈S x).card≤1 := by
  refine (cLe ?_).trans paid
  intro x hx
  obtain ⟨xz,ax,bx⟩:=mFil.mp hx
  have hi:=H1Cap.reuse cap four three fam.2.1 fam.1 fam.2.2 (core xz) (cov x xz)
  have lo:1<(S x∩R).card:=one_lt_card.mpr
    ⟨a,mInt.mpr ⟨ax,ar⟩,b,mInt.mpr ⟨bx,br⟩,ab⟩
  exact mFil.mpr ⟨xz,le_antisymm hi.1 lo⟩
end OMA.S_g_gasca_maeztu_7.Mark
end
section
namespace OMA.S_g_gasca_maeztu_7
open Mark

-- Combine the charge and incidence estimates. Here a miss means no common node in X.
theorem union_mark_range :
  let P:=Finset (ℝ × ℝ)
  ∀X:P,IsGC 7 X →
    let ln:=fun Y l:P=>∃u:ℝ × ℝ × ℝ,
      (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀l,ln X l→l.card≤7) →
    (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀D:Finset P,(∀l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R:Finset P=>X \ R.biUnion id
    ∀G:Finset (Finset P),G.card=4 →
    (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card) →
    (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀R∈G,IsGC 2 (M R)∧(∀l,ln X l→(l∩M R).card≤3)∧
      (let T:=(M R).powerset.filter fun l=>ln (M R) l∧l.card=3
       3≤ T.card∧T.card≤4)∧
      ∀x∈M R,∀S:Finset P,S.card=7 →
        (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤ l.card) →
    (∀R∈G,∀Q∈G,R≠Q →
      (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1)) +
      (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1) →
      (∑ R∈G,∑ l∈R,l.card)≤123 →
    (∀R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
    (∀l,ln X l→l.card=7→l∈L) →
    L.card≤5 →
    let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
    let n:=fun k=>(S k).card
    let E:=fun k=>S k \ G.biUnion id
    let e:=(E 6).card
    let m:=e+(E 5).card
    let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
    let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
    2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
    e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧(3≤ h→m≤11)∧
    (2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
    ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1) →
    ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e=5 →
    (∑ t∈E 6,(t∩Z).card)=7→((E 6).biUnion id).card=27 →
    3≤ L.card∧(∃a∈L,∃t∈E 6,Disjoint a t) ∧
      ∀a∈L,((E 6).filter fun t=>Disjoint a t).card≤2 := by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne q u
  let B:=E 6
  have be:B=XM.linesOf X 6 \ G.biUnion id:=rfl
  have ge:e≤ h := by unfold h; omega
  have b5:=budget.2.2.2.2.1
  have empty:(E 5).card=0 := by
    have a:=b5 (by omega)
    unfold m at a
    omega
  have gg:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30 :=
    fun R hr=>(fam R).mp hr
  have dis:=fun R hr Q hq hne=>(sep R hr Q hq hne).1
  have apart:=fun R hr Q hq hne=>(sep R hr Q hq hne).2
  have nu:(B.biUnion id).card=27:=u
  change (∑ t∈B,(t∩Z).card)=7 at q
  have el (t) (ht:t∈B):IsLine X t:=(mFil.mp (mFil.mp (mDiff.mp ht).1).1).2
  have sz (t) (ht:t∈B):t.card=6:=(mFil.mp (mDiff.mp ht).1).2
  have nb:B.card=5:=ne
  have cost:((G.biUnion id ×ˢ B).filter fun p=>Disjoint p.1 p.2).card +
      (∑ t∈B,(t∩Z).card)≤10:=XM.ext_pairs_def g gg dis apart (show Z=_ from rfl) be nb
  have missing:((G.biUnion id ×ˢ B).filter fun p=>Disjoint p.1 p.2).card≤3 := by omega
  have nq:XM.NoQuad150 := by
    intro Y hY T gd many paid sat sum
    exact XMGascaBudget.dual_quad hY gd many paid sat sum
  have mlt:20+(∑ t∈B,(t∩Z).card)+(X.filter fun p=>3≤ XM.valency B p).card ≤
      (B.biUnion id).card:=XM.aux28_inc_small_mult nq gc g gg priv dis apart total ne
  have mult:∀p∈B.biUnion id,(B.filter fun l=>p∈l).card≤2 := by
    intro p pu
    have pa:p∈X:=(biUnion_subset.mpr fun t ht=>(el t ht).sub:B.biUnion id⊆X) pu
    by_contra! many
    have m:p∈X.filter (fun p=>3≤ XM.valency B p):=mFil.mpr ⟨pa,many⟩
    have pos:=card_pos.mpr ⟨p,m⟩
    omega
  have cc:Capped X 7:=fun u p=>cap _ ⟨u,p,rfl⟩
  have short (l) (hl:IsLine X l) (hg:l∉G.biUnion id) (he:l∉B):l.card≤4 := by
    have mem (k) (eq:l.card=k):l∈E k :=
      mDiff.mpr ⟨mFil.mpr ⟨mFil.mpr ⟨mem_powerset.mpr hl.sub,hl⟩,eq⟩,hg⟩
    have n7:l.card≠7:=fun eq=>hg (mFil.mp (all l hl eq)).1
    have n6:l.card≠6:=fun eq=>he (mem 6 eq)
    have n5:l.card≠5:=fun eq=>by
      have:=card_pos.mpr ⟨l,mem 5 eq⟩
      omega
    have:=cap l hl
    omega
  have covers (x):∃V,x∈X→IsCover X x V := by
    by_cases hx:x∈X
    · obtain ⟨V,hv⟩:=obtain_cover gc hx
      exact ⟨V,fun _=>hv⟩
    exact ⟨∅,fun k=>absurd k hx⟩
  choose V cov using covers
  have force (R) (hr:R∈G) (x) (hx:x∈M R):R⊆V x := by
    obtain ⟨s,l,c⟩:=cov x (mDiff.mp hx).1
    exact (small R hr).2.2.2 x hx (V x) s l c
  have sub:Z⊆X:=sdiff_subset
  have core (R) (hr:R∈G):Z⊆R.biUnion id := by
    intro x hx
    by_contra n
    exact (mDiff.mp hx).2 (mBi.mpr ⟨R,hr,mDiff.mpr ⟨sub hx,n⟩⟩)
  have press:=(grid_pressure_plus X gc cap flat low G g gg priv dis apart pair V cov force
    per zs lim few geometry.2)
  have rows (R) (hr:R∈G):DenseFamily X R:=⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  have zcov (x) (hx:x∈Z):=cov x (sub hx)
  have res:=residual_one gc cc g gg sep nb (show (B.biUnion id).card≤28 by omega) el sz
    (fun t ht=>(mDiff.mp ht).2) short sub zcov
  let C:=G.biUnion id
  have out (l) (hl:l∈B):l∉C:=(mDiff.mp hl).2
  have use (l) (lc:l∈C) :
      IsLine X l∧(l.card≠7→(Z.filter fun x=>l∈V x).card≤1) ∧
        (l.card=7→(Z.filter fun x=>l∈V x).card≤5) := by
    obtain ⟨R,hr,lr⟩:=mBi.mp lc
    have line:=(gg R hr).1 l lr
    have m:5≤ l.card:=(priv R hr l lr).trans (cLe sdiff_subset)
    have count:=grid_cap gc cc flat low cov sub (core R hr)
      ((small R hr).1.1) (force R hr) line lr m
    refine ⟨line,?_,count.2.2⟩
    intro n
    have k:=cap l line
    rcases (show l.card=5∨l.card=6 by omega) with p|p
    · rw [count.1 p]; decide
    exact count.2.1 p
  have unique:=fun l lc=>(use l lc).2.1
  have k (x) (hx:x∈Z):(V x \ C).card+(V x∩C).card=7 :=
    (cSplit ..).trans (zcov x hx).1
  have agg:=sum_congr (s₁:=Z) rfl k
  rw [sumAdd,sumK,smul_eq_mul,zs] at agg
  have hi0:60≤∑ x∈Z,(V x \ C).card:=press.1
  have up0:(∑ x∈Z,(V x∩C).card)≤24 := by omega
  have each (a) (ha:a∈L):((E 6).filter fun t=>Disjoint a t).card≤2 := by
    obtain ⟨ac,n⟩:=mFil.mp ha
    exact union_holes_two gc cc nb el sz nu out short sub zs zcov missing
      (use a ac).1 ac n (sparse_seven g rows sep lim ac n) ((use a ac).2.2 n) up0
  have mark:¬ ∀l∈C,l.card=7→holes B l=0 := by
    intro clean
    have h:=union_charge gc cc nb el sz nu out short sub zs zcov missing res unique mult clean
    have hi:60≤∑ x∈Z,(V x \ C).card:=press.1
    have up:(∑ x∈Z,(V x∩C).card)≤24 := by omega
    exact (by decide:¬ (25≤24)) (h.trans up)
  push Not at mark
  obtain ⟨a,ac,seven,hit⟩:=mark
  obtain ⟨t,ht⟩:=card_pos.mp (Nat.pos_of_ne_zero hit)
  have al:a∈L:=mFil.mpr ⟨ac,seven⟩
  have someMiss:∃l∈L,∃t∈E 6,Disjoint l t :=
    ⟨a,al,t,(mFil.mp ht).1,(mFil.mp ht).2⟩
  refine ⟨?_,someMiss,each⟩
  by_contra! lowseven
  have two:L.card≤2 := by omega
  have sa:=seven
  have ha:=al
  have other:¬ ∀l∈L,l≠a→holes (E 6) l=0 := by
    intro clean
    have sa:=seven
    have hit:0<holes B a:=Nat.pos_of_ne_zero hit
    have rare:=sparse_seven g rows sep lim ac sa
    let T:=∑ x∈Z,(V x \ C).card
    have hi:64≤ T := by
      have b:68≤ T+2*L.card:=press.2.1
      omega
    have lowc:(∑ x∈Z,(V x∩C).card)≤20 := by
      have k (x) (hx:x∈Z):(V x \ C).card+(V x∩C).card=7 :=
        (cSplit ..).trans (zcov x hx).1
      have agg:=sum_congr (s₁:=Z) rfl k
      rw [sumAdd,sumK,smul_eq_mul,zs] at agg
      unfold T at hi
      omega
    have sparse (x) (xz:x∈Z) (ax:a∉V x) (small':(V x∩B).card≤1):3≤(V x∩C).card := by
      by_contra! tiny
      have lo:((V x).biUnion id).card=35 := by
        rw [(zcov x xz).2.2,cDel (sub xz),gc.1]
      have h:=repeat_weight (C:=C) cc sz short (zcov x xz)
      have full:((V x).biUnion id).card≤∑ l∈V x,l.card:=cBi
      have pos:0<(V x∩(B \ C)).card := by omega
      obtain ⟨t,ht⟩:=card_pos.mp pos
      obtain ⟨tv,m⟩:=mInt.mp ht
      have te:=(mDiff.mp m).1
      have ts:=sz t te
      have cover:(V x).biUnion id⊆t∪((V x).erase t).biUnion (fun l=>l \ t) := by
        intro p hp
        obtain ⟨l,lv,pl⟩:=mBi.mp hp
        by_cases pt:p∈t
        · exact inUnL _ pt
        exact inUnR _ (mBi.mpr
          ⟨l,mDel.mpr ⟨fun e=>pt (e ▸ pl),lv⟩,mDiff.mpr ⟨pl,pt⟩⟩)
      have step (l) (hl:l∈(V x).erase t) :
          (l \ t).card≤4+2*(if l∈C then 1 else 0) := by
        obtain ⟨lt,lv⟩:=mDel.mp hl
        have base:(l \ t).card≤ l.card:=cLe sdiff_subset
        have il:=(zcov x xz).2.1 l lv
        by_cases lc:l∈C
        · rw [if_pos lc]
          have capl:=il.le cc
          by_cases k:l.card=7
          · have f:=clean l (mFil.mpr ⟨lc,k⟩) (fun e=>ax (e ▸ lv))
            have meet:(l∩t).Nonempty := by
              rw [← not_disjoint_iff_nonempty_inter]
              intro d
              exact (Nat.ne_of_gt (show 0<holes B l from
                card_pos.mpr ⟨t,mFil.mpr ⟨te,d⟩⟩)) f
            have z:=card_pos.mpr meet
            have y:=cSplit l t
            omega
          omega
        rw [if_neg lc]
        have le:l∉B:=fun le=>lt (card_le_one.mp small' l (mInt.mpr ⟨lv,le⟩)
          t (mInt.mpr ⟨tv,te⟩))
        exact base.trans (short l il lc le)
      have z:=(cLe cover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (cBi.trans (sumLe step)) _))
      rw [sumAdd,← mul_sum,← card_filter,filInt,sumK,
        smul_eq_mul,cDel tv,(zcov x xz).1] at z
      have m':((V x).erase t∩C).card≤(V x∩C).card :=
        cLe (inter_subset_inter (erase_subset ..) Subset.rfl)
      omega
    have smallt (t) (te:t∈B) (d:Disjoint a t):(t∩Z).card≤1 := by
      have r:=union_miss g rows sep core (el t te) (sz t te) (out t te)
      have pos:=card_pos.mpr (show ((G.biUnion id).filter fun l=>Disjoint t l).Nonempty
        from ⟨a,mFil.mpr ⟨ac,d.symm⟩⟩)
      have low':1+(t∩Z).card≤2:=(Nat.add_le_add_right pos _).trans r
      omega
    refine sparse_marked_end gc cc nb el sz nu out short sub zs zcov missing unique
      (use a ac).1 ac sa rare hit two (fun l lc n s=>clean l (mFil.mpr ⟨lc,s⟩) n)
      sparse ((use a ac).2.2 sa) lowc smallt ?_ ?_
    · intro t te d
      obtain ⟨R,hr,ar⟩:=mBi.mp ac
      have tout:t∉R:=fun tr=>out t te (mBi.mpr ⟨R,hr,tr⟩)
      have k:=(disjoint_external gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
        (fun l hl c=>(mFil.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
        ar sa (core R hr) rare tout (el t te) d).1
      refine (cLe ?_).trans k
      intro x hx
      obtain ⟨xz,xt⟩:=mFil.mp hx
      exact mInt.mpr ⟨mFil.mpr ⟨sub xz,xt⟩,xz⟩
    intro t te d
    obtain ⟨R,hr,ar⟩:=mBi.mp ac
    have tout:t∉R:=fun tr=>out t te (mBi.mpr ⟨R,hr,tr⟩)
    exact sparse_union_pencil gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mFil.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) rare tout (el t te) d
  push Not at other
  obtain ⟨b,bl,ba,hb⟩:=other
  have eq:{b,a}=L:=subEq
    (insert_subset bl (singSub.mpr al)) (by rw [card_pair ba];exact two)
  have eq:L={a,b} := by rw [←eq,pair_comm]
  have hb:=bl
  have ab:=ba.symm
  have marked (l) (hl:l∈L):∃t∈E 6,Disjoint l t := by
    have h:holes (E 6) l≠0 := by
      rw [eq,mem_insert,inSing] at hl
      rcases hl with rfl|rfl <;> assumption
    obtain ⟨r,hr⟩:=card_pos.mp (Nat.pos_of_ne_zero h)
    exact ⟨r,mFil.mp hr⟩
  have close:(B.biUnion id).card≤20+(∑ t∈B,(t∩Z).card) := by omega
  have four:=XM.aux28_inc_four_bound gc g gg priv dis apart total ne close
  have thin (R) (hr:R∈G):(R.filter fun l=>l.card=7).card≤2 := by
    refine (cLe ?_).trans (geometry.2 R hr)
    intro l hl
    obtain ⟨lr,szl⟩:=mFil.mp hl
    exact mInt.mpr ⟨all l ((gg R hr).1 l lr) szl,lr⟩
  have paid (R) (hr:R∈G):=Demand.paid gc cc cov low flat (rows R hr) (priv R hr)
    (force R hr) sub (core R hr) (thin R hr)
  obtain ⟨bc,sb⟩:=mFil.mp hb
  have ra:=sparse_seven g rows sep lim ac sa
  have rb:=sparse_seven g rows sep lim bc sb
  let T:=∑ x∈Z,(V x \ C).card
  have hi:64≤ T := by
    have b:68≤ T+2*L.card:=press.2.1
    omega
  have lowc:(∑ x∈Z,(V x∩C).card)≤20 := by
    have k (x) (hx:x∈Z):(V x \ C).card+(V x∩C).card=7 :=
      (cSplit ..).trans (zcov x hx).1
    have agg:=sum_congr (s₁:=Z) rfl k
    rw [sumAdd,sumK,smul_eq_mul,zs] at agg
    unfold T at hi
    omega
  have pos (l) (hl:l∈L):0<holes B l := by
    obtain ⟨t,te,d⟩:=marked l hl
    exact card_pos.mpr ⟨t,mFil.mpr ⟨te,d⟩⟩
  have ext (t) (ht:t∈B):(users X V t∩Z).card≤7 :=
    (cLe intL).trans (Demand.ext_six_cap gc cc low cov (el t ht) (sz t ht))
  have avoid (l) (lc:l∈C) (sev:l.card=7) (t) (te:t∈B) (dt:Disjoint l t) :
      (users X V t∩Z).card≤4∧(users X V t∩(Z \ l)).card≤3 := by
    obtain ⟨R,hr,lr⟩:=mBi.mp lc
    have tout:t∉R:=fun tr=>out t te (mBi.mpr ⟨R,hr,tr⟩)
    have k:=disjoint_external gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mFil.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      lr sev (core R hr) (sparse_seven g rows sep lim lc sev) tout (el t te) dt
    refine ⟨k.1,?_⟩
    rw [← inter_sdiff_assoc]
    by_cases n:4≤(users X V t∩Z).card
    · exact (k.2 n).2.1.le
    exact (cLe sdiff_subset).trans (by omega)
  have dc:Disjoint C B:=djL.mpr fun _ lc lb=>out _ lb lc
  have meet:=fun x (hx:x∈Z) =>
    row_meet gc cc low flat rows sep core all hx (zcov x hx)
  have wt:=fun x (hx:x∈Z)=>row_weight gc cc all short (sub hx) (zcov x hx) dc
  obtain ⟨R,hr,ar⟩:=mBi.mp ac
  let k:ℕ:=if b∈R then 2 else 1
  refine Mark.contradict (k:=k) gc short nb sz sub zs zcov ac bc ab eq
    (use a ac).1 sa (use b bc).1 sb ra rb (pos a ha) (pos b hb) missing
    unique ((use a ac).2.2 sa) ((use b bc).2.2 sb) lowc ext (avoid a ac sa)
    (avoid b bc sb) meet wt ?_ ?_
  · by_cases br:b∈R
    · exact Or.inr ⟨if_pos br,sibling_count cc low flat zcov (rows R hr) (core R hr) ar br ab
        (paid R hr)⟩
    exact Or.inl ⟨if_neg br,joint gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mFil.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) br (use b bc).1⟩
  intro x hx ax bx low' c2
  by_cases br:b∈R
  · exact (if_pos br:k=2).ge
  obtain ⟨Q,hq,bq⟩:=mBi.mp bc
  have n:R≠Q:=fun h=>br (h.symm ▸ bq)
  obtain ⟨dd,oo⟩:=sep R hr Q hq n
  have full:=poly_full_row gc (rows R hr) (rows Q hq) dd oo ar (core R hr hx) (core Q hq hx)
    (zcov x hx) ax
  have m:(a∩b).Nonempty :=
    card_pos.mp (by rw [poly_row_meets (rows R hr) (rows Q hq) dd ar full.1 bq]; decide)
  exact (union_exclusion gc cc g rows sep core sub zs lim nb nu el sz short four
    (sub hx) (zcov x hx) low' c2 (mInt.mpr ⟨ax,ac⟩) (mInt.mpr ⟨bx,bc⟩) ab m).elim
end OMA.S_g_gasca_maeztu_7
end

end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e base geometry ne u q many hu hq
  let m:=e+(E 5).card
  let h:=(∑ R∈G, ∑ l∈R, l.card)-120+e
  let d:=fun p =>((G.biUnion id∪E 6∪E 5).filter fun l =>p∈l).card
  have budget : 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
  e≤5∧h≤6∧(6≤h→m≤4)∧(5≤h→m≤5)∧(4≤h→m≤7)∧(3≤h→m≤11)∧
  (2≤h→m≤15)∧(h=2→m=15→∀ p∈X,d p=5∨d p=6)∧
  ((h=4∧m=7)∨(h=3∧10 ≤ m)→(X.filter fun p =>d p<4∨5<d p).card≤1) := by
    have m5 : m = 5 := by unfold m; rw [ne,base.2.1]
    have h5 : h = 5 := by unfold h; rw [Nat.sub_eq_zero_of_le base.2.2,ne]
    refine ⟨base.1,?_⟩
    simp [ne,h5,m5]
  exact OMA.S_g_gasca_maeztu_7.union_mark_range X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne hq hu
