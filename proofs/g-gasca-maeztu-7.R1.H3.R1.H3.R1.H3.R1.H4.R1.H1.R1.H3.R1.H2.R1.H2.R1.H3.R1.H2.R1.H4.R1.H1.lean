import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# A grid in a small union of five exterior sixes

The residual points bound missed incidences on seven-node carriers.
A counting argument forces a grid of disjoint traces.

Interpolation, growth and user counts adapt the public proof of
g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Incidence and rank lemmas adapt material
by @drdedge in lefttosolve2/open-math-agents PR #354602 (Apache-2.0).
The original degree-seven statement is by @thatoneguy006.
-/

section

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point:=ℝ × ℝ
abbrev Equation:=ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):=u.1*p.1+u.2.1*p.2+u.2.2=0
noncomputable def lineSet (X:Finset Point) (u:Equation):=X.filter (through u)

theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7→Equation}
    (cover:∀p∈X,(∃i,through (L i) p)↔p≠x) :
    (univ.biUnion fun i=>lineSet X (L i))=X.erase x:=by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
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
open scoped Classical
abbrev Curve:=MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):=MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve →ₐ[ℝ] ℝ:=MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve :=
  C u.1*X 0+C u.2.1*X 1+C u.2.2

theorem form_through (u:Equation) (p:Point) :
    valAt p (form u)=0↔through u p:=by
  simp [valAt,form,through]

theorem form_degree (u:Equation):(form u).totalDegree≤1:=by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e=>e)≤ d}
private theorem exps_iff (d:ℕ) (m:Fin 2 →₀ ℕ) :
    m∈exps d↔m 0+m 1≤ d:=by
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
  left_inv m:=by
    ext i
    fin_cases i <;> simp
  right_inv ij:=by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j+(i - j)=i:=by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d)=(d+2)*(d+1)/2:=by
  let E:=expEquiv d
  let:Fintype ↥(exps d):=Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d))=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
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
open scoped Classical
def samples (A:Finset Point) (d:ℕ):DSpace d →ₗ[ℝ] (↥A→ℝ) where
  toFun f p:=valAt p.val f.val
  map_add' f g:=by
    ext p
    change valAt p.val (f.val+g.val)=_
    exact map_add _ _ _
  map_smul' a f:=by
    ext p
    change valAt p.val (a • f.val)=a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃q:DSpace n,∀y:↥A,samples A n q y=if y=x then 1 else 0:=by
  obtain ⟨L,_,cov⟩:=h.2 x.val x.property
  let F:=∏ i:Fin n,form (L i)
  have degree:F.totalDegree≤ n:=by
    refine (totalDegree_finsetProd univ (fun i=>form (L i))).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin n)))
      (fun i _=>form_degree (L i)))
  have hx:valAt x.val F≠0:=by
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
    have z:valAt y.val F=0:=by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]

theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n):=by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp

theorem interpolation_inj {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Injective (samples A n):=by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]

theorem vanishing_zero {n:ℕ} {A:Finset Point} (h:IsGC n A) (f:Curve)
    (hd:f.totalDegree≤ n) (hv:∀p∈A,valAt p f=0):f=0:=by
  let g:DSpace n:=⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z:g=0:=by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p=>hv p.val p.property
  exact congrArg Subtype.val z

theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card<(d+2)*(d+1)/2) :
    ∃f:Curve,f≠0∧f.totalDegree≤ d∧∀p∈A,valAt p f=0:=by
  by_contra hh
  have hinj:Function.Injective (samples A d):=by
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
open scoped Classical

theorem off_curve {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤ n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤ d) :
    (n-d+2)*(n-d+1)/2≤(A.filter fun p=>valAt p f≠0).card:=by
  by_contra! small
  obtain ⟨g,ng,dg,zeros⟩:=small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z:valAt p f=0
  · rw [z,zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩),mul_zero]

theorem curve_capacity {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤ n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤ d) :
    (A.filter fun p=>valAt p f=0).card+(n-d+2)*(n-d+1)/2≤(n+2)*(n+1)/2:=by
  rw [← h.1,← card_filter_add_card_filter_not (s:=A) (fun p=>valAt p f=0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _

theorem form_ne_zero {u:Equation} (hu:u.1≠0∨u.2.1≠0):form u≠0:=by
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
      (n-s.card+2)*(n-s.card+1)/2≤(n+2)*(n+1)/2:=by
  let f:=∏ i∈s,form (L i)
  have nn:f≠0:=prod_ne_zero_iff.mpr fun i hi=>form_ne_zero (good i hi)
  have degree:f.totalDegree≤ s.card:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s:=s) (fun i _=>form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i,hi,hpi⟩:=mem_biUnion.mp hp
  obtain ⟨ha,z⟩:=mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha,?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)

theorem exclusive_nodes {A:Finset Point} (h:IsGC 7 A)
    {x:Point} (hx:x∈A) {L:Fin 7→Equation}
    (good:∀i,(L i).1≠0∨(L i).2.1≠0)
    (cov:∀y∈A,(∃i,through (L i) y)↔y≠x)
    (i:Fin 7) :
    2≤((lineSet A (L i)) \ ((univ.erase i).biUnion fun j=>lineSet A (L j))).card:=by
  let B:=(univ.erase i).biUnion fun j=>lineSet A (L j)
  have en:(univ.erase i).card=6:=by simp
  have p:=union_capacity h (univ.erase i) L (fun j _=>good j) (by omega)
  rw [en] at p
  have b:B.card≤33:=by unfold B; omega
  have ss:B⊆A.erase x:=by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q:(A.erase x) \ B⊆lineSet A (L i) \ B:=by
    intro y hy
    obtain ⟨he,no⟩:=mem_sdiff.mp hy
    obtain ⟨ne,ha⟩:=mem_erase.mp he
    obtain ⟨j,z⟩:=(cov y ha).mpr ne
    have ji:j=i:=by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨a,mem_univ _⟩,mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩,no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss,card_erase_of_mem hx,h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u:Equation):Prop:=u.1≠0∨u.2.1≠0
def IsLine (A S:Finset Point):Prop:=∃u:Equation,proper u∧S=lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop :=
  ∀u:Equation,proper u→(lineSet A u).card≤ k
lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S⊆A:=by
  obtain ⟨u,_,rfl⟩:=h
  exact filter_subset _ _
lemma IsLine.le {A S:Finset Point} (h:IsLine A S) {k:ℕ} (cap:Capped A k) :
    S.card≤ k:=by
  obtain ⟨u,g,rfl⟩:=h
  exact cap u g
private theorem same_direction {u v:Equation} {x y:Point} (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1*v.2.1 - u.2.1*v.1=0:=by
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
    (hz:through u z):through v z:=by
  have d:=same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.1*gx+v.1*hz - v.1*hx+(z.2-x.2)*d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.2.1*gx+v.2.1*hz - v.2.1*hx - (z.1-x.1)*d)).resolve_left b

theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S≠T):(S∩T).card≤1:=by
  obtain ⟨u,hu,rfl⟩:=h
  obtain ⟨v,hv,rfl⟩:=g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _=>⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A:Finset Point) (x:Point) (S:Finset (Finset Point)):Prop :=
  S.card=7∧(∀l∈S,IsLine A l)∧S.biUnion id=A.erase x

theorem cover_as_sets {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    {L:Fin 7→Equation} (good:∀i,proper (L i))
    (cov:∀p∈A,(∃i,through (L i) p)↔p≠x) :
    IsCover A x (univ.image (fun i=>lineSet A (L i))):=by
  have inj:Function.Injective (fun i=>lineSet A (L i)):=by
    intro i j eq
    change lineSet A (L i)=lineSet A (L j) at eq
    by_contra diff
    have cap:=exclusive_nodes h hx good cov i
    have sub:lineSet A (L i)⊆((univ.erase i).biUnion fun k=>lineSet A (L k)):=by
      exact fun a ha=>mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩,eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩:=mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov

theorem obtain_cover {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A) :
    ∃S,IsCover A x S:=by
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
open Finset
open scoped Classical
def restrictLine (m b:ℝ):Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C b]
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b:ℝ) (R:Finset Point) (d:ℕ):Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)

theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d↔∀p∈R,valAt p f.val=0:=by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp=>congrFun h ⟨p,hp⟩,fun h=>funext fun p=>h p.val p.property⟩

theorem mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ} :
    p∈V m b R d↔∃f:Curve,f.totalDegree≤ d ∧
      (∀x∈R,valAt x f=0)∧restrictLine m b f=p:=by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b:ℝ) (R:Finset Point) (d:ℕ) :
    Module.Finite ℝ (V m b R d):=by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def residualProduct (S:Point→Finset (Finset Point)) (l:Finset Point)
    (u:Finset Point→Equation) (y:Point):Curve :=
  ∏ t∈(S y).erase l,form (u t)

theorem residual_separator {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point}
    {u:Finset Point→Equation} (line:∀t,IsLine A t→t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (residualProduct S l u y).totalDegree≤6∧valAt y (residualProduct S l u y)≠0 ∧
      ∀x∈A,x∉l→x≠y→valAt x (residualProduct S l u y)=0:=by
  obtain ⟨ha,hl⟩:=mem_filter.mp hy
  have hh:=cov y ha
  unfold residualProduct
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:=sum_le_sum (s:=(S y).erase l) (fun t _=>form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k:=(mem_erase.mp ht).2
    have a:y∈t:=by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a:x∈(S y).biUnion id:=by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩:=mem_biUnion.mp a
    change x∈t at hxt
    have neq:t≠l:=fun e=>hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2

theorem user_product {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (m b:ℝ)
    {u:Finset Point→Equation} (line:∀t,IsLine A t→t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (∏ t∈(S y).erase l,restrictLine m b (form (u t)))∈V m b (A \ (l∪users A S l)) 6:=by
  obtain ⟨hf,_,z⟩:=residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩:=mem_sdiff.mp hx
    exact z x xa (fun a=>xn (mem_union_left _ a))
      (fun e=>xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
open Polynomial

theorem linear_coprime_of_sep {P Q:ℝ[X]} (deg:P.natDegree=1)
    (sep:∀r:ℝ,P.eval r=0→Q.eval r≠0):IsCoprime P Q:=by
  have nz:P≠0:=ne_zero_of_natDegree_gt (show 0<P.natDegree by omega)
  have d:P.degree=1:=by rw [degree_eq_natDegree nz,deg]; rfl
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
    g∣∏ u∈B∩C,f u:=by
  have cop:IsCoprime (∏ u∈B,f u) (∏ v∈C \ (B∩C),f v):=by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc,hn⟩:=mem_sdiff.mp hv
    exact co u hu v hvc fun e=>hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B∩C⊆C from inter_subset_right)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical

theorem transverse_forms {A:Finset Point} (T:Finset (Finset Point))
    (u:Finset Point→Equation) (good:∀t∈T,proper (u t))
    (trace:∀t∈T,t=lineSet A (u t)) :
    ∃m b:ℝ,(∀p∈A,p.2≠m*p.1+b) ∧
      (∀t∈T,(restrictLine m b (form (u t))).natDegree=1) ∧
      (∀t∈T,∀w∈T,t≠w→∀r:ℝ,
        (restrictLine m b (form (u t))).eval r=0 →
        (restrictLine m b (form (u w))).eval r≠0):=by
  let slopes:=T.image fun t=>-(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩:=slopes.exists_notMem
  have nz (t) (ht:t∈T):(u t).1+(u t).2.1*m≠0:=by
    intro e
    by_cases c:(u t).2.1=0
    · exact (good t ht).elim (fun h=>h (by simpa [c] using e)) (fun h=>h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i:↥(T ×ˢ T)):Set ℝ :=
    {b | i.val.1≠i.val.2∧∃r:ℝ,through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i:↥(T ×ˢ T)):(bad i).Finite:=by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht:=(mem_product.mp i.property).1
    have hw:=(mem_product.mp i.property).2
    by_contra bc
    have diff:(r,m*r+b)≠(s,m*s+c):=by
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
      C ((u t).1+(u t).2.1*m)*X+C ((u t).2.1*b+(u t).2.2):=by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r:ℝ) (h:(restrictLine m b (form (u t))).eval r=0) :
      through (u t) (r,m*r+b):=by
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

theorem injX:Function.Injective (timesX (K:=K)):=by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h

theorem map_dim (V:Space K) :
    finrank K (V.map timesX)=finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K:=K)) (injX (K:=K)) V).finrank_eq.symm

theorem conservation (V:Space K) [FiniteDimensional K V] :
    finrank K (Up V)+finrank K (Down V)=2*finrank K V:=by
  have h:(Down V).map timesX=V ⊓ V.map timesX:=by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq,map_dim,two_mul]

theorem ne_bot (V:Space K) (h:0<finrank K V):V≠⊥:=by
  intro eq
  subst V
  simp at h

theorem strict (V:Space K) (h:0<finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d):V<Up V:=by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i:ℕ):∃q∈V,q≠0∧i≤ q.natDegree:=by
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
instance finiteUp (V:Space K) [FiniteDimensional K V]:FiniteDimensional K (Up V):=by
  unfold Up
  infer_instance

theorem growth (V:Space K) [FiniteDimensional K V] (h:0<finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d) :
    finrank K V+1≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)

theorem equality (V:Space K) [FiniteDimensional K V] (h:0<finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d)
    (small:finrank K (Up V)≤ finrank K V+1) :
    ∃g:K[X],g≠0∧∀p∈V,g∣p∧p.natDegree+1≤ g.natDegree+finrank K V:=by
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
  have size:finrank K (Down V)+1=finrank K V:=by
    have:=conservation V
    have:=growth V h bound
    omega
  have pos:0<finrank K (Down V):=by omega
  have bd:∀p∈Down V,p.natDegree≤ d:=fun p hp=>bound p (hd hp)
  have le:Up (Down V)≤ V:=by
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
open scoped Classical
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
open scoped Classical

theorem mem_V_succ {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p∈V m b R (d+1):=by
  obtain ⟨f,h,z,e⟩:=mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩

theorem mul_X_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):Polynomial.X*p∈V m b R (d+1):=by
  obtain ⟨f,h,z,rfl⟩:=mem_V.mp hp
  refine mem_V.mpr ⟨X 0*f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]

theorem natDegree_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p.natDegree≤ d:=by
  obtain ⟨f,h,_,rfl⟩:=mem_V.mp hp
  let x:Fin 2→Polynomial ℝ:=![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C b]
  have dx (i:Fin 2):(x i).natDegree≤1:=by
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
  apply sum_le_sum
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b:ℝ):Curve:=X 1 - (C m*X 0+C b)
private theorem axis_val (m b:ℝ) (p:Point) :
    valAt p (axis m b)=p.2 - (m*p.1+b):=by
  simp [valAt,axis]
private theorem axis_ne (m b:ℝ):axis m b≠0:=by
  intro e
  have a:=axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b:ℝ):(axis m b).totalDegree=1:=by
  have h:(axis m b).totalDegree≤1:=by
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
private theorem restrict_axis (m b:ℝ):restrictLine m b (axis m b)=0:=by
  simp [restrictLine,axis]
private theorem axis_dvd (m b:ℝ) {f:Curve} (h:restrictLine m b f=0) :
    axis m b∣f:=by
  let g:Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R:=ℝ) (X 0:Curve)).comp (restrictLine m b)
  have d (p:Curve):axis m b∣p - g p:=by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq:g (C a)=C a:=g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi:axis m b∣(X i:Curve) - g (X i):=by
        fin_cases i
        · simp [g,restrictLine]
        · have eg:g (X 1)=C m*X 0+C b:=by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b∣X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p*X i - g p*g (X i)=(p-g p)*X i+g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e:g f=0:=by simp only [g,AlgHom.comp_apply,h,map_zero]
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
    LinearMap.range (proj m b R d)=V m b R d:=by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀p∈R,p.2≠m*p.1+b) :
    LinearMap.ker (proj m b R (d+1))=LinearMap.range (axisMul m b R d):=by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val=0↔_
  constructor
  · intro h
    obtain ⟨g,e⟩:=axis_dvd m b h
    have dg:g.totalDegree≤ d:=by
      by_cases z:g=0
      · simp [z]
      have t:=(mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q:DSpace d:=⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz:q∈I R d:=by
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
    finrank ℝ W+finrank ℝ G=finrank ℝ E:=by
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
    finrank ℝ (V m b R (d+1))+finrank ℝ (I R d)=finrank ℝ (I R (d+1)):=by
  have inj:Function.Injective (axisMul m b R d):=by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x:↥(I R (d+1))=>x.val.val) e)))
  have q:=rank_restriction_real (E:=↥(I R (d+1))) (G:=↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q

theorem slice_zero (m b:ℝ) (R:Finset Point) :
    finrank ℝ (V m b R 0)=finrank ℝ (I R 0):=by
  have inj:Function.Injective (proj m b R 0):=by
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
    (∑ i∈range (d+1),finrank ℝ (V m b R i))=finrank ℝ (I R d):=by
  induction d with
  | zero=>simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem all_slices:SliceData:=by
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
open scoped Classical
private theorem irreducible_crossing {u:Equation} {p q:Point}
    (hp:through u p) (hq:¬ through u q):Irreducible (form u):=by
  have e:(form u).totalDegree=1:=by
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
  have f:form u=0:=by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F:Curve} (hp:Prime F) {ι:Type} (s:Finset ι)
    (g:ι→Curve) (hd:F∣∏ i∈s,g i):∃i∈s,F∣g i:=by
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
    (h:through u p):through v p:=by
  have a:=(form_through _ _).mpr h
  have b:=map_dvd (valAt p) d
  rw [a,zero_dvd_iff] at b
  exact (form_through _ _).mp b

theorem trace_factor {X:Finset Point} {u:Equation} {x:Point}
    (hu:(lineSet X u).Nonempty) (hx:¬ through u x)
    {n:ℕ} {L:Fin n→Equation} (hL:∀j,¬ through (L j) x)
    (d:form u∣∏ j,form (L j)) :
    ∃j,lineSet X (L j)=lineSet X u:=by
  obtain ⟨y,hy⟩:=hu
  have hy':=(mem_filter.mp hy).2
  have hu':=irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩:=cp_factor hu'.prime univ (fun j=>form (L j)) d
  have hr:=hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i,?_⟩
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _=>⟨cp_through hr,cp_through hi⟩
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem gc_separator_multiple {X:Finset Point} {n:ℕ} (h:IsGC n X)
    {x:Point} {P F:Curve} (hp:P.totalDegree≤ n) (hf:F.totalDegree≤ n)
    (hn:F≠0) (zp:∀y∈X,y≠x→valAt y P=0)
    (zf:∀y∈X,y≠x→valAt y F=0):F∣P:=by
  have nz:valAt x F≠0:=by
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
open scoped Classical
def Separates (d:ℕ) (Y:Finset Point) (x:Point) (G:Curve):Prop :=
  G.totalDegree≤ d∧valAt x G≠0∧∀y∈Y,y≠x→valAt y G=0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop :=
  ∃G,Separates d Y x G

theorem interpolate_users {Y:Finset Point} {d:ℕ} (g:↥Y→ℝ)
    (h:∀x:↥Y,g x≠0→CanSep d Y x.val) :
    ∃G:DSpace d,samples Y d G=g:=by
  have step (x:↥Y):∃G:DSpace d,∀y:↥Y,
      samples Y d G y=if y=x then g x else 0:=by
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
    (hcard:(d+2)*(d+1)/2<Y.card):∃x∈Y,¬ CanSep d Y x:=by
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
    ∃y∈Y,y≠x∧¬ CanSep d Y y∧valAt y G≠0:=by
  by_contra! hc
  let g:↥Y→ℝ:=fun y=>if y.val=x then 0 else valAt y.val G
  have hc' (y:↥Y) (hy:g y≠0):CanSep d Y y.val:=by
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
open scoped Classical

theorem line_separates_two {p q:Point} (ne:q≠p) :
    ∃L:Curve,L.totalDegree≤1∧valAt q L=0∧valAt p L≠0:=by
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
open scoped Classical
private theorem user_away_gen {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} {y:Point}
    (hy:y∈users A S l):y∉l:=by
  obtain ⟨ha,hl⟩:=mem_filter.mp hy
  intro h
  have a:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A:Finset Point) :
    ∃u:Finset Point→Equation,∀t,IsLine A t→t=lineSet A (u t):=by
  have e:∀t,IsLine A t→∃v,t=lineSet A v:=by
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
    finrank ℝ (I R 6)=U.card:=by
  intro U R
  let ev:=(samples U 6).comp (I R 6).subtype
  have inj:Function.Injective ev:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩:=hl
    have d:f.val.val.totalDegree≤6:=(mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero:form v*f.val.val=0:=by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl:x∈l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu:x∈U
      · have z':valAt x f.val.val=0:=congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr:x∈R:=mem_sdiff.mpr ⟨hx,fun a=>(mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr,mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur:Function.Surjective ev:=by
    obtain ⟨u,line⟩:=equations_for_gen A
    have sep:∀y:↥U,∃q:↥(I R 6),∀x:↥U,ev q x=if x=y then 1 else 0:=by
      intro y
      obtain ⟨d,nz,z⟩:=residual_separator cov line y.property
      let g:DSpace 6:=⟨residualProduct S l u y.val,(mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem:g∈I R 6:=by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩:=mem_sdiff.mp hx
        exact z x xa (fun a=>xn (mem_union_left _ a))
          (fun e=>xn (mem_union_right _ (e.symm ▸ y.property)))
      let t:↥(I R 6):=⟨g,mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t,?_⟩
      intro x
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹*valAt x.val g.val=_
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e:valAt x.val g.val=0:=z _ (mem_filter.mp x.property).1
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
    finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card:=by
  intro U R
  refine ⟨user_rank_six_gen h cov hl,?_⟩
  have sur:Function.Surjective (samples R 7):=by
    intro f
    let g:↥A→ℝ:=fun p=>if hp:p.val∈R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩:=interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax:=(mem_sdiff.mp x.property).1
    have z:=congrFun hq (⟨x.val,ax⟩:↥A)
    change valAt x.val q.val=_
    simpa [g,x.property,samples] using z
  have dim:=(samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub:l∪U⊆A:=union_subset hl.sub (filter_subset _ _)
  have dis:Disjoint l U:=disjoint_left.mpr (fun _ hl hu=>user_away_gen cov hu hl)
  have a:=card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c:R.card=(7+2)*(7+1)/2 - (l.card+U.card):=by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical

theorem common_dvd_subfamily {α β:Type*} [DecidableEq β] (S:α→Finset β) (f:β→ℝ[X])
    {U:Finset α} (co:∀a∈U.biUnion S,∀b∈U.biUnion S,a≠b →
      IsCoprime (f a) (f b))
    {g:ℝ[X]} (dv:∀x∈U,g∣∏ u∈S x,f u)
    (V:Finset α) (sub:V⊆U) (hne:V.Nonempty) :
    ∃W:Finset β,(∀x∈V,W⊆S x)∧g∣∏ u∈W,f u:=by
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
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩:=hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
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
      ∀x∈U,W⊆S x:=by
  let T (x:Point):=(S x).erase l
  have sub:U.biUnion T⊆U.biUnion S:=by
    intro t ht
    obtain ⟨x,hx,tx⟩:=mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co:∀a∈U.biUnion T,∀b∈U.biUnion T,a≠b→IsCoprime (f a) (f b) :=
    fun a ha b hb ne=>linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩:=common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩:=hu
  have nl:l∉W:=fun hw=>notMem_erase _ _ (ws x hx hw)
  have d:∀u∈W,(f u).natDegree=1 :=
    fun u h=>deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz:(∏ u∈W,f u)≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0<(f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d,sum_const,smul_eq_mul,mul_one]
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
    ∃g:K[X],8≤ g.natDegree+finrank K (V 7)∧∀p∈V 6,g∣p:=by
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
  have pos:0<finrank K (V 6):=by
    by_contra! hn
    omega
  have last:=h6 pos
  have upper:finrank K (V 6)≤5:=by have:=h6 pos; omega
  by_cases hi:finrank K (V 7)≤ finrank K (V 6)+1
  · have small:finrank K (Up (V 6))≤ finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  have five:0<finrank K (V 5)∧finrank K (V 6)≤ finrank K (V 5)+1:=by
    omega
  have s:finrank K (V 5)+1≤ finrank K (V 6):=step 5 (by omega)
  have small:finrank K (Up (V 5))≤ finrank K (V 6):=Submodule.finrank_mono (up 5)
  have eq:Up (V 5)=V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:=growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩:=equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q:K[X]) (hq:q∈V 6):g∣q ∧
      q.natDegree≤ g.natDegree+finrank K (V 5):=by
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
open scoped Classical

theorem strong_users {A:Finset Point} (h:IsGC 7 A)
    (S:Point→Finset (Finset Point)) (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l)
    (excess:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃W:Finset (Finset Point),9≤ W.card+l.card∧l∈W∧∀x∈users A S l,W⊆S x:=by
  let U:=users A S l
  have non:U.Nonempty:=card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mem_filter.mp hy).2
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):=(hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t:=by
    obtain ⟨y,hy,ht⟩:=mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:=transverse_forms (A:=A) (U.biUnion S) u
    (fun t ht=>(hu t (all t ht)).1) (fun t ht=>line t (all t ht))
  let R:=A \ (l∪U)
  let f:=fun t=>restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6 :=
    user_product cov m b line hy
  have av:∀p∈R,p.2≠m*p.1+b:=fun p hp=>avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:=all_slices m b R av
  have ranks:finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card :=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7)=l.card:=by
    have s:finrank ℝ (V m b R 7)+finrank ℝ (I R 6)=finrank ℝ (I R 7):=step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many:BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i∈range 7,finrank ℝ (V m b R i)):=by
    rw [top,show (∑ i∈range 7,finrank ℝ (V m b R i))=finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree=1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree=6:=by
    have nz (t) (ht:t∈(S x).erase l):f t≠0 :=
      ne_zero_of_natDegree_gt (show 0<(f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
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
open scoped Classical

theorem maximal_users_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {D:Finset (Finset Point)} (size:D.card≤7)
    (lines:∀l∈D,IsLine A l∧l.Nonempty)
    (rich:(A \ D.biUnion id).card=(7-D.card+2)*(7-D.card+1)/2)
    (x:Point) (hx:x∈A \ D.biUnion id):D⊆S x:=by
  obtain ⟨xa,avoid⟩:=mem_sdiff.mp hx
  have hs:=cov x xa
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈D):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq hs.1).symm
  let L:Fin 7→Equation:=fun i=>u (e i).val
  have ls (i:Fin 7):(e i).val=lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht:t∈D):¬ through (u t) x:=by
    intro m
    have hit:x∈t:=by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i:Fin 7):¬ through (L i) x:=by
    intro m
    have hit:x∈(e i).val:=by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small:((A \ D.biUnion id).erase x).card<(7-D.card+2)*(7-D.card+1)/2:=by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩:=small_vanishing (7-D.card) _ small
  let B:=∏ t∈D,form (u t)
  have bn:B≠0:=by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd:(B*T).totalDegree≤7:=by
    have b:B.totalDegree≤ D.card:=by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:=D) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀y∈A,y≠x→valAt y (B*T)=0:=by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd:(∏ i,form (L i)).totalDegree≤7:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin 7))) (fun i _=>form_degree (L i)))
  have pz:∀y∈A,y≠x→valAt y (∏ i,form (L i))=0:=by
    intro y hy ne
    have hit:y∈(S x).biUnion id:=by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
    obtain ⟨i,hi⟩:=e.surjective ⟨t,ht⟩
    have m:y∈(e i).val:=by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv:=gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di:form (u t)∣B:=dvd_prod_of_mem (fun j=>form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty:=by rw [← lt t ht]; exact (lines t ht).2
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
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
  {F:Finset (Finset Point)} {l:Finset Point}

theorem six_union_capacity (h:IsGC 7 A) (size:F.card=6)
    (lines:∀k∈F,IsLine A k):(F.biUnion id).card≤33:=by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:F.biUnion id=F.biUnion (fun t=>lineSet A (u t)):=by
    ext p
    simp only [mem_biUnion,id_eq]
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
    ((F.erase l).biUnion id).card≤33∧35≤ l.card+((F.erase l).biUnion id).card:=by
  have e:F.biUnion id=l∪(F.erase l).biUnion id:=by
    conv_lhs=>rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b:=card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk=>hs.2.1 k (mem_erase.mp hk).2),b⟩

theorem IsCover.line_lower (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F):2≤ l.card:=by
  obtain ⟨u,v⟩:=IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem deg_mem {d:ℕ} (w:DSpace d):w.val.totalDegree≤ d:=(mem_restrictTotalDegree _ _ _).mp w.2
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {u:Finset Point→Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Aligned (x y z:Point):Prop :=
  (y.1-x.1)*(z.2-x.2)=(y.2-x.2)*(z.1-x.1)

theorem Aligned.symm {x y z:Point} (h:Aligned x y z):Aligned x z y:=by
  unfold Aligned at *; linarith

theorem Aligned.trans {x y z w:Point} (ne:y≠x) (h:Aligned x y z) (g:Aligned x y w) :
    Aligned x z w:=by
  unfold Aligned at *
  by_cases a:y.1 - x.1=0
  · have b:y.2 - x.2≠0:=fun b=>ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z:Point):Equation:=(y.2-z.2,z.1-y.1,y.1*z.2-z.1*y.2)

theorem join_proper {y z:Point} (ne:y≠z):proper (join y z):=by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))

theorem join_left (y z:Point):through (join y z) y:=by unfold through join; ring

theorem join_right (y z:Point):through (join y z) z:=by unfold through join; ring

theorem join_through {x y z:Point}:through (join y z) x↔Aligned x y z:=by
  unfold through join Aligned
  constructor <;> intro h <;> linarith

theorem pairing_separator (x:Point):∀(d:ℕ) (E:Finset Point),x∉E→E.card≤2*d →
    (∀y∈E,(E.filter (Aligned x y)).card≤ d) →
    ∃G:Curve,G.totalDegree≤ d∧valAt x G≠0∧∀y∈E,valAt y G=0:=by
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
    have ref (y:Point):Aligned x y y:=by unfold Aligned; ring
    have ext (P:Curve) (E':Finset Point) (dp:P.totalDegree≤1) (xp:valAt x P≠0)
        (sub:E'⊆E) (rest:∀y∈E,y∉E'→valAt y P=0) (c':E'.card≤2*d)
        (g':∀y∈E',(E'.filter (Aligned x y)).card≤ d) :
        ∃G:Curve,G.totalDegree≤ d+1∧valAt x G≠0∧∀y∈E,valAt y G=0:=by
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
      have k:(E.erase y).card≤ d:=by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _=>(card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have:w=y:=by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩:=all
    obtain ⟨z,hz,mz⟩:=exists_max_image (E.filter fun z=>¬ Aligned x y z)
      (fun y=>(E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩:=mem_filter.mp hz
    have yz:y≠z:=fun e=>nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e=>nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q:w=y
      · exact q ▸ join_left y z
      · have:w=z:=by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE:w∈E:=mem_of_mem_erase (mem_of_mem_erase hw)
    have mono:((E.erase y).erase z).filter (Aligned x w)⊆E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v:Point) (hv:v∈E) (a:Aligned x w v)
        (out:v∉(E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card≤ d:=by
      have lt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e=>by
        have m:v∈E.filter (Aligned x w):=mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have:=g w wE
      omega
    by_cases a:Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b:Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q:Point} (n:¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)):=by
      refine disjoint_left.mpr fun v hv hv'=>n ?_
      have a1:=(mem_filter.mp hv).2
      have a2:=(mem_filter.mp hv').2
      exact Aligned.trans (fun e=>xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three:=card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1:=my w wE
    have h2:=mz w (mem_filter.mpr ⟨wE,fun e=>a e.symm⟩)
    have h3:=my z zE
    have h4:=card_le_card mono
    have h5:0<(E.filter (Aligned x w)).card:=card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega

theorem small_separator {x:Point} {d:ℕ} {E:Finset Point} (xE:x∉E) (c:E.card≤ d) :
    ∃G:Curve,G.totalDegree≤ d∧valAt x G≠0∧∀y∈E,valAt y G=0 :=
  pairing_separator x d E xE (by omega) (fun _ _=>(card_le_card (filter_subset ..)).trans c)

theorem collinear_of_dependent {D:Finset Point} {d:ℕ} (non:D.Nonempty)
    (dep:∀y∈D,¬ CanSep d D y)
    (few:∀E⊆D,(∀y∈E,CanSep d E y)→E.card≤2*d) :
    ∃u:Equation,proper u∧(∀y∈D,through u y)∧d+2≤ D.card:=by
  have bad:(D.powerset.filter fun E=>∃y∈E,¬ CanSep d E y).Nonempty:=by
    obtain ⟨y,hy⟩:=non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩:=exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩:=mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep:∀y∈E.erase x,CanSep d (E.erase x) y:=by
    by_contra! h
    have:=least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have:=card_pos.mpr ⟨x,hx⟩
    omega
  have c:=few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩:∃y∈E.erase x,d+1≤((E.erase x).filter (Aligned x y)).card:=by
    by_contra! h
    obtain ⟨G,a,b,z⟩:=pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy=>by have:=h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne=>z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy:x≠y:=(ne_of_mem_erase hy).symm
  let u:=join x y
  have pu:proper u:=join_proper xy
  let P:=D.filter (through u)
  have xP:x∈P:=mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v:Point} (a:Aligned x y v):through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP:d+1≤(P.erase x).card:=big.trans (card_le_card fun v hv=>by
    obtain ⟨m,a⟩:=mem_filter.mp hv
    obtain ⟨n,e⟩:=mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2≤ P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩:=h
  let Q:=D.filter fun v=>¬ through u v
  have mQ {v:Point}:v∈Q↔v∈D∧¬ through u v:=mem_filter
  have off (B:Finset Point) (w:Point) (nw:¬ through u w) (wB:w∉B) (c:B.card+1≤ d) :
      ∃G:Curve,G.totalDegree≤ d∧valAt w G≠0 ∧
        (∀y∈B,valAt y G=0)∧∀y,through u y→valAt y G=0:=by
    obtain ⟨G,dg,wg,zg⟩:=small_separator wB (le_refl B.card)
    refine ⟨form u*G,(totalDegree_mul ..).trans (by have:=form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e=>nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many:d≤ Q.card
  · obtain ⟨T,TQ,Tc⟩:=exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩:=exists_subset_card_eq (show d+1≤ P.card by omega)
    have dis:Disjoint T R:=disjoint_left.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have:=few (T∪R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩:=off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have:=card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne=>?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu:through u v:=(mem_filter.mp (RP vR)).2
        have vT:v∉T:=fun a=>disjoint_left.mp dis a vR
        have dis':Disjoint T (R.erase v):=dis.mono_right (erase_subset ..)
        have rc:(R.erase v).card=d:=by rw [card_erase_of_mem vR]; omega
        have col {p q:Point} (pv:p≠v) (hp:through u p) (hq:Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩:=pairing_separator v d (T∪R.erase v)
          (fun e=>(mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq=>?_)).trans Tc.le
              obtain ⟨m,a⟩:=mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq=>?_)).trans rc.le
              obtain ⟨m,a⟩:=mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne=>z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ:w∈Q:=mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩:=off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have:=card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne=>?_⟩
    by_cases t:through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d:ℕ):ℕ:=(d+2)*(d+1)/2
def MaxUnion (A:Finset Point) (W:Finset (Finset Point)):Prop :=
  (∀t∈W,IsLine A t)∧(W.biUnion id).card+tri (7-W.card)=36

theorem rest_separates {A:Finset Point} {x:Point} (hx:x∈A) {F W:Finset (Finset Point)}
    (cov:IsCover A x F) (sub:W⊆F) {u:Finset Point→Equation}
    (line:∀t,IsLine A t→t=lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t∈F \ W,form (u t)):=by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:=sum_le_sum (s:=F \ W) (fun t _=>form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e=>?_
    have k:=(mem_sdiff.mp ht).1
    have b:x∈F.biUnion id:=mem_biUnion.mpr ⟨t,k,by
      change x∈t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩:=mem_sdiff.mp hy
    have a:y∈F.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp a
    change y∈t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w=>out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2

theorem uses_of_separator {A:Finset Point} (h:IsGC 7 A) {x:Point}
    {F W:Finset (Finset Point)} (cov:IsCover A x F) (size:W.card≤7)
    (lines:∀t∈W,IsLine A t∧t.Nonempty) (hx:x∈A \ W.biUnion id)
    (sep:CanSep (7-W.card) (A \ W.biUnion id) x):W⊆F:=by
  obtain ⟨xa,avoid⟩:=mem_sdiff.mp hx
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈W):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq cov.1).symm
  let L:Fin 7→Equation:=fun i=>u (e i).val
  have ls (i:Fin 7):(e i).val=lineSet A (L i):=(hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht:t∈W):¬ through (u t) x:=fun m =>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i:Fin 7):¬ through (L i) x:=by
    intro m
    have bad:x∈F.biUnion id:=mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩:=sep
  let B:=∏ t∈W,form (u t)
  have bn:valAt x B≠0:=by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he=>av t ht ((form_through _ _).mp he)
  have bd:(B*T).totalDegree≤7:=by
    have b:B.totalDegree≤ W.card:=by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:=W) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀y∈A,y≠x→valAt y (B*T)=0:=by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈W.biUnion id
    · obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd:(∏ i,form (L i)).totalDegree≤7:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin 7))) (fun i _=>form_degree (L i)))
  have pz:∀y∈A,y≠x→valAt y (∏ i,form (L i))=0:=by
    intro y hy ne
    have hit:y∈F.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
    obtain ⟨i,hi⟩:=e.surjective ⟨t,ht⟩
    have m:y∈(e i).val:=by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv:=gc_separator_multiple h pd bd (fun e=>mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di:form (u t)∣B:=dvd_prod_of_mem (fun j=>form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty:=by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:=trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property

theorem union_lines_capacity {A:Finset Point} (h:IsGC 7 A) {W:Finset (Finset Point)}
    (size:W.card≤7) (lines:∀t∈W,IsLine A t) :
    (W.biUnion id).card+tri (7-W.card)≤36:=by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:W.biUnion id=W.biUnion (fun t=>lineSet A (u t)) :=
    biUnion_congr rfl fun t ht=>(hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht=>(hu t (lines t ht)).1) size

theorem canSep_of_rest {Y Z:Finset Point} {d:ℕ} {y:Point} (hy:y∈Z)
    (rest:∀z∈Z,z∉Y→CanSep d Z z) (sep:CanSep d Y y):CanSep d Z y:=by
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
    ∃N,N∉W∧MaxUnion A (insert N W)∧(A.filter fun x=>W⊆S x).card+(d+1)=tri d:=by
  let U:=A.filter fun x=>W⊆S x
  let Z:=W.biUnion id
  let D:=A \ (Z∪U)
  obtain ⟨x₀,hx₀⟩:=non
  have ua {x} (hx:x∈U):x∈A:=(mem_filter.mp hx).1
  have common (x) (hx:x∈U):W⊆S x:=(mem_filter.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:=(cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:=⟨lines t ht,card_pos.mp (by
    have:=IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z⊆A:=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x∉Z:=by
    intro m
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp m
    have a:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card=d:=by omega
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht=>(hu t ht).2)⟩
  have DY:D⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z=>(mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY:U⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep:∀y∈D,¬ CanSep d D y:=by
    intro y hy sep
    have rest (z) (hz:z∈A \ Z) (nd:z∉D):CanSep d (A \ Z) z:=by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s:=canSep_of_rest (DY hy) rest sep
    have ya:=(mem_sdiff.mp hy).1
    have use:=uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED:E⊆D) (sep:∀y∈E,CanSep d E y):E.card+U.card≤ tri d:=by
    have dis:Disjoint E U:=disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:=exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E∪U) z:=by
      obtain ⟨G,a,b,c⟩:=s
      exact ⟨G,a,b,fun y hy=>c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count:Z.card+U.card+D.card=36:=by
    have dis:Disjoint Z U:=disjoint_left.mpr fun y a b=>away b a
    have a:=card_sdiff_add_card_inter A (Z∪U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy=>ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card+_=36 at a
    omega
  have up:U.card≤ tri d:=by simpa using indep ∅ (empty_subset _) (by simp)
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
  have DN:D⊆N:=fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW:N∉W:=by
    intro m
    obtain ⟨y,hy⟩:=nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN:∀t∈insert N W,IsLine A t:=by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN:(insert N W).card=W.card+1:=card_insert_of_notMem nW
  have capN:=union_lines_capacity h (by omega:(insert N W).card≤7) linesN
  have cover:Z.card+D.card≤((insert N W).biUnion id).card:=by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b=>(mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy=>?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩:=mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩:=exists_subset_card_eq (show d+1≤ D.card by omega)
  have ind:=indep E ED (fun y hy=>by
    obtain ⟨G,a,b,c⟩:=small_separator (d:=d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne=>c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e:tri (7-(insert N W).card)+(d+1)=tri d:=by
    rw [szN,show 7-(W.card+1)=d-1 by omega]
    obtain ⟨k,rfl⟩:∃k,d=k+1:=⟨d-1,by omega⟩
    have a:(k+1+2)*(k+1+1)=(k+2)*(k+1)+2*(k+2):=by ring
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
      (∑ i∈Finset.range 5,finrank K (V i))=2∧(∑ i∈Finset.range 6,finrank K (V i))=5):=by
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
  have pos:0<finrank K (V 6):=by by_contra! hn; omega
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
    have aux (q:K[X]) (hq:q∈V 6):g∣q∧q.natDegree≤ g.natDegree+finrank K (V 5):=by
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
open scoped Classical

theorem users_growth {A:Finset Point} (h:IsGC 7 A)
    (S:Point→Finset (Finset Point)) (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (non:(users A S l).Nonempty) :
    let R:=A \ (l∪users A S l)
    ∃m b:ℝ,(∀i,∀p∈V m b R i,p.natDegree≤ i) ∧
      (∀i,BinaryGrowth.Up (V m b R i)≤ V m b R (i+1))∧finrank ℝ (V m b R 7)=l.card ∧
      (∀d,∑ i∈range (d+1),finrank ℝ (V m b R i)=finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6)=(users A S l).card∧(∃p∈V m b R 6,p.natDegree=6) ∧
      ∀g:ℝ[X],(∀p∈V m b R 6,g∣p)→∃W:Finset (Finset Point),
        g.natDegree+1≤ W.card∧l∈W∧∀x∈users A S l,W⊆S x:=by
  let U:=users A S l
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mem_filter.mp hy).2
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):=(hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t:=by
    obtain ⟨y,hy,ht⟩:=mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:=transverse_forms (A:=A) (U.biUnion S) u
    (fun t ht=>(hu t (all t ht)).1) (fun t ht=>line t (all t ht))
  let R:=A \ (l∪U)
  let f:=fun t=>restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6:=user_product cov m b line hy
  have av:∀p∈R,p.2≠m*p.1+b:=fun p hp=>avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:=all_slices m b R av
  have ranks:finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card :=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7)=l.card:=by
    have s:finrank ℝ (V m b R 7)+finrank ℝ (I R 6)=finrank ℝ (I R 7):=step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree=1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree=6:=by
    have nz (t) (ht:t∈(S x).erase l):f t≠0 :=
      ne_zero_of_natDegree_gt (show 0<(f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d=>slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd=>?_⟩
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g)
    (fun y hy=>dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩

theorem MaxUnion.off_users {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (m:MaxUnion A W)
    (size:W.card≤7):(A \ W.biUnion id).card=tri (7-W.card) ∧
      ∀x∈A \ W.biUnion id,W⊆S x:=by
  have sub:W.biUnion id⊆A:=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c:(A \ W.biUnion id).card=tri (7-W.card):=by
    have:=m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht=>⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e:W.biUnion id=(W.erase ∅).biUnion id:=by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩=>⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩=>⟨t,a.2,b⟩⟩
  have cap:=union_lines_capacity h (W:=W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht=>m.1 t (mem_of_mem_erase ht))
  have p:=card_pos.mpr ⟨_,ht⟩
  have q:=m.2
  rw [← e,card_erase_of_mem ht] at cap
  have:tri (7-W.card)<tri (7-(W.card-1)):=by
    generalize W.card=k at *
    interval_cases k <;> decide
  omega

theorem fixed_union {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (size:W.card≤6)
    (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri (7-W.card)<(A.filter fun x=>W⊆S x).card+2*(7-W.card)+1) :
    ∃E,W⊆E∧E.card≤ W.card+1∧MaxUnion A E ∧
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id ∧
      (A.filter fun x=>W⊆S x).card=tri (7-E.card):=by
  have finish {E:Finset (Finset Point)} (WE:W⊆E) (m:MaxUnion A E) (k:E.card≤7)
      (u:(A.filter fun x=>W⊆S x).card=tri (7-E.card)) :
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id:=by
    obtain ⟨c,use⟩:=m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx=>mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d:=7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN:=card_insert_of_notMem nW
    have e:(A.filter fun x=>W⊆S x).card=tri (7-(insert N W).card):=by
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
      users A S l=A \ W.biUnion id∧(users A S l).card=tri (7-W.card):=by
  obtain ⟨W',lW',W'W,sz⟩:=exists_subsuperset_card_eq (s:={l}) (t:=W) (n:=9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm:l∈W':=singleton_subset_iff.mp lW'
  have eq:users A S l=A.filter fun x=>W'⊆S x:=by
    ext x
    exact ⟨fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩:=fixed_union h cov (W:=W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card)=l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have:=card_le_card WE
  by_cases s:E.card+l.card=9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have:7-E.card=0:=by omega
  rw [u,this] at two
  exact absurd two (by decide)

theorem short_caps {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (hl:IsLine A l)
    (low:3≤ l.card) (ex:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃W,l∈W∧MaxUnion A W∧(W.card+l.card=9∨W.card+l.card=10∧4≤ l.card) ∧
      users A S l=A \ W.biUnion id∧(users A S l).card=tri (7-W.card):=by
  obtain ⟨W,sz,lW,co⟩:=strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card=k at *
  have:k≤6:=by omega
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
      finrank ℝ (I R 5)=5∨∃N≠l,∀x∈users A S l,N∈S x)):=by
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
    have c3:E.card=3:=by
      rcases cE with e | e
      · exfalso
        have k:E.card=2:=by omega
        have a:=mE.2
        have b:=(card_biUnion_le (s:=E) (t:=id)).trans
          (sum_le_sum fun t ht=>(mE.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,k] at b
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
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem common_rest {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ}
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty) :
    let U:=A.filter fun x=>W⊆S x
    let D:=A \ (W.biUnion id∪U)
    (∀t∈W,IsLine A t)∧(∀y∈D,¬ CanSep d D y) ∧
    (∀E⊆D,(∀y∈E,CanSep d E y)→E.card+U.card≤ tri d) ∧
    (W.biUnion id).card+U.card+D.card=36:=by
  intro U D
  let Z:=W.biUnion id
  obtain ⟨x₀,hx₀⟩:=non
  have ua {x} (hx:x∈U):x∈A:=(mem_filter.mp hx).1
  have common (x) (hx:x∈U):W⊆S x:=(mem_filter.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:=(cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:=⟨lines t ht,card_pos.mp (by
    have:=IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z⊆A:=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x∉Z:=by
    intro m
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp m
    have a:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card=d:=by omega
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht=>(hu t ht).2)⟩
  have DY:D⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z=>(mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY:U⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨ua hy,away hy⟩
  refine ⟨lines,fun y hy sep=>?_,fun E ED sep=>?_,?_⟩
  · have rest (z) (hz:z∈A \ Z) (nd:z∉D):CanSep d (A \ Z) z:=by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s:=canSep_of_rest (DY hy) rest sep
    have ya:=(mem_sdiff.mp hy).1
    have use:=uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  · have dis:Disjoint E U:=disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:=exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E∪U) z:=by
      obtain ⟨G,a,b,c⟩:=s
      exact ⟨G,a,b,fun y hy=>c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  · have dis:Disjoint Z U:=disjoint_left.mpr fun y a b=>away b a
    have a:=card_sdiff_add_card_inter A (Z∪U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy=>ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card+_=36 at a
    change Z.card+U.card+D.card=36
    omega

theorem peel_dep {D:Finset Point} {d:ℕ} (dep:∀y∈D,¬ CanSep (d+1) D y) (v:Equation) :
    ∀y∈D.filter (fun p=>¬ through v p),¬ CanSep d (D.filter fun p=>¬ through v p) y:=by
  rintro y hy ⟨G,dg,yg,zg⟩
  obtain ⟨yD,yv⟩:=mem_filter.mp hy
  refine dep y yD ⟨form v*G,(totalDegree_mul ..).trans (by have:=form_degree v; omega),?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero (fun e=>yv ((form_through ..).mp e)) yg
  · intro z hz ne
    rw [map_mul]
    by_cases t:through v z
    · rw [(form_through ..).mpr t,zero_mul]
    · rw [zg z (mem_filter.mpr ⟨hz,t⟩) ne,mul_zero]

theorem peel_sep {E T:Finset Point} {d:ℕ} {v:Equation} (off:∀y∈E,¬ through v y)
    (on:∀y∈T,through v y) (sep:∀y∈E,CanSep d E y) (few:T.card≤ d+2) :
    ∀y∈E∪T,CanSep (d+1) (E∪T) y:=by
  have a (y) (hy:y∈E):CanSep (d+1) (E∪T) y:=by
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
    (by rw [card_erase_of_mem t]; omega)
  exact ⟨G,p,q,fun z hz ne=>r z (mem_erase.mpr ⟨ne,hz⟩)⟩

theorem fixed_boundary {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (two:2≤ d)
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:(A.filter fun x=>W⊆S x).card+2*d+1=tri d) :
    ∃E,W⊆E∧E.card=W.card+2∧MaxUnion A E ∧
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id:=by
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
  obtain ⟨xa,xW⟩:=mem_filter.mp hx
  obtain ⟨c7,ls,eq⟩:=cov x xa
  obtain ⟨t,ht,three⟩:∃t∈S x \ W,3≤(t∩D).card:=by
    by_contra! few
    have sub:D⊆(S x \ W).biUnion fun t=>t∩D:=by
      intro y hy
      obtain ⟨ya,yn⟩:=mem_sdiff.mp hy
      have:y∈(S x).biUnion id:=by
        rw [eq]
        exact mem_erase.mpr ⟨fun e=>yn (mem_union_right _ (e ▸ hx)),ya⟩
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tW=>yn (mem_union_left _
        (mem_biUnion.mpr ⟨t,tW,yt⟩))⟩,mem_inter.mpr ⟨yt,hy⟩⟩
    have a:=(card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht=>by
      have:=few t ht; omega)
    rw [card_sdiff_of_subset xW,c7,show 7-W.card=d by omega] at a
    omega
  obtain ⟨tS,tW⟩:=mem_sdiff.mp ht
  obtain ⟨v,pv,tv⟩:=ls t tS
  obtain ⟨e,rfl⟩:∃e,d=e+1:=⟨d-1,by omega⟩
  let D':=D.filter fun p=>¬ through v p
  have onv {p} (hp:p∈t):through v p:=by rw [tv] at hp; exact (mem_filter.mp hp).2
  obtain ⟨T,TD,Tc⟩:=exists_subset_card_eq three
  have few (E) (ED:E⊆D') (sep:∀y∈E,CanSep e E y):E.card≤2*e:=by
    have off (y) (hy:y∈E):¬ through v y:=(mem_filter.mp (ED hy)).2
    have on (y) (hy:y∈T):through v y:=onv (mem_inter.mp (TD hy)).1
    have s:=indep (E∪T) (union_subset (ED.trans (filter_subset ..))
      (TD.trans inter_subset_right)) (peel_sep off on sep (by omega))
    rw [card_union_of_disjoint (disjoint_left.mpr fun y a b=>off y a (on y b))] at s
    omega
  have tl:IsLine A t:=ls t tS
  have step:tri e+(e+2)=tri (e+1):=by
    have a:(e+1+2)*(e+1+1)=(e+2)*(e+1)+2*(e+2):=by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  have dZ:Disjoint Z D:=disjoint_left.mpr fun y a b =>
    (mem_sdiff.mp b).2 (mem_union_left _ a)
  rcases D'.eq_empty_or_nonempty with em | nonD
  · exfalso
    have cap:=union_lines_capacity h (W:=insert t W)
      (by rw [card_insert_of_notMem tW]; omega) (fun s hs=>by
        rcases mem_insert.mp hs with rfl | m
        exacts [tl,lines s m])
    rw [card_insert_of_notMem tW,show 7-(W.card+1)=e by omega] at cap
    have sub:Z∪D⊆(insert t W).biUnion id:=by
      intro y hy
      rw [biUnion_insert]
      rcases mem_union.mp hy with a | a
      · exact mem_union_right _ a
      · refine mem_union_left _ (?_:y∈t)
        rw [tv]
        refine mem_filter.mpr ⟨(mem_sdiff.mp a).1,?_⟩
        by_contra n
        exact notMem_empty y (em ▸ mem_filter.mpr ⟨a,n⟩)
    have:=card_le_card sub
    rw [card_union_of_disjoint dZ] at this
    omega
  obtain ⟨w,pw,on,_⟩:=collinear_of_dependent nonD (peel_dep dep v) few
  let N:=lineSet A w
  have DA:D⊆A:=sdiff_subset
  have DN:D'⊆N:=fun y hy=>mem_filter.mpr ⟨DA (mem_filter.mp hy).1,on y hy⟩
  obtain ⟨y,hy⟩:=nonD
  obtain ⟨yD,yv⟩:=mem_filter.mp hy
  have nt:N∉insert t W:=by
    intro m
    rcases mem_insert.mp m with e | m
    · exact yv (onv (e ▸ DN hy))
    · exact disjoint_left.mp dZ (mem_biUnion.mpr ⟨N,m,DN hy⟩) yD
  have cE:(insert N (insert t W)).card=W.card+2:=by
    rw [card_insert_of_notMem nt,card_insert_of_notMem tW]
  have lE (s) (hs:s∈insert N (insert t W)):IsLine A s:=by
    rcases mem_insert.mp hs with rfl | m
    · exact ⟨w,pw,rfl⟩
    rcases mem_insert.mp m with rfl | m
    exacts [tl,lines s m]
  have cap:=union_lines_capacity h (by omega) lE
  have sub:Z∪D⊆(insert N (insert t W)).biUnion id:=by
    intro y hy
    rw [biUnion_insert,biUnion_insert]
    rcases mem_union.mp hy with a | a
    · exact mem_union_right _ (mem_union_right _ a)
    by_cases n:through v y
    · refine mem_union_right _ (mem_union_left _ (?_:y∈t))
      rw [tv]
      exact mem_filter.mpr ⟨DA a,n⟩
    · exact mem_union_left _ (DN (mem_filter.mpr ⟨a,n⟩))
  have low:=card_le_card sub
  rw [card_union_of_disjoint dZ] at low
  obtain ⟨f,rfl⟩:∃f,e=f+1:=⟨e-1,by omega⟩
  have step':tri f+(f+2)=tri (f+1):=by
    have a:(f+1+2)*(f+1+1)=(f+2)*(f+1)+2*(f+2):=by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  rw [cE,show 7-(W.card+2)=f by omega] at cap
  have m:MaxUnion A (insert N (insert t W)) :=
    ⟨lE,by rw [cE,show 7-(W.card+2)=f by omega]; omega⟩
  have WE:W⊆insert N (insert t W):=(subset_insert ..).trans (subset_insert ..)
  refine ⟨_,WE,cE,m,?_⟩
  obtain ⟨c,use⟩:=m.off_users h cov (by omega)
  refine (eq_of_subset_of_card_le (fun x hx=>mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) ?_).symm
  rw [c,cE,show 7-(W.card+2)=f by omega]
  change U.card≤_
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem pairing_rank {D:Finset Point} {a b:ℕ} (dep:∀y∈D,¬ CanSep (a+b) D y) :
    tri a+tri b≤ D.card+finrank ℝ (I D a)+finrank ℝ (I D b):=by
  let M:=LinearMap.range (samples D (a+b))
  let e:↥D→(↥D→ℝ):=fun y=>Pi.single y 1
  have ne (y:↥D):M.mkQ (e y)≠0:=by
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
  have inj:Function.Injective B:=by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext y
    have z:B f (e y)=0:=by rw [hf]; rfl
    have s:f*e y=f y • e y:=by
      ext w
      by_cases q:w=y
      · subst q; simp [e]
      · simp [e,q]
    rw [Bv,s,map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (hφ y)
  have sub:(LinearMap.range (samples D a)).map B ≤
      (LinearMap.range (samples D b)).dualAnnihilator:=by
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
    (A.filter fun x=>{l}⊆S x)=users A S l:=by
  ext x; simp [users]

theorem line_rest {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (non:(users A S l).Nonempty) :
    let D:=A \ (l∪users A S l)
    IsLine A l∧(∀y∈D,¬ CanSep 6 D y) ∧
    (∀E⊆D,(∀y∈E,CanSep 6 E y)→E.card+(users A S l).card≤28) ∧
    l.card+(users A S l).card+D.card=36:=by
  have k:=common_rest h cov (W:={l}) (d:=6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩

theorem ten_users {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (ten:(users A S l).card=10) :
    ∃E,l∈E∧E.card=4∧MaxUnion A E∧users A S l=A \ E.biUnion id:=by
  rcases seven_caps h cap cov hl sz ten.ge with ⟨_,_,_,_,_,p⟩ | p | ⟨_,p | ⟨N,ne,co⟩⟩
  · omega
  · omega
  · obtain ⟨_,dep,_,count⟩:=line_rest h cov (l:=l) (card_pos.mp (by omega))
    have:=pairing_rank (a:=3) (b:=3) dep
    rw [p.1] at this
    simp only [tri] at this
    omega
  · have eq:(A.filter fun x=>{l,N}⊆S x)=users A S l:=by
      ext x
      refine ⟨fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 (by simp)⟩,
        fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,fun t ht=>?_⟩⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (mem_filter.mp hx).2
      · rw [mem_singleton.mp ht]; exact co x hx
    have two:({l,N}:Finset (Finset Point)).card=2:=card_pair ne.symm
    obtain ⟨E,WE,c,m,off⟩:=fixed_boundary h cov (W:={l,N}) (d:=5) (by omega) (by omega)
      (by rw [eq]; exact card_pos.mp (by omega)) (by rw [eq,ten])
    exact ⟨E,WE (by simp),by omega,m,eq ▸ off⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem private_count {A D:Finset Point} {d:ℕ} (sub:D⊆A) (dep:∀y∈D,¬ CanSep d D y)
    {G:Finset (Finset Point)} (lines:∀t∈G,IsLine A t) (few:G.card≤ d)
    (non:(D \ G.biUnion id).Nonempty):d+2≤(D \ G.biUnion id).card+G.card:=by
  by_contra! small
  obtain ⟨y,hy⟩:=non
  obtain ⟨yD,yn⟩:=mem_sdiff.mp hy
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have on (t) (ht:t∈G) {p:Point} (hp:p∈A):p∈t↔through (u t) p:=by
    conv_lhs=>rw [(hu t (lines t ht)).2]
    simp [lineSet,hp]
  obtain ⟨T,dT,yT,zT⟩:=small_separator (d:=d-G.card) (notMem_erase y (D \ G.biUnion id))
    (by rw [card_erase_of_mem hy]; omega)
  refine dep y yD ⟨(∏ t∈G,form (u t))*T,?_,?_,?_⟩
  · have b:(∏ t∈G,form (u t)).totalDegree≤ G.card:=by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:=G) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans (by omega)
  · rw [map_mul,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun t ht e=>yn ?_) yT
    exact mem_biUnion.mpr ⟨t,ht,(on t ht (sub yD)).mpr ((form_through ..).mp e)⟩
  · intro z hz ne
    rw [map_mul]
    by_cases m:z∈G.biUnion id
    · obtain ⟨t,ht,zt⟩:=mem_biUnion.mp m
      rw [map_prod,prod_eq_zero ht ((form_through ..).mpr ((on t ht (sub hz)).mp zt)),zero_mul]
    · rw [zT z (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hz,m⟩⟩),mul_zero]

theorem least_cover {D:Finset Point} {F:Finset (Finset Point)} (cover:D⊆F.biUnion id) :
    ∃G⊆F,D⊆G.biUnion id∧∀t∈G,(D \ (G.erase t).biUnion id).Nonempty:=by
  obtain ⟨G,hG,least⟩:=exists_min_image (F.powerset.filter fun G=>D⊆G.biUnion id) card
    ⟨F,mem_filter.mpr ⟨mem_powerset_self F,cover⟩⟩
  obtain ⟨GF,GD⟩:=mem_filter.mp hG
  rw [mem_powerset] at GF
  refine ⟨G,GF,GD,fun t ht=>?_⟩
  by_contra em
  rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
  have:=least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t G).trans GF),em⟩)
  rw [card_erase_of_mem ht] at this
  have:=card_pos.mpr ⟨t,ht⟩
  omega

theorem private_sum {D:Finset Point} {G:Finset (Finset Point)} {c:ℕ}
    (cover:D⊆G.biUnion id) (big:∀t∈G,c≤(D \ (G.erase t).biUnion id).card) :
    G.card*c≤ D.card∧(G.card*c=D.card→∀t∈G,(t∩D).card=c):=by
  let P:=fun t=>D \ (G.erase t).biUnion id
  have PD (t):P t⊆D:=sdiff_subset
  have own {t y} (ht:t∈G) (hy:y∈P t) {s} (hs:s∈G) (ys:y∈s):s=t:=by
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,ys⟩)
  have Pt {t} (ht:t∈G):P t⊆t:=fun y hy=>by
    obtain ⟨s,hs,ys⟩:=mem_biUnion.mp (cover (PD t hy))
    exact own ht hy hs ys ▸ ys
  have dis:(G:Set (Finset Point)).PairwiseDisjoint P:=fun s hs t ht ne =>
    disjoint_left.mpr fun y a b=>ne (own ht b hs (Pt hs a))
  have sum:=card_biUnion dis
  have sub:G.biUnion P⊆D:=biUnion_subset.mpr fun t _=>PD t
  have le:=card_le_card sub
  have low:=sum_le_sum big
  rw [sum_const,smul_eq_mul] at low
  change _≤∑ t∈G,(P t).card at low
  refine ⟨by omega,fun eq t ht=>?_⟩
  have all:=eq_of_subset_of_card_le sub (by omega)
  have e:t∩D=P t:=by
    ext y
    refine ⟨fun hy=>?_,fun hy=>mem_inter.mpr ⟨Pt ht hy,PD t hy⟩⟩
    obtain ⟨yt,yD⟩:=mem_inter.mp hy
    rw [← all] at yD
    obtain ⟨s,hs,ys⟩:=mem_biUnion.mp yD
    exact own hs ys ht yt ▸ ys
  rw [e]
  refine le_antisymm ?_ (big t ht)
  by_contra! gt
  have:=sum_lt_sum big ⟨t,ht,gt⟩
  rw [sum_const,smul_eq_mul] at this
  change _<∑ t∈G,(P t).card at this
  omega

theorem cover_rest {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} {x:Point} (hx:x∈users A S l) :
    (∀t∈(S x).erase l,IsLine A t)∧((S x).erase l).card=6 ∧
      A \ (l∪users A S l)⊆((S x).erase l).biUnion id:=by
  obtain ⟨xa,xl⟩:=mem_filter.mp hx
  obtain ⟨c,lines,eq⟩:=cov x xa
  refine ⟨fun t ht=>lines t (mem_of_mem_erase ht),by rw [card_erase_of_mem xl,c],fun y hy=>?_⟩
  obtain ⟨ya,yn⟩:=mem_sdiff.mp hy
  have:y∈(S x).biUnion id:=by
    rw [eq]; exact mem_erase.mpr ⟨fun e=>yn (mem_union_right _ (e ▸ hx)),ya⟩
  obtain ⟨t,ht,yt⟩:=mem_biUnion.mp this
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e=>yn (mem_union_left _ (e ▸ yt)),ht⟩,yt⟩

theorem eleven_cover {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (sz:l.card=7) (used:(users A S l).card=11) {x:Point}
    (hx:x∈users A S l) :
    let D:=A \ (l∪users A S l)
    (∀t∈S x,t≠l→(t∩D).card=3) ∨
    ∃F⊆(S x).erase l,F.card=3∧D⊆F.biUnion id∧∀t∈F,(t∩D).card=6:=by
  intro D
  obtain ⟨_,dep,_,count⟩:=line_rest h cov (l:=l) ⟨x,hx⟩
  have cD:D.card=18:=by change _+_+D.card=36 at count; omega
  obtain ⟨lines,six,cover⟩:=cover_rest cov hx
  obtain ⟨G,sub,GD,non⟩:=least_cover cover
  have le:=card_le_card sub
  have lG (t) (ht:t∈G):=lines t (sub ht)
  have big (t) (ht:t∈G):9 - G.card≤(D \ (G.erase t).biUnion id).card:=by
    have p:=card_pos.mpr ⟨t,ht⟩
    have:=private_count (A:=A) sdiff_subset dep (G:=G.erase t)
      (fun s hs=>lG s (mem_of_mem_erase hs)) (by rw [card_erase_of_mem ht]; omega) (non t ht)
    rw [card_erase_of_mem ht] at this
    change _≤(D \ _).card+_ at this
    omega
  obtain ⟨a,b⟩:=private_sum GD big
  have up:=(card_le_card GD).trans (card_biUnion_le.trans
    (sum_le_sum fun t ht=>(lG t ht).le cap))
  rw [sum_const,smul_eq_mul] at up
  rw [six] at le
  rw [cD] at a b up
  have:G.card=3∨G.card=6:=by
    generalize G.card=g at *
    interval_cases g <;> omega
  rcases this with g | g
  · rw [g] at b
    exact Or.inr ⟨G,sub,g,GD,b rfl⟩
  · rw [g] at b
    have e:=eq_of_subset_of_card_le sub (by omega)
    exact Or.inl fun t ht ne=>b rfl t (e ▸ mem_erase.mpr ⟨ne,ht⟩)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_rows {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:(users A S l).card=11) :
    ∃F⊆R.erase l,F.card=3∧(insert l F).biUnion id=A \ users A S l ∧
      ∀t∈F,(t \ l).card=6:=by
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<(A \ R.biUnion id).card by omega)
  have hxA:=(mem_sdiff.mp hx).1
  have hxU:x∈users A S l:=mem_filter.mpr ⟨hxA,force x hx hl⟩
  let Z:=A \ (l∪users A S l)
  obtain ⟨_,_,_,tot⟩:=line_rest h cov (l:=l) ⟨x,hxU⟩
  have z:Z.card=18:=by change _+_+Z.card=36 at tot; omega
  have allZ:Z⊆(R.erase l).biUnion id:=by
    intro y hy
    obtain ⟨ya,off⟩:=mem_sdiff.mp hy
    have yr:y∈R.biUnion id:=by
      by_contra no
      exact off (mem_union_right _ (show y∈users A S l from
        mem_filter.mpr ⟨ya,force y (mem_sdiff.mpr ⟨ya,no⟩) hl⟩))
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp yr
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨by
      rintro rfl
      exact off (mem_union_left _ yt),ht⟩,yt⟩
  have re:(R.erase l).card=4:=by rw [card_erase_of_mem hl,count]
  have bound (B:Finset Point) (inc:B⊆Z) (n:ℕ)
      (small:∀t∈R.erase l,(t∩B).card≤ n):B.card≤4*n:=by
    have sub:B⊆(R.erase l).biUnion (fun t=>t∩B):=by
      intro y hy
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp (allZ (inc hy))
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yt,hy⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum small).trans (by simp [re])))
  rcases eleven_cover h cap cov sz used hxU with ordinary | ⟨F,sub,cF,cover,hits⟩
  · have bad:=bound Z (Subset.refl _) 3 (fun t ht =>
      (ordinary t (force x hx (mem_erase.mp ht).2) (mem_erase.mp ht).1).le)
    omega
  have subR:F⊆R.erase l:=by
    intro t ht
    by_contra no
    have tl:=(cov x hxA).2.1 t (mem_erase.mp (sub ht)).2
    have small:=bound (t∩Z) inter_subset_right 1 (fun r hr =>
      (card_le_card (inter_subset_inter (Subset.refl r) inter_subset_left)).trans
        ((lines r (mem_erase.mp hr).2).overlap tl (by rintro rfl; contradiction)))
    have six:(t∩Z).card=6:=hits t ht
    omega
  have nF:l∉F:=fun a=>notMem_erase _ _ (subR a)
  have top:=four (insert l F) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact lines t hl
    · exact lines t (mem_erase.mp (subR ht)).2) (by rw [card_insert_of_notMem nF,cF])
  have inc:l∪Z⊆(insert l F).biUnion id:=by
    rw [biUnion_insert]
    exact union_subset_union (Subset.refl _) cover
  have eq:l∪Z=(insert l F).biUnion id:=by
    apply eq_of_subset_of_card_le inc
    have dis:Disjoint l Z:=disjoint_left.mpr fun _ yl yz =>
      (mem_sdiff.mp yz).2 (mem_union_left _ yl)
    rw [card_union_of_disjoint dis,z,sz]
    exact top
  refine ⟨F,subR,cF,?_,?_⟩
  · rw [← eq]
    ext y
    simp only [mem_union,Z,mem_sdiff]
    have aux (yl:y∈l):y∈A∧y∉users A S l:=by
      refine ⟨(lines l hl).sub yl,fun hy=>?_⟩
      have a:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨l,(mem_filter.mp hy).2,yl⟩
      rw [(cov y (mem_filter.mp hy).1).2.2] at a
      exact notMem_erase _ _ a
    tauto
  · intro t ht
    have et:t \ l=t∩Z:=by
      ext y
      constructor
      · intro hy
        obtain ⟨yt,yn⟩:=mem_sdiff.mp hy
        have p:y∈(insert l F).biUnion id:=mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
        rw [← eq] at p
        exact mem_inter.mpr ⟨yt,(mem_union.mp p).resolve_left yn⟩
      · intro hy
        obtain ⟨yt,yz⟩:=mem_inter.mp hy
        exact mem_sdiff.mpr ⟨yt,fun a=>(mem_sdiff.mp yz).2 (mem_union_left _ a)⟩
    rw [et]
    exact hits t ht

theorem pencil_many {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (used:10≤(users A S l).card) :
    (users A S l).card=11:=by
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
    have eq:(a∪(b∪c)).card+15=36:=by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:=card_union_add_card_inter a (b∪c)
    have y:=card_union_add_card_inter b c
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
      ∀t∈R.erase l,t≠r→(t \ l).card=6:=by
  have eleven:=pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨F,sub,cF,eq,six⟩:=pencil_rows h cap cov four lines count miss force hl sz eleven
  have diff:(R.erase l \ F).card=1:=by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,count,cF]
  obtain ⟨r,er⟩:=card_eq_one.mp diff
  have hr:r∈R.erase l \ F:=by rw [er]; exact mem_singleton_self _
  obtain ⟨hr',rn⟩:=mem_sdiff.mp hr
  obtain ⟨ne,hrR⟩:=mem_erase.mp hr'
  have rest (t) (ht:t∈R.erase l) (tr:t≠r):t∈F:=by
    by_contra no
    have p:=mem_sdiff.mpr ⟨ht,no⟩
    rw [er] at p
    exact tr (mem_singleton.mp p)
  have shape:R.erase r=insert l F:=by
    ext t
    constructor
    · intro ht
      obtain ⟨tr,tR⟩:=mem_erase.mp ht
      by_cases tl:t=l
      · exact mem_insert.mpr (.inl tl)
      exact mem_insert_of_mem (rest t (mem_erase.mpr ⟨tl,tR⟩) tr)
    · intro ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_erase.mpr ⟨ne.symm,hl⟩
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,(mem_erase.mp (sub ht)).2⟩
  have br:r.card≤6:=by
    have low:(A \ users A S l).card=25:=by
      rw [card_sdiff_of_subset (show users A S l⊆A from filter_subset _ _),eleven]
      have size:A.card=36:=h.1
      omega
    rw [← eq,← shape] at low
    have b:25≤∑ t∈R.erase r,t.card:=by
      rw [← low]
      exact card_biUnion_le (s:=R.erase r) (t:=id)
    have a:=sum_erase_add _ (fun t:Finset Point=>t.card) hrR
    omega
  refine ⟨r,hr',br,?_,fun t ht tr=>six t (rest t ht tr)⟩
  rw [shape,eq]
  ext x
  have subU:users A S l⊆A:=filter_subset _ _
  simp only [mem_sdiff]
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
    (users A S l).card≤9:=by
  by_contra! many
  obtain ⟨r,_,br,_,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz many
  have ne:k≠l:=by
    intro eq
    rw [eq] at dis
    have a:=card_union_of_disjoint dis
    rw [union_idempotent] at a
    omega
  have kr:k≠r:=by intro eq; rw [eq] at sk; omega
  have sixk:=six k (mem_erase.mpr ⟨ne,hk⟩) kr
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
    (ul:10≤(users A S l).card) (uk:10≤(users A S k).card):k=l:=by
  by_contra ne
  obtain ⟨r,_,_,eq,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz ul
  obtain ⟨s,_,_,eq',six'⟩:=pencil_exception h cap cov four three lines count miss force budget hk sk uk
  have small:∃t∈R,t.card<6:=by
    by_contra! large
    have kr:=mem_erase.mpr ⟨ne,hk⟩
    have low:18≤∑ t∈(R.erase l).erase k,t.card:=by
      have a:=sum_le_sum (s:=(R.erase l).erase k) (f:=fun _=>6)
        (g:=fun t=>t.card) fun t ht=>large t (mem_erase.mp (mem_erase.mp ht).2).2
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem kr,card_erase_of_mem hl,count] at a
      exact a
    have a:=sum_erase_add _ (fun t:Finset Point=>t.card) kr
    have b:=sum_erase_add _ (fun t:Finset Point=>t.card) hl
    omega
  obtain ⟨t,ht,st⟩:=small
  have tr:t=r:=by
    by_contra no
    have tl:t≠l:=by intro eq; rw [eq] at st; omega
    have e:=six t (mem_erase.mpr ⟨tl,ht⟩) no
    have bnd:(t \ l).card≤ t.card:=card_le_card sdiff_subset
    omega
  have ts:t=s:=by
    by_contra no
    have tk:t≠k:=by intro eq; rw [eq] at st; omega
    have e:=six' t (mem_erase.mpr ⟨tk,ht⟩) no
    have bnd:(t \ k).card≤ t.card:=card_le_card sdiff_subset
    omega
  have same:users A S l=users A S k:=by rw [eq,eq',← tr,← ts]
  obtain ⟨x,hx,xR⟩:∃x∈users A S l,x∈R.biUnion id:=by
    by_contra! off
    have b:=card_le_card (show users A S l⊆A \ R.biUnion id from
      fun x hx=>mem_sdiff.mpr ⟨(mem_filter.mp hx).1,off x hx⟩)
    omega
  have xl:=(mem_filter.mp hx).2
  rw [same] at hx
  have xk:=(mem_filter.mp hx).2
  have sub:({k,l}:Finset (Finset Point))⊆S x∩R:=by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_inter.mpr ⟨xk,hk⟩
    · rw [mem_singleton.mp hy]
      exact mem_inter.mpr ⟨xl,hl⟩
  have shape:=eq_of_subset_of_card_le sub ((reuse x xR).1.trans_eq (card_pair ne).symm)
  have big:=(reuse x xR).2 (by rw [← shape,card_pair ne])
  rw [← shape,biUnion_insert,singleton_biUnion] at big
  change (k∪l).card=14 at big
  have d:=card_union_add_card_inter k l
  have dis:Disjoint k l:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have bad:=pencil_pair_bound h cap cov four three lines count miss force budget hl sz hk sk dis
  omega

theorem pencil_cross_bound {A:Finset Point} {R Q:Finset (Finset Point)}
    (lines:∀t∈R,IsLine A t) (lines':∀t∈Q,IsLine A t)
    (apart:Disjoint R Q) :
    (R.biUnion id∩Q.biUnion id).card≤ R.card*Q.card:=by
  let f:=fun p:Finset Point × Finset Point=>p.1∩p.2
  have sub:R.biUnion id∩Q.biUnion id⊆(R ×ˢ Q).biUnion f:=by
    intro x hx
    obtain ⟨xr,xq⟩:=mem_inter.mp hx
    obtain ⟨r,hr,xr⟩:=mem_biUnion.mp xr
    obtain ⟨q,hq,xq⟩:=mem_biUnion.mp xq
    exact mem_biUnion.mpr ⟨(r,q),mem_product.mpr ⟨hr,hq⟩,mem_inter.mpr ⟨xr,xq⟩⟩
  have one:∀p∈R ×ˢ Q,(f p).card≤1:=by
    rintro ⟨r,q⟩ hp
    obtain ⟨hr,hq⟩:=mem_product.mp hp
    exact (lines _ hr).overlap (lines' _ hq)
      (fun e=>disjoint_left.mp apart hr (e.symm ▸ hq))
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum one).trans (by simp)))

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
      ∀Q∈G.erase R,(users A S l∩M Q).card≤1:=by
  intro M
  have eleven:=pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨r,hr,_,eq,_⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz used
  let U:=users A S l
  have size:U.card=11:=eleven
  have bound (Q) (hq:Q∈G.erase R):(U∩M Q).card≤1:=by
    obtain ⟨ne,q⟩:=mem_erase.mp hq
    obtain ⟨lq,cq,nq⟩:=families Q q
    have c:=pencil_cross_bound (R:=R.erase r) (fun t ht=>lines t (mem_erase.mp ht).2)
      lq (Disjoint.mono_left (erase_subset ..) (apart Q q ne))
    rw [card_erase_of_mem (mem_erase.mp hr).2,count,cq] at c
    have lo:Q.biUnion id⊆(R.erase r).biUnion id∩Q.biUnion id∪(U∩Q.biUnion id):=by
      intro x hx
      by_cases yes:x∈(R.erase r).biUnion id
      · exact mem_union_left _ (mem_inter.mpr ⟨yes,hx⟩)
      obtain ⟨t,ht,xt⟩:=mem_biUnion.mp hx
      have xu:x∈U:=by
        unfold U
        rw [eq]
        exact mem_sdiff.mpr ⟨(lq t ht).sub xt,yes⟩
      exact mem_union_right _ (mem_inter.mpr ⟨xu,hx⟩)
    have big:=(card_le_card lo).trans (card_union_le _ _)
    have e:U∩M Q⊆U \ Q.biUnion id:=fun _ hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    have a:=card_le_card e
    have b:=card_sdiff_add_card_inter U (Q.biUnion id)
    omega
  refine ⟨?_,bound⟩
  have ub:(U∩G.biUnion M).card≤9:=by
    have sub:U∩G.biUnion M⊆M R∪(G.erase R).biUnion (fun Q=>U∩M Q):=by
      intro x hx
      obtain ⟨xu,xg⟩:=mem_inter.mp hx
      obtain ⟨q,hq,xq⟩:=mem_biUnion.mp xg
      by_cases e:q=R
      · subst q; exact mem_union_left _ xq
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨e,hq⟩,mem_inter.mpr ⟨xu,xq⟩⟩)
    have a:=(card_le_card sub).trans (card_union_le _ _)
    have b:((G.erase R).biUnion (fun Q=>U∩M Q)).card≤3:=by
      exact card_biUnion_le.trans ((sum_le_sum bound).trans (by simp [card_erase_of_mem rg,g]))
    change (M R).card=6 at miss
    omega
  change 2≤(U \ G.biUnion M).card
  have e:=card_sdiff_add_card_inter U (G.biUnion M)
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_triple {A:Finset Point}
    {S:Point→Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {Q:Finset (Finset Point)} (count:Q.card=5)
    (force:∀y∈A \ Q.biUnion id,Q⊆S y)
    {l:Finset Point} (line:IsLine A l) (hits:3≤(l∩(A \ Q.biUnion id)).card) :
    (A \ Q.biUnion id) \ l⊆users A S l:=by
  intro y hy
  obtain ⟨ym,yl⟩:=mem_sdiff.mp hy
  have ya:=(mem_sdiff.mp ym).1
  have cy:=cov y ya
  refine mem_filter.mpr ⟨ya,?_⟩
  by_contra no
  have sub:l∩(A \ Q.biUnion id)⊆(S y \ Q).biUnion (fun t=>t∩l):=by
    intro x hx
    obtain ⟨xl,xm⟩:=mem_inter.mp hx
    obtain ⟨xa,xq⟩:=mem_sdiff.mp xm
    have xs:x∈(S y).biUnion id:=by
      rw [cy.2.2]
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,xa⟩
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp xs
    have off:t∉Q:=fun tq=>xq (mem_biUnion.mpr ⟨t,tq,xt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,off⟩,mem_inter.mpr ⟨xt,xl⟩⟩
  have small (t) (ht:t∈S y \ Q):(t∩l).card≤1 :=
    (cy.2.1 t (mem_sdiff.mp ht).1).overlap line (by
      intro e
      exact no (e ▸ (mem_sdiff.mp ht).1))
  have bad:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum small))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (force y ym),count,cy.1] at bad
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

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
    (users A S l).card=9∧users A S l=(A \ R.biUnion id)∪((A \ Q.biUnion id) \ l):=by
  let M:=A \ Q.biUnion id
  let B:=A \ R.biUnion id
  obtain ⟨lq,cq,uq⟩:=families Q q
  have n:M.card=6:=by
    have sub:Q.biUnion id⊆A:=by
      intro x hx
      obtain ⟨t,ht,xt⟩:=mem_biUnion.mp hx
      exact (lq t ht).sub xt
    unfold M
    rw [card_sdiff_of_subset sub,uq]
    have szA:A.card=36:=h.1
    omega
  have e:(M \ l).card=3:=by
    have d:=card_sdiff_add_card_inter M l
    rw [inter_comm M l] at d
    have a:=short Q q
    change 3≤(l∩M).card at hits
    change (l∩M).card≤3 at a
    omega
  have inc:=pencil_triple cov cq (force' Q q) (lines l hl) hits
  have good:B∪(M \ l)⊆users A S l:=by
    refine union_subset (fun y hy=>?_) inc
    exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy hl⟩
  have total:(B∪(M \ l)).card=9:=by
    have d:Disjoint B (M \ l):=Disjoint.mono_right sdiff_subset sep
    rw [card_union_of_disjoint d,e]
    change B.card=6 at miss
    omega
  have upper:(users A S l).card≤9:=by
    by_contra! many
    have few:=(pencil_core h cap cov four three lines count miss force budget hl sz g rg families
      apart many).2 Q (mem_erase.mpr ⟨ne,q⟩)
    have sub:M \ l⊆users A S l∩M:=fun _ hx =>
      mem_inter.mpr ⟨inc hx,(mem_sdiff.mp hx).1⟩
    have a:=(card_le_card sub).trans few
    omega
  have eq:=eq_of_subset_of_card_le good (upper.trans_eq total.symm)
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
    (users A S l).card=9∧users A S l=(A \ R.biUnion id)∪((A \ Q.biUnion id) \ l):=by
  apply pencil_nine h cap cov four three lines count miss force budget hl sz g rg families apart force' short q ne sep
  obtain ⟨lq,cq,_⟩:=families Q q
  have out:l∉Q:=fun a=>disjoint_left.mp (apart Q q ne) hl a
  have sub:l∩Q.biUnion id⊆l∩(Q.erase k).biUnion id:=by
    intro x hx
    obtain ⟨xl,xq⟩:=mem_inter.mp hx
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp xq
    have tk:t≠k:=by
      intro e
      subst t
      exact disjoint_left.mp dis xt xl
    exact mem_inter.mpr ⟨xl,mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tk,ht⟩,xt⟩⟩
  have n:=pencil_cross_bound (R:={l}) (fun t ht=>by rw [mem_singleton.mp ht]; exact lines l hl)
    (Q:=Q.erase k) (fun t ht=>lq _ (mem_erase.mp ht).2)
    (disjoint_singleton_left.mpr (fun h=>out (mem_erase.mp h).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem hk,cq] at n
  have low:=(card_le_card sub).trans n
  have eq:l∩(A \ Q.biUnion id)=l \ Q.biUnion id:=by
    ext x
    simp only [mem_inter,mem_sdiff]
    have inc:x∈l→x∈A:=fun a=>(lines l hl).sub a
    tauto
  rw [eq]
  have z:=card_sdiff_add_card_inter l (Q.biUnion id)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
end


section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def DenseFamily (A:Finset Point) (D:Finset (Finset Point)):Prop :=
  D.card=5∧(∀l∈D,IsLine A l)∧(D.biUnion id).card=30

theorem DenseFamily.sub {A:Finset Point} {D:Finset (Finset Point)}
    (d:DenseFamily A D):D.biUnion id⊆A :=
  biUnion_subset.mpr fun l hl=>(d.2.1 l hl).sub

theorem rect_product {A:Finset Point} {F:Finset (Finset Point)}
    (lines:∀l∈F,IsLine A l) :
    ∃f:Curve,f≠0∧f.totalDegree≤ F.card ∧
        ∀p∈A,valAt p f=0↔p∈F.biUnion id:=by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  refine ⟨∏ t∈F,form (u t),
    prod_ne_zero_iff.mpr (fun t ht=>form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:=F) (fun t _=>form_degree (u t)))
  intro p hp
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨t,ht,z⟩
    refine ⟨t,ht,?_⟩
    change p∈t
    rw [(hu t (lines t ht)).2]
    exact mem_filter.mpr ⟨hp,(form_through _ _).mp z⟩
  · rintro ⟨t,ht,z⟩
    change p∈t at z
    rw [(hu t (lines t ht)).2] at z
    exact ⟨t,ht,(form_through _ _).mpr (mem_filter.mp z).2⟩
def RectSep (Z:Finset Point) (x:Point):Prop :=
  ∃q:DSpace 6,valAt x q.val=1∧∀y∈Z,y≠x→valAt y q.val=0

theorem row_unique {A Z:Finset Point} {R C:Finset (Finset Point)}
    (rl:∀a∈R,IsLine A a) (cl:∀b∈C,IsLine A b)
    (se:Disjoint R C) (zr:Z⊆R.biUnion id) (zc:Z⊆C.biUnion id)
    (size:R.card*C.card≤ Z.card) {y:Point} (hy:y∈Z)
    {r t:Finset Point} (hr:r∈R) (ht:t∈R) (yr:y∈r) (yt:y∈t) :
    r=t:=by
  by_contra ne
  obtain ⟨b,hb,yb⟩:=mem_biUnion.mp (zc hy)
  let V:=(R ×ˢ C).erase (r,b)
  let f:=fun z:Finset Point × Finset Point=>z.1∩z.2
  have uniq (a) (ha:a∈R) (c) (hc:c∈C):(a∩c).card≤1 :=
    (rl a ha).overlap (cl c hc) (fun eq=>disjoint_left.mp se ha (eq.symm ▸ hc))
  have sub:Z⊆V.biUnion f:=by
    intro p hp
    by_cases eq:p=y
    · subst p
      exact mem_biUnion.mpr ⟨(t,b),mem_erase.mpr
        ⟨fun e=>ne (Prod.mk.inj e).1.symm,mem_product.mpr ⟨ht,hb⟩⟩,mem_inter.mpr ⟨yt,yb⟩⟩
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp (zr hp)
    obtain ⟨c,hc,pc⟩:=mem_biUnion.mp (zc hp)
    have diff:(a,c)≠(r,b):=by
      intro same
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
      exact eq (card_le_one.mp (uniq a ha c hc) p (mem_inter.mpr ⟨pa,pc⟩)
        y (mem_inter.mpr ⟨yr,yb⟩))
    exact mem_biUnion.mpr ⟨(a,c),mem_erase.mpr ⟨diff,mem_product.mpr ⟨ha,hc⟩⟩,
      mem_inter.mpr ⟨pa,pc⟩⟩
  have upper (p) (hp:p∈V):(f p).card≤1:=by
    obtain ⟨a,c⟩:=mem_product.mp (mem_erase.mp hp).2
    exact uniq _ a _ c
  have step:=((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s:=V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at step
  have pos:=card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,b),mem_product.mpr ⟨hr,hb⟩⟩)
  unfold V at step
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,hb⟩),card_product] at step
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
open scoped Classical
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
  map_add' p q:=by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p:=by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val)=a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem rect_rank {A Z:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    (zd:Z⊆(D.erase l).biUnion id) (ze:Z⊆E.biUnion id)
    (all:∀x∈Z,RectSep Z x):Z.card≤19:=by
  obtain ⟨F,nf,df,ef⟩:=rect_product (A:=A) (F:=D.erase l)
    (fun t ht=>(d.2.1 t (mem_erase.mp ht).2))
  obtain ⟨G,ng,dg,eg⟩:=rect_product (A:=A) (F:=E) (fun t ht=>(e.2.1 t ht))
  rw [card_erase_of_mem ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp:p∈Z):=(ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp:p∈Z):=(eg p (e.sub (ze hp))).mpr (ze hp)
  let M:=rect_lin F G df dg fz gz
  have inj:Function.Injective M:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z:F*q.1.val+G*q.2.val=0 :=
      congrArg (fun z:↥(I Z 6)=>z.val.val) eq
    obtain ⟨T,nt,dt,et⟩:=rect_product (A:=A) (F:=D) (fun t ht=>(d.2.1 t ht))
    rw [d.1] at dt
    have zq:T*q.1.val=0:=by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd:p∈D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe:p∈E.biUnion id:=by
        by_contra pn
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
      have nz:valAt p F≠0:=by
        intro pf
        obtain ⟨t,ht,pt⟩:=mem_biUnion.mp ((ef p hp).mp pf)
        exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
      have zz:=congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a:=(mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur:Function.Surjective (samples Z 6):=by
    have sep:∀x:↥Z,∃q:DSpace 6,∀y:↥Z,
        samples Z 6 q y=if y=x then 1 else 0:=by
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
open scoped Classical

theorem rect_nonempty {A:Finset Point} {D E R:Finset (Finset Point)}
    (d:DenseFamily A D) (e:DenseFamily A E) (se:Disjoint D E)
    (rd:R⊆D) (n:R.card=4)
    (size:20≤(R.biUnion id∩E.biUnion id).card)
    {r t:Finset Point} (hr:r∈R) (ht:t∈E):(r∩t).Nonempty:=by
  by_contra empty
  let V:=(R ×ˢ E).erase (r,t)
  let funs:=fun z:Finset Point × Finset Point=>z.1∩z.2
  have sub:R.biUnion id∩E.biUnion id⊆V.biUnion funs:=by
    intro p hp
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp (mem_inter.mp hp).1
    obtain ⟨b,hb,pb⟩:=mem_biUnion.mp (mem_inter.mp hp).2
    have ne:(a,b)≠(r,t):=by
      intro eq
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact empty ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mem_inter.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp:p∈V):(funs p).card≤1:=by
    obtain ⟨a,b⟩:=mem_product.mp (mem_erase.mp hp).2
    exact (d.2.1 _ (rd a)).overlap (e.2.1 _ b)
      (fun eq=>disjoint_left.mp se (rd a) (eq.symm ▸ b))
  have b:=((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s:=V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at b
  unfold V at b
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product,n,e.1] at b
  omega
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem rect_transfer {A Z:Finset Point} {D E R C:Finset (Finset Point)}
    (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) (rd:R⊆D) (ce:C⊆E)
    (size:R.card*C.card≤ Z.card) (count:R.card+C.card=9) (zr:Z⊆R.biUnion id) (zc:Z⊆C.biUnion id)
    {x y:Point} (hx:x∈Z) (hy:y∈Z) (sx:RectSep Z x)
    {r:Finset Point} (hr:r∈R) (xr:x∈r) (yr:y∈r):RectSep Z y:=by
  by_cases xy:x=y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩:=mem_biUnion.mp (zc hx)
  obtain ⟨c,hc,yc⟩:=mem_biUnion.mp (zc hy)
  change x∈b at xb
  change y∈c at yc
  have uniq (t) (ht:t∈C):(r∩t).card≤1 :=
    (d.2.1 r (rd hr)).overlap (e.2.1 t (ce ht))
      (fun eq=>disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc:c≠b:=by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let T:=R.erase r∪(C.erase b).erase c
  have bound:T.card≤6:=by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb]
    have h1:=card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2:=card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
    rw [card_erase_of_mem hb] at h2
    omega
  have lines (t) (ht:t∈T):IsLine A t:=by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mem_erase.mp a).2))
    · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2))
  obtain ⟨q,_,dq,eq⟩:=rect_product lines
  have az:Z⊆A:=by
    intro p hp
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp (zr hp)
    exact (d.2.1 t (rd ht)).sub pt
  have nz:valAt y q≠0:=by
    intro yy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · exact (mem_erase.mp a).1 (row_unique (fun i hi=>d.2.1 i (rd hi))
        (fun j hj=>e.2.1 j (ce hj)) (se.mono rd ce) zr zc size hy
        (mem_erase.mp a).2 hr yt yr)
    · rw [mul_comm] at size
      exact (mem_erase.mp a).1 (row_unique (fun i hi=>e.2.1 i (ce hi))
        (fun j hj=>d.2.1 j (rd hj)) (se.symm.mono ce rd) zc zr size hy
        (mem_erase.mp (mem_erase.mp a).2).2 hc yt yc)
  have zeros (p) (hp:p∈Z) (px:p≠x) (py:p≠y):valAt p q=0:=by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp (zr hp)
    by_cases ne:t≠r
    · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
    have eqtr:t=r:=not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩:=mem_biUnion.mp (zc hp)
    have nb:v≠b:=by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
        x (mem_inter.mpr ⟨xr,xb⟩))
    have nc:v≠c:=by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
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
open scoped Classical

theorem grid_forbid {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    {x:Point} (xd:x∈D.biUnion id) (xe:x∈E.biUnion id)
    {S:Finset (Finset Point)} (cov:IsCover A x S)
    (size:20≤((D.erase l).biUnion id∩E.biUnion id).card)
    (extra:∀p∈(D.erase l).biUnion id∩E.biUnion id,p∈l →
      p∈(S.erase l).biUnion id):l∉S:=by
  intro use
  let R:=D.erase l
  let Z:=R.biUnion id∩E.biUnion id
  have n:R.card=4:=by unfold R;rw [card_erase_of_mem ld,d.1]
  have rd:R⊆D:=erase_subset ..
  have cnt:R.card+E.card=9:=by rw [n,e.1]
  have union:D.biUnion id=l∪R.biUnion id:=by
    conv_lhs=>rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have xa:=d.sub xd
  have xl:x∉l:=by
    intro px
    have b:x∈S.biUnion id:=mem_biUnion.mpr ⟨l,use,px⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  have prod:R.card*E.card≤ Z.card:=by rw [n,e.1]; exact size
  rw [union] at xd
  have xr:x∈R.biUnion id:=(mem_union.mp xd).resolve_left xl
  have xz:x∈Z:=mem_inter.mpr ⟨xr,xe⟩
  have sx:RectSep Z x:=by
    obtain ⟨q,_,dq,eq⟩:=rect_product (A:=A) (F:=S.erase l)
      (fun t ht=>cov.2.1 _ (mem_erase.mp ht).2)
    rw [card_erase_of_mem use,cov.1] at dq
    have nz:valAt x q≠0:=by
      intro z
      obtain ⟨t,ht,tx⟩:=mem_biUnion.mp ((eq _ xa).mp z)
      have xx:x∈S.biUnion id:=mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,tx⟩
      rw [cov.2.2] at xx
      exact notMem_erase _ _ xx
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q)=1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have ta:=e.sub (mem_inter.mp ht).2
      have z:valAt t q=0:=by
        apply (eq _ ta).mpr
        by_cases onA:t∈l
        · exact extra t ht onA
        have tt:t∈S.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨neq,ta⟩
        obtain ⟨v,hv,tv⟩:=mem_biUnion.mp tt
        exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨by rintro rfl; exact onA tv,hv⟩,tv⟩
      change valAt t ((valAt x q)⁻¹ • q)=0
      rw [map_smul,z,smul_zero]
  have zr:Z⊆R.biUnion id:=inter_subset_left
  have ze:Z⊆E.biUnion id:=inter_subset_right
  have all:∀y∈Z,RectSep Z y:=by
    intro y hy
    obtain ⟨r,hr,rx⟩:=mem_biUnion.mp xr
    obtain ⟨t,ht,ty⟩:=mem_biUnion.mp (ze hy)
    obtain ⟨p,hp⟩:=rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩:=mem_inter.mp hp
    have pz:p∈Z:=mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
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
open scoped Classical

theorem carrier_size {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) {a:Finset Point} (ad:a∈D) :
    let B:=a∩E.biUnion id
    let Z:=(D.erase a).biUnion id∩E.biUnion id
    B.card≤5∧Z.card≤20∧24+(B∩Z).card≤ B.card+Z.card:=by
  intro B Z
  have hit (l) (hl:l∈D):(l∩E.biUnion id).card≤5:=by
    have cover:l∩E.biUnion id⊆E.biUnion (fun t=>l∩t):=by
      intro p hp
      obtain ⟨pl,pe⟩:=mem_inter.mp hp
      obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pe
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
    calc
      _≤_:=card_le_card cover
      _≤∑ t∈E,(l∩t).card:=card_biUnion_le
      _≤∑ _t∈E,1:=sum_le_sum fun t ht =>
        (d.2.1 l hl).overlap (e.2.1 t ht) (fun eq=>disjoint_left.mp se hl (eq.symm ▸ ht))
      _=5:=by simp [e.1]
  refine ⟨hit a ad,?_,?_⟩
  · have cov:Z⊆(D.erase a).biUnion (fun l=>l∩E.biUnion id):=by
      intro p hp
      obtain ⟨pd,pe⟩:=mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pd
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pe⟩⟩
    calc
      _≤_:=card_le_card cov
      _≤∑ l∈D.erase a,(l∩E.biUnion id).card:=card_biUnion_le
      _≤∑ _l∈D.erase a,5:=sum_le_sum fun l hl=>hit _ (mem_erase.mp hl).2
      _=20:=by rw [sum_const,smul_eq_mul,card_erase_of_mem ad,d.1]
  · have dd:D.biUnion id=a∪(D.erase a).biUnion id:=by
      conv_lhs=>rw [← insert_erase ad]
      rw [biUnion_insert]
      rfl
    have eq:B∪Z=D.biUnion id∩E.biUnion id:=by
      rw [dd,union_inter_distrib_right]
    have q:=card_union_add_card_inter (D.biUnion id) (E.biUnion id)
    have n:=card_le_card (union_subset d.sub e.sub)
    rw [← eq,d.2.2,e.2.2] at q
    rw [h.1] at n
    have:=card_union_add_card_inter B Z
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X:Finset Point} {D E S:Finset (Finset Point)} {l m:Finset Point} {x:Point}

theorem poly_full_row (gc:IsGC 7 X) (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (apart:Disjoint (X \ D.biUnion id) (X \ E.biUnion id))
    (ld:l∈D) (xd:x∈D.biUnion id) (xe:x∈E.biUnion id)
    (cov:IsCover X x S) (used:l∈S) :
    (l∩E.biUnion id).card=5∧(l∩(X \ E.biUnion id)).card+5=l.card:=by
  obtain ⟨small,z,all⟩:=carrier_size gc d e se ld
  have sz:(l∩E.biUnion id).card=5:=by
    by_contra bad
    refine grid_forbid gc d e se apart ld xd xe cov (by omega) ?_ used
    intro p hp pl
    have pos:=card_pos.mpr (show ((l∩E.biUnion id) ∩
        ((D.erase l).biUnion id∩E.biUnion id)).Nonempty from
        ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pl,(mem_inter.mp hp).2⟩,hp⟩⟩)
    omega
  refine ⟨sz,?_⟩
  have eq:l∩(X \ E.biUnion id)=l \ E.biUnion id:=by
    ext p
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun hp=>⟨hp.1,hp.2.2⟩,fun hp=>⟨hp.1,(d.2.1 _ ld).sub hp.1,hp.2⟩⟩
  rw [eq,← sz,card_sdiff_add_card_inter]
end OMA.S_g_gasca_maeztu_7
end


section
open Finset
open scoped Classical
namespace FourGrid
variable {α:Type} [DecidableEq α]

theorem bound_on_lines {C:Finset α} {D:Finset (Finset α)}
    (sub:C⊆D.biUnion id) (one:∀a∈D,(C∩a).card≤1) :
    C.card≤ D.card:=by
  have sb:C⊆D.biUnion (fun a=>C∩a):=by
    intro x hx
    obtain ⟨a,ha,xa⟩:=mem_biUnion.mp (sub hx)
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hx,xa⟩⟩
  calc
    _≤_:=card_le_card sb
    _≤∑ a∈D,(C∩a).card:=card_biUnion_le
    _≤∑ _a∈D,1:=sum_le_sum one
    _=D.card:=by simp

theorem forced {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    {K:Finset (Finset α)} (kd:K⊆D)
    (small:∀a∈K,(Z∩a).card≤1) :
    let P:=Z∩K.biUnion id
    P.card≤ K.card ∧
    ∀C:Finset α,(∀a∈D,(C∩a).card≤1) →
      (C∩Z).card+K.card≤5+(C∩P).card:=by
  intro P
  constructor
  · apply bound_on_lines (show P⊆K.biUnion id from inter_subset_right)
    intro a ha
    exact (card_le_card (inter_subset_inter_right (show P⊆Z from inter_subset_left))).trans
      (small a ha)
  intro C hc
  let B:=(C∩Z) \ (C∩P)
  have sub:B⊆(D \ K).biUnion id:=by
    intro x hx
    obtain ⟨xz,np⟩:=mem_sdiff.mp hx
    obtain ⟨xc,xz⟩:=mem_inter.mp xz
    obtain ⟨a,ha,xa⟩:=mem_biUnion.mp (cover xz)
    refine mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun ak=>np ?_⟩,xa⟩
    exact mem_inter.mpr ⟨xc,mem_inter.mpr ⟨xz,mem_biUnion.mpr ⟨a,ak,xa⟩⟩⟩
  have bd:=bound_on_lines sub (by
    intro a ha
    have bs:B⊆C:=sdiff_subset.trans inter_subset_left
    exact (card_le_card (inter_subset_inter_right bs)).trans (hc a (mem_sdiff.mp ha).1))
  have sz:B.card+(C∩P).card=(C∩Z).card :=
    card_sdiff_add_card_eq_card (inter_subset_inter_left (show P⊆Z from inter_subset_left))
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
    (C∩Z).card+(E∩Z).card+K.card≤11:=by
  let P:=Z∩K.biUnion id
  obtain ⟨p,h⟩:=forced size cover kd small
  have c:=h C hc
  have e:=h E he
  have u:((C∩P)∪(E∩P)).card≤ K.card :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans p
  have v:((C∩P)∩(E∩P)).card≤1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans one
  have:=card_union_add_card_inter (C∩P) (E∩P)
  change (C∩Z).card+K.card≤5+(C∩P).card at c
  change (E∩Z).card+K.card≤5+(E∩P).card at e
  omega

theorem charges {D A:Finset (Finset α)} (ad:A⊆D)
    (meet:∀a∈A,∃b∈D,b∉A∧¬ Disjoint a b) :
    (D.biUnion id).card+A.card≤∑ l∈D,l.card:=by
  let B:=D \ A
  let Y:=B.biUnion id
  have occ:∀a∈A,(a \ Y).card+1≤ a.card:=by
    intro a ha
    obtain ⟨b,hb,bn,ne⟩:=meet a ha
    obtain ⟨p,pa,pb⟩:=not_disjoint_iff.mp ne
    have py:p∈Y:=mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,bn⟩,pb⟩
    have pos:0<(a∩Y).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,py⟩⟩
    have:=card_sdiff_add_card_inter a Y
    omega
  have sub:D.biUnion id⊆Y∪A.biUnion (fun a=>a \ Y):=by
    intro p hp
    by_cases py:p∈Y
    · exact mem_union_left _ py
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp hp
    have aa:a∈A:=by
      by_contra no
      exact py (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,pa⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,aa,mem_sdiff.mpr ⟨pa,py⟩⟩)
  have size:(D.biUnion id).card≤(∑ l∈B,l.card)+∑ l∈A,(l \ Y).card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have sum:=sum_le_sum occ
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sum
  rw [← sum_sdiff ad]
  unfold B at size
  omega

theorem avoid_seven {X a b:Finset α} {S:Finset (Finset α)} {x:α}
    (sub:b⊆X) (seven:b.card=7) (s:S.card=7)
    (cov:S.biUnion id=X.erase x) (used:a∈S)
    (meet:∀l∈S,(b∩l).card≤1) (dj:Disjoint a b):x∈b:=by
  by_contra n
  have sb:b⊆(S.erase a).biUnion id:=by
    intro p pb
    have px:p∈S.biUnion id:=by
      rw [cov]
      exact mem_erase.mpr ⟨by rintro rfl; exact n pb,sub pb⟩
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp px
    refine mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨?_,hl⟩,pl⟩
    rintro rfl
    exact disjoint_left.mp dj pl pb
  have u:=bound_on_lines sb (fun l hl=>meet l (mem_erase.mp hl).2)
  rw [seven,card_erase_of_mem used,s] at u
  omega

theorem six_alone {D S:Finset (Finset α)}
    (cap:∀l∈D,l.card≤7)
    (thin:(S∩D).card≤2∧((S∩D).card=2→((S∩D).biUnion id).card=14))
    {a:Finset α} (ad:a∈D) (used:a∈S) (six:a.card=6) :
    ∀b∈D,b≠a→b∉S:=by
  intro b bd ba bs
  have sub:({b,a}:Finset (Finset α))⊆S∩D:=by
    exact insert_subset (mem_inter.mpr ⟨bs,bd⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨used,ad⟩))
  have eq:=eq_of_subset_of_card_le sub ((show (S∩D).card≤2 from thin.1).trans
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
    (2≤ U.card→K.card≤ price):=by
  have charge (A:Finset (Finset α)) (ad:A⊆D)
      (meet:∀a∈A,∃b∈D,b∉A∧¬ Disjoint a b):A.card≤ price:=by
    have h:=charges ad meet
    omega
  have many (h:2≤ U.card) (b:Finset α) (hb:b∈K):∃a∈U,¬ Disjoint a b:=by
    by_contra! all
    have e:=distinct b hb
    rw [filter_true_of_mem all] at e
    omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    let A:=U.filter fun a=>¬ Disjoint a b
    have t:A.card≤ price:=by
      apply charge _ ((filter_subset _ _).trans ud)
      intro a ha
      exact ⟨b,kd hb,fun h=>disjoint_left.mp uk (mem_filter.mp h).1 hb,(mem_filter.mp ha).2⟩
    have h:=distinct b hb
    have e:=card_filter_add_card_filter_not (s:=U) (fun a=>Disjoint a b)
    unfold A at t
    omega
  · rintro ⟨a,ha⟩
    obtain ⟨x,_,hx⟩:=choice a ha
    have na:a∉K:=disjoint_left.mp uk ha
    by_cases has:∃t∈K,x∈t
    · obtain ⟨t,ht,xt⟩:=has
      have e:(K.erase t).card≤ price:=by
        apply charge _ ((erase_subset ..).trans kd)
        intro b hb
        obtain ⟨_,bk⟩:=mem_erase.mp hb
        by_cases ab:Disjoint a b
        · exact ⟨t,kd ht,notMem_erase _ _,fun dj=>disjoint_left.mp dj (hx b bk ab) xt⟩
        exact ⟨a,ud ha,fun e=>na (mem_erase.mp e).2,fun dj=>ab dj.symm⟩
      rw [card_erase_of_mem ht] at e
      omega
    · have e:K.card≤ price:=by
        apply charge K kd
        intro b hb
        exact ⟨a,ud ha,na,fun dj=>has ⟨b,hb,hx b hb dj.symm⟩⟩
      omega
  · intro h
    apply charge K kd
    intro b hb
    obtain ⟨a,ha,ab⟩:=many h b hb
    exact ⟨a,ud ha,disjoint_left.mp uk ha,fun dj=>ab dj.symm⟩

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
    (3≤ K.card→U.card=0):=by
  intro U K
  have uk:Disjoint U K:=by
    refine disjoint_left.mpr fun a u k=>?_
    have six:=(mem_filter.mp u).2.1
    have seven:=(mem_filter.mp k).2
    omega
  have disj (a) (au:a∈U) (x) (xz:x∈Z) (used:a∈S x)
      (b) (bk:b∈K) (dj:Disjoint a b):x∈b:=by
    obtain ⟨bd,seven⟩:=mem_filter.mp bk
    obtain ⟨ad,six,_⟩:=mem_filter.mp au
    have ba:b≠a:=by rintro rfl; omega
    have n:=six_alone cap (thin x xz) ad used six b bd ba
    exact avoid_seven (sub b bd) seven (cov x xz).1 (cov x xz).2 used
      (fun l hl=>meet x xz b bd l hl (fun e=>n (e.symm ▸ hl))) dj
  have choose (a) (au:a∈U):∃x∈Z,∀b∈K,Disjoint a b→x∈b:=by
    obtain ⟨x,hx,u⟩:=(mem_filter.mp au).2.2
    exact ⟨x,hx,disj a au x hx u⟩
  have distinct (b) (bk:b∈K):(U.filter fun a=>Disjoint a b).card≤1:=by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨au,ab⟩:=mem_filter.mp ha
    obtain ⟨cu,cb⟩:=mem_filter.mp hc
    obtain ⟨ad,six,x,hx,u⟩:=mem_filter.mp au
    obtain ⟨cd,_,y,hy,v⟩:=mem_filter.mp cu
    have xy:=card_le_one.mp (small b (mem_filter.mp bk).1 (mem_filter.mp bk).2)
      x (mem_inter.mpr ⟨hx,disj a au x hx u b bk ab⟩)
      y (mem_inter.mpr ⟨hy,disj c cu y hy v b bk cb⟩)
    subst y
    by_contra ne
    exact six_alone cap (thin x hx) ad u six c cd (Ne.symm ne) v
  obtain ⟨h₁,h₂,h₃⟩:=six_cost (U:=U) (K:=K) (filter_subset _ _) (filter_subset _ _) uk choose distinct price total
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
    (Z.filter fun x=>a∈S x).card≤2:=by
  intro J
  have ne:a≠b:=by
    rintro rfl
    have:=disjoint_self.mp ab
    simp [this] at sa
  have cj:J.card≤1:=by
    apply unique _ (insert_subset ad (singleton_subset_iff.mpr bd)) (by simp [ne])
    rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,card_union_of_disjoint ab,sa,sb]
  have incl:(Z.filter fun x=>a∈S x)⊆J∪(Z∩b):=by
    intro x hx
    obtain ⟨xz,u⟩:=mem_filter.mp hx
    by_cases v:b∈S x
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨zx xz,
        insert_subset u (singleton_subset_iff.mpr v)⟩,zd xz⟩)
    have xb:=avoid_seven (sub b bd) sb (cov x xz).1 (cov x xz).2 u
      (fun l hl=>meet x xz b bd l hl (fun e=>v (e.symm ▸ hl))) ab
    exact mem_union_right _ (mem_inter.mpr ⟨xz,xb⟩)
  exact ⟨cj,incl,(card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add cj (small b bd sb)))⟩

theorem isolated {D:Finset (Finset α)}
    (total:(∑ l∈D,l.card)≤(D.biUnion id).card+1)
    {a b c:Finset α} (ad:a∈D) (bd:b∈D) (cd:c∈D)
    (ab:a≠b) (ac:a≠c) (bc:b≠c) (hit:¬ Disjoint a b) :
    Disjoint a c:=by
  by_contra bad
  have s:({b,c}:Finset (Finset α))⊆D:=insert_subset bd (singleton_subset_iff.mpr cd)
  have n:a∉({b,c}:Finset (Finset α)):=by simp [ab,ac]
  have h:=charges s (by
    intro t ht
    refine ⟨a,ad,n,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact fun dj=>hit dj.symm
    · exact fun dj=>bad dj.symm)
  rw [card_insert_of_notMem (by simp [bc]),card_singleton] at h
  omega
end FourGrid
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {R W:Finset (Finset Point)}

theorem poly_ten (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀y∈A,IsCover A y (S y))
    (three:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (pair:W.card=2):(A.filter fun x=>W⊆S x).card≤10:=by
  by_contra! big
  obtain ⟨E,sub,sz,m,_⟩:=fixed_union h cov (W:=W) (by omega)
    (card_pos.mp (by omega)) (by rw [pair]; norm_num [tri]; omega)
  have lo:=card_le_card sub
  have total:=m.2
  by_cases eq:E.card=2
  · rw [eq] at total
    have le:=calc
      (E.biUnion id).card≤∑ t∈E,t.card:=card_biUnion_le
      _≤∑ _t∈E,7:=sum_le_sum fun t ht=>(m.1 t ht).le cap
      _=14:=by rw [sum_const,smul_eq_mul,eq]
    change _+21=36 at total
    omega
  have cW:E.card=3:=by omega
  obtain ⟨a,b,c,_,_,_,rfl⟩:=card_eq_three.mp cW
  have la:=m.1 a (by simp)
  have lb:=m.1 b (by simp)
  have lc:=m.1 c (by simp)
  have ca:=la.le cap
  have cb:=lb.le cap
  have cc:=lc.le cap
  rw [cW] at total
  have exactSize:(a∪(b∪c)).card+15=36:=by
    simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
  have x:=card_union_add_card_inter a (b∪c)
  have y:=card_union_add_card_inter b c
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
    ((A.filter fun x=>W⊆S x)∩R.biUnion id).card≤1:=by
  let U:=A.filter fun x=>W⊆S x
  let D:=A \ (W.biUnion id∪U)
  let F:=R \ W
  have mu:A \ R.biUnion id⊆U :=
    fun p hp=>mem_filter.mpr ⟨(mem_sdiff.mp hp).1,inside.trans (force p hp)⟩
  have low:=card_le_card mu
  have non:U.Nonempty:=card_pos.mp (by omega)
  have high:U.card≤10:=poly_ten h cap cov three pair
  obtain ⟨_,dep,_,size⟩:=common_rest h cov (W:=W) (d:=5) (by omega) non
  change (W.biUnion id).card+U.card+D.card=36 at size
  have f:F.card=3:=by unfold F; rw [card_sdiff_of_subset inside,count,pair]
  have dr:D⊆F.biUnion id:=by
    intro p hp
    obtain ⟨pa,pn⟩:=mem_sdiff.mp hp
    have pr:p∈R.biUnion id:=by
      by_contra no
      exact pn (mem_union_right _ (mu (mem_sdiff.mpr ⟨pa,no⟩)))
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tw =>
      pn (mem_union_left _ (mem_biUnion.mpr ⟨t,tw,pt⟩))⟩,pt⟩
  have big (t) (ht:t∈F):5≤(D \ (F.erase t).biUnion id).card:=by
    obtain ⟨tr,tw⟩:=mem_sdiff.mp ht
    have pnon:(D \ (F.erase t).biUnion id).Nonempty:=by
      by_contra no
      have psub:t \ (R.erase t).biUnion id⊆U \ (A \ R.biUnion id):=by
        intro p hp
        obtain ⟨pt,other⟩:=mem_sdiff.mp hp
        refine mem_sdiff.mpr ⟨?_,fun q=>(mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨t,tr,pt⟩)⟩
        by_contra pu
        apply no
        refine ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(lines _ tr).sub pt,?_⟩,?_⟩⟩
        · intro q
          obtain ⟨v,hv,pv⟩:=mem_biUnion.mp ((mem_union.mp q).resolve_right pu)
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨fun eq=>tw (eq ▸ hv),inside hv⟩,pv⟩)
        · intro q
          obtain ⟨v,hv,pv⟩:=mem_biUnion.mp q
          obtain ⟨ne,vf⟩:=mem_erase.mp hv
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,(mem_sdiff.mp vf).1⟩,pv⟩)
      have v:=(priv _ tr).trans (card_le_card psub)
      rw [card_sdiff_of_subset mu,miss] at v
      omega
    have sz:(F.erase t).card=2:=by rw [card_erase_of_mem ht,f]
    have v:=private_count (A:=A) (D:=D) sdiff_subset dep (G:=F.erase t)
      (fun v hv=>lines _ (mem_sdiff.mp (mem_erase.mp hv).2).1) (by omega) pnon
    omega
  have v:=(private_sum dr big).1
  have rest:U \ R.biUnion id=A \ R.biUnion id:=by
    apply Subset.antisymm
    · exact sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
    · exact fun p hp=>mem_sdiff.mpr ⟨mu hp,(mem_sdiff.mp hp).2⟩
  have cc:=card_sdiff_add_card_inter U (R.biUnion id)
  rw [rest,miss] at cc
  change (U∩R.biUnion id).card≤1
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)}
    {D:Finset (Finset Point)}

theorem grid_short (gc:IsGC 7 X) (cap:Capped X 7)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card=5∨l.card=6) :
    (users X S l).card≤ l.card+1:=by
  by_contra! big
  obtain ⟨W,lw,m,sz,_,u⟩:=short_caps gc cov hl (by omega) (by
    unfold BinaryGrowth.Excess
    omega)
  have count:=m.2
  by_cases k:W.card=3
  · have all:=calc
      (W.biUnion id).card≤∑ t∈W,t.card:=card_biUnion_le
      _=l.card+∑ t∈W.erase l,t.card:=(add_sum_erase W (fun t=>t.card) lw).symm
      _≤ l.card+∑ _t∈W.erase l,7:=Nat.add_le_add_left
        (sum_le_sum fun t ht=>(m.1 t (mem_erase.mp ht).2).le cap) _
      _=l.card+14:=by rw [sum_const,smul_eq_mul,card_erase_of_mem lw,k]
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
    (users X S l).card≤11:=by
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
    have exactSize:(a∪(b∪c)).card+15=36:=by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:=card_union_add_card_inter a (b∪c)
    have y:=card_union_add_card_inter b c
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
    (l.card=5→f=0)∧(l.card=6→f≤1)∧(l.card=7→f≤5):=by
  intro f
  have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l:=by
    refine union_subset ?_ ?_
    · exact fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩
    · exact fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have n:=card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr
    (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
  change 6+f≤(users X S l).card at n
  by_cases seven:l.card=7
  · have:=grid_seven gc cap flat cov hl seven
    omega
  have lim:=hl.le cap
  have:=grid_short gc cap low cov hl (by omega)
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end


section
namespace FourGrid
open Finset
open scoped Classical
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
    (meet:∀a∈D,(c∩a).card≤1) (five:(c∩Z).card=5):False:=by
  obtain ⟨a,ad,b,bd,ne,sa,sb,p,pz,pa,pb⟩:=double
  let J:Finset (Finset α):={a,b}
  have jd:J⊆D:=insert_subset ad (singleton_subset_iff.mpr bd)
  have two:J.card=2:=by simp [J,ne]
  have sm (l) (hl:l∈J):(Z∩l).card≤1:=by
    rcases mem_insert.mp hl with rfl|h
    · exact small _ ad sa
    obtain rfl:=mem_singleton.mp h
    exact small _ bd sb
  have one:Z∩J.biUnion id⊆({p}:Finset α):=by
    intro x hx
    obtain ⟨xz,xj⟩:=mem_inter.mp hx
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp xj
    have pl:p∈l:=by
      rcases mem_insert.mp hl with rfl|h
      · exact pa
      exact (mem_singleton.mp h).symm ▸ pb
    exact mem_singleton.mpr (card_le_one.mp (sm l hl) x (mem_inter.mpr ⟨xz,xl⟩)
      p (mem_inter.mpr ⟨pz,pl⟩))
  have lo:=(forced size cover jd sm).2 c meet
  have hi:=card_le_card (show c∩(Z∩J.biUnion id)⊆{p} from inter_subset_right.trans one)
  rw [card_singleton] at hi
  omega

theorem fork_charge {D E:Finset (Finset α)} {Z:Finset α}
    (zd:Z⊆D.biUnion id) (hd:Fork Z E) :
    1≤∑ x∈D.biUnion id,((E.filter fun l=>x∈l).card - 1):=by
  obtain ⟨a,ae,b,be,ne,_,_,p,pz,pa,pb⟩:=hd
  have two:1<(E.filter fun l=>p∈l).card:=one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ae,pa⟩,b,mem_filter.mpr ⟨be,pb⟩,ne⟩
  exact le_trans (show 1≤(E.filter fun l=>p∈l).card - 1 by omega)
    (single_le_sum (f:=fun x=>(E.filter fun l=>x∈l).card - 1)
      (fun _ _=>Nat.zero_le _) (zd pz))

theorem no_sevens {D U:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (full:(D.biUnion id).card=30)
    (cover:Z⊆D.biUnion id) (zs:Z.card=12)
    (cap:∀l∈D,l.card≤6)
    (ud:U⊆D) (active:∀l∈U,(l∩Z).card=3) :
    U.card≤4 ∧
    (∀c:Finset α,(∀a∈D,(c∩a).card≤1)→(c∩Z).card=5→U.card≤3):=by
  have tot:(∑ l∈D,l.card)≤30:=by
    have s:=sum_le_sum cap
    rw [sum_const,smul_eq_mul,size] at s
    exact s
  have dis:(D:Set (Finset α)).PairwiseDisjoint id:=by
    intro a ha b hb ne
    by_contra n
    have h:=charges (singleton_subset_iff.mpr ha) (by
      intro t ht
      obtain rfl:=mem_singleton.mp ht
      exact ⟨b,hb,by simp [Ne.symm ne],n⟩)
    rw [card_singleton] at h
    omega
  have sum:(∑ l∈D,(l∩Z).card)=12:=by
    have eq:D.biUnion (fun l=>l∩Z)=Z:=by
      ext x
      constructor
      · intro hx
        obtain ⟨l,_,h⟩:=mem_biUnion.mp hx
        exact (mem_inter.mp h).2
      intro hx
      obtain ⟨l,hl,xl⟩:=mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨xl,hx⟩⟩
    rw [← card_biUnion (show (D:Set (Finset α)).PairwiseDisjoint
      (fun l=>l∩Z) from fun a ha b hb ne =>
        (dis ha hb ne).mono inter_subset_left inter_subset_left),eq,zs]
  have val:(∑ l∈U,(l∩Z).card)=U.card*3:=by
    rw [sum_congr rfl active,sum_const,smul_eq_mul]
  have le:=sum_le_sum_of_subset (f:=fun l=>(l∩Z).card) ud
  refine ⟨by omega,?_⟩
  intro c meet five
  have single (a) (ha:a∈D):1≤(a∩Z).card:=by
    by_contra! bad
    have alt:c∩Z⊆(D.erase a).biUnion id:=by
      intro p hp
      obtain ⟨_,pz⟩:=mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:=mem_biUnion.mp (cover pz)
      have n:l≠a:=by
        rintro rfl
        have pos:0<(l∩Z).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pz⟩⟩
        omega
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨n,hl⟩,pl⟩
    have w:=bound_on_lines alt (by
      intro l hl
      exact (card_le_card (inter_subset_inter_right (show c∩Z⊆c from inter_subset_left))).trans
        (meet _ (mem_erase.mp hl).2))
    rw [card_erase_of_mem ha,size,five] at w
    omega
  have rem:=sum_le_sum (s:=D \ U) (fun l hl=>single l (mem_sdiff.mp hl).1)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset ud,size] at rem
  rw [← sum_sdiff ud,val] at sum
  omega
end FourGrid
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical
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
      4*k+(if FullRow Z D then 1 else 0)+30:=by
  intro k f t k2
  let e:=(∑ l∈D,l.card) - 30
  have ds:D.biUnion id⊆X:=by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card=6:=by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id):=by
    obtain ⟨s,sl,sc⟩:=cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl=>(lines l hl).le cap)
      (fun W wd=>low W (fun l hl=>lines l (wd hl)))
      (fun a ha b hb c hc=>flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu=>(lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):=thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card=7):(Z∩l).card≤1:=by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):=And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x) :=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):=(lines l hl).sub
  have qsmall:(if FullRow Z D then 1 else 0)≤1:=by split_ifs <;> omega
  have ne:e≤1:=by unfold e; omega
  have total:(∑ l∈D,l.card)≤(D.biUnion id).card+e:=by
    rw [full]; unfold e; omega
  let U:=D.filter fun a=>a.card=6∧∃x∈Z,a∈S x
  let K:=D.filter fun b=>b.card=7
  have cost:(1≤ k→U.card≤1+e)∧(2≤ k→U.card≤ e) ∧
      (3≤ k→U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5→f l=0)∧(l.card=6→f l≤1) ∧
      (l.card=7→f l≤5) :=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K⊆D:=filter_subset _ _
  have ud:U⊆D:=filter_subset _ _
  have kc:K.card=k:=rfl
  have short (l) (hl:l∈D) :
      f l≤(if l∈U then 1 else 0)+(if l∈K then f l else 0):=by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:=(lines l hl).le cap
    have n:=min l hl
    have six:l.card≠7:=fun eq=>seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five:l.card=5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card=6:=by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses:t≤ U.card+∑ l∈K,f l:=by
    have s:=sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l)≤ k*5:=by
    have s:=sum_le_sum (s:=K) (g:=fun _=>5)
      (fun l hl=>(fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6+f l≤(users X S l).card:=by
    have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l :=
      union_subset (fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n:=card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have row (l) (ld:l∈D) (seven:l.card=7) (many:4≤ f l) :
      ∃b∈D,b.card=5∧f l≤(b∩Z).card:=by
    have ll:=usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩:=pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x=>l∈S x)⊆b∩Z:=by
      intro x hx
      obtain ⟨xz,u⟩:=mem_filter.mp hx
      have xu:x∈users X S l:=mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:=mem_biUnion.mp (zd xz)
      have same:c=b:=by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    have sz:f l≤(b∩Z).card:=card_le_card incl
    have bd:=(mem_erase.mp hb).2
    have lo:=min b bd
    have no:b.card≠6:=fun h=>(show ¬ 4≤3 by decide)
      (many.trans (sz.trans (sixZ b bd h)))
    exact ⟨b,bd,by omega,sz⟩
  have top (l) (ld:l∈D) (seven:l.card=7) :
      f l≤4+(if FullRow Z D then 1 else 0):=by
    have hi:=(fs l ld).2.2 seven
    by_cases h:FullRow Z D
    · rw [if_pos h]; exact hi
    rw [if_neg h]
    by_contra! big
    obtain ⟨b,bd,five,n⟩:=row l ld seven (by omega)
    have:=card_le_card (show b∩Z⊆b from inter_subset_left)
    exact h ⟨b,bd,by omega⟩
  by_cases zero:k=0
  · have upper (a) (ad:a∈D):a.card≤6:=by
      have hi:=(lines a ad).le cap
      by_contra! n
      have pos:0<K.card:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
      omega
    have sm:=sum_le_sum upper
    rw [sum_const,smul_eq_mul,size] at sm
    have z:(∑ l∈D.filter (fun l=>l.card=7),f l)≤0:=by
      change (∑ l∈K,f l)≤0
      omega
    have use (l) (hl:l∈U):(l∩Z).card=3:=by
      obtain ⟨ld,six,x,xz,u⟩:=mem_filter.mp hl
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
    obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
    have fa:=top a ad sa
    have u:=cost.1 one.ge
    have ka:(∑ l∈D.filter (fun l=>l.card=7),f l)=f a:=by
      change (∑ l∈K,f l)=_
      rw [eq,sum_singleton]
    rw [ka]
    rw [eq,sum_singleton] at totalUses
    by_cases many:4≤ f a
    · obtain ⟨b,bd,five,_⟩:=row a ad sa many
      have ba:b≠a:=by rintro rfl; omega
      have be:=mem_erase.mpr ⟨ba,bd⟩
      have rest (l) (hl:l∈(D.erase a).erase b):l.card≤6:=by
        obtain ⟨la,ld⟩:=mem_erase.mp (mem_erase.mp hl).2
        have c:=(lines l ld).le cap
        by_contra! high
        have lk:l∈K:=mem_filter.mpr ⟨ld,by omega⟩
        rw [eq] at lk
        exact la (mem_singleton.mp lk)
      have sz:=sum_le_sum rest
      rw [sum_const,smul_eq_mul,card_erase_of_mem be,card_erase_of_mem ad,size] at sz
      have p:=add_sum_erase D (fun l=>l.card) ad
      have q:=add_sum_erase (D.erase a) (fun l=>l.card) be
      unfold e at *
      omega
    omega
  have two:k=2:=by omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:=mem_filter.mp (show b∈K by rw [eq];simp)
  have aa:=usersLower a ad
  have bb:=usersLower b bd
  have fa:=top a ad sa
  have fb:=top b bd sb'
  have oneSmall:f a≤3∨f b≤3:=by
    by_contra! n
    exact ab (pencil_unique gc cap cov low flat lines size miss force per bd sb' ad sa
      thinAll (by omega) (by omega))
  have u:=cost.2.1 two.ge
  have kab:(∑ l∈D.filter (fun l=>l.card=7),f l)=f a+f b:=by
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
  have fork:U.Nonempty→Fork Z D:=by
    rintro ⟨l,hl⟩
    obtain ⟨ld,six,x,xz,used⟩:=mem_filter.mp hl
    have al:a≠l:=by rintro rfl; omega
    have bl:b≠l:=by rintro rfl; omega
    have sub:=six_alone (fun l hl=>(lines l hl).le cap) (thin x xz) ld used six
    have upper:(∑ l∈D,l.card)≤(D.biUnion id).card+1:=by omega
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
open Finset
open scoped Classical
namespace FourGrid

theorem card_indicator {α:Type} [DecidableEq α] {G A:Finset α} (sub:A⊆G) :
    (∑ i∈G,if i∈A then 1 else 0)=A.card:=by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one]

theorem global_budget {α:Type} [DecidableEq α] {G C R:Finset α} {k t:α→ℕ}
    (g:G.card=4) (few:(∑ D∈G,k D)≤5)
    (upper:∀D∈G,k D≤2) (cs:C⊆G) (rs:R⊆G) (rc:R.card≤1)
    (r2:∀D∈R,k D=2)
    (no:∀D∈R,∀E∈C,D=E)
    (one:∀D∈G,k D=2→(C.erase D).card≤1)
    (weight:∀D∈G,t D+(if C.Nonempty∧k D=0 then 1 else 0) ≤
      4+k D+(if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0)+(if D∈R then 1 else 0)) :
    (∑ D∈G,t D)≤24:=by
  let B:=G.filter fun D=>k D=2
  let A:=G.filter fun D=>C.Nonempty∧k D=0
  have f:=sum_le_sum weight
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    card_indicator cs,card_indicator rs,sum_const,smul_eq_mul,g,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D∈G,t D)+A.card≤4*4+(∑ D∈G,k D)+B.card+C.card+R.card at f
  have two:2*B.card≤∑ D∈G,k D:=by
    have lo:(∑ _D∈B,2)≤∑ D∈B,k D :=
      sum_le_sum fun _ hd=>(mem_filter.mp hd).2.ge
    rw [sum_const,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filter_subset _ _))
  by_cases has:B.Nonempty
  · obtain ⟨d,hd⟩:=has
    have bound:C.card+R.card≤2:=by
      by_cases r:R.Nonempty
      · obtain ⟨x,hx⟩:=r
        have c:C.card≤1:=card_le_one.mpr (fun e he j hj =>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z:=not_nonempty_iff_eq_empty.mp r
      have e:=one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
      have:=card_le_card (show C⊆insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hy⟩)))
      have:=card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz:C.Nonempty
    · have step (D) (_:D∈G) :
          1+(if k D=2 then 1 else 0)≤ k D+(if C.Nonempty∧k D=0 then 1 else 0):=by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more:=sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4+B.card≤(∑ D∈G,k D)+A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z:=not_nonempty_iff_eq_empty.mp has
  have r:R=∅:=eq_empty_of_forall_notMem fun D hd =>
    has ⟨D,mem_filter.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small:(∑ D∈G,k D)≤ G.card:=by
    have le (D) (hd:D∈G):k D≤1:=by
      have low:k D≠2:=fun e=>has ⟨D,mem_filter.mpr ⟨hd,e⟩⟩
      have:=upper D hd
      omega
    simpa using sum_le_sum le
  have:=card_le_card cs
  omega
end FourGrid
end


section
open Finset
open scoped Classical
namespace FourGrid

theorem at_most_three {α:Type} [DecidableEq α] {Z:Finset α}
    (zs:Z.card=12) {C:Finset (Finset (Finset α))} (four:C.card≤4)
    (own:∀D∈C,FullRow Z D)
    (meet:∀D∈C,∀E∈C,D≠E→∀a∈D,∀b∈E,(a∩b).card≤1) :
    C.card≤3:=by
  by_contra! bad
  obtain ⟨D,d⟩:=card_pos.mp (show 0<C.card by omega)
  have sz:(C.erase D).card=3:=by rw [card_erase_of_mem d];omega
  obtain ⟨A,B,E,ab,ae,be,eq⟩:=card_eq_three.mp sz
  obtain ⟨ad,ac⟩:=mem_erase.mp (show A∈C.erase D by rw [eq];simp)
  obtain ⟨bd,bc⟩:=mem_erase.mp (show B∈C.erase D by rw [eq];simp)
  obtain ⟨ed,ec⟩:=mem_erase.mp (show E∈C.erase D by rw [eq];simp)
  have pick (R) (hr:R∈C):∃s:Finset α,s⊆Z∧s.card=5∧∃l∈R,s⊆l:=by
    obtain ⟨l,hl,h⟩:=own R hr
    exact ⟨l∩Z,inter_subset_right,h,l,hl,inter_subset_left⟩
  choose! c hc using pick
  have single (R) (hr:R∈C) (S) (hs:S∈C) (ne:R≠S):(c R∩c S).card≤1:=by
    obtain ⟨l,hl,a⟩:=(hc R hr).2.2
    obtain ⟨m,hm,b⟩:=(hc S hs).2.2
    exact (card_le_card (inter_subset_inter a b)).trans (meet R hr S hs ne l hl m hm)
  have top:=card_le_card (union_subset (hc D d).1
    (union_subset (hc E ec).1 (union_subset (hc A ac).1 (hc B bc).1)))
  have two:(c E∩(c A∪c B)).card≤2:=by
    rw [inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (single E ec A ac ae.symm) (single E ec B bc be.symm))
  have three:(c D∩(c E∪(c A∪c B))).card≤3:=by
    rw [inter_union_distrib_left,inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (single D d E ec ed.symm) ((card_union_le ..).trans
      (Nat.add_le_add (single D d A ac ad.symm) (single D d B bc bd.symm))))
  have sa:=(hc A ac).2.1
  have sb:=(hc B bc).2.1
  have se:=(hc E ec).2.1
  have sd:=(hc D d).2.1
  have:=single A ac B bc ab
  have:=card_union_add_card_inter (c A) (c B)
  have:=card_union_add_card_inter (c E) (c A∪c B)
  have:=card_union_add_card_inter (c D) (c E∪(c A∪c B))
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
    ((∑ D∈G,k D)=1→(∑ D∈G,t D)≤17):=by
  let B:=G.filter fun D=>k D=2
  let A:=G.filter fun D=>C.Nonempty∧k D=0
  have f:=sum_le_sum weight
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    card_indicator cs,card_indicator rs,sum_const,smul_eq_mul,g,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D∈G,t D)+A.card≤4*4+(∑ D∈G,k D)+B.card+C.card+R.card at f
  have two:2*B.card≤∑ D∈G,k D:=by
    have lo:(∑ _D∈B,2)≤∑ D∈B,k D :=
      sum_le_sum fun _ hd=>(mem_filter.mp hd).2.ge
    rw [sum_const,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filter_subset _ _))
  have two_plus (h:B.Nonempty):2≤∑ D∈G,k D:=by
    have pos:=card_pos.mpr h
    omega
  by_cases has:B.Nonempty
  · have large:=two_plus has
    obtain ⟨d,hd⟩:=has
    have bound:C.card+R.card≤2:=by
      by_cases r:R.Nonempty
      · obtain ⟨x,hx⟩:=r
        have c:C.card≤1:=card_le_one.mpr (fun e he j hj =>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z:=not_nonempty_iff_eq_empty.mp r
      have e:=one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
      have:=card_le_card (show C⊆insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hy⟩)))
      have:=card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz:C.Nonempty
    · have step (D) (_:D∈G) :
          1+(if k D=2 then 1 else 0)≤ k D+(if C.Nonempty∧k D=0 then 1 else 0):=by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more:=sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4+B.card≤(∑ D∈G,k D)+A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z:=not_nonempty_iff_eq_empty.mp has
  have r:R=∅:=eq_empty_of_forall_notMem fun D hd =>
    has ⟨D,mem_filter.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small:(∑ D∈G,k D)≤ G.card:=by
    have le (D) (hd:D∈G):k D≤1:=by
      have low:k D≠2:=fun e=>has ⟨D,mem_filter.mpr ⟨hd,e⟩⟩
      have:=upper D hd
      omega
    simpa using sum_le_sum le
  by_cases nz:C.Nonempty
  · have step (D) (_:D∈G):1≤ k D+(if C.Nonempty∧k D=0 then 1 else 0):=by
      simp only [nz,true_and]
      split_ifs <;> omega
    have more:=sum_le_sum step
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,sum_const,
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
open scoped Classical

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
    U+2*N≤5*L.card+240∧U+N≤4*L.card+123:=by
  intro Z F L T N U zs lim lm upper
  let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
  let k:=fun D:Finset (Finset Point)=>(D.filter fun l=>l.card=7).card
  let t:=fun D:Finset (Finset Point)=>∑ l∈D,f l
  let C:=G.filter (FullRow Z)
  let R:=G.filter (Fork Z)
  have zx:Z⊆X:=sdiff_subset
  have zd (D) (hd:D∈G):Z⊆D.biUnion id:=by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨D,hd,mem_sdiff.mpr ⟨zx hx,no⟩⟩)
  have small (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=7):(l∩Z).card≤1:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card+(G.filter fun R=>l∉R).card*2≤7 at b
    omega
  have capped:Capped X 7:=fun u hu=>cap _ ⟨u,hu,rfl⟩
  have sixZ (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=6):(l∩Z).card≤3:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card+(G.filter fun R=>l∉R).card*1≤6 at b
    omega
  have active (D) (hd:D∈G) (l) (hl:l∈D) (six:l.card=6)
      (x) (hx:x∈Z) (used:l∈S x):(l∩Z).card=3:=by
    have dense (Q) (hq:Q∈G):DenseFamily X Q :=
      ⟨(fam Q hq).2.1,(fam Q hq).1,(fam Q hq).2.2⟩
    let M:=fun Q:Finset (Finset Point)=>X \ Q.biUnion id
    have each (Q) (hq:Q∈G.erase D):(l∩M Q).card≤1:=by
      obtain ⟨ne,qg⟩:=mem_erase.mp hq
      have pay:=(poly_full_row gc (dense D hd) (dense Q qg)
        (sep D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (zd D hd hx) (zd Q qg hx) (cov x (zx hx)) used).2
      change (l∩M Q).card+5=l.card at pay
      omega
    have sub:l \ Z⊆(G.erase D).biUnion fun Q=>l∩M Q:=by
      intro y hy
      obtain ⟨yl,no⟩:=mem_sdiff.mp hy
      have mx:y∈G.biUnion M:=by
        by_contra n
        exact no (mem_sdiff.mpr ⟨((fam D hd).1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩:=mem_biUnion.mp mx
      have ne:Q≠D:=by
        rintro rfl
        exact (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨l,hl,yl⟩)
      exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,qg⟩,mem_inter.mpr ⟨yl,yq⟩⟩
    have h:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hd,g] at h
    have:=card_sdiff_add_card_inter l Z
    have:=sixZ D hd l hl six
    omega
  have dis:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have kl:(∑ D∈G,k D)=L.card:=by
    unfold L F
    rw [card_filter,sum_biUnion dis]
    exact sum_congr rfl fun D _=>card_filter ..
  have smallK (D) (hd:D∈G):k D≤2:=by
    have sub:D.filter (fun l=>l.card=7)⊆L∩D:=by
      intro l h
      obtain ⟨hl,s⟩:=mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hl⟩,s⟩,hl⟩
    exact (card_le_card sub).trans (upper D hd)
  have other (E) (he:E∈C) (D) (hd:D∈G) (ne:E≠D) :
      ∃c∈E,(∀a∈D,(c∩a).card≤1)∧(c∩Z).card=5:=by
    obtain ⟨eg,c,ce,five⟩:=mem_filter.mp he
    exact ⟨c,ce,fun a ad=>((fam E eg).1 c ce).overlap ((fam D hd).1 a ad)
      (fun e=>disjoint_left.mp (sep E eg D hd ne) ce (e.symm ▸ ad)),five⟩
  have no (D) (hd:D∈R) (E) (he:E∈C):D=E:=by
    by_contra ne
    obtain ⟨dg,fork⟩:=mem_filter.mp hd
    obtain ⟨c,_,meet,five⟩:=other E he D dg (Ne.symm ne)
    exact fork_forbids (fam D dg).2.1 (zd D dg)
      (fun a ha sa=>by rw [inter_comm];exact small D dg a ha sa) fork meet five
  have unique:R.card≤1:=by
    apply card_le_one.mpr
    intro D hd E he
    obtain ⟨dg,fd⟩:=mem_filter.mp hd
    obtain ⟨eg,fe⟩:=mem_filter.mp he
    by_contra ne
    have p:=pair D dg E eg ne
    have:=fork_charge (zd D dg) fe
    have:=fork_charge (zd E eg) fd
    omega
  have r2 (D) (hd:D∈R):k D=2:=by
    obtain ⟨dg,a,ad,b,bd,ab,sa,sb,_⟩:=mem_filter.mp hd
    have two:1<k D:=one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨ad,sa⟩,b,mem_filter.mpr ⟨bd,sb⟩,ab⟩
    have:=smallK D dg
    omega
  have one (D) (hd:D∈G) (two:k D=2):(C.erase D).card≤1:=by
    apply card_le_one.mpr
    intro E he Q hq
    obtain ⟨ed,ec⟩:=mem_erase.mp he
    obtain ⟨qd,qc⟩:=mem_erase.mp hq
    obtain ⟨a,ae,ma,sa⟩:=other E ec D hd ed
    obtain ⟨b,bq,mb,sb⟩:=other Q qc D hd qd
    have eg:=(mem_filter.mp ec).1
    have qg:=(mem_filter.mp qc).1
    by_contra ne
    have ab:=((fam E eg).1 a ae).overlap ((fam Q qg).1 b bq)
      (fun e=>disjoint_left.mp (sep E eg Q qg ne) ae (e.symm ▸ bq))
    have h:=FourGrid.pair (fam D hd).2.1 (zd D hd)
      (filter_subset (fun l:Finset Point=>l.card=7) D)
      (fun l hl=>by rw [inter_comm];exact small D hd l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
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
      u D+n D≤4*k D+(if D∈C then 1 else 0)+30:=by
    obtain ⟨lines,size,full⟩:=fam D hd
    have ext (yes:C.Nonempty) (zero:k D=0) :
        ∃c:Finset Point,(∀a∈D,(c∩a).card≤1)∧(c∩Z).card=5:=by
      obtain ⟨E,he⟩:=yes
      have ne:E≠D:=by
        rintro rfl
        obtain ⟨_,a,ad,five⟩:=mem_filter.mp he
        have cap6 (b) (bd:b∈E):b.card≤6:=by
          have:=cap b (lines b bd)
          by_contra! n
          have pos:0<k E:=card_pos.mpr ⟨b,mem_filter.mpr ⟨bd,by omega⟩⟩
          omega
        have siz:a.card=5:=by
          have hi:=cap6 a ad
          have lo:=card_le_card (show a∩Z⊆a from inter_subset_left)
          have no6:=sixZ E hd a ad
          omega
        have rest:=sum_le_sum (s:=E.erase a) (fun b hb=>cap6 b (mem_erase.mp hb).2)
        rw [sum_const,smul_eq_mul,card_erase_of_mem ad,size] at rest
        have w:=add_sum_erase E (fun b=>b.card) ad
        have le:(E.biUnion id).card≤∑ l∈E,l.card:=card_biUnion_le
        omega
      obtain ⟨c,_,m,n⟩:=other E he D hd ne
      exact ⟨c,m,n⟩
    have h:=grid_cost_plus gc capped flat low cov zx (zd D hd) lines size full
      (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      C.Nonempty ext (per D hd) (smallK D hd)
    simp only [C,R,mem_filter,hd,true_and] at h ⊢
    exact h
  have budget:=global_budget g (kl.le.trans lm) smallK
    (show C⊆G from filter_subset _ _) (show R⊆G from filter_subset _ _)
    unique r2 no one (fun D hd=>(weight D hd).1)
  have limit:C.card≤3:=by
    apply at_most_three zs ((card_le_card (show C⊆G from filter_subset _ _)).trans g.le)
      (fun _ h=>(mem_filter.mp h).2)
    intro D hd E he ne a ha b hb
    have dg:=(mem_filter.mp hd).1
    have eg:=(mem_filter.mp he).1
    exact ((fam D dg).1 a ha).overlap ((fam E eg).1 b hb)
      (fun h=>disjoint_left.mp (sep D dg E eg ne) ha (h.symm ▸ hb))
  have better:=global_refined g (kl.le.trans lm) smallK
    (show C⊆G from filter_subset _ _) limit (show R⊆G from filter_subset _ _)
    unique r2 no one (fun D hd=>(weight D hd).1)
  have eqU:(∑ D∈G,u D)=U:=by
    let seven:=fun D:Finset (Finset Point)=>D.filter (fun l=>l.card=7)
    have dsp:(G:Set (Finset (Finset Point))).PairwiseDisjoint seven:=by
      intro D hd E he ne
      exact (sep D hd E he ne).mono (filter_subset _ _) (filter_subset _ _)
    have cover:G.biUnion seven=L:=by
      ext l
      constructor
      · intro h
        obtain ⟨D,hd,hl⟩:=mem_biUnion.mp h
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,(mem_filter.mp hl).1⟩,(mem_filter.mp hl).2⟩
      intro h
      obtain ⟨inside,len⟩:=mem_filter.mp h
      obtain ⟨D,hd,hl⟩:=mem_biUnion.mp inside
      exact mem_biUnion.mpr ⟨D,hd,mem_filter.mpr ⟨hl,len⟩⟩
    change (∑ D∈G,∑ l∈seven D,f l)=_
    rw [← sum_biUnion dsp,cover]
    unfold f U
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _=>?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  have first:=sum_le_sum (fun D hd=>(weight D hd).2.1)
  have second:=sum_le_sum (fun D hd=>(weight D hd).2.2)
  have eqN:(∑ D∈G,n D)=N:=rfl
  rw [sum_add_distrib,eqU,← mul_sum,eqN,sum_add_distrib,← mul_sum,kl,sum_const,smul_eq_mul,g] at first
  rw [sum_add_distrib,eqU,eqN,sum_add_distrib,sum_add_distrib,← mul_sum,kl,
    card_indicator (show C⊆G from filter_subset _ _),sum_const,smul_eq_mul,g] at second
  have total:T+(∑ D∈G,t D)=84:=by
    have eq:(∑ D∈G,t D)=∑ x∈Z,(S x∩F).card:=by
      change (∑ D∈G,∑ l∈id D,f l)=_
      rw [← sum_biUnion dis]
      change (∑ l∈F,f l)=_
      unfold f
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _=>?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
    unfold T
    rw [eq,← sum_add_distrib]
    have val (x) (hx:x∈Z):(S x \ F).card+(S x∩F).card=7 :=
      (card_sdiff_add_card_inter ..).trans (cov x (zx hx)).1
    rw [sum_congr rfl val,sum_const,smul_eq_mul,zs]
  omega
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical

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
    (F∩R).card≤2∧((F∩R).card=2→((F∩R).biUnion id).card=14):=by
  let I:=F∩R
  have iR:I⊆R:=inter_subset_right
  have iF:I⊆F:=inter_subset_left
  have lt:I.card<5:=by
    rw [← count]
    refine card_lt_card ⟨iR,?_⟩
    intro hi
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp hx
    have:x∈F.biUnion id:=mem_biUnion.mpr ⟨l,iF (hi hl),xl⟩
    rw [cover.2.2] at this
    exact notMem_erase _ _ this
  have dis:Disjoint (F \ I) (R \ I):=by
    apply disjoint_left.mpr
    intro t ht hr
    exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp hr).1⟩)
  have cross:=pencil_cross_bound (fun t ht=>cover.2.1 t (mem_sdiff.mp ht).1)
    (fun t ht=>lines t (mem_sdiff.mp ht).1) dis
  rw [card_sdiff_of_subset iF,card_sdiff_of_subset iR,cover.1,count] at cross
  have inc:(R.biUnion id).erase x⊆I.biUnion id ∪
      ((F \ I).biUnion id∩(R \ I).biUnion id):=by
    intro p hp
    obtain ⟨ne,pr⟩:=mem_erase.mp hp
    by_cases pi:p∈I.biUnion id
    · exact mem_union_left _ pi
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pr
    have pf:p∈F.biUnion id:=by
      rw [cover.2.2]
      exact mem_erase.mpr ⟨ne,(lines l hl).sub pl⟩
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pf
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun z=>pi (mem_biUnion.mpr ⟨t,z,pt⟩)⟩,pt⟩,
       mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun z=>pi (mem_biUnion.mpr ⟨l,z,pl⟩)⟩,pl⟩⟩)
  have low:=(card_le_card inc).trans (card_union_le ..)
  rw [card_erase_of_mem hx,big] at low
  have il:∀t∈I,IsLine A t:=fun t ht=>lines t (iR ht)
  have max:=four I il (by omega)
  have upper:(I.biUnion id).card≤ I.card*7:=by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (s:=I) (f:=fun t=>t.card) (g:=fun _=>7)
      (fun t ht=>(il t ht).le cap))
  change I.card≤2∧(I.card=2→(I.biUnion id).card=14)
  have not3:I.card≠3:=by
    intro n
    have u:(I.biUnion id).card=21:=by rw [n] at cross upper; omega
    obtain ⟨a,b,c,ab,ac,bc,e⟩:=card_eq_three.mp n
    rw [e] at u il
    simp only [biUnion_insert,singleton_biUnion,id_eq] at u
    have la:=il a (by simp)
    have lb:=il b (by simp)
    have lc:=il c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have h1:=card_union_add_card_inter a (b∪c)
    have h2:=card_union_add_card_inter b c
    have split:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u1,u2⟩:=disjoint_union_right.mp split
    exact three a b c la lb lc (by omega) (by omega) (by omega) u1 u2
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have not4:I.card≠4:=by intro n; rw [n] at cross; omega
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
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A B D M Y K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_add_row {d k:ℕ} (line:IsLine A t) (sub:B⊆A)
    (off:Disjoint B t) (sep:∀x∈B,CanSep d B x)
    (on:Y⊆t) (few:Y.card≤ d+2) (n:Y.card=k) :
    (B∪Y).card=B.card+k∧∀x∈B∪Y,CanSep (d+1) (B∪Y) x:=by
  refine ⟨by rw [card_union_of_disjoint (off.mono_right on),n],?_⟩
  obtain ⟨v,_,rfl⟩:=line
  exact peel_sep (v:=v) (fun p hp h=>disjoint_left.mp off hp (mem_filter.mpr ⟨sub hp,h⟩))
    (fun p hp=>(mem_filter.mp (on hp)).2) sep few

theorem poly_miss_three (gc:IsGC 2 M) (ma:M⊆A) (tl:IsLine A t) (small:(M∩t).card≤3) :
    ∃B⊆M \ t,B.card=3∧∀p∈B,CanSep 1 B p:=by
  have cnt:M.card=6:=gc.1
  have n:=card_sdiff_add_card_inter M t
  obtain ⟨Y,sub,sz⟩:=exists_subset_card_eq (show 2≤(M \ t).card by omega)
  obtain ⟨y,z,ne,rfl⟩:=card_eq_two.mp sz
  let v:=join y z
  have pv:proper v:=join_proper ne
  have extra:∃x∈M \ t,¬through v x:=by
    by_contra! no
    obtain ⟨w,pw,rfl⟩:=tl
    apply mul_ne_zero (form_ne_zero pv) (form_ne_zero pw)
    apply vanishing_zero gc
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _))
    intro p hp
    rw [map_mul]
    by_cases on:through w p
    · rw [(form_through ..).mpr on,mul_zero]
    · have off:=no p (mem_sdiff.mpr ⟨hp,fun q=>on (mem_filter.mp q).2⟩)
      rw [(form_through ..).mpr off,zero_mul]
  obtain ⟨x,hx,off⟩:=extra
  let T:=lineSet A v
  have on:({y,z}:Finset Point)⊆T:=by
    intro p hp
    refine mem_filter.mpr ⟨ma (mem_sdiff.mp (sub hp)).1,?_⟩
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact join_left _ _
    · exact join_right _ _
  have one:∀p∈({x}:Finset Point),CanSep 0 {x} p:=by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact ⟨1,by simp,by simp,by simp⟩
  obtain ⟨st,sp⟩:=poly_add_row (t:=T) (B:={x}) ⟨v,pv,rfl⟩
    (singleton_subset_iff.mpr (ma (mem_sdiff.mp hx).1))
    (disjoint_singleton_left.mpr fun h=>off (mem_filter.mp h).2) one on sz.le sz
  exact ⟨_,union_subset (singleton_subset_iff.mpr hx) sub,by rw [st,card_singleton],sp⟩

theorem poly_rank_users (h:IsGC 7 A) (cov:∀y∈A,IsCover A y (S y))
    (ne:l≠t) (sub:Y⊆A \ (l∪t)) (sep:∀p∈Y,CanSep 5 Y p)
    (usersK:K⊆users A S l∩users A S t) (dis:Disjoint Y K) (non:K.Nonempty) :
    Y.card+K.card≤21:=by
  let W:Finset (Finset Point):={l,t}
  let U:=A.filter fun x=>W⊆S x
  have k:K⊆U:=by
    intro p hp
    obtain ⟨p1,p2⟩:=mem_inter.mp (usersK hp)
    exact mem_filter.mpr ⟨(mem_filter.mp p1).1,insert_subset (mem_filter.mp p1).2
      (singleton_subset_iff.mpr (mem_filter.mp p2).2)⟩
  obtain ⟨_,_,ind,_⟩:=common_rest h cov (W:=W) (d:=5)
    (by simp [W,ne]) (non.mono k)
  have q:Y \ U⊆A \ (W.biUnion id∪U):=by
    intro p hp
    obtain ⟨py,pu⟩:=mem_sdiff.mp hp
    obtain ⟨pa,pl⟩:=mem_sdiff.mp (sub py)
    exact mem_sdiff.mpr ⟨pa,fun e=>pl (by
      simpa only [W,biUnion_insert,singleton_biUnion,id_eq] using (mem_union.mp e).resolve_right pu)⟩
  have b:=ind _ q fun p hp=>by
    obtain ⟨G,d,n,z⟩:=sep p (mem_sdiff.mp hp).1
    exact ⟨G,d,n,fun w hw=>z w (mem_sdiff.mp hw).1⟩
  change (Y \ U).card+U.card≤21 at b
  have v:(Y∩U)∪K⊆U:=union_subset inter_subset_right k
  have w:=card_le_card v
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at w
  have:=card_sdiff_add_card_inter Y U
  omega

theorem poly_budget (h:IsGC 7 A) (cov:∀y∈A,IsCover A y (S y))
    (ne:l≠t) (lines:∀r∈F,IsLine A r) (sz:F.card=3)
    (large:∀r∈F,5≤(r \ (l∪t)).card)
    (dis:∀r∈F,∀s∈F,r≠s→Disjoint (r \ (l∪t)) s)
    (sub:B⊆A \ (l∪t)) (sep:∀p∈B,CanSep 2 B p)
    (off:Disjoint (B∪K) (F.biUnion id))
    (usersK:K⊆users A S l∩users A S t) (bk:Disjoint B K) (non:K.Nonempty) :
    B.card+K.card≤7:=by
  have ex (r) (hr:r∈F) (k:ℕ) (hk:k≤5) :
      ∃T⊆r \ (l∪t),T.card=k:=exists_subset_card_eq (hk.trans (large r hr))
  have ofr (r) (hr:r∈F):Disjoint B r∧Disjoint K r:=by
    apply disjoint_union_left.mp
    exact off.mono_right (fun p hp=>mem_biUnion.mpr ⟨r,hr,hp⟩)
  have su (r) (hr:r∈F):r \ (l∪t)⊆A \ (l∪t) :=
    sdiff_subset_sdiff (lines _ hr).sub (Subset.refl _)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp sz
  have ha:a∈({a,b,c}:Finset (Finset Point)):=by simp
  have hb:b∈({a,b,c}:Finset (Finset Point)):=by simp
  have hc:c∈({a,b,c}:Finset (Finset Point)):=by simp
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
open scoped Classical
variable {A P M K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_gc_sep (gc:IsGC 2 M) (B:Finset Point) (sub:B⊆M) :
    ∀p∈B,CanSep 2 B p:=by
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
    K.card≤(M∩t).card+1∧(P∩t).Nonempty:=by
  have ma:M⊆A:=(subset_union_left.trans sub).trans sdiff_subset
  have ms:M \ t⊆A \ (l∪t):=by
    intro p hp
    obtain ⟨q,r⟩:=mem_sdiff.mp hp
    obtain ⟨a,b⟩:=mem_sdiff.mp (sub (mem_union_left _ q))
    exact mem_sdiff.mpr ⟨a,fun e=>(mem_union.mp e).elim b r⟩
  have bk:Disjoint (M \ t) K:=(miss.mono_right (kp.trans pm)).mono_left sdiff_subset
  have boff:Disjoint ((M \ t)∪K) (F.biUnion id) :=
    off.mono_left (union_subset_union sdiff_subset kp)
  constructor
  · have v:=poly_budget h cov ne lines sz large dis ms (poly_gc_sep gc _ sdiff_subset)
      boff usersK bk (card_pos.mp (by omega))
    have cnt:M.card=6:=gc.1
    have:=card_sdiff_add_card_inter M t
    omega
  by_contra no
  obtain ⟨J,jk,nj⟩:=exists_subset_card_eq many
  obtain ⟨B,bm,nb,sp⟩:=poly_miss_three gc ma tl small
  have jp:=jk.trans kp
  have nn:(P \ J).card=3:=by rw [card_sdiff_of_subset jp,five,nj]
  have ba:=bm.trans sdiff_subset
  obtain ⟨sum,sep⟩:=poly_add_row ml (ba.trans ma) (miss.mono_left ba) sp
    (sdiff_subset.trans pm:P \ J⊆m) nn.le nn
  have ss:P \ J⊆A \ (l∪t):=by
    intro p hp
    obtain ⟨q,_⟩:=mem_sdiff.mp hp
    obtain ⟨a,b⟩:=mem_sdiff.mp (sub (mem_union_right _ q))
    exact mem_sdiff.mpr ⟨a,fun e=>(mem_union.mp e).elim b
      (fun g=>no ⟨p,mem_inter.mpr ⟨q,g⟩⟩)⟩
  have os:Disjoint (B∪(P \ J)∪J) (F.biUnion id) :=
    off.mono_left (union_subset (union_subset_union ba sdiff_subset) (jp.trans subset_union_right))
  have bj:Disjoint (B∪(P \ J)) J :=
    disjoint_union_left.mpr ⟨(bk.mono_left bm).mono_right jk,
      disjoint_left.mpr fun p hp q=>(mem_sdiff.mp hp).2 q⟩
  have v:=poly_budget h cov ne lines sz large dis (union_subset (bm.trans ms) ss)
    sep os (jk.trans usersK) bj (card_pos.mp (by omega))
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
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
      K.card≤(t∩(A \ R.biUnion id)).card+1∧(P∩t).Nonempty:=by
  intro P K many
  let M:=A \ R.biUnion id
  let U:=users A S l
  let D:=A \ (l∪U)
  have mu:M⊆U:=fun p hp=>mem_filter.mpr ⟨(mem_sdiff.mp hp).1,force p hp hl⟩
  have mm:M.card=6:=gc.1
  have uu:U.card=11:=eleven
  have five:P.card=5:=by change (U \ M).card=5; rw [card_sdiff_of_subset mu,uu,mm]
  have kp:K⊆P:=inter_subset_left
  have ku:K⊆users A S l∩users A S t :=
    inter_subset_inter sdiff_subset (Subset.refl _)
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<K.card by omega)
  obtain ⟨xl,xt⟩:=mem_inter.mp (ku hx)
  obtain ⟨xa,lx⟩:=mem_filter.mp xl
  have tx:=(mem_filter.mp xt).2
  have tl:=(cov x xa).2.1 _ tx
  have ne:l≠t:=fun e=>out (e ▸ hl)
  have linesF (r) (hr:r∈F):=lines _ (mem_erase.mp (sub hr)).2
  have large (r) (hr:r∈F):5≤(r \ (l∪t)).card:=by
    have cross:=(linesF _ hr).overlap tl (fun e=>out (e ▸ (mem_erase.mp (sub hr)).2))
    have v:=card_sdiff_add_card_inter (r \ l) t
    have same:(r \ l) \ t=r \ (l∪t):=by
      ext p
      simp only [mem_sdiff,mem_union]
      tauto
    rw [same,rows _ hr] at v
    have q:=card_le_card (inter_subset_inter (sdiff_subset:r \ l⊆r) (Subset.refl t))
    omega
  have dcard:D.card=18:=by
    obtain ⟨_,_,_,e⟩:=line_rest h cov (l:=l) ⟨x,xl⟩
    change l.card+U.card+D.card=36 at e
    omega
  rw [biUnion_insert,id_eq] at eq
  have ds:D⊆F.biUnion id:=by
    intro p hp
    obtain ⟨pa,pn⟩:=mem_sdiff.mp hp
    have q:p∈l∪F.biUnion id:=by
      rw [eq]
      exact mem_sdiff.mpr ⟨pa,fun k=>pn (mem_union_right _ k)⟩
    exact (mem_union.mp q).resolve_left fun k=>pn (mem_union_left _ k)
  have dis (r) (hr:r∈F) (s) (hs:s∈F) (dif:r≠s) :
      Disjoint (r \ (l∪t)) s:=by
    let Q:=(F.erase r).biUnion fun v=>v \ l
    have smallQ:Q.card≤12:=calc
      Q.card≤∑ v∈F.erase r,(v \ l).card:=card_biUnion_le
      _≤∑ _v∈F.erase r,6:=sum_le_sum fun v hv=>(rows _ (mem_erase.mp hv).2).le
      _=12:=by rw [sum_const,smul_eq_mul,card_erase_of_mem hr,szF]
    have all:D⊆(r \ l)∪Q:=by
      intro p hp
      obtain ⟨v,hv,pv⟩:=mem_biUnion.mp (ds hp)
      have pl:p∉l:=fun q=>(mem_sdiff.mp hp).2 (mem_union_left _ q)
      by_cases vr:v=r
      · exact mem_union_left _ (mem_sdiff.mpr ⟨vr ▸ pv,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨vr,hv⟩,mem_sdiff.mpr ⟨pv,pl⟩⟩)
    have v:=card_le_card all
    have q:=card_union_add_card_inter (r \ l) Q
    rw [rows _ hr] at q
    refine disjoint_left.mpr fun p hp ps=>?_
    obtain ⟨pr,pn⟩:=mem_sdiff.mp hp
    have pl:p∉l:=fun e=>pn (mem_union_left _ e)
    have positive:0<((r \ l)∩Q).card:=card_pos.mpr ⟨p,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨pr,pl⟩,mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨dif.symm,hs⟩,
      mem_sdiff.mpr ⟨ps,pl⟩⟩⟩⟩
    omega
  have rem:(R.erase l \ F).card=1:=by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,sz,szF]
  obtain ⟨m,me⟩:=card_eq_one.mp rem
  have mr:m∈R:=(mem_erase.mp (mem_sdiff.mp (show m∈R.erase l \ F by
    rw [me]; exact mem_singleton_self _)).1).2
  have miss:Disjoint M m:=disjoint_left.mpr fun p hp pm =>
    (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨m,mr,pm⟩)
  have ua:U⊆A:=filter_subset _ _
  have avoid (p) (hp:p∈U):p∉l∪F.biUnion id:=by
    rw [eq]
    exact fun q=>(mem_sdiff.mp q).2 hp
  have prg (p) (hp:p∈P):p∈R.biUnion id:=by
    obtain ⟨pu,pn⟩:=mem_sdiff.mp hp
    by_contra q
    exact pn (mem_sdiff.mpr ⟨ua pu,q⟩)
  have pm:P⊆m:=by
    intro p hp
    obtain ⟨s,hs,ps⟩:=mem_biUnion.mp (prg p hp)
    have no:=avoid _ (mem_sdiff.mp hp).1
    have q:s∈R.erase l \ F:=mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun e=>no (mem_union_left _ (e ▸ ps)),hs⟩,
      fun e=>no (mem_union_right _ (mem_biUnion.mpr ⟨s,e,ps⟩))⟩
    rw [me,mem_singleton] at q
    exact q ▸ ps
  have up:M∪P⊆U:=union_subset mu sdiff_subset
  have sb:M∪P⊆A \ l:=fun p hp =>
    mem_sdiff.mpr ⟨ua (up hp),fun q=>avoid _ (up hp) (mem_union_left _ q)⟩
  have ofr:Disjoint (M∪P) (F.biUnion id):=disjoint_left.mpr
    fun p hp q=>avoid _ (up hp) (mem_union_right _ q)
  have sm:(M∩t).card≤3:=by rw [inter_comm]; exact small
  obtain ⟨num,hit⟩:=poly_transversal h cov ne linesF szF large dis gc sb ofr miss
    (lines _ mr) pm five tl sm ku kp many
  refine ⟨?_,by rw [inter_comm]; exact num,hit⟩
  have nf:∀r∈S x,r∉F:=by
    intro r rs rf
    obtain ⟨rl,rr⟩:=mem_erase.mp (sub rf)
    have si:({r,l}:Finset (Finset Point))⊆S x∩R :=
      insert_subset (mem_inter.mpr ⟨rs,rr⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨lx,hl⟩))
    have e:=reuse x (prg _ (kp hx))
    have same:=eq_of_subset_of_card_le si (by rw [card_pair rl]; exact e.1)
    have cnt:=e.2 (by rw [← same,card_pair rl])
    rw [← same,biUnion_insert,id_eq,singleton_biUnion,id_eq] at cnt
    have q:=card_union_add_card_inter r l
    have v:=card_sdiff_add_card_inter r l
    rw [rows _ rf] at v
    omega
  have dt:(t∩D).card=3:=by
    rcases eleven_cover h cap cov seven eleven xl with a|⟨G,g,z,_,hits⟩
    · exact a _ tx ne.symm
    obtain ⟨r,hr⟩:=card_pos.mp (show 0<G.card by omega)
    have rs:=(mem_erase.mp (g hr)).2
    have b:r∩D⊆F.biUnion (fun v=>r∩v):=by
      intro p hp
      obtain ⟨pr,pd⟩:=mem_inter.mp hp
      obtain ⟨v,hv,pv⟩:=mem_biUnion.mp (ds pd)
      exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨pr,pv⟩⟩
    have v:=(card_le_card b).trans (card_biUnion_le.trans
      (sum_le_sum (g:=fun _=>1) (fun v hv =>
        ((cov x xa).2.1 r rs).overlap (linesF v hv) (fun q=>nf r rs (q.symm ▸ hv)))))
    rw [sum_const,smul_eq_mul,szF] at v
    have bad:(r∩D).card=6:=hits r hr
    omega
  have cv:((M∩t)∪(P∩t))∪(l∩t)∪(t∩D)⊆t :=
    union_subset (union_subset (union_subset inter_subset_right inter_subset_right)
      inter_subset_right) inter_subset_left
  have dj1:Disjoint (M∩t) (P∩t):=((miss.mono_right pm).mono_left inter_subset_left).mono_right inter_subset_left
  have sp:(M∩t)∪(P∩t)⊆M∪P:=union_subset_union inter_subset_left inter_subset_left
  have dj2:Disjoint ((M∩t)∪(P∩t)) (l∩t) :=
    disjoint_left.mpr fun p hp q=>(mem_sdiff.mp (sb (sp hp))).2 (mem_inter.mp q).1
  have dj3:Disjoint ((M∩t)∪(P∩t)∪(l∩t)) (t∩D):=by
    refine disjoint_left.mpr fun p hp q=>(mem_sdiff.mp (mem_inter.mp q).2).2 ?_
    exact (mem_union.mp hp).elim (fun a=>mem_union_right _ (up (sp a)))
      (fun a=>mem_union_left _ (mem_inter.mp a).1)
  have v:=card_le_card cv
  rw [card_union_of_disjoint dj3,card_union_of_disjoint dj2,card_union_of_disjoint dj1] at v
  change K.card≤(M∩t).card+1 at num
  have:=card_pos.mpr hit
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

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
      (t∈G.biUnion id→K.card+4≤ t.card)):=by
  intro P K
  by_cases many:2≤ K.card
  · obtain ⟨lines,count,big⟩:=families _ rg
    have miss:(A \ R.biUnion id).card=6:=gc.1
    obtain ⟨F,sub,szF,eq,rows⟩:=pencil_rows h cap cov four lines count miss
      (force _ rg) hl seven eleven
    have reuse (x) (hx:x∈R.biUnion id):=H1Cap.reuse cap four three lines count big hx
      (cov x (by
        obtain ⟨v,hv,xv⟩:=mem_biUnion.mp hx
        exact (lines _ hv).sub xv))
    obtain ⟨limit,hits,meet⟩:=poly_rich_transversal h cap cov lines count gc
      (force _ rg) reuse hl seven eleven sub szF eq rows out (short _ rg _ tl) many
    change K.card+3+(l∩t).card≤ t.card at limit
    have other (own:t∈G.biUnion id):K.card+4≤ t.card:=by
      obtain ⟨Q,qg,tq⟩:=mem_biUnion.mp own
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
open Finset
open scoped Classical
variable {A l:Finset Point} {S:Point→Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end


section
section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point:=ℝ × ℝ
abbrev Equation:=ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):=u.1*p.1+u.2.1*p.2+u.2.2=0
noncomputable def lineSet (X:Finset Point) (u:Equation):=X.filter (through u)
def proper (u:Equation):Prop:=u.1≠0∨u.2.1≠0
def IsLine (A S:Finset Point):Prop:=∃u:Equation,proper u∧S=lineSet A u
lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S⊆A:=by
  obtain ⟨u,_,rfl⟩:=h
  exact filter_subset _ _
private theorem same_direction {u v:Equation} {x y:Point} (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1*v.2.1 - u.2.1*v.1=0:=by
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
    (hz:through u z):through v z:=by
  have d:=same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.1*gx+v.1*hz - v.1*hx+(z.2-x.2)*d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.2.1*gx+v.2.1*hz - v.2.1*hx - (z.1-x.1)*d)).resolve_left b

theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S≠T):(S∩T).card≤1:=by
  obtain ⟨u,hu,rfl⟩:=h
  obtain ⟨v,hv,rfl⟩:=g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _=>⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
noncomputable def traces (A:Finset Point):=A.powerset.filter (IsLine A)
noncomputable def linesOf (A:Finset Point) (m:ℕ):=(traces A).filter (fun l=>l.card=m)

theorem trace_mem {A l:Finset Point}:l∈traces A↔IsLine A l:=by
  simp only [traces,mem_filter,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve:=MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):=MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve →ₐ[ℝ] ℝ:=MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve :=
  C u.1*X 0+C u.2.1*X 1+C u.2.2

theorem form_through (u:Equation) (p:Point) :
    valAt p (form u)=0↔through u p:=by
  simp [valAt,form,through]

theorem form_degree (u:Equation):(form u).totalDegree≤1:=by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e=>e)≤ d}
private theorem exps_iff (d:ℕ) (m:Fin 2 →₀ ℕ) :
    m∈exps d↔m 0+m 1≤ d:=by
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
  left_inv m:=by
    ext i
    fin_cases i <;> simp
  right_inv ij:=by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j+(i - j)=i:=by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d)=(d+2)*(d+1)/2:=by
  let E:=expEquiv d
  let:Fintype ↥(exps d):=Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d))=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i=>i),sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1)=(d+1)*d+2*(d+1) by ring]
  omega
def samples (A:Finset Point) (d:ℕ):DSpace d →ₗ[ℝ] (↥A→ℝ) where
  toFun f p:=valAt p.val f.val
  map_add' f g:=by
    ext p
    change valAt p.val (f.val+g.val)=_
    exact map_add _ _ _
  map_smul' a f:=by
    ext p
    change valAt p.val (a • f.val)=a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃q:DSpace n,∀y:↥A,samples A n q y=if y=x then 1 else 0:=by
  obtain ⟨L,_,cov⟩:=h.2 x.val x.property
  let F:=∏ i:Fin n,form (L i)
  have degree:F.totalDegree≤ n:=by
    refine (totalDegree_finsetProd univ (fun i=>form (L i))).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin n)))
      (fun i _=>form_degree (L i)))
  have hx:valAt x.val F≠0:=by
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
    have z:valAt y.val F=0:=by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]

theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n):=by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp

theorem form_ne_zero {u:Equation} (hu:u.1≠0∨u.2.1≠0):form u≠0:=by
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
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)

theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d↔∀p∈R,valAt p f.val=0:=by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp=>congrFun h ⟨p,hp⟩,fun h=>funext fun p=>h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
  have d:=form_degree u
  by_contra no
  have e:=(totalDegree_eq_zero_iff_eq_C (p:=form u)).mp (by omega)
  have eq (p:Point):valAt p (form u)=valAt (0,0) (form u):=by
    rw [e]
    simp [valAt]
  have a:=eq (1,0)
  have b:=eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha=>ha a) (fun hb=>hb b)

theorem deg_prime {f:Curve} (deg:f.totalDegree=1):Prime f:=by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha=>isUnit_iff_ne_zero.mpr fun z=>?_).prime
  have hf:f=0:=by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u:Equation} (hu:proper u):Prime (form u):=deg_prime (form_deg hu)
def Eqs (A:Finset Point) (u:Finset Point→Equation):Prop :=
  ∀t,IsLine A t→proper (u t)∧t=lineSet A (u t)

theorem eqs_exist (A:Finset Point):∃u,Eqs A u:=by
  have ea:∀t,IsLine A t→∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u:Finset Point→Equation) (T:Finset (Finset Point)):Curve:=∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {u:Finset Point→Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}

theorem Eqs.mem (hu:Eqs A u) {t:Finset Point} (ht:IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (form (u t))=0↔p∈t:=by
  rw [form_through]
  conv_rhs=>rw [(hu t ht).2]
  simp [lineSet,hp]

theorem Eqs.zero (hu:Eqs A u) (lines:∀t∈T,IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (lp u T)=0↔p∈T.biUnion id:=by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t=>and_congr_right fun ht=>hu.mem (lines t ht) hp

theorem Eqs.same (hu:Eqs A u) (hl:IsLine A L) (hm:IsLine A M)
    (d:form (u L)∣form (u M)):L=M:=by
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
    (d:form (u L)∣lp u T):L∈T:=by
  obtain ⟨t,ht,e⟩:=(form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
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
  map_add' p q:=by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p:=by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val)=a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem fives_bound {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:D.card=5) (e:E.card=5)
    (dl:∀l∈D,IsLine A l) (el:∀l∈E,IsLine A l)
    (se:Disjoint D E):(D.biUnion id∩E.biUnion id).card≤24:=by
  let Z:=D.biUnion id∩E.biUnion id
  have za:Z⊆A:=by
    intro x hx
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp (mem_inter.mp hx).1
    exact (dl l hl).sub xl
  obtain ⟨u,hu⟩:=eqs_exist A
  let F:=lp u D
  let G:=lp u E
  have nf:F≠0:=prod_ne_zero_iff.mpr fun l hl=>form_ne_zero (hu l (dl l hl)).1
  have df:F.totalDegree≤5:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s:=D) (fun t _=>form_degree (u t))).trans (by simp [d])
  have dg:G.totalDegree≤5:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s:=E) (fun t _=>form_degree (u t))).trans (by simp [e])
  have fz (p) (hp:p∈Z):=(hu.zero dl (za hp)).mpr (mem_inter.mp hp).1
  have gz (p) (hp:p∈Z):=(hu.zero el (za hp)).mpr (mem_inter.mp hp).2
  let M:=fives_lin F G df dg fz gz
  have inj:Function.Injective M:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z:F*q.1.val+G*q.2.val=0 :=
      congrArg (fun z:↥(I Z 7)=>z.val.val) eq
    have dv (l) (hl:l∈D):form (u l)∣q.2.val:=by
      have m:form (u l)∣F:=dvd_prod_of_mem _ hl
      have n:form (u l)∣G*q.2.val:=by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
      exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
        (fun g=>disjoint_left.mp se hl (hu.dvd el (dl l hl) g))
    have a:q.2.val=0:=by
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
      have rem:(D \ {l,m}).Nonempty:=by
        apply card_pos.mp
        have:=card_sdiff_add_card_inter D {l,m}
        have b0:=card_le_card (inter_subset_right (s₁:=D) (s₂:={l,m}))
        rw [card_pair ne] at b0
        omega
      obtain ⟨k,hk⟩:=rem
      obtain ⟨kd,notin⟩:=mem_sdiff.mp hk
      simp only [mem_insert,mem_singleton,not_or] at notin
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
  have sur:Function.Surjective (samples Z 7):=by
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
section
namespace XMGascaFaces
open Finset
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
open Finset
open scoped Classical
def valency (L:Finset (Finset Point)) (x:Point):ℕ :=
  (L.filter fun l=>x∈l).card
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaArr
open Finset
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
open Finset
open scoped Classical Matrix
def Good (L:Finset Vec):Prop :=
  (∀l∈L,l≠0)∧∀l∈L,∀m∈L,l≠m→LinearIndependent ℝ ![l,m]
lemma Good.mono {L M:Finset Vec} (h:Good M) (s:L⊆M):Good L :=
  ⟨fun l hl=>h.1 l (s hl),fun l hl m hm=>h.2 l (s hl) m (s hm)⟩
def K (l:Vec):Submodule ℝ Vec where
  carrier:={x | l ⬝ᵥ x=0}
  add_mem':=by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem':=by simp
  smul_mem':=by intro c x hx; simp_all [dotProduct_smul]
lemma mem_K {l x:Vec}:x∈K l↔l ⬝ᵥ x=0:=Iff.rfl
abbrev cr (l m:Vec):Vec:=crossProduct l m
lemma cr_ne {l m:Vec} (h:LinearIndependent ℝ ![l,m]):cr l m≠0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m:Vec):l ⬝ᵥ cr l m=0:=by
  simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]; ring
lemma right_cr (l m:Vec):m ⬝ᵥ cr l m=0:=dot_cross_self l m
lemma sq_pos {w:Vec} (h:w≠0):w ⬝ᵥ w≠0:=fun e=>h (dotProduct_self_eq_zero.1 e)
lemma para {l m x:Vec} (h:LinearIndependent ℝ ![l,m]) (hl:l ⬝ᵥ x=0) (hm:m ⬝ᵥ x=0) :
    ∃c:ℝ,x=c • cr l m:=by
  have w:=sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m),?_⟩
  have key:(cr l m ⬝ᵥ cr l m) • x=(cr l m ⬝ᵥ x) • cr l m:=by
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
    ∃v:Vec,l ⬝ᵥ v=a∧m ⬝ᵥ v=b:=by
  have w:=sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m)+b • cr (cr l m) l),?_,?_⟩ <;>
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ w]
    simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]
    ring
lemma same {l m x y:Vec} (h:LinearIndependent ℝ ![l,m]) (hx:x≠0)
    (lx:l ⬝ᵥ x=0) (mx:m ⬝ᵥ x=0) (ly:l ⬝ᵥ y=0) (my:m ⬝ᵥ y=0) :
    ∃c:ℝ,y=c • x:=by
  obtain ⟨a,rfl⟩:=para h lx mx
  obtain ⟨b,rfl⟩:=para h ly my
  have ha:a≠0:=by rintro rfl; simp at hx
  exact ⟨b / a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩
lemma nudge (L:Finset Vec) (p v:Vec) :
    ∃e:ℝ,0<e∧∀l∈L,∀s:ℝ,0<s*(l ⬝ᵥ p)→0<s*(l ⬝ᵥ (p+e • v)):=by
  have h:∀l∈L,∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p≠0→0<(l ⬝ᵥ p)*(l ⬝ᵥ p+e*(l ⬝ᵥ v)):=by
    intro l _
    by_cases z:l ⬝ᵥ p=0
    · simp [z]
    have c:Continuous fun e:ℝ=>(l ⬝ᵥ p)*(l ⬝ᵥ p+e*(l ⬝ᵥ v)):=by fun_prop
    have t:=(c.tendsto 0).eventually (lt_mem_nhds (a:=(0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _=>q
  obtain ⟨e,he,pos⟩:=(((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e,pos,fun l hl s hs=>?_⟩
  have z:l ⬝ᵥ p≠0:=by rintro z; simp [z] at hs
  have q:=mul_pos hs (he l hl z)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  have sq:0<(l ⬝ᵥ p)*(l ⬝ᵥ p):=mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C:Finset Vec) (l:Vec):ℝ:=if l∈C then 1 else -1
lemma sg_congr {C D:Finset Vec} {l:Vec} (h:l∈C↔l∈D):sg C l=sg D l:=by
  simp [sg,h]
lemma sg_mem {C:Finset Vec} {l:Vec} (h:l∈C):sg C l=1:=if_pos h
lemma sg_not {C:Finset Vec} {l:Vec} (h:l∉C):sg C l=-1:=if_neg h
lemma sg_or (C:Finset Vec) (l:Vec):sg C l=1∨sg C l=-1:=by
  unfold sg; split <;> simp
noncomputable def topes (L:Finset Vec) (U:Submodule ℝ Vec):Finset (Finset Vec) :=
  L.powerset.filter fun C=>∃x∈U,∀l∈L,0<sg C l*(l ⬝ᵥ x)
lemma mem_topes {L:Finset Vec} {U:Submodule ℝ Vec} {C:Finset Vec} :
    C∈topes L U↔C⊆L∧∃x∈U,∀l∈L,0<sg C l*(l ⬝ᵥ x):=by
  simp [topes]

theorem topes_insert {L:Finset Vec} {U:Submodule ℝ Vec} {m:Vec} (hm:m∉L)
    (hU:∃v∈U,m ⬝ᵥ v≠0) :
    (topes (insert m L) U).card=(topes L U).card+(topes L (U ⊓ K m)).card:=by
  let A:ℝ→Finset (Finset Vec):=fun s=>L.powerset.filter fun C =>
    ∃x∈U,0<s*(m ⬝ᵥ x)∧∀l∈L,0<sg C l*(l ⬝ᵥ x)
  have memA (s C):C∈A s↔C⊆L∧∃x∈U,0<s*(m ⬝ᵥ x) ∧
      ∀l∈L,0<sg C l*(l ⬝ᵥ x):=by simp [A]
  have ne {l} (hl:l∈L):l≠m:=fun e=>hm (e ▸ hl)
  have h1:topes (insert m L) U=(A 1).image (insert m)∪A (-1):=by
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
  have dis:Disjoint ((A 1).image (insert m)) (A (-1)):=by
    rw [disjoint_left]
    rintro _ h c
    obtain ⟨D,_,rfl⟩:=mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj:Set.InjOn (insert m) (A 1:Set (Finset Vec)):=by
    intro C hC D hD e
    have c:m∉C:=fun h=>hm (((memA _ _).1 hC).1 h)
    have d:m∉D:=fun h=>hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c,← erase_insert d]
    exact congrArg (fun S=>S.erase m) e
  have h2:A 1∪A (-1)=topes L U:=by
    ext C
    simp only [mem_topes,mem_union,memA]
    constructor
    · rintro (⟨s,x,hx,_,h⟩ | ⟨s,x,hx,_,h⟩) <;> exact ⟨s,x,hx,h⟩
    · rintro ⟨s,x,hx,h⟩
      obtain ⟨v,hv,mv⟩:=hU
      obtain ⟨e,pos,he⟩:=nudge (insert m L) x v
      have z:m ⬝ᵥ (x+e • v)≠0∨m ⬝ᵥ x≠0:=by
        by_contra n
        push Not at n
        rw [dotProduct_add,dotProduct_smul,smul_eq_mul,n.2,zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y,hy,my,k⟩:∃y∈U,m ⬝ᵥ y≠0∧∀l∈L,0<sg C l*(l ⬝ᵥ y):=by
        rcases z with z | z
        · exact ⟨_,U.add_mem hx (U.smul_mem e hv),z,
            fun l hl=>he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x,hx,z,h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s,y,hy,by linarith,k⟩
      · exact Or.inl ⟨s,y,hy,by linarith,k⟩
  have h3:A 1∩A (-1)=topes L (U ⊓ K m):=by
    ext C
    simp only [mem_topes,mem_inter,memA,Submodule.mem_inf,mem_K]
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
          ∀l∈L,0<sg C l*(l ⬝ᵥ y):=by
        obtain ⟨e,pos,he⟩:=nudge L x ((t*(m ⬝ᵥ v)) • v)
        refine ⟨_,U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)),?_,fun l hl=>he l hl _ (h l hl)⟩
        simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,mx,zero_add]
        have:0<e*((t*(m ⬝ᵥ v))*(t*(m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s,go 1 (by norm_num)⟩,s,go (-1) (by norm_num)⟩
  rw [h1,card_union_of_disjoint dis,card_image_of_injOn inj,← h2,← h3,
    card_union_add_card_inter]
lemma mem_pencil {L:Finset Vec} {x k:Vec}:k∈pencil L x↔k∈L∧k ⬝ᵥ x=0:=by
  simp [pencil]
noncomputable def pts (L:Finset Vec) (U:Submodule ℝ Vec) (c:ℕ):Finset (Finset Vec) :=
  L.powerset.filter fun S=>c≤ S.card∧∃x∈U,x≠0∧S=pencil L x
lemma mem_pts {L:Finset Vec} {U:Submodule ℝ Vec} {c:ℕ} {S:Finset Vec} :
    S∈pts L U c↔c≤ S.card∧∃x∈U,x≠0∧S=pencil L x:=by
  simp only [pts,mem_filter,mem_powerset,and_iff_right_iff_imp]
  rintro ⟨_,x,_,_,rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L:Finset Vec):vertices L=pts L ⊤ 2:=by
  ext S; simp [vertices,pts]
lemma mem_vertices {L S:Finset Vec} :
    S∈vertices L↔2≤ S.card∧∃x:Vec,x≠0∧S=pencil L x:=by
  simp [vertices_eq,mem_pts]
lemma pencil_erase {L:Finset Vec} {m:Vec} (hm:m∉L) (x:Vec) :
    (pencil (insert m L) x).erase m=pencil L x:=by
  ext k
  simp only [mem_erase,mem_pencil,mem_insert]
  constructor
  · rintro ⟨n,h | h,z⟩
    · exact absurd h n
    · exact ⟨h,z⟩
  · rintro ⟨h,z⟩
    exact ⟨fun e=>hm (e ▸ h),Or.inr h,z⟩
lemma pencil_eq {l k x y:Vec} (h:LinearIndependent ℝ ![l,k]) (hx:x≠0) (hy:y≠0)
    (lx:l ⬝ᵥ x=0) (kx:k ⬝ᵥ x=0) (ly:l ⬝ᵥ y=0) (ky:k ⬝ᵥ y=0) (M:Finset Vec) :
    pencil M x=pencil M y:=by
  obtain ⟨c,rfl⟩:=same h hx lx kx ly ky
  have hc:c≠0:=by rintro rfl; simp at hy
  ext j; simp [mem_pencil,hc]

theorem pts_insert {L:Finset Vec} {U:Submodule ℝ Vec} {c:ℕ} {m:Vec} (hm:m∉L)
    (rigid:∀x∈U,∀y∈U,x≠0→y≠0→pencil L x=pencil L y →
      c≤(pencil L x).card→pencil (insert m L) x=pencil (insert m L) y)
    (f:Finset Vec→ℕ) :
    ∑S∈(pts (insert m L) U c).filter (fun S=>c≤(S.erase m).card),f (S.erase m) =
      ∑S∈pts L U c,f S:=by
  refine sum_nbij (fun S=>S.erase m) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro S h
    obtain ⟨h,n⟩:=mem_filter.1 h
    obtain ⟨_,x,hx,z,rfl⟩:=mem_pts.1 h
    exact mem_pts.2 ⟨n,x,hx,z,pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h,n⟩:=mem_filter.1 h
    obtain ⟨k,_⟩:=mem_filter.1 k
    obtain ⟨_,x,hx,z,rfl⟩:=mem_pts.1 h
    obtain ⟨_,y,hy,w,rfl⟩:=mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n,x,hx,z,rfl⟩:=mem_pts.1 h
    refine ⟨pencil (insert m L) x,?_,pencil_erase hm x⟩
    simp only [coe_filter,Set.mem_ofPred_eq,mem_pts,pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le),x,hx,z,rfl⟩,n⟩
lemma topes_empty (U:Submodule ℝ Vec):(topes ∅ U).card=1:=by
  have:topes ∅ U={∅}:=by
    ext C; simp only [mem_topes,subset_empty,mem_singleton]
    exact ⟨fun h=>h.1,fun h=>⟨h,0,U.zero_mem,by simp⟩⟩
  rw [this,card_singleton]
lemma topes_single {U:Submodule ℝ Vec} {k:Vec} (h:∃v∈U,k ⬝ᵥ v≠0) :
    (topes {k} U).card=2:=by
  have:=topes_insert (notMem_empty k) h
  rwa [topes_empty,topes_empty] at this
lemma topes_point {L:Finset Vec} (ne:L.Nonempty) {l m:Vec}
    (h:LinearIndependent ℝ ![l,m]) (off:∀k∈L,k ⬝ᵥ cr l m≠0) :
    (topes L (K l ⊓ K m)).card=2:=by
  have e:topes L (K l ⊓ K m) =
      {L.filter fun k=>0<k ⬝ᵥ cr l m,L.filter fun k=>k ⬝ᵥ cr l m<0}:=by
    ext C
    simp only [mem_topes,Submodule.mem_inf,mem_K,mem_insert,mem_singleton]
    constructor
    · rintro ⟨s,x,⟨hl,hm⟩,hx⟩
      obtain ⟨c,rfl⟩:=para h hl hm
      simp only [dotProduct_smul,smul_eq_mul] at hx
      have c0:c≠0:=by
        obtain ⟨k,hk⟩:=ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mem_filter]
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
        rw [mem_filter]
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
      · refine ⟨filter_subset _ _,cr l m,⟨left_cr l m,right_cr l m⟩,fun k hk=>?_⟩
        by_cases p:0<k ⬝ᵥ cr l m
        · rw [sg_mem (mem_filter.2 ⟨hk,p⟩)]; linarith
        · rw [sg_not (fun q=>p (mem_filter.1 q).2)]
          have:=lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filter_subset _ _,-cr l m,⟨by simp,by simp⟩,fun k hk=>?_⟩
        rw [dotProduct_neg]
        by_cases p:k ⬝ᵥ cr l m<0
        · rw [sg_mem (mem_filter.2 ⟨hk,p⟩)]; linarith
        · rw [sg_not (fun q=>p (mem_filter.1 q).2)]
          have:=lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e,card_pair]
  obtain ⟨k,hk⟩:=ne
  intro q
  have:=congrArg (k∈·) q
  simp only [mem_filter,hk,true_and,eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]

theorem line_topes {l:Vec} {L:Finset Vec} (ne:L.Nonempty) (hl:l∉L)
    (good:Good (insert l L)):(topes L (K l)).card=2*(pts L (K l) 1).card:=by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind:LinearIndependent ℝ ![l,k]:=good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v,a,b⟩:=solve ind 0 1
    rw [topes_single ⟨v,a,by rw [b]; norm_num⟩]
    have:pts {k} (K l) 1={{k}}:=by
      ext S
      rw [mem_pts,mem_singleton]
      constructor
      · rintro ⟨n,x,_,_,rfl⟩
        exact (subset_singleton_iff.1 (filter_subset _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp,cr l k,left_cr l k,cr_ne ind,?_⟩
        ext j; simp only [mem_pencil,mem_singleton]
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
      have:(pts (insert m L) (K l) 1).filter (fun S=>¬ 1≤(S.erase m).card)={{m}}:=by
        ext S
        rw [mem_filter,mem_singleton,mem_pts]
        constructor
        · rintro ⟨⟨n,_⟩,q⟩
          have:S.erase m=∅:=by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp,cr l m,left_cr l m,cr_ne ind,?_⟩,by simp⟩
          ext j
          simp only [mem_pencil,mem_singleton,mem_insert]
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
        have none:pencil L x=∅:=by rw [← card_eq_zero]; omega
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
    ((vertices (insert l L)).filter (l∈·)).card=(pts L (K l) 1).card:=by
  refine card_nbij (fun S=>S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h,m⟩:=mem_filter.1 h
    obtain ⟨n,x,z,rfl⟩:=mem_vertices.1 h
    refine mem_pts.2 ⟨?_,x,(mem_pencil.1 m).2,z,pencil_erase hl x⟩
    rw [card_erase_of_mem m]; omega
  · intro S h T k e
    rw [← insert_erase (mem_filter.1 h).2,← insert_erase (mem_filter.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n,x,hx,z,rfl⟩:=mem_pts.1 h
    have m:l∈pencil (insert l L) x:=mem_pencil.2 ⟨mem_insert_self _ _,hx⟩
    refine ⟨pencil (insert l L) x,mem_filter.2 ⟨mem_vertices.2 ⟨?_,x,z,rfl⟩,m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl,card_erase_of_mem m] at n; omega

theorem euler {L:Finset Vec} (ne:L.Nonempty) (good:Good L) :
    (topes L ⊤).card=2+2*∑ S∈vertices L,(S.card - 1):=by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0:=good.1 k (by simp)
    rw [topes_single ⟨k,Submodule.mem_top,sq_pos k0⟩,sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n,x,_,rfl⟩:=mem_vertices.1 hS
    have:=card_le_card (filter_subset (fun l:Vec=>l ⬝ᵥ x=0) {k})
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
    rw [← E,card_filter,add_assoc,← mul_add,← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun S hS=>?_
    have n:=(mem_vertices.1 hS).1
    by_cases h:m∈S
    · rw [card_erase_of_mem h,if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h,if_neg h,if_pos n]; rfl
noncomputable def fl (C:Finset Vec) (l:Vec):Finset Vec:=symmDiff C {l}
lemma mem_fl {C:Finset Vec} {l k:Vec}:k∈fl C l↔(k∈C∧k≠l)∨(k=l∧k∉C):=by
  simp [fl,mem_symmDiff]
lemma fl_fl (C:Finset Vec) (l:Vec):fl (fl C l) l=C:=by
  simp [fl]
lemma sg_fl (C:Finset Vec) (l:Vec):sg (fl C l) l=-sg C l:=by
  by_cases h:l∈C <;> simp [sg,mem_fl,h]
lemma sg_fl_ne (C:Finset Vec) {l k:Vec} (h:k≠l):sg (fl C l) k=sg C k :=
  sg_congr (by simp [mem_fl,h])
lemma sg_sq (C:Finset Vec) (l:Vec):sg C l*sg C l=1:=by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C:Finset Vec} {l:Vec} (h:C⊆L) (hl:l∈L):fl C l⊆L:=by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L:Finset Vec):Finset (Finset Vec):=topes L ⊤
lemma mem_T {L C:Finset Vec}:C∈T L↔C⊆L∧∃x:Vec,∀l∈L,0<sg C l*(l ⬝ᵥ x):=by
  simp [T,mem_topes]
noncomputable def walls (L C:Finset Vec):Finset Vec:=L.filter fun l=>fl C l∈T L
lemma mem_walls {L C:Finset Vec} {l:Vec}:l∈walls L C↔l∈L∧fl C l∈T L:=by
  simp [walls]

theorem walls_suffice {L C:Finset Vec} (good:Good L) (hC:C∈T L) {z:Vec}
    (hz:∀l∈walls L C,0<sg C l*(l ⬝ᵥ z)):∀l∈L,0<sg C l*(l ⬝ᵥ z):=by
  obtain ⟨sub,x,hx⟩:=mem_T.1 hC
  let P:Finset (Finset Vec):=L.powerset.filter fun W =>
    ∀y:Vec,(∀l∈W,0<sg C l*(l ⬝ᵥ y))→∀l∈L,0<sg C l*(l ⬝ᵥ y)
  obtain ⟨W,hW,min⟩:=P.exists_min_image card ⟨L,by simp [P]⟩
  obtain ⟨WL,suff⟩:=mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn=>hz n (mem_walls.2 ⟨WL hn,?_⟩)
  have bad:W.erase n∉P:=fun h=>by
    have:=min _ h
    rw [card_erase_of_mem hn] at this
    have:=card_pos.2 ⟨n,hn⟩
    omega
  simp only [P,mem_filter,mem_powerset,(erase_subset n W).trans WL,true_and,not_forall] at bad
  obtain ⟨y,hy,k,hk,nk⟩:=bad
  have ny:sg C n*(n ⬝ᵥ y)≤0:=by
    by_contra q
    refine nk (suff y (fun l hl=>?_) k hk)
    by_cases e:l=n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e,hl⟩)
  have nx:=hx n (WL hn)
  have ns:=sg_sq C n
  set p:Vec:=(-(sg C n*(n ⬝ᵥ y))) • x+(sg C n*(n ⬝ᵥ x)) • y with hp
  have np:n ⬝ᵥ p=0:=by
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
  have wp:∀l∈W,l≠n→0<sg C l*(l ⬝ᵥ p):=by
    intro l hl e
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]
    have a:=mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b:=mul_pos nx (hy l (mem_erase.2 ⟨e,hl⟩))
    linarith
  have lp:∀l∈L,l≠n→0<sg C l*(l ⬝ᵥ p):=by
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
lemma common_zero {B:Finset Vec} (h:B.card≤2):∃u:Vec,u≠0∧∀b∈B,b ⬝ᵥ u=0:=by
  let f:Vec →ₗ[ℝ] (B→ℝ):=(Matrix.of fun b:B=>(b:Vec)).mulVecLin
  have:LinearMap.ker f≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u,hu,u0⟩:=(Submodule.ne_bot_iff _).1 this
  exact ⟨u,u0,fun b hb=>congrFun (LinearMap.mem_ker.1 hu) ⟨b,hb⟩⟩
lemma _root_.XMGascaArr.Arrangement.good {L:Finset Vec} (h:Arrangement L):Good L:=⟨h.ne_zero,h.distinct⟩

theorem blocked {L C A B:Finset Vec} (arr:Arrangement L) (hC:C∈T L)
    (cA:A.card≤2) (cB:B.card≤2) (hW:∀l∈walls L C,l∈A∨l∈B)
    (hA:∀a∈A,a∈walls L C∧∀l∈walls L (fl C a),l=a∨l∈B):False:=by
  have good:=arr.good
  obtain ⟨sub,x,hx⟩:=mem_T.1 hC
  obtain ⟨u,u0,hu⟩:=common_zero cB
  have conc:∀k∈L,k∉A→k ⬝ᵥ u=0:=by
    intro k hk kA
    by_contra ku
    obtain ⟨t,pos,ht⟩:=nudge L ((-(sg C k*(k ⬝ᵥ u))) • u) x
    set z:=(-(sg C k*(k ⬝ᵥ u))) • u+t • x with hz
    have kz:0< -sg C k*(k ⬝ᵥ z):=by
      refine ht k hk _ ?_
      rw [dotProduct_smul,smul_eq_mul]
      nlinarith [sg_sq C k,mul_self_pos.2 ku]
    have van:∀l∈L,l ⬝ᵥ u=0→0<sg C l*(l ⬝ᵥ z):=by
      intro l hl e
      rw [hz,dotProduct_add,dotProduct_smul,dotProduct_smul,e,smul_zero,zero_add,smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz:∀l∈L,l ⬝ᵥ z≠0:=by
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
      have na':0<sg (fl C a) a*(a ⬝ᵥ z):=by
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
  obtain ⟨m,hm,mA⟩:∃m∈L,m∈A→L⊆A:=by
    by_cases h:L⊆A
    · obtain ⟨m,hm⟩:=arr.nonempty; exact ⟨m,hm,fun _=>h⟩
    · obtain ⟨m,hm,n⟩:=not_subset.1 h; exact ⟨m,hm,fun q=>absurd q n⟩
  have cover:(vertices L).filter (m∈·) ⊆
      insert (pencil L u) (A.image fun k=>pencil L (cr m k)):=by
    intro S hS
    obtain ⟨hS,mS⟩:=mem_filter.1 hS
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
  have:=card_le_card cover
  have:=card_insert_le (pencil L u) (A.image fun k=>pencil L (cr m k))
  have:=card_image_le (s:=A) (f:=fun k=>pencil L (cr m k))
  omega
noncomputable def dbl (L C:Finset Vec):Finset (Finset Vec) :=
  (vertices L).filter fun S=>S.card=2 ∧
    ∃x:Vec,x≠0∧S=pencil L x∧∀k∈L,0≤ sg C k*(k ⬝ᵥ x)
lemma mem_dbl {L C S:Finset Vec}:S∈dbl L C↔S.card=2 ∧
    ∃x:Vec,x≠0∧S=pencil L x∧∀k∈L,0≤ sg C k*(k ⬝ᵥ x):=by
  simp only [dbl,mem_filter,mem_vertices,and_iff_right_iff_imp]
  rintro ⟨h,x,x0,e,_⟩
  exact ⟨h.ge,x,x0,e⟩
lemma dbl_tope {L C S:Finset Vec} (good:Good L) (sub:C⊆L) (h:S∈dbl L C):C∈T L:=by
  obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
  obtain ⟨l,m,lm,e⟩:=card_eq_two.1 c
  have hl:l∈pencil L x:=by simp [e]
  have hm:m∈pencil L x:=by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v,v1,v2⟩:=solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t,pos,ht⟩:=nudge L x v
  refine mem_T.2 ⟨sub,x+t • v,fun k hk=>?_⟩
  by_cases z:k ⬝ᵥ x=0
  · have:k∈({l,m}:Finset Vec):=e ▸ mem_pencil.2 ⟨hk,z⟩
    rw [mem_insert,mem_singleton] at this
    rw [dotProduct_add,dotProduct_smul,z,smul_eq_mul]
    have:=sg_sq C k
    rcases this with _
    rcases ‹k=l∨k=m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have:=sg_sq C k; simp [h] at this
lemma dbl_fl {L C S:Finset Vec} {l:Vec} (h:S∈dbl L C) (hl:l∈S):S∈dbl L (fl C l):=by
  obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
  refine mem_dbl.2 ⟨c,x,x0,rfl,fun k hk=>?_⟩
  by_cases e:k=l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S:Finset Vec} (h:S∈dbl L C):S⊆L:=by
  obtain ⟨_,x,_,rfl,_⟩:=mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S:Finset Vec} (good:Good L) (hC:C∈T L) (h:S∈dbl L C) :
    S⊆walls L C:=fun _ hl=>mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C:Finset Vec) (l:Vec):ℕ:=((dbl L C).filter (l∈·)).card
lemma deg_fl (L C:Finset Vec) (l:Vec):deg L (fl C l) l=deg L C l:=by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter,and_congr_left_iff]
  exact fun hl=>⟨fun h=>fl_fl C l ▸ dbl_fl h hl,fun h=>dbl_fl h hl⟩
lemma dep {l x y z:Vec} (l0:l≠0) (hx:l ⬝ᵥ x=0) (hy:l ⬝ᵥ y=0) (hz:l ⬝ᵥ z=0) :
    ∃a b c:ℝ,(a≠0∨b≠0∨c≠0)∧∀m:Vec,
      a*(m ⬝ᵥ x)+b*(m ⬝ᵥ y)+c*(m ⬝ᵥ z)=0:=by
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
    deg L C l≤2:=by
  by_contra n
  obtain ⟨S₁,h₁,S₂,h₂,S₃,h₃,n₁₂,n₁₃,n₂₃⟩:=two_lt_card.1 (not_le.1 n)
  have get:∀S∈(dbl L C).filter (l∈·),∃(m x:Vec),m∈L∧l ⬝ᵥ x=0∧m ⬝ᵥ x=0 ∧
      (∀k∈L,0≤ sg C k*(k ⬝ᵥ x))∧S=pencil L x∧S={l,m}:=by
    intro S h
    obtain ⟨h,lS⟩:=mem_filter.1 h
    obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
    obtain ⟨m,hm⟩:=card_eq_one.1 (by rw [card_erase_of_mem lS,c]:((pencil L x).erase l).card=1)
    have mS:=mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m,x,mS.1,(mem_pencil.1 lS).2,mS.2,w,rfl,by rw [← hm,insert_erase lS]⟩
  obtain ⟨a,x,aL,lx,ax,wx,ex,e₁⟩:=get _ h₁
  obtain ⟨b,y,bL,ly,hby,wy,ey,e₂⟩:=get _ h₂
  obtain ⟨c,z,cL,lz,cz,wz,ez,e₃⟩:=get _ h₃
  have str:∀{S R:Finset Vec} {m w:Vec},S≠R→S={l,m}→R.card=2→S.card=2 →
      l∈R→R=pencil L w→m∈L→(∀k∈L,0≤ sg C k*(k ⬝ᵥ w)) →
      0<sg C m*(m ⬝ᵥ w):=by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q=>ne ?_))
    · intro h; have:=sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e,insert_subset_iff,singleton_subset_iff]
      exact ⟨lR,eR ▸ mem_pencil.2 ⟨mL,q⟩⟩
  have c₁:=(mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂:=(mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃:=(mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁:=(mem_filter.1 h₁).2
  have l₂:=(mem_filter.1 h₂).2
  have l₃:=(mem_filter.1 h₃).2
  have ay:=str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az:=str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx:=str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz:=str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx:=str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy:=str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p,q,r,nz,rel⟩:=dep (good.1 l hl) lx ly lz
  have ra:q*(sg C a*(a ⬝ᵥ y))+r*(sg C a*(a ⬝ᵥ z))=0:=by
    linear_combination sg C a*rel a - sg C a*p*ax
  have rb:p*(sg C b*(b ⬝ᵥ x))+r*(sg C b*(b ⬝ᵥ z))=0:=by
    linear_combination sg C b*rel b - sg C b*q*hby
  have rc:p*(sg C c*(c ⬝ᵥ x))+q*(sg C c*(c ⬝ᵥ y))=0:=by
    linear_combination sg C c*rel c - sg C c*r*cz
  have two:∀{s t u v:ℝ},0<u→0<v→s*u+t*v=0 →
      (0<s→t<0)∧(s<0→0<t)∧(s=0→t=0):=by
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
    8≤((T L).filter (S∈dbl L ·)).card:=by
  have good:=arr.good
  obtain ⟨_,x,x0,e⟩:=mem_vertices.1 hS
  obtain ⟨k,kL,kx⟩:∃k∈L,k ⬝ᵥ x≠0:=by
    by_contra n
    push Not at n
    have eq:S=L:=by rw [e]; exact filter_true_of_mem n
    obtain ⟨l,hl⟩:=arr.nonempty
    have h:(vertices L).filter (l∈·)⊆{S}:=by
      intro R hR
      obtain ⟨n,y,_,rfl⟩:=mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have:=card_le_card h
    have:=arr.four l hl
    simp at *; omega
  let F:Vec→Finset (Finset Vec):=fun y =>
    S.powerset.image fun R=>(L.filter fun j=>0<j ⬝ᵥ y)∪R
  have hF:∀y:Vec,y≠0→S=pencil L y →
      (F y).card=4∧F y⊆(T L).filter (S∈dbl L ·):=by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn,card_powerset,c]
      · rfl
      intro R hR Q hQ eq
      have key:∀R∈S.powerset,((L.filter fun j=>0<j ⬝ᵥ y)∪R)∩S=R:=by
        intro R hR
        ext j
        simp only [mem_inter,mem_union,mem_filter]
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
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d:S∈dbl L ((L.filter fun j=>0<j ⬝ᵥ y)∪R):=by
        refine mem_dbl.2 ⟨c,y,y0,ey,fun j hj=>?_⟩
        by_cases h:j∈(L.filter fun j=>0<j ⬝ᵥ y)∪R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have:=hR h; rw [ey,mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have:¬ 0<j ⬝ᵥ y:=fun q=>h (mem_union_left _ (mem_filter.2 ⟨hj,q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d,d⟩
  obtain ⟨a₁,b₁⟩:=hF x x0 e
  obtain ⟨a₂,b₂⟩:=hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis:Disjoint (F x) (F (-x)):=by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R,hR,rfl⟩:=mem_image.1 h
    obtain ⟨Q,hQ,eq⟩:=mem_image.1 h'
    have kS:∀R∈S.powerset,k∉R:=fun R hR h=>by
      have:=mem_powerset.1 hR h; rw [e,mem_pencil] at this; exact kx this.2
    have:=congrArg (k∈·) eq
    simp only [mem_union,mem_filter,kL,true_and,kS R hR,kS Q hQ,or_false,dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have:=card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis,a₁,a₂] at this
  exact this
lemma sides {L:Finset Vec} (arr:Arrangement L) {l:Vec} (hl:l∈L) :
    ((T L).filter (fl · l∈T L)).card≤4*((vertices L).filter (l∈·)).card:=by
  have ne:(L.erase l).Nonempty:=by
    by_contra n
    rw [not_nonempty_iff_eq_empty,erase_eq_empty_iff] at n
    have e:L={l}:=n.resolve_left (ne_empty_of_mem hl)
    have h:=arr.four l hl
    obtain ⟨S,hS⟩:=card_pos.1 (by omega:0<((vertices L).filter (l∈·)).card)
    obtain ⟨n,x,_,rfl⟩:=mem_vertices.1 (mem_filter.1 hS).1
    have:=card_le_card (filter_subset (fun k:Vec=>k ⬝ᵥ x=0) L)
    have c:L.card=1:=by rw [e,card_singleton]
    change 2≤(L.filter fun k:Vec=>k ⬝ᵥ x=0).card at n
    omega
  have h:=line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L),insert_erase hl] at h
  have sub:(T L).filter (fl · l∈T L) ⊆
      topes (L.erase l) (K l)∪(topes (L.erase l) (K l)).image (insert l):=by
    intro C hC
    obtain ⟨hC,hD⟩:=mem_filter.1 hC
    obtain ⟨s,x,hx⟩:=mem_T.1 hC
    obtain ⟨_,y,hy⟩:=mem_T.1 hD
    have Z:C.erase l∈topes (L.erase l) (K l):=by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l*(l ⬝ᵥ y)) • x+(sg C l*(l ⬝ᵥ x)) • y,?_,fun k hk=>?_⟩
      · rw [mem_K,sg_fl]; simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
      · obtain ⟨kl,kL⟩:=mem_erase.1 hk
        rw [sg_congr (D:=C) (by simp [kl])]
        have a:=mul_pos (hy l hl) (hx k kL)
        have b:=hy k kL
        rw [sg_fl_ne C kl] at b
        have b:=mul_pos (hx l hl) b
        simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
        linarith
    by_cases c:l∈C
    · exact mem_union_right _ (mem_image.2 ⟨_,Z,insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact mem_union_left _ Z
  have a:=card_le_card sub
  have b:=card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c:=card_image_le (s:=topes (L.erase l) (K l)) (f:=insert l)
  omega
noncomputable def send (L C:Finset Vec) (l:Vec):ℕ :=
  if (walls L C).card=3∧deg L C l=2 then 1 else 0
lemma handshake {L C:Finset Vec} (good:Good L) (hC:C∈T L) :
    ∑l∈walls L C,deg L C l=2*(dbl L C).card:=by
  simp only [deg,card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hS=>?_
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C:Finset Vec} {l:Vec} (h:deg L C l=2) :
    ∃m n,l≠m∧l≠n∧m≠n∧{l,m}∈dbl L C∧{l,n}∈dbl L C:=by
  obtain ⟨S,R,ne,e⟩:=card_eq_two.1 h
  have get:∀S∈(dbl L C).filter (l∈·),∃m,l≠m∧S={l,m}∧{l,m}∈dbl L C:=by
    intro S h
    obtain ⟨h,lS⟩:=mem_filter.1 h
    obtain ⟨m,hm⟩:=card_eq_one.1
      (by rw [card_erase_of_mem lS,(mem_dbl.1 h).1]:(S.erase l).card=1)
    have eS:S={l,m}:=by rw [← hm,insert_erase lS]
    exact ⟨m,(mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm,eS,eS ▸ h⟩
  obtain ⟨m,lm,eS,hm⟩:=get S (by rw [e]; simp)
  obtain ⟨n,ln,eR,hn⟩:=get R (by rw [e]; simp)
  exact ⟨m,n,lm,ln,fun q=>ne (by rw [eS,eR,q]),hm,hn⟩
lemma across {L C:Finset Vec} (good:Good L) (hC:C∈T L) {l:Vec} (hl:l∈walls L C)
    (h:send L (fl C l) l=1) :
    ∃m n,l≠m∧l≠n∧m≠n∧{l,m}∈dbl L C∧{l,n}∈dbl L C ∧
      m∈walls L C∧n∈walls L C∧walls L (fl C l)={l,m,n}:=by
  have q:(walls L (fl C l)).card=3∧deg L (fl C l) l=2:=by
    by_contra n; simp [send,n] at h
  obtain ⟨m,n,lm,ln,mn,hm,hn⟩:=nbrs (deg_fl L C l ▸ q.2)
  have hD:=(mem_walls.1 hl).2
  refine ⟨m,n,lm,ln,mn,hm,hn,dbl_walls good hC hm (by simp),dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a:=dbl_walls good hD (dbl_fl hm (by simp:l∈({l,m}:Finset Vec)))
    have b:=dbl_walls good hD (dbl_fl hn (by simp:l∈({l,n}:Finset Vec)))
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1,card_eq_three.2 ⟨l,m,n,lm,ln,mn,rfl⟩]
lemma adjacent {L C:Finset Vec} (arr:Arrangement L) (hC:C∈T L) (four:(walls L C).card=4)
    {a c:Vec} (ha:a∈walls L C) (hc:c∈walls L C) (ac:a≠c)
    (sa:send L (fl C a) a=1) (sc:send L (fl C c) c=1):{a,c}∈dbl L C:=by
  by_contra no
  have cB:(((walls L C).erase a).erase c).card=2:=by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm,hc⟩),card_erase_of_mem ha,four]
  refine blocked (A:={a,c}) (B:=((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl=>?_) fun b hb=>?_
  · simp only [mem_insert,mem_singleton,mem_erase]; tauto
  · have go:∀{a c:Vec},a∈walls L C→send L (fl C a) a=1→{a,c}∉dbl L C →
        ∀l∈walls L (fl C a),l=a∨(l≠a∧l≠c∧l∈walls L C):=by
      intro a c ha sa no l hl
      obtain ⟨m,n,am,an,_,hm,hn,wm,wn,e⟩:=across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm,fun q=>no (q ▸ hm),wm⟩
      · exact Or.inr ⟨an.symm,fun q=>no (q ▸ hn),wn⟩
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha,fun l hl=>(go ha sa no l hl).imp_right fun h=>?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc,fun l hl=>(go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h=>?_⟩
      simp only [mem_erase]; tauto

theorem cell {L C:Finset Vec} (arr:Arrangement L) (hC:C∈T L) :
    (dbl L C).card+∑ l∈walls L C,send L (fl C l) l+14 ≤
      5*(walls L C).card+∑ l∈walls L C,send L C l:=by
  have good:=arr.good
  have three:3≤(walls L C).card:=by
    by_contra n
    exact blocked (A:=∅) (B:=walls L C) arr hC (by simp) (by omega) (fun _ h=>Or.inr h)
      (by simp)
  have H:=handshake good hC
  have dl:∀l∈walls L C,deg L C l≤2:=fun l hl=>deg_le good C (mem_walls.1 hl).1
  have recv:∀l,send L (fl C l) l≤ if deg L C l=2 then 1 else 0:=by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R:=sum_le_sum (s:=walls L C) fun l _=>recv l
  have E₁:∑ l∈walls L C,deg L C l ≤
      ∑l∈walls L C,(1+if deg L C l=2 then 1 else 0) :=
    sum_le_sum fun l hl=>by have:=dl l hl; split_ifs <;> omega
  have E₂:∑ l∈walls L C,2*(if deg L C l=2 then 1 else 0)≤∑ l∈walls L C,deg L C l :=
    sum_le_sum fun l _=>by split_ifs <;> omega
  have E₃:∑ l∈walls L C,(if deg L C l=2 then 1 else 0)≤∑ _l∈walls L C,1 :=
    sum_le_sum fun l _=>by split_ifs <;> omega
  rw [sum_add_distrib,← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄:=sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri:(walls L C).card=3
  · have s:∑ l∈walls L C,send L C l=∑ l∈walls L C,if deg L C l=2 then 1 else 0 :=
      sum_congr rfl fun l _=>by simp [send,tri]
    have r:∑ l∈walls L C,send L (fl C l) l=0:=by
      refine sum_eq_zero fun l hl=>?_
      by_contra n
      have one:send L (fl C l) l=1:=by
        have:=recv l; split_ifs at this <;> omega
      obtain ⟨m,k,lm,lk,mk,_,_,wm,wk,e⟩:=across good hC hl one
      refine blocked (A:={l}) (B:=(walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl,tri]) (fun j hj=>?_) fun a ha=>?_
      · simp only [mem_singleton,mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl,fun j hj=>?_⟩
        rw [e] at hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm,wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm,wk⟩)
    omega
  by_cases quad:(walls L C).card=4
  · suffices (dbl L C).card+∑ l∈walls L C,send L (fl C l) l≤6 by omega
    by_contra big
    have d4:(dbl L C).card=4:=by omega
    have card:∑ l∈walls L C,send L (fl C l) l =
        ((walls L C).filter fun l=>send L (fl C l) l=1).card:=by
      rw [card_filter]
      refine sum_congr rfl fun l _=>?_
      have:=recv l; split_ifs at*<;> omega
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=two_lt_card.1
      (by omega:2<((walls L C).filter fun l=>send L (fl C l) l=1).card)
    rw [mem_filter] at ha hb hc
    have hab:=adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac:=adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc:=adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S,hS,nS⟩:=exists_mem_notMem_of_card_lt_card
      (s:={{a,b},{a,c},{b,c}}) (t:=dbl L C) (by
        have:=card_le_three (a:=({a,b}:Finset Vec)) (b:={a,c}) (c:={b,c}); omega)
    simp only [mem_insert,mem_singleton,not_or] at nS
    have c2:=(mem_dbl.1 hS).1
    have full:∀{p q r:Vec},p∈walls L C→q≠r→p≠q→p≠r→{p,q}∈dbl L C →
        {p,r}∈dbl L C→S≠{p,q}→S≠{p,r}→p∉S:=by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have:=dl p hp
      have:({{p,q},{p,r},S}:Finset (Finset Vec))⊆(dbl L C).filter (p∈·):=by
        intro R hR
        simp only [mem_insert,mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have:=card_le_card this
      rw [card_eq_three.2 ⟨_,_,_,fun h=>?_,n₁.symm,n₂.symm,rfl⟩] at this
      · unfold deg at *; omega
      · have:q∈({p,r}:Finset Vec):=h ▸ (by simp)
        simp only [mem_insert,mem_singleton] at this
        exact this.elim pq.symm qr
    have na:=full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb:=full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc:=full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub:S⊆(((walls L C).erase a).erase b).erase c:=by
      intro k hk
      simp only [mem_erase]
      exact ⟨fun e=>nc (e ▸ hk),fun e=>nb (e ▸ hk),fun e=>na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have:=card_le_card sub
    rw [card_erase_of_mem (by simp [mem_erase,ac.symm,bc.symm,hc.1]),
      card_erase_of_mem (by simp [mem_erase,ab.symm,hb.1]),card_erase_of_mem ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix

theorem faceInequality:FaceInequality:=by
  intro L arr
  have good:=arr.good
  have loc:=sum_le_sum fun C (hC:C∈T L)=>cell arr hC
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at loc
  have swap:∑ C∈T L,∑ l∈walls L C,send L (fl C l) l =
      ∑C∈T L,∑ l∈walls L C,send L C l:=by
    simp only [walls,sum_filter]
    rw [sum_comm,sum_comm (s:=T L)]
    refine sum_congr rfl fun l _=>?_
    rw [← sum_filter,← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _=>fl_fl _ _) (fun _ _=>fl_fl _ _)
      fun _ _=>rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2,by rw [fl_fl]; exact hC.1⟩
  have E:(T L).card=_:=euler arr.nonempty good
  have W:∑ C∈T L,(walls L C).card≤4*∑ S∈vertices L,S.card:=by
    calc _=∑ l∈L,((T L).filter (fl · l∈T L)).card:=by
          simp only [walls,card_filter]; exact sum_comm
      _≤∑ l∈L,4*((vertices L).filter (l∈·)).card:=sum_le_sum fun l hl=>sides arr hl
      _=_:=by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS=>?_
          obtain ⟨_,x,_,rfl⟩:=mem_vertices.1 hS
          rw [← card_filter,filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x⊆L from filter_subset _ _)]
  have D:8*((vertices L).filter (·.card=2)).card≤∑ C∈T L,(dbl L C).card:=by
    calc _=∑ S∈(vertices L).filter (·.card=2),8:=by
          rw [sum_const,smul_eq_mul,mul_comm]
      _≤∑ S∈(vertices L).filter (·.card=2),((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum fun S hS=>eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _≤∑ S∈vertices L,((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _=_:=by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _=>?_
          rw [← card_filter,filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C⊆vertices L from filter_subset _ _)]
  have V:∑ S∈vertices L,(S.card - 1)+(vertices L).card=∑ S∈vertices L,S.card:=by
    rw [card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl fun S hS=>Nat.sub_add_cancel (by have:=(mem_vertices.1 hS).1; omega)
  have key:∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) =
      7*(vertices L).card - 2*((∑ S∈vertices L,S.card:ℕ):ℤ)
        - 2*(((vertices L).filter (·.card=2)).card:ℤ):=by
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
    (hl:l ⬝ᵥ x=0) (hm:m ⬝ᵥ x=0) (k:Vec):k ⬝ᵥ x=0↔k ⬝ᵥ (l ⨯₃ m)=0:=by
  have nc:=crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z:x ⨯₃ (l ⨯₃ m)=0:=by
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
    (ly:l∈pencil L y) (my:m∈pencil L y):pencil L x=pencil L y:=by
  simp only [pencil,mem_filter] at lx mx ly my
  have ind:=dis l lx.1 m mx.1 ne
  exact filter_congr fun k _=>(zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm

theorem pencil_vertex {L:Finset Vec} {x:Vec} (nx:x≠0) (two:2≤(pencil L x).card) :
    pencil L x∈vertices L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),two,x,nx,rfl⟩

theorem joined {L:Finset Vec} (dis:Distinct L) {l m:Vec} (hl:l∈L) (hm:m∈L)
    (ne:l≠m):∃S∈vertices L,l∈S∧m∈S:=by
  have a:l∈pencil L (l ⨯₃ m):=mem_filter.mpr ⟨hl,dot_self_cross l m⟩
  have b:m∈pencil L (l ⨯₃ m):=mem_filter.mpr ⟨hm,dot_cross_self l m⟩
  exact ⟨_,pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l,a,m,b,ne⟩),a,b⟩

theorem pair_count {L:Finset Vec} (dis:Distinct L) :
    ∑S∈vertices L,S.card*S.card≤ L.card*L.card - L.card+∑ S∈vertices L,S.card:=by
  have d:(vertices L:Set (Finset Vec)).PairwiseDisjoint offDiag:=by
    intro S hS T hT ne
    refine disjoint_left.mpr fun p ps pt=>ne ?_
    obtain ⟨_,_,x,nx,rfl⟩:=mem_filter.mp hS
    obtain ⟨_,_,y,ny,rfl⟩:=mem_filter.mp hT
    rw [mem_offDiag] at ps pt
    exact XMGascaBudget.pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub:(vertices L).biUnion offDiag⊆L.offDiag:=by
    intro p hp
    obtain ⟨S,hS,hp⟩:=mem_biUnion.mp hp
    have s:=mem_powerset.mp (mem_filter.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1,s hp.2.1,hp.2.2⟩
  have c:=card_le_card sub
  rw [card_biUnion d,offDiag_card] at c
  have e:∑ S∈vertices L,S.card*S.card =
      ∑S∈vertices L,S.offDiag.card+∑ S∈vertices L,S.card:=by
    rw [← sum_add_distrib]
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

theorem lineForm_node (u:Equation) (p:Point):lineForm u ⬝ᵥ nodeForm p=0↔through u p:=by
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
    ∑S∈vertices L,weight S.card+14+L.card≤ L.card*L.card:=by
  have size:∀S∈vertices L,2≤ S.card∧S.card≤8:=by
    intro S hS
    obtain ⟨_,two,x,nx,rfl⟩:=mem_filter.mp hS
    exact ⟨two,cap x nx⟩
  have arr:Arrangement L:=by
    refine ⟨card_pos.mp (by omega),fun l hl=>?_,dis,fun l hl=>?_⟩
    · obtain ⟨m,hm,ne⟩:=exists_mem_ne (by omega:1<L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub:L.erase l⊆((vertices L).filter fun S=>l∈S).biUnion (·.erase l):=by
        intro m hm
        obtain ⟨ne,hm⟩:=mem_erase.mp hm
        obtain ⟨S,hS,ls,ms⟩:=joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,ls⟩,mem_erase.mpr ⟨ne,ms⟩⟩
      have c:=(card_le_card sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS=>by
        have:=size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f:=face L arr
  have e:2*∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) +
      ∑S∈vertices L,(weight S.card:ℤ)+∑ S∈vertices L,(S.card:ℤ) =
      ∑S∈vertices L,(S.card:ℤ)*S.card:=by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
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
    ∑i∈I,weight (f i).card≤∑ S∈V,weight S.card:=by
  have e:∑ i∈I,weight (f i).card =
      ∑i∈I.filter (fun i=>2≤(f i).card),weight (f i).card:=by
    refine (sum_filter_of_ne fun i _ ne=>?_).symm
    by_contra lt
    have:(f i).card<2:=not_le.mp lt
    generalize (f i).card=j at this ne
    interval_cases j <;> exact ne (by decide)
  have im:∑ S∈(I.filter fun i=>2≤(f i).card).image f,weight S.card =
      ∑i∈I.filter (fun i=>2≤(f i).card),weight (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e,← im]
  refine sum_le_sum_of_subset fun S hS=>?_
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end XMGascaBudget
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix

theorem through_eight {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    (S:Finset (Finset Point))
    (good:∀l∈S,IsLine A l∧x∈l∧5≤ l.card) :
    S.card≤8:=by
  have dis:(S:Set (Finset Point)).PairwiseDisjoint (fun l=>l.erase x):=by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro y hy gy
    have e:=(good a ha).1.overlap (good b hb).1 ne
    exact (mem_erase.mp hy).1 ((card_le_one.mp e) y
      (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp gy).2⟩)
      x (mem_inter.mpr ⟨(good a ha).2.1,(good b hb).2.1⟩))
  have sub:(S.biUnion fun l=>l.erase x)⊆A.erase x:=by
    intro y hy
    obtain ⟨l,hl,hy⟩:=mem_biUnion.mp hy
    obtain ⟨ne,m⟩:=mem_erase.mp hy
    exact mem_erase.mpr ⟨ne,(good l hl).1.sub m⟩
  have k:=card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem hx,h.1] at k
  have low:∀l∈S,4≤(l.erase x).card:=by
    intro l hl
    rw [card_erase_of_mem (good l hl).2.1]
    have:=(good l hl).2.2
    omega
  have v:=sum_le_sum low
  rw [sum_const,smul_eq_mul] at v
  omega

theorem dual_eight {A:Finset Point} (h:IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card) :
    (∀p∈A,valency T p≤8) ∧
    (∑ p∈A,weight (valency T p))+14+T.card≤ T.card*T.card:=by
  have ex:∀l:Finset Point,∃v:Vec,l∈T→∀p∈A,v ⬝ᵥ nodeForm p=0↔p∈l:=by
    intro l
    by_cases hl:l∈T
    · obtain ⟨u,_,e⟩:=(good l hl).1
      refine ⟨lineForm u,fun _ p hp=>?_⟩
      rw [lineForm_node,e,lineSet,mem_filter,and_iff_right hp]
    · exact ⟨0,fun k=>absurd k hl⟩
  choose v hv using ex
  have ind:∀l∈T,∀k∈T,l≠k→LinearIndependent ℝ ![v l,v k]:=by
    intro l hl k hk ne
    have key:∀l∈T,∀k∈T,l≠k→∀a b:ℝ,a • v l+b • v k=0→b=0:=by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap:=(good l hl).1.overlap (good k hk).1 ne
      have low:=(good l hl).2
      have sub:l⊆l∩k:=by
        intro p hp
        refine mem_inter.mpr ⟨hp,?_⟩
        have pa:=(good l hl).1.sub hp
        have s:=congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct,smul_dotProduct,zero_dotProduct,(hv l hl p pa).mpr hp,
          smul_zero,zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have:=card_le_card sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z=>⟨key k hk l hl ne.symm b a (by rwa [add_comm]),key l hl k hk ne a b z⟩
  have inj:Set.InjOn v T:=by
    intro l hl k hk e
    by_contra ne
    have i:=ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁:=0) (a₂:=1) rfl) (by decide)
  have dis:Distinct (T.image v):=by
    intro a ha b hb ne
    obtain ⟨l,hl,rfl⟩:=mem_image.mp ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    exact ind l hl k hk fun e=>ne (congrArg v e)
  have size:(T.image v).card=T.card:=card_image_of_injOn inj
  have pen:∀x,(pencil (T.image v) x).card=(T.filter fun l=>v l ⬝ᵥ x=0).card:=by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl=>(mem_filter.mp hl).1)
  have node:∀p∈A,(pencil (T.image v) (nodeForm p)).card=valency T p:=by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl=>hv l hl p hp)
  have seven:∀p∈A,valency T p≤8:=fun p hp=>through_eight h hp _ fun l hl=>by
    obtain ⟨hl,pl⟩:=mem_filter.mp hl
    exact ⟨(good l hl).1,pl,(good l hl).2⟩
  have w:=weightedEight XMGascaArr.faceInequality dis (by omega) (by
    intro x nx
    by_cases d:∃l∈T,∃k∈T,l≠k∧v l ⬝ᵥ x=0∧v k ⬝ᵥ x=0∧∃p,p∈l∧p∈k
    · obtain ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩:=d
      have pa:=(good l hl).1.sub pl
      have e:pencil (T.image v) x=pencil (T.image v) (nodeForm p) :=
        XMGascaBudget.pencil_unique dis nx (nodeForm_ne p) (fun e=>ne (inj hl hk e))
          (mem_filter.mpr ⟨mem_image_of_mem v hl,lx⟩) (mem_filter.mpr ⟨mem_image_of_mem v hk,kx⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hl,(hv l hl p pa).mpr pl⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hk,(hv k hk p pa).mpr pk⟩)
      rw [e,node p pa]
      exact seven p pa
    · have pd:((T.filter fun l=>v l ⬝ᵥ x=0:Finset _) :
          Set (Finset Point)).PairwiseDisjoint id:=by
        intro l hl k hk ne
        obtain ⟨hl,lx⟩:=mem_filter.mp hl
        obtain ⟨hk,kx⟩:=mem_filter.mp hk
        exact disjoint_left.mpr fun p pl pk=>d ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩
      have c:=card_le_card (biUnion_subset.mpr fun l hl =>
        (good l (mem_filter.mp hl).1).1.sub:(T.filter fun l=>v l ⬝ᵥ x=0).biUnion id⊆A)
      rw [card_biUnion pd,h.1] at c
      have low:=sum_le_sum (s:=T.filter fun l=>v l ⬝ᵥ x=0)
        (fun l hl=>(good l (mem_filter.mp hl).1).2)
      rw [sum_const,smul_eq_mul] at low
      rw [pen]
      simp only [id_eq] at c
      omega)
  have i:=indexedEight (I:=A) (f:=fun p=>pencil (T.image v) (nodeForm p))
    (V:=vertices (T.image v)) (fun p _ two=>pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e=>by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l,hl,k,hk,lk⟩:=one_lt_card.mp two
      have other:∀m∈T,p∈m→q∈m:=by
        intro m hm pm
        have a:v m∈pencil (T.image v) (nodeForm p) :=
          mem_filter.mpr ⟨mem_image_of_mem v hm,(hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mem_filter.mp a).2
      obtain ⟨hl,pl⟩:=mem_filter.mp hl
      obtain ⟨hk,pk⟩:=mem_filter.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mem_inter.mpr ⟨pl,pk⟩) q (mem_inter.mpr ⟨other l hl pl,other k hk pk⟩)))
  rw [sum_congr rfl fun p hp=>by rw [node p hp]] at i
  rw [size] at w
  exact ⟨seven,by omega⟩
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem tangent_twelve {A:Finset Point} (h:IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card) :
    12*(∑ l∈T,l.card)+14+T.card≤ T.card*T.card+1224 ∧
    (12*(∑ l∈T,l.card)+14+T.card=T.card*T.card+1224 →
      ∀p∈A,valency T p=4∨valency T p=5):=by
  obtain ⟨cap,face⟩:=dual_eight h good many
  have total:∑ x∈A,valency T x=∑ l∈T,l.card:=by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l hl).1.sub)
  have bound (p) (hp:p∈A):12*valency T p≤34+weight (valency T p):=by
    have b:=cap p hp
    generalize valency T p=j at *
    interval_cases j <;> decide
  constructor
  · have s:=sum_le_sum bound
    rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at s
    omega
  · intro e p hp
    by_contra! bad
    have strict:12*valency T p<34+weight (valency T p):=by
      have b:=cap p hp
      generalize valency T p=j at bad b ⊢
      interval_cases j <;> first | decide | omega
    have s:=sum_lt_sum bound ⟨p,hp,strict⟩
    rw [← mul_sum,total,sum_add_distrib,sum_const,h.1,smul_eq_mul] at s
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
      ∀p∈A,valency (C∪E∪F) p=4∨valency (C∪E∪F) p=5):=by
  intro d N
  have good:∀l∈C∪E∪F,IsLine A l∧5≤ l.card:=by
    intro l hl
    rcases mem_union.mp hl with h1|h1
    · rcases mem_union.mp h1 with h2|h2
      · exact car l h2
      · exact ⟨(six l h2).1,by rw [(six l h2).2.1]; decide⟩
    · exact ⟨(five l h1).1,(five l h1).2.1.ge⟩
  have ce:Disjoint C E:=disjoint_left.mpr fun l hl el=>(six l el).2.2 hl
  have cf:Disjoint (C∪E) F:=by
    apply disjoint_left.mpr
    intro l hl fl
    rcases mem_union.mp hl with l1|l2
    · exact (five l fl).2.2 l1
    · have:=(five l fl).2.1
      have:=(six l l2).2.1
      omega
  have sn:(C∪E∪F).card=d:=by
    rw [card_union_of_disjoint cf,card_union_of_disjoint ce,many]
  have ss:(∑ l∈C∪E∪F,l.card)=N:=by
    have a:(∑ l∈E,l.card)=6*E.card:=by
      rw [sum_congr rfl (g:=fun _=>6) (fun l hl=>(six l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
    have b:(∑ l∈F,l.card)=5*F.card:=by
      rw [sum_congr rfl (g:=fun _=>5) (fun l hl=>(five l hl).2.1),
        sum_const,smul_eq_mul,mul_comm]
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
      ∀p∈A,valency (C∪E∪F) p=4∨valency (C∪E∪F) p=5):=by
  have run (i j:ℕ) (le:i≤ E.card) (lf:j≤ F.card) (lo:3≤ i+j) :
      12*(120+t+6*i+5*j)+14+(20+i+j)≤(20+i+j)*(20+i+j)+1224:=by
    obtain ⟨U,u,us⟩:=exists_subset_card_eq le
    obtain ⟨V,v,vs⟩:=exists_subset_card_eq lf
    have a:=(extend_rich h car many (E:=U) (F:=V)
      (fun l hl=>six l (u hl)) (fun l hl=>five l (v hl)) (by omega)).1
    rwa [us,vs,total] at a
  have test (n:ℕ) (lo:3≤ n) (len:E.card≤ n) (le:n≤ E.card+F.card) :
      12*(120+t+E.card+5*n)+14+(20+n)≤(20+n)*(20+n)+1224:=by
    have a:=run E.card (n-E.card) le_rfl (by omega) (by omega)
    rw [show 20+E.card+(n-E.card)=20+n by omega] at a
    omega
  have m:E.card≤5:=by
    by_contra! no
    have:=run 6 0 (by omega) (by omega) (by decide)
    omega
  have s:t+E.card≤6:=by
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
open scoped Classical

theorem inc_paid (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0):=by
  have w:12*(c+b)+2*((4-(c+b))+((c+b)-5))≤34+weight (c+b):=by
    generalize c+b=d at cap ⊢
    interval_cases d <;> decide
  split_ifs <;> grind
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical

theorem inc_family_bound {A U:Finset Point}
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ua:U⊆A) (grid:∀R∈G,(R.biUnion id∩U).card≤24) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    (∀p∈A,3≤ valency (G.biUnion id) p) ∧
    (∀p∈Z,4≤ valency (G.biUnion id) p) ∧
    3*U.card+(U∩Z).card≤96:=by
  intro Z
  let v (p:Point):=(G.filter fun R=>p∈R.biUnion id).card
  have car (p:Point):v p≤ valency (G.biUnion id) p:=by
    unfold v valency
    rw [filter_biUnion,card_biUnion]
    · rw [card_filter]
      refine sum_le_sum fun R _=>?_
      split
      · rename_i mem
        obtain ⟨l,hl,pl⟩:=mem_biUnion.mp mem
        exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,pl⟩⟩
      · exact Nat.zero_le _
    · intro R hr Q hq ne
      exact (sep R hr Q hq ne).mono (filter_subset ..) (filter_subset ..)
  have low (p) (hp:p∈A):3+(if p∈Z then 1 else 0)≤ v p:=by
    let W:=G.filter fun R=>p∉R.biUnion id
    have cnt:v p+W.card=4:=(card_filter_add_card_filter_not ..).trans g
    have miss (R) (hr:R∈W):p∈A \ R.biUnion id:=mem_sdiff.mpr ⟨hp,(mem_filter.mp hr).2⟩
    split
    · rename_i pz
      have e:W=∅:=eq_empty_of_forall_notMem fun R hr =>
        (mem_sdiff.mp pz).2 (mem_biUnion.mpr ⟨R,(mem_filter.mp hr).1,miss R hr⟩)
      rw [e,card_empty] at cnt
      omega
    have s:W.card≤1:=by
      refine card_le_one.mpr fun R hr Q hq=>?_
      by_contra ne
      exact disjoint_left.mp (apart R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 ne)
        (miss R hr) (miss Q hq)
    omega
  refine ⟨fun p hp=>le_trans (by have:=low p hp; omega:3≤ v p) (car p),?_,?_⟩
  · intro p hp
    have:=low p (mem_sdiff.mp hp).1
    rw [if_pos hp] at this
    exact this.trans (car p)
  · have bound:=sum_le_sum fun p hp=>low p (ua hp)
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter] at bound
    have all:∑ p∈U,v p=∑ R∈G,(R.biUnion id∩U).card:=by
      unfold v
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R _=>?_
      rw [← sum_filter]
      rw [filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,inter_comm]
    simp only [sum_const,smul_eq_mul,mul_one,all] at bound
    have total:=sum_le_sum grid
    rw [sum_const,smul_eq_mul,g] at total
    omega
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end
end


section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
    {E:Finset (Finset Point)}

theorem ext_pairs_def (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:Z=A \ G.biUnion (fun R=>A \ R.biUnion id))
    (ee:E=linesOf A 6 \ G.biUnion id) (ne:E.card=5) :
    ((G.biUnion id ×ˢ E).filter (fun p=>Disjoint p.1 p.2)).card+(∑ t∈E,(t∩Z).card)≤10:=by
  have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  let C:=G.biUnion id
  have many:C.card=20:=by
    unfold C
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>5) fun R hR=>(good R hR).2.1,
      sum_const,smul_eq_mul,g]
  have extL (t) (ht:t∈E):IsLine A t∧t.card=6∧t∉C:=by
    rw [ee] at ht
    obtain ⟨mem,no⟩:=mem_sdiff.mp ht
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,no⟩
  obtain ⟨base,zbase,_⟩:=inc_family_bound (A:=A) (U:=∅) g sep apart
    (empty_subset _) (by simp)
  rw [← core] at zbase
  have low (t) (ht:t∈E):18+(t∩Z).card≤∑ l∈C,(l∩t).card:=by
    have vals (x) (hx:x∈t):3+(if x∈Z then 1 else 0)≤ valency C x:=by
      split
      · exact zbase x ‹x∈Z›
      · exact base x ((extL t ht).1.sub hx)
    have v:=sum_le_sum vals
    unfold valency at v
    rw [sum_add_distrib,sum_const,smul_eq_mul,(extL t ht).2.1,← sum_filter,
      filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,FourFam.occ] at v
    exact v
  have h:=sum_le_sum low
  rw [sum_add_distrib,sum_const,smul_eq_mul,ne,sum_comm] at h
  have upper:∑ p∈C ×ˢ E,(p.1∩p.2).card+((C ×ˢ E).filter
      (fun p=>Disjoint p.1 p.2)).card≤(C ×ˢ E).card:=by
    rw [card_filter,← sum_add_distrib,card_eq_sum_ones]
    refine sum_le_sum fun p hp=>?_
    obtain ⟨hl,ht⟩:=mem_product.mp hp
    split
    · rename_i d
      rw [disjoint_iff_inter_eq_empty.mp d,card_empty]
    · obtain ⟨R,hr,r⟩:=mem_biUnion.mp hl
      have n:p.1≠p.2:=fun e=>(extL p.2 ht).2.2 (e ▸ hl)
      exact ((good R hr).1 p.1 r).overlap (extL p.2 ht).1 n
  rw [sum_product,card_product,many,ne] at upper
  change (∑ l∈C,∑ t∈E,(l∩t).card)+((C ×ˢ E).filter (fun p=>Disjoint p.1 p.2)).card≤20*5 at upper
  change ((C ×ˢ E).filter (fun p=>Disjoint p.1 p.2)).card+(∑ t∈E,(t∩Z).card)≤10
  omega
end OMA.S_g_gasca_maeztu_7.XM
end


section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
noncomputable def busy (L C:Finset Vec) :=
  (walls L C).filter fun a=>send L (fl C a) a=1
noncomputable def quiet (L C:Finset Vec) :=
  (walls L C).filter fun a=>send L (fl C a) a≠1

theorem busy_sum (L C:Finset Vec) :
    ∑l∈walls L C,send L (fl C l) l=(busy L C).card:=by
  unfold busy
  rw [card_filter]
  refine sum_congr rfl fun l _=>?_
  unfold send
  split <;> simp

theorem no_three_receivers (arr:Arrangement L) (hc:C∈T L)
    (four:(walls L C).card=4):(busy L C).card≤2:=by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hcc,ab,ac,bc⟩:=two_lt_card.mp big
  obtain ⟨ha,sa⟩:=mem_filter.mp ha
  obtain ⟨hb,sb⟩:=mem_filter.mp hb
  obtain ⟨hc',sc⟩:=mem_filter.mp hcc
  have mab:=adjacent arr hc four ha hb ab sa sb
  have mac:=adjacent arr hc four ha hc' ac sa sc
  have mbc:=adjacent arr hc four hb hc' bc sb sc
  have less:({a,b,c}:Finset Vec).card<(walls L C).card:=by
    rw [four]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨k,hk,miss⟩:=exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at miss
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
  have ay:0<sg C a*(a ⬝ᵥ y):=by
    refine lt_of_le_of_ne (hy a al) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have:=sg_sq C a
      simp [n] at this
    intro n
    have m:a∈pencil L y:=mem_pencil.mpr ⟨al,n⟩
    simp [← ey,ab,ac] at m
  have cab:=dbl_walls arr.good ga (dbl_fl mab (by simp:a∈({a,b}:Finset Vec)))
  have cac:=dbl_walls arr.good ga (dbl_fl mac (by simp:a∈({a,c}:Finset Vec)))
  have eq:walls L (fl C a)={a,b,c}:=by
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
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
    simp only [mem_insert,mem_singleton] at hl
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
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
def tight (L C:Finset Vec):Prop :=
  (dbl L C).card+∑ l∈walls L C,send L (fl C l) l+14 =
    5*(walls L C).card+∑ l∈walls L C,send L C l

theorem shape (arr:Arrangement L) (hC:C∈T L) (eq:tight L C) :
    ((walls L C).card=3∧(∑ l∈walls L C,send L C l)≤1) ∨
    ((walls L C).card=4∧(busy L C).card=2 ∧
      ∀l∈walls L C,deg L C l=2):=by
  unfold tight at eq
  have good:=arr.good
  have three:3≤(walls L C).card:=by
    by_contra n
    exact blocked (A:=∅) (B:=walls L C) arr hC (by simp) (by omega) (fun _ h=>Or.inr h)
      (by simp)
  have H:=handshake good hC
  have dl:∀l∈walls L C,deg L C l≤2:=fun l hl=>deg_le good C (mem_walls.1 hl).1
  have recv:∀l,send L (fl C l) l≤ if deg L C l=2 then 1 else 0:=by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R:=sum_le_sum (s:=walls L C) fun l _=>recv l
  have E₁:∑ l∈walls L C,deg L C l ≤
      ∑l∈walls L C,(1+if deg L C l=2 then 1 else 0) :=
    sum_le_sum fun l hl=>by have:=dl l hl; split_ifs <;> omega
  have E₂:∑ l∈walls L C,2*(if deg L C l=2 then 1 else 0)≤∑ l∈walls L C,deg L C l :=
    sum_le_sum fun l _=>by split_ifs <;> omega
  have E₃:∑ l∈walls L C,(if deg L C l=2 then 1 else 0)≤∑ _l∈walls L C,1 :=
    sum_le_sum fun l _=>by split_ifs <;> omega
  rw [sum_add_distrib,← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄:=sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri:(walls L C).card=3
  · have s:∑ l∈walls L C,send L C l=∑ l∈walls L C,if deg L C l=2 then 1 else 0 :=
      sum_congr rfl fun l _=>by simp [send,tri]
    have r:∑ l∈walls L C,send L (fl C l) l=0:=by
      refine sum_eq_zero fun l hl=>?_
      by_contra n
      have one:send L (fl C l) l=1:=by
        have:=recv l; split_ifs at this <;> omega
      obtain ⟨m,k,lm,lk,mk,_,_,wm,wk,e⟩:=across good hC hl one
      refine blocked (A:={l}) (B:=(walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl,tri]) (fun j hj=>?_) fun a ha=>?_
      · simp only [mem_singleton,mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl,fun j hj=>?_⟩
        rw [e] at hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm,wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm,wk⟩)
    exact Or.inl ⟨tri,by omega⟩
  right
  have four:(walls L C).card=4:=by omega
  have lim:=no_three_receivers arr hC four
  rw [busy_sum] at eq
  refine ⟨four,by omega,?_⟩
  intro l hl
  by_contra ne
  have s:=sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sum_const,smul_eq_mul] at s
  omega
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem quad_data (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (hc:C∈T L) (four:(walls L C).card=4) :
    (quiet L C).card=2∧(quiet L C)∈dbl L C ∧
    ∀a∈walls L C,deg L C a=2:=by
  obtain ⟨_,small,degs⟩:=(shape arr hc (all C hc)).resolve_left (by omega)
  have sum:(busy L C).card+(quiet L C).card=4 :=
    (card_filter_add_card_filter_not ..).trans four
  have q:(quiet L C).card=2:=by omega
  refine ⟨q,?_,degs⟩
  have dd:(dbl L C).card=4:=by
    have:=handshake arr.good hc
    rw [sum_congr rfl degs,sum_const,smul_eq_mul,four] at this
    omega
  have both:busy L C∈dbl L C:=by
    obtain ⟨a,b,ne,e⟩:=card_eq_two.mp small
    obtain ⟨ha,sa⟩:=mem_filter.mp (show a∈busy L C by rw [e];simp)
    obtain ⟨hb,sb⟩:=mem_filter.mp (show b∈busy L C by rw [e];simp)
    rw [e]
    exact adjacent arr hc four ha hb ne sa sb
  by_contra no
  have lower (S) (hs:S∈dbl L C):1≤(S∩busy L C).card:=by
    by_contra! zero
    apply no
    have sub:S⊆quiet L C:=by
      intro l hl
      have w:=dbl_walls arr.good hc hs hl
      exact mem_filter.mpr ⟨w,fun e=>(not_lt_of_ge (card_pos.mpr
        ⟨l,mem_inter.mpr ⟨hl,mem_filter.mpr ⟨w,e⟩⟩⟩)) zero⟩
    rwa [← eq_of_subset_of_card_le sub (by rw [q,(mem_dbl.mp hs).1])]
  have v:=sum_lt_sum lower ⟨_,both,by rw [inter_self,small]; decide⟩
  rw [sum_const,smul_eq_mul,mul_one,dd,← FourFam.occ] at v
  change 4<∑ l∈busy L C,deg L C l at v
  rw [sum_congr (show busy L C=busy L C from rfl) (g:=fun _=>2) fun l hl=>degs l (mem_filter.mp hl).1,
    sum_const,smul_eq_mul,small] at v
  omega

theorem quiet_next (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (hc:C∈T L) (four:(walls L C).card=4)
    {l:Vec} (hl:l∈quiet L C):fl C l∈T L∧(walls L (fl C l)).card=4:=by
  obtain ⟨w,n⟩:=mem_filter.mp hl
  have d:=(quad_data arr all hc four).2.2 l w
  have h:=(mem_walls.mp w).2
  refine ⟨h,?_⟩
  rcases shape arr h (all _ h) with ⟨t,_⟩|⟨b,_⟩
  · exact False.elim (n (by simp [send,t,deg_fl,d]))
  exact b

theorem quiet_same (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (hc:C∈T L) (four:(walls L C).card=4)
    {l:Vec} (hl:l∈quiet L C):quiet L C=quiet L (fl C l):=by
  obtain ⟨h,d⟩:=quiet_next arr all hc four hl
  obtain ⟨q,mem,_⟩:=quad_data arr all hc four
  obtain ⟨r,_,deg'⟩:=quad_data arr all h d
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro k hk
  have w:=dbl_walls arr.good h (dbl_fl mem hl) hk
  refine mem_filter.mpr ⟨w,?_⟩
  intro sent
  by_cases kl:k=l
  · subst k
    simp [fl_fl,send,four] at sent
  let D:=fl (fl C l) k
  have hd:D∈T L:=(mem_walls.mp w).2
  have tri:(walls L D).card=3:=by
    unfold send at sent
    split at sent
    · rename_i t
      exact t.1
    contradiction
  have wl:l∈walls L D:=dbl_walls arr.good hd (dbl_fl (dbl_fl mem hl) hk) hl
  have wk:k∈walls L D:=dbl_walls arr.good hd (dbl_fl (dbl_fl mem hl) hk) hk
  have comm:fl D l=fl C k:=by
    unfold D
    ext i
    simp only [mem_fl]
    grind
  obtain ⟨g,b⟩:=quiet_next arr all hc four hk
  have dl:=(quad_data arr all g b).2.2 l (by
    rw [← comm]
    exact mem_walls.mpr ⟨(mem_walls.mp wl).1,by rwa [fl_fl]⟩)
  rw [← comm,deg_fl] at dl
  have lsent:send L D l=1:=by simp [send,tri,dl]
  have small:=((shape arr hd (all _ hd)).resolve_right (by omega)).2
  have inc:({k,l}:Finset Vec)⊆walls L D:=by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨wk,wl⟩
  have z:=(sum_le_sum_of_subset (f:=send L D) inc).trans small
  change send L D k=1 at sent
  rw [sum_pair kl,sent,lsent] at z
  omega
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem flips (C:Finset Vec) (a b:Vec):fl (fl C a) b=fl (fl C b) a:=by
  ext i
  simp only [mem_fl]
  grind

theorem changes (C:Finset Vec) (a:Vec):C≠fl C a:=by
  intro eq
  have t:=congrArg (a∈·) eq
  simp [mem_fl] at t

theorem diff (C:Finset Vec) {a b:Vec} (ne:a≠b):fl C a≠fl C b:=by
  intro eq
  have t:=congrArg (a∈·) eq
  simp [mem_fl,ne] at t

theorem orbit_four (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (U:Finset (Finset Vec)) (quads:∀D∈U,D∈T L∧(walls L D).card=4)
    (stable:∀D∈U,∀a∈quiet L D,fl D a∈U):4∣U.card:=by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨C,hc⟩
    · simp
    obtain ⟨cc,four⟩:=quads C hc
    obtain ⟨a,b,ab,e⟩:=card_eq_two.mp (quad_data arr all cc four).1
    have a0:a∈quiet L C:=by rw [e];simp
    have b0:b∈quiet L C:=by rw [e];simp
    have ca:=stable C hc a a0
    have cb:=stable C hc b b0
    have qa:=(quiet_same arr all cc four a0).symm.trans e
    have qb:=(quiet_same arr all cc four b0).symm.trans e
    have b1:b∈quiet L (fl C a):=by rw [qa];simp
    have cab:=stable _ ca b b1
    have qab:=(quiet_same arr all (quads _ ca).1 (quads _ ca).2 b1).symm.trans qa
    let W:=({C,fl C a,fl C b,fl (fl C a) b}:Finset (Finset Vec))
    have sub:W⊆U:=by
      simp only [W,insert_subset_iff,singleton_subset_iff]
      exact ⟨hc,ca,cb,cab⟩
    have ca':C≠fl (fl C a) b:=by
      intro eq
      have h:=congrArg (fun D=>fl D b) eq
      simp only [fl_fl] at h
      exact diff C ab h.symm
    have cb':fl C b≠fl (fl C a) b:=by
      rw [flips]
      exact changes (fl C b) a
    have size:W.card=4:=by
      simp [W,changes,diff C ab,ca',cb']
    have closed:∀D∈W,∀k∈quiet L D,fl D k∈W:=by
      intro D hd k hk
      simp only [W,mem_insert,mem_singleton] at hd
      rcases hd with h|h|h|h <;> subst D <;>
        simp only [e,qa,qb,qab,mem_insert,mem_singleton] at hk <;>
        rcases hk with v|v <;> subst k <;>
        simp only [W,mem_insert,mem_singleton] <;> grind [fl_fl,flips]
    have ss:U \ W ⊂ U:=by
      refine ⟨sdiff_subset,fun h=>?_⟩
      exact (mem_sdiff.mp (h hc)).2 (by simp [W])
    have rest:=ih (U \ W) ss (fun D h=>quads D (mem_sdiff.mp h).1) (by
      intro D h k hk
      obtain ⟨m,n⟩:=mem_sdiff.mp h
      refine mem_sdiff.mpr ⟨stable D m k hk,fun h'=>n ?_⟩
      have f:=quiet_same arr all (quads _ m).1 (quads _ m).2 hk
      have:=closed _ h' k (f ▸ hk)
      rwa [fl_fl] at this)
    have:=card_le_card sub
    rw [card_sdiff_of_subset sub] at rest
    omega
end XMGascaArr.Face
end
end


section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem opp_sign (C:Finset Vec) {k:Vec} (hk:k∈L) :
    sg (L \ C) k=-sg C k:=by
  by_cases ck:k∈C <;> simp [sg,hk,ck]

theorem opp_opp (sub:C⊆L):L \ (L \ C)=C:=by
  ext k
  by_cases ck:k∈C
  · simp [ck,sub ck]
  · simp [ck]

theorem opp_mem (hC:C∈T L):L \ C∈T L:=by
  obtain ⟨_,x,hx⟩:=mem_T.mp hC
  refine mem_T.mpr ⟨sdiff_subset,-x,?_⟩
  intro k hk
  rw [opp_sign C hk,dotProduct_neg,neg_mul_neg]
  exact hx k hk

theorem opp_fl (C:Finset Vec) {l:Vec} (hl:l∈L) :
    fl (L \ C) l=L \ fl C l:=by
  ext k
  by_cases e:k=l
  · subst k
    simp [mem_fl,hl]
  · simp [mem_fl,e]

theorem opp_walls (sub:C⊆L):walls L (L \ C)=walls L C:=by
  ext l
  rw [mem_walls,mem_walls]
  refine and_congr_right fun hl=>?_
  rw [opp_fl C hl]
  exact ⟨fun h=>by
    have z:=opp_mem h
    rwa [opp_opp (fl_sub sub hl)] at z,opp_mem⟩

theorem opp_dbl_sub (L C:Finset Vec):dbl L C⊆dbl L (L \ C):=by
  intro S hs
  obtain ⟨two,x,nx,rfl,hx⟩:=mem_dbl.mp hs
  refine mem_dbl.mpr ⟨two,-x,neg_ne_zero.mpr nx,?_,?_⟩
  · ext k
    simp only [mem_pencil,dotProduct_neg,neg_eq_zero]
  · intro k hk
    rw [opp_sign C hk,dotProduct_neg,neg_mul_neg]
    exact hx k hk

theorem opp_dbl (sub:C⊆L):dbl L (L \ C)=dbl L C:=by
  refine Subset.antisymm ?_ (opp_dbl_sub L C)
  have h:=opp_dbl_sub L (L \ C)
  rwa [opp_opp sub] at h

theorem opp_send (sub:C⊆L) (l:Vec):send L (L \ C) l=send L C l:=by
  unfold send deg
  rw [opp_walls sub,opp_dbl sub]

theorem opp_quiet (sub:C⊆L):quiet L (L \ C)=quiet L C:=by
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
open Finset
open scoped Classical Matrix
variable {L:Finset Vec}

theorem quad_eight (arr:Arrangement L) (all:∀D∈T L,tight L D)
    (big:3≤ L.card) :
    8∣((T L).filter fun C=>(walls L C).card=4).card:=by
  have pick (Q:Finset Vec):∃l:Vec,Q.card=2→l∈L∧l∉Q:=by
    by_cases q:Q.card=2
    · have n:¬ L⊆Q:=fun h=>by have:=card_le_card h; omega
      obtain ⟨l,m,u⟩:=not_subset.mp n
      exact ⟨l,fun _=>⟨m,u⟩⟩
    · exact ⟨0,fun w=>absurd w q⟩
  choose k hk using pick
  let U:=(T L).filter fun C=>(walls L C).card=4
  let P (C:Finset Vec):=k (quiet L C)∈C
  have rep (C) (hC:C∈U):k (quiet L C)∈L∧k (quiet L C)∉quiet L C:=by
    obtain ⟨c,f⟩:=mem_filter.mp hC
    exact hk _ (quad_data arr all c f).1
  have stable:∀C∈U.filter P,∀a∈quiet L C,fl C a∈U.filter P:=by
    intro C hc a ha
    obtain ⟨u,p⟩:=mem_filter.mp hc
    obtain ⟨c,f⟩:=mem_filter.mp u
    refine mem_filter.mpr ⟨mem_filter.mpr (quiet_next arr all c f ha),?_⟩
    unfold P
    rw [← quiet_same arr all c f ha]
    exact mem_fl.mpr (Or.inl ⟨p,fun e=>(rep C u).2 (e.symm ▸ ha)⟩)
  have four:4∣(U.filter P).card :=
    orbit_four arr all _ (fun _ h=>mem_filter.mp (mem_filter.mp h).1) stable
  have sub (C) (hc:C∈U):C⊆L:=(mem_T.mp (mem_filter.mp hc).1).1
  have opp (C) (hc:C∈U):L \ C∈U∧(P (L \ C)↔¬ P C):=by
    obtain ⟨c,f⟩:=mem_filter.mp hc
    refine ⟨mem_filter.mpr ⟨opp_mem c,(congrArg card (opp_walls (sub C hc))).trans f⟩,?_⟩
    unfold P
    rw [opp_quiet (sub C hc),mem_sdiff,and_iff_right (rep C hc).1]
  have eq:(U.filter P).card=(U.filter fun C=>¬ P C).card:=by
    rw [card_eq_sum_ones,card_eq_sum_ones]
    refine sum_nbij' (L \ ·) (L \ ·) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
    · intro C hc
      obtain ⟨m,p⟩:=mem_filter.mp hc
      exact mem_filter.mpr ⟨(opp C m).1,fun h=>(opp C m).2.mp h p⟩
    · intro C hc
      obtain ⟨m,p⟩:=mem_filter.mp hc
      exact mem_filter.mpr ⟨(opp C m).1,(opp C m).2.mpr p⟩
    · exact fun C h=>opp_opp (sub C (mem_filter.mp h).1)
    · exact fun C h=>opp_opp (sub C (mem_filter.mp h).1)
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
      8∣(2*((vertices L).filter (·.card=2)).card+1 - (vertices L).card):=by
  have good:=arr.good
  have loc:=sum_le_sum fun C (hC:C∈T L)=>cell arr hC
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at loc
  have swap:∑ C∈T L,∑ l∈walls L C,send L (fl C l) l =
      ∑C∈T L,∑ l∈walls L C,send L C l:=by
    simp only [walls,sum_filter]
    rw [sum_comm,sum_comm (s:=T L)]
    refine sum_congr rfl fun l _=>?_
    rw [← sum_filter,← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _=>fl_fl _ _) (fun _ _=>fl_fl _ _)
      fun _ _=>rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2,by rw [fl_fl]; exact hC.1⟩
  have E:(T L).card=_:=euler arr.nonempty good
  have W:∑ C∈T L,(walls L C).card≤4*∑ S∈vertices L,S.card:=by
    calc _=∑ l∈L,((T L).filter (fl · l∈T L)).card:=by
          simp only [walls,card_filter]; exact sum_comm
      _≤∑ l∈L,4*((vertices L).filter (l∈·)).card:=sum_le_sum fun l hl=>sides arr hl
      _=_:=by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS=>?_
          obtain ⟨_,x,_,rfl⟩:=mem_vertices.1 hS
          rw [← card_filter,filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x⊆L from filter_subset _ _)]
  have D:8*((vertices L).filter (·.card=2)).card≤∑ C∈T L,(dbl L C).card:=by
    calc _=∑ S∈(vertices L).filter (·.card=2),8:=by
          rw [sum_const,smul_eq_mul,mul_comm]
      _≤∑ S∈(vertices L).filter (·.card=2),((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum fun S hS=>eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _≤∑ S∈vertices L,((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _=_:=by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _=>?_
          rw [← card_filter,filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C⊆vertices L from filter_subset _ _)]
  have V:∑ S∈vertices L,(S.card - 1)+(vertices L).card=∑ S∈vertices L,S.card:=by
    rw [card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl fun S hS=>Nat.sub_add_cancel (by have:=(mem_vertices.1 hS).1; omega)
  have key:∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) =
      7*(vertices L).card - 2*((∑ S∈vertices L,S.card:ℕ):ℤ)
        - 2*(((vertices L).filter (·.card=2)).card:ℤ):=by
    rw [card_filter,card_eq_sum_ones]
    push_cast
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun S hS=>?_
    have:=(mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key] at eq
  have all:∀C∈T L,tight L C:=by
    intro C hc
    have le:=cell arr hc
    unfold tight
    by_contra no
    have s:=sum_lt_sum (fun C (hC:C∈T L)=>cell arr hC)
      ⟨C,hc,lt_of_le_of_ne le no⟩
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at s
    omega
  have four:=quad_eight arr all big
  have count:∑ C∈T L,(walls L C).card =
      3*(T L).card+((T L).filter fun C=>(walls L C).card=4).card:=by
    rw [card_filter,mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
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
      8∣(2*((vertices L).filter (·.card=2)).card+1 - (vertices L).card)):=by
  have size:∀S∈vertices L,2≤ S.card∧S.card≤8:=by
    intro S hS
    obtain ⟨_,two,x,nx,rfl⟩:=mem_filter.mp hS
    exact ⟨two,cap x nx⟩
  have arr:Arrangement L:=by
    refine ⟨card_pos.mp (by omega),fun l hl=>?_,dis,fun l hl=>?_⟩
    · obtain ⟨m,hm,ne⟩:=exists_mem_ne (by omega:1<L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub:L.erase l⊆((vertices L).filter fun S=>l∈S).biUnion (·.erase l):=by
        intro m hm
        obtain ⟨ne,hm⟩:=mem_erase.mp hm
        obtain ⟨S,hS,ls,ms⟩:=joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,ls⟩,mem_erase.mpr ⟨ne,ms⟩⟩
      have c:=(card_le_card sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS=>by
        have:=size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f:=faceInequality L arr
  have e:2*∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) +
      ∑S∈vertices L,(weight S.card:ℤ)+∑ S∈vertices L,(S.card:ℤ) =
      ∑S∈vertices L,(S.card:ℤ)*S.card:=by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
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
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
noncomputable def gap (E:Finset (Finset Point)) (a:Finset Point):ℕ :=
  (E.filter fun t=>Disjoint a t).card

end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem normal {l:Finset Point} (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (cov:∀x∈A,IsCover A x (S x)) (hl:IsLine A l) (lo:5≤ l.card) (sz:l.card≤6) :
    (users A S l).card≤7:=by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,n⟩:=short_caps gc cov hl (by omega) (Or.inl ⟨sz,many⟩)
  have v:=full.2
  have size:l.card=6:=by
    by_contra k
    have two:W.card=4∨W.card=5:=by omega
    rcases two with c|c
    · have z:=low W full.1 c.le
      rw [c] at v
      unfold tri at v
      omega
    · rw [c] at n
      unfold tri at n
      omega
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=3:=by omega
    have n:=sum_le_sum (s:=W.erase l) (g:=fun _=>7)
      (fun a ha=>(full.1 a (mem_erase.mp ha).2).le cap)
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,c] at n
    have u:(W.biUnion id).card≤∑ t∈W,t.card:=card_biUnion_le
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=4:=by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega

theorem normal_core (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (cov:∀x∈A,IsCover A x (S x))
    (fam:∀R∈G,DenseFamily A R)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (force:∀R∈G,∀y∈A \ R.biUnion id,R⊆S y)
    (core:∀R∈G,Z⊆R.biUnion id)
    (ac:a∈G.biUnion id) (size:a.card≠7):(users A S a∩Z).card≤1:=by
  obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
  have line:=(fam R hr).2.1 a ar
  have c:=line.le cap
  have s:=normal gc cap low cov line ((priv R hr a ar).trans (card_le_card sdiff_subset)) (by omega)
  have six:(A \ R.biUnion id).card=6:=by
    rw [card_sdiff_of_subset (fam R hr).sub,(fam R hr).2.2,gc.1]
  have inc:A \ R.biUnion id⊆users A S a :=
    fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force R hr y hy ar⟩
  have dis:Disjoint (A \ R.biUnion id) (users A S a∩Z) :=
    disjoint_left.mpr fun _ h k=>(mem_sdiff.mp h).2 (core R hr (mem_inter.mp k).2)
  have:=card_le_card (union_subset inc (show users A S a∩Z⊆users A S a from inter_subset_left))
  rw [card_union_of_disjoint dis,six] at this
  omega

end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {A Z K:Finset Point} {E R Q:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {S:Point→Finset (Finset Point)}
namespace Residual

theorem row_bound {l:Finset Point} (hl:IsLine A l)
    (lines:∀t∈R,IsLine A t) (outside:l∉R) :
    (l∩R.biUnion id).card≤ R.card:=by
  have sub:l∩R.biUnion id⊆R.biUnion (fun t=>l∩t):=by
    intro p hp
    obtain ⟨pl,pr⟩:=mem_inter.mp hp
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨pl,pa⟩⟩
  have le (a) (ha:a∈R):(l∩a).card≤1 :=
    hl.overlap (lines a ha) (fun e=>outside (e.symm ▸ ha))
  simpa using ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum le)

theorem trans_count {Y:Finset Point} {k:ℕ} (sub:Y⊆E.biUnion id)
    (lim:∀t∈E,(t∩Y).card≤ k) :
    Y.card≤ E.card*k:=by
  have hit:Y⊆E.biUnion (fun t=>t∩Y):=by
    intro p hp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp (sub hp)
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨pt,hp⟩⟩
  simpa [smul_eq_mul] using ((card_le_card hit).trans card_biUnion_le).trans (sum_le_sum lim)
end Residual
namespace Residual

theorem intersection_cost (gc:IsGC 7 A) {x y:Point} (xa:x∈A) (ya:y∈A)
    (xy:x≠y) (cx:IsCover A x R) (cy:IsCover A y Q) :
    34≤((R∩Q).biUnion id).card+(7 - (R∩Q).card)*(7 - (R∩Q).card):=by
  let T:=R∩Q
  let L:=R \ T
  let D:=Q \ T
  have nd:D.card=7 - T.card:=by
    unfold D
    rw [card_sdiff_of_subset (show T⊆Q from inter_subset_right),cy.1]
  have nl:L.card=7 - T.card:=by
    unfold L
    rw [card_sdiff_of_subset (show T⊆R from inter_subset_left),cx.1]
  have rem:(A.erase x).erase y⊆T.biUnion id∪(L.biUnion id∩D.biUnion id):=by
    intro p hp
    obtain ⟨py,px⟩:=mem_erase.mp hp
    by_cases h:p∈T.biUnion id
    · exact mem_union_left _ h
    have p1:p∈R.biUnion id:=by rw [cx.2.2]; exact px
    have p2:p∈Q.biUnion id:=by rw [cy.2.2]; exact mem_erase.mpr ⟨py,(mem_erase.mp px).2⟩
    obtain ⟨r,hr,pr⟩:=mem_biUnion.mp p1
    obtain ⟨q,hq,pq⟩:=mem_biUnion.mp p2
    have rn:r∉T:=fun rt=>h (mem_biUnion.mpr ⟨r,rt,pr⟩)
    have qn:q∉T:=fun qt=>h (mem_biUnion.mpr ⟨q,qt,pq⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hr,rn⟩,pr⟩,
      mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qn⟩,pq⟩⟩)
  have upper:(L.biUnion id∩D.biUnion id).card≤ L.card*D.card:=by
    refine trans_count inter_subset_left ?_
    intro t ht
    have q:t∉D:=by
      intro td
      exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp td).1⟩)
    have u:=row_bound (cx.2.1 t (mem_sdiff.mp ht).1)
      (fun l hl=>cy.2.1 l (mem_sdiff.mp hl).1) q
    exact (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans u
  have a:=(card_le_card rem).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,ya⟩),card_erase_of_mem xa,gc.1] at a
  rw [nl,nd] at upper
  exact a.trans (Nat.add_le_add_left upper _)
end Residual
end
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset FourGrid
open scoped Classical
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)} {D:Finset (Finset Point)}

theorem selected_row_one (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a→IsLine X b→IsLine X c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀y∈X \ D.biUnion id,D⊆S y)
    (small:∀l∈D,l.card=7→(l∩Z).card≤1)
    (mass:(∑ l∈D,l.card)≤30) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2 →
    t≤6∧(t=6→k=1∧∃b∈D,∃l∈D,f l=5∧(Z.filter fun x=>l∈S x)⊆b):=by
  intro k f t k2
  have per:(∑ l∈D,l.card)≤31:=by omega
  let e:=(∑ l∈D,l.card) - 30
  have ds:D.biUnion id⊆X:=by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card=6:=by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id):=by
    obtain ⟨s,sl,sc⟩:=cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl=>(lines l hl).le cap)
      (fun W wd=>low W (fun l hl=>lines l (wd hl)))
      (fun a ha b hb c hc=>flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu=>(lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):=thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card=7):(Z∩l).card≤1:=by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):=And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x) :=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):=(lines l hl).sub
  have ne:e≤1:=by unfold e; omega
  have total:(∑ l∈D,l.card)≤(D.biUnion id).card+e:=by
    rw [full]; unfold e; omega
  let U:=D.filter fun a=>a.card=6∧∃x∈Z,a∈S x
  let K:=D.filter fun b=>b.card=7
  have cost:(1≤ k→U.card≤1+e)∧(2≤ k→U.card≤ e) ∧
      (3≤ k→U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5→f l=0)∧(l.card=6→f l≤1) ∧
      (l.card=7→f l≤5) :=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K⊆D:=filter_subset _ _
  have ud:U⊆D:=filter_subset _ _
  have kc:K.card=k:=rfl
  have short (l) (hl:l∈D) :
      f l≤(if l∈U then 1 else 0)+(if l∈K then f l else 0):=by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:=(lines l hl).le cap
    have n:=min l hl
    have six:l.card≠7:=fun eq=>seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five:l.card=5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card=6:=by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses:t≤ U.card+∑ l∈K,f l:=by
    have s:=sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l)≤ k*5:=by
    have s:=sum_le_sum (s:=K) (g:=fun _=>5)
      (fun l hl=>(fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6+f l≤(users X S l).card:=by
    have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l :=
      union_subset (fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n:=card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have e0:e=0:=by unfold e; omega
  by_cases zero:k=0
  · have m:=card_le_card ud
    omega
  by_cases one:k=1
  · obtain ⟨l,eqK⟩:=card_eq_one.mp (kc.trans one)
    obtain ⟨ld,seven⟩:=mem_filter.mp (show l∈K by rw [eqK];simp)
    have uone:=cost.1 one.ge
    have dom:=(fs l ld).2.2 seven
    rw [eqK,sum_singleton] at totalUses
    refine ⟨by omega,?_⟩
    intro many
    refine ⟨one,?_⟩
    have ll:=usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩:=pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x=>l∈S x)⊆b∩Z:=by
      intro x hx
      obtain ⟨xz,u⟩:=mem_filter.mp hx
      have xu:x∈users X S l:=mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:=mem_biUnion.mp (zd xz)
      have same:c=b:=by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    exact ⟨b,(mem_erase.mp hb).2,l,ld,by omega,incl.trans inter_subset_left⟩
  have two:k=2:=by omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:=mem_filter.mp (show b∈K by rw [eq];simp)
  have u:=cost.2.1 two.ge
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  by_cases dj:Disjoint a b
  · have fa':f a≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb':f b≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    omega
  have p:=FourGrid.charges (singleton_subset_iff.mpr ad) (by
    intro t ht
    obtain rfl:=mem_singleton.mp ht
    exact ⟨b,bd,by simp [Ne.symm ab],dj⟩)
  rw [card_singleton] at p
  omega
end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point→Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem limit22 {G:Finset (Finset (Finset Point))}
    (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,∀l∈R,IsLine A l)
    (dis:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (shape:∀R∈G,R.card=5)
    (core:∀R∈G,Z⊆R.biUnion id)
    (rare:∀l∈G.biUnion id,l.card=7→(l∩Z).card≤1)
    (many:4≤((G.biUnion id).filter fun l=>l.card=7).card)
    (big:23≤∑ x∈Z,(S x∩G.biUnion id).card)
    (row:∀D∈G,
      let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
      let t:=∑ l∈D,f l
      t≤6∧(t=6→(D.filter fun l=>l.card=7).card=1∧∃b∈D,∃l∈D,f l=5∧(Z.filter fun x=>l∈S x)⊆b)) :
    False:=by
  let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
  let t:=fun D:Finset (Finset Point)=>∑ l∈D,f l
  let P:=G.filter fun D=>t D=6
  have eq:(∑ D∈G,t D)=∑ x∈Z,(S x∩G.biUnion id).card:=by
    have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=dis
    change (∑ D∈G,∑ l∈id D,f l)=_
    rw [← sum_biUnion pd]
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _=>?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  have low:3≤ P.card:=by
    have b (D) (hd:D∈G):t D≤5+(if t D=6 then 1 else 0):=by
      have k:t D≤6:=(row D hd).1
      split <;> omega
    have k:=sum_le_sum b
    rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_filter,eq] at k
    unfold P
    omega
  have pick (D) (hd:D∈P):∃b∈D,∃l∈D,
      f l=5∧(Z.filter fun x=>l∈S x)⊆b :=
    ((row D (mem_filter.mp hd).1).2 (mem_filter.mp hd).2).2
  choose! b bd l ld size inc using pick
  let V:=fun D=>Z.filter fun x=>l D∈S x
  have pair (D) (hd:D∈P) (Q) (hq:Q∈P) (n:D≠Q) :
      (V D∩V Q).card≤1 :=
    (card_le_card (inter_subset_inter (inc D hd) (inc Q hq))).trans
      ((fam D (mem_filter.mp hd).1 _ (bd D hd)).overlap
        (fam Q (mem_filter.mp hq).1 _ (bd Q hq))
        (fun e=>disjoint_left.mp (dis D (mem_filter.mp hd).1 Q (mem_filter.mp hq).1 n)
          (bd D hd) (e.symm ▸ bd Q hq)))
  obtain ⟨R,r⟩:=card_pos.mp (show 0<P.card by omega)
  have low':1<(P.erase R).card:=by rw [card_erase_of_mem r]; omega
  obtain ⟨Q,q',D,d',qd⟩:=one_lt_card.mp low'
  obtain ⟨qr,q⟩:=mem_erase.mp q'
  obtain ⟨dr,d⟩:=mem_erase.mp d'
  have rq:=qr.symm
  have rd:=dr.symm
  have ov:(V R∩(V Q∪V D)).card≤2:=by
    rw [inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (pair R r Q q rq) (pair R r D d rd))
  have cover:V R∪(V Q∪V D)=Z:=by
    apply eq_of_subset_of_card_le (union_subset (filter_subset ..)
      (union_subset (filter_subset ..) (filter_subset ..)))
    change Z.card≤(V R∪(V Q∪V D)).card
    have m:=pair Q q D d qd
    have a:=card_union_add_card_inter (V Q) (V D)
    have c:=card_union_add_card_inter (V R) (V Q∪V D)
    have vr:(V R).card=5:=size R r
    have vq:(V Q).card=5:=size Q q
    have vd:(V D).card=5:=size D d
    omega
  let K:=fun F:Finset (Finset Point)=>F.filter fun l=>l.card=7
  have single (F) (h:F∈P):(K F).card=1 :=
    ((row F (mem_filter.mp h).1).2 (mem_filter.mp h).2).1
  have extra:¬ K (G.biUnion id)⊆K R∪(K Q∪K D):=by
    intro h
    have z:=(card_le_card h).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le (K Q) (K D)) _))
    rw [single R r,single Q q,single D d] at z
    exact (by decide:¬ 4≤1+(1+1)) (many.trans z)
  obtain ⟨a,ak,no⟩:=not_subset.mp extra
  obtain ⟨ac,sa⟩:=mem_filter.mp ak
  obtain ⟨T,ht,at'⟩:=mem_biUnion.mp ac
  change a∈T at at'
  have hit (F) (h:F∈P) (notin:a∉K F):(a∩V F).Nonempty:=by
    have fg:=(mem_filter.mp h).1
    have ft:F≠T:=by
      intro e
      exact notin (mem_filter.mpr ⟨e.symm ▸ at',sa⟩)
    by_contra miss
    have sub:V F⊆(T.erase a).biUnion fun l=>V F∩l:=by
      intro x hx
      obtain ⟨l,lt,xl⟩:=mem_biUnion.mp (core T ht (mem_filter.mp hx).1)
      have n:l≠a:=fun e=>miss ⟨x,mem_inter.mpr ⟨e ▸ xl,hx⟩⟩
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨n,lt⟩,mem_inter.mpr ⟨hx,xl⟩⟩
    have step (l') (hl:l'∈T.erase a):(V F∩l').card≤1:=by
      have lt:=mem_of_mem_erase hl
      have ne:b F≠l':=fun e=>disjoint_left.mp (dis F fg T ht ft)
        (bd F h) (e.symm ▸ lt)
      exact (card_le_card (inter_subset_inter (inc F h) Subset.rfl)).trans
        ((fam F fg _ (bd F h)).overlap (fam T ht _ lt) ne)
    have z:=(card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 step)
    rw [card_erase_of_mem at',shape T ht] at z
    exact (by decide:¬ 5≤(5-1)*1) ((size F h).ge.trans z)
  simp only [mem_union,not_or] at no
  obtain ⟨x,xh⟩:=hit R r no.1
  obtain ⟨y,yh⟩:=hit Q q no.2.1
  obtain ⟨z,zh⟩:=hit D d no.2.2
  have take (F) {p} (hp:p∈a∩V F):p∈a∩Z :=
    mem_inter.mpr ⟨(mem_inter.mp hp).1,(mem_filter.mp (mem_inter.mp hp).2).1⟩
  have one:=card_le_one.mp (rare a ac sa)
  obtain rfl:=one x (take R xh) y (take Q yh)
  obtain rfl:=one x (take R xh) z (take D zh)
  have both:(V R∩V Q)∩(V R∩V D) |>.Nonempty:=⟨x,mem_inter.mpr
    ⟨mem_inter.mpr ⟨(mem_inter.mp xh).2,(mem_inter.mp yh).2⟩,
     mem_inter.mpr ⟨(mem_inter.mp xh).2,(mem_inter.mp zh).2⟩⟩⟩
  have bd1:=card_pos.mpr both
  have bd2:=card_union_add_card_inter (V R∩V Q) (V R∩V D)
  have hi:=pair R r Q q rq
  have hd:=pair R r D d rd
  have weak:=pair Q q D d qd
  have u:=card_union_add_card_inter (V R) (V Q∪V D)
  rw [cover,inter_union_distrib_left] at u
  have v:=card_union_add_card_inter (V Q) (V D)
  have vr:(V R).card=5:=size R r
  have vq:(V Q).card=5:=size Q q
  have vd:(V D).card=5:=size D d
  omega

theorem selected_cap22 (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine A t)→W.card≤4 →
      (W.biUnion id).card≤25)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,DenseFamily A R)
    (dis:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (cov:∀x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (core:∀D∈G,Z⊆D.biUnion id)
    (force:∀D∈G,∀x∈A \ D.biUnion id,D⊆S x)
    (rare:∀l∈G.biUnion id,l.card=7→(l∩Z).card≤1)
    (mass:(∑ D∈G,∑ l∈D,l.card)≤120)
    (two:∀D∈G,(((G.biUnion id).filter (fun l=>l.card=7))∩D).card≤2)
    (many:4≤((G.biUnion id).filter fun l=>l.card=7).card)
   :(∑ x∈Z,(S x∩G.biUnion id).card)≤22:=by
  by_contra! bad
  have big:23≤∑ x∈Z,(S x∩G.biUnion id).card:=by omega
  refine limit22 g zs (fun D hd=>(fam D hd).2.1) dis (fun R hr=>(fam R hr).1) core rare many big ?_
  intro D hd
  have per:(∑ l∈D,l.card)≤30:=by
    have row (Q) (hq:Q∈G.erase D):30≤∑ l∈Q,l.card :=
      (fam Q (mem_erase.mp hq).2).2.2.ge.trans card_biUnion_le
    have k:=sum_le_sum row
    rw [sum_const,smul_eq_mul,card_erase_of_mem hd,g] at k
    rw [← add_sum_erase _ _ hd] at mass
    omega
  have tiny:(D.filter fun l=>l.card=7).card≤2:=by
    refine (card_le_card ?_).trans (two D hd)
    intro l hl
    obtain ⟨ld,s⟩:=mem_filter.mp hl
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,ld⟩,s⟩,ld⟩
  obtain ⟨size,line,full⟩:=fam D hd
  exact selected_row_one gc cap flat low cov zx (core D hd) line size full (priv D hd)
    (force D hd) (fun l hl=>rare l (mem_biUnion.mpr ⟨D,hd,hl⟩)) per tiny
end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
noncomputable def holes (E:Finset (Finset Point)) (a:Finset Point) :=
  (E.filter fun t=>Disjoint a t).card

theorem holes_ub (sz:∀l∈E,l.card=6) (sub:F⊆E) (a:Finset Point) :
    (F.biUnion id \ a).card≤ F.card*5+holes E a:=by
  have cover:F.biUnion id \ a⊆F.biUnion fun t=>t \ a:=by
    intro p hp
    obtain ⟨m,pa⟩:=mem_sdiff.mp hp
    obtain ⟨t,tf,pt⟩:=mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨t,tf,mem_sdiff.mpr ⟨pt,pa⟩⟩
  have bound (t) (ht:t∈F):(t \ a).card≤5+(if Disjoint a t then 1 else 0):=by
    have h:=card_sdiff_add_card_inter t a
    rw [sz t (sub ht),inter_comm] at h
    split
    · omega
    · rename_i nd
      have i:(a∩t).card≠0:=fun e=>nd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      omega
  have b:=((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum bound)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at b
  exact b.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem holes_sum_cap {k:ℕ} (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤ k)
    (used:∀l∈C,0<holes E l→(Z.filter fun x=>l∈S x).card≤1) :
    (∑ x∈Z,∑ l∈S x∩C,holes E l)≤ k:=by
  have eq (x):(∑ l∈S x∩C,holes E l) =
      ∑l∈C,if l∈S x then holes E l else 0:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  have per (l) (hl:l∈C) :
      (∑ x∈Z,if l∈S x then holes E l else 0)≤ holes E l:=by
    rw [← sum_filter,sum_const,smul_eq_mul]
    by_cases pos:0<holes E l
    · exact (Nat.mul_le_mul_right _ (used l hl pos)).trans (by rw [one_mul])
    rw [Nat.eq_zero_of_not_pos pos,mul_zero]
  apply (sum_le_sum per).trans
  rw [card_filter,sum_product] at pairs
  unfold holes
  simp_rw [card_filter]
  exact pairs
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {a b:Finset Point} {F:Finset (Finset Point)}

theorem clean_upper {p:Point} (nf:F.card=2) (sz:∀l∈F,l.card=6)
    (sa:a.card=7) (sb:b.card=7) (pa:p∈a∩b) (common:∀l∈F,p∈l) :
    ((insert a (insert b F)).biUnion id).card≤23:=by
  let U:=F.biUnion id
  have sub:U⊆insert p (F.biUnion fun l=>l.erase p):=by
    intro x hx
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp hx
    by_cases e:x=p
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨l,hl,mem_erase.mpr ⟨e,xl⟩⟩)
  have row (l) (hl:l∈F):(l.erase p).card=5:=by
    rw [card_erase_of_mem (common l hl),sz l hl]
  have m:(F.biUnion fun l=>l.erase p).card≤∑ l∈F,(l.erase p).card:=card_biUnion_le
  rw [sum_congr rfl row,sum_const,smul_eq_mul,nf] at m
  have k:=(card_le_card sub).trans (card_insert_le ..)
  obtain ⟨l,hl⟩:=card_pos.mp (show 0<F.card by omega)
  have pu:p∈U:=mem_biUnion.mpr ⟨l,hl,common l hl⟩
  have h:=card_union_add_card_inter b U
  have j:=card_union_add_card_inter a (b∪U)
  have v:=card_pos.mpr (show (b∩U).Nonempty from ⟨p,mem_inter.mpr ⟨(mem_inter.mp pa).2,pu⟩⟩)
  have w:=card_pos.mpr (show (a∩(b∪U)).Nonempty from
    ⟨p,mem_inter.mpr ⟨(mem_inter.mp pa).1,mem_union_right _ pu⟩⟩)
  rw [biUnion_insert,biUnion_insert,id_eq,id_eq]
  change (a∪(b∪U)).card≤23
  omega
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z Y a b:Finset Point} {y z:Point} {E F D:Finset (Finset Point)}

theorem none_off (al:IsLine A a) (sa:a.card=7) (rare:(a∩Z).card≤1)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (fe:F⊆E) (points:∀l∈F,a∩l⊆Y) :
    1+F.card≤ Y.card+(a∩(A \ (E.biUnion id∪Z))).card:=by
  have sub:a∩E.biUnion id⊆Y∪(E \ F).biUnion (fun l=>a∩l):=by
    intro x hx
    obtain ⟨xa,xu⟩:=mem_inter.mp hx
    obtain ⟨l,le,xl⟩:=mem_biUnion.mp xu
    by_cases lf:l∈F
    · exact mem_union_left _ (points l lf (mem_inter.mpr ⟨xa,xl⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨le,lf⟩,mem_inter.mpr ⟨xa,xl⟩⟩)
  have row (l) (hl:l∈E \ F):(a∩l).card≤1:=by
    have le:=(mem_sdiff.mp hl).1
    have ls:=sz l le
    exact al.overlap (el l le) (by intro e; subst l; omega)
  have h:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum row)) _))
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset fe,ne] at h
  have k:=card_sdiff_add_card_inter a (E.biUnion id∪Z)
  rw [inter_union_distrib_left] at k
  have u:=card_union_le (a∩E.biUnion id) (a∩Z)
  have v:=card_le_card fe
  have eq:a∩(A \ (E.biUnion id∪Z))=a \ (E.biUnion id∪Z):=by
    rw [← inter_sdiff_assoc,inter_eq_left.mpr al.sub]
  rw [eq]
  omega

theorem none_cross (al:IsLine A a) (bl:IsLine A b) (ab:a≠b)
    (sa:a.card=7) (sb:b.card=7)
    (ra:(a∩Z).card≤1) (rb:(b∩Z).card≤1)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (fe:F⊆E) (de:D⊆E) (nf:F.card=2) (nd:D.card=2)
    (hy:y∈a∩b) (hz:z∈a)
    (fy:∀l∈F,y∈l) (dz:∀l∈D,z∈l)
    (small:(A \ (E.biUnion id∪Z)).card≤4):y=z:=by
  obtain ⟨ya,yb⟩:=mem_inter.mp hy
  have ax (l) (le:l∈E):(a∩l).card≤1:=by
    have:=sz l le
    exact al.overlap (el l le) (by intro e; subst l; omega)
  by_contra yz
  have dj:Disjoint F D:=disjoint_left.mpr fun l lf ld =>
    yz (card_le_one.mp (ax l (fe lf)) y (mem_inter.mpr ⟨ya,fy l lf⟩)
      z (mem_inter.mpr ⟨hz,dz l ld⟩))
  have ma:=none_off (Y:={y,z}) al sa ra ne el sz (union_subset fe de) (by
    intro l hl p hp
    apply mem_insert.mpr
    rcases mem_union.mp hl with lf|ld
    · exact Or.inl (card_le_one.mp (ax l (fe lf)) p hp y (mem_inter.mpr ⟨ya,fy l lf⟩))
    exact Or.inr (mem_singleton.mpr
      (card_le_one.mp (ax l (de ld)) p hp z (mem_inter.mpr ⟨hz,dz l ld⟩))))
  rw [card_union_of_disjoint dj,nf,nd,card_insert_of_notMem (by simpa using yz),card_singleton] at ma
  have mb:=none_off (Y:={y}) bl sb rb ne el sz fe (by
    intro l lf p hp
    have:=sz l (fe lf)
    have h:=bl.overlap (el l (fe lf)) (by intro e; subst l; omega)
    exact mem_singleton.mpr (card_le_one.mp h p hp y (mem_inter.mpr ⟨yb,fy l lf⟩)))
  rw [nf,card_singleton] at mb
  let T:=A \ (E.biUnion id∪Z)
  have noty:y∉T:=by
    obtain ⟨l,lf⟩:=card_pos.mp (show 0<F.card by omega)
    exact fun h=>(mem_sdiff.mp h).2 (mem_union_left _
      (mem_biUnion.mpr ⟨l,fe lf,fy l lf⟩))
  have dis:Disjoint (a∩T) (b∩T):=by
    refine disjoint_left.mpr fun x hx k=>?_
    have xy:=card_le_one.mp (al.overlap bl ab) x
      (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp k).1⟩) y hy
    exact noty (xy ▸ (mem_inter.mp hx).2)
  have m:((a∩T)∪(b∩T)).card≤4 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans small
  rw [card_union_of_disjoint dis] at m
  unfold T at m
  omega
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A a:Finset Point} {x y p:Point} {B D F:Finset (Finset Point)}

theorem clean_forced (cov:IsCover A x B) (fb:F⊆B) (nf:F.card=4)
    (shared:∀l∈F,p∈l) (al:IsLine A a) (sa:6≤ a.card) (pa:p∈a):a∈B:=by
  by_contra ab
  have one (l) (lb:l∈B):(a∩l).card≤1 :=
    al.overlap (cov.2.1 l lb) (fun e=>ab (e.symm ▸ lb))
  have sub:a.erase x⊆insert p ((B \ F).biUnion fun l=>a∩l):=by
    intro z hz
    obtain ⟨zx,za⟩:=mem_erase.mp hz
    have u:z∈B.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨zx,al.sub za⟩
    obtain ⟨l,lb,zl⟩:=mem_biUnion.mp u
    by_cases lf:l∈F
    · exact mem_insert.mpr (Or.inl (card_le_one.mp (one l lb) z (mem_inter.mpr ⟨za,zl⟩)
        p (mem_inter.mpr ⟨pa,shared l lf⟩)))
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,mem_inter.mpr ⟨za,zl⟩⟩)
  have row (l) (h:l∈B \ F):=one l (mem_sdiff.mp h).1
  have m:=(card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum row)) _))
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset fb,cov.1,nf] at m
  by_cases xa:x∈a
  · rw [card_erase_of_mem xa] at m
    omega
  rw [erase_eq_of_notMem xa] at m
  omega
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem extra (sub:F⊆B) (s:∀l∈B,l∉F→(l \ F.biUnion id).card≤4) :
    (B.biUnion id).card≤(F.biUnion id).card+(B.card - F.card)*4:=by
  have h:B.biUnion id⊆F.biUnion id∪(B \ F).biUnion fun l=>l \ F.biUnion id:=by
    intro z hz
    by_cases k:z∈F.biUnion id
    · exact mem_union_left _ k
    obtain ⟨l,lb,zl⟩:=mem_biUnion.mp hz
    have lf:l∉F:=fun m=>k (mem_biUnion.mpr ⟨l,m,zl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,mem_sdiff.mpr ⟨zl,k⟩⟩)
  have ub (l) (hl:l∈B \ F):=s l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  have w:=(card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ub)) _))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at w
  exact w

theorem two_cost (meet:(a∩b).card≤1)
    (sz:∀l∈E,l.card=6) (sub:F⊆E)
    (big:15+4*F.card≤((a∪b)∪F.biUnion id).card)
    {k:ℕ} (pos:0<k) (low:a.card+b.card+holes E a+holes E b+k≤15) :
    ∃p∈a∩b,k+1≤(F.filter fun l=>p∈l).card:=by
  by_contra! no
  have cap (l) (hl:l∈F) :
      (l \ (a∪b)).card≤4+(if Disjoint a l then 1 else 0) +
        (if Disjoint b l then 1 else 0)+((a∩b)∩l).card:=by
    have m:=card_sdiff_add_card_inter l (a∪b)
    rw [sz l (sub hl),inter_comm,union_inter_distrib_right] at m
    have n:=card_union_add_card_inter (a∩l) (b∩l)
    have eq:(a∩l)∩(b∩l)=(a∩b)∩l:=by ext; simp
    rw [eq] at n
    have z (t:Finset Point):1≤(t∩l).card+(if Disjoint t l then 1 else 0):=by
      split
      · omega
      · rename_i d
        have pos:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
        omega
    have za:=z a
    have zb:=z b
    omega
  have agg:=sum_le_sum cap
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,
    ← card_filter] at agg
  have per (t:Finset Point):(F.filter fun l=>Disjoint t l).card≤ holes E t :=
    card_le_card (filter_subset_filter _ sub)
  have pa:=per a
  have pb:=per b
  have both:(∑ l∈F,((a∩b)∩l).card)≤(a∩b).card*k:=by
    have row (l) (_:l∈F):((a∩b)∩l).card =
        ∑p∈a∩b,if p∈l then 1 else 0:=by rw [← card_filter,filter_mem_eq_inter]
    rw [sum_congr rfl row,sum_comm]
    have one (p) (hp:p∈a∩b):(∑ l∈F,if p∈l then 1 else 0)≤ k:=by
      rw [← card_filter]
      have:=no p hp
      omega
    simpa [smul_eq_mul] using sum_le_sum one
  have inc:F.biUnion id \ (a∪b)⊆F.biUnion fun l=>l \ (a∪b):=by
    intro p hp
    obtain ⟨k,n⟩:=mem_sdiff.mp hp
    obtain ⟨l,lf,pl⟩:=mem_biUnion.mp k
    exact mem_biUnion.mpr ⟨l,lf,mem_sdiff.mpr ⟨pl,n⟩⟩
  have hi:=(card_le_card inc).trans card_biUnion_le
  have eq:=card_union_add_card_inter a b
  have u:=card_union_add_card_inter (a∪b) (F.biUnion id)
  have j:=card_sdiff_add_card_inter (F.biUnion id) (a∪b)
  rw [inter_comm] at j
  rw [mul_comm 4] at big
  by_cases z:(a∩b).card=0
  · rw [z,zero_mul] at both; omega
  have:(a∩b).card=1:=by omega
  rw [this,one_mul] at both; omega

theorem cross_cap (cov:IsCover A x B) (c:(B∩C).card=2)
    (ab:a≠b) (ha:a∈B∩C) (hb:b∈B∩C)
    (out:∀l∈E,l∉C)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    (mass:∀p∈A,3≤(C.filter fun l=>p∈l).card)
    (hp:p∈a∩b):((B∩E).filter fun l=>p∈l).card≤2:=by
  have ap:=(mem_inter.mp hp).1
  have bp:=(mem_inter.mp hp).2
  have pm:=mass p ((cov.2.1 a (mem_inter.mp ha).1).sub ap)
  obtain ⟨r,hr,rn⟩:=not_subset.mp (show ¬ C.filter (fun l=>p∈l)⊆B∩C by
    intro sub; have:=card_le_card sub; omega)
  obtain ⟨rc,pr⟩:=mem_filter.mp hr
  have rb:r∉B:=fun h=>rn (mem_inter.mpr ⟨h,rc⟩)
  obtain ⟨rl,sl⟩:=car _ rc
  let F:=(B∩E).filter fun l=>p∈l
  let D:=insert a (insert b F)
  have fb:F⊆B:=(filter_subset ..).trans inter_subset_left
  have db:D⊆B:=insert_subset (mem_inter.mp ha).1 (insert_subset (mem_inter.mp hb).1 fb)
  have n:D.card=F.card+1+1:=by
    have no (l) (lc:l∈C):l∉F:=fun m=>out _ (mem_inter.mp (mem_filter.mp m).1).2 lc
    unfold D
    rw [card_insert_of_notMem (by simp [ab,no _ (mem_inter.mp ha).2]),
      card_insert_of_notMem (no _ (mem_inter.mp hb).2)]
  have sh (l) (hl:l∈D):p∈l:=by
    simp only [D,mem_insert] at hl
    rcases hl with rfl|rfl|h
    · exact ap
    · exact bp
    exact (mem_filter.mp h).2
  have one (l) (lb:l∈B):(r∩l).card≤1 :=
    rl.overlap (cov.2.1 l lb) (fun e=>rb (e.symm ▸ lb))
  have sub:r.erase x⊆insert p ((B \ D).biUnion fun l=>r∩l):=by
    intro z hz
    obtain ⟨zx,za⟩:=mem_erase.mp hz
    have u:z∈B.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨zx,rl.sub za⟩
    obtain ⟨l,lb,zl⟩:=mem_biUnion.mp u
    by_cases lf:l∈D
    · exact mem_insert.mpr (Or.inl (card_le_one.mp (one l lb) z (mem_inter.mpr ⟨za,zl⟩)
        p (mem_inter.mpr ⟨pr,sh l lf⟩)))
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,mem_inter.mpr ⟨za,zl⟩⟩)
  have row (l) (h:l∈B \ D):=one l (mem_sdiff.mp h).1
  have m:=(card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum row)) _))
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset db,cov.1,n] at m
  change F.card≤2
  by_cases xa:x∈r
  · rw [card_erase_of_mem xa] at m
    omega
  rw [erase_eq_of_notMem xa] at m
  omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem drop_line (sz:∀l∈E,l.card=6) (line:∀l∈E,IsLine A l)
    (sub:F⊆E) (nf:F.card=4) (al:IsLine A a) (ae:a∉E)
    (a7:a.card+holes E a≤7) (strong:27≤(a∪F.biUnion id).card)
    (kf:K⊆F) (nk:K.card=3) (big:(K.biUnion id).card=18) :
    23≤(F.biUnion id).card:=by
  obtain ⟨t,ht,eq⟩:∃t∈F,F=insert t K:=by
    obtain ⟨t,tf,tk⟩:=not_subset.mp (show ¬ F⊆K by intro h;have:=card_le_card h;omega)
    exact ⟨t,tf,(eq_of_subset_of_card_le (insert_subset tf kf)
      (by rw [card_insert_of_notMem tk,nk,nf])).symm⟩
  have tk:t∉K:=by intro k;rw [insert_eq_of_mem k] at eq;rw [eq] at nf;omega
  have low:(F.biUnion id \ a).card ≤
      (K.biUnion id \ a).card+(t \ a).card:=by
    rw [eq,biUnion_insert,id_eq,union_sdiff_distrib,add_comm]
    exact card_union_le _ _
  have ku:=holes_ub (E:=K) (fun l h=>sz l (sub (kf h))) Subset.rfl a
  have tu:=holes_ub (E:={t}) (fun l h=>sz l (sub ((mem_singleton.mp h).symm ▸ ht))) Subset.rfl a
  rw [nk] at ku
  rw [singleton_biUnion,id_eq,card_singleton] at tu
  have sum:holes K a+holes {t} a≤ holes E a:=by
    have eq':K∪{t}=F:=by rw [union_comm,singleton_union];exact eq.symm
    have d:Disjoint K ({t}:Finset _):=disjoint_singleton_right.mpr tk
    have c:=card_le_card (filter_subset_filter (fun l=>Disjoint a l) sub)
    rw [← eq',filter_union,card_union_of_disjoint (d.mono (filter_subset ..) (filter_subset ..))] at c
    exact c
  have u:=card_union_add_card_inter a (F.biUnion id)
  have s:=card_sdiff_add_card_inter (F.biUnion id) a
  rw [inter_comm] at s
  have j:=card_union_add_card_inter (K.biUnion id \ a) (t \ a)
  have v:(K.biUnion id \ a)∪(t \ a)=F.biUnion id \ a:=by
    rw [eq,biUnion_insert,id_eq,union_sdiff_distrib,union_comm]
  rw [v] at j
  have zero:(K.biUnion id \ a)∩(t \ a)=∅:=card_eq_zero.mp (by omega)
  have meet:(K.biUnion id∩t).card≤1:=by
    have inc:K.biUnion id∩t⊆a∩t:=by
      intro z hz
      obtain ⟨k,r⟩:=mem_inter.mp hz
      refine mem_inter.mpr ⟨?_,r⟩
      by_contra za
      have:z∈(K.biUnion id \ a)∩(t \ a) :=
        mem_inter.mpr ⟨mem_sdiff.mpr ⟨k,za⟩,mem_sdiff.mpr ⟨r,za⟩⟩
      simp [zero] at this
    exact (card_le_card inc).trans (al.overlap (line t (sub ht)) (fun e=>ae (e.symm ▸ sub ht)))
  rw [eq,biUnion_insert,id_eq,union_comm]
  have b:=card_union_add_card_inter (K.biUnion id) t
  rw [sz t (sub ht),big] at b
  omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem rank_cost (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A) (xy:x≠y)
    (cx:IsCover A x B) (cy:IsCover A y D) :
    let J:=B∩D
    3≤ J.card→(J.card=3∧18≤(J.biUnion id).card) ∨
      (J.card=4∧25≤(J.biUnion id).card) ∨
      (J.card=5∧30≤(J.biUnion id).card) ∨
      (J.card=6∧33≤(J.biUnion id).card):=by
  intro J ge
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨xy.symm,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  change 34≤(J.biUnion id).card+(7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m ge hi ⊢
  interval_cases k <;> norm_num at m ⊢ <;> omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem sparse_inter (el:∀l∈E,IsLine A l)
    (ne:E.card=5) (nu:(E.biUnion id).card≤26)
    (bf:B⊆E) (df:D⊆E)
    (ib:(B∩D).card=3) (big:((B∩D).biUnion id).card=18)
    (lb:4≤ B.card) (ld:4≤ D.card)
    (pb:B.card=4→23≤(B.biUnion id).card)
    (pd:D.card=4→23≤(D.biUnion id).card):False:=by
  have ub:=card_le_card (union_subset bf df)
  have eq:=card_union_add_card_inter B D
  have nb:B.card=4:=by omega
  have nd:D.card=4:=by omega
  have full:B∪D=E:=eq_of_subset_of_card_le (union_subset bf df) (by omega)
  have n:(B \ D).card=1:=by have:=card_sdiff_add_card_inter B D;omega
  have m:(D \ B).card=1:=by have:=card_sdiff_add_card_inter D B;rw [inter_comm] at this;omega
  obtain ⟨a,ha⟩:=card_eq_one.mp n
  obtain ⟨b,hb⟩:=card_eq_one.mp m
  have ax:a∈B \ D:=by rw [ha]; simp
  have bx:b∈D \ B:=by rw [hb]; simp
  have ae:=bf (mem_sdiff.mp ax).1
  have be:=df (mem_sdiff.mp bx).1
  have ab:a≠b:=by rintro rfl;exact (mem_sdiff.mp ax).2 (mem_sdiff.mp bx).1
  have k:B.biUnion id∩D.biUnion id⊆(B∩D).biUnion id∪(a∩b):=by
    intro z hz
    obtain ⟨zb,zd⟩:=mem_inter.mp hz
    obtain ⟨l,lb,zl⟩:=mem_biUnion.mp zb
    obtain ⟨r,rd,zr⟩:=mem_biUnion.mp zd
    by_cases ld':l∈D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,ld'⟩,zl⟩)
    by_cases rb:r∈B
    · exact mem_union_left _ (mem_biUnion.mpr ⟨r,mem_inter.mpr ⟨rb,rd⟩,zr⟩)
    have la:=mem_singleton.mp (show l∈({a}:Finset _) by rw [← ha]; exact mem_sdiff.mpr ⟨lb,ld'⟩)
    have rr:=mem_singleton.mp (show r∈({b}:Finset _) by rw [← hb]; exact mem_sdiff.mpr ⟨rd,rb⟩)
    subst l r
    exact mem_union_right _ (mem_inter.mpr ⟨zl,zr⟩)
  have hit:=(card_le_card k).trans ((card_union_le _ _).trans
    (Nat.add_le_add big.le ((el _ ae).overlap (el _ be) ab)))
  have s:=card_union_add_card_inter (B.biUnion id) (D.biUnion id)
  rw [← union_biUnion,full] at s
  have:=pb nb
  have:=pd nd
  omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b:Finset Point} {p:Point}
    {E F:Finset (Finset Point)}

theorem clean_tight (gc:IsGC 7 A) (ne:E.card=5)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (zx:Z⊆A) (zs:Z.card=12)
    (al:IsLine A a) (bl:IsLine A b) (ab:a≠b) (sa:a.card=7) (sb:b.card=7)
    (ra:(a∩Z).card≤1) (rb:(b∩Z).card≤1)
    (sub:F⊆E) (nf:F.card=2) (pa:p∈a∩b) (common:∀l∈F,p∈l) :
    (E.biUnion id).card+(if p∈Z then 1 else 0)≤20+(∑ t∈E,(t∩Z).card):=by
  let K:=a∪b
  have meet (l) (hl:l∈E \ F):(K∩l).card≤2:=by
    have le:=(mem_sdiff.mp hl).1
    have ls:=sz l le
    have aa:=al.overlap (el l le) (by intro h; subst l; omega)
    have bb:=bl.overlap (el l le) (by intro h; subst l; omega)
    unfold K
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add aa bb)
  have small:K∩E.biUnion id⊆insert p ((E \ F).biUnion (fun t=>K∩t)):=by
    intro x hx
    obtain ⟨xk,xu⟩:=mem_inter.mp hx
    obtain ⟨l,le,xl⟩:=mem_biUnion.mp xu
    by_cases lf:l∈F
    · have ls:=sz l le
      apply mem_insert.mpr
      left
      rcases mem_union.mp xk with xa|xb
      · exact card_le_one.mp (al.overlap (el l le) (by intro h; subst l; omega))
          x (mem_inter.mpr ⟨xa,xl⟩) p (mem_inter.mpr ⟨(mem_inter.mp pa).1,common l lf⟩)
      exact card_le_one.mp (bl.overlap (el l le) (by intro h; subst l; omega))
        x (mem_inter.mpr ⟨xb,xl⟩) p (mem_inter.mpr ⟨(mem_inter.mp pa).2,common l lf⟩)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨le,lf⟩,mem_inter.mpr ⟨xk,xl⟩⟩)
  have s:=(card_le_card small).trans (card_insert_le ..)
  have v:((E \ F).biUnion fun t=>K∩t).card≤(E \ F).card*2:=card_biUnion_le_card_mul _ _ 2 meet
  rw [card_sdiff_of_subset sub,ne,nf] at v
  have z:(K∩Z).card+(if p∈Z then 1 else 0)≤2:=by
    unfold K
    rw [union_inter_distrib_right]
    have eq:=card_union_add_card_inter (a∩Z) (b∩Z)
    split
    · rename_i h
      have pos:=card_pos.mpr (show ((a∩Z)∩(b∩Z)).Nonempty from
        ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp pa).1,h⟩,mem_inter.mpr ⟨(mem_inter.mp pa).2,h⟩⟩⟩)
      omega
    omega
  have q:(E.biUnion id∩Z).card≤∑ t∈E,(t∩Z).card:=by
    refine (card_le_card ?_).trans card_biUnion_le
    intro x hx
    obtain ⟨m,n⟩:=mem_inter.mp hx
    obtain ⟨l,le,xl⟩:=mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨l,le,mem_inter.mpr ⟨xl,n⟩⟩
  have subA:K∪(E.biUnion id∪Z)⊆A :=
    union_subset (union_subset al.sub bl.sub)
      (union_subset (biUnion_subset.mpr fun l le=>(el l le).sub) zx)
  have w:=card_le_card subA
  rw [gc.1] at w
  have k:13≤ K.card:=by
    unfold K
    have:=card_union_add_card_inter a b
    have:=al.overlap bl ab
    omega
  have u:=card_union_add_card_inter K (E.biUnion id∪Z)
  rw [inter_union_distrib_left] at u
  have h:=card_union_le (K∩E.biUnion id) (K∩Z)
  have m:=card_union_add_card_inter (E.biUnion id) Z
  omega
end OMA.S_g_gasca_maeztu_7
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem residual_budget (gc:IsGC 7 A) (el:∀t∈E,IsLine A t)
    (sub:Z⊆A) (zs:Z.card=12) :
    (A \ (E.biUnion id∪Z)).card+(E.biUnion id).card≤24+∑ t∈E,(t∩Z).card:=by
  have q:(E.biUnion id∩Z).card≤∑ t∈E,(t∩Z).card:=by
    refine (card_le_card ?_).trans card_biUnion_le
    intro x hx
    obtain ⟨m,n⟩:=mem_inter.mp hx
    obtain ⟨l,le,xl⟩:=mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨l,le,mem_inter.mpr ⟨xl,n⟩⟩
  have inc:E.biUnion id∪Z⊆A :=
    union_subset (biUnion_subset.mpr fun l le=>(el l le).sub) sub
  have w:=card_union_add_card_inter (E.biUnion id) Z
  rw [card_sdiff_of_subset inc,gc.1]
  have k:=card_le_card inc
  rw [gc.1] at k
  omega

theorem residual_need (el:∀t∈E,IsLine A t)
    (sz:∀t∈E,t.card=6) (ne:E.card=5)
    (al:IsLine A a) (sa:a.card=7) (rare:(a∩Z).card≤1) :
    1+gap E a≤(a∩(A \ (E.biUnion id∪Z))).card:=by
  have sub:a∩E.biUnion id⊆E.biUnion (fun t=>a∩t):=by
    intro x hx
    obtain ⟨ax,u⟩:=mem_inter.mp hx
    obtain ⟨t,te,tx⟩:=mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨ax,tx⟩⟩
  have per (t) (te:t∈E) :
      (a∩t).card+(if Disjoint a t then 1 else 0)≤1:=by
    have diff:a≠t:=by
      have:=sz t te
      intro k
      subst t
      omega
    split
    · rename_i h; rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
    exact al.overlap (el t te) diff
  have s:=sum_le_sum per
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,ne] at s
  have n:=(card_le_card sub).trans card_biUnion_le
  rw [← inter_sdiff_assoc,inter_eq_left.mpr al.sub]
  have r:=card_sdiff_add_card_inter a (E.biUnion id∪Z)
  rw [inter_union_distrib_left] at r
  have u:=card_union_le (a∩E.biUnion id) (a∩Z)
  unfold gap
  omega

theorem residual_pair {Y:Finset Point} (al:IsLine A a) (bl:IsLine A b) (diff:a≠b)
    (ma:1+gap E a≤(a∩Y).card) (mb:1+gap E b≤(b∩Y).card) :
    1+gap E a+gap E b≤ Y.card:=by
  have n:((a∩Y)∪(b∩Y)).card≤ Y.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have u:=card_union_add_card_inter (a∩Y) (b∩Y)
  have v:((a∩Y)∩(b∩Y)).card≤1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (al.overlap bl diff)
  omega
end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset FourGrid
open scoped Classical
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)} {D:Finset (Finset Point)}

theorem selected_heavy (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a→IsLine X b→IsLine X c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t)→W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀y∈X \ D.biUnion id,D⊆S y)
    (small:∀l∈D,l.card=7→(l∩Z).card≤1)
    (mass:(∑ l∈D,l.card)≤30)
    (zs:Z.card=12) (active:∀l∈D,l.card=6→∀x∈Z,l∈S x→(l∩Z).card=3) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2 →
    t≤6∧(5≤ t→k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7∧t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b):=by
  intro k f t k2
  have per:(∑ l∈D,l.card)≤31:=by omega
  let e:=(∑ l∈D,l.card) - 30
  have ds:D.biUnion id⊆X:=by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card=6:=by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id):=by
    obtain ⟨s,sl,sc⟩:=cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl=>(lines l hl).le cap)
      (fun W wd=>low W (fun l hl=>lines l (wd hl)))
      (fun a ha b hb c hc=>flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu=>(lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):=thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card=7):(Z∩l).card≤1:=by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):=And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x) :=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):=(lines l hl).sub
  have ne:e≤1:=by unfold e; omega
  have total:(∑ l∈D,l.card)≤(D.biUnion id).card+e:=by
    rw [full]; unfold e; omega
  let U:=D.filter fun a=>a.card=6∧∃x∈Z,a∈S x
  let K:=D.filter fun b=>b.card=7
  have cost:(1≤ k→U.card≤1+e)∧(2≤ k→U.card≤ e) ∧
      (3≤ k→U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5→f l=0)∧(l.card=6→f l≤1) ∧
      (l.card=7→f l≤5) :=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K⊆D:=filter_subset _ _
  have ud:U⊆D:=filter_subset _ _
  have kc:K.card=k:=rfl
  have short (l) (hl:l∈D) :
      f l≤(if l∈U then 1 else 0)+(if l∈K then f l else 0):=by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:=(lines l hl).le cap
    have n:=min l hl
    have six:l.card≠7:=fun eq=>seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five:l.card=5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card=6:=by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses:t≤ U.card+∑ l∈K,f l:=by
    have s:=sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l)≤ k*5:=by
    have s:=sum_le_sum (s:=K) (g:=fun _=>5)
      (fun l hl=>(fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6+f l≤(users X S l).card:=by
    have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l :=
      union_subset (fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n:=card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have e0:e=0:=by unfold e; omega
  by_cases zero:k=0
  · have upper (a) (ad:a∈D):a.card≤6:=by
      have hi:=(lines a ad).le cap
      by_contra! n
      have pos:0<K.card:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
      omega
    have use (l) (hl:l∈U):(l∩Z).card=3:=by
      obtain ⟨ld,six,x,xz,u⟩:=mem_filter.mp hl
      exact active l ld six x xz u
    obtain ⟨a,b⟩:=no_sevens size full zd zs upper ud use
    omega
  by_cases one:k=1
  · obtain ⟨l,eqK⟩:=card_eq_one.mp (kc.trans one)
    obtain ⟨ld,seven⟩:=mem_filter.mp (show l∈K by rw [eqK];simp)
    have uone:=cost.1 one.ge
    have dom:=(fs l ld).2.2 seven
    rw [eqK,sum_singleton] at totalUses
    refine ⟨by omega,?_⟩
    intro many
    have ll:=usersLower l ld
    obtain ⟨b,hb,sb,eq,rest⟩:=pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x=>l∈S x)⊆b∩Z:=by
      intro x hx
      obtain ⟨xz,u⟩:=mem_filter.mp hx
      have xu:x∈users X S l:=mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:=mem_biUnion.mp (zd xz)
      have same:c=b:=by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    have mn:=min b (mem_erase.mp hb).2
    have n:3*6≤∑ r∈(D.erase l).erase b,r.card:=by
      have lo (r) (hr:r∈(D.erase l).erase b):6≤ r.card :=
        (rest r (mem_erase.mp hr).2 (mem_erase.mp hr).1).symm.le.trans (card_le_card sdiff_subset)
      have h:=sum_le_sum lo
      rwa [sum_const,smul_eq_mul,card_erase_of_mem hb,card_erase_of_mem ld,size] at h
    rw [← add_sum_erase D _ ld,← add_sum_erase (D.erase l) _ hb] at mass
    exact ⟨one,b,(mem_erase.mp hb).2,l,ld,by omega,seven,by omega,incl.trans inter_subset_left⟩
  have two:k=2:=by omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:=mem_filter.mp (show b∈K by rw [eq];simp)
  have u:=cost.2.1 two.ge
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  by_cases dj:Disjoint a b
  · have fa':f a≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb':f b≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    omega
  have p:=FourGrid.charges (singleton_subset_iff.mpr ad) (by
    intro t ht
    obtain rfl:=mem_singleton.mp ht
    exact ⟨b,bd,by simp [Ne.symm ab],dj⟩)
  rw [card_singleton] at p
  omega
end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point→Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_rows (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine A t)→W.card≤4 →
      (W.biUnion id).card≤25)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,DenseFamily A R)
    (dis:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (cov:∀x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (core:∀D∈G,Z⊆D.biUnion id)
    (force:∀D∈G,∀x∈A \ D.biUnion id,D⊆S x)
    (rare:∀l∈G.biUnion id,l.card=7→(l∩Z).card≤1)
    (mass:(∑ D∈G,∑ l∈D,l.card)≤120)
    (two:∀D∈G,(((G.biUnion id).filter (fun l=>l.card=7))∩D).card≤2)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (lim:∀l,IsLine A l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤ l.card)
    (ze:Z=A \ G.biUnion (fun R=>A \ R.biUnion id)) :
    ∀D∈G,
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    t≤6∧(5≤ t→k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7∧t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b):=by
  have sixZ (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=6):(l∩Z).card≤3:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (dis Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).2.1 l hl)
    rw [s] at b
    change (l∩Z).card+(G.filter fun R=>l∉R).card*1≤6 at b
    omega
  have active (D) (hd:D∈G) (l) (hl:l∈D) (six:l.card=6)
      (x) (hx:x∈Z) (used:l∈S x):(l∩Z).card=3:=by
    let M:=fun Q:Finset (Finset Point)=>A \ Q.biUnion id
    have each (Q) (hq:Q∈G.erase D):(l∩M Q).card≤1:=by
      obtain ⟨ne,qg⟩:=mem_erase.mp hq
      have pay:=(poly_full_row gc (fam D hd) (fam Q qg)
        (dis D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (core D hd hx) (core Q qg hx) (cov x (zx hx)) used).2
      change (l∩M Q).card+5=l.card at pay
      omega
    have sub:l \ Z⊆(G.erase D).biUnion fun Q=>l∩M Q:=by
      intro y hy
      obtain ⟨yl,no⟩:=mem_sdiff.mp hy
      have mx:y∈G.biUnion M:=by
        rw [ze] at no
        by_contra n
        exact no (mem_sdiff.mpr ⟨((fam D hd).2.1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩:=mem_biUnion.mp mx
      have ne:Q≠D:=by
        rintro rfl
        exact (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨l,hl,yl⟩)
      exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,qg⟩,mem_inter.mpr ⟨yl,yq⟩⟩
    have h:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hd,g] at h
    have:=card_sdiff_add_card_inter l Z
    have:=sixZ D hd l hl six
    omega
  intro D hd
  have per:(∑ l∈D,l.card)≤30:=by
    have row (Q) (hq:Q∈G.erase D):30≤∑ l∈Q,l.card :=
      (fam Q (mem_erase.mp hq).2).2.2.ge.trans card_biUnion_le
    have k:=sum_le_sum row
    rw [sum_const,smul_eq_mul,card_erase_of_mem hd,g] at k
    rw [← add_sum_erase _ _ hd] at mass
    omega
  have tiny:(D.filter fun l=>l.card=7).card≤2:=by
    refine (card_le_card ?_).trans (two D hd)
    intro l hl
    obtain ⟨ld,s⟩:=mem_filter.mp hl
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,ld⟩,s⟩,ld⟩
  obtain ⟨size,line,full⟩:=fam D hd
  exact selected_heavy gc cap flat low cov zx (core D hd) line size full (priv D hd)
    (force D hd) (fun l hl=>rare l (mem_biUnion.mpr ⟨D,hd,hl⟩)) per zs (active D hd) tiny
end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem chosen_cross (gc:IsGC 7 A) (cap:Capped A 7)
    (xa:x∈A) (cov:IsCover A x B)
    (sz:∀l∈E,l.card=6) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    (mass:∀p∈A,3≤(C.filter fun l=>p∈l).card)
    (c:(B∩C).card=2) (m:(∑ l∈B∩C,holes (B∩E) l)=0)
    (ha:a∈B∩C) (hb:b∈B∩C) (ab:a≠b) :
    a.card=7∧b.card=7∧∃p∈a∩b,((B∩E).filter fun l=>p∈l).card=2:=by
  let F:=B∩E
  have fb:F⊆B:=inter_subset_left
  have fe:F⊆E:=inter_subset_right
  have ac:=(mem_inter.mp ha).2
  have bc:=(mem_inter.mp hb).2
  have af:a∉F:=fun h=>out a (fe h) ac
  have bf:b∉F:=fun h=>out b (fe h) bc
  have eq:B∩C={a,b}:=(eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [ab,c])).symm
  rw [eq,sum_pair ab] at m
  change holes F a+holes F b=0 at m
  have sub:=insert_subset (mem_inter.mp ha).1 (insert_subset (mem_inter.mp hb).1 fb)
  have per (l) (lb:l∈B) (no:l∉insert a (insert b F)) :
      (l \ (insert a (insert b F)).biUnion id).card≤4:=by
    have lc:l∉C:=by
      intro hc
      have n:l∈B∩C:=mem_inter.mpr ⟨lb,hc⟩
      rw [eq] at n
      simp only [mem_insert,mem_singleton] at n
      rcases n with rfl|rfl <;> exact no (by simp)
    exact (card_le_card sdiff_subset).trans (short _ (cov.2.1 l lb) lc
      (fun le=>no (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨lb,le⟩)))))
  have bnd:=extra sub per
  have h:=card_le_card sub
  have nf:(insert a (insert b F)).card=F.card+1+1:=by
    rw [card_insert_of_notMem (by simp [ab,af]),card_insert_of_notMem bf]
  rw [cov.2.2,card_erase_of_mem xa,gc.1,cov.1,nf,biUnion_insert,biUnion_insert,
    id_eq,id_eq,← union_assoc] at bnd
  rw [cov.1,nf] at h
  have big:15+4*F.card≤((a∪b)∪F.biUnion id).card:=by omega
  have al:=(car a ac).1
  have bl:=(car b bc).1
  have sa:=al.le cap
  have sb:=bl.le cap
  obtain ⟨p,hp,w⟩:=two_cost (al.overlap bl ab) (E:=F) (fun l h=>sz l (fe h)) Subset.rfl big (k:=15-a.card-b.card)
    (by omega) (by omega)
  have up:=cross_cap cov c ab ha hb out car mass hp
  change ((F.filter fun l=>p∈l).card≤2) at up
  exact ⟨by omega,by omega,p,hp,by change (F.filter _).card=2;omega⟩

theorem chosen_single (gc:IsGC 7 A) (xa:x∈A) (cov:IsCover A x B)
    (sz:∀l∈E,l.card=6) (line:∀l∈E,IsLine A l)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (ca:∀a∈B∩C,a.card+holes (B∩E) a≤7)
    (small:(B∩C).card≤1) :
    let F:=B∩E
    4≤ F.card∧(F.card=4→∀K⊆F,K.card=3 →
      (K.biUnion id).card=18→23≤(F.biUnion id).card):=by
  intro F
  have fb:F⊆B:=inter_subset_left
  have fe:F⊆E:=inter_subset_right
  have cover:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have le:F.card≤7:=(card_le_card fb).trans cov.1.le
  rcases (B∩C).eq_empty_or_nonempty with e|⟨a,ha⟩
  · have p (l) (lb:l∈B) (lf:l∉F):(l \ F.biUnion id).card≤4:=by
      have c:l∉C:=fun lc=>by
        have:=mem_inter.mpr ⟨lb,lc⟩
        simp [e] at this
      exact (card_le_card sdiff_subset).trans
        (short l (cov.2.1 l lb) c (fun le=>lf (mem_inter.mpr ⟨lb,le⟩)))
    have upper:=extra fb p
    rw [cover,cov.1] at upper
    have b:(F.biUnion id).card≤ F.card*6:=card_biUnion_le_card_mul _ _ _
      (fun l hl=>(sz l (fe hl)).le)
    exact ⟨by omega,fun _ _ _ _ _=>by omega⟩
  obtain ⟨ab,ac⟩:=mem_inter.mp ha
  have ae:a∉E:=fun m=>out a m ac
  have af:a∉F:=fun m=>ae (fe m)
  have g:=insert_subset ab fb
  have p (l) (lb:l∈B) (lf:l∉insert a F) :
      (l \ (insert a F).biUnion id).card≤4:=by
    have lc:l∉C:=fun c=>lf (mem_insert.mpr (Or.inl
      (card_le_one.mp small l (mem_inter.mpr ⟨lb,c⟩) a ha)))
    exact (card_le_card sdiff_subset).trans
      (short l (cov.2.1 l lb) lc (fun le=>lf (mem_insert_of_mem (mem_inter.mpr ⟨lb,le⟩))))
  have upper:=extra g p
  rw [cover,cov.1,biUnion_insert,id_eq,card_insert_of_notMem af] at upper
  have n:=card_le_card g
  rw [cov.1,card_insert_of_notMem af] at n
  have c:=ca a ha
  change a.card+holes F a≤7 at c
  have h:=holes_ub (E:=F) (fun l h=>sz l (fe h)) Subset.rfl a
  have u:=card_union_add_card_inter a (F.biUnion id)
  have s:=card_sdiff_add_card_inter (F.biUnion id) a
  rw [inter_comm] at s
  refine ⟨by omega,?_⟩
  intro nf K kf nk big
  exact drop_line (E:=F) (fun l h=>sz l (fe h)) (fun l h=>line l (fe h)) Subset.rfl nf (cov.2.1 _ ab) af c (by omega) kf nk big

theorem chosen_rank (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A) (xy:x≠y)
    (cx:IsCover A x B) (cy:IsCover A y D) (ne:E.card=5)
    (nu:(E.biUnion id).card≤26) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (small:(B∩C).card≤1)
    (common:∀a∈B∩D,a∈C→a.card=7∧holes (B∩E) a=0)
    (u:4≤(B∩E).card) (v:4≤(D∩E).card) :
    let F:=(B∩E)∩(D∩E)
    F.card=3∧(F.biUnion id).card=18:=by
  intro F
  let J:=B∩D
  have fj:F⊆J:=inter_subset_inter inter_subset_left inter_subset_left
  have fe:F⊆E:=inter_subset_left.trans inter_subset_right
  have size:3≤ F.card:=by
    have sum:=card_union_add_card_inter (B∩E) (D∩E)
    have ub:((B∩E)∪(D∩E)).card≤ E.card :=
      card_le_card (union_subset inter_subset_right inter_subset_right)
    unfold F
    omega
  have nj:=size.trans (card_le_card fj)
  have cost:=rank_cost gc xa ya xy cx cy nj
  have s:J⊆B:=inter_subset_left
  by_cases hit:∃a∈J,a∈C
  · obtain ⟨a,aj,ac⟩:=hit
    obtain ⟨sa,zero⟩:=common a aj ac
    have per (l) (hl:l∈J.erase a):(l \ a).card≤5:=by
      obtain ⟨la,lj⟩:=mem_erase.mp hl
      have lc:l∉C:=fun h=>la (card_le_one.mp small l (mem_inter.mpr ⟨s lj,h⟩)
        a (mem_inter.mpr ⟨s aj,ac⟩))
      by_cases le:l∈E
      · have meet:(a∩l).Nonempty:=by
          rw [← not_disjoint_iff_nonempty_inter]
          intro d
          have pos:0<holes (B∩E) a:=card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_inter.mpr ⟨s lj,le⟩,d⟩⟩
          omega
        have n:=card_sdiff_add_card_inter l a
        rw [sz l le,inter_comm] at n
        have:=card_pos.mpr meet
        omega
      exact (card_le_card sdiff_subset).trans ((short l (cx.2.1 l (s lj)) lc le).trans (by decide))
    have inc:J.biUnion id⊆a∪(J.erase a).biUnion (fun l=>l \ a):=by
      intro z hz
      by_cases za:z∈a
      · exact mem_union_left _ za
      obtain ⟨l,lj,zl⟩:=mem_biUnion.mp hz
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨by rintro rfl;exact za zl,lj⟩,
        mem_sdiff.mpr ⟨zl,za⟩⟩)
    have ub:=(card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum per)) _))
    rw [sum_const,smul_eq_mul,card_erase_of_mem aj] at ub
    have j:4≤ J.card:=by
      have af:a∉F:=by
        intro h
        have:=sz a (fe h)
        omega
      have n:=card_le_card (insert_subset aj fj)
      rw [card_insert_of_notMem af] at n
      omega
    unfold J at ub j
    omega
  push Not at hit
  have e:J∩E=F:=by ext; simp [F,J]
  have per (l) (hl:l∈J):l.card≤4+2*(if l∈E then 1 else 0):=by
    split
    · rename_i le
      rw [sz l le]
    · rename_i le
      simpa using short l (cx.2.1 l (s hl)) (hit l hl) le
  have sum:=card_biUnion_le.trans (sum_le_sum per)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,e] at sum
  change (J.biUnion id).card≤_ at sum
  have fl:F.card≤4:=by
    by_contra! high
    have eq:=eq_of_subset_of_card_le fe (ne.trans_le high)
    have sj:E⊆J:=eq ▸ fj
    have inc:J.biUnion id⊆E.biUnion id∪(J \ E).biUnion id:=by
      intro z hz
      obtain ⟨l,lj,zl⟩:=mem_biUnion.mp hz
      by_cases le:l∈E
      · exact mem_union_left _ (mem_biUnion.mpr ⟨l,le,zl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lj,le⟩,zl⟩)
    have ub:((J \ E).biUnion id).card≤(J \ E).card*4:=by
      apply card_biUnion_le_card_mul
      intro l hl
      obtain ⟨lj,le⟩:=mem_sdiff.mp hl
      exact short l (cx.2.1 _ (s lj)) (hit l lj) le
    have h:=(card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add nu ub))
    rw [card_sdiff_of_subset sj,ne] at h
    have m:=card_le_card sj
    unfold J at h m
    omega
  have card:=card_le_card fj
  have full:J.card=3∧(J.biUnion id).card=18:=by
    unfold J at card sum ⊢
    omega
  rw [eq_of_subset_of_card_le fj (full.1.trans_le size)]
  exact full

theorem chosen_only (gc:IsGC 7 A) (ne:E.card=5)
    (nu:(E.biUnion id).card≤26) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1) :
    (Z.filter fun x=>(S x∩C).card≤1 ∧
      ∀l∈S x∩C,l.card+holes (S x∩E) l≤7).card≤1:=by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xz,xc,xh⟩:=mem_filter.mp hx
  obtain ⟨yz,yc,yh⟩:=mem_filter.mp hy
  by_contra xy
  have cx:=cov x xz
  have cy:=cov y yz
  obtain ⟨ux,px⟩:=chosen_single gc (zx xz) cx sz el out short xh xc
  obtain ⟨uy,py⟩:=chosen_single gc (zx yz) cy sz el out short yh yc
  have common (a) (ha:a∈S x∩S y) (ac:a∈C):a.card=7∧holes (S x∩E) a=0:=by
    obtain ⟨ax,ay⟩:=mem_inter.mp ha
    have bound:=xh a (mem_inter.mpr ⟨ax,ac⟩)
    have s:a.card=7:=by
      by_contra n
      exact xy (card_le_one.mp (unique a ac n) x (mem_filter.mpr ⟨xz,ax⟩)
        y (mem_filter.mpr ⟨yz,ay⟩))
    exact ⟨s,by omega⟩
  obtain ⟨k,m⟩:=chosen_rank gc (zx xz) (zx yz) xy cx cy ne nu sz short xc common ux uy
  exact sparse_inter el ne nu inter_subset_right inter_subset_right k m ux uy
    (fun n=>px n _ inter_subset_left k m) (fun n=>py n _ inter_subset_right k m)
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem chosen_couple (gc:IsGC 7 A) (cap:Capped A 7)
    (xa:x∈A) (cov:IsCover A x B)
    (sz:∀l∈E,l.card=6) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    (mass:∀p∈A,3≤(C.filter fun l=>p∈l).card)
    (c:(B∩C).card=2) (m:(∑ l∈B∩C,holes (B∩E) l)=0)
    (ha:a∈B∩C) :
    a.card=7∧∃b∈B∩C,a≠b∧b.card=7 ∧
      ∃p∈a∩b,(∃K⊆E,K.card=2∧∀l∈K,p∈l) ∧
      ∃H⊆B,H.card=4∧(∀l∈H,p∈l)∧(∀l∈H,6≤ l.card) ∧
        (H.biUnion id).card≤23∧(∀l∈B,l∉H→(l \ H.biUnion id).card≤4):=by
  obtain ⟨b,hb,ba⟩:=exists_mem_ne (show 1<(B∩C).card by omega) a
  have ab:=ba.symm
  obtain ⟨sa,sb,p,hp,k⟩:=chosen_cross gc cap xa cov sz out short car mass c m ha hb ab
  let K:=(B∩E).filter fun l=>p∈l
  let H:=insert a (insert b K)
  have ke:K⊆E:=(filter_subset ..).trans inter_subset_right
  have kb:K⊆B:=(filter_subset ..).trans inter_subset_left
  have kp (l) (hl:l∈K):p∈l:=(mem_filter.mp hl).2
  have aB:=(mem_inter.mp ha).1
  have bB:=(mem_inter.mp hb).1
  have eq:B∩C={a,b}:=(eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [ab,c])).symm
  rw [eq,sum_pair ab] at m
  have al:=cov.2.1 _ aB
  have bl:=cov.2.1 _ bB
  refine ⟨sa,b,hb,ab,sb,p,hp,⟨K,ke,k,kp⟩,H,insert_subset aB (insert_subset bB kb),?_,?_,?_,
    clean_upper k (fun l hl=>sz l (ke hl)) sa sb hp kp,?_⟩
  · have no (l:Finset Point) (h:l.card=7):l∉K:=by
      intro u
      have:=sz l (ke u)
      omega
    change K.card=2 at k
    unfold H
    rw [card_insert_of_notMem (by simp [ab,no a sa]),card_insert_of_notMem (no b sb),k]
  · intro l hl
    simp only [H,mem_insert] at hl
    rcases hl with rfl|rfl|h
    · exact (mem_inter.mp hp).1
    · exact (mem_inter.mp hp).2
    exact kp l h
  · intro l hl
    simp only [H,mem_insert] at hl
    rcases hl with rfl|rfl|h
    · omega
    · omega
    exact (sz l (ke h)).ge
  intro l lb no
  have lc:l∉C:=by
    intro cl
    have u:l∈B∩C:=mem_inter.mpr ⟨lb,cl⟩
    rw [eq] at u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl <;> exact no (by simp [H])
  by_cases le:l∈E
  · have hit (t:Finset Point) (z:holes (B∩E) t=0):(t∩l).Nonempty:=by
      rw [← not_disjoint_iff_nonempty_inter]
      intro d
      have v:0<holes (B∩E) t:=card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_inter.mpr ⟨lb,le⟩,d⟩⟩
      omega
    obtain ⟨u,hu⟩:=hit a (by omega)
    obtain ⟨v,hv⟩:=hit b (by omega)
    obtain ⟨ua,ul⟩:=mem_inter.mp hu
    obtain ⟨vb,vl⟩:=mem_inter.mp hv
    have neq:u≠v:=by
      rintro rfl
      have ep:=card_le_one.mp (al.overlap bl ab) u (mem_inter.mpr ⟨ua,vb⟩) p hp
      exact no (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_inter.mpr ⟨lb,le⟩,ep ▸ ul⟩)))
    have uw:u∈H.biUnion id:=mem_biUnion.mpr ⟨a,by simp [H],ua⟩
    have vw:v∈H.biUnion id:=mem_biUnion.mpr ⟨b,by simp [H],vb⟩
    have many:1<(l∩H.biUnion id).card:=one_lt_card.mpr
      ⟨u,mem_inter.mpr ⟨ul,uw⟩,v,mem_inter.mpr ⟨vl,vw⟩,neq⟩
    have n:=card_sdiff_add_card_inter l (H.biUnion id)
    rw [sz _ le] at n
    omega
  exact (card_le_card sdiff_subset).trans (short l (cov.2.1 l lb) lc le)

theorem chosen_pairs (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    (mass:∀p∈A,3≤(C.filter fun l=>p∈l).card)
    (rare:∀l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (small:(A \ (E.biUnion id∪Z)).card≤4) :
    let P:=Z.filter fun x=>(S x∩C).card=2∧(∑ l∈S x∩C,holes (S x∩E) l)=0
    2*P.card≤(C.filter fun l=>l.card=7).card ∧
      (P.Nonempty→(E.biUnion id).card≤20+(∑ l∈E,(l∩Z).card)):=by
  intro P
  have data (x) (hx:x∈P) (a) (ha:a∈S x∩C) :=
    chosen_couple gc cap (zx (mem_filter.mp hx).1) (cov x (mem_filter.mp hx).1) sz out short car mass
      (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2 ha
  have sub:P.biUnion (fun x=>S x∩C)⊆C.filter fun l=>l.card=7 :=
    biUnion_subset.mpr fun x hx a ha =>
      mem_filter.mpr ⟨(mem_inter.mp ha).2,(data x hx a ha).1⟩
  constructor
  · have dj:(P:Set Point).PairwiseDisjoint fun x=>S x∩C:=by
      intro x hx y hy xy
      refine disjoint_left.mpr fun a ax ay=>?_
      obtain ⟨sa,b,bx,ab,sb,p,hp,⟨K,ke,nk,kp⟩,F,fx,nf,fp,large,ub,sh⟩:=data x hx a ax
      obtain ⟨_,_,_,_,_,q,hq,⟨R,re,nr,rq⟩,D,dy,nd,dq,_⟩:=data y hy a ay
      have ac:=(mem_inter.mp ax).2
      have bc:=(mem_inter.mp bx).2
      have pq:=none_cross (car a ac).1 (car b bc).1 ab sa sb (rare a ac sa) (rare b bc sb)
        ne el sz ke re nk nr hp (mem_inter.mp hq).1 kp rq small
      subst q
      have xz:=(mem_filter.mp (show x∈P from hx)).1
      have yz:=(mem_filter.mp (show y∈P from hy)).1
      have cx:=cov x xz
      have cy:=cov y yz
      have fy:F⊆S y:=fun l hl =>
        clean_forced cy dy nd dq (cx.2.1 l (fx hl)) (large l hl) (fp l hl)
      have fj:=subset_inter fx fy
      have ge:=card_le_card fj
      have hi:=extra fj (fun l h=>sh l (mem_inter.mp h).1)
      rw [nf] at ge hi
      have cost:=rank_cost gc (zx xz) (zx yz) xy cx cy (by omega)
      omega
    have k:=card_le_card sub
    have row (x) (hx:x∈P):(S x∩C).card=2:=(mem_filter.mp hx).2.1
    rw [card_biUnion dj,sum_congr rfl row,sum_const,smul_eq_mul,mul_comm] at k
    exact k
  rintro ⟨x,hx⟩
  obtain ⟨a,ax⟩:=card_pos.mp (show 0<(S x∩C).card by rw [(mem_filter.mp hx).2.1];decide)
  obtain ⟨sa,b,bx,ab,sb,p,hp,⟨K,ke,nk,kp⟩,_⟩:=data x hx a ax
  have ac:=(mem_inter.mp ax).2
  have bc:=(mem_inter.mp bx).2
  have low:=clean_tight gc ne el sz zx zs (car a ac).1 (car b bc).1 ab sa sb
    (rare a ac sa) (rare b bc sb) ke nk hp kp
  omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem chosen_charge (cap:Capped A 7)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    {m:ℕ} (mm:m≤1) (floor:m≤(B∩C).card) :
    let D:=C.filter fun l=>l.card≠7
    3≤(B∩C).card+(∑ l∈B∩D,holes E l) +
      (if (B∩C).card=2∧(∑ l∈B∩C,holes (B∩E) l)=0 then 1 else 0) +
      (3-m)*(if (B∩C).card≤1∧(∀l∈B∩C,l.card+holes (B∩E) l≤7) then 1 else 0) +
      2*(if ∃l∈B∩C,l.card=7∧0<holes (B∩E) l then 1 else 0):=by
  intro D
  by_cases mark:∃l∈B∩C,l.card=7∧0<holes (B∩E) l
  · rw [if_pos mark]
    obtain ⟨l,hl,_⟩:=mark
    have h:0<(B∩C).card:=card_pos.mpr ⟨l,hl⟩
    omega
  rw [if_neg mark]
  have eq:(∑ l∈B∩D,holes (B∩E) l)=∑ l∈B∩C,holes (B∩E) l:=by
    apply sum_subset (inter_subset_inter Subset.rfl (filter_subset ..))
    intro l hl no
    have sev:l.card=7:=by
      by_contra n
      exact no (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_filter.mpr ⟨(mem_inter.mp hl).2,n⟩⟩)
    exact Nat.eq_zero_of_not_pos (fun h=>mark ⟨l,hl,sev,h⟩)
  have k:(∑ l∈B∩C,holes (B∩E) l)≤∑ l∈B∩D,holes E l:=by
    rw [← eq]
    exact sum_le_sum fun l _=>card_le_card (filter_subset_filter _ inter_subset_right)
  by_cases early:3≤(B∩C).card+(∑ l∈B∩C,holes (B∩E) l)
  · omega
  by_cases two:(B∩C).card=2
  · rw [if_pos (show (B∩C).card=2∧(∑ l∈B∩C,holes (B∩E) l)=0 from ⟨two,by omega⟩)]
    omega
  have low:(B∩C).card≤1:=by omega
  have pay1 (l) (hl:l∈B∩C):l.card+holes (B∩E) l≤7:=by
    have le:=(car l (mem_inter.mp hl).2).1.le cap
    have p:0<(B∩C).card:=card_pos.mpr ⟨l,hl⟩
    have h:holes (B∩E) l≤∑ k∈B∩C,holes (B∩E) k :=
      single_le_sum (fun k _=>Nat.zero_le (holes (B∩E) k)) hl
    by_cases sev:l.card=7
    · have n:¬ 0<holes (B∩E) l:=fun y=>mark ⟨l,hl,sev,y⟩
      omega
    omega
  rw [if_neg (fun h=>two h.1),if_pos ⟨low,pay1⟩,mul_one]
  omega

theorem chosen_pressure (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (nu:(E.biUnion id).card≤26)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    (mass:∀p∈A,3≤(C.filter fun l=>p∈l).card)
    (rare:∀l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (small:(A \ (E.biUnion id∪Z)).card≤4)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    {m:ℕ} (mm:m≤1) (floor:∀x∈Z,m≤(S x∩C).card) :
    let D:=C.filter fun l=>l.card≠7
    let L:=C.filter fun l=>l.card=7
    let u:=(E.biUnion id).card
    let q:=∑ t∈E,(t∩Z).card
    let M:=Z.filter fun x=>∃a∈S x∩C,a.card=7∧0<holes (S x∩E) a
    36≤(∑ x∈Z,(S x∩C).card)+(∑ x∈Z,∑ l∈S x∩D,holes E l) +
      2*M.card+(3-m)+(if u≤20+q then L.card/2 else 0):=by
  intro D L u q M
  let H:=Z.filter fun x=>(S x∩C).card≤1∧∀l∈S x∩C,l.card+holes (S x∩E) l≤7
  let P:=Z.filter fun x=>(S x∩C).card=2∧(∑ l∈S x∩C,holes (S x∩E) l)=0
  have one:H.card≤1:=chosen_only gc ne nu el sz out short zx cov unique
  have two:2*P.card≤ L.card∧(P.Nonempty→u≤20+q) :=
    chosen_pairs gc cap ne el sz out short car mass rare zx zs cov small
  have pp:P.card≤(if u≤20+q then L.card/2 else 0):=by
    split
    · omega
    · rename_i h
      rw [not_nonempty_iff_eq_empty.mp (mt two.2 h),card_empty]
  have hh:(3-m)*H.card≤(3-m):=(Nat.mul_le_mul_left _ one).trans (by rw [mul_one])
  have p (x) (hx:x∈Z):=chosen_charge (B:=S x) (E:=E) cap car mm (floor x hx)
  have agg:=sum_le_sum p
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,zs,mul_one] at agg
  change 36≤(∑ x∈Z,(S x∩C).card)+(∑ x∈Z,∑ l∈S x∩D,holes E l) +
    P.card+(3-m)*H.card+2*M.card at agg
  omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem chosen_bound (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (nu:(E.biUnion id).card≤26)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (car:∀l∈C,IsLine A l∧5≤ l.card)
    (mass:∀p∈A,3≤(C.filter fun l=>p∈l).card)
    (rare:∀l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (zs:Z.card=12)
    (cov:∀x∈Z,IsCover A x (S x))
    (small:(A \ (E.biUnion id∪Z)).card≤4)
    (unique:∀l∈C,l.card≠7→(Z.filter fun x=>l∈S x).card≤1)
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card+(∑ t∈E,(t∩Z).card)≤10)
    (joint:∀l∈C,l.card=7→∀r∈E,(Z.filter fun x=>l∈S x∧r∈S x).card≤3)
    {m:ℕ} (mm:m≤1) (floor:∀x∈Z,m≤(S x∩C).card) :
    let L:=C.filter fun l=>l.card=7
    let u:=(E.biUnion id).card
    let q:=∑ t∈E,(t∩Z).card
    23+q+m≤(∑ x∈Z,(S x∩C).card)+5*(∑ l∈L,holes E l) +
      (if u≤20+q then L.card/2 else 0):=by
  intro L u q
  let D:=C.filter fun l=>l.card≠7
  let M:=Z.filter fun x=>∃a∈S x∩C,a.card=7∧0<holes (S x∩E) a
  have h:36≤(∑ x∈Z,(S x∩C).card)+(∑ x∈Z,∑ l∈S x∩D,holes E l) +
      2*M.card+(3-m)+(if u≤20+q then L.card/2 else 0) :=
    chosen_pressure gc cap ne nu el sz out short car mass rare zx zs cov small unique mm floor
  let V:=fun l=>(E.filter fun r=>Disjoint l r).biUnion fun r =>
    Z.filter fun x=>l∈S x∧r∈S x
  have sub:M⊆L.biUnion V:=by
    intro x hx
    obtain ⟨xz,l,lc,sl,pos⟩:=mem_filter.mp hx
    obtain ⟨r,hr⟩:=card_pos.mp pos
    obtain ⟨rm,dj⟩:=mem_filter.mp hr
    exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨(mem_inter.mp lc).2,sl⟩,
      mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨(mem_inter.mp rm).2,dj⟩,
        mem_filter.mpr ⟨xz,(mem_inter.mp lc).1,(mem_inter.mp rm).1⟩⟩⟩
  have bound (l) (hl:l∈L):(V l).card≤3*holes E l:=by
    rw [mul_comm]
    unfold V holes
    apply card_biUnion_le_card_mul
    intro r hr
    exact joint l (mem_filter.mp hl).1 (mem_filter.mp hl).2 r (mem_filter.mp hr).1
  have m1:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [← mul_sum] at m1
  have dd:(∑ x∈Z,∑ l∈S x∩D,holes E l)≤∑ l∈D,holes E l:=by
    have w:=holes_sum_cap (le_refl ((D ×ˢ E).filter fun p=>Disjoint p.1 p.2).card)
      (fun l hl _=>unique l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
    rw [card_filter,sum_product] at w
    simpa only [D,holes,card_filter] using w
  have total:(∑ l∈D,holes E l)+(∑ l∈L,holes E l)+q≤10:=by
    have h:(∑ l∈D,holes E l)+(∑ l∈L,holes E l)=∑ l∈C,holes E l:=by
      rw [add_comm]
      exact sum_filter_add_sum_filter_not C (fun l=>l.card=7) (holes E)
    rw [h]
    rw [card_filter,sum_product] at pairs
    unfold holes
    simp only [card_filter]
    exact pairs
  omega
end OMA.S_g_gasca_maeztu_7.Smaller
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point→Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem weak_union {I:Type} [DecidableEq I] {P:Finset I} {V:I→Finset Point}
    (pair:∀D∈P,∀Q∈P,D≠Q→(V D∩V Q).card≤1) :
    2*(∑ D∈P,(V D).card)+P.card≤2*(P.biUnion V).card+P.card*P.card:=by
  induction P using Finset.induction_on with
  | empty=>simp
  | @insert a P ap ih =>
    have h:=ih (fun d hd q hq=>pair d (mem_insert_of_mem hd) q (mem_insert_of_mem hq))
    have u:V a∩P.biUnion V⊆P.biUnion (fun d=>V a∩V d):=by
      intro x hx
      obtain ⟨xa,xp⟩:=mem_inter.mp hx
      obtain ⟨d,dp,xd⟩:=mem_biUnion.mp xp
      exact mem_biUnion.mpr ⟨d,dp,mem_inter.mpr ⟨xa,xd⟩⟩
    have v:=(card_le_card u).trans (card_biUnion_le_card_mul P (fun d=>V a∩V d) 1
      (fun d dp=>pair a (mem_insert_self ..) d (mem_insert_of_mem dp) (fun e=>ap (e.symm ▸ dp))))
    have n:=card_union_add_card_inter (V a) (P.biUnion V)
    rw [sum_insert ap,card_insert_of_notMem ap,biUnion_insert,add_mul,mul_add P.card,one_mul,mul_one]
    omega

theorem force_22 {G:Finset (Finset (Finset Point))}
    (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,∀l∈R,IsLine A l)
    (dis:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (big:22≤∑ x∈Z,(S x∩G.biUnion id).card)
    (row:∀D∈G,
      let k:=(D.filter fun l=>l.card=7).card
      let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
      let t:=∑ l∈D,f l
      t≤6∧(5≤ t→k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7 ∧
        t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b)) :
    ∀x∈Z,1≤(S x∩G.biUnion id).card:=by
  let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
  let t:=fun D:Finset (Finset Point)=>∑ l∈D,f l
  let P:=G.filter fun D=>5≤ t D
  have eq:(∑ D∈G,t D)=∑ x∈Z,(S x∩G.biUnion id).card:=by
    have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=dis
    change (∑ D∈G,∑ l∈id D,f l)=_
    rw [← sum_biUnion pd]
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _=>?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  have pick (D) (hd:D∈P):∃b∈D,∃l∈D,
      t D≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b:=by
    obtain ⟨_,b,bd,l,ld,_,_,pay,inc⟩:=(row D (mem_filter.mp hd).1).2 (mem_filter.mp hd).2
    exact ⟨b,bd,l,ld,pay,inc⟩
  choose! b bd l ld size inc using pick
  let V:=fun D=>Z.filter fun x=>l D∈S x
  have pair (D) (hd:D∈P) (Q) (hq:Q∈P) (n:D≠Q) :
      (V D∩V Q).card≤1 :=
    (card_le_card (inter_subset_inter (inc D hd) (inc Q hq))).trans
      ((fam D (mem_filter.mp hd).1 _ (bd D hd)).overlap
        (fam Q (mem_filter.mp hq).1 _ (bd Q hq))
        (fun e=>disjoint_left.mp (dis D (mem_filter.mp hd).1 Q (mem_filter.mp hq).1 n)
          (bd D hd) (e.symm ▸ bd Q hq)))
  have hi:=weak_union pair
  have sub:P.biUnion V⊆Z:=biUnion_subset.mpr fun D _=>filter_subset ..
  have low:=card_le_card (show P⊆G from filter_subset ..)
  have upper:=sum_le_sum (s:=P) size
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at upper
  have lim:(∑ D∈P,t D)≤ P.card*6:=by
    have n:=sum_le_sum (s:=P) (fun D hd=>(row D (mem_filter.mp hd).1).1)
    rw [sum_const,smul_eq_mul] at n
    exact n
  have c:(∑ D∈G \ P,t D)≤(4-P.card)*4:=by
    have p (D) (hd:D∈G \ P):t D≤4:=by
      obtain ⟨dg,np⟩:=mem_sdiff.mp hd
      by_contra! d
      exact np (mem_filter.mpr ⟨dg,d⟩)
    have h:=sum_le_sum p
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show P⊆G from filter_subset ..),g] at h
    exact h
  have add:=sum_sdiff (show P⊆G from filter_subset ..) (f:=t)
  have ub:P.card*P.card≤7*P.card - 12:=by
    have lo:3≤ P.card:=by omega
    have hi':P.card≤4:=by omega
    interval_cases P.card <;> decide
  change (∑ D∈P,t D)≤(∑ D∈P,(V D).card)+P.card at upper
  have same:P.biUnion V=Z:=eq_of_subset_of_card_le sub (by omega)
  intro x hx
  rw [← same] at hx
  obtain ⟨D,dp,xd⟩:=mem_biUnion.mp hx
  exact card_pos.mpr ⟨l D,mem_inter.mpr ⟨(mem_filter.mp xd).2,
    mem_biUnion.mpr ⟨D,(mem_filter.mp dp).1,ld _ dp⟩⟩⟩
end OMA.S_g_gasca_maeztu_7.LowFive
end


section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem aux28_inc_paid_extra (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0)+(if 7≤ c+b then 2 else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0):=by
  by_cases big:7≤ c+b
  · rw [if_pos big]
    generalize hx:c+b=d at cap big ⊢
    interval_cases d <;> norm_num [weight,penalty,indicator] <;> split_ifs <;> grind
  · rw [if_neg big]
    exact inc_paid c b cap lo Z U z u
end OMA.S_g_gasca_maeztu_7.XM
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end


section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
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
    (Z.filter fun x=>l∈S x∧t∈S x).card≤3:=by
  let M:=A \ R.biUnion id
  let K:=(users A S l \ M)∩users A S t
  obtain ⟨lines,_,_⟩:=families _ rg
  have za:Z⊆A:=core.trans (biUnion_subset.mpr fun a ha=>(lines a ha).sub)
  have small:(users A S l \ M).card≤3∨(users A S l).card=11:=by
    have u:M⊆users A S l:=fun x hx =>
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force _ rg x hx hl⟩
    have miss:M.card=6:=gc.1
    rw [card_sdiff_of_subset u,miss]
    by_cases big:10≤(users A S l).card
    · exact Or.inr (pencil_many h cap cov four three (lines _ hl) seven big)
    exact Or.inl (by omega)
  have bound:K.card≤3:=by
    rcases small with lo|high
    · exact (card_le_card inter_subset_left).trans lo
    exact (poly_joint_bound h cap cov four three g families apart force short all
      rg gc budget hl seven high out tl).1
  refine (card_le_card ?_).trans bound
  intro x hx
  obtain ⟨xz,lx,tx⟩:=mem_filter.mp hx
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨za xz,lx⟩,
    fun z=>(mem_sdiff.mp z).2 (core xz)⟩,mem_filter.mpr ⟨za xz,tx⟩⟩
end OMA.S_g_gasca_maeztu_7.Mark
end


section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
def HasGrid (T:Finset (Finset Point)):Prop :=
  ∃P Q:Finset (Finset Point),P⊆T∧Q⊆T∧P.card=3∧Q.card=3 ∧
    Disjoint P Q∧∀a∈P,∀b∈Q,Disjoint a b
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
    {E:Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7.XM
end


section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem lift_biclique {A:Finset Point} {T:Finset (Finset Point)} {v:Finset Point→Vec}
    (good:∀l∈T,IsLine A l∧5≤ l.card)
    (inj:Set.InjOn v T) (dis:Distinct (T.image v))
    (hv:∀l∈T,∀p∈A,v l ⬝ᵥ nodeForm p=0↔p∈l)
    (node:∀p∈A,(pencil (T.image v) (nodeForm p)).card=valency T p)
    (sat:∀p∈A,3≤ valency T p)
    (geo:∃P Q:Finset Vec,P⊆T.image v∧Q⊆T.image v∧P.card=3∧Q.card=3 ∧
      Disjoint P Q∧∀a∈P,∀b∈Q,{a,b}∈vertices (T.image v)) :
    ∃P Q:Finset (Finset Point),P⊆T∧Q⊆T∧P.card=3∧Q.card=3 ∧
      Disjoint P Q∧∀a∈P,∀b∈Q,Disjoint a b:=by
  obtain ⟨P,Q,pl,ql,pc,qc,pq,ord⟩:=geo
  let F (S:Finset Vec):=T.filter fun l=>v l∈S
  have cardF (S:Finset Vec) (sub:S⊆T.image v):(F S).card=S.card:=by
    have e:(F S).image v=S:=by
      ext a
      constructor
      · intro ha
        obtain ⟨l,hl,rfl⟩:=mem_image.mp ha
        exact (mem_filter.mp hl).2
      · intro ha
        obtain ⟨l,hl,rfl⟩:=mem_image.mp (sub ha)
        exact mem_image_of_mem v (mem_filter.mpr ⟨hl,ha⟩)
    exact (card_image_of_injOn (inj.mono (show F S⊆T from filter_subset _ _))).symm.trans
      (congrArg card e)
  refine ⟨F P,F Q,filter_subset _ _,filter_subset _ _,(cardF P pl).trans pc,(cardF Q ql).trans qc,
    disjoint_left.mpr (fun _ a b=>disjoint_left.mp pq (mem_filter.mp a).2 (mem_filter.mp b).2),?_⟩
  intro a ha b hb
  obtain ⟨at',ap⟩:=mem_filter.mp ha
  obtain ⟨bt',bq⟩:=mem_filter.mp hb
  have ne:v a≠v b:=fun eq=>disjoint_left.mp pq (eq ▸ ap) bq
  obtain ⟨_,_,x,nx,e⟩:=mem_filter.mp (ord _ ap _ bq)
  have am:v a∈pencil (T.image v) x:=by rw [← e]; simp
  have bm:v b∈pencil (T.image v) x:=by rw [← e]; simp
  refine disjoint_left.mpr ?_
  intro p pa pb
  have pA:=(good a at').1.sub pa
  have pe:=pencil_unique dis nx (nodeForm_ne p) ne am bm
    (mem_filter.mpr ⟨mem_image_of_mem v at',(hv a at' p pA).mpr pa⟩)
    (mem_filter.mpr ⟨mem_image_of_mem v bt',(hv b bt' p pA).mpr pb⟩)
  have lo:=sat p pA
  rw [← node p pA,← pe,← e] at lo
  have two:({v a,v b}:Finset Vec).card≤2:=card_le_two
  omega

theorem arrangement_of_cap {L:Finset Vec} (dis:Distinct L)
    (big:23≤ L.card) (cap:∀x:Vec,x≠0→(pencil L x).card≤8) :
    Arrangement L:=by
  have size:∀S∈vertices L,2≤ S.card∧S.card≤8:=by
    intro S hS
    obtain ⟨_,two,x,nx,rfl⟩:=mem_filter.mp hS
    exact ⟨two,cap x nx⟩
  have arr:Arrangement L:=by
    refine ⟨card_pos.mp (by omega),fun l hl=>?_,dis,fun l hl=>?_⟩
    · obtain ⟨m,hm,ne⟩:=exists_mem_ne (by omega:1<L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub:L.erase l⊆((vertices L).filter fun S=>l∈S).biUnion (·.erase l):=by
        intro m hm
        obtain ⟨ne,hm⟩:=mem_erase.mp hm
        obtain ⟨S,hS,ls,ms⟩:=joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,ls⟩,mem_erase.mpr ⟨ne,ms⟩⟩
      have c:=(card_le_card sub).trans (card_biUnion_le_card_mul _ _ 7 fun S hS=>by
        have:=size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  exact arr
end XMGascaBudget
end


section
namespace XMGascaArr.Face
open Finset XMGascaBudget XMGascaFaces
open scoped Classical Matrix

theorem sphere_slack_aux {L:Finset Vec} (arr:Arrangement L)
    (many:L.card=25) (cap:∀x:Vec,x≠0→(pencil L x).card≤8)
    (j:ℕ) (lim:j≤1)
    (low:580+4*j≤∑ S∈vertices L,weight S.card)
    (vc:(vertices L).card=36+((vertices L).filter (·.card=2)).card+j)
    (ic:(∑ S∈vertices L,S.card)=150+2*((vertices L).filter (·.card=2)).card+3*j) :
    9*(∑ C∈T L,(walls L C).card)<25*(T L).card+2*(∑ C∈T L,(dbl L C).card):=by
  have good:=arr.good
  have dis:Distinct L:=arr.distinct
  have size:∀S∈vertices L,2≤ S.card∧S.card≤8:=by
    intro S hS
    obtain ⟨_,two,x,nx,rfl⟩:=mem_filter.mp hS
    exact ⟨two,cap x nx⟩
  have f:=faceInequality L arr
  have e:2*∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) +
      ∑S∈vertices L,(weight S.card:ℤ)+∑ S∈vertices L,(S.card:ℤ) =
      ∑S∈vertices L,(S.card:ℤ)*S.card:=by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun S hS=>?_
    obtain ⟨lo,hi⟩:=size S hS
    generalize S.card=j at lo hi
    interval_cases j <;> norm_num [weight,penalty,indicator]
  have p:=pair_count dis
  have f8:(8:ℤ)≤∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)):=by
    by_contra! bad
    have eq:(7:ℤ)=∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)):=by omega
    obtain ⟨a,b⟩:=face_quad arr (by omega) eq
    omega
  rw [many] at p
  norm_num at p
  zify at p low
  have f8':(10:ℤ) - 2*j≥∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)):=by
    linarith only [f8,p,e,low]
  have E:(T L).card=_:=euler arr.nonempty good
  have W:∑ C∈T L,(walls L C).card≤4*∑ S∈vertices L,S.card:=by
    calc _=∑ l∈L,((T L).filter (fl · l∈T L)).card:=by
          simp only [walls,card_filter]; exact sum_comm
      _≤∑ l∈L,4*((vertices L).filter (l∈·)).card:=sum_le_sum fun l hl=>sides arr hl
      _=_:=by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS=>?_
          obtain ⟨_,x,_,rfl⟩:=mem_vertices.1 hS
          rw [← card_filter,filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x⊆L from filter_subset _ _)]
  have D:8*((vertices L).filter (·.card=2)).card≤∑ C∈T L,(dbl L C).card:=by
    calc _=∑ S∈(vertices L).filter (·.card=2),8:=by
          rw [sum_const,smul_eq_mul,mul_comm]
      _≤∑ S∈(vertices L).filter (·.card=2),((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum fun S hS=>eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _≤∑ S∈vertices L,((T L).filter (S∈dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _=_:=by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _=>?_
          rw [← card_filter,filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C⊆vertices L from filter_subset _ _)]
  have V:∑ S∈vertices L,(S.card - 1)+(vertices L).card=∑ S∈vertices L,S.card:=by
    rw [card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl fun S hS=>Nat.sub_add_cancel (by have:=(mem_vertices.1 hS).1; omega)
  have key:∑ S∈vertices L,(if S.card≤3 then 1 else 7 - 2*(S.card:ℤ)) =
      7*(vertices L).card - 2*((∑ S∈vertices L,S.card:ℕ):ℤ)
        - 2*(((vertices L).filter (·.card=2)).card:ℤ):=by
    rw [card_filter,card_eq_sum_ones]
    push_cast
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun S hS=>?_
    have:=(mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key] at f8' f8
  omega
end XMGascaArr.Face
end


section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem indexed_six {ι:Type*} {I:Finset ι} {f:ι→Finset Vec} {V:Finset (Finset Vec)}
    (mem:∀i∈I,2≤(f i).card→f i∈V)
    (inj:∀i∈I,∀j∈I,2≤(f i).card→f i=f j→i=j)
    (three:∀i∈I,3≤(f i).card)
    (lim:∀S∈V,2≤ S.card∧S.card≤8) :
    (∑ i∈I,weight (f i).card)≤∑ S∈V,weight S.card ∧
    ((∑ i∈I,weight (f i).card)+6≥∑ S∈V,weight S.card →
      ∃j:ℕ,j≤1 ∧
        (∑ i∈I,weight (f i).card)+4*j=∑ S∈V,weight S.card ∧
        V.card=I.card+(V.filter (·.card=2)).card+j ∧
        (∑ S∈V,S.card)=(∑ i∈I,(f i).card)+2*(V.filter (·.card=2)).card+3*j):=by
  have two (i) (hi:i∈I):2≤(f i).card:=le_trans (by decide:2≤3) (three i hi)
  have inc:I.image f⊆V:=by
    intro S hs
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
    exact mem i hi (two i hi)
  have on:Set.InjOn f I:=fun i hi j hj=>inj i hi j hj (two i hi)
  have b:=sum_sdiff inc (f:=fun S=>weight S.card)
  rw [sum_image on] at b
  refine ⟨by omega,?_⟩
  intro eq
  have small:∑ S∈V \ I.image f,weight S.card≤6:=by omega
  let W:=V \ I.image f
  have all:∀S∈W,S.card=2∨S.card=3:=by
    intro S hs
    have z:weight S.card≤6:=(single_le_sum (s:=W) (f:=fun S:Finset Vec=>weight S.card)
      (fun Q _=>Nat.zero_le (weight Q.card)) hs).trans small
    obtain ⟨lo,hi⟩:=lim S (mem_sdiff.mp hs).1
    generalize S.card=n at lo hi z ⊢
    interval_cases n <;> first | decide | exfalso; revert z; decide
  have d:V.filter (·.card=2)=W.filter (·.card=2):=by
    ext S
    constructor
    · intro hS
      obtain ⟨hs,sz⟩:=mem_filter.mp hS
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,?_⟩,sz⟩
      intro u
      obtain ⟨i,hi,rfl⟩:=mem_image.mp u
      have:=three i hi
      omega
    · intro hs
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hs).1).1,(mem_filter.mp hs).2⟩
  let j:=(W.filter fun S=>¬ S.card=2).card
  have e:(∑ S∈W,weight S.card)=4*j:=by
    unfold j
    rw [card_filter,mul_sum]
    refine sum_congr rfl ?_
    intro S hs
    rcases all S hs with a|a <;> rw [a] <;> decide
  have c:(∑ S∈W,S.card)=2*(W.filter (·.card=2)).card+3*j:=by
    unfold j
    rw [card_filter,card_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro S hs
    rcases all S hs with a|a <;> rw [a] <;> decide
  have m:=sum_sdiff inc (f:=fun S=>S.card)
  rw [sum_image on,c] at m
  rw [d]
  have n:=card_sdiff_add_card_eq_card inc
  rw [card_image_of_injOn on] at n
  have eqj:(W.filter (·.card=2)).card+j=W.card :=
    card_filter_add_card_filter_not ..
  refine ⟨j,?_⟩
  unfold W at *
  omega

theorem dual_biclique_slack (geo:∀{L:Finset Vec},Arrangement L→L.card=25 →
    9*(∑ C∈Face.T L,(Face.walls L C).card) <
      25*(Face.T L).card+2*(∑ C∈Face.T L,(Face.dbl L C).card) →
    ∃P Q:Finset Vec,P⊆L∧Q⊆L∧P.card=3∧Q.card=3 ∧
      Disjoint P Q∧∀a∈P,∀b∈Q,{a,b}∈vertices L)
    {A:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:T.card=25)
    (paid:580≤∑ p∈A,weight (valency T p))
    (sat:∀p∈A,3≤ valency T p) (total:(∑ l∈T,l.card)=150) :
    ∃P Q:Finset (Finset Point),P⊆T∧Q⊆T∧P.card=3∧Q.card=3 ∧
      Disjoint P Q∧∀a∈P,∀b∈Q,Disjoint a b:=by
  have ex:∀l:Finset Point,∃v:Vec,l∈T→∀p∈A,v ⬝ᵥ nodeForm p=0↔p∈l:=by
    intro l
    by_cases hl:l∈T
    · obtain ⟨u,_,e⟩:=(good l hl).1
      refine ⟨lineForm u,fun _ p hp=>?_⟩
      rw [lineForm_node,e,lineSet,mem_filter,and_iff_right hp]
    · exact ⟨0,fun k=>absurd k hl⟩
  choose v hv using ex
  have ind:∀l∈T,∀k∈T,l≠k→LinearIndependent ℝ ![v l,v k]:=by
    intro l hl k hk ne
    have key:∀l∈T,∀k∈T,l≠k→∀a b:ℝ,a • v l+b • v k=0→b=0:=by
      intro l hl k hk ne a b z
      by_contra nb
      have overlap:=(good l hl).1.overlap (good k hk).1 ne
      have low:=(good l hl).2
      have sub:l⊆l∩k:=by
        intro p hp
        refine mem_inter.mpr ⟨hp,?_⟩
        have pa:=(good l hl).1.sub hp
        have s:=congrArg (· ⬝ᵥ nodeForm p) z
        simp only [add_dotProduct,smul_dotProduct,zero_dotProduct,(hv l hl p pa).mpr hp,
          smul_zero,zero_add] at s
        exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
      have:=card_le_card sub
      omega
    rw [LinearIndependent.pair_iff]
    exact fun a b z=>⟨key k hk l hl ne.symm b a (by rwa [add_comm]),key l hl k hk ne a b z⟩
  have inj:Set.InjOn v T:=by
    intro l hl k hk e
    by_contra ne
    have i:=ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁:=0) (a₂:=1) rfl) (by decide)
  have dis:Distinct (T.image v):=by
    intro a ha b hb ne
    obtain ⟨l,hl,rfl⟩:=mem_image.mp ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    exact ind l hl k hk fun e=>ne (congrArg v e)
  have size:(T.image v).card=T.card:=card_image_of_injOn inj
  have pen:∀x,(pencil (T.image v) x).card=(T.filter fun l=>v l ⬝ᵥ x=0).card:=by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl=>(mem_filter.mp hl).1)
  have node:∀p∈A,(pencil (T.image v) (nodeForm p)).card=valency T p:=by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl=>hv l hl p hp)
  have seven:∀p∈A,valency T p≤8:=fun p hp=>through_eight h hp _ fun l hl=>by
    obtain ⟨hl,pl⟩:=mem_filter.mp hl
    exact ⟨(good l hl).1,pl,(good l hl).2⟩
  have cap:∀x:Vec,x≠0→(pencil (T.image v) x).card≤8:=by
    intro x nx
    by_cases d:∃l∈T,∃k∈T,l≠k∧v l ⬝ᵥ x=0∧v k ⬝ᵥ x=0∧∃p,p∈l∧p∈k
    · obtain ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩:=d
      have pa:=(good l hl).1.sub pl
      have e:pencil (T.image v) x=pencil (T.image v) (nodeForm p) :=
        pencil_unique dis nx (nodeForm_ne p) (fun e=>ne (inj hl hk e))
          (mem_filter.mpr ⟨mem_image_of_mem v hl,lx⟩) (mem_filter.mpr ⟨mem_image_of_mem v hk,kx⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hl,(hv l hl p pa).mpr pl⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hk,(hv k hk p pa).mpr pk⟩)
      rw [e,node p pa]
      exact seven p pa
    · have pd:((T.filter fun l=>v l ⬝ᵥ x=0:Finset _) :
          Set (Finset Point)).PairwiseDisjoint id:=by
        intro l hl k hk ne
        obtain ⟨hl,lx⟩:=mem_filter.mp hl
        obtain ⟨hk,kx⟩:=mem_filter.mp hk
        exact disjoint_left.mpr fun p pl pk=>d ⟨l,hl,k,hk,ne,lx,kx,p,pl,pk⟩
      have c:=card_le_card (biUnion_subset.mpr fun l hl =>
        (good l (mem_filter.mp hl).1).1.sub:(T.filter fun l=>v l ⬝ᵥ x=0).biUnion id⊆A)
      rw [card_biUnion pd,h.1] at c
      have low:=sum_le_sum (s:=T.filter fun l=>v l ⬝ᵥ x=0)
        (fun l hl=>(good l (mem_filter.mp hl).1).2)
      rw [sum_const,smul_eq_mul] at low
      rw [pen]
      simp only [id_eq] at c
      omega
  have w:=weighted_quad dis (by omega) cap
  have i:=indexed_six (I:=A) (f:=fun p=>pencil (T.image v) (nodeForm p))
    (V:=vertices (T.image v)) (fun p _ two=>pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e=>by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l,hl,k,hk,lk⟩:=one_lt_card.mp two
      have other:∀m∈T,p∈m→q∈m:=by
        intro m hm pm
        have a:v m∈pencil (T.image v) (nodeForm p) :=
          mem_filter.mpr ⟨mem_image_of_mem v hm,(hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mem_filter.mp a).2
      obtain ⟨hl,pl⟩:=mem_filter.mp hl
      obtain ⟨hk,pk⟩:=mem_filter.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mem_inter.mpr ⟨pl,pk⟩) q (mem_inter.mpr ⟨other l hl pl,other k hk pk⟩)))
    (fun p hp=>by rw [node p hp]; have:=sat p hp; omega)
    (fun S hs=>by
      obtain ⟨_,two,x,nx,rfl⟩:=mem_filter.mp hs
      exact ⟨two,cap x nx⟩)
  have d:∑ p∈A,valency T p=∑ l∈T,l.card:=by
    unfold valency
    rw [FourFam.occ,sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l hl).1.sub)]
  have a:∑ p∈A,weight (pencil (T.image v) (nodeForm p)).card =
      ∑p∈A,weight (valency T p):=sum_congr rfl fun p hp=>by rw [node p hp]
  have b:∑ p∈A,(pencil (T.image v) (nodeForm p)).card=∑ l∈T,l.card :=
    (sum_congr rfl node).trans d
  obtain ⟨ile,im⟩:=i
  have big:(T.image v).card=25:=size.trans many
  have wle:=w.1
  rw [big] at wle
  obtain ⟨j,small,eq,vc,ic⟩:=im (by omega)
  rw [h.1] at vc
  rw [b,total] at ic
  have arr:=arrangement_of_cap dis (by omega) cap
  exact lift_biclique good inj dis hv node sat
    (geo arr big (Face.sphere_slack_aux arr big cap j small (by omega) vc ic))
end XMGascaBudget
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P:Finset Vec}

theorem sizeFacts (arr:Arrangement L) (hc:C∈T L) :
    3≤(walls L C).card∧(dbl L C).card≤(walls L C).card ∧
    ((walls L C).card=(dbl L C).card→∀a∈walls L C,deg L C a=2):=by
  have H:=handshake arr.good hc
  have dl:∀l∈walls L C,deg L C l≤2:=fun l hl=>deg_le arr.good C (mem_walls.1 hl).1
  have hi:=sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul,H] at hi
  refine ⟨?_,by omega,?_⟩
  · by_contra h
    exact blocked (A:=∅) (B:=walls L C) arr hc (by simp) (by omega) (fun _ h=>Or.inr h)
      (by simp)
  intro eq l hl
  by_contra ne
  have s:=sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sum_const,smul_eq_mul] at s
  omega
end XMGascaArr.Face
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P:Finset Vec}

theorem thisQuad (arr:Arrangement L) (t:tight L C)
    (hc:C∈T L) (four:(walls L C).card=4) :
    (quiet L C).card=2∧(quiet L C)∈dbl L C ∧
    ∀a∈walls L C,deg L C a=2:=by
  obtain ⟨_,small,degs⟩:=(shape arr hc t).resolve_left (by omega)
  have sum:(busy L C).card+(quiet L C).card=4 :=
    (card_filter_add_card_filter_not ..).trans four
  have q:(quiet L C).card=2:=by omega
  refine ⟨q,?_,degs⟩
  have dd:(dbl L C).card=4:=by
    have:=handshake arr.good hc
    rw [sum_congr rfl degs,sum_const,smul_eq_mul,four] at this
    omega
  have both:busy L C∈dbl L C:=by
    obtain ⟨a,b,ne,e⟩:=card_eq_two.mp small
    obtain ⟨ha,sa⟩:=mem_filter.mp (show a∈busy L C by rw [e];simp)
    obtain ⟨hb,sb⟩:=mem_filter.mp (show b∈busy L C by rw [e];simp)
    rw [e]
    exact adjacent arr hc four ha hb ne sa sb
  by_contra no
  have lower (S) (hs:S∈dbl L C):1≤(S∩busy L C).card:=by
    by_contra! zero
    apply no
    have sub:S⊆quiet L C:=by
      intro l hl
      have w:=dbl_walls arr.good hc hs hl
      exact mem_filter.mpr ⟨w,fun e=>(not_lt_of_ge (card_pos.mpr
        ⟨l,mem_inter.mpr ⟨hl,mem_filter.mpr ⟨w,e⟩⟩⟩)) zero⟩
    rwa [← eq_of_subset_of_card_le sub (by rw [q,(mem_dbl.mp hs).1])]
  have v:=sum_lt_sum lower ⟨_,both,by rw [inter_self,small]; decide⟩
  rw [sum_const,smul_eq_mul,mul_one,dd,← FourFam.occ] at v
  change 4<∑ l∈busy L C,deg L C l at v
  rw [sum_congr (show busy L C=busy L C from rfl) (g:=fun _=>2) fun l hl=>degs l (mem_filter.mp hl).1,
    sum_const,smul_eq_mul,small] at v
  omega

theorem quietStrong (arr:Arrangement L) (_hc:C∈T L)
    {a:Vec} (ha:a∈quiet L C) (da:deg L C a=2)
    (t:tight L (fl C a)) :
    (walls L (fl C a)).card=4∧∀l∈walls L (fl C a),deg L (fl C a) l=2:=by
  obtain ⟨wa,ns⟩:=mem_filter.mp ha
  rcases shape arr (mem_walls.mp wa).2 t with ⟨tri,_⟩|⟨four,_,degs⟩
  · exact False.elim (ns (by simp [send,deg_fl,da,tri]))
  exact ⟨four,degs⟩
end XMGascaArr.Face
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
noncomputable def activeQ (L C:Finset Vec):=(quiet L C).filter (fun a=>deg L C a=2)
noncomputable def finerDebt (L C:Finset Vec):Finset (Finset Vec) :=
  if tight L C∨((walls L C).card=4∧(dbl L C).card=4) then ∅ else
    (if 4≤(walls L C).card then (activeQ L C).image (fl C) else ∅) ∪
    (((dbl L C).filter (fun S=>S⊆activeQ L C)).image (symmDiff C))
end XMGascaArr.Face
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P:Finset Vec}
def ordinaryFour (L C:Finset Vec):Prop :=
  (walls L C).card=4∧∀l∈walls L C,deg L C l=2

theorem nearFine (arr:Arrangement L) (hc:C∈T L) (four:(walls L C).card=4)
    {a:Vec} (ha:a∈quiet L C) (da:deg L C a=2)
    (n:¬ ordinaryFour L (fl C a)):C∈finerDebt L (fl C a):=by
  have nt:¬ tight L (fl C a):=fun t=>n (quietStrong arr hc ha da t)
  obtain ⟨wa,ns⟩:=mem_filter.mp ha
  obtain ⟨al,ht⟩:=mem_walls.mp wa
  have low:=(sizeFacts arr ht).1
  have big:4≤(walls L (fl C a)).card:=by
    by_contra! small
    exact ns (by simp [send,deg_fl,da,show (walls L (fl C a)).card=3 by omega])
  have no:¬ ((walls L (fl C a)).card=4∧(dbl L (fl C a)).card=4) :=
    fun h=>n ⟨h.1,(sizeFacts arr ht).2.2 (h.1.trans h.2.symm)⟩
  rw [finerDebt,if_neg (not_or.mpr ⟨nt,no⟩),if_pos big]
  refine mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_walls.mpr
    ⟨al,?_⟩,?_⟩,?_⟩,fl_fl ..⟩)
  · rwa [fl_fl]
  · simp [fl_fl,send,four]
  rwa [deg_fl]

theorem farFine (arr:Arrangement L) (hp:P∈T L)
    {a b:Vec} (ab:a≠b) (pair:({a,b}:Finset Vec)∈dbl L P)
    (fa:(walls L (fl P a)).card=4)
    (fb:(walls L (fl P b)).card=4)
    (da:deg L P a=2) (db:deg L P b=2)
    (bad:¬ ((walls L P).card=4∧∀l∈walls L P,deg L P l=2)) :
    fl (fl P a) b∈finerDebt L P:=by
  have wa:=dbl_walls arr.good hp pair (show a∈({a,b}:Finset Vec) by simp)
  have wb:=dbl_walls arr.good hp pair (show b∈({a,b}:Finset Vec) by simp)
  have nt:¬ tight L P:=by
    intro t
    rcases shape arr hp t with ⟨tri,small⟩|⟨f,_,d⟩
    · have sub:({a,b}:Finset Vec)⊆walls L P:=by
        simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨wa,wb⟩
      have le:=(sum_le_sum_of_subset (f:=send L P) sub).trans small
      simp [sum_pair ab,send,tri,da,db] at le
    exact bad ⟨f,d⟩
  have nf:(walls L P).card≠4∨(dbl L P).card≠4:=by
    by_contra! h
    exact bad ⟨h.1,(sizeFacts arr hp).2.2 (h.1.trans h.2.symm)⟩
  have no:¬ ((walls L P).card=4∧(dbl L P).card=4):=by tauto
  rw [finerDebt,if_neg (not_or.mpr ⟨nt,no⟩)]
  have sub:({a,b}:Finset Vec)⊆activeQ L P:=by
    simp only [insert_subset_iff,singleton_subset_iff,activeQ,quiet,mem_filter]
    exact ⟨⟨⟨wa,by simp [send,fa]⟩,da⟩,⟨⟨wb,by simp [send,fb]⟩,db⟩⟩
  refine mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨pair,sub⟩,?_⟩)
  ext k
  simp only [mem_symmDiff,mem_insert,mem_singleton,mem_fl]
  grind
end XMGascaArr.Face
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P:Finset Vec}
noncomputable def targets (L P:Finset Vec) :=
  (dbl L P).filter fun S=>S⊆activeQ L P ∧
    (∀a∈S,ordinaryFour L (fl P a))∧(walls L (symmDiff P S)).card=4
noncomputable def reducedDebt (L P:Finset Vec) :=
  (finerDebt L P).filter fun C =>
    (walls L P).card=3→C∈(targets L P).image (symmDiff P)

theorem backFlip {a b:Vec} (ab:a≠b) :
    symmDiff P ({a,b}:Finset Vec)=fl (fl P a) b:=by
  ext k
  simp only [mem_symmDiff,mem_insert,mem_singleton,mem_fl]
  grind

theorem nearReduce (arr:Arrangement L) (hc:C∈T L) (four:(walls L C).card=4)
    {a:Vec} (ha:a∈quiet L C) (da:deg L C a=2)
    (n:¬ ordinaryFour L (fl C a)):C∈reducedDebt L (fl C a):=by
  refine mem_filter.mpr ⟨nearFine arr hc four ha da n,fun tri=>?_⟩
  exact False.elim ((mem_filter.mp ha).2 (by simp [send,tri,deg_fl,da]))

theorem reducedAccount (arr:Arrangement L) (hc:C∈T L)
    (tc:tight L C) (four:(walls L C).card=4)
    (none:¬ (∃C a b,C∈T L∧({a,b}:Finset Vec)∈dbl L C ∧
    (walls L C).card=4∧(∀l∈walls L C,deg L C l=2) ∧
    (walls L (fl C a)).card=4∧(∀l∈walls L (fl C a),deg L (fl C a) l=2) ∧
    (walls L (fl C b)).card=4∧(∀l∈walls L (fl C b),deg L (fl C b) l=2) ∧
    (walls L (fl (fl C a) b)).card=4 ∧
    ∀l∈walls L (fl (fl C a) b),deg L (fl (fl C a) b) l=2)) :
    C∈(T L).biUnion (reducedDebt L):=by
  obtain ⟨q,mem,deg0⟩:=thisQuad arr tc hc four
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp q
  have ha:a∈quiet L C:=by rw [eq]; simp
  have hb:b∈quiet L C:=by rw [eq]; simp
  have wa:=(mem_filter.mp ha).1
  have wb:=(mem_filter.mp hb).1
  have ta:=(mem_walls.mp wa).2
  have tb:=(mem_walls.mp wb).2
  by_cases qa:ordinaryFour L (fl C a)
  case neg=>exact mem_biUnion.mpr ⟨_,ta,nearReduce arr hc four ha (deg0 _ wa) qa⟩
  by_cases qb:ordinaryFour L (fl C b)
  case neg=>exact mem_biUnion.mpr ⟨_,tb,nearReduce arr hc four hb (deg0 _ wb) qb⟩
  obtain ⟨fa,da⟩:=qa
  obtain ⟨fb,db⟩:=qb
  let P:=fl (fl C a) b
  have pa:fl P a=fl C b:=by
    unfold P
    rw [flips C a b,fl_fl]
  have pb:fl P b=fl C a:=fl_fl ..
  have cp:fl (fl P a) b=C:=by rw [pa,fl_fl]
  have ma:=dbl_fl mem ha
  have mb:=dbl_fl mem hb
  have wba:=dbl_walls arr.good ta ma hb
  have wab:=dbl_walls arr.good tb mb ha
  have hp:P∈T L:=(mem_walls.mp wba).2
  have pair:({a,b}:Finset Vec)∈dbl L P:=by rw [← eq]; exact dbl_fl ma hb
  have na:deg L P a=2:=by rw [← deg_fl L P a,pa]; exact db _ wab
  have nb:deg L P b=2:=by rw [← deg_fl L P b,pb]; exact da _ wba
  have bad:¬ ((walls L P).card=4∧∀l∈walls L P,deg L P l=2):=by
    intro h
    exact none ⟨C,a,b,hc,eq ▸ mem,four,deg0,fa,da,fb,db,h⟩
  refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨cp ▸ farFine arr hp ab pair
    (by rwa [pa]) (by rwa [pb]) na nb bad,fun _=>?_⟩⟩
  have sc:symmDiff P ({a,b}:Finset Vec)=C:=(backFlip ab).trans cp
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨pair,?_,?_,by rwa [sc]⟩,sc⟩
  · have pa':=dbl_walls arr.good hp pair (show a∈({a,b}:Finset Vec) by simp)
    have pb':=dbl_walls arr.good hp pair (show b∈({a,b}:Finset Vec) by simp)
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
variable {L P:Finset Vec}

theorem triOpp (arr:Arrangement L) (hp:P∈T L) (tri:(walls L P).card=3)
    {a b c:Vec} (h:walls L P={a,b,c}) (_full:(dbl L P).card=3)
    (t:tight L (fl P a)) (f:(walls L (fl P a)).card=4) :
    (walls L (fl (fl P a) b)).card=3∨(walls L (fl (fl P a) c)).card=3:=by
  obtain ⟨al,hq⟩:=mem_walls.mp (show a∈walls L P by rw [h]; simp)
  obtain ⟨_,size,degs⟩:=(shape arr hq t).resolve_left (by omega)
  have wa:a∈walls L (fl P a):=mem_walls.mpr ⟨al,by rwa [fl_fl]⟩
  have da:=degs a wa
  rw [deg_fl] at da
  have sa:send L (fl (fl P a) a) a=1:=by simp [fl_fl,send,tri,da]
  obtain ⟨d,hd,ne⟩:=exists_mem_ne (show 1<(busy L (fl P a)).card by omega) a
  obtain ⟨wd,sd⟩:=mem_filter.mp hd
  have ad:=adjacent arr hq f wa wd ne.symm sa sd
  have flip:=dbl_fl ad (show a∈({a,d}:Finset Vec) by simp)
  rw [fl_fl] at flip
  have dp:d∈walls L P:=dbl_walls arr.good hp flip (by simp)
  rw [h,mem_insert,mem_insert,mem_singleton] at dp
  have sz:(walls L (fl (fl P a) d)).card=3:=by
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
variable {L C:Finset Vec} {a b x y z:Vec}
lemma qg_diff (ab:({a,b}:Finset Vec)∈dbl L C):a≠b:=by
  intro e
  have h:=(mem_dbl.mp ab).1
  simp [e] at h
lemma qg_symm (ab:({a,b}:Finset Vec)∈dbl L C) :
    ({b,a}:Finset Vec)∈dbl L C:=by rwa [pair_comm]
lemma qg_two (ab:({a,b}:Finset Vec)∈dbl L C)
    (ax:({a,x}:Finset Vec)∈dbl L C) (bx:b≠x)
    (d:deg L C a=2) (ay:({a,y}:Finset Vec)∈dbl L C) :
    y=b∨y=x:=by
  have ne:({a,b}:Finset Vec)≠{a,x}:=by
    intro h
    have m:b∈({a,b}:Finset Vec):=by simp
    rw [h] at m
    simp [bx,(qg_diff ab).symm] at m
  have eq:(dbl L C).filter (a∈·)={{a,b},{a,x}}:=by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
      exact ⟨⟨ab,by simp⟩,ax,by simp⟩
    · rw [card_pair ne]
      exact d.le
  have hy:({a,y}:Finset Vec)∈(dbl L C).filter (a∈·) :=
    mem_filter.mpr ⟨ay,by simp⟩
  have m:y∈({a,y}:Finset Vec):=by simp
  rw [eq,mem_insert,mem_singleton] at hy
  rcases hy with h|h
  · rw [h] at m
    exact Or.inl ((mem_insert.mp m).resolve_left (qg_diff ay).symm |> mem_singleton.mp)
  · rw [h] at m
    exact Or.inr ((mem_insert.mp m).resolve_left (qg_diff ay).symm |> mem_singleton.mp)
lemma qg_complete (arr:Arrangement L) (hc:C∈T L)
    (f:(walls L C).card=4) (d:∀l∈walls L C,deg L C l=2)
    (ab:({a,b}:Finset Vec)∈dbl L C)
    (ax:({a,x}:Finset Vec)∈dbl L C) (bx:b≠x)
    (by':({b,y}:Finset Vec)∈dbl L C) (ay:a≠y) :
    ({x,y}:Finset Vec)∈dbl L C:=by
  have aw:a∈walls L C:=dbl_walls arr.good hc ab (by simp)
  have bw:b∈walls L C:=dbl_walls arr.good hc ab (by simp)
  have xw:x∈walls L C:=dbl_walls arr.good hc ax (by simp)
  have lt:({a,b,x}:Finset Vec).card<(walls L C).card:=by
    rw [f]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨z,zw,zne⟩:=exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at zne
  obtain ⟨za,zb,zx⟩:=zne
  obtain ⟨m,n,zm,zn,mn,hm,hn⟩:=nbrs (d z zw)
  have ma:∀{l},({z,l}:Finset Vec)∈dbl L C→l≠a:=by
    intro l zl e
    subst l
    exact (qg_two ab ax bx (d _ aw) (qg_symm zl)).elim zb zx
  have e:walls L C={z,a,m,n}:=by
    symm
    have sub:({z,a,m,n}:Finset Vec)⊆walls L C:=by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨zw,aw,dbl_walls arr.good hc hm (by simp),dbl_walls arr.good hc hn (by simp)⟩
    refine eq_of_subset_of_card_le sub ?_
    rw [f,card_insert_of_notMem (by simp [za,zm,zn]:z∉({a,m,n}:Finset Vec)),
      card_eq_three.mpr ⟨a,m,n,(ma hm).symm,(ma hn).symm,mn,rfl⟩]
  have both (l) (lw:l∈walls L C) (la:a≠l) (lz:z≠l) :
      ({l,z}:Finset Vec)∈dbl L C:=by
    rw [e] at lw
    simp only [mem_insert,mem_singleton] at lw
    rcases lw with rfl|rfl|rfl|rfl
    · exact False.elim (lz rfl)
    · exact False.elim (la rfl)
    · exact qg_symm hm
    · exact qg_symm hn
  have yz:=(qg_two (qg_symm ab) (both b bw (qg_diff ab) zb) (Ne.symm za) (d b bw) by').resolve_left ay.symm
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
variable {L C:Finset Vec} {a b x y z:Vec}
lemma qg_match {c u:Vec} (ab:({a,b}:Finset Vec)∈dbl L C)
    (cl:c∈L) (ca:c≠a) (cb:c≠b)
    (cu:0<sg C c*(c ⬝ᵥ u)) :
    ∃z:Vec,z≠0∧a ⬝ᵥ z=0∧b ⬝ᵥ z=0∧c ⬝ᵥ z=c ⬝ᵥ u ∧
      ∀k∈L,0≤ sg C k*(k ⬝ᵥ z):=by
  obtain ⟨_,p,_,ep,hp⟩:=mem_dbl.mp ab
  have cp:0<sg C c*(c ⬝ᵥ p):=by
    refine lt_of_le_of_ne (hp c cl) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      simp [n] at cu
    intro n
    have m:c∈pencil L p:=mem_pencil.mpr ⟨cl,n⟩
    simp [← ep,ca,cb] at m
  let d:=sg C c*(c ⬝ᵥ u) / (sg C c*(c ⬝ᵥ p))
  have pos:0<d:=div_pos cu cp
  have e:c ⬝ᵥ (d • p)=c ⬝ᵥ u:=by
    have mul:d*(sg C c*(c ⬝ᵥ p))=sg C c*(c ⬝ᵥ u):=div_mul_cancel₀ _ cp.ne'
    rw [dotProduct_smul,smul_eq_mul]
    apply mul_left_cancel₀ (show sg C c≠0 by intro n; simp [n] at cu)
    linarith only [mul]
  refine ⟨d • p,?_,?_,?_,e,?_⟩
  · intro nz
    rw [← e,nz] at cu
    simp at cu
  · rw [dotProduct_smul,(mem_pencil.mp (show a∈pencil L p by rw [← ep]; simp)).2,smul_zero]
  · rw [dotProduct_smul,(mem_pencil.mp (show b∈pencil L p by rw [← ep]; simp)).2,smul_zero]
  intro k kl
  rw [dotProduct_smul,smul_eq_mul]
  linarith only [mul_nonneg pos.le (hp k kl)]
lemma qg_triangle {c:Vec} (arr:Arrangement L) (f:(walls L C).card=4)
    (ab:({a,b}:Finset Vec)∈dbl L C) (bc:({b,c}:Finset Vec)∈dbl L C)
    (ca:({c,a}:Finset Vec)∈dbl L C):False:=by
  obtain ⟨k,kw,ko⟩:=exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (show ({a,b,c}:Finset Vec).card≤3 from card_le_three)
      (show 3<(walls L C).card by omega))
  simp only [mem_insert,mem_singleton,not_or] at ko
  obtain ⟨ka,kb,kc⟩:=ko
  obtain ⟨kl,kt⟩:=mem_walls.mp kw
  obtain ⟨_,u,hu⟩:=mem_T.mp kt
  have al:a∈L:=dbl_sub ab (by simp)
  have bl:b∈L:=dbl_sub ab (by simp)
  have cl:c∈L:=dbl_sub bc (by simp)
  have au:=hu a al
  have bu:=hu b bl
  have cu:=hu c cl
  rw [sg_fl_ne C (Ne.symm ka)] at au
  rw [sg_fl_ne C (Ne.symm kb)] at bu
  rw [sg_fl_ne C (Ne.symm kc)] at cu
  obtain ⟨x,_,bx,cx,ax,hx⟩:=qg_match bc al (qg_diff ab) (qg_diff ca).symm au
  obtain ⟨y,_,cy,ay,by',hy⟩:=qg_match ca bl (qg_diff bc) (qg_diff ab).symm bu
  obtain ⟨z,z0,az,bz,cz,hz⟩:=qg_match ab cl (qg_diff ca) (qg_diff bc).symm cu
  obtain ⟨d,eq⟩:=same (x:=z) (y:=u-x-y-z)
    (arr.distinct a al b bl (qg_diff ab)) z0 az bz
    (by simp [dotProduct_sub,ax,ay,az]) (by simp [dotProduct_sub,bx,by',bz])
  have dz:=congrArg (fun w=>c ⬝ᵥ w) eq
  simp only [dotProduct_sub,cx,cy,cz,dotProduct_smul,smul_eq_mul,sub_zero,sub_self] at dz
  have zero:=(mul_eq_zero.mp dz.symm).resolve_right (show c ⬝ᵥ u≠0 by intro n; simp [n] at cu)
  rw [zero,zero_smul] at eq
  have ez:=congrArg (fun w=>k ⬝ᵥ w) eq
  simp only [dotProduct_sub,dotProduct_zero] at ez
  have neg:=hu k kl
  rw [sg_fl] at neg
  linarith only [neg,hx k kl,hy k kl,hz k kl,congrArg (fun v=>sg C k*v) ez]
end XMGascaArr.Face
end
end


section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec} {a b x y z:Vec}
lemma qg_join (d:(dbl L C).card=3) (da:deg L C a=2)
    (db:deg L C b=2) (ab:a≠b):({a,b}:Finset Vec)∈dbl L C:=by
  let M:=(dbl L C).filter (a∈·)
  let N:=(dbl L C).filter (b∈·)
  change M.card=2 at da
  change N.card=2 at db
  have sub:M∪N⊆dbl L C:=union_subset (filter_subset _ _) (filter_subset _ _)
  have h:=card_le_card sub
  have:=card_union_add_card_inter M N
  obtain ⟨S,hS⟩:=card_pos.mp (show 0<(M∩N).card by omega)
  obtain ⟨m,n⟩:=mem_inter.mp hS
  obtain ⟨v,aS⟩:=mem_filter.mp m
  have bS:=(mem_filter.mp n).2
  have e:({a,b}:Finset Vec)=S:=by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨aS,bS⟩
    · rw [card_pair ab,(mem_dbl.mp v).1]
  rwa [e]

theorem quad_three_cap (arr:Arrangement L) (f:(walls L C).card=4)
    (d:(dbl L C).card=3) :
    ((walls L C).filter fun l=>deg L C l=2).card≤2:=by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=two_lt_card.mp big
  have da:=(mem_filter.mp ha).2
  have db:=(mem_filter.mp hb).2
  have dc:=(mem_filter.mp hc).2
  exact qg_triangle arr f (qg_join d da db ab) (qg_join d db dc bc) (qg_join d dc da ac.symm)
end XMGascaArr.Face
end
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem activeBounds (arr:Arrangement L) (hc:C∈T L) :
    (activeQ L C).card+(busy L C).card≤(dbl L C).card ∧
    ((dbl L C).filter (fun S=>S⊆activeQ L C)).card≤(activeQ L C).card ∧
    ((activeQ L C).card≤1→((dbl L C).filter (fun S=>S⊆activeQ L C)).card=0):=by
  let Q:=activeQ L C
  let F:=(dbl L C).filter (fun S=>S⊆Q)
  have d:Disjoint Q (busy L C):=disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (mem_filter.mp a).1).2 (mem_filter.mp b).2
  have sub:Q∪busy L C⊆walls L C :=
    union_subset (fun _ h=>(mem_filter.mp (mem_filter.mp h).1).1) (filter_subset _ _)
  have degs:∀l∈Q∪busy L C,deg L C l=2:=by
    intro l hl
    rcases mem_union.mp hl with a|b
    · exact (mem_filter.mp a).2
    have k:=(mem_filter.mp b).2
    unfold send at k
    rw [deg_fl] at k
    split at k
    · rename_i t; exact t.2
    contradiction
  have h:=sum_le_sum_of_subset (f:=deg L C) sub
  rw [sum_congr rfl degs,sum_const,smul_eq_mul,card_union_of_disjoint d,handshake arr.good hc] at h
  change Q.card+_≤_∧F.card≤ Q.card∧(Q.card≤1→F.card=0)
  refine ⟨by omega,?_,?_⟩
  · have le:∀l∈Q,(F.filter (l∈·)).card≤2:=by
      intro l hl
      refine le_trans (card_le_card (filter_subset_filter _ (show F⊆dbl L C from filter_subset _ _))) ?_
      exact (mem_filter.mp hl).2.le
    have u:=sum_le_sum le
    have eq:∀S∈F,(S∩Q).card=2:=by
      intro S hs
      rw [inter_eq_left.mpr (mem_filter.mp hs).2]
      exact (mem_dbl.mp (mem_filter.mp hs).1).1
    rw [FourFam.occ,sum_congr rfl eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at u
    omega
  · intro le
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro S hs
    have u:=card_le_card (mem_filter.mp hs).2
    have two:=(mem_dbl.mp (mem_filter.mp hs).1).1
    change S.card≤ Q.card at u
    omega
end XMGascaArr.Face
end


section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
noncomputable def qgPay (L C:Finset Vec) (a:Vec):ℕ :=
  if (walls L C).card=3∧(dbl L C).card=3∧(walls L (fl C a)).card=4 ∧
    (dbl L (fl C a)).card=4∧¬ tight L (fl C a) then 1 else 0
lemma qg_receive (arr:Arrangement L) (hc:C∈T L) :
    (∑ l∈walls L C,qgPay L (fl C l) l) ≤
      if ((walls L C).card=4∧(dbl L C).card=4∧¬ tight L C)
      then (busy L C).card else 0:=by
  split
  · rename_i h
    rw [← busy_sum]
    refine sum_le_sum fun l hl=>?_
    have hdeg:=(sizeFacts arr hc).2.2 (h.1.trans h.2.1.symm) l hl
    simp only [qgPay,send,fl_fl,deg_fl,hdeg]
    by_cases tri:(walls L (fl C l)).card=3
    · simp [tri,h.1,h.2.1,h.2.2]
      split <;> decide
    simp [tri]
  · rename_i h
    simp only [qgPay,fl_fl,h,and_false,if_false,sum_const_zero,le_refl]
lemma qg_active (arr:Arrangement L) (four:(walls L C).card=4)
    (d:(dbl L C).card=3):(activeQ L C).card+(busy L C).card≤2:=by
  have dis:Disjoint (activeQ L C) (busy L C):=disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (mem_filter.mp a).1).2 (mem_filter.mp b).2
  rw [← card_union_of_disjoint dis]
  refine (card_le_card ?_).trans (quad_three_cap arr four d)
  intro l hl
  rcases mem_union.mp hl with a | b
  · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩
  obtain ⟨lw,w⟩:=mem_filter.mp b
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
variable {L C P:Finset Vec}

theorem triangleBill (arr:Arrangement L) (hp:P∈T L) (tri:(walls L P).card=3)
    (full:(dbl L P).card=3) :
    (reducedDebt L P).card≤2+∑ l∈walls L P,qgPay L P l:=by
  have sub:reducedDebt L P⊆(targets L P).image (symmDiff P) :=
    fun _ h=>(mem_filter.mp h).2 tri
  have bound:=(card_le_card sub).trans card_image_le
  have td:targets L P⊆dbl L P:=filter_subset _ _
  have lo:=card_le_card td
  by_contra! bad
  have all:=eq_of_subset_of_card_le td (by omega)
  have degs:=(sizeFacts arr hp).2.2 (tri.trans full.symm)
  obtain ⟨a,ha⟩:=card_pos.mp (show 0<(walls L P).card by omega)
  obtain ⟨b,c,ab,ac,bc,db,dc⟩:=nbrs (degs a ha)
  have eq:walls L P={a,b,c}:=by
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ (tri.le.trans (card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩).ge)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,dbl_walls arr.good hp db (by simp),dbl_walls arr.good hp dc (by simp)⟩
  have h₁:({a,b}:Finset Vec)∈targets L P:=by rwa [all]
  have h₂:({a,c}:Finset Vec)∈targets L P:=by rwa [all]
  obtain ⟨_,_,near,fb⟩:=mem_filter.mp h₁
  have fc:=(mem_filter.mp h₂).2.2.2
  rw [backFlip ab] at fb
  rw [backFlip ac] at fc
  obtain ⟨fa,de⟩:=near a (by simp)
  have nt:¬ tight L (fl P a):=by
    intro t
    have h:=triOpp arr hp tri eq full t fa
    omega
  have four:(dbl L (fl P a)).card=4:=by
    have h:=handshake arr.good (mem_walls.mp ha).2
    rw [sum_congr rfl de,sum_const,smul_eq_mul,fa] at h
    omega
  have single:=single_le_sum (f:=qgPay L P) (fun _ _=>Nat.zero_le _) ha
  rw [show qgPay L P a=1 by simp [qgPay,tri,full,fa,four,nt]] at single
  omega
end XMGascaArr.Face
end


section
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem qg_price (arr:Arrangement L) (hc:C∈T L) {rd:Finset (Finset Vec)}
    (rdle:rd⊆finerDebt L C)
    (trile:(walls L C).card=3→(dbl L C).card=3 →
      rd.card≤2+∑ l∈walls L C,qgPay L C l) :
    (walls L C).card+rd.card+(∑ l∈walls L C,qgPay L (fl C l) l) +
      2*((dbl L C).card+∑ l∈walls L C,send L (fl C l) l+14) ≤
    3+(if tight L C∧(walls L C).card=4 then 1 else 0) +
      (∑ l∈walls L C,qgPay L C l) +
      2*(5*(walls L C).card+∑ l∈walls L C,send L C l):=by
  obtain ⟨three,dl,_⟩:=sizeFacts arr hc
  have pay:=cell arr hc
  have rec':=qg_receive arr hc
  have rdhi:=card_le_card rdle
  by_cases tc:tight L C
  · have s:=shape arr hc tc
    rw [finerDebt,if_pos (Or.inl tc),card_empty] at rdhi
    rw [if_neg (by simp [tc])] at rec'
    by_cases four:(walls L C).card=4
    · rw [if_pos ⟨tc,four⟩]; omega
    rw [if_neg (fun h=>four h.2)]
    have:(walls L C).card=3:=(s.resolve_right (fun h=>four h.1)).1
    omega
  have ne:=tc
  unfold tight at ne
  rw [busy_sum] at ne pay ⊢
  rw [if_neg (show ¬ (tight L C∧(walls L C).card=4) from fun h=>tc h.1)]
  by_cases ordinary:(walls L C).card=4∧(dbl L C).card=4
  · rw [finerDebt,if_pos (Or.inr ordinary),card_empty] at rdhi
    rw [if_pos ⟨ordinary.1,ordinary.2,tc⟩] at rec'
    have zero:∑ l∈walls L C,send L C l=0:=by simp [send,ordinary.1]
    omega
  rw [if_neg (fun h=>ordinary ⟨h.1,h.2.1⟩)] at rec'
  by_cases tri:(walls L C).card=3∧(dbl L C).card=3
  · have:=trile tri.1 tri.2
    omega
  obtain ⟨qb,fb,_⟩:=activeBounds arr hc
  have extra:=qg_active (C:=C) arr
  have wu:=card_image_le (s:=activeQ L C) (f:=fl C)
  have du:=card_image_le (s:=((dbl L C).filter fun S=>S⊆activeQ L C)) (f:=symmDiff C)
  rw [finerDebt,if_neg (not_or.mpr ⟨tc,ordinary⟩)] at rdhi
  split at rdhi
  · have v:=rdhi.trans (card_union_le ..)
    by_cases bad:(walls L C).card=4∧(dbl L C).card=3
    · have:=extra bad.1 bad.2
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
variable {L C:Finset Vec} {a b x y z:Vec}
lemma qg_separate (arr:Arrangement L) (big:4≤ L.card) (bl:b∈L)
    (ab:a≠b) (bx:b≠x)
    (vx:({a,x}:Finset Vec)∈dbl L C)
    (vy:({a,y}:Finset Vec)∈dbl L (fl C b)):x≠y:=by
  intro e
  subst y
  obtain ⟨two,p,p0,ep,hp⟩:=mem_dbl.mp vx
  obtain ⟨_,q,_,eq,hq⟩:=mem_dbl.mp vy
  have ax:a≠x:=by intro e; simp [e] at two
  have al:=mem_pencil.mp (show a∈pencil L p by rw [← ep]; simp)
  have xl:=mem_pencil.mp (show x∈pencil L p by rw [← ep]; simp)
  have aq:=mem_pencil.mp (show a∈pencil L q by rw [← eq]; simp)
  have xq:=mem_pencil.mp (show x∈pencil L q by rw [← eq]; simp)
  obtain ⟨c,hc⟩:=same (arr.distinct a al.1 x xl.1 ax) p0 al.2 xl.2 aq.2 xq.2
  have pos (k) (hk:k∈L) (ka:k≠a) (kx:k≠x):0<sg C k*(k ⬝ᵥ p):=by
    refine lt_of_le_of_ne (hp k hk) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have:=sg_sq C k
      simp [n] at this
    intro n
    have m:k∈pencil L p:=mem_pencil.mpr ⟨hk,n⟩
    simp [← ep,ka,kx] at m
  have neg:c<0:=by
    have non:c≠0:=by
      intro h
      subst c
      simp only [zero_smul] at hc
      have m:b∈pencil L q:=mem_pencil.mpr ⟨bl,by simp [hc]⟩
      simp [← eq,ab.symm,bx] at m
    have g:=hq b bl
    rw [hc,sg_fl,dotProduct_smul,smul_eq_mul] at g
    apply lt_of_le_of_ne _ non
    by_contra! h
    linarith only [g,mul_pos h (pos b bl ab.symm bx)]
  obtain ⟨k,kl,ko⟩:=exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (show ({a,b,x}:Finset Vec).card≤3 from card_le_three) (show 3<L.card by omega))
  simp only [mem_insert,mem_singleton,not_or] at ko
  obtain ⟨ka,kb,kx⟩:=ko
  have g:=hq k kl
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
variable {L C:Finset Vec} {a b x y z:Vec}
lemma qg_corner_d (arr:Arrangement L) (hc:C∈T L)
    (d:∀l∈walls L C,deg L C l=2)
    (ab:({a,b}:Finset Vec)∈dbl L C) :
    ∃c,b≠c∧({a,c}:Finset Vec)∈dbl L C:=by
  obtain ⟨m,n,_,_,mn,am,an⟩:=nbrs (d a (dbl_walls arr.good hc ab (by simp)))
  by_cases bm:b=m
  · exact ⟨n,bm.symm ▸ mn,an⟩
  exact ⟨m,bm,am⟩

theorem quad_grid_bare (arr:Arrangement L)
    (h:∃C a b,C∈T L∧({a,b}:Finset Vec)∈dbl L C ∧
      (walls L C).card=4∧(∀l∈walls L C,deg L C l=2) ∧
      (walls L (fl C a)).card=4∧(∀l∈walls L (fl C a),deg L (fl C a) l=2) ∧
      (walls L (fl C b)).card=4∧(∀l∈walls L (fl C b),deg L (fl C b) l=2) ∧
      (walls L (fl (fl C a) b)).card=4 ∧
      ∀l∈walls L (fl (fl C a) b),deg L (fl (fl C a) b) l=2) :
    ∃P Q:Finset Vec,P⊆L∧Q⊆L∧P.card=3∧Q.card=3 ∧
      Disjoint P Q∧∀a∈P,∀b∈Q,({a,b}:Finset Vec)∈vertices L:=by
  obtain ⟨C,a,b,hC,ab,f,t,fa,ta,fb,tb,fab,dab⟩:=h
  have al:a∈L:=dbl_sub ab (by simp)
  have bl:b∈L:=dbl_sub ab (by simp)
  have ha:fl C a∈T L:=(mem_walls.mp (dbl_walls arr.good hC ab
    (show a∈({a,b}:Finset Vec) by simp))).2
  have hb:fl C b∈T L:=(mem_walls.mp (dbl_walls arr.good hC ab
    (show b∈({a,b}:Finset Vec) by simp))).2
  have aba:=dbl_fl ab (show a∈({a,b}:Finset Vec) by simp)
  have abb:=dbl_fl ab (show b∈({a,b}:Finset Vec) by simp)
  have abab:=dbl_fl aba (show b∈({a,b}:Finset Vec) by simp)
  have hab:fl (fl C a) b∈T L:=(mem_walls.mp (dbl_walls arr.good ha aba
    (show b∈({a,b}:Finset Vec) by simp))).2
  obtain ⟨x,bx,ax⟩:=qg_corner_d arr hC t ab
  obtain ⟨y,ay,by'⟩:=qg_corner_d arr hC t (qg_symm ab)
  obtain ⟨x',bx',ax'⟩:=qg_corner_d arr hb tb abb
  obtain ⟨y',ay',by''⟩:=qg_corner_d arr ha ta (qg_symm aba)
  have big:4≤ L.card:=f ▸ card_le_card (show walls L C⊆L from filter_subset _ _)
  have xx:=qg_separate arr big bl (qg_diff ab) bx ax ax'
  have yy:=qg_separate arr big al (qg_diff ab).symm ay by' by''
  have axa:=dbl_fl ax (show a∈({a,x}:Finset Vec) by simp)
  have byb:=dbl_fl by' (show b∈({b,y}:Finset Vec) by simp)
  have ax'a:=dbl_fl ax' (show a∈({a,x'}:Finset Vec) by simp)
  rw [flips C b a] at ax'a
  have by'b:=dbl_fl by'' (show b∈({b,y'}:Finset Vec) by simp)
  have xy:=qg_complete arr hC f t ab ax bx by' ay
  have xy':=qg_complete arr ha fa ta aba axa bx by'' ay'
  have x'y:=qg_complete arr hb fb tb abb ax' bx' byb ay
  have x'y':=qg_complete arr hab fab dab abab ax'a bx' by'b ay'
  let P:Finset Vec:={a,y,y'}
  let Q:Finset Vec:={b,x,x'}
  have ed (i) (hi:i∈P) (j) (hj:j∈Q):({i,j}:Finset Vec)∈vertices L:=by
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
  · refine disjoint_left.mpr fun {z} hz kz=>?_
    have lo:=(mem_vertices.mp (ed z hz z kz)).1
    simp at lo
end XMGascaArr.Face
end
end


section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C P:Finset Vec}
open XMGascaBudget

theorem square_with_slack (arr:Arrangement L)
    (slack:9*(∑ C∈T L,(walls L C).card) <
      25*(T L).card+2*(∑ C∈T L,(dbl L C).card)) :
    ∃C a b,C∈T L∧({a,b}:Finset Vec)∈dbl L C ∧
    (walls L C).card=4∧(∀l∈walls L C,deg L C l=2) ∧
    (walls L (fl C a)).card=4∧(∀l∈walls L (fl C a),deg L (fl C a) l=2) ∧
    (walls L (fl C b)).card=4∧(∀l∈walls L (fl C b),deg L (fl C b) l=2) ∧
    (walls L (fl (fl C a) b)).card=4 ∧
    ∀l∈walls L (fl (fl C a) b),deg L (fl (fl C a) b) l=2:=by
  by_contra no
  have swap:∑ C∈T L,∑ l∈walls L C,send L (fl C l) l =
      ∑C∈T L,∑ l∈walls L C,send L C l:=by
    simp only [walls,sum_filter]
    rw [sum_comm,sum_comm (s:=T L)]
    refine sum_congr rfl fun l _=>?_
    rw [← sum_filter,← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _=>fl_fl _ _) (fun _ _=>fl_fl _ _)
      fun _ _=>rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2,by rw [fl_fl]; exact hC.1⟩
  have swapPay:∑ C∈T L,∑ l∈walls L C,qgPay L (fl C l) l =
      ∑C∈T L,∑ l∈walls L C,qgPay L C l:=by
    simp only [walls,sum_filter]
    rw [sum_comm,sum_comm (s:=T L)]
    refine sum_congr rfl fun l _=>?_
    rw [← sum_filter,← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _=>fl_fl _ _) (fun _ _=>fl_fl _ _)
      fun _ _=>rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2,by rw [fl_fl]; exact hC.1⟩
  have sub:((T L).filter fun C=>tight L C∧(walls L C).card=4) ⊆
      (T L).biUnion (reducedDebt L):=by
    intro C h
    obtain ⟨hc,t,f⟩:=mem_filter.mp h
    exact reducedAccount arr hc t f no
  have le:=(card_le_card sub).trans card_biUnion_le
  rw [card_filter] at le
  have loc:=sum_le_sum fun C (hc:C∈T L) =>
    qg_price arr hc (rd:=reducedDebt L C) (filter_subset _ _) (triangleBill arr hc)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,swap,swapPay] at loc
  omega
end XMGascaArr.Face
end


section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem rich_grid580 {A Z:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {C E:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20) (cost:∑ l∈C,l.card=120)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (size:E.card=5) (za:Z⊆A)
    (base:∀p∈A,3≤ valency C p) (core:∀p∈Z,4≤ valency C p)
    (close:(E.biUnion id).card≤22+(∑ l∈E,(l∩Z).card)) :
    HasGrid (C∪E):=by
  have good:∀l∈C∪E,IsLine A l∧5≤ l.card:=by
    intro l hl
    rcases mem_union.mp hl with m|m
    · exact car l m
    exact ⟨(six l m).1,by rw [(six l m).2.1];decide⟩
  have dis:Disjoint C E:=disjoint_left.mpr fun l hl kl=>(six l kl).2.2 hl
  have sz:(C∪E).card=25:=by rw [card_union_of_disjoint dis,many,size]
  obtain ⟨cap,_⟩:=dual_eight h good (by omega)
  have aux (p:Point):valency (C∪E) p=valency C p+valency E p:=by
    unfold valency
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
  let U:=E.biUnion id
  have ua:U⊆A:=biUnion_subset.mpr fun l hl=>(six l hl).1.sub
  let bad (p:Point):=if 7≤ valency (C∪E) p then 2 else 0
  have paid (p:Point) (hp:p∈A) :
      12*valency (C∪E) p+2*(4+if p∈Z then valency E p else 0)+bad p ≤
      34+weight (valency (C∪E) p)+2*valency C p+2*(if p∈U then 1 else 0):=by
    have k:=cap p hp
    unfold bad
    rw [aux] at k ⊢
    refine aux28_inc_paid_extra _ _ k (base p hp) _ _ (core p) ?_
    intro non
    obtain ⟨l,m⟩:=card_pos.mp (Nat.pos_of_ne_zero non)
    exact mem_biUnion.mpr ⟨l,mem_filter.mp m⟩
  have sums (T:Finset (Finset Point)) (t:T⊆C∪E) :
      ∑x∈A,valency T x=∑ l∈T,l.card:=by
    unfold valency
    rw [FourFam.occ]
    exact sum_congr rfl fun l hl=>congrArg card (inter_eq_left.mpr (good l (t hl)).1.sub)
  have vz:∑ x∈A,(if x∈Z then valency E x else 0)=∑ l∈E,(l∩Z).card:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr za]
    exact FourFam.occ E Z
  have vu:∑ x∈A,(if x∈U then 1 else 0)=U.card:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ua,sum_const,smul_eq_mul,mul_one]
  have ec:∑ l∈E,l.card=30:=by
    rw [sum_congr rfl (g:=fun _=>6) fun l hl=>(six l hl).2.1,sum_const,smul_eq_mul,size]
  have s:=sum_le_sum paid
  simp only [sum_add_distrib,← mul_sum,vz,vu,sum_const,smul_eq_mul,h.1,
    sums (C∪E) (Subset.refl _),sums C subset_union_left,sum_union dis,cost,ec] at s
  change U.card≤22+_ at close
  have base' (p) (hp:p∈A):3≤ valency (C∪E) p:=by
    rw [aux]
    exact (base p hp).trans (Nat.le_add_right ..)
  have total:(∑ t∈C∪E,t.card)=150:=by rw [sum_union dis,ec,cost]
  exact dual_biclique_slack (fun arr _ slack=>Face.quad_grid_bare arr (Face.square_with_slack arr slack))
    h good sz (by omega) base' total

theorem need_grid580 {A:Finset Point} (gc:OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→(E.biUnion id).card≤22+(∑ l∈E,(l∩Z).card) →
      HasGrid (G.biUnion id∪E):=by
  intro Z E size close
  let N:=∑ R∈G,∑ l∈R,l.card
  have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have many:(G.biUnion id).card=20:=by
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>5) fun R hR=>(good R hR).2.1,
      sum_const,smul_eq_mul,g]
  have low:120≤ N:=by
    have s:=sum_le_sum (s:=G) (f:=fun _=>30) (g:=fun R=>∑ l∈R,l.card)
      (fun R hR=>(good R hR).2.2.ge.trans card_biUnion_le)
    rw [sum_const,smul_eq_mul,g] at s
    exact s
  have car:∀l∈G.biUnion id,IsLine A l∧5≤ l.card:=by
    intro l hl
    obtain ⟨R,hR,r⟩:=mem_biUnion.mp hl
    exact ⟨(good R hR).1 l r,(priv R hR l r).trans (card_le_card sdiff_subset)⟩
  have out (k:ℕ):∀l∈linesOf A k \ G.biUnion id,
      IsLine A l∧l.card=k∧l∉G.biUnion id:=by
    intro l hl
    obtain ⟨mem,ne⟩:=mem_sdiff.mp hl
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,ne⟩
  have eq:∑ l∈G.biUnion id,l.card=N:=by rw [sum_biUnion pd]; rfl
  change N≤123 at top
  have cost:∑ l∈G.biUnion id,l.card=120:=by
    have lim:=(rich_profiles gc car many (out 6) (out 5) (t:=N-120)
      (by rw [eq]; omega) (by omega)).2.2.1
    change 6≤ N-120+E.card→E.card+_≤4 at lim
    omega
  have sub:E.biUnion id⊆A:=biUnion_subset.mpr fun l hl=>(out 6 l hl).1.sub
  obtain ⟨base,core,_⟩:=inc_family_bound g sep apart sub (by
    intro R hr
    exact fives_bound gc (good R hr).2.1 size (good R hr).1 (fun l hl=>(out 6 l hl).1)
      (disjoint_left.mpr fun l lr le=>(out 6 l le).2.2 (mem_biUnion.mpr ⟨R,hr,lr⟩)))
  exact rich_grid580 gc car many cost (out 6) size (Z:=Z) sdiff_subset base core close
end OMA.S_g_gasca_maeztu_7.XM
end


section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical

theorem windowFromH4 :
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
    let U:=(E 6).biUnion id
    let q:=∑ t∈E 6,(t∩Z).card
    let Y:=X \ (U∪Z)
    (20+q≤ U.card∧U.card≤28∧q≤7) →
    (2≤ L.card∧U.card≤27∧U.card≤23+q) →
    U.card≤26 →
    Y.card+U.card≤24+q ∧
    (∀a∈L,1+gap (E 6) a≤(a∩Y).card) ∧
    (∀a∈L,∀b∈L,a≠b→1+gap (E 6) a+gap (E 6) b≤ Y.card):=by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne U q Y bounds improved short
  let B:=E 6
  have gg:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30 :=
    fun R hr=>(fam R).mp hr
  have dis:=fun R hr Q hq hne=>(sep R hr Q hq hne).1
  have apart:=fun R hr Q hq hne=>(sep R hr Q hq hne).2
  have el (t) (ht:t∈B):IsLine X t:=(mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht:t∈B):t.card=6:=(mem_filter.mp (mem_sdiff.mp ht).1).2
  have nb:B.card=5:=ne
  have rare (l) (hl:l∈G.biUnion id) (sev:l.card=7):(l∩Z).card≤1:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp hl
    have geq:G.filter (fun Q=>l∉Q)=G.erase R:=by
      ext Q
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨hq,n⟩=>⟨fun e=>n (e.symm ▸ lr),hq⟩,
        fun ⟨n,hq⟩=>⟨hq,fun lq=>disjoint_left.mp (dis Q hq R hr n) lq lr⟩⟩
    have ub:=lim l ((gg R hr).1 l lr)
    rw [geq,card_erase_of_mem hr,g,sev] at ub
    omega
  have line (l) (hl:l∈L):IsLine X l:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp (mem_filter.mp hl).1
    exact (gg R hr).1 l lr
  have row (l) (hl:l∈L):1+gap B l≤(l∩Y).card :=
    residual_need el sz nb (line l hl) (mem_filter.mp hl).2
      (rare l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
  have y:Y.card+U.card≤24+q:=residual_budget gc el (show Z⊆X from sdiff_subset) zs
  exact ⟨y,row,fun a ha b hb d=>residual_pair (line a ha) (line b hb) d (row a ha) (row b hb)⟩
set_option maxHeartbeats 1200000 in

theorem pressureFromH4 :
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
    let U:=(E 6).biUnion id
    let q:=∑ t∈E 6,(t∩Z).card
    (20+q≤ U.card∧U.card≤28∧q≤7) →
    (2≤ L.card∧U.card≤27∧U.card≤23+q) →
    U.card≤26→2+q≤5*(∑ a∈L,gap (E 6) a)+(if U.card≤20+q then L.card/2 else 0):=by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne U q bounds improved nu
  let B:=E 6
  have be:B=XM.linesOf X 6 \ G.biUnion id:=rfl
  have ge:e≤ h:=by unfold h; omega
  have old:=budget
  obtain ⟨_,_,_,_,b5,_⟩:=budget
  have empty:(E 5).card=0:=by
    have a:=b5 (by omega)
    unfold m at a
    omega
  have gg:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30 :=
    fun R hr=>(fam R).mp hr
  have dis:=fun R hr Q hq hne=>(sep R hr Q hq hne).1
  have apart:=fun R hr Q hq hne=>(sep R hr Q hq hne).2
  have el (t) (ht:t∈B):IsLine X t:=(mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht:t∈B):t.card=6:=(mem_filter.mp (mem_sdiff.mp ht).1).2
  have nb:B.card=5:=ne
  have cc:Capped X 7:=fun u p=>cap _ ⟨u,p,rfl⟩
  have short (l) (hl:IsLine X l) (hg:l∉G.biUnion id) (he:l∉B):l.card≤4:=by
    have mem (k) (eq:l.card=k):l∈E k :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hl.sub,hl⟩,eq⟩,hg⟩
    have n7:l.card≠7:=fun eq=>hg (mem_filter.mp (all l hl eq)).1
    have n6:l.card≠6:=fun eq=>he (mem 6 eq)
    have n5:l.card≠5:=fun eq=>by
      have:=card_pos.mpr ⟨l,mem 5 eq⟩
      omega
    have:=cap l hl
    omega
  have covers (x):∃V,x∈X→IsCover X x V:=by
    by_cases hx:x∈X
    · obtain ⟨V,hv⟩:=obtain_cover gc hx
      exact ⟨V,fun _=>hv⟩
    exact ⟨∅,fun k=>absurd k hx⟩
  choose V cov using covers
  have force (R) (hr:R∈G) (x) (hx:x∈M R):R⊆V x:=by
    obtain ⟨s,l,c⟩:=cov x (mem_sdiff.mp hx).1
    exact (small R hr).2.2.2 x hx (V x) s l c
  have sub:Z⊆X:=sdiff_subset
  have core (R) (hr:R∈G):Z⊆R.biUnion id:=by
    intro x hx
    by_contra n
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨sub hx,n⟩⟩)
  let C:=G.biUnion id
  have dense (R) (hr:R∈G):DenseFamily X R :=
    ⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  have raw:=XM.ext_pairs_def g gg dis apart (show Z=_ from rfl) be nb
  have grid:=grid_pressure_plus X gc cap flat low G g gg priv dis apart pair V cov force
    per zs lim few geometry.2
  have balance:(∑ x∈Z,(V x \ C).card)+(∑ x∈Z,(V x∩C).card)=84:=by
    rw [← sum_add_distrib]
    have hh (x) (hx:x∈Z):(V x \ C).card+(V x∩C).card=7 :=
      (card_sdiff_add_card_inter _ _).trans (cov x (sub hx)).1
    rw [sum_congr rfl hh,sum_const,smul_eq_mul,zs]
  have rare (l) (hl:l∈G.biUnion id) (sev:l.card=7):(l∩Z).card≤1:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp hl
    have geq:G.filter (fun Q=>l∉Q)=G.erase R:=by
      ext Q
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨hq,n⟩=>⟨fun e=>n (e.symm ▸ lr),hq⟩,
        fun ⟨n,hq⟩=>⟨hq,fun lq=>disjoint_left.mp (dis Q hq R hr n) lq lr⟩⟩
    have ub:=lim l ((gg R hr).1 l lr)
    rw [geq,card_erase_of_mem hr,g,sev] at ub
    omega
  have unique (a) (ha:a∈C) (n:a.card≠7):(Z.filter fun x=>a∈V x).card≤1:=by
    refine (card_le_card ?_).trans (normal_core gc cc low cov dense priv force core ha n)
    intro x hx
    obtain ⟨xz,u⟩:=mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,u⟩,xz⟩
  have out (t) (ht:t∈B):t∉C:=(mem_sdiff.mp ht).2
  have car (l) (hl:l∈C):IsLine X l∧5≤ l.card:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp hl
    exact ⟨(gg R hr).1 l lr,(priv R hr l lr).trans (card_le_card sdiff_subset)⟩
  obtain ⟨base,_,_⟩:=XM.inc_family_bound (A:=X) (U:=∅) g dis apart
    (empty_subset _) (by simp)
  have mass (p) (hp:p∈X):3≤(C.filter fun l=>p∈l).card:=base p hp
  have wide:=bounds.1
  have lowq:=improved.2.2
  obtain ⟨y,row,_⟩:=windowFromH4 X gc cap flat low G g fam priv sep small zs lim pair
    total per all few old geometry ne bounds improved nu
  let Y:=X \ (U∪Z)
  have ys:Y.card+U.card≤24+q:=y
  change 20+q≤ U.card at wide
  have smallY:Y.card≤4:=by omega
  have zcov:=fun x (hx:x∈Z)=>cov x (sub hx)
  let W:=Z.filter fun x=>∃a∈V x∩C,a.card=7∧0<gap B a
  let b:=if 25≤ U.card then 3 else if 23≤ U.card then 2 else 0
  let T:=∑ x∈Z,(V x∩C).card
  let J:=∑ a∈L,gap B a
  have totalC:(∑ R∈G,∑ l∈R,l.card)≤120:=by
    have no:¬ 6≤ h:=by
      intro z
      have t:=old.2.2.2.1 z
      unfold m at t
      omega
    unfold h at no
    omega
  have ti:T≤22:=by
    by_cases n:4≤ L.card
    · exact selected_cap22 gc cc flat low g zs dense dis priv cov sub core force rare totalC geometry.2 n
    have hi':134≤2*(∑ x∈Z,(V x \ C).card)+3*L.card:=grid.2.2.1
    unfold T
    omega
  have joint (a) (ac:a∈C) (sa:a.card=7) (t) (te:t∈B) :
      (Z.filter fun x=>a∈V x∧t∈V x).card≤3:=by
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    have tout:t∉R:=fun tr=>out t te (mem_biUnion.mpr ⟨R,hr,tr⟩)
    exact Mark.joint gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) tout (el t te)
  have charge (i:ℕ) (i1:i≤1) (lo:∀x∈Z,i≤(V x∩C).card) :
       23+q+i≤ T+5*J+(if U.card≤20+q then L.card/2 else 0) :=
    Smaller.chosen_bound gc cc nb nu el sz out short car mass rare sub zs zcov smallY unique raw joint i1 lo
  change 2+q≤5*J+(if U.card≤20+q then L.card/2 else 0)
  by_cases high:22≤ T
  · have rows:=selected_rows gc cc flat low g zs dense dis priv cov sub core force rare totalC
      geometry.2 apart lim rfl
    have floor:=force_22 g zs (fun R hr=>(gg R hr).1) dis high rows
    have k:=charge 1 le_rfl floor
    omega
  have k:=charge 0 (by decide) (fun x _=>Nat.zero_le _)
  omega

theorem gridFromH4 :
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
    let U:=(E 6).biUnion id
    let q:=∑ t∈E 6,(t∩Z).card
    let Y:=X \ (U∪Z)
    (20+q≤ U.card∧U.card≤28∧q≤7) →
    (2≤ L.card∧U.card≤27∧U.card≤23+q) →
    U.card≤26 →
    U.card≤22+q∧XM.HasGrid (G.biUnion id∪E 6) ∧
    Y.card+U.card≤24+q ∧
    (∀a∈L,1+gap (E 6) a≤(a∩Y).card) ∧
    (∀a∈L,∀b∈L,a≠b→1+gap (E 6) a+gap (E 6) b≤ Y.card):=by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne U q Y bounds improved short
  let B:=E 6
  have gg:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30 :=
    fun R hr=>(fam R).mp hr
  have dis:=fun R hr Q hq hne=>(sep R hr Q hq hne).1
  have apart:=fun R hr Q hq hne=>(sep R hr Q hq hne).2
  have aux:=windowFromH4 X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne bounds improved short
  have close:U.card≤22+q:=by
    by_contra! high
    have y:Y.card+U.card≤24+q:=aux.1
    have zero (l) (hl:l∈L):gap (E 6) l=0:=by
      have h:=(aux.2.1 l hl).trans (card_le_card inter_subset_right)
      change 1+gap (E 6) l≤ Y.card at h
      omega
    have k:=pressureFromH4 X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne bounds improved short
    change 2+q≤5*(∑ a∈L,gap (E 6) a)+(if U.card≤20+q then L.card/2 else 0) at k
    rw [sum_eq_zero zero,if_neg (by omega)] at k
    omega
  exact ⟨close,XM.need_grid580 gc g gg priv dis apart total ne close,aux⟩
end OMA.S_g_gasca_maeztu_7.LowFive
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e base geometry ne U u q bounds improved short Y j T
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
  exact ⟨OMA.S_g_gasca_maeztu_7.LowFive.pressureFromH4 X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne ⟨bounds.1,short.trans (by decide),bounds.2⟩ ⟨improved.1,short.trans (by decide),improved.2⟩ short,
    OMA.S_g_gasca_maeztu_7.LowFive.gridFromH4 X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne ⟨bounds.1,short.trans (by decide),bounds.2⟩ ⟨improved.1,short.trans (by decide),improved.2⟩ short⟩
